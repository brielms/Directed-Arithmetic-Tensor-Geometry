/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.EndpointAssignment
import DATG.Core.FourRegArcDom
import DATG.Core.IntercyclicClassification
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic

/-!
# DATG.Core.ArcDomRepair — Ordered Hall-Block Repair Theorem & Sharpness Obstructions

Pure directed-graph theory engine extending the `4`-out-regular arc-dominated three-cycle packing
theorem to unbounded sequential excess-`0` and unit-excess `5`-exit blocks, together with explicit
order-`10` and order-`12` sharpness witnesses showing unrestricted `4`-exit pruning fails:

1. **Section 1 — Ordered Hall-Block Repair Theorem:**
   - `highVerts`, `highRequests`, `blockCharged`, `blockConfined`, `IsRepairableBlock`.
   - `three_cycles_of_ordered_excess_blocks`: in any finite nonempty arc-dominated orientation with
     minimum out-degree at least `4`, if the high-out-degree set `F = {v : 4 < outDeg D v}`
     partitions into ordered blocks `block : Fin k → Finset V` where each block under last-parent
     charging either satisfies the `2`-slot Hall bound `|h(Y)| ≤ 2 |Y|` (with arbitrary degrees) or
     is a `5`-exit unit-excess block (`|h(S)| = 2 |S| + 1`, proper subsets `≤ 2 |Y|`) with a
     maximal proper tight set `T` leaving either `|S \ T| ≥ 2` or remaining requests spanning at
     most `4` endpoints, then `HasDisjointDirCycles D 3`.
   - `three_cycles_of_unit_excess_non_singleton`: mixed-degree unit-excess corollary when
     `max_{S ⊆ F} (|E(S)| - 2 |S|) = 1` and a minimal violating `5`-exit block passes the block test.
2. **Section 2 — Explicit Order-`10` and Order-`12` Sharpness Obstructions:**
   - `ten10Digraph` and `sharp_excess_one_ten_vertex_witness`: `3`-strong, `K_{3,3}`-free,
     arc-dominated orientation on `Fin 10` with a single high vertex (`outDeg = 5`), three private
     requests spanning all `5` exits, ZERO valid `4`-exit arc-dominated prunings, yet
     `HasDisjointDirCycles ten10Digraph 3`.
   - `mixed12Digraph` and `sharp_mixed_twelve_vertex_no_pruning`: `3`-strong, `K_{3,3}`-free,
     arc-dominated orientation on `Fin 12` with five lows and seven `5`-exit highs, ZERO valid
     `4`-exit arc-dominated prunings (via a `4`-step forced deletion cascade), yet
     `HasDisjointDirCycles mixed12Digraph 3`.
-/

namespace DATG.Core.ArcDomRepair

open Finset
open scoped BigOperators

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Core.InCyclePacking
open DATG.Core.EndpointAssignment
open DATG.Core.FourRegArcDom
open DATG.Core.IntercyclicClassification

/-! ## Section 1: Ordered Hall-Block Repair Theorem -/

section OrderedBlockRepair

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- High-out-degree vertices `F = {v : 4 < outDeg D v}`. -/
noncomputable def highVerts (D : Digraph V) : Finset V :=
  Finset.univ.filter fun v : V => 4 < outDeg D v

/-- High requests: arcs whose common predecessor set `I(u) ∩ I(v)` is contained in `highVerts D`. -/
noncomputable def highRequests (D : Digraph V) : Finset (V × V) :=
  (arcFinset D).filter fun e : V × V => inNeighbors D e.1 ∩ inNeighbors D e.2 ⊆ highVerts D

/-- Prefix union of blocks `0, ..., i`. -/
def prefixBlocks {k : ℕ} (block : Fin k → Finset V) (i : Fin k) : Finset V :=
  (Finset.univ.filter fun j : Fin k => j.1 ≤ i.1).biUnion block

/-- Strict prefix union of blocks `0, ..., i - 1`. -/
def strictPrefixBlocks {k : ℕ} (block : Fin k → Finset V) (i : Fin k) : Finset V :=
  (Finset.univ.filter fun j : Fin k => j.1 < i.1).biUnion block

/-- High requests charged to block `i` under last-parent charging: all common predecessors lie in
`prefixBlocks block i` and at least one lies in `block i`. -/
noncomputable def blockCharged (D : Digraph V) {k : ℕ} (block : Fin k → Finset V) (i : Fin k) :
    Finset (V × V) :=
  (highRequests D).filter fun e : V × V =>
    inNeighbors D e.1 ∩ inNeighbors D e.2 ⊆ prefixBlocks block i ∧
    (inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ block i).Nonempty

/-- Requests charged to block `i` whose eligible parents inside `block i` are confined to `Y`. -/
noncomputable def blockConfined (D : Digraph V) {k : ℕ} (block : Fin k → Finset V) (i : Fin k)
    (Y : Finset V) : Finset (V × V) :=
  (blockCharged D block i).filter fun e : V × V =>
    inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ block i ⊆ Y

/-- Allowed block condition for the ordered Hall-block repair theorem:
either excess-`0` (`2`-slot Hall bound throughout, arbitrary degrees), OR a `5`-exit unit-excess
block (`|h(S)| = 2 |S| + 1`, proper subsets `≤ 2 |Y|`) possessing a maximal proper tight set `T`
with either `2 ≤ |S \ T|` or the remaining requests spanning at most `4` endpoints. -/
def IsRepairableBlock (D : Digraph V) {k : ℕ} (block : Fin k → Finset V) (i : Fin k) : Prop :=
  (∀ Y : Finset V, Y ⊆ block i → (blockConfined D block i Y).card ≤ 2 * Y.card) ∨
  ((∀ x ∈ block i, outDeg D x = 5) ∧
   (blockCharged D block i).card = 2 * (block i).card + 1 ∧
   (∀ Y : Finset V, Y ⊆ block i → Y ≠ block i → (blockConfined D block i Y).card ≤ 2 * Y.card) ∧
   ∃ T : Finset V, T ⊆ block i ∧ T ≠ block i ∧
     (blockConfined D block i T).card = 2 * T.card ∧
     (∀ T' : Finset V, T' ⊆ block i → T' ≠ block i → T ⊂ T' →
       (blockConfined D block i T').card < 2 * T'.card) ∧
     (2 ≤ (block i \ T).card ∨
      ((blockCharged D block i \ blockConfined D block i T).biUnion
        fun e => ({e.1, e.2} : Finset V)).card ≤ 4))

/-- Helper: extend any subset `M ⊆ outNeighbors D x` of size at most `4` to an exact `4`-element
subset of `outNeighbors D x` when `4 ≤ outDeg D x`. -/
private lemma exists_four_superset_outNeighbors {D : Digraph V} {x : V}
    (hx4 : 4 ≤ outDeg D x) {M : Finset V} (hMsub : M ⊆ outNeighbors D x) (hMle : M.card ≤ 4) :
    ∃ K : Finset V, M ⊆ K ∧ K ⊆ outNeighbors D x ∧ K.card = 4 := by
  have hdiff : 4 - M.card ≤ (outNeighbors D x \ M).card := by
    rw [Finset.card_sdiff_of_subset hMsub, card_outNeighbors]; omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint M E :=
    Finset.disjoint_of_subset_right hEsub Finset.disjoint_sdiff
  refine ⟨M ∪ E, Finset.subset_union_left,
    Finset.union_subset hMsub (hEsub.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega

/-- Helper: `2`-slot Hall assignment from a set `Req` of requests into a server set `S` whenever
every `Y ⊆ S` confines at most `2 * |Y|` requests. -/
private lemma hall_two_slot_assign
    {Req : Finset (V × V)} {S : Finset V} {elig : V × V → Finset V}
    (helig_sub : ∀ e ∈ Req, elig e ⊆ S)
    (hhall : ∀ Y : Finset V, Y ⊆ S → (Req.filter fun e => elig e ⊆ Y).card ≤ 2 * Y.card) :
    ∃ assign : {e : V × V // e ∈ Req} → V,
      (∀ e, assign e ∈ elig e.1) ∧
      ∀ x ∈ S, (Finset.univ.filter fun e => assign e = x).card ≤ 2 := by
  let nbr : {e : V × V // e ∈ Req} → Finset (V × Fin 2) := fun e =>
    elig e.1 ×ˢ (Finset.univ : Finset (Fin 2))
  have hhall_nbr : ∀ A : Finset {e : V × V // e ∈ Req}, A.card ≤ (A.biUnion nbr).card := by
    intro A
    let Y : Finset V := A.biUnion fun e => elig e.1
    have hYS : Y ⊆ S := Finset.biUnion_subset.mpr fun e _ => helig_sub e.1 e.2
    have hA_sub : A.image Subtype.val ⊆ Req.filter fun e => elig e ⊆ Y := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he'A, rfl⟩
      exact Finset.mem_filter.mpr ⟨e'.2, fun x hx => Finset.mem_biUnion.mpr ⟨e', he'A, hx⟩⟩
    have hbi_eq : A.biUnion nbr = Y ×ˢ (Finset.univ : Finset (Fin 2)) := by
      ext ⟨x, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_true, nbr, Y]
    calc A.card = (A.image Subtype.val).card :=
          (Finset.card_image_of_injective A Subtype.val_injective).symm
      _ ≤ (Req.filter fun e => elig e ⊆ Y).card := Finset.card_le_card hA_sub
      _ ≤ 2 * Y.card := hhall Y hYS
      _ = (Y ×ˢ (Finset.univ : Finset (Fin 2))).card := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
      _ = (A.biUnion nbr).card := by rw [hbi_eq]
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hhall_nbr
  refine ⟨fun e => (φ e).1, fun e => (Finset.mem_product.mp (hφ_mem e)).1, fun x _ => ?_⟩
  have hsub : (Finset.univ.filter fun e => (φ e).1 = x).image φ ⊆
      ({x} : Finset V) ×ˢ (Finset.univ : Finset (Fin 2)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (Finset.mem_filter.mp he).2, Finset.mem_univ _⟩
  calc (Finset.univ.filter fun e => (φ e).1 = x).card
      = ((Finset.univ.filter fun e => (φ e).1 = x).image φ).card :=
        (Finset.card_image_of_injOn fun _ _ _ _ h => hφ_inj h).symm
    _ ≤ (({x} : Finset V) ×ˢ (Finset.univ : Finset (Fin 2))).card := Finset.card_le_card hsub
    _ = 2 := by simp

/-- Helper: `1`-slot Hall assignment from `Req` into `S` whenever `|Req| = |S|` and every `Y ⊆ S`
confines at most `|Y|` requests. -/
private lemma hall_one_slot_assign
    {Req : Finset (V × V)} {S : Finset V} {elig : V × V → Finset V}
    (helig_sub : ∀ e ∈ Req, elig e ⊆ S)
    (hhall : ∀ Y : Finset V, Y ⊆ S → (Req.filter fun e => elig e ⊆ Y).card ≤ Y.card) :
    ∃ assign : {e : V × V // e ∈ Req} → V,
      (∀ e, assign e ∈ elig e.1) ∧
      Function.Injective assign := by
  let nbr : {e : V × V // e ∈ Req} → Finset V := fun e => elig e.1
  have hhall_nbr : ∀ A : Finset {e : V × V // e ∈ Req}, A.card ≤ (A.biUnion nbr).card := by
    intro A
    let Y : Finset V := A.biUnion fun e => elig e.1
    have hYS : Y ⊆ S := Finset.biUnion_subset.mpr fun e _ => helig_sub e.1 e.2
    have hA_sub : A.image Subtype.val ⊆ Req.filter fun e => elig e ⊆ Y := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he'A, rfl⟩
      exact Finset.mem_filter.mpr ⟨e'.2, fun x hx => Finset.mem_biUnion.mpr ⟨e', he'A, hx⟩⟩
    calc A.card = (A.image Subtype.val).card :=
          (Finset.card_image_of_injective A Subtype.val_injective).symm
      _ ≤ (Req.filter fun e => elig e ⊆ Y).card := Finset.card_le_card hA_sub
      _ ≤ Y.card := hhall Y hYS
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hhall_nbr
  exact ⟨φ, hφ_mem, hφ_inj⟩

/-- Helper: in an oriented digraph, if a directed triangle `[a, b, c]` has all three arcs in
`highRequests D` (so no low vertex dominates any edge of the triangle), then `D` contains three
pairwise vertex-disjoint directed cycles (via `IntercyclicClassification` on `D - {a, b, c}`). -/
private lemma three_cycles_of_high_dirTriangle [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (hdeg : ∀ v : V, 4 ≤ outDeg D v)
    {a b c : V} (htri : IsDirTriangle D a b c)
    (hab_req : (a, b) ∈ highRequests D)
    (hbc_req : (b, c) ∈ highRequests D)
    (hca_req : (c, a) ∈ highRequests D) :
    HasDisjointDirCycles D 3 := by
  have hcard9 : 9 ≤ Fintype.card V := oriented_card_ge_of_minOutDeg hori hdeg
  let T : Finset V := {a, b, c}
  let S : Finset V := Finset.univ \ T
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1.symm]), Finset.card_pair htri.2.1]
  have hScard : 0 < S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hTcard]; omega
  have : Nonempty {v : V // v ∈ S} := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hScard; exact ⟨⟨v, hv⟩⟩
  have horiS : IsOriented (D.induce S) := fun u v huv hvu => hori u.1 v.1 huv hvu
  -- No low vertex (`outDeg D v = 4`) can see `2` vertices of `T` (every pair is a high request!).
  have hlow_le1 : ∀ v : V, outDeg D v = 4 → (outNeighbors D v ∩ T).card ≤ 1 := by
    intro v hv4
    by_contra hge2
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (outNeighbors D v ∩ T).card)
    have hvx : D.adj v x := mem_outNeighbors_iff.mp (Finset.mem_inter.mp hx).1
    have hvy : D.adj v y := mem_outNeighbors_iff.mp (Finset.mem_inter.mp hy).1
    have hxT : x ∈ T := (Finset.mem_inter.mp hx).2
    have hyT : y ∈ T := (Finset.mem_inter.mp hy).2
    have hv_notH : v ∉ highVerts D := fun h => by
      have := (Finset.mem_filter.mp h).2; omega
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT hyT
    rcases hxT with rfl | rfl | rfl <;> rcases hyT with rfl | rfl | rfl
    · exact hxy rfl
    · exact hv_notH ((Finset.mem_filter.mp hab_req).2
        (Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hvx, mem_inNeighbors_iff.mpr hvy⟩))
    · exact hv_notH ((Finset.mem_filter.mp hca_req).2
        (Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hvy, mem_inNeighbors_iff.mpr hvx⟩))
    · exact hv_notH ((Finset.mem_filter.mp hab_req).2
        (Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hvy, mem_inNeighbors_iff.mpr hvx⟩))
    · exact hxy rfl
    · exact hv_notH ((Finset.mem_filter.mp hbc_req).2
        (Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hvx, mem_inNeighbors_iff.mpr hvy⟩))
    · exact hv_notH ((Finset.mem_filter.mp hca_req).2
        (Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hvx, mem_inNeighbors_iff.mpr hvy⟩))
    · exact hv_notH ((Finset.mem_filter.mp hbc_req).2
        (Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hvy, mem_inNeighbors_iff.mpr hvx⟩))
    · exact hxy rfl
  have hout_split : ∀ u : {v : V // v ∈ S},
      outDeg D u.1 = outDeg (D.induce S) u + (outNeighbors D u.1 ∩ T).card := by
    intro u
    rw [outDeg_induce_eq_filter_card, ← card_outNeighbors]
    have heq : outNeighbors D u.1 = (S.filter fun w => D.adj u.1 w) ∪ (outNeighbors D u.1 ∩ T) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, mem_outNeighbors_iff,
        S, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hwT : w ∈ T <;> tauto
    have hdisj : Disjoint (S.filter fun w => D.adj u.1 w) (outNeighbors D u.1 ∩ T) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1).1).2 (Finset.mem_inter.mp hw2).2
    conv_lhs => rw [heq]
    exact Finset.card_union_of_disjoint hdisj
  have hdegS : ∀ u : {v : V // v ∈ S}, 2 ≤ outDeg (D.induce S) u := by
    intro u
    have hsp := hout_split u
    have hdu := hdeg u.1
    by_cases hu4 : outDeg D u.1 = 4
    · have := hlow_le1 u.1 hu4; omega
    · have hle3 : (outNeighbors D u.1 ∩ T).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hTcard.le
      omega
  have hincS : InCycleAtDeg (D.induce S) 2 := by
    intro u hu2
    have hsp := hout_split u
    have hdu := hdeg u.1
    have hu_not4 : outDeg D u.1 ≠ 4 := fun h => by have := hlow_le1 u.1 h; omega
    have hle3 : (outNeighbors D u.1 ∩ T).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hTcard.le
    have hcard_inter3 : (outNeighbors D u.1 ∩ T).card = 3 := by omega
    have hT_sub_out : T ⊆ outNeighbors D u.1 := by
      have heq : outNeighbors D u.1 ∩ T = T :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hTcard, hcard_inter3])
      rw [← heq]; exact Finset.inter_subset_left
    -- Since `u` sends to all of `T`, orientation implies `I(u) ⊆ S`, so `u`'s in-cycle survives in `S`!
    obtain ⟨cy, hcy_ind, hcy_in⟩ :=
      arcDominated_inNeighbors_has_induced_dirCycle hdom
        (exists_inNbr_of_arcDominated hdom (fun v => by have := hdeg v; omega) u.1)
    have hcy_inS : ∀ v ∈ cy, v ∈ S := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvT =>
        hori v u.1 (hcy_in v hv) (mem_outNeighbors_iff.mp (hT_sub_out hvT))⟩
    obtain ⟨cy', hcy', hmap⟩ := restrict_dirCycle_to_induce (S := S) hcy_ind.1 hcy_inS
    refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨cy', hcy', fun v hv => ?_⟩
    exact hcy_in v.1 (hmap ▸ List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hS2 : HasDisjointDirCycles (D.induce S) 2 :=
    two_disjoint_cycles_of_oriented_minOutDeg_two_inCycle (D.induce S) horiS hdegS hincS
  obtain ⟨C₂, hC₂_cyc, hC₂_inS, hC₂_disj⟩ := lift_hasDisjointDirCycles_from_induce hS2
  exact hasDisjointDirCycles_three_of_triple htri.isDirCycle (hC₂_cyc 0) (hC₂_cyc 1)
    (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hC₂_inS 0 v hv2)).2 (by simp at hv1; simp [T, hv1]))
    (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hC₂_inS 1 v hv2)).2 (by simp at hv1; simp [T, hv1]))
    (hC₂_disj 0 1 (by decide))

omit [Fintype V] in
/-- Helper: three distinct vertices with every pair adjacent in an orientation form either a
directed triangle or a transitive triple `a → b, a → c, b → c`. -/
private lemma oriented_three_tournament {D : Digraph V} (_hori : IsOriented D)
    {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (e1 : D.adj x y ∨ D.adj y x) (e2 : D.adj y z ∨ D.adj z y) (e3 : D.adj z x ∨ D.adj x z) :
    (∃ a b c : V, ({a, b, c} : Finset V) = {x, y, z} ∧ IsDirTriangle D a b c) ∨
    (∃ a b c : V, ({a, b, c} : Finset V) = {x, y, z} ∧
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ D.adj a b ∧ D.adj a c ∧ D.adj b c) := by
  rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2 <;> rcases e3 with h3 | h3
  · exact Or.inl ⟨x, y, z, rfl, isDirTriangle_of_adj h1 h2 h3⟩
  · exact Or.inr ⟨x, y, z, rfl, hxy, hyz, hzx, h1, h3, h2⟩
  · exact Or.inr ⟨z, x, y, by ext v; simp; tauto, hzx, hxy, hyz, h3, h2, h1⟩
  · exact Or.inr ⟨x, z, y, by ext v; simp; tauto, hzx.symm, hyz.symm, hxy.symm, h3, h1, h2⟩
  · exact Or.inr ⟨y, z, x, by ext v; simp; tauto, hyz, hzx, hxy, h2, h1, h3⟩
  · exact Or.inr ⟨y, x, z, by ext v; simp; tauto, hxy.symm, hzx.symm, hyz.symm, h1, h2, h3⟩
  · exact Or.inr ⟨z, y, x, by ext v; simp; tauto, hyz.symm, hxy.symm, hzx.symm, h2, h3, h1⟩
  · exact Or.inl ⟨z, y, x, by ext v; simp; tauto, isDirTriangle_of_adj h2 h1 h3⟩

/-- **Ordered Hall-Block Repair Theorem:**
In any finite nonempty arc-dominated orientation `D` with minimum out-degree at least `4`, if the
high-out-degree vertices partition into ordered blocks `block : Fin k → Finset V` such that every
block satisfies `IsRepairableBlock D block i`, then `D` contains three pairwise vertex-disjoint
directed cycles (`HasDisjointDirCycles D 3`). -/
theorem three_cycles_of_ordered_excess_blocks [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (hdeg : ∀ v : V, 4 ≤ outDeg D v)
    {k : ℕ} (block : Fin k → Finset V)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (block i) (block j))
    (hcov : Finset.univ.biUnion block = highVerts D)
    (hblocks : ∀ i : Fin k, IsRepairableBlock D block i) :
    HasDisjointDirCycles D 3 := by
  by_contra hnu3
  -- Helper: union of the first `m` blocks (`m ≤ k`).
  let pref : ℕ → Finset V := fun m => (Finset.univ.filter fun j : Fin k => j.1 < m).biUnion block
  -- Induction invariant: after processing blocks `0, ..., m - 1`, we have a 4-exit retained target
  -- set `keep v ⊆ outNeighbors D v` (`|keep v| = 4`) for every `v ∈ pref m` such that every
  -- request charged to any block `j < m` is either dominated by some `p ∈ pref m` keeping both
  -- endpoints, OR deleted at its tail (`e.1 ∈ pref m ∧ e.2 ∉ keep e.1`).
  have hstep_ind : ∀ m : ℕ, m ≤ k →
      ∃ keep : V → Finset V,
        (∀ v ∈ pref m, keep v ⊆ outNeighbors D v ∧ (keep v).card = 4) ∧
        ∀ j : Fin k, j.1 < m → ∀ e ∈ blockCharged D block j,
          (∃ p ∈ pref m, e.1 ∈ keep p ∧ e.2 ∈ keep p) ∨
          (e.1 ∈ pref m ∧ e.2 ∉ keep e.1) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ => ∅, fun v hv => by simp [pref] at hv, fun j hj => by omega⟩
    | succ m ih =>
      intro hmk
      obtain ⟨keep, hkeep_ok, hkeep_sat⟩ := ih (by omega)
      let i : Fin k := ⟨m, by omega⟩
      let S : Finset V := block i
      have hpref_eq : pref (m + 1) = pref m ∪ S := by
        ext v
        simp only [pref, S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hjm, hvj⟩
          by_cases hlt : j.1 < m
          · exact Or.inl ⟨j, hlt, hvj⟩
          · have hjeq : j = i := Fin.ext (by change j.1 = m; omega)
            exact Or.inr (hjeq ▸ hvj)
        · rintro (⟨j, hlt, hvj⟩ | hvS)
          · exact ⟨j, by omega, hvj⟩
          · exact ⟨i, by change m < m + 1; omega, hvS⟩
      have hdisj_pS : Disjoint (pref m) S := by
        rw [Finset.disjoint_left]
        intro v hvp hvS
        rcases Finset.mem_biUnion.mp hvp with ⟨j, hj, hvj⟩
        have hlt : j.1 < m := (Finset.mem_filter.mp hj).2
        have hji : j ≠ i := fun h => by have := congrArg Fin.val h; dsimp only [i] at this; omega
        exact Finset.disjoint_left.mp (hdisj j i hji) hvj hvS
      have hpref_i : prefixBlocks block i = pref m ∪ S := by
        rw [← hpref_eq]; ext v
        simp only [prefixBlocks, pref, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        have hle_iff : ∀ j : Fin k, j.1 ≤ i.1 ↔ j.1 < m + 1 := fun j => by
          change j.1 ≤ m ↔ j.1 < m + 1; omega
        exact exists_congr fun j => by rw [hle_iff j]
      -- Helper to lift a `keepS : V → Finset V` valid on `S` into `keep' : V → Finset V` on `pref (m + 1)`.
      let combine := fun (keepS : V → Finset V) => fun v => if v ∈ S then keepS v else keep v
      have hlift_ok : ∀ keepS : V → Finset V,
          (∀ v ∈ S, keepS v ⊆ outNeighbors D v ∧ (keepS v).card = 4) →
          (∀ e ∈ blockCharged D block i,
            (∃ p ∈ pref m ∪ S, e.1 ∈ combine keepS p ∧ e.2 ∈ combine keepS p) ∨
            (e.1 ∈ pref m ∪ S ∧ e.2 ∉ combine keepS e.1)) →
          ∃ keep' : V → Finset V,
            (∀ v ∈ pref (m + 1), keep' v ⊆ outNeighbors D v ∧ (keep' v).card = 4) ∧
            ∀ j : Fin k, j.1 < m + 1 → ∀ e ∈ blockCharged D block j,
              (∃ p ∈ pref (m + 1), e.1 ∈ keep' p ∧ e.2 ∈ keep' p) ∨
              (e.1 ∈ pref (m + 1) ∧ e.2 ∉ keep' e.1) := by
        intro keepS hS_ok hS_sat
        refine ⟨combine keepS, ?_, ?_⟩
        · intro v hv
          rw [hpref_eq] at hv
          rcases Finset.mem_union.mp hv with hvp | hvS
          · have hv_notS : v ∉ S := Finset.disjoint_left.mp hdisj_pS hvp
            simpa [combine, hv_notS] using hkeep_ok v hvp
          · simpa [combine, hvS] using hS_ok v hvS
        · intro j hj e he
          rw [hpref_eq]
          by_cases hjm : j.1 < m
          · rcases hkeep_sat j hjm e he with ⟨p, hp, h1, h2⟩ | ⟨h1, h2⟩
            · have hp_notS : p ∉ S := Finset.disjoint_left.mp hdisj_pS hp
              exact Or.inl ⟨p, Finset.mem_union_left S hp,
                by simpa [combine, hp_notS] using h1, by simpa [combine, hp_notS] using h2⟩
            · have he1_notS : e.1 ∉ S := Finset.disjoint_left.mp hdisj_pS h1
              exact Or.inr ⟨Finset.mem_union_left S h1, by simpa [combine, he1_notS] using h2⟩
          · have hji : j = i := Fin.ext (by dsimp only [i]; omega)
            subst hji
            exact hS_sat e he
      -- Now split on the two block types in `hblocks i`!
      rcases hblocks i with htype1 | ⟨hdeg5, hch_card, hprop_le, T, hTS, hTne, hTtight, hTmax, hBT_case⟩
      · -- Type 1: Excess-`0` Hall block (`blockConfined Y ≤ 2 |Y|` for all `Y ⊆ S`).
        let elig : V × V → Finset V := fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ S
        obtain ⟨assign, hassign_el, hassign_le2⟩ :=
          hall_two_slot_assign (Req := blockCharged D block i) (S := S) (elig := elig)
            (fun _ _ => Finset.inter_subset_right) htype1
        have hex_keepS : ∀ x : V, x ∈ S → ∃ K : Finset V,
            ((Finset.univ.filter fun e => assign e = x).biUnion fun e => ({e.1.1, e.1.2} : Finset V)) ⊆ K ∧
            K ⊆ outNeighbors D x ∧ K.card = 4 := by
          intro x hxS
          refine exists_four_superset_outNeighbors (hdeg x) ?_ ?_
          · intro w hw
            rcases Finset.mem_biUnion.mp hw with ⟨e, he, hw_pair⟩
            have hx_el : x ∈ elig e.1 := (Finset.mem_filter.mp he).2 ▸ hassign_el e
            have hx_in := (Finset.mem_inter.mp hx_el).1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_pair
            rcases hw_pair with rfl | rfl
            · exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx_in).1)
            · exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx_in).2)
          · calc ((Finset.univ.filter fun e => assign e = x).biUnion fun e => ({e.1.1, e.1.2} : Finset V)).card
                ≤ ∑ e ∈ Finset.univ.filter (fun e => assign e = x), ({e.1.1, e.1.2} : Finset V).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _e ∈ Finset.univ.filter (fun e => assign e = x), 2 :=
                  Finset.sum_le_sum fun _ _ => Finset.card_le_two
              _ = 2 * (Finset.univ.filter fun e => assign e = x).card := by simp [mul_comm]
              _ ≤ 4 := by have := hassign_le2 x hxS; omega
        let keepS : V → Finset V := fun x =>
          if hx : x ∈ S then Classical.choose (hex_keepS x hx) else ∅
        refine hlift_ok keepS (fun x hx => ?_) (fun e he => ?_)
        · simp only [keepS, hx, ↓reduceDIte]
          exact (Classical.choose_spec (hex_keepS x hx)).2
        · let e' : {e : V × V // e ∈ blockCharged D block i} := ⟨e, he⟩
          let p := assign e'
          have hpS : p ∈ S := (Finset.mem_inter.mp (hassign_el e')).2
          have hsub := (Classical.choose_spec (hex_keepS p hpS)).1
          refine Or.inl ⟨p, Finset.mem_union_right _ hpS, ?_, ?_⟩
          · simp only [combine, hpS, ↓reduceIte, keepS, ↓reduceDIte]
            exact hsub (Finset.mem_biUnion.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
              Finset.mem_insert_self _ _⟩)
          · simp only [combine, hpS, ↓reduceIte, keepS, ↓reduceDIte]
            exact hsub (Finset.mem_biUnion.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      · -- Type 2: Unit-excess `5`-exit block with maximal proper tight set `T ⊂ S`.
        let ReqT : Finset (V × V) := blockConfined D block i T
        let ReqB : Finset (V × V) := blockCharged D block i \ ReqT
        let B : Finset V := S \ T
        have hdisj_TB : Disjoint T B := Finset.disjoint_sdiff
        have hunion_TB : T ∪ B = S := Finset.union_sdiff_of_subset hTS
        have hReqT_sub : ReqT ⊆ blockCharged D block i := Finset.filter_subset _ _
        have hReqB_card : ReqB.card = 2 * B.card + 1 := by
          rw [Finset.card_sdiff_of_subset hReqT_sub, hch_card, hTtight,
            Finset.card_sdiff_of_subset hTS]
          have hle := Finset.card_le_card hTS
          omega
        -- Step 2a: Assign `ReqT` into `T` by `2`-slot Hall and fix `keepT` on `T`.
        let eligT : V × V → Finset V := fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ S
        have hReqT_hall : ∀ Y : Finset V, Y ⊆ T →
            (ReqT.filter fun e => eligT e ⊆ Y).card ≤ 2 * Y.card := by
          intro Y hYT
          have hsub : ReqT.filter (fun e => eligT e ⊆ Y) ⊆ blockConfined D block i Y := by
            intro e he
            exact Finset.mem_filter.mpr ⟨hReqT_sub (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
          have hYS : Y ⊆ S := hYT.trans hTS
          have hYne : Y ≠ S := fun h => hTne (Finset.Subset.antisymm hTS (by change S ⊆ T; rw [← h]; exact hYT))
          exact (Finset.card_le_card hsub).trans (hprop_le Y hYS hYne)
        obtain ⟨assignT, hassignT_el, hassignT_le2⟩ :=
          hall_two_slot_assign (Req := ReqT) (S := T) (elig := eligT)
            (fun e he => (Finset.mem_filter.mp he).2) hReqT_hall
        have hex_keepT : ∀ x : V, x ∈ T → ∃ K : Finset V,
            ((Finset.univ.filter fun e => assignT e = x).biUnion fun e => ({e.1.1, e.1.2} : Finset V)) ⊆ K ∧
            K ⊆ outNeighbors D x ∧ K.card = 4 := by
          intro x hxT
          refine exists_four_superset_outNeighbors (hdeg x) ?_ ?_
          · intro w hw
            rcases Finset.mem_biUnion.mp hw with ⟨e, he, hw_pair⟩
            have hx_el : x ∈ eligT e.1 := (Finset.mem_filter.mp he).2 ▸ hassignT_el e
            have hx_in := (Finset.mem_inter.mp hx_el).1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_pair
            rcases hw_pair with rfl | rfl
            · exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx_in).1)
            · exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx_in).2)
          · calc ((Finset.univ.filter fun e => assignT e = x).biUnion fun e => ({e.1.1, e.1.2} : Finset V)).card
                ≤ ∑ e ∈ Finset.univ.filter (fun e => assignT e = x), ({e.1.1, e.1.2} : Finset V).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _e ∈ Finset.univ.filter (fun e => assignT e = x), 2 :=
                  Finset.sum_le_sum fun _ _ => Finset.card_le_two
              _ = 2 * (Finset.univ.filter fun e => assignT e = x).card := by simp [mul_comm]
              _ ≤ 4 := by have := hassignT_le2 x hxT; omega
        let keepT : V → Finset V := fun x =>
          if hx : x ∈ T then Classical.choose (hex_keepT x hx) else ∅
        -- Helper: combine `keepT` (on `T`) and any `keepB` (on `B`) to finish block `i`!
        have hlift_TB : ∀ keepB : V → Finset V,
            (∀ x ∈ B, keepB x ⊆ outNeighbors D x ∧ (keepB x).card = 4) →
            (∀ e ∈ ReqB,
              (∃ p ∈ pref m ∪ S,
                e.1 ∈ (if p ∈ B then keepB p else if p ∈ T then keepT p else keep p) ∧
                e.2 ∈ (if p ∈ B then keepB p else if p ∈ T then keepT p else keep p)) ∨
              (e.1 ∈ pref m ∪ S ∧
                e.2 ∉ (if e.1 ∈ B then keepB e.1 else if e.1 ∈ T then keepT e.1 else keep e.1))) →
            ∃ keep' : V → Finset V,
              (∀ v ∈ pref (m + 1), keep' v ⊆ outNeighbors D v ∧ (keep' v).card = 4) ∧
              ∀ j : Fin k, j.1 < m + 1 → ∀ e ∈ blockCharged D block j,
                (∃ p ∈ pref (m + 1), e.1 ∈ keep' p ∧ e.2 ∈ keep' p) ∨
                (e.1 ∈ pref (m + 1) ∧ e.2 ∉ keep' e.1) := by
          intro keepB hB_ok hB_sat
          let keepS : V → Finset V := fun v => if v ∈ B then keepB v else keepT v
          have hcomb_eq : ∀ p : V,
              combine keepS p = (if p ∈ B then keepB p else if p ∈ T then keepT p else keep p) := by
            intro p
            dsimp only [combine, keepS]
            by_cases hpB : p ∈ B
            · have hpS : p ∈ S := (Finset.mem_sdiff.mp hpB).1
              simp [hpB, hpS]
            · by_cases hpT : p ∈ T
              · have hpS : p ∈ S := hTS hpT
                simp [hpB, hpT, hpS]
              · have hpS : p ∉ S := fun h => hpB (Finset.mem_sdiff.mpr ⟨h, hpT⟩)
                simp [hpB, hpT, hpS]
          refine hlift_ok keepS (fun x hxS => ?_) (fun e he => ?_)
          · by_cases hxB : x ∈ B
            · simpa [keepS, hxB] using hB_ok x hxB
            · have hxT : x ∈ T := by by_contra h; exact hxB (Finset.mem_sdiff.mpr ⟨hxS, h⟩)
              simpa [keepS, hxB, keepT, hxT] using (Classical.choose_spec (hex_keepT x hxT)).2
          · by_cases heT : e ∈ ReqT
            · let e' : {e : V × V // e ∈ ReqT} := ⟨e, heT⟩
              let p := assignT e'
              have hpT : p ∈ T := (Finset.mem_filter.mp heT).2 (hassignT_el e')
              have hpS : p ∈ S := hTS hpT
              have hp_notB : p ∉ B := Finset.disjoint_left.mp hdisj_TB hpT
              have hsub := (Classical.choose_spec (hex_keepT p hpT)).1
              refine Or.inl ⟨p, Finset.mem_union_right _ hpS, ?_, ?_⟩
              · rw [hcomb_eq]; simp only [hp_notB, hpT, ↓reduceIte, keepT, ↓reduceDIte]
                exact hsub (Finset.mem_biUnion.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
                  Finset.mem_insert_self _ _⟩)
              · rw [hcomb_eq]; simp only [hp_notB, hpT, ↓reduceIte, keepT, ↓reduceDIte]
                exact hsub (Finset.mem_biUnion.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
                  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
            · have heB : e ∈ ReqB := Finset.mem_sdiff.mpr ⟨he, heT⟩
              rcases hB_sat e heB with ⟨p, hp, h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨p, hp, by rwa [hcomb_eq], by rwa [hcomb_eq]⟩
              · exact Or.inr ⟨h1, by rwa [hcomb_eq]⟩
        -- Step 2b: Split on `2 ≤ B.card` vs `ReqB` endpoints `≤ 4`!
        rcases hBT_case with hB_ge2 | hEnd4
        · -- `2 ≤ |B|`: reduce `ReqB` to unordered pairs on `B` and apply `strict_excess_one_assignment`!
          let pairOf : V × V → Finset V := fun e => {e.1, e.2}
          have hpair_card2 : ∀ e ∈ ReqB, (pairOf e).card = 2 := by
            intro e he
            have harc : D.adj e.1 e.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
              (Finset.mem_sdiff.mp he).1).1).1).2
            exact Finset.card_pair fun h => D.loopless e.1 (h ▸ harc)
          have hpair_inj : Set.InjOn pairOf (ReqB : Set (V × V)) := by
            intro e₁ he₁ e₂ he₂ heq
            dsimp only [pairOf] at heq
            have ha1 : D.adj e₁.1 e₁.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
              (Finset.mem_sdiff.mp he₁).1).1).1).2
            have ha2 : D.adj e₂.1 e₂.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
              (Finset.mem_sdiff.mp he₂).1).1).1).2
            have h1 : e₁.1 ∈ ({e₂.1, e₂.2} : Finset V) := heq ▸ Finset.mem_insert_self _ _
            have h2 : e₁.2 ∈ ({e₂.1, e₂.2} : Finset V) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with h11 | h12 <;> rcases h2 with h21 | h22
            · have he : e₁.2 = e₁.1 := h21.trans h11.symm
              exact False.elim (D.loopless e₁.1 (he ▸ ha1))
            · exact Prod.ext h11 h22
            · exact False.elim (hori e₁.1 e₁.2 ha1 (by rw [← h21, ← h12] at ha2; exact ha2))
            · have he : e₁.2 = e₁.1 := h22.trans h12.symm
              exact False.elim (D.loopless e₁.1 (he ▸ ha1))
          let ReqP : Finset (Finset V) := ReqB.image pairOf
          have hReqP_card : ReqP.card = 2 * Fintype.card {x : V // x ∈ B} + 1 := by
            rw [Finset.card_image_of_injOn hpair_inj, hReqB_card, Fintype.card_coe]
          let eligB : V × V → Finset {x : V // x ∈ B} := fun e =>
            Finset.univ.filter fun x : {x : V // x ∈ B} => x.1 ∈ inNeighbors D e.1 ∩ inNeighbors D e.2
          have heligB_ne : ∀ e ∈ ReqB, (eligB e).Nonempty := by
            intro e he
            obtain ⟨he_ch, he_notT⟩ := Finset.mem_sdiff.mp he
            have hnsub : ¬ (inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ S ⊆ T) := fun h =>
              he_notT (Finset.mem_filter.mpr ⟨he_ch, h⟩)
            rw [Finset.not_subset] at hnsub
            obtain ⟨x, hx, hxT⟩ := hnsub
            obtain ⟨hx_in, hxS⟩ := Finset.mem_inter.mp hx
            exact ⟨⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxT⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_in⟩⟩
          -- Transfer eligibility to `ReqP` via the unique arc `arcOf r` for `r ∈ ReqP`.
          have hex_arc : ∀ r ∈ ReqP, ∃ e ∈ ReqB, pairOf e = r := fun r hr => Finset.mem_image.mp hr
          let arcOf : Finset V → V × V := fun r =>
            if hr : r ∈ ReqP then Classical.choose (hex_arc r hr) else (Classical.arbitrary V, Classical.arbitrary V)
          have harcOf_mem : ∀ r ∈ ReqP, arcOf r ∈ ReqB ∧ pairOf (arcOf r) = r := fun r hr => by
            simp only [arcOf, hr, ↓reduceDIte]; exact Classical.choose_spec (hex_arc r hr)
          have harcOf_pair : ∀ e ∈ ReqB, arcOf (pairOf e) = e := fun e he => by
            have hmem : pairOf e ∈ ReqP := Finset.mem_image.mpr ⟨e, he, rfl⟩
            exact hpair_inj (harcOf_mem _ hmem).1 he (harcOf_mem _ hmem).2
          let eligP : Finset V → Finset {x : V // x ∈ B} := fun r => eligB (arcOf r)
          have hslackP : ∀ Y : Finset {x : V // x ∈ B}, Y.Nonempty → Y ≠ Finset.univ →
              (ReqP.filter fun r => eligP r ⊆ Y).card ≤ 2 * Y.card - 1 := by
            intro Y hYne hYprop
            let Y' : Finset V := Y.image Subtype.val
            have hY'B : Y' ⊆ B := fun v hv => by rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
            have hY'card : Y'.card = Y.card := Finset.card_image_of_injective Y Subtype.val_injective
            have hT_sub_TY' : T ⊂ T ∪ Y' := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_union_left, fun heq => ?_⟩
              obtain ⟨y, hy⟩ := hYne
              have hyT : y.1 ∈ T := heq ▸ Finset.mem_union_right T (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
              exact (Finset.mem_sdiff.mp y.2).2 hyT
            have hTY'_sub : T ∪ Y' ⊆ S := Finset.union_subset hTS (hY'B.trans Finset.sdiff_subset)
            have hTY'_ne : T ∪ Y' ≠ S := by
              intro heq
              apply hYprop
              ext x; simp only [Finset.mem_univ, iff_true]
              have hxS : x.1 ∈ S := (Finset.mem_sdiff.mp x.2).1
              have hxTY' : x.1 ∈ T ∪ Y' := heq.symm ▸ hxS
              have hx_notT : x.1 ∉ T := (Finset.mem_sdiff.mp x.2).2
              rcases Finset.mem_image.mp ((Finset.mem_union.mp hxTY').resolve_left hx_notT) with ⟨y, hy, hyx⟩
              exact Subtype.ext hyx ▸ hy
            have hstrict := hTmax (T ∪ Y') hTY'_sub hTY'_ne hT_sub_TY'
            have hdisj_TY' : Disjoint T Y' := Finset.disjoint_of_subset_right hY'B hdisj_TB
            rw [Finset.card_union_of_disjoint hdisj_TY', hY'card] at hstrict
            -- Relate `ReqP.filter (eligP · ⊆ Y)` to `blockConfined (T ∪ Y') \ ReqT`.
            have hcard_le : (ReqP.filter fun r => eligP r ⊆ Y).card ≤
                (blockConfined D block i (T ∪ Y') \ ReqT).card := by
              have himg_eq : ((ReqP.filter fun r => eligP r ⊆ Y).image arcOf).card =
                  (ReqP.filter fun r => eligP r ⊆ Y).card :=
                Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ heq => by
                  have h1 := (harcOf_mem r₁ (Finset.mem_filter.mp hr₁).1).2
                  have h2 := (harcOf_mem r₂ (Finset.mem_filter.mp hr₂).1).2
                  rw [← h1, ← h2, heq]
              rw [← himg_eq]
              refine Finset.card_le_card fun e he => ?_
              rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩
              obtain ⟨hrP, hrY⟩ := Finset.mem_filter.mp hr
              have heB : arcOf r ∈ ReqB := (harcOf_mem r hrP).1
              obtain ⟨he_ch, he_notT⟩ := Finset.mem_sdiff.mp heB
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he_ch, fun v hv => ?_⟩, he_notT⟩
              obtain ⟨hv_in, hvS⟩ := Finset.mem_inter.mp hv
              by_cases hvT : v ∈ T
              · exact Finset.mem_union_left Y' hvT
              · have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨hvS, hvT⟩
                have hmemY : ⟨v, hvB⟩ ∈ Y := hrY (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_in⟩)
                exact Finset.mem_union_right T (Finset.mem_image.mpr ⟨⟨v, hvB⟩, hmemY, rfl⟩)
            have hsub_conf : ReqT ⊆ blockConfined D block i (T ∪ Y') := fun e he =>
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,
                (Finset.mem_filter.mp he).2.trans Finset.subset_union_left⟩
            rw [Finset.card_sdiff_of_subset hsub_conf, hTtight] at hcard_le
            omega
          have hRes := strict_excess_one_assignment
            (S := {x : V // x ∈ B}) (P := V)
            (by rw [Fintype.card_coe]; exact hB_ge2)
            (fun x => outNeighbors D x.1)
            (fun x => by rw [card_outNeighbors]; exact hdeg5 x.1 (Finset.mem_sdiff.mp x.2).1)
            ReqP
            (fun r hr => by
              obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hr
              exact hpair_card2 e he)
            eligP
            (fun r hr => heligB_ne (arcOf r) (harcOf_mem r hr).1)
            (fun r hr x hx => by
              have hx_in := (Finset.mem_filter.mp hx).2
              have heq := (harcOf_mem r hr).2
              rw [← heq]
              intro w hw
              simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx_in).1)
              · exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx_in).2))
            hReqP_card
            hslackP
          rcases hRes with ⟨assignP, hassignP_el, hassignP_le4⟩ | htri_struct
          · -- Branch A: `assignP` fits every server in `B` into `≤ 4` targets!
            have hex_keepB : ∀ (x : V) (hxB : x ∈ B), ∃ K : Finset V,
                ((Finset.univ.filter fun r : {r : Finset V // r ∈ ReqP} => assignP r = ⟨x, hxB⟩).biUnion
                  fun r => r.1) ⊆ K ∧ K ⊆ outNeighbors D x ∧ K.card = 4 := by
              intro x hxB
              refine exists_four_superset_outNeighbors (hdeg x) ?_ (hassignP_le4 ⟨x, hxB⟩)
              intro w hw
              rcases Finset.mem_biUnion.mp hw with ⟨r, hr, hwr⟩
              have hx_el : ⟨x, hxB⟩ ∈ eligP r.1 := (Finset.mem_filter.mp hr).2 ▸ hassignP_el r
              have hx_in := (Finset.mem_filter.mp hx_el).2
              rw [← (harcOf_mem r.1 r.2).2] at hwr
              simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hwr
              rcases hwr with rfl | rfl
              · exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx_in).1)
              · exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx_in).2)
            let keepB : V → Finset V := fun x =>
              if hx : x ∈ B then Classical.choose (hex_keepB x hx) else ∅
            refine hlift_TB keepB (fun x hx => by
              simp only [keepB, hx, ↓reduceDIte]; exact (Classical.choose_spec (hex_keepB x hx)).2)
              (fun e heB => ?_)
            let r' : {r : Finset V // r ∈ ReqP} := ⟨pairOf e, Finset.mem_image.mpr ⟨e, heB, rfl⟩⟩
            let p := assignP r'
            have hsub := (Classical.choose_spec (hex_keepB p.1 p.2)).1
            have hpS : p.1 ∈ S := (Finset.mem_sdiff.mp p.2).1
            refine Or.inl ⟨p.1, Finset.mem_union_right _ hpS, ?_, ?_⟩
            · simp only [p.2, ↓reduceIte, keepB, ↓reduceDIte]
              exact hsub (Finset.mem_biUnion.mpr ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
                Finset.mem_insert_self _ _⟩)
            · simp only [p.2, ↓reduceIte, keepB, ↓reduceDIte]
              exact hsub (Finset.mem_biUnion.mpr ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
          · -- Branch B: every `x ∈ B` sees triangle `Tri x ⊆ O(x)` and private pair `priv x = O(x) \ Tri x`!
            choose Tri hTri_sub hTri_card hpriv_mem hpriv_elig hInc_eq using htri_struct
            let privP : {x : V // x ∈ B} → Finset V := fun x => outNeighbors D x.1 \ Tri x
            let privArc : {x : V // x ∈ B} → V × V := fun x => arcOf (privP x)
            have hprivArc_mem : ∀ x : {x : V // x ∈ B}, privArc x ∈ ReqB :=
              fun x => (harcOf_mem (privP x) (hpriv_mem x)).1
            have hprivArc_pair : ∀ x : {x : V // x ∈ B}, pairOf (privArc x) = privP x :=
              fun x => (harcOf_mem (privP x) (hpriv_mem x)).2
            have hprivArc_elig : ∀ x : {x : V // x ∈ B}, eligB (privArc x) = {x} :=
              fun x => hpriv_elig x
            have hprivArc_inj : Function.Injective privArc := fun x₁ x₂ h => by
              have h1 : ({x₁} : Finset {x : V // x ∈ B}) = {x₂} := by
                rw [← hprivArc_elig x₁, ← hprivArc_elig x₂, h]
              exact Finset.singleton_injective h1
            let PrivSet : Finset (V × V) := Finset.univ.image privArc
            have hPrivSet_sub : PrivSet ⊆ ReqB := fun e he => by
              rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩; exact hprivArc_mem x
            have hPrivSet_card : PrivSet.card = B.card := by
              rw [Finset.card_image_of_injective _ hprivArc_inj, Finset.card_univ, Fintype.card_coe]
            let G : Finset (V × V) := ReqB \ PrivSet
            have hG_card : G.card = B.card + 1 := by
              rw [Finset.card_sdiff_of_subset hPrivSet_sub, hReqB_card, hPrivSet_card]; omega
            -- For every nonempty proper `Y ⊂ B`, at most `|Y| - 1` arcs of `G` are confined to `Y`!
            have hG_slack : ∀ Y : Finset V, Y ⊆ B → Y.Nonempty → Y ≠ B →
                (G.filter fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ B ⊆ Y).card ≤ Y.card - 1 := by
              intro Y hYB hYne hYprop
              let Ysub : Finset {x : V // x ∈ B} := Finset.univ.filter fun x => x.1 ∈ Y
              have hYsub_card : Ysub.card = Y.card := by
                refine Finset.card_bij (fun x _ => x.1)
                  (fun x hx => (Finset.mem_filter.mp hx).2)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun v hv => ⟨⟨v, hYB hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
              have hYsub_ne : Ysub.Nonempty := by
                obtain ⟨v, hv⟩ := hYne
                exact ⟨⟨v, hYB hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
              have hYsub_prop : Ysub ≠ Finset.univ := fun heq => hYprop (by
                apply Finset.Subset.antisymm hYB
                intro v hvB
                have hmem : ⟨v, hvB⟩ ∈ Ysub := heq.symm ▸ Finset.mem_univ _
                exact (Finset.mem_filter.mp hmem).2)
              have hsl := hslackP Ysub hYsub_ne hYsub_prop
              rw [hYsub_card] at hsl
              -- Both `G_Y` and `PrivSet_Y` map injectively (and disjointly!) into `ReqP.filter (eligP · ⊆ Ysub)`.
              let GY := G.filter fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ B ⊆ Y
              let PY := Ysub.image privArc
              have hdisj_GP : Disjoint GY PY := by
                rw [Finset.disjoint_left]; intro e he1 he2
                rcases Finset.mem_image.mp he2 with ⟨x, _, rfl⟩
                exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he1).1).2
                  (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
              have hsub_ReqB : GY ∪ PY ⊆ ReqB :=
                Finset.union_subset ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
                  (fun e he => by rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩; exact hprivArc_mem x)
              have hsub_img : (GY ∪ PY).image pairOf ⊆ ReqP.filter fun r => eligP r ⊆ Ysub := by
                intro r hr
                rcases Finset.mem_image.mp hr with ⟨e, he, rfl⟩
                have heB : e ∈ ReqB := hsub_ReqB he
                refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, heB, rfl⟩, ?_⟩
                dsimp only [eligP]; rw [harcOf_pair e heB]
                rcases Finset.mem_union.mp he with heG | heP
                · intro x hx
                  have hx_in := (Finset.mem_filter.mp hx).2
                  have hxY : x.1 ∈ Y := (Finset.mem_filter.mp heG).2
                    (Finset.mem_inter.mpr ⟨hx_in, x.2⟩)
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxY⟩
                · rcases Finset.mem_image.mp heP with ⟨x, hxY, rfl⟩
                  rw [hprivArc_elig x]; exact Finset.singleton_subset_iff.mpr hxY
              have hle := Finset.card_le_card hsub_img
              rw [Finset.card_image_of_injOn (hpair_inj.mono hsub_ReqB),
                Finset.card_union_of_disjoint hdisj_GP,
                Finset.card_image_of_injective _ hprivArc_inj, hYsub_card] at hle
              have hYpos : 1 ≤ Y.card := Finset.card_pos.mpr hYne
              dsimp only [GY] at hle
              omega
            -- Helper: every triangle pair `r ∈ (Tri x).powersetCard 2` yields an arc `arcOf r ∈ G`!
            have htri_in_G : ∀ (x : {x : V // x ∈ B}) (r : Finset V), r ∈ (Tri x).powersetCard 2 →
                r ∈ ReqP ∧ arcOf r ∈ G ∧ x ∈ eligB (arcOf r) := by
              intro x r hr
              have hr_inc : r ∈ ReqP.filter (fun q => x ∈ eligP q) := by
                rw [hInc_eq x]; exact Finset.mem_insert_of_mem hr
              obtain ⟨hrP, hx_el⟩ := Finset.mem_filter.mp hr_inc
              refine ⟨hrP, Finset.mem_sdiff.mpr ⟨(harcOf_mem r hrP).1, ?_⟩, hx_el⟩
              intro hpriv
              rcases Finset.mem_image.mp hpriv with ⟨y, _, hy_eq⟩
              have hxy : x = y := by
                have hmem : x ∈ ({y} : Finset {v : V // v ∈ B}) := hprivArc_elig y ▸ hy_eq ▸ hx_el
                exact Finset.mem_singleton.mp hmem
              subst hxy
              have hr_eq : r = privP x := by
                rw [← (harcOf_mem r hrP).2, ← hy_eq, hprivArc_pair x]
              obtain ⟨hsub_tri, hcard2⟩ := Finset.mem_powersetCard.mp hr
              obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < r.card)
              exact (Finset.mem_sdiff.mp (hr_eq ▸ hp)).2 (hsub_tri hp)
            -- Pick any `x₀ ∈ B` and examine the three edges on `Tri x₀`.
            have hB_pos_c : 0 < B.card := by dsimp only [B, S]; omega
            obtain ⟨x₀_v, hx₀B⟩ := Finset.card_pos.mp hB_pos_c
            let x₀ : {x : V // x ∈ B} := ⟨x₀_v, hx₀B⟩
            obtain ⟨u, v, w, huv, huw, hvw, hTri_eq⟩ := Finset.card_eq_three.mp (hTri_card x₀)
            have hadj_pair : ∀ p q : V, p ∈ Tri x₀ → q ∈ Tri x₀ → p ≠ q → D.adj p q ∨ D.adj q p := by
              intro p q hp hq hpq
              have hr : ({p, q} : Finset V) ∈ (Tri x₀).powersetCard 2 :=
                Finset.mem_powersetCard.mpr ⟨fun z hz => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl; exact hp; exact hq, Finset.card_pair hpq⟩
              have ⟨hrP, _, _⟩ := htri_in_G x₀ {p, q} hr
              have ⟨heB, he_pair⟩ := harcOf_mem {p, q} hrP
              let e₀ := arcOf {p, q}
              have he_pair' : ({e₀.1, e₀.2} : Finset V) = {p, q} := he_pair
              have harc : D.adj e₀.1 e₀.2 :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
                  (Finset.mem_sdiff.mp heB).1).1).1).2
              have h1 : e₀.1 ∈ ({p, q} : Finset V) := by rw [← he_pair']; exact Finset.mem_insert_self _ _
              have h2 : e₀.2 ∈ ({p, q} : Finset V) := by
                rw [← he_pair']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with h11 | h12 <;> rcases h2 with h21 | h22
              · exact False.elim (D.loopless p (by rw [h11, h21] at harc; exact harc))
              · left; rwa [h11, h22] at harc
              · right; rwa [h12, h21] at harc
              · exact False.elim (D.loopless q (by rw [h12, h22] at harc; exact harc))
            have h3t := oriented_three_tournament hori huv hvw huw.symm
              (hadj_pair u v (by rw [hTri_eq]; simp) (by rw [hTri_eq]; simp) huv)
              (hadj_pair v w (by rw [hTri_eq]; simp) (by rw [hTri_eq]; simp) hvw)
              (hadj_pair w u (by rw [hTri_eq]; simp) (by rw [hTri_eq]; simp) huw.symm)
            rcases h3t with ⟨a, b, c, habc_eq, htri_abc⟩ | ⟨a, b, c, habc_eq, hab_ne, hbc_ne, hca_ne, hab, hac, hbc⟩
            · -- Cyclic triangle! All 3 arcs lie in `highRequests D` -> immediate `HasDisjointDirCycles D 3`!
              exfalso; apply hnu3
              have harc_high : ∀ p q : V, p ∈ Tri x₀ → q ∈ Tri x₀ → D.adj p q → (p, q) ∈ highRequests D := by
                intro p q hp hq hpq
                have hpq_ne : p ≠ q := fun h => D.loopless p (h ▸ hpq)
                have hr : ({p, q} : Finset V) ∈ (Tri x₀).powersetCard 2 :=
                  Finset.mem_powersetCard.mpr ⟨fun z hz => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl; exact hp; exact hq, Finset.card_pair hpq_ne⟩
                have ⟨hrP, _, _⟩ := htri_in_G x₀ {p, q} hr
                have ⟨heB, he_pair⟩ := harcOf_mem {p, q} hrP
                let e₀ := arcOf {p, q}
                have he_pair' : ({e₀.1, e₀.2} : Finset V) = {p, q} := he_pair
                have harc : D.adj e₀.1 e₀.2 :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
                    (Finset.mem_sdiff.mp heB).1).1).1).2
                have h1 : e₀.1 ∈ ({p, q} : Finset V) := by rw [← he_pair']; exact Finset.mem_insert_self _ _
                have h2 : e₀.2 ∈ ({p, q} : Finset V) := by
                  rw [← he_pair']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
                have heq : e₀ = (p, q) := by
                  rcases h1 with h11 | h12 <;> rcases h2 with h21 | h22
                  · exact False.elim (D.loopless p (by rw [h11, h21] at harc; exact harc))
                  · exact Prod.ext h11 h22
                  · exact False.elim (hori p q hpq (by rwa [h12, h21] at harc))
                  · exact False.elim (D.loopless q (by rw [h12, h22] at harc; exact harc))
                have heB' : (p, q) ∈ ReqB := heq ▸ (heB : e₀ ∈ ReqB)
                exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp heB').1).1
              have haT : a ∈ Tri x₀ := by rw [hTri_eq, ← habc_eq]; simp
              have hbT : b ∈ Tri x₀ := by rw [hTri_eq, ← habc_eq]; simp
              have hcT : c ∈ Tri x₀ := by rw [hTri_eq, ← habc_eq]; simp
              exact three_cycles_of_high_dirTriangle hori hdom hdeg htri_abc
                (harc_high a b haT hbT htri_abc.2.2.2.1)
                (harc_high b c hbT hcT htri_abc.2.2.2.2.1)
                (harc_high c a hcT haT htri_abc.2.2.2.2.2)
            · -- Transitive triangle `a → b, a → c, b → c` on `Tri x₀`!
              have haT : a ∈ Tri x₀ := by rw [hTri_eq, ← habc_eq]; simp
              have hbT : b ∈ Tri x₀ := by rw [hTri_eq, ← habc_eq]; simp
              have hcT : c ∈ Tri x₀ := by rw [hTri_eq, ← habc_eq]; simp
              have hmem_G : ∀ p q : V, p ∈ Tri x₀ → q ∈ Tri x₀ → D.adj p q → (p, q) ∈ G := by
                intro p q hp hq hpq
                have hpq_ne : p ≠ q := fun h => D.loopless p (h ▸ hpq)
                have hr : ({p, q} : Finset V) ∈ (Tri x₀).powersetCard 2 :=
                  Finset.mem_powersetCard.mpr ⟨fun z hz => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl; exact hp; exact hq, Finset.card_pair hpq_ne⟩
                have ⟨hrP, hG_arc, _⟩ := htri_in_G x₀ {p, q} hr
                have ⟨heB, he_pair⟩ := harcOf_mem {p, q} hrP
                let e₀ := arcOf {p, q}
                have he_pair' : ({e₀.1, e₀.2} : Finset V) = {p, q} := he_pair
                have harc : D.adj e₀.1 e₀.2 :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
                    (Finset.mem_sdiff.mp heB).1).1).1).2
                have h1 : e₀.1 ∈ ({p, q} : Finset V) := by rw [← he_pair']; exact Finset.mem_insert_self _ _
                have h2 : e₀.2 ∈ ({p, q} : Finset V) := by
                  rw [← he_pair']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
                have heq : e₀ = (p, q) := by
                  rcases h1 with h11 | h12 <;> rcases h2 with h21 | h22
                  · exact False.elim (D.loopless p (by rw [h11, h21] at harc; exact harc))
                  · exact Prod.ext h11 h22
                  · exact False.elim (hori p q hpq (by rwa [h12, h21] at harc))
                  · exact False.elim (D.loopless q (by rw [h12, h22] at harc; exact harc))
                exact heq ▸ hG_arc
              have hab_G : (a, b) ∈ G := hmem_G a b haT hbT hab
              have hac_G : (a, c) ∈ G := hmem_G a c haT hcT hac
              have hbc_G : (b, c) ∈ G := hmem_G b c hbT hcT hbc
              -- `a ∈ P_{(b, c)} ⊆ pref m ∪ S = (pref m ∪ T) ∪ B`!
              have ha_in_bc : a ∈ inNeighbors D b ∩ inNeighbors D c :=
                Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hab, mem_inNeighbors_iff.mpr hac⟩
              have ha_prefS : a ∈ pref m ∪ S := by
                rw [← hpref_i]
                exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hbc_G).1).1).2.1 ha_in_bc
              -- Helper: given any `e_drop ∈ G`, assign `G.erase e_drop` 1-to-1 to `B` and retain `privP x ∪ e`!
              have hdrop_one : ∀ e_drop ∈ G,
                  ∃ keepB : V → Finset V,
                    (∀ x ∈ B, keepB x ⊆ outNeighbors D x ∧ (keepB x).card = 4) ∧
                    ∀ e ∈ ReqB, e ≠ e_drop → ∃ p ∈ B, e.1 ∈ keepB p ∧ e.2 ∈ keepB p := by
                intro e_drop he_drop
                let G' := G.erase e_drop
                have hG'_card : G'.card = B.card := by
                  rw [Finset.card_erase_of_mem he_drop, hG_card]; omega
                have hG'_hall : ∀ Y : Finset V, Y ⊆ B →
                    (G'.filter fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ B ⊆ Y).card ≤ Y.card := by
                  intro Y hYB
                  by_cases hYemp : Y = ∅
                  · subst hYemp
                    have h0 : (G'.filter fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ B ⊆ ∅).card = 0 := by
                      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                      intro e he
                      obtain ⟨x, hx⟩ := heligB_ne e (Finset.mem_sdiff.mp (Finset.erase_subset _ _ (Finset.mem_filter.mp he).1)).1
                      exact Finset.notMem_empty x.1 ((Finset.mem_filter.mp he).2
                        (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩))
                    rw [h0]; exact Nat.zero_le _
                  · by_cases hYB_eq : Y = B
                    · subst hYB_eq; rw [← hG'_card]; exact Finset.card_filter_le _ _
                    · have hsub : G'.filter (fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ B ⊆ Y) ⊆
                          G.filter (fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ B ⊆ Y) :=
                        Finset.filter_subset_filter _ (Finset.erase_subset _ _)
                      exact ((Finset.card_le_card hsub).trans
                        (hG_slack Y hYB (Finset.nonempty_iff_ne_empty.mpr hYemp) hYB_eq)).trans (Nat.sub_le _ _)
                obtain ⟨assignG, hassignG_el, hassignG_inj⟩ :=
                  hall_one_slot_assign (Req := G') (S := B)
                    (elig := fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ B)
                    (fun _ _ => Finset.inter_subset_right) hG'_hall
                have hex_kB : ∀ (x : V) (hxB : x ∈ B), ∃ K : Finset V,
                    privP ⟨x, hxB⟩ ⊆ K ∧
                    (∀ e : {e : V × V // e ∈ G'}, assignG e = x → e.1.1 ∈ K ∧ e.1.2 ∈ K) ∧
                    K ⊆ outNeighbors D x ∧ K.card = 4 := by
                  intro x hxB
                  let M : Finset V := privP ⟨x, hxB⟩ ∪
                    ((Finset.univ.filter fun e : {e : V × V // e ∈ G'} => assignG e = x).biUnion
                      fun e => ({e.1.1, e.1.2} : Finset V))
                  have hfilt_le1 : (Finset.univ.filter fun e : {e : V × V // e ∈ G'} => assignG e = x).card ≤ 1 := by
                    by_contra hgt1
                    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp
                      (by omega : 1 < (Finset.univ.filter fun e : {e : V × V // e ∈ G'} => assignG e = x).card)
                    exact hne (hassignG_inj ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm))
                  have hpriv_card2 : (privP ⟨x, hxB⟩).card = 2 := by
                    dsimp only [privP]
                    rw [Finset.card_sdiff_of_subset (hTri_sub ⟨x, hxB⟩), card_outNeighbors,
                      hdeg5 x (Finset.mem_sdiff.mp hxB).1, hTri_card ⟨x, hxB⟩]
                  have hM_sub : M ⊆ outNeighbors D x := by
                    refine Finset.union_subset Finset.sdiff_subset fun w hw => ?_
                    rcases Finset.mem_biUnion.mp hw with ⟨e, he, hw_p⟩
                    have hx_el : x ∈ inNeighbors D e.1.1 ∩ inNeighbors D e.1.2 ∩ B :=
                      (Finset.mem_filter.mp he).2 ▸ hassignG_el e
                    have hx_in := (Finset.mem_inter.mp hx_el).1
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_p
                    rcases hw_p with rfl | rfl
                    · exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx_in).1)
                    · exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx_in).2)
                  have hM_le4 : M.card ≤ 4 := by
                    have hbi_le : ((Finset.univ.filter fun e : {e : V × V // e ∈ G'} => assignG e = x).biUnion
                        fun e => ({e.1.1, e.1.2} : Finset V)).card ≤ 2 := by
                      calc _ ≤ ∑ e ∈ Finset.univ.filter (fun e : {e : V × V // e ∈ G'} => assignG e = x),
                              ({e.1.1, e.1.2} : Finset V).card := Finset.card_biUnion_le
                        _ ≤ ∑ _e ∈ Finset.univ.filter (fun e : {e : V × V // e ∈ G'} => assignG e = x), 2 :=
                            Finset.sum_le_sum fun _ _ => Finset.card_le_two
                        _ = 2 * (Finset.univ.filter fun e : {e : V × V // e ∈ G'} => assignG e = x).card := by
                            simp [mul_comm]
                        _ ≤ 2 := by omega
                    exact (Finset.card_union_le _ _).trans (by omega)
                  obtain ⟨K, hMK, hKO, hK4⟩ := exists_four_superset_outNeighbors (hdeg x) hM_sub hM_le4
                  refine ⟨K, Finset.subset_union_left.trans hMK, fun e hax => ?_, hKO, hK4⟩
                  have hmem : e ∈ Finset.univ.filter (fun e' : {e : V × V // e ∈ G'} => assignG e' = x) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ e, hax⟩
                  exact ⟨hMK (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, hmem, Finset.mem_insert_self _ _⟩)),
                    hMK (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, hmem,
                      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))⟩
                let keepB : V → Finset V := fun x =>
                  if hx : x ∈ B then Classical.choose (hex_kB x hx) else ∅
                refine ⟨keepB, fun x hx => by
                  simp only [keepB, hx, ↓reduceDIte]; exact (Classical.choose_spec (hex_kB x hx)).2.2,
                  fun e heB hne => ?_⟩
                by_cases hePriv : e ∈ PrivSet
                · rcases Finset.mem_image.mp hePriv with ⟨p, _, rfl⟩
                  have hspec := Classical.choose_spec (hex_kB p.1 p.2)
                  refine ⟨p.1, p.2, ?_, ?_⟩
                  · simp only [keepB, p.2, ↓reduceDIte]
                    exact hspec.1 (hprivArc_pair p ▸ Finset.mem_insert_self _ _)
                  · simp only [keepB, p.2, ↓reduceDIte]
                    exact hspec.1 (hprivArc_pair p ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                · have heG' : e ∈ G' := Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨heB, hePriv⟩⟩
                  let p := assignG ⟨e, heG'⟩
                  have hpB : p ∈ B := (Finset.mem_inter.mp (hassignG_el ⟨e, heG'⟩)).2
                  have hspec := Classical.choose_spec (hex_kB p hpB)
                  refine ⟨p, hpB, ?_, ?_⟩
                  · simp only [keepB, hpB, ↓reduceDIte]; exact (hspec.2.1 ⟨e, heG'⟩ rfl).1
                  · simp only [keepB, hpB, ↓reduceDIte]; exact (hspec.2.1 ⟨e, heG'⟩ rfl).2
              -- Split: is `a ∈ B` or is `a` already processed (`a ∉ B`)?
              by_cases haB : a ∈ B
              · -- Subcase 2 (`a ∈ B`): erase `(a, b)`, prescribe the edge `t` opposite `b` in `Tri a` at `a`!
                let a' : {x : V // x ∈ B} := ⟨a, haB⟩
                have hax₀_ne : a' ≠ x₀ := fun h => by
                  have ha_eq : a = x₀.1 := congrArg Subtype.val h
                  have hx₀a : D.adj x₀.1 a := mem_outNeighbors_iff.mp (hTri_sub x₀ haT)
                  exact D.loopless a (ha_eq.symm ▸ hx₀a)
                -- Since `a` and `x₀` both lie in `eligB (b, c)`, `{b, c}` is in `Tri a'`!
                have hbc_in_Ta : b ∈ Tri a' ∧ c ∈ Tri a' := by
                  have hbc_ReqB : (b, c) ∈ ReqB := (Finset.mem_sdiff.mp hbc_G).1
                  have hbc_ReqP : pairOf (b, c) ∈ ReqP := Finset.mem_image.mpr ⟨(b, c), hbc_ReqB, rfl⟩
                  have ha'_el : a' ∈ eligP (pairOf (b, c)) := by
                    dsimp only [eligP]; rw [harcOf_pair (b, c) hbc_ReqB]
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_in_bc⟩
                  have hmem_inc : pairOf (b, c) ∈ insert (privP a') ((Tri a').powersetCard 2) := by
                    rw [← hInc_eq a']
                    exact Finset.mem_filter.mpr ⟨hbc_ReqP, ha'_el⟩
                  have hne_priv : pairOf (b, c) ≠ privP a' := by
                    intro heq
                    have hx₀_el : x₀ ∈ eligP (pairOf (b, c)) := by
                      dsimp only [eligP]; rw [harcOf_pair (b, c) hbc_ReqB]
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr (mem_outNeighbors_iff.mp (hTri_sub x₀ hbT)),
                          mem_inNeighbors_iff.mpr (mem_outNeighbors_iff.mp (hTri_sub x₀ hcT))⟩⟩
                    rw [heq, hpriv_elig a'] at hx₀_el
                    exact hax₀_ne (Finset.mem_singleton.mp hx₀_el).symm
                  have hsub_Ta := (Finset.mem_powersetCard.mp
                    ((Finset.mem_insert.mp hmem_inc).resolve_left hne_priv)).1
                  exact ⟨hsub_Ta (Finset.mem_insert_self b _),
                    hsub_Ta (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))⟩
                -- Extract the 3rd vertex `d ∈ Tri a' \ {b, c}`!
                have hd_ex : ((Tri a').erase b |>.erase c).Nonempty := by
                  rw [← Finset.card_pos,
                    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc_ne.symm, hbc_in_Ta.2⟩),
                    Finset.card_erase_of_mem hbc_in_Ta.1, hTri_card a']; omega
                obtain ⟨d, hd⟩ := hd_ex
                obtain ⟨hdc, hdb_mem⟩ := Finset.mem_erase.mp hd
                obtain ⟨hdb, hdTa⟩ := Finset.mem_erase.mp hdb_mem
                have hcd_pow : ({c, d} : Finset V) ∈ (Tri a').powersetCard 2 :=
                  Finset.mem_powersetCard.mpr ⟨fun z hz => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl; exact hbc_in_Ta.2; exact hdTa,
                    Finset.card_pair hdc.symm⟩
                have ⟨hcd_P, ht_G, _⟩ := htri_in_G a' {c, d} hcd_pow
                let t : V × V := arcOf {c, d}
                have ht_pair : pairOf t = {c, d} := (harcOf_mem {c, d} hcd_P).2
                have hte_ne : t ≠ (a, b) := by
                  intro heq
                  have ha_in : a ∈ ({c, d} : Finset V) := by
                    rw [← ht_pair, heq]; exact Finset.mem_insert_self _ _
                  have ha_Ta : a ∈ Tri a' := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
                    rcases ha_in with rfl | rfl; exact hbc_in_Ta.2; exact hdTa
                  exact D.loopless a (mem_outNeighbors_iff.mp (hTri_sub a' ha_Ta))
                -- Assign `G'' := (G.erase (a, b)).erase t` 1-to-1 into `B.erase a` by Hall!
                let G'' : Finset (V × V) := (G.erase (a, b)).erase t
                let B' : Finset V := B.erase a
                have hG''_card : G''.card = B'.card := by
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hte_ne, ht_G⟩),
                    Finset.card_erase_of_mem hab_G, hG_card, Finset.card_erase_of_mem haB]; omega
                have hG''_hall : ∀ Y : Finset V, Y ⊆ B' →
                    (G''.filter fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ B' ⊆ Y).card ≤ Y.card := by
                  intro Y hYB'
                  by_cases hYeq : Y = B'
                  · subst hYeq; rw [← hG''_card]; exact Finset.card_filter_le _ _
                  · let Ya : Finset V := insert a Y
                    have ha_notY : a ∉ Y := fun h => (Finset.mem_erase.mp (hYB' h)).1 rfl
                    have hYa_B : Ya ⊆ B := Finset.insert_subset haB (hYB'.trans (Finset.erase_subset _ _))
                    have hYa_ne : Ya.Nonempty := ⟨a, Finset.mem_insert_self a Y⟩
                    have hYa_prop : Ya ≠ B := fun heq => hYeq (by
                      apply Finset.Subset.antisymm hYB'
                      intro v hvB'
                      obtain ⟨hva, hvB⟩ := Finset.mem_erase.mp hvB'
                      have hvYa : v ∈ Ya := by rw [heq]; exact hvB
                      exact (Finset.mem_insert.mp hvYa).resolve_left hva)
                    have hsub : G''.filter (fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ B' ⊆ Y) ⊆
                        G.filter (fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ B ⊆ Ya) := by
                      intro e he
                      obtain ⟨heG'', heY⟩ := Finset.mem_filter.mp he
                      refine Finset.mem_filter.mpr
                        ⟨Finset.erase_subset _ _ (Finset.erase_subset _ _ heG''), fun v hv => ?_⟩
                      obtain ⟨hv_in, hvB⟩ := Finset.mem_inter.mp hv
                      by_cases hva : v = a
                      · exact hva ▸ Finset.mem_insert_self a Y
                      · exact Finset.mem_insert_of_mem (heY (Finset.mem_inter.mpr ⟨hv_in,
                          Finset.mem_erase.mpr ⟨hva, hvB⟩⟩))
                    have hle := (Finset.card_le_card hsub).trans (hG_slack Ya hYa_B hYa_ne hYa_prop)
                    rw [Finset.card_insert_of_notMem ha_notY] at hle
                    omega
                obtain ⟨assignG, hassignG_el, hassignG_inj⟩ :=
                  hall_one_slot_assign (Req := G'') (S := B')
                    (elig := fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ B')
                    (fun _ _ => Finset.inter_subset_right) hG''_hall
                -- At `a`: keep `privP a' ∪ {c, d}` (size 4, excludes `b` -> deletes arc `(a, b)`!).
                let keepA : Finset V := privP a' ∪ {c, d}
                have hkeepA_sub : keepA ⊆ outNeighbors D a :=
                  Finset.union_subset Finset.sdiff_subset fun z hz => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl
                    · exact hTri_sub a' hbc_in_Ta.2
                    · exact hTri_sub a' hdTa
                have hkeepA_card : keepA.card = 4 := by
                  have hdisj_cd : Disjoint (privP a') {c, d} := by
                    rw [Finset.disjoint_left]; intro z hz1 hz2
                    have hz_notTa := (Finset.mem_sdiff.mp hz1).2
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
                    rcases hz2 with rfl | rfl; exact hz_notTa hbc_in_Ta.2; exact hz_notTa hdTa
                  have hpriv_card2 : (privP a').card = 2 := by
                    dsimp only [privP]
                    rw [Finset.card_sdiff_of_subset (hTri_sub a'), card_outNeighbors,
                      hdeg5 a (Finset.mem_sdiff.mp haB).1, hTri_card a']
                  rw [Finset.card_union_of_disjoint hdisj_cd, hpriv_card2, Finset.card_pair hdc.symm]
                have hb_not_keepA : b ∉ keepA := by
                  intro hb
                  rcases Finset.mem_union.mp hb with hb1 | hb2
                  · exact (Finset.mem_sdiff.mp hb1).2 hbc_in_Ta.1
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb2
                    rcases hb2 with rfl | rfl
                    · exact hbc_ne rfl
                    · exact hdb rfl
                -- At `x ∈ B'`: keep `privP x` plus its assigned arc (at most 1) from `G''`, filled to 4.
                have hex_kB' : ∀ (x : V) (hxB' : x ∈ B'), ∃ K : Finset V,
                    privP ⟨x, (Finset.mem_erase.mp hxB').2⟩ ⊆ K ∧
                    (∀ e : {e : V × V // e ∈ G''}, assignG e = x → e.1.1 ∈ K ∧ e.1.2 ∈ K) ∧
                    K ⊆ outNeighbors D x ∧ K.card = 4 := by
                  intro x hxB'
                  have hxB : x ∈ B := (Finset.mem_erase.mp hxB').2
                  let M : Finset V := privP ⟨x, hxB⟩ ∪
                    ((Finset.univ.filter fun e : {e : V × V // e ∈ G''} => assignG e = x).biUnion
                      fun e => ({e.1.1, e.1.2} : Finset V))
                  have hfilt_le1 : (Finset.univ.filter fun e : {e : V × V // e ∈ G''} => assignG e = x).card ≤ 1 := by
                    by_contra hgt1
                    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp
                      (by omega : 1 < (Finset.univ.filter fun e : {e : V × V // e ∈ G''} => assignG e = x).card)
                    exact hne (hassignG_inj ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm))
                  have hpriv_card2 : (privP ⟨x, hxB⟩).card = 2 := by
                    dsimp only [privP]
                    rw [Finset.card_sdiff_of_subset (hTri_sub ⟨x, hxB⟩), card_outNeighbors,
                      hdeg5 x (Finset.mem_sdiff.mp hxB).1, hTri_card ⟨x, hxB⟩]
                  have hM_sub : M ⊆ outNeighbors D x := by
                    refine Finset.union_subset Finset.sdiff_subset fun w hw => ?_
                    rcases Finset.mem_biUnion.mp hw with ⟨e, he, hw_p⟩
                    have hx_el : x ∈ inNeighbors D e.1.1 ∩ inNeighbors D e.1.2 ∩ B' :=
                      (Finset.mem_filter.mp he).2 ▸ hassignG_el e
                    have hx_in := (Finset.mem_inter.mp hx_el).1
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_p
                    rcases hw_p with rfl | rfl
                    · exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx_in).1)
                    · exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx_in).2)
                  have hM_le4 : M.card ≤ 4 := by
                    have hbi_le : ((Finset.univ.filter fun e : {e : V × V // e ∈ G''} => assignG e = x).biUnion
                        fun e => ({e.1.1, e.1.2} : Finset V)).card ≤ 2 := by
                      calc _ ≤ ∑ e ∈ Finset.univ.filter (fun e : {e : V × V // e ∈ G''} => assignG e = x),
                              ({e.1.1, e.1.2} : Finset V).card := Finset.card_biUnion_le
                        _ ≤ ∑ _e ∈ Finset.univ.filter (fun e : {e : V × V // e ∈ G''} => assignG e = x), 2 :=
                            Finset.sum_le_sum fun _ _ => Finset.card_le_two
                        _ = 2 * (Finset.univ.filter fun e : {e : V × V // e ∈ G''} => assignG e = x).card := by
                            simp [mul_comm]
                        _ ≤ 2 := by omega
                    exact (Finset.card_union_le _ _).trans (by omega)
                  obtain ⟨K, hMK, hKO, hK4⟩ := exists_four_superset_outNeighbors (hdeg x) hM_sub hM_le4
                  refine ⟨K, Finset.subset_union_left.trans hMK, fun e hax => ?_, hKO, hK4⟩
                  have hmem : e ∈ Finset.univ.filter (fun e' : {e : V × V // e ∈ G''} => assignG e' = x) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ e, hax⟩
                  exact ⟨hMK (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, hmem, Finset.mem_insert_self _ _⟩)),
                    hMK (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, hmem,
                      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))⟩
                let keepB : V → Finset V := fun x =>
                  if x = a then keepA
                  else if hx : x ∈ B' then Classical.choose (hex_kB' x hx) else ∅
                refine hlift_TB keepB (fun x hxB => ?_) (fun e heB => ?_)
                · by_cases hxa : x = a
                  · subst hxa; simp only [keepB, ↓reduceIte]; exact ⟨hkeepA_sub, hkeepA_card⟩
                  · have hxB' : x ∈ B' := Finset.mem_erase.mpr ⟨hxa, hxB⟩
                    simp only [keepB, hxa, ↓reduceIte, hxB', ↓reduceDIte]
                    exact (Classical.choose_spec (hex_kB' x hxB')).2.2
                · by_cases he_ab : e = (a, b)
                  · subst he_ab
                    refine Or.inr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp haB).1, ?_⟩
                    simp only [haB, ↓reduceIte, keepB]; exact hb_not_keepA
                  · by_cases he_t : e = t
                    · subst he_t
                      refine Or.inl ⟨a, Finset.mem_union_right _ (Finset.mem_sdiff.mp haB).1, ?_, ?_⟩
                      · simp only [haB, ↓reduceIte, keepB]
                        exact Finset.mem_union_right _ (ht_pair ▸ Finset.mem_insert_self _ _)
                      · simp only [haB, ↓reduceIte, keepB]
                        exact Finset.mem_union_right _ (ht_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                    · by_cases hePriv : e ∈ PrivSet
                      · rcases Finset.mem_image.mp hePriv with ⟨p, _, rfl⟩
                        have hpS : p.1 ∈ S := (Finset.mem_sdiff.mp p.2).1
                        by_cases hpa : p.1 = a
                        · have hp_eq : p = a' := Subtype.ext hpa
                          subst hp_eq
                          refine Or.inl ⟨a, Finset.mem_union_right _ hpS, ?_, ?_⟩
                          · simp only [haB, ↓reduceIte, keepB]
                            exact Finset.mem_union_left _ (hprivArc_pair a' ▸ Finset.mem_insert_self _ _)
                          · simp only [haB, ↓reduceIte, keepB]
                            exact Finset.mem_union_left _
                              (hprivArc_pair a' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                        · have hpB' : p.1 ∈ B' := Finset.mem_erase.mpr ⟨hpa, p.2⟩
                          have hspec := Classical.choose_spec (hex_kB' p.1 hpB')
                          refine Or.inl ⟨p.1, Finset.mem_union_right _ hpS, ?_, ?_⟩
                          · simp only [p.2, ↓reduceIte, keepB, hpa, hpB', ↓reduceDIte]
                            exact hspec.1 (hprivArc_pair p ▸ Finset.mem_insert_self _ _)
                          · simp only [p.2, ↓reduceIte, keepB, hpa, hpB', ↓reduceDIte]
                            exact hspec.1 (hprivArc_pair p ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                      · have heG'' : e ∈ G'' :=
                          Finset.mem_erase.mpr ⟨he_t, Finset.mem_erase.mpr ⟨he_ab, Finset.mem_sdiff.mpr ⟨heB, hePriv⟩⟩⟩
                        let p := assignG ⟨e, heG''⟩
                        have hpB' : p ∈ B' := (Finset.mem_inter.mp (hassignG_el ⟨e, heG''⟩)).2
                        obtain ⟨hpa, hpB⟩ := Finset.mem_erase.mp hpB'
                        have hpS : p ∈ S := (Finset.mem_sdiff.mp hpB).1
                        have hspec := Classical.choose_spec (hex_kB' p hpB')
                        refine Or.inl ⟨p, Finset.mem_union_right _ hpS, ?_, ?_⟩
                        · simp only [hpB, ↓reduceIte, keepB, hpa, hpB', ↓reduceDIte]
                          exact (hspec.2.1 ⟨e, heG''⟩ rfl).1
                        · simp only [hpB, ↓reduceIte, keepB, hpa, hpB', ↓reduceDIte]
                          exact (hspec.2.1 ⟨e, heG''⟩ rfl).2
              · -- Subcase 1 (`a ∉ B`): `a` is already processed (`a ∈ pref m ∪ T`) with fixed retained set `Ka`!
                let Ka : Finset V := if a ∈ T then keepT a else keep a
                by_cases hbK : b ∈ Ka
                · by_cases hcK : c ∈ Ka
                  · -- `a` already retains both `b` and `c` -> drop `(b, c)` from `G`!
                    obtain ⟨keepB, hB_ok, hB_cov⟩ := hdrop_one (b, c) hbc_G
                    refine hlift_TB keepB hB_ok fun e heB => ?_
                    by_cases he_bc : e = (b, c)
                    · subst he_bc
                      refine Or.inl ⟨a, ha_prefS, ?_, ?_⟩
                      · simpa [haB, Ka] using hbK
                      · simpa [haB, Ka] using hcK
                    · obtain ⟨p, hpB, h1, h2⟩ := hB_cov e heB he_bc
                      exact Or.inl ⟨p, Finset.mem_union_right _ (Finset.mem_sdiff.mp hpB).1,
                        by simpa [hpB] using h1, by simpa [hpB] using h2⟩
                  · -- `a` deleted `(a, c)` -> drop `(a, c)` from `G`!
                    obtain ⟨keepB, hB_ok, hB_cov⟩ := hdrop_one (a, c) hac_G
                    refine hlift_TB keepB hB_ok fun e heB => ?_
                    by_cases he_ac : e = (a, c)
                    · subst he_ac
                      exact Or.inr ⟨ha_prefS, by simpa [haB, Ka] using hcK⟩
                    · obtain ⟨p, hpB, h1, h2⟩ := hB_cov e heB he_ac
                      exact Or.inl ⟨p, Finset.mem_union_right _ (Finset.mem_sdiff.mp hpB).1,
                        by simpa [hpB] using h1, by simpa [hpB] using h2⟩
                · -- `a` deleted `(a, b)` -> drop `(a, b)` from `G`!
                  obtain ⟨keepB, hB_ok, hB_cov⟩ := hdrop_one (a, b) hab_G
                  refine hlift_TB keepB hB_ok fun e heB => ?_
                  by_cases he_ab : e = (a, b)
                  · subst he_ab
                    exact Or.inr ⟨ha_prefS, by simpa [haB, Ka] using hbK⟩
                  · obtain ⟨p, hpB, h1, h2⟩ := hB_cov e heB he_ab
                    exact Or.inl ⟨p, Finset.mem_union_right _ (Finset.mem_sdiff.mp hpB).1,
                      by simpa [hpB] using h1, by simpa [hpB] using h2⟩
        · -- `ReqB` spans at most `4` endpoints! Since `B` is nonempty (because `T ≠ S`), every
          -- `e ∈ ReqB` has an eligible server in `B`; if `|B| = 1`, that single server covers all `ReqB` in `≤ 4`!
          -- Wait: if `|B| ≥ 2` it was already handled, so `|B| = 1` (since `T ⊂ S` implies `1 ≤ |B|`).
          have hB_pos : 1 ≤ B.card := by
            have hBcard : B.card = S.card - T.card := Finset.card_sdiff_of_subset hTS
            have hlt : T.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hTne⟩)
            omega
          by_cases hB1 : B.card = 1
          · obtain ⟨x₀, hBeq⟩ := Finset.card_eq_one.mp hB1
            have hx₀B : x₀ ∈ B := hBeq ▸ Finset.mem_singleton_self x₀
            have hx₀S : x₀ ∈ S := (Finset.mem_sdiff.mp hx₀B).1
            let M : Finset V := ReqB.biUnion fun e => ({e.1, e.2} : Finset V)
            have hM_sub : M ⊆ outNeighbors D x₀ := by
              intro w hw
              rcases Finset.mem_biUnion.mp hw with ⟨e, heB, hwp⟩
              obtain ⟨he_ch, he_notT⟩ := Finset.mem_sdiff.mp heB
              have hnsub : ¬ (inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ S ⊆ T) := fun h =>
                he_notT (Finset.mem_filter.mpr ⟨he_ch, h⟩)
              rw [Finset.not_subset] at hnsub
              obtain ⟨x, hx, hxT⟩ := hnsub
              obtain ⟨hx_in, hxS⟩ := Finset.mem_inter.mp hx
              have hxx₀ : x = x₀ := Finset.mem_singleton.mp (hBeq ▸ Finset.mem_sdiff.mpr ⟨hxS, hxT⟩)
              subst hxx₀
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwp
              rcases hwp with rfl | rfl
              · exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx_in).1)
              · exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx_in).2)
            obtain ⟨K, hMK, hKO, hK4⟩ := exists_four_superset_outNeighbors (hdeg x₀) hM_sub hEnd4
            refine hlift_TB (fun _ => K) (fun x hxB => by
              have hxx₀ : x = x₀ := Finset.mem_singleton.mp (hBeq ▸ hxB)
              subst hxx₀; exact ⟨hKO, hK4⟩) (fun e heB => ?_)
            refine Or.inl ⟨x₀, Finset.mem_union_right _ hx₀S, ?_, ?_⟩
            · simp only [hx₀B, ↓reduceIte]
              exact hMK (Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_insert_self _ _⟩)
            · simp only [hx₀B, ↓reduceIte]
              exact hMK (Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
          · -- Even if `|B| ≥ 2` and `hEnd4` holds, every `e ∈ ReqB` has an eligible `x ∈ B` and `|M| ≤ 4`,
            -- so every `x ∈ B` can keep `M ∩ O(x)` (`≤ 4`) filled to `4`, covering every `e ∈ ReqB`!
            let M : Finset V := ReqB.biUnion fun e => ({e.1, e.2} : Finset V)
            have hex_kB : ∀ x : V, x ∈ B → ∃ K : Finset V,
                M ∩ outNeighbors D x ⊆ K ∧ K ⊆ outNeighbors D x ∧ K.card = 4 := fun x _ =>
              exists_four_superset_outNeighbors (hdeg x) Finset.inter_subset_right
                ((Finset.card_le_card Finset.inter_subset_left).trans hEnd4)
            let keepB : V → Finset V := fun x =>
              if hx : x ∈ B then Classical.choose (hex_kB x hx) else ∅
            refine hlift_TB keepB (fun x hxB => by
              simp only [keepB, hxB, ↓reduceDIte]; exact (Classical.choose_spec (hex_kB x hxB)).2)
              (fun e heB => ?_)
            obtain ⟨he_ch, he_notT⟩ := Finset.mem_sdiff.mp heB
            have hnsub : ¬ (inNeighbors D e.1 ∩ inNeighbors D e.2 ∩ S ⊆ T) := fun h =>
              he_notT (Finset.mem_filter.mpr ⟨he_ch, h⟩)
            rw [Finset.not_subset] at hnsub
            obtain ⟨p, hp, hpT⟩ := hnsub
            obtain ⟨hp_in, hpS⟩ := Finset.mem_inter.mp hp
            have hpB : p ∈ B := Finset.mem_sdiff.mpr ⟨hpS, hpT⟩
            have hsub := (Classical.choose_spec (hex_kB p hpB)).1
            refine Or.inl ⟨p, Finset.mem_union_right _ hpS, ?_, ?_⟩
            · simp only [hpB, ↓reduceIte, keepB, ↓reduceDIte]
              exact hsub (Finset.mem_inter.mpr
                ⟨Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_insert_self _ _⟩,
                 mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hp_in).1)⟩)
            · simp only [hpB, ↓reduceIte, keepB, ↓reduceDIte]
              exact hsub (Finset.mem_inter.mpr
                ⟨Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩,
                 mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hp_in).2)⟩)
  -- Apply the induction at `m = k`: `pref k = highVerts D`!
  obtain ⟨keep, hkeep_ok, hkeep_sat⟩ := hstep_ind k le_rfl
  have hpref_k : pref k = highVerts D := by
    rw [← hcov]; ext v
    simp only [pref, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact exists_congr fun j => ⟨fun ⟨_, h⟩ => h, fun h => ⟨j.2, h⟩⟩
  -- Build the `4`-out-regular spanning subdigraph `D'` keeping `keep v` on `highVerts D` and all exits on lows!
  let keepAll : V → Finset V := fun v => if v ∈ highVerts D then keep v else outNeighbors D v
  have hkeepAll_sub : ∀ v : V, keepAll v ⊆ outNeighbors D v := fun v => by
    dsimp only [keepAll]; split_ifs with hv
    · exact (hkeep_ok v (hpref_k.symm ▸ hv)).1
    · exact Finset.Subset.refl _
  have hkeepAll_card : ∀ v : V, (keepAll v).card = 4 := fun v => by
    dsimp only [keepAll]; split_ifs with hv
    · exact (hkeep_ok v (hpref_k.symm ▸ hv)).2
    · have h4 := hdeg v
      have hle4 : outDeg D v ≤ 4 := by
        by_contra hgt; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
      rw [card_outNeighbors]; omega
  let D' : Digraph V :=
    { adj := fun u v => v ∈ keepAll u
      loopless := fun u hu => D.loopless u (mem_outNeighbors_iff.mp (hkeepAll_sub u hu)) }
  have hsubD : ∀ u v : V, D'.adj u v → D.adj u v := fun u v huv =>
    mem_outNeighbors_iff.mp (hkeepAll_sub u huv)
  have hori' : IsOriented D' := fun u v huv hvu => hori u v (hsubD u v huv) (hsubD v u hvu)
  have hreg' : ∀ v : V, outDeg D' v = 4 := fun v => by
    have heq : outNeighbors D' v = keepAll v := by ext w; simp [outNeighbors, D']
    rw [← card_outNeighbors, heq, hkeepAll_card v]
  have hdom' : IsArcDominated D' := by
    intro u v huv'
    have huv : D.adj u v := hsubD u v huv'
    have harc : (u, v) ∈ arcFinset D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
    by_cases hreq : (u, v) ∈ highRequests D
    · -- `(u, v)` is charged to its last block `i₀ = max {j | (P_e ∩ block j).Nonempty}`!
      let hits : Finset (Fin k) :=
        Finset.univ.filter fun j : Fin k => (inNeighbors D u ∩ inNeighbors D v ∩ block j).Nonempty
      have hhits_ne : hits.Nonempty := by
        obtain ⟨p, hpu, hpv⟩ := hdom u v huv
        have hpF : p ∈ highVerts D := (Finset.mem_filter.mp hreq).2
          (Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hpu, mem_inNeighbors_iff.mpr hpv⟩)
        rw [← hcov] at hpF
        rcases Finset.mem_biUnion.mp hpF with ⟨j, _, hpj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          ⟨p, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
            ⟨mem_inNeighbors_iff.mpr hpu, mem_inNeighbors_iff.mpr hpv⟩, hpj⟩⟩⟩⟩
      obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image hits (fun j => j.1) hhits_ne
      have hch : (u, v) ∈ blockCharged D block i₀ := by
        refine Finset.mem_filter.mpr ⟨hreq, fun p hp => ?_, (Finset.mem_filter.mp hi₀_mem).2⟩
        have hpF : p ∈ highVerts D := (Finset.mem_filter.mp hreq).2 hp
        rw [← hcov] at hpF
        rcases Finset.mem_biUnion.mp hpF with ⟨j, _, hpj⟩
        have hj_hit : j ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          ⟨p, Finset.mem_inter.mpr ⟨hp, hpj⟩⟩⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi₀_max j hj_hit⟩, hpj⟩
      rcases hkeep_sat i₀ i₀.2 (u, v) hch with ⟨p, hp, h1, h2⟩ | ⟨hu_p, hv_not⟩
      · have hpF : p ∈ highVerts D := hpref_k ▸ hp
        exact ⟨p, by simp only [D', keepAll, hpF, ↓reduceIte]; exact h1,
          by simp only [D', keepAll, hpF, ↓reduceIte]; exact h2⟩
      · exfalso
        have huF : u ∈ highVerts D := hpref_k ▸ hu_p
        have hv_in : v ∈ keep u := by simpa [D', keepAll, huF] using huv'
        exact hv_not hv_in
    · -- `(u, v)` has a low parent `p ∉ highVerts D`, which retains ALL its exits in `D'`!
      have hnsub : ¬ (inNeighbors D u ∩ inNeighbors D v ⊆ highVerts D) := fun h =>
        hreq (Finset.mem_filter.mpr ⟨harc, h⟩)
      rw [Finset.not_subset] at hnsub
      obtain ⟨p, hp_in, hp_notF⟩ := hnsub
      rcases Finset.mem_inter.mp hp_in with ⟨hpu, hpv⟩
      refine ⟨p, ?_, ?_⟩
      · simp only [D', keepAll, hp_notF, ↓reduceIte]; exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp hpu)
      · simp only [D', keepAll, hp_notF, ↓reduceIte]; exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp hpv)
  have h3' := three_disjoint_cycles_of_four_outRegular_arcDominated hori' hdom' hreg'
  obtain ⟨cs, hcyc, hcd⟩ := h3'
  refine hnu3 ⟨cs, fun j => ?_, hcd⟩
  obtain ⟨hne, hnd, hw, hcl⟩ := hcyc j
  exact ⟨hne, hnd, isDirWalk_mono hsubD hw, hsubD _ _ hcl⟩

/-- **Unit-Excess Two-Block Consequence:**
If a finite nonempty arc-dominated orientation with `δ⁺ ≥ 4` has global request excess at most `1`
(`|E(S)| ≤ 2 |S| + 1` for all `S ⊆ F`) and some minimal violating block `S₀ ⊆ F` consists of `5`-exit
vertices and satisfies the unit-excess block test (`IsRepairableBlock` on the 2-block partition
`[S₀, F \ S₀]`), then `HasDisjointDirCycles D 3`. -/
theorem three_cycles_of_unit_excess_first_block [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (hdeg : ∀ v : V, 4 ≤ outDeg D v)
    (hexcess1 : ∀ S : Finset V, S ⊆ highVerts D →
      ((highRequests D).filter fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ⊆ S).card ≤ 2 * S.card + 1)
    {S₀ : Finset V} (hS₀F : S₀ ⊆ highVerts D)
    (hS₀_deg5 : ∀ x ∈ S₀, outDeg D x = 5)
    (hS₀_eq : ((highRequests D).filter fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ⊆ S₀).card =
      2 * S₀.card + 1)
    (hS₀_min : ∀ Y : Finset V, Y ⊆ S₀ → Y ≠ S₀ →
      ((highRequests D).filter fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ⊆ Y).card ≤ 2 * Y.card)
    (hS₀_tight : ∃ T : Finset V, T ⊆ S₀ ∧ T ≠ S₀ ∧
      ((highRequests D).filter fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ⊆ T).card = 2 * T.card ∧
      (∀ T' : Finset V, T' ⊆ S₀ → T' ≠ S₀ → T ⊂ T' →
        ((highRequests D).filter fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ⊆ T').card < 2 * T'.card) ∧
      (2 ≤ (S₀ \ T).card ∨
        ((((highRequests D).filter fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ⊆ S₀) \
          ((highRequests D).filter fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ⊆ T)).biUnion
          (fun e => ({e.1, e.2} : Finset V))).card ≤ 4)) :
    HasDisjointDirCycles D 3 := by
  let block : Fin 2 → Finset V := ![S₀, highVerts D \ S₀]
  have hdisj : ∀ i j : Fin 2, i ≠ j → Disjoint (block i) (block j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact Finset.disjoint_sdiff
    · exact Finset.disjoint_sdiff.symm
    · exact (hij rfl).elim
  have hcov : Finset.univ.biUnion block = highVerts D := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two, block,
      Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_sdiff]
    by_cases hv : v ∈ S₀
    · simp [hv, hS₀F hv]
    · simp [hv]
  have hpref0 : prefixBlocks block 0 = S₀ := by
    ext v
    simp only [prefixBlocks, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hv⟩
      have h0 : j = 0 := Fin.ext (by omega)
      subst h0; exact hv
    · intro hv; exact ⟨0, le_rfl, hv⟩
  have hpref1 : prefixBlocks block 1 = highVerts D := by
    rw [← hcov]; ext v
    simp only [prefixBlocks, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact exists_congr fun j => ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
  have hch0 : blockCharged D block 0 =
      (highRequests D).filter fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ⊆ S₀ := by
    ext e
    simp only [blockCharged, hpref0, block, Matrix.cons_val_zero, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, ?_⟩
      have harc : D.adj e.1 e.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      obtain ⟨p, hpu, hpv⟩ := hdom e.1 e.2 harc
      have hp : p ∈ inNeighbors D e.1 ∩ inNeighbors D e.2 :=
        Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hpu, mem_inNeighbors_iff.mpr hpv⟩
      exact ⟨p, Finset.mem_inter.mpr ⟨hp, h2 hp⟩⟩
  have hconf0 : ∀ Y : Finset V, Y ⊆ S₀ →
      blockConfined D block 0 Y =
      (highRequests D).filter fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ⊆ Y := by
    intro Y hYS₀
    ext e
    simp only [blockConfined, hch0, block, Matrix.cons_val_zero, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun p hp => h3 (Finset.mem_inter.mpr ⟨hp, h2 hp⟩)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.trans hYS₀⟩, fun p hp => h2 (Finset.mem_inter.mp hp).1⟩
  refine three_cycles_of_ordered_excess_blocks hori hdom hdeg block hdisj hcov fun i => ?_
  fin_cases i
  · change IsRepairableBlock D block 0
    right
    refine ⟨hS₀_deg5, by rw [hch0]; exact hS₀_eq,
      fun Y hY hne => by rw [hconf0 Y hY]; exact hS₀_min Y hY hne, ?_⟩
    obtain ⟨T, hTS, hTne, hTt, hTm, hTc⟩ := hS₀_tight
    refine ⟨T, hTS, hTne, by rw [hconf0 T hTS]; exact hTt,
      fun T' hT' hT'ne hlt => by rw [hconf0 T' hT']; exact hTm T' hT' hT'ne hlt, ?_⟩
    simpa only [block, Matrix.cons_val_zero, hch0, hconf0 T hTS] using hTc
  · change IsRepairableBlock D block 1
    left
    intro Y hY
    have hY_disj : Disjoint S₀ Y := Finset.disjoint_of_subset_right hY Finset.disjoint_sdiff
    have hSY_sub : S₀ ∪ Y ⊆ highVerts D := Finset.union_subset hS₀F (hY.trans Finset.sdiff_subset)
    have hub := hexcess1 (S₀ ∪ Y) hSY_sub
    rw [Finset.card_union_of_disjoint hY_disj] at hub
    let E0 := (highRequests D).filter fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ⊆ S₀
    let E1 := blockConfined D block 1 Y
    have hdisj_E : Disjoint E0 E1 := by
      rw [Finset.disjoint_left]; intro e he0 he1
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp he1).1).2.2
      obtain ⟨hp_in, hp1⟩ := Finset.mem_inter.mp hp
      have hp0 : p ∈ S₀ := (Finset.mem_filter.mp he0).2 hp_in
      exact (Finset.mem_sdiff.mp hp1).2 hp0
    have hsub_E : E0 ∪ E1 ⊆ (highRequests D).filter fun e => inNeighbors D e.1 ∩ inNeighbors D e.2 ⊆ S₀ ∪ Y := by
      intro e he
      rcases Finset.mem_union.mp he with he0 | he1
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he0).1,
          (Finset.mem_filter.mp he0).2.trans Finset.subset_union_left⟩
      · obtain ⟨he_ch, heY⟩ := Finset.mem_filter.mp he1
        obtain ⟨he_req, he_p1, _⟩ := Finset.mem_filter.mp he_ch
        refine Finset.mem_filter.mpr ⟨he_req, fun p hp => ?_⟩
        by_cases hp0 : p ∈ S₀
        · exact Finset.mem_union_left Y hp0
        · have hpF : p ∈ highVerts D := hpref1 ▸ he_p1 hp
          exact Finset.mem_union_right S₀ (heY (Finset.mem_inter.mpr ⟨hp, Finset.mem_sdiff.mpr ⟨hpF, hp0⟩⟩))
    have hle := Finset.card_le_card hsub_E
    rw [Finset.card_union_of_disjoint hdisj_E, hS₀_eq] at hle
    dsimp only [E1] at hle
    omega

end OrderedBlockRepair

/-! ## Section 2: Explicit Order-`10` and Order-`12` Sharpness Obstructions -/

section SharpnessWitnesses

/-- Generic pure-`Nat` BFS reachability checker on `Fin n` avoiding two excluded vertices `s₁, s₂`,
using strictly GMP `Nat` arithmetic (zero bitwise ops). -/
private def bfsReachAvoid (n : ℕ) (adjB : ℕ → ℕ → Bool) (s₁ s₂ src dst : ℕ) : Bool :=
  let rec go : ℕ → List ℕ → Bool
    | 0, visited => visited.contains dst
    | fuel + 1, visited =>
      if visited.contains dst then true
      else
        let nxt := (List.range n).filter fun v =>
          !(v == s₁) && !(v == s₂) && (visited.contains v || visited.any fun u => adjB u v)
        go fuel nxt
  go n [src]

private lemma bfsReachAvoid_sound {n : ℕ} {D : Digraph (Fin n)}
    (adjB : ℕ → ℕ → Bool)
    (hadj : ∀ u v : Fin n, adjB u.1 v.1 = true → D.adj u v)
    {s₁ s₂ : Fin n} {src dst : Fin n}
    (hsrc_ne : src ≠ s₁ ∧ src ≠ s₂)
    (hok : bfsReachAvoid n adjB s₁.1 s₂.1 src.1 dst.1 = true) :
    (D.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin n)))).Reaches
      ⟨src, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hsrc_ne.1, hsrc_ne.2]⟩⟩
      ⟨dst, by
        -- Prove soundness of `go` carrying the invariant that every `x ∈ visited` is in `S` and reachable.
        have hgo : ∀ (fuel : ℕ) (visited : List ℕ),
            (∀ x ∈ visited, ∃ hx : x < n,
              ∃ hS : (⟨x, hx⟩ : Fin n) ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin n)),
                (D.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin n)))).Reaches
                  ⟨src, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hsrc_ne.1, hsrc_ne.2]⟩⟩
                  ⟨⟨x, hx⟩, hS⟩) →
            bfsReachAvoid.go n adjB s₁.1 s₂.1 dst.1 fuel visited = true →
            ∃ hS : dst ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin n)),
              (D.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin n)))).Reaches
                ⟨src, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hsrc_ne.1, hsrc_ne.2]⟩⟩
                ⟨dst, hS⟩ := by
          intro fuel
          induction fuel with
          | zero =>
            intro visited hinv htrue
            have hmem : dst.1 ∈ visited := List.contains_iff_mem.mp (by simpa [bfsReachAvoid.go] using htrue)
            obtain ⟨hx, hS, hreach⟩ := hinv dst.1 hmem
            exact ⟨hS, hreach⟩
          | succ fuel ih =>
            intro visited hinv htrue
            dsimp only [bfsReachAvoid.go] at htrue
            by_cases hcont : visited.contains dst.1 = true
            · have hmem : dst.1 ∈ visited := List.contains_iff_mem.mp hcont
              obtain ⟨hx, hS, hreach⟩ := hinv dst.1 hmem
              exact ⟨hS, hreach⟩
            · simp only [hcont, Bool.false_eq_true, ↓reduceIte] at htrue
              refine ih _ (fun v hv => ?_) htrue
              obtain ⟨hv_rng, hv_cond⟩ := List.mem_filter.mp hv
              have hvn : v < n := List.mem_range.mp hv_rng
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Bool.or_eq_true] at hv_cond
              obtain ⟨⟨hv1, hv2⟩, hv_old | hv_step⟩ := hv_cond
              · exact hinv v (List.contains_iff_mem.mp hv_old)
              · obtain ⟨u, hu_vis, huv⟩ := List.any_eq_true.mp hv_step
                obtain ⟨hun, huS, hreach_u⟩ := hinv u hu_vis
                have hvS : (⟨v, hvn⟩ : Fin n) ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin n)) :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun h => hv1 (congrArg Fin.val h), fun h => hv2 (congrArg Fin.val h)⟩⟩
                exact ⟨hvn, hvS, hreach_u.tail (hadj ⟨u, hun⟩ ⟨v, hvn⟩ huv)⟩
        exact (hgo n [src.1] (fun x hx => by
          rcases List.mem_singleton.mp hx with rfl
          exact ⟨src.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hsrc_ne.1, hsrc_ne.2]⟩,
            Relation.ReflTransGen.refl⟩) hok).1⟩ := by
  have hgo : ∀ (fuel : ℕ) (visited : List ℕ),
      (∀ x ∈ visited, ∃ hx : x < n,
        ∃ hS : (⟨x, hx⟩ : Fin n) ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin n)),
          (D.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin n)))).Reaches
            ⟨src, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hsrc_ne.1, hsrc_ne.2]⟩⟩
            ⟨⟨x, hx⟩, hS⟩) →
      bfsReachAvoid.go n adjB s₁.1 s₂.1 dst.1 fuel visited = true →
      ∃ hS : dst ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin n)),
        (D.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin n)))).Reaches
          ⟨src, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hsrc_ne.1, hsrc_ne.2]⟩⟩
          ⟨dst, hS⟩ := by
    intro fuel
    induction fuel with
    | zero =>
      intro visited hinv htrue
      have hmem : dst.1 ∈ visited := List.contains_iff_mem.mp (by simpa [bfsReachAvoid.go] using htrue)
      obtain ⟨hx, hS, hreach⟩ := hinv dst.1 hmem
      exact ⟨hS, hreach⟩
    | succ fuel ih =>
      intro visited hinv htrue
      dsimp only [bfsReachAvoid.go] at htrue
      by_cases hcont : visited.contains dst.1 = true
      · have hmem : dst.1 ∈ visited := List.contains_iff_mem.mp hcont
        obtain ⟨hx, hS, hreach⟩ := hinv dst.1 hmem
        exact ⟨hS, hreach⟩
      · simp only [hcont, Bool.false_eq_true, ↓reduceIte] at htrue
        refine ih _ (fun v hv => ?_) htrue
        obtain ⟨hv_rng, hv_cond⟩ := List.mem_filter.mp hv
        have hvn : v < n := List.mem_range.mp hv_rng
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Bool.or_eq_true] at hv_cond
        obtain ⟨⟨hv1, hv2⟩, hv_old | hv_step⟩ := hv_cond
        · exact hinv v (List.contains_iff_mem.mp hv_old)
        · obtain ⟨u, hu_vis, huv⟩ := List.any_eq_true.mp hv_step
          obtain ⟨hun, huS, hreach_u⟩ := hinv u hu_vis
          have hvS : (⟨v, hvn⟩ : Fin n) ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin n)) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hv1 (congrArg Fin.val h), fun h => hv2 (congrArg Fin.val h)⟩⟩
          exact ⟨hvn, hvS, hreach_u.tail (hadj ⟨u, hun⟩ ⟨v, hvn⟩ huv)⟩
  exact (hgo n [src.1] (fun x hx => by
    rcases List.mem_singleton.mp hx with rfl
    exact ⟨src.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hsrc_ne.1, hsrc_ne.2]⟩,
      Relation.ReflTransGen.refl⟩) hok).2

/-- Pure-`Nat` certificate checker for `IsKStrong D 3` on `Fin n` (`n ≥ 4`): checks strong
connectivity after removing every pair `{s₁, s₂}`. -/
private def checkThreeStrong (n : ℕ) (adjB : ℕ → ℕ → Bool) : Bool :=
  (4 <= n) &&
  (List.range n).all fun s₁ =>
    (List.range n).all fun s₂ =>
      (List.range n).all fun u =>
        if u == s₁ || u == s₂ then true
        else (List.range n).all fun v =>
          if v == s₁ || v == s₂ then true
          else bfsReachAvoid n adjB s₁ s₂ u v

section SharpnessHelpers

open scoped Classical

private lemma isKStrong_three_of_check {n : ℕ} {D : Digraph (Fin n)}
    (adjB : ℕ → ℕ → Bool)
    (hadj : ∀ u v : Fin n, adjB u.1 v.1 = true → D.adj u v)
    (hcheck : checkThreeStrong n adjB = true) :
    IsKStrong D 3 := by
  simp only [checkThreeStrong, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hcheck
  obtain ⟨hn4, hall⟩ := hcheck
  rw [isKStrong_iff_no_small_cut]
  refine ⟨by rw [Fintype.card_fin]; omega, fun S A B hSlt hAne hBne hAB hSA hSB huniv => ?_⟩
  obtain ⟨a₀, ha₀A⟩ := hAne
  obtain ⟨b₀, hb₀B⟩ := hBne
  have hex_pair : ∃ s₁ s₂ : Fin n, S ⊆ {s₁, s₂} ∧ b₀ ≠ s₁ ∧ b₀ ≠ s₂ ∧ a₀ ≠ s₁ ∧ a₀ ≠ s₂ := by
    by_cases hS0 : S.card = 0
    · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
      subst hSe
      have hne_xy : (Finset.univ \ ({b₀, a₀} : Finset (Fin n))).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have hle : ({b₀, a₀} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨z, hz⟩ := hne_xy
      have hnot := (Finset.mem_sdiff.mp hz).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact ⟨z, z, Finset.empty_subset _, Ne.symm hnot.1, Ne.symm hnot.1, Ne.symm hnot.2, Ne.symm hnot.2⟩
    · by_cases hS1 : S.card = 1
      · obtain ⟨s₁, hSe⟩ := Finset.card_eq_one.mp hS1
        have hs₁S : s₁ ∈ S := hSe ▸ Finset.mem_singleton_self s₁
        have hb1 : b₀ ≠ s₁ := fun h => Finset.disjoint_left.mp hSB (h ▸ hs₁S) hb₀B
        have ha1 : a₀ ≠ s₁ := fun h => Finset.disjoint_left.mp hSA (h ▸ hs₁S) ha₀A
        exact ⟨s₁, s₁, by rw [hSe]; simp, hb1, hb1, ha1, ha1⟩
      · have hS2 : S.card = 2 := by omega
        obtain ⟨s₁, s₂, _, hSe⟩ := Finset.card_eq_two.mp hS2
        have hs₁S : s₁ ∈ S := hSe ▸ Finset.mem_insert_self s₁ _
        have hs₂S : s₂ ∈ S := hSe ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s₂)
        have hb1 : b₀ ≠ s₁ := fun h => Finset.disjoint_left.mp hSB (h ▸ hs₁S) hb₀B
        have hb2 : b₀ ≠ s₂ := fun h => Finset.disjoint_left.mp hSB (h ▸ hs₂S) hb₀B
        have ha1 : a₀ ≠ s₁ := fun h => Finset.disjoint_left.mp hSA (h ▸ hs₁S) ha₀A
        have ha2 : a₀ ≠ s₂ := fun h => Finset.disjoint_left.mp hSA (h ▸ hs₂S) ha₀A
        exact ⟨s₁, s₂, hSe.le, hb1, hb2, ha1, ha2⟩
  obtain ⟨s₁, s₂, hSsub, hb1, hb2, ha1, ha2⟩ := hex_pair
  have hbfs := hall s₁.1 s₁.2 s₂.1 s₂.2 b₀.1 b₀.2
  have hbu : (b₀.1 == s₁.1 || b₀.1 == s₂.1) = false := by
    simp [beq_false_of_ne (fun h => hb1 (Fin.ext h)), beq_false_of_ne (fun h => hb2 (Fin.ext h))]
  simp only [hbu, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at hbfs
  have hbfs2 := hbfs a₀.1 a₀.2
  have hav : (a₀.1 == s₁.1 || a₀.1 == s₂.1) = false := by
    simp [beq_false_of_ne (fun h => ha1 (Fin.ext h)), beq_false_of_ne (fun h => ha2 (Fin.ext h))]
  simp only [hav, Bool.false_eq_true, ↓reduceIte] at hbfs2
  have hreach_pair := bfsReachAvoid_sound adjB hadj ⟨hb1, hb2⟩ hbfs2
  -- Walk along `hreach_pair` in `univ \ {s₁, s₂} ⊆ A ∪ B` from `b₀ ∈ B` to `a₀ ∈ A` to find an arc `B → A`!
  have hcross : ∀ (y : {v : Fin n // v ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin n))}),
      (D.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin n)))).Reaches
        ⟨b₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hb1, hb2]⟩⟩ y →
      y.1 ∈ A → ∃ b ∈ B, ∃ a ∈ A, D.adj b a := by
    intro y hreach
    induction hreach with
    | refl => intro hA; exact (Finset.disjoint_left.mp hAB hA hb₀B).elim
    | @tail u v _ huv ih =>
      intro hvA
      have hu_notS : u.1 ∉ S := fun h => (Finset.mem_sdiff.mp u.2).2 (hSsub h)
      have hu_all : u.1 ∈ S ∪ A ∪ B := by rw [huniv]; exact Finset.mem_univ u.1
      simp only [Finset.mem_union] at hu_all
      rcases hu_all with (huS | huA) | huB
      · exact (hu_notS huS).elim
      · exact ih huA
      · exact ⟨u.1, huB, v.1, hvA, huv⟩
  exact hcross _ hreach_pair ha₀A

/-- Helper: compute `outDeg D u` via `List.range n` filter length for a computable adjacency `adjB`. -/
private lemma outDeg_fin_eq_count {n : ℕ} {D : Digraph (Fin n)} (adjB : ℕ → ℕ → Bool)
    (hadj : ∀ u v : Fin n, D.adj u v ↔ adjB u.1 v.1 = true) (u : Fin n) :
    outDeg D u = ((List.range n).filter fun v => adjB u.1 v).length := by
  have hnd : ((List.range n).filter fun v => adjB u.1 v).Nodup :=
    (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  unfold outDeg
  refine Finset.card_bij (fun v _ => v.1)
    (fun v hv => List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr v.2, (hadj u v).mp (Finset.mem_filter.mp hv).2⟩))
    (fun _ _ _ _ h => Fin.ext h)
    (fun x hx => by
      obtain ⟨hxn, hbx⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
      exact ⟨⟨x, List.mem_range.mp hxn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hadj u ⟨x, List.mem_range.mp hxn⟩).mpr hbx⟩, rfl⟩)

end SharpnessHelpers

/-- Pure-`Nat` certificate checker for `¬ HasDirBiclique D 3 3` on `Fin n`: every three distinct
vertices share at most `2` common out-neighbors. -/
private def checkNoK33 (n : ℕ) (adjB : ℕ → ℕ → Bool) : Bool :=
  (List.range n).all fun u₁ =>
    (List.range n).all fun u₂ =>
      if u₂ <= u₁ then true else
      (List.range n).all fun u₃ =>
        if u₃ <= u₂ then true else
        let common := ((List.range n).filter fun v => adjB u₁ v && adjB u₂ v && adjB u₃ v).length
        common <= 2

private lemma no_K33_of_check {n : ℕ} {D : Digraph (Fin n)}
    (adjB : ℕ → ℕ → Bool)
    (hadj : ∀ u v : Fin n, D.adj u v → adjB u.1 v.1 = true)
    (hcheck : checkNoK33 n adjB = true) :
    ¬ HasDirBiclique D 3 3 := by
  simp only [checkNoK33, List.all_eq_true, List.mem_range] at hcheck
  rintro ⟨U, W, _, hU3, hW3, hUW⟩
  obtain ⟨u₁, u₂, u₃, h12, h13, h23, hUeq⟩ := Finset.card_eq_three.mp hU3
  -- Sort `u₁, u₂, u₃` by `.val` to get `a < b < c` in `U`.
  have hex_sorted : ∃ a b c : Fin n, a ∈ U ∧ b ∈ U ∧ c ∈ U ∧ a.1 < b.1 ∧ b.1 < c.1 := by
    have hmem1 : u₁ ∈ U := by rw [hUeq]; simp
    have hmem2 : u₂ ∈ U := by rw [hUeq]; simp
    have hmem3 : u₃ ∈ U := by rw [hUeq]; simp
    have hne12 : u₁.1 ≠ u₂.1 := fun h => h12 (Fin.ext h)
    have hne23 : u₂.1 ≠ u₃.1 := fun h => h23 (Fin.ext h)
    have hne13 : u₁.1 ≠ u₃.1 := fun h => h13 (Fin.ext h)
    by_cases c12 : u₁.1 < u₂.1 <;> by_cases c23 : u₂.1 < u₃.1 <;> by_cases c13 : u₁.1 < u₃.1
    · exact ⟨u₁, u₂, u₃, hmem1, hmem2, hmem3, c12, c23⟩
    · omega
    · exact ⟨u₁, u₃, u₂, hmem1, hmem3, hmem2, c13, by omega⟩
    · exact ⟨u₃, u₁, u₂, hmem3, hmem1, hmem2, by omega, c12⟩
    · exact ⟨u₂, u₁, u₃, hmem2, hmem1, hmem3, by omega, c13⟩
    · exact ⟨u₂, u₃, u₁, hmem2, hmem3, hmem1, c23, by omega⟩
    · omega
    · exact ⟨u₃, u₂, u₁, hmem3, hmem2, hmem1, by omega, by omega⟩
  obtain ⟨a, b, c, haU, hbU, hcU, hab, hbc⟩ := hex_sorted
  have hc := hcheck a.1 a.2 b.1 b.2
  have hba : ¬ (b.1 ≤ a.1) := by omega
  simp only [hba, ↓reduceIte, List.all_eq_true, List.mem_range] at hc
  have hc2 := hc c.1 c.2
  have hcb : ¬ (c.1 ≤ b.1) := by omega
  simp only [hcb, ↓reduceIte, decide_eq_true_eq] at hc2
  -- Show `W.card ≤ ((List.range n).filter ...).length`.
  have hsub : (W.image Fin.val) ⊆
      ((List.range n).filter fun v => adjB a.1 v && adjB b.1 v && adjB c.1 v).toFinset := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨w, hwW, rfl⟩
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨List.mem_range.mpr w.2, ?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨⟨hadj a w (hUW a haU w hwW), hadj b w (hUW b hbU w hwW)⟩, hadj c w (hUW c hcU w hwW)⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective W Fin.val_injective, hW3] at hle
  have hle2 := hle.trans (List.toFinset_card_le _)
  omega

/-- Row masks for the order-`10` sharp excess-one witness (`codes = [110, 156, 432, 596, 225, 450, 900, 777, 523, 23]`). -/
def ten10Code : ℕ → ℕ
  | 0 => 110 | 1 => 156 | 2 => 432 | 3 => 596 | 4 => 225
  | 5 => 450 | 6 => 900 | 7 => 777 | 8 => 523 | _ => 23

private def ten10AdjB (u v : ℕ) : Bool :=
  (ten10Code u / (2 ^ v)) % 2 == 1

/-- Order-`10` sharp excess-one witness digraph on `Fin 10`. -/
def ten10Digraph : Digraph (Fin 10) where
  adj u v := ten10AdjB u.1 v.1 = true
  loopless := by decide

private instance (u v : Fin 10) : Decidable (ten10Digraph.adj u v) :=
  inferInstanceAs (Decidable (ten10AdjB u.1 v.1 = true))

private theorem ten10_threeStrong_ok : checkThreeStrong 10 ten10AdjB = true := by decide +kernel
private theorem ten10_noK33_ok : checkNoK33 10 ten10AdjB = true := by decide +kernel

/-- **Order-`10` Sharp Excess-One Obstruction Witness:**
`ten10Digraph` on `Fin 10` is oriented, arc-dominated, `3`-strongly connected, `K_{3,3}`-free,
satisfies `δ⁺ ≥ 4` with unique high vertex `0` (`outDeg = 5`), has ZERO `4`-out-regular
arc-dominated spanning prunings, yet packs `3` pairwise vertex-disjoint directed triangles
`[0, 1, 4], [2, 8, 9], [3, 6, 7]`. -/
theorem sharp_excess_one_ten_vertex_witness :
    IsOriented ten10Digraph ∧
    IsArcDominated ten10Digraph ∧
    IsKStrong ten10Digraph 3 ∧
    ¬ HasDirBiclique ten10Digraph 3 3 ∧
    (∀ v : Fin 10, 4 ≤ outDeg ten10Digraph v) ∧
    highVerts ten10Digraph = {0} ∧
    outDeg ten10Digraph 0 = 5 ∧
    (¬ ∃ D' : Digraph (Fin 10),
      (∀ u v : Fin 10, D'.adj u v → ten10Digraph.adj u v) ∧
      IsArcDominated D' ∧ ∀ v : Fin 10, outDeg D' v = 4) ∧
    HasDisjointDirCycles ten10Digraph 3 := by
  have hori : IsOriented ten10Digraph := by unfold IsOriented; decide
  have hdom : IsArcDominated ten10Digraph := by unfold IsArcDominated; decide
  have hstrong : IsKStrong ten10Digraph 3 :=
    isKStrong_three_of_check ten10AdjB (fun _ _ h => h) ten10_threeStrong_ok
  have hnoK33 : ¬ HasDirBiclique ten10Digraph 3 3 :=
    no_K33_of_check ten10AdjB (fun _ _ h => h) ten10_noK33_ok
  have hout_val : ∀ v : Fin 10, outDeg ten10Digraph v = if v = 0 then 5 else 4 := by
    intro v
    rw [outDeg_fin_eq_count ten10AdjB (fun _ _ => Iff.rfl) v]
    fin_cases v <;> decide
  have hdeg : ∀ v : Fin 10, 4 ≤ outDeg ten10Digraph v := fun v => by rw [hout_val v]; split_ifs <;> omega
  have hlow4 : ∀ v : Fin 10, v ≠ 0 → outDeg ten10Digraph v = 4 := fun v hv => by rw [hout_val v]; simp [hv]
  have hout0 : outDeg ten10Digraph 0 = 5 := by rw [hout_val 0]; simp
  have hhigh : highVerts ten10Digraph = {0} := by
    ext v; simp only [highVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hout_val v]
    by_cases hv : v = 0 <;> simp [hv]
  have hno_prune : ¬ ∃ D' : Digraph (Fin 10),
      (∀ u v : Fin 10, D'.adj u v → ten10Digraph.adj u v) ∧
      IsArcDominated D' ∧ ∀ v : Fin 10, outDeg D' v = 4 := by
    rintro ⟨D', hsub, hdom', hreg'⟩
    have hkeep_low : ∀ v : Fin 10, v ≠ 0 → ∀ w : Fin 10, ten10Digraph.adj v w → D'.adj v w := by
      intro v hv w hvw
      have hsubO : outNeighbors D' v ⊆ outNeighbors ten10Digraph v := fun z hz =>
        mem_outNeighbors_iff.mpr (hsub v z (mem_outNeighbors_iff.mp hz))
      have heqO : outNeighbors D' v = outNeighbors ten10Digraph v :=
        Finset.eq_of_subset_of_card_le hsubO (by rw [card_outNeighbors, card_outNeighbors, hreg' v, hlow4 v hv])
      exact mem_outNeighbors_iff.mp (heqO.symm ▸ mem_outNeighbors_iff.mpr hvw)
    have hpar25 : ∀ p : Fin 10, ten10Digraph.adj p 2 → ten10Digraph.adj p 5 → p = 0 := by decide
    have hpar51 : ∀ p : Fin 10, ten10Digraph.adj p 5 → ten10Digraph.adj p 1 → p = 0 := by decide
    have hpar36 : ∀ p : Fin 10, ten10Digraph.adj p 3 → ten10Digraph.adj p 6 → p = 0 := by decide
    obtain ⟨p1, hp1a, hp1b⟩ := hdom' 2 5 (hkeep_low 2 (by decide) 5 (by decide))
    have hp1 : p1 = 0 := hpar25 p1 (hsub _ _ hp1a) (hsub _ _ hp1b)
    subst hp1
    obtain ⟨p2, hp2a, hp2b⟩ := hdom' 5 1 (hkeep_low 5 (by decide) 1 (by decide))
    have hp2 : p2 = 0 := hpar51 p2 (hsub _ _ hp2a) (hsub _ _ hp2b)
    subst hp2
    obtain ⟨p3, hp3a, hp3b⟩ := hdom' 3 6 (hkeep_low 3 (by decide) 6 (by decide))
    have hp3 : p3 = 0 := hpar36 p3 (hsub _ _ hp3a) (hsub _ _ hp3b)
    subst hp3
    have hsub5 : ({1, 2, 3, 5, 6} : Finset (Fin 10)) ⊆ outNeighbors D' 0 := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact mem_outNeighbors_iff.mpr hp2b
      · exact mem_outNeighbors_iff.mpr hp1a
      · exact mem_outNeighbors_iff.mpr hp3a
      · exact mem_outNeighbors_iff.mpr hp1b
      · exact mem_outNeighbors_iff.mpr hp3b
    have hle := Finset.card_le_card hsub5
    rw [card_outNeighbors, hreg' 0] at hle
    have hc5 : ({1, 2, 3, 5, 6} : Finset (Fin 10)).card = 5 := by decide
    omega
  have hpack : HasDisjointDirCycles ten10Digraph 3 := by
    let cs : Fin 3 → List (Fin 10) := ![[0, 1, 4], [2, 8, 9], [3, 6, 7]]
    refine ⟨cs, fun i => ?_, fun i j hij v hvi hvj => ?_⟩
    · fin_cases i
      · exact (isDirTriangle_of_adj (D := ten10Digraph) (a := 0) (b := 1) (c := 4)
          (by decide) (by decide) (by decide)).isDirCycle
      · exact (isDirTriangle_of_adj (D := ten10Digraph) (a := 2) (b := 8) (c := 9)
          (by decide) (by decide) (by decide)).isDirCycle
      · exact (isDirTriangle_of_adj (D := ten10Digraph) (a := 3) (b := 6) (c := 7)
          (by decide) (by decide) (by decide)).isDirCycle
    · fin_cases i <;> fin_cases j <;> simp [cs] at hij hvi hvj <;> omega
  exact ⟨hori, hdom, hstrong, hnoK33, hdeg, hhigh, hout0, hno_prune, hpack⟩

/-- Adjacency predicate for the order-`12` mixed pruning obstruction: circulant steps
`{2, 3, 4, 5, 11}` on `Fin 12`, dropping step `2` at `low = {0, 1, 2, 6, 7}`. -/
private def mixed12AdjB (u v : ℕ) : Bool :=
  let d := (v + 12 - u) % 12
  (d == 3) || (d == 4) || (d == 5) || (d == 11) ||
  ((d == 2) && !(u == 0) && !(u == 1) && !(u == 2) && !(u == 6) && !(u == 7))

/-- Order-`12` mixed pruning obstruction digraph on `Fin 12`. -/
def mixed12Digraph : Digraph (Fin 12) where
  adj u v := mixed12AdjB u.1 v.1 = true
  loopless := by decide

private instance (u v : Fin 12) : Decidable (mixed12Digraph.adj u v) :=
  inferInstanceAs (Decidable (mixed12AdjB u.1 v.1 = true))

private theorem mixed12_threeStrong_ok : checkThreeStrong 12 mixed12AdjB = true := by decide +kernel
private theorem mixed12_noK33_ok : checkNoK33 12 mixed12AdjB = true := by decide +kernel

/-- **Order-`12` Mixed Propagation Obstruction Witness:**
`mixed12Digraph` on `Fin 12` is oriented, arc-dominated, `3`-strongly connected, `K_{3,3}`-free,
has `5` vertices of out-degree `4` and `7` vertices of out-degree `5`, has ZERO `4`-out-regular
arc-dominated spanning prunings (forced by a `4`-step deletion cascade from row `3` to row `8`),
yet packs `3` pairwise vertex-disjoint directed triangles `[0, 11, 1], [2, 5, 9], [3, 6, 10]`. -/
theorem sharp_mixed_twelve_vertex_no_pruning :
    IsOriented mixed12Digraph ∧
    IsArcDominated mixed12Digraph ∧
    IsKStrong mixed12Digraph 3 ∧
    ¬ HasDirBiclique mixed12Digraph 3 3 ∧
    (∀ v : Fin 12, 4 ≤ outDeg mixed12Digraph v) ∧
    (highVerts mixed12Digraph).card = 7 ∧
    (¬ ∃ D' : Digraph (Fin 12),
      (∀ u v : Fin 12, D'.adj u v → mixed12Digraph.adj u v) ∧
      IsArcDominated D' ∧ ∀ v : Fin 12, outDeg D' v = 4) ∧
    HasDisjointDirCycles mixed12Digraph 3 := by
  have hori : IsOriented mixed12Digraph := by unfold IsOriented; decide
  have hdom : IsArcDominated mixed12Digraph := by unfold IsArcDominated; decide
  have hstrong : IsKStrong mixed12Digraph 3 :=
    isKStrong_three_of_check mixed12AdjB (fun _ _ h => h) mixed12_threeStrong_ok
  have hnoK33 : ¬ HasDirBiclique mixed12Digraph 3 3 :=
    no_K33_of_check mixed12AdjB (fun _ _ h => h) mixed12_noK33_ok
  have hout_val : ∀ v : Fin 12, outDeg mixed12Digraph v =
      if v ∈ ({0, 1, 2, 6, 7} : Finset (Fin 12)) then 4 else 5 := by
    intro v
    rw [outDeg_fin_eq_count mixed12AdjB (fun _ _ => Iff.rfl) v]
    fin_cases v <;> decide
  have hdeg : ∀ v : Fin 12, 4 ≤ outDeg mixed12Digraph v := fun v => by rw [hout_val v]; split_ifs <;> omega
  have hhigh_eq : highVerts mixed12Digraph = ({3, 4, 5, 8, 9, 10, 11} : Finset (Fin 12)) := by
    ext v; simp only [highVerts, Finset.mem_filter, Finset.mem_univ, true_and, hout_val v]
    fin_cases v <;> decide
  have hhigh_card : (highVerts mixed12Digraph).card = 7 := by rw [hhigh_eq]; decide
  have hno_prune : ¬ ∃ D' : Digraph (Fin 12),
      (∀ u v : Fin 12, D'.adj u v → mixed12Digraph.adj u v) ∧
      IsArcDominated D' ∧ ∀ v : Fin 12, outDeg D' v = 4 := by
    rintro ⟨D', hsub, hdom', hreg'⟩
    -- Row `2` has out-degree `4`, so `(2, 5), (2, 6), (2, 7)` all survive in `D'`.
    have hout2 : outDeg mixed12Digraph 2 = 4 := by rw [hout_val 2]; decide
    have hkeep2 : ∀ w : Fin 12, mixed12Digraph.adj 2 w → D'.adj 2 w := by
      intro w h2w
      have hsubO : outNeighbors D' 2 ⊆ outNeighbors mixed12Digraph 2 := fun z hz =>
        mem_outNeighbors_iff.mpr (hsub 2 z (mem_outNeighbors_iff.mp hz))
      have heqO : outNeighbors D' 2 = outNeighbors mixed12Digraph 2 :=
        Finset.eq_of_subset_of_card_le hsubO (by rw [card_outNeighbors, card_outNeighbors, hreg' 2, hout2])
      exact mem_outNeighbors_iff.mp (heqO.symm ▸ mem_outNeighbors_iff.mpr h2w)
    -- Unique common predecessor `3` of `(2, 5), (2, 6), (2, 7)` forces `3` to retain `{2, 5, 6, 7}` -> deletes `(3, 8)`!
    have hpar25 : ∀ p : Fin 12, mixed12Digraph.adj p 2 → mixed12Digraph.adj p 5 → p = 3 := by decide
    have hpar26 : ∀ p : Fin 12, mixed12Digraph.adj p 2 → mixed12Digraph.adj p 6 → p = 3 := by decide
    have hpar27 : ∀ p : Fin 12, mixed12Digraph.adj p 2 → mixed12Digraph.adj p 7 → p = 3 := by decide
    obtain ⟨p1, hp1a, hp1b⟩ := hdom' 2 5 (hkeep2 5 (by decide))
    have hp1 : p1 = 3 := hpar25 p1 (hsub _ _ hp1a) (hsub _ _ hp1b)
    subst hp1
    obtain ⟨p2, hp2a, hp2b⟩ := hdom' 2 6 (hkeep2 6 (by decide))
    have hp2 : p2 = 3 := hpar26 p2 (hsub _ _ hp2a) (hsub _ _ hp2b)
    subst hp2
    obtain ⟨p3, hp3a, hp3b⟩ := hdom' 2 7 (hkeep2 7 (by decide))
    have hp3 : p3 = 3 := hpar27 p3 (hsub _ _ hp3a) (hsub _ _ hp3b)
    subst hp3
    have hnot38 : ¬ D'.adj 3 8 := by
      intro h38
      have hsub5 : ({2, 5, 6, 7, 8} : Finset (Fin 12)) ⊆ outNeighbors D' 3 := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact mem_outNeighbors_iff.mpr hp1a
        · exact mem_outNeighbors_iff.mpr hp1b
        · exact mem_outNeighbors_iff.mpr hp2b
        · exact mem_outNeighbors_iff.mpr hp3b
        · exact mem_outNeighbors_iff.mpr h38
      have hle := Finset.card_le_card hsub5
      rw [card_outNeighbors, hreg' 3] at hle
      have hc5 : ({2, 5, 6, 7, 8} : Finset (Fin 12)).card = 5 := by decide
      omega
    -- Forced cascade: `¬(3,8) ⇒ ¬(5,8) ⇒ ¬(4,8) ∧ ¬(8,10) ⇒ ¬(8,7)`!
    have hpar58 : ∀ p : Fin 12, mixed12Digraph.adj p 5 → mixed12Digraph.adj p 8 → p = 3 := by decide
    have hnot58 : ¬ D'.adj 5 8 := fun h58 => by
      obtain ⟨p, hp5, hp8⟩ := hdom' 5 8 h58
      have hp : p = 3 := hpar58 p (hsub _ _ hp5) (hsub _ _ hp8)
      exact hnot38 (hp ▸ hp8)
    have hpar48 : ∀ p : Fin 12, mixed12Digraph.adj p 4 → mixed12Digraph.adj p 8 → p = 5 := by decide
    have hnot48 : ¬ D'.adj 4 8 := fun h48 => by
      obtain ⟨p, hp4, hp8⟩ := hdom' 4 8 h48
      have hp : p = 5 := hpar48 p (hsub _ _ hp4) (hsub _ _ hp8)
      exact hnot58 (hp ▸ hp8)
    have hpar810 : ∀ p : Fin 12, mixed12Digraph.adj p 8 → mixed12Digraph.adj p 10 → p = 5 := by decide
    have hnot810 : ¬ D'.adj 8 10 := fun h810 => by
      obtain ⟨p, hp8, hp10⟩ := hdom' 8 10 h810
      have hp : p = 5 := hpar810 p (hsub _ _ hp8) (hsub _ _ hp10)
      exact hnot58 (hp ▸ hp8)
    have hpar87 : ∀ p : Fin 12, mixed12Digraph.adj p 8 → mixed12Digraph.adj p 7 → p = 3 ∨ p = 4 ∨ p = 5 := by decide
    have hnot87 : ¬ D'.adj 8 7 := fun h87 => by
      obtain ⟨p, hp8, hp7⟩ := hdom' 8 7 h87
      rcases hpar87 p (hsub _ _ hp8) (hsub _ _ hp7) with rfl | rfl | rfl
      · exact hnot38 hp8
      · exact hnot48 hp8
      · exact hnot58 hp8
    -- Row `8` loses both `10` and `7` from its `5` exits, leaving `outDeg D' 8 ≤ 3 < 4`!
    have hout8_eq : outNeighbors mixed12Digraph 8 = ({0, 1, 7, 10, 11} : Finset (Fin 12)) := by
      ext w; rw [mem_outNeighbors_iff]; fin_cases w <;> decide
    have hsub8 : outNeighbors D' 8 ⊆ (({0, 1, 7, 10, 11} : Finset (Fin 12)).erase 10).erase 7 := by
      intro w hw
      have h8w := mem_outNeighbors_iff.mp hw
      refine Finset.mem_erase.mpr ⟨fun h => hnot87 (h ▸ h8w),
        Finset.mem_erase.mpr ⟨fun h => hnot810 (h ▸ h8w), hout8_eq ▸ mem_outNeighbors_iff.mpr (hsub 8 w h8w)⟩⟩
    have hle := Finset.card_le_card hsub8
    rw [card_outNeighbors, hreg' 8] at hle
    have hc3 : ((({0, 1, 7, 10, 11} : Finset (Fin 12)).erase 10).erase 7).card = 3 := by decide
    omega
  have hpack : HasDisjointDirCycles mixed12Digraph 3 := by
    let cs : Fin 3 → List (Fin 12) := ![[0, 11, 1], [2, 5, 9], [3, 6, 10]]
    refine ⟨cs, fun i => ?_, fun i j hij v hvi hvj => ?_⟩
    · fin_cases i
      · exact (isDirTriangle_of_adj (D := mixed12Digraph) (a := 0) (b := 11) (c := 1)
          (by decide) (by decide) (by decide)).isDirCycle
      · exact (isDirTriangle_of_adj (D := mixed12Digraph) (a := 2) (b := 5) (c := 9)
          (by decide) (by decide) (by decide)).isDirCycle
      · exact (isDirTriangle_of_adj (D := mixed12Digraph) (a := 3) (b := 6) (c := 10)
          (by decide) (by decide) (by decide)).isDirCycle
    · fin_cases i <;> fin_cases j <;> simp [cs] at hij hvi hvj <;> omega
  exact ⟨hori, hdom, hstrong, hnoK33, hdeg, hhigh_card, hno_prune, hpack⟩

end SharpnessWitnesses

end DATG.Core.ArcDomRepair
