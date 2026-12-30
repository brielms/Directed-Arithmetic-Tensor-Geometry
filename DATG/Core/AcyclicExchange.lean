/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.HoleRotation

/-!
# DATG.Core.AcyclicExchange — Asymmetric Acyclic Exchange, Path Compression & Two-Count Cycle Hits

Reusable finite-relation and digraph exchange engine for Directed Arithmetic Tensor Geometry:

1. **Asymmetric Subrelations, Induced Acyclicity & Elementary Partitions:**
   - `asymRel`, `stepOn`, `IsAcyclicOn`, `IsIndepOn`, `inNbrsOn`, `inDegOn`, `outNbrsOn`,
     `outDegOn`, definitionally aligned with `HoleRotation.Digraph` and `HoleRotation.LoopDigraph`.
   - Topological union gluing `isAcyclicOn_union_of_no_arcs_into`.
   - Elementary `(d + 1)`-way acyclic partitioning under bounded indegree
     (`exists_acyclic_partition_of_inDegOn_le`, `exists_acyclic_card_ge_div_indeg_succ`).
   - Oriented indegree-`≤ 2` acyclic `2`-partition and half-cardinality lower bound via
     `HoleRotation.two_color_hole_rotation_loops`
     (`exists_acyclic_two_partition_of_oriented_inDegOn_le_two`,
     `exists_acyclic_card_ge_half_of_oriented_inDegOn_le_two`).

2. **Parent Deletion, Unique-Parent Injectivity & Prioritized Tie-Break Preservation:**
   - `parentsOn`, `IsMaxCardAcyclic`, `IsMaxCardLexAcyclic`, `IsPrioritizedMaxAcyclic`.
   - Unconditional parent-deletion acyclicity (`isAcyclicOn_sdiff_parentsOn_union`) and
     cardinality lower bound (`card_le_parents_of_disjoint_acyclic`).
   - `uniqueParent_injective`: distinct outside vertices with unique parents in a maximum-card
     acyclic set have distinct parents.
   - Prioritized tie-break preservation (`uniqueParent_mem_first_class`,
     `uniqueParent_mem_second_class`, `subset_of_acyclic_inDegOn_le_one_priority`): backward
     unique-predecessor tracing forces any acyclic low-indegree priority class inside the
     optimizer.

3. **Path Compression with Exceptional Roots:**
   - `reachesInD`, `internalBasin`, `compressLong`, `compressThrough`, and root partition
     `loopRoots`, `nonloopRoots`, `extendedRoots`, `exceptionalNonloopRoots`, `ordinaryRoots`.
   - Backward uniqueness (`reachesInD_root_unique`, `internalBasin_disjoint`,
     `internalBasin_disjoint_of_all_have_pred`), compressed indegree monotonicity
     (`indegree_compression_le`), two-vertex loop-basin witness (`loopRoot_exists_two_internal`),
     and exact acyclicity lifting (`lift_acyclic_compression`, `isAcyclicOn_compressThrough_iff`).
   - Blended `(4/9, 1/9)` compression bound for root indegree `≤ 2`
     (`exists_lifted_acyclic_four_ninths_one_ninth`) and general `1/(d + 1)` / quarter bound for
     root indegree `≤ 3` (`exists_lifted_acyclic_div_indeg_succ`, `exists_lifted_acyclic_quarter`).

4. **Indegree-`≤ 1` Cycle Decomposition:**
   - `cyclicCore`, `cycleClass`, `cyclesOf`: canonical decomposition of any finite subset with
     internal indegree `≤ 1` into pairwise-disjoint directed cycles via left-uniqueness.
   - Exact acyclicity characterization (`isAcyclicOn_iff_not_subset_cyclesOf`), one-break-per-cycle
     removal (`exists_break_set_acyclic`), length-`≥ 3` orientation lower bound
     (`cyclesOf_card_ge_three_of_oriented`), and independent-set non-saturation on every broken
     cycle (`exists_nonmem_in_cycle_erase_of_isIndepOn`).

5. **Pointwise Two-Count Second-Hit Bonus:**
   - Unique-parent bijection (`exists_uniqueParent_bij`).
   - Direct parent deletion (`direct_parent_deletion_open_hits`), broken-cycle insertion
     (`broken_cycle_insertion_parents_bound`, `broken_cycle_insertion_open_hits`), and
     parent-of-selected-cycle-parents deletion (`parent_of_selected_cycle_parents_bound`, proving
     `|P_K(S)| ≥ |S| - ⌊|S|/3⌋`, `3 * |P_K(S)| ≥ 2 * |S|`, and `2 * |P_K(S)| ≥ |S|`).
   - Combined pointwise two-count bonus (`pointwise_two_count_second_hit_bonus`,
     `pointwise_two_count_second_hit_bonus_real`, `pointwise_two_count_bonus_of_cyclesOf`):
     `2 * |U| + c ≤ 2 * |H| + 2 * |P_K(S)|`.
-/

namespace DATG.Core.AcyclicExchange

open Finset
open scoped BigOperators Classical

/-! ## Section 1: Asymmetric Subrelations, Induced Acyclicity & Elementary Partitions -/

section AcyclicFoundations

variable {V : Type*}

/-- The asymmetric subrelation of a binary relation `R`: arcs whose reverse is absent. -/
def asymRel (R : V → V → Prop) (u v : V) : Prop :=
  R u v ∧ ¬ R v u

/-- Directed step relation restricted to a finite vertex subset `S`. -/
def stepOn (R : V → V → Prop) (S : Finset V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ R x y

/-- Induced acyclicity of `R` on a finite vertex subset `S`: no directed closed walk of
positive length (forbids self-loops as well). -/
def IsAcyclicOn (R : V → V → Prop) (S : Finset V) : Prop :=
  ∀ v, ¬ Relation.TransGen (stepOn R S) v v

/-- Independence of a finite vertex subset `S` under `R` (no internal arcs). -/
def IsIndepOn (R : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ R u v

/-- In-neighbors of `v` lying inside `S` under `R`. -/
noncomputable def inNbrsOn (R : V → V → Prop) (S : Finset V) (v : V) : Finset V :=
  S.filter (fun u => R u v)

/-- In-degree of `v` inside `S` under `R`. -/
noncomputable def inDegOn (R : V → V → Prop) (S : Finset V) (v : V) : ℕ :=
  (inNbrsOn R S v).card

/-- Out-neighbors of `v` lying inside `S` under `R`. -/
noncomputable def outNbrsOn (R : V → V → Prop) (S : Finset V) (v : V) : Finset V :=
  S.filter (fun u => R v u)

/-- Out-degree of `v` inside `S` under `R`. -/
noncomputable def outDegOn (R : V → V → Prop) (S : Finset V) (v : V) : ℕ :=
  (outNbrsOn R S v).card

lemma asymRel_irrefl (R : V → V → Prop) (v : V) : ¬ asymRel R v v :=
  fun h => h.2 h.1

lemma asymRel_asymm (R : V → V → Prop) {u v : V} (h : asymRel R u v) : ¬ asymRel R v u :=
  fun hvu => h.2 hvu.1

lemma asymRel_imp {R : V → V → Prop} {u v : V} (h : asymRel R u v) : R u v :=
  h.1

lemma asymRel_iff_of_oriented {R : V → V → Prop}
    (hori : ∀ u v, R u v → ¬ R v u) (u v : V) :
    asymRel R u v ↔ R u v :=
  ⟨fun h => h.1, fun h => ⟨h, hori u v h⟩⟩

lemma asymRel_digraph_eq (D : HoleRotation.Digraph V) :
    asymRel D.adj = D.asym.adj := rfl

lemma isAcyclicOn_digraph_iff (D : HoleRotation.Digraph V) (S : Finset V) :
    IsAcyclicOn D.adj S ↔ D.IsAcyclic S := Iff.rfl

lemma isAcyclicOn_loopDigraph_iff (G : HoleRotation.LoopDigraph V) (S : Finset V) :
    IsAcyclicOn G.adj S ↔ G.IsAcyclic S := Iff.rfl

lemma isAcyclicOn_asymRel_digraph_iff (D : HoleRotation.Digraph V) (S : Finset V) :
    IsAcyclicOn (asymRel D.adj) S ↔ D.asym.IsAcyclic S := Iff.rfl

lemma isIndepOn_digraph_iff (D : HoleRotation.Digraph V) (S : Finset V) :
    IsIndepOn D.adj S ↔ D.IsIndep S := Iff.rfl

@[simp]
lemma mem_inNbrsOn {R : V → V → Prop} {S : Finset V} {v u : V} :
    u ∈ inNbrsOn R S v ↔ u ∈ S ∧ R u v := by
  simp [inNbrsOn]

@[simp]
lemma mem_outNbrsOn {R : V → V → Prop} {S : Finset V} {v u : V} :
    u ∈ outNbrsOn R S v ↔ u ∈ S ∧ R v u := by
  simp [outNbrsOn]

lemma inNbrsOn_mono {R : V → V → Prop} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (v : V) :
    inNbrsOn R S₁ v ⊆ inNbrsOn R S₂ v :=
  Finset.filter_subset_filter _ h

lemma inDegOn_mono {R : V → V → Prop} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (v : V) :
    inDegOn R S₁ v ≤ inDegOn R S₂ v :=
  Finset.card_le_card (inNbrsOn_mono h v)

lemma outNbrsOn_mono {R : V → V → Prop} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (v : V) :
    outNbrsOn R S₁ v ⊆ outNbrsOn R S₂ v :=
  Finset.filter_subset_filter _ h

lemma outDegOn_mono {R : V → V → Prop} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (v : V) :
    outDegOn R S₁ v ≤ outDegOn R S₂ v :=
  Finset.card_le_card (outNbrsOn_mono h v)

lemma inNbrsOn_digraph_eq (D : HoleRotation.Digraph V) (S : Finset V) (v : V) :
    inNbrsOn D.adj S v = D.inNbrsOn S v := rfl

lemma inDegOn_digraph_eq (D : HoleRotation.Digraph V) (S : Finset V) (v : V) :
    inDegOn D.adj S v = D.inDegOn S v := rfl

private lemma transGen_mono {r s : V → V → Prop} (h : ∀ a b, r a b → s a b) {a b : V}
    (hr : Relation.TransGen r a b) : Relation.TransGen s a b := by
  induction hr with
  | single hab => exact Relation.TransGen.single (h _ _ hab)
  | tail _ hbc ih => exact Relation.TransGen.tail ih (h _ _ hbc)

lemma IsAcyclicOn.mono {R : V → V → Prop} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂)
    (hA : IsAcyclicOn R S₂) : IsAcyclicOn R S₁ := fun v hv =>
  hA v (transGen_mono (fun _ _ hxy => ⟨h hxy.1, h hxy.2.1, hxy.2.2⟩) hv)

lemma isAcyclicOn_of_subrel {R₁ R₂ : V → V → Prop} (hle : ∀ u v, R₁ u v → R₂ u v)
    {S : Finset V} (hA : IsAcyclicOn R₂ S) : IsAcyclicOn R₁ S := fun v hv =>
  hA v (transGen_mono (fun _ _ hxy => ⟨hxy.1, hxy.2.1, hle _ _ hxy.2.2⟩) hv)

lemma isAcyclicOn_empty (R : V → V → Prop) : IsAcyclicOn R ∅ := by
  intro v hv
  cases hv with
  | single h => exact Finset.notMem_empty _ h.1
  | tail _ h => exact Finset.notMem_empty _ h.2.1

lemma isAcyclicOn_no_loop {R : V → V → Prop} {S : Finset V} (hA : IsAcyclicOn R S)
    {v : V} (hv : v ∈ S) : ¬ R v v :=
  fun hloop => hA v (Relation.TransGen.single ⟨hv, hv, hloop⟩)

lemma isAcyclicOn_singleton {R : V → V → Prop} {v : V} (hloop : ¬ R v v) :
    IsAcyclicOn R {v} := by
  intro x hx
  cases hx with
  | single h =>
    have hxv : x = v := Finset.mem_singleton.mp h.1
    subst hxv
    exact hloop h.2.2
  | tail _ h =>
    have h1 : _ = v := Finset.mem_singleton.mp h.1
    have h2 : x = v := Finset.mem_singleton.mp h.2.1
    rw [h1, h2] at h
    exact hloop h.2.2

lemma isAcyclicOn_of_isIndepOn {R : V → V → Prop} {S : Finset V} (hI : IsIndepOn R S) :
    IsAcyclicOn R S := by
  intro v hv
  cases hv with
  | single h => exact hI _ h.1 _ h.2.1 h.2.2
  | tail _ h => exact hI _ h.1 _ h.2.1 h.2.2

lemma isAcyclicOn_rev_iff (R : V → V → Prop) (S : Finset V) :
    IsAcyclicOn (fun u v => R v u) S ↔ IsAcyclicOn R S := by
  have flip : ∀ {r : V → V → Prop} {a b : V},
      Relation.TransGen r a b → Relation.TransGen (fun x y => r y x) b a := by
    intro r a b h
    induction h with
    | single hab => exact Relation.TransGen.single hab
    | tail _ hbc ih => exact Relation.TransGen.trans (Relation.TransGen.single hbc) ih
  constructor <;> intro hA v hv
  · exact hA v (transGen_mono (fun _ _ h => ⟨h.2.1, h.1, h.2.2⟩) (flip hv))
  · exact hA v (transGen_mono (fun _ _ h => ⟨h.2.1, h.1, h.2.2⟩) (flip hv))

/-- Topological union gluing: if `A` and `B` are both `R`-acyclic and no `R`-arc goes from
`A` to `B`, then `A ∪ B` is `R`-acyclic. -/
lemma isAcyclicOn_union_of_no_arcs_into [DecidableEq V] {R : V → V → Prop} {A B : Finset V}
    (hA : IsAcyclicOn R A) (hB : IsAcyclicOn R B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ R a b) :
    IsAcyclicOn R (A ∪ B) := by
  have hstayA : ∀ {x y : V}, Relation.TransGen (stepOn R (A ∪ B)) x y →
      x ∈ A → y ∈ A ∧ Relation.TransGen (stepOn R A) x y := by
    intro x y h hx
    induction h with
    | @single z hxz =>
      have hzA : z ∈ A := (Finset.mem_union.mp hxz.2.1).resolve_right (fun hzB => hno x hx z hzB hxz.2.2)
      exact ⟨hzA, Relation.TransGen.single ⟨hx, hzA, hxz.2.2⟩⟩
    | @tail y z _ hyz ih =>
      rcases ih with ⟨hyA, hxyA⟩
      have hzA : z ∈ A := (Finset.mem_union.mp hyz.2.1).resolve_right (fun hzB => hno y hyA z hzB hyz.2.2)
      exact ⟨hzA, Relation.TransGen.tail hxyA ⟨hyA, hzA, hyz.2.2⟩⟩
  have hstayB : ∀ {x y : V}, Relation.TransGen (stepOn R (A ∪ B)) x y →
      y ∉ A → x ∉ A ∧ Relation.TransGen (stepOn R B) x y := by
    intro x y h hyA
    induction h with
    | @single z hxz =>
      have hxA : x ∉ A := fun hx => hyA (hstayA (Relation.TransGen.single hxz) hx).1
      have hxB : x ∈ B := (Finset.mem_union.mp hxz.1).resolve_left hxA
      have hzB : z ∈ B := (Finset.mem_union.mp hxz.2.1).resolve_left hyA
      exact ⟨hxA, Relation.TransGen.single ⟨hxB, hzB, hxz.2.2⟩⟩
    | @tail y z hxy hyz ih =>
      have hyA' : y ∉ A := fun hy => hyA (hstayA (Relation.TransGen.single hyz) hy).1
      rcases ih hyA' with ⟨hxA, hxyB⟩
      have hyB : y ∈ B := (Finset.mem_union.mp hyz.1).resolve_left hyA'
      have hzB : z ∈ B := (Finset.mem_union.mp hyz.2.1).resolve_left hyA
      exact ⟨hxA, Relation.TransGen.tail hxyB ⟨hyB, hzB, hyz.2.2⟩⟩
  intro v hv
  by_cases hvA : v ∈ A
  · exact hA v (hstayA hv hvA).2
  · exact hB v (hstayB hv hvA).2

lemma isAcyclicOn_insert_of_no_in [DecidableEq V] {R : V → V → Prop} {S : Finset V} {v : V}
    (hA : IsAcyclicOn R S) (hloop : ¬ R v v) (hin : ∀ u ∈ S, ¬ R u v) :
    IsAcyclicOn R (insert v S) := by
  have heq : insert v S = S ∪ {v} := by
    ext x
    simp
  rw [heq]
  refine isAcyclicOn_union_of_no_arcs_into hA (isAcyclicOn_singleton hloop) ?_
  intro u hu w hw
  rw [Finset.mem_singleton.mp hw]
  exact hin u hu

lemma isAcyclicOn_insert_of_no_out [DecidableEq V] {R : V → V → Prop} {S : Finset V} {v : V}
    (hA : IsAcyclicOn R S) (hloop : ¬ R v v) (hout : ∀ u ∈ S, ¬ R v u) :
    IsAcyclicOn R (insert v S) := by
  rw [← isAcyclicOn_rev_iff]
  exact isAcyclicOn_insert_of_no_in ((isAcyclicOn_rev_iff R S).mpr hA) hloop hout

lemma isAcyclicOn_pair_of_oriented [DecidableEq V] {R : V → V → Prop} {u v : V}
    (hori : ∀ a ∈ ({u, v} : Finset V), ∀ b ∈ ({u, v} : Finset V), R a b → ¬ R b a) :
    IsAcyclicOn R ({u, v} : Finset V) := by
  have hu_loop : ¬ R u u := fun h => hori u (by simp) u (by simp) h h
  have hv_loop : ¬ R v v := fun h => hori v (by simp) v (by simp) h h
  by_cases huv : R u v
  · have hvu : ¬ R v u := hori u (by simp) v (by simp) huv
    have heq : ({u, v} : Finset V) = {v} ∪ {u} := by ext x; simp [or_comm]
    rw [heq]
    refine isAcyclicOn_union_of_no_arcs_into (isAcyclicOn_singleton hv_loop)
      (isAcyclicOn_singleton hu_loop) ?_
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact hvu
  · have heq : ({u, v} : Finset V) = {u} ∪ {v} := by ext x; simp
    rw [heq]
    refine isAcyclicOn_union_of_no_arcs_into (isAcyclicOn_singleton hu_loop)
      (isAcyclicOn_singleton hv_loop) ?_
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact huv

/-- Every nonempty finite `R`-acyclic subset has a sink (no internal out-neighbor). -/
lemma exists_sink_of_isAcyclicOn {R : V → V → Prop} {S : Finset V}
    (hS : S.Nonempty) (hA : IsAcyclicOn R S) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ R x y := by
  let D : HoleRotation.Digraph {v // v ∈ S} :=
    ⟨fun a b => R a.1 b.1, fun a h => isAcyclicOn_no_loop hA a.2 h⟩
  have hD_acyc : D.IsAcyclic Finset.univ := by
    intro a ha
    have hlift : ∀ {x y : {v // v ∈ S}}, Relation.TransGen (D.stepIn Finset.univ) x y →
        Relation.TransGen (stepOn R S) x.1 y.1 := by
      intro x y h
      induction h with
      | @single b hxy => exact Relation.TransGen.single ⟨x.2, b.2, hxy.2.2⟩
      | @tail b c _ hbc ih => exact Relation.TransGen.tail ih ⟨b.2, c.2, hbc.2.2⟩
    exact hA a.1 (hlift ha)
  rcases hS with ⟨x₀, hx₀⟩
  obtain ⟨x, _, hxsink⟩ :=
    D.exists_sink_of_isAcyclic ⟨⟨x₀, hx₀⟩, Finset.mem_univ _⟩ hD_acyc
  exact ⟨x.1, x.2, fun y hy => hxsink ⟨y, hy⟩ (Finset.mem_univ _)⟩

/-- Every nonempty finite `R`-acyclic subset has a source (no internal in-neighbor). -/
lemma exists_source_of_isAcyclicOn {R : V → V → Prop} {S : Finset V}
    (hS : S.Nonempty) (hA : IsAcyclicOn R S) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ R y x :=
  exists_sink_of_isAcyclicOn hS ((isAcyclicOn_rev_iff R S).mpr hA)

/-- Elementary `(d + 1)`-way acyclic partitioning: any finite loopless relation with indegree at
most `d` on `S` admits a `(d + 1)`-coloring whose color classes are each acyclic. -/
theorem exists_acyclic_partition_of_inDegOn_le {R : V → V → Prop} {S : Finset V} {d : ℕ}
    (hloop : ∀ v ∈ S, ¬ R v v)
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ d) :
    ∃ c : V → Fin (d + 1), ∀ i : Fin (d + 1), IsAcyclicOn R (S.filter (fun v => c v = i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, fun _ => by simpa using isAcyclicOn_empty R⟩
  | @insert v S hvNot ih =>
    have hS_sub : S ⊆ insert v S := Finset.subset_insert v S
    obtain ⟨c, hc⟩ := ih
      (fun u hu => hloop u (hS_sub hu))
      (fun u hu => (inDegOn_mono hS_sub u).trans (hdeg u (hS_sub hu)))
    let used : Finset (Fin (d + 1)) := (inNbrsOn R S v).image c
    have hused_lt : used.card < (Finset.univ : Finset (Fin (d + 1))).card := by
      calc used.card
          ≤ (inNbrsOn R S v).card := Finset.card_image_le
        _ = inDegOn R S v := rfl
        _ ≤ inDegOn R (insert v S) v := inDegOn_mono hS_sub v
        _ ≤ d := hdeg v (Finset.mem_insert_self v S)
        _ < d + 1 := Nat.lt_succ_self d
        _ = (Finset.univ : Finset (Fin (d + 1))).card := by simp
    have hne : (Finset.univ \ used).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff]
      have hsub : used ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.inter_eq_left.mpr hsub]
      omega
    obtain ⟨i₀, hi₀⟩ := hne
    have hi₀_not : i₀ ∉ used := (Finset.mem_sdiff.mp hi₀).2
    let c' : V → Fin (d + 1) := Function.update c v i₀
    refine ⟨c', fun i => ?_⟩
    by_cases hi : i = i₀
    · subst hi
      have hfilt : (insert v S).filter (fun u => c' u = i) =
          insert v (S.filter (fun u => c u = i)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert, c']
        by_cases huv : u = v
        · subst huv; simp
        · simp [huv]
      rw [hfilt]
      refine isAcyclicOn_insert_of_no_in (hc i) (hloop v (Finset.mem_insert_self v S)) ?_
      intro u hu hRuv
      rcases Finset.mem_filter.mp hu with ⟨huS, hcu⟩
      exact hi₀_not (Finset.mem_image.mpr ⟨u, mem_inNbrsOn.mpr ⟨huS, hRuv⟩, hcu⟩)
    · have hfilt : (insert v S).filter (fun u => c' u = i) = S.filter (fun u => c u = i) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert, c']
        by_cases huv : u = v
        · subst huv; simp [Ne.symm hi, hvNot]
        · simp [huv]
      rw [hfilt]
      exact hc i

/-- Elementary acyclic-subset cardinality bound: any finite loopless relation with indegree
at most `d` on `S` contains an acyclic subset `A ⊆ S` with `|S| ≤ (d + 1) * |A|`. -/
theorem exists_acyclic_card_ge_div_indeg_succ {R : V → V → Prop} {S : Finset V} {d : ℕ}
    (hloop : ∀ v ∈ S, ¬ R v v)
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ d) :
    ∃ A ⊆ S, IsAcyclicOn R A ∧ S.card ≤ (d + 1) * A.card := by
  classical
  obtain ⟨c, hc⟩ := exists_acyclic_partition_of_inDegOn_le hloop hdeg
  let part (i : Fin (d + 1)) : Finset V := S.filter (fun v => c v = i)
  have hsum : ∑ i : Fin (d + 1), (part i).card = S.card := by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := c) (s := S) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    exact hcard.symm
  obtain ⟨i₀, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1)))
    (fun i => (part i).card) ⟨0, Finset.mem_univ 0⟩
  refine ⟨part i₀, Finset.filter_subset _ S, hc i₀, ?_⟩
  calc S.card
      = ∑ i : Fin (d + 1), (part i).card := hsum.symm
    _ ≤ ∑ _i : Fin (d + 1), (part i₀).card := Finset.sum_le_sum (fun i _ => himax i (Finset.mem_univ i))
    _ = (d + 1) * (part i₀).card := by simp

/-- Oriented indegree-`≤ 2` acyclic `2`-partition via `HoleRotation.two_color_hole_rotation_loops`:
every oriented relation on `S` with internal indegree at most `2` partitions into two disjoint
acyclic subsets. -/
theorem exists_acyclic_two_partition_of_oriented_inDegOn_le_two [DecidableEq V]
    {R : V → V → Prop} {S : Finset V}
    (hori : ∀ u ∈ S, ∀ v ∈ S, R u v → ¬ R v u)
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 2) :
    ∃ A₁ A₂ : Finset V, Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = S ∧ IsAcyclicOn R A₁ ∧ IsAcyclicOn R A₂ := by
  let α := {v : V // v ∈ S}
  let G : HoleRotation.LoopDigraph α := ⟨fun u v => R u.1 v.1⟩
  let Gb : HoleRotation.Digraph α :=
    ⟨fun u v => R u.1 v.1, fun v h => hori v.1 v.2 v.1 v.2 h h⟩
  have hGb_ori : Gb.IsOriented := fun u v => hori u.1 u.2 v.1 v.2
  have hGb_sub : ∀ u v : α, Gb.adj u v → G.adj u v := fun _ _ h => h
  let emb : α ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hΔ : ∀ v : α, G.inDeg v ≤ 2 := by
    intro v
    have hsub : (G.inNbrsOn Finset.univ v).map emb ⊆ inNbrsOn R S v.1 := by
      intro u hu
      rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
      exact mem_inNbrsOn.mpr ⟨x.2, (G.mem_inNbrsOn.mp hx).2⟩
    calc G.inDeg v
        = (G.inNbrsOn Finset.univ v).card := rfl
      _ = ((G.inNbrsOn Finset.univ v).map emb).card := (Finset.card_map emb).symm
      _ ≤ (inNbrsOn R S v.1).card := Finset.card_le_card hsub
      _ = inDegOn R S v.1 := rfl
      _ ≤ 2 := hdeg v.1 v.2
  obtain ⟨R₀, B₀, hdisj₀, hR₀, hB₀, _, hholes⟩ :=
    HoleRotation.two_color_hole_rotation_loops G Gb hGb_ori hGb_sub hΔ
  have hloops_empty : G.loops = ∅ := by
    ext v
    simp only [HoleRotation.LoopDigraph.mem_loops, Finset.notMem_empty, iff_false]
    exact fun h => hori v.1 v.2 v.1 v.2 h h
  rw [hloops_empty, Finset.card_empty] at hholes
  simp at hholes
  have hcover : ∀ x : α, x ∈ R₀ ∨ x ∈ B₀ := fun x => by
    have hx := hholes.symm ▸ Finset.mem_univ x
    exact (@Finset.mem_union α (Classical.decEq α) R₀ B₀ x).mp hx
  let A₁ : Finset V := R₀.map emb
  let A₂ : Finset V := B₀.map emb
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨w, hw, heq⟩
    have huw : w = u := Subtype.ext heq
    subst huw
    exact Finset.disjoint_left.mp hdisj₀ hu hw
  have hunion : A₁ ∪ A₂ = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, A₁, A₂, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨u, _, rfl⟩ | ⟨u, _, rfl⟩) <;> exact u.2
    · intro hx
      rcases hcover ⟨x, hx⟩ with h1 | h2
      · exact Or.inl ⟨⟨x, hx⟩, h1, rfl⟩
      · exact Or.inr ⟨⟨x, hx⟩, h2, rfl⟩
  have hmap_acyc : ∀ (T : Finset α), G.IsAcyclic T → IsAcyclicOn R (T.map emb) := by
    intro T hT
    have hmem_T : ∀ {x : V}, x ∈ T.map emb → ∃ hx : x ∈ S, (⟨x, hx⟩ : α) ∈ T := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
      exact ⟨u.2, hu⟩
    have hlift : ∀ {a b : V}, Relation.TransGen (stepOn R (T.map emb)) a b →
        ∀ (ha : a ∈ S) (hb : b ∈ S), Relation.TransGen (G.stepIn T) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b h
      induction h with
      | @single z haz =>
        intro ha hb
        obtain ⟨_, haT⟩ := hmem_T haz.1
        obtain ⟨_, hzT⟩ := hmem_T haz.2.1
        exact Relation.TransGen.single ⟨haT, hzT, haz.2.2⟩
      | @tail y z _ hyz ih =>
        intro ha hb
        obtain ⟨hyS, hyT⟩ := hmem_T hyz.1
        obtain ⟨_, hzT⟩ := hmem_T hyz.2.1
        exact Relation.TransGen.tail (ih ha hyS) ⟨hyT, hzT, hyz.2.2⟩
    intro v hv
    have hv_mem : v ∈ T.map emb := by
      cases hv with
      | single h => exact h.1
      | tail _ h => exact h.2.1
    obtain ⟨hvS, _⟩ := hmem_T hv_mem
    exact hT ⟨v, hvS⟩ (hlift hv hvS hvS)
  have hB₀_G : G.IsAcyclic B₀ := hB₀
  exact ⟨A₁, A₂, hdisj, hunion, hmap_acyc R₀ hR₀, hmap_acyc B₀ hB₀_G⟩

/-- Oriented indegree-`≤ 2` half-order acyclic subset bound: every oriented relation on `S`
with internal indegree at most `2` contains an acyclic subset `A ⊆ S` with `|S| ≤ 2 * |A|`. -/
theorem exists_acyclic_card_ge_half_of_oriented_inDegOn_le_two [DecidableEq V]
    {R : V → V → Prop} {S : Finset V}
    (hori : ∀ u ∈ S, ∀ v ∈ S, R u v → ¬ R v u)
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 2) :
    ∃ A ⊆ S, IsAcyclicOn R A ∧ S.card ≤ 2 * A.card := by
  obtain ⟨A₁, A₂, hdisj, hunion, hA₁, hA₂⟩ :=
    exists_acyclic_two_partition_of_oriented_inDegOn_le_two hori hdeg
  have hsum : A₁.card + A₂.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  by_cases hle : A₂.card ≤ A₁.card
  · refine ⟨A₁, ?_, hA₁, by omega⟩
    rw [← hunion]; exact Finset.subset_union_left
  · refine ⟨A₂, ?_, hA₂, by omega⟩
    rw [← hunion]; exact Finset.subset_union_right

end AcyclicFoundations

/-! ## Section 2: Parent Deletion, Unique-Parent Injectivity & Tie-Break Preservation -/

section ParentDeletion

variable {V : Type*}

/-- Vertices of `K` sending at least one `R`-arc into `U`. -/
noncomputable def parentsOn (R : V → V → Prop) (K U : Finset V) : Finset V :=
  K.filter (fun k => ∃ u ∈ U, R k u)

@[simp]
lemma mem_parentsOn {R : V → V → Prop} {K U : Finset V} {k : V} :
    k ∈ parentsOn R K U ↔ k ∈ K ∧ ∃ u ∈ U, R k u := by
  simp [parentsOn]

lemma parentsOn_subset (R : V → V → Prop) (K U : Finset V) :
    parentsOn R K U ⊆ K :=
  Finset.filter_subset _ K

lemma parentsOn_empty (R : V → V → Prop) (K : Finset V) :
    parentsOn R K ∅ = ∅ := by
  ext k; simp

lemma parentsOn_singleton (R : V → V → Prop) (K : Finset V) (u : V) :
    parentsOn R K {u} = inNbrsOn R K u := by
  ext k; simp

lemma parentsOn_union [DecidableEq V] (R : V → V → Prop) (K U₁ U₂ : Finset V) :
    parentsOn R K (U₁ ∪ U₂) = parentsOn R K U₁ ∪ parentsOn R K U₂ := by
  ext k
  simp only [mem_parentsOn, Finset.mem_union]
  constructor
  · rintro ⟨hk, u, hu1 | hu2, hR⟩
    · exact Or.inl ⟨hk, u, hu1, hR⟩
    · exact Or.inr ⟨hk, u, hu2, hR⟩
  · rintro (⟨hk, u, hu1, hR⟩ | ⟨hk, u, hu2, hR⟩)
    · exact ⟨hk, u, Or.inl hu1, hR⟩
    · exact ⟨hk, u, Or.inr hu2, hR⟩

lemma parentsOn_mono {R : V → V → Prop} {K₁ K₂ U₁ U₂ : Finset V}
    (hK : K₁ ⊆ K₂) (hU : U₁ ⊆ U₂) :
    parentsOn R K₁ U₁ ⊆ parentsOn R K₂ U₂ := by
  intro k hk
  rcases mem_parentsOn.mp hk with ⟨hk1, u, hu1, hR⟩
  exact mem_parentsOn.mpr ⟨hK hk1, u, hU hu1, hR⟩

lemma parentsOn_digraph_eq (D : HoleRotation.Digraph V) (K U : Finset V) :
    parentsOn D.adj K U = D.inNbrsOnSet K U := rfl

/-- Unconditional parent-deletion acyclicity: deleting `parentsOn R K U` from an acyclic set `K`
and inserting an acyclic set `U` yields an acyclic set. -/
theorem isAcyclicOn_sdiff_parentsOn_union [DecidableEq V] {R : V → V → Prop} {K U : Finset V}
    (hK : IsAcyclicOn R K) (hU : IsAcyclicOn R U) :
    IsAcyclicOn R ((K \ parentsOn R K U) ∪ U) := by
  refine isAcyclicOn_union_of_no_arcs_into (hK.mono Finset.sdiff_subset) hU ?_
  intro k hk u hu hRku
  rcases Finset.mem_sdiff.mp hk with ⟨hkK, hkNotP⟩
  exact hkNotP (mem_parentsOn.mpr ⟨hkK, u, hu, hRku⟩)

/-- Predicate: `K` is a maximum-cardinality `R`-acyclic subset of `N`. -/
def IsMaxCardAcyclic (R : V → V → Prop) (N K : Finset V) : Prop :=
  K ⊆ N ∧ IsAcyclicOn R K ∧ ∀ K' ⊆ N, IsAcyclicOn R K' → K'.card ≤ K.card

/-- Every finite set `N` admits a maximum-cardinality `R`-acyclic subset. -/
theorem exists_isMaxCardAcyclic (R : V → V → Prop) (N : Finset V) :
    ∃ K : Finset V, IsMaxCardAcyclic R N K := by
  let cands : Finset (Finset V) := N.powerset.filter (IsAcyclicOn R)
  have hne : cands.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset N), isAcyclicOn_empty R⟩⟩
  obtain ⟨K, hKmem, hKmax⟩ := cands.exists_max_image Finset.card hne
  rcases Finset.mem_filter.mp hKmem with ⟨hKpow, hKacyc⟩
  refine ⟨K, Finset.mem_powerset.mp hKpow, hKacyc, fun K' hK'N hK'acyc => ?_⟩
  exact hKmax K' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hK'N, hK'acyc⟩)

/-- **Parent Deletion Cardinality Lemma:** if `K` maximizes cardinality among `R`-acyclic subsets
of `N`, then every `R`-acyclic subset `U ⊆ N` disjoint from `K` has at least `|U|` parents in `K`. -/
theorem card_le_parents_of_disjoint_acyclic [DecidableEq V] {R : V → V → Prop} {N K U : Finset V}
    (hK : IsMaxCardAcyclic R N K)
    (hUN : U ⊆ N) (hdisj : Disjoint K U) (hU : IsAcyclicOn R U) :
    U.card ≤ (parentsOn R K U).card := by
  let P : Finset V := parentsOn R K U
  let K' : Finset V := (K \ P) ∪ U
  have hK'_sub : K' ⊆ N := Finset.union_subset (Finset.sdiff_subset.trans hK.1) hUN
  have hK'_acyc : IsAcyclicOn R K' := isAcyclicOn_sdiff_parentsOn_union hK.2.1 hU
  have hK'_le : K'.card ≤ K.card := hK.2.2 K' hK'_sub hK'_acyc
  have hdisj' : Disjoint (K \ P) U := hdisj.mono_left Finset.sdiff_subset
  have hPsub : P ⊆ K := parentsOn_subset R K U
  have hcard' : K'.card = K.card - P.card + U.card := by
    rw [Finset.card_union_of_disjoint hdisj', Finset.card_sdiff]
    rw [Finset.inter_eq_left.mpr hPsub]
  have hPle : P.card ≤ K.card := Finset.card_le_card hPsub
  change U.card ≤ P.card
  omega

/-- Corollary of parent deletion for `U ⊆ N \ K`. -/
theorem card_le_parents_of_subset_sdiff_acyclic [DecidableEq V] {R : V → V → Prop} {N K U : Finset V}
    (hK : IsMaxCardAcyclic R N K)
    (hUsub : U ⊆ N \ K) (hU : IsAcyclicOn R U) :
    U.card ≤ (parentsOn R K U).card :=
  card_le_parents_of_disjoint_acyclic hK (hUsub.trans Finset.sdiff_subset)
    (Finset.disjoint_sdiff.mono_right hUsub) hU

/-- Every loopless vertex outside a max-cardinality acyclic set `K ⊆ N` has at least one parent
in `K`. -/
theorem exists_parent_of_mem_sdiff [DecidableEq V] {R : V → V → Prop} {N K : Finset V}
    (hK : IsMaxCardAcyclic R N K) {u : V} (huN : u ∈ N) (huK : u ∉ K) (hloop : ¬ R u u) :
    ∃ p ∈ K, R p u := by
  have hcard : 1 ≤ (parentsOn R K {u}).card := by
    have h := card_le_parents_of_disjoint_acyclic hK (Finset.singleton_subset_iff.mpr huN)
      (Finset.disjoint_singleton_right.mpr huK) (isAcyclicOn_singleton hloop)
    simpa using h
  rw [parentsOn_singleton] at hcard
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (inNbrsOn R K u).card)
  exact ⟨p, (mem_inNbrsOn.mp hp).1, (mem_inNbrsOn.mp hp).2⟩

/-- **Unique-Parent Injectivity:** in a relation oriented on `N`, two vertices in `N \ K` sharing
the same unique parent in a max-cardinality acyclic set `K` must be equal. -/
theorem uniqueParent_injective [DecidableEq V] {R : V → V → Prop} {N K : Finset V}
    (hK : IsMaxCardAcyclic R N K)
    (hori : ∀ a ∈ N, ∀ b ∈ N, R a b → ¬ R b a)
    {u₁ u₂ p : V}
    (hu₁N : u₁ ∈ N) (hu₁K : u₁ ∉ K)
    (hu₂N : u₂ ∈ N) (hu₂K : u₂ ∉ K)
    (hp₁ : inNbrsOn R K u₁ = {p}) (hp₂ : inNbrsOn R K u₂ = {p}) :
    u₁ = u₂ := by
  by_contra hne
  let U : Finset V := {u₁, u₂}
  have hUN : U ⊆ N := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu₁N
    · rw [Finset.mem_singleton.mp hx']; exact hu₂N
  have hdisj : Disjoint K U := by
    rw [Finset.disjoint_right]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu₁K
    · rw [Finset.mem_singleton.mp hx']; exact hu₂K
  have hUacyc : IsAcyclicOn R U :=
    isAcyclicOn_pair_of_oriented (fun a ha b hb => hori a (hUN ha) b (hUN hb))
  have hpar : parentsOn R K U = {p} := by
    have hUeq : U = {u₁} ∪ {u₂} := by ext x; simp [U]
    rw [hUeq, parentsOn_union, parentsOn_singleton, parentsOn_singleton, hp₁, hp₂, Finset.union_idempotent]
  have hle := card_le_parents_of_disjoint_acyclic hK hUN hdisj hUacyc
  rw [hpar, Finset.card_singleton, Finset.card_pair hne] at hle
  omega

/-- Unique-parent injectivity phrased directly via `inDegOn R K u ≤ 1`. -/
theorem uniqueParent_injective_of_inDegOn_le_one [DecidableEq V] {R : V → V → Prop}
    {N K : Finset V}
    (hK : IsMaxCardAcyclic R N K)
    (hori : ∀ a ∈ N, ∀ b ∈ N, R a b → ¬ R b a)
    {u₁ u₂ p : V}
    (hu₁N : u₁ ∈ N) (hu₁K : u₁ ∉ K)
    (hu₂N : u₂ ∈ N) (hu₂K : u₂ ∉ K)
    (hpK : p ∈ K) (hRp₁ : R p u₁) (hRp₂ : R p u₂)
    (hd₁ : inDegOn R K u₁ ≤ 1) (hd₂ : inDegOn R K u₂ ≤ 1) :
    u₁ = u₂ := by
  have hsing : ∀ {u : V}, R p u → inDegOn R K u ≤ 1 → inNbrsOn R K u = {p} := by
    intro u hR hd
    have hsub : {p} ⊆ inNbrsOn R K u :=
      Finset.singleton_subset_iff.mpr (mem_inNbrsOn.mpr ⟨hpK, hR⟩)
    exact (Finset.eq_of_subset_of_card_le hsub (by simpa [inDegOn] using hd)).symm
  exact uniqueParent_injective hK hori hu₁N hu₁K hu₂N hu₂K (hsing hRp₁ hd₁) (hsing hRp₂ hd₂)

/-- Predicate: `K` maximizes `(K.card, key K)` lexicographically among `R`-acyclic subsets of `N`. -/
def IsMaxCardLexAcyclic {α : Type*} [Preorder α] (R : V → V → Prop) (N : Finset V)
    (key : Finset V → α) (K : Finset V) : Prop :=
  IsMaxCardAcyclic R N K ∧
  ∀ K' ⊆ N, IsAcyclicOn R K' → K'.card = K.card → key K' ≤ key K

/-- Existence of a lexicographic `(K.card, key K)` maximizer for any linear-ordered tie-breaker. -/
theorem exists_isMaxCardLexAcyclic {α : Type*} [LinearOrder α] (R : V → V → Prop) (N : Finset V)
    (key : Finset V → α) :
    ∃ K : Finset V, IsMaxCardLexAcyclic R N key K := by
  obtain ⟨K₀, hK₀⟩ := exists_isMaxCardAcyclic R N
  let maxCands : Finset (Finset V) :=
    N.powerset.filter (fun S => IsAcyclicOn R S ∧ S.card = K₀.card)
  have hne : maxCands.Nonempty :=
    ⟨K₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hK₀.1, hK₀.2.1, rfl⟩⟩
  obtain ⟨K, hKmem, hKkey⟩ := maxCands.exists_max_image key hne
  rcases Finset.mem_filter.mp hKmem with ⟨hKpow, hKacyc, hKcard⟩
  refine ⟨K, ⟨Finset.mem_powerset.mp hKpow, hKacyc, fun K' hK'N hK'acyc => ?_⟩, ?_⟩
  · rw [hKcard]; exact hK₀.2.2 K' hK'N hK'acyc
  · intro K' hK'N hK'acyc hK'card
    exact hKkey K' (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hK'N, hK'acyc, hK'card.trans hKcard⟩)

/-- Single-vertex swap for a unique `K`-parent preserves acyclicity and cardinality. -/
lemma swap_uniqueParent_acyclic [DecidableEq V] {R : V → V → Prop} {K : Finset V}
    (hK : IsAcyclicOn R K) {u p : V} (huK : u ∉ K) (hloop : ¬ R u u)
    (hpK : p ∈ K) (hp : inNbrsOn R K u = {p}) :
    IsAcyclicOn R (insert u (K.erase p)) ∧ (insert u (K.erase p)).card = K.card := by
  have heq : insert u (K.erase p) = (K \ parentsOn R K {u}) ∪ {u} := by
    rw [parentsOn_singleton, hp]
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_singleton]
    tauto
  have hacyc : IsAcyclicOn R (insert u (K.erase p)) := by
    rw [heq]
    exact isAcyclicOn_sdiff_parentsOn_union hK (isAcyclicOn_singleton hloop)
  have hu_not_er : u ∉ K.erase p := fun h => huK (Finset.erase_subset p K h)
  have hcard : (insert u (K.erase p)).card = K.card := by
    rw [Finset.card_insert_of_notMem hu_not_er, Finset.card_erase_of_mem hpK]
    have hpos : 0 < K.card := Finset.card_pos.mpr ⟨p, hpK⟩
    omega
  exact ⟨hacyc, hcard⟩

/-- Lexicographic swap inequality for a unique `K`-parent. -/
theorem key_swap_le_of_uniqueParent [DecidableEq V] {α : Type*} [Preorder α]
    {R : V → V → Prop} {N K : Finset V} {key : Finset V → α}
    (hK : IsMaxCardLexAcyclic R N key K)
    {u p : V} (huN : u ∈ N) (huK : u ∉ K) (hloop : ¬ R u u)
    (hpK : p ∈ K) (hp : inNbrsOn R K u = {p}) :
    key (insert u (K.erase p)) ≤ key K := by
  obtain ⟨hacyc, hcard⟩ := swap_uniqueParent_acyclic hK.1.2.1 huK hloop hpK hp
  have hsub : insert u (K.erase p) ⊆ N :=
    Finset.insert_subset huN ((Finset.erase_subset p K).trans hK.1.1)
  exact hK.2 _ hsub hacyc hcard

/-- Three-level lexicographic optimizer maximizing `(|K|, |K ∩ P₁|, |K ∩ P₂|)` among `R`-acyclic
subsets of `N`. -/
def IsPrioritizedMaxAcyclic [DecidableEq V] (R : V → V → Prop) (N P₁ P₂ K : Finset V) : Prop :=
  IsMaxCardAcyclic R N K ∧
  (∀ K' ⊆ N, IsAcyclicOn R K' → K'.card = K.card → (K' ∩ P₁).card ≤ (K ∩ P₁).card) ∧
  (∀ K' ⊆ N, IsAcyclicOn R K' → K'.card = K.card → (K' ∩ P₁).card = (K ∩ P₁).card →
    (K' ∩ P₂).card ≤ (K ∩ P₂).card)

/-- Existence of a three-level lexicographic optimizer `(|K|, |K ∩ P₁|, |K ∩ P₂|)`. -/
theorem exists_isPrioritizedMaxAcyclic [DecidableEq V] (R : V → V → Prop) (N P₁ P₂ : Finset V) :
    ∃ K : Finset V, IsPrioritizedMaxAcyclic R N P₁ P₂ K := by
  obtain ⟨K₁, hK₁⟩ := exists_isMaxCardLexAcyclic R N (fun S => (S ∩ P₁).card)
  let topCands : Finset (Finset V) :=
    N.powerset.filter (fun S =>
      IsAcyclicOn R S ∧ S.card = K₁.card ∧ (S ∩ P₁).card = (K₁ ∩ P₁).card)
  have hne : topCands.Nonempty :=
    ⟨K₁, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hK₁.1.1, hK₁.1.2.1, rfl, rfl⟩⟩
  obtain ⟨K, hKmem, hKmax₂⟩ := topCands.exists_max_image (fun S => (S ∩ P₂).card) hne
  rcases Finset.mem_filter.mp hKmem with ⟨hKpow, hKacyc, hKcard, hKP₁⟩
  refine ⟨K, ⟨Finset.mem_powerset.mp hKpow, hKacyc, fun K' hK'N hK'acyc => ?_⟩, ?_, ?_⟩
  · rw [hKcard]; exact hK₁.1.2.2 K' hK'N hK'acyc
  · intro K' hK'N hK'acyc hK'card
    rw [hKP₁]
    exact hK₁.2 K' hK'N hK'acyc (hK'card.trans hKcard)
  · intro K' hK'N hK'acyc hK'card hK'P₁
    exact hKmax₂ K' (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hK'N, hK'acyc, hK'card.trans hKcard, hK'P₁.trans hKP₁⟩)

/-- Helper: cardinality of `(insert u (K.erase p)) ∩ P` when `u ∈ P \ K` and `p ∈ K \ P`. -/
private lemma card_swap_inter_of_mem_notMem [DecidableEq V] {K P : Finset V} {u p : V}
    (huK : u ∉ K) (huP : u ∈ P) (hpP : p ∉ P) :
    (insert u (K.erase p) ∩ P).card = (K ∩ P).card + 1 := by
  have heq : insert u (K.erase p) ∩ P = insert u (K ∩ P) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨_, hxK⟩, hxP⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxK, hxP⟩
    · rintro (rfl | ⟨hxK, hxP⟩)
      · exact ⟨Or.inl rfl, huP⟩
      · refine ⟨Or.inr ⟨?_, hxK⟩, hxP⟩
        rintro rfl
        exact hpP hxP
  rw [heq, Finset.card_insert_of_notMem (fun h => huK (Finset.mem_inter.mp h).1)]

/-- Helper: cardinality of `(insert u (K.erase p)) ∩ P` when `u ∈ P \ K` and `p ∈ K ∩ P`. -/
private lemma card_swap_inter_of_mem_mem [DecidableEq V] {K P : Finset V} {u p : V}
    (huK : u ∉ K) (huP : u ∈ P) (hpK : p ∈ K) (hpP : p ∈ P) :
    (insert u (K.erase p) ∩ P).card = (K ∩ P).card := by
  have heq : insert u (K.erase p) ∩ P = insert u ((K ∩ P).erase p) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hxp, hxK⟩, hxP⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxp, hxK, hxP⟩
    · rintro (rfl | ⟨hxp, hxK, hxP⟩)
      · exact ⟨Or.inl rfl, huP⟩
      · exact ⟨Or.inr ⟨hxp, hxK⟩, hxP⟩
  have hu_not : u ∉ (K ∩ P).erase p := fun h =>
    huK (Finset.mem_inter.mp (Finset.erase_subset p (K ∩ P) h)).1
  have hp_mem : p ∈ K ∩ P := Finset.mem_inter.mpr ⟨hpK, hpP⟩
  rw [heq, Finset.card_insert_of_notMem hu_not, Finset.card_erase_of_mem hp_mem]
  have hpos : 0 < (K ∩ P).card := Finset.card_pos.mpr ⟨p, hp_mem⟩
  omega

/-- First-priority tie-break preservation: if `u ∈ P₁ \ K` has a unique `K`-parent `p`,
then `p ∈ P₁`. -/
theorem uniqueParent_mem_first_class [DecidableEq V] {R : V → V → Prop} {N P₁ P₂ K : Finset V}
    (hK : IsPrioritizedMaxAcyclic R N P₁ P₂ K)
    {u p : V} (huN : u ∈ N) (huK : u ∉ K) (hloop : ¬ R u u) (huP₁ : u ∈ P₁)
    (hpK : p ∈ K) (hp : inNbrsOn R K u = {p}) :
    p ∈ P₁ := by
  by_contra hpP₁
  obtain ⟨hacyc, hcard⟩ := swap_uniqueParent_acyclic hK.1.2.1 huK hloop hpK hp
  have hsub : insert u (K.erase p) ⊆ N :=
    Finset.insert_subset huN ((Finset.erase_subset p K).trans hK.1.1)
  have hle := hK.2.1 _ hsub hacyc hcard
  rw [card_swap_inter_of_mem_notMem huK huP₁ hpP₁] at hle
  omega

/-- Second-priority tie-break preservation: if `u ∈ (P₁ ∩ P₂) \ K` has a unique `K`-parent `p`,
then `p ∈ P₁` and `p ∈ P₂`. -/
theorem uniqueParent_mem_second_class [DecidableEq V] {R : V → V → Prop} {N P₁ P₂ K : Finset V}
    (hK : IsPrioritizedMaxAcyclic R N P₁ P₂ K)
    {u p : V} (huN : u ∈ N) (huK : u ∉ K) (hloop : ¬ R u u) (huP₁ : u ∈ P₁) (huP₂ : u ∈ P₂)
    (hpK : p ∈ K) (hp : inNbrsOn R K u = {p}) :
    p ∈ P₁ ∧ p ∈ P₂ := by
  have hpP₁ : p ∈ P₁ := uniqueParent_mem_first_class hK huN huK hloop huP₁ hpK hp
  refine ⟨hpP₁, ?_⟩
  by_contra hpP₂
  obtain ⟨hacyc, hcard⟩ := swap_uniqueParent_acyclic hK.1.2.1 huK hloop hpK hp
  have hsub : insert u (K.erase p) ⊆ N :=
    Finset.insert_subset huN ((Finset.erase_subset p K).trans hK.1.1)
  have hP₁eq : (insert u (K.erase p) ∩ P₁).card = (K ∩ P₁).card :=
    card_swap_inter_of_mem_mem huK huP₁ hpK hpP₁
  have hle := hK.2.2 _ hsub hacyc hcard hP₁eq
  rw [card_swap_inter_of_mem_notMem huK huP₂ hpP₂] at hle
  omega

/-- In any left-unique relation `r`, the backward-reachable ancestors of a vertex `z` are totally
ordered by `ReflTransGen r`. -/
lemma reflTransGen_total_of_left_unique {r : V → V → Prop}
    (hluniq : ∀ a b c, r a c → r b c → a = b) {x y z : V}
    (hx : Relation.ReflTransGen r x z) (hy : Relation.ReflTransGen r y z) :
    Relation.ReflTransGen r x y ∨ Relation.ReflTransGen r y x := by
  induction hx generalizing y with
  | refl => exact Or.inr hy
  | @tail a c hxa hac ih =>
    cases hy with
    | refl => exact Or.inl (Relation.TransGen.to_reflTransGen
        (Relation.TransGen.tail' hxa hac))
    | tail hyb hbc =>
      have hab : a = _ := hluniq a _ c hac hbc
      subst hab
      exact ih hyb

/-- **Forced Inclusion of Acyclic Low-Indegree Priority Class:**
If `K` maximizes `(|K|, |K ∩ P₁|, |K ∩ P₂|)` lexicographically among `R`-acyclic subsets of `N`,
where `P₂ ⊆ P₁`, `P₂ ⊆ N`, `P₂` is `R`-acyclic, and every vertex of `P₂` has indegree at most `1`
in `N`, then `P₂ ⊆ K`. -/
theorem subset_of_acyclic_inDegOn_le_one_priority [DecidableEq V] {R : V → V → Prop}
    {N P₁ P₂ K : Finset V}
    (hK : IsPrioritizedMaxAcyclic R N P₁ P₂ K)
    (hP₂N : P₂ ⊆ N) (hP₂P₁ : P₂ ⊆ P₁)
    (hP₂acyc : IsAcyclicOn R P₂)
    (hP₂in : ∀ w ∈ P₂, inDegOn R N w ≤ 1) :
    P₂ ⊆ K := by
  intro v hvP₂
  by_contra hvK
  let anc : Finset V := P₂.filter (fun w => Relation.ReflTransGen (stepOn R P₂) w v)
  have hv_anc : v ∈ anc := Finset.mem_filter.mpr ⟨hvP₂, Relation.ReflTransGen.refl⟩
  have hanc_sub : anc ⊆ P₂ := Finset.filter_subset _ P₂
  obtain ⟨s, hs_anc, hs_src⟩ := exists_source_of_isAcyclicOn ⟨v, hv_anc⟩ (hP₂acyc.mono hanc_sub)
  have hsP₂ : s ∈ P₂ := hanc_sub hs_anc
  have hluniq : ∀ a b c, stepOn R P₂ a c → stepOn R P₂ b c → a = b := by
    intro a b c hac hbc
    have ha : a ∈ inNbrsOn R N c := mem_inNbrsOn.mpr ⟨hP₂N hac.1, hac.2.2⟩
    have hb : b ∈ inNbrsOn R N c := mem_inNbrsOn.mpr ⟨hP₂N hbc.1, hbc.2.2⟩
    have hcard : (inNbrsOn R N c).card ≤ 1 := hP₂in c hac.2.1
    exact Finset.card_le_one.mp hcard a ha b hb
  have hs_reach : ∀ x ∈ anc, Relation.ReflTransGen (stepOn R P₂) s x := by
    intro x hx
    rcases reflTransGen_total_of_left_unique hluniq
      (Finset.mem_filter.mp hs_anc).2 (Finset.mem_filter.mp hx).2 with h | h
    · exact h
    · cases h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hys =>
        have hy_anc : _ ∈ anc := Finset.mem_filter.mpr
          ⟨hys.1, Relation.ReflTransGen.head hys (Finset.mem_filter.mp hs_anc).2⟩
        exact False.elim (hs_src _ hy_anc hys.2.2)
  have hentry : ∀ u ∈ N, u ∉ anc → ∀ x ∈ anc, R u x → x = s ∧ u ∈ inNbrsOn R N s := by
    intro u huN huNot x hx hRux
    have hxs : x = s := by
      by_contra hne
      cases hreach : hs_reach x hx with
      | refl => exact hne rfl
      | tail _ hwx =>
        have hw_anc : _ ∈ anc := Finset.mem_filter.mpr
          ⟨hwx.1, Relation.ReflTransGen.head hwx (Finset.mem_filter.mp hx).2⟩
        have hu_in : u ∈ inNbrsOn R N x := mem_inNbrsOn.mpr ⟨huN, hRux⟩
        have hw_in : _ ∈ inNbrsOn R N x := mem_inNbrsOn.mpr ⟨hP₂N hwx.1, hwx.2.2⟩
        have huw : u = _ := Finset.card_le_one.mp (hP₂in x (hanc_sub hx)) u hu_in _ hw_in
        exact huNot (huw ▸ hw_anc)
    subst hxs
    exact ⟨rfl, mem_inNbrsOn.mpr ⟨huN, hRux⟩⟩
  have hacyc_of_no_entry : ∀ K' : Finset V, K' ⊆ N → K' \ anc ⊆ K →
      (∀ u ∈ K' \ anc, u ∉ inNbrsOn R N s) → IsAcyclicOn R K' := by
    intro K' hK'N hK'K hno_s
    have hsplit : K' = (K' \ anc) ∪ (K' ∩ anc) := (Finset.sdiff_union_inter K' anc).symm
    rw [hsplit]
    refine isAcyclicOn_union_of_no_arcs_into (hK.1.2.1.mono hK'K)
      (hP₂acyc.mono (Finset.inter_subset_right.trans hanc_sub)) ?_
    intro u hu x hx hRux
    have hu_sdiff := Finset.mem_sdiff.mp hu
    exact hno_s u hu (hentry u (hK'N hu_sdiff.1) hu_sdiff.2 x (Finset.mem_inter.mp hx).2 hRux).2
  by_cases hpred : (inNbrsOn R N s).Nonempty
  · obtain ⟨q, hq_in⟩ := hpred
    have hq_uniq : ∀ u ∈ inNbrsOn R N s, u = q := fun u hu =>
      Finset.card_le_one.mp (hP₂in s hsP₂) u hu q hq_in
    have hq_notP₂ : q ∉ P₂ := by
      intro hqP₂
      have hq_anc : q ∈ anc := Finset.mem_filter.mpr
        ⟨hqP₂, Relation.ReflTransGen.head ⟨hqP₂, hsP₂, (mem_inNbrsOn.mp hq_in).2⟩
          (Finset.mem_filter.mp hs_anc).2⟩
      exact hs_src q hq_anc (mem_inNbrsOn.mp hq_in).2
    by_cases hqK : q ∈ K
    · let K' : Finset V := insert v (K.erase q)
      have hK'N : K' ⊆ N := Finset.insert_subset (hP₂N hvP₂) ((Finset.erase_subset q K).trans hK.1.1)
      have hK'K : K' \ anc ⊆ K := by
        intro u hu
        rcases Finset.mem_sdiff.mp hu with ⟨huK', huNot⟩
        rcases Finset.mem_insert.mp huK' with rfl | huEr
        · exact False.elim (huNot hv_anc)
        · exact Finset.erase_subset q K huEr
      have hno_s : ∀ u ∈ K' \ anc, u ∉ inNbrsOn R N s := by
        intro u hu hu_in
        have huq : u = q := hq_uniq u hu_in
        subst huq
        rcases Finset.mem_sdiff.mp hu with ⟨huK', huNot⟩
        rcases Finset.mem_insert.mp huK' with rfl | huEr
        · exact huNot hv_anc
        · exact (Finset.mem_erase.mp huEr).1 rfl
      have hK'acyc : IsAcyclicOn R K' := hacyc_of_no_entry K' hK'N hK'K hno_s
      have hv_not_er : v ∉ K.erase q := fun h => hvK (Finset.erase_subset q K h)
      have hK'card : K'.card = K.card := by
        rw [Finset.card_insert_of_notMem hv_not_er, Finset.card_erase_of_mem hqK]
        have hpos : 0 < K.card := Finset.card_pos.mpr ⟨q, hqK⟩
        omega
      by_cases hqP₁ : q ∈ P₁
      · have hP₁eq : (K' ∩ P₁).card = (K ∩ P₁).card :=
          card_swap_inter_of_mem_mem hvK (hP₂P₁ hvP₂) hqK hqP₁
        have hle := hK.2.2 K' hK'N hK'acyc hK'card hP₁eq
        rw [card_swap_inter_of_mem_notMem hvK hvP₂ hq_notP₂] at hle
        omega
      · have hle := hK.2.1 K' hK'N hK'acyc hK'card
        rw [card_swap_inter_of_mem_notMem hvK (hP₂P₁ hvP₂) hqP₁] at hle
        omega
    · let K' : Finset V := insert v K
      have hK'N : K' ⊆ N := Finset.insert_subset (hP₂N hvP₂) hK.1.1
      have hK'K : K' \ anc ⊆ K := by
        intro u hu
        rcases Finset.mem_sdiff.mp hu with ⟨huK', huNot⟩
        exact (Finset.mem_insert.mp huK').resolve_left (fun h => huNot (h ▸ hv_anc))
      have hno_s : ∀ u ∈ K' \ anc, u ∉ inNbrsOn R N s := fun u hu hu_in =>
        hqK (hq_uniq u hu_in ▸ hK'K hu)
      have hK'acyc : IsAcyclicOn R K' := hacyc_of_no_entry K' hK'N hK'K hno_s
      have hle := hK.1.2.2 K' hK'N hK'acyc
      rw [Finset.card_insert_of_notMem hvK] at hle
      omega
  · let K' : Finset V := insert v K
    have hK'N : K' ⊆ N := Finset.insert_subset (hP₂N hvP₂) hK.1.1
    have hK'K : K' \ anc ⊆ K := by
      intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨huK', huNot⟩
      exact (Finset.mem_insert.mp huK').resolve_left (fun h => huNot (h ▸ hv_anc))
    have hno_s : ∀ u ∈ K' \ anc, u ∉ inNbrsOn R N s := fun u _ hu_in => hpred ⟨u, hu_in⟩
    have hK'acyc : IsAcyclicOn R K' := hacyc_of_no_entry K' hK'N hK'K hno_s
    have hle := hK.1.2.2 K' hK'N hK'acyc
    rw [Finset.card_insert_of_notMem hvK] at hle
    omega

end ParentDeletion

/-! ## Section 3: Path Compression with Exceptional Roots -/

section PathCompression

variable {V : Type*}

/-- Reachability from a root `u` into `D` via an initial arc `u → x` into `D` followed by a
(possibly empty) directed path staying inside `D`. -/
def reachesInD (R : V → V → Prop) (D : Finset V) (u y : V) : Prop :=
  ∃ x ∈ D, R u x ∧ Relation.ReflTransGen (stepOn R D) x y

/-- The internal-vertex basin of root `u` inside `D`. -/
noncomputable def internalBasin (R : V → V → Prop) (D : Finset V) (u : V) : Finset V :=
  D.filter (fun y => reachesInD R D u y)

/-- Lengthened (`length ≥ 2`) compressed arc `u → x →* y → v` with all internal vertices in `D`. -/
def compressLong (R : V → V → Prop) (D : Finset V) (u v : V) : Prop :=
  ∃ y ∈ D, reachesInD R D u y ∧ R y v

/-- Compressed relation on roots `B` through internal vertices `D`: keeps direct arcs,
lengthened paths through `D`, self-loops, and both directions of digons. -/
def compressThrough (R : V → V → Prop) (B D : Finset V) (u v : V) : Prop :=
  u ∈ B ∧ v ∈ B ∧ (R u v ∨ compressLong R D u v)

/-- Loop roots: `u ∈ B` having a compressed self-loop. -/
noncomputable def loopRoots (R : V → V → Prop) (B D : Finset V) : Finset V :=
  B.filter (fun u => compressThrough R B D u u)

/-- Nonloop roots: `u ∈ B` without a compressed self-loop. -/
noncomputable def nonloopRoots (R : V → V → Prop) (B D : Finset V) : Finset V :=
  B.filter (fun u => ¬ compressThrough R B D u u)

/-- Extended (exceptional) roots: `u ∈ B` starting at least one lengthened compressed path
through `D` to some root `v ∈ B`. -/
noncomputable def extendedRoots (R : V → V → Prop) (B D : Finset V) : Finset V :=
  B.filter (fun u => ∃ v ∈ B, compressLong R D u v)

/-- Exceptional nonloop roots: nonloop roots that start a lengthened path through `D` to a root. -/
noncomputable def exceptionalNonloopRoots [DecidableEq V] (R : V → V → Prop)
    (B D : Finset V) : Finset V :=
  extendedRoots R B D \ loopRoots R B D

/-- Ordinary roots: roots that start no lengthened path through `D` to any root. -/
noncomputable def ordinaryRoots [DecidableEq V] (R : V → V → Prop)
    (B D : Finset V) : Finset V :=
  B \ extendedRoots R B D

lemma reachesInD_mem {R : V → V → Prop} {D : Finset V} {u y : V}
    (h : reachesInD R D u y) : y ∈ D := by
  rcases h with ⟨x, hxD, _, hpath⟩
  cases hpath with
  | refl => exact hxD
  | tail _ hstep => exact hstep.2.1

@[simp]
lemma mem_internalBasin {R : V → V → Prop} {D : Finset V} {u y : V} :
    y ∈ internalBasin R D u ↔ reachesInD R D u y := by
  simp only [internalBasin, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨reachesInD_mem h, h⟩⟩

lemma internalBasin_subset (R : V → V → Prop) (D : Finset V) (u : V) :
    internalBasin R D u ⊆ D :=
  Finset.filter_subset _ D

lemma nonloopRoots_eq_sdiff [DecidableEq V] (R : V → V → Prop) (B D : Finset V) :
    nonloopRoots R B D = B \ loopRoots R B D := by
  ext u
  simp [nonloopRoots, loopRoots]
  tauto

lemma loopRoots_subset_extendedRoots {R : V → V → Prop} {B D : Finset V}
    (hloop : ∀ u ∈ B, ¬ R u u) :
    loopRoots R B D ⊆ extendedRoots R B D := by
  intro u hu
  rcases Finset.mem_filter.mp hu with ⟨huB, hcomp⟩
  refine Finset.mem_filter.mpr ⟨huB, u, huB, ?_⟩
  exact hcomp.2.2.resolve_left (hloop u huB)

lemma nonloopRoots_eq_union_ordinary_exceptional [DecidableEq V] {R : V → V → Prop}
    {B D : Finset V} (hloop : ∀ u ∈ B, ¬ R u u) :
    nonloopRoots R B D = ordinaryRoots R B D ∪ exceptionalNonloopRoots R B D := by
  have hsub := loopRoots_subset_extendedRoots (D := D) hloop
  ext u
  simp only [nonloopRoots, ordinaryRoots, exceptionalNonloopRoots, extendedRoots, loopRoots,
    Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨huB, hnotloop⟩
    by_cases hext : ∃ v ∈ B, compressLong R D u v
    · exact Or.inr ⟨⟨huB, hext⟩, fun h => hnotloop h.2⟩
    · exact Or.inl ⟨huB, fun h => hext h.2⟩
  · rintro (⟨huB, hnotext⟩ | ⟨⟨huB, _⟩, hnotloop⟩)
    · refine ⟨huB, fun hcomp => hnotext ?_⟩
      exact Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨huB, hcomp⟩))
    · exact ⟨huB, fun hcomp => hnotloop ⟨huB, hcomp⟩⟩

lemma disjoint_ordinaryRoots_exceptionalNonloopRoots [DecidableEq V] (R : V → V → Prop)
    (B D : Finset V) :
    Disjoint (ordinaryRoots R B D) (exceptionalNonloopRoots R B D) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_sdiff.mp hu2).1

/-- On ordinary roots, compressed adjacency agrees identically with the original relation `R`. -/
lemma ordinaryRoots_compressThrough_iff [DecidableEq V] {R : V → V → Prop} {B D : Finset V}
    {u v : V} (hu : u ∈ ordinaryRoots R B D) (hv : v ∈ ordinaryRoots R B D) :
    compressThrough R B D u v ↔ R u v := by
  have huB : u ∈ B := (Finset.mem_sdiff.mp hu).1
  have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
  have hnotext : u ∉ extendedRoots R B D := (Finset.mem_sdiff.mp hu).2
  constructor
  · intro hcomp
    rcases hcomp.2.2 with hR | hlong
    · exact hR
    · exact False.elim (hnotext (Finset.mem_filter.mpr ⟨huB, v, hvB, hlong⟩))
  · intro hR
    exact ⟨huB, hvB, Or.inl hR⟩

/-- **Backward Uniqueness of Root Basins:** when `D` is disjoint from `B` and every vertex of `D`
has indegree at most `1` in `B ∪ D`, each vertex of `D` is reachable from at most one root in `B`. -/
theorem reachesInD_root_unique [DecidableEq V] {R : V → V → Prop} {B D : Finset V}
    (hdisj : Disjoint B D)
    (hD_in : ∀ d ∈ D, inDegOn R (B ∪ D) d ≤ 1)
    {u₁ u₂ y : V} (hu₁ : u₁ ∈ B) (hu₂ : u₂ ∈ B)
    (h₁ : reachesInD R D u₁ y) (h₂ : reachesInD R D u₂ y) :
    u₁ = u₂ := by
  rcases h₁ with ⟨x₁, hx₁D, hRx₁, hp₁⟩
  rcases h₂ with ⟨x₂, hx₂D, hRx₂, hp₂⟩
  induction hp₁ generalizing x₂ with
  | refl =>
    cases hp₂ with
    | refl =>
      have hm₁ : u₁ ∈ inNbrsOn R (B ∪ D) x₁ :=
        mem_inNbrsOn.mpr ⟨Finset.mem_union_left D hu₁, hRx₁⟩
      have hm₂ : u₂ ∈ inNbrsOn R (B ∪ D) x₁ :=
        mem_inNbrsOn.mpr ⟨Finset.mem_union_left D hu₂, hRx₂⟩
      exact Finset.card_le_one.mp (hD_in x₁ hx₁D) u₁ hm₁ u₂ hm₂
    | tail _ hstep₂ =>
      have hm₁ : u₁ ∈ inNbrsOn R (B ∪ D) x₁ :=
        mem_inNbrsOn.mpr ⟨Finset.mem_union_left D hu₁, hRx₁⟩
      have hm₂ : _ ∈ inNbrsOn R (B ∪ D) x₁ :=
        mem_inNbrsOn.mpr ⟨Finset.mem_union_right B hstep₂.1, hstep₂.2.2⟩
      have heq : u₁ = _ := Finset.card_le_one.mp (hD_in x₁ hx₁D) u₁ hm₁ _ hm₂
      exact False.elim (Finset.disjoint_left.mp hdisj hu₁ (heq ▸ hstep₂.1))
  | @tail z₁ w _ hstep₁ ih =>
    cases hp₂ with
    | refl =>
      have hm₁ : z₁ ∈ inNbrsOn R (B ∪ D) w :=
        mem_inNbrsOn.mpr ⟨Finset.mem_union_right B hstep₁.1, hstep₁.2.2⟩
      have hm₂ : u₂ ∈ inNbrsOn R (B ∪ D) w :=
        mem_inNbrsOn.mpr ⟨Finset.mem_union_left D hu₂, hRx₂⟩
      have heq : z₁ = u₂ := Finset.card_le_one.mp (hD_in w hstep₁.2.1) z₁ hm₁ u₂ hm₂
      exact False.elim (Finset.disjoint_left.mp hdisj hu₂ (heq ▸ hstep₁.1))
    | tail hp₂' hstep₂ =>
      have hm₁ : z₁ ∈ inNbrsOn R (B ∪ D) w :=
        mem_inNbrsOn.mpr ⟨Finset.mem_union_right B hstep₁.1, hstep₁.2.2⟩
      have hm₂ : _ ∈ inNbrsOn R (B ∪ D) w :=
        mem_inNbrsOn.mpr ⟨Finset.mem_union_right B hstep₂.1, hstep₂.2.2⟩
      have hz : z₁ = _ := Finset.card_le_one.mp (hD_in w hstep₁.2.1) z₁ hm₁ _ hm₂
      subst hz
      exact ih x₂ hx₂D hRx₂ hp₂'

/-- Distinct roots have pairwise disjoint internal basins in `D`. -/
theorem internalBasin_disjoint [DecidableEq V] {R : V → V → Prop} {B D : Finset V}
    (hdisj : Disjoint B D)
    (hD_in : ∀ d ∈ D, inDegOn R (B ∪ D) d ≤ 1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ B) (hu₂ : u₂ ∈ B) (hne : u₁ ≠ u₂) :
    Disjoint (internalBasin R D u₁) (internalBasin R D u₂) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  exact hne (reachesInD_root_unique hdisj hD_in hu₁ hu₂
    (mem_internalBasin.mp hy₁) (mem_internalBasin.mp hy₂))

/-- No compressed path starting from a root in `B` can enter a subset `C ⊆ D` every vertex of
which already receives an incoming arc from inside `C`. -/
theorem internalBasin_disjoint_of_all_have_pred [DecidableEq V] {R : V → V → Prop}
    {B D C : Finset V}
    (hdisj : Disjoint B D) (hCD : C ⊆ D)
    (hD_in : ∀ d ∈ D, inDegOn R (B ∪ D) d ≤ 1)
    (hC_pred : ∀ c ∈ C, ∃ c' ∈ C, R c' c)
    {u : V} (huB : u ∈ B) :
    Disjoint (internalBasin R D u) C := by
  rw [Finset.disjoint_left]
  intro y hyB hyC
  rcases mem_internalBasin.mp hyB with ⟨x, hxD, hRux, hpath⟩
  clear hyB
  induction hpath with
  | refl =>
    obtain ⟨c', hc'C, hRc'x⟩ := hC_pred x hyC
    have hm₁ : u ∈ inNbrsOn R (B ∪ D) x := mem_inNbrsOn.mpr ⟨Finset.mem_union_left D huB, hRux⟩
    have hm₂ : c' ∈ inNbrsOn R (B ∪ D) x :=
      mem_inNbrsOn.mpr ⟨Finset.mem_union_right B (hCD hc'C), hRc'x⟩
    have heq : u = c' := Finset.card_le_one.mp (hD_in x hxD) u hm₁ c' hm₂
    exact Finset.disjoint_left.mp hdisj huB (heq ▸ hCD hc'C)
  | @tail z w _ hzw ih =>
    obtain ⟨c', hc'C, hRc'w⟩ := hC_pred w hyC
    have hm₁ : z ∈ inNbrsOn R (B ∪ D) w :=
      mem_inNbrsOn.mpr ⟨Finset.mem_union_right B hzw.1, hzw.2.2⟩
    have hm₂ : c' ∈ inNbrsOn R (B ∪ D) w :=
      mem_inNbrsOn.mpr ⟨Finset.mem_union_right B (hCD hc'C), hRc'w⟩
    have heq : z = c' := Finset.card_le_one.mp (hD_in w hzw.2.1) z hm₁ c' hm₂
    exact ih (heq ▸ hc'C)

/-- **Compressed Indegree Bound:** every root `v ∈ B` has compressed indegree at most its
original indegree in `B ∪ D`. -/
theorem indegree_compression_le [DecidableEq V] {R : V → V → Prop} {B D : Finset V}
    (hdisj : Disjoint B D)
    (hD_in : ∀ d ∈ D, inDegOn R (B ∪ D) d ≤ 1)
    (v : V) :
    inDegOn (compressThrough R B D) B v ≤ inDegOn R (B ∪ D) v := by
  let S : Finset V := inNbrsOn (compressThrough R B D) B v
  have hw_ex : ∀ u : {x // x ∈ S}, ∃ w ∈ inNbrsOn R (B ∪ D) v,
      w = u.1 ∨ w ∈ internalBasin R D u.1 := by
    rintro ⟨u, hu⟩
    rcases mem_inNbrsOn.mp hu with ⟨huB, hcomp⟩
    rcases hcomp.2.2 with hRuv | ⟨y, hyD, hreach, hRyv⟩
    · exact ⟨u, mem_inNbrsOn.mpr ⟨Finset.mem_union_left D huB, hRuv⟩, Or.inl rfl⟩
    · exact ⟨y, mem_inNbrsOn.mpr ⟨Finset.mem_union_right B hyD, hRyv⟩,
        Or.inr (mem_internalBasin.mpr hreach)⟩
  choose f hf_in hf_case using hw_ex
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ heq
    have hu₁B : u₁.1 ∈ B := (mem_inNbrsOn.mp u₁.2).1
    have hu₂B : u₂.1 ∈ B := (mem_inNbrsOn.mp u₂.2).1
    apply Subtype.ext
    rcases hf_case u₁ with h1 | h1 <;> rcases hf_case u₂ with h2 | h2
    · exact h1.symm.trans (heq.trans h2)
    · exfalso
      have hmemD : u₁.1 ∈ D := internalBasin_subset R D u₂.1 (h1 ▸ heq.symm ▸ h2)
      exact Finset.disjoint_left.mp hdisj hu₁B hmemD
    · exfalso
      have hmemD : u₂.1 ∈ D := internalBasin_subset R D u₁.1 (h2 ▸ heq ▸ h1)
      exact Finset.disjoint_left.mp hdisj hu₂B hmemD
    · exact reachesInD_root_unique hdisj hD_in hu₁B hu₂B
        (mem_internalBasin.mp h1) (mem_internalBasin.mp (heq ▸ h2))
  have hcard : S.card ≤ (inNbrsOn R (B ∪ D) v).card := by
    have hsub : (Finset.univ : Finset {x // x ∈ S}).image f ⊆ inNbrsOn R (B ∪ D) v := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
      exact hf_in u
    calc S.card
        = Fintype.card {x // x ∈ S} := (Fintype.card_coe S).symm
      _ = ((Finset.univ : Finset {x // x ∈ S}).image f).card := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
      _ ≤ (inNbrsOn R (B ∪ D) v).card := Finset.card_le_card hsub
  exact hcard

/-- Every exceptional nonloop root sends an arc to an internal vertex in its own basin in `D`. -/
lemma exceptionalNonloop_exists_internal [DecidableEq V] {R : V → V → Prop} {B D : Finset V}
    {u : V} (hu : u ∈ exceptionalNonloopRoots R B D) :
    ∃ x ∈ internalBasin R D u, R u x := by
  have hext := (Finset.mem_sdiff.mp hu).1
  rcases (Finset.mem_filter.mp hext).2 with ⟨_, _, _, _, ⟨x, hxD, hRux, _⟩, _⟩
  exact ⟨x, mem_internalBasin.mpr ⟨x, hxD, hRux, Relation.ReflTransGen.refl⟩, hRux⟩

/-- In an oriented relation on `B ∪ D`, every loop root has at least two distinct consecutive
internal vertices `x₁ → x₂` inside its basin in `D` (in particular `|(internalBasin R D u)| ≥ 2`). -/
theorem loopRoot_exists_two_internal [DecidableEq V] {R : V → V → Prop} {B D : Finset V}
    (hori : ∀ a ∈ B ∪ D, ∀ b ∈ B ∪ D, R a b → ¬ R b a)
    {u : V} (hu : u ∈ loopRoots R B D) :
    ∃ x₁ ∈ internalBasin R D u, ∃ x₂ ∈ internalBasin R D u,
      x₁ ≠ x₂ ∧ R u x₁ ∧ R x₁ x₂ := by
  rcases Finset.mem_filter.mp hu with ⟨huB, hcomp⟩
  have hnotloop : ¬ R u u := fun h =>
    hori u (Finset.mem_union_left D huB) u (Finset.mem_union_left D huB) h h
  rcases hcomp.2.2.resolve_left hnotloop with ⟨y, hyD, ⟨x₁, hx₁D, hRux₁, hpath⟩, hRyu⟩
  have hx₁_ne_y : x₁ ≠ y := by
    rintro rfl
    exact hori u (Finset.mem_union_left D huB) x₁ (Finset.mem_union_right B hx₁D) hRux₁ hRyu
  rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨b, hab, _⟩
  · exact False.elim (hx₁_ne_y rfl)
  · have hx₁_ne_b : x₁ ≠ b := by
      rintro rfl
      exact hori x₁ (Finset.mem_union_right B hx₁D) x₁ (Finset.mem_union_right B hx₁D)
        hab.2.2 hab.2.2
    refine ⟨x₁, mem_internalBasin.mpr ⟨x₁, hx₁D, hRux₁, Relation.ReflTransGen.refl⟩,
      b, mem_internalBasin.mpr ⟨x₁, hx₁D, hRux₁, Relation.ReflTransGen.single hab⟩,
      hx₁_ne_b, hRux₁, hab.2.2⟩

/-- Cardinality corollary: in an oriented relation, every loop root's internal basin has size
at least `2`. -/
lemma two_le_card_internalBasin_of_loopRoot [DecidableEq V] {R : V → V → Prop} {B D : Finset V}
    (hori : ∀ a ∈ B ∪ D, ∀ b ∈ B ∪ D, R a b → ¬ R b a)
    {u : V} (hu : u ∈ loopRoots R B D) :
    2 ≤ (internalBasin R D u).card := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne, _, _⟩ := loopRoot_exists_two_internal hori hu
  have hsub : ({x₁, x₂} : Finset V) ⊆ internalBasin R D u := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx₁
    · rw [Finset.mem_singleton.mp hz']; exact hx₂
  calc 2 = ({x₁, x₂} : Finset V).card := (Finset.card_pair hne).symm
    _ ≤ (internalBasin R D u).card := Finset.card_le_card hsub

/-- **Acyclicity Lifting Through Compression:** any subset `A ⊆ B` that is acyclic in the
compressed relation `compressThrough R B D` lifts with all of `D` to an `R`-acyclic subset
`A ∪ D`. -/
theorem lift_acyclic_compression [DecidableEq V] {R : V → V → Prop} {B D A : Finset V}
    (hAB : A ⊆ B) (hD_acyc : IsAcyclicOn R D)
    (hA_comp : IsAcyclicOn (compressThrough R B D) A) :
    IsAcyclicOn R (A ∪ D) := by
  have hseg : ∀ (m : ℕ), 0 < m → ∀ (g : ℕ → V),
      g 0 ∈ A → g m ∈ A → (∀ t < m, stepOn R (A ∪ D) (g t) (g (t + 1))) →
      Relation.TransGen (stepOn (compressThrough R B D) A) (g 0) (g m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm_pos g hg0 hgm hstep
      by_cases hmid : ∃ j, 0 < j ∧ j < m ∧ g j ∈ A
      · rcases hmid with ⟨j, hj0, hjm, hgjA⟩
        have h1 := ih j hjm hj0 g hg0 hgjA (fun t ht => hstep t (ht.trans hjm))
        have h2 := ih (m - j) (by omega) (by omega) (fun t => g (j + t))
          (by simpa using hgjA)
          (by simpa [show j + (m - j) = m by omega] using hgm)
          (fun t ht => by
            have := hstep (j + t) (by omega)
            simpa [Nat.add_assoc] using this)
        rw [Nat.add_zero, show j + (m - j) = m by omega] at h2
        exact h1.trans h2
      · push Not at hmid
        refine Relation.TransGen.single ⟨hg0, hgm, hAB hg0, hAB hgm, ?_⟩
        by_cases hm1 : m = 1
        · subst hm1
          exact Or.inl (hstep 0 Nat.one_pos).2.2
        · right
          have hgt1 : 1 < m := by omega
          have hmemD : ∀ j, 0 < j → j < m → g j ∈ D := by
            intro j hj0 hjm
            have hmem := (hstep j hjm).1
            exact (Finset.mem_union.mp hmem).resolve_left (hmid j hj0 hjm)
          have hDpath : ∀ k, 1 ≤ k → k < m → Relation.ReflTransGen (stepOn R D) (g 1) (g k) := by
            intro k hk1 hkm
            induction k with
            | zero => omega
            | succ k ihk =>
              by_cases hk0 : k = 0
              · subst hk0; exact Relation.ReflTransGen.refl
              · have hk1' : 1 ≤ k := by omega
                exact Relation.ReflTransGen.tail (ihk hk1' (by omega))
                  ⟨hmemD k (by omega) (by omega), hmemD (k + 1) (by omega) hkm,
                    (hstep k (by omega)).2.2⟩
          refine ⟨g (m - 1), hmemD (m - 1) (by omega) (by omega),
            ⟨g 1, hmemD 1 Nat.one_pos hgt1, (hstep 0 (by omega)).2.2,
              hDpath (m - 1) (by omega) (by omega)⟩, ?_⟩
          have hlast := hstep (m - 1) (by omega)
          rw [show m - 1 + 1 = m by omega] at hlast
          exact hlast.2.2
  intro v hv
  rcases HoleRotation.Digraph.transGen_iff_exists_walk.mp hv with ⟨k, f, hk_pos, hf0, hfk, hstep⟩
  have hfk0 : f k = f 0 := hfk.trans hf0.symm
  have hexA : ∃ i₀ < k, f i₀ ∈ A := by
    by_contra hnone
    push Not at hnone
    apply hD_acyc (f 0)
    rw [HoleRotation.Digraph.transGen_iff_exists_walk]
    refine ⟨k, f, hk_pos, rfl, hfk0, fun i hi => ?_⟩
    have hfiD : f i ∈ D := (Finset.mem_union.mp (hstep i hi).1).resolve_left (hnone i hi)
    have hfi1D : f (i + 1) ∈ D := by
      by_cases hlt : i + 1 < k
      · exact (Finset.mem_union.mp (hstep (i + 1) hlt).1).resolve_left (hnone (i + 1) hlt)
      · have heq : i + 1 = k := by omega
        rw [heq, hfk0]
        exact (Finset.mem_union.mp (hstep 0 hk_pos).1).resolve_left (hnone 0 hk_pos)
    exact ⟨hfiD, hfi1D, (hstep i hi).2.2⟩
  rcases hexA with ⟨i₀, hi₀k, hfi₀A⟩
  let g : ℕ → V := fun t => f ((i₀ + t) % k)
  have hg0 : g 0 ∈ A := by
    simp only [g, Nat.add_zero, Nat.mod_eq_of_lt hi₀k]
    exact hfi₀A
  have hgk_eq : g k = g 0 := by
    simp only [g, Nat.add_zero, Nat.add_mod_right]
  have hgstep : ∀ t < k, stepOn R (A ∪ D) (g t) (g (t + 1)) := by
    intro t _
    let r := (i₀ + t) % k
    have hr_lt : r < k := Nat.mod_lt _ hk_pos
    have h1 : g t = f r := rfl
    have h2 : g (t + 1) = if r + 1 < k then f (r + 1) else f 0 := by
      dsimp only [g, r]
      rw [show i₀ + (t + 1) = (i₀ + t) + 1 by omega]
      split_ifs with hlt
      · congr 1
        conv_lhs => rw [← Nat.div_add_mod (i₀ + t) k]
        rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
      · have hr1 : (i₀ + t) % k + 1 = k := by omega
        have hdm := Nat.div_add_mod (i₀ + t) k
        have hmul : i₀ + t + 1 = k * ((i₀ + t) / k + 1) := by rw [mul_add, mul_one]; omega
        rw [hmul, Nat.mul_mod_right]
    rw [h1, h2]
    split_ifs with hlt
    · exact hstep r hr_lt
    · have hr1 : r + 1 = k := by omega
      have hs := hstep r hr_lt
      rw [hr1, hfk0] at hs
      exact hs
  have hcyc := hseg k hk_pos g hg0 (hgk_eq ▸ hg0) hgstep
  rw [hgk_eq] at hcyc
  exact hA_comp (g 0) hcyc

/-- Exact characterization of compressed acyclicity: for `A ⊆ B` and `R`-acyclic `D`, `A` is
acyclic under `compressThrough R B D` if and only if `A ∪ D` is `R`-acyclic. -/
theorem isAcyclicOn_compressThrough_iff [DecidableEq V] {R : V → V → Prop} {B D A : Finset V}
    (hAB : A ⊆ B) (hD_acyc : IsAcyclicOn R D) :
    IsAcyclicOn (compressThrough R B D) A ↔ IsAcyclicOn R (A ∪ D) := by
  constructor
  · exact lift_acyclic_compression hAB hD_acyc
  · intro hAD
    have hexpand : ∀ {u v : V}, stepOn (compressThrough R B D) A u v →
        Relation.TransGen (stepOn R (A ∪ D)) u v := by
      intro u v huv
      rcases huv with ⟨huA, hvA, _, _, hRuv | ⟨y, hyD, ⟨x, hxD, hRux, hpath⟩, hRyv⟩⟩
      · exact Relation.TransGen.single ⟨Finset.mem_union_left D huA, Finset.mem_union_left D hvA, hRuv⟩
      · have h1 : Relation.TransGen (stepOn R (A ∪ D)) u x :=
          Relation.TransGen.single ⟨Finset.mem_union_left D huA, Finset.mem_union_right A hxD, hRux⟩
        have hliftD : ∀ {a b : V}, Relation.ReflTransGen (stepOn R D) a b →
            Relation.ReflTransGen (stepOn R (A ∪ D)) a b := by
          intro a b hp
          induction hp with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hab ih =>
            exact Relation.ReflTransGen.tail ih
              ⟨Finset.mem_union_right A hab.1, Finset.mem_union_right A hab.2.1, hab.2.2⟩
        have h2 : Relation.ReflTransGen (stepOn R (A ∪ D)) x y := hliftD hpath
        have h12 : Relation.TransGen (stepOn R (A ∪ D)) u y := by
          cases h2 with
          | refl => exact h1
          | tail hxb hby =>
            exact h1.trans (Relation.TransGen.tail' hxb hby)
        exact Relation.TransGen.tail h12
          ⟨Finset.mem_union_right A hyD, Finset.mem_union_left D hvA, hRyv⟩
    intro v hv
    have hwalk : ∀ {a b : V}, Relation.TransGen (stepOn (compressThrough R B D) A) a b →
        Relation.TransGen (stepOn R (A ∪ D)) a b := by
      intro a b h
      induction h with
      | single hab => exact hexpand hab
      | tail _ hbc ih => exact ih.trans (hexpand hbc)
    exact hAD v (hwalk hv)

/-- **Blended `(4/9, 1/9)` Compression Bound (Root Form):**
Given disjoint `B, D` with `D` acyclic, every vertex of `D` having indegree `≤ 1` in `B ∪ D`,
`R` oriented on `B`, and every root in `B` having indegree `≤ 2` in `B ∪ D`, there exists a
nonloop root subset `A_B ⊆ nonloopRoots R B D` such that `A_B ∪ D` is `R`-acyclic and
`4 * |ordinaryRoots| + |exceptionalNonloopRoots| ≤ 9 * |A_B|`. -/
theorem exists_nonloop_lifted_four_ninths_one_ninth [DecidableEq V] {R : V → V → Prop}
    {B D : Finset V}
    (hdisj : Disjoint B D)
    (hD_acyc : IsAcyclicOn R D)
    (hD_in : ∀ d ∈ D, inDegOn R (B ∪ D) d ≤ 1)
    (hB_ori : ∀ u ∈ B, ∀ v ∈ B, R u v → ¬ R v u)
    (hB_in : ∀ b ∈ B, inDegOn R (B ∪ D) b ≤ 2) :
    ∃ A_B ⊆ nonloopRoots R B D,
      IsAcyclicOn R (A_B ∪ D) ∧
      4 * (ordinaryRoots R B D).card + (exceptionalNonloopRoots R B D).card ≤ 9 * A_B.card := by
  let Rc := compressThrough R B D
  let N₀ := nonloopRoots R B D
  let O := ordinaryRoots R B D
  let E := exceptionalNonloopRoots R B D
  have hB_loop : ∀ u ∈ B, ¬ R u u := fun u hu h => hB_ori u hu u hu h h
  have hN₀_sub : N₀ ⊆ B := Finset.filter_subset _ B
  have hO_sub_N₀ : O ⊆ N₀ := by
    dsimp only [O, N₀]
    rw [nonloopRoots_eq_union_ordinary_exceptional hB_loop]
    exact Finset.subset_union_left
  have hO_sub_B : O ⊆ B := hO_sub_N₀.trans hN₀_sub
  have hN₀_card : N₀.card = O.card + E.card := by
    dsimp only [N₀, O, E]
    rw [nonloopRoots_eq_union_ordinary_exceptional hB_loop,
      Finset.card_union_of_disjoint (disjoint_ordinaryRoots_exceptionalNonloopRoots R B D)]
  have hN₀_loop : ∀ v ∈ N₀, ¬ Rc v v := fun v hv => (Finset.mem_filter.mp hv).2
  have hN₀_deg : ∀ v ∈ N₀, inDegOn Rc N₀ v ≤ 2 := fun v hv =>
    (inDegOn_mono hN₀_sub v).trans
      ((indegree_compression_le hdisj hD_in v).trans (hB_in v (hN₀_sub hv)))
  obtain ⟨A₁, hA₁_sub, hA₁_acyc, hA₁_card⟩ :=
    exists_acyclic_card_ge_div_indeg_succ hN₀_loop hN₀_deg
  have hO_ori : ∀ u ∈ O, ∀ v ∈ O, Rc u v → ¬ Rc v u := by
    intro u hu v hv huv hvu
    dsimp only [Rc] at huv hvu
    rw [ordinaryRoots_compressThrough_iff hu hv] at huv
    rw [ordinaryRoots_compressThrough_iff hv hu] at hvu
    exact hB_ori u (hO_sub_B hu) v (hO_sub_B hv) huv hvu
  have hO_deg : ∀ v ∈ O, inDegOn Rc O v ≤ 2 := fun v hv =>
    (inDegOn_mono hO_sub_B v).trans
      ((indegree_compression_le hdisj hD_in v).trans (hB_in v (hO_sub_B hv)))
  obtain ⟨A₂, hA₂_sub, hA₂_acyc, hA₂_card⟩ :=
    exists_acyclic_card_ge_half_of_oriented_inDegOn_le_two hO_ori hO_deg
  by_cases hcmp : A₂.card ≤ A₁.card
  · refine ⟨A₁, hA₁_sub, lift_acyclic_compression (hA₁_sub.trans hN₀_sub) hD_acyc hA₁_acyc, ?_⟩
    change 4 * O.card + E.card ≤ 9 * A₁.card
    omega
  · refine ⟨A₂, hA₂_sub.trans hO_sub_N₀,
      lift_acyclic_compression (hA₂_sub.trans hO_sub_B) hD_acyc hA₂_acyc, ?_⟩
    change 4 * O.card + E.card ≤ 9 * A₂.card
    omega

/-- **Blended `(4/9, 1/9)` Compression Bound (Lifted Form):**
Under the same hypotheses (`inDegOn ≤ 1` on `D`, `inDegOn ≤ 2` and oriented on `B`), there
exists an `R`-acyclic subset `A ⊆ B ∪ D` with
`9 * |D| + 4 * |ordinaryRoots| + |exceptionalNonloopRoots| ≤ 9 * |A|`. -/
theorem exists_lifted_acyclic_four_ninths_one_ninth [DecidableEq V] {R : V → V → Prop}
    {B D : Finset V}
    (hdisj : Disjoint B D)
    (hD_acyc : IsAcyclicOn R D)
    (hD_in : ∀ d ∈ D, inDegOn R (B ∪ D) d ≤ 1)
    (hB_ori : ∀ u ∈ B, ∀ v ∈ B, R u v → ¬ R v u)
    (hB_in : ∀ b ∈ B, inDegOn R (B ∪ D) b ≤ 2) :
    ∃ A ⊆ B ∪ D,
      IsAcyclicOn R A ∧
      9 * D.card + 4 * (ordinaryRoots R B D).card + (exceptionalNonloopRoots R B D).card ≤
        9 * A.card := by
  obtain ⟨A_B, hAB_sub, hacyc, hcard⟩ :=
    exists_nonloop_lifted_four_ninths_one_ninth hdisj hD_acyc hD_in hB_ori hB_in
  have hAB_B : A_B ⊆ B := hAB_sub.trans (Finset.filter_subset _ B)
  have hdisj_AD : Disjoint A_B D := hdisj.mono_left hAB_B
  refine ⟨A_B ∪ D, Finset.union_subset_union_left hAB_B, hacyc, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj_AD]
  omega

/-- Real-valued form of `exists_lifted_acyclic_four_ninths_one_ninth`. -/
theorem exists_lifted_acyclic_four_ninths_one_ninth_real [DecidableEq V] {R : V → V → Prop}
    {B D : Finset V}
    (hdisj : Disjoint B D)
    (hD_acyc : IsAcyclicOn R D)
    (hD_in : ∀ d ∈ D, inDegOn R (B ∪ D) d ≤ 1)
    (hB_ori : ∀ u ∈ B, ∀ v ∈ B, R u v → ¬ R v u)
    (hB_in : ∀ b ∈ B, inDegOn R (B ∪ D) b ≤ 2) :
    ∃ A ⊆ B ∪ D,
      IsAcyclicOn R A ∧
      (D.card : ℝ) + (4 / 9 : ℝ) * (ordinaryRoots R B D).card +
        (1 / 9 : ℝ) * (exceptionalNonloopRoots R B D).card ≤ (A.card : ℝ) := by
  obtain ⟨A, hAsub, hAacyc, hAcard⟩ :=
    exists_lifted_acyclic_four_ninths_one_ninth hdisj hD_acyc hD_in hB_ori hB_in
  refine ⟨A, hAsub, hAacyc, ?_⟩
  have hreal : (9 * D.card + 4 * (ordinaryRoots R B D).card +
      (exceptionalNonloopRoots R B D).card : ℝ) ≤ (9 * A.card : ℝ) := by
    exact_mod_cast hAcard
  linarith

/-- **General `1 / (d + 1)` Compression Bound:**
For disjoint `B, D` with `D` acyclic, `inDegOn ≤ 1` on `D`, and `inDegOn ≤ d` on `B`, there
exists an `R`-acyclic subset `A ⊆ B ∪ D` with
`(d + 1) * |D| + |nonloopRoots| ≤ (d + 1) * |A|`. -/
theorem exists_lifted_acyclic_div_indeg_succ [DecidableEq V] {R : V → V → Prop}
    {B D : Finset V} {d : ℕ}
    (hdisj : Disjoint B D)
    (hD_acyc : IsAcyclicOn R D)
    (hD_in : ∀ x ∈ D, inDegOn R (B ∪ D) x ≤ 1)
    (hB_in : ∀ b ∈ B, inDegOn R (B ∪ D) b ≤ d) :
    ∃ A ⊆ B ∪ D,
      IsAcyclicOn R A ∧
      (d + 1) * D.card + (nonloopRoots R B D).card ≤ (d + 1) * A.card := by
  let Rc := compressThrough R B D
  let N₀ := nonloopRoots R B D
  have hN₀_sub : N₀ ⊆ B := Finset.filter_subset _ B
  have hN₀_loop : ∀ v ∈ N₀, ¬ Rc v v := fun v hv => (Finset.mem_filter.mp hv).2
  have hN₀_deg : ∀ v ∈ N₀, inDegOn Rc N₀ v ≤ d := fun v hv =>
    (inDegOn_mono hN₀_sub v).trans
      ((indegree_compression_le hdisj hD_in v).trans (hB_in v (hN₀_sub hv)))
  obtain ⟨A_B, hAB_sub, hAB_acyc, hAB_card⟩ :=
    exists_acyclic_card_ge_div_indeg_succ hN₀_loop hN₀_deg
  have hAB_B : A_B ⊆ B := hAB_sub.trans hN₀_sub
  refine ⟨A_B ∪ D, Finset.union_subset_union_left hAB_B,
    lift_acyclic_compression hAB_B hD_acyc hAB_acyc, ?_⟩
  rw [Finset.card_union_of_disjoint (hdisj.mono_left hAB_B), Nat.mul_add]
  change (d + 1) * D.card + N₀.card ≤ (d + 1) * A_B.card + (d + 1) * D.card
  omega

/-- **Degree-3 Quarter Compression Bound:**
For disjoint `B, D` with `D` acyclic, `inDegOn ≤ 1` on `D`, and `inDegOn ≤ 3` on `B`, there
exists an `R`-acyclic subset `A ⊆ B ∪ D` with `4 * |D| + |nonloopRoots| ≤ 4 * |A|`. -/
theorem exists_lifted_acyclic_quarter [DecidableEq V] {R : V → V → Prop} {B D : Finset V}
    (hdisj : Disjoint B D)
    (hD_acyc : IsAcyclicOn R D)
    (hD_in : ∀ x ∈ D, inDegOn R (B ∪ D) x ≤ 1)
    (hB_in : ∀ b ∈ B, inDegOn R (B ∪ D) b ≤ 3) :
    ∃ A ⊆ B ∪ D,
      IsAcyclicOn R A ∧
      4 * D.card + (nonloopRoots R B D).card ≤ 4 * A.card :=
  exists_lifted_acyclic_div_indeg_succ hdisj hD_acyc hD_in hB_in

/-- Degree-3 quarter compression bound stated via `|B|` and `|loopRoots|`:
`4 * |D| + |B| ≤ 4 * |A| + |loopRoots|`. -/
theorem exists_lifted_acyclic_quarter_sub_loops [DecidableEq V] {R : V → V → Prop}
    {B D : Finset V}
    (hdisj : Disjoint B D)
    (hD_acyc : IsAcyclicOn R D)
    (hD_in : ∀ x ∈ D, inDegOn R (B ∪ D) x ≤ 1)
    (hB_in : ∀ b ∈ B, inDegOn R (B ∪ D) b ≤ 3) :
    ∃ A ⊆ B ∪ D,
      IsAcyclicOn R A ∧
      4 * D.card + B.card ≤ 4 * A.card + (loopRoots R B D).card := by
  obtain ⟨A, hAsub, hAacyc, hAcard⟩ := exists_lifted_acyclic_quarter hdisj hD_acyc hD_in hB_in
  have hsub : loopRoots R B D ⊆ B := Finset.filter_subset _ B
  have hnl : (nonloopRoots R B D).card + (loopRoots R B D).card = B.card := by
    rw [nonloopRoots_eq_sdiff]
    exact Finset.card_sdiff_add_card_eq_card hsub
  refine ⟨A, hAsub, hAacyc, ?_⟩
  omega

end PathCompression

/-! ## Section 4: Indegree-`≤ 1` Cycle Decomposition -/

section CycleDecomposition

variable {V : Type*}

/-- Core left-uniqueness closed-walk lemma: if `r` is left-unique and `v` lies on a directed
closed walk inside `T`, then every vertex `w` reaching `v` under `r` belongs to `T` and lies on
the same mutual-reachability component inside `T`. -/
lemma mem_closedWalk_of_reflTransGen_of_left_unique {r : V → V → Prop}
    (hluniq : ∀ a b c, r a c → r b c → a = b)
    {T : Finset V} {v : V}
    (hcyc : Relation.TransGen (fun x y => x ∈ T ∧ y ∈ T ∧ r x y) v v)
    {w : V} (hw : Relation.ReflTransGen r w v) :
    w ∈ T ∧
      Relation.ReflTransGen (fun x y => x ∈ T ∧ y ∈ T ∧ r x y) w v ∧
      Relation.ReflTransGen (fun x y => x ∈ T ∧ y ∈ T ∧ r x y) v w := by
  let rT : V → V → Prop := fun x y => x ∈ T ∧ y ∈ T ∧ r x y
  let Z : V → Prop := fun x =>
    x ∈ T ∧ Relation.ReflTransGen rT x v ∧ Relation.ReflTransGen rT v x
  have hvT : v ∈ T := by
    cases hcyc with
    | single h => exact h.1
    | tail _ h => exact h.2.1
  have hvZ : Z v := ⟨hvT, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  have hpred : ∀ x, Z x → ∃ p, Z p ∧ rT p x := by
    rintro x ⟨_, hxv, hvx⟩
    cases hvx with
    | refl =>
      cases hcyc with
      | single hvv => exact ⟨v, hvZ, hvv⟩
      | tail hvp hpv =>
        exact ⟨_, ⟨hpv.1, Relation.ReflTransGen.single hpv, hvp.to_reflTransGen⟩, hpv⟩
    | tail hvp hpx =>
      exact ⟨_, ⟨hpx.1, Relation.ReflTransGen.head hpx hxv, hvp⟩, hpx⟩
  have hback : ∀ {a b : V}, Relation.ReflTransGen r a b → Z b → Z a := by
    intro a b hab
    induction hab with
    | refl => exact id
    | @tail y z _ hyz ih =>
      intro hzZ
      obtain ⟨p, hpZ, hpx⟩ := hpred z hzZ
      have hyp : y = p := hluniq y p z hyz hpx.2.2
      subst hyp
      exact ih hpZ
  exact hback hw hvZ

/-- Vertices of `S` lying on a directed closed walk inside `S`. -/
noncomputable def cyclicCore (R : V → V → Prop) (S : Finset V) : Finset V :=
  S.filter (fun v => Relation.TransGen (stepOn R S) v v)

/-- Backward-reachable class of `v` inside `S`. -/
noncomputable def cycleClass (R : V → V → Prop) (S : Finset V) (v : V) : Finset V :=
  S.filter (fun w => Relation.ReflTransGen (stepOn R S) w v)

/-- The canonical family of directed cycles inside a subset `S` of internal indegree `≤ 1`. -/
noncomputable def cyclesOf [DecidableEq V] (R : V → V → Prop) (S : Finset V) : Finset (Finset V) :=
  (cyclicCore R S).image (cycleClass R S)

lemma cyclicCore_subset (R : V → V → Prop) (S : Finset V) : cyclicCore R S ⊆ S :=
  Finset.filter_subset _ S

lemma cycleClass_subset (R : V → V → Prop) (S : Finset V) (v : V) : cycleClass R S v ⊆ S :=
  Finset.filter_subset _ S

lemma mem_cycleClass_self {R : V → V → Prop} {S : Finset V} {v : V} (hv : v ∈ S) :
    v ∈ cycleClass R S v :=
  Finset.mem_filter.mpr ⟨hv, Relation.ReflTransGen.refl⟩

lemma stepOn_left_unique {R : V → V → Prop} {S : Finset V}
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 1) :
    ∀ a b c, stepOn R S a c → stepOn R S b c → a = b := by
  intro a b c hac hbc
  have ha : a ∈ inNbrsOn R S c := mem_inNbrsOn.mpr ⟨hac.1, hac.2.2⟩
  have hb : b ∈ inNbrsOn R S c := mem_inNbrsOn.mpr ⟨hbc.1, hbc.2.2⟩
  exact Finset.card_le_one.mp (hdeg c hac.2.1) a ha b hb

/-- If `T ⊆ S` contains a directed closed walk through `v`, then the entire `cycleClass R S v`
is contained in `T`. -/
lemma cycleClass_subset_of_closedWalk {R : V → V → Prop} {S T : Finset V}
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 1) (hTS : T ⊆ S) {v : V}
    (hcyc : Relation.TransGen (stepOn R T) v v) :
    cycleClass R S v ⊆ T := by
  have hcyc' : Relation.TransGen (fun x y => x ∈ T ∧ y ∈ T ∧ stepOn R S x y) v v :=
    transGen_mono (fun _ _ h => ⟨h.1, h.2.1, hTS h.1, hTS h.2.1, h.2.2⟩) hcyc
  intro w hw
  exact (mem_closedWalk_of_reflTransGen_of_left_unique (stepOn_left_unique hdeg) hcyc'
    (Finset.mem_filter.mp hw).2).1

/-- Mutual reachability on `cycleClass R S v` for any `v ∈ cyclicCore R S`. -/
lemma mem_cycleClass_mutual {R : V → V → Prop} {S : Finset V}
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 1) {v w : V}
    (hv : v ∈ cyclicCore R S) (hw : w ∈ cycleClass R S v) :
    Relation.ReflTransGen (stepOn R S) w v ∧ Relation.ReflTransGen (stepOn R S) v w := by
  have hcyc : Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ stepOn R S x y) v v :=
    transGen_mono (fun _ _ h => ⟨h.1, h.2.1, h⟩) (Finset.mem_filter.mp hv).2
  have h := mem_closedWalk_of_reflTransGen_of_left_unique (stepOn_left_unique hdeg) hcyc
    (Finset.mem_filter.mp hw).2
  have hdown : ∀ {a b}, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ stepOn R S x y) a b →
      Relation.ReflTransGen (stepOn R S) a b := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.tail ih hbc.2.2
  exact ⟨hdown h.2.1, hdown h.2.2⟩

lemma cycleClass_subset_cyclicCore {R : V → V → Prop} {S : Finset V}
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 1) {v : V} (hv : v ∈ cyclicCore R S) :
    cycleClass R S v ⊆ cyclicCore R S := by
  intro w hw
  obtain ⟨hwv, hvw⟩ := mem_cycleClass_mutual hdeg hv hw
  have hvv : Relation.TransGen (stepOn R S) v v := (Finset.mem_filter.mp hv).2
  have hww : Relation.TransGen (stepOn R S) w w := by
    have h1 : Relation.TransGen (stepOn R S) w v := by
      cases hwv with
      | refl => exact hvv
      | tail hwa hav => exact Relation.TransGen.tail' hwa hav
    cases hvw with
    | refl => exact h1
    | tail hvb hbw => exact h1.trans (Relation.TransGen.tail' hvb hbw)
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hww⟩

lemma cycleClass_eq_of_mem {R : V → V → Prop} {S : Finset V}
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 1) {v u : V}
    (hv : v ∈ cyclicCore R S) (hu : u ∈ cycleClass R S v) :
    cycleClass R S u = cycleClass R S v := by
  obtain ⟨huv, hvu⟩ := mem_cycleClass_mutual hdeg hv hu
  ext w
  simp only [cycleClass, Finset.mem_filter]
  exact ⟨fun ⟨hwS, hwu⟩ => ⟨hwS, hwu.trans huv⟩, fun ⟨hwS, hwv⟩ => ⟨hwS, hwv.trans hvu⟩⟩

/-- Distinct cycles in `cyclesOf R S` are pairwise disjoint. -/
theorem cyclesOf_pairwiseDisjoint [DecidableEq V] {R : V → V → Prop} {S : Finset V}
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 1) :
    Set.PairwiseDisjoint (cyclesOf R S : Set (Finset V)) id := by
  intro C₁ hC₁ C₂ hC₂ hne
  change Disjoint C₁ C₂
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rcases Finset.mem_image.mp hC₁ with ⟨v₁, hv₁, rfl⟩
  rcases Finset.mem_image.mp hC₂ with ⟨v₂, hv₂, rfl⟩
  have h1 := cycleClass_eq_of_mem hdeg hv₁ hu₁
  have h2 := cycleClass_eq_of_mem hdeg hv₂ hu₂
  exact hne (h1.symm.trans h2)

/-- The disjoint union of `cyclesOf R S` equals `cyclicCore R S`. -/
theorem cyclesOf_biUnion [DecidableEq V] {R : V → V → Prop} {S : Finset V}
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 1) :
    (cyclesOf R S).biUnion id = cyclicCore R S := by
  ext w
  simp only [Finset.mem_biUnion, id_eq, cyclesOf, Finset.mem_image]
  constructor
  · rintro ⟨C, ⟨v, hv, rfl⟩, hwC⟩
    exact cycleClass_subset_cyclicCore hdeg hv hwC
  · intro hw
    exact ⟨cycleClass R S w, ⟨w, hw, rfl⟩, mem_cycleClass_self (cyclicCore_subset R S hw)⟩

/-- Every vertex on a cycle `cyc ∈ cyclesOf R S` has an in-neighbor inside `cyc`. -/
lemma cyclesOf_all_have_pred [DecidableEq V] {R : V → V → Prop} {S : Finset V}
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 1) {cyc : Finset V} (hcyc : cyc ∈ cyclesOf R S)
    {u : V} (hu : u ∈ cyc) :
    ∃ p ∈ cyc, R p u := by
  rcases Finset.mem_image.mp hcyc with ⟨v, hv, rfl⟩
  have hu_core : u ∈ cyclicCore R S := cycleClass_subset_cyclicCore hdeg hv hu
  have huu : Relation.TransGen (stepOn R S) u u := (Finset.mem_filter.mp hu_core).2
  have hceq : cycleClass R S u = cycleClass R S v := cycleClass_eq_of_mem hdeg hv hu
  cases huu with
  | single hstep =>
    exact ⟨u, hu, hstep.2.2⟩
  | @tail p _ _ hpu =>
    have hp_mem : p ∈ cycleClass R S v := by
      rw [← hceq]
      exact Finset.mem_filter.mpr ⟨hpu.1, Relation.ReflTransGen.single hpu⟩
    exact ⟨p, hp_mem, hpu.2.2⟩

/-- No vertex of `S \ cyc` sends an `R`-arc into `cyc ∈ cyclesOf R S`. -/
lemma cyclesOf_no_in_from_outside [DecidableEq V] {R : V → V → Prop} {S : Finset V}
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 1) {cyc : Finset V} (hcyc : cyc ∈ cyclesOf R S)
    {w u : V} (hwS : w ∈ S) (hwNot : w ∉ cyc) (hu : u ∈ cyc) :
    ¬ R w u := by
  intro hRwu
  rcases Finset.mem_image.mp hcyc with ⟨v, hv, rfl⟩
  have hceq : cycleClass R S u = cycleClass R S v := cycleClass_eq_of_mem hdeg hv hu
  have hw_mem : w ∈ cycleClass R S v := by
    rw [← hceq]
    exact Finset.mem_filter.mpr ⟨hwS,
      Relation.ReflTransGen.single ⟨hwS, cycleClass_subset R S v hu, hRwu⟩⟩
  exact hwNot hw_mem

/-- Every cycle `cyc ∈ cyclesOf R S` is nonempty. -/
lemma cyclesOf_nonempty [DecidableEq V] {R : V → V → Prop} {S : Finset V}
    {cyc : Finset V} (hcyc : cyc ∈ cyclesOf R S) :
    cyc.Nonempty := by
  rcases Finset.mem_image.mp hcyc with ⟨v, hv, rfl⟩
  exact ⟨v, mem_cycleClass_self (cyclicCore_subset R S hv)⟩

/-- No cycle `cyc ∈ cyclesOf R S` is acyclic. -/
lemma cyclesOf_not_isAcyclicOn [DecidableEq V] {R : V → V → Prop} {S : Finset V}
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 1) {cyc : Finset V} (hcyc : cyc ∈ cyclesOf R S) :
    ¬ IsAcyclicOn R cyc := by
  intro hA
  obtain ⟨u, hu, hsrc⟩ := exists_source_of_isAcyclicOn (cyclesOf_nonempty hcyc) hA
  obtain ⟨p, hp, hRpu⟩ := cyclesOf_all_have_pred hdeg hcyc hu
  exact hsrc p hp hRpu

/-- **Exact Acyclicity Criterion for Indegree-`≤ 1` Sets:** a subset `T ⊆ S` is `R`-acyclic
if and only if `T` contains no full cycle `cyc ∈ cyclesOf R S`. -/
theorem isAcyclicOn_iff_not_subset_cyclesOf [DecidableEq V] {R : V → V → Prop} {S T : Finset V}
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 1) (hTS : T ⊆ S) :
    IsAcyclicOn R T ↔ ∀ cyc ∈ cyclesOf R S, ¬ cyc ⊆ T := by
  constructor
  · intro hA cyc hcyc hsub
    exact cyclesOf_not_isAcyclicOn hdeg hcyc (hA.mono hsub)
  · intro hno v hv
    have hv_core : v ∈ cyclicCore R S := by
      have hvT : v ∈ T := by
        cases hv with
        | single h => exact h.1
        | tail _ h => exact h.2.1
      exact Finset.mem_filter.mpr ⟨hTS hvT,
        transGen_mono (fun _ _ h => ⟨hTS h.1, hTS h.2.1, h.2.2⟩) hv⟩
    have hcyc_mem : cycleClass R S v ∈ cyclesOf R S :=
      Finset.mem_image.mpr ⟨v, hv_core, rfl⟩
    exact hno _ hcyc_mem (cycleClass_subset_of_closedWalk hdeg hTS hv)

/-- In an oriented relation on `S` with internal indegree `≤ 1`, every cycle in `cyclesOf R S`
has cardinality at least `3`. -/
theorem cyclesOf_card_ge_three_of_oriented [DecidableEq V] {R : V → V → Prop} {S : Finset V}
    (hori : ∀ a ∈ S, ∀ b ∈ S, R a b → ¬ R b a)
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 1)
    {cyc : Finset V} (hcyc : cyc ∈ cyclesOf R S) :
    3 ≤ cyc.card := by
  obtain ⟨v, hv⟩ := cyclesOf_nonempty hcyc
  obtain ⟨p, hp, hRpv⟩ := cyclesOf_all_have_pred hdeg hcyc hv
  obtain ⟨q, hq, hRqp⟩ := cyclesOf_all_have_pred hdeg hcyc hp
  have hcycS : cyc ⊆ S := by
    rcases Finset.mem_image.mp hcyc with ⟨x, _, rfl⟩
    exact cycleClass_subset R S x
  have hpv : p ≠ v := fun h => hori v (hcycS hv) v (hcycS hv) (h ▸ hRpv) (h ▸ hRpv)
  have hqp : q ≠ p := fun h => hori p (hcycS hp) p (hcycS hp) (h ▸ hRqp) (h ▸ hRqp)
  have hqv : q ≠ v := fun h => hori p (hcycS hp) v (hcycS hv) hRpv (h ▸ hRqp)
  have hsub : ({q, p, v} : Finset V) ⊆ cyc := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hq
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact hp
      · rw [Finset.mem_singleton.mp hx2]; exact hv
  have hcard3 : ({q, p, v} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hqp, hqv]), Finset.card_pair hpv]
  calc 3 = ({q, p, v} : Finset V).card := hcard3.symm
    _ ≤ cyc.card := Finset.card_le_card hsub

/-- Removing a single vertex `b` from a cycle `cyc ∈ cyclesOf R S` of length `≥ 3` leaves at
least one internal `R`-arc. -/
lemma exists_arc_in_cycle_erase [DecidableEq V] {R : V → V → Prop} {S : Finset V}
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 1)
    {cyc : Finset V} (hcyc : cyc ∈ cyclesOf R S) (hge3 : 3 ≤ cyc.card)
    {b : V} (hb : b ∈ cyc) :
    ∃ q ∈ cyc.erase b, ∃ p ∈ cyc.erase b, R q p := by
  rcases Finset.mem_image.mp hcyc with ⟨v, hv, rfl⟩
  have hcycS : cycleClass R S v ⊆ S := cycleClass_subset R S v
  have hceq : cycleClass R S b = cycleClass R S v := cycleClass_eq_of_mem hdeg hv hb
  obtain ⟨p, hp, hRpb⟩ := cyclesOf_all_have_pred hdeg hcyc hb
  have hpb : p ≠ b := by
    intro heq
    subst heq
    have hclosed : Relation.TransGen (stepOn R {p}) p p :=
      Relation.TransGen.single ⟨Finset.mem_singleton_self p, Finset.mem_singleton_self p, hRpb⟩
    have hsub : cycleClass R S p ⊆ {p} :=
      cycleClass_subset_of_closedWalk hdeg (Finset.singleton_subset_iff.mpr (hcycS hb)) hclosed
    rw [hceq] at hsub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  obtain ⟨q, hq, hRqp⟩ := cyclesOf_all_have_pred hdeg hcyc hp
  have hqb : q ≠ b := by
    intro heq
    subst heq
    have hpairS : ({q, p} : Finset V) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hcycS hb
      · rw [Finset.mem_singleton.mp hx']; exact hcycS hp
    have hclosed : Relation.TransGen (stepOn R {q, p}) q q :=
      Relation.TransGen.tail
        (Relation.TransGen.single ⟨by simp, by simp, hRqp⟩)
        ⟨by simp, by simp, hRpb⟩
    have hsub : cycleClass R S q ⊆ {q, p} := cycleClass_subset_of_closedWalk hdeg hpairS hclosed
    rw [hceq] at hsub
    have hle := Finset.card_le_card hsub
    have hle2 : ({q, p} : Finset V).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    omega
  exact ⟨q, Finset.mem_erase.mpr ⟨hqb, hq⟩, p, Finset.mem_erase.mpr ⟨hpb, hp⟩, hRqp⟩

/-- Any independent set `Q` omits at least one vertex from every broken cycle of length `≥ 3`. -/
lemma exists_nonmem_in_cycle_erase_of_isIndepOn [DecidableEq V] {R : V → V → Prop} {S Q : Finset V}
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 1)
    (hQ : IsIndepOn R Q)
    {cyc : Finset V} (hcyc : cyc ∈ cyclesOf R S) (hge3 : 3 ≤ cyc.card)
    {b : V} (hb : b ∈ cyc) :
    ((cyc.erase b) \ Q).Nonempty := by
  obtain ⟨q, hq, p, hp, hRqp⟩ := exists_arc_in_cycle_erase hdeg hcyc hge3 hb
  by_cases hqQ : q ∈ Q
  · refine ⟨p, Finset.mem_sdiff.mpr ⟨hp, fun hpQ => hQ q hqQ p hpQ hRqp⟩⟩
  · exact ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqQ⟩⟩

/-- **Cycle-Breaking Set Construction:** for any finite set `S` with internal indegree `≤ 1`,
there exists a subset `breaks ⊆ cyclicCore R S` selecting exactly one vertex from each cycle in
`cyclesOf R S` such that `S \ breaks` is `R`-acyclic. -/
theorem exists_break_set_acyclic [DecidableEq V] {R : V → V → Prop} {S : Finset V}
    (hdeg : ∀ v ∈ S, inDegOn R S v ≤ 1) :
    ∃ breaks : Finset V,
      breaks ⊆ cyclicCore R S ∧
      breaks.card = (cyclesOf R S).card ∧
      (∀ cyc ∈ cyclesOf R S, (cyc ∩ breaks).card = 1) ∧
      IsAcyclicOn R (S \ breaks) := by
  have hex : ∀ cyc : {C // C ∈ cyclesOf R S}, ∃ b, b ∈ cyc.1 := fun cyc =>
    cyclesOf_nonempty cyc.2
  choose brk hbrk using hex
  let breaks : Finset V := (Finset.univ : Finset {C // C ∈ cyclesOf R S}).image brk
  have hdisj := cyclesOf_pairwiseDisjoint (R := R) hdeg
  have hbrk_inj : Function.Injective brk := by
    intro c₁ c₂ heq
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj c₁.2 c₂.2 hne) (hbrk c₁) (heq ▸ hbrk c₂)
  have hsub_core : breaks ⊆ cyclicCore R S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
    rw [← cyclesOf_biUnion hdeg]
    exact Finset.mem_biUnion.mpr ⟨c.1, c.2, hbrk c⟩
  have hcard : breaks.card = (cyclesOf R S).card := by
    rw [Finset.card_image_of_injective _ hbrk_inj, Finset.card_univ, Fintype.card_coe]
  have hone : ∀ cyc ∈ cyclesOf R S, (cyc ∩ breaks).card = 1 := by
    intro cyc hcyc
    have heq : cyc ∩ breaks = {brk ⟨cyc, hcyc⟩} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, breaks, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hxcyc, c, rfl⟩
        have hc : c = ⟨cyc, hcyc⟩ := by
          apply Subtype.ext
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj c.2 hcyc hne) (hbrk c) hxcyc
        rw [hc]
      · rintro rfl
        exact ⟨hbrk ⟨cyc, hcyc⟩, ⟨cyc, hcyc⟩, rfl⟩
    rw [heq, Finset.card_singleton]
  have hacyc : IsAcyclicOn R (S \ breaks) := by
    rw [isAcyclicOn_iff_not_subset_cyclesOf hdeg Finset.sdiff_subset]
    intro cyc hcyc hsub
    have hmem_brk : brk ⟨cyc, hcyc⟩ ∈ breaks :=
      Finset.mem_image.mpr ⟨⟨cyc, hcyc⟩, Finset.mem_univ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hsub (hbrk ⟨cyc, hcyc⟩))).2 hmem_brk
  exact ⟨breaks, hsub_core, hcard, hone, hacyc⟩

end CycleDecomposition

/-! ## Section 5: Pointwise Two-Count Second-Hit Bonus -/

section PointwiseTwoCountBonus

variable {V : Type*}

/-- **Unique-Parent Bijection:** in a relation oriented on `N`, if `K` maximizes cardinality
among acyclic subsets of `N` and every vertex of `C ⊆ N \ K` has at most one `K`-parent, then
each `v ∈ C` has a unique `K`-parent `p v`, and `p` maps `C` bijectively onto `parentsOn R K C`. -/
theorem exists_uniqueParent_bij [DecidableEq V] {R : V → V → Prop} {N K C : Finset V}
    (hK : IsMaxCardAcyclic R N K)
    (hori : ∀ a ∈ N, ∀ b ∈ N, R a b → ¬ R b a)
    (hCN : C ⊆ N) (hdisj : Disjoint K C)
    (hC_in : ∀ v ∈ C, inDegOn R K v ≤ 1) :
    ∃ p : V → V,
      Set.InjOn p C ∧
      C.image p = parentsOn R K C ∧
      (∀ v ∈ C, inNbrsOn R K v = {p v}) := by
  have hex : ∀ v : V, ∃ q : V, v ∈ C → q ∈ K ∧ R q v := by
    intro v
    by_cases hv : v ∈ C
    · have hvN : v ∈ N := hCN hv
      have hvK : v ∉ K := Finset.disjoint_right.mp hdisj hv
      have hloop : ¬ R v v := fun h => hori v hvN v hvN h h
      obtain ⟨q, hqK, hRqv⟩ := exists_parent_of_mem_sdiff hK hvN hvK hloop
      exact ⟨q, fun _ => ⟨hqK, hRqv⟩⟩
    · exact ⟨v, fun h => False.elim (hv h)⟩
  choose p hp using hex
  have hsing : ∀ v ∈ C, inNbrsOn R K v = {p v} := by
    intro v hv
    obtain ⟨hpK, hRpv⟩ := hp v hv
    have hsub : {p v} ⊆ inNbrsOn R K v :=
      Finset.singleton_subset_iff.mpr (mem_inNbrsOn.mpr ⟨hpK, hRpv⟩)
    exact (Finset.eq_of_subset_of_card_le hsub (by simpa [inDegOn] using hC_in v hv)).symm
  have hinj : Set.InjOn p C := by
    intro u₁ hu₁ u₂ hu₂ heq
    exact uniqueParent_injective hK hori (hCN hu₁) (Finset.disjoint_right.mp hdisj hu₁)
      (hCN hu₂) (Finset.disjoint_right.mp hdisj hu₂) (hsing u₁ hu₁) (heq ▸ hsing u₂ hu₂)
  have himg : C.image p = parentsOn R K C := by
    ext k
    simp only [Finset.mem_image, mem_parentsOn]
    constructor
    · rintro ⟨v, hvC, rfl⟩
      obtain ⟨hpK, hRpv⟩ := hp v hvC
      exact ⟨hpK, v, hvC, hRpv⟩
    · rintro ⟨hkK, v, hvC, hRkv⟩
      have hk_in : k ∈ inNbrsOn R K v := mem_inNbrsOn.mpr ⟨hkK, hRkv⟩
      rw [hsing v hvC, Finset.mem_singleton] at hk_in
      exact ⟨v, hvC, hk_in.symm⟩
  exact ⟨p, hinj, himg, hsing⟩

/-- **Lemma A (Direct Parent Deletion):** for an acyclic `U ⊆ N` disjoint from a max-card
acyclic `K ⊆ N` and any subset `Q`, deleting parents of `U ∩ Q` gives
`|U| ≤ |parentsOn R K (U ∩ Q) ∪ (U \ Q)|`. -/
theorem direct_parent_deletion_open_hits [DecidableEq V] {R : V → V → Prop} {N K U Q : Finset V}
    (hK : IsMaxCardAcyclic R N K)
    (hUN : U ⊆ N) (hdisj_KU : Disjoint K U) (hU_acyc : IsAcyclicOn R U) :
    U.card ≤ (parentsOn R K (U ∩ Q) ∪ (U \ Q)).card := by
  have hUQ_le : (U ∩ Q).card ≤ (parentsOn R K (U ∩ Q)).card :=
    card_le_parents_of_disjoint_acyclic hK (Finset.inter_subset_left.trans hUN)
      (hdisj_KU.mono_right Finset.inter_subset_left) (hU_acyc.mono Finset.inter_subset_left)
  have hdisj : Disjoint (parentsOn R K (U ∩ Q)) (U \ Q) :=
    hdisj_KU.mono (parentsOn_subset R K _) Finset.sdiff_subset
  rw [Finset.card_union_of_disjoint hdisj]
  have hsplit : (U ∩ Q).card + (U \ Q).card = U.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_inter U Q
  omega

/-- **Lemma B, Part 1 (Broken-Cycle Insertion Parent Lower Bound):** inserting `(U \ C) ∩ Q`
together with all nonbreak cycle vertices `U ∩ C` into `K` forces
`|(U \ C) ∩ Q| ≤ c + |parentsOn R K ((U \ C) ∩ Q) \ P_C|`. -/
theorem broken_cycle_insertion_parents_bound [DecidableEq V] {R : V → V → Prop}
    {N K U C P_C Q : Finset V} {c : ℕ}
    (hK : IsMaxCardAcyclic R N K)
    (hUN : U ⊆ N) (hdisj_KU : Disjoint K U) (hU_acyc : IsAcyclicOn R U)
    (hP_C_cov : parentsOn R K (U ∩ C) ⊆ P_C)
    (hC0_card : (U ∩ C).card + c = P_C.card) :
    ((U \ C) ∩ Q).card ≤ c + (parentsOn R K ((U \ C) ∩ Q) \ P_C).card := by
  let T' : Finset V := (U \ C) ∩ Q
  let W : Finset V := (U ∩ C) ∪ T'
  have hWU : W ⊆ U := Finset.union_subset Finset.inter_subset_left
    (Finset.inter_subset_left.trans Finset.sdiff_subset)
  have hdisj_W : Disjoint (U ∩ C) T' := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).1).2 (Finset.mem_inter.mp hx1).2
  have hW_le : W.card ≤ (parentsOn R K W).card :=
    card_le_parents_of_disjoint_acyclic hK (hWU.trans hUN) (hdisj_KU.mono_right hWU)
      (hU_acyc.mono hWU)
  have hpar_sub : parentsOn R K W ⊆ P_C ∪ (parentsOn R K T' \ P_C) := by
    rw [parentsOn_union]
    refine Finset.union_subset (hP_C_cov.trans Finset.subset_union_left) ?_
    intro x hx
    by_cases hxP : x ∈ P_C
    · exact Finset.mem_union_left _ hxP
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxP⟩)
  have hpar_card : (parentsOn R K W).card ≤ P_C.card + (parentsOn R K T' \ P_C).card :=
    (Finset.card_le_card hpar_sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_union_of_disjoint hdisj_W] at hW_le
  change T'.card ≤ c + (parentsOn R K T' \ P_C).card
  omega

/-- **Lemma B, Part 2 (Broken-Cycle Open-Hits Lower Bound):** combining the parent bound on
`T' = (U \ C) ∩ Q`, the unselected cycle parents `P_C \ Q`, and the unselected vertices `U \ Q`
(with at least `c` unselected vertices inside `U ∩ C`) yields
`|U| + c ≤ |(parentsOn R K ((U \ C) ∩ Q) \ P_C) ∪ (P_C \ Q) ∪ (U \ Q)| + |P_C ∩ Q|`. -/
theorem broken_cycle_insertion_open_hits [DecidableEq V] {R : V → V → Prop}
    {N K U C P_C Q : Finset V} {c : ℕ}
    (hK : IsMaxCardAcyclic R N K)
    (hUN : U ⊆ N) (hdisj_KU : Disjoint K U) (hU_acyc : IsAcyclicOn R U)
    (hP_C_K : P_C ⊆ K)
    (hP_C_cov : parentsOn R K (U ∩ C) ⊆ P_C)
    (hC0_card : (U ∩ C).card + c = P_C.card)
    (hC0_unhit : c ≤ ((U ∩ C) \ Q).card) :
    U.card + c ≤
      ((parentsOn R K ((U \ C) ∩ Q) \ P_C) ∪ (P_C \ Q) ∪ (U \ Q)).card + (P_C ∩ Q).card := by
  let T' : Finset V := (U \ C) ∩ Q
  let A₁ : Finset V := parentsOn R K T' \ P_C
  let A₂ : Finset V := P_C \ Q
  let A₃ : Finset V := U \ Q
  have hB1 : T'.card ≤ c + A₁.card :=
    broken_cycle_insertion_parents_bound hK hUN hdisj_KU hU_acyc hP_C_cov hC0_card
  have hd12 : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hd12_3 : Disjoint (A₁ ∪ A₂) A₃ := by
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact hdisj_KU.mono (Finset.sdiff_subset.trans (parentsOn_subset R K _)) Finset.sdiff_subset
    · exact hdisj_KU.mono (Finset.sdiff_subset.trans hP_C_K) Finset.sdiff_subset
  have hcard_union : (A₁ ∪ A₂ ∪ A₃).card = A₁.card + A₂.card + A₃.card := by
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
  have hP_split : A₂.card + (P_C ∩ Q).card = P_C.card := Finset.card_sdiff_add_card_inter P_C Q
  have hA₃_eq : A₃ = ((U ∩ C) \ Q) ∪ ((U \ C) \ Q) := by
    ext x
    simp only [A₃, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have hA₃_disj : Disjoint ((U ∩ C) \ Q) ((U \ C) \ Q) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx2).1).2
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx1).1).2
  have hA₃_card : A₃.card = ((U ∩ C) \ Q).card + ((U \ C) \ Q).card := by
    rw [hA₃_eq, Finset.card_union_of_disjoint hA₃_disj]
  have hUC_split : ((U \ C) \ Q).card + T'.card = (U \ C).card :=
    Finset.card_sdiff_add_card_inter (U \ C) Q
  have hU_split : (U \ C).card + (U ∩ C).card = U.card := Finset.card_sdiff_add_card_inter U C
  rw [hcard_union]
  omega

/-- **Lemma C (Parent-of-`S` Deletion):** deleting `parentsOn R K S` from `K` and adding the
cycle children of `S` (dropping one vertex per completed cycle of length `≥ 3`) preserves
acyclicity and proves `|S| - ⌊|S|/3⌋ ≤ |parentsOn R K S|` (hence `2 * |S| ≤ 3 * |parentsOn R K S|`
and `|S| ≤ 2 * |parentsOn R K S|`). -/
theorem parent_of_selected_cycle_parents_bound [DecidableEq V] {R : V → V → Prop}
    {N K C P_C S : Finset V} {cycles : Finset (Finset V)} {p : V → V}
    (hK : IsMaxCardAcyclic R N K)
    (hCN : C ⊆ N) (hdisj_KC : Disjoint K C)
    (hSP_C : S ⊆ P_C) (hP_C_K : P_C ⊆ K)
    (hS_indep : IsIndepOn R S)
    (hno_C_to_S : ∀ v ∈ C, ∀ x ∈ S, ¬ R v x)
    (hp_inj : Set.InjOn p C)
    (hp_img : C.image p = P_C)
    (hp_uniq : ∀ v ∈ C, ∀ k ∈ K, R k v → k = p v)
    (hcyc_disj : Set.PairwiseDisjoint (cycles : Set (Finset V)) id)
    (hcyc_ge3 : ∀ cyc ∈ cycles, 3 ≤ cyc.card)
    (hcyc_acyc : ∀ W ⊆ C, (∀ cyc ∈ cycles, ¬ cyc ⊆ W) → IsAcyclicOn R W) :
    S.card - S.card / 3 ≤ (parentsOn R K S).card ∧
      2 * S.card ≤ 3 * (parentsOn R K S).card ∧
      S.card ≤ 2 * (parentsOn R K S).card := by
  let C_S : Finset V := C.filter (fun v => p v ∈ S)
  have hCS_sub_C : C_S ⊆ C := Finset.filter_subset _ C
  have hCS_img : C_S.image p = S := by
    ext x
    simp only [Finset.mem_image, C_S, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨_, hpx⟩, rfl⟩
      exact hpx
    · intro hxS
      have hxP : x ∈ C.image p := hp_img ▸ hSP_C hxS
      rcases Finset.mem_image.mp hxP with ⟨v, hvC, rfl⟩
      exact ⟨v, ⟨hvC, hxS⟩, rfl⟩
  have hCS_card : C_S.card = S.card := by
    rw [← hCS_img, Finset.card_image_of_injOn (hp_inj.mono hCS_sub_C)]
  let fullCycles : Finset (Finset V) := cycles.filter (fun cyc => cyc ⊆ C_S)
  have hbrk_ex : ∀ cyc : {A // A ∈ fullCycles}, ∃ b, b ∈ cyc.1 := fun cyc =>
    Finset.card_pos.mp (by
      have := hcyc_ge3 cyc.1 (Finset.mem_filter.mp cyc.2).1
      omega)
  choose brk hbrk using hbrk_ex
  let drops : Finset V := (Finset.univ : Finset {A // A ∈ fullCycles}).image brk
  have hdrops_le_full : drops.card ≤ fullCycles.card := by
    calc drops.card
        ≤ (Finset.univ : Finset {A // A ∈ fullCycles}).card := Finset.card_image_le
      _ = fullCycles.card := by rw [Finset.card_univ, Fintype.card_coe]
  have hfull_disj : Set.PairwiseDisjoint (fullCycles : Set (Finset V)) id :=
    hcyc_disj.subset (Finset.filter_subset _ cycles)
  have h3full_le : 3 * fullCycles.card ≤ C_S.card := by
    calc 3 * fullCycles.card
        = ∑ _cyc ∈ fullCycles, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ cyc ∈ fullCycles, cyc.card :=
          Finset.sum_le_sum (fun cyc hc => hcyc_ge3 cyc (Finset.mem_filter.mp hc).1)
      _ = (fullCycles.biUnion id).card := (Finset.card_biUnion hfull_disj).symm
      _ ≤ C_S.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun cyc hc =>
          (Finset.mem_filter.mp hc).2)
  have h3drops_le : 3 * drops.card ≤ S.card := by omega
  let C_S' : Finset V := C_S \ drops
  have hCS'_sub_C : C_S' ⊆ C := Finset.sdiff_subset.trans hCS_sub_C
  have hCS'_acyc : IsAcyclicOn R C_S' := by
    refine hcyc_acyc C_S' hCS'_sub_C ?_
    intro cyc hcyc hsub
    have hfull : cyc ∈ fullCycles :=
      Finset.mem_filter.mpr ⟨hcyc, hsub.trans Finset.sdiff_subset⟩
    have hb_drops : brk ⟨cyc, hfull⟩ ∈ drops :=
      Finset.mem_image.mpr ⟨⟨cyc, hfull⟩, Finset.mem_univ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hsub (hbrk ⟨cyc, hfull⟩))).2 hb_drops
  let K_ret : Finset V := K \ parentsOn R K S
  have hS_sub_Kret : S ⊆ K_ret := by
    intro x hxS
    refine Finset.mem_sdiff.mpr ⟨hP_C_K (hSP_C hxS), fun hxP => ?_⟩
    rcases mem_parentsOn.mp hxP with ⟨_, y, hyS, hRxy⟩
    exact hS_indep x hxS y hyS hRxy
  have hK'_eq : K_ret ∪ C_S' = (K_ret \ S) ∪ (C_S' ∪ S) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hzK | hzC)
      · by_cases hzS : z ∈ S
        · exact Or.inr (Or.inr hzS)
        · exact Or.inl ⟨hzK, hzS⟩
      · exact Or.inr (Or.inl hzC)
    · rintro (⟨hzK, _⟩ | hzC | hzS)
      · exact Or.inl hzK
      · exact Or.inr hzC
      · exact Or.inl (hS_sub_Kret hzS)
  have hCS'_S_acyc : IsAcyclicOn R (C_S' ∪ S) :=
    isAcyclicOn_union_of_no_arcs_into hCS'_acyc (isAcyclicOn_of_isIndepOn hS_indep)
      (fun v hv x hx => hno_C_to_S v (hCS'_sub_C hv) x hx)
  have hK'_acyc : IsAcyclicOn R (K_ret ∪ C_S') := by
    rw [hK'_eq]
    refine isAcyclicOn_union_of_no_arcs_into
      (hK.2.1.mono (Finset.sdiff_subset.trans Finset.sdiff_subset)) hCS'_S_acyc ?_
    intro b hb a ha hRba
    rcases Finset.mem_sdiff.mp hb with ⟨hbKret, hbNotS⟩
    rcases Finset.mem_sdiff.mp hbKret with ⟨hbK, hbNotPar⟩
    rcases Finset.mem_union.mp ha with haC | haS
    · have haCS : a ∈ C_S := Finset.sdiff_subset haC
      have hbp : b = p a := hp_uniq a (hCS_sub_C haCS) b hbK hRba
      exact hbNotS (hbp ▸ (Finset.mem_filter.mp haCS).2)
    · exact hbNotPar (mem_parentsOn.mpr ⟨hbK, a, haS, hRba⟩)
  have hK'_sub_N : K_ret ∪ C_S' ⊆ N :=
    Finset.union_subset (Finset.sdiff_subset.trans hK.1) (hCS'_sub_C.trans hCN)
  have hK'_card_le : (K_ret ∪ C_S').card ≤ K.card := hK.2.2 _ hK'_sub_N hK'_acyc
  have hdisj_Kret : Disjoint K_ret C_S' :=
    hdisj_KC.mono Finset.sdiff_subset hCS'_sub_C
  have hpar_sub : parentsOn R K S ⊆ K := parentsOn_subset R K S
  have hK'_card : (K_ret ∪ C_S').card = K.card - (parentsOn R K S).card + C_S'.card := by
    rw [Finset.card_union_of_disjoint hdisj_Kret, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hpar_sub]
  have hpar_le_K : (parentsOn R K S).card ≤ K.card := Finset.card_le_card hpar_sub
  have hCS'_le_par : C_S'.card ≤ (parentsOn R K S).card := by omega
  have hCS_le_add : S.card ≤ C_S'.card + drops.card := by
    have hsplit : C_S'.card + (C_S ∩ drops).card = C_S.card :=
      Finset.card_sdiff_add_card_inter C_S drops
    have hinter_le : (C_S ∩ drops).card ≤ drops.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  have hdrops_div : drops.card ≤ S.card / 3 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
    omega
  exact ⟨by omega, by omega, by omega⟩

/-- Elementary algebraic combination: `max(0, c - s) + s / 2 ≥ c / 2` in `ℝ`. -/
lemma max_zero_sub_add_half_ge_half (c s : ℝ) :
    c / 2 ≤ max 0 (c - s) + s / 2 := by
  rcases le_total c s with h | h
  · have h1 : max 0 (c - s) = 0 := max_eq_left (by linarith)
    linarith
  · have h1 : max 0 (c - s) = c - s := max_eq_right (by linarith)
    linarith

/-- Disjointness of `parentsOn R K S` from any independent set `R_set` containing `S`. -/
lemma disjoint_parentsOn_of_isIndepOn {R : V → V → Prop} {K R_set S : Finset V}
    (hSR : S ⊆ R_set) (hR_indep : IsIndepOn R R_set) :
    Disjoint (parentsOn R K S) R_set := by
  rw [Finset.disjoint_left]
  intro x hxP hxR
  rcases mem_parentsOn.mp hxP with ⟨_, y, hyS, hRxy⟩
  exact hR_indep x hxR y (hSR hyS) hRxy

/-- **Pointwise Two-Count Second-Hit Bonus (General Cycle-Family Form):**
Combines Lemmas A, B, and C pointwise for an arbitrary independent subset `Q`. Setting
`H := parentsOn R K (U ∩ Q) ∪ (P_C \ Q) ∪ (U \ Q)` and `S := P_C ∩ Q`, we obtain:
1. `|U| ≤ |H|` (direct parent deletion);
2. `|U| + c ≤ |H| + |S|` (broken-cycle insertion);
3. `|S| - ⌊|S|/3⌋ ≤ |P_K(S)|`, `2 * |S| ≤ 3 * |P_K(S)|`, and `|S| ≤ 2 * |P_K(S)|`;
4. `2 * |U| + c ≤ 2 * |H| + 2 * |P_K(S)|` (the pointwise `c / 2` bonus). -/
theorem pointwise_two_count_second_hit_bonus [DecidableEq V] {R : V → V → Prop}
    {N K U C P_C Q : Finset V} {cycles : Finset (Finset V)} {p : V → V}
    (hK : IsMaxCardAcyclic R N K)
    (hUN : U ⊆ N) (hdisj_KU : Disjoint K U) (hU_acyc : IsAcyclicOn R U)
    (hCN : C ⊆ N) (hdisj_KC : Disjoint K C)
    (hP_C_K : P_C ⊆ K)
    (hP_C_cov : parentsOn R K (U ∩ C) ⊆ P_C)
    (hC0_card : (U ∩ C).card + cycles.card = P_C.card)
    (hC0_unhit : cycles.card ≤ ((U ∩ C) \ Q).card)
    (hQ_indep : IsIndepOn R Q)
    (hno_C_to_S : ∀ v ∈ C, ∀ x ∈ P_C ∩ Q, ¬ R v x)
    (hp_inj : Set.InjOn p C)
    (hp_img : C.image p = P_C)
    (hp_uniq : ∀ v ∈ C, ∀ k ∈ K, R k v → k = p v)
    (hcyc_disj : Set.PairwiseDisjoint (cycles : Set (Finset V)) id)
    (hcyc_ge3 : ∀ cyc ∈ cycles, 3 ≤ cyc.card)
    (hcyc_acyc : ∀ W ⊆ C, (∀ cyc ∈ cycles, ¬ cyc ⊆ W) → IsAcyclicOn R W) :
    let H : Finset V := parentsOn R K (U ∩ Q) ∪ (P_C \ Q) ∪ (U \ Q)
    let S : Finset V := P_C ∩ Q
    U.card ≤ H.card ∧
      U.card + cycles.card ≤ H.card + S.card ∧
      S.card - S.card / 3 ≤ (parentsOn R K S).card ∧
      2 * S.card ≤ 3 * (parentsOn R K S).card ∧
      S.card ≤ 2 * (parentsOn R K S).card ∧
      2 * U.card + cycles.card ≤ 2 * H.card + 2 * (parentsOn R K S).card := by
  dsimp only
  let H : Finset V := parentsOn R K (U ∩ Q) ∪ (P_C \ Q) ∪ (U \ Q)
  let S : Finset V := P_C ∩ Q
  have hA_sub : parentsOn R K (U ∩ Q) ∪ (U \ Q) ⊆ H := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · exact Finset.mem_union_right _ h2
  have hA : U.card ≤ H.card :=
    (direct_parent_deletion_open_hits hK hUN hdisj_KU hU_acyc).trans (Finset.card_le_card hA_sub)
  have hB_sub : (parentsOn R K ((U \ C) ∩ Q) \ P_C) ∪ (P_C \ Q) ∪ (U \ Q) ⊆ H := by
    have hpar_mono : parentsOn R K ((U \ C) ∩ Q) \ P_C ⊆ parentsOn R K (U ∩ Q) :=
      Finset.sdiff_subset.trans
        (parentsOn_mono Finset.Subset.rfl (Finset.inter_subset_inter_right Finset.sdiff_subset))
    exact Finset.union_subset_union_left (Finset.union_subset_union_left hpar_mono)
  have hB_raw := broken_cycle_insertion_open_hits hK hUN hdisj_KU hU_acyc hP_C_K
    hP_C_cov hC0_card hC0_unhit
  have hB : U.card + cycles.card ≤ H.card + S.card :=
    hB_raw.trans (Nat.add_le_add_right (Finset.card_le_card hB_sub) _)
  have hS_indep : IsIndepOn R S := fun u hu v hv =>
    hQ_indep u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2
  obtain ⟨hC1, hC2, hC3⟩ := parent_of_selected_cycle_parents_bound hK hCN hdisj_KC
    Finset.inter_subset_left hP_C_K hS_indep hno_C_to_S hp_inj hp_img hp_uniq
    hcyc_disj hcyc_ge3 hcyc_acyc
  refine ⟨hA, hB, hC1, hC2, hC3, ?_⟩
  have hC3' : S.card ≤ 2 * (parentsOn R K S).card := hC3
  change 2 * U.card + cycles.card ≤ 2 * H.card + 2 * (parentsOn R K S).card
  omega

/-- Real-valued form of `pointwise_two_count_second_hit_bonus`:
`|U| + c / 2 ≤ |H| + |P_K(S)|`. -/
theorem pointwise_two_count_second_hit_bonus_real [DecidableEq V] {R : V → V → Prop}
    {N K U C P_C Q : Finset V} {cycles : Finset (Finset V)} {p : V → V}
    (hK : IsMaxCardAcyclic R N K)
    (hUN : U ⊆ N) (hdisj_KU : Disjoint K U) (hU_acyc : IsAcyclicOn R U)
    (hCN : C ⊆ N) (hdisj_KC : Disjoint K C)
    (hP_C_K : P_C ⊆ K)
    (hP_C_cov : parentsOn R K (U ∩ C) ⊆ P_C)
    (hC0_card : (U ∩ C).card + cycles.card = P_C.card)
    (hC0_unhit : cycles.card ≤ ((U ∩ C) \ Q).card)
    (hQ_indep : IsIndepOn R Q)
    (hno_C_to_S : ∀ v ∈ C, ∀ x ∈ P_C ∩ Q, ¬ R v x)
    (hp_inj : Set.InjOn p C)
    (hp_img : C.image p = P_C)
    (hp_uniq : ∀ v ∈ C, ∀ k ∈ K, R k v → k = p v)
    (hcyc_disj : Set.PairwiseDisjoint (cycles : Set (Finset V)) id)
    (hcyc_ge3 : ∀ cyc ∈ cycles, 3 ≤ cyc.card)
    (hcyc_acyc : ∀ W ⊆ C, (∀ cyc ∈ cycles, ¬ cyc ⊆ W) → IsAcyclicOn R W) :
    (U.card : ℝ) + (cycles.card : ℝ) / 2 ≤
      ((parentsOn R K (U ∩ Q) ∪ (P_C \ Q) ∪ (U \ Q)).card : ℝ) +
        ((parentsOn R K (P_C ∩ Q)).card : ℝ) := by
  have hnat := (pointwise_two_count_second_hit_bonus hK hUN hdisj_KU hU_acyc hCN hdisj_KC
    hP_C_K hP_C_cov hC0_card hC0_unhit hQ_indep hno_C_to_S hp_inj hp_img hp_uniq
    hcyc_disj hcyc_ge3 hcyc_acyc).2.2.2.2.2
  have hreal : (2 * U.card + cycles.card : ℝ) ≤
      (2 * (parentsOn R K (U ∩ Q) ∪ (P_C \ Q) ∪ (U \ Q)).card +
        2 * (parentsOn R K (P_C ∩ Q)).card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **Pointwise Two-Count Second-Hit Bonus for `cyclesOf`:**
Direct packaged specialization for an oriented relation on `N`, an indegree-`≤ 1` subset
`M_cyc ⊆ N \ K` with one break per cycle in `cyclesOf R M_cyc`, an acyclic extension
`U = (M_cyc \ breaks) ∪ X'`, and an independent hit `Q`. -/
theorem pointwise_two_count_bonus_of_cyclesOf [DecidableEq V] {R : V → V → Prop}
    {N K M_cyc breaks X' Q : Finset V}
    (hK : IsMaxCardAcyclic R N K)
    (hori : ∀ a ∈ N, ∀ b ∈ N, R a b → ¬ R b a)
    (hMN : M_cyc ⊆ N) (hdisj_KM : Disjoint K M_cyc)
    (hM_in : ∀ v ∈ M_cyc, inDegOn R M_cyc v ≤ 1)
    (hC_K_in : ∀ v ∈ cyclicCore R M_cyc, inDegOn R K v ≤ 1)
    (hbrk_sub : breaks ⊆ cyclicCore R M_cyc)
    (hbrk_one : ∀ cyc ∈ cyclesOf R M_cyc, (cyc ∩ breaks).card = 1)
    (hX'N : X' ⊆ N) (hdisj_KX' : Disjoint K X') (hdisj_MX' : Disjoint M_cyc X')
    (hU_acyc : IsAcyclicOn R ((M_cyc \ breaks) ∪ X'))
    (hQ_indep : IsIndepOn R Q)
    (hno_C_to_S : ∀ v ∈ cyclicCore R M_cyc,
      ∀ x ∈ parentsOn R K (cyclicCore R M_cyc) ∩ Q, ¬ R v x) :
    let C : Finset V := cyclicCore R M_cyc
    let P_C : Finset V := parentsOn R K C
    let U : Finset V := (M_cyc \ breaks) ∪ X'
    let H : Finset V := parentsOn R K (U ∩ Q) ∪ (P_C \ Q) ∪ (U \ Q)
    let S : Finset V := P_C ∩ Q
    let c : ℕ := (cyclesOf R M_cyc).card
    U.card ≤ H.card ∧
      U.card + c ≤ H.card + S.card ∧
      S.card - S.card / 3 ≤ (parentsOn R K S).card ∧
      2 * S.card ≤ 3 * (parentsOn R K S).card ∧
      S.card ≤ 2 * (parentsOn R K S).card ∧
      2 * U.card + c ≤ 2 * H.card + 2 * (parentsOn R K S).card := by
  dsimp only
  let C : Finset V := cyclicCore R M_cyc
  let P_C : Finset V := parentsOn R K C
  let U : Finset V := (M_cyc \ breaks) ∪ X'
  let cycles : Finset (Finset V) := cyclesOf R M_cyc
  have hCM : C ⊆ M_cyc := cyclicCore_subset R M_cyc
  have hCN : C ⊆ N := hCM.trans hMN
  have hdisj_KC : Disjoint K C := hdisj_KM.mono_right hCM
  have hUN : U ⊆ N := Finset.union_subset (Finset.sdiff_subset.trans hMN) hX'N
  have hdisj_KU : Disjoint K U :=
    Finset.disjoint_union_right.mpr ⟨hdisj_KM.mono_right Finset.sdiff_subset, hdisj_KX'⟩
  obtain ⟨p, hp_inj, hp_img, hp_sing⟩ :=
    exists_uniqueParent_bij hK hori hCN hdisj_KC hC_K_in
  have hp_uniq : ∀ v ∈ C, ∀ k ∈ K, R k v → k = p v := by
    intro v hv k hk hRkv
    have hk_in : k ∈ inNbrsOn R K v := mem_inNbrsOn.mpr ⟨hk, hRkv⟩
    rw [hp_sing v hv, Finset.mem_singleton] at hk_in
    exact hk_in
  have hcyc_disj : Set.PairwiseDisjoint (cycles : Set (Finset V)) id :=
    cyclesOf_pairwiseDisjoint hM_in
  have hcyc_biUnion : cycles.biUnion id = C := cyclesOf_biUnion hM_in
  have hcyc_ge3 : ∀ cyc ∈ cycles, 3 ≤ cyc.card := fun cyc hcyc =>
    cyclesOf_card_ge_three_of_oriented (fun a ha b hb => hori a (hMN ha) b (hMN hb)) hM_in hcyc
  have hcyc_acyc : ∀ W ⊆ C, (∀ cyc ∈ cycles, ¬ cyc ⊆ W) → IsAcyclicOn R W := fun W hWC hno =>
    (isAcyclicOn_iff_not_subset_cyclesOf hM_in (hWC.trans hCM)).mpr hno
  have hUC_eq : U ∩ C = C \ breaks := by
    ext x
    simp only [U, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨_, hxNotB⟩ | hxX', hxC⟩
      · exact ⟨hxC, hxNotB⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj_MX' (hCM hxC) hxX')
    · rintro ⟨hxC, hxNotB⟩
      exact ⟨Or.inl ⟨hCM hxC, hxNotB⟩, hxC⟩
  have hbrk_card : breaks.card = cycles.card := by
    have hbrk_eq : breaks = cycles.biUnion (fun cyc => cyc ∩ breaks) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hx
        have hxC : x ∈ cycles.biUnion id := hcyc_biUnion ▸ hbrk_sub hx
        rcases Finset.mem_biUnion.mp hxC with ⟨cyc, hcyc, hxcyc⟩
        exact ⟨cyc, hcyc, hxcyc, hx⟩
      · rintro ⟨_, _, _, hx⟩
        exact hx
    have hdisj_inter : Set.PairwiseDisjoint (cycles : Set (Finset V)) (fun cyc => cyc ∩ breaks) :=
      fun c₁ hc₁ c₂ hc₂ hne => (hcyc_disj hc₁ hc₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
    calc breaks.card
        = (cycles.biUnion (fun cyc => cyc ∩ breaks)).card := by rw [← hbrk_eq]
      _ = ∑ cyc ∈ cycles, (cyc ∩ breaks).card := Finset.card_biUnion hdisj_inter
      _ = ∑ _cyc ∈ cycles, 1 := Finset.sum_congr rfl (fun cyc hcyc => hbrk_one cyc hcyc)
      _ = cycles.card := by simp
  have hP_C_card : P_C.card = C.card := by
    dsimp only [P_C]
    rw [← hp_img, Finset.card_image_of_injOn hp_inj]
  have hC0_card : (U ∩ C).card + cycles.card = P_C.card := by
    rw [hUC_eq, ← hbrk_card, hP_C_card]
    exact Finset.card_sdiff_add_card_eq_card hbrk_sub
  have hC0_unhit : cycles.card ≤ ((U ∩ C) \ Q).card := by
    have hdisj_piece : Set.PairwiseDisjoint (cycles : Set (Finset V))
        (fun cyc => (cyc \ breaks) \ Q) :=
      fun c₁ hc₁ c₂ hc₂ hne => (hcyc_disj hc₁ hc₂ hne).mono
        (Finset.sdiff_subset.trans Finset.sdiff_subset)
        (Finset.sdiff_subset.trans Finset.sdiff_subset)
    have hsub_all : cycles.biUnion (fun cyc => (cyc \ breaks) \ Q) ⊆ (U ∩ C) \ Q := by
      rw [hUC_eq]
      refine Finset.biUnion_subset.mpr (fun cyc hcyc x hx => ?_)
      rcases Finset.mem_sdiff.mp hx with ⟨hx1, hxQ⟩
      rcases Finset.mem_sdiff.mp hx1 with ⟨hxcyc, hxB⟩
      have hxC : x ∈ C := by
        rw [← hcyc_biUnion]
        exact Finset.mem_biUnion.mpr ⟨cyc, hcyc, hxcyc⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxC, hxB⟩, hxQ⟩
    have hpiece_ge1 : ∀ cyc ∈ cycles, 1 ≤ ((cyc \ breaks) \ Q).card := by
      intro cyc hcyc
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp (hbrk_one cyc hcyc)
      have hb_in : b ∈ cyc ∩ breaks := by rw [hb_eq]; exact Finset.mem_singleton_self b
      have hb_cyc : b ∈ cyc := (Finset.mem_inter.mp hb_in).1
      have hcycer : cyc \ breaks = cyc.erase b := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨hxcyc, hxNotB⟩
          refine ⟨fun hxb => hxNotB (hxb ▸ (Finset.mem_inter.mp hb_in).2), hxcyc⟩
        · rintro ⟨hxb, hxcyc⟩
          refine ⟨hxcyc, fun hxB => hxb ?_⟩
          have hx_in : x ∈ cyc ∩ breaks := Finset.mem_inter.mpr ⟨hxcyc, hxB⟩
          rw [hb_eq, Finset.mem_singleton] at hx_in
          exact hx_in
      rw [hcycer]
      exact Finset.card_pos.mpr
        (exists_nonmem_in_cycle_erase_of_isIndepOn hM_in hQ_indep hcyc (hcyc_ge3 cyc hcyc) hb_cyc)
    calc cycles.card
        = ∑ _cyc ∈ cycles, 1 := by simp
      _ ≤ ∑ cyc ∈ cycles, ((cyc \ breaks) \ Q).card := Finset.sum_le_sum hpiece_ge1
      _ = (cycles.biUnion (fun cyc => (cyc \ breaks) \ Q)).card :=
          (Finset.card_biUnion hdisj_piece).symm
      _ ≤ ((U ∩ C) \ Q).card := Finset.card_le_card hsub_all
  exact pointwise_two_count_second_hit_bonus hK hUN hdisj_KU hU_acyc hCN hdisj_KC
    (parentsOn_subset R K C) (parentsOn_mono Finset.Subset.rfl Finset.inter_subset_right)
    hC0_card hC0_unhit hQ_indep hno_C_to_S hp_inj hp_img hp_uniq
    hcyc_disj hcyc_ge3 hcyc_acyc

end PointwiseTwoCountBonus

end DATG.Core.AcyclicExchange
