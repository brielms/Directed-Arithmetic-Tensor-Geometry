/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.MatroidIntersection
import DATG.Core.LucchesiYounger
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# DATG.Core.OrientationBalance — Multigraph Outdegree Realization, Crossing-Base Decompositions & Hierarchical Orientation Balancing

Pure, surface-free orientation realization and multigraph balancing engine over arbitrary finite
multigraphs `(V, E, u, v)` (allowing both parallel edges and self-loops):

1. **Multigraph Outdegree Realization (`Section 1`):**
   - `internalEdges`, `internalCount`, `oriSrc`, `oriDst`, `oriOutDeg`, `oriInDeg`.
   - `exists_orientation_of_outdeg_demands`: Hakimi–Frank multigraph outdegree realization
     (`∑ x, a x = |E|` and `∀ X, i(X) ≤ ∑_{x ∈ X} a x` iff an orientation realizes `a`),
     proved by total-excess minimization and edge-simple excess-to-deficit path reversal.
2. **Multiplicity-3 Crossing-Base Box Decomposition & Two-Group Parity Selection (`Section 2`):**
   - `internalCount_supermodular` and `isCrossingSupermodular_one_add_internalCount`.
   - `exists_three_crossing_outdeg_decomp` via
     `DATG.Core.MatroidIntersection.crossing_supermodular_box_int_decomp`.
   - `exists_even_residual_row_two_groups`: selects an integral row `a` with even residual
     `d(U₁) - a(U₁)`, even `d(U₂) - a(U₂)`, and even `d_v - a_v` outside `U₁ ∪ U₂`, together
     with both `1 + i(X) ≤ a(X)` and `2 + 2 i(X) ≤ d(X) - a(X)` on every proper nonempty shore.
3. **König Regular Bipartite Edge-Coloring & Arbitrary-Multiplicity Hierarchical Orientation
   Balancing (`Section 3`):**
   - `regular_bipartite_edge_coloring`: every `j`-regular finite bipartite multigraph has a
     proper `j`-edge-coloring, deduced inductively from
     `DATG.Core.MatroidIntersection.konig_bipartite_matching_of_matroid_intersection`.
   - `ClusterTree V` (arbitrary finite rooted partition hierarchy down to singletons) and
     `exists_hierarchical_balanced_orientations`: for EVERY multiplicity `j ≥ 1`, EVERY finite
     multigraph `(V, E, u, v)`, EVERY integral demand `b : V → ℕ` with `∑ b = j |E|` and
     `∀ X, j * i(X) ≤ b(X)`, and EVERY valid `ClusterTree V`, constructs `j` orientations
     summing to `b` whose outdegree sums on **every cluster** differ pairwise by at most `1`.
   - `exists_grouped_balanced_orientations` and `exists_three_grouped_even_residual`: clean
     2-level group-and-singleton specialization and `j = 3` two-exception parity & balance
     selector.
-/

namespace DATG.Core.OrientationBalance

open scoped BigOperators Classical
open DATG.Core.LucchesiYounger DATG.Core.MatroidIntersection

/-! ## Section 1: Multigraph Outdegree Realization -/

section OutdegRealization

variable {V E : Type*}

/-- Edges with both endpoints inside `X` (counting self-loops at vertices in `X`). -/
def internalEdges [DecidableEq V] [Fintype E] (u v : E → V) (X : Finset V) : Finset E :=
  Finset.univ.filter fun e => u e ∈ X ∧ v e ∈ X

/-- Number of edges internal to `X` (including loops at vertices in `X`). -/
def internalCount [DecidableEq V] [Fintype E] (u v : E → V) (X : Finset V) : ℕ :=
  (internalEdges u v X).card

/-- Tail vertex of edge `e` under orientation `dir : E → Bool` (`false`: `u → v`, `true`: `v → u`). -/
def oriSrc (u v : E → V) (dir : E → Bool) (e : E) : V :=
  if dir e then v e else u e

/-- Head vertex of edge `e` under orientation `dir : E → Bool`. -/
def oriDst (u v : E → V) (dir : E → Bool) (e : E) : V :=
  if dir e then u e else v e

/-- Outdegree of vertex `x` under orientation `dir` (loops contribute `1`). -/
def oriOutDeg [DecidableEq V] [Fintype E] (u v : E → V) (dir : E → Bool) (x : V) : ℕ :=
  (Finset.univ.filter fun e => oriSrc u v dir e = x).card

/-- Indegree of vertex `x` under orientation `dir` (loops contribute `1`). -/
def oriInDeg [DecidableEq V] [Fintype E] (u v : E → V) (dir : E → Bool) (x : V) : ℕ :=
  (Finset.univ.filter fun e => oriDst u v dir e = x).card

lemma sum_oriOutDeg_subset [DecidableEq V] [Fintype E]
    (u v : E → V) (dir : E → Bool) (X : Finset V) :
    ∑ x ∈ X, oriOutDeg u v dir x =
      (Finset.univ.filter fun e : E => oriSrc u v dir e ∈ X).card := by
  unfold oriOutDeg
  symm
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun e : E => oriSrc u v dir e ∈ X)
    (t := X) (f := oriSrc u v dir) (fun e he => (Finset.mem_filter.mp he).2)]
  refine Finset.sum_congr rfl fun x hx => ?_
  congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩

lemma sum_oriInDeg_subset [DecidableEq V] [Fintype E]
    (u v : E → V) (dir : E → Bool) (X : Finset V) :
    ∑ x ∈ X, oriInDeg u v dir x =
      (Finset.univ.filter fun e : E => oriDst u v dir e ∈ X).card := by
  unfold oriInDeg
  symm
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun e : E => oriDst u v dir e ∈ X)
    (t := X) (f := oriDst u v dir) (fun e he => (Finset.mem_filter.mp he).2)]
  refine Finset.sum_congr rfl fun x hx => ?_
  congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩

lemma sum_oriOutDeg [Fintype V] [DecidableEq V] [Fintype E]
    (u v : E → V) (dir : E → Bool) :
    ∑ x : V, oriOutDeg u v dir x = Fintype.card E := by
  rw [sum_oriOutDeg_subset]
  simp

lemma internalCount_le_sum_oriOutDeg [DecidableEq V] [Fintype E]
    (u v : E → V) (dir : E → Bool) (X : Finset V) :
    internalCount u v X ≤ ∑ x ∈ X, oriOutDeg u v dir x := by
  rw [sum_oriOutDeg_subset, internalCount]
  refine Finset.card_le_card fun e he => ?_
  rcases (Finset.mem_filter.mp he).2 with ⟨hu, hv⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
  dsimp only [oriSrc]
  cases dir e <;> simp [hu, hv]

lemma sum_oriOutDeg_eq_internalCount_of_closed [DecidableEq V] [Fintype E]
    (u v : E → V) (dir : E → Bool) (X : Finset V)
    (hclosed : ∀ e : E, oriSrc u v dir e ∈ X → oriDst u v dir e ∈ X) :
    ∑ x ∈ X, oriOutDeg u v dir x = internalCount u v X := by
  rw [sum_oriOutDeg_subset, internalCount]
  congr 1; ext e
  simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hs
    have hd := hclosed e hs
    cases h : dir e <;> simp [oriSrc, oriDst, h] at hs hd ⊢ <;> exact ⟨‹_›, ‹_›⟩
  · rintro ⟨hu, hv⟩
    cases h : dir e <;> simp [oriSrc, h, hu, hv]

/-- Directed edge walk from `x` to `y` in orientation `dir`. -/
private def IsOriWalk (u v : E → V) (dir : E → Bool) : V → V → List E → Prop
  | x, y, [] => x = y
  | x, y, e :: es => oriSrc u v dir e = x ∧ IsOriWalk u v dir (oriDst u v dir e) y es

private lemma isOriWalk_append {u v : E → V} {dir : E → Bool} {x y z : V} {p q : List E}
    (hp : IsOriWalk u v dir x y p) (hq : IsOriWalk u v dir y z q) :
    IsOriWalk u v dir x z (p ++ q) := by
  induction p generalizing x with
  | nil => exact hp ▸ hq
  | cons e es ih => exact ⟨hp.1, ih hp.2⟩

private lemma isOriWalk_split {u v : E → V} {dir : E → Bool} {x z : V} {p q : List E}
    (h : IsOriWalk u v dir x z (p ++ q)) :
    ∃ y : V, IsOriWalk u v dir x y p ∧ IsOriWalk u v dir y z q := by
  induction p generalizing x with
  | nil => exact ⟨x, rfl, h⟩
  | cons e es ih =>
    obtain ⟨y, hp, hq⟩ := ih h.2
    exact ⟨y, ⟨h.1, hp⟩, hq⟩

private lemma isOriWalk_exists_nodup {u v : E → V} {dir : E → Bool} {s t : V} :
    ∀ {n : ℕ} {p : List E}, p.length = n → IsOriWalk u v dir s t p →
      ∃ q : List E, IsOriWalk u v dir s t q ∧ q.Nodup := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hn hp
    by_cases hnd : p.Nodup
    · exact ⟨p, hp, hnd⟩
    · have hex : ∃ p₁ e p₂ p₃, p = p₁ ++ e :: p₂ ++ e :: p₃ := by
        clear hn hp
        induction p with
        | nil => exact (hnd List.nodup_nil).elim
        | cons x xs ihx =>
          rw [List.nodup_cons] at hnd
          by_cases hmem : x ∈ xs
          · obtain ⟨p₂, p₃, rfl⟩ := List.append_of_mem hmem
            exact ⟨[], x, p₂, p₃, by simp⟩
          · obtain ⟨p₁, e, p₂, p₃, rfl⟩ := ihx (fun h => hnd ⟨hmem, h⟩)
            exact ⟨x :: p₁, e, p₂, p₃, by simp⟩
      obtain ⟨p₁, e, p₂, p₃, rfl⟩ := hex
      have h1 : IsOriWalk u v dir s t (p₁ ++ ((e :: p₂) ++ (e :: p₃))) := by
        simpa [List.append_assoc] using hp
      obtain ⟨y₁, hp₁, hrest⟩ := isOriWalk_split h1
      obtain ⟨y₂, hmid, hp₃⟩ := isOriWalk_split hrest
      have hy : y₁ = y₂ := hmid.1.symm.trans hp₃.1
      have hshort : IsOriWalk u v dir s t (p₁ ++ e :: p₃) :=
        isOriWalk_append hp₁ (hy ▸ hp₃)
      have hlt : (p₁ ++ e :: p₃).length < n := by
        rw [← hn]; simp
      exact ih (p₁ ++ e :: p₃).length hlt rfl hshort

private lemma isOriWalk_balance [DecidableEq V] {u v : E → V} {dir : E → Bool} :
    ∀ {s t : V} {p : List E}, IsOriWalk u v dir s t p → ∀ x : V,
      ((p.filter fun e => decide (oriDst u v dir e = x)).length : ℤ) -
      ((p.filter fun e => decide (oriSrc u v dir e = x)).length : ℤ) =
      (if x = t then (1 : ℤ) else 0) - (if x = s then (1 : ℤ) else 0)
  | s, t, [], h, x => by
    have hst : s = t := h
    subst hst; simp
  | s, t, e :: es, h, x => by
    have ih := isOriWalk_balance h.2 x
    simp only [List.filter_cons, h.1]
    rcases eq_or_ne (oriDst u v dir e) x with h1 | h1 <;>
      rcases eq_or_ne s x with h2 | h2
    · subst h1; subst h2
      simp only [decide_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
      omega
    · subst h1
      have h2' : oriDst u v dir e ≠ s := Ne.symm h2
      simp only [h2, h2', decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
      omega
    · subst h2
      have h1' : s ≠ oriDst u v dir e := Ne.symm h1
      simp only [h1, h1', decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
      omega
    · have h1' : x ≠ oriDst u v dir e := Ne.symm h1
      have h2' : x ≠ s := Ne.symm h2
      simp only [h1, h2, h1', h2', decide_false, ↓reduceIte, Bool.false_eq_true] at ih ⊢
      omega

/-- **Multigraph Outdegree Realization Theorem (allowing loops & parallel edges):**
An integral vector `a : V → ℕ` is the outdegree sequence of some orientation `dir : E → Bool`
of `(V, E, u, v)` whenever `∑ x, a x = |E|` and `∀ X : Finset V, i(X) ≤ ∑ x ∈ X, a x`. -/
theorem exists_orientation_of_outdeg_demands [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (u v : E → V) (a : V → ℕ)
    (hsum : ∑ x : V, a x = Fintype.card E)
    (hcut : ∀ X : Finset V, internalCount u v X ≤ ∑ x ∈ X, a x) :
    ∃ dir : E → Bool, ∀ x : V, oriOutDeg u v dir x = a x := by
  let excess : (E → Bool) → ℕ := fun dir => ∑ x : V, (oriOutDeg u v dir x - a x)
  have hne : (Finset.univ : Finset (E → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨dir, _, hmin⟩ := Finset.exists_min_image Finset.univ excess hne
  by_cases hex0 : excess dir = 0
  · refine ⟨dir, ?_⟩
    have hle : ∀ x : V, oriOutDeg u v dir x ≤ a x := fun x => by
      have h0 : oriOutDeg u v dir x - a x = 0 :=
        Finset.sum_eq_zero_iff.mp hex0 x (Finset.mem_univ x)
      omega
    have hsum_eq : ∑ x : V, oriOutDeg u v dir x = ∑ x : V, a x :=
      (sum_oriOutDeg u v dir).trans hsum.symm
    exact fun x => (Finset.sum_eq_sum_iff_of_le (fun y _ => hle y)).mp hsum_eq x (Finset.mem_univ x)
  · exfalso
    have hs_ex : ∃ s : V, a s < oriOutDeg u v dir s := by
      by_contra hall; push Not at hall
      have : excess dir = 0 := Finset.sum_eq_zero fun x _ => by have := hall x; omega
      exact hex0 this
    obtain ⟨s, hs⟩ := hs_ex
    let stepRel : V → V → Prop := fun x y => ∃ e : E, oriSrc u v dir e = x ∧ oriDst u v dir e = y
    let Reach : V → V → Prop := Relation.ReflTransGen stepRel
    let R : Finset V := Finset.univ.filter fun y => Reach s y
    have hsR : s ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ s, Relation.ReflTransGen.refl⟩
    have hR_closed : ∀ e : E, oriSrc u v dir e ∈ R → oriDst u v dir e ∈ R := fun e he => by
      have hr : Reach s (oriSrc u v dir e) := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.tail hr ⟨e, rfl, rfl⟩⟩
    have hR_le : ∑ x ∈ R, oriOutDeg u v dir x ≤ ∑ x ∈ R, a x := by
      rw [sum_oriOutDeg_eq_internalCount_of_closed u v dir R hR_closed]
      exact hcut R
    have ht_ex : ∃ t ∈ R, oriOutDeg u v dir t < a t := by
      by_contra hall; push Not at hall
      have hgt : ∑ x ∈ R, a x < ∑ x ∈ R, oriOutDeg u v dir x :=
        Finset.sum_lt_sum (fun x hx => hall x hx) ⟨s, hsR, hs⟩
      omega
    obtain ⟨t, htR, ht⟩ := ht_ex
    have hst_ne : s ≠ t := by rintro rfl; omega
    have hreach_st : Reach s t := (Finset.mem_filter.mp htR).2
    have hwalk_all : ∀ a b : V, Reach a b → ∃ p : List E, IsOriWalk u v dir a b p := by
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨[], rfl⟩
      | @head x y hxy _ ih =>
        obtain ⟨e, he1, he2⟩ := hxy
        obtain ⟨p, hp⟩ := ih
        exact ⟨e :: p, he1, he2 ▸ hp⟩
    obtain ⟨p₀, hp₀⟩ := hwalk_all s t hreach_st
    obtain ⟨p, hp_walk, hp_nd⟩ := isOriWalk_exists_nodup rfl hp₀
    let P : Finset E := p.toFinset
    let dir' : E → Bool := fun e => if e ∈ P then !dir e else dir e
    have hdeg_change : ∀ x : V,
        (oriOutDeg u v dir' x : ℤ) =
        (oriOutDeg u v dir x : ℤ) + (if x = t then 1 else 0) - (if x = s then 1 else 0) := by
      intro x
      have hsplit : ∀ d : E → Bool,
          oriOutDeg u v d x =
          (P.filter fun e => oriSrc u v d e = x).card +
          ((Finset.univ \ P).filter fun e => oriSrc u v d e = x).card := fun d => by
        unfold oriOutDeg
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff]
          tauto
        · exact Finset.disjoint_left.mpr fun e h1 h2 =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      have hout_eq :
          ((Finset.univ \ P).filter fun e => oriSrc u v dir' e = x) =
          ((Finset.univ \ P).filter fun e => oriSrc u v dir e = x) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨heP, h⟩ <;> refine ⟨heP, ?_⟩
        · simpa [oriSrc, dir', heP] using h
        · simpa [oriSrc, dir', heP] using h
      have hin_eq :
          (P.filter fun e => oriSrc u v dir' e = x) =
          (P.filter fun e => oriDst u v dir e = x) := by
        ext e
        simp only [Finset.mem_filter]
        constructor <;> rintro ⟨heP, h⟩ <;> refine ⟨heP, ?_⟩
        · cases hd : dir e <;> simp [dir', heP, oriSrc, oriDst, hd] at h ⊢ <;> exact h
        · cases hd : dir e <;> simp [dir', heP, oriSrc, oriDst, hd] at h ⊢ <;> exact h
      have hcard_dst : (P.filter fun e => oriDst u v dir e = x).card =
          (p.filter fun e => decide (oriDst u v dir e = x)).length := by
        rw [← List.toFinset_card_of_nodup (hp_nd.filter _)]
        congr 1; ext e; simp [P]
      have hcard_src : (P.filter fun e => oriSrc u v dir e = x).card =
          (p.filter fun e => decide (oriSrc u v dir e = x)).length := by
        rw [← List.toFinset_card_of_nodup (hp_nd.filter _)]
        congr 1; ext e; simp [P]
      have h1 := hsplit dir'
      have h2 := hsplit dir
      rw [hout_eq, hin_eq, hcard_dst] at h1
      rw [hcard_src] at h2
      have hbal := isOriWalk_balance hp_walk x
      omega
    have hlt_ex : excess dir' < excess dir := by
      refine Finset.sum_lt_sum (fun x _ => ?_) ⟨s, Finset.mem_univ s, ?_⟩
      · have hc := hdeg_change x
        by_cases hxs : x = s
        · subst hxs; simp [hst_ne] at hc; omega
        · by_cases hxt : x = t
          · subst hxt; simp [Ne.symm hst_ne] at hc; omega
          · simp [hxs, hxt] at hc; omega
      · have hc := hdeg_change s
        simp [hst_ne] at hc; omega
    have hle_min := hmin dir' (Finset.mem_univ dir')
    omega

end OutdegRealization

/-! ## Section 2: Multiplicity-3 Crossing-Base Box Decomposition & Two-Group Parity Selection -/

section CrossingThreeDecomp

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
/-- Internal edge count `i(X)` is supermodular on ALL subsets of `V` (allowing loops & parallels). -/
lemma internalCount_supermodular (u v : E → V) (X Y : Finset V) :
    (internalCount u v X : ℤ) + (internalCount u v Y : ℤ) ≤
      (internalCount u v (X ∩ Y) : ℤ) + (internalCount u v (X ∪ Y) : ℤ) := by
  have hcast : ∀ Z : Finset V, (internalCount u v Z : ℤ) =
      ∑ e : E, if u e ∈ Z ∧ v e ∈ Z then (1 : ℤ) else 0 := fun Z => by
    simp [internalCount, internalEdges, Finset.sum_boole]
  rw [hcast X, hcast Y, hcast (X ∩ Y), hcast (X ∪ Y), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases h1 : u e ∈ X <;> by_cases h2 : u e ∈ Y <;>
    by_cases h3 : v e ∈ X <;> by_cases h4 : v e ∈ Y <;>
    simp [h1, h2, h3, h4]

/-- The family of all nonempty proper subsets of `V`. -/
def properNonempty (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  Finset.univ.filter fun X : Finset V => X.Nonempty ∧ X ≠ Finset.univ

lemma mem_properNonempty {X : Finset V} :
    X ∈ properNonempty V ↔ X.Nonempty ∧ X ≠ Finset.univ := by
  simp [properNonempty]

lemma isCrossingFamily_properNonempty : IsCrossingFamily (properNonempty V) := by
  intro X hX Y hY hc
  simp only [mem_properNonempty] at hX hY ⊢
  refine ⟨⟨hc.1, fun huniv => hX.2 (Finset.eq_univ_iff_forall.mpr fun v =>
    (Finset.mem_inter.mp (huniv ▸ Finset.mem_univ v)).1)⟩,
    ⟨hc.1.mono Finset.inter_subset_left |>.mono Finset.subset_union_left, hc.2.1⟩⟩

omit [DecidableEq E] in
lemma isCrossingSupermodular_one_add_internalCount (u v : E → V) :
    IsCrossingSupermodular (properNonempty V) (fun X => 1 + (internalCount u v X : ℤ)) := by
  intro X _ Y _ _
  have := internalCount_supermodular u v X Y
  dsimp only; omega

omit [DecidableEq E] in
/-- **Multiplicity-3 Crossing-Base Box Decomposition:**
Invokes `MatroidIntersection.crossing_supermodular_box_int_decomp` at `j = 3` with
`p(X) = 1 + i(X)` and coordinate boxes `[d_v / 3, (d_v + 2) / 3]`. -/
theorem exists_three_crossing_outdeg_decomp (u v : E → V) (d : V → ℕ)
    (hsum : ∑ x : V, d x = 3 * Fintype.card E)
    (hcut : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      3 + 3 * internalCount u v X ≤ ∑ x ∈ X, d x) :
    ∃ a : Fin 3 → V → ℕ,
      (∀ (i : Fin 3) (x : V), d x / 3 ≤ a i x ∧ a i x ≤ (d x + 2) / 3) ∧
      (∀ i : Fin 3, ∑ x : V, a i x = Fintype.card E) ∧
      (∀ (i : Fin 3) (X : Finset V), X.Nonempty → X ≠ Finset.univ →
        1 + internalCount u v X ≤ ∑ x ∈ X, a i x) ∧
      (∀ x : V, a 0 x + a 1 x + a 2 x = d x) := by
  let l : V → ℤ := fun x => (d x / 3 : ℕ)
  let ub : V → ℤ := fun x => ((d x + 2) / 3 : ℕ)
  let m : V → ℤ := fun x => (d x : ℤ)
  obtain ⟨z, hz_box, hz_sum⟩ := crossing_supermodular_box_int_decomp
    (properNonempty V) isCrossingFamily_properNonempty
    (fun X => 1 + (internalCount u v X : ℤ))
    (isCrossingSupermodular_one_add_internalCount u v)
    l ub (Fintype.card E : ℤ) 3 (by decide) m
    (fun x => by dsimp only [l, ub, m]; omega)
    (by dsimp only [m]; exact_mod_cast hsum)
    (fun X hX => by
      rcases mem_properNonempty.mp hX with ⟨hXne, hXnu⟩
      have h1 := hcut X hXne hXnu
      dsimp only [m]
      have h2 : ((∑ x ∈ X, d x : ℕ) : ℤ) = ∑ x ∈ X, (d x : ℤ) := by push_cast; rfl
      omega)
  let a : Fin 3 → V → ℕ := fun i x => (z i x).toNat
  have hz_nn : ∀ i x, 0 ≤ z i x := fun i x => by
    have h1 := ((hz_box i).1 x).1
    dsimp only [l] at h1; omega
  have ha_cast : ∀ i x, (a i x : ℤ) = z i x := fun i x => Int.toNat_of_nonneg (hz_nn i x)
  refine ⟨a, fun i x => ?_, fun i => ?_, fun i X hXne hXnu => ?_, fun x => ?_⟩
  · have ⟨hlo, hhi⟩ := (hz_box i).1 x
    dsimp only [l, ub] at hlo hhi
    have := ha_cast i x
    omega
  · have hs := (hz_box i).2.1
    have hcast : ((∑ x : V, a i x : ℕ) : ℤ) = ∑ x : V, z i x := by
      push_cast; exact Finset.sum_congr rfl fun x _ => ha_cast i x
    omega
  · have hc := (hz_box i).2.2 X (mem_properNonempty.mpr ⟨hXne, hXnu⟩)
    dsimp only at hc
    have hcast : ((∑ x ∈ X, a i x : ℕ) : ℤ) = ∑ x ∈ X, z i x := by
      push_cast; exact Finset.sum_congr rfl fun x _ => ha_cast i x
    omega
  · have h3 := hz_sum x
    rw [Fin.sum_univ_three] at h3
    dsimp only [m] at h3
    have h0 := ha_cast 0 x
    have h1 := ha_cast 1 x
    have h2 := ha_cast 2 x
    omega

private lemma even_finset_sum {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

omit [DecidableEq E] in
/-- **Two-Group Parity Row Selection:**
Given `d` divisible by `3` outside two disjoint groups `U₁, U₂`, selects ONE row `a` from the
multiplicity-3 crossing-base decomposition satisfying:
- `a(X) ≥ 1 + i(X)` AND `d(X) - a(X) ≥ 2 + 2 i(X)` on every proper nonempty shore `X`,
- `Even (d(U₁) - a(U₁))`, `Even (d(U₂) - a(U₂))`, and `Even (d_v - a_v)` for all `v ∉ U₁ ∪ U₂`. -/
theorem exists_even_residual_row_two_groups (u v : E → V) (d : V → ℕ)
    (U₁ U₂ : Finset V) (hdisj : Disjoint U₁ U₂)
    (hdiv : ∀ x : V, x ∉ U₁ → x ∉ U₂ → 3 ∣ d x)
    (hsum : ∑ x : V, d x = 3 * Fintype.card E)
    (hcut : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      3 + 3 * internalCount u v X ≤ ∑ x ∈ X, d x) :
    ∃ a : V → ℕ,
      (∀ x : V, a x ≤ d x) ∧
      (∀ x : V, d x / 3 ≤ a x ∧ a x ≤ (d x + 2) / 3) ∧
      (∑ x : V, a x = Fintype.card E) ∧
      (∀ X : Finset V, internalCount u v X ≤ ∑ x ∈ X, a x) ∧
      (∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
        1 + internalCount u v X ≤ ∑ x ∈ X, a x) ∧
      (∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
        2 + 2 * internalCount u v X ≤ ∑ x ∈ X, (d x - a x)) ∧
      Even (∑ x ∈ U₁, (d x - a x)) ∧
      Even (∑ x ∈ U₂, (d x - a x)) ∧
      (∀ x : V, x ∉ U₁ → x ∉ U₂ → Even (d x - a x)) := by
  obtain ⟨rows, hbox, htot, hsh, hadd⟩ := exists_three_crossing_outdeg_decomp u v d hsum hcut
  have hle_d : ∀ (i : Fin 3) (x : V), rows i x ≤ d x := fun i x => by
    have h1 := Finset.single_le_sum (f := fun j : Fin 3 => rows j x)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [Fin.sum_univ_three] at h1
    have := hadd x; omega
  let r : Fin 3 → ℕ := fun i => ∑ x ∈ U₁, (d x - rows i x)
  have hr_sum : r 0 + r 1 + r 2 = 2 * ∑ x ∈ U₁, d x := by
    dsimp only [r]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h0 := hle_d 0 x; have h1 := hle_d 1 x; have h2 := hle_d 2 x; have h3 := hadd x
    omega
  have hi₀_ex : ∃ i₀ : Fin 3, Even (r i₀) := by
    by_contra hall; push Not at hall
    have h0 : r 0 % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hall 0))
    have h1 : r 1 % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hall 1))
    have h2 : r 2 % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hall 2))
    omega
  obtain ⟨i₀, hi₀⟩ := hi₀_ex
  let a := rows i₀
  have hother : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      2 + 2 * internalCount u v X ≤ ∑ x ∈ X, (d x - a x) := by
    intro X hXne hXnu
    dsimp only [a]
    fin_cases i₀
    · have h1 := hsh 1 X hXne hXnu
      have h2 := hsh 2 X hXne hXnu
      have heq : ∑ x ∈ X, (d x - rows 0 x) = ∑ x ∈ X, rows 1 x + ∑ x ∈ X, rows 2 x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by have := hadd x; omega
      change 2 + 2 * internalCount u v X ≤ ∑ x ∈ X, (d x - rows 0 x)
      omega
    · have h0 := hsh 0 X hXne hXnu
      have h2 := hsh 2 X hXne hXnu
      have heq : ∑ x ∈ X, (d x - rows 1 x) = ∑ x ∈ X, rows 0 x + ∑ x ∈ X, rows 2 x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by have := hadd x; omega
      change 2 + 2 * internalCount u v X ≤ ∑ x ∈ X, (d x - rows 1 x)
      omega
    · have h0 := hsh 0 X hXne hXnu
      have h1 := hsh 1 X hXne hXnu
      have heq : ∑ x ∈ X, (d x - rows 2 x) = ∑ x ∈ X, rows 0 x + ∑ x ∈ X, rows 1 x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by have := hadd x; omega
      change 2 + 2 * internalCount u v X ≤ ∑ x ∈ X, (d x - rows 2 x)
      omega
  have heven_out : ∀ x : V, x ∉ U₁ → x ∉ U₂ → Even (d x - a x) := by
    intro x hx1 hx2
    obtain ⟨q, hq⟩ := hdiv x hx1 hx2
    have ⟨hlo, hhi⟩ := hbox i₀ x
    dsimp only [a]
    have haq : rows i₀ x = q := by omega
    exact ⟨q, by omega⟩
  have heven_U₂ : Even (∑ x ∈ U₂, (d x - a x)) := by
    let Rest : Finset V := Finset.univ \ (U₁ ∪ U₂)
    have hpart : ∑ x : V, (d x - a x) =
        ∑ x ∈ U₁, (d x - a x) + ∑ x ∈ U₂, (d x - a x) + ∑ x ∈ Rest, (d x - a x) := by
      have hu : (U₁ ∪ U₂) ∪ Rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hd_rest : Disjoint (U₁ ∪ U₂) Rest := Finset.disjoint_sdiff
      rw [← hu, Finset.sum_union hd_rest, Finset.sum_union hdisj]
    have htot_res : ∑ x : V, (d x - a x) = 2 * Fintype.card E := by
      have h1 : ∑ x : V, (d x - a x) + ∑ x : V, a x = ∑ x : V, d x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (hle_d i₀ x)
      have h2 : ∑ x : V, a x = Fintype.card E := htot i₀
      omega
    have hev_rest : Even (∑ x ∈ Rest, (d x - a x)) :=
      even_finset_sum Rest _ fun x hx => by
        have hnot : x ∉ U₁ ∪ U₂ := (Finset.mem_sdiff.mp hx).2
        rw [Finset.mem_union, not_or] at hnot
        exact heven_out x hnot.1 hnot.2
    obtain ⟨k1, hk1⟩ := hi₀
    obtain ⟨kR, hkR⟩ := hev_rest
    dsimp only [r, a] at hk1 hpart htot_res hkR ⊢
    refine ⟨Fintype.card E - k1 - kR, ?_⟩
    omega
  refine ⟨a, hle_d i₀, hbox i₀, htot i₀, ?_, hsh i₀, hother, hi₀, heven_U₂, heven_out⟩
  intro X
  by_cases hX0 : X = ∅
  · subst hX0; simp [internalCount, internalEdges]
  · by_cases hXu : X = Finset.univ
    · subst hXu; change internalCount u v Finset.univ ≤ ∑ x : V, rows i₀ x
      rw [htot i₀]; exact Finset.card_le_univ _
    · have h1 : 1 + internalCount u v X ≤ ∑ x ∈ X, a x :=
        hsh i₀ X (Finset.nonempty_iff_ne_empty.mpr hX0) hXu
      omega

end CrossingThreeDecomp

/-! ## Section 3: König Regular Bipartite Edge-Coloring & Arbitrary-Multiplicity Hierarchical Balancing -/

section HierarchicalBalancing

/-- **König's `j`-Regular Bipartite Multigraph Edge-Coloring Theorem:**
Every finite `j`-regular bipartite multigraph has a proper `j`-edge-coloring in which every
left node and every right node sees each color in `Fin j` exactly once. -/
theorem regular_bipartite_edge_coloring :
    ∀ (j : ℕ) {L R B : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
      [Fintype B] [DecidableEq B] (left : B → L) (right : B → R),
      (∀ l : L, (Finset.univ.filter fun b => left b = l).card = j) →
      (∀ r : R, (Finset.univ.filter fun b => right b = r).card = j) →
      ∃ col : B → Fin j,
        (∀ b₁ b₂ : B, left b₁ = left b₂ → col b₁ = col b₂ → b₁ = b₂) ∧
        (∀ b₁ b₂ : B, right b₁ = right b₂ → col b₁ = col b₂ → b₁ = b₂) := by
  intro j
  induction j with
  | zero =>
    intro L R B _ _ _ _ _ _ left _ hL _
    have hB0 : Fintype.card B = 0 := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset B))
        (t := (Finset.univ : Finset L)) (f := left) (fun _ _ => Finset.mem_univ _)
      have h2 : ∑ l : L, (Finset.univ.filter fun b => left b = l).card = 0 :=
        Finset.sum_eq_zero fun l _ => hL l
      simpa using h1.trans h2
    have hemp : IsEmpty B := Fintype.card_eq_zero_iff.mp hB0
    exact ⟨fun b => hemp.elim b, fun b => hemp.elim b, fun b => hemp.elim b⟩
  | succ k ih =>
    intro L R B _ _ _ _ _ _ left right hL hR
    have hBL : Fintype.card B = (k + 1) * Fintype.card L := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset B))
        (t := (Finset.univ : Finset L)) (f := left) (fun _ _ => Finset.mem_univ _)
      simp only [Finset.card_univ, hL, Finset.sum_const, smul_eq_mul] at h1
      rw [h1, mul_comm]
    have hBR : Fintype.card B = (k + 1) * Fintype.card R := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset B))
        (t := (Finset.univ : Finset R)) (f := right) (fun _ _ => Finset.mem_univ _)
      simp only [Finset.card_univ, hR, Finset.sum_const, smul_eq_mul] at h1
      rw [h1, mul_comm]
    have hLR : Fintype.card L = Fintype.card R := by nlinarith
    obtain ⟨M, CL, CR, hML, hMR, hcov, hMcard⟩ :=
      konig_bipartite_matching_of_matroid_intersection left right
    have hB_le : Fintype.card B ≤ (k + 1) * (CL.card + CR.card) := by
      have hsub : (Finset.univ : Finset B) ⊆
          (CL.biUnion fun l => Finset.univ.filter fun b => left b = l) ∪
          (CR.biUnion fun r => Finset.univ.filter fun b => right b = r) := by
        intro b _
        rcases hcov b with hl | hr
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨left b, hl, by simp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨right b, hr, by simp⟩)
      calc Fintype.card B = (Finset.univ : Finset B).card := rfl
        _ ≤ ((CL.biUnion fun l => Finset.univ.filter fun b => left b = l) ∪
            (CR.biUnion fun r => Finset.univ.filter fun b => right b = r)).card :=
              Finset.card_le_card hsub
        _ ≤ (CL.biUnion fun l => Finset.univ.filter fun b => left b = l).card +
            (CR.biUnion fun r => Finset.univ.filter fun b => right b = r).card :=
              Finset.card_union_le _ _
        _ ≤ (∑ l ∈ CL, (Finset.univ.filter fun b => left b = l).card) +
            (∑ r ∈ CR, (Finset.univ.filter fun b => right b = r).card) :=
              Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
        _ = (k + 1) * (CL.card + CR.card) := by
              simp only [hL, hR, Finset.sum_const, smul_eq_mul]; ring
    have hM_ge_L : Fintype.card L ≤ M.card := by nlinarith
    have hM_le_L : M.card ≤ Fintype.card L := by
      calc M.card = (M.image left).card :=
            (Finset.card_image_of_injOn fun b₁ hb₁ b₂ hb₂ h => hML b₁ hb₁ b₂ hb₂ h).symm
        _ ≤ Fintype.card L := Finset.card_le_univ _
    have hM_eq_L : M.card = Fintype.card L := le_antisymm hM_le_L hM_ge_L
    have hM_imgL : M.image left = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_image_of_injOn fun b₁ hb₁ b₂ hb₂ h => hML b₁ hb₁ b₂ hb₂ h, hM_eq_L])
    have hM_imgR : M.image right = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_image_of_injOn fun b₁ hb₁ b₂ hb₂ h => hMR b₁ hb₁ b₂ hb₂ h, hM_eq_L, hLR])
    let B' := {b : B // b ∉ M}
    have hL' : ∀ l : L, (Finset.univ.filter fun b : B' => left b.1 = l).card = k := by
      intro l
      obtain ⟨b₀, hb₀M, hb₀l⟩ := Finset.mem_image.mp (hM_imgL ▸ Finset.mem_univ l)
      have hcard_eq : (Finset.univ.filter fun b : B' => left b.1 = l).card =
          ((Finset.univ.filter fun b : B => left b = l).erase b₀).card := by
        refine Finset.card_bij (fun b _ => b.1) (fun b hb => ?_)
          (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ?_)
        · rcases Finset.mem_filter.mp hb with ⟨_, hbl⟩
          exact Finset.mem_erase.mpr ⟨fun heq => b.2 (heq ▸ hb₀M),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbl⟩⟩
        · rcases Finset.mem_erase.mp hb with ⟨hbne, hbf⟩
          have hbl : left b = l := (Finset.mem_filter.mp hbf).2
          have hb_notM : b ∉ M := fun hbM => hbne (hML b hbM b₀ hb₀M (hbl.trans hb₀l.symm))
          exact ⟨⟨b, hb_notM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbl⟩, rfl⟩
      have hmem : b₀ ∈ Finset.univ.filter fun b : B => left b = l :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀l⟩
      rw [hcard_eq, Finset.card_erase_of_mem hmem, hL]
      omega
    have hR' : ∀ r : R, (Finset.univ.filter fun b : B' => right b.1 = r).card = k := by
      intro r
      obtain ⟨b₀, hb₀M, hb₀r⟩ := Finset.mem_image.mp (hM_imgR ▸ Finset.mem_univ r)
      have hcard_eq : (Finset.univ.filter fun b : B' => right b.1 = r).card =
          ((Finset.univ.filter fun b : B => right b = r).erase b₀).card := by
        refine Finset.card_bij (fun b _ => b.1) (fun b hb => ?_)
          (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ?_)
        · rcases Finset.mem_filter.mp hb with ⟨_, hbr⟩
          exact Finset.mem_erase.mpr ⟨fun heq => b.2 (heq ▸ hb₀M),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr⟩⟩
        · rcases Finset.mem_erase.mp hb with ⟨hbne, hbf⟩
          have hbr : right b = r := (Finset.mem_filter.mp hbf).2
          have hb_notM : b ∉ M := fun hbM => hbne (hMR b hbM b₀ hb₀M (hbr.trans hb₀r.symm))
          exact ⟨⟨b, hb_notM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr⟩, rfl⟩
      have hmem : b₀ ∈ Finset.univ.filter fun b : B => right b = r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀r⟩
      rw [hcard_eq, Finset.card_erase_of_mem hmem, hR]
      omega
    obtain ⟨col', hcol'L, hcol'R⟩ := ih (fun b : B' => left b.1) (fun b : B' => right b.1) hL' hR'
    let col : B → Fin (k + 1) := fun b => if h : b ∈ M then 0 else (col' ⟨b, h⟩).succ
    refine ⟨col, fun b₁ b₂ hl hcol => ?_, fun b₁ b₂ hr hcol => ?_⟩
    · by_cases h1 : b₁ ∈ M <;> by_cases h2 : b₂ ∈ M
      · exact hML b₁ h1 b₂ h2 hl
      · exfalso; simp only [col, h1, h2, ↓reduceDIte] at hcol
        exact Fin.succ_ne_zero _ hcol.symm
      · exfalso; simp only [col, h1, h2, ↓reduceDIte] at hcol
        exact Fin.succ_ne_zero _ hcol
      · simp only [col, h1, h2, ↓reduceDIte] at hcol
        exact congrArg Subtype.val (hcol'L ⟨b₁, h1⟩ ⟨b₂, h2⟩ hl (Fin.succ_injective _ hcol))
    · by_cases h1 : b₁ ∈ M <;> by_cases h2 : b₂ ∈ M
      · exact hMR b₁ h1 b₂ h2 hr
      · exfalso; simp only [col, h1, h2, ↓reduceDIte] at hcol
        exact Fin.succ_ne_zero _ hcol.symm
      · exfalso; simp only [col, h1, h2, ↓reduceDIte] at hcol
        exact Fin.succ_ne_zero _ hcol
      · simp only [col, h1, h2, ↓reduceDIte] at hcol
        exact congrArg Subtype.val (hcol'R ⟨b₁, h1⟩ ⟨b₂, h2⟩ hr (Fin.succ_injective _ hcol))

/-! ### Arbitrary Rooted Partition Hierarchies (`ClusterTree`) -/

/-- A rooted hierarchy of clusters over `V` whose leaves are vertices of `V`. -/
inductive ClusterTree (V : Type*) where
  | leaf (v : V) : ClusterTree V
  | node (children : List (ClusterTree V)) : ClusterTree V

/-- Vertices contained in a `ClusterTree`. -/
def ClusterTree.verts {V : Type*} [DecidableEq V] : ClusterTree V → Finset V
  | .leaf v => {v}
  | .node cs => cs.foldr (fun t acc => t.verts ∪ acc) ∅

/-- All clusters (every subtree's vertex set, including all singletons) of a `ClusterTree`. -/
def ClusterTree.clusters {V : Type*} [DecidableEq V] : ClusterTree V → Finset (Finset V)
  | .leaf v => {{v}}
  | .node cs => insert (ClusterTree.node cs).verts (cs.foldr (fun t acc => t.clusters ∪ acc) ∅)

/-- Structural validity of a `ClusterTree`: at every internal node, children have pairwise
disjoint vertex sets and are recursively valid. -/
def ClusterTree.Valid {V : Type*} [DecidableEq V] : ClusterTree V → Prop
  | .leaf _ => True
  | .node cs =>
      (∀ t ∈ cs, t.Valid) ∧ cs.Pairwise (fun t₁ t₂ => Disjoint t₁.verts t₂.verts)

/-- A valid partition hierarchy of the entire finite vertex type `V`. -/
def ClusterTree.IsPartition {V : Type*} [Fintype V] [DecidableEq V] (T : ClusterTree V) : Prop :=
  T.Valid ∧ T.verts = Finset.univ

private lemma disjoint_node_verts {V : Type*} [DecidableEq V] (s : Finset V) :
    ∀ {ts : List (ClusterTree V)},
      (∀ t ∈ ts, Disjoint s t.verts) → Disjoint s (ClusterTree.node ts).verts
  | [], _ => by simp [ClusterTree.verts]
  | a :: as, h => by
    have h1 : Disjoint s a.verts := h a (List.mem_cons_self ..)
    have h2 : Disjoint s (ClusterTree.node as).verts :=
      disjoint_node_verts s fun b hb => h b (List.mem_cons_of_mem _ hb)
    simpa [ClusterTree.verts] using Finset.disjoint_union_right.mpr ⟨h1, h2⟩

lemma ClusterTree.sum_verts_node {V : Type*} [DecidableEq V] (f : V → ℕ) :
    ∀ {cs : List (ClusterTree V)},
      cs.Pairwise (fun t₁ t₂ => Disjoint t₁.verts t₂.verts) →
      ∑ x ∈ (ClusterTree.node cs).verts, f x =
        (cs.map fun t => ∑ x ∈ t.verts, f x).sum
  | [], _ => by simp [ClusterTree.verts]
  | t :: ts, hpw => by
    rcases List.pairwise_cons.mp hpw with ⟨hdisj, hpw'⟩
    have hdisj_fold : Disjoint t.verts (ClusterTree.node ts).verts :=
      disjoint_node_verts t.verts hdisj
    have hverts : (ClusterTree.node (t :: ts)).verts = t.verts ∪ (ClusterTree.node ts).verts := by
      simp [ClusterTree.verts]
    rw [hverts, Finset.sum_union hdisj_fold, List.map_cons, List.sum_cons,
      ClusterTree.sum_verts_node f hpw']

lemma ClusterTree.mem_clusters_self {V : Type*} [DecidableEq V] (t : ClusterTree V) :
    t.verts ∈ t.clusters := by
  cases t with
  | leaf v => simp only [ClusterTree.verts, ClusterTree.clusters, Finset.mem_singleton]
  | node cs => rw [ClusterTree.clusters]; exact Finset.mem_insert_self _ _

private lemma ClusterTree.ind {V : Type*} {P : ClusterTree V → Prop}
    (hleaf : ∀ v, P (.leaf v))
    (hnode : ∀ cs, (∀ t ∈ cs, P t) → P (.node cs)) :
    ∀ t, P t
  | .leaf v => hleaf v
  | .node cs => hnode cs (fun t ht =>
      have : sizeOf t < sizeOf (ClusterTree.node cs) := by
        have h := List.sizeOf_lt_of_mem ht; simp; omega
      ClusterTree.ind hleaf hnode t)
termination_by t => sizeOf t

private lemma mem_foldr_union_clusters {V : Type*} [DecidableEq V] {X : Finset V} :
    ∀ {cs : List (ClusterTree V)},
      X ∈ cs.foldr (fun t acc => t.clusters ∪ acc) ∅ ↔ ∃ t ∈ cs, X ∈ t.clusters
  | [] => by simp
  | c :: cs => by
    simp only [List.foldr_cons, Finset.mem_union, mem_foldr_union_clusters, List.mem_cons]
    constructor
    · rintro (h | ⟨t, ht, hx⟩)
      · exact ⟨c, Or.inl rfl, h⟩
      · exact ⟨t, Or.inr ht, hx⟩
    · rintro ⟨t, rfl | ht, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨t, ht, hx⟩

lemma ClusterTree.mem_clusters_node_iff {V : Type*} [DecidableEq V] {cs : List (ClusterTree V)}
    {X : Finset V} :
    X ∈ (ClusterTree.node cs).clusters ↔ X = (ClusterTree.node cs).verts ∨ ∃ t ∈ cs, X ∈ t.clusters := by
  simp only [ClusterTree.clusters, Finset.mem_insert, mem_foldr_union_clusters]

/-! ### Leaf-to-Root Bundle Bipartite Multigraph Builder -/

/-- State of the bottom-up `j`-regular bipartite multigraph builder:
- `nextE, nextL, nextR`: next fresh edge ID, left-node ID, right-node ID,
- `edges`: closed bipartite edges `(edgeId, leftNodeId, rightNodeId)`. -/
private structure BipState where
  nextE : ℕ
  nextL : ℕ
  nextR : ℕ
  edges : List (ℕ × ℕ × ℕ)

/-- Partition a list of open slots `(edgeId, leftNodeId)` into full bundles of size `j` (each
assigned a fresh right node), plus at most one partial bundle of size `0 < r < j` linked by
`j - r` parallel filler edges to a fresh left node exposing `r` new open slots. -/
private def bundleFullChunks (j : ℕ) :
    List (ℕ × ℕ) → ℕ → (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) × ℕ)
  | slots, r =>
    if _ : j ≤ slots.length ∧ 0 < j then
      let chunk := slots.take j
      let rest := slots.drop j
      let res := bundleFullChunks j rest (r + 1)
      (chunk.map (fun s => (s.1, s.2, r)) ++ res.1, res.2.1, res.2.2)
    else
      ([], slots, r)
termination_by slots => slots.length
decreasing_by
  simp only [List.length_drop]
  omega

private def bundleSlots (j : ℕ) (slots : List (ℕ × ℕ)) (st : BipState) :
    BipState × List (ℕ × ℕ) :=
  let (chunkEdges, rem, rNext) := bundleFullChunks j slots st.nextR
  if rem.length = 0 then
    ({ nextE := st.nextE, nextL := st.nextL, nextR := rNext, edges := st.edges ++ chunkEdges }, [])
  else
    let rExtra := rNext
    let lExtra := st.nextL
    let remEdges := rem.map fun s => (s.1, s.2, rExtra)
    let parEdges := (List.range (j - rem.length)).map fun k => (st.nextE + k, lExtra, rExtra)
    let outSlots := (List.range rem.length).map fun k => (st.nextE + (j - rem.length) + k, lExtra)
    ({ nextE := st.nextE + j
       nextL := st.nextL + 1
       nextR := rNext + 1
       edges := st.edges ++ chunkEdges ++ remEdges ++ parEdges }, outSlots)

/-- Build the leaf-to-root bundle bipartite graph over a `ClusterTree V`. -/
private def buildTreeBip {V : Type*} [DecidableEq V] (j : ℕ)
    (leafSlots : V → List (ℕ × ℕ)) :
    ClusterTree V → BipState → BipState × List (ℕ × ℕ)
  | .leaf v, st => bundleSlots j (leafSlots v) st
  | .node cs, st =>
    let rec go : List (ClusterTree V) → BipState → BipState × List (ℕ × ℕ)
      | [], s => (s, [])
      | t :: ts, s =>
        let (s₁, out₁) := buildTreeBip j leafSlots t s
        let (s₂, out₂) := go ts s₁
        (s₂, out₁ ++ out₂)
    let (stChildren, inSlots) := go cs st
    bundleSlots j inSlots stChildren

/-- Core invariant of `bundleFullChunks`: exact chunking properties, freshness, and color count. -/
private lemma bundleFullChunks_spec {j : ℕ} (hj : 0 < j) :
    ∀ (slots : List (ℕ × ℕ)) (r : ℕ),
      let res := bundleFullChunks j slots r
      let chunkEdges := res.1
      let rem := res.2.1
      let r' := res.2.2
      r ≤ r' ∧
      rem.length = slots.length % j ∧
      rem.length < j ∧
      (∀ e ∈ chunkEdges, r ≤ e.2.2 ∧ e.2.2 < r') ∧
      (chunkEdges.map (fun e => (e.1, e.2.1)) ++ rem).Perm slots ∧
      (∀ r0 : ℕ, r ≤ r0 → r0 < r' →
        (chunkEdges.filter fun e => decide (e.2.2 = r0)).length = j) ∧
      (∀ (col : ℕ → Fin j),
        (∀ r0 : ℕ, r ≤ r0 → r0 < r' →
          ((chunkEdges.filter fun e => decide (e.2.2 = r0)).map (fun e => col e.1)).Nodup) →
        ∀ c : Fin j,
          (slots.filter fun s => decide (col s.1 = c)).length =
            slots.length / j + (rem.filter fun s => decide (col s.1 = c)).length) := by
  intro slots
  induction hn : slots.length using Nat.strong_induction_on generalizing slots with
  | h n ih =>
    intro r
    subst hn
    unfold bundleFullChunks
    dsimp only
    split_ifs with hcond
    · have hlen : j ≤ slots.length := hcond.1
      have hdrop_lt : (slots.drop j).length < slots.length := by rw [List.length_drop]; omega
      have hsub := ih (slots.drop j).length hdrop_lt (slots.drop j) rfl (r + 1)
      dsimp only at hsub ⊢
      set res := bundleFullChunks j (slots.drop j) (r + 1)
      rcases hsub with ⟨hr_le, hrem_mod, hrem_lt, hrange, hperm, hdeg, hcol⟩
      have htake_len : (slots.take j).length = j := List.length_take_of_le hlen
      have hsplit : slots.take j ++ slots.drop j = slots := List.take_append_drop j slots
      refine ⟨by omega, ?_, hrem_lt, ?_, ?_, ?_, ?_⟩
      · rw [hrem_mod, List.length_drop]
        have h1 : slots.length = (slots.length - j) + j := (Nat.sub_add_cancel hlen).symm
        conv_rhs => rw [h1, Nat.add_mod_right]
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h1
          exact ⟨le_rfl, by dsimp only; omega⟩
        · obtain ⟨hlo, hhi⟩ := hrange e h2
          exact ⟨by omega, hhi⟩
      · have hmap_take : (List.map (fun s => (s.1, s.2, r)) (slots.take j)).map
            (fun e => (e.1, e.2.1)) = slots.take j := by
          simp [Function.comp_def]
        rw [List.map_append, hmap_take, List.append_assoc]
        exact (List.Perm.append_left _ hperm).trans (by rw [hsplit])
      · intro r0 hr0_lo hr0_hi
        rw [List.filter_append, List.length_append]
        by_cases heq : r0 = r
        · subst heq
          have h1 : ((List.map (fun s => (s.1, s.2, r0)) (slots.take j)).filter
              fun e => decide (e.2.2 = r0)).length = j := by
            rw [List.filter_eq_self.mpr (fun e he => by
              obtain ⟨s, _, rfl⟩ := List.mem_map.mp he; simp), List.length_map, htake_len]
          have h2 : (res.1.filter fun e => decide (e.2.2 = r0)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e he; have := (hrange e he).1; simp; omega
          omega
        · have h1 : ((List.map (fun s => (s.1, s.2, r)) (slots.take j)).filter
              fun e => decide (e.2.2 = r0)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e he; obtain ⟨s, _, rfl⟩ := List.mem_map.mp he; simp [Ne.symm heq]
          rw [h1, zero_add]
          exact hdeg r0 (by omega) hr0_hi
      · intro col hnd c
        have hnd_r : ((List.map (fun s => (s.1, s.2, r)) (slots.take j)).map
            (fun e => col e.1)).Nodup := by
          have h := hnd r le_rfl (by omega)
          have hfilt : ((List.map (fun s => (s.1, s.2, r)) (slots.take j) ++ res.1).filter
              fun e => decide (e.2.2 = r)) = List.map (fun s => (s.1, s.2, r)) (slots.take j) := by
            rw [List.filter_append]
            have h1 : (List.map (fun s => (s.1, s.2, r)) (slots.take j)).filter
                (fun e => decide (e.2.2 = r)) =
                List.map (fun s => (s.1, s.2, r)) (slots.take j) :=
              List.filter_eq_self.mpr fun e he => by
                obtain ⟨s, _, rfl⟩ := List.mem_map.mp he; simp
            have h2 : res.1.filter (fun e => decide (e.2.2 = r)) = [] :=
              List.filter_eq_nil_iff.mpr fun e he => by have := (hrange e he).1; simp; omega
            rw [h1, h2, List.append_nil]
          rwa [hfilt] at h
        have hnd_take : ((slots.take j).map fun s => col s.1).Nodup := by
          simpa [Function.comp_def] using hnd_r
        have htake_c : ((slots.take j).filter fun s => decide (col s.1 = c)).length = 1 := by
          have hfin_card : ((slots.take j).map fun s => col s.1).toFinset.card = j := by
            rw [List.toFinset_card_of_nodup hnd_take, List.length_map, htake_len]
          have huniv : ((slots.take j).map fun s => col s.1).toFinset = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa using hfin_card)
          have hc_mem : c ∈ (slots.take j).map fun s => col s.1 :=
            List.mem_toFinset.mp (huniv ▸ Finset.mem_univ c)
          have hcnt : ((slots.take j).map fun s => col s.1).count c = 1 :=
            List.count_eq_one_of_mem hnd_take hc_mem
          rw [← List.countP_eq_length_filter]
          have hcnt' : (List.map (fun s => col s.1) (slots.take j)).count c =
              (slots.take j).countP (fun s => decide (col s.1 = c)) := by
            rw [List.count_eq_countP, List.countP_map]; rfl
          omega
        have hnd_rest : ∀ r0 : ℕ, r + 1 ≤ r0 → r0 < res.2.2 →
            ((res.1.filter fun e => decide (e.2.2 = r0)).map fun e => col e.1).Nodup := by
          intro r0 hr0_lo hr0_hi
          have h := hnd r0 (by omega) hr0_hi
          have hfilt : ((List.map (fun s => (s.1, s.2, r)) (slots.take j) ++ res.1).filter
              fun e => decide (e.2.2 = r0)) = res.1.filter fun e => decide (e.2.2 = r0) := by
            rw [List.filter_append]
            have h1 : (List.map (fun s => (s.1, s.2, r)) (slots.take j)).filter
                (fun e => decide (e.2.2 = r0)) = [] :=
              List.filter_eq_nil_iff.mpr fun e he => by
                obtain ⟨s, _, rfl⟩ := List.mem_map.mp he; simp; omega
            rw [h1, List.nil_append]
          rwa [hfilt] at h
        have hrest_c := hcol col hnd_rest c
        have hdiv_step : slots.length / j = 1 + (slots.drop j).length / j := by
          rw [List.length_drop]
          have h1 : slots.length = (slots.length - j) + j := (Nat.sub_add_cancel hlen).symm
          conv_lhs => rw [h1, Nat.add_div_right _ hj]
          omega
        conv_lhs => rw [← hsplit, List.filter_append, List.length_append]
        rw [htake_c, hrest_c, hdiv_step]; omega
    · dsimp only
      have hlt : slots.length < j := by omega
      refine ⟨le_rfl, (Nat.mod_eq_of_lt hlt).symm, hlt, fun _ h => (List.not_mem_nil h).elim,
        by simp, fun r0 h1 h2 => by omega, fun col _ c => by simp [Nat.div_eq_of_lt hlt]⟩

/-- Helper: given a list of `j` pairwise distinct `Fin j` values and a split `A ++ B` with `A` and
`B` having the exact same size as `A' ++ B`, `A'` and `A` contain the exact same colors. -/
private lemma nodup_compl_color_iff {j : ℕ} {A A' B : List (Fin j)}
    (h1 : (A ++ B).Nodup) (h1len : (A ++ B).length = j)
    (h2 : (A' ++ B).Nodup) (h2len : (A' ++ B).length = j) (c : Fin j) :
    c ∈ A ↔ c ∈ A' := by
  have hU1 : (A ++ B).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup h1, h1len]; simp)
  have hU2 : (A' ++ B).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup h2, h2len]; simp)
  have hc1 : c ∈ A ∨ c ∈ B := by
    have := List.mem_toFinset.mp (hU1 ▸ Finset.mem_univ c)
    exact List.mem_append.mp this
  have hc2 : c ∈ A' ∨ c ∈ B := by
    have := List.mem_toFinset.mp (hU2 ▸ Finset.mem_univ c)
    exact List.mem_append.mp this
  have hd1 := (List.nodup_append.mp h1).2.2
  have hd2 := (List.nodup_append.mp h2).2.2
  constructor
  · intro hcA
    have hcnotB : c ∉ B := fun hcB => hd1 c hcA c hcB rfl
    exact hc2.resolve_right hcnotB
  · intro hcA'
    have hcnotB : c ∉ B := fun hcB => hd2 c hcA' c hcB rfl
    exact hc1.resolve_right hcnotB

/-- State invariant carried through `buildTreeBip`:
every edge ID `< st.nextE` appears either in `st.edges` (closed) or in `unclosed`, pairwise
disjointly; every `r < st.nextR` has exact degree `j` in `st.edges`; every `l < st.nextL` has
exact degree `j` in `st.edges ++ unclosed`. -/
private structure BipInv (j : ℕ) (st : BipState) (unclosed : List (ℕ × ℕ)) : Prop where
  edges_bound : ∀ e ∈ st.edges, e.1 < st.nextE ∧ e.2.1 < st.nextL ∧ e.2.2 < st.nextR
  unclosed_bound : ∀ s ∈ unclosed, s.1 < st.nextE ∧ s.2 < st.nextL
  eids_perm : (st.edges.map Prod.fst ++ unclosed.map Prod.fst).Perm (List.range st.nextE)
  right_reg : ∀ r : ℕ, r < st.nextR →
    (st.edges.filter fun e => decide (e.2.2 = r)).length = j
  left_reg : ∀ l : ℕ, l < st.nextL →
    (st.edges.filter fun e => decide (e.2.1 = l)).length +
    (unclosed.filter fun s => decide (s.2 = l)).length = j

/-- Specification of one `bundleSlots` step: preserves `BipInv`, extends `st.edges` monotonically,
and guarantees exact per-color balance under any globally proper `j`-edge-coloring! -/
private lemma bundleSlots_spec {j : ℕ} (hj : 0 < j)
    {st : BipState} {slots rest : List (ℕ × ℕ)}
    (hinv : BipInv j st (slots ++ rest)) :
    let res := bundleSlots j slots st
    let st' := res.1
    let out := res.2
    BipInv j st' (out ++ rest) ∧
    (∃ added : List (ℕ × ℕ × ℕ), st'.edges = st.edges ++ added) ∧
    out.length = slots.length % j ∧
    (∀ s ∈ out, st.nextE ≤ s.1 ∧ s.1 < st'.nextE ∧ s.2 = st.nextL) ∧
    (∀ (finalEdges : List (ℕ × ℕ × ℕ)) (col : ℕ → Fin j),
      (∃ tail, finalEdges = st'.edges ++ tail) →
      (∀ s ∈ out, ∃ r : ℕ, (s.1, s.2, r) ∈ finalEdges) →
      (∀ e₁ ∈ finalEdges, ∀ e₂ ∈ finalEdges, e₁.1 ≠ e₂.1 → e₁.2.1 = e₂.2.1 → col e₁.1 ≠ col e₂.1) →
      (∀ e₁ ∈ finalEdges, ∀ e₂ ∈ finalEdges, e₁.1 ≠ e₂.1 → e₁.2.2 = e₂.2.2 → col e₁.1 ≠ col e₂.1) →
      (out.map fun s => col s.1).Nodup ∧
      ∀ c : Fin j,
        (slots.filter fun s => decide (col s.1 = c)).length =
          slots.length / j + (if c ∈ out.map (fun s => col s.1) then 1 else 0)) := by
  have hfc := bundleFullChunks_spec hj slots st.nextR
  dsimp only at hfc
  set fc := bundleFullChunks j slots st.nextR
  set chunkEdges := fc.1
  set rem := fc.2.1
  set rNext := fc.2.2
  rcases hfc with ⟨hr_le, hrem_mod, hrem_lt, hrange, hperm, hdeg, hcol_fc⟩
  have heids_nd : (st.edges.map Prod.fst ++ (slots ++ rest).map Prod.fst).Nodup :=
    hinv.eids_perm.nodup_iff.mpr List.nodup_range
  have hslots_bound : ∀ s ∈ slots, s.1 < st.nextE ∧ s.2 < st.nextL := fun s hs =>
    hinv.unclosed_bound s (List.mem_append_left _ hs)
  have hchunk_sub : ∀ e ∈ chunkEdges, (e.1, e.2.1) ∈ slots := fun e he =>
    hperm.subset (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hrem_sub : ∀ s ∈ rem, s ∈ slots := fun s hs =>
    hperm.subset (List.mem_append_right _ hs)
  have hperm_eids : (chunkEdges.map Prod.fst ++ rem.map Prod.fst).Perm (slots.map Prod.fst) := by
    have := hperm.map Prod.fst
    simpa [List.map_append, Function.comp_def] using this
  have hperm_l : ∀ l : ℕ,
      (chunkEdges.filter fun e => decide (e.2.1 = l)).length +
      (rem.filter fun s => decide (s.2 = l)).length =
      (slots.filter fun s => decide (s.2 = l)).length := by
    intro l
    have hp := (hperm.filter (fun s : ℕ × ℕ => decide (s.2 = l))).length_eq
    rw [List.filter_append, List.length_append, List.filter_map, List.length_map] at hp
    simpa [Function.comp_def] using hp
  have hnd_col_of_eids : ∀ (col : ℕ → Fin j) (sub : List (ℕ × ℕ × ℕ)),
      (sub.map Prod.fst).Nodup →
      (∀ e₁ ∈ sub, ∀ e₂ ∈ sub, e₁.1 ≠ e₂.1 → col e₁.1 ≠ col e₂.1) →
      (sub.map fun e => col e.1).Nodup := by
    intro col sub hnd hdiff
    clear hinv hr_le hrem_mod hrem_lt hrange hperm hdeg hcol_fc heids_nd hslots_bound
      hchunk_sub hrem_sub hperm_eids hperm_l
    induction sub with
    | nil => exact List.nodup_nil
    | cons a as iha =>
      rw [List.map_cons, List.nodup_cons] at hnd ⊢
      refine ⟨?_, iha hnd.2 (fun e₁ h1 e₂ h2 => hdiff e₁ (List.mem_cons_of_mem _ h1) e₂
        (List.mem_cons_of_mem _ h2))⟩
      intro hmem
      obtain ⟨b, hb, hcol_eq⟩ := List.mem_map.mp hmem
      have hne : a.1 ≠ b.1 := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
      exact hdiff a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) hne hcol_eq.symm
  have hfc1 : (bundleFullChunks j slots st.nextR).1 = chunkEdges := rfl
  have hfc21 : (bundleFullChunks j slots st.nextR).2.1 = rem := rfl
  have hfc22 : (bundleFullChunks j slots st.nextR).2.2 = rNext := rfl
  unfold bundleSlots
  dsimp only
  by_cases hrem0 : rem.length = 0
  · simp only [hfc1, hfc21, hfc22, hrem0, ↓reduceIte]
    have hrem_nil : rem = [] := List.eq_nil_of_length_eq_zero hrem0
    refine ⟨?_, ⟨chunkEdges, rfl⟩, by simp [← hrem_mod, hrem0], fun _ h => (List.not_mem_nil h).elim, ?_⟩
    · refine ⟨?_, fun s hs => hinv.unclosed_bound s (List.mem_append_right _ hs), ?_, ?_, ?_⟩
      · intro e he
        dsimp only
        rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨ha, hb, hc⟩ := hinv.edges_bound e h1
          exact ⟨ha, hb, by omega⟩
        · obtain ⟨ha, hb⟩ := hslots_bound _ (hchunk_sub e h2)
          exact ⟨ha, hb, (hrange e h2).2⟩
      · rw [List.map_append, List.nil_append, List.append_assoc]
        have h1 : (chunkEdges.map Prod.fst).Perm (slots.map Prod.fst) := by
          simpa [hrem_nil] using hperm_eids
        exact (List.Perm.append_left _ (List.Perm.append_right _ h1)).trans
          (by simpa [List.map_append] using hinv.eids_perm)
      · intro r0 hr0
        rw [List.filter_append, List.length_append]
        by_cases hlt : r0 < st.nextR
        · have h2 : (chunkEdges.filter fun e => decide (e.2.2 = r0)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e he; have := (hrange e he).1; simp; omega
          rw [hinv.right_reg r0 hlt, h2, add_zero]
        · have h1 : (st.edges.filter fun e => decide (e.2.2 = r0)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e he; have := (hinv.edges_bound e he).2.2; simp; omega
          rw [h1, zero_add, hdeg r0 (by omega) hr0]
      · intro l hl
        rw [List.filter_append, List.length_append, List.nil_append]
        have hlr := hinv.left_reg l hl
        rw [List.filter_append, List.length_append] at hlr
        have hpl := hperm_l l
        simp only [hrem_nil, List.filter_nil, List.length_nil, add_zero] at hpl
        omega
    · intro finalEdges col ⟨tail, hfe⟩ _ _ hRcol
      refine ⟨List.nodup_nil, fun c => ?_⟩
      have hnd_chunk : ∀ r0 : ℕ, st.nextR ≤ r0 → r0 < rNext →
          ((chunkEdges.filter fun e => decide (e.2.2 = r0)).map fun e => col e.1).Nodup := by
        intro r0 _ _
        refine hnd_col_of_eids col _ ?_ (fun e₁ h1 e₂ h2 hne => ?_)
        · have hnd_ch : (chunkEdges.map Prod.fst).Nodup := by
            have h1 : (chunkEdges.map Prod.fst).Perm (slots.map Prod.fst) := by
              simpa [hrem_nil] using hperm_eids
            have h2 := (List.nodup_append.mp heids_nd).2.1
            rw [List.map_append] at h2
            exact h1.nodup_iff.mpr (List.nodup_append.mp h2).1
          exact List.Nodup.sublist ((List.filter_sublist).map Prod.fst) hnd_ch
        · exact hRcol e₁ (by rw [hfe]; exact List.mem_append_left _ (List.mem_append_right _
              (List.mem_filter.mp h1).1))
            e₂ (by rw [hfe]; exact List.mem_append_left _ (List.mem_append_right _
              (List.mem_filter.mp h2).1))
            hne ((of_decide_eq_true (List.mem_filter.mp h1).2).trans
              (of_decide_eq_true (List.mem_filter.mp h2).2).symm)
      have hc := hcol_fc col hnd_chunk c
      simpa [hrem_nil] using hc
  · simp only [hfc1, hfc21, hfc22, hrem0, ↓reduceIte]
    set rExtra := rNext
    set lExtra := st.nextL
    set remEdges := rem.map fun s => (s.1, s.2, rExtra)
    set parEdges := (List.range (j - rem.length)).map fun k => (st.nextE + k, lExtra, rExtra)
    set outSlots := (List.range rem.length).map fun k => (st.nextE + (j - rem.length) + k, lExtra)
    have hrem_pos : 0 < rem.length := Nat.pos_of_ne_zero hrem0
    have hpar_eids : parEdges.map Prod.fst = (List.range (j - rem.length)).map (fun k => st.nextE + k) := by
      simp [parEdges, Function.comp_def]
    have hout_eids : outSlots.map Prod.fst =
        (List.range rem.length).map (fun k => st.nextE + (j - rem.length) + k) := by
      simp [outSlots, Function.comp_def]
    have hrange_split :
        List.range (st.nextE + j) =
        List.range st.nextE ++
        (List.range (j - rem.length)).map (fun k => st.nextE + k) ++
        (List.range rem.length).map (fun k => st.nextE + (j - rem.length) + k) := by
      have h1 : st.nextE + j = (st.nextE + (j - rem.length)) + rem.length := by omega
      rw [h1, List.range_add, List.range_add]
    have hout_len : outSlots.length = rem.length := by simp [outSlots]
    refine ⟨?_, ⟨chunkEdges ++ remEdges ++ parEdges, by simp [List.append_assoc]⟩,
      hout_len.trans hrem_mod, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        dsimp only
        rcases List.mem_append.mp he with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨ha, hb, hc⟩ := hinv.edges_bound e h1
              exact ⟨by omega, by omega, by omega⟩
            · obtain ⟨ha, hb⟩ := hslots_bound _ (hchunk_sub e h2)
              exact ⟨by omega, by omega, by have := (hrange e h2).2; omega⟩
          · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h3
            obtain ⟨ha, hb⟩ := hslots_bound s (hrem_sub s hs)
            exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h4
          have hklt := List.mem_range.mp hk
          exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
      · intro s hs
        dsimp only
        rcases List.mem_append.mp hs with h1 | h2
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h1
          have hklt := List.mem_range.mp hk
          exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        · obtain ⟨ha, hb⟩ := hinv.unclosed_bound s (List.mem_append_right _ h2)
          exact ⟨by omega, by omega⟩
      · rw [hrange_split]
        simp only [List.map_append, hpar_eids, hout_eids]
        have hrem_map : remEdges.map Prod.fst = rem.map Prod.fst := by
          simp [remEdges, Function.comp_def]
        rw [hrem_map]
        have hcore : (st.edges.map Prod.fst ++ chunkEdges.map Prod.fst ++ rem.map Prod.fst ++ rest.map Prod.fst).Perm
            (List.range st.nextE) := by
          have h1 : st.edges.map Prod.fst ++ chunkEdges.map Prod.fst ++ rem.map Prod.fst ++ rest.map Prod.fst =
              st.edges.map Prod.fst ++ ((chunkEdges.map Prod.fst ++ rem.map Prod.fst) ++ rest.map Prod.fst) := by
            simp [List.append_assoc]
          rw [h1]
          exact (List.Perm.append_left _ (List.Perm.append_right _ hperm_eids)).trans
            (by simpa [List.map_append] using hinv.eids_perm)
        have hswap : ((st.edges.map Prod.fst ++ chunkEdges.map Prod.fst ++ rem.map Prod.fst) ++
              ((List.range (j - rem.length)).map (fun k => st.nextE + k)) ++
              (((List.range rem.length).map (fun k => st.nextE + (j - rem.length) + k)) ++ rest.map Prod.fst)).Perm
            ((st.edges.map Prod.fst ++ chunkEdges.map Prod.fst ++ rem.map Prod.fst ++ rest.map Prod.fst) ++
              ((List.range (j - rem.length)).map (fun k => st.nextE + k)) ++
              ((List.range rem.length).map (fun k => st.nextE + (j - rem.length) + k))) := by
          simp only [List.append_assoc]
          refine List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _ ?_))
          have p1 : ((List.range (j - rem.length)).map (fun k => st.nextE + k) ++
              ((List.range rem.length).map (fun k => st.nextE + (j - rem.length) + k) ++ rest.map Prod.fst)).Perm
              ((List.range (j - rem.length)).map (fun k => st.nextE + k) ++
              (rest.map Prod.fst ++ (List.range rem.length).map (fun k => st.nextE + (j - rem.length) + k))) :=
            List.Perm.append_left _ List.perm_append_comm
          have p2 : (((List.range (j - rem.length)).map (fun k => st.nextE + k) ++ rest.map Prod.fst) ++
              (List.range rem.length).map (fun k => st.nextE + (j - rem.length) + k)).Perm
              ((rest.map Prod.fst ++ (List.range (j - rem.length)).map (fun k => st.nextE + k)) ++
              (List.range rem.length).map (fun k => st.nextE + (j - rem.length) + k)) :=
            List.Perm.append_right _ List.perm_append_comm
          simpa only [List.append_assoc] using p1.trans (by simpa only [List.append_assoc] using p2)
        exact hswap.trans (List.Perm.append_right _ (List.Perm.append_right _ hcore))
      · intro r0 hr0
        dsimp only at hr0 ⊢
        simp only [List.filter_append, List.length_append]
        by_cases hlt1 : r0 < st.nextR
        · have h2 : (chunkEdges.filter fun e => decide (e.2.2 = r0)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e he; have := (hrange e he).1; simp; omega
          have h3 : (remEdges.filter fun e => decide (e.2.2 = r0)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e he; obtain ⟨s, _, rfl⟩ := List.mem_map.mp he; simp [rExtra]; omega
          have h4 : (parEdges.filter fun e => decide (e.2.2 = r0)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e he; obtain ⟨k, _, rfl⟩ := List.mem_map.mp he; simp [rExtra]; omega
          rw [hinv.right_reg r0 hlt1, h2, h3, h4]; omega
        · by_cases hlt2 : r0 < rNext
          · have h1 : (st.edges.filter fun e => decide (e.2.2 = r0)).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro e he; have := (hinv.edges_bound e he).2.2; simp; omega
            have h3 : (remEdges.filter fun e => decide (e.2.2 = r0)).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro e he; obtain ⟨s, _, rfl⟩ := List.mem_map.mp he; simp [rExtra]; omega
            have h4 : (parEdges.filter fun e => decide (e.2.2 = r0)).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro e he; obtain ⟨k, _, rfl⟩ := List.mem_map.mp he; simp [rExtra]; omega
            rw [h1, hdeg r0 (by omega) hlt2, h3, h4]; omega
          · have hr0_eq : r0 = rNext := by omega
            subst hr0_eq
            have h1 : (st.edges.filter fun e => decide (e.2.2 = rNext)).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro e he; have := (hinv.edges_bound e he).2.2; simp; omega
            have h2 : (chunkEdges.filter fun e => decide (e.2.2 = rNext)).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro e he; have := (hrange e he).2; simp; omega
            have h3 : (remEdges.filter fun e => decide (e.2.2 = rNext)).length = rem.length := by
              rw [List.filter_map]; simp [rExtra]
            have h4 : (parEdges.filter fun e => decide (e.2.2 = rNext)).length = j - rem.length := by
              rw [List.filter_map]; simp [rExtra, Function.comp_def]
            rw [h1, h2, h3, h4]; omega
      · intro l hl
        dsimp only at hl ⊢
        simp only [List.filter_append, List.length_append]
        by_cases hlt : l < st.nextL
        · have h4 : (parEdges.filter fun e => decide (e.2.1 = l)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e he; obtain ⟨k, _, rfl⟩ := List.mem_map.mp he; simp [lExtra]; omega
          have h5 : (outSlots.filter fun s => decide (s.2 = l)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro s hs; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs; simp [lExtra]; omega
          have h3 : (remEdges.filter fun e => decide (e.2.1 = l)).length =
              (rem.filter fun s => decide (s.2 = l)).length := by
            rw [List.filter_map, List.length_map]; rfl
          have hlr := hinv.left_reg l hlt
          rw [List.filter_append, List.length_append] at hlr
          have hpl := hperm_l l
          rw [h3, h4, h5]; omega
        · have hl_eq : l = st.nextL := by omega
          subst hl_eq
          have h1 : (st.edges.filter fun e => decide (e.2.1 = st.nextL)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e he; have := (hinv.edges_bound e he).2.1; simp; omega
          have h2 : (chunkEdges.filter fun e => decide (e.2.1 = st.nextL)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e he; have := (hslots_bound _ (hchunk_sub e he)).2; simp; omega
          have h3 : (remEdges.filter fun e => decide (e.2.1 = st.nextL)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e he; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
            have := (hslots_bound s (hrem_sub s hs)).2; simp; omega
          have h4 : (parEdges.filter fun e => decide (e.2.1 = st.nextL)).length = j - rem.length := by
            rw [List.filter_map]; simp [lExtra, Function.comp_def]
          have h5 : (outSlots.filter fun s => decide (s.2 = st.nextL)).length = rem.length := by
            rw [List.filter_map]; simp [lExtra, Function.comp_def]
          have h6 : (rest.filter fun s => decide (s.2 = st.nextL)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro s hs; have := (hinv.unclosed_bound s (List.mem_append_right _ hs)).2; simp; omega
          rw [h1, h2, h3, h4, h5, h6]; omega
    · intro s hs
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
      have hklt := List.mem_range.mp hk
      exact ⟨by omega, by omega, rfl⟩
    · intro finalEdges col ⟨tail, hfe⟩ hout_in hLcol hRcol
      have hch_in : ∀ e ∈ chunkEdges, e ∈ finalEdges := fun e he => by
        rw [hfe]; simp [he]
      have hrem_in : ∀ e ∈ remEdges, e ∈ finalEdges := fun e he => by
        rw [hfe]; simp [he]
      have hpar_in : ∀ e ∈ parEdges, e ∈ finalEdges := fun e he => by
        rw [hfe]; simp [he]
      have hnd_slots_eids : (slots.map Prod.fst).Nodup := by
        have h2 := (List.nodup_append.mp heids_nd).2.1
        rw [List.map_append] at h2
        exact (List.nodup_append.mp h2).1
      have hnd_ch_rem : (chunkEdges.map Prod.fst ++ rem.map Prod.fst).Nodup :=
        hperm_eids.nodup_iff.mpr hnd_slots_eids
      have hnd_ch_eids : (chunkEdges.map Prod.fst).Nodup := (List.nodup_append.mp hnd_ch_rem).1
      have hnd_rem_eids : (rem.map Prod.fst).Nodup := (List.nodup_append.mp hnd_ch_rem).2.1
      have hnd_chunk : ∀ r0 : ℕ, st.nextR ≤ r0 → r0 < rNext →
          ((chunkEdges.filter fun e => decide (e.2.2 = r0)).map fun e => col e.1).Nodup := by
        intro r0 _ _
        refine hnd_col_of_eids col _
          (List.Nodup.sublist (List.filter_sublist.map Prod.fst) hnd_ch_eids)
          (fun e₁ h1 e₂ h2 hne => hRcol e₁ (hch_in e₁ (List.mem_filter.mp h1).1)
            e₂ (hch_in e₂ (List.mem_filter.mp h2).1) hne
            ((of_decide_eq_true (List.mem_filter.mp h1).2).trans
              (of_decide_eq_true (List.mem_filter.mp h2).2).symm))
      have hnd_rem_par : ((remEdges ++ parEdges).map fun e => col e.1).Nodup := by
        refine hnd_col_of_eids col (remEdges ++ parEdges) ?_
          (fun e₁ h1 e₂ h2 hne => hRcol e₁ ((List.mem_append.mp h1).elim (hrem_in e₁) (hpar_in e₁))
            e₂ ((List.mem_append.mp h2).elim (hrem_in e₂) (hpar_in e₂)) hne ?_)
        · rw [List.map_append]
          have hrm : remEdges.map Prod.fst = rem.map Prod.fst := by simp [remEdges, Function.comp_def]
          rw [hrm, hpar_eids, List.nodup_append]
          refine ⟨hnd_rem_eids, List.nodup_range.map (fun _ _ h => by omega), fun a ha b hb => ?_⟩
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
          have := (hslots_bound s (hrem_sub s hs)).1; omega
        · have hr1 : e₁.2.2 = rExtra := by
            rcases List.mem_append.mp h1 with h | h
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
          have hr2 : e₂.2.2 = rExtra := by
            rcases List.mem_append.mp h2 with h | h
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
          exact hr1.trans hr2.symm
      let outEdges : List (ℕ × ℕ × ℕ) :=
        outSlots.attach.map fun s => (s.1.1, s.1.2, (hout_in s.1 s.2).choose)
      have houtEdges_in : ∀ e ∈ outEdges, e ∈ finalEdges := fun e he => by
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
        exact (hout_in s.1 s.2).choose_spec
      have houtEdges_l : ∀ e ∈ outEdges, e.2.1 = lExtra := fun e he => by
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
        obtain ⟨_, _, h2⟩ := List.mem_map.mp s.2
        exact congrArg Prod.snd h2.symm
      have houtEdges_eids : outEdges.map Prod.fst = outSlots.map Prod.fst := by
        simpa [outEdges, List.map_map, Function.comp_def] using
          (List.attach_map_val (l := outSlots) (f := Prod.fst))
      have houtEdges_col : (outEdges.map fun e => col e.1) = (outSlots.map fun s => col s.1) := by
        simpa [outEdges, List.map_map, Function.comp_def] using
          (List.attach_map_val (l := outSlots) (f := fun s => col s.1))
      have hnd_out_par : ((outEdges ++ parEdges).map fun e => col e.1).Nodup := by
        refine hnd_col_of_eids col (outEdges ++ parEdges) ?_
          (fun e₁ h1 e₂ h2 hne => hLcol e₁ ((List.mem_append.mp h1).elim (houtEdges_in e₁) (hpar_in e₁))
            e₂ ((List.mem_append.mp h2).elim (houtEdges_in e₂) (hpar_in e₂)) hne ?_)
        · rw [List.map_append, houtEdges_eids, hout_eids, hpar_eids, List.nodup_append]
          refine ⟨List.nodup_range.map (fun _ _ h => by omega),
            List.nodup_range.map (fun _ _ h => by omega), fun a ha b hb => ?_⟩
          obtain ⟨k₁, _, rfl⟩ := List.mem_map.mp ha
          obtain ⟨k₂, hk₂, rfl⟩ := List.mem_map.mp hb
          have := List.mem_range.mp hk₂; omega
        · have hl1 : e₁.2.1 = lExtra := by
            rcases List.mem_append.mp h1 with h | h
            · exact houtEdges_l e₁ h
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
          have hl2 : e₂.2.1 = lExtra := by
            rcases List.mem_append.mp h2 with h | h
            · exact houtEdges_l e₂ h
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
          exact hl1.trans hl2.symm
      rw [List.map_append] at hnd_rem_par hnd_out_par
      have hrem_col_eq : (remEdges.map fun e => col e.1) = (rem.map fun s => col s.1) := by
        simp [remEdges, Function.comp_def]
      rw [hrem_col_eq] at hnd_rem_par
      rw [houtEdges_col] at hnd_out_par
      have hlen1 : ((rem.map fun s => col s.1) ++ (parEdges.map fun e => col e.1)).length = j := by
        simp [parEdges]; omega
      have hlen2 : ((outSlots.map fun s => col s.1) ++ (parEdges.map fun e => col e.1)).length = j := by
        simp [outSlots, parEdges]; omega
      have hnd_rem_col : (rem.map fun s => col s.1).Nodup := (List.nodup_append.mp hnd_rem_par).1
      have hnd_out_col : (outSlots.map fun s => col s.1).Nodup := (List.nodup_append.mp hnd_out_par).1
      refine ⟨hnd_out_col, fun c => ?_⟩
      rw [hcol_fc col hnd_chunk c]
      congr 1
      have hiff := nodup_compl_color_iff hnd_rem_par hlen1 hnd_out_par hlen2 c
      by_cases hc : c ∈ outSlots.map fun s => col s.1
      · simp only [hc, ↓reduceIte]
        have hcr : c ∈ rem.map fun s => col s.1 := hiff.mpr hc
        have hcnt : (rem.map fun s => col s.1).count c = 1 :=
          List.count_eq_one_of_mem hnd_rem_col hcr
        rw [← List.countP_eq_length_filter]
        have hcnt' : (List.map (fun s => col s.1) rem).count c =
            rem.countP (fun s => decide (col s.1 = c)) := by
          rw [List.count_eq_countP, List.countP_map]; rfl
        omega
      · simp only [hc, ↓reduceIte]
        have hcr : c ∉ rem.map fun s => col s.1 := fun h => hc (hiff.mp h)
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro s hs hcs
        exact hcr (List.mem_map.mpr ⟨s, hs, of_decide_eq_true hcs⟩)

/-- Concatenated initial slots across all leaves of a `ClusterTree`. -/
private def treeLeafSlots {V : Type*} (leafSlots : V → List (ℕ × ℕ)) :
    ClusterTree V → List (ℕ × ℕ)
  | .leaf v => leafSlots v
  | .node cs => (cs.map (treeLeafSlots leafSlots)).foldr (· ++ ·) []

/-- Helper: inductive specification of `buildTreeBip` and its child fold `go` simultaneously! -/
private lemma buildTreeBip_spec {V : Type*} [DecidableEq V] {j : ℕ} (hj : 0 < j)
    (leafSlots : V → List (ℕ × ℕ)) :
    ∀ (t : ClusterTree V) (_ht : t.Valid) (st : BipState) (rest : List (ℕ × ℕ)),
      BipInv j st (treeLeafSlots leafSlots t ++ rest) →
      let res := buildTreeBip j leafSlots t st
      BipInv j res.1 (res.2 ++ rest) ∧
      (∃ added, res.1.edges = st.edges ++ added) ∧
      res.2.length = (treeLeafSlots leafSlots t).length % j ∧
      (∀ (finalEdges : List (ℕ × ℕ × ℕ)) (col : ℕ → Fin j),
        (∃ tail, finalEdges = res.1.edges ++ tail) →
        (∀ s ∈ res.2, ∃ r : ℕ, (s.1, s.2, r) ∈ finalEdges) →
        (∀ e₁ ∈ finalEdges, ∀ e₂ ∈ finalEdges, e₁.1 ≠ e₂.1 → e₁.2.1 = e₂.2.1 → col e₁.1 ≠ col e₂.1) →
        (∀ e₁ ∈ finalEdges, ∀ e₂ ∈ finalEdges, e₁.1 ≠ e₂.1 → e₁.2.2 = e₂.2.2 → col e₁.1 ≠ col e₂.1) →
        (res.2.map fun s => col s.1).Nodup ∧
        (∀ c : Fin j,
          ((treeLeafSlots leafSlots t).filter fun s => decide (col s.1 = c)).length =
            (treeLeafSlots leafSlots t).length / j + (if c ∈ res.2.map (fun s => col s.1) then 1 else 0)) ∧
        (∀ X ∈ t.clusters, ∀ c : Fin j,
          ∃ q : ℕ,
            (∑ v ∈ X, ((leafSlots v).filter fun s => decide (col s.1 = c)).length) = q ∧
            (∑ v ∈ X, (leafSlots v).length) / j ≤ q ∧
            q ≤ (∑ v ∈ X, (leafSlots v).length) / j +
              (if (∑ v ∈ X, (leafSlots v).length) % j = 0 then 0 else 1))) := by
  let tls := treeLeafSlots leafSlots
  have htls_sum_len : ∀ u : ClusterTree V, u.Valid →
      (tls u).length = ∑ v ∈ u.verts, (leafSlots v).length := by
    intro u
    induction u using ClusterTree.ind with
    | hleaf v => intro _; simp [tls, treeLeafSlots, ClusterTree.verts]
    | hnode cs ih =>
      intro hval
      rw [ClusterTree.Valid] at hval
      rw [show tls (.node cs) = (cs.map tls).foldr (· ++ ·) [] from by simp only [tls, treeLeafSlots],
        ClusterTree.sum_verts_node _ hval.2]
      have hih : ∀ a ∈ cs, (tls a).length = ∑ v ∈ a.verts, (leafSlots v).length :=
        fun a ha => ih a ha (hval.1 a ha)
      clear hval ih
      induction cs with
      | nil => simp
      | cons a as ihl =>
        simp only [List.map_cons, List.foldr_cons, List.length_append, List.sum_cons]
        rw [hih a (List.mem_cons_self ..), ihl (fun b hb => hih b (List.mem_cons_of_mem _ hb))]
  have htls_sum_col : ∀ (u : ClusterTree V), u.Valid → ∀ (col : ℕ → Fin j) (c : Fin j),
      ((tls u).filter fun s => decide (col s.1 = c)).length =
        ∑ v ∈ u.verts, ((leafSlots v).filter fun s => decide (col s.1 = c)).length := by
    intro u
    induction u using ClusterTree.ind with
    | hleaf v => intro _ _ _; simp [tls, treeLeafSlots, ClusterTree.verts]
    | hnode cs ih =>
      intro hval col c
      rw [ClusterTree.Valid] at hval
      rw [show tls (.node cs) = (cs.map tls).foldr (· ++ ·) [] from by simp only [tls, treeLeafSlots],
        ClusterTree.sum_verts_node _ hval.2]
      have hih : ∀ a ∈ cs, ((tls a).filter fun s => decide (col s.1 = c)).length =
          ∑ v ∈ a.verts, ((leafSlots v).filter fun s => decide (col s.1 = c)).length :=
        fun a ha => ih a ha (hval.1 a ha) col c
      clear hval ih
      induction cs with
      | nil => simp
      | cons a as ihl =>
        simp only [List.map_cons, List.foldr_cons, List.filter_append, List.length_append,
          List.sum_cons]
        rw [hih a (List.mem_cons_self ..), ihl (fun b hb => hih b (List.mem_cons_of_mem _ hb))]
  intro t
  induction t using ClusterTree.ind with
  | hleaf v =>
    intro _ st rest hinv
    simp only [treeLeafSlots, buildTreeBip] at hinv ⊢
    have hbs := bundleSlots_spec hj (st := st) (slots := leafSlots v) (rest := rest) hinv
    rcases hbs with ⟨hinv', hadd, hlen, _, hcol_spec⟩
    refine ⟨hinv', hadd, hlen, fun finalEdges col htail hout hL hR => ?_⟩
    obtain ⟨hnd, hcnt⟩ := hcol_spec finalEdges col htail hout hL hR
    refine ⟨hnd, hcnt, fun X hX c => ?_⟩
    have hXv : X = {v} := by simpa [ClusterTree.clusters] using hX
    subst hXv
    refine ⟨((leafSlots v).filter fun s => decide (col s.1 = c)).length, by simp, ?_, ?_⟩
    · simp only [Finset.sum_singleton, hcnt c]; omega
    · simp only [Finset.sum_singleton, hcnt c]
      by_cases hmod : (leafSlots v).length % j = 0
      · have hnil : (bundleSlots j (leafSlots v) st).2 = [] :=
          List.eq_nil_of_length_eq_zero (hlen.trans hmod)
        simp [hmod, hnil]
      · simp only [hmod, ↓reduceIte]
        split_ifs <;> omega
  | hnode cs ih =>
    intro hval st rest hinv
    have hgo : ∀ (ls : List (ClusterTree V)),
        (∀ a ∈ ls, a.Valid) →
        (∀ a ∈ ls, ∀ (st0 : BipState) (rest0 : List (ℕ × ℕ)),
          BipInv j st0 (tls a ++ rest0) →
          let res := buildTreeBip j leafSlots a st0
          BipInv j res.1 (res.2 ++ rest0) ∧
          (∃ added, res.1.edges = st0.edges ++ added) ∧
          res.2.length = (tls a).length % j ∧
          (∀ (finalEdges : List (ℕ × ℕ × ℕ)) (col : ℕ → Fin j),
            (∃ tail, finalEdges = res.1.edges ++ tail) →
            (∀ s ∈ res.2, ∃ r : ℕ, (s.1, s.2, r) ∈ finalEdges) →
            (∀ e₁ ∈ finalEdges, ∀ e₂ ∈ finalEdges, e₁.1 ≠ e₂.1 → e₁.2.1 = e₂.2.1 → col e₁.1 ≠ col e₂.1) →
            (∀ e₁ ∈ finalEdges, ∀ e₂ ∈ finalEdges, e₁.1 ≠ e₂.1 → e₁.2.2 = e₂.2.2 → col e₁.1 ≠ col e₂.1) →
            (res.2.map fun s => col s.1).Nodup ∧
            (∀ c : Fin j,
              ((tls a).filter fun s => decide (col s.1 = c)).length =
                (tls a).length / j + (if c ∈ res.2.map (fun s => col s.1) then 1 else 0)) ∧
            (∀ X ∈ a.clusters, ∀ c : Fin j,
              ∃ q : ℕ,
                (∑ v ∈ X, ((leafSlots v).filter fun s => decide (col s.1 = c)).length) = q ∧
                (∑ v ∈ X, (leafSlots v).length) / j ≤ q ∧
                q ≤ (∑ v ∈ X, (leafSlots v).length) / j +
                  (if (∑ v ∈ X, (leafSlots v).length) % j = 0 then 0 else 1)))) →
        ∀ (st0 : BipState) (rest0 : List (ℕ × ℕ)),
          BipInv j st0 ((ls.map tls).foldr (· ++ ·) [] ++ rest0) →
          let gres := buildTreeBip.go j leafSlots ls st0
          BipInv j gres.1 (gres.2 ++ rest0) ∧
          (∃ added, gres.1.edges = st0.edges ++ added) ∧
          gres.2.length + j * (ls.map fun a => (tls a).length / j).sum =
            ((ls.map tls).foldr (· ++ ·) []).length ∧
          (∀ (finalEdges : List (ℕ × ℕ × ℕ)) (col : ℕ → Fin j),
            (∃ tail, finalEdges = gres.1.edges ++ tail) →
            (∀ s ∈ gres.2, ∃ r : ℕ, (s.1, s.2, r) ∈ finalEdges) →
            (∀ e₁ ∈ finalEdges, ∀ e₂ ∈ finalEdges, e₁.1 ≠ e₂.1 → e₁.2.1 = e₂.2.1 → col e₁.1 ≠ col e₂.1) →
            (∀ e₁ ∈ finalEdges, ∀ e₂ ∈ finalEdges, e₁.1 ≠ e₂.1 → e₁.2.2 = e₂.2.2 → col e₁.1 ≠ col e₂.1) →
            (∀ c : Fin j,
              (((ls.map tls).foldr (· ++ ·) []).filter fun s => decide (col s.1 = c)).length =
                (ls.map fun a => (tls a).length / j).sum +
                (gres.2.filter fun s => decide (col s.1 = c)).length) ∧
            (∀ a ∈ ls, ∀ X ∈ a.clusters, ∀ c : Fin j,
              ∃ q : ℕ,
                (∑ v ∈ X, ((leafSlots v).filter fun s => decide (col s.1 = c)).length) = q ∧
                (∑ v ∈ X, (leafSlots v).length) / j ≤ q ∧
                q ≤ (∑ v ∈ X, (leafSlots v).length) / j +
                  (if (∑ v ∈ X, (leafSlots v).length) % j = 0 then 0 else 1))) := by
      intro ls
      induction ls with
      | nil =>
        intro _ _ st0 rest0 h0
        refine ⟨by simpa [buildTreeBip.go] using h0, ⟨[], by simp [buildTreeBip.go]⟩,
          by simp [buildTreeBip.go], fun _ _ _ _ _ _ => ⟨fun _ => by simp [buildTreeBip.go],
            fun _ h => (List.not_mem_nil h).elim⟩⟩
      | cons a as ihas =>
        intro hval_ls hih_ls st0 rest0 h0
        have h0' : BipInv j st0 (tls a ++ ((as.map tls).foldr (· ++ ·) [] ++ rest0)) := by
          simpa [List.append_assoc] using h0
        obtain ⟨hinv1, ⟨add1, hadd1⟩, hlen1, hcol1⟩ :=
          hih_ls a (List.mem_cons_self ..) st0 ((as.map tls).foldr (· ++ ·) [] ++ rest0) h0'
        set res1 := buildTreeBip j leafSlots a st0
        have hinv1_perm : BipInv j res1.1 ((as.map tls).foldr (· ++ ·) [] ++ (res1.2 ++ rest0)) := by
          have hp : ((as.map tls).foldr (· ++ ·) [] ++ (res1.2 ++ rest0)).Perm
              (res1.2 ++ ((as.map tls).foldr (· ++ ·) [] ++ rest0)) := by
            have p1 : (((as.map tls).foldr (· ++ ·) [] ++ res1.2) ++ rest0).Perm
                ((res1.2 ++ (as.map tls).foldr (· ++ ·) []) ++ rest0) :=
              List.Perm.append_right _ List.perm_append_comm
            simpa only [List.append_assoc] using p1
          exact ⟨hinv1.edges_bound,
            fun s hs => hinv1.unclosed_bound s (hp.subset hs),
            (List.Perm.append_left _ (hp.map Prod.fst)).trans hinv1.eids_perm,
            hinv1.right_reg,
            fun l hl => by
              have hlen_eq := (hp.filter fun s => decide (s.2 = l)).length_eq
              rw [hlen_eq]; exact hinv1.left_reg l hl⟩
        obtain ⟨hinv2, ⟨add2, hadd2⟩, hlen2, hcol2⟩ :=
          ihas (fun b hb => hval_ls b (List.mem_cons_of_mem _ hb))
            (fun b hb => hih_ls b (List.mem_cons_of_mem _ hb))
            res1.1 (res1.2 ++ rest0) hinv1_perm
        set res2 := buildTreeBip.go j leafSlots as res1.1
        have hinv_final : BipInv j res2.1 ((res1.2 ++ res2.2) ++ rest0) := by
          have hp : ((res1.2 ++ res2.2) ++ rest0).Perm (res2.2 ++ (res1.2 ++ rest0)) := by
            have p1 : ((res1.2 ++ res2.2) ++ rest0).Perm ((res2.2 ++ res1.2) ++ rest0) :=
              List.Perm.append_right _ List.perm_append_comm
            simpa only [List.append_assoc] using p1
          exact ⟨hinv2.edges_bound,
            fun s hs => hinv2.unclosed_bound s (hp.subset hs),
            (List.Perm.append_left _ (hp.map Prod.fst)).trans hinv2.eids_perm,
            hinv2.right_reg,
            fun l hl => by
              have hlen_eq := (hp.filter fun s => decide (s.2 = l)).length_eq
              rw [hlen_eq]; exact hinv2.left_reg l hl⟩
        have hgo_eq : buildTreeBip.go j leafSlots (a :: as) st0 = (res2.1, res1.2 ++ res2.2) := by
          rw [buildTreeBip.go]
        simp only [hgo_eq]
        refine ⟨hinv_final, ⟨add1 ++ add2, by rw [hadd2, hadd1, List.append_assoc]⟩, ?_, ?_⟩
        · simp only [List.map_cons, List.foldr_cons, List.sum_cons, List.length_append, mul_add]
          have hdiv := Nat.div_add_mod (tls a).length j
          omega
        · intro finalEdges col ⟨tail, hfe⟩ hout_in hL hR
          have hfe1 : ∃ tail1, finalEdges = res1.1.edges ++ tail1 :=
            ⟨add2 ++ tail, by rw [hfe, hadd2, List.append_assoc]⟩
          have hfe2 : ∃ tail2, finalEdges = res2.1.edges ++ tail2 := ⟨tail, hfe⟩
          obtain ⟨hnd1, hcnt1, hcl1⟩ := hcol1 finalEdges col hfe1
            (fun s hs => hout_in s (List.mem_append_left _ hs)) hL hR
          obtain ⟨hcnt2, hcl2⟩ := hcol2 finalEdges col hfe2
            (fun s hs => hout_in s (List.mem_append_right _ hs)) hL hR
          refine ⟨fun c => ?_, fun b hb => ?_⟩
          · simp only [List.map_cons, List.foldr_cons, List.sum_cons, List.filter_append,
              List.length_append, hcnt1 c, hcnt2 c]
            have h1_eq : (res1.2.filter fun s => decide (col s.1 = c)).length =
                if c ∈ res1.2.map (fun s => col s.1) then 1 else 0 := by
              by_cases hc : c ∈ res1.2.map fun s => col s.1
              · simp only [hc, ↓reduceIte]
                have hcnt := List.count_eq_one_of_mem hnd1 hc
                rw [← List.countP_eq_length_filter]
                have hcnt' : (List.map (fun s => col s.1) res1.2).count c =
                    res1.2.countP (fun s => decide (col s.1 = c)) := by
                  rw [List.count_eq_countP, List.countP_map]; rfl
                omega
              · simp only [hc, ↓reduceIte]
                rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
                intro s hs hcs
                exact hc (List.mem_map.mpr ⟨s, hs, of_decide_eq_true hcs⟩)
            rw [h1_eq]; omega
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact hcl1
            · exact hcl2 b hb'
    have hval' : (∀ t ∈ cs, t.Valid) ∧ cs.Pairwise (fun t₁ t₂ => Disjoint t₁.verts t₂.verts) := by
      rwa [ClusterTree.Valid] at hval
    have htls_node : tls (.node cs) = (cs.map tls).foldr (· ++ ·) [] := by
      simp only [tls, treeLeafSlots]
    have hinv_go : BipInv j st ((cs.map tls).foldr (· ++ ·) [] ++ rest) := by
      simpa only [tls, treeLeafSlots] using hinv
    obtain ⟨hinv_c, ⟨add_c, hadd_c⟩, hlen_c, hcol_c⟩ :=
      hgo cs hval'.1 (fun a ha => ih a ha (hval'.1 a ha)) st rest hinv_go
    set gres := buildTreeBip.go j leafSlots cs st
    obtain ⟨hinv_b, ⟨add_b, hadd_b⟩, hlen_b, _, hcol_b⟩ :=
      bundleSlots_spec hj (st := gres.1) (slots := gres.2) (rest := rest) hinv_c
    set bres := bundleSlots j gres.2 gres.1
    have hbtb_node : buildTreeBip j leafSlots (.node cs) st = bres := by
      rw [buildTreeBip]
    have hmod_eq : gres.2.length % j = (tls (.node cs)).length % j := by
      rw [htls_node, ← hlen_c, Nat.add_mul_mod_self_left]
    have hdiv_eq : (tls (.node cs)).length / j =
        (cs.map fun a => (tls a).length / j).sum + gres.2.length / j := by
      rw [htls_node, ← hlen_c, Nat.add_mul_div_left _ _ hj]; omega
    simp only [hbtb_node]
    refine ⟨hinv_b, ⟨add_c ++ add_b, by
        rw [hadd_b, hadd_c, List.append_assoc]⟩, hlen_b.trans hmod_eq, ?_⟩
    intro finalEdges col ⟨tail, hfe⟩ hout_in hL hR
    obtain ⟨hnd_b, hcnt_b⟩ := hcol_b finalEdges col ⟨tail, hfe⟩ hout_in hL hR
    have hfe_c : ∃ tail_c, finalEdges = gres.1.edges ++ tail_c :=
      ⟨add_b ++ tail, by rw [hfe, hadd_b, List.append_assoc]⟩
    have hgres_in : ∀ s ∈ gres.2, ∃ r : ℕ, (s.1, s.2, r) ∈ finalEdges := by
      intro s hs
      have hfc := bundleFullChunks_spec hj gres.2 gres.1.nextR
      rcases hfc with ⟨_, _, _, _, hperm_fc, _, _⟩
      have hmem := hperm_fc.symm.subset hs
      rcases List.mem_append.mp hmem with hch | hrm
      · obtain ⟨e, he, heq⟩ := List.mem_map.mp hch
        refine ⟨e.2.2, ?_⟩
        have he_eq : (s.1, s.2, e.2.2) = e := by
          rcases e with ⟨a, b, r⟩; dsimp only at heq ⊢
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
        rw [he_eq, hfe]
        refine List.mem_append_left _ ?_
        change e ∈ (bundleSlots j gres.2 gres.1).1.edges
        unfold bundleSlots; dsimp only; split_ifs
        · exact List.mem_append_right _ he
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he))
      · have hne0 : (bundleFullChunks j gres.2 gres.1.nextR).2.1.length ≠ 0 := by
          intro h0
          have hnil := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hrm; exact List.not_mem_nil hrm
        refine ⟨(bundleFullChunks j gres.2 gres.1.nextR).2.2, ?_⟩
        rw [hfe]
        refine List.mem_append_left _ ?_
        change (s.1, s.2, (bundleFullChunks j gres.2 gres.1.nextR).2.2) ∈
          (bundleSlots j gres.2 gres.1).1.edges
        unfold bundleSlots; dsimp only
        simp only [hne0, ↓reduceIte]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hrm, rfl⟩))
    obtain ⟨hcnt_c, hcl_c⟩ := hcol_c finalEdges col hfe_c hgres_in hL hR
    have hnode_cnt : ∀ c : Fin j,
        ((tls (.node cs)).filter fun s => decide (col s.1 = c)).length =
          (tls (.node cs)).length / j + (if c ∈ bres.2.map (fun s => col s.1) then 1 else 0) := by
      intro c
      rw [hdiv_eq, htls_node, hcnt_c c, hcnt_b c]; omega
    refine ⟨hnd_b, hnode_cnt, fun X hX c => ?_⟩
    rcases ClusterTree.mem_clusters_node_iff.mp hX with rfl | ⟨a, ha, hXa⟩
    · refine ⟨((tls (.node cs)).filter fun s => decide (col s.1 = c)).length,
        (htls_sum_col (.node cs) hval col c).symm, ?_, ?_⟩
      · rw [← htls_sum_len (.node cs) hval, hnode_cnt c]; omega
      · rw [← htls_sum_len (.node cs) hval, hnode_cnt c]
        by_cases hmod : (tls (.node cs)).length % j = 0
        · have hnil : bres.2 = [] := List.eq_nil_of_length_eq_zero ((hlen_b.trans hmod_eq).trans hmod)
          simp [hmod, hnil]
        · simp only [hmod, ↓reduceIte]
          split_ifs <;> omega
    · exact hcl_c a ha X hXa c

private lemma card_filter_get_eq_length_filter {α : Type*} (l : List α) (P : α → Bool) :
    (Finset.univ.filter fun idx : Fin l.length => P (l.get idx) = true).card =
    (l.filter P).length := by
  induction l with
  | nil => simp
  | cons a as ihl =>
    rw [List.filter_cons]
    have hcard_split :
        (Finset.univ.filter fun idx : Fin (a :: as).length => P ((a :: as).get idx) = true).card =
        (if P a = true then 1 else 0) +
        (Finset.univ.filter fun idx : Fin as.length => P (as.get idx) = true).card := by
      rw [Finset.card_filter, Finset.card_filter]
      change (∑ i : Fin (as.length + 1), if P ((a :: as).get i) = true then 1 else 0) = _
      rw [Fin.sum_univ_succ]
      rfl
    rw [hcard_split, ihl]
    cases P a
    · simp
    · simp; omega

/-- **Arbitrary-Multiplicity Hierarchical Orientation Balancing Theorem:**
For ANY finite multigraph `(V, E, u, v)` (allowing loops & parallel edges), ANY multiplicity
`j ≥ 1`, ANY integral demand vector `b : V → ℕ` satisfying `∑ x, b x = j * |E|` and
`∀ X, j * i(X) ≤ ∑ x ∈ X, b x`, and ANY valid rooted partition hierarchy `T : ClusterTree V`
with `T.verts = Finset.univ`, there exist `j` orientations `dir : Fin j → E → Bool` such that:
1. `∀ x : V, ∑ i : Fin j, oriOutDeg u v (dir i) x = b x` (exact sum), and
2. For EVERY cluster `X ∈ T.clusters` (including every singleton `{v}`!) and EVERY color
   `i : Fin j`,
   `b(X) / j ≤ ∑ x ∈ X, oriOutDeg u v (dir i) x ≤ b(X) / j + (if b(X) % j = 0 then 0 else 1)`.
   In particular, cluster outdegree sums across the `j` orientations differ pairwise by at most `1`,
   and are exact (`= b(X) / j`) whenever `j ∣ b(X)`. -/
theorem exists_hierarchical_balanced_orientations {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (u v : E → V) (j : ℕ) (hj : 1 ≤ j) (b : V → ℕ)
    (hsum : ∑ x : V, b x = j * Fintype.card E)
    (hcut : ∀ X : Finset V, j * internalCount u v X ≤ ∑ x ∈ X, b x)
    (T : ClusterTree V) (hT : T.IsPartition) :
    ∃ dir : Fin j → E → Bool,
      (∀ x : V, ∑ i : Fin j, oriOutDeg u v (dir i) x = b x) ∧
      (∀ X ∈ T.clusters, ∀ i : Fin j,
        (∑ x ∈ X, b x) / j ≤ ∑ x ∈ X, oriOutDeg u v (dir i) x ∧
        ∑ x ∈ X, oriOutDeg u v (dir i) x ≤
          (∑ x ∈ X, b x) / j + (if (∑ x ∈ X, b x) % j = 0 then 0 else 1)) := by
  have hj_pos : 0 < j := by omega
  -- Step 1: Orient `j` copies `P := E × Fin j` realizing outdegree vector `b`.
  let uP : E × Fin j → V := fun p => u p.1
  let vP : E × Fin j → V := fun p => v p.1
  have hcardP : Fintype.card (E × Fin j) = j * Fintype.card E := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hcutP : ∀ X : Finset V, internalCount uP vP X ≤ ∑ x ∈ X, b x := by
    intro X
    have hEq : internalEdges uP vP X = internalEdges u v X ×ˢ (Finset.univ : Finset (Fin j)) := by
      ext p; simp [internalEdges, uP, vP]
    have hc : internalCount uP vP X = j * internalCount u v X := by
      rw [internalCount, hEq, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
      rfl
    rw [hc]; exact hcut X
  obtain ⟨dir0, hdir0⟩ := exists_orientation_of_outdeg_demands uP vP b (hsum.trans hcardP.symm) hcutP
  let tailP : E × Fin j → V := oriSrc uP vP dir0
  -- Step 2: Assign initial edge IDs `0 .. |P|-1` and left-node IDs `0 .. |E|-1`.
  let finE : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  let finP : E × Fin j ≃ Fin (Fintype.card (E × Fin j)) := Fintype.equivFin (E × Fin j)
  let initSlot : E × Fin j → ℕ × ℕ := fun p => ((finP p).1, (finE p.1).1)
  let leafSlots : V → List (ℕ × ℕ) := fun x =>
    ((Finset.univ.filter fun p : E × Fin j => tailP p = x).toList).map initSlot
  have hleaf_len : ∀ x : V, (leafSlots x).length = b x := fun x => by
    simp only [leafSlots, List.length_map, Finset.length_toList]
    exact hdir0 x
  let st0 : BipState := ⟨Fintype.card (E × Fin j), Fintype.card E, 0, []⟩
  -- Identify `treeLeafSlots leafSlots T` with a permutation of all initial slots.
  let tls := treeLeafSlots leafSlots
  have htls_perm_finset : ∀ t : ClusterTree V, t.Valid →
      (tls t).Perm (((Finset.univ.filter fun p : E × Fin j => tailP p ∈ t.verts).toList).map initSlot) := by
    intro t
    induction t using ClusterTree.ind with
    | hleaf x =>
      intro _
      simp only [tls, treeLeafSlots, ClusterTree.verts]
      have hflt : (Finset.univ.filter fun p : E × Fin j => tailP p ∈ ({x} : Finset V)) =
          (Finset.univ.filter fun p : E × Fin j => tailP p = x) := by
        ext p; simp
      rw [hflt]
    | hnode cs ih =>
      intro hval
      rw [ClusterTree.Valid] at hval
      simp only [tls, treeLeafSlots]
      have hih : ∀ a ∈ cs, (tls a).Perm
          (((Finset.univ.filter fun p : E × Fin j => tailP p ∈ a.verts).toList).map initSlot) :=
        fun a ha => ih a ha (hval.1 a ha)
      have hpw := hval.2
      clear hval ih
      induction cs with
      | nil => simp [ClusterTree.verts]
      | cons a as ihas =>
        rcases List.pairwise_cons.mp hpw with ⟨hdisj, hpw'⟩
        have hdisj_v : Disjoint a.verts (ClusterTree.node as).verts :=
          disjoint_node_verts a.verts hdisj
        have hdisj_p : Disjoint
            (Finset.univ.filter fun p : E × Fin j => tailP p ∈ a.verts)
            (Finset.univ.filter fun p : E × Fin j => tailP p ∈ (ClusterTree.node as).verts) :=
          Finset.disjoint_filter.mpr fun p _ h1 h2 => Finset.disjoint_left.mp hdisj_v h1 h2
        have hunion :
            (Finset.univ.filter fun p : E × Fin j => tailP p ∈ (ClusterTree.node (a :: as)).verts) =
            (Finset.univ.filter fun p : E × Fin j => tailP p ∈ a.verts) ∪
            (Finset.univ.filter fun p : E × Fin j => tailP p ∈ (ClusterTree.node as).verts) := by
          ext p; simp [ClusterTree.verts]
        have hperm_u :
            ((Finset.univ.filter fun p : E × Fin j => tailP p ∈ a.verts).toList ++
             (Finset.univ.filter fun p : E × Fin j => tailP p ∈ (ClusterTree.node as).verts).toList).Perm
            (Finset.univ.filter fun p : E × Fin j => tailP p ∈ (ClusterTree.node (a :: as)).verts).toList := by
          rw [hunion]
          refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun p => by
            simp only [List.mem_append, Finset.mem_toList, Finset.mem_union]
          rw [List.nodup_append]
          exact ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun p h1 q h2 heq =>
            Finset.disjoint_left.mp hdisj_p (Finset.mem_toList.mp h1) (heq ▸ Finset.mem_toList.mp h2)⟩
        simp only [List.map_cons, List.foldr_cons]
        exact (List.Perm.append (hih a (List.mem_cons_self ..))
          (ihas (fun b hb => hih b (List.mem_cons_of_mem _ hb)) hpw')).trans
          (by rw [← List.map_append]; exact hperm_u.map initSlot)
  have htls_T_perm : (tls T).Perm ((Finset.univ : Finset (E × Fin j)).toList.map initSlot) := by
    have h1 := htls_perm_finset T hT.1
    rw [hT.2] at h1
    simpa using h1
  have hinv0 : BipInv j st0 (tls T ++ []) := by
    rw [List.append_nil]
    refine ⟨fun _ h => (List.not_mem_nil h).elim, ?_, ?_, fun r hr => by dsimp only [st0] at hr; omega, ?_⟩
    · intro s hs
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp (htls_T_perm.subset hs)
      exact ⟨(finP p).2, (finE p.1).2⟩
    · simp only [st0, List.map_nil, List.nil_append]
      have h1 : ((tls T).map Prod.fst).Perm
          (((Finset.univ : Finset (E × Fin j)).toList.map initSlot).map Prod.fst) :=
        htls_T_perm.map Prod.fst
      refine h1.trans ?_
      have h2 : (((Finset.univ : Finset (E × Fin j)).toList.map initSlot).map Prod.fst) =
          (Finset.univ : Finset (E × Fin j)).toList.map (fun p => (finP p).1) := by
        simp [initSlot, Function.comp_def]
      rw [h2]
      refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun k => ?_
      · exact (Finset.nodup_toList _).map fun p₁ p₂ h => finP.injective (Fin.ext h)
      · simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_range]
        exact ⟨fun ⟨p, hp⟩ => hp ▸ (finP p).2,
          fun hk => ⟨finP.symm ⟨k, hk⟩, by simp⟩⟩
    · intro l hl
      simp only [st0, List.filter_nil, List.length_nil, zero_add]
      rw [(htls_T_perm.filter _).length_eq]
      rw [List.filter_map, List.length_map]
      simp only [Function.comp_def, initSlot]
      have hnd : ((Finset.univ : Finset (E × Fin j)).toList.filter
          (fun p : E × Fin j => decide ((finE p.1).1 = l))).Nodup :=
        (Finset.nodup_toList _).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      have hset : (((Finset.univ : Finset (E × Fin j)).toList.filter
          (fun p : E × Fin j => decide ((finE p.1).1 = l))).toFinset) =
          ({finE.symm ⟨l, hl⟩} : Finset E) ×ˢ (Finset.univ : Finset (Fin j)) := by
        ext p
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
          true_and, decide_eq_true_eq, Finset.mem_product, Finset.mem_singleton, and_true]
        constructor
        · intro h; exact finE.injective (by simp [Fin.ext_iff, h])
        · intro h; simp [h]
      rw [hset, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin, one_mul]
  -- Step 3: Run `buildTreeBip` on `T`!
  obtain ⟨hinvF, _, hout_len, hcol_tree⟩ :=
    buildTreeBip_spec hj_pos leafSlots T hT.1 st0 [] hinv0
  set resF := buildTreeBip j leafSlots T st0
  have htls_len : (tls T).length = j * Fintype.card E := by
    rw [htls_T_perm.length_eq, List.length_map, Finset.length_toList, Finset.card_univ, hcardP]
  have hout_nil : resF.2 = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [hout_len, htls_len, Nat.mul_mod_right]
  rw [hout_nil, List.nil_append] at hinvF
  -- Step 4: Apply König's `j`-regular bipartite edge-coloring to `resF.1.edges`!
  let nE_fin := resF.1.nextE
  let nL_fin := resF.1.nextL
  let nR_fin := resF.1.nextR
  let B := Fin resF.1.edges.length
  let bLeft : B → Fin nL_fin := fun idx =>
    ⟨(resF.1.edges.get idx).2.1, (hinvF.edges_bound _ (List.get_mem _ _)).2.1⟩
  let bRight : B → Fin nR_fin := fun idx =>
    ⟨(resF.1.edges.get idx).2.2, (hinvF.edges_bound _ (List.get_mem _ _)).2.2⟩
  have hbL_reg : ∀ l : Fin nL_fin, (Finset.univ.filter fun idx : B => bLeft idx = l).card = j := by
    intro l
    have h1 := card_filter_get_eq_length_filter resF.1.edges (fun e => decide (e.2.1 = l.1))
    have h2 := hinvF.left_reg l.1 l.2
    simp only [List.filter_nil, List.length_nil, add_zero] at h2
    convert h1.trans h2 using 2
    ext idx; simp [bLeft, Fin.ext_iff]
  have hbR_reg : ∀ r : Fin nR_fin, (Finset.univ.filter fun idx : B => bRight idx = r).card = j := by
    intro r
    have h1 := card_filter_get_eq_length_filter resF.1.edges (fun e => decide (e.2.2 = r.1))
    have h2 := hinvF.right_reg r.1 r.2
    convert h1.trans h2 using 2
    ext idx; simp [bRight, Fin.ext_iff]
  obtain ⟨bCol, hbColL, hbColR⟩ := regular_bipartite_edge_coloring j bLeft bRight hbL_reg hbR_reg
  -- Map `bCol : Fin resF.1.edges.length → Fin j` to `col : ℕ → Fin j` via unique `edgeId`.
  have heid_nd : (resF.1.edges.map Prod.fst).Nodup := by
    have h1 := hinvF.eids_perm
    simp only [List.map_nil, List.append_nil] at h1
    exact h1.nodup_iff.mpr List.nodup_range
  have heid_inj : ∀ idx₁ idx₂ : B, (resF.1.edges.get idx₁).1 = (resF.1.edges.get idx₂).1 →
      idx₁ = idx₂ := by
    intro idx₁ idx₂ h
    have hinj := List.nodup_iff_injective_get.mp heid_nd
    have h1 : (resF.1.edges.map Prod.fst).get (idx₁.cast (List.length_map _).symm) =
        (resF.1.edges.map Prod.fst).get (idx₂.cast (List.length_map _).symm) := by
      simpa using h
    have h2 := hinj h1
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  let col : ℕ → Fin j := fun eid =>
    if h : ∃ idx : B, (resF.1.edges.get idx).1 = eid then bCol h.choose
    else ⟨0, hj_pos⟩
  have hcol_at : ∀ idx : B, col (resF.1.edges.get idx).1 = bCol idx := fun idx => by
    have hex : ∃ idx' : B, (resF.1.edges.get idx').1 = (resF.1.edges.get idx).1 := ⟨idx, rfl⟩
    dsimp only [col]
    simp only [hex, ↓reduceDIte]
    congr 1
    exact heid_inj hex.choose idx hex.choose_spec
  have hcolL : ∀ e₁ ∈ resF.1.edges, ∀ e₂ ∈ resF.1.edges,
      e₁.1 ≠ e₂.1 → e₁.2.1 = e₂.2.1 → col e₁.1 ≠ col e₂.1 := by
    intro e₁ h1 e₂ h2 hne hl hceq
    obtain ⟨i₁, rfl⟩ := List.mem_iff_get.mp h1
    obtain ⟨i₂, rfl⟩ := List.mem_iff_get.mp h2
    rw [hcol_at i₁, hcol_at i₂] at hceq
    have hi := hbColL i₁ i₂ (Fin.ext hl) hceq
    subst hi; exact hne rfl
  have hcolR : ∀ e₁ ∈ resF.1.edges, ∀ e₂ ∈ resF.1.edges,
      e₁.1 ≠ e₂.1 → e₁.2.2 = e₂.2.2 → col e₁.1 ≠ col e₂.1 := by
    intro e₁ h1 e₂ h2 hne hr hceq
    obtain ⟨i₁, rfl⟩ := List.mem_iff_get.mp h1
    obtain ⟨i₂, rfl⟩ := List.mem_iff_get.mp h2
    rw [hcol_at i₁, hcol_at i₂] at hceq
    have hi := hbColR i₁ i₂ (Fin.ext hr) hceq
    subst hi; exact hne rfl
  -- Every original copy `p : E × Fin j` appears in `resF.1.edges` with `e.1 = (finP p).1` and `e.2.1 = (finE p.1).1`!
  have horig_in : ∀ p : E × Fin j, ∃ r : ℕ, ((finP p).1, (finE p.1).1, r) ∈ resF.1.edges := by
    -- Every slot in `tls T` becomes an edge in `resF.1.edges` with the same `(eid, l)`!
    -- Even simpler: every `eid < st0.nextE` is in `resF.1.edges`, and we know its left node by tracking `l`?
    -- Wait: let's prove `∀ p, ∃ e ∈ resF.1.edges, e.1 = (finP p).1 ∧ e.2.1 = (finE p.1).1`!
    -- Wait: let's verify! In `buildTreeBip`, every edge in `st.edges` with `e.1 < st0.nextE` came from
    -- some `s ∈ tls T` with the SAME `(s.1, s.2)`! Let's prove a 10-line preservation lemma!
    have hpres_fc : ∀ (slots : List (ℕ × ℕ)) (r : ℕ) (e : ℕ × ℕ × ℕ),
        e ∈ (bundleFullChunks j slots r).1 → (e.1, e.2.1) ∈ slots := by
      intro slots r e he
      exact (bundleFullChunks_spec hj_pos slots r).2.2.2.2.1.subset
        (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
    have hpres_bs : ∀ (slots : List (ℕ × ℕ)) (st : BipState) (s : ℕ × ℕ),
        s ∈ slots → ∃ r : ℕ, (s.1, s.2, r) ∈ (bundleSlots j slots st).1.edges := by
      intro slots st s hs
      have hperm := (bundleFullChunks_spec hj_pos slots st.nextR).2.2.2.2.1
      rcases List.mem_append.mp (hperm.symm.subset hs) with hch | hrm
      · obtain ⟨e, he, heq⟩ := List.mem_map.mp hch
        refine ⟨e.2.2, ?_⟩
        have he_eq : (s.1, s.2, e.2.2) = e := by
          rcases e with ⟨a, b, r⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
        rw [he_eq]; unfold bundleSlots; dsimp only; split_ifs
        · exact List.mem_append_right _ he
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he))
      · have hne0 : (bundleFullChunks j slots st.nextR).2.1.length ≠ 0 := by
          intro h0; rw [List.eq_nil_of_length_eq_zero h0] at hrm; exact List.not_mem_nil hrm
        refine ⟨(bundleFullChunks j slots st.nextR).2.2, ?_⟩
        unfold bundleSlots; dsimp only; simp only [hne0, ↓reduceIte]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hrm, rfl⟩))
    have hpres_tree : ∀ (t : ClusterTree V) (st : BipState) (s : ℕ × ℕ),
        s ∈ tls t → ∃ r : ℕ, (s.1, s.2, r) ∈ (buildTreeBip j leafSlots t st).1.edges := by
      intro t
      induction t using ClusterTree.ind with
      | hleaf x =>
        intro st s hs
        rw [show tls (.leaf x) = leafSlots x from by simp only [tls, treeLeafSlots]] at hs
        rw [buildTreeBip]
        exact hpres_bs (leafSlots x) st s hs
      | hnode cs ihc =>
        intro st s hs
        have hnode : tls (.node cs) = (cs.map tls).foldr (· ++ ·) [] := by
          simp only [tls, treeLeafSlots]
        rw [hnode] at hs
        have hgo_mem : ∀ (ls : List (ClusterTree V)) (st0 : BipState),
            (∀ a ∈ ls, ∀ st1, s ∈ tls a → ∃ r, (s.1, s.2, r) ∈ (buildTreeBip j leafSlots a st1).1.edges) →
            s ∈ (ls.map tls).foldr (· ++ ·) [] →
            ∃ r, (s.1, s.2, r) ∈ (buildTreeBip.go j leafSlots ls st0).1.edges := by
          intro ls
          induction ls with
          | nil => intro _ _ h; exact (List.not_mem_nil h).elim
          | cons a as ihas =>
            intro st0 hih hmem
            simp only [List.map_cons, List.foldr_cons, List.mem_append] at hmem
            have hgo_mono : ∀ (l : List (ClusterTree V)) (s0 : BipState) (e : ℕ × ℕ × ℕ),
                e ∈ s0.edges → e ∈ (buildTreeBip.go j leafSlots l s0).1.edges := by
              intro l
              induction l with
              | nil => intro _ _ h; rw [buildTreeBip.go]; exact h
              | cons c cs' ih' =>
                intro s0 e he
                have htree_mono : ∀ (u : ClusterTree V) (su : BipState),
                    e ∈ su.edges → e ∈ (buildTreeBip j leafSlots u su).1.edges := by
                  intro u
                  induction u using ClusterTree.ind with
                  | hleaf y =>
                    intro su hsu; rw [buildTreeBip]; unfold bundleSlots; dsimp only; split_ifs
                    · exact List.mem_append_left _ hsu
                    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hsu))
                  | hnode ds ihd =>
                    intro su hsu
                    have hgo_d : ∀ (dl : List (ClusterTree V)) (sd : BipState),
                        (∀ d ∈ dl, ∀ sd', e ∈ sd'.edges → e ∈ (buildTreeBip j leafSlots d sd').1.edges) →
                        e ∈ sd.edges → e ∈ (buildTreeBip.go j leafSlots dl sd).1.edges := by
                      intro dl; induction dl with
                      | nil => intro _ _ h; rw [buildTreeBip.go]; exact h
                      | cons d ds'' ih'' =>
                        intro sd hd hsd
                        rw [buildTreeBip.go]
                        exact ih'' _ (fun x hx => hd x (List.mem_cons_of_mem _ hx))
                          (hd d (List.mem_cons_self ..) sd hsd)
                    have h1 := hgo_d ds su ihd hsu
                    rw [buildTreeBip]; dsimp only; unfold bundleSlots; dsimp only; split_ifs
                    · exact List.mem_append_left _ h1
                    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h1))
                rw [buildTreeBip.go]
                exact ih' _ _ (htree_mono c s0 he)
            rcases hmem with h1 | h2
            · obtain ⟨r, hr⟩ := hih a (List.mem_cons_self ..) st0 h1
              rw [buildTreeBip.go]
              exact ⟨r, hgo_mono as _ _ hr⟩
            · rw [buildTreeBip.go]
              exact ihas _ (fun b hb => hih b (List.mem_cons_of_mem _ hb)) h2
        obtain ⟨r, hr⟩ := hgo_mem cs st (fun a ha st1 hs1 => ihc a ha st1 s hs1) hs
        refine ⟨r, ?_⟩
        rw [buildTreeBip]; dsimp only; unfold bundleSlots; dsimp only; split_ifs
        · exact List.mem_append_left _ hr
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))
    intro p
    exact hpres_tree T st0 (initSlot p)
      (htls_T_perm.symm.subset (List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), rfl⟩))
  -- Step 5: For each original edge `e : E`, `k ↦ col (finP (e, k)).1` is a bijection `Fin j → Fin j`!
  have hcopy_inj : ∀ (e : E) (k₁ k₂ : Fin j),
      col (finP (e, k₁)).1 = col (finP (e, k₂)).1 → k₁ = k₂ := by
    intro e k₁ k₂ hceq
    by_contra hne
    have hp_ne : (e, k₁) ≠ (e, k₂) := fun h => hne (congrArg Prod.snd h)
    have heid_ne : (finP (e, k₁)).1 ≠ (finP (e, k₂)).1 := fun h => hp_ne (finP.injective (Fin.ext h))
    obtain ⟨r₁, hr₁⟩ := horig_in (e, k₁)
    obtain ⟨r₂, hr₂⟩ := horig_in (e, k₂)
    exact hcolL _ hr₁ _ hr₂ heid_ne rfl hceq
  have hcopy_bij : ∀ e : E, Function.Bijective (fun k : Fin j => col (finP (e, k)).1) := fun e =>
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hcopy_inj e, rfl⟩
  let copyEquiv : E → Fin j ≃ Fin j := fun e => Equiv.ofBijective _ (hcopy_bij e)
  -- Define the `j` orientations: color `i` picks the unique copy `(e, (copyEquiv e).symm i)`!
  let dir : Fin j → E → Bool := fun i e => dir0 (e, (copyEquiv e).symm i)
  have hcolor_outdeg : ∀ (x : V) (i : Fin j),
      oriOutDeg u v (dir i) x =
      ((leafSlots x).filter fun s => decide (col s.1 = i)).length := by
    intro x i
    unfold oriOutDeg leafSlots
    rw [List.filter_map, List.length_map]
    simp only [Function.comp_def, initSlot]
    have hnd : (((Finset.univ.filter fun p : E × Fin j => tailP p = x).toList).filter
        (fun p : E × Fin j => decide (col (finP p).1 = i))).Nodup :=
      (Finset.nodup_toList _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun e _ => (e, (copyEquiv e).symm i))
      (fun e he => ?_) (fun e₁ _ e₂ _ h => congrArg Prod.fst h) (fun p hp => ?_)
    · have hs : oriSrc u v (dir i) e = x := (Finset.mem_filter.mp he).2
      have hcol_i : col (finP (e, (copyEquiv e).symm i)).1 = i :=
        (copyEquiv e).apply_symm_apply i
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ⟨hs, hcol_i⟩
    · simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and, decide_eq_true_eq] at hp
      have hk : p.2 = (copyEquiv p.1).symm i := by
        apply (copyEquiv p.1).injective
        rw [(copyEquiv p.1).apply_symm_apply]
        exact hp.2
      refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext rfl hk.symm⟩
      change oriSrc u v (fun e => dir0 (e, (copyEquiv e).symm i)) p.1 = x
      simpa [oriSrc, tailP, oriSrc, uP, vP, ← hk] using hp.1
  -- Step 6: Extract exact sum and cluster balance from `hcol_tree`!
  obtain ⟨_, _, hclusters⟩ := hcol_tree resF.1.edges col ⟨[], by simp⟩
    (fun _ h => by rw [hout_nil] at h; exact (List.not_mem_nil h).elim) hcolL hcolR
  refine ⟨dir, fun x => ?_, fun X hX i => ?_⟩
  · have hsum_x : ∑ i : Fin j, oriOutDeg u v (dir i) x =
        ∑ i : Fin j, ((leafSlots x).filter fun s => decide (col s.1 = i)).length :=
      Finset.sum_congr rfl fun i _ => hcolor_outdeg x i
    rw [hsum_x]
    have hpart_len : ∀ l : List (ℕ × ℕ),
        ∑ i : Fin j, (l.filter fun s => decide (col s.1 = i)).length = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons s ls ih =>
        simp only [List.filter_cons, List.length_cons]
        have h1 : ∀ i : Fin j,
            (if decide (col s.1 = i) = true then s :: ls.filter (fun t => decide (col t.1 = i))
             else ls.filter (fun t => decide (col t.1 = i))).length =
            (if col s.1 = i then 1 else 0) + (ls.filter fun t => decide (col t.1 = i)).length := by
          intro i
          by_cases h : col s.1 = i
          · simp [h]; omega
          · simp [h]
        simp_rw [h1, Finset.sum_add_distrib, ih]
        simp; omega
    rw [hpart_len (leafSlots x), hleaf_len x]
  · obtain ⟨q, hq_eq, hq_lo, hq_hi⟩ := hclusters X hX i
    have hsum_X : ∑ x ∈ X, oriOutDeg u v (dir i) x = q := by
      rw [← hq_eq]
      exact Finset.sum_congr rfl fun x _ => hcolor_outdeg x i
    have hsum_b : ∑ x ∈ X, (leafSlots x).length = ∑ x ∈ X, b x :=
      Finset.sum_congr rfl fun x _ => hleaf_len x
    rw [hsum_X]; rw [hsum_b] at hq_lo hq_hi
    exact ⟨hq_lo, hq_hi⟩

/-- **2-Level Group + Singleton Specialization (`exists_grouped_balanced_orientations`):**
Given any vertex grouping `grp : V → G`, builds the 2-level `ClusterTree V` (root → groups →
singletons) and produces `j` orientations summing to `b` that are balanced to within `1` on
**every single vertex** AND **every group fiber** `grp⁻¹(g)`. -/
theorem exists_grouped_balanced_orientations {V E G : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq G]
    (u v : E → V) (j : ℕ) (hj : 1 ≤ j) (b : V → ℕ)
    (hsum : ∑ x : V, b x = j * Fintype.card E)
    (hcut : ∀ X : Finset V, j * internalCount u v X ≤ ∑ x ∈ X, b x)
    (grp : V → G) :
    ∃ dir : Fin j → E → Bool,
      (∀ x : V, ∑ i : Fin j, oriOutDeg u v (dir i) x = b x) ∧
      (∀ (x : V) (i : Fin j),
        b x / j ≤ oriOutDeg u v (dir i) x ∧
        oriOutDeg u v (dir i) x ≤ b x / j + (if b x % j = 0 then 0 else 1)) ∧
      (∀ (g : G) (i : Fin j),
        let Ug := Finset.univ.filter fun x : V => grp x = g
        (∑ x ∈ Ug, b x) / j ≤ ∑ x ∈ Ug, oriOutDeg u v (dir i) x ∧
        ∑ x ∈ Ug, oriOutDeg u v (dir i) x ≤
          (∑ x ∈ Ug, b x) / j + (if (∑ x ∈ Ug, b x) % j = 0 then 0 else 1)) := by
  let gs : List G := (Finset.univ.image grp).toList
  let mkGroupTree : G → ClusterTree V := fun g =>
    ClusterTree.node (((Finset.univ.filter fun x : V => grp x = g).toList).map ClusterTree.leaf)
  let T : ClusterTree V := ClusterTree.node (gs.map mkGroupTree)
  have hleaf_verts : ∀ (l : List V),
      (ClusterTree.node (l.map ClusterTree.leaf)).verts = l.toFinset := by
    intro l
    induction l with
    | nil => simp [ClusterTree.verts]
    | cons a as ih =>
      simp only [List.map_cons, ClusterTree.verts, List.foldr_cons, List.toFinset_cons] at ih ⊢
      rw [ih, Finset.singleton_union]
  have hgrp_verts : ∀ g : G, (mkGroupTree g).verts = Finset.univ.filter fun x : V => grp x = g := by
    intro g; simp [mkGroupTree, hleaf_verts]
  have hgrp_valid : ∀ g : G, (mkGroupTree g).Valid := by
    intro g
    dsimp only [mkGroupTree]
    rw [ClusterTree.Valid]
    refine ⟨fun t ht => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
        rw [ClusterTree.Valid]; trivial, ?_⟩
    have hnd : (Finset.univ.filter fun x : V => grp x = g).toList.Nodup := Finset.nodup_toList _
    rw [List.pairwise_map]
    exact hnd.imp fun hne => by simp only [ClusterTree.verts]; exact Finset.disjoint_singleton.mpr hne
  have hT_valid : T.Valid := by
    dsimp only [T]
    rw [ClusterTree.Valid]
    refine ⟨fun t ht => by
        obtain ⟨g, _, rfl⟩ := List.mem_map.mp ht; exact hgrp_valid g, ?_⟩
    have hnd : gs.Nodup := Finset.nodup_toList _
    rw [List.pairwise_map]
    exact hnd.imp fun hne => by
      rw [hgrp_verts, hgrp_verts]
      exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2)
  have hT_verts : T.verts = Finset.univ := by
    have hfold : ∀ l : List G,
        (ClusterTree.node (l.map mkGroupTree)).verts =
        Finset.univ.filter fun x : V => grp x ∈ l := by
      intro l
      induction l with
      | nil => ext x; simp [ClusterTree.verts]
      | cons g gs' ih =>
        ext x
        simp only [List.map_cons, ClusterTree.verts, List.foldr_cons, Finset.mem_union] at ih ⊢
        rw [hgrp_verts, ih]
        simp [eq_comm]
    rw [hfold gs]
    ext x
    simp [gs]
  obtain ⟨dir, hdir_sum, hdir_cl⟩ :=
    exists_hierarchical_balanced_orientations u v j hj b hsum hcut T ⟨hT_valid, hT_verts⟩
  refine ⟨dir, hdir_sum, fun x i => ?_, fun g i => ?_⟩
  · have hx_cl : ({x} : Finset V) ∈ T.clusters := by
      rw [ClusterTree.mem_clusters_node_iff]
      right
      refine ⟨mkGroupTree (grp x), List.mem_map.mpr ⟨grp x, by simp [gs], rfl⟩, ?_⟩
      rw [ClusterTree.mem_clusters_node_iff]
      right
      refine ⟨ClusterTree.leaf x, List.mem_map.mpr ⟨x, by simp, rfl⟩,
        by simp only [ClusterTree.clusters, Finset.mem_singleton]⟩
    simpa using hdir_cl {x} hx_cl i
  · by_cases hne : (Finset.univ.filter fun x : V => grp x = g).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hg_mem : g ∈ gs := by
        simp only [gs, Finset.mem_toList, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨x₀, (Finset.mem_filter.mp hx₀).2⟩
      have hg_cl : (Finset.univ.filter fun x : V => grp x = g) ∈ T.clusters := by
        rw [ClusterTree.mem_clusters_node_iff]
        right
        refine ⟨mkGroupTree g, List.mem_map.mpr ⟨g, hg_mem, rfl⟩, ?_⟩
        rw [← hgrp_verts g]
        exact ClusterTree.mem_clusters_self _
      exact hdir_cl _ hg_cl i
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]

/-- **Multiplicity-3 Two-Exception Grouped Parity & Balance Selector:**
For `j = 3`, given a vertex grouping `grp : V → G` where at most two groups `g₁, g₂ : G` have
group total `b(Ug)` not divisible by `3`, produces `3` orientations `dir : Fin 3 → E → Bool`
summing to `b` AND selects one index `i₀ : Fin 3` such that:
- `Even (b(Ug) - a(Ug))` for **EVERY** group `g : G` (where `a := oriOutDeg u v (dir i₀)`),
- `|3 * a(X) - b(X)| ≤ 2` for **EVERY** subset `X : Finset V` that is a union of whole `grp`-fibers! -/
theorem exists_three_grouped_even_residual {V E G : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq G]
    (u v : E → V) (b : V → ℕ)
    (hsum : ∑ x : V, b x = 3 * Fintype.card E)
    (hcut : ∀ X : Finset V, 3 * internalCount u v X ≤ ∑ x ∈ X, b x)
    (grp : V → G) (g₁ g₂ : G)
    (hdiv : ∀ g : G, g ≠ g₁ → g ≠ g₂ →
      3 ∣ ∑ x ∈ Finset.univ.filter (fun x : V => grp x = g), b x) :
    ∃ (dir : Fin 3 → E → Bool) (i₀ : Fin 3),
      (∀ x : V, ∑ i : Fin 3, oriOutDeg u v (dir i) x = b x) ∧
      (∀ g : G,
        let Ug := Finset.univ.filter fun x : V => grp x = g
        Even (∑ x ∈ Ug, b x - ∑ x ∈ Ug, oriOutDeg u v (dir i₀) x)) ∧
      (∀ X : Finset V, (∀ x y : V, grp x = grp y → (x ∈ X ↔ y ∈ X)) →
        |3 * (∑ x ∈ X, (oriOutDeg u v (dir i₀) x : ℤ)) - (∑ x ∈ X, (b x : ℤ))| ≤ 2) := by
  obtain ⟨dir, hdir_sum, _, hdir_grp⟩ :=
    exists_grouped_balanced_orientations u v 3 (by decide) b hsum hcut grp
  let Ug : G → Finset V := fun g => Finset.univ.filter fun x : V => grp x = g
  let a : Fin 3 → V → ℕ := fun i x => oriOutDeg u v (dir i) x
  have hle_b : ∀ (i : Fin 3) (x : V), a i x ≤ b x := fun i x => by
    have h1 := Finset.single_le_sum (f := fun j : Fin 3 => a j x)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact h1.trans (le_of_eq (hdir_sum x))
  have hle_grp : ∀ (i : Fin 3) (g : G), ∑ x ∈ Ug g, a i x ≤ ∑ x ∈ Ug g, b x := fun i g =>
    Finset.sum_le_sum fun x _ => hle_b i x
  let res : Fin 3 → G → ℕ := fun i g => ∑ x ∈ Ug g, b x - ∑ x ∈ Ug g, a i x
  have hres_sum : res 0 g₁ + res 1 g₁ + res 2 g₁ = 2 * ∑ x ∈ Ug g₁, b x := by
    have hadd : ∑ x ∈ Ug g₁, a 0 x + ∑ x ∈ Ug g₁, a 1 x + ∑ x ∈ Ug g₁, a 2 x =
        ∑ x ∈ Ug g₁, b x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by
        have := hdir_sum x; rw [Fin.sum_univ_three] at this; exact this
    have h0 := hle_grp 0 g₁; have h1 := hle_grp 1 g₁; have h2 := hle_grp 2 g₁
    dsimp only [res]; omega
  have hi₀_ex : ∃ i₀ : Fin 3, Even (res i₀ g₁) := by
    by_contra hall; push Not at hall
    have h0 : res 0 g₁ % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hall 0))
    have h1 : res 1 g₁ % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hall 1))
    have h2 : res 2 g₁ % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hall 2))
    omega
  obtain ⟨i₀, hi₀⟩ := hi₀_ex
  have hexact : ∀ g : G, g ≠ g₁ → g ≠ g₂ →
      3 * (∑ x ∈ Ug g, a i₀ x) = ∑ x ∈ Ug g, b x := by
    intro g hg1 hg2
    obtain ⟨q, hq⟩ := hdiv g hg1 hg2
    obtain ⟨hlo, hhi⟩ := hdir_grp g i₀
    dsimp only [Ug, a] at hlo hhi hq ⊢
    have hmod : (∑ x ∈ Finset.univ.filter (fun x : V => grp x = g), b x) % 3 = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨q, hq⟩
    simp only [hmod, ↓reduceIte, add_zero] at hhi
    omega
  have heven_other : ∀ g : G, g ≠ g₁ → g ≠ g₂ → Even (res i₀ g) := by
    intro g hg1 hg2
    have heq := hexact g hg1 hg2
    dsimp only [res]
    exact ⟨∑ x ∈ Ug g, a i₀ x, by omega⟩
  let allG : Finset G := Finset.univ.image grp
  have hsum_allG : ∀ f : V → ℕ, ∑ g ∈ allG, ∑ x ∈ Ug g, f x = ∑ x : V, f x := fun f => by
    rw [← Finset.sum_biUnion]
    · congr 1; ext x; simp [allG, Ug]
    · intro x _ y _ hne
      exact Finset.disjoint_filter.mpr fun z _ h1 h2 => hne (h1.symm.trans h2)
  have heven_all : ∀ g : G, Even (res i₀ g) := by
    intro g
    by_cases hg1 : g = g₁
    · exact hg1 ▸ hi₀
    · by_cases hg2 : g = g₂
      · subst hg2
        by_cases hg2_in : g ∈ allG
        · have htot_res : ∑ h ∈ allG, res i₀ h = 2 * Fintype.card E := by
            have h1 : ∑ h ∈ allG, res i₀ h + ∑ h ∈ allG, ∑ x ∈ Ug h, a i₀ x =
                ∑ h ∈ allG, ∑ x ∈ Ug h, b x := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun h _ => Nat.sub_add_cancel (hle_grp i₀ h)
            rw [hsum_allG (a i₀), hsum_allG b, sum_oriOutDeg, hsum] at h1
            omega
          have hsplit : ∑ h ∈ allG, res i₀ h =
              res i₀ g + ∑ h ∈ allG.erase g, res i₀ h :=
            (Finset.add_sum_erase allG (res i₀) hg2_in).symm
          have hev_rest : Even (∑ h ∈ allG.erase g, res i₀ h) :=
            even_finset_sum (allG.erase g) (res i₀) fun h hh => by
              have hne : h ≠ g := (Finset.mem_erase.mp hh).1
              by_cases hh1 : h = g₁
              · exact hh1 ▸ hi₀
              · exact heven_other h hh1 hne
          obtain ⟨k, hk⟩ := hev_rest
          refine ⟨Fintype.card E - k, ?_⟩
          omega
        · have hempty : Ug g = ∅ := by
            ext x; simp only [Ug, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]
            intro hx; exact hg2_in (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
          simp [res, hempty]
      · exact heven_other g hg1 hg2
  -- Balance bound `|3 a(X) - b(X)| ≤ 2` on every fiber-saturated set `X`.
  let err : G → ℤ := fun g => 3 * (∑ x ∈ Ug g, (a i₀ x : ℤ)) - (∑ x ∈ Ug g, (b x : ℤ))
  have herr_le : ∀ g : G, |err g| ≤ 2 := by
    intro g
    obtain ⟨hlo, hhi⟩ := hdir_grp g i₀
    dsimp only [err, Ug, a] at hlo hhi ⊢
    have hca : (∑ x ∈ Finset.univ.filter (fun x : V => grp x = g), (oriOutDeg u v (dir i₀) x : ℤ)) =
        ((∑ x ∈ Finset.univ.filter (fun x : V => grp x = g), oriOutDeg u v (dir i₀) x : ℕ) : ℤ) := by
      push_cast; rfl
    have hcb : (∑ x ∈ Finset.univ.filter (fun x : V => grp x = g), (b x : ℤ)) =
        ((∑ x ∈ Finset.univ.filter (fun x : V => grp x = g), b x : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hca, hcb, abs_le]
    split_ifs at hhi <;> constructor <;> omega
  have herr_zero : ∀ g : G, g ≠ g₁ → g ≠ g₂ → err g = 0 := fun g hg1 hg2 => by
    have heq := hexact g hg1 hg2
    dsimp only [err]
    have hca : (∑ x ∈ Ug g, (a i₀ x : ℤ)) = ((∑ x ∈ Ug g, a i₀ x : ℕ) : ℤ) := by push_cast; rfl
    have hcb : (∑ x ∈ Ug g, (b x : ℤ)) = ((∑ x ∈ Ug g, b x : ℕ) : ℤ) := by push_cast; rfl
    rw [hca, hcb]; omega
  have herr_tot : ∑ g ∈ allG, err g = 0 := by
    have h1 : ∑ g ∈ allG, err g =
        3 * ((∑ g ∈ allG, ∑ x ∈ Ug g, a i₀ x : ℕ) : ℤ) -
        ((∑ g ∈ allG, ∑ x ∈ Ug g, b x : ℕ) : ℤ) := by
      simp only [err, Finset.sum_sub_distrib, ← Finset.mul_sum]
      push_cast; rfl
    rw [h1, hsum_allG (a i₀), hsum_allG b, sum_oriOutDeg, hsum]
    push_cast; ring
  have herr_pair : g₁ ≠ g₂ → err g₁ + err g₂ = 0 := by
    intro hne12
    have hzero_out : ∀ g : G, g ∉ allG → err g = 0 := fun g hg => by
      have hempty : Ug g = ∅ := by
        ext x; simp only [Ug, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro hx; exact hg (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
      simp [err, hempty]
    have hsum2 : ∑ g ∈ allG ∪ {g₁, g₂}, err g = err g₁ + err g₂ := by
      have hsub : ({g₁, g₂} : Finset G) ⊆ allG ∪ {g₁, g₂} := Finset.subset_union_right
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_pair hne12
      · intro g _ hgnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hgnot
        exact herr_zero g hgnot.1 hgnot.2
    have hsum1 : ∑ g ∈ allG ∪ {g₁, g₂}, err g = ∑ g ∈ allG, err g := by
      symm
      exact Finset.sum_subset Finset.subset_union_left (fun g _ hgnot => hzero_out g hgnot)
    linarith
  refine ⟨dir, i₀, hdir_sum, heven_all, fun X hsat => ?_⟩
  let GX : Finset G := X.image grp
  have hX_eq : X = GX.biUnion Ug := by
    ext x
    simp only [GX, Ug, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hx; exact ⟨grp x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, heq⟩; exact (hsat x y heq).mpr hy
  have hX_err : 3 * (∑ x ∈ X, (a i₀ x : ℤ)) - (∑ x ∈ X, (b x : ℤ)) = ∑ g ∈ GX, err g := by
    have hdisj : Set.PairwiseDisjoint (GX : Set G) Ug := fun g _ g' _ hne =>
      Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2)
    rw [hX_eq, Finset.sum_biUnion hdisj, Finset.sum_biUnion hdisj]
    simp only [err, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hX_err]
  by_cases h12 : g₁ = g₂
  · subst h12
    have hsub : ∑ g ∈ GX, err g = if g₁ ∈ GX then err g₁ else 0 := by
      by_cases hmem : g₁ ∈ GX
      · simp only [hmem, ↓reduceIte]
        rw [← Finset.add_sum_erase GX err hmem]
        have h0 : ∑ g ∈ GX.erase g₁, err g = 0 :=
          Finset.sum_eq_zero fun g hg => herr_zero g (Finset.mem_erase.mp hg).1 (Finset.mem_erase.mp hg).1
        linarith
      · simp only [hmem, ↓reduceIte]
        exact Finset.sum_eq_zero fun g hg =>
          herr_zero g (fun heq => hmem (heq ▸ hg)) (fun heq => hmem (heq ▸ hg))
    rw [hsub]
    split_ifs
    · exact herr_le g₁
    · simp
  · have hsum_GX : ∑ g ∈ GX, err g =
        (if g₁ ∈ GX then err g₁ else 0) + (if g₂ ∈ GX then err g₂ else 0) := by
      have h1 : ∑ g ∈ GX, err g = ∑ g ∈ GX ∩ {g₁, g₂}, err g := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun g hg hnot => ?_
        have hnot' : g ∉ ({g₁, g₂} : Finset G) := fun h => hnot (Finset.mem_inter.mpr ⟨hg, h⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot'
        exact herr_zero g hnot'.1 hnot'.2
      rw [h1]
      by_cases m1 : g₁ ∈ GX <;> by_cases m2 : g₂ ∈ GX
      · have heq : GX ∩ {g₁, g₂} = {g₁, g₂} := by
          ext g; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact And.right
          · rintro (rfl | rfl)
            · exact ⟨m1, Or.inl rfl⟩
            · exact ⟨m2, Or.inr rfl⟩
        rw [heq, Finset.sum_pair h12]; simp [m1, m2]
      · have heq : GX ∩ {g₁, g₂} = {g₁} := by
          ext g; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hg, rfl | rfl⟩; exact rfl; exact (m2 hg).elim
          · rintro rfl; exact ⟨m1, Or.inl rfl⟩
        rw [heq, Finset.sum_singleton]; simp [m1, m2]
      · have heq : GX ∩ {g₁, g₂} = {g₂} := by
          ext g; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hg, rfl | rfl⟩; exact (m1 hg).elim; exact rfl
          · rintro rfl; exact ⟨m2, Or.inr rfl⟩
        rw [heq, Finset.sum_singleton]; simp [m1, m2]
      · have heq : GX ∩ {g₁, g₂} = ∅ := by
          ext g; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false]
          rintro ⟨hg, rfl | rfl⟩; exact m1 hg; exact m2 hg
        rw [heq, Finset.sum_empty]; simp [m1, m2]
    rw [hsum_GX]
    by_cases m1 : g₁ ∈ GX <;> by_cases m2 : g₂ ∈ GX <;> simp only [m1, m2, ↓reduceIte]
    · rw [herr_pair h12]; simp
    · rw [add_zero]; exact herr_le g₁
    · rw [zero_add]; exact herr_le g₂
    · simp

end HierarchicalBalancing

end DATG.Core.OrientationBalance
