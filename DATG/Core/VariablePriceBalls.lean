/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.GaloisResidual
import DATG.Core.LayeredGirth
import DATG.Core.CyclePacking
import DATG.Core.DegeneratePeeling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# DATG.Core.VariablePriceBalls — Variable-Toll Distance Balls, `1/5` Price-Variance Inequality, & Independent Vertex-Toll Contraction

Sovereign `DATG.Core` engine for weighted directed distance balls with arbitrary vertex tolls and
independent vertex masses:

1. **Variable-Toll Shortest Internal Paths & Finite Residence-Time Integration (`(P1)`–`(P2)`):**
   - `HasCycleTollGe D p G`: nonnegative vertex tolls `p ≥ 0` summing to at least `G` on every
     simple directed cycle (generalizing `CyclePacking.IsFeasibleCyclePrice` from `2` to arbitrary
     real thresholds `G`).
   - `minInternalToll D p i j : Option ℝ`: exact minimum internal vertex toll of a simple directed
     path from `i` to `j`, obeying the opposite-path floor `G - p i - p j ≤ c_{ij} + c_{ji}` (`(P1)`).
   - `variable_residence_integral_bound`: finite breakpoint telescoping proof of the exponential
     residence-time inequality `(E - 1) * δ ≤ ∑_{j ≠ i} w_j * E * U_{p_j, f_j}(T - c_{ij})` (`(P2)`).
2. **`1/5` Weighted Price-Variance Inequality with Diagonal Correction (`(P3)`–`(P4)`):**
   - `variable_price_variance_one_fifth`: for every finite weighted loopless digraph `(D, w)`
     (`w ≥ 0`, `W > 0`, `∀ i, 0 < w i → δ ≤ wOutDeg D w i`) and vertex prices `0 ≤ z_i ≤ 1` with
     `IsFeasibleCyclePrice D z`, proves BOTH the diagonal-corrected inequality
     `(Y - δ) * Z ≥ ∑ i, w_i^2 * F(z_i)^2 * K(z_i)` and the `1/5` variance bound
     `δ ≤ ∑ i, w_i * (z_i - z_i * (1 - z_i) / 5)` (sharpening `CyclePacking`'s `1/100` by `20×`).
3. **Independent Vertex-Toll Contraction & Leading-Constant Sharpness (`(P7)`):**
   - `independent_vertex_toll_contraction`: for every finite weighted loopless digraph `(D, w)`,
     vertex tolls `0 ≤ λ_i ≤ 1`, and threshold `g > 0` with `HasCycleTollGe D λ g`, proves
     `(g - 4 * √g) * δ ≤ ∑ i, w_i * λ_i`.
   - `small_price_toll_bound` and `small_price_leading_constant_sharp`: small-price corollary
     `(2 - 4 * √(2 * η)) * δ ≤ ∑ i, w_i * z_i` for `z_i ∈ [0, η]` and exact sharpness of the
     leading constant `2` on directed cycles `dirCycle m` (`m ≥ 2`).
-/

namespace DATG.Core.VariablePriceBalls

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.LayeredGirth
open DATG.Core.CyclePacking

/-! ## Section 1: Generalized Cycle Tolls & Minimum Internal Path Tolls (`(P1)`) -/

section InternalTollPaths

variable {V : Type*}

/-- Nonnegative vertex toll `p : V → ℝ` summing to at least `G` on every simple directed cycle. -/
def HasCycleTollGe (D : Digraph V) (p : V → ℝ) (G : ℝ) : Prop :=
  (∀ v : V, 0 ≤ p v) ∧ ∀ c : List V, IsDirectedCycle D c → G ≤ (c.map p).sum

lemma isFeasibleCyclePrice_iff_hasCycleTollGe (D : Digraph V) (z : V → ℝ) :
    IsFeasibleCyclePrice D z ↔ HasCycleTollGe D z 2 := Iff.rfl

private lemma exists_dup_split' :
    ∀ {l : List V}, ¬ l.Nodup → ∃ l₁ a l₂ l₃, l = l₁ ++ a :: l₂ ++ a :: l₃
  | [], h => (h List.nodup_nil).elim
  | x :: t, h => by
    rw [List.nodup_cons] at h
    by_cases hxt : x ∈ t
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hxt
      exact ⟨[], x, l₂, l₃, by simp⟩
    · have ht : ¬ t.Nodup := fun htnd => h ⟨hxt, htnd⟩
      obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split' ht
      exact ⟨x :: l₁, a, l₂, l₃, by simp⟩

private lemma isWalk_of_append_left' {D : Digraph V} :
    ∀ {l₁ l₂ : List V}, IsWalk D (l₁ ++ l₂) → IsWalk D l₁
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: _ :: _, _, hw => ⟨hw.1, isWalk_of_append_left' hw.2⟩

private lemma isWalk_of_append_right' {D : Digraph V} :
    ∀ {l₁ l₂ : List V}, IsWalk D (l₁ ++ l₂) → IsWalk D l₂
  | [], _, hw => hw
  | [_], [], _ => trivial
  | [_], _ :: _, hw => hw.2
  | _ :: b :: t, l₂, hw => isWalk_of_append_right' (l₁ := b :: t) (l₂ := l₂) hw.2

private lemma isWalk_append_arc' {D : Digraph V} :
    ∀ {p q : List V} (hp : p ≠ []) (hq : q ≠ []),
      IsWalk D p → IsWalk D q → D.adj (p.getLast hp) (q.head hq) → IsWalk D (p ++ q)
  | [], _, hp, _, _, _, _ => (hp rfl).elim
  | [_], _ :: _, _, _, _, hq, hadj => ⟨hadj, hq⟩
  | _ :: b :: r, q, _, hq, hp, hqW, hadj =>
    ⟨hp.1, isWalk_append_arc' (List.cons_ne_nil b r) hq hp.2 hqW
      (by simpa [List.getLast_cons (List.cons_ne_nil b r)] using hadj)⟩

private lemma isWalk_snoc_adj {D : Digraph V} :
    ∀ {p : List V} (hp : p ≠ []) {x : V},
      IsWalk D (p ++ [x]) → D.adj (p.getLast hp) x
  | [], hp, _, _ => (hp rfl).elim
  | [_], _, _, hwx => hwx.1
  | _ :: v :: r, _, _, hwx => by
    simpa [List.getLast_cons (List.cons_ne_nil v r)] using
      isWalk_snoc_adj (List.cons_ne_nil v r) hwx.2

private lemma isWalk_remove_loop' {D : Digraph V} {l₁ l₂ l₃ : List V} {a : V}
    (hw : IsWalk D (l₁ ++ a :: l₂ ++ a :: l₃)) :
    IsWalk D (l₁ ++ a :: l₃) := by
  have h1 : IsWalk D (l₁ ++ [a]) := by
    have : l₁ ++ a :: l₂ ++ a :: l₃ = (l₁ ++ [a]) ++ (l₂ ++ a :: l₃) := by simp
    rw [this] at hw
    exact isWalk_of_append_left' hw
  have h2 : IsWalk D (a :: l₃) := by
    have : l₁ ++ a :: l₂ ++ a :: l₃ = (l₁ ++ a :: l₂) ++ (a :: l₃) := by simp
    rw [this] at hw
    exact isWalk_of_append_right' hw
  cases l₁ with
  | nil => simpa using h2
  | cons u t =>
    have hadj : D.adj ((u :: t).getLast (List.cons_ne_nil u t)) a := isWalk_snoc_adj _ h1
    exact isWalk_append_arc' (List.cons_ne_nil u t) (List.cons_ne_nil a l₃)
      (isWalk_of_append_left' h1) h2 (by simpa using hadj)

/-- **Closed-Walk Toll Lower Bound:**
If every simple directed cycle has `p`-toll at least `G` (`p ≥ 0`), then every positive-length
closed directed walk has `p`-toll at least `G`. -/
theorem closedWalk_toll_ge {D : Digraph V} {p : V → ℝ} {G : ℝ}
    (hp : HasCycleTollGe D p G) {w : List V} (hne : w ≠ [])
    (hw : IsWalk D w) (hclose : D.adj (w.getLast hne) (w.head hne)) :
    G ≤ (w.map p).sum := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hnd : w.Nodup
    · exact hp.2 w ⟨hne, hnd, hw, hclose⟩
    · obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split' hnd
      let c : List V := a :: l₂
      have hc_ne : c ≠ [] := List.cons_ne_nil _ _
      have hc_len : c.length < n := by rw [← hn]; simp [c]; omega
      have hc_walk_full : IsWalk D (a :: l₂ ++ [a]) := by
        have hsplit : l₁ ++ a :: l₂ ++ a :: l₃ = l₁ ++ ((a :: l₂ ++ [a]) ++ l₃) := by simp
        rw [hsplit] at hw
        exact isWalk_of_append_left' (isWalk_of_append_right' hw)
      have hc_walk : IsWalk D c := isWalk_of_append_left' hc_walk_full
      have hc_close : D.adj (c.getLast hc_ne) (c.head hc_ne) := by
        simpa [c] using isWalk_snoc_adj hc_ne hc_walk_full
      have hge := ih c.length hc_len hc_ne hc_walk hc_close rfl
      have hle : (c.map p).sum ≤ ((l₁ ++ a :: l₂ ++ a :: l₃).map p).sum := by
        have hnn : ∀ l : List V, (0 : ℝ) ≤ (l.map p).sum := fun l =>
          List.sum_nonneg (by intro r hr; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr; exact hp.1 v)
        simp only [c, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        linarith [hnn l₁, hnn l₃, hp.1 a]
      linarith

/-- A duplicate-free directed path from `i` to `j` in `D`. -/
def SimplePathFromTo (D : Digraph V) (i j : V) (q : List V) : Prop :=
  ∃ hne : q ≠ [], q.Nodup ∧ IsWalk D q ∧ q.head hne = i ∧ q.getLast hne = j

/-- Internal vertices of a walk (omitting its start and end vertices). -/
def internalVerts (q : List V) : List V :=
  q.tail.dropLast

lemma sum_map_eq_head_add_internal_add_last (p : V → ℝ) {w : List V} (hne : w ≠ [])
    (hlen : 2 ≤ w.length) :
    (w.map p).sum = p (w.head hne) + ((internalVerts w).map p).sum + p (w.getLast hne) := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      have ht_ne : (b :: r) ≠ [] := List.cons_ne_nil b r
      have hsplit := List.dropLast_append_getLast ht_ne
      have hlast : (a :: b :: r).getLast hne = (b :: r).getLast ht_ne :=
        List.getLast_cons ht_ne
      simp only [List.head_cons, hlast, internalVerts, List.tail_cons]
      conv_lhs => rw [List.map_cons, List.sum_cons, ← hsplit]
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      ring

/-- Finite collection of internal vertex sets of simple directed paths from `i` to `j`. -/
noncomputable def validInternalSets [Fintype V] (D : Digraph V) (i j : V) : Finset (Finset V) :=
  Finset.univ.filter fun S =>
    ∃ q : List V, SimplePathFromTo D i j q ∧ (internalVerts q).toFinset = S

/-- Minimum internal vertex toll `c_{ij}` on a directed path from `i` to `j` (`none` if unreachable). -/
noncomputable def minInternalToll [Fintype V] (D : Digraph V) (p : V → ℝ) (i j : V) : Option ℝ :=
  if h : (validInternalSets D i j).Nonempty then
    some (((validInternalSets D i j).image (fun S => ∑ v ∈ S, p v)).min' (h.image _))
  else none

lemma minInternalToll_nonneg [Fintype V] {D : Digraph V} {p : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) {i j : V} {c : ℝ} (hc : minInternalToll D p i j = some c) :
    0 ≤ c := by
  unfold minInternalToll at hc
  split_ifs at hc with hne
  · injection hc with hc_eq
    rw [← hc_eq]
    have hmem := Finset.min'_mem ((validInternalSets D i j).image (fun S => ∑ v ∈ S, p v)) (hne.image _)
    rcases Finset.mem_image.1 hmem with ⟨S, _, hS⟩
    rw [← hS]
    exact Finset.sum_nonneg fun v _ => hp v

lemma minInternalToll_attained [Fintype V] {D : Digraph V} {p : V → ℝ}
    {i j : V} {c : ℝ} (hc : minInternalToll D p i j = some c) :
    ∃ q : List V, SimplePathFromTo D i j q ∧ ((internalVerts q).map p).sum = c := by
  unfold minInternalToll at hc
  split_ifs at hc with hne
  · injection hc with hc_eq
    have hmem := Finset.min'_mem ((validInternalSets D i j).image (fun S => ∑ v ∈ S, p v)) (hne.image _)
    rcases Finset.mem_image.1 hmem with ⟨S, hS_valid, hS_sum⟩
    rcases (Finset.mem_filter.1 hS_valid).2 with ⟨q, hq, hqS⟩
    refine ⟨q, hq, ?_⟩
    have hnd : (internalVerts q).Nodup :=
      (hq.choose_spec.1.sublist (List.tail_sublist q)).sublist (List.dropLast_sublist _)
    rw [← hc_eq, ← hS_sum, ← hqS, ← List.sum_toFinset _ hnd]

lemma minInternalToll_le_of_walk [Fintype V] {D : Digraph V} {p : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) {i j : V} (hij : i ≠ j) {w : List V} (hne : w ≠ [])
    (hw : IsWalk D w) (hh : w.head hne = i) (hl : w.getLast hne = j) :
    ∃ c : ℝ, minInternalToll D p i j = some c ∧ c ≤ ((internalVerts w).map p).sum := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    have hw_len2 : 2 ≤ w.length := by
      cases w with
      | nil => exact (hne rfl).elim
      | cons a t =>
        cases t with
        | nil =>
          simp only [List.head_cons, List.getLast_singleton] at hh hl
          exact (hij (hh.symm.trans hl)).elim
        | cons b r => simp
    by_cases hnd : w.Nodup
    · have hS : (internalVerts w).toFinset ∈ validInternalSets D i j :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, w, ⟨hne, hnd, hw, hh, hl⟩, rfl⟩
      have hne_sets : (validInternalSets D i j).Nonempty := ⟨_, hS⟩
      refine ⟨((validInternalSets D i j).image (fun S => ∑ v ∈ S, p v)).min' (hne_sets.image _),
        by simp [minInternalToll, hne_sets], ?_⟩
      have hint_nd : (internalVerts w).Nodup :=
        (hnd.sublist (List.tail_sublist w)).sublist (List.dropLast_sublist _)
      rw [← List.sum_toFinset p hint_nd]
      exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨_, hS, rfl⟩)
    · obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split' hnd
      let w' : List V := l₁ ++ a :: l₃
      have hw'_ne : w' ≠ [] := by simp [w']
      have hw'_len : w'.length < n := by rw [← hn]; simp [w']
      have hw'_walk : IsWalk D w' := isWalk_remove_loop' hw
      have hw'_head : w'.head hw'_ne = i := by
        cases l₁ with
        | nil => simpa [w'] using hh
        | cons u t => simpa [w'] using hh
      have hw'_last : w'.getLast hw'_ne = j := by
        have h1 : (l₁ ++ a :: l₂ ++ a :: l₃).getLast hne = (a :: l₃).getLast (List.cons_ne_nil _ _) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
        have h2 : w'.getLast hw'_ne = (a :: l₃).getLast (List.cons_ne_nil _ _) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
        rw [h2, ← h1, hl]
      have hw'_len2 : 2 ≤ w'.length := by
        cases h : w' with
        | nil => exact (hw'_ne h).elim
        | cons u t =>
          cases t with
          | nil =>
            simp only [h, List.head_cons, List.getLast_singleton] at hw'_head hw'_last
            exact (hij (hw'_head.symm.trans hw'_last)).elim
          | cons v r => simp
      obtain ⟨c, hc_eq, hc_le⟩ := ih w'.length hw'_len hw'_ne hw'_walk hw'_head hw'_last rfl
      refine ⟨c, hc_eq, le_trans hc_le ?_⟩
      have hs1 := sum_map_eq_head_add_internal_add_last p hne hw_len2
      have hs2 := sum_map_eq_head_add_internal_add_last p hw'_ne hw'_len2
      rw [hh, hl] at hs1
      rw [hw'_head, hw'_last] at hs2
      have hsum_le : (w'.map p).sum ≤ ((l₁ ++ a :: l₂ ++ a :: l₃).map p).sum := by
        have hnn : (0 : ℝ) ≤ (l₂.map p).sum :=
          List.sum_nonneg (by intro r hr; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr; exact hp v)
        simp only [w', List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        linarith [hp a]
      linarith

lemma minInternalToll_of_adj [Fintype V] {D : Digraph V} {p : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) {i j : V} (hij : D.adj i j) :
    minInternalToll D p i j = some 0 := by
  have hne : i ≠ j := fun h => D.loopless i (h ▸ hij)
  obtain ⟨c, hc_eq, hc_le⟩ := minInternalToll_le_of_walk hp hne (w := [i, j])
    (List.cons_ne_nil _ _) ⟨hij, trivial⟩ rfl rfl
  have hc_nn : 0 ≤ c := minInternalToll_nonneg hp hc_eq
  have hc0 : c = 0 := by simp [internalVerts] at hc_le; linarith
  rwa [hc0] at hc_eq

lemma minInternalToll_snoc [Fintype V] {D : Digraph V} {p : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) {i j k : V} (hij : i ≠ j) (hik : i ≠ k)
    {c : ℝ} (hc : minInternalToll D p i j = some c) (hjk : D.adj j k) :
    ∃ c' : ℝ, minInternalToll D p i k = some c' ∧ c' ≤ c + p j := by
  obtain ⟨q, ⟨hq_ne, _, hq_walk, hq_head, hq_last⟩, hq_sum⟩ := minInternalToll_attained hc
  have hq_len2 : 2 ≤ q.length := by
    cases q with
    | nil => exact (hq_ne rfl).elim
    | cons a t =>
      cases t with
      | nil =>
        simp only [List.head_cons, List.getLast_singleton] at hq_head hq_last
        exact (hij (hq_head.symm.trans hq_last)).elim
      | cons b r => simp
  let w : List V := q ++ [k]
  have hw_ne : w ≠ [] := List.append_ne_nil_of_right_ne_nil q (List.cons_ne_nil k [])
  have hw_walk : IsWalk D w :=
    isWalk_append_arc' hq_ne (List.cons_ne_nil k []) hq_walk trivial (by simpa [hq_last] using hjk)
  have hw_head : w.head hw_ne = i := by
    cases q with
    | nil => exact (hq_ne rfl).elim
    | cons a t => simpa [w] using hq_head
  have hw_last : w.getLast hw_ne = k := by simp [w]
  have hw_len2 : 2 ≤ w.length := by simp [w]; omega
  obtain ⟨c', hc'_eq, hc'_le⟩ := minInternalToll_le_of_walk hp hik hw_ne hw_walk hw_head hw_last
  have hsum_w := sum_map_eq_head_add_internal_add_last p hw_ne hw_len2
  have hsum_q := sum_map_eq_head_add_internal_add_last p hq_ne hq_len2
  rw [hw_head, hw_last] at hsum_w
  rw [hq_head, hq_last, hq_sum] at hsum_q
  have hsum_app : (w.map p).sum = (q.map p).sum + p k := by
    simp [w, List.map_append, List.sum_append]
  have hint_eq : ((internalVerts w).map p).sum = c + p j := by linarith
  exact ⟨c', hc'_eq, hint_eq ▸ hc'_le⟩

/-- **Opposite-Path Toll Floor (Eq. `(P1)`):**
If `HasCycleTollGe D p G`, `i ≠ j`, `minInternalToll D p i j = some c₁`, and
`minInternalToll D p j i = some c₂`, then `G - p i - p j ≤ c₁ + c₂`. -/
theorem minInternalToll_opposite_ge [Fintype V] {D : Digraph V} {p : V → ℝ} {G : ℝ}
    (hp : HasCycleTollGe D p G) {i j : V} (hij : i ≠ j) {c₁ c₂ : ℝ}
    (hc₁ : minInternalToll D p i j = some c₁) (hc₂ : minInternalToll D p j i = some c₂) :
    G - p i - p j ≤ c₁ + c₂ := by
  obtain ⟨q₁, ⟨hq₁_ne, _, hq₁_w, hq₁_h, hq₁_l⟩, hq₁_s⟩ := minInternalToll_attained hc₁
  obtain ⟨q₂, ⟨hq₂_ne, _, hq₂_w, hq₂_h, hq₂_l⟩, hq₂_s⟩ := minInternalToll_attained hc₂
  have hq₁_len2 : 2 ≤ q₁.length := by
    cases q₁ with
    | nil => exact (hq₁_ne rfl).elim
    | cons a t =>
      cases t with
      | nil =>
        simp only [List.head_cons, List.getLast_singleton] at hq₁_h hq₁_l
        exact (hij (hq₁_h.symm.trans hq₁_l)).elim
      | cons b r => simp
  have hq₂_len2 : 2 ≤ q₂.length := by
    cases q₂ with
    | nil => exact (hq₂_ne rfl).elim
    | cons a t =>
      cases t with
      | nil =>
        simp only [List.head_cons, List.getLast_singleton] at hq₂_h hq₂_l
        exact (hij.symm (hq₂_h.symm.trans hq₂_l)).elim
      | cons b r => simp
  have hd₁_ne : q₁.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hd₂_ne : q₂.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hsplit₁ : q₁.dropLast ++ [j] = q₁ := by
    rw [← hq₁_l]; exact List.dropLast_append_getLast hq₁_ne
  have hsplit₂ : q₂.dropLast ++ [i] = q₂ := by
    rw [← hq₂_l]; exact List.dropLast_append_getLast hq₂_ne
  have hadj₁ : D.adj (q₁.dropLast.getLast hd₁_ne) j :=
    isWalk_snoc_adj hd₁_ne (hsplit₁.symm ▸ hq₁_w)
  have hadj₂ : D.adj (q₂.dropLast.getLast hd₂_ne) i :=
    isWalk_snoc_adj hd₂_ne (hsplit₂.symm ▸ hq₂_w)
  have hw₁ : IsWalk D q₁.dropLast := isWalk_of_append_left' (hsplit₁.symm ▸ hq₁_w)
  have hw₂ : IsWalk D q₂.dropLast := isWalk_of_append_left' (hsplit₂.symm ▸ hq₂_w)
  have hd₁_head : q₁.dropLast.head hd₁_ne = i := by
    cases q₁ with
    | nil => exact (hq₁_ne rfl).elim
    | cons a t =>
      cases t with
      | nil => simp at hq₁_len2
      | cons b r => simpa [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b r)] using hq₁_h
  have hd₂_head : q₂.dropLast.head hd₂_ne = j := by
    cases q₂ with
    | nil => exact (hq₂_ne rfl).elim
    | cons a t =>
      cases t with
      | nil => simp at hq₂_len2
      | cons b r => simpa [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b r)] using hq₂_h
  let w : List V := q₁.dropLast ++ q₂.dropLast
  have hw_ne : w ≠ [] := List.append_ne_nil_of_left_ne_nil hd₁_ne _
  have hw_walk : IsWalk D w := isWalk_append_arc' hd₁_ne hd₂_ne hw₁ hw₂ (hd₂_head.symm ▸ hadj₁)
  have hw_head : w.head hw_ne = i := by
    rw [List.head_append_of_ne_nil hd₁_ne, hd₁_head]
  have hw_last : w.getLast hw_ne = q₂.dropLast.getLast hd₂_ne :=
    List.getLast_append_of_ne_nil _ hd₂_ne
  have hw_close : D.adj (w.getLast hw_ne) (w.head hw_ne) := by
    rw [hw_last, hw_head]; exact hadj₂
  have hge := closedWalk_toll_ge hp hw_ne hw_walk hw_close
  have hs₁ := sum_map_eq_head_add_internal_add_last p hq₁_ne hq₁_len2
  have hs₂ := sum_map_eq_head_add_internal_add_last p hq₂_ne hq₂_len2
  rw [hq₁_h, hq₁_l, hq₁_s] at hs₁
  rw [hq₂_h, hq₂_l, hq₂_s] at hs₂
  have hd₁_sum : (q₁.dropLast.map p).sum = p i + c₁ := by
    have h := congrArg (fun l => (l.map p).sum) hsplit₁
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at h
    linarith
  have hd₂_sum : (q₂.dropLast.map p).sum = p j + c₂ := by
    have h := congrArg (fun l => (l.map p).sum) hsplit₂
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at h
    linarith
  have hw_sum : (w.map p).sum = p i + c₁ + p j + c₂ := by
    simp only [w, List.map_append, List.sum_append, hd₁_sum, hd₂_sum]; ring
  linarith

end InternalTollPaths

/-! ## Section 2: Finite Residence-Time Integration (`(P2)`) -/

section ResidenceIntegral

variable {V : Type*}

/-- Residence-time exponential kernel `U_{b, f}(r)` (Eq. `(P2)`). -/
noncomputable def residenceKernel (μ b f r : ℝ) : ℝ :=
  if r ≤ 0 then 0
  else if r ≤ b then 1 - Real.exp (-μ * r)
  else f + (1 - Real.exp (-μ * b) - f) * Real.exp (-μ * (r - b))

lemma residenceKernel_nonneg {μ b f r : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b) (hf0 : 0 ≤ f) (_hf1 : f ≤ 1) :
    0 ≤ residenceKernel μ b f r := by
  unfold residenceKernel
  split_ifs with h1 h2
  · exact le_rfl
  · have : Real.exp (-μ * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  · have hrb : 0 ≤ r - b := by linarith
    have he1 : Real.exp (-μ * (r - b)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have he0 : 0 ≤ Real.exp (-μ * (r - b)) := le_of_lt (Real.exp_pos _)
    have heb : Real.exp (-μ * b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hcomb : f * (1 - Real.exp (-μ * (r - b))) + (1 - Real.exp (-μ * b)) * Real.exp (-μ * (r - b)) =
        f + (1 - Real.exp (-μ * b) - f) * Real.exp (-μ * (r - b)) := by ring
    rw [← hcomb]
    exact add_nonneg (mul_nonneg hf0 (by linarith)) (mul_nonneg (by linarith) he0)

lemma residenceKernel_le_mul {μ b f r : ℝ} (hμ : 0 < μ) (_hb : 0 ≤ b) (hf1 : f ≤ 1)
    (hr : 0 ≤ r) :
    residenceKernel μ b f r ≤ μ * r := by
  unfold residenceKernel
  split_ifs with h1 h2
  · positivity
  · have h := Real.add_one_le_exp (-μ * r)
    linarith
  · have h1 : f + (1 - Real.exp (-μ * b) - f) * Real.exp (-μ * (r - b)) ≤ 1 - Real.exp (-μ * r) := by
      have hprod : Real.exp (-μ * b) * Real.exp (-μ * (r - b)) = Real.exp (-μ * r) := by
        rw [← Real.exp_add]; congr 1; ring
      have he_le1 : Real.exp (-μ * (r - b)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hdiff : (1 - Real.exp (-μ * r)) - (f + (1 - Real.exp (-μ * b) - f) * Real.exp (-μ * (r - b))) =
          (1 - f) * (1 - Real.exp (-μ * (r - b))) := by
        rw [← hprod]; ring
      have hnn : 0 ≤ (1 - f) * (1 - Real.exp (-μ * (r - b))) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have h2' := Real.add_one_le_exp (-μ * r)
    linarith

lemma residenceKernel_le_min_mul {μ b f r : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b)
    (hf_le : f ≤ 1 - Real.exp (-μ * b)) :
    residenceKernel μ b f r ≤ μ * min b (max r 0) := by
  unfold residenceKernel
  split_ifs with h1 h2
  · have hmax : max r 0 = 0 := max_eq_right h1
    have hmin : min b 0 = 0 := min_eq_right hb
    rw [hmax, hmin, mul_zero]
  · have hmax : max r 0 = r := max_eq_left (by linarith)
    have hmin : min b r = r := min_eq_right h2
    rw [hmax, hmin]
    linarith [Real.add_one_le_exp (-μ * r)]
  · have hmax : max r 0 = r := max_eq_left (by linarith)
    have hmin : min b r = b := min_eq_left (by linarith)
    rw [hmax, hmin]
    have he_le1 : Real.exp (-μ * (r - b)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hstep1 : f + (1 - Real.exp (-μ * b) - f) * Real.exp (-μ * (r - b)) ≤ 1 - Real.exp (-μ * b) := by
      have hnn : 0 ≤ 1 - Real.exp (-μ * b) - f := by linarith
      nlinarith
    linarith [Real.add_one_le_exp (-μ * b)]

/-- Elementary telescoping sum along a strictly sorted breakpoint list `L` (`0 = L[0] < ... < L[m] = T`). -/
private lemma sorted_list_telescoping (L : List ℝ) (g : ℝ → ℝ) (hlen : 1 ≤ L.length) :
    ∑ k : Fin (L.length - 1), (g (L[k.val + 1]'(by omega)) - g (L[k.val]'(by omega))) =
      g (L[L.length - 1]'(by omega)) - g (L[0]'(by omega)) := by
  have hm : ∀ (r : ℕ) (hr : r ≤ L.length - 1),
      ∑ k : Fin r, (g (L[k.val + 1]'(by omega)) - g (L[k.val]'(by omega))) =
        g (L[r]'(by omega)) - g (L[0]'(by omega)) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      ring
  exact hm (L.length - 1) le_rfl

/-- Exact indicator-to-clamped-potential step on a breakpoint interval containing neither `a` nor `b`. -/
private lemma breakpoint_step_clamped {g : ℝ → ℝ} {a b t₀ t₁ : ℝ}
    (hab : a ≤ b) (ht : t₀ < t₁)
    (ha_not : ¬ (t₀ < a ∧ a < t₁)) (hb_not : ¬ (t₀ < b ∧ b < t₁)) :
    (if a ≤ t₀ ∧ t₀ < b then (1 : ℝ) else 0) * (g t₁ - g t₀) =
      g (min b (max a t₁)) - g (min b (max a t₀)) := by
  by_cases hcond : a ≤ t₀ ∧ t₀ < b
  · have ht₁_le_b : t₁ ≤ b := by
      by_contra hlt; push Not at hlt; exact hb_not ⟨hcond.2, hlt⟩
    have ha_le_t₁ : a ≤ t₁ := le_trans hcond.1 (le_of_lt ht)
    simp only [hcond.1, hcond.2, and_self, ↓reduceIte, one_mul, max_eq_right hcond.1,
      max_eq_right ha_le_t₁, min_eq_right (le_of_lt hcond.2), min_eq_right ht₁_le_b]
  · simp only [hcond, ↓reduceIte, zero_mul]
    rw [not_and_or, not_le, not_lt] at hcond
    rcases hcond with hta | hbt
    · have ht₁_le_a : t₁ ≤ a := by
        by_contra hlt; push Not at hlt; exact ha_not ⟨hta, hlt⟩
      rw [max_eq_left (le_of_lt hta), max_eq_left ht₁_le_a, sub_self]
    · have hb_le_t₁ : b ≤ t₁ := le_trans hbt (le_of_lt ht)
      have ha_le_t₀ : a ≤ t₀ := le_trans hab hbt
      have ha_le_t₁ : a ≤ t₁ := le_trans hab hb_le_t₁
      rw [max_eq_right ha_le_t₀, max_eq_right ha_le_t₁, min_eq_left hbt, min_eq_left hb_le_t₁, sub_self]

/-- **Finite Breakpoint Exponential Residence-Time Inequality (Eq. `(P2)`):**
For any finite loopless digraph `D`, weights `w > 0`, vertex tolls `p ≥ 0` with `HasCycleTollGe D p G`,
root `i : V`, horizon `T ≥ 0` with `p i + T < G`, rate `μ > 0`, and induced-load multipliers
`0 ≤ f j ≤ 1` satisfying: for every `0 ≤ t < T`, writing
`I(t) = {j ≠ i | ∃ c, minInternalToll D p i j = some c ∧ c + p j ≤ t}` and
`B(t) = {j ≠ i | ∃ c, minInternalToll D p i j = some c ∧ c ≤ t < c + p j}`,
every nonempty `I(t)` has some vertex `u ∈ I(t)` with `w(O_u ∩ I(t)) ≤ ∑_{j ∈ I(t)} w j * f j`,
and `∀ v, δ ≤ wOutDeg D w v`:
`(Real.exp (μ * T) - 1) * δ ≤ ∑_{j ≠ i} w j * Real.exp (μ * T) * U_{p j, f j}(T - c_{ij})`. -/
theorem variable_residence_integral_bound [Fintype V] [DecidableEq V]
    (D : Digraph V) {w p f : V → ℝ} {G δ T μ : ℝ}
    (hw_nn : ∀ v, 0 ≤ w v) (hp : HasCycleTollGe D p G)
    (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ v, f v ≤ 1)
    (hdeg : ∀ v, δ ≤ wOutDeg D w v)
    (i : V) (hT0 : 0 ≤ T) (hTG : p i + T < G) (hμ : 0 < μ)
    (hind : ∀ S : Finset V, S.Nonempty → i ∉ S →
      ∃ u ∈ S, wSet w (D.outN {u} ∩ S) ≤ ∑ j ∈ S, w j * f j) :
    (Real.exp (μ * T) - 1) * δ ≤
      ∑ j ∈ Finset.univ.erase i, w j * Real.exp (μ * T) *
        match minInternalToll D p i j with
        | none => 0
        | some c => residenceKernel μ (p j) (f j) (T - c) := by
  let J : Finset V := Finset.univ.erase i
  rcases eq_or_lt_of_le hT0 with rfl | hT_pos
  · simp only [mul_zero, Real.exp_zero, sub_self, zero_mul]
    refine Finset.sum_nonneg fun j _ => ?_
    cases hc : minInternalToll D p i j with
    | none => simp
    | some c =>
      exact mul_nonneg (mul_nonneg (hw_nn j) zero_le_one)
        (residenceKernel_nonneg hμ (hp.1 j) (hf0 j) (hf1 j))
  -- Pointwise inequality at every `t ∈ [0, T)`: `δ ≤ w(B(t)) + ∑_{j ∈ I(t)} w j * f j`
  let Iset : ℝ → Finset V := fun t =>
    J.filter fun j => ∃ c, minInternalToll D p i j = some c ∧ c + p j ≤ t
  let Bset : ℝ → Finset V := fun t =>
    J.filter fun j => ∃ c, minInternalToll D p i j = some c ∧ c ≤ t ∧ t < c + p j
  have hpointwise : ∀ t : ℝ, 0 ≤ t → t < T →
      δ ≤ (∑ j ∈ Bset t, w j) + ∑ j ∈ Iset t, w j * f j := by
    intro t ht0 htT
    by_cases hIne : (Iset t).Nonempty
    · have hi_not : i ∉ Iset t := fun hi => (Finset.mem_erase.1 (Finset.mem_filter.1 hi).1).1 rfl
      obtain ⟨u, huI, hu_le⟩ := hind (Iset t) hIne hi_not
      have hu_ne : u ≠ i := (Finset.mem_erase.1 (Finset.mem_filter.1 huI).1).1
      obtain ⟨c_u, hc_u, hcu_le⟩ := (Finset.mem_filter.1 huI).2
      have hout_sub : D.outN {u} ⊆ Iset t ∪ Bset t := by
        intro v hv
        rcases D.mem_outN.1 hv with ⟨x, hx, hxv⟩
        rw [Finset.mem_singleton] at hx; subst hx
        have hvi : v ≠ i := by
          intro hveq; subst hveq
          have h0 := minInternalToll_of_adj hp.1 hxv
          have hopp := minInternalToll_opposite_ge hp hu_ne.symm hc_u h0
          linarith
        obtain ⟨c_v, hc_v, hcv_le⟩ := minInternalToll_snoc hp.1 hu_ne.symm hvi.symm hc_u hxv
        have hvJ : v ∈ J := Finset.mem_erase.2 ⟨hvi, Finset.mem_univ v⟩
        by_cases hle : c_v + p v ≤ t
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hvJ, c_v, hc_v, hle⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨hvJ, c_v, hc_v, by linarith, lt_of_not_ge hle⟩)
      have hdisj : Disjoint (D.outN {u} ∩ Iset t) (Bset t) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨c1, hc1, hle1⟩ := (Finset.mem_filter.1 (Finset.mem_inter.1 hv1).2).2
        obtain ⟨c2, hc2, _, hlt2⟩ := (Finset.mem_filter.1 hv2).2
        rw [hc1] at hc2; injection hc2 with hceq; subst hceq; linarith
      have hsub2 : D.outN {u} ⊆ (D.outN {u} ∩ Iset t) ∪ Bset t := by
        intro v hv
        rcases Finset.mem_union.1 (hout_sub hv) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hv, h1⟩)
        · exact Finset.mem_union_right _ h2
      have hsum_le : wOutDeg D w u ≤ wSet w (D.outN {u} ∩ Iset t) + ∑ j ∈ Bset t, w j := by
        unfold wOutDeg wSet
        calc ∑ j ∈ D.outN {u}, w j
            ≤ ∑ j ∈ (D.outN {u} ∩ Iset t) ∪ Bset t, w j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun j _ _ => hw_nn j
          _ = (∑ j ∈ D.outN {u} ∩ Iset t, w j) + ∑ j ∈ Bset t, w j := Finset.sum_union hdisj
      linarith [hdeg u]
    · -- `Iset t = ∅`: every out-neighbor `v` of `i` has `c_{iv} = 0` and `p v > t`, so `v ∈ Bset t`
      have hIemp : Iset t = ∅ := Finset.not_nonempty_iff_eq_empty.1 hIne
      have hout_sub : D.outN {i} ⊆ Bset t := by
        intro v hv
        rcases D.mem_outN.1 hv with ⟨x, hx, hxv⟩
        rw [Finset.mem_singleton] at hx
        rw [hx] at hxv
        have hvi : v ≠ i := fun h => D.loopless i (h ▸ hxv)
        have h0 := minInternalToll_of_adj hp.1 hxv
        have hvJ : v ∈ J := Finset.mem_erase.2 ⟨hvi, Finset.mem_univ v⟩
        have hnotI : v ∉ Iset t := by rw [hIemp]; simp
        have hgt : t < 0 + p v := by
          by_contra hle; push Not at hle
          exact hnotI (Finset.mem_filter.2 ⟨hvJ, 0, h0, hle⟩)
        exact Finset.mem_filter.2 ⟨hvJ, 0, h0, ht0, hgt⟩
      have hle : wOutDeg D w i ≤ ∑ j ∈ Bset t, w j :=
        Finset.sum_le_sum_of_subset_of_nonneg hout_sub fun j _ _ => hw_nn j
      rw [hIemp, Finset.sum_empty, add_zero]
      linarith [hdeg i]
  -- Build sorted breakpoint list `L` containing `0`, `T`, and all `c_{ij}, c_{ij} + p j ∈ (0, T)`
  let pts : Finset ℝ :=
    {0, T} ∪ J.biUnion fun j =>
      match minInternalToll D p i j with
      | none => ∅
      | some c => (if 0 < c ∧ c < T then {c} else ∅) ∪
          (if 0 < c + p j ∧ c + p j < T then {c + p j} else ∅)
  have h0_pts : (0 : ℝ) ∈ pts := by simp [pts]
  have hT_pts : T ∈ pts := by simp [pts]
  have hpts_bnds : ∀ x ∈ pts, 0 ≤ x ∧ x ≤ T := by
    intro x hx
    simp only [pts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion] at hx
    rcases hx with (rfl | rfl) | ⟨j, _, hj⟩
    · exact ⟨le_rfl, le_of_lt hT_pos⟩
    · exact ⟨le_of_lt hT_pos, le_rfl⟩
    · cases hc : minInternalToll D p i j with
      | none => simp [hc] at hj
      | some c =>
        simp only [hc, Finset.mem_union] at hj
        rcases hj with h1 | h2
        · split_ifs at h1 with h
          · rw [Finset.mem_singleton.1 h1]; exact ⟨le_of_lt h.1, le_of_lt h.2⟩
          · simp at h1
        · split_ifs at h2 with h
          · rw [Finset.mem_singleton.1 h2]; exact ⟨le_of_lt h.1, le_of_lt h.2⟩
          · simp at h2
  let L : List ℝ := pts.sort (· ≤ ·)
  have hL_perm : L.Perm pts.toList := Finset.sort_perm_toList pts (· ≤ ·)
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hL_sorted_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort pts (· ≤ ·)
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ pts := fun x => by
    rw [hL_perm.mem_iff, Finset.mem_toList]
  have hL_len2 : 2 ≤ L.length := by
    rw [hL_perm.length_eq, Finset.length_toList]
    have hsub : ({0, T} : Finset ℝ) ⊆ pts := Finset.subset_union_left
    have hcard2 : ({0, T} : Finset ℝ).card = 2 := Finset.card_pair (ne_of_lt hT_pos)
    exact hcard2 ▸ Finset.card_le_card hsub
  have hL_strict : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a < b → L[a] < L[b] := by
    intro a b ha hb hab
    have hle := List.pairwise_iff_getElem.1 hL_sorted_le a b ha hb hab
    have hne : L[a] ≠ L[b] := fun h => by
      have := (List.Nodup.getElem_inj_iff hL_nodup).1 h
      omega
    exact lt_of_le_of_ne hle hne
  have hL0 : L[0]'(by omega) = 0 := by
    have hmem0 : L[0]'(by omega) ∈ pts := (hL_mem _).1 (List.getElem_mem _)
    have hge0 : (0 : ℝ) ≤ L[0]'(by omega) := (hpts_bnds _ hmem0).1
    have h0in : (0 : ℝ) ∈ L := (hL_mem 0).2 h0_pts
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem h0in
    by_cases hi0 : idx = 0
    · subst hi0; exact hval
    · have hlt := hL_strict 0 idx (by omega) hidx (by omega)
      linarith
  have hLlast : L[L.length - 1]'(by omega) = T := by
    have hmemL : L[L.length - 1]'(by omega) ∈ pts := (hL_mem _).1 (List.getElem_mem _)
    have hleT : L[L.length - 1]'(by omega) ≤ T := (hpts_bnds _ hmemL).2
    have hTin : T ∈ L := (hL_mem T).2 hT_pts
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hTin
    by_cases hil : idx = L.length - 1
    · subst hil; exact hval
    · have hlt := hL_strict idx (L.length - 1) hidx (by omega) (by omega)
      linarith
  have hno_pt_between : ∀ (k : Fin (L.length - 1)) (x : ℝ), x ∈ pts →
      ¬ (L[k.val]'(by omega) < x ∧ x < L[k.val + 1]'(by omega)) := by
    intro k x hx ⟨h1, h2⟩
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem ((hL_mem x).2 hx)
    have hlt1 : k.val < idx := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · linarith
      · linarith [hL_strict idx k.val hidx (by omega) hgt]
    have hlt2 : idx < k.val + 1 := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · linarith
      · linarith [hL_strict (k.val + 1) idx (by omega) hidx hgt]
    omega
  -- Sum the pointwise inequality weighted by `exp(μ * t_{k+1}) - exp(μ * t_k) > 0`
  let g : ℝ → ℝ := fun t => Real.exp (μ * t)
  let Δ : Fin (L.length - 1) → ℝ := fun k => g (L[k.val + 1]'(by omega)) - g (L[k.val]'(by omega))
  have hΔ_pos : ∀ k : Fin (L.length - 1), 0 < Δ k := fun k => by
    dsimp only [Δ, g]
    have hlt := hL_strict k.val (k.val + 1) (by omega) (by omega) (by omega)
    linarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hμ)]
  have hsum_Δ : ∑ k : Fin (L.length - 1), Δ k = Real.exp (μ * T) - 1 := by
    dsimp only [Δ]
    rw [sorted_list_telescoping L g (by omega), hLlast, hL0]
    simp [g]
  have hstep : ∑ k : Fin (L.length - 1), Δ k * δ ≤
      ∑ k : Fin (L.length - 1), Δ k *
        ((∑ j ∈ Bset (L[k.val]'(by omega)), w j) + ∑ j ∈ Iset (L[k.val]'(by omega)), w j * f j) :=
    Finset.sum_le_sum fun k _ => by
      have htk0 : 0 ≤ L[k.val]'(by omega) := (hpts_bnds _ ((hL_mem _).1 (List.getElem_mem _))).1
      have htkT : L[k.val]'(by omega) < T :=
        lt_of_lt_of_eq (hL_strict k.val (L.length - 1) (by omega) (by omega) (by omega)) hLlast
      exact mul_le_mul_of_nonneg_left (hpointwise _ htk0 htkT) (le_of_lt (hΔ_pos k))
  rw [← Finset.sum_mul, hsum_Δ] at hstep
  -- Swap sums on RHS and evaluate each `j ∈ J` by exact clamped telescoping
  have hrhs_eq :
      ∑ k : Fin (L.length - 1), Δ k *
        ((∑ j ∈ Bset (L[k.val]'(by omega)), w j) + ∑ j ∈ Iset (L[k.val]'(by omega)), w j * f j) =
      ∑ j ∈ J, w j * Real.exp (μ * T) *
        match minInternalToll D p i j with
        | none => 0
        | some c => residenceKernel μ (p j) (f j) (T - c) := by
    have hrew : ∀ k : Fin (L.length - 1),
        Δ k * ((∑ j ∈ Bset (L[k.val]'(by omega)), w j) +
          ∑ j ∈ Iset (L[k.val]'(by omega)), w j * f j) =
        ∑ j ∈ J, w j * ((if j ∈ Bset (L[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k +
          f j * ((if j ∈ Iset (L[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k)) := fun k => by
      dsimp only [Bset, Iset]
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, hj, true_and]
      split_ifs <;> ring
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.mul_sum, mul_assoc]
    congr 1
    cases hc : minInternalToll D p i j with
    | none =>
      rw [mul_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h1 : j ∉ Bset (L[k.val]'(by omega)) := by
        simp [Bset, hc]
      have h2 : j ∉ Iset (L[k.val]'(by omega)) := by
        simp [Iset, hc]
      simp [h1, h2]
    | some c =>
      have hc_nn : 0 ≤ c := minInternalToll_nonneg hp.1 hc
      have hpj_nn : 0 ≤ p j := hp.1 j
      set a' : ℝ := min T c
      set b' : ℝ := min T (c + p j)
      have ha'b' : a' ≤ b' := min_le_min_left T (by linarith)
      have ha'0 : 0 ≤ a' := le_min (le_of_lt hT_pos) hc_nn
      have hb'T : b' ≤ T := min_le_left _ _
      have ha'_pts : a' ∈ pts := by
        dsimp only [a']
        by_cases h0c : c = 0
        · rw [h0c, min_eq_right (le_of_lt hT_pos)]; exact h0_pts
        · by_cases hcT : c < T
          · rw [min_eq_right (le_of_lt hcT)]
            have h0lt : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm h0c)
            simp only [pts, Finset.mem_union, Finset.mem_biUnion]
            exact Or.inr ⟨j, hj, by simp [hc, h0lt, hcT]⟩
          · rw [min_eq_left (le_of_not_gt hcT)]; exact hT_pts
      have hb'_pts : b' ∈ pts := by
        dsimp only [b']
        by_cases h0b : c + p j = 0
        · rw [h0b, min_eq_right (le_of_lt hT_pos)]; exact h0_pts
        · by_cases hbT : c + p j < T
          · rw [min_eq_right (le_of_lt hbT)]
            have h0lt : 0 < c + p j := lt_of_le_of_ne (by linarith) (Ne.symm h0b)
            simp only [pts, Finset.mem_union, Finset.mem_biUnion]
            exact Or.inr ⟨j, hj, by simp [hc, h0lt, hbT]⟩
          · rw [min_eq_left (le_of_not_gt hbT)]; exact hT_pts
      have hB_sum : ∑ k : Fin (L.length - 1),
          (if j ∈ Bset (L[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k = g b' - g a' := by
        have hpt : ∀ k : Fin (L.length - 1),
            (if j ∈ Bset (L[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k =
            g (min b' (max a' (L[k.val + 1]'(by omega)))) -
              g (min b' (max a' (L[k.val]'(by omega)))) := fun k => by
          have htkT : L[k.val]'(by omega) < T :=
            lt_of_lt_of_eq (hL_strict k.val (L.length - 1) (by omega) (by omega) (by omega)) hLlast
          have hiff : j ∈ Bset (L[k.val]'(by omega)) ↔
              a' ≤ L[k.val]'(by omega) ∧ L[k.val]'(by omega) < b' := by
            simp only [Bset, Finset.mem_filter, hj, true_and, hc, Option.some.injEq,
              exists_eq_left', a', b', min_le_iff, lt_min_iff]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, htkT, h2⟩
            · rintro ⟨h1 | h1, _, h2⟩
              · linarith
              · exact ⟨h1, h2⟩
          simp only [hiff]
          exact breakpoint_step_clamped ha'b'
            (hL_strict k.val (k.val + 1) (by omega) (by omega) (by omega))
            (hno_pt_between k a' ha'_pts) (hno_pt_between k b' hb'_pts)
        simp_rw [hpt]
        rw [sorted_list_telescoping L (fun t => g (min b' (max a' t))) (by omega), hLlast, hL0]
        rw [max_eq_right (le_trans ha'b' hb'T), min_eq_left hb'T, max_eq_left ha'0, min_eq_right ha'b']
      have hI_sum : ∑ k : Fin (L.length - 1),
          (if j ∈ Iset (L[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k = g T - g b' := by
        have hpt : ∀ k : Fin (L.length - 1),
            (if j ∈ Iset (L[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k =
            g (min T (max b' (L[k.val + 1]'(by omega)))) -
              g (min T (max b' (L[k.val]'(by omega)))) := fun k => by
          have htkT : L[k.val]'(by omega) < T :=
            lt_of_lt_of_eq (hL_strict k.val (L.length - 1) (by omega) (by omega) (by omega)) hLlast
          have hiff : j ∈ Iset (L[k.val]'(by omega)) ↔
              b' ≤ L[k.val]'(by omega) ∧ L[k.val]'(by omega) < T := by
            simp only [Iset, Finset.mem_filter, hj, true_and, hc, Option.some.injEq,
              exists_eq_left', b', min_le_iff]
            constructor
            · intro h1; exact ⟨Or.inr h1, htkT⟩
            · rintro ⟨h1 | h1, _⟩
              · linarith
              · exact h1
          simp only [hiff]
          exact breakpoint_step_clamped hb'T
            (hL_strict k.val (k.val + 1) (by omega) (by omega) (by omega))
            (hno_pt_between k b' hb'_pts) (hno_pt_between k T hT_pts)
        simp_rw [hpt]
        rw [sorted_list_telescoping L (fun t => g (min T (max b' t))) (by omega), hLlast, hL0]
        rw [max_eq_right hb'T, min_self, max_eq_left (le_trans ha'0 ha'b'), min_eq_right hb'T]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hB_sum, hI_sum]
      -- Verify `(g b' - g a') + f j * (g T - g b') = exp(μ T) * residenceKernel μ (p j) (f j) (T - c)`
      dsimp only [g, a', b', residenceKernel]
      split_ifs with h1 h2
      · have hTc : T ≤ c := by linarith
        have hTb : T ≤ c + p j := by linarith
        rw [min_eq_left hTc, min_eq_left hTb]; ring
      · have hcT : c < T := by linarith
        have hTb : T ≤ c + p j := by linarith
        rw [min_eq_right (le_of_lt hcT), min_eq_left hTb]
        have hexp : Real.exp (μ * T) * Real.exp (-μ * (T - c)) = Real.exp (μ * c) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      · have hcT : c < T := by linarith
        have hbT : c + p j < T := by linarith
        rw [min_eq_right (le_of_lt hcT), min_eq_right (le_of_lt hbT)]
        have hexp1 : Real.exp (μ * T) * Real.exp (-μ * (T - c - p j)) = Real.exp (μ * (c + p j)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp2 : Real.exp (μ * T) * (Real.exp (-μ * p j) * Real.exp (-μ * (T - c - p j))) =
            Real.exp (μ * c) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp (μ * (c + p j)) - Real.exp (μ * c) +
              f j * (Real.exp (μ * T) - Real.exp (μ * (c + p j)))
            = f j * Real.exp (μ * T) + (1 - f j) * Real.exp (μ * (c + p j)) - Real.exp (μ * c) := by
              ring
          _ = f j * Real.exp (μ * T) + (1 - f j) * (Real.exp (μ * T) * Real.exp (-μ * (T - c - p j))) -
              Real.exp (μ * T) * (Real.exp (-μ * p j) * Real.exp (-μ * (T - c - p j))) := by
              rw [hexp1, hexp2]
          _ = Real.exp (μ * T) * (f j + (1 - Real.exp (-μ * p j) - f j) * Real.exp (-μ * (T - c - p j))) := by
              ring
  linarith

end ResidenceIntegral

/-! ## Section 3: `1/5` Weighted Price-Variance Inequality with Diagonal Correction (`(P3)`–`(P4)`) -/

section PriceVarianceOneFifth

/-- Price-variance kernel `F(a) = a * (4 + a) / 5 = a - a * (1 - a) / 5`. -/
noncomputable def priceF (a : ℝ) : ℝ := a * (4 + a) / 5

/-- Stopping kernel `K(a) = (1 - a) * (1 + a / 2)`. -/
noncomputable def stopK (a : ℝ) : ℝ := (1 - a) * (1 + a / 2)

/-- Exponential horizon target `E(a) = 1 + K(a)`. -/
noncomputable def expE (a : ℝ) : ℝ := 1 + stopK a

lemma priceF_eq_sub_var (a : ℝ) : priceF a = a - a * (1 - a) / 5 := by
  unfold priceF; ring

lemma priceF_nonneg {a : ℝ} (ha0 : 0 ≤ a) : 0 ≤ priceF a := by
  unfold priceF; nlinarith

lemma priceF_pos {a : ℝ} (ha0 : 0 < a) : 0 < priceF a := by
  unfold priceF; nlinarith

lemma priceF_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : priceF a ≤ 1 := by
  unfold priceF; nlinarith

lemma stopK_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : 0 ≤ stopK a := by
  unfold stopK; nlinarith

lemma stopK_le_one {a : ℝ} (ha0 : 0 ≤ a) (_ha1 : a ≤ 1) : stopK a ≤ 1 := by
  unfold stopK; nlinarith

lemma expE_pos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : 0 < expE a := by
  unfold expE; linarith [stopK_nonneg ha0 ha1]

lemma expE_le_two {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : expE a ≤ 2 := by
  unfold expE; linarith [stopK_le_one ha0 ha1]

private lemma two_lt_exp_four_fifths : (2 : ℝ) < Real.exp (4 / 5 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_four_fifths_mul_sub_one_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Real.exp ((4 / 5 : ℝ) * b) - 1 ≤ (4 / 5 : ℝ) * b + (43 / 100 : ℝ) * b ^ 2 := by
  have hxb_nn : 0 ≤ (4 / 5 : ℝ) * b := by linarith
  have hxb_le1 : |(4 / 5 : ℝ) * b| ≤ 1 := by rw [abs_of_nonneg hxb_nn]; linarith
  have hbd := Real.exp_bound hxb_le1 (n := 4) (by omega)
  rw [abs_of_nonneg hxb_nn] at hbd
  have hupper := (abs_sub_le_iff.1 hbd).1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
    Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.cast_mul, Nat.cast_ofNat] at hupper
  have hb3 : b ^ 3 ≤ b ^ 2 := by nlinarith [sq_nonneg b]
  have hb4 : b ^ 4 ≤ b ^ 2 := by nlinarith [sq_nonneg b]
  nlinarith

private lemma log_one_add_le_pade {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t * (2 + t) / (2 + 2 * t) := by
  let g : ℝ → ℝ := fun u => u * (2 + u) / (2 + 2 * u) - Real.log (1 + u)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (u ^ 2 / (2 * (1 + u) ^ 2)) u := by
    intro u hu
    have hu1 : (0 : ℝ) < 1 + u := by linarith [Set.mem_Ici.1 hu]
    have h2u : 2 + 2 * u ≠ 0 := by linarith
    have hnum : HasDerivAt (fun x : ℝ => x * (2 + x)) (2 + 2 * u) u := by
      have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
      have h2 : HasDerivAt (fun x : ℝ => (2 : ℝ) + x) 1 u := (hasDerivAt_id u).const_add (2 : ℝ)
      convert h1.mul h2 using 1; ring
    have hden : HasDerivAt (fun x : ℝ => (2 : ℝ) + 2 * x) 2 u := by
      have h1 : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      exact h1.const_add (2 : ℝ)
    have hrat : HasDerivAt (fun x : ℝ => x * (2 + x) / (2 + 2 * x))
        (((2 + 2 * u) * (2 + 2 * u) - u * (2 + u) * 2) / (2 + 2 * u) ^ 2) u :=
      hnum.div hden h2u
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) 1 u := (hasDerivAt_id u).const_add (1 : ℝ)
      simpa using h1.log (ne_of_gt hu1)
    convert hrat.sub hlog using 1
    field_simp [hu1.ne', h2u]
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      exact (hderiv u (Set.Ioi_subset_Ici_self hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hdu := (hderiv u (Set.Ioi_subset_Ici_self hu)).deriv
      rw [hdu]
      positivity
  have hge : g 0 ≤ g t := hmono (Set.mem_Ici.2 le_rfl) ht ht
  dsimp only [g] at hge hg0
  linarith

/-- Core two-variable analytic inequality Eq. `(P6)` for `(P5)`. -/
private lemma price_pair_log_bound {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    let L : ℝ → ℝ := fun x => Real.log (expE x) - (4 / 5 : ℝ) * (1 - x)
    expE a * (L a + L b) ≤ priceF b * (stopK a + stopK b) := by
  dsimp only
  let L : ℝ → ℝ := fun x => Real.log (expE x) - (4 / 5 : ℝ) * (1 - x)
  have hEa_pos : 0 < expE a := expE_pos ha0 ha1
  have hEb_pos : 0 < expE b := expE_pos hb0 hb1
  by_cases hb7 : b ≤ 7 / 10
  · -- Branch `b ≤ 7 / 10`: tangent inequalities for `log` at `E(2/3) = 13/9` and `E(0) = 2`
    have hLa : L a ≤ Real.log (13 / 9 : ℝ) - 4 / 15 + 1 / 23400 := by
      have htan : Real.log (expE a) ≤ Real.log (13 / 9 : ℝ) + (expE a / (13 / 9 : ℝ) - 1) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hEa_pos (by norm_num : (0 : ℝ) < 13 / 9))
        rw [Real.log_div hEa_pos.ne' (by norm_num)] at h1
        linarith
      have hpoly : expE a / (13 / 9 : ℝ) - 1 - (4 / 5 : ℝ) * (1 - a) =
          -(4 / 15 : ℝ) + 1 / 23400 - (9 / 26 : ℝ) * (a - 59 / 90) ^ 2 := by
        unfold expE stopK; ring
      dsimp only [L]
      nlinarith [sq_nonneg (a - 59 / 90)]
    have hLb : L b ≤ Real.log 2 - 4 / 5 + (11 / 20 : ℝ) * b - b ^ 2 / 4 := by
      have htan : Real.log (expE b) ≤ Real.log 2 + (expE b / 2 - 1) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hEb_pos (by norm_num : (0 : ℝ) < 2))
        rw [Real.log_div hEb_pos.ne' (by norm_num)] at h1
        linarith
      have hpoly : expE b / 2 - 1 - (4 / 5 : ℝ) * (1 - b) =
          -(4 / 5 : ℝ) + (11 / 20 : ℝ) * b - b ^ 2 / 4 := by
        unfold expE stopK; ring
      dsimp only [L]
      linarith
    have hconst : Real.log (13 / 9 : ℝ) + Real.log 2 ≤ 16 / 15 - 1 / 23400 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      have hexp : (13 / 9 : ℝ) * 2 ≤ Real.exp (16 / 15 - 1 / 23400 : ℝ) := by
        have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 15 - 1 / 23400) 5
        simp [Finset.sum_range_succ, Nat.factorial] at ht
        linarith
      have hlog := Real.log_le_log (by norm_num) hexp
      rwa [Real.log_exp] at hlog
    have hFK_ge : (11 / 20 : ℝ) * b - b ^ 2 / 4 ≤ priceF b * stopK b := by
      have hid : priceF b * stopK b - ((11 / 20 : ℝ) * b - b ^ 2 / 4) =
          b * (1 / 4 + b / 20) * (1 - 2 * b ^ 2) := by
        unfold priceF stopK; ring
      have h1m : 0 ≤ 1 - 2 * b ^ 2 := by nlinarith
      have hnn : 0 ≤ b * (1 / 4 + b / 20) * (1 - 2 * b ^ 2) := by nlinarith
      linarith
    have hsum_L : L a + L b ≤ priceF b * stopK b := by linarith
    have hEaKb : expE a * stopK b ≤ stopK a + stopK b := by
      have hid : stopK a + stopK b - expE a * stopK b = stopK a * (1 - stopK b) := by
        unfold expE; ring
      have hnn : 0 ≤ stopK a * (1 - stopK b) :=
        mul_nonneg (stopK_nonneg ha0 ha1) (by linarith [stopK_le_one hb0 hb1])
      linarith
    calc expE a * (L a + L b) ≤ expE a * (priceF b * stopK b) :=
            mul_le_mul_of_nonneg_left hsum_L (le_of_lt hEa_pos)
      _ = priceF b * (expE a * stopK b) := by ring
      _ ≤ priceF b * (stopK a + stopK b) :=
            mul_le_mul_of_nonneg_left hEaKb (priceF_nonneg hb0)
  · -- Branch `b ≥ 7 / 10`: Padé bound `log(1 + t) ≤ t*(2+t)/(2+2*t)`
    have hb_ge : 7 / 10 ≤ b := le_of_not_ge hb7
    have hEL : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → expE x * L x ≤ (7 / 15 : ℝ) * stopK x := by
      intro x hx0 hx1
      have hKx0 : 0 ≤ stopK x := stopK_nonneg hx0 hx1
      have hEx_pos : 0 < expE x := expE_pos hx0 hx1
      have hlog : Real.log (expE x) ≤ stopK x * (2 + stopK x) / (2 * expE x) := by
        have h := log_one_add_le_pade hKx0
        have he : expE x = 1 + stopK x := rfl
        rw [he]
        have hden : 2 + 2 * stopK x = 2 * (1 + stopK x) := by ring
        rwa [hden] at h
      have hmul : expE x * Real.log (expE x) ≤ stopK x * (2 + stopK x) / 2 := by
        have h := mul_le_mul_of_nonneg_left hlog (le_of_lt hEx_pos)
        have hsimp : expE x * (stopK x * (2 + stopK x) / (2 * expE x)) =
            stopK x * (2 + stopK x) / 2 := by field_simp [hEx_pos.ne']
        linarith
      have h1mx : (2 / 3 : ℝ) * stopK x ≤ 1 - x := by
        unfold stopK; nlinarith
      have hid : stopK x * (2 + stopK x) / 2 - (4 / 5 : ℝ) * ((2 / 3 : ℝ) * stopK x) * expE x =
          (7 / 15 : ℝ) * stopK x - (stopK x) ^ 2 / 30 := by
        unfold expE; ring
      dsimp only [L]
      nlinarith [sq_nonneg (stopK x)]
    have hELa := hEL a ha0 ha1
    have hELb := hEL b hb0 hb1
    have hEb_ge1 : 1 ≤ expE b := by unfold expE; linarith [stopK_nonneg hb0 hb1]
    have hLb_le : L b ≤ (7 / 15 : ℝ) * stopK b := by
      have h1 : expE b * L b ≤ expE b * ((7 / 15 : ℝ) * stopK b) := by
        nlinarith [stopK_nonneg hb0 hb1]
      exact le_of_mul_le_mul_left h1 hEb_pos
    have hFb_ge : (7 / 15 : ℝ) * expE b ≤ priceF b := by
      have hF_mono : (329 / 500 : ℝ) ≤ priceF b := by unfold priceF; nlinarith
      have hE_anti : expE b ≤ 1 + (3 / 10 : ℝ) * (27 / 20 : ℝ) := by unfold expE stopK; nlinarith
      linarith
    have hcomb : expE a * (L a + L b) ≤ (7 / 15 : ℝ) * ((1 + stopK b) * stopK a + stopK b) := by
      have h1 : expE a * L b ≤ (7 / 15 : ℝ) * (expE a * stopK b) := by
        have := mul_le_mul_of_nonneg_left hLb_le (le_of_lt hEa_pos); linarith
      have h2 : expE a * (L a + L b) = expE a * L a + expE a * L b := by ring
      have h3 : stopK a + expE a * stopK b = (1 + stopK b) * stopK a + stopK b := by
        unfold expE; ring
      linarith
    have hfinal : (7 / 15 : ℝ) * ((1 + stopK b) * stopK a + stopK b) ≤
        priceF b * (stopK a + stopK b) := by
      have h1 : (1 + stopK b) * stopK a + stopK b ≤ expE b * (stopK a + stopK b) := by
        unfold expE; nlinarith [stopK_nonneg hb0 hb1]
      have h2 : (7 / 15 : ℝ) * ((1 + stopK b) * stopK a + stopK b) ≤
          ((7 / 15 : ℝ) * expE b) * (stopK a + stopK b) := by linarith
      have h3 : ((7 / 15 : ℝ) * expE b) * (stopK a + stopK b) ≤
          priceF b * (stopK a + stopK b) :=
        mul_le_mul_of_nonneg_right hFb_ge
          (add_nonneg (stopK_nonneg ha0 ha1) (stopK_nonneg hb0 hb1))
      linarith
    change expE a * (L a + L b) ≤ priceF b * (stopK a + stopK b)
    linarith
/-- Pairwise kernel value `P_{ab}(c) = E(a) * U_{b, F(b)}(log E(a) / (4/5) - c)`. -/
private noncomputable def pairKernelVal (a b : ℝ) (c : Option ℝ) : ℝ :=
  match c with
  | none => 0
  | some x => expE a * residenceKernel (4 / 5) b (priceF b) (Real.log (expE a) / (4 / 5) - x)

/-- Pairwise kernel bound Eq. `(P5)` for strictly positive prices `0 < a, b ≤ 1`. -/
private lemma price_pair_claim {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb0 : 0 < b) (hb1 : b ≤ 1) {c_ab c_ba : Option ℝ}
    (hc_ab_nn : ∀ x, c_ab = some x → 0 ≤ x)
    (hc_ba_nn : ∀ y, c_ba = some y → 0 ≤ y)
    (hopp : ∀ x y, c_ab = some x → c_ba = some y → 2 - a - b ≤ x + y) :
    priceF a * pairKernelVal a b c_ab + priceF b * pairKernelVal b a c_ba ≤
      priceF a * priceF b * (stopK a + stopK b) := by
  set μ : ℝ := 4 / 5
  have hμ : 0 < μ := by norm_num [μ]
  set Ta : ℝ := Real.log (expE a) / μ
  set Tb : ℝ := Real.log (expE b) / μ
  have hFa_pos : 0 < priceF a := priceF_pos ha0
  have hFb_pos : 0 < priceF b := priceF_pos hb0
  have hEa_pos : 0 < expE a := expE_pos (le_of_lt ha0) ha1
  have hEb_pos : 0 < expE b := expE_pos (le_of_lt hb0) hb1
  -- Single-direction bound when the opposite direction vanishes: `P_{ij} ≤ F_j * (K_i + K_j)`
  have hsingle : ∀ (x y c : ℝ), 0 < x → x ≤ 1 → 0 < y → y ≤ 1 → 0 ≤ c →
      expE x * residenceKernel μ y (priceF y) (Real.log (expE x) / μ - c) ≤
        priceF y * (stopK x + stopK y) := by
    intro x y c hx0 hx1 hy0 hy1 hc0
    have hEx_pos : 0 < expE x := expE_pos (le_of_lt hx0) hx1
    have hFy_le1 : priceF y ≤ 1 := priceF_le_one (le_of_lt hy0) hy1
    have hFy_nn : 0 ≤ priceF y := priceF_nonneg (le_of_lt hy0)
    have hKy_nn : 0 ≤ stopK y := stopK_nonneg (le_of_lt hy0) hy1
    have hKx_nn : 0 ≤ stopK x := stopK_nonneg (le_of_lt hx0) hx1
    set r : ℝ := Real.log (expE x) / μ - c
    have hexp_r : expE x * Real.exp (-μ * r) = Real.exp (μ * c) := by
      have h1 : Real.exp (μ * (Real.log (expE x) / μ)) = expE x := by
        rw [mul_div_cancel₀ _ hμ.ne', Real.exp_log hEx_pos]
      rw [← h1, ← Real.exp_add]
      congr 1; dsimp only [r]; field_simp [hμ.ne']; ring
    have hexp_c_ge1 : 1 ≤ Real.exp (μ * c) := Real.one_le_exp (mul_nonneg (le_of_lt hμ) hc0)
    -- Bound `(1 - F_y) * (exp(μ * y) - 1) ≤ K_y * F_y`
    have hkey_y : (1 - priceF y) * (Real.exp (μ * y) - 1) ≤ stopK y * priceF y := by
      have he := exp_four_fifths_mul_sub_one_le (le_of_lt hy0) hy1
      have h1mF : 1 - priceF y = (1 - y) * (5 + y) / 5 := by unfold priceF; ring
      have hpoly : (4 + y) * (1 + y / 2) - (5 + y) * (4 / 5 + 43 / 100 * y) =
          y / 20 + 7 / 100 * y ^ 2 := by ring
      have h1mF_nn : 0 ≤ 1 - priceF y := by linarith
      have hstep1 : (1 - priceF y) * (Real.exp (μ * y) - 1) ≤
          (1 - priceF y) * (4 / 5 * y + 43 / 100 * y ^ 2) :=
        mul_le_mul_of_nonneg_left he h1mF_nn
      have hdiff : stopK y * priceF y - (1 - priceF y) * (4 / 5 * y + 43 / 100 * y ^ 2) =
          (1 - y) * y / 5 * ((4 + y) * (1 + y / 2) - (5 + y) * (4 / 5 + 43 / 100 * y)) := by
        unfold stopK priceF; ring
      rw [hpoly] at hdiff
      have hnn : 0 ≤ (1 - y) * y / 5 * (y / 20 + 7 / 100 * y ^ 2) :=
        mul_nonneg (div_nonneg (mul_nonneg (by linarith) (le_of_lt hy0)) (by norm_num)) (by positivity)
      linarith
    have hbracket : (1 - priceF y) * Real.exp (μ * y) - 1 ≤ (1 - priceF y) * (Real.exp (μ * y) - 1) := by
      nlinarith
    unfold residenceKernel
    split_ifs with h1 h2
    · rw [mul_zero]; exact mul_nonneg hFy_nn (add_nonneg hKx_nn hKy_nn)
    · -- `0 < r ≤ y`
      have he_ry : Real.exp (μ * r) ≤ Real.exp (μ * y) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 (le_of_lt hμ))
      have hEx_eq : expE x = Real.exp (μ * c) * Real.exp (μ * r) := by
        have h1' : Real.exp (μ * (Real.log (expE x) / μ)) = expE x := by
          rw [mul_div_cancel₀ _ hμ.ne', Real.exp_log hEx_pos]
        rw [← Real.exp_add, ← h1']
        congr 1; dsimp only [r]; field_simp [hμ.ne']; ring
      have hrew : expE x * (1 - Real.exp (-μ * r)) - stopK x * priceF y =
          priceF y + Real.exp (μ * c) * ((1 - priceF y) * Real.exp (μ * r) - 1) := by
        have hE : expE x = 1 + stopK x := rfl
        have h1' : expE x * Real.exp (-μ * r) = Real.exp (μ * c) := hexp_r
        calc expE x * (1 - Real.exp (-μ * r)) - stopK x * priceF y
            = (1 - priceF y) * expE x - expE x * Real.exp (-μ * r) + priceF y := by rw [hE]; ring
          _ = (1 - priceF y) * (Real.exp (μ * c) * Real.exp (μ * r)) - Real.exp (μ * c) + priceF y := by
              rw [h1', hEx_eq]
          _ = priceF y + Real.exp (μ * c) * ((1 - priceF y) * Real.exp (μ * r) - 1) := by ring
      have hbr_le0 : (1 - priceF y) * Real.exp (μ * r) - 1 ≤ 0 := by
        have h1' : 1 - Real.exp (-μ * y) ≤ priceF y := by
          have h1m : 1 - Real.exp (-μ * y) ≤ μ * y := by linarith [Real.add_one_le_exp (-μ * y)]
          have hμF : μ * y ≤ priceF y := by unfold priceF; dsimp only [μ]; nlinarith
          linarith
        have h2' : (1 - priceF y) * Real.exp (μ * y) ≤ 1 := by
          have hmul := mul_le_mul_of_nonneg_right (show 1 - priceF y ≤ Real.exp (-μ * y) by linarith)
            (le_of_lt (Real.exp_pos (μ * y)))
          have hinv : Real.exp (-μ * y) * Real.exp (μ * y) = 1 := by
            rw [← Real.exp_add]; simp
          linarith
        have h3' : (1 - priceF y) * Real.exp (μ * r) ≤ (1 - priceF y) * Real.exp (μ * y) :=
          mul_le_mul_of_nonneg_left he_ry (by linarith)
        linarith
      have hmul_le : Real.exp (μ * c) * ((1 - priceF y) * Real.exp (μ * r) - 1) ≤
          (1 - priceF y) * Real.exp (μ * r) - 1 := by nlinarith
      have hle2 : priceF y + ((1 - priceF y) * Real.exp (μ * r) - 1) ≤
          (1 - priceF y) * (Real.exp (μ * y) - 1) := by
        have h1' : (1 - priceF y) * Real.exp (μ * r) ≤ (1 - priceF y) * Real.exp (μ * y) :=
          mul_le_mul_of_nonneg_left he_ry (by linarith)
        linarith
      linarith
    · -- `r > y`
      have hexp_ry : expE x * Real.exp (-μ * (r - y)) = Real.exp (μ * c) * Real.exp (μ * y) := by
        have h1' : Real.exp (μ * (Real.log (expE x) / μ)) = expE x := by
          rw [mul_div_cancel₀ _ hμ.ne', Real.exp_log hEx_pos]
        rw [← h1', ← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp only [r]; field_simp [hμ.ne']; ring
      have hexp_rb : expE x * (Real.exp (-μ * y) * Real.exp (-μ * (r - y))) = Real.exp (μ * c) := by
        rw [← mul_assoc, mul_comm (expE x), mul_assoc, hexp_ry, ← mul_assoc, mul_comm (Real.exp (-μ * y)),
          mul_assoc, ← Real.exp_add]
        simp
      have hrew : expE x * (priceF y + (1 - Real.exp (-μ * y) - priceF y) * Real.exp (-μ * (r - y))) -
          stopK x * priceF y =
          priceF y + Real.exp (μ * c) * ((1 - priceF y) * Real.exp (μ * y) - 1) := by
        have hE : expE x = 1 + stopK x := rfl
        calc expE x * (priceF y + (1 - Real.exp (-μ * y) - priceF y) * Real.exp (-μ * (r - y))) -
              stopK x * priceF y
            = (expE x - stopK x) * priceF y +
              (1 - priceF y) * (expE x * Real.exp (-μ * (r - y))) -
              expE x * (Real.exp (-μ * y) * Real.exp (-μ * (r - y))) := by ring
          _ = priceF y + (1 - priceF y) * (Real.exp (μ * c) * Real.exp (μ * y)) - Real.exp (μ * c) := by
              rw [hexp_ry, hexp_rb, hE]; ring
          _ = priceF y + Real.exp (μ * c) * ((1 - priceF y) * Real.exp (μ * y) - 1) := by ring
      have hbr_le0 : (1 - priceF y) * Real.exp (μ * y) - 1 ≤ 0 := by
        have h1' : 1 - Real.exp (-μ * y) ≤ priceF y := by
          have h1m : 1 - Real.exp (-μ * y) ≤ μ * y := by linarith [Real.add_one_le_exp (-μ * y)]
          have hμF : μ * y ≤ priceF y := by unfold priceF; dsimp only [μ]; nlinarith
          linarith
        have hmul := mul_le_mul_of_nonneg_right (show 1 - priceF y ≤ Real.exp (-μ * y) by linarith)
          (le_of_lt (Real.exp_pos (μ * y)))
        have hinv : Real.exp (-μ * y) * Real.exp (μ * y) = 1 := by rw [← Real.exp_add]; simp
        linarith
      have hmul_le : Real.exp (μ * c) * ((1 - priceF y) * Real.exp (μ * y) - 1) ≤
          (1 - priceF y) * Real.exp (μ * y) - 1 := by nlinarith
      have hle2 : priceF y + ((1 - priceF y) * Real.exp (μ * y) - 1) =
          (1 - priceF y) * (Real.exp (μ * y) - 1) := by ring
      linarith
  -- Case split on `(c_ab, c_ba)`
  cases c_ab with
  | none =>
    cases c_ba with
    | none =>
      simp only [pairKernelVal, mul_zero, add_zero]
      exact mul_nonneg (mul_nonneg (le_of_lt hFa_pos) (le_of_lt hFb_pos))
        (add_nonneg (stopK_nonneg (le_of_lt ha0) ha1) (stopK_nonneg (le_of_lt hb0) hb1))
    | some c2 =>
      simp only [pairKernelVal, mul_zero, zero_add]
      have h := hsingle b a c2 hb0 hb1 ha0 ha1 (hc_ba_nn c2 rfl)
      have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hFb_pos)
      dsimp only [μ] at hmul
      linarith
  | some c1 =>
    cases c_ba with
    | none =>
      simp only [pairKernelVal, mul_zero, add_zero]
      have h := hsingle a b c1 ha0 ha1 hb0 hb1 (hc_ab_nn c1 rfl)
      have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hFa_pos)
      dsimp only [μ] at hmul
      linarith
    | some c2 =>
      simp only [pairKernelVal]
      set r : ℝ := Ta - c1
      set s : ℝ := Tb - c2
      by_cases hr : r ≤ 0
      · have hU0 : residenceKernel μ b (priceF b) r = 0 := by unfold residenceKernel; simp [hr]
        change priceF a * (expE a * residenceKernel μ b (priceF b) r) +
            priceF b * (expE b * residenceKernel μ a (priceF a) s) ≤ _
        rw [hU0, mul_zero, mul_zero, zero_add]
        have h := hsingle b a c2 hb0 hb1 ha0 ha1 (hc_ba_nn c2 rfl)
        have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hFb_pos)
        linarith
      · by_cases hs : s ≤ 0
        · have hU0 : residenceKernel μ a (priceF a) s = 0 := by unfold residenceKernel; simp [hs]
          change priceF a * (expE a * residenceKernel μ b (priceF b) r) +
              priceF b * (expE b * residenceKernel μ a (priceF a) s) ≤ _
          rw [hU0, mul_zero, mul_zero, add_zero]
          have h := hsingle a b c1 ha0 ha1 hb0 hb1 (hc_ab_nn c1 rfl)
          have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hFa_pos)
          linarith
        · have hr_pos : 0 < r := lt_of_not_ge hr
          have hs_pos : 0 < s := lt_of_not_ge hs
          have hUab : residenceKernel μ b (priceF b) r ≤ μ * r :=
            residenceKernel_le_mul hμ (le_of_lt hb0) (priceF_le_one (le_of_lt hb0) hb1) (le_of_lt hr_pos)
          have hUba : residenceKernel μ a (priceF a) s ≤ μ * s :=
            residenceKernel_le_mul hμ (le_of_lt ha0) (priceF_le_one (le_of_lt ha0) ha1) (le_of_lt hs_pos)
          let L : ℝ → ℝ := fun x => Real.log (expE x) - μ * (1 - x)
          have hsum_rs : μ * (r + s) ≤ L a + L b := by
            have h1 := hopp c1 c2 rfl rfl
            have hμTa : μ * Ta = Real.log (expE a) := mul_div_cancel₀ _ hμ.ne'
            have hμTb : μ * Tb = Real.log (expE b) := mul_div_cancel₀ _ hμ.ne'
            dsimp only [r, s, L]
            have hrew : μ * (Ta - c1 + (Tb - c2)) = μ * Ta + μ * Tb - μ * (c1 + c2) := by ring
            rw [hrew, hμTa, hμTb]
            nlinarith
          change priceF a * (expE a * residenceKernel μ b (priceF b) r) +
              priceF b * (expE b * residenceKernel μ a (priceF a) s) ≤ _
          have hstep1 :
              priceF a * (expE a * residenceKernel μ b (priceF b) r) +
                priceF b * (expE b * residenceKernel μ a (priceF a) s) ≤
              priceF a * expE a * (μ * r) + priceF b * expE b * (μ * s) := by
            have h1 := mul_le_mul_of_nonneg_left hUab (mul_nonneg (le_of_lt hFa_pos) (le_of_lt hEa_pos))
            have h2 := mul_le_mul_of_nonneg_left hUba (mul_nonneg (le_of_lt hFb_pos) (le_of_lt hEb_pos))
            linarith
          rcases le_total (priceF a * expE a) (priceF b * expE b) with hmax | hmax
          · have h2 : priceF a * expE a * (μ * r) + priceF b * expE b * (μ * s) ≤
                priceF b * expE b * (μ * (r + s)) := by
              have : priceF a * expE a * (μ * r) ≤ priceF b * expE b * (μ * r) :=
                mul_le_mul_of_nonneg_right hmax (mul_nonneg (le_of_lt hμ) (le_of_lt hr_pos))
              linarith
            have h3 : priceF b * expE b * (μ * (r + s)) ≤ priceF b * (expE b * (L b + L a)) := by
              have := mul_le_mul_of_nonneg_left hsum_rs (mul_nonneg (le_of_lt hFb_pos) (le_of_lt hEb_pos))
              linarith
            have h4 := price_pair_log_bound (le_of_lt hb0) hb1 (le_of_lt ha0) ha1
            have h5 := mul_le_mul_of_nonneg_left h4 (le_of_lt hFb_pos)
            have h6 : priceF b * (priceF a * (stopK b + stopK a)) =
                priceF a * priceF b * (stopK a + stopK b) := by ring
            dsimp only [L, μ] at hstep1 h2 h3 h5
            linarith
          · have h2 : priceF a * expE a * (μ * r) + priceF b * expE b * (μ * s) ≤
                priceF a * expE a * (μ * (r + s)) := by
              have : priceF b * expE b * (μ * s) ≤ priceF a * expE a * (μ * s) :=
                mul_le_mul_of_nonneg_right hmax (mul_nonneg (le_of_lt hμ) (le_of_lt hs_pos))
              linarith
            have h3 : priceF a * expE a * (μ * (r + s)) ≤ priceF a * (expE a * (L a + L b)) := by
              have := mul_le_mul_of_nonneg_left hsum_rs (mul_nonneg (le_of_lt hFa_pos) (le_of_lt hEa_pos))
              linarith
            have h4 := price_pair_log_bound (le_of_lt ha0) ha1 (le_of_lt hb0) hb1
            have h5 := mul_le_mul_of_nonneg_left h4 (le_of_lt hFa_pos)
            have h6 : priceF a * (priceF b * (stopK a + stopK b)) =
                priceF a * priceF b * (stopK a + stopK b) := by ring
            dsimp only [L, μ] at hstep1 h2 h3 h5
            linarith

/-- Helper: transporting `HasCycleTollGe` along an injective homomorphism (in particular induced
subdigraphs and equivalences). -/
private lemma hasCycleTollGe_pullback {V W : Type*} {D : Digraph V} {D' : Digraph W}
    (f : W → V) (hf_inj : Function.Injective f)
    (hf_adj : ∀ a b : W, D'.adj a b → D.adj (f a) (f b))
    {p : V → ℝ} {G : ℝ} (hp : HasCycleTollGe D p G) :
    HasCycleTollGe D' (fun a => p (f a)) G := by
  refine ⟨fun a => hp.1 (f a), fun c hc => ?_⟩
  rcases hc with ⟨hne, hnd, hw, hclose⟩
  have hne' : c.map f ≠ [] := by simpa using hne
  have hnd' : (c.map f).Nodup := hnd.map hf_inj
  have hw' : IsWalk D (c.map f) := by
    clear hne hnd hclose hne' hnd'
    induction c with
    | nil => trivial
    | cons a t ih =>
      cases t with
      | nil => trivial
      | cons b r => exact ⟨hf_adj a b hw.1, ih hw.2⟩
  have hclose' : D.adj ((c.map f).getLast hne') ((c.map f).head hne') := by
    rw [List.getLast_map, List.head_map]
    exact hf_adj _ _ hclose
  have hge := hp.2 (c.map f) ⟨hne', hnd', hw', hclose'⟩
  simpa [List.map_map, Function.comp_def] using hge

/-- Induced subdigraph on `Fin S.card` via an equivalence `e : Fin S.card ≃ {v : V // v ∈ S}`. -/
private def inducedFinDigraph {V : Type*} (D : Digraph V) (S : Finset V)
    (e : Fin S.card ≃ {v : V // v ∈ S}) : Digraph (Fin S.card) where
  adj a b := D.adj (e a).1 (e b).1
  loopless a := D.loopless (e a).1

private lemma wOutDeg_inducedFinDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (w : V → ℝ) (S : Finset V) (e : Fin S.card ≃ {v : V // v ∈ S})
    (a : Fin S.card) :
    wOutDeg (inducedFinDigraph D S e) (fun k => w (e k).1) a =
      wSet w (D.outN {(e a).1} ∩ S) := by
  unfold wOutDeg wSet
  refine Finset.sum_bij (fun k _ => (e k).1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Digraph.mem_outN] at hk
    rcases hk with ⟨x, hx, hxk⟩
    rw [Finset.mem_singleton] at hx; rw [hx] at hxk
    exact Finset.mem_inter.2
      ⟨(D.mem_outN).2 ⟨(e a).1, Finset.mem_singleton_self _, hxk⟩, (e k).2⟩
  · intro k₁ _ k₂ _ h; exact e.injective (Subtype.ext h)
  · intro v hv
    rcases Finset.mem_inter.1 hv with ⟨hvout, hvS⟩
    rcases (D.mem_outN).1 hvout with ⟨x, hx, hxv⟩
    rw [Finset.mem_singleton] at hx; subst hx
    refine ⟨e.symm ⟨v, hvS⟩, ?_, by simp⟩
    refine ((inducedFinDigraph D S e).mem_outN).2 ⟨a, Finset.mem_singleton_self a, ?_⟩
    simpa [inducedFinDigraph] using hxv
  · intro k _; rfl

/-- Core inductive theorem `(P3)` & `(P4)` for strictly positive weights and strictly positive prices. -/
private theorem variable_price_variance_one_fifth_pos_fin :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (D : Digraph (Fin n)) (w z : Fin n → ℝ) (δ : ℝ),
      (∀ i, 0 < w i) → (∀ i, 0 < z i ∧ z i ≤ 1) → IsFeasibleCyclePrice D z →
      (∀ i, δ ≤ wOutDeg D w i) →
      let Y : ℝ := ∑ i : Fin n, w i * priceF (z i)
      let Z : ℝ := ∑ i : Fin n, w i * priceF (z i) * stopK (z i)
      (∑ i : Fin n, (w i) ^ 2 * (priceF (z i)) ^ 2 * stopK (z i) ≤ (Y - δ) * Z) ∧
      (δ ≤ Y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1 D w z δ hw_pos hz_bnds hz_feas hdeg
    dsimp only
    let Y : ℝ := ∑ i : Fin n, w i * priceF (z i)
    let Z : ℝ := ∑ i : Fin n, w i * priceF (z i) * stopK (z i)
    set μ : ℝ := 4 / 5
    have hμ : 0 < μ := by norm_num [μ]
    let T : Fin n → ℝ := fun i => Real.log (expE (z i)) / μ
    let P : Fin n → Fin n → ℝ := fun i j => pairKernelVal (z i) (z j) (minInternalToll D z i j)
    -- Apply `variable_residence_integral_bound` at each root `i : Fin n`
    have hroot : ∀ i : Fin n, stopK (z i) * δ ≤ ∑ j ∈ Finset.univ.erase i, w j * P i j := by
      intro i
      have hTi0 : 0 ≤ T i := by
        dsimp only [T]
        have h1 : 1 ≤ expE (z i) := by
          unfold expE; linarith [stopK_nonneg (le_of_lt (hz_bnds i).1) (hz_bnds i).2]
        exact div_nonneg (Real.log_nonneg h1) (le_of_lt hμ)
      have hTi2 : z i + T i < 2 := by
        have h1 : expE (z i) < Real.exp (μ * (2 - z i)) :=
          lt_of_le_of_lt (expE_le_two (le_of_lt (hz_bnds i).1) (hz_bnds i).2)
            (lt_of_lt_of_le two_lt_exp_four_fifths
              (Real.exp_le_exp.mpr (by dsimp only [μ]; linarith [(hz_bnds i).2])))
        have h2 : Real.log (expE (z i)) < μ * (2 - z i) := by
          have := Real.log_lt_log (expE_pos (le_of_lt (hz_bnds i).1) (hz_bnds i).2) h1
          rwa [Real.log_exp] at this
        have h3 : T i < 2 - z i := (div_lt_iff₀' hμ).2 h2
        linarith
      have hind : ∀ S : Finset (Fin n), S.Nonempty → i ∉ S →
          ∃ u ∈ S, wSet w (D.outN {u} ∩ S) ≤ ∑ j ∈ S, w j * priceF (z j) := by
        intro S hSne hiS
        have hScard_pos : 1 ≤ S.card := Finset.one_le_card.mpr hSne
        have hScard_lt : S.card < n := by
          have hsub : S ⊂ Finset.univ :=
            Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ S, fun h => hiS (h ▸ Finset.mem_univ i)⟩
          simpa using Finset.card_lt_card hsub
        let e : Fin S.card ≃ {v : Fin n // v ∈ S} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
        let D' := inducedFinDigraph D S e
        let w' : Fin S.card → ℝ := fun k => w (e k).1
        let z' : Fin S.card → ℝ := fun k => z (e k).1
        have hne_fin : (Finset.univ : Finset (Fin S.card)).Nonempty :=
          Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (by omega))
        obtain ⟨k₀, _, hk₀_min⟩ := Finset.univ.exists_min_image (wOutDeg D' w') hne_fin
        have hz'_feas : IsFeasibleCyclePrice D' z' :=
          hasCycleTollGe_pullback (fun k => (e k).1)
            (fun a b h => e.injective (Subtype.ext h)) (fun _ _ hadj => hadj) hz_feas
        have hih := (ih S.card hScard_lt hScard_pos D' w' z' (wOutDeg D' w' k₀)
          (fun k => hw_pos (e k).1) (fun k => hz_bnds (e k).1) hz'_feas
          (fun k => hk₀_min k (Finset.mem_univ k))).2
        have hsum_eq : ∑ k : Fin S.card, w' k * priceF (z' k) = ∑ j ∈ S, w j * priceF (z j) := by
          rw [Equiv.sum_comp e (fun v : {v : Fin n // v ∈ S} => w v.1 * priceF (z v.1)),
            Finset.univ_eq_attach, Finset.sum_attach S (fun j => w j * priceF (z j))]
        refine ⟨(e k₀).1, (e k₀).2, ?_⟩
        rw [← wOutDeg_inducedFinDigraph D w S e k₀, ← hsum_eq]
        exact hih
      have hres := variable_residence_integral_bound D (fun v => le_of_lt (hw_pos v)) hz_feas
        (fun v => priceF_nonneg (le_of_lt (hz_bnds v).1))
        (fun v => priceF_le_one (le_of_lt (hz_bnds v).1) (hz_bnds v).2)
        hdeg i hTi0 hTi2 hμ hind
      have hexpT : Real.exp (μ * T i) = expE (z i) := by
        dsimp only [T]
        rw [mul_div_cancel₀ _ hμ.ne', Real.exp_log (expE_pos (le_of_lt (hz_bnds i).1) (hz_bnds i).2)]
      have hEsub1 : expE (z i) - 1 = stopK (z i) := by unfold expE; ring
      rw [hexpT, hEsub1] at hres
      have hrhs : ∑ j ∈ Finset.univ.erase i, w j * expE (z i) *
          (match minInternalToll D z i j with
            | none => 0
            | some c => residenceKernel μ (z j) (priceF (z j)) (T i - c)) =
          ∑ j ∈ Finset.univ.erase i, w j * P i j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [P, pairKernelVal, T, μ]
        cases minInternalToll D z i j <;> ring
      linarith
    -- Weighted sum over all `i` and unordered pair grouping via `price_pair_claim`
    have hdiag : ∑ i : Fin n, (w i) ^ 2 * (priceF (z i)) ^ 2 * stopK (z i) ≤ (Y - δ) * Z := by
      have hsum1 : δ * Z ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j * priceF (z i) * P i j := by
        have hZ : δ * Z = ∑ i : Fin n, (w i * priceF (z i)) * (stopK (z i) * δ) := by
          dsimp only [Z]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hZ]
        calc ∑ i : Fin n, (w i * priceF (z i)) * (stopK (z i) * δ)
            ≤ ∑ i : Fin n, (w i * priceF (z i)) * ∑ j ∈ Finset.univ.erase i, w j * P i j :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hroot i)
                  (mul_nonneg (le_of_lt (hw_pos i)) (priceF_nonneg (le_of_lt (hz_bnds i).1)))
          _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j * priceF (z i) * P i j :=
              Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hsym : ∀ f : Fin n → Fin n → ℝ,
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f j i := by
        intro f
        have hrew : ∀ g : Fin n → Fin n → ℝ,
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j =
            ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else g i j := fun g =>
          Finset.sum_congr rfl fun i _ => by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
            simp only [↓reduceIte, add_zero]
            exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.1 hj).1]
        rw [hrew f, hrew (fun i j => f j i), Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          by_cases h : i = j <;> simp [h, eq_comm]
      have h2sum : 2 * (δ * Z) ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            w i * w j * (priceF (z i) * P i j + priceF (z j) * P j i) := by
        have hpair_eq :
            2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j * priceF (z i) * P i j =
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              w i * w j * (priceF (z i) * P i j + priceF (z j) * P j i) := by
          have h1 := hsym (fun i j => w i * w j * priceF (z i) * P i j)
          calc 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j * priceF (z i) * P i j
              = (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j * priceF (z i) * P i j) +
                (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w j * w i * priceF (z j) * P j i) := by
                  rw [← h1]; ring
            _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                  w i * w j * (priceF (z i) * P i j + priceF (z j) * P j i) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hpair_ub :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            w i * w j * (priceF (z i) * P i j + priceF (z j) * P j i) ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            w i * w j * (priceF (z i) * priceF (z j) * (stopK (z i) + stopK (z j))) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        have hji : i ≠ j := (Finset.mem_erase.1 hj).1.symm
        have hpc := price_pair_claim (hz_bnds i).1 (hz_bnds i).2 (hz_bnds j).1 (hz_bnds j).2
          (c_ab := minInternalToll D z i j) (c_ba := minInternalToll D z j i)
          (fun x hx => minInternalToll_nonneg hz_feas.1 hx)
          (fun y hy => minInternalToll_nonneg hz_feas.1 hy)
          (fun x y hx hy => minInternalToll_opposite_ge hz_feas hji hx hy)
        exact mul_le_mul_of_nonneg_left hpc
          (mul_nonneg (le_of_lt (hw_pos i)) (le_of_lt (hw_pos j)))
      have hrhs_id :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            w i * w j * (priceF (z i) * priceF (z j) * (stopK (z i) + stopK (z j))) =
          2 * (Y * Z - ∑ i : Fin n, (w i) ^ 2 * (priceF (z i)) ^ 2 * stopK (z i)) := by
        have hfull : ∀ i : Fin n,
            ∑ j ∈ Finset.univ.erase i,
              w i * w j * (priceF (z i) * priceF (z j) * (stopK (z i) + stopK (z j))) =
            (∑ j : Fin n, w i * w j * (priceF (z i) * priceF (z j) * (stopK (z i) + stopK (z j)))) -
              2 * ((w i) ^ 2 * (priceF (z i)) ^ 2 * stopK (z i)) := fun i => by
          have h := Finset.sum_erase_add Finset.univ
            (fun j => w i * w j * (priceF (z i) * priceF (z j) * (stopK (z i) + stopK (z j))))
            (Finset.mem_univ i)
          have hdiag_i : w i * w i * (priceF (z i) * priceF (z i) * (stopK (z i) + stopK (z i))) =
              2 * ((w i) ^ 2 * (priceF (z i)) ^ 2 * stopK (z i)) := by ring
          linarith
        simp_rw [hfull, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hprod : ∑ i : Fin n, ∑ j : Fin n,
            w i * w j * (priceF (z i) * priceF (z j) * (stopK (z i) + stopK (z j))) = 2 * (Y * Z) := by
          have hsplit : ∀ i j : Fin n,
              w i * w j * (priceF (z i) * priceF (z j) * (stopK (z i) + stopK (z j))) =
              (w i * priceF (z i) * stopK (z i)) * (w j * priceF (z j)) +
              (w i * priceF (z i)) * (w j * priceF (z j) * stopK (z j)) := fun _ _ => by ring
          simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          change Z * Y + Y * Z = 2 * (Y * Z)
          ring
        rw [hprod]; ring
      linarith
    -- Deduce `δ ≤ Y` from `hdiag` (handling `Z = 0` separately)
    have hY : δ ≤ Y := by
      have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (le_of_lt (hw_pos i)) (priceF_nonneg (le_of_lt (hz_bnds i).1)))
          (stopK_nonneg (le_of_lt (hz_bnds i).1) (hz_bnds i).2)
      rcases eq_or_lt_of_le hZ_nn with hZ0 | hZ_pos
      · have hall1 : ∀ i : Fin n, z i = 1 := fun i => by
          have hterm0 : w i * priceF (z i) * stopK (z i) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
              mul_nonneg (mul_nonneg (le_of_lt (hw_pos j)) (priceF_nonneg (le_of_lt (hz_bnds j).1)))
                (stopK_nonneg (le_of_lt (hz_bnds j).1) (hz_bnds j).2)).1 hZ0.symm i (Finset.mem_univ i)
          have hK0 : stopK (z i) = 0 := by
            have hpos : 0 < w i * priceF (z i) := mul_pos (hw_pos i) (priceF_pos (hz_bnds i).1)
            rcases mul_eq_zero.1 hterm0 with h | h
            · linarith
            · exact h
          unfold stopK at hK0
          rcases mul_eq_zero.1 hK0 with h1 | h2
          · linarith
          · linarith [(hz_bnds i).1]
        have hY_tot : Y = ∑ i : Fin n, w i := by
          dsimp only [Y]
          refine Finset.sum_congr rfl fun i _ => by rw [hall1 i]; unfold priceF; ring
        let i₀ : Fin n := ⟨0, by omega⟩
        have hle : wOutDeg D w i₀ ≤ ∑ i : Fin n, w i := by
          unfold wOutDeg wSet
          exact Finset.sum_le_univ_sum_of_nonneg fun i => le_of_lt (hw_pos i)
        linarith [hdeg i₀]
      · have hdiag_nn : 0 ≤ ∑ i : Fin n, (w i) ^ 2 * (priceF (z i)) ^ 2 * stopK (z i) :=
          Finset.sum_nonneg fun i _ =>
            mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (stopK_nonneg (le_of_lt (hz_bnds i).1) (hz_bnds i).2)
        have hprod_nn : 0 ≤ (Y - δ) * Z := le_trans hdiag_nn hdiag
        have hsub_nn : 0 ≤ Y - δ := nonneg_of_mul_nonneg_left hprod_nn hZ_pos
        linarith
    exact ⟨hdiag, hY⟩

/-- **1/5 Weighted Price-Variance Inequality with Diagonal Correction (Eqs. `(P3)` & `(P4)`):**
For EVERY finite loopless digraph `D`, nonnegative weights `w ≥ 0` with `W = ∑ w i > 0`, lower
out-degree floor `δ` (`∀ i, 0 < w i → δ ≤ wOutDeg D w i`), and vertex prices `0 ≤ z i ≤ 1`
summing to at least `2` on every directed cycle (`IsFeasibleCyclePrice D z`), setting
`Y = ∑ i, w i * (z i - z i * (1 - z i) / 5)` and
`Z = ∑ i, w i * (z i - z i * (1 - z i) / 5) * ((1 - z i) * (1 + z i / 2))`:
1. `(Y - δ) * Z ≥ ∑ i, (w i)^2 * (z i - z i * (1 - z i) / 5)^2 * ((1 - z i) * (1 + z i / 2))`;
2. `δ ≤ ∑ i, w i * (z i - z i * (1 - z i) / 5)` (a `20×` sharpening of `CyclePacking`'s `1/100`). -/
theorem variable_price_variance_one_fifth [Fintype V] [DecidableEq V]
    (D : Digraph V) {w z : V → ℝ} {δ : ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hW_pos : 0 < ∑ i : V, w i)
    (hz_bnds : ∀ i, 0 ≤ z i ∧ z i ≤ 1) (hz_feas : IsFeasibleCyclePrice D z)
    (hdeg : ∀ i, 0 < w i → δ ≤ wOutDeg D w i) :
    let Y : ℝ := ∑ i : V, w i * (z i - z i * (1 - z i) / 5)
    let Z : ℝ := ∑ i : V, w i * (z i - z i * (1 - z i) / 5) * ((1 - z i) * (1 + z i / 2))
    (∑ i : V, (w i) ^ 2 * (z i - z i * (1 - z i) / 5) ^ 2 * ((1 - z i) * (1 + z i / 2)) ≤
      (Y - δ) * Z) ∧
    (δ ≤ Y) := by
  dsimp only
  -- Restrict to positive weight support `S = {i | 0 < w i}`
  let S : Finset V := Finset.univ.filter fun i => 0 < w i
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ i : V, w i = 0 := fun i => by
      have hnot : ¬ (0 < w i) := fun hpos => by
        have : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hpos⟩
        rw [hemp] at this; exact Finset.notMem_empty i this
      linarith [hw_nn i]
    have hsum0 : ∑ i : V, w i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
    linarith
  have hScard_pos : 1 ≤ S.card := Finset.one_le_card.mpr hSne
  let e : Fin S.card ≃ {v : V // v ∈ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let D' := inducedFinDigraph D S e
  let w' : Fin S.card → ℝ := fun k => w (e k).1
  let z' : Fin S.card → ℝ := fun k => z (e k).1
  have hw'_pos : ∀ k, 0 < w' k := fun k => (Finset.mem_filter.1 (e k).2).2
  have hz'_bnds : ∀ k, 0 ≤ z' k ∧ z' k ≤ 1 := fun k => hz_bnds (e k).1
  have hz'_feas : IsFeasibleCyclePrice D' z' :=
    hasCycleTollGe_pullback (fun k => (e k).1)
      (fun a b h => e.injective (Subtype.ext h)) (fun _ _ hadj => hadj) hz_feas
  have hdeg' : ∀ k, δ ≤ wOutDeg D' w' k := fun k => by
    rw [wOutDeg_inducedFinDigraph]
    have hEq : wSet w (D.outN {(e k).1} ∩ S) = wOutDeg D w (e k).1 := by
      unfold wSet wOutDeg
      refine Finset.sum_subset Finset.inter_subset_left fun v hvout hvnot => ?_
      have hvnotS : v ∉ S := fun hvS => hvnot (Finset.mem_inter.2 ⟨hvout, hvS⟩)
      have hle0 : ¬ (0 < w v) := fun hpos => hvnotS (Finset.mem_filter.2 ⟨Finset.mem_univ v, hpos⟩)
      linarith [hw_nn v]
    rw [hEq]
    exact hdeg (e k).1 (hw'_pos k)
  -- Express sums on `V` via `Fin S.card` (zero-weight vertices drop out)
  have hsum_restrict : ∀ g : V → ℝ, (∀ v, w v = 0 → g v = 0) →
      ∑ v : V, g v = ∑ k : Fin S.card, g (e k).1 := by
    intro g hg0
    rw [Equiv.sum_comp e (fun v : {v : V // v ∈ S} => g v.1), Finset.univ_eq_attach,
      Finset.sum_attach S g]
    exact (Finset.sum_subset (Finset.subset_univ S) fun v _ hvnot => by
      have hle0 : ¬ (0 < w v) := fun hpos => hvnot (Finset.mem_filter.2 ⟨Finset.mem_univ v, hpos⟩)
      exact hg0 v (by linarith [hw_nn v])).symm
  have hY_eq : ∑ i : V, w i * (z i - z i * (1 - z i) / 5) = ∑ k : Fin S.card, w' k * priceF (z' k) := by
    rw [hsum_restrict _ (fun v hv => by rw [hv, zero_mul])]
    exact Finset.sum_congr rfl fun k _ => by rw [priceF_eq_sub_var]
  have hZ_eq : ∑ i : V, w i * (z i - z i * (1 - z i) / 5) * ((1 - z i) * (1 + z i / 2)) =
      ∑ k : Fin S.card, w' k * priceF (z' k) * stopK (z' k) := by
    rw [hsum_restrict _ (fun v hv => by rw [hv, zero_mul, zero_mul])]
    exact Finset.sum_congr rfl fun k _ => by rw [priceF_eq_sub_var]; rfl
  have hD_eq : ∑ i : V, (w i) ^ 2 * (z i - z i * (1 - z i) / 5) ^ 2 * ((1 - z i) * (1 + z i / 2)) =
      ∑ k : Fin S.card, (w' k) ^ 2 * (priceF (z' k)) ^ 2 * stopK (z' k) := by
    rw [hsum_restrict _ (fun v hv => by rw [hv]; ring)]
    exact Finset.sum_congr rfl fun k _ => by rw [priceF_eq_sub_var]; rfl
  rw [hY_eq, hZ_eq, hD_eq]
  -- Perturb zero prices by `ε ∈ (0, 1]` and take `ε → 0⁺` via elementary polynomial bounds
  let Yf : (Fin S.card → ℝ) → ℝ := fun u => ∑ k, w' k * priceF (u k)
  let Zf : (Fin S.card → ℝ) → ℝ := fun u => ∑ k, w' k * priceF (u k) * stopK (u k)
  let Df : (Fin S.card → ℝ) → ℝ := fun u => ∑ k, (w' k) ^ 2 * (priceF (u k)) ^ 2 * stopK (u k)
  have hpert : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let zε : Fin S.card → ℝ := fun k => max (z' k) ε
      Df zε ≤ (Yf zε - δ) * Zf zε ∧ δ ≤ Yf zε := by
    intro ε hε0 hε1 zε
    have hzε_bnds : ∀ k, 0 < zε k ∧ zε k ≤ 1 := fun k =>
      ⟨lt_of_lt_of_le hε0 (le_max_right _ _), max_le (hz'_bnds k).2 hε1⟩
    have hzε_feas : IsFeasibleCyclePrice D' zε := by
      refine ⟨fun k => le_of_lt (hzε_bnds k).1, fun c hc => ?_⟩
      have hge := hz'_feas.2 c hc
      have hle : (c.map z').sum ≤ (c.map zε).sum := by
        clear hge hc
        induction c with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          linarith [le_max_left (z' a) ε]
      linarith
    exact variable_price_variance_one_fifth_pos_fin S.card hScard_pos D' w' zε δ
      hw'_pos hzε_bnds hzε_feas hdeg'
  -- Lipschitz bounds for `priceF` and `stopK` on `[0, 1]`
  have hF_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → |priceF a - priceF b| ≤ 2 * |a - b| := by
    intro a b ha0 ha1 hb0 hb1
    have hid : priceF a - priceF b = (a - b) * (4 + a + b) / 5 := by unfold priceF; ring
    rw [hid, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
      abs_of_nonneg (by linarith : 0 ≤ 4 + a + b)]
    have h4 : 4 + a + b ≤ 10 := by linarith
    have hab : 0 ≤ |a - b| := abs_nonneg _
    nlinarith
  have hK_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → |stopK a - stopK b| ≤ 2 * |a - b| := by
    intro a b ha0 ha1 hb0 hb1
    have hid : stopK a - stopK b = -(a - b) * (1 + a + b) / 2 := by unfold stopK; ring
    rw [hid, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (by linarith : 0 ≤ 1 + a + b)]
    have h1 : 1 + a + b ≤ 4 := by linarith
    have hab : 0 ≤ |a - b| := abs_nonneg _
    nlinarith
  set W' : ℝ := ∑ k : Fin S.card, w' k
  set W2' : ℝ := ∑ k : Fin S.card, (w' k) ^ 2
  have hW'_nn : 0 ≤ W' := Finset.sum_nonneg fun k _ => le_of_lt (hw'_pos k)
  have hW2'_nn : 0 ≤ W2' := Finset.sum_nonneg fun k _ => sq_nonneg (w' k)
  have hY_diff : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → |Yf (fun k => max (z' k) ε) - Yf z'| ≤ 2 * W' * ε := by
    intro ε hε0 hε1
    dsimp only [Yf]
    rw [← Finset.sum_sub_distrib]
    calc |∑ k, (w' k * priceF (max (z' k) ε) - w' k * priceF (z' k))|
        ≤ ∑ k, |w' k * priceF (max (z' k) ε) - w' k * priceF (z' k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, w' k * (2 * ε) := Finset.sum_le_sum fun k _ => by
          rw [← mul_sub, abs_mul, abs_of_pos (hw'_pos k)]
          have hm0 : 0 ≤ max (z' k) ε := le_trans (le_of_lt hε0) (le_max_right _ _)
          have hm1 : max (z' k) ε ≤ 1 := max_le (hz'_bnds k).2 hε1
          have hgap : |max (z' k) ε - z' k| ≤ ε := by
            rw [abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
            exact sub_le_iff_le_add'.mpr (max_le (by linarith) (by linarith [(hz'_bnds k).1]))
          exact mul_le_mul_of_nonneg_left
            (le_trans (hF_lip _ _ hm0 hm1 (hz'_bnds k).1 (hz'_bnds k).2) (by linarith))
            (le_of_lt (hw'_pos k))
      _ = 2 * W' * ε := by rw [← Finset.sum_mul]; ring
  have hZ_diff : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → |Zf (fun k => max (z' k) ε) - Zf z'| ≤ 4 * W' * ε := by
    intro ε hε0 hε1
    dsimp only [Zf]
    rw [← Finset.sum_sub_distrib]
    calc |∑ k, (w' k * priceF (max (z' k) ε) * stopK (max (z' k) ε) -
            w' k * priceF (z' k) * stopK (z' k))|
        ≤ ∑ k, |w' k * priceF (max (z' k) ε) * stopK (max (z' k) ε) -
            w' k * priceF (z' k) * stopK (z' k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, w' k * (4 * ε) := Finset.sum_le_sum fun k _ => by
          have hm0 : 0 ≤ max (z' k) ε := le_trans (le_of_lt hε0) (le_max_right _ _)
          have hm1 : max (z' k) ε ≤ 1 := max_le (hz'_bnds k).2 hε1
          have hgap : |max (z' k) ε - z' k| ≤ ε := by
            rw [abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
            exact sub_le_iff_le_add'.mpr (max_le (by linarith) (by linarith [(hz'_bnds k).1]))
          have hF : |priceF (max (z' k) ε) - priceF (z' k)| ≤ 2 * ε :=
            le_trans (hF_lip _ _ hm0 hm1 (hz'_bnds k).1 (hz'_bnds k).2) (by linarith)
          have hK : |stopK (max (z' k) ε) - stopK (z' k)| ≤ 2 * ε :=
            le_trans (hK_lip _ _ hm0 hm1 (hz'_bnds k).1 (hz'_bnds k).2) (by linarith)
          have hsplit : w' k * priceF (max (z' k) ε) * stopK (max (z' k) ε) -
              w' k * priceF (z' k) * stopK (z' k) =
              w' k * ((priceF (max (z' k) ε) - priceF (z' k)) * stopK (max (z' k) ε) +
                priceF (z' k) * (stopK (max (z' k) ε) - stopK (z' k))) := by ring
          rw [hsplit, abs_mul, abs_of_pos (hw'_pos k)]
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hw'_pos k))
          have htri := abs_add_le
            ((priceF (max (z' k) ε) - priceF (z' k)) * stopK (max (z' k) ε))
            (priceF (z' k) * (stopK (max (z' k) ε) - stopK (z' k)))
          rw [abs_mul, abs_mul, abs_of_nonneg (stopK_nonneg hm0 hm1),
            abs_of_nonneg (priceF_nonneg (hz'_bnds k).1)] at htri
          have hK1 := stopK_le_one hm0 hm1
          have hF1 := priceF_le_one (hz'_bnds k).1 (hz'_bnds k).2
          nlinarith [abs_nonneg (priceF (max (z' k) ε) - priceF (z' k)),
            abs_nonneg (stopK (max (z' k) ε) - stopK (z' k))]
      _ = 4 * W' * ε := by rw [← Finset.sum_mul]; ring
  have hD_diff : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → |Df (fun k => max (z' k) ε) - Df z'| ≤ 6 * W2' * ε := by
    intro ε hε0 hε1
    dsimp only [Df]
    rw [← Finset.sum_sub_distrib]
    calc |∑ k, ((w' k) ^ 2 * (priceF (max (z' k) ε)) ^ 2 * stopK (max (z' k) ε) -
            (w' k) ^ 2 * (priceF (z' k)) ^ 2 * stopK (z' k))|
        ≤ ∑ k, |(w' k) ^ 2 * (priceF (max (z' k) ε)) ^ 2 * stopK (max (z' k) ε) -
            (w' k) ^ 2 * (priceF (z' k)) ^ 2 * stopK (z' k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, (w' k) ^ 2 * (6 * ε) := Finset.sum_le_sum fun k _ => by
          have hm0 : 0 ≤ max (z' k) ε := le_trans (le_of_lt hε0) (le_max_right _ _)
          have hm1 : max (z' k) ε ≤ 1 := max_le (hz'_bnds k).2 hε1
          have hgap : |max (z' k) ε - z' k| ≤ ε := by
            rw [abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
            exact sub_le_iff_le_add'.mpr (max_le (by linarith) (by linarith [(hz'_bnds k).1]))
          have hF : |priceF (max (z' k) ε) - priceF (z' k)| ≤ 2 * ε :=
            le_trans (hF_lip _ _ hm0 hm1 (hz'_bnds k).1 (hz'_bnds k).2) (by linarith)
          have hK : |stopK (max (z' k) ε) - stopK (z' k)| ≤ 2 * ε :=
            le_trans (hK_lip _ _ hm0 hm1 (hz'_bnds k).1 (hz'_bnds k).2) (by linarith)
          have hsplit : (w' k) ^ 2 * (priceF (max (z' k) ε)) ^ 2 * stopK (max (z' k) ε) -
              (w' k) ^ 2 * (priceF (z' k)) ^ 2 * stopK (z' k) =
              (w' k) ^ 2 * ((priceF (max (z' k) ε) - priceF (z' k)) *
                  (priceF (max (z' k) ε) + priceF (z' k)) * stopK (max (z' k) ε) +
                (priceF (z' k)) ^ 2 * (stopK (max (z' k) ε) - stopK (z' k))) := by ring
          rw [hsplit, abs_mul, abs_of_nonneg (sq_nonneg (w' k))]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (w' k))
          have htri := abs_add_le
            ((priceF (max (z' k) ε) - priceF (z' k)) * (priceF (max (z' k) ε) + priceF (z' k)) *
              stopK (max (z' k) ε))
            ((priceF (z' k)) ^ 2 * (stopK (max (z' k) ε) - stopK (z' k)))
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (add_nonneg (priceF_nonneg hm0) (priceF_nonneg (hz'_bnds k).1)),
            abs_of_nonneg (stopK_nonneg hm0 hm1), abs_of_nonneg (sq_nonneg (priceF (z' k)))] at htri
          have hFm1 := priceF_le_one hm0 hm1
          have hFz1 := priceF_le_one (hz'_bnds k).1 (hz'_bnds k).2
          have hFz0 := priceF_nonneg (hz'_bnds k).1
          have hK1 := stopK_le_one hm0 hm1
          have hK0 := stopK_nonneg hm0 hm1
          have h1 : |priceF (max (z' k) ε) - priceF (z' k)| *
              (priceF (max (z' k) ε) + priceF (z' k)) * stopK (max (z' k) ε) ≤ 4 * ε := by
            have ha : |priceF (max (z' k) ε) - priceF (z' k)| *
                (priceF (max (z' k) ε) + priceF (z' k)) ≤ (2 * ε) * 2 :=
              mul_le_mul hF (by linarith) (add_nonneg (priceF_nonneg hm0) hFz0) (by linarith)
            nlinarith [mul_nonneg (abs_nonneg (priceF (max (z' k) ε) - priceF (z' k)))
              (add_nonneg (priceF_nonneg hm0) hFz0)]
          have h2 : (priceF (z' k)) ^ 2 * |stopK (max (z' k) ε) - stopK (z' k)| ≤ 2 * ε := by
            have hsq1 : (priceF (z' k)) ^ 2 ≤ 1 := by nlinarith
            nlinarith [abs_nonneg (stopK (max (z' k) ε) - stopK (z' k))]
          linarith
      _ = 6 * W2' * ε := by rw [← Finset.sum_mul]; ring
  constructor
  · -- Limit for `(Y - δ) * Z ≥ D`
    by_contra hlt
    push Not at hlt
    set gap : ℝ := Df z' - (Yf z' - δ) * Zf z'
    have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
    set C : ℝ := 6 * W2' + 4 * W' * (|Yf z' - δ| + 2 * W') + 2 * W' * |Zf z'| + 1
    have hC_pos : 0 < C := by
      have h1 : 0 ≤ 4 * W' * (|Yf z' - δ| + 2 * W') :=
        mul_nonneg (by linarith) (add_nonneg (abs_nonneg _) (by linarith))
      have h2 : 0 ≤ 2 * W' * |Zf z'| := mul_nonneg (by linarith) (abs_nonneg _)
      dsimp only [C]; linarith
    set ε : ℝ := min 1 (gap / (2 * C))
    have hε0 : 0 < ε := lt_min zero_lt_one (div_pos hgap_pos (by linarith))
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hCε : C * ε < gap := by
      have h1 : ε ≤ gap / (2 * C) := min_le_right _ _
      have h2 : C * ε ≤ gap / 2 := by
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hC_pos)
        have heq : C * (gap / (2 * C)) = gap / 2 := by field_simp [hC_pos.ne']
        linarith
      linarith
    have h1 := (hpert ε hε0 hε1).1
    have hdY := hY_diff ε hε0 hε1
    have hdZ := hZ_diff ε hε0 hε1
    have hdD := hD_diff ε hε0 hε1
    set zε : Fin S.card → ℝ := fun k => max (z' k) ε
    have hprod_diff : |(Yf zε - δ) * Zf zε - (Yf z' - δ) * Zf z'| ≤
        (4 * W' * (|Yf z' - δ| + 2 * W') + 2 * W' * |Zf z'|) * ε := by
      have hsplit : (Yf zε - δ) * Zf zε - (Yf z' - δ) * Zf z' =
          (Yf zε - δ) * (Zf zε - Zf z') + (Yf zε - Yf z') * Zf z' := by ring
      rw [hsplit]
      have htri := abs_add_le ((Yf zε - δ) * (Zf zε - Zf z')) ((Yf zε - Yf z') * Zf z')
      rw [abs_mul, abs_mul] at htri
      have hYε_bd : |Yf zε - δ| ≤ |Yf z' - δ| + 2 * W' := by
        have h1' : Yf zε - δ = (Yf z' - δ) + (Yf zε - Yf z') := by ring
        have h2' := abs_add_le (Yf z' - δ) (Yf zε - Yf z')
        rw [← h1'] at h2'
        nlinarith
      have ht1 : |Yf zε - δ| * |Zf zε - Zf z'| ≤ (|Yf z' - δ| + 2 * W') * (4 * W' * ε) :=
        mul_le_mul hYε_bd hdZ (abs_nonneg _) (add_nonneg (abs_nonneg _) (by linarith))
      have ht2 : |Yf zε - Yf z'| * |Zf z'| ≤ (2 * W' * ε) * |Zf z'| :=
        mul_le_mul_of_nonneg_right hdY (abs_nonneg _)
      linarith
    have hD_lo : Df z' - 6 * W2' * ε ≤ Df zε := by
      have := (abs_sub_le_iff.1 hdD).2; linarith
    have hP_hi : (Yf zε - δ) * Zf zε ≤
        (Yf z' - δ) * Zf z' + (4 * W' * (|Yf z' - δ| + 2 * W') + 2 * W' * |Zf z'|) * ε := by
      have := (abs_sub_le_iff.1 hprod_diff).1; linarith
    dsimp only [C, gap] at hCε
    linarith
  · -- Limit for `δ ≤ Y`
    by_contra hlt
    push Not at hlt
    set gap : ℝ := δ - Yf z'
    have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
    set C : ℝ := 2 * W' + 1
    have hC_pos : 0 < C := by dsimp only [C]; linarith
    set ε : ℝ := min 1 (gap / (2 * C))
    have hε0 : 0 < ε := lt_min zero_lt_one (div_pos hgap_pos (by linarith))
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hCε : C * ε < gap := by
      have h1 : ε ≤ gap / (2 * C) := min_le_right _ _
      have h2 : C * ε ≤ gap / 2 := by
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hC_pos)
        have heq : C * (gap / (2 * C)) = gap / 2 := by field_simp [hC_pos.ne']
        linarith
      linarith
    have h2 := (hpert ε hε0 hε1).2
    have hdY := (abs_sub_le_iff.1 (hY_diff ε hε0 hε1)).1
    dsimp only [C, gap] at hCε
    linarith

end PriceVarianceOneFifth

/-! ## Section 4: Independent Vertex-Toll Contraction & Small-Price Sharpness (`(P7)`) -/

section IndependentVertexToll

variable {V : Type*}

/-- Every finite loopless digraph with every vertex having a nonempty out-neighborhood contains a
simple directed cycle. -/
private lemma exists_directedCycle_of_pos_outDeg {n : ℕ} (hn : 1 ≤ n) (D : Digraph (Fin n))
    (hout : ∀ v : Fin n, (D.outN {v}).Nonempty) :
    ∃ c : List (Fin n), IsDirectedCycle D c := by
  have hnext : ∀ v : Fin n, ∃ u : Fin n, D.adj v u := fun v => by
    obtain ⟨u, hu⟩ := hout v
    rcases (D.mem_outN).1 hu with ⟨x, hx, hxu⟩
    rw [Finset.mem_singleton] at hx; subst hx
    exact ⟨u, hxu⟩
  choose nxt hnxt using hnext
  let seq : ℕ → Fin n := fun k => nxt^[k] ⟨0, by omega⟩
  have hnot_inj : ¬ Function.Injective (fun k : Fin (n + 1) => seq k.val) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp at hle
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hab_eq.symm hab_ne.symm (by omega)
  let m : ℕ := b.val - a.val
  have hm_pos : 1 ≤ m := by omega
  let w : List (Fin n) := (List.range m).map fun k => seq (a.val + k)
  have hw_ne : w ≠ [] := by
    intro h; have := congrArg List.length h; simp [w] at this; omega
  have hstep : ∀ k : ℕ, D.adj (seq k) (seq (k + 1)) := fun k => by
    dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hnxt _
  have hw_walk : IsWalk D w := by
    suffices h : ∀ (r start : ℕ), IsWalk D ((List.range r).map fun k => seq (start + k)) from
      h m a.val
    intro r
    induction r with
    | zero => intro _; trivial
    | succ r ih =>
      intro start
      cases r with
      | zero => simp [IsWalk]
      | succ r' =>
        have hrew : (List.range (r' + 2)).map (fun k => seq (start + k)) =
            seq start :: (List.range (r' + 1)).map (fun k => seq (start + 1 + k)) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [add_zero, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
        rw [hrew]
        have htail : (List.range (r' + 1)).map (fun k => seq (start + 1 + k)) =
            seq (start + 1) :: (List.range r').map (fun k => seq (start + 1 + 1 + k)) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [add_zero, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
        rw [htail]
        refine ⟨hstep start, ?_⟩
        rw [← htail]
        exact ih (start + 1)
  have hw_head : w.head hw_ne = seq a.val := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [w, hm', List.range_succ_eq_map]
  have hw_last : w.getLast hw_ne = seq (a.val + (m - 1)) := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have h1 : (List.range (m' + 1)).map (fun k => seq (a.val + k)) =
        (List.range m').map (fun k => seq (a.val + k)) ++ [seq (a.val + m')] := by
      rw [List.range_succ, List.map_append, List.map_singleton]
    simp [w, hm', h1]
  have hw_close : D.adj (w.getLast hw_ne) (w.head hw_ne) := by
    rw [hw_last, hw_head]
    have heq : seq (a.val + (m - 1) + 1) = seq a.val := by
      have : a.val + (m - 1) + 1 = b.val := by omega
      rw [this]; exact hab_eq.symm
    rw [← heq]
    exact hstep _
  -- Extract a simple directed cycle from closed walk `w` by strong induction on length
  have hextract : ∀ (len : ℕ) (u : List (Fin n)), u.length = len →
      (hu_ne : u ≠ []) → IsWalk D u → D.adj (u.getLast hu_ne) (u.head hu_ne) →
      ∃ c : List (Fin n), IsDirectedCycle D c := by
    intro len
    induction len using Nat.strong_induction_on with
    | _ len ih =>
      intro u hlen hu_ne hu_w hu_c
      by_cases hnd : u.Nodup
      · exact ⟨u, hu_ne, hnd, hu_w, hu_c⟩
      · obtain ⟨l₁, x, l₂, l₃, rfl⟩ := exists_dup_split' hnd
        let c : List (Fin n) := x :: l₂
        have hc_ne : c ≠ [] := List.cons_ne_nil _ _
        have hc_len : c.length < len := by rw [← hlen]; simp [c]; omega
        have hc_wf : IsWalk D (x :: l₂ ++ [x]) := by
          have hs : l₁ ++ x :: l₂ ++ x :: l₃ = l₁ ++ ((x :: l₂ ++ [x]) ++ l₃) := by simp
          rw [hs] at hu_w
          exact isWalk_of_append_left' (isWalk_of_append_right' hu_w)
        exact ih c.length hc_len c rfl hc_ne (isWalk_of_append_left' hc_wf)
          (by simpa [c] using isWalk_snoc_adj hc_ne hc_wf)
  exact hextract w.length w rfl hw_ne hw_walk hw_close

/-- Elementary exponential bound `exp (-y) ≤ 1 - y + y^2 / 2` for `y ≥ 0` (zero calculus). -/
private lemma exp_neg_le_one_sub_add_half_sq {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have hlow : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
    have h := Real.sum_le_exp_of_nonneg hy 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hpos : 0 < 1 + y + y ^ 2 / 2 := by positivity
  have hprod : (1 + y + y ^ 2 / 2) * Real.exp (-y) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hlow (le_of_lt (Real.exp_pos (-y)))
    have h1 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    linarith
  have hpoly : 1 ≤ (1 + y + y ^ 2 / 2) * (1 - y + y ^ 2 / 2) := by
    have hid : (1 + y + y ^ 2 / 2) * (1 - y + y ^ 2 / 2) - 1 = y ^ 4 / 4 := by ring
    nlinarith [sq_nonneg (y ^ 2)]
  exact le_of_mul_le_mul_left (le_trans hprod hpoly) hpos

/-- Base-range polynomial inequality for `4 < x ≤ 21 / 2` in Theorem `(P7)`. -/
private lemma toll_base_range_poly {x : ℝ} (hx4 : 4 ≤ x) (hx21 : x ≤ 21 / 2) :
    (x ^ 2 - 4 * x) * (2 / x ^ 2) * (4 + 2 / x ^ 2) / 5 ≤ 1 := by
  have hx_pos : 0 < x := by linarith
  have hP : 0 ≤ -3 * x ^ 3 + 32 * x ^ 2 - 4 * x + 16 := by
    have hid : -3 * x ^ 3 + 32 * x ^ 2 - 4 * x + 16 =
        (21 / 2 - x) * (3 * x ^ 2 - x / 2 - 1 / 4) + (x + 149 / 8) := by ring
    have hq : 0 ≤ 3 * x ^ 2 - x / 2 - 1 / 4 := by nlinarith
    have hmul : 0 ≤ (21 / 2 - x) * (3 * x ^ 2 - x / 2 - 1 / 4) := mul_nonneg (by linarith) hq
    linarith
  have hrew : 1 - (x ^ 2 - 4 * x) * (2 / x ^ 2) * (4 + 2 / x ^ 2) / 5 =
      x * (-3 * x ^ 3 + 32 * x ^ 2 - 4 * x + 16) / (5 * x ^ 4) := by
    field_simp [hx_pos.ne']
    ring
  have hge0 : 0 ≤ 1 - (x ^ 2 - 4 * x) * (2 / x ^ 2) * (4 + 2 / x ^ 2) / 5 := by
    rw [hrew]
    exact div_nonneg (mul_nonneg (le_of_lt hx_pos) hP) (by positivity)
  linarith

/-- Tail-range algebraic excess inequality for `x > 21 / 2` in Theorem `(P7)`. -/
private lemma toll_tail_excess_nonneg {x : ℝ} (hx : 21 / 2 < x) :
    let d : ℝ := 5 * x / 4
    let μ : ℝ := 1 / (x ^ 2 - 4 * x - 1)
    0 ≤ d - μ * d ^ 2 / 2 - (d + 3 / 2) * (1 - 2 / x) := by
  dsimp only
  have hx_pos : 0 < x := by linarith
  have hden_pos : 0 < x ^ 2 - 4 * x - 1 := by nlinarith
  set u : ℝ := x - 21 / 2
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hcub : 0 < 7 * x ^ 3 - 32 * x ^ 2 - 416 * x - 96 := by
    have hrew : 7 * x ^ 3 - 32 * x ^ 2 - 416 * x - 96 =
        7 * u ^ 3 + (377 / 2) * u ^ 2 + (4909 / 4) * u + 891 / 8 := by
      dsimp only [u]; ring
    rw [hrew]
    positivity
  have hid : 5 * x / 4 - 1 / (x ^ 2 - 4 * x - 1) * (5 * x / 4) ^ 2 / 2 -
      (5 * x / 4 + 3 / 2) * (1 - 2 / x) =
      (7 * x ^ 3 - 32 * x ^ 2 - 416 * x - 96) / (32 * x * (x ^ 2 - 4 * x - 1)) := by
    have hden_tot : 32 * x * (x ^ 2 - 4 * x - 1) ≠ 0 := by positivity
    rw [eq_div_iff hden_tot]
    have h1 : 1 / (x ^ 2 - 4 * x - 1) * (x ^ 2 - 4 * x - 1) = 1 :=
      one_div_mul_cancel (ne_of_gt hden_pos)
    have h2 : 2 / x * x = 2 := div_mul_cancel₀ 2 (ne_of_gt hx_pos)
    calc (5 * x / 4 - 1 / (x ^ 2 - 4 * x - 1) * (5 * x / 4) ^ 2 / 2 -
            (5 * x / 4 + 3 / 2) * (1 - 2 / x)) * (32 * x * (x ^ 2 - 4 * x - 1))
        = 5 * x / 4 * (32 * x * (x ^ 2 - 4 * x - 1)) -
          (1 / (x ^ 2 - 4 * x - 1) * (x ^ 2 - 4 * x - 1)) * (25 * x ^ 3) -
          (5 * x / 4 + 3 / 2) * (32 * x - 32 * (2 / x * x)) * (x ^ 2 - 4 * x - 1) := by ring
      _ = 7 * x ^ 3 - 32 * x ^ 2 - 416 * x - 96 := by rw [h1, h2]; ring
  rw [hid]
  exact div_nonneg (le_of_lt hcub) (by positivity)

/-- Cycle-segment extraction in a shortcut digraph: if `c` is a directed cycle in `D'` where
`D'.adj a b ↔ D.adj a b ∨ (P_tail a ∧ P_head b)` and at least one cycle arc is not in `D`,
then there is a nonempty prefix/sublist segment `seg` of `c` (in cyclic order, preserving vertex
multiplicities `≤ c`) forming a `D`-walk from some `y` with `P_head y` to some `v` with `P_tail v`. -/
private lemma shortcut_cycle_old_segment {W : Type*} {D D' : Digraph W} {P_tail P_head : W → Prop}
    (hD' : ∀ a b : W, D'.adj a b → D.adj a b ∨ (P_tail a ∧ P_head b))
    {c : List W} (hc : IsDirectedCycle D' c)
    (hnot_old : ¬ IsDirectedCycle D c) :
    ∃ seg : List W, ∃ hne : seg ≠ [], IsWalk D seg ∧
      P_head (seg.head hne) ∧ P_tail (seg.getLast hne) ∧
      ∀ (p : W → ℝ), (∀ x, 0 ≤ p x) → (seg.map p).sum ≤ (c.map p).sum := by
  rcases hc with ⟨hc_ne, hc_nd, hc_walk, hc_close⟩
  -- Helper: cyclic rotation preserves `IsDirectedCycle` and preserves `sum` of `map p`
  have hrot_sum : ∀ (l₁ l₂ : List W) (p : W → ℝ),
      ((l₂ ++ l₁).map p).sum = ((l₁ ++ l₂).map p).sum := fun l₁ l₂ p => by
    simp only [List.map_append, List.sum_append]; ring
  -- Locate a non-old arc and rotate `c` so the closing arc is non-old
  have hrot_nonold : ∃ r : List W, ∃ hr_ne : r ≠ [],
      IsWalk D' r ∧ ¬ D.adj (r.getLast hr_ne) (r.head hr_ne) ∧
      D'.adj (r.getLast hr_ne) (r.head hr_ne) ∧
      ∀ p : W → ℝ, (r.map p).sum = (c.map p).sum := by
    by_cases hcl : ¬ D.adj (c.getLast hc_ne) (c.head hc_ne)
    · exact ⟨c, hc_ne, hc_walk, hcl, hc_close, fun _ => rfl⟩
    · push Not at hcl
      have hnot_w : ¬ IsWalk D c := fun hw => hnot_old ⟨hc_ne, hc_nd, hw, hcl⟩
      -- Split `c = l₁ ++ a :: b :: l₂` at an arc `(a, b)` with `D'.adj a b` and `¬ D.adj a b`
      have hfind : ∀ (l : List W), IsWalk D' l → ¬ IsWalk D l →
          ∃ l₁ a b l₂, l = l₁ ++ a :: b :: l₂ ∧ D'.adj a b ∧ ¬ D.adj a b := by
        intro l
        induction l with
        | nil => intro _ h; exact (h trivial).elim
        | cons a t ih =>
          cases t with
          | nil => intro _ h; exact (h trivial).elim
          | cons b r =>
            intro hw' hnw
            by_cases hab : D.adj a b
            · have hnw2 : ¬ IsWalk D (b :: r) := fun hw2 => hnw ⟨hab, hw2⟩
              obtain ⟨l₁, x, y, l₂, heq, h1, h2⟩ := ih hw'.2 hnw2
              exact ⟨a :: l₁, x, y, l₂, by simp [heq], h1, h2⟩
            · exact ⟨[], a, b, r, rfl, hw'.1, hab⟩
      obtain ⟨l₁, a, b, l₂, hc_eq, hab', hab_not⟩ := hfind c hc_walk hnot_w
      let r : List W := (b :: l₂) ++ (l₁ ++ [a])
      have hr_ne : r ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
      have hr_head : r.head hr_ne = b := by simp [r]
      have hr_last : r.getLast hr_ne = a := by simp [r]
      have hr_walk : IsWalk D' r := by
        have hsplit : c = (l₁ ++ [a]) ++ (b :: l₂) := by simp [hc_eq]
        have hw1 : IsWalk D' (l₁ ++ [a]) := isWalk_of_append_left' (hsplit ▸ hc_walk)
        have hw2 : IsWalk D' (b :: l₂) := isWalk_of_append_right' (hsplit ▸ hc_walk)
        have hne1 : l₁ ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        have hne2 : b :: l₂ ≠ [] := List.cons_ne_nil _ _
        have hlast2 : (b :: l₂).getLast hne2 = c.getLast hc_ne := by
          have aux : ∀ (x : List W) (hx : x ≠ []), x = (l₁ ++ [a]) ++ (b :: l₂) →
              (b :: l₂).getLast hne2 = x.getLast hx := by
            rintro _ _ rfl; simp
          exact aux c hc_ne hsplit
        have hhead1 : (l₁ ++ [a]).head hne1 = c.head hc_ne := by
          have aux : ∀ (x : List W) (hx : x ≠ []), x = (l₁ ++ [a]) ++ (b :: l₂) →
              (l₁ ++ [a]).head hne1 = x.head hx := by
            rintro _ _ rfl; cases l₁ <;> simp
          exact aux c hc_ne hsplit
        exact isWalk_append_arc' hne2 hne1 hw2 hw1 (by rw [hlast2, hhead1]; exact hc_close)
      refine ⟨r, hr_ne, hr_walk, by rw [hr_last, hr_head]; exact hab_not,
        by rw [hr_last, hr_head]; exact hab', fun p => ?_⟩
      have hsplit : c = (l₁ ++ [a]) ++ (b :: l₂) := by simp [hc_eq]
      rw [hsplit]
      exact hrot_sum (l₁ ++ [a]) (b :: l₂) p
  obtain ⟨r, hr_ne, hr_walk, hcl_not, hcl_D', hr_sum⟩ := hrot_nonold
  have hhead_tail : P_tail (r.getLast hr_ne) ∧ P_head (r.head hr_ne) :=
    (hD' _ _ hcl_D').resolve_left hcl_not
  -- Take maximal initial `D`-walk prefix of `r`
  have hprefix : ∀ (u : List W) (hu_ne : u ≠ []), IsWalk D' u →
      P_head (u.head hu_ne) → P_tail (u.getLast hu_ne) →
      ∃ seg : List W, ∃ hs_ne : seg ≠ [], ∃ rest : List W,
        u = seg ++ rest ∧ IsWalk D seg ∧ P_head (seg.head hs_ne) ∧ P_tail (seg.getLast hs_ne) := by
    intro u
    induction u with
    | nil => intro h; exact (h rfl).elim
    | cons a t ih =>
      intro hu_ne hu_w hh ht
      cases t with
      | nil => exact ⟨[a], List.cons_ne_nil _ _, [], by simp, trivial, hh, ht⟩
      | cons b rest =>
        by_cases hab : D.adj a b
        · have hb_tail : P_tail ((b :: rest).getLast (List.cons_ne_nil _ _)) := by
            simpa [List.getLast_cons (List.cons_ne_nil b rest)] using ht
          -- Continue induction on `b :: rest`? No, we need `P_head a` preserved, so recurse directly!
          clear ih
          -- Better: directly induct on `t` carrying `a` as current prefix end
          have hgo : ∀ (pref : List W) (x : W) (rem : List W),
              IsWalk D (pref ++ [x]) → IsWalk D' (x :: rem) →
              P_head ((pref ++ [x]).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))) →
              P_tail ((x :: rem).getLast (List.cons_ne_nil _ _)) →
              ∃ seg : List W, ∃ hs_ne : seg ≠ [], ∃ rest' : List W,
                (pref ++ x :: rem) = seg ++ rest' ∧ IsWalk D seg ∧
                P_head (seg.head hs_ne) ∧ P_tail (seg.getLast hs_ne) := by
            intro pref x rem
            induction rem generalizing pref x with
            | nil =>
              intro hpw _ hph hpt
              refine ⟨pref ++ [x], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
                [], by simp, hpw, hph, by simpa using hpt⟩
            | cons y ys ihy =>
              intro hpw hxw hph hpt
              by_cases hxy : D.adj x y
              · have hpw' : IsWalk D ((pref ++ [x]) ++ [y]) :=
                  isWalk_append_arc' (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
                    (List.cons_ne_nil _ _) hpw trivial (by simpa using hxy)
                have hph' : P_head (((pref ++ [x]) ++ [y]).head
                    (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))) := by
                  rwa [List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil pref (List.cons_ne_nil x []))]
                have hpt' : P_tail ((y :: ys).getLast (List.cons_ne_nil _ _)) := by
                  simpa [List.getLast_cons (List.cons_ne_nil y ys)] using hpt
                obtain ⟨seg, hs_ne, rest', heq, hsw, hsh, hst⟩ :=
                  ihy (pref ++ [x]) y hpw' hxw.2 hph' hpt'
                exact ⟨seg, hs_ne, rest', by simpa [List.append_assoc] using heq, hsw, hsh, hst⟩
              · have hxt : P_tail x := ((hD' x y hxw.1).resolve_left hxy).1
                exact ⟨pref ++ [x], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
                  y :: ys, by simp, hpw, hph, by simpa using hxt⟩
          exact hgo [] a (b :: rest) trivial hu_w hh ht
        · have hat : P_tail a := ((hD' a b hu_w.1).resolve_left hab).1
          exact ⟨[a], List.cons_ne_nil _ _, b :: rest, rfl, trivial, hh, by simpa using hat⟩
  obtain ⟨seg, hs_ne, rest, hr_eq, hs_walk, hs_head, hs_tail⟩ :=
    hprefix r hr_ne hr_walk hhead_tail.2 hhead_tail.1
  refine ⟨seg, hs_ne, hs_walk, hs_head, hs_tail, fun p hp => ?_⟩
  rw [← hr_sum p, hr_eq, List.map_append, List.sum_append]
  have hnn : 0 ≤ (rest.map p).sum :=
    List.sum_nonneg fun y hy => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy; exact hp v
  linarith

/-- Deleted-set shortcut contraction step for Theorem `(P7)` (extracted so the outer strong
induction stays well within default heartbeats). -/
private lemma toll_deletion_shortcut_bound {n : ℕ} (D : Digraph (Fin n)) {w lam : Fin n → ℝ}
    {δ g L : ℝ} (hw_pos : ∀ i, 0 < w i) (hlam_bnds : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1)
    (hδ_pos : 0 < δ) (hlam_toll : HasCycleTollGe D lam g)
    (hdeg : ∀ i, δ ≤ wOutDeg D w i) (hout_ne : ∀ v : Fin n, (D.outN {v}).Nonempty)
    (hL_ge1 : 1 ≤ L) (hL_lt : L + 1 < g)
    (ih : ∀ m < n, 1 ≤ m → ∀ (D' : Digraph (Fin m)) (w' lam' : Fin m → ℝ) (δ' g' : ℝ),
      (∀ i, 0 < w' i) → (∀ i, 0 ≤ lam' i ∧ lam' i ≤ 1) →
      0 ≤ δ' → 0 < g' → HasCycleTollGe D' lam' g' → (∀ i, δ' ≤ wOutDeg D' w' i) →
      (g' - 4 * Real.sqrt g') * δ' ≤ ∑ i : Fin m, w' i * lam' i)
    (u : Fin n) :
    let A : Finset (Fin n) :=
      insert u ((Finset.univ.erase u).filter fun a =>
        match minInternalToll D lam a u with
        | none => False
        | some c => lam a + c + lam u ≤ L)
    (g - 4 * Real.sqrt g - L * (1 - 2 / Real.sqrt g)) * δ ≤
      (∑ i : Fin n, w i * lam i) - ∑ a ∈ A, w a * lam a := by
  dsimp only
  set S : ℝ := ∑ i : Fin n, w i * lam i
  have hg0 : 0 < g := by linarith
  set x : ℝ := Real.sqrt g
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hg0
  have hx_sq : x ^ 2 = g := Real.sq_sqrt (le_of_lt hg0)
  let A : Finset (Fin n) :=
    insert u ((Finset.univ.erase u).filter fun a =>
      match minInternalToll D lam a u with
      | none => False
      | some c => lam a + c + lam u ≤ L)
  have hO_disj : Disjoint (D.outN {u}) A := by
    rw [Finset.disjoint_left]
    intro v hvO hvA
    rcases (D.mem_outN).1 hvO with ⟨z, hz, hzv⟩
    rw [Finset.mem_singleton] at hz; rw [hz] at hzv
    rcases Finset.mem_insert.1 hvA with hvu | hvA'
    · rw [hvu] at hzv; exact D.loopless u hzv
    · have hv_ne : v ≠ u := (Finset.mem_erase.1 (Finset.mem_filter.1 hvA').1).1
      have hcond := (Finset.mem_filter.1 hvA').2
      cases hc : minInternalToll D lam v u with
      | none => simp [hc] at hcond
      | some c_vu =>
        simp only [hc] at hcond
        have h0 := minInternalToll_of_adj hlam_toll.1 hzv
        have hopp := minInternalToll_opposite_ge hlam_toll hv_ne.symm h0 hc
        linarith
  let R : Finset (Fin n) := Finset.univ \ A
  have hO_sub_R : D.outN {u} ⊆ R := by
    intro v hv
    exact Finset.mem_sdiff.2 ⟨Finset.mem_univ v, Finset.disjoint_left.1 hO_disj hv⟩
  have hR_ne : R.Nonempty := (hout_ne u).mono hO_sub_R
  have hR_card_pos : 1 ≤ R.card := Finset.one_le_card.mpr hR_ne
  have hR_card_lt : R.card < n := by
    have hu_not_R : u ∉ R := fun hu => (Finset.mem_sdiff.1 hu).2 (Finset.mem_insert_self u _)
    have hsub : R ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ R, fun h => hu_not_R (h ▸ Finset.mem_univ u)⟩
    simpa using Finset.card_lt_card hsub
  let eR : Fin R.card ≃ {v : Fin n // v ∈ R} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let hasArcToA : Fin n → Prop := fun v => ∃ t ∈ A, D.adj v t
  have hno_loop : ∀ v ∈ R, ¬ (hasArcToA v ∧ D.adj u v) := by
    rintro v _ ⟨⟨t, htA, hvt⟩, huv⟩
    rcases Finset.mem_insert.1 htA with htu | htA'
    · rw [htu] at hvt
      have h0a := minInternalToll_of_adj hlam_toll.1 huv
      have h0b := minInternalToll_of_adj hlam_toll.1 hvt
      have hv_ne : v ≠ u := fun h => D.loopless u (h ▸ huv)
      have hopp := minInternalToll_opposite_ge hlam_toll hv_ne.symm h0a h0b
      linarith [(hlam_bnds u).2, (hlam_bnds v).2]
    · have ht_ne : t ≠ u := (Finset.mem_erase.1 (Finset.mem_filter.1 htA').1).1
      have hcond := (Finset.mem_filter.1 htA').2
      cases hc : minInternalToll D lam t u with
      | none => simp [hc] at hcond
      | some c_tu =>
        simp only [hc] at hcond
        obtain ⟨c_ut, hc_ut, hcut_le⟩ := minInternalToll_le_of_walk hlam_toll.1 ht_ne.symm
          (w := [u, v, t]) (List.cons_ne_nil _ _) ⟨huv, hvt, trivial⟩ rfl rfl
        simp only [internalVerts, List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil t []),
          List.dropLast_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero] at hcut_le
        have hopp := minInternalToll_opposite_ge hlam_toll ht_ne.symm hc_ut hc
        linarith [(hlam_bnds v).2]
  let D' : Digraph (Fin R.card) :=
    { adj := fun a b => D.adj (eR a).1 (eR b).1 ∨ (hasArcToA (eR a).1 ∧ D.adj u (eR b).1)
      loopless := fun a h => by
        rcases h with h1 | h2
        · exact D.loopless _ h1
        · exact hno_loop (eR a).1 (eR a).2 h2 }
  let w' : Fin R.card → ℝ := fun k => w (eR k).1
  let lam' : Fin R.card → ℝ := fun k => lam (eR k).1
  have hdeg' : ∀ k : Fin R.card, δ ≤ wOutDeg D' w' k := by
    intro k
    by_cases hA : hasArcToA (eR k).1
    · have hsub : D.outN {u} ⊆ (D'.outN {k}).image (fun j => (eR j).1) := by
        intro v hv
        have hvR : v ∈ R := hO_sub_R hv
        rcases (D.mem_outN).1 hv with ⟨z, hz, hzv⟩
        rw [Finset.mem_singleton] at hz; rw [hz] at hzv
        refine Finset.mem_image.2 ⟨eR.symm ⟨v, hvR⟩, ?_, by simp⟩
        refine (D'.mem_outN).2 ⟨k, Finset.mem_singleton_self k, Or.inr ⟨hA, by simpa using hzv⟩⟩
      have hsum : wOutDeg D w u ≤ wOutDeg D' w' k := by
        unfold wOutDeg wSet
        calc ∑ v ∈ D.outN {u}, w v
            ≤ ∑ v ∈ (D'.outN {k}).image (fun j => (eR j).1), w v :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => le_of_lt (hw_pos v)
          _ = ∑ j ∈ D'.outN {k}, w' j :=
              Finset.sum_image fun a _ b _ h => eR.injective (Subtype.ext h)
      linarith [hdeg u]
    · have hsub : D.outN {(eR k).1} ⊆ (D'.outN {k}).image (fun j => (eR j).1) := by
        intro v hv
        rcases (D.mem_outN).1 hv with ⟨z, hz, hzv⟩
        rw [Finset.mem_singleton] at hz; rw [hz] at hzv
        have hvR : v ∈ R := Finset.mem_sdiff.2 ⟨Finset.mem_univ v, fun hvA => hA ⟨v, hvA, hzv⟩⟩
        refine Finset.mem_image.2 ⟨eR.symm ⟨v, hvR⟩, ?_, by simp⟩
        refine (D'.mem_outN).2 ⟨k, Finset.mem_singleton_self k, Or.inl (by simpa using hzv)⟩
      have hsum : wOutDeg D w (eR k).1 ≤ wOutDeg D' w' k := by
        unfold wOutDeg wSet
        calc ∑ v ∈ D.outN {(eR k).1}, w v
            ≤ ∑ v ∈ (D'.outN {k}).image (fun j => (eR j).1), w v :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => le_of_lt (hw_pos v)
          _ = ∑ j ∈ D'.outN {k}, w' j :=
              Finset.sum_image fun a _ b _ h => eR.injective (Subtype.ext h)
      linarith [hdeg (eR k).1]
  have hlam'_toll : HasCycleTollGe D' lam' (g - L) := by
    refine ⟨fun k => (hlam_bnds (eR k).1).1, fun c hc => ?_⟩
    let D_old := inducedFinDigraph D R eR
    by_cases hold : IsDirectedCycle D_old c
    · have htol := (hasCycleTollGe_pullback (fun k => (eR k).1)
        (fun a b h => eR.injective (Subtype.ext h)) (fun _ _ h => h) hlam_toll).2 c hold
      linarith
    · obtain ⟨seg, hs_ne, hs_walk, hs_head, hs_tail, hs_sum⟩ :=
        shortcut_cycle_old_segment (D := D_old) (D' := D')
          (P_tail := fun k => hasArcToA (eR k).1) (P_head := fun k => D.adj u (eR k).1)
          (fun _ _ h => h) hc hold
      obtain ⟨t, htA, hvt⟩ := hs_tail
      let segV : List (Fin n) := seg.map fun k => (eR k).1
      have hsegV_ne : segV ≠ [] := by simpa [segV] using hs_ne
      have hsegV_walk : IsWalk D segV := by
        clear hs_ne hs_head hvt hs_sum hsegV_ne
        induction seg with
        | nil => trivial
        | cons a r ihs =>
          cases r with
          | nil => trivial
          | cons b r' => exact ⟨hs_walk.1, ihs hs_walk.2⟩
      have hsegV_head : segV.head hsegV_ne = (eR (seg.head hs_ne)).1 := List.head_map ..
      have hsegV_last : segV.getLast hsegV_ne = (eR (seg.getLast hs_ne)).1 := List.getLast_map ..
      have hsegV_sum : (segV.map lam).sum = (seg.map lam').sum := by
        simp [segV, lam', List.map_map, Function.comp_def]
      have hseg_le : (seg.map lam').sum ≤ (c.map lam').sum :=
        hs_sum lam' fun k => (hlam_bnds (eR k).1).1
      rcases Finset.mem_insert.1 htA with htu | htA'
      · rw [htu] at hvt
        let wcyc : List (Fin n) := segV ++ [u]
        have hwcyc_ne : wcyc ≠ [] := List.append_ne_nil_of_left_ne_nil hsegV_ne _
        have hwcyc_walk : IsWalk D wcyc :=
          isWalk_append_arc' hsegV_ne (List.cons_ne_nil u []) hsegV_walk trivial
            (by simpa [hsegV_last] using hvt)
        have hwcyc_close : D.adj (wcyc.getLast hwcyc_ne) (wcyc.head hwcyc_ne) := by
          rw [List.getLast_append_singleton, List.head_append_of_ne_nil hsegV_ne, hsegV_head]
          exact hs_head
        have hge := closedWalk_toll_ge hlam_toll hwcyc_ne hwcyc_walk hwcyc_close
        simp only [wcyc, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          hsegV_sum] at hge
        linarith [(hlam_bnds u).2]
      · have ht_ne : t ≠ u := (Finset.mem_erase.1 (Finset.mem_filter.1 htA').1).1
        have hcond := (Finset.mem_filter.1 htA').2
        cases hc_tu : minInternalToll D lam t u with
        | none => simp [hc_tu] at hcond
        | some c_tu =>
          simp only [hc_tu] at hcond
          obtain ⟨q, ⟨hq_ne, _, hq_walk, hq_head, hq_last⟩, hq_int⟩ := minInternalToll_attained hc_tu
          have hq_len2 : 2 ≤ q.length := by
            cases q with
            | nil => exact (hq_ne rfl).elim
            | cons a r =>
              cases r with
              | nil =>
                simp only [List.head_cons, List.getLast_singleton] at hq_head hq_last
                exact (ht_ne (hq_head.symm.trans hq_last)).elim
              | cons b r' => simp
          have hq_sum : (q.map lam).sum = lam t + c_tu + lam u := by
            have hs := sum_map_eq_head_add_internal_add_last lam hq_ne hq_len2
            rw [hq_head, hq_last, hq_int] at hs; exact hs
          let wcyc : List (Fin n) := segV ++ q
          have hwcyc_ne : wcyc ≠ [] := List.append_ne_nil_of_left_ne_nil hsegV_ne _
          have hwcyc_walk : IsWalk D wcyc :=
            isWalk_append_arc' hsegV_ne hq_ne hsegV_walk hq_walk
              (by rw [hsegV_last, hq_head]; exact hvt)
          have hwcyc_close : D.adj (wcyc.getLast hwcyc_ne) (wcyc.head hwcyc_ne) := by
            rw [List.getLast_append_of_ne_nil _ hq_ne, hq_last,
              List.head_append_of_ne_nil hsegV_ne, hsegV_head]
            exact hs_head
          have hge := closedWalk_toll_ge hlam_toll hwcyc_ne hwcyc_walk hwcyc_close
          simp only [wcyc, List.map_append, List.sum_append, hsegV_sum, hq_sum] at hge
          linarith
  have hih := ih R.card hR_card_lt hR_card_pos D' w' lam' δ (g - L)
    (fun k => hw_pos (eR k).1) (fun k => hlam_bnds (eR k).1) (le_of_lt hδ_pos) (by linarith)
    hlam'_toll hdeg'
  have hR_sum : ∑ k : Fin R.card, w' k * lam' k = S - ∑ a ∈ A, w a * lam a := by
    rw [Equiv.sum_comp eR (fun v : {v : Fin n // v ∈ R} => w v.1 * lam v.1),
      Finset.univ_eq_attach, Finset.sum_attach R (fun v => w v * lam v)]
    have huniv : A ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hsp := Finset.sum_union (f := fun v => w v * lam v)
      (disjoint_sdiff_self_right : Disjoint A (Finset.univ \ A))
    change ∑ v ∈ A ∪ R, w v * lam v =
      (∑ v ∈ A, w v * lam v) + ∑ v ∈ R, w v * lam v at hsp
    rw [huniv] at hsp
    dsimp only [S]; linarith
  have hsqrt_le : Real.sqrt (g - L) ≤ x - L / (2 * x) := by
    have hpos : 0 ≤ x - L / (2 * x) := by
      rw [sub_nonneg, div_le_iff₀ (by linarith)]; nlinarith
    rw [Real.sqrt_le_iff]
    refine ⟨hpos, ?_⟩
    have hid : (x - L / (2 * x)) ^ 2 - (g - L) = (L / (2 * x)) ^ 2 := by
      rw [← hx_sq]; field_simp [ne_of_gt hx_pos]; ring
    nlinarith [sq_nonneg (L / (2 * x))]
  have hcoef_ge : g - 4 * x - L * (1 - 2 / x) ≤ g - L - 4 * Real.sqrt (g - L) := by
    have : L * (1 - 2 / x) = L - 4 * (L / (2 * x)) := by field_simp [ne_of_gt hx_pos]; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef_ge (le_of_lt hδ_pos)
  linarith

/-- Core strong-induction proof of `(P7)` on `Fin n` with strictly positive weights. -/
private theorem independent_vertex_toll_contraction_pos_fin :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (D : Digraph (Fin n)) (w lam : Fin n → ℝ) (δ g : ℝ),
      (∀ i, 0 < w i) → (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) →
      0 ≤ δ → 0 < g → HasCycleTollGe D lam g →
      (∀ i, δ ≤ wOutDeg D w i) →
      (g - 4 * Real.sqrt g) * δ ≤ ∑ i : Fin n, w i * lam i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1 D w lam δ g hw_pos hlam_bnds hδ0 hg0 hlam_toll hdeg
    set S : ℝ := ∑ i : Fin n, w i * lam i
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ =>
      mul_nonneg (le_of_lt (hw_pos i)) (hlam_bnds i).1
    rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
    · simpa using hS_nn
    set x : ℝ := Real.sqrt g
    have hx_pos : 0 < x := Real.sqrt_pos.mpr hg0
    have hx_sq : x ^ 2 = g := Real.sq_sqrt (le_of_lt hg0)
    -- Regime 1: `x ≤ 4`
    by_cases hx4 : x ≤ 4
    · have hcoef : g - 4 * x ≤ 0 := by nlinarith
      have hmul : (g - 4 * x) * δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcoef (le_of_lt hδ_pos)
      linarith
    have hx4_gt : 4 < x := lt_of_not_ge hx4
    -- Regime 2: `4 < x ≤ 21 / 2` via `variable_price_variance_one_fifth`
    by_cases hx21 : x ≤ 21 / 2
    · let z : Fin n → ℝ := fun i => 2 * lam i / g
      have hz_bnds : ∀ i, 0 ≤ z i ∧ z i ≤ 1 := fun i => by
        have hg16 : 16 < g := by nlinarith
        dsimp only [z]
        refine ⟨div_nonneg (by linarith [(hlam_bnds i).1]) (le_of_lt hg0), ?_⟩
        rw [div_le_one hg0]; linarith [(hlam_bnds i).2]
      have hz_feas : IsFeasibleCyclePrice D z := by
        refine ⟨fun i => (hz_bnds i).1, fun c hc => ?_⟩
        have hge := hlam_toll.2 c hc
        have hsum : (c.map z).sum = (2 / g) * (c.map lam).sum := by
          clear hge hc
          induction c with
          | nil => simp
          | cons a t ihc =>
            simp only [List.map_cons, List.sum_cons, ihc, z]; ring
        rw [hsum]
        have hmul := mul_le_mul_of_nonneg_left hge (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hg0))
        have hcancel : 2 / g * g = 2 := by field_simp [hg0.ne']
        linarith
      have hW_pos : 0 < ∑ i : Fin n, w i :=
        Finset.sum_pos (fun i _ => hw_pos i) (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (by omega)))
      have hY := (variable_price_variance_one_fifth D (fun i => le_of_lt (hw_pos i)) hW_pos
        hz_bnds hz_feas (fun i _ => hdeg i)).2
      have hY_ub : ∑ i : Fin n, w i * (z i - z i * (1 - z i) / 5) ≤
          ((2 / g) * (4 + 2 / g) / 5) * S := by
        dsimp only [S]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hzi_ub : z i ≤ 2 / g := by
          dsimp only [z]; exact div_le_div_of_nonneg_right (by linarith [(hlam_bnds i).2]) (le_of_lt hg0)
        have h1 : z i - z i * (1 - z i) / 5 = z i * (4 + z i) / 5 := by ring
        have h2 : z i * (4 + z i) / 5 ≤ z i * (4 + 2 / g) / 5 := by
          have := mul_le_mul_of_nonneg_left (show 4 + z i ≤ 4 + 2 / g by linarith) (hz_bnds i).1
          linarith
        have h3 : z i * (4 + 2 / g) / 5 = ((2 / g) * (4 + 2 / g) / 5) * lam i := by
          dsimp only [z]; ring
        have h4 := mul_le_mul_of_nonneg_left (h1 ▸ h2) (le_of_lt (hw_pos i))
        rw [h3] at h4
        linarith
      have hpoly := toll_base_range_poly (le_of_lt hx4_gt) hx21
      rw [hx_sq] at hpoly
      have hD_nn : 0 ≤ g - 4 * x := by nlinarith
      calc (g - 4 * x) * δ
          ≤ (g - 4 * x) * (((2 / g) * (4 + 2 / g) / 5) * S) :=
            mul_le_mul_of_nonneg_left (le_trans hY hY_ub) hD_nn
        _ = ((g - 4 * x) * (2 / g) * (4 + 2 / g) / 5) * S := by ring
        _ ≤ 1 * S := mul_le_mul_of_nonneg_right hpoly hS_nn
        _ = S := one_mul S
    -- Regime 3: `x > 21 / 2`
    have hx21_gt : 21 / 2 < x := lt_of_not_ge hx21
    -- Since `δ > 0`, every vertex has a nonempty out-neighborhood, hence a cycle exists and `S > 0`
    have hout_ne : ∀ v : Fin n, (D.outN {v}).Nonempty := fun v => by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : wOutDeg D w v = 0 := by unfold wOutDeg wSet; rw [hemp, Finset.sum_empty]
      linarith [hdeg v]
    have hS_pos : 0 < S := by
      rcases eq_or_lt_of_le hS_nn with hS0 | hSp
      · exfalso
        have hall0 : ∀ i : Fin n, lam i = 0 := fun i => by
          have ht : w i * lam i = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
              mul_nonneg (le_of_lt (hw_pos j)) (hlam_bnds j).1).1 hS0.symm i (Finset.mem_univ i)
          rcases mul_eq_zero.1 ht with hw0 | hl0
          · linarith [hw_pos i]
          · exact hl0
        obtain ⟨c, hc⟩ := exists_directedCycle_of_pos_outDeg hn1 D hout_ne
        have hge := hlam_toll.2 c hc
        have hc0 : (c.map lam).sum = 0 := by
          clear hge hc
          induction c with
          | nil => simp
          | cons a t ihc => simp [hall0 a, ihc]
        linarith
      · exact hSp
    set Dval : ℝ := g - 4 * x
    have hDval_gt1 : 1 < Dval := by dsimp only [Dval]; nlinarith
    have hDval_pos : 0 < Dval := by linarith
    set μ : ℝ := 1 / (Dval - 1)
    have hμ_pos : 0 < μ := div_pos zero_lt_one (by linarith)
    set d : ℝ := 5 * x / 4
    have hd_pos : 0 < d := by dsimp only [d]; linarith
    have hd3_lt_g : d + 3 < g := by dsimp only [d]; nlinarith
    -- Eq. `(P8)` via `variable_residence_integral_bound`
    let h : Fin n → Fin n → ℝ := fun i j =>
      match minInternalToll D lam i j with
      | none => 0
      | some c => min (lam j) (max (d - c) 0)
    have hP8 : ∀ i : Fin n, (d - μ * d ^ 2 / 2) * δ ≤ ∑ j ∈ Finset.univ.erase i, w j * h i j := by
      intro i
      let f : Fin n → ℝ := fun j => lam j / Dval
      have hf0 : ∀ j, 0 ≤ f j := fun j => div_nonneg (hlam_bnds j).1 (le_of_lt hDval_pos)
      have hf1 : ∀ j, f j ≤ 1 := fun j => (div_le_one hDval_pos).2 (by linarith [(hlam_bnds j).2])
      have hind : ∀ Sset : Finset (Fin n), Sset.Nonempty → i ∉ Sset →
          ∃ u ∈ Sset, wSet w (D.outN {u} ∩ Sset) ≤ ∑ j ∈ Sset, w j * f j := by
        intro Sset hSne hiS
        have hScard_pos : 1 ≤ Sset.card := Finset.one_le_card.mpr hSne
        have hScard_lt : Sset.card < n := by
          have hsub : Sset ⊂ Finset.univ :=
            Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ Sset, fun h => hiS (h ▸ Finset.mem_univ i)⟩
          simpa using Finset.card_lt_card hsub
        let e : Fin Sset.card ≃ {v : Fin n // v ∈ Sset} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe Sset)).symm
        let D' := inducedFinDigraph D Sset e
        let w' : Fin Sset.card → ℝ := fun k => w (e k).1
        let lam' : Fin Sset.card → ℝ := fun k => lam (e k).1
        have hne_fin : (Finset.univ : Finset (Fin Sset.card)).Nonempty :=
          Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (by omega))
        obtain ⟨k₀, _, hk₀_min⟩ := Finset.univ.exists_min_image (wOutDeg D' w') hne_fin
        have hδS_nn : 0 ≤ wOutDeg D' w' k₀ := by
          unfold wOutDeg wSet
          exact Finset.sum_nonneg fun k _ => le_of_lt (hw_pos (e k).1)
        have hlam'_toll : HasCycleTollGe D' lam' g :=
          hasCycleTollGe_pullback (fun k => (e k).1)
            (fun a b h => e.injective (Subtype.ext h)) (fun _ _ hadj => hadj) hlam_toll
        have hih := ih Sset.card hScard_lt hScard_pos D' w' lam' (wOutDeg D' w' k₀) g
          (fun k => hw_pos (e k).1) (fun k => hlam_bnds (e k).1) hδS_nn hg0 hlam'_toll
          (fun k => hk₀_min k (Finset.mem_univ k))
        have hsum_eq : ∑ k : Fin Sset.card, w' k * lam' k = ∑ j ∈ Sset, w j * lam j := by
          rw [Equiv.sum_comp e (fun v : {v : Fin n // v ∈ Sset} => w v.1 * lam v.1),
            Finset.univ_eq_attach, Finset.sum_attach Sset (fun j => w j * lam j)]
        have hdiv : wOutDeg D' w' k₀ ≤ (∑ j ∈ Sset, w j * lam j) / Dval := by
          rw [le_div_iff₀' hDval_pos]
          dsimp only [Dval]; linarith
        refine ⟨(e k₀).1, (e k₀).2, ?_⟩
        rw [← wOutDeg_inducedFinDigraph D w Sset e k₀]
        have hf_sum : (∑ j ∈ Sset, w j * lam j) / Dval = ∑ j ∈ Sset, w j * f j := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by dsimp only [f]; ring
        linarith
      have hres := variable_residence_integral_bound D (fun v => le_of_lt (hw_pos v)) hlam_toll
        hf0 hf1 hdeg i (le_of_lt hd_pos) (by linarith [(hlam_bnds i).2]) hμ_pos hind
      have hf_le_exp : ∀ j : Fin n, f j ≤ 1 - Real.exp (-μ * lam j) := fun j => by
        have h1 : 1 + μ * lam j ≤ Real.exp (μ * lam j) := by linarith [Real.add_one_le_exp (μ * lam j)]
        have hpos1 : 0 < 1 + μ * lam j := by
          have : 0 ≤ μ * lam j := mul_nonneg (le_of_lt hμ_pos) (hlam_bnds j).1; linarith
        have hinv : Real.exp (-μ * lam j) ≤ 1 / (1 + μ * lam j) := by
          rw [le_div_iff₀ hpos1]
          have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-μ * lam j)))
          have h1' : Real.exp (-μ * lam j) * Real.exp (μ * lam j) = 1 := by
            rw [← Real.exp_add]; simp
          linarith
        have hrat : lam j / Dval ≤ 1 - 1 / (1 + μ * lam j) := by
          have hsub : 1 - 1 / (1 + μ * lam j) = lam j / (Dval - 1 + lam j) := by
            dsimp only [μ]
            have hD1 : Dval - 1 ≠ 0 := ne_of_gt (by linarith)
            have hD1b : Dval - 1 + lam j ≠ 0 := ne_of_gt (by linarith [(hlam_bnds j).1])
            field_simp [hD1, hD1b, hpos1.ne']
            ring
          rw [hsub]
          have hden_le : Dval - 1 + lam j ≤ Dval := by linarith [(hlam_bnds j).2]
          have hden_pos : 0 < Dval - 1 + lam j := by linarith [(hlam_bnds j).1]
          exact div_le_div_of_nonneg_left (hlam_bnds j).1 hden_pos hden_le
        dsimp only [f]; linarith
      have hrhs_le :
          ∑ j ∈ Finset.univ.erase i, w j * Real.exp (μ * d) *
            (match minInternalToll D lam i j with
              | none => 0
              | some c => residenceKernel μ (lam j) (f j) (d - c)) ≤
          Real.exp (μ * d) * μ * ∑ j ∈ Finset.univ.erase i, w j * h i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        dsimp only [h]
        cases hc : minInternalToll D lam i j with
        | none => simp
        | some c =>
          have hle := residenceKernel_le_min_mul (r := d - c) hμ_pos (hlam_bnds j).1 (hf_le_exp j)
          have hmul := mul_le_mul_of_nonneg_left hle
            (mul_nonneg (le_of_lt (hw_pos j)) (le_of_lt (Real.exp_pos (μ * d))))
          linarith
      have hlhs_ge :
          Real.exp (μ * d) * μ * ((d - μ * d ^ 2 / 2) * δ) ≤ (Real.exp (μ * d) - 1) * δ := by
        have hexp := exp_neg_le_one_sub_add_half_sq (mul_nonneg (le_of_lt hμ_pos) (le_of_lt hd_pos))
        have h1 : μ * d - (μ * d) ^ 2 / 2 ≤ 1 - Real.exp (-(μ * d)) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (μ * d)))
        have h3 : Real.exp (μ * d) * (1 - Real.exp (-(μ * d))) = Real.exp (μ * d) - 1 := by
          have : Real.exp (μ * d) * Real.exp (-(μ * d)) = 1 := by rw [← Real.exp_add]; simp
          linarith
        have h4 : Real.exp (μ * d) * (μ * d - (μ * d) ^ 2 / 2) =
            Real.exp (μ * d) * μ * (d - μ * d ^ 2 / 2) := by ring
        have h5 := mul_le_mul_of_nonneg_right (by linarith : Real.exp (μ * d) * μ * (d - μ * d ^ 2 / 2) ≤
          Real.exp (μ * d) - 1) (le_of_lt hδ_pos)
        linarith
      have hpos_fac : 0 < Real.exp (μ * d) * μ := mul_pos (Real.exp_pos _) hμ_pos
      exact le_of_mul_le_mul_left (le_trans hlhs_ge (le_trans hres hrhs_le)) hpos_fac
    -- Define deleted set `A u L` and prove deletion-shortcutting bound for every `u` and `L ∈ [d+1, d+2]`
    let Aset : Fin n → ℝ → Finset (Fin n) := fun u L =>
      insert u ((Finset.univ.erase u).filter fun a =>
        match minInternalToll D lam a u with
        | none => False
        | some c => lam a + c + lam u ≤ L)
    have hdel_bound : ∀ (u : Fin n) (L : ℝ), d + 1 ≤ L → L ≤ d + 2 →
        (Dval - L * (1 - 2 / x)) * δ ≤ S - ∑ a ∈ Aset u L, w a * lam a := fun u L hL_lo hL_hi =>
      toll_deletion_shortcut_bound D hw_pos hlam_bnds hδ_pos hlam_toll hdeg hout_ne
        (by linarith) (by linarith) ih u
    -- Partition `[d + 1, d + 2]` by all thresholds `lam i + c_{ij} + lam j ∈ (d + 1, d + 2)`
    let pts : Finset ℝ :=
      {d + 1, d + 2} ∪ Finset.univ.biUnion fun i : Fin n =>
        (Finset.univ.erase i).biUnion fun j : Fin n =>
          match minInternalToll D lam i j with
          | none => ∅
          | some c =>
            let τ := lam i + c + lam j
            if d + 1 < τ ∧ τ < d + 2 then {τ} else ∅
    have hlo_pts : d + 1 ∈ pts := by simp [pts]
    have hhi_pts : d + 2 ∈ pts := by simp [pts]
    have hpts_bnds : ∀ t ∈ pts, d + 1 ≤ t ∧ t ≤ d + 2 := by
      intro t ht
      simp only [pts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion] at ht
      rcases ht with (rfl | rfl) | ⟨i, _, j, _, hj⟩
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨by linarith, le_rfl⟩
      · cases hc : minInternalToll D lam i j with
        | none => simp [hc] at hj
        | some c =>
          simp only [hc] at hj
          split_ifs at hj with hcond
          · rw [Finset.mem_singleton.1 hj]; exact ⟨le_of_lt hcond.1, le_of_lt hcond.2⟩
          · simp at hj
    let M : List ℝ := pts.sort (· ≤ ·)
    have hM_perm : M.Perm pts.toList := Finset.sort_perm_toList pts (· ≤ ·)
    have hM_nodup : M.Nodup := hM_perm.nodup_iff.mpr (Finset.nodup_toList _)
    have hM_sorted : M.Pairwise (· ≤ ·) := Finset.pairwise_sort pts (· ≤ ·)
    have hM_mem : ∀ t, t ∈ M ↔ t ∈ pts := fun t => by rw [hM_perm.mem_iff, Finset.mem_toList]
    have hM_len2 : 2 ≤ M.length := by
      rw [hM_perm.length_eq, Finset.length_toList]
      have hsub : ({d + 1, d + 2} : Finset ℝ) ⊆ pts := Finset.subset_union_left
      have hcard2 : ({d + 1, d + 2} : Finset ℝ).card = 2 := Finset.card_pair (by linarith)
      exact hcard2 ▸ Finset.card_le_card hsub
    have hM_strict : ∀ (a b : ℕ) (ha : a < M.length) (hb : b < M.length), a < b → M[a] < M[b] := by
      intro a b ha hb hab
      have hle := List.pairwise_iff_getElem.1 hM_sorted a b ha hb hab
      have hne : M[a] ≠ M[b] := fun heq => by
        have := (List.Nodup.getElem_inj_iff hM_nodup).1 heq; omega
      exact lt_of_le_of_ne hle hne
    have hM0 : M[0]'(by omega) = d + 1 := by
      have hge :=
        (hpts_bnds (M[0]'(by omega)) ((hM_mem _).1 (List.getElem_mem (n := 0) (by omega)))).1
      obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem ((hM_mem (d + 1)).2 hlo_pts)
      by_cases hi0 : idx = 0
      · subst hi0; exact hval
      · linarith [hM_strict 0 idx (by omega) hidx (by omega)]
    have hMlast : M[M.length - 1]'(by omega) = d + 2 := by
      have hle :=
        (hpts_bnds (M[M.length - 1]'(by omega))
          ((hM_mem _).1 (List.getElem_mem (n := M.length - 1) (by omega)))).2
      obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem ((hM_mem (d + 2)).2 hhi_pts)
      by_cases hil : idx = M.length - 1
      · subst hil; exact hval
      · linarith [hM_strict idx (M.length - 1) hidx (by omega) (by omega)]
    have hno_between : ∀ (k : Fin (M.length - 1)) (t : ℝ), t ∈ pts →
        ¬ (M[k.val]'(by omega) < t ∧ t < M[k.val + 1]'(by omega)) := by
      intro k t ht ⟨h1, h2⟩
      obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem ((hM_mem t).2 ht)
      have hlt1 : k.val < idx := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hgt
        · linarith
        · linarith [hM_strict idx k.val hidx (by omega) hgt]
      have hlt2 : idx < k.val + 1 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hgt
        · linarith
        · linarith [hM_strict (k.val + 1) idx (by omega) hidx hgt]
      omega
    let Δ : Fin (M.length - 1) → ℝ := fun k => M[k.val + 1]'(by omega) - M[k.val]'(by omega)
    have hΔ_pos : ∀ k : Fin (M.length - 1), 0 < Δ k := fun k => by
      dsimp only [Δ]; linarith [hM_strict k.val (k.val + 1) (by omega) (by omega) (by omega)]
    have hsum_Δ : ∑ k : Fin (M.length - 1), Δ k = 1 := by
      dsimp only [Δ]
      rw [sorted_list_telescoping M (fun t => t) (by omega), hMlast, hM0]; ring
    have hsum_ΔL : ∑ k : Fin (M.length - 1), Δ k * M[k.val]'(by omega) ≤ d + 3 / 2 := by
      have hpt : ∀ k : Fin (M.length - 1),
          Δ k * M[k.val]'(by omega) ≤
            (M[k.val + 1]'(by omega)) ^ 2 / 2 - (M[k.val]'(by omega)) ^ 2 / 2 := fun k => by
        dsimp only [Δ]
        have hlt := hM_strict k.val (k.val + 1) (by omega) (by omega) (by omega)
        nlinarith
      calc ∑ k : Fin (M.length - 1), Δ k * M[k.val]'(by omega)
          ≤ ∑ k : Fin (M.length - 1),
              ((M[k.val + 1]'(by omega)) ^ 2 / 2 - (M[k.val]'(by omega)) ^ 2 / 2) :=
            Finset.sum_le_sum fun k _ => hpt k
        _ = (M[M.length - 1]'(by omega)) ^ 2 / 2 - (M[0]'(by omega)) ^ 2 / 2 :=
            sorted_list_telescoping M (fun t => t ^ 2 / 2) (by omega)
        _ = d + 3 / 2 := by rw [hMlast, hM0]; ring
    -- Pairwise interval average lower bound: `h i j ≤ lam j * ∑_k Δ k * 1_{i ∈ Aset j M[k]}`
    have hpair_avg : ∀ (i j : Fin n), i ≠ j →
        h i j ≤ lam j * ∑ k : Fin (M.length - 1),
          (if i ∈ Aset j (M[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k := by
      intro i j hij
      dsimp only [h]
      cases hc : minInternalToll D lam i j with
      | none =>
        exact mul_nonneg (hlam_bnds j).1 (Finset.sum_nonneg fun k _ => by
          split_ifs
          · exact mul_nonneg zero_le_one (le_of_lt (hΔ_pos k))
          · simp)
      | some c =>
        set τ : ℝ := lam i + c + lam j
        set a' : ℝ := min (d + 2) (max (d + 1) τ)
        have ha'_le : a' ≤ d + 2 := min_le_left _ _
        have ha'_ge : d + 1 ≤ a' := le_min (by linarith) (le_max_left _ _)
        have ha'_pts : a' ∈ pts := by
          dsimp only [a']
          by_cases h1 : τ ≤ d + 1
          · rw [max_eq_left h1, min_eq_right (by linarith)]; exact hlo_pts
          · by_cases h2 : τ < d + 2
            · rw [max_eq_right (le_of_lt (lt_of_not_ge h1)), min_eq_right (le_of_lt h2)]
              simp only [pts, Finset.mem_union, Finset.mem_biUnion]
              exact Or.inr ⟨i, Finset.mem_univ i, j, Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩,
                by simp [hc, τ, lt_of_not_ge h1, h2]⟩
            · rw [max_eq_right (by linarith), min_eq_left (le_of_not_gt h2)]; exact hhi_pts
        have hsum_eq : ∑ k : Fin (M.length - 1),
            (if i ∈ Aset j (M[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k = (d + 2) - a' := by
          have hstep : ∀ k : Fin (M.length - 1),
              (if i ∈ Aset j (M[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k =
              min (d + 2) (max a' (M[k.val + 1]'(by omega))) -
                min (d + 2) (max a' (M[k.val]'(by omega))) := fun k => by
            have hMk_lt : M[k.val]'(by omega) < d + 2 :=
              lt_of_lt_of_eq (hM_strict k.val (M.length - 1) (by omega) (by omega) (by omega)) hMlast
            have hMk_ge : d + 1 ≤ M[k.val]'(by omega) :=
              (hpts_bnds _ ((hM_mem _).1 (List.getElem_mem _))).1
            have hiff : i ∈ Aset j (M[k.val]'(by omega)) ↔
                a' ≤ M[k.val]'(by omega) ∧ M[k.val]'(by omega) < d + 2 := by
              simp only [Aset, Finset.mem_insert, hij, false_or, Finset.mem_filter, Finset.mem_erase,
                Finset.mem_univ, ne_eq, not_false_eq_true, and_true, true_and, hc, a', min_le_iff,
                max_le_iff]
              constructor
              · intro hle; exact ⟨Or.inr ⟨hMk_ge, hle⟩, hMk_lt⟩
              · rintro ⟨h1 | ⟨_, h2⟩, _⟩
                · linarith
                · exact h2
            simp only [hiff]
            exact breakpoint_step_clamped (g := id) ha'_le
              (hM_strict k.val (k.val + 1) (by omega) (by omega) (by omega))
              (hno_between k a' ha'_pts) (hno_between k (d + 2) hhi_pts)
          simp_rw [hstep]
          rw [sorted_list_telescoping M (fun t => min (d + 2) (max a' t)) (by omega), hMlast, hM0]
          rw [max_eq_right ha'_le, min_self, max_eq_left ha'_ge, min_eq_right ha'_le]
        rw [hsum_eq]
        set hv : ℝ := min (lam j) (max (d - c) 0)
        change hv ≤ lam j * (d + 2 - a')
        have hhv_nn : 0 ≤ hv := le_min (hlam_bnds j).1 (le_max_right _ _)
        rcases eq_or_lt_of_le hhv_nn with h0 | hpos
        · rw [← h0]; exact mul_nonneg (hlam_bnds j).1 (by linarith)
        · have hhv_lam : hv ≤ lam j := min_le_left _ _
          have hhv_dc : hv ≤ d - c := by
            have h1 : hv ≤ max (d - c) 0 := min_le_right _ _
            rcases le_total 0 (d - c) with h | h
            · rwa [max_eq_left h] at h1
            · rw [max_eq_right h] at h1; linarith
          have hτ_le : τ ≤ d + 1 + lam j - hv := by
            dsimp only [τ]; linarith [(hlam_bnds i).2]
          have ha'_ub : a' ≤ d + 1 + lam j - hv := by
            dsimp only [a']
            refine le_trans (min_le_right _ _) (max_le ?_ hτ_le)
            linarith
          have hd2_ge : 1 - lam j + hv ≤ d + 2 - a' := by linarith
          have hmul := mul_le_mul_of_nonneg_left hd2_ge (hlam_bnds j).1
          have hquad : hv ≤ lam j * (1 - lam j + hv) := by
            have hid : lam j * (1 - lam j + hv) - hv = (1 - lam j) * (lam j - hv) := by ring
            have hnn : 0 ≤ (1 - lam j) * (lam j - hv) :=
              mul_nonneg (by linarith [(hlam_bnds j).2]) (by linarith)
            linarith
          linarith
    -- Combine Eq. `(P8)` and `hpair_avg` to bound the weighted average of `S(Aset u M[k])`
    have hE_SA : S * (d - μ * d ^ 2 / 2) * δ ≤
        ∑ k : Fin (M.length - 1), Δ k * ∑ u : Fin n, (w u * lam u) * (∑ a ∈ Aset u (M[k.val]'(by omega)), w a * lam a) := by
      have h1 : S * (d - μ * d ^ 2 / 2) * δ ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * lam i * w j * h i j := by
        calc S * (d - μ * d ^ 2 / 2) * δ
            = ∑ i : Fin n, (w i * lam i) * ((d - μ * d ^ 2 / 2) * δ) := by
                dsimp only [S]; rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ i : Fin n, (w i * lam i) * ∑ j ∈ Finset.univ.erase i, w j * h i j :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hP8 i)
                  (mul_nonneg (le_of_lt (hw_pos i)) (hlam_bnds i).1)
          _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * lam i * w j * h i j :=
              Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * lam i * w j * h i j ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * lam i * w j * lam j *
            ∑ k : Fin (M.length - 1),
              (if i ∈ Aset j (M[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
        have hmul := mul_le_mul_of_nonneg_left (hpair_avg i j hij)
          (mul_nonneg (mul_nonneg (le_of_lt (hw_pos i)) (hlam_bnds i).1) (le_of_lt (hw_pos j)))
        linarith
      have h3 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * lam i * w j * lam j *
            ∑ k : Fin (M.length - 1),
              (if i ∈ Aset j (M[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k ≤
          ∑ k : Fin (M.length - 1), Δ k *
            ∑ u : Fin n, (w u * lam u) * ∑ a ∈ Aset u (M[k.val]'(by omega)), w a * lam a := by
        have hle_all : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * lam i * w j * lam j *
              ∑ k : Fin (M.length - 1),
                (if i ∈ Aset j (M[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k ≤
            ∑ i : Fin n, ∑ j : Fin n, w i * lam i * w j * lam j *
              ∑ k : Fin (M.length - 1),
                (if i ∈ Aset j (M[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k := by
          refine Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ) fun j _ _ =>
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (hw_pos i)) (hlam_bnds i).1)
                (le_of_lt (hw_pos j))) (hlam_bnds j).1)
                (Finset.sum_nonneg fun k _ => by split_ifs <;> [exact mul_nonneg zero_le_one (le_of_lt (hΔ_pos k)); simp])
        have heq_swap : ∑ i : Fin n, ∑ j : Fin n, w i * lam i * w j * lam j *
              ∑ k : Fin (M.length - 1),
                (if i ∈ Aset j (M[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k =
            ∑ k : Fin (M.length - 1), Δ k *
              ∑ u : Fin n, (w u * lam u) * ∑ a ∈ Aset u (M[k.val]'(by omega)), w a * lam a := by
          have hstep0 : ∀ i j : Fin n,
              w i * lam i * w j * lam j * ∑ k : Fin (M.length - 1),
                (if i ∈ Aset j (M[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k =
              ∑ k : Fin (M.length - 1),
                w i * lam i * w j * lam j * ((if i ∈ Aset j (M[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k) :=
            fun _ _ => Finset.mul_sum _ _ _
          simp_rw [hstep0]
          rw [Finset.sum_comm]
          have hstep1 : ∀ j : Fin n,
              ∑ i : Fin n, ∑ k : Fin (M.length - 1),
                w i * lam i * w j * lam j * ((if i ∈ Aset j (M[k.val]'(by omega)) then (1 : ℝ) else 0) * Δ k) =
              ∑ k : Fin (M.length - 1), Δ k * ((w j * lam j) *
                ∑ a ∈ Aset j (M[k.val]'(by omega)), w a * lam a) := fun j => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hfilt : ∑ a ∈ Aset j (M[k.val]'(by omega)), w a * lam a =
                ∑ i : Fin n, if i ∈ Aset j (M[k.val]'(by omega)) then w i * lam i else 0 := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            rw [hfilt, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          simp_rw [hstep1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
        linarith
      linarith
    -- Average the deletion bound over `k` and `u`
    have hE_rem : S * (Dval - (d + 3 / 2) * (1 - 2 / x)) * δ ≤
        ∑ k : Fin (M.length - 1), Δ k *
          ∑ u : Fin n, (w u * lam u) * (S - ∑ a ∈ Aset u (M[k.val]'(by omega)), w a * lam a) := by
      have h1 : ∑ k : Fin (M.length - 1), Δ k *
            ∑ u : Fin n, (w u * lam u) * ((Dval - M[k.val]'(by omega) * (1 - 2 / x)) * δ) ≤
          ∑ k : Fin (M.length - 1), Δ k *
            ∑ u : Fin n, (w u * lam u) * (S - ∑ a ∈ Aset u (M[k.val]'(by omega)), w a * lam a) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
            (hdel_bound u (M[k.val]'(by omega))
              (hpts_bnds _ ((hM_mem _).1 (List.getElem_mem _))).1
              (hpts_bnds _ ((hM_mem _).1 (List.getElem_mem _))).2)
            (mul_nonneg (le_of_lt (hw_pos u)) (hlam_bnds u).1))
          (le_of_lt (hΔ_pos k))
      have hlhs : ∑ k : Fin (M.length - 1), Δ k *
            ∑ u : Fin n, (w u * lam u) * ((Dval - M[k.val]'(by omega) * (1 - 2 / x)) * δ) =
          S * (Dval - (∑ k : Fin (M.length - 1), Δ k * M[k.val]'(by omega)) * (1 - 2 / x)) * δ := by
        have hinner : ∀ k : Fin (M.length - 1),
            Δ k * ∑ u : Fin n, (w u * lam u) * ((Dval - M[k.val]'(by omega) * (1 - 2 / x)) * δ) =
            S * δ * Dval * Δ k - S * δ * (1 - 2 / x) * (Δ k * M[k.val]'(by omega)) := fun k => by
          rw [← Finset.sum_mul]; change Δ k * (S * ((Dval - M[k.val]'(by omega) * (1 - 2 / x)) * δ)) = _
          ring
        simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Δ]
        ring
      have h1m2x_nn : 0 ≤ 1 - 2 / x := by
        rw [sub_nonneg, div_le_one hx_pos]; linarith
      have hmono : S * (Dval - (d + 3 / 2) * (1 - 2 / x)) * δ ≤
          S * (Dval - (∑ k : Fin (M.length - 1), Δ k * M[k.val]'(by omega)) * (1 - 2 / x)) * δ := by
        have hmul1 : (∑ k : Fin (M.length - 1), Δ k * M[k.val]'(by omega)) * (1 - 2 / x) ≤
            (d + 3 / 2) * (1 - 2 / x) := mul_le_mul_of_nonneg_right hsum_ΔL h1m2x_nn
        have hmul2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (show Dval - (d + 3 / 2) * (1 - 2 / x) ≤
            Dval - (∑ k : Fin (M.length - 1), Δ k * M[k.val]'(by omega)) * (1 - 2 / x) by linarith)
            (le_of_lt hS_pos))
          (le_of_lt hδ_pos)
        exact hmul2
      linarith
    -- Add `hE_SA` and `hE_rem`, cancel `S > 0`, and apply `toll_tail_excess_nonneg`
    have hsum_tot :
        (∑ k : Fin (M.length - 1), Δ k *
          ∑ u : Fin n, (w u * lam u) * (∑ a ∈ Aset u (M[k.val]'(by omega)), w a * lam a)) +
        (∑ k : Fin (M.length - 1), Δ k *
          ∑ u : Fin n, (w u * lam u) * (S - ∑ a ∈ Aset u (M[k.val]'(by omega)), w a * lam a)) =
        S * S := by
      rw [← Finset.sum_add_distrib]
      have hcomb : ∀ k : Fin (M.length - 1),
          Δ k * (∑ u : Fin n, (w u * lam u) * (∑ a ∈ Aset u (M[k.val]'(by omega)), w a * lam a)) +
          Δ k * (∑ u : Fin n, (w u * lam u) * (S - ∑ a ∈ Aset u (M[k.val]'(by omega)), w a * lam a)) =
          Δ k * (S * S) := fun k => by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        calc ∑ u : Fin n, ((w u * lam u) * (∑ a ∈ Aset u (M[k.val]'(by omega)), w a * lam a) +
                (w u * lam u) * (S - ∑ a ∈ Aset u (M[k.val]'(by omega)), w a * lam a))
            = ∑ u : Fin n, (w u * lam u) * S := Finset.sum_congr rfl fun u _ => by ring
          _ = S * S := by rw [← Finset.sum_mul]
      simp_rw [hcomb, ← Finset.sum_mul, hsum_Δ, one_mul]
    have hexcess : 0 ≤ d - μ * d ^ 2 / 2 - (d + 3 / 2) * (1 - 2 / x) := by
      have h1 := toll_tail_excess_nonneg hx21_gt
      have hD_eq : Dval = x ^ 2 - 4 * x := by dsimp only [Dval]; rw [hx_sq]
      dsimp only [d, μ] at h1 ⊢
      rwa [hD_eq]
    have hS_sq : S * (Dval * δ) ≤ S * S := by
      have h2 : S * (Dval * δ) ≤ S * (d - μ * d ^ 2 / 2) * δ + S * (Dval - (d + 3 / 2) * (1 - 2 / x)) * δ := by
        have h3 : 0 ≤ S * δ * (d - μ * d ^ 2 / 2 - (d + 3 / 2) * (1 - 2 / x)) :=
          mul_nonneg (mul_nonneg (le_of_lt hS_pos) (le_of_lt hδ_pos)) hexcess
        linarith
      linarith
    exact le_of_mul_le_mul_left hS_sq hS_pos

/-- **Independent Vertex-Toll Contraction Theorem (Eq. `(P7)`):**
For EVERY finite loopless digraph `D`, nonnegative weights `w ≥ 0` (`W > 0`), nonnegative minimum
out-degree floor `δ ≥ 0` (`∀ i, 0 < w i → δ ≤ wOutDeg D w i`), independent vertex tolls
`0 ≤ lam i ≤ 1`, and real threshold `g > 0` with `HasCycleTollGe D lam g`:
`(g - 4 * Real.sqrt g) * δ ≤ ∑ i : V, w i * lam i`. -/
theorem independent_vertex_toll_contraction [Fintype V] [DecidableEq V]
    (D : Digraph V) {w lam : V → ℝ} {δ g : ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hW_pos : 0 < ∑ i : V, w i)
    (hlam_bnds : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1)
    (hδ0 : 0 ≤ δ) (hg0 : 0 < g) (hlam_toll : HasCycleTollGe D lam g)
    (hdeg : ∀ i, 0 < w i → δ ≤ wOutDeg D w i) :
    (g - 4 * Real.sqrt g) * δ ≤ ∑ i : V, w i * lam i := by
  let S : Finset V := Finset.univ.filter fun i => 0 < w i
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ i : V, w i = 0 := fun i => by
      have hnot : ¬ (0 < w i) := fun hpos => by
        have : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hpos⟩
        rw [hemp] at this; exact Finset.notMem_empty i this
      linarith [hw_nn i]
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun i _ => hall0 i]
  have hScard_pos : 1 ≤ S.card := Finset.one_le_card.mpr hSne
  let e : Fin S.card ≃ {v : V // v ∈ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let D' := inducedFinDigraph D S e
  let w' : Fin S.card → ℝ := fun k => w (e k).1
  let lam' : Fin S.card → ℝ := fun k => lam (e k).1
  have hw'_pos : ∀ k, 0 < w' k := fun k => (Finset.mem_filter.1 (e k).2).2
  have hlam'_toll : HasCycleTollGe D' lam' g :=
    hasCycleTollGe_pullback (fun k => (e k).1)
      (fun a b h => e.injective (Subtype.ext h)) (fun _ _ hadj => hadj) hlam_toll
  have hdeg' : ∀ k, δ ≤ wOutDeg D' w' k := fun k => by
    rw [wOutDeg_inducedFinDigraph]
    have hEq : wSet w (D.outN {(e k).1} ∩ S) = wOutDeg D w (e k).1 := by
      unfold wSet wOutDeg
      refine Finset.sum_subset Finset.inter_subset_left fun v hvout hvnot => ?_
      have hvnotS : v ∉ S := fun hvS => hvnot (Finset.mem_inter.2 ⟨hvout, hvS⟩)
      have hle0 : ¬ (0 < w v) := fun hpos => hvnotS (Finset.mem_filter.2 ⟨Finset.mem_univ v, hpos⟩)
      linarith [hw_nn v]
    rw [hEq]
    exact hdeg (e k).1 (hw'_pos k)
  have hres := independent_vertex_toll_contraction_pos_fin S.card hScard_pos D' w' lam' δ g
    hw'_pos (fun k => hlam_bnds (e k).1) hδ0 hg0 hlam'_toll hdeg'
  have hsum_eq : ∑ k : Fin S.card, w' k * lam' k = ∑ i : V, w i * lam i := by
    rw [Equiv.sum_comp e (fun v : {v : V // v ∈ S} => w v.1 * lam v.1), Finset.univ_eq_attach,
      Finset.sum_attach S (fun v => w v * lam v)]
    exact Finset.sum_subset (Finset.subset_univ S) fun v _ hvnot => by
      have hle0 : ¬ (0 < w v) := fun hpos => hvnot (Finset.mem_filter.2 ⟨Finset.mem_univ v, hpos⟩)
      rw [show w v = 0 by linarith [hw_nn v], zero_mul]
  linarith

/-- **Small-Price Corollary of Independent Vertex-Toll Contraction:**
For every finite loopless weighted digraph `(D, w)` and feasible cycle prices `z i ∈ [0, η]` (`η > 0`,
`IsFeasibleCyclePrice D z`), `(2 - 4 * Real.sqrt (2 * η)) * δ ≤ ∑ i, w i * z i`. -/
theorem small_price_toll_bound [Fintype V] [DecidableEq V]
    (D : Digraph V) {w z : V → ℝ} {δ η : ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hW_pos : 0 < ∑ i : V, w i)
    (hη_pos : 0 < η) (hz_bnds : ∀ i, 0 ≤ z i ∧ z i ≤ η)
    (hz_feas : IsFeasibleCyclePrice D z)
    (hδ0 : 0 ≤ δ) (hdeg : ∀ i, 0 < w i → δ ≤ wOutDeg D w i) :
    (2 - 4 * Real.sqrt (2 * η)) * δ ≤ ∑ i : V, w i * z i := by
  let lam : V → ℝ := fun i => z i / η
  have hlam_bnds : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := fun i =>
    ⟨div_nonneg (hz_bnds i).1 (le_of_lt hη_pos), (div_le_one hη_pos).2 (hz_bnds i).2⟩
  have hlam_toll : HasCycleTollGe D lam (2 / η) := by
    refine ⟨fun i => (hlam_bnds i).1, fun c hc => ?_⟩
    have hge := hz_feas.2 c hc
    have hsum : (c.map lam).sum = (c.map z).sum / η := by
      clear hge hc
      induction c with
      | nil => simp
      | cons a t ihc => simp only [List.map_cons, List.sum_cons, ihc, lam, add_div]
    rw [hsum]
    exact div_le_div_of_nonneg_right hge (le_of_lt hη_pos)
  have hres := independent_vertex_toll_contraction D hw_nn hW_pos hlam_bnds hδ0
    (div_pos (by norm_num) hη_pos) hlam_toll hdeg
  have hmul := mul_le_mul_of_nonneg_left hres (le_of_lt hη_pos)
  have hsqrt : η * Real.sqrt (2 / η) = Real.sqrt (2 * η) := by
    calc η * Real.sqrt (2 / η) = Real.sqrt (η ^ 2) * Real.sqrt (2 / η) := by
            rw [Real.sqrt_sq (le_of_lt hη_pos)]
      _ = Real.sqrt (η ^ 2 * (2 / η)) := (Real.sqrt_mul (sq_nonneg η) _).symm
      _ = Real.sqrt (2 * η) := by congr 1; field_simp [ne_of_gt hη_pos]
  have hlhs : η * ((2 / η - 4 * Real.sqrt (2 / η)) * δ) = (2 - 4 * Real.sqrt (2 * η)) * δ := by
    have h1 : η * (2 / η) = 2 := mul_div_cancel₀ 2 hη_pos.ne'
    calc η * ((2 / η - 4 * Real.sqrt (2 / η)) * δ)
        = (η * (2 / η) - 4 * (η * Real.sqrt (2 / η))) * δ := by ring
      _ = (2 - 4 * Real.sqrt (2 * η)) * δ := by rw [h1, hsqrt]
  have hrhs : η * ∑ i : V, w i * lam i = ∑ i : V, w i * z i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by dsimp only [lam]; field_simp [hη_pos.ne']
  linarith

/-- Directed `m`-cycle on `Fin m` (`m ≥ 2`). -/
def dirCycleGraph (m : ℕ) (hm : 2 ≤ m) : Digraph (Fin m) where
  adj i j := j.val = (i.val + 1) % m
  loopless i h := by
    have hi : i.val < m := i.isLt
    by_cases h1 : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · have : i.val + 1 = m := by omega
      rw [this, Nat.mod_self] at h; omega

/-- **Sharpness of the Leading Small-Price Constant `2`:**
For every `m ≥ 2`, on `dirCycleGraph m` with unit weights `w ≡ 1` and constant price
`z ≡ 2 / m` (so `η = 2 / m → 0` as `m → ∞`): `δ = 1`, `IsFeasibleCyclePrice (dirCycleGraph m) z`,
and `∑ i, w i * z i = 2`. -/
theorem small_price_leading_constant_sharp (m : ℕ) (hm : 2 ≤ m) :
    let D := dirCycleGraph m hm
    let w : Fin m → ℝ := fun _ => 1
    let z : Fin m → ℝ := fun _ => 2 / (m : ℝ)
    (∀ i : Fin m, wOutDeg D w i = 1) ∧
    (∀ i : Fin m, 0 ≤ z i ∧ z i ≤ 2 / (m : ℝ)) ∧
    IsFeasibleCyclePrice D z ∧
    ∑ i : Fin m, w i * z i = 2 := by
  dsimp only
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hdeg : ∀ i : Fin m, wOutDeg (dirCycleGraph m hm) (fun _ => (1 : ℝ)) i = 1 := fun i => by
    unfold wOutDeg wSet
    let nxt : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hout : (dirCycleGraph m hm).outN {i} = {nxt} := by
      ext j
      rw [Digraph.mem_outN, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hx, hxj⟩
        rw [Finset.mem_singleton] at hx; rw [hx] at hxj
        exact Fin.ext hxj
      · rintro rfl
        exact ⟨i, Finset.mem_singleton_self i, rfl⟩
    rw [hout, Finset.sum_singleton]
  have hz_feas : IsFeasibleCyclePrice (dirCycleGraph m hm) (fun _ => 2 / (m : ℝ)) := by
    refine ⟨fun _ => div_nonneg (by norm_num) (le_of_lt hm_pos), fun c hc => ?_⟩
    rcases hc with ⟨hc_ne, _, hc_walk, hc_close⟩
    -- Every step advances `val` by `+1 (mod m)`, so returning to `c.head` forces `m ∣ c.length`
    have hmod_step : ∀ (u : List (Fin m)) (hu : u ≠ []),
        IsWalk (dirCycleGraph m hm) u →
        (u.getLast hu).val = ((u.head hu).val + (u.length - 1)) % m := by
      intro u
      induction u with
      | nil => intro h; exact (h rfl).elim
      | cons a t ih =>
        intro hu hw
        cases t with
        | nil => simp [Nat.mod_eq_of_lt a.isLt]
        | cons b r =>
          have h1 := ih (List.cons_ne_nil b r) hw.2
          have hlast : (a :: b :: r).getLast hu = (b :: r).getLast (List.cons_ne_nil b r) :=
            List.getLast_cons (List.cons_ne_nil b r)
          have hb : b.val = (a.val + 1) % m := hw.1
          rw [hlast, h1, List.head_cons, List.head_cons, hb]
          simp only [List.length_cons, Nat.add_sub_cancel]
          rw [Nat.mod_add_mod]
          congr 1; omega
    have hlast_eq := hmod_step c hc_ne hc_walk
    have hret : (c.head hc_ne).val = ((c.getLast hc_ne).val + 1) % m := hc_close
    rw [hlast_eq, Nat.mod_add_mod] at hret
    have hlen_pos : 1 ≤ c.length := List.length_pos_iff.mpr hc_ne
    have hadd : (c.head hc_ne).val + (c.length - 1) + 1 = (c.head hc_ne).val + c.length := by omega
    rw [hadd] at hret
    have hlen_ge_m : m ≤ c.length := by
      by_contra hlt
      push Not at hlt
      have h0 : c.length % m = 0 := by
        have h1 : ((c.head hc_ne).val + c.length) % m = (c.head hc_ne).val % m := by
          rw [← hret, Nat.mod_eq_of_lt (c.head hc_ne).isLt]
        have hdiv : m ∣ c.length := by
          have hsub : (c.head hc_ne).val + c.length ≡ (c.head hc_ne).val [MOD m] := h1
          have h0' := Nat.ModEq.add_left_cancel' (c.head hc_ne).val
            (by simpa [Nat.add_zero] using hsub : (c.head hc_ne).val + c.length ≡ (c.head hc_ne).val + 0 [MOD m])
          exact Nat.dvd_of_mod_eq_zero h0'
        exact Nat.mod_eq_zero_of_dvd hdiv
      rw [Nat.mod_eq_of_lt hlt] at h0
      omega
    have hsum : (c.map fun _ => 2 / (m : ℝ)).sum = (c.length : ℝ) * (2 / (m : ℝ)) := by
      have haux : ∀ l : List (Fin m), (l.map fun _ => 2 / (m : ℝ)).sum = (l.length : ℝ) * (2 / (m : ℝ)) := by
        intro l
        induction l with
        | nil => simp
        | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
            Nat.cast_one, ih]; ring
      exact haux c
    rw [hsum]
    have hlen_r : (m : ℝ) ≤ (c.length : ℝ) := by exact_mod_cast hlen_ge_m
    have hmul := mul_le_mul_of_nonneg_right hlen_r
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hm_pos))
    have hcancel : (m : ℝ) * (2 / (m : ℝ)) = 2 := mul_div_cancel₀ 2 hm_pos.ne'
    linarith
  refine ⟨hdeg, fun _ => ⟨div_nonneg (by norm_num) (le_of_lt hm_pos), le_rfl⟩, hz_feas, ?_⟩
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ 2 hm_pos.ne'

end IndependentVertexToll

end DATG.Core.VariablePriceBalls
