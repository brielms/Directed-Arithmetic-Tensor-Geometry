/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.CutFlow
import DATG.Core.DirectedConnectivity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# DATG.Core.SignedTraversal — Signed Walk Algebra, Prefix Switching & Splitting Criteria

Pure, surface-free signed walk algebra over arbitrary finite directed multigraphs
`(V, E, src, dst)` (allowing parallel edges and loops cleanly):

1. **Signed Steps, Walks & Integer Traversal Costs (`Section 1`):**
   - Signed steps `E × Bool` (`false` = forward along `D`, `true` = backward against `D`),
     walk endpoints (`IsSignedWalk`), reversal (`walkRev`), exact integer traversal costs
     `walkK`, `walkA`, `walkR` (`walkK = walkA + walkR`, `walkR ≡ c (mod 2)`),
     and simple closed circuits (`IsSimpleCircuit`).
   - `split_closed_walk` and `closed_walk_induction`: reduces closed-walk lower bounds
     (`walkA ≥ 1`, `walkR ≥ 2`) and additive-group zero-period properties directly to
     simple circuits (distinguishing 2-step same-edge backtracks from 2-edge circuits).
   - `potential_of_zero_periods` for arbitrary `AddCommGroup` and its `ZMod 2` specialization
     `exists_ordinary_bit_of_even_R`.
   - Acyclicity and topological ordering (`exists_topological_order_of_A_pos`) via
     `DATG.Core.DirectedConnectivity.exists_topological_order_of_acyclic`.
2. **Period-Preserving Binary Prefix Switching (`Section 2`):**
   - Binary prefix predicate `IsPrefixH` and edge-bit switch `switchBit` satisfying
     `c' e = c e + h (src e) - h (dst e)` on every edge.
   - `switch_path_sum`: `walkR c' w = walkR c w + h x - h y` and
     `walkA c' w = walkA c w - h x + h y`, preserving all closed-walk bounds and
     updating ordinary bits by `p' v = xor (p v) (h v)`.
3. **General Splitting Criteria & Simultaneous Marked-Source Coloring (`Section 3`):**
   - Shared mark-free segment cost bound (`segment_walkR_le_one`) and mark-splitting
     cycle decomposition.
   - `split_of_no_short_link_cycle`, `two_mark_switch_and_split`, and `split_of_marked_cost`:
     each outputs both a 3-way arc partition `col : E → Fin 3` whose three single-class
     reversals are all acyclic AND three linear orders `ord : Fin 3 → V ≃ Fin |V|` in
     which every arc goes forward in **exactly 2** of the 3 orders.
   - `simultaneous_dicoloring_of_marked_sources`: yields two disjoint ordinary subsets
     `U₀, U₁` covering `V \ S` such that `U₀ ∪ S` and `U₁ ∪ S` both induce acyclic
     subdigraphs (so every precoloring of `S` extends the same ordinary coloring).
-/

namespace DATG.Core.SignedTraversal

open scoped BigOperators Classical
open DATG.Core.Coverage DATG.Core.DirectedConnectivity

/-! ## Section 1: Signed Steps, Walks, Integer Costs & Closed-Walk Splitting -/

section SignedWalks

variable {V E : Type*}

/-- Coerce a `Bool` bit to `0` (`false`) or `1` (`true`) in `ℤ`. -/
def bitInt (b : Bool) : ℤ :=
  if b then 1 else 0

@[simp] lemma bitInt_false : bitInt false = 0 := rfl
@[simp] lemma bitInt_true : bitInt true = 1 := rfl

lemma bitInt_nonneg (b : Bool) : 0 ≤ bitInt b := by cases b <;> decide
lemma bitInt_le_one (b : Bool) : bitInt b ≤ 1 := by cases b <;> decide

/-- Start vertex of a signed step `(e, rev)`: `src e` if forward, `dst e` if backward. -/
def stepSrc (src dst : E → V) (s : E × Bool) : V :=
  if s.2 then dst s.1 else src s.1

/-- End vertex of a signed step `(e, rev)`: `dst e` if forward, `src e` if backward. -/
def stepDst (src dst : E → V) (s : E × Bool) : V :=
  if s.2 then src s.1 else dst s.1

/-- Reverse a signed step. -/
def stepRev (s : E × Bool) : E × Bool :=
  (s.1, !s.2)

@[simp] lemma stepRev_stepRev (s : E × Bool) : stepRev (stepRev s) = s := by
  cases s; simp [stepRev]

@[simp] lemma stepSrc_stepRev (src dst : E → V) (s : E × Bool) :
    stepSrc src dst (stepRev s) = stepDst src dst s := by
  cases s with | mk e b => cases b <;> rfl

@[simp] lemma stepDst_stepRev (src dst : E → V) (s : E × Bool) :
    stepDst src dst (stepRev s) = stepSrc src dst s := by
  cases s with | mk e b => cases b <;> rfl

/-- Total traversal cost `K`: `1` forward, `2` backward. -/
def stepK (s : E × Bool) : ℤ :=
  if s.2 then 2 else 1

/-- `H`-agreement cost `A`: `1 - c_e` forward, `c_e` backward. -/
def stepA (c : E → Bool) (s : E × Bool) : ℤ :=
  if s.2 then bitInt (c s.1) else 1 - bitInt (c s.1)

/-- Residual cost `R`: `c_e` forward, `2 - c_e` backward. -/
def stepR (c : E → Bool) (s : E × Bool) : ℤ :=
  if s.2 then 2 - bitInt (c s.1) else bitInt (c s.1)

lemma stepK_eq_add (c : E → Bool) (s : E × Bool) :
    stepK s = stepA c s + stepR c s := by
  cases s with | mk e b => cases b <;> cases hc : c e <;> simp [stepK, stepA, stepR, hc]

lemma stepK_pos (s : E × Bool) : 1 ≤ stepK s := by
  cases s with | mk e b => cases b <;> simp [stepK]

lemma stepA_nonneg (c : E → Bool) (s : E × Bool) : 0 ≤ stepA c s := by
  cases s with | mk e b => cases b <;> cases hc : c e <;> simp [stepA, hc]

lemma stepR_nonneg (c : E → Bool) (s : E × Bool) : 0 ≤ stepR c s := by
  cases s with | mk e b => cases b <;> cases hc : c e <;> simp [stepR, hc]

lemma stepA_add_rev (c : E → Bool) (s : E × Bool) :
    stepA c s + stepA c (stepRev s) = 1 := by
  cases s with | mk e b => cases b <;> cases hc : c e <;> simp [stepA, stepRev, hc]

lemma stepR_add_rev (c : E → Bool) (s : E × Bool) :
    stepR c s + stepR c (stepRev s) = 2 := by
  cases s with | mk e b => cases b <;> cases hc : c e <;> simp [stepR, stepRev, hc]

lemma stepK_add_rev (s : E × Bool) :
    stepK s + stepK (stepRev s) = 3 := by
  cases s with | mk e b => cases b <;> simp [stepK, stepRev]

lemma stepR_emod_two (c : E → Bool) (s : E × Bool) :
    stepR c s % 2 = bitInt (c s.1) := by
  cases s with | mk e b => cases b <;> cases hc : c e <;> simp [stepR, hc]

lemma stepR_zmod_two (c : E → Bool) (s : E × Bool) :
    (stepR c s : ZMod 2) = if c s.1 then 1 else 0 := by
  cases s with | mk e b => cases b <;> cases hc : c e <;> (simp [stepR, hc]; try decide)

/-- A signed walk `w` from vertex `u` to vertex `v` in `(V, E, src, dst)`. -/
def IsSignedWalk (src dst : E → V) : V → V → List (E × Bool) → Prop
  | u, v, [] => u = v
  | u, v, s :: ws => stepSrc src dst s = u ∧ IsSignedWalk src dst (stepDst src dst s) v ws

/-- Reverse a signed walk. -/
def walkRev (w : List (E × Bool)) : List (E × Bool) :=
  (w.map stepRev).reverse

/-- Total `K`-cost of a signed walk. -/
def walkK (w : List (E × Bool)) : ℤ :=
  (w.map stepK).sum

/-- Total `A`-cost of a signed walk. -/
def walkA (c : E → Bool) (w : List (E × Bool)) : ℤ :=
  (w.map (stepA c)).sum

/-- Total `R`-cost of a signed walk. -/
def walkR (c : E → Bool) (w : List (E × Bool)) : ℤ :=
  (w.map (stepR c)).sum

@[simp] lemma walkK_nil : walkK ([] : List (E × Bool)) = 0 := rfl
@[simp] lemma walkA_nil (c : E → Bool) : walkA c [] = 0 := rfl
@[simp] lemma walkR_nil (c : E → Bool) : walkR c [] = 0 := rfl

@[simp] lemma walkK_cons (s : E × Bool) (ws : List (E × Bool)) :
    walkK (s :: ws) = stepK s + walkK ws := rfl

@[simp] lemma walkA_cons (c : E → Bool) (s : E × Bool) (ws : List (E × Bool)) :
    walkA c (s :: ws) = stepA c s + walkA c ws := rfl

@[simp] lemma walkR_cons (c : E → Bool) (s : E × Bool) (ws : List (E × Bool)) :
    walkR c (s :: ws) = stepR c s + walkR c ws := rfl

@[simp] lemma walkK_append (w₁ w₂ : List (E × Bool)) :
    walkK (w₁ ++ w₂) = walkK w₁ + walkK w₂ := by
  simp [walkK]

@[simp] lemma walkA_append (c : E → Bool) (w₁ w₂ : List (E × Bool)) :
    walkA c (w₁ ++ w₂) = walkA c w₁ + walkA c w₂ := by
  simp [walkA]

@[simp] lemma walkR_append (c : E → Bool) (w₁ w₂ : List (E × Bool)) :
    walkR c (w₁ ++ w₂) = walkR c w₁ + walkR c w₂ := by
  simp [walkR]

lemma walkK_eq_add (c : E → Bool) (w : List (E × Bool)) :
    walkK w = walkA c w + walkR c w := by
  induction w with
  | nil => simp
  | cons s ws ih => simp [stepK_eq_add c s, ih]; ring

lemma walkA_nonneg (c : E → Bool) (w : List (E × Bool)) : 0 ≤ walkA c w := by
  induction w with
  | nil => simp
  | cons s ws ih =>
    have := stepA_nonneg c s
    simp only [walkA_cons]; omega

lemma walkR_nonneg (c : E → Bool) (w : List (E × Bool)) : 0 ≤ walkR c w := by
  induction w with
  | nil => simp
  | cons s ws ih =>
    have := stepR_nonneg c s
    simp only [walkR_cons]; omega

lemma walkK_ge_length (w : List (E × Bool)) : (w.length : ℤ) ≤ walkK w := by
  induction w with
  | nil => simp
  | cons s ws ih =>
    have := stepK_pos s
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, walkK_cons]
    omega

lemma isSignedWalk_append {src dst : E → V} {u v z : V} {w₁ w₂ : List (E × Bool)}
    (h₁ : IsSignedWalk src dst u v w₁) (h₂ : IsSignedWalk src dst v z w₂) :
    IsSignedWalk src dst u z (w₁ ++ w₂) := by
  induction w₁ generalizing u with
  | nil => simpa [IsSignedWalk] using h₁ ▸ h₂
  | cons s ws ih => exact ⟨h₁.1, ih h₁.2⟩

lemma isSignedWalk_split_append {src dst : E → V} {u z : V} {w₁ w₂ : List (E × Bool)}
    (h : IsSignedWalk src dst u z (w₁ ++ w₂)) :
    ∃ v : V, IsSignedWalk src dst u v w₁ ∧ IsSignedWalk src dst v z w₂ := by
  induction w₁ generalizing u with
  | nil => exact ⟨u, rfl, h⟩
  | cons s ws ih =>
    obtain ⟨v, hv₁, hv₂⟩ := ih h.2
    exact ⟨v, ⟨h.1, hv₁⟩, hv₂⟩

lemma isSignedWalk_end_unique {src dst : E → V} {u v₁ v₂ : V} {w : List (E × Bool)}
    (h₁ : IsSignedWalk src dst u v₁ w) (h₂ : IsSignedWalk src dst u v₂ w) : v₁ = v₂ := by
  induction w generalizing u with
  | nil => exact h₁.symm.trans h₂
  | cons s ws ih => exact ih h₁.2 h₂.2

lemma isSignedWalk_head_eq {src dst : E → V} {u v : V} {s : E × Bool} {ws : List (E × Bool)}
    (h : IsSignedWalk src dst u v (s :: ws)) : stepSrc src dst s = u :=
  h.1

lemma isSignedWalk_rev {src dst : E → V} {u v : V} {w : List (E × Bool)}
    (h : IsSignedWalk src dst u v w) :
    IsSignedWalk src dst v u (walkRev w) := by
  induction w generalizing u with
  | nil => simpa [walkRev, IsSignedWalk] using h.symm
  | cons s ws ih =>
    simp only [walkRev, List.map_cons, List.reverse_cons]
    refine isSignedWalk_append (ih h.2) ?_
    exact ⟨by simp [stepSrc_stepRev], by simp [IsSignedWalk, stepDst_stepRev, h.1]⟩

/-- List of vertices traversed by a walk `w` starting at `u` (including the final vertex). -/
def walkVerts (src dst : E → V) (u : V) : List (E × Bool) → List V
  | [] => [u]
  | s :: ws => u :: walkVerts src dst (stepDst src dst s) ws

lemma mem_walkVerts_self (src dst : E → V) (u : V) (w : List (E × Bool)) :
    u ∈ walkVerts src dst u w := by
  cases w <;> simp [walkVerts]

lemma mem_walkVerts_end {src dst : E → V} {u v : V} {w : List (E × Bool)}
    (h : IsSignedWalk src dst u v w) : v ∈ walkVerts src dst u w := by
  induction w generalizing u with
  | nil => simp [walkVerts]; exact h.symm
  | cons s ws ih => exact List.mem_cons_of_mem _ (ih h.2)

lemma mem_walkVerts_append {src dst : E → V} {u v : V} {w₁ w₂ : List (E × Bool)}
    (h₁ : IsSignedWalk src dst u v w₁) {x : V} :
    x ∈ walkVerts src dst u (w₁ ++ w₂) ↔
      x ∈ walkVerts src dst u w₁ ∨ x ∈ walkVerts src dst v w₂ := by
  induction w₁ generalizing u with
  | nil =>
    have huv : u = v := h₁
    subst huv
    simp only [List.nil_append, walkVerts, List.mem_singleton]
    exact ⟨fun hx => Or.inr hx, fun h => h.elim (fun hx => hx ▸ mem_walkVerts_self _ _ _ _) id⟩
  | cons s ws ih =>
    simp only [List.cons_append, walkVerts, List.mem_cons]
    rw [ih h₁.2]
    tauto

lemma mem_walkVerts_iff_of_closed {src dst : E → V} {u : V} {w : List (E × Bool)}
    (hne : w ≠ []) (hw : IsSignedWalk src dst u u w) {x : V} :
    x ∈ walkVerts src dst u w ↔ x ∈ w.map (stepSrc src dst) := by
  suffices ∀ {a b : V} {l : List (E × Bool)}, IsSignedWalk src dst a b l →
      (x ∈ walkVerts src dst a l ↔ x = b ∨ x ∈ l.map (stepSrc src dst)) by
    rw [this hw]
    cases w with
    | nil => exact (hne rfl).elim
    | cons s ws =>
      simp only [List.map_cons, List.mem_cons, hw.1]
      tauto
  intro a b l hl
  induction l generalizing a with
  | nil =>
    have hab : a = b := hl
    subst hab; simp [walkVerts]
  | cons s ws ih =>
    simp only [walkVerts, List.map_cons, List.mem_cons, hl.1]
    rw [ih hl.2]
    tauto

lemma mem_walkVerts_rev {src dst : E → V} {u v : V} {w : List (E × Bool)}
    (hw : IsSignedWalk src dst u v w) {x : V} :
    x ∈ walkVerts src dst v (walkRev w) ↔ x ∈ walkVerts src dst u w := by
  induction w generalizing u with
  | nil =>
    have huv : u = v := hw
    subst huv
    simp [walkRev, walkVerts]
  | cons s ws ih =>
    simp only [walkRev, List.map_cons, List.reverse_cons]
    have hrev := isSignedWalk_rev hw.2
    rw [show (List.map stepRev ws).reverse = walkRev ws from rfl,
      mem_walkVerts_append hrev, ih hw.2]
    simp only [walkVerts, stepDst_stepRev, hw.1, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | rfl | rfl)
      · exact Or.inr h
      · exact Or.inr (mem_walkVerts_self _ _ _ _)
      · exact Or.inl rfl
    · rintro (rfl | h)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl h

lemma stepDst_mem_map_stepSrc_of_closed {src dst : E → V} {u : V} {w : List (E × Bool)}
    (hw : IsSignedWalk src dst u u w) {s : E × Bool} (hs : s ∈ w) :
    stepDst src dst s ∈ w.map (stepSrc src dst) := by
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hs
  obtain ⟨v, _, hv₂⟩ := isSignedWalk_split_append hw
  cases w₂ with
  | nil =>
    have hlast : stepDst src dst s = u := hv₂.2
    rw [hlast]
    cases w₁ with
    | nil =>
      simp only [List.nil_append, List.map_cons, List.mem_cons]
      exact Or.inl hw.1.symm
    | cons s₀ ws₀ =>
      simp only [List.cons_append, List.map_cons, List.mem_cons]
      exact Or.inl hw.1.symm
  | cons s' ws' =>
    have hnext : stepSrc src dst s' = stepDst src dst s := hv₂.2.1
    rw [← hnext]
    exact List.mem_map.mpr ⟨s', by simp, rfl⟩

/-- A simple closed signed circuit: nonempty closed walk visiting distinct vertices and using
each edge at most once (excluding 2-step same-edge backtracks). -/
def IsSimpleCircuit (src dst : E → V) (u : V) (w : List (E × Bool)) : Prop :=
  w ≠ [] ∧
  IsSignedWalk src dst u u w ∧
  (w.map (stepSrc src dst)).Nodup ∧
  (w.map Prod.fst).Nodup

private lemma exists_dup_split_map {α β : Type*} (f : α → β) :
    ∀ {l : List α}, ¬ (l.map f).Nodup →
      ∃ l₁ a l₂ b l₃, l = l₁ ++ a :: l₂ ++ b :: l₃ ∧ f a = f b
  | [], h => (h List.nodup_nil).elim
  | x :: xs, h => by
    rw [List.map_cons, List.nodup_cons] at h
    by_cases hx : f x ∈ xs.map f
    · obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hx
      obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hy
      exact ⟨[], x, l₂, y, l₃, by simp, hfy.symm⟩
    · have hxs : ¬ (xs.map f).Nodup := fun hnd => h ⟨hx, hnd⟩
      obtain ⟨l₁, a, l₂, b, l₃, rfl, hab⟩ := exists_dup_split_map f hxs
      exact ⟨x :: l₁, a, l₂, b, l₃, by simp, hab⟩

private lemma not_nodup_of_dup_middle {α : Type*} {l₁ l₂ l₃ : List α} {x : α} :
    ¬ (l₁ ++ x :: l₂ ++ x :: l₃).Nodup := by
  intro h
  rw [List.append_assoc] at h
  have h2 := (List.nodup_append.mp h).2.1
  rw [List.cons_append, List.nodup_cons] at h2
  exact h2.1 (by simp)

/-- **Closed-Walk Splitting Lemma:** Every nonempty closed signed walk `w` at `u` is either
1. a simple circuit (`IsSimpleCircuit`),
2. a 2-step same-edge backtrack `[s, stepRev s]`, or
3. a decomposition into two strictly shorter nonempty closed walks `mid` (at some vertex `v`)
   and `outer` (at `u`) partitioning the steps of `w` as a multiset. -/
theorem split_closed_walk {src dst : E → V} {u : V} {w : List (E × Bool)}
    (hne : w ≠ []) (hw : IsSignedWalk src dst u u w) :
    IsSimpleCircuit src dst u w ∨
    (∃ s : E × Bool, w = [s, stepRev s]) ∨
    (∃ (v : V) (mid outer : List (E × Bool)),
      mid ≠ [] ∧ outer ≠ [] ∧
      mid.length < w.length ∧ outer.length < w.length ∧
      IsSignedWalk src dst v v mid ∧ IsSignedWalk src dst u u outer ∧
      (∀ s ∈ mid, s ∈ w) ∧ (∀ s ∈ outer, s ∈ w) ∧
      ∀ {M : Type*} [AddCommMonoid M] (f : E × Bool → M),
        (w.map f).sum = (mid.map f).sum + (outer.map f).sum) := by
  by_cases hndV : (w.map (stepSrc src dst)).Nodup
  · by_cases hndE : (w.map Prod.fst).Nodup
    · exact Or.inl ⟨hne, hw, hndV, hndE⟩
    · right; left
      obtain ⟨w₁, s₁, w₂, s₂, w₃, rfl, heq⟩ := exists_dup_split_map Prod.fst hndE
      have hne_dir : s₁.2 ≠ s₂.2 := by
        intro hdir
        have hs : s₁ = s₂ := Prod.ext heq hdir
        subst hs
        rw [List.map_append, List.map_cons, List.map_append, List.map_cons] at hndV
        exact not_nodup_of_dup_middle hndV
      have hs₂_rev : s₂ = stepRev s₁ := by
        cases s₁ with | mk e₁ b₁ =>
        cases s₂ with | mk e₂ b₂ =>
        dsimp only at heq hne_dir
        subst heq
        cases b₁ <;> cases b₂ <;> simp_all [stepRev]
      have hw₂_nil : w₂ = [] := by
        cases w₂ with
        | nil => rfl
        | cons s' ws' =>
          exfalso
          have h1 : IsSignedWalk src dst u u (w₁ ++ ((s₁ :: s' :: ws') ++ (s₂ :: w₃))) := by
            simpa [List.append_assoc] using hw
          obtain ⟨_, _, hmid⟩ := isSignedWalk_split_append h1
          obtain ⟨_, hv'1, _⟩ := isSignedWalk_split_append hmid
          have hdst1 : stepSrc src dst s' = stepDst src dst s₁ := hv'1.2.1
          have hsrc2 : stepSrc src dst s₂ = stepDst src dst s₁ := by
            rw [hs₂_rev, stepSrc_stepRev]
          have hdup : ((w₁ ++ [s₁]) ++ s' :: ws' ++ s₂ :: w₃).map (stepSrc src dst) =
              ((w₁ ++ [s₁]).map (stepSrc src dst)) ++
              stepDst src dst s₁ :: ws'.map (stepSrc src dst) ++
              stepDst src dst s₁ :: w₃.map (stepSrc src dst) := by
            simp [hdst1, hsrc2]
          have hrew : w₁ ++ s₁ :: s' :: ws' ++ s₂ :: w₃ = (w₁ ++ [s₁]) ++ s' :: ws' ++ s₂ :: w₃ := by
            simp [List.append_assoc]
          rw [hrew, hdup] at hndV
          exact not_nodup_of_dup_middle hndV
      subst hw₂_nil
      have hw₃_nil : w₃ = [] := by
        cases w₃ with
        | nil => rfl
        | cons s' ws' =>
          exfalso
          have h1 : IsSignedWalk src dst u u (w₁ ++ (s₁ :: s₂ :: s' :: ws')) := by
            simpa [List.append_assoc] using hw
          obtain ⟨_, _, htail⟩ := isSignedWalk_split_append h1
          have hsrc' : stepSrc src dst s' = stepDst src dst s₂ := htail.2.2.1
          have hdst2 : stepDst src dst s₂ = stepSrc src dst s₁ := by
            rw [hs₂_rev, stepDst_stepRev]
          have hdup : (w₁ ++ s₁ :: [] ++ s₂ :: s' :: ws').map (stepSrc src dst) =
              w₁.map (stepSrc src dst) ++ stepSrc src dst s₁ :: [stepSrc src dst s₂] ++
              stepSrc src dst s₁ :: ws'.map (stepSrc src dst) := by
            simp [hsrc', hdst2]
          rw [hdup] at hndV
          exact not_nodup_of_dup_middle hndV
      subst hw₃_nil
      have hw₁_nil : w₁ = [] := by
        cases w₁ with
        | nil => rfl
        | cons s' ws' =>
          exfalso
          have h1 : IsSignedWalk src dst u u ((s' :: ws') ++ [s₁, s₂]) := by
            simpa using hw
          obtain ⟨_, hhead, htail⟩ := isSignedWalk_split_append h1
          have hsrc' : stepSrc src dst s' = u := hhead.1
          have hdst2 : stepDst src dst s₂ = u := htail.2.2
          have hsrc1 : stepSrc src dst s₁ = u := by
            rw [← hdst2, hs₂_rev, stepDst_stepRev]
          have hdup : ((s' :: ws') ++ s₁ :: [] ++ [s₂]).map (stepSrc src dst) =
              [] ++ u :: ws'.map (stepSrc src dst) ++ u :: [stepSrc src dst s₂] := by
            simp [hsrc', hsrc1]
          rw [hdup] at hndV
          exact not_nodup_of_dup_middle hndV
      subst hw₁_nil
      exact ⟨s₁, by simp [hs₂_rev]⟩
  · right; right
    obtain ⟨w₁, s₁, w₂, s₂, w₃, rfl, heq⟩ := exists_dup_split_map (stepSrc src dst) hndV
    let mid : List (E × Bool) := s₁ :: w₂
    let outer : List (E × Bool) := w₁ ++ s₂ :: w₃
    have hsplit : w₁ ++ s₁ :: w₂ ++ s₂ :: w₃ = w₁ ++ (mid ++ (s₂ :: w₃)) := by
      simp [mid, List.append_assoc]
    rw [hsplit] at hw
    obtain ⟨v₁, hw₁, hrest⟩ := isSignedWalk_split_append hw
    obtain ⟨v₂, hmid, hw₃⟩ := isSignedWalk_split_append hrest
    have hv₁ : v₁ = stepSrc src dst s₁ := hmid.1.symm
    have hv₂ : v₂ = stepSrc src dst s₂ := hw₃.1.symm
    have hv : v₁ = v₂ := hv₁.trans (heq.trans hv₂.symm)
    subst hv
    refine ⟨v₁, mid, outer, List.cons_ne_nil _ _, by simp [outer], ?_, ?_, hmid,
      isSignedWalk_append hw₁ hw₃, ?_, ?_, ?_⟩
    · simp only [mid, List.length_append, List.length_cons]; omega
    · simp only [outer, List.length_append, List.length_cons]; omega
    · intro s hs; simp only [mid, List.mem_append, List.mem_cons] at hs ⊢; tauto
    · intro s hs; simp only [outer, List.mem_append, List.mem_cons] at hs ⊢; tauto
    · intro M _ f
      simp only [mid, outer, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      abel

/-- General strong induction over nonempty closed signed walks reducing to simple circuits
and 2-step same-edge backtracks. -/
theorem closed_walk_induction {src dst : E → V} {P : V → List (E × Bool) → Prop}
    (hsimple : ∀ u w, IsSimpleCircuit src dst u w → P u w)
    (hback : ∀ u s, IsSignedWalk src dst u u [s, stepRev s] → P u [s, stepRev s])
    (hcombine : ∀ u v w mid outer,
      IsSignedWalk src dst u u w →
      IsSignedWalk src dst v v mid → IsSignedWalk src dst u u outer →
      (∀ s ∈ mid, s ∈ w) → (∀ s ∈ outer, s ∈ w) →
      (∀ {M : Type*} [AddCommMonoid M] (f : E × Bool → M),
        (w.map f).sum = (mid.map f).sum + (outer.map f).sum) →
      P v mid → P u outer → P u w)
    {u : V} {w : List (E × Bool)} (hne : w ≠ []) (hw : IsSignedWalk src dst u u w) :
    P u w := by
  induction hn : w.length using Nat.strong_induction_on generalizing u w with
  | h n ih =>
    rcases split_closed_walk hne hw with hsc | ⟨s, rfl⟩ |
      ⟨v, mid, outer, hmne, hone, hmlt, holt, hmid, houter, hmsub, hosub, hsum⟩
    · exact hsimple u w hsc
    · exact hback u s hw
    · exact hcombine u v w mid outer hw hmid houter hmsub hosub hsum
        (ih mid.length (hn ▸ hmlt) hmne hmid rfl)
        (ih outer.length (hn ▸ holt) hone houter rfl)

/-- If every simple circuit has `walkA c w ≥ 1`, then EVERY nonempty closed walk has `walkA c w ≥ 1`. -/
theorem closed_walk_A_ge_one_of_simple_circuits {src dst : E → V} {c : E → Bool}
    (h : ∀ u w, IsSimpleCircuit src dst u w → 1 ≤ walkA c w)
    {u : V} {w : List (E × Bool)} (hne : w ≠ []) (hw : IsSignedWalk src dst u u w) :
    1 ≤ walkA c w :=
  closed_walk_induction (P := fun _ w => 1 ≤ walkA c w) h
    (fun _ s _ => by simp [walkA, stepA_add_rev])
    (fun _ _ _ _ _ _ _ _ _ _ hsum h1 h2 => by
      have := hsum (stepA c)
      change walkA c _ = walkA c _ + walkA c _ at this
      omega)
    hne hw

/-- If every simple circuit has `walkR c w ≥ 2`, then EVERY nonempty closed walk has `walkR c w ≥ 2`. -/
theorem closed_walk_R_ge_two_of_simple_circuits {src dst : E → V} {c : E → Bool}
    (h : ∀ u w, IsSimpleCircuit src dst u w → 2 ≤ walkR c w)
    {u : V} {w : List (E × Bool)} (hne : w ≠ []) (hw : IsSignedWalk src dst u u w) :
    2 ≤ walkR c w :=
  closed_walk_induction (P := fun _ w => 2 ≤ walkR c w) h
    (fun _ s _ => by simp [walkR, stepR_add_rev])
    (fun _ _ _ _ _ _ _ _ _ _ hsum h1 h2 => by
      have := hsum (stepR c)
      change walkR c _ = walkR c _ + walkR c _ at this
      omega)
    hne hw

/-- If an antisymmetric step weight `wgt : E × Bool → A` sums to `0` on every simple circuit
avoiding `Avoid`, then it sums to `0` on EVERY closed walk avoiding `Avoid`. -/
theorem closed_walk_sum_zero_of_simple_circuits {src dst : E → V} {A : Type*} [AddCommGroup A]
    (Avoid : Set V) (wgt : E × Bool → A) (hrev : ∀ s, wgt (stepRev s) = -wgt s)
    (hsimple : ∀ u w, IsSimpleCircuit src dst u w →
      (∀ x ∈ w.map (stepSrc src dst), x ∉ Avoid) → (w.map wgt).sum = 0)
    {u : V} {w : List (E × Bool)} (hw : IsSignedWalk src dst u u w)
    (havoid : ∀ x ∈ walkVerts src dst u w, x ∉ Avoid) :
    (w.map wgt).sum = 0 := by
  by_cases hne : w = []
  · subst hne; simp
  · refine closed_walk_induction
      (P := fun a l => (∀ x ∈ l.map (stepSrc src dst), x ∉ Avoid) → (l.map wgt).sum = 0)
      (fun a l hsc hav => hsimple a l hsc hav)
      (fun _ s _ _ => by simp [hrev])
      (fun _ _ l mid outer _ _ _ hmsub hosub hsum h1 h2 hav => by
        rw [hsum wgt,
            h1 (fun x hx => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
              exact hav _ (List.mem_map.mpr ⟨s, hmsub s hs, rfl⟩)),
            h2 (fun x hx => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
              exact hav _ (List.mem_map.mpr ⟨s, hosub s hs, rfl⟩)),
            add_zero])
      hne hw (fun x hx => havoid x ((mem_walkVerts_iff_of_closed hne hw).mpr hx))

/-- **General Additive-Group Zero-Period Potential Lemma:**
For any antisymmetric step weight `wgt : E × Bool → A` (in any `AddCommGroup A`), if every
simple circuit avoiding `Avoid` has zero period, then there exists a vertex potential
`pot : V → A` such that `pot (dst e) - pot (src e) = wgt (e, false)` on every edge
whose endpoints both avoid `Avoid`. -/
theorem potential_of_zero_periods {src dst : E → V} {A : Type*} [AddCommGroup A]
    (Avoid : Set V) (wgt : E × Bool → A) (hrev : ∀ s, wgt (stepRev s) = -wgt s)
    (hsimple : ∀ u w, IsSimpleCircuit src dst u w →
      (∀ x ∈ w.map (stepSrc src dst), x ∉ Avoid) → (w.map wgt).sum = 0) :
    ∃ pot : V → A, ∀ e : E, src e ∉ Avoid → dst e ∉ Avoid →
      pot (dst e) - pot (src e) = wgt (e, false) := by
  have hrev_sum : ∀ w : List (E × Bool), ((walkRev w).map wgt).sum = -(w.map wgt).sum := by
    intro w
    induction w with
    | nil => simp [walkRev]
    | cons s ws ih =>
      simp only [walkRev, List.map_cons, List.reverse_cons, List.map_append, List.sum_append,
        List.sum_cons, List.map_nil, List.sum_nil, add_zero, hrev s]
      rw [show ((ws.map stepRev).reverse.map wgt).sum = -(ws.map wgt).sum from ih]
      abel
  let R : {x : V // x ∉ Avoid} → {x : V // x ∉ Avoid} → Prop := fun x y =>
    ∃ w : List (E × Bool), IsSignedWalk src dst x.1 y.1 w ∧
      ∀ z ∈ walkVerts src dst x.1 w, z ∉ Avoid
  have hR_equiv : Equivalence R :=
    ⟨fun x => ⟨[], rfl, fun z hz => by
        simp only [walkVerts, List.mem_singleton] at hz; exact hz ▸ x.2⟩,
     fun ⟨w, hw, hav⟩ => ⟨walkRev w, isSignedWalk_rev hw,
        fun z hz => hav z ((mem_walkVerts_rev hw).mp hz)⟩,
     fun ⟨w₁, hw₁, hav₁⟩ ⟨w₂, hw₂, hav₂⟩ => ⟨w₁ ++ w₂, isSignedWalk_append hw₁ hw₂,
        fun z hz => ((mem_walkVerts_append hw₁).mp hz).elim (hav₁ z) (hav₂ z)⟩⟩
  let Sset : Setoid {x : V // x ∉ Avoid} := ⟨R, hR_equiv⟩
  let rep : {x : V // x ∉ Avoid} → {x : V // x ∉ Avoid} :=
    fun x => Quotient.out (Quotient.mk Sset x)
  have hrep_rel : ∀ x : {x : V // x ∉ Avoid}, R (rep x) x := fun x =>
    Quotient.exact (Quotient.out_eq (Quotient.mk Sset x))
  let pot : V → A := fun v =>
    if hv : v ∉ Avoid then (((hrep_rel ⟨v, hv⟩).choose).map wgt).sum else 0
  refine ⟨pot, fun e hsu hdv => ?_⟩
  let xu : {x : V // x ∉ Avoid} := ⟨src e, hsu⟩
  let xv : {x : V // x ∉ Avoid} := ⟨dst e, hdv⟩
  have hstep : R xu xv := ⟨[(e, false)], ⟨rfl, rfl⟩, fun z hz => by
    simp only [walkVerts, stepDst, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hsu
    · exact hdv⟩
  have hq : Quotient.mk Sset xu = Quotient.mk Sset xv := Quotient.sound hstep
  have hrep_eq : rep xu = rep xv := by simp only [rep, hq]
  obtain ⟨hwu, havu⟩ := (hrep_rel xu).choose_spec
  obtain ⟨hwv, havv⟩ := (hrep_rel xv).choose_spec
  let wu := (hrep_rel xu).choose
  let wv := (hrep_rel xv).choose
  have hwv' : IsSignedWalk src dst (rep xu).1 (dst e) wv := hrep_eq ▸ hwv
  have havv' : ∀ z ∈ walkVerts src dst (rep xu).1 wv, z ∉ Avoid := hrep_eq ▸ havv
  let cyc : List (E × Bool) := (wu ++ [(e, false)]) ++ walkRev wv
  have h1 : IsSignedWalk src dst (rep xu).1 (dst e) (wu ++ [(e, false)]) :=
    isSignedWalk_append hwu ⟨rfl, rfl⟩
  have hcyc : IsSignedWalk src dst (rep xu).1 (rep xu).1 cyc :=
    isSignedWalk_append h1 (isSignedWalk_rev hwv')
  have hav_cyc : ∀ z ∈ walkVerts src dst (rep xu).1 cyc, z ∉ Avoid := by
    intro z hz
    rcases (mem_walkVerts_append h1).mp hz with hleft | hright
    · rcases (mem_walkVerts_append hwu).mp hleft with h1' | h2'
      · exact havu z h1'
      · simp only [walkVerts, stepDst, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at h2'
        rcases h2' with rfl | rfl <;> assumption
    · exact havv' z ((mem_walkVerts_rev hwv').mp hright)
  have hzero := closed_walk_sum_zero_of_simple_circuits Avoid wgt hrev hsimple hcyc hav_cyc
  simp only [cyc, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, hrev_sum wv] at hzero
  have hpu : pot (src e) = (wu.map wgt).sum := by simp [pot, hsu, wu, xu]
  have hpv : pot (dst e) = (wv.map wgt).sum := by simp [pot, hdv, wv, xv]
  rw [hpu, hpv]
  calc (wv.map wgt).sum - (wu.map wgt).sum
      = ((wu.map wgt).sum + wgt (e, false) + -(wv.map wgt).sum) +
        ((wv.map wgt).sum - (wu.map wgt).sum) := by rw [hzero, zero_add]
    _ = wgt (e, false) := by abel

/-- Specialization of `potential_of_zero_periods` to `ZMod 2`: if every simple circuit avoiding
`S` has even `walkR c w`, then there exists an ordinary bit `p : V → Bool` satisfying
`c e = xor (p (src e)) (p (dst e))` on every edge with both endpoints outside `S`. -/
theorem exists_ordinary_bit_of_even_R {src dst : E → V} {c : E → Bool}
    (S : Finset V)
    (heven : ∀ u w, IsSimpleCircuit src dst u w →
      (∀ x ∈ w.map (stepSrc src dst), x ∉ S) → Even (walkR c w)) :
    ∃ p : V → Bool, ∀ e : E, src e ∉ S → dst e ∉ S → c e = xor (p (src e)) (p (dst e)) := by
  let wgt : E × Bool → ZMod 2 := fun s => if c s.1 then 1 else 0
  have hrev : ∀ s, wgt (stepRev s) = -wgt s := fun s => by
    dsimp only [wgt, stepRev]
    cases c s.1 <;> decide
  have hsum_eq : ∀ w : List (E × Bool), (w.map wgt).sum = (walkR c w : ZMod 2) := by
    intro w
    induction w with
    | nil => simp
    | cons s ws ih =>
      simp only [List.map_cons, List.sum_cons, walkR_cons, Int.cast_add, ih, stepR_zmod_two, wgt]
  obtain ⟨pot, hpot⟩ := potential_of_zero_periods (src := src) (dst := dst) (S : Set V) wgt hrev
    (fun u w hsc hav => by
      rw [hsum_eq w]
      obtain ⟨k, hk⟩ := heven u w hsc (fun x hx => hav x hx)
      rw [hk]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      calc (k : ZMod 2) + (k : ZMod 2) = (2 : ZMod 2) * (k : ZMod 2) := by ring
        _ = 0 := by rw [h2, zero_mul])
  refine ⟨fun v => decide (pot v = 1), fun e hsu hdv => ?_⟩
  have h := hpot e hsu hdv
  dsimp only [wgt] at h
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases (pot (src e)) with ha | ha <;>
    rcases hcases (pot (dst e)) with hb | hb <;>
    cases hc : c e <;>
    rw [ha, hb, hc] at h
  · simp [ha, hb]
  · simp at h
  · simp at h
  · simp [ha, hb]
  · simp at h
  · simp [ha, hb]
  · simp [ha, hb]
  · simp at h

/-- Tail of edge `e` in the orientation `H` induced by bit `c`. -/
def srcH (src dst : E → V) (c : E → Bool) (e : E) : V :=
  if c e then dst e else src e

/-- Head of edge `e` in the orientation `H` induced by bit `c`. -/
def dstH (src dst : E → V) (c : E → Bool) (e : E) : V :=
  if c e then src e else dst e

/-- Every simple circuit having `walkA c w ≥ 1` forces `(src, dst)` to be loopless. -/
lemma loopless_of_simple_circuit_A_pos {src dst : E → V} {c : E → Bool}
    (hA : ∀ u w, IsSimpleCircuit src dst u w → 1 ≤ walkA c w) :
    ∀ e : E, src e ≠ dst e := by
  intro e heq
  let s : E × Bool := (e, !c e)
  have hsc : IsSimpleCircuit src dst (src e) [s] := by
    refine ⟨List.cons_ne_nil _ _, ⟨?_, ?_⟩, by simp, by simp⟩
    · cases hc : c e <;> simp [s, stepSrc, hc, heq]
    · cases hc : c e <;> simp [IsSignedWalk, s, stepDst, hc, heq]
  have h1 := hA (src e) [s] hsc
  cases hc : c e <;> simp [s, walkA, stepA, hc] at h1

/-- Loopless digraph obtained by flipping every edge with `flip e = true`. -/
def flipDigraph (src dst : E → V) (flip : E → Bool) (hloop : ∀ e, src e ≠ dst e) :
    Digraph V where
  adj u v := ∃ e : E, (if flip e then dst e else src e) = u ∧ (if flip e then src e else dst e) = v
  loopless v h := by
    obtain ⟨e, hs, ht⟩ := h
    cases hf : flip e <;> simp [hf] at hs ht
    · exact hloop e (hs.trans ht.symm)
    · exact hloop e (ht.trans hs.symm)

/-- Lift a directed walk in `flipDigraph` to a signed walk whose every step uses `flip`. -/
lemma isDirWalk_to_signedWalk {src dst : E → V} {flip : E → Bool}
    {hloop : ∀ e, src e ≠ dst e} :
    ∀ {p : List V} (hp : p ≠ []),
      IsDirWalk (flipDigraph src dst flip hloop) p →
      ∃ w : List (E × Bool),
        IsSignedWalk src dst (p.head hp) (p.getLast hp) w ∧
        (∀ s ∈ w, s.2 = flip s.1) ∧
        w.map (stepSrc src dst) = p.dropLast
  | [], hp, _ => (hp rfl).elim
  | [u], _, _ => ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim, rfl⟩
  | u :: v :: t, _, hw => by
    obtain ⟨e, heu, hev⟩ := hw.1
    obtain ⟨w, hwalk, hflip, hmap⟩ := isDirWalk_to_signedWalk (List.cons_ne_nil v t) hw.2
    refine ⟨(e, flip e) :: w, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [stepSrc, List.head_cons]; exact heu
    · have hdst : stepDst src dst (e, flip e) = v := by simp only [stepDst]; exact hev
      rw [hdst, List.getLast_cons (List.cons_ne_nil v t)]
      simpa using hwalk
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hsw
      · rfl
      · exact hflip s hsw
    · simp only [List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil v t),
        stepSrc, heu, hmap]

/-- Lift any `IsDirCycle` in `flipDigraph` to an `IsSimpleCircuit` whose every step uses `flip`. -/
theorem isDirCycle_to_simpleCircuit {src dst : E → V} {flip : E → Bool}
    {hloop : ∀ e, src e ≠ dst e} {cyc : List V}
    (hcyc : IsDirCycle (flipDigraph src dst flip hloop) cyc) :
    ∃ (u : V) (w : List (E × Bool)),
      IsSimpleCircuit src dst u w ∧
      (∀ s ∈ w, s.2 = flip s.1) ∧
      w.map (stepSrc src dst) = cyc := by
  rcases hcyc with ⟨hne, hnd, hw, hadj⟩
  obtain ⟨w₁, hwalk₁, hflip₁, hmap₁⟩ := isDirWalk_to_signedWalk hne hw
  obtain ⟨e_last, hlast_u, hlast_v⟩ := hadj
  let s_last : E × Bool := (e_last, flip e_last)
  let w : List (E × Bool) := w₁ ++ [s_last]
  have hw_walk : IsSignedWalk src dst (cyc.head hne) (cyc.head hne) w :=
    isSignedWalk_append hwalk₁ ⟨by simp only [s_last, stepSrc]; exact hlast_u,
      by simp only [IsSignedWalk, s_last, stepDst]; exact hlast_v⟩
  have hw_flip : ∀ s ∈ w, s.2 = flip s.1 := by
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact hflip₁ s h1
    · rw [List.mem_singleton.mp h2]
  have hw_map : w.map (stepSrc src dst) = cyc := by
    simp only [w, List.map_append, List.map_cons, List.map_nil, hmap₁, s_last, stepSrc, hlast_u]
    exact List.dropLast_append_getLast hne
  have hndE : (w.map Prod.fst).Nodup := by
    by_contra hdup
    obtain ⟨l₁, a, l₂, b, l₃, heq, hab⟩ := exists_dup_split_map Prod.fst hdup
    have ha_flip : a.2 = flip a.1 := hw_flip a (by rw [heq]; simp)
    have hb_flip : b.2 = flip b.1 := hw_flip b (by rw [heq]; simp)
    have hs_eq : a = b := Prod.ext hab (ha_flip.trans (by rw [hab, ← hb_flip]))
    subst hs_eq
    have hndV : (w.map (stepSrc src dst)).Nodup := hw_map ▸ hnd
    rw [heq, List.map_append, List.map_cons, List.map_append, List.map_cons] at hndV
    exact not_nodup_of_dup_middle hndV
  exact ⟨cyc.head hne, w, ⟨by simp [w], hw_walk, hw_map ▸ hnd, hndE⟩, hw_flip, hw_map⟩

/-- If every simple circuit has `walkA c w ≥ 1`, then the orientation `H` (`flip := c`) is acyclic. -/
theorem acyclic_orientedDigraph_of_A_pos {src dst : E → V} {c : E → Bool}
    (hA : ∀ u w, IsSimpleCircuit src dst u w → 1 ≤ walkA c w)
    (hloop : ∀ e, src e ≠ dst e) :
    ∀ cyc : List V, ¬ IsDirCycle (flipDigraph src dst c hloop) cyc := by
  intro cyc hcyc
  obtain ⟨u, w, hsc, hflip, _⟩ := isDirCycle_to_simpleCircuit hcyc
  have hrev_walk : IsSignedWalk src dst u u (walkRev w) := isSignedWalk_rev hsc.2.1
  have hrev_ne : walkRev w ≠ [] := by
    simp only [walkRev, ne_eq, List.reverse_eq_nil_iff, List.map_eq_nil_iff]
    exact hsc.1
  have hge := closed_walk_A_ge_one_of_simple_circuits hA hrev_ne hrev_walk
  have hzero : walkA c (walkRev w) = 0 := by
    suffices ∀ l : List (E × Bool), (∀ s ∈ l, s.2 = c s.1) → walkA c (walkRev l) = 0 from
      this w hflip
    intro l hl
    induction l with
    | nil => simp [walkRev]
    | cons s ws ih =>
      simp only [walkRev, List.map_cons, List.reverse_cons, walkA_append]
      have h1 : walkA c [stepRev s] = 0 := by
        have hs := hl s (List.mem_cons_self ..)
        cases s with | mk e b =>
        dsimp only at hs; subst hs
        cases hc : c e <;> simp [walkA, stepA, stepRev, hc]
      rw [show (ws.map stepRev).reverse = walkRev ws from rfl,
        ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), h1, zero_add]
  omega

/-- If every simple circuit has `walkA c w ≥ 1`, then `H` has a topological ordering
`ord : V ≃ Fin |V|` along which every arc of `H` strictly increases. -/
theorem exists_topological_order_of_A_pos [Fintype V] {src dst : E → V} {c : E → Bool}
    (hA : ∀ u w, IsSimpleCircuit src dst u w → 1 ≤ walkA c w) :
    ∃ ord : V ≃ Fin (Fintype.card V),
      ∀ e : E, (ord (srcH src dst c e)).1 < (ord (dstH src dst c e)).1 := by
  have hloop := loopless_of_simple_circuit_A_pos hA
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic (Fintype.card V)
    (flipDigraph src dst c hloop) rfl (acyclic_orientedDigraph_of_A_pos hA hloop)
  refine ⟨ord, fun e => hord (srcH src dst c e) (dstH src dst c e) ⟨e, ?_, ?_⟩⟩
  · cases hc : c e <;> simp [srcH, hc]
  · cases hc : c e <;> simp [dstH, hc]

end SignedWalks

/-! ## Section 2: Period-Preserving Binary Prefix Switching -/

section PrefixSwitching

variable {V E : Type*}

/-- `h : V → Bool` is a prefix of `H` if no arc of `H` enters `{v | h v = true}` from outside. -/
def IsPrefixH (src dst : E → V) (c : E → Bool) (h : V → Bool) : Prop :=
  ∀ e : E, h (dstH src dst c e) = true → h (srcH src dst c e) = true

/-- Prefix-switched edge bit `c' e = xor (c e) (xor (h (src e)) (h (dst e)))`. -/
def switchBit (src dst : E → V) (c : E → Bool) (h : V → Bool) (e : E) : Bool :=
  xor (c e) (xor (h (src e)) (h (dst e)))

/-- Exact integer identity `c'_{uv} = c_{uv} + h(u) - h(v)` under a valid prefix `h`. -/
lemma bitInt_switchBit {src dst : E → V} {c : E → Bool} {h : V → Bool}
    (hh : IsPrefixH src dst c h) (e : E) :
    bitInt (switchBit src dst c h e) = bitInt (c e) + bitInt (h (src e)) - bitInt (h (dst e)) := by
  have he := hh e
  cases hc : c e <;> simp only [srcH, dstH, hc, ↓reduceIte, Bool.false_eq_true] at he
  · cases hs : h (src e) <;> cases hd : h (dst e) <;> simp_all [switchBit, bitInt]
  · cases hs : h (src e) <;> cases hd : h (dst e) <;> simp_all [switchBit, bitInt]

lemma switch_stepR {src dst : E → V} {c : E → Bool} {h : V → Bool}
    (hh : IsPrefixH src dst c h) (s : E × Bool) :
    stepR (switchBit src dst c h) s =
      stepR c s + bitInt (h (stepSrc src dst s)) - bitInt (h (stepDst src dst s)) := by
  have hb := bitInt_switchBit hh s.1
  cases s with | mk e b =>
  dsimp only at hb
  cases b <;> simp only [stepR, stepSrc, stepDst, ↓reduceIte, Bool.false_eq_true] <;> omega

lemma switch_stepA {src dst : E → V} {c : E → Bool} {h : V → Bool}
    (hh : IsPrefixH src dst c h) (s : E × Bool) :
    stepA (switchBit src dst c h) s =
      stepA c s - bitInt (h (stepSrc src dst s)) + bitInt (h (stepDst src dst s)) := by
  have hb := bitInt_switchBit hh s.1
  cases s with | mk e b =>
  dsimp only at hb
  cases b <;> simp only [stepA, stepSrc, stepDst, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- **Exact Path-Sum Telescoping Under Prefix Switching:**
For every signed walk `w` from `x` to `y`,
`walkR c' w = walkR c w + h(x) - h(y)` and `walkA c' w = walkA c w - h(x) + h(y)`. -/
theorem switch_path_sum {src dst : E → V} {c : E → Bool} {h : V → Bool}
    (hh : IsPrefixH src dst c h) {x y : V} {w : List (E × Bool)}
    (hw : IsSignedWalk src dst x y w) :
    walkR (switchBit src dst c h) w = walkR c w + bitInt (h x) - bitInt (h y) ∧
    walkA (switchBit src dst c h) w = walkA c w - bitInt (h x) + bitInt (h y) := by
  induction w generalizing x with
  | nil =>
    have hxy : x = y := hw
    subst hxy
    simp
  | cons s ws ih =>
    obtain ⟨hR, hA⟩ := ih hw.2
    have hsR := switch_stepR hh s
    have hsA := switch_stepA hh s
    rw [hw.1] at hsR hsA
    simp only [walkR_cons, walkA_cons]
    constructor <;> omega

lemma switch_closed_walk_R {src dst : E → V} {c : E → Bool} {h : V → Bool}
    (hh : IsPrefixH src dst c h) {u : V} {w : List (E × Bool)}
    (hw : IsSignedWalk src dst u u w) :
    walkR (switchBit src dst c h) w = walkR c w := by
  have := (switch_path_sum hh hw).1; omega

lemma switch_closed_walk_A {src dst : E → V} {c : E → Bool} {h : V → Bool}
    (hh : IsPrefixH src dst c h) {u : V} {w : List (E × Bool)}
    (hw : IsSignedWalk src dst u u w) :
    walkA (switchBit src dst c h) w = walkA c w := by
  have := (switch_path_sum hh hw).2; omega

lemma switch_ordinary_bit {src dst : E → V} {c : E → Bool} {S : Finset V} {p h : V → Bool}
    (hp : ∀ e : E, src e ∉ S → dst e ∉ S → c e = xor (p (src e)) (p (dst e))) :
    ∀ e : E, src e ∉ S → dst e ∉ S →
      switchBit src dst c h e = xor (xor (p (src e)) (h (src e))) (xor (p (dst e)) (h (dst e))) := by
  intro e hu hv
  simp only [switchBit, hp e hu hv]
  cases p (src e) <;> cases p (dst e) <;> cases h (src e) <;> cases h (dst e) <;> rfl

/-- Any initial threshold of a topological order of `H` is a valid prefix `IsPrefixH`. -/
lemma isPrefixH_of_topological_order {n : ℕ} {src dst : E → V} {c : E → Bool}
    (ord : V ≃ Fin n)
    (hord : ∀ e : E, (ord (srcH src dst c e)).1 < (ord (dstH src dst c e)).1) (k : ℕ) :
    IsPrefixH src dst c (fun v => decide ((ord v).1 ≤ k)) := by
  intro e hd
  simp only [decide_eq_true_eq] at hd ⊢
  have := hord e
  omega

end PrefixSwitching

/-! ## Section 3: General Splitting Criteria & Simultaneous Marked-Source Coloring -/

section SplittingCriteria

variable {V E : Type*}

/-- Canonical 3-way arc partition induced by `(c, S, p)`:
- class `0`: edges with `c e = false` (reversing gives `H.rev`),
- class `1`: bit-1 edges directed into an ordinary bit-1 or out of an ordinary bit-0 when reversed,
- class `2`: the remaining bit-1 edges. -/
noncomputable def splitColor (src dst : E → V) (c : E → Bool) (S : Finset V) (p : V → Bool) (e : E) : Fin 3 :=
  if !c e then 0
  else if (src e ∉ S ∧ p (src e) = true) ∨ (dst e ∉ S ∧ p (dst e) = false) then 1
  else 2

/-- Short-link relation on `S`: distinct marks `x, y ∈ S` linked by a signed walk of `R`-cost `≤ 1`. -/
def HasShortLink (src dst : E → V) (c : E → Bool) (x y : V) : Prop :=
  x ≠ y ∧ ∃ w : List (E × Bool), IsSignedWalk src dst x y w ∧ walkR c w ≤ 1

/-- The short-link digraph on the mark set `S`. -/
def linkDigraph (src dst : E → V) (c : E → Bool) (S : Finset V) : Digraph {v : V // v ∈ S} where
  adj x y := HasShortLink src dst c x.1 y.1
  loopless _ h := h.1 rfl

/-- Shared mark-free step condition for Orientations 1 and 2 (parameterized by `q = p` or `!p`). -/
private def IsSegmentStep (src dst : E → V) (c : E → Bool) (S : Finset V) (q : V → Bool)
    (s : E × Bool) : Prop :=
  (stepR c s = 0 ∧ (stepSrc src dst s ∉ S → stepDst src dst s ∉ S →
      q (stepSrc src dst s) = q (stepDst src dst s))) ∨
  (stepR c s = 1 ∧ (stepSrc src dst s ∉ S → q (stepSrc src dst s) = false) ∧
      (stepDst src dst s ∉ S → q (stepDst src dst s) = true))

/-- Every step of Orientation 1 (`flip e := decide (col e = 1)`) satisfies `IsSegmentStep` with `q = p`. -/
private lemma isSegmentStep_color1 {src dst : E → V} {c : E → Bool} {S : Finset V} {p : V → Bool}
    (hp : ∀ e : E, src e ∉ S → dst e ∉ S → c e = xor (p (src e)) (p (dst e)))
    (e : E) :
    IsSegmentStep src dst c S p (e, decide (splitColor src dst c S p e = 1)) := by
  by_cases hc : c e = false
  · left
    have hcol : splitColor src dst c S p e = 0 := by simp [splitColor, hc]
    have hdec : decide (splitColor src dst c S p e = 1) = false := by rw [hcol]; decide
    refine ⟨by simp [stepR, hdec, hc], fun hu hv => ?_⟩
    simp only [stepSrc, stepDst, hdec, Bool.false_eq_true, ↓reduceIte] at hu hv ⊢
    have hxor := hp e hu hv
    rw [hc] at hxor
    cases h1 : p (src e) <;> cases h2 : p (dst e) <;> rw [h1, h2] at hxor <;> simp at hxor ⊢
  · have hct : c e = true := Bool.eq_true_of_not_eq_false hc
    right
    by_cases hcond : (src e ∉ S ∧ p (src e) = true) ∨ (dst e ∉ S ∧ p (dst e) = false)
    · have hcol : splitColor src dst c S p e = 1 := by simp [splitColor, hct, hcond]
      have hdec : decide (splitColor src dst c S p e = 1) = true := by rw [hcol]; decide
      refine ⟨by simp [stepR, hdec, hct], fun hd => ?_, fun hs => ?_⟩
      · simp only [stepSrc, hdec, ↓reduceIte] at hd ⊢
        rcases hcond with ⟨hsu, hpu⟩ | ⟨_, hpd⟩
        · have hxor := hp e hsu hd
          rw [hct, hpu] at hxor
          cases hpd : p (dst e)
          · rfl
          · rw [hpd] at hxor; simp at hxor
        · exact hpd
      · simp only [stepDst, hdec, ↓reduceIte] at hs ⊢
        rcases hcond with ⟨_, hpu⟩ | ⟨hdv, hpd⟩
        · exact hpu
        · have hxor := hp e hs hdv
          rw [hct, hpd] at hxor
          cases hpu : p (src e)
          · rw [hpu] at hxor; simp at hxor
          · rfl
    · have hcol : splitColor src dst c S p e = 2 := by simp [splitColor, hct, hcond]
      have hdec : decide (splitColor src dst c S p e = 1) = false := by rw [hcol]; decide
      push Not at hcond
      refine ⟨by simp [stepR, hdec, hct], fun hs => ?_, fun hd => ?_⟩
      · simp only [stepSrc, hdec, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        exact Bool.eq_false_iff.mpr (hcond.1 hs)
      · simp only [stepDst, hdec, Bool.false_eq_true, ↓reduceIte] at hd ⊢
        exact Bool.eq_true_of_not_eq_false (hcond.2 hd)

/-- Every step of Orientation 2 (`flip e := decide (col e = 2)`) satisfies `IsSegmentStep` with `q = !p`. -/
private lemma isSegmentStep_color2 {src dst : E → V} {c : E → Bool} {S : Finset V} {p : V → Bool}
    (hp : ∀ e : E, src e ∉ S → dst e ∉ S → c e = xor (p (src e)) (p (dst e)))
    (e : E) :
    IsSegmentStep src dst c S (fun v => !p v) (e, decide (splitColor src dst c S p e = 2)) := by
  by_cases hc : c e = false
  · left
    have hcol : splitColor src dst c S p e = 0 := by simp [splitColor, hc]
    have hdec : decide (splitColor src dst c S p e = 2) = false := by rw [hcol]; decide
    refine ⟨by simp [stepR, hdec, hc], fun hu hv => ?_⟩
    simp only [stepSrc, stepDst, hdec, Bool.false_eq_true, ↓reduceIte] at hu hv ⊢
    have hxor := hp e hu hv
    rw [hc] at hxor
    cases h1 : p (src e) <;> cases h2 : p (dst e) <;> rw [h1, h2] at hxor <;> simp at hxor ⊢
  · have hct : c e = true := Bool.eq_true_of_not_eq_false hc
    right
    by_cases hcond : (src e ∉ S ∧ p (src e) = true) ∨ (dst e ∉ S ∧ p (dst e) = false)
    · have hcol : splitColor src dst c S p e = 1 := by simp [splitColor, hct, hcond]
      have hdec : decide (splitColor src dst c S p e = 2) = false := by rw [hcol]; decide
      refine ⟨by simp [stepR, hdec, hct], fun hs => ?_, fun hd => ?_⟩
      · simp only [stepSrc, hdec, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        rcases hcond with ⟨_, hpu⟩ | ⟨hdv, hpd⟩
        · simp [hpu]
        · have hxor := hp e hs hdv
          rw [hct, hpd] at hxor
          cases hpu : p (src e) <;> rw [hpu] at hxor <;> simp at hxor ⊢
      · simp only [stepDst, hdec, Bool.false_eq_true, ↓reduceIte] at hd ⊢
        rcases hcond with ⟨hsu, hpu⟩ | ⟨_, hpd⟩
        · have hxor := hp e hsu hd
          rw [hct, hpu] at hxor
          cases hpd : p (dst e) <;> rw [hpd] at hxor <;> simp at hxor ⊢
        · simp [hpd]
    · have hcol : splitColor src dst c S p e = 2 := by simp [splitColor, hct, hcond]
      have hdec : decide (splitColor src dst c S p e = 2) = true := by rw [hcol]; decide
      push Not at hcond
      refine ⟨by simp [stepR, hdec, hct], fun hd => ?_, fun hs => ?_⟩
      · simp only [stepSrc, hdec, ↓reduceIte] at hd ⊢
        simp [Bool.eq_true_of_not_eq_false (hcond.2 hd)]
      · simp only [stepDst, hdec, ↓reduceIte] at hs ⊢
        simp [Bool.eq_false_iff.mpr (hcond.1 hs)]

/-- Helper: starting at an ordinary vertex with `q u = true`, a mark-free-interior segment of
`IsSegmentStep` steps has `walkR = 0`. -/
private lemma segment_walkR_eq_zero_of_true {src dst : E → V} {c : E → Bool}
    {S : Finset V} {q : V → Bool} :
    ∀ {u v : V} {w : List (E × Bool)},
      IsSignedWalk src dst u v w →
      (∀ s ∈ w, IsSegmentStep src dst c S q s) →
      (∀ s ∈ w.tail, stepSrc src dst s ∉ S) →
      u ∉ S → q u = true → walkR c w = 0
  | _, _, [], _, _, _, _, _ => rfl
  | u, v, s :: ws, hw, hstep, hint, huS, hqu => by
    have hs := hstep s (List.mem_cons_self ..)
    unfold IsSegmentStep at hs
    rw [hw.1] at hs
    rcases hs with ⟨hR0, hprop⟩ | ⟨_, hq_false, _⟩
    · simp only [walkR_cons, hR0, zero_add]
      cases ws with
      | nil => rfl
      | cons s' ws' =>
        have hxS : stepDst src dst s ∉ S := by
          have := hint s' (List.mem_cons_self ..)
          rwa [hw.2.1] at this
        have hqx : q (stepDst src dst s) = true := (hprop huS hxS).symm.trans hqu
        exact segment_walkR_eq_zero_of_true hw.2
          (fun x hx => hstep x (List.mem_cons_of_mem _ hx))
          (fun x hx => hint x (List.mem_cons_of_mem _ hx))
          hxS hqx
    · have := hq_false huS
      rw [hqu] at this
      exact Bool.noConfusion this

/-- **Shared Mark-Free Segment Lemma:**
Every signed walk of `IsSegmentStep` steps with no internal vertex in `S` has `walkR c w ≤ 1`. -/
private lemma segment_walkR_le_one {src dst : E → V} {c : E → Bool}
    {S : Finset V} {q : V → Bool} :
    ∀ {u v : V} {w : List (E × Bool)},
      IsSignedWalk src dst u v w →
      (∀ s ∈ w, IsSegmentStep src dst c S q s) →
      (∀ s ∈ w.tail, stepSrc src dst s ∉ S) →
      walkR c w ≤ 1
  | _, _, [], _, _, _ => by simp
  | u, v, s :: ws, hw, hstep, hint => by
    have hs := hstep s (List.mem_cons_self ..)
    rcases hs with ⟨hR0, _⟩ | ⟨hR1, _, hq_true⟩
    · simp only [walkR_cons, hR0, zero_add]
      exact segment_walkR_le_one hw.2
        (fun x hx => hstep x (List.mem_cons_of_mem _ hx))
        (fun x hx => hint x (List.mem_of_mem_tail hx))
    · simp only [walkR_cons, hR1]
      cases ws with
      | nil => simp
      | cons s' ws' =>
        have hxS : stepDst src dst s ∉ S := by
          have := hint s' (List.mem_cons_self ..)
          rwa [hw.2.1] at this
        have hqx : q (stepDst src dst s) = true := hq_true hxS
        have h0 := segment_walkR_eq_zero_of_true hw.2
          (fun x hx => hstep x (List.mem_cons_of_mem _ hx))
          (fun x hx => hint x (List.mem_cons_of_mem _ hx))
          hxS hqx
        omega

/-- Split a nonempty walk starting at `u ∈ S` and ending at `v ∈ S` into nonempty segments
connecting consecutive visits to `S` (with no internal vertices in `S`). -/
private lemma split_walk_at_marks {src dst : E → V} {S : Finset V} :
    ∀ (n : ℕ) {u v : V} {w : List (E × Bool)},
      w.length = n → w ≠ [] →
      IsSignedWalk src dst u v w →
      u ∈ S → v ∈ S →
      ∃ segs : List (V × V × List (E × Bool)),
        segs.length = ((w.map (stepSrc src dst)).filter (fun x => decide (x ∈ S))).length ∧
        (∀ seg ∈ segs, seg.1 ∈ S ∧ seg.2.1 ∈ S ∧ seg.2.2 ≠ [] ∧
          IsSignedWalk src dst seg.1 seg.2.1 seg.2.2 ∧
          (∀ s ∈ seg.2.2, s ∈ w) ∧
          (∀ s ∈ seg.2.2.tail, stepSrc src dst s ∉ S)) ∧
        (segs.map Prod.fst) = (w.map (stepSrc src dst)).filter (fun x => decide (x ∈ S)) ∧
        (∀ (h : segs ≠ []),
          (segs.head h).1 = u ∧ (segs.getLast h).2.1 = v ∧
          List.IsChain (fun a b => a.2.1 = b.1) segs) ∧
        ∀ c : E → Bool, walkR c w = (segs.map fun seg => walkR c seg.2.2).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v w hn hne hw huS hvS
    cases w with
    | nil => exact (hne rfl).elim
    | cons s ws =>
      by_cases hex : ∃ s' ∈ ws, stepSrc src dst s' ∈ S
      · -- Split `ws` at the FIRST step `s'` whose `stepSrc ∈ S`.
        have hsplit_first : ∀ l : List (E × Bool),
            (∃ s' ∈ l, stepSrc src dst s' ∈ S) →
            ∃ pref s' suff, l = pref ++ s' :: suff ∧
              (∀ x ∈ pref, stepSrc src dst x ∉ S) ∧ stepSrc src dst s' ∈ S := by
          intro l
          induction l with
          | nil => rintro ⟨_, h, _⟩; exact (List.not_mem_nil h).elim
          | cons a as ihl =>
            intro h
            by_cases ha : stepSrc src dst a ∈ S
            · exact ⟨[], a, as, rfl, fun _ hx => (List.not_mem_nil hx).elim, ha⟩
            · have has : ∃ s' ∈ as, stepSrc src dst s' ∈ S := by
                rcases h with ⟨s', hs', hs'S⟩
                rcases List.mem_cons.mp hs' with rfl | hs'as
                · exact (ha hs'S).elim
                · exact ⟨s', hs'as, hs'S⟩
              obtain ⟨pref, s', suff, rfl, hpref, hs'S⟩ := ihl has
              refine ⟨a :: pref, s', suff, rfl, ?_, hs'S⟩
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ha
              · exact hpref x hx'
        obtain ⟨pref, s', suff, rfl, hpref, hs'S⟩ := hsplit_first ws hex
        have hw' : IsSignedWalk src dst u v ((s :: pref) ++ (s' :: suff)) := by
          simpa [List.cons_append] using hw
        obtain ⟨mid, hseg1, hrest⟩ := isSignedWalk_split_append hw'
        have hmid_eq : mid = stepSrc src dst s' := hrest.1.symm
        have hmidS : mid ∈ S := hmid_eq ▸ hs'S
        have hlt : (s' :: suff).length < n := by
          rw [← hn]; simp
        obtain ⟨segs', hlen', hmem', hmap', hchain', hsum'⟩ :=
          ih (s' :: suff).length hlt rfl (List.cons_ne_nil _ _) hrest hmidS hvS
        have hsegs'_ne : segs' ≠ [] := by
          intro hnil
          have h1 : (((s' :: suff).map (stepSrc src dst)).filter (fun x => decide (x ∈ S))).length = 0 := by
            rw [← hlen', hnil]; rfl
          simp only [List.map_cons, List.filter_cons, decide_eq_true hs'S, ↓reduceIte,
            List.length_cons] at h1
          omega
        have hpref_flt : (pref.map (stepSrc src dst)).filter (fun x => decide (x ∈ S)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          simp [hpref y hy]
        have hflt_eq :
            (((s :: (pref ++ s' :: suff)).map (stepSrc src dst)).filter (fun x => decide (x ∈ S))) =
            u :: (((s' :: suff).map (stepSrc src dst)).filter (fun x => decide (x ∈ S))) := by
          simp only [List.map_cons, List.map_append, List.filter_cons, List.filter_append,
            hw.1, decide_eq_true huS, ↓reduceIte, hpref_flt, List.nil_append]
        refine ⟨(u, mid, s :: pref) :: segs', ?_, ?_, ?_, ?_, ?_⟩
        · rw [hflt_eq, List.length_cons, List.length_cons, hlen']
        · intro seg hseg
          rcases List.mem_cons.mp hseg with rfl | hseg'
          · refine ⟨huS, hmidS, List.cons_ne_nil _ _, hseg1, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx')
            · exact hpref
          · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmem' seg hseg'
            refine ⟨h1, h2, h3, h4, fun x hx => ?_, h6⟩
            exact List.mem_cons_of_mem _ (List.mem_append_right _ (h5 x hx))
        · rw [hflt_eq, List.map_cons, hmap']
        · intro _
          obtain ⟨hhead', hlast', hch'⟩ := hchain' hsegs'_ne
          refine ⟨rfl, ?_, ?_⟩
          · rw [List.getLast_cons hsegs'_ne]; exact hlast'
          · cases segs' with
            | nil => exact (hsegs'_ne rfl).elim
            | cons a as =>
              simp only [List.head_cons] at hhead'
              exact List.IsChain.cons_cons hhead'.symm hch'
        · intro c
          have h1 : s :: (pref ++ s' :: suff) = (s :: pref) ++ (s' :: suff) := rfl
          rw [h1, walkR_append, List.map_cons, List.sum_cons, hsum' c]
      · -- No internal mark in `ws`: single segment `[(u, v, s :: ws)]`.
        push Not at hex
        have hws_flt : (ws.map (stepSrc src dst)).filter (fun x => decide (x ∈ S)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          simp [hex y hy]
        have hflt_eq :
            (((s :: ws).map (stepSrc src dst)).filter (fun x => decide (x ∈ S))) = [u] := by
          simp [hw.1, huS, hws_flt]
        refine ⟨[(u, v, s :: ws)], by rw [hflt_eq]; rfl, ?_, by rw [hflt_eq]; rfl, ?_, fun c => by simp⟩
        · intro seg hseg
          rw [List.mem_singleton.mp hseg]
          exact ⟨huS, hvS, List.cons_ne_nil _ _, hw, fun _ hx => hx, hex⟩
        · intro _
          exact ⟨rfl, rfl, List.isChain_singleton _⟩

/-- Rotate a closed walk to start at any step in it, preserving `walkR`, vertex list (up to
permutation), and `IsSimpleCircuit`. -/
private lemma rotate_simpleCircuit {src dst : E → V} {u : V} {w₁ w₂ : List (E × Bool)}
    {s : E × Bool} (hsc : IsSimpleCircuit src dst u (w₁ ++ s :: w₂)) :
    IsSimpleCircuit src dst (stepSrc src dst s) (s :: w₂ ++ w₁) ∧
    (∀ c : E → Bool, walkR c (s :: w₂ ++ w₁) = walkR c (w₁ ++ s :: w₂)) ∧
    ((s :: w₂ ++ w₁).map (stepSrc src dst)).Perm ((w₁ ++ s :: w₂).map (stepSrc src dst)) := by
  rcases hsc with ⟨_, hw, hndV, hndE⟩
  obtain ⟨v, hw₁, hw₂⟩ := isSignedWalk_split_append hw
  have hv : v = stepSrc src dst s := hw₂.1.symm
  subst hv
  have hwalk' : IsSignedWalk src dst (stepSrc src dst s) (stepSrc src dst s) ((s :: w₂) ++ w₁) :=
    isSignedWalk_append hw₂ hw₁
  have hperm : ((s :: w₂) ++ w₁).Perm (w₁ ++ s :: w₂) := List.perm_append_comm
  refine ⟨⟨List.cons_ne_nil _ _, hwalk',
      (hperm.map (stepSrc src dst)).nodup_iff.mpr hndV,
      (hperm.map Prod.fst).nodup_iff.mpr hndE⟩,
    fun c => by simp [walkR_append]; omega,
    hperm.map (stepSrc src dst)⟩

/-- Core acyclicity lemma for Orientations 1 and 2 under either the acyclic-link hypothesis
or the marked-cost `walkR > t` hypothesis. -/
private lemma acyclic_of_segmentSteps {src dst : E → V} {c : E → Bool}
    {S : Finset V} {q : V → Bool} {flip : E → Bool}
    (hloop : ∀ e, src e ≠ dst e)
    (hR2 : ∀ u w, IsSimpleCircuit src dst u w → 2 ≤ walkR c w)
    (hseg : ∀ e : E, IsSegmentStep src dst c S q (e, flip e))
    (hmarks :
      (∀ cyc : List {v : V // v ∈ S}, ¬ IsDirCycle (linkDigraph src dst c S) cyc) ∨
      (∀ u w, IsSimpleCircuit src dst u w →
        let t := ((w.map (stepSrc src dst)).filter (fun x => decide (x ∈ S))).length
        2 ≤ t → (t : ℤ) < walkR c w)) :
    ∀ cyc : List V, ¬ IsDirCycle (flipDigraph src dst flip hloop) cyc := by
  intro cyc hcyc
  obtain ⟨u, w, hsc, hflip, _⟩ := isDirCycle_to_simpleCircuit hcyc
  have hw_seg : ∀ s ∈ w, IsSegmentStep src dst c S q s := fun s hs => by
    have hf := hflip s hs
    cases s with | mk e b =>
    dsimp only at hf; subst hf; exact hseg e
  by_cases hhit : ∃ s ∈ w, stepSrc src dst s ∈ S
  · obtain ⟨s₀, hs₀w, hs₀S⟩ := hhit
    obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hs₀w
    obtain ⟨hsc', hR_eq, hpermV⟩ := rotate_simpleCircuit hsc
    let w' := s₀ :: w₂ ++ w₁
    have hw'_seg : ∀ s ∈ w', IsSegmentStep src dst c S q s := fun s hs =>
      hw_seg s (by
        simp only [w', List.cons_append, List.mem_cons, List.mem_append] at hs ⊢
        tauto)
    obtain ⟨segs, hlen, hmem, hmap, hchain, hsum⟩ :=
      split_walk_at_marks w'.length rfl hsc'.1 hsc'.2.1 hs₀S hs₀S
    have hR_le_each : ∀ seg ∈ segs, walkR c seg.2.2 ≤ 1 := fun seg hseg' => by
      obtain ⟨_, _, _, hsw, hsub, hint⟩ := hmem seg hseg'
      exact segment_walkR_le_one hsw (fun s hs => hw'_seg s (hsub s hs)) hint
    have hR_sum_le : walkR c w' ≤ (segs.length : ℤ) := by
      rw [hsum c]
      have : ∀ l : List (V × V × List (E × Bool)),
          (∀ seg ∈ l, walkR c seg.2.2 ≤ 1) →
          (l.map fun seg => walkR c seg.2.2).sum ≤ (l.length : ℤ) := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih =>
          have h1 := hl a (List.mem_cons_self ..)
          have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          omega
      exact this segs hR_le_each
    have hR_ge2 : 2 ≤ walkR c w' := hR2 _ _ hsc'
    have ht_ge2 : 2 ≤ segs.length := by omega
    rcases hmarks with hlink | hcost
    · -- Build a directed cycle in `linkDigraph src dst c S` from `segs`.
      have hsegs_ne : segs ≠ [] := by intro h; rw [h] at ht_ge2; simp at ht_ge2
      have hne_pair : ∀ (a b : V × V × List (E × Bool)),
          a ∈ segs → b ∈ segs → a.2.1 = b.1 → a.1 ≠ b.1 →
          HasShortLink src dst c a.1 b.1 := fun a b ha _ hab hne =>
        ⟨hne, a.2.2, hab ▸ (hmem a ha).2.2.2.1, hR_le_each a ha⟩
      have hex_mList : ∀ (l : List (V × V × List (E × Bool))),
          (∀ seg ∈ l, seg ∈ segs) →
          (l.map Prod.fst).Nodup →
          List.IsChain (fun a b => a.2.1 = b.1) l →
          ∃ ml : List {v : V // v ∈ S},
            ml.map Subtype.val = l.map Prod.fst ∧
            IsDirWalk (linkDigraph src dst c S) ml := by
        intro l
        induction l with
        | nil => intro _ _ _; exact ⟨[], rfl, trivial⟩
        | cons a as ihl =>
          intro hsub hndL hchL
          have haS : a.1 ∈ S := (hmem a (hsub a (List.mem_cons_self ..))).1
          cases as with
          | nil => exact ⟨[⟨a.1, haS⟩], rfl, trivial⟩
          | cons b bs =>
            rcases List.isChain_cons_cons.mp hchL with ⟨hab, hch_tail⟩
            have hne_ab : a.1 ≠ b.1 := by
              rw [List.map_cons, List.nodup_cons] at hndL
              intro heq; exact hndL.1 (heq ▸ List.mem_map.mpr ⟨b, List.mem_cons_self .., rfl⟩)
            have hlink_ab : HasShortLink src dst c a.1 b.1 :=
              hne_pair a b (hsub a (List.mem_cons_self ..))
                (hsub b (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hab hne_ab
            obtain ⟨ml', hml'_val, hml'_walk⟩ := ihl (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
              (List.nodup_cons.mp hndL).2 hch_tail
            cases ml' with
            | nil => simp at hml'_val
            | cons mb mbs =>
              have hmb_eq : mb.1 = b.1 := by
                have := congrArg List.head? hml'_val
                simpa using this
              refine ⟨⟨a.1, haS⟩ :: mb :: mbs, by simpa using hml'_val, ?_, hml'_walk⟩
              change HasShortLink src dst c a.1 mb.1
              rwa [hmb_eq]
      obtain ⟨hhead, hlast, hch⟩ := hchain hsegs_ne
      obtain ⟨mList, hm_val, hwalk_m⟩ := hex_mList segs (fun _ h => h) (hmap ▸ hsc'.2.2.1.filter _) hch
      have hm_nd : mList.Nodup := by
        have hnd1 : (segs.map Prod.fst).Nodup := hmap ▸ hsc'.2.2.1.filter _
        rw [← hm_val] at hnd1
        exact List.Nodup.of_map Subtype.val hnd1
      have hm_ne : mList ≠ [] := by
        intro h
        have h1 := congrArg List.length hm_val
        simp [h] at h1
        exact hsegs_ne (List.eq_nil_of_length_eq_zero h1.symm)
      have hlast_ne_head : (segs.getLast hsegs_ne).1 ≠ (segs.head hsegs_ne).1 := by
        have hnd1 : (segs.map Prod.fst).Nodup := hmap ▸ hsc'.2.2.1.filter _
        cases segs with
        | nil => exact (hsegs_ne rfl).elim
        | cons a as =>
          cases as with
          | nil => simp at ht_ge2
          | cons b bs =>
            rw [List.map_cons, List.nodup_cons] at hnd1
            simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b bs)]
            intro heq
            exact hnd1.1 (heq ▸ List.mem_map.mpr ⟨(b :: bs).getLast (List.cons_ne_nil b bs),
              List.getLast_mem _, rfl⟩)
      have hgetLast_eq : ∀ {l₁ l₂ : List V} (heq : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
          l₁.getLast h1 = l₂.getLast h2 := by rintro l _ rfl _ _; rfl
      have hhead_eq : ∀ {l₁ l₂ : List V} (heq : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
          l₁.head h1 = l₂.head h2 := by rintro l _ rfl _ _; rfl
      have hclose : (linkDigraph src dst c S).adj (mList.getLast hm_ne) (mList.head hm_ne) := by
        have hm_map_ne : mList.map Subtype.val ≠ [] := fun h => hm_ne (List.map_eq_nil_iff.mp h)
        have hs_map_ne : segs.map Prod.fst ≠ [] := fun h => hsegs_ne (List.map_eq_nil_iff.mp h)
        have h1 : (mList.getLast hm_ne).1 = (segs.getLast hsegs_ne).1 := by
          calc (mList.getLast hm_ne).1
              = (mList.map Subtype.val).getLast hm_map_ne := (List.getLast_map hm_map_ne).symm
            _ = (segs.map Prod.fst).getLast hs_map_ne := hgetLast_eq hm_val hm_map_ne hs_map_ne
            _ = (segs.getLast hsegs_ne).1 := List.getLast_map hs_map_ne
        have h2 : (mList.head hm_ne).1 = (segs.head hsegs_ne).1 := by
          calc (mList.head hm_ne).1
              = (mList.map Subtype.val).head hm_map_ne := (List.head_map hm_map_ne).symm
            _ = (segs.map Prod.fst).head hs_map_ne := hhead_eq hm_val hm_map_ne hs_map_ne
            _ = (segs.head hsegs_ne).1 := List.head_map hs_map_ne
        change HasShortLink src dst c (mList.getLast hm_ne).1 (mList.head hm_ne).1
        rw [h1, h2]
        refine ⟨hlast_ne_head, (segs.getLast hsegs_ne).2.2, ?_,
          hR_le_each _ (List.getLast_mem hsegs_ne)⟩
        rw [hhead, ← hlast]
        exact (hmem _ (List.getLast_mem hsegs_ne)).2.2.2.1
      exact hlink mList ⟨hm_ne, hm_nd, hwalk_m, hclose⟩
    · -- Marked-cost contradiction: `walkR c w' > t` while `walkR c w' ≤ t`.
      dsimp only [w'] at hlen hR_sum_le hR_ge2
      have hgt := hcost _ _ hsc' (by omega)
      omega
  · -- Zero marks on `w`: single mark-free segment!
    push Not at hhit
    have hle1 : walkR c w ≤ 1 :=
      segment_walkR_le_one hsc.2.1 hw_seg (fun s hs => hhit s (List.mem_of_mem_tail hs))
    have hge2 := hR2 u w hsc
    omega

/-- Convert any 3-way arc partition whose 3 single-class reversals are acyclic into 3 linear
orders giving every arc **exactly 2** forward votes. -/
theorem exact_three_orders_of_dag_partition [Fintype V] {src dst : E → V}
    (hloop : ∀ e, src e ≠ dst e) (col : E → Fin 3)
    (hacyc : ∀ i : Fin 3, ∀ cyc : List V,
      ¬ IsDirCycle (flipDigraph src dst (fun e => decide (col e = i)) hloop) cyc) :
    ∃ ord : Fin 3 → V ≃ Fin (Fintype.card V),
      (∀ (i : Fin 3) (e : E),
        if col e = i then (ord i (dst e)).1 < (ord i (src e)).1
        else (ord i (src e)).1 < (ord i (dst e)).1) ∧
      (∀ e : E,
        (Finset.univ.filter fun i : Fin 3 => (ord i (src e)).1 < (ord i (dst e)).1).card = 2) := by
  have hex : ∀ i : Fin 3, ∃ ord : V ≃ Fin (Fintype.card V),
      ∀ u v : V, (flipDigraph src dst (fun e => decide (col e = i)) hloop).adj u v →
        (ord u).1 < (ord v).1 := fun i =>
    exists_topological_order_of_acyclic (Fintype.card V)
      (flipDigraph src dst (fun e => decide (col e = i)) hloop) rfl (hacyc i)
  let ord : Fin 3 → V ≃ Fin (Fintype.card V) := fun i => (hex i).choose
  have hord : ∀ i u v, (flipDigraph src dst (fun e => decide (col e = i)) hloop).adj u v →
      (ord i u).1 < (ord i v).1 := fun i => (hex i).choose_spec
  have hdir : ∀ (i : Fin 3) (e : E),
      if col e = i then (ord i (dst e)).1 < (ord i (src e)).1
      else (ord i (src e)).1 < (ord i (dst e)).1 := by
    intro i e
    split_ifs with h
    · exact hord i (dst e) (src e) ⟨e, by simp [h], by simp [h]⟩
    · exact hord i (src e) (dst e) ⟨e, by simp [h], by simp [h]⟩
  refine ⟨ord, hdir, fun e => ?_⟩
  have hset : (Finset.univ.filter fun i : Fin 3 => (ord i (src e)).1 < (ord i (dst e)).1) =
      Finset.univ.erase (col e) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    have hi := hdir i e
    by_cases h : col e = i
    · simp only [h, ↓reduceIte] at hi
      exact ⟨fun hlt => by omega, fun hne => (hne h.symm).elim⟩
    · simp only [h, ↓reduceIte] at hi
      exact ⟨fun _ => Ne.symm h, fun _ => hi⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Helper: Color class 0 (`c e = false`) reversal is `H.rev`, which is acyclic whenever
`walkA c ≥ 1` on all simple circuits. -/
private lemma acyclic_color0 {src dst : E → V} {c : E → Bool} {S : Finset V} {p : V → Bool}
    (hloop : ∀ e, src e ≠ dst e)
    (hA : ∀ u w, IsSimpleCircuit src dst u w → 1 ≤ walkA c w) :
    ∀ cyc : List V,
      ¬ IsDirCycle (flipDigraph src dst (fun e => decide (splitColor src dst c S p e = 0)) hloop) cyc := by
  intro cyc hcyc
  obtain ⟨u, w, hsc, hflip, _⟩ := isDirCycle_to_simpleCircuit hcyc
  have hA0 : walkA c w = 0 := by
    suffices ∀ l : List (E × Bool),
        (∀ s ∈ l, s.2 = decide (splitColor src dst c S p s.1 = 0)) → walkA c l = 0 from
      this w hflip
    intro l hl
    induction l with
    | nil => rfl
    | cons s ws ih =>
      have hs := hl s (List.mem_cons_self ..)
      have h1 : stepA c s = 0 := by
        cases s with | mk e b =>
        dsimp only at hs; rw [hs]
        cases hc : c e
        · have h0 : splitColor src dst c S p e = 0 := by simp [splitColor, hc]
          simp [stepA, h0, hc]
        · have hne0 : splitColor src dst c S p e ≠ 0 := by
            dsimp only [splitColor]; simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> decide
          simp [stepA, hne0, hc]
      simp only [walkA_cons, h1, zero_add]
      exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  have hge := hA u w hsc
  omega

/-- **Splitting Criterion I (`split_of_no_short_link_cycle`):**
Given `walkA c ≥ 1`, `walkR c ≥ 2` on all simple circuits, an ordinary bit `p` off `S`,
and acyclicity of the short-link digraph on `S`, outputs a 3-way arc partition `col : E → Fin 3`
whose three single-class reversals are all acyclic AND three linear orders giving every arc
**exactly 2** forward votes. -/
theorem split_of_no_short_link_cycle [Fintype V] {src dst : E → V} {c : E → Bool}
    {S : Finset V} {p : V → Bool}
    (hA : ∀ u w, IsSimpleCircuit src dst u w → 1 ≤ walkA c w)
    (hR : ∀ u w, IsSimpleCircuit src dst u w → 2 ≤ walkR c w)
    (hp : ∀ e : E, src e ∉ S → dst e ∉ S → c e = xor (p (src e)) (p (dst e)))
    (hlink : ∀ cyc : List {v : V // v ∈ S}, ¬ IsDirCycle (linkDigraph src dst c S) cyc) :
    let hloop := loopless_of_simple_circuit_A_pos hA
    ∃ (col : E → Fin 3) (ord : Fin 3 → V ≃ Fin (Fintype.card V)),
      (∀ i : Fin 3, ∀ cyc : List V,
        ¬ IsDirCycle (flipDigraph src dst (fun e => decide (col e = i)) hloop) cyc) ∧
      (∀ (i : Fin 3) (e : E),
        if col e = i then (ord i (dst e)).1 < (ord i (src e)).1
        else (ord i (src e)).1 < (ord i (dst e)).1) ∧
      (∀ e : E,
        (Finset.univ.filter fun i : Fin 3 => (ord i (src e)).1 < (ord i (dst e)).1).card = 2) := by
  intro hloop
  let col := splitColor src dst c S p
  have hacyc : ∀ i : Fin 3, ∀ cyc : List V,
      ¬ IsDirCycle (flipDigraph src dst (fun e => decide (col e = i)) hloop) cyc := by
    intro i
    fin_cases i
    · exact acyclic_color0 hloop hA
    · exact acyclic_of_segmentSteps hloop hR (isSegmentStep_color1 hp) (Or.inl hlink)
    · exact acyclic_of_segmentSteps hloop hR (isSegmentStep_color2 hp) (Or.inl hlink)
  obtain ⟨ord, hdir, hvote⟩ := exact_three_orders_of_dag_partition hloop col hacyc
  exact ⟨col, ord, hacyc, hdir, hvote⟩

/-- **Two-Mark Switch & Split Theorem (`two_mark_switch_and_split`):**
When `S.card ≤ 2`, `walkA c ≥ 1` and `walkR c ≥ 2` on all simple circuits, and an ordinary bit
`p` exists off `S`, applies at most one prefix switch to break any mutual cost-1 link pair and
produces the exact 3-way DAG-reversal partition and exact 2-of-3 majority linear orders. -/
theorem two_mark_switch_and_split [Fintype V] [DecidableEq V] {src dst : E → V} {c : E → Bool}
    {S : Finset V} {p : V → Bool}
    (hS : S.card ≤ 2)
    (hA : ∀ u w, IsSimpleCircuit src dst u w → 1 ≤ walkA c w)
    (hR : ∀ u w, IsSimpleCircuit src dst u w → 2 ≤ walkR c w)
    (hp : ∀ e : E, src e ∉ S → dst e ∉ S → c e = xor (p (src e)) (p (dst e))) :
    let hloop := loopless_of_simple_circuit_A_pos hA
    ∃ (col : E → Fin 3) (ord : Fin 3 → V ≃ Fin (Fintype.card V)),
      (∀ i : Fin 3, ∀ cyc : List V,
        ¬ IsDirCycle (flipDigraph src dst (fun e => decide (col e = i)) hloop) cyc) ∧
      (∀ (i : Fin 3) (e : E),
        if col e = i then (ord i (dst e)).1 < (ord i (src e)).1
        else (ord i (src e)).1 < (ord i (dst e)).1) ∧
      (∀ e : E,
        (Finset.univ.filter fun i : Fin 3 => (ord i (src e)).1 < (ord i (dst e)).1).card = 2) := by
  intro hloop
  by_cases hacyc : ∀ cyc : List {v : V // v ∈ S}, ¬ IsDirCycle (linkDigraph src dst c S) cyc
  · exact split_of_no_short_link_cycle hA hR hp hacyc
  · push Not at hacyc
    obtain ⟨cyc, hcyc⟩ := hacyc
    have hlen2 : 2 ≤ cyc.length := dicycle_length_ge_two hcyc
    have hlen_le : cyc.length ≤ 2 := by
      have h1 : cyc.length ≤ Fintype.card {v : V // v ∈ S} :=
        cyc.nodup_iff_injective_get.mp hcyc.2.1 |> fun hinj => by
          simpa using Fintype.card_le_of_injective _ hinj
      have h2 : Fintype.card {v : V // v ∈ S} = S.card := Fintype.card_coe S
      omega
    cases cyc with
    | nil => simp at hlen2
    | cons a rest =>
      cases rest with
      | nil => simp at hlen2
      | cons b rest' =>
        cases rest' with
        | cons _ _ => simp at hlen_le
        | nil =>
          have hab_ne : a.1 ≠ b.1 := hcyc.2.2.1.1.1
          have hS_eq : S = {a.1, b.1} := by
            have hsub : ({a.1, b.1} : Finset V) ⊆ S := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact a.2
              · rw [Finset.mem_singleton.mp hx']; exact b.2
            have hcard : ({a.1, b.1} : Finset V).card = 2 := Finset.card_pair hab_ne
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          obtain ⟨_, w₁, hw₁, hw₁R⟩ := hcyc.2.2.1.1
          obtain ⟨_, w₂, hw₂, hw₂R⟩ := hcyc.2.2.2
          obtain ⟨ordH, hordH⟩ := exists_topological_order_of_A_pos hA
          -- Choose `(x, y)` as `(a.1, b.1)` or `(b.1, a.1)` with `ordH x < ordH y`.
          have hswitch_pair : ∀ (x y : V) (wxy wyx : List (E × Bool)),
              x ≠ y → S = {x, y} →
              IsSignedWalk src dst x y wxy → walkR c wxy ≤ 1 →
              IsSignedWalk src dst y x wyx → walkR c wyx ≤ 1 →
              (ordH x).1 < (ordH y).1 →
              ∃ (col : E → Fin 3) (ord : Fin 3 → V ≃ Fin (Fintype.card V)),
                (∀ i : Fin 3, ∀ cyc : List V,
                  ¬ IsDirCycle (flipDigraph src dst (fun e => decide (col e = i)) hloop) cyc) ∧
                (∀ (i : Fin 3) (e : E),
                  if col e = i then (ord i (dst e)).1 < (ord i (src e)).1
                  else (ord i (src e)).1 < (ord i (dst e)).1) ∧
                (∀ e : E,
                  (Finset.univ.filter fun i : Fin 3 =>
                    (ord i (src e)).1 < (ord i (dst e)).1).card = 2) := by
            intro x y wxy wyx hxy hSxy hwxy hwxyR hwyx hwyxR hlt
            let h : V → Bool := fun v => decide ((ordH v).1 ≤ (ordH x).1)
            have hh : IsPrefixH src dst c h := isPrefixH_of_topological_order ordH hordH (ordH x).1
            have hx_h : h x = true := by simp [h]
            have hy_h : h y = false := decide_eq_false (not_le.mpr hlt)
            let c' := switchBit src dst c h
            let p' := fun v => xor (p v) (h v)
            have hA' : ∀ u w, IsSimpleCircuit src dst u w → 1 ≤ walkA c' w := fun u w hsc => by
              rw [switch_closed_walk_A hh hsc.2.1]; exact hA u w hsc
            have hR' : ∀ u w, IsSimpleCircuit src dst u w → 2 ≤ walkR c' w := fun u w hsc => by
              rw [switch_closed_walk_R hh hsc.2.1]; exact hR u w hsc
            have hp' : ∀ e : E, src e ∉ S → dst e ∉ S → c' e = xor (p' (src e)) (p' (dst e)) :=
              switch_ordinary_bit hp
            have hno_xy : ¬ HasShortLink src dst c' x y := by
              rintro ⟨_, w, hw, hwR'⟩
              have hshift := (switch_path_sum hh hw).1
              rw [hx_h, hy_h, bitInt_true, bitInt_false] at hshift
              have hcat_walk : IsSignedWalk src dst x x (w ++ wyx) := isSignedWalk_append hw hwyx
              have hcat_ne : w ++ wyx ≠ [] := by
                intro hemp
                have hwnil : w = [] := (List.append_eq_nil_iff.mp hemp).1
                rw [hwnil] at hw
                exact hxy hw
              have hcat_R := closed_walk_R_ge_two_of_simple_circuits hR hcat_ne hcat_walk
              rw [walkR_append] at hcat_R
              change walkR (switchBit src dst c h) w ≤ 1 at hwR'
              omega
            have hlink' : ∀ cyc' : List {v : V // v ∈ S},
                ¬ IsDirCycle (linkDigraph src dst c' S) cyc' := by
              intro cyc' hcyc'
              have hl2 := dicycle_length_ge_two hcyc'
              have hlle : cyc'.length ≤ 2 := by
                have h1 : cyc'.length ≤ Fintype.card {v : V // v ∈ S} :=
                  cyc'.nodup_iff_injective_get.mp hcyc'.2.1 |> fun hinj => by
                    simpa using Fintype.card_le_of_injective _ hinj
                have h2 : Fintype.card {v : V // v ∈ S} = S.card := Fintype.card_coe S
                omega
              cases cyc' with
              | nil => simp at hl2
              | cons u₁ r₁ =>
                cases r₁ with
                | nil => simp at hl2
                | cons u₂ r₂ =>
                  cases r₂ with
                  | cons _ _ => simp at hlle
                  | nil =>
                    have h12 := hcyc'.2.2.1.1
                    have h21 := hcyc'.2.2.2
                    have hu1 : u₁.1 = x ∨ u₁.1 = y := by
                      have hm : u₁.1 ∈ ({x, y} : Finset V) := (Finset.ext_iff.mp hSxy u₁.1).mp u₁.2
                      simpa using hm
                    have hu2 : u₂.1 = x ∨ u₂.1 = y := by
                      have hm : u₂.1 ∈ ({x, y} : Finset V) := (Finset.ext_iff.mp hSxy u₂.1).mp u₂.2
                      simpa using hm
                    rcases hu1 with hx1 | hy1 <;> rcases hu2 with hx2 | hy2
                    · exact h12.1 (hx1.trans hx2.symm)
                    · exact hno_xy (hx1 ▸ hy2 ▸ h12)
                    · exact hno_xy (hx2 ▸ hy1 ▸ h21)
                    · exact h12.1 (hy1.trans hy2.symm)
            exact split_of_no_short_link_cycle hA' hR' hp' hlink'
          have hord_ne : (ordH a.1).1 ≠ (ordH b.1).1 := fun h =>
            hab_ne (ordH.injective (Fin.ext h))
          rcases lt_or_gt_of_ne hord_ne with hlt | hgt
          · exact hswitch_pair a.1 b.1 w₁ w₂ hab_ne hS_eq hw₁ hw₁R hw₂ hw₂R hlt
          · exact hswitch_pair b.1 a.1 w₂ w₁ hab_ne.symm (hS_eq.trans (Finset.pair_comm _ _))
              hw₂ hw₂R hw₁ hw₁R hgt

/-- **Splitting Criterion II (`split_of_marked_cost`):**
When every simple circuit has `walkA c ≥ 1`, `walkR c ≥ 2`, an ordinary bit `p` exists off `S`,
and every simple circuit meeting `t ≥ 2` marks satisfies `walkR c w > t`, directly outputs the
exact 3-way DAG-reversal partition and exact 2-of-3 majority linear orders. -/
theorem split_of_marked_cost [Fintype V] {src dst : E → V} {c : E → Bool}
    {S : Finset V} {p : V → Bool}
    (hA : ∀ u w, IsSimpleCircuit src dst u w → 1 ≤ walkA c w)
    (hR : ∀ u w, IsSimpleCircuit src dst u w → 2 ≤ walkR c w)
    (hp : ∀ e : E, src e ∉ S → dst e ∉ S → c e = xor (p (src e)) (p (dst e)))
    (hcost : ∀ u w, IsSimpleCircuit src dst u w →
      let t := ((w.map (stepSrc src dst)).filter (fun x => decide (x ∈ S))).length
      2 ≤ t → (t : ℤ) < walkR c w) :
    let hloop := loopless_of_simple_circuit_A_pos hA
    ∃ (col : E → Fin 3) (ord : Fin 3 → V ≃ Fin (Fintype.card V)),
      (∀ i : Fin 3, ∀ cyc : List V,
        ¬ IsDirCycle (flipDigraph src dst (fun e => decide (col e = i)) hloop) cyc) ∧
      (∀ (i : Fin 3) (e : E),
        if col e = i then (ord i (dst e)).1 < (ord i (src e)).1
        else (ord i (src e)).1 < (ord i (dst e)).1) ∧
      (∀ e : E,
        (Finset.univ.filter fun i : Fin 3 => (ord i (src e)).1 < (ord i (dst e)).1).card = 2) := by
  intro hloop
  let col := splitColor src dst c S p
  have hacyc : ∀ i : Fin 3, ∀ cyc : List V,
      ¬ IsDirCycle (flipDigraph src dst (fun e => decide (col e = i)) hloop) cyc := by
    intro i
    fin_cases i
    · exact acyclic_color0 hloop hA
    · exact acyclic_of_segmentSteps hloop hR (isSegmentStep_color1 hp) (Or.inr hcost)
    · exact acyclic_of_segmentSteps hloop hR (isSegmentStep_color2 hp) (Or.inr hcost)
  obtain ⟨ord, hdir, hvote⟩ := exact_three_orders_of_dag_partition hloop col hacyc
  exact ⟨col, ord, hacyc, hdir, hvote⟩

/-- Helper: on any closed walk `w`, `w.map stepDst` is a cyclic rotation (hence permutation) of
`w.map stepSrc`. -/
lemma map_stepDst_perm_map_stepSrc {src dst : E → V} {u : V} {w : List (E × Bool)}
    (hw : IsSignedWalk src dst u u w) :
    (w.map (stepDst src dst)).Perm (w.map (stepSrc src dst)) := by
  suffices ∀ {a b : V} {l : List (E × Bool)}, IsSignedWalk src dst a b l →
      (b :: l.map (stepSrc src dst)).Perm (a :: l.map (stepDst src dst)) by
    exact List.Perm.cons_inv (this hw).symm
  intro a b l hl
  induction l generalizing a with
  | nil =>
    have hab : a = b := hl
    subst hab; simp
  | cons s ws ih =>
    simp only [List.map_cons, hl.1]
    have h1 := ih hl.2
    exact (List.Perm.swap _ _ _).trans (List.Perm.cons a h1)

/-- **Simultaneous Marked-Source Acyclic Coloring (`simultaneous_dicoloring_of_marked_sources`):**
Suppose `S` is independent, every mark is a source of `H` (`src e ∈ S → c e = false`,
`dst e ∈ S → c e = true`), `p` realizes `c` on ordinary edges, every simple forward directed
cycle avoiding `S` has `walkR c w ≥ 1` (e.g. `≥ 2`), and every simple forward directed cycle
meeting `t ≥ 1` marks has `walkR c w > t`.
Then `U₀ := {v ∉ S | p v = false}` and `U₁ := {v ∉ S | p v = true}` partition `V \ S`
disjointly such that BOTH `U₀ ∪ S` and `U₁ ∪ S` induce acyclic subdigraphs of `D` — hence
**every** precoloring `q : V → Bool` agreeing with `p` off `S` is a valid 2-dicoloring of `D`! -/
theorem simultaneous_dicoloring_of_marked_sources [Fintype V] [DecidableEq V]
    {src dst : E → V} {c : E → Bool} {S : Finset V} {p : V → Bool}
    (hloop : ∀ e : E, src e ≠ dst e)
    (hind : ∀ e : E, ¬ (src e ∈ S ∧ dst e ∈ S))
    (hsrc_mark : ∀ e : E, (src e ∈ S → c e = false) ∧ (dst e ∈ S → c e = true))
    (hp : ∀ e : E, src e ∉ S → dst e ∉ S → c e = xor (p (src e)) (p (dst e)))
    (hord_pos : ∀ u w, IsSimpleCircuit src dst u w → (∀ s ∈ w, s.2 = false) →
      (∀ x ∈ w.map (stepSrc src dst), x ∉ S) → 1 ≤ walkR c w)
    (hmark_gt : ∀ u w, IsSimpleCircuit src dst u w → (∀ s ∈ w, s.2 = false) →
      let t := ((w.map (stepSrc src dst)).filter (fun x => decide (x ∈ S))).length
      1 ≤ t → (t : ℤ) < walkR c w) :
    let D := flipDigraph src dst (fun _ => false) hloop
    let U₀ : Finset V := Finset.univ.filter fun v => v ∉ S ∧ p v = false
    let U₁ : Finset V := Finset.univ.filter fun v => v ∉ S ∧ p v = true
    Disjoint U₀ U₁ ∧ Disjoint U₀ S ∧ Disjoint U₁ S ∧
    U₀ ∪ U₁ ∪ S = Finset.univ ∧
    (∀ cyc : List V, IsDirCycle D cyc → ¬ (∀ v ∈ cyc, v ∈ U₀ ∪ S)) ∧
    (∀ cyc : List V, IsDirCycle D cyc → ¬ (∀ v ∈ cyc, v ∈ U₁ ∪ S)) ∧
    (∀ q : V → Bool, (∀ v : V, v ∉ S → q v = p v) →
      ∀ (b : Bool) (cyc : List V), IsDirCycle D cyc → ¬ (∀ v ∈ cyc, q v = b)) := by
  intro D U₀ U₁
  let _ := hind
  have hd01 : Disjoint U₀ U₁ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by
    rw [h1.2] at h2; exact Bool.noConfusion h2.2
  have hd0S : Disjoint U₀ S := Finset.disjoint_left.mpr fun _ h0 hS =>
    (Finset.mem_filter.mp h0).2.1 hS
  have hd1S : Disjoint U₁ S := Finset.disjoint_left.mpr fun _ h1 hS =>
    (Finset.mem_filter.mp h1).2.1 hS
  have hcov : U₀ ∪ U₁ ∪ S = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, U₀, U₁, Finset.mem_filter, true_and]
    by_cases hv : v ∈ S
    · exact Or.inr hv
    · cases hpv : p v
      · exact Or.inl (Or.inl ⟨hv, rfl⟩)
      · exact Or.inl (Or.inr ⟨hv, rfl⟩)
  have hno_cyc : ∀ (b : Bool) (cyc : List V), IsDirCycle D cyc →
      ¬ (∀ v ∈ cyc, v ∈ S ∨ (v ∉ S ∧ p v = b)) := by
    intro b cyc hcyc hall
    obtain ⟨u, w, hsc, hfwd, hmap⟩ := isDirCycle_to_simpleCircuit hcyc
    have hstep_eq : ∀ s ∈ w, stepR c s = if stepDst src dst s ∈ S then 1 else 0 := by
      intro s hs
      have hsf : s.2 = false := hfwd s hs
      cases s with | mk e dir =>
      dsimp only at hsf; subst hsf
      simp only [stepR, stepDst, Bool.false_eq_true, ↓reduceIte]
      by_cases hdv : dst e ∈ S
      · simp [(hsrc_mark e).2 hdv, hdv]
      · simp only [hdv, ↓reduceIte]
        by_cases hsu : src e ∈ S
        · simp [(hsrc_mark e).1 hsu]
        · have hu_mem : src e ∈ cyc := by
            rw [← hmap]
            exact List.mem_map.mpr ⟨(e, false), hs, rfl⟩
          have hv_mem : dst e ∈ cyc := by
            rw [← hmap]
            exact stepDst_mem_map_stepSrc_of_closed hsc.2.1 hs
          have hpu : p (src e) = b := (hall (src e) hu_mem).elim (fun h => (hsu h).elim) And.right
          have hpv : p (dst e) = b := (hall (dst e) hv_mem).elim (fun h => (hdv h).elim) And.right
          have hce := hp e hsu hdv
          rw [hpu, hpv, Bool.xor_self] at hce
          simp [hce]
    have hwalkR_eq :
        walkR c w = (((w.map (stepDst src dst)).filter (fun x => decide (x ∈ S))).length : ℤ) := by
      suffices ∀ l : List (E × Bool),
          (∀ s ∈ l, stepR c s = if stepDst src dst s ∈ S then 1 else 0) →
          walkR c l = (((l.map (stepDst src dst)).filter (fun x => decide (x ∈ S))).length : ℤ) from
        this w hstep_eq
      intro l hl
      induction l with
      | nil => simp
      | cons s ws ih =>
        have h1 := hl s (List.mem_cons_self ..)
        have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [walkR_cons, h1, h2, List.map_cons, List.filter_cons]
        by_cases hds : stepDst src dst s ∈ S
        · simp only [hds, decide_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
          omega
        · simp [hds]
    have hperm_len :
        ((w.map (stepDst src dst)).filter (fun x => decide (x ∈ S))).length =
        ((w.map (stepSrc src dst)).filter (fun x => decide (x ∈ S))).length :=
      ((map_stepDst_perm_map_stepSrc hsc.2.1).filter _).length_eq
    rw [hperm_len] at hwalkR_eq
    set t := ((w.map (stepSrc src dst)).filter (fun x => decide (x ∈ S))).length
    by_cases ht0 : t = 0
    · have hav : ∀ x ∈ w.map (stepSrc src dst), x ∉ S := by
        intro x hx hxS
        have hmem : x ∈ (w.map (stepSrc src dst)).filter (fun y => decide (y ∈ S)) :=
          List.mem_filter.mpr ⟨hx, decide_eq_true hxS⟩
        have hnil : (w.map (stepSrc src dst)).filter (fun y => decide (y ∈ S)) = [] :=
          List.eq_nil_of_length_eq_zero ht0
        rw [hnil] at hmem
        exact List.not_mem_nil hmem
      have hpos := hord_pos u w hsc hfwd hav
      omega
    · have hgt := hmark_gt u w hsc hfwd (by omega)
      omega
  have hno0 : ∀ cyc : List V, IsDirCycle D cyc → ¬ (∀ v ∈ cyc, v ∈ U₀ ∪ S) := fun cyc hcyc h =>
    hno_cyc false cyc hcyc fun v hv => by
      rcases Finset.mem_union.mp (h v hv) with h0 | hS
      · exact Or.inr (Finset.mem_filter.mp h0).2
      · exact Or.inl hS
  have hno1 : ∀ cyc : List V, IsDirCycle D cyc → ¬ (∀ v ∈ cyc, v ∈ U₁ ∪ S) := fun cyc hcyc h =>
    hno_cyc true cyc hcyc fun v hv => by
      rcases Finset.mem_union.mp (h v hv) with h1 | hS
      · exact Or.inr (Finset.mem_filter.mp h1).2
      · exact Or.inl hS
  refine ⟨hd01, hd0S, hd1S, hcov, hno0, hno1, fun q hq b cyc hcyc hall => ?_⟩
  cases b
  · exact hno0 cyc hcyc fun v hv => by
      by_cases hvS : v ∈ S
      · exact Finset.mem_union_right _ hvS
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS,
          (hq v hvS).symm.trans (hall v hv)⟩)
  · exact hno1 cyc hcyc fun v hv => by
      by_cases hvS : v ∈ S
      · exact Finset.mem_union_right _ hvS
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS,
          (hq v hvS).symm.trans (hall v hv)⟩)

end SplittingCriteria

end DATG.Core.SignedTraversal
