/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.SignedTraversal
import DATG.Core.DirectedConnectivity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Order.WithBot
import Mathlib.Tactic

/-!
# DATG.Core.HeightSwitching — Difference-Constraint Potentials, Integer & Binary Height Switching, and Periodic Transition Tolls

Pure, zero-geometry signed-walk potential and height-switching engine over arbitrary finite
directed multigraphs `(V, E, src, dst)`:

1. **General Finite Difference-Constraint Solver (`Section 1`):**
   - `IsConstrWalk`, `constrWalkWt`, `IsSimpleConstrCircuit`, and exact Bellman–Ford dynamic
     programming over finite constraint systems `(V, I, cSrc, cDst, cWt)`.
   - `exists_int_potential_of_no_neg_circuit`: an integral potential `h : V → ℤ` satisfying
     `h (cSrc i) - h (cDst i) ≤ cWt i` for all `i : I` exists if and only if every simple
     constraint circuit (equivalently every closed constraint walk) has nonnegative total weight.
2. **Exact Integer Height Switching & Prefix-Switch Decomposition (`Section 2`):**
   - `IsFeasibleHeight` (`h (stepSrc s) - h (stepDst s) ≤ stepA c s` on both signed directions)
     and `switchBitInt` (`c'(e) = c(e) + h(src e) - h(dst e)`).
   - Path telescoping (`switchBitInt_path_sum`), preservation of closed-walk budgets
     (`walkA ≥ 1`, `walkR ≥ 2`), and ordinary parity update (`p'(v) = xor (p v) (h v % 2 ≠ 0)`).
   - `int_switch_decomp_prefix_switches`: every feasible integer height switch decomposes into a
     finite sequence of binary prefix switches (`IsPrefixH`).
3. **Exact Integer & Binary Switch Criterion for Acyclic Short Links (`Section 3`):**
   - Exact minimum signed-walk distances `minWalkA`, `minWalkR : V → V → WithTop ℤ`, terminal
     cost matrices `markMatrixB` and `markMatrixBBin`, and closed terminal walk sums
     `closedMarkCost`.
   - `exists_int_switch_acyclic_links_iff` and `exists_binary_switch_acyclic_links_iff`:
     exact necessary and sufficient criteria for switching edge bits (by unrestricted integer
     heights or a single binary prefix switch) to make the short-link digraph on a finite mark
     set `S` acyclic.
   - `exists_int_switch_three_marks_iff` and `exists_binary_switch_three_marks_iff`:
     exact 4-inequality characterization over the 6 linear orders of 3 distinct marks.
4. **Periodic Transition Toll Lemma (`Section 4`):**
   - `exists_toll_potential_of_closed_word_bound`: on any finite state graph with edge lengths
     `ℓ : E → ℤ` and tolls `b : E → ℤ`, an integral potential shifting every transition length
     `ℓ(e) + h(src e) - h(dst e) ≥ b(e)` exists iff every closed walk has total length at least
     its total toll.
   - `no_short_return_of_uniform_toll` and `no_short_changed_return_of_uniform_toll`:
     uniform toll `q / s + 1` eliminates every closed return using at least `s` changed
     transitions of total length at most `q`.
-/

namespace DATG.Core.HeightSwitching

open scoped BigOperators Classical
open DATG.Core.SignedTraversal DATG.Core.DirectedConnectivity

/-! ## Section 1: General Difference-Constraint Solver -/

section DifferenceConstraints

variable {V I : Type*}

/-- A directed walk of constraint indices from `u` to `v`. -/
def IsConstrWalk (cSrc cDst : I → V) : V → V → List I → Prop
  | u, v, [] => u = v
  | u, v, i :: is => cSrc i = u ∧ IsConstrWalk cSrc cDst (cDst i) v is

/-- Total integer weight of a constraint walk. -/
def constrWalkWt (cWt : I → ℤ) (w : List I) : ℤ :=
  (w.map cWt).sum

/-- Vertex sequence visited by a constraint walk starting at `u` (including endpoint). -/
def constrWalkVerts (cSrc cDst : I → V) (u : V) : List I → List V
  | [] => [u]
  | i :: is => u :: constrWalkVerts cSrc cDst (cDst i) is

/-- A simple closed constraint circuit: nonempty closed walk with pairwise distinct start vertices. -/
def IsSimpleConstrCircuit (cSrc cDst : I → V) (u : V) (w : List I) : Prop :=
  w ≠ [] ∧ IsConstrWalk cSrc cDst u u w ∧ (w.map cSrc).Nodup

@[simp] lemma constrWalkWt_nil (cWt : I → ℤ) : constrWalkWt cWt [] = 0 := rfl

@[simp] lemma constrWalkWt_cons (cWt : I → ℤ) (i : I) (is : List I) :
    constrWalkWt cWt (i :: is) = cWt i + constrWalkWt cWt is := rfl

@[simp] lemma constrWalkWt_append (cWt : I → ℤ) (w₁ w₂ : List I) :
    constrWalkWt cWt (w₁ ++ w₂) = constrWalkWt cWt w₁ + constrWalkWt cWt w₂ := by
  simp [constrWalkWt]

lemma isConstrWalk_append {cSrc cDst : I → V} {u v z : V} {w₁ w₂ : List I}
    (h₁ : IsConstrWalk cSrc cDst u v w₁) (h₂ : IsConstrWalk cSrc cDst v z w₂) :
    IsConstrWalk cSrc cDst u z (w₁ ++ w₂) := by
  induction w₁ generalizing u with
  | nil => exact h₁ ▸ h₂
  | cons i is ih => exact ⟨h₁.1, ih h₁.2⟩

lemma isConstrWalk_split_append {cSrc cDst : I → V} {u z : V} {w₁ w₂ : List I}
    (h : IsConstrWalk cSrc cDst u z (w₁ ++ w₂)) :
    ∃ v : V, IsConstrWalk cSrc cDst u v w₁ ∧ IsConstrWalk cSrc cDst v z w₂ := by
  induction w₁ generalizing u with
  | nil => exact ⟨u, rfl, h⟩
  | cons i is ih =>
    obtain ⟨v, hv₁, hv₂⟩ := ih h.2
    exact ⟨v, ⟨h.1, hv₁⟩, hv₂⟩

lemma constrWalkVerts_eq_map_append {cSrc cDst : I → V} {u v : V} {w : List I}
    (hw : IsConstrWalk cSrc cDst u v w) :
    constrWalkVerts cSrc cDst u w = w.map cSrc ++ [v] := by
  induction w generalizing u with
  | nil =>
    have huv : u = v := hw
    subst huv; rfl
  | cons i is ih =>
    simp only [constrWalkVerts, List.map_cons, List.cons_append, hw.1, ih hw.2]

lemma constrWalk_telescope {cSrc cDst : I → V} {cWt : I → ℤ} {h : V → ℤ}
    (hh : ∀ i : I, h (cSrc i) - h (cDst i) ≤ cWt i)
    {u v : V} {w : List I} (hw : IsConstrWalk cSrc cDst u v w) :
    h u - h v ≤ constrWalkWt cWt w := by
  induction w generalizing u with
  | nil =>
    have huv : u = v := hw
    subst huv; simp
  | cons i is ih =>
    have h1 := hh i
    rw [hw.1] at h1
    have h2 := ih hw.2
    simp only [constrWalkWt_cons]
    omega

private lemma exists_dup_split_list {α β : Type*} (f : α → β) :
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
      obtain ⟨l₁, a, l₂, b, l₃, rfl, hab⟩ := exists_dup_split_list f hxs
      exact ⟨x :: l₁, a, l₂, b, l₃, by simp, hab⟩

/-- If every simple constraint circuit has nonnegative total weight, then every closed constraint
walk has nonnegative total weight. -/
theorem closed_constrWalk_nonneg_of_simple_circuits {cSrc cDst : I → V} {cWt : I → ℤ}
    (hsimple : ∀ (u : V) (w : List I), IsSimpleConstrCircuit cSrc cDst u w → 0 ≤ constrWalkWt cWt w)
    {u : V} {w : List I} (hw : IsConstrWalk cSrc cDst u u w) :
    0 ≤ constrWalkWt cWt w := by
  induction hn : w.length using Nat.strong_induction_on generalizing u w with
  | h n ih =>
    by_cases hne : w = []
    · subst hne; simp
    · by_cases hnd : (w.map cSrc).Nodup
      · exact hsimple u w ⟨hne, hw, hnd⟩
      · obtain ⟨w₁, a, w₂, b, w₃, rfl, heq⟩ := exists_dup_split_list cSrc hnd
        have hsplit : w₁ ++ a :: w₂ ++ b :: w₃ = w₁ ++ ((a :: w₂) ++ (b :: w₃)) := by
          simp [List.append_assoc]
        rw [hsplit] at hw
        obtain ⟨v₁, hw₁, hrest⟩ := isConstrWalk_split_append hw
        obtain ⟨v₂, hmid, hw₃⟩ := isConstrWalk_split_append hrest
        have hv₁ : v₁ = cSrc a := hmid.1.symm
        have hv₂ : v₂ = cSrc b := hw₃.1.symm
        have hv : v₁ = v₂ := hv₁.trans (heq.trans hv₂.symm)
        subst hv
        have hmid_nn : 0 ≤ constrWalkWt cWt (a :: w₂) :=
          ih (a :: w₂).length (by rw [← hn]; simp; omega) hmid rfl
        have houter_nn : 0 ≤ constrWalkWt cWt (w₁ ++ b :: w₃) :=
          ih (w₁ ++ b :: w₃).length (by rw [← hn]; simp)
            (isConstrWalk_append hw₁ hw₃) rfl
        have hsum : constrWalkWt cWt (w₁ ++ a :: w₂ ++ b :: w₃) =
            constrWalkWt cWt (a :: w₂) + constrWalkWt cWt (w₁ ++ b :: w₃) := by
          simp only [constrWalkWt, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          omega
        omega

/-- Deleting repeated-vertex closed subwalks reduces any constraint walk to a vertex-simple walk
of no larger weight when no negative closed walk exists. -/
theorem exists_simple_constrWalk_le {cSrc cDst : I → V} {cWt : I → ℤ}
    (hclosed : ∀ (u : V) (w : List I), IsConstrWalk cSrc cDst u u w → 0 ≤ constrWalkWt cWt w)
    {u v : V} {w : List I} (hw : IsConstrWalk cSrc cDst u v w) :
    ∃ w' : List I,
      IsConstrWalk cSrc cDst u v w' ∧
      (constrWalkVerts cSrc cDst u w').Nodup ∧
      constrWalkWt cWt w' ≤ constrWalkWt cWt w := by
  induction hn : w.length using Nat.strong_induction_on generalizing u v w with
  | h n ih =>
    by_cases hnd : (constrWalkVerts cSrc cDst u w).Nodup
    · exact ⟨w, hw, hnd, le_rfl⟩
    · rw [constrWalkVerts_eq_map_append hw] at hnd
      by_cases hndS : (w.map cSrc).Nodup
      · -- Then `v` repeats some vertex in `w.map cSrc`.
        have hv_mem : v ∈ w.map cSrc := by
          by_contra hnot
          exact hnd (List.nodup_append.mpr ⟨hndS, List.nodup_singleton v,
            fun x hx y hy => by
              rw [List.mem_singleton.mp hy]
              intro heq; exact hnot (heq ▸ hx)⟩)
        obtain ⟨a, ha_mem, ha_src⟩ := List.mem_map.mp hv_mem
        obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem ha_mem
        obtain ⟨x, hw₁, hw₂⟩ := isConstrWalk_split_append hw
        have hxv : x = v := hw₂.1.symm.trans ha_src
        subst hxv
        have hloop_nn : 0 ≤ constrWalkWt cWt (a :: w₂) := hclosed x (a :: w₂) hw₂
        obtain ⟨w', hw'_walk, hw'_nd, hw'_le⟩ :=
          ih w₁.length (by rw [← hn]; simp) hw₁ rfl
        refine ⟨w', hw'_walk, hw'_nd, ?_⟩
        rw [constrWalkWt_append]
        omega
      · obtain ⟨w₁, a, w₂, b, w₃, rfl, heq⟩ := exists_dup_split_list cSrc hndS
        have hsplit : w₁ ++ a :: w₂ ++ b :: w₃ = w₁ ++ ((a :: w₂) ++ (b :: w₃)) := by
          simp [List.append_assoc]
        rw [hsplit] at hw
        obtain ⟨v₁, hw₁, hrest⟩ := isConstrWalk_split_append hw
        obtain ⟨v₂, hmid, hw₃⟩ := isConstrWalk_split_append hrest
        have hv₁ : v₁ = cSrc a := hmid.1.symm
        have hv₂ : v₂ = cSrc b := hw₃.1.symm
        have hv : v₁ = v₂ := hv₁.trans (heq.trans hv₂.symm)
        subst hv
        have hmid_nn : 0 ≤ constrWalkWt cWt (a :: w₂) := hclosed v₁ (a :: w₂) hmid
        obtain ⟨w', hw'_walk, hw'_nd, hw'_le⟩ :=
          ih (w₁ ++ b :: w₃).length (by rw [← hn]; simp)
            (isConstrWalk_append hw₁ hw₃) rfl
        have hsum : constrWalkWt cWt (w₁ ++ a :: w₂ ++ b :: w₃) =
            constrWalkWt cWt (a :: w₂) + constrWalkWt cWt (w₁ ++ b :: w₃) := by
          simp only [constrWalkWt, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          omega
        exact ⟨w', hw'_walk, hw'_nd, by omega⟩

/-- One Bellman–Ford relaxation pass from a zero-cost origin into every vertex. -/
noncomputable def bfStep [Fintype I] [DecidableEq V]
    (cSrc cDst : I → V) (cWt : I → ℤ) (f : V → ℤ) (v : V) : ℤ :=
  (insert (f v)
    ((Finset.univ.filter fun i : I => cDst i = v).image fun i => f (cSrc i) + cWt i)).min'
    (Finset.insert_nonempty _ _)

/-- `k`-step Bellman–Ford distance table starting from `0` at every vertex. -/
noncomputable def bfIter [Fintype I] [DecidableEq V]
    (cSrc cDst : I → V) (cWt : I → ℤ) : ℕ → V → ℤ
  | 0 => fun _ => 0
  | k + 1 => bfStep cSrc cDst cWt (bfIter cSrc cDst cWt k)

private lemma bfStep_le_self [Fintype I] [DecidableEq V]
    (cSrc cDst : I → V) (cWt : I → ℤ) (f : V → ℤ) (v : V) :
    bfStep cSrc cDst cWt f v ≤ f v :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

private lemma bfStep_le_edge [Fintype I] [DecidableEq V]
    (cSrc cDst : I → V) (cWt : I → ℤ) (f : V → ℤ) (i : I) :
    bfStep cSrc cDst cWt f (cDst i) ≤ f (cSrc i) + cWt i := by
  refine Finset.min'_le _ _ (Finset.mem_insert_of_mem ?_)
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩, rfl⟩

private lemma bfIter_le_of_walk [Fintype I] [DecidableEq V]
    (cSrc cDst : I → V) (cWt : I → ℤ) :
    ∀ (k : ℕ) {u v : V} {w : List I},
      IsConstrWalk cSrc cDst u v w → w.length ≤ k →
      bfIter cSrc cDst cWt k v ≤ constrWalkWt cWt w
  | 0, u, v, w, hw, hlen => by
    cases w with
    | nil => simp [bfIter]
    | cons _ _ => simp at hlen
  | k + 1, u, v, w, hw, hlen => by
    by_cases hlek : w.length ≤ k
    · exact (bfStep_le_self cSrc cDst cWt (bfIter cSrc cDst cWt k) v).trans
        (bfIter_le_of_walk cSrc cDst cWt k hw hlek)
    · cases hrev : w.reverse with
      | nil =>
        have hnil : w = [] := List.reverse_eq_nil_iff.mp hrev
        subst hnil; simp at hlek
      | cons i_last rest_rev =>
        have hw_eq : w = rest_rev.reverse ++ [i_last] := by
          have := congrArg List.reverse hrev
          simpa using this
        rw [hw_eq] at hw hlen ⊢
        obtain ⟨x, hrest, hlast⟩ := isConstrWalk_split_append hw
        have hdst : cDst i_last = v := hlast.2
        have hsrc : cSrc i_last = x := hlast.1
        have hlen_rest : rest_rev.reverse.length ≤ k := by
          simp only [List.length_append, List.length_singleton, List.length_reverse] at hlen ⊢
          omega
        have hih := bfIter_le_of_walk cSrc cDst cWt k hrest hlen_rest
        have hedge := bfStep_le_edge cSrc cDst cWt (bfIter cSrc cDst cWt k) i_last
        rw [hdst, hsrc] at hedge
        simp only [bfIter, constrWalkWt_append, constrWalkWt_cons, constrWalkWt_nil, add_zero]
        omega

private lemma exists_walk_eq_bfIter [Fintype I] [DecidableEq V]
    (cSrc cDst : I → V) (cWt : I → ℤ) :
    ∀ (k : ℕ) (v : V),
      ∃ (u : V) (w : List I),
        IsConstrWalk cSrc cDst u v w ∧ w.length ≤ k ∧
        constrWalkWt cWt w = bfIter cSrc cDst cWt k v
  | 0, v => ⟨v, [], rfl, le_rfl, rfl⟩
  | k + 1, v => by
    have hmem := Finset.min'_mem
      (insert (bfIter cSrc cDst cWt k v)
        ((Finset.univ.filter fun i : I => cDst i = v).image fun i =>
          bfIter cSrc cDst cWt k (cSrc i) + cWt i))
      (Finset.insert_nonempty _ _)
    change bfIter cSrc cDst cWt (k + 1) v ∈ _ at hmem
    rcases Finset.mem_insert.mp hmem with heq | himg
    · obtain ⟨u, w, hw, hlen, hwt⟩ := exists_walk_eq_bfIter cSrc cDst cWt k v
      exact ⟨u, w, hw, by omega, hwt.trans heq.symm⟩
    · obtain ⟨i, hi_flt, hi_eq⟩ := Finset.mem_image.mp himg
      have hdst : cDst i = v := (Finset.mem_filter.mp hi_flt).2
      obtain ⟨u, w, hw, hlen, hwt⟩ := exists_walk_eq_bfIter cSrc cDst cWt k (cSrc i)
      refine ⟨u, w ++ [i], isConstrWalk_append hw ⟨rfl, hdst⟩, by simp; omega, ?_⟩
      simp only [constrWalkWt_append, constrWalkWt_cons, constrWalkWt_nil, add_zero, hwt]
      exact hi_eq

/-- **General Integral Difference-Constraint Theorem:**
On any finite vertex set `V` with finite weighted constraint system `(I, cSrc, cDst, cWt)`,
there exists an integral potential `h : V → ℤ` satisfying `h (cSrc i) - h (cDst i) ≤ cWt i`
for every constraint `i : I` if and only if every simple constraint circuit has nonnegative
total weight. -/
theorem exists_int_potential_of_no_neg_circuit [Fintype V] [DecidableEq V] [Fintype I]
    (cSrc cDst : I → V) (cWt : I → ℤ) :
    (∃ h : V → ℤ, ∀ i : I, h (cSrc i) - h (cDst i) ≤ cWt i) ↔
    (∀ (u : V) (w : List I), IsSimpleConstrCircuit cSrc cDst u w → 0 ≤ constrWalkWt cWt w) := by
  constructor
  · rintro ⟨h, hh⟩ u w hsc
    have htel := constrWalk_telescope hh hsc.2.1
    omega
  · intro hsimple
    have hclosed : ∀ (u : V) (w : List I), IsConstrWalk cSrc cDst u u w → 0 ≤ constrWalkWt cWt w :=
      fun _ _ hw => closed_constrWalk_nonneg_of_simple_circuits hsimple hw
    let n : ℕ := Fintype.card V
    have hstab : ∀ v : V, bfIter cSrc cDst cWt (n + 1) v = bfIter cSrc cDst cWt n v := by
      intro v
      apply le_antisymm (bfStep_le_self cSrc cDst cWt (bfIter cSrc cDst cWt n) v)
      obtain ⟨u, w, hw, _, hwt⟩ := exists_walk_eq_bfIter cSrc cDst cWt (n + 1) v
      obtain ⟨w', hw'_walk, hw'_nd, hw'_le⟩ := exists_simple_constrWalk_le hclosed hw
      have hlen_le : w'.length ≤ n := by
        have h1 : (constrWalkVerts cSrc cDst u w').length ≤ Fintype.card V :=
          hw'_nd.length_le_card
        rw [constrWalkVerts_eq_map_append hw'_walk, List.length_append, List.length_map,
          List.length_singleton] at h1
        omega
      have hle_n := bfIter_le_of_walk cSrc cDst cWt n hw'_walk hlen_le
      change bfIter cSrc cDst cWt n v ≤ bfIter cSrc cDst cWt (n + 1) v
      omega
    refine ⟨fun v => -bfIter cSrc cDst cWt n v, fun i => ?_⟩
    have hedge := bfStep_le_edge cSrc cDst cWt (bfIter cSrc cDst cWt n) i
    change bfIter cSrc cDst cWt (n + 1) (cDst i) ≤ bfIter cSrc cDst cWt n (cSrc i) + cWt i at hedge
    rw [hstab (cDst i)] at hedge
    dsimp only
    omega

/-- Closed-walk form of `exists_int_potential_of_no_neg_circuit`. -/
theorem exists_int_potential_iff_no_neg_closed_walk [Fintype V] [DecidableEq V] [Fintype I]
    (cSrc cDst : I → V) (cWt : I → ℤ) :
    (∃ h : V → ℤ, ∀ i : I, h (cSrc i) - h (cDst i) ≤ cWt i) ↔
    (∀ (u : V) (w : List I), IsConstrWalk cSrc cDst u u w → 0 ≤ constrWalkWt cWt w) := by
  rw [exists_int_potential_of_no_neg_circuit]
  exact ⟨fun h u w hw => closed_constrWalk_nonneg_of_simple_circuits h hw,
    fun h u w hsc => h u w hsc.2.1⟩

end DifferenceConstraints

/-! ## Section 2: Exact Integer Height Switching & Prefix-Switch Decomposition -/

section IntegerHeightSwitching

variable {V E : Type*}

/-- Binary feasibility of an integer height potential `h : V → ℤ`: on every signed step `s`,
`h (stepSrc s) - h (stepDst s) ≤ stepA c s`. -/
def IsFeasibleHeight (src dst : E → V) (c : E → Bool) (h : V → ℤ) : Prop :=
  ∀ s : E × Bool, h (stepSrc src dst s) - h (stepDst src dst s) ≤ stepA c s

/-- Edgewise characterization of `IsFeasibleHeight`: `c(e) + h(src e) - h(dst e) ∈ {0, 1}`. -/
lemma isFeasibleHeight_iff_edge {src dst : E → V} {c : E → Bool} {h : V → ℤ} :
    IsFeasibleHeight src dst c h ↔
      ∀ e : E, 0 ≤ bitInt (c e) + h (src e) - h (dst e) ∧
        bitInt (c e) + h (src e) - h (dst e) ≤ 1 := by
  constructor
  · intro hh e
    have hf := hh (e, false)
    have hb := hh (e, true)
    simp only [stepSrc, stepDst, stepA, Bool.false_eq_true, ↓reduceIte] at hf hb
    omega
  · intro he s
    rcases s with ⟨e, b⟩
    have ⟨h0, h1⟩ := he e
    cases b <;> simp only [stepSrc, stepDst, stepA, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- `H`-orientation characterization of `IsFeasibleHeight`: along every arc of `H`, the height
drops by `0` or `1`. -/
lemma isFeasibleHeight_iff_H_drop {src dst : E → V} {c : E → Bool} {h : V → ℤ} :
    IsFeasibleHeight src dst c h ↔
      ∀ e : E, 0 ≤ h (srcH src dst c e) - h (dstH src dst c e) ∧
        h (srcH src dst c e) - h (dstH src dst c e) ≤ 1 := by
  rw [isFeasibleHeight_iff_edge]
  constructor <;> intro hh e
  · have h := hh e
    cases hc : c e <;> simp only [srcH, dstH, hc, bitInt_false, bitInt_true, Bool.false_eq_true,
      ↓reduceIte] at h ⊢ <;> omega
  · have h := hh e
    cases hc : c e <;> simp only [srcH, dstH, hc, bitInt_false, bitInt_true, Bool.false_eq_true,
      ↓reduceIte] at h ⊢ <;> omega

/-- Switched edge bit induced by an integer height potential `h : V → ℤ`. -/
def switchBitInt (src dst : E → V) (c : E → Bool) (h : V → ℤ) (e : E) : Bool :=
  decide (bitInt (c e) + h (src e) - h (dst e) = 1)

/-- Exact integer identity `c'(e) = c(e) + h(src e) - h(dst e)` for feasible heights. -/
lemma bitInt_switchBitInt {src dst : E → V} {c : E → Bool} {h : V → ℤ}
    (hh : IsFeasibleHeight src dst c h) (e : E) :
    bitInt (switchBitInt src dst c h e) = bitInt (c e) + h (src e) - h (dst e) := by
  have ⟨h0, h1⟩ := isFeasibleHeight_iff_edge.mp hh e
  unfold switchBitInt
  by_cases heq : bitInt (c e) + h (src e) - h (dst e) = 1
  · simp [heq]
  · simp only [heq, decide_false, bitInt_false]
    omega

lemma switchBitInt_stepR {src dst : E → V} {c : E → Bool} {h : V → ℤ}
    (hh : IsFeasibleHeight src dst c h) (s : E × Bool) :
    stepR (switchBitInt src dst c h) s =
      stepR c s + h (stepSrc src dst s) - h (stepDst src dst s) := by
  have hb := bitInt_switchBitInt hh s.1
  rcases s with ⟨e, b⟩
  dsimp only at hb
  cases b <;> simp only [stepR, stepSrc, stepDst, ↓reduceIte, Bool.false_eq_true] <;> omega

lemma switchBitInt_stepA {src dst : E → V} {c : E → Bool} {h : V → ℤ}
    (hh : IsFeasibleHeight src dst c h) (s : E × Bool) :
    stepA (switchBitInt src dst c h) s =
      stepA c s - h (stepSrc src dst s) + h (stepDst src dst s) := by
  have hb := bitInt_switchBitInt hh s.1
  rcases s with ⟨e, b⟩
  dsimp only at hb
  cases b <;> simp only [stepA, stepSrc, stepDst, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- **Exact Path-Sum Telescoping Under Integer Height Switching:**
`walkR c' w = walkR c w + h x - h y` and `walkA c' w = walkA c w - h x + h y`. -/
theorem switchBitInt_path_sum {src dst : E → V} {c : E → Bool} {h : V → ℤ}
    (hh : IsFeasibleHeight src dst c h) {x y : V} {w : List (E × Bool)}
    (hw : IsSignedWalk src dst x y w) :
    walkR (switchBitInt src dst c h) w = walkR c w + h x - h y ∧
    walkA (switchBitInt src dst c h) w = walkA c w - h x + h y := by
  induction w generalizing x with
  | nil =>
    have hxy : x = y := hw
    subst hxy; simp
  | cons s ws ih =>
    obtain ⟨hR, hA⟩ := ih hw.2
    have hsR := switchBitInt_stepR hh s
    have hsA := switchBitInt_stepA hh s
    rw [hw.1] at hsR hsA
    simp only [walkR_cons, walkA_cons]
    constructor <;> omega

lemma switchBitInt_closed_walk_R {src dst : E → V} {c : E → Bool} {h : V → ℤ}
    (hh : IsFeasibleHeight src dst c h) {u : V} {w : List (E × Bool)}
    (hw : IsSignedWalk src dst u u w) :
    walkR (switchBitInt src dst c h) w = walkR c w := by
  have := (switchBitInt_path_sum hh hw).1; omega

lemma switchBitInt_closed_walk_A {src dst : E → V} {c : E → Bool} {h : V → ℤ}
    (hh : IsFeasibleHeight src dst c h) {u : V} {w : List (E × Bool)}
    (hw : IsSignedWalk src dst u u w) :
    walkA (switchBitInt src dst c h) w = walkA c w := by
  have := (switchBitInt_path_sum hh hw).2; omega

/-- Integer height switching preserves both closed-walk budgets (`walkA ≥ 1`, `walkR ≥ 2`). -/
theorem switchBitInt_preserves_budgets {src dst : E → V} {c : E → Bool} {h : V → ℤ}
    (hh : IsFeasibleHeight src dst c h)
    (hA : ∀ u w, IsSimpleCircuit src dst u w → 1 ≤ walkA c w)
    (hR : ∀ u w, IsSimpleCircuit src dst u w → 2 ≤ walkR c w) :
    (∀ u w, IsSimpleCircuit src dst u w → 1 ≤ walkA (switchBitInt src dst c h) w) ∧
    (∀ u w, IsSimpleCircuit src dst u w → 2 ≤ walkR (switchBitInt src dst c h) w) :=
  ⟨fun u w hsc => by rw [switchBitInt_closed_walk_A hh hsc.2.1]; exact hA u w hsc,
   fun u w hsc => by rw [switchBitInt_closed_walk_R hh hsc.2.1]; exact hR u w hsc⟩

/-- Ordinary parity update under integer height switching:
`p'(v) = xor (p v) (h v % 2 ≠ 0)`. -/
theorem switchBitInt_ordinary_bit {src dst : E → V} {c : E → Bool} {h : V → ℤ}
    (hh : IsFeasibleHeight src dst c h) {S : Finset V} {p : V → Bool}
    (hp : ∀ e : E, src e ∉ S → dst e ∉ S → c e = xor (p (src e)) (p (dst e))) :
    let p' : V → Bool := fun v => xor (p v) (decide (h v % 2 ≠ 0))
    ∀ e : E, src e ∉ S → dst e ∉ S →
      switchBitInt src dst c h e = xor (p' (src e)) (p' (dst e)) := by
  intro p' e hu hv
  have hb := bitInt_switchBitInt hh e
  have hce := hp e hu hv
  have hmod : bitInt (switchBitInt src dst c h e) % 2 =
      (bitInt (c e) + h (src e) - h (dst e)) % 2 := congrArg (· % 2) hb
  have hsu : h (src e) % 2 = 0 ∨ h (src e) % 2 = 1 := by omega
  have hdv : h (dst e) % 2 = 0 ∨ h (dst e) % 2 = 1 := by omega
  have hbit_eq : ∀ b₁ b₂ : Bool, bitInt b₁ % 2 = bitInt b₂ % 2 → b₁ = b₂ := by
    intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> simp_all [bitInt]
  apply hbit_eq
  rw [hmod, hce]
  dsimp only [p']
  rcases hsu with hs | hs <;> rcases hdv with hd | hd <;>
    cases p (src e) <;> cases p (dst e) <;>
    simp [hs, hd, bitInt] <;> omega

lemma isFeasibleHeight_sub_const {src dst : E → V} {c : E → Bool} {h : V → ℤ} (k : ℤ)
    (hh : IsFeasibleHeight src dst c h) :
    IsFeasibleHeight src dst c (fun v => h v - k) := by
  intro s
  have := hh s
  dsimp only
  omega

lemma switchBitInt_sub_const (src dst : E → V) (c : E → Bool) (h : V → ℤ) (k : ℤ) :
    switchBitInt src dst c (fun v => h v - k) = switchBitInt src dst c h := by
  funext e
  simp only [switchBitInt]
  have heq : bitInt (c e) + (h (src e) - k) - (h (dst e) - k) =
      bitInt (c e) + h (src e) - h (dst e) := by omega
  rw [heq]

/-- A binary prefix `IsPrefixH src dst c hb` corresponds identically to a `{0, 1}`-valued
feasible integer height `bitInt ∘ hb`. -/
lemma isFeasibleHeight_of_isPrefixH {src dst : E → V} {c : E → Bool} {hb : V → Bool}
    (hh : IsPrefixH src dst c hb) :
    IsFeasibleHeight src dst c (fun v => bitInt (hb v)) ∧
    switchBitInt src dst c (fun v => bitInt (hb v)) = switchBit src dst c hb := by
  have hfeas : IsFeasibleHeight src dst c (fun v => bitInt (hb v)) := by
    rw [isFeasibleHeight_iff_edge]
    intro e
    have hb_eq := bitInt_switchBit hh e
    have h0 := bitInt_nonneg (switchBit src dst c hb e)
    have h1 := bitInt_le_one (switchBit src dst c hb e)
    omega
  refine ⟨hfeas, ?_⟩
  funext e
  have h1 := bitInt_switchBitInt hfeas e
  have h2 := bitInt_switchBit hh e
  cases hs1 : switchBitInt src dst c (fun v => bitInt (hb v)) e <;>
    cases hs2 : switchBit src dst c hb e
  · rfl
  · rw [hs1] at h1; rw [hs2] at h2; simp only [bitInt_false, bitInt_true] at h1 h2; omega
  · rw [hs1] at h1; rw [hs2] at h2; simp only [bitInt_false, bitInt_true] at h1 h2; omega
  · rfl

/-- Conversely, every `{0, 1}`-valued feasible integer height is a valid binary prefix `IsPrefixH`. -/
lemma isPrefixH_of_binary_feasible {src dst : E → V} {c : E → Bool} {h : V → ℤ}
    (hh : IsFeasibleHeight src dst c h) (hbin : ∀ v : V, h v = 0 ∨ h v = 1) :
    let hb : V → Bool := fun v => decide (h v = 1)
    IsPrefixH src dst c hb ∧
    switchBit src dst c hb = switchBitInt src dst c h ∧
    (∀ v : V, bitInt (hb v) = h v) := by
  intro hb
  have hbit : ∀ v : V, bitInt (hb v) = h v := fun v => by
    rcases hbin v with h0 | h0 <;> simp [hb, h0]
  have hpref : IsPrefixH src dst c hb := by
    intro e hd
    have hd1 : h (dstH src dst c e) = 1 := of_decide_eq_true hd
    have hdrop := (isFeasibleHeight_iff_H_drop.mp hh e).1
    rcases hbin (srcH src dst c e) with h0 | h1
    · omega
    · exact decide_eq_true h1
  have hsame := (isFeasibleHeight_of_isPrefixH hpref).2
  have hfun : (fun v => bitInt (hb v)) = h := funext hbit
  rw [hfun] at hsame
  exact ⟨hpref, hsame.symm, hbit⟩

/-- Sequential application of a list of binary prefix switches to an edge-bit function `c`. -/
def applyPrefixList (src dst : E → V) : (E → Bool) → List (V → Bool) → (E → Bool)
  | c, [] => c
  | c, hb :: hs => applyPrefixList src dst (switchBit src dst c hb) hs

/-- Predicate that each binary indicator in `hs` is a valid `IsPrefixH` for the current bit
vector produced by preceding prefix switches. -/
def IsValidPrefixSeq (src dst : E → V) : (E → Bool) → List (V → Bool) → Prop
  | _, [] => True
  | c, hb :: hs => IsPrefixH src dst c hb ∧ IsValidPrefixSeq src dst (switchBit src dst c hb) hs

/-- **Successive Prefix-Switch Decomposition:**
Every feasible integer height switch `h : V → ℤ` on a finite vertex set decomposes into a finite
sequence `hs` of valid binary prefix switches (`IsPrefixH`) realizing the exact same edge bits
`switchBitInt src dst c h` (with `h` equal to the sum of the prefix indicators up to a global
additive constant). -/
theorem int_switch_decomp_prefix_switches [Fintype V] {src dst : E → V} {c : E → Bool}
    {h : V → ℤ} (hh : IsFeasibleHeight src dst c h) :
    ∃ (m : ℤ) (hs : List (V → Bool)),
      IsValidPrefixSeq src dst c hs ∧
      applyPrefixList src dst c hs = switchBitInt src dst c h ∧
      ∀ v : V, h v = m + (hs.map fun hb => bitInt (hb v)).sum := by
  have hbound_decomp : ∀ (M : ℕ) (c₀ : E → Bool) (h₀ : V → ℤ),
      IsFeasibleHeight src dst c₀ h₀ →
      (∀ v : V, 0 ≤ h₀ v ∧ h₀ v ≤ (M : ℤ)) →
      ∃ hs : List (V → Bool),
        IsValidPrefixSeq src dst c₀ hs ∧
        applyPrefixList src dst c₀ hs = switchBitInt src dst c₀ h₀ ∧
        ∀ v : V, h₀ v = (hs.map fun hb => bitInt (hb v)).sum := by
    intro M
    induction M with
    | zero =>
      intro c₀ h₀ hh₀ hbd
      have hzero : ∀ v : V, h₀ v = 0 := fun v => by have := hbd v; omega
      refine ⟨[], trivial, ?_, fun v => by simp [hzero v]⟩
      funext e
      simp only [applyPrefixList, switchBitInt, hzero (src e), hzero (dst e), add_zero, sub_zero]
      cases c₀ e <;> rfl
    | succ k ih =>
      intro c₀ h₀ hh₀ hbd
      let hb : V → Bool := fun v => decide (0 < h₀ v)
      have hpref : IsPrefixH src dst c₀ hb := by
        intro e hd
        have hd_pos : 0 < h₀ (dstH src dst c₀ e) := of_decide_eq_true hd
        have hdrop := (isFeasibleHeight_iff_H_drop.mp hh₀ e).1
        exact decide_eq_true (by omega)
      let c₁ : E → Bool := switchBit src dst c₀ hb
      let h₁ : V → ℤ := fun v => h₀ v - bitInt (hb v)
      have hcancel : ∀ e : E,
          bitInt (c₁ e) + h₁ (src e) - h₁ (dst e) = bitInt (c₀ e) + h₀ (src e) - h₀ (dst e) := by
        intro e
        have hb1 := bitInt_switchBit hpref e
        dsimp only [c₁, h₁]
        omega
      have hh₁ : IsFeasibleHeight src dst c₁ h₁ := by
        rw [isFeasibleHeight_iff_edge]
        intro e
        rw [hcancel e]
        exact isFeasibleHeight_iff_edge.mp hh₀ e
      have hbd₁ : ∀ v : V, 0 ≤ h₁ v ∧ h₁ v ≤ (k : ℤ) := by
        intro v
        have ⟨hlo, hhi⟩ := hbd v
        dsimp only [h₁, hb]
        by_cases hpos : 0 < h₀ v
        · simp only [hpos, decide_true, bitInt_true]; omega
        · simp only [hpos, decide_false, bitInt_false]; omega
      obtain ⟨hs, hval, happ, hsum⟩ := ih c₁ h₁ hh₁ hbd₁
      refine ⟨hb :: hs, ⟨hpref, hval⟩, ?_, fun v => ?_⟩
      · rw [applyPrefixList, happ]
        funext e
        simp only [switchBitInt, hcancel e]
      · simp only [List.map_cons, List.sum_cons, ← hsum v, h₁]
        omega
  by_cases hemp : IsEmpty V
  · refine ⟨0, [], trivial, ?_, fun v => hemp.elim v⟩
    funext e; exact hemp.elim (src e)
  · have hne : (Finset.univ : Finset V).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact not_isEmpty_iff.mp hemp
    obtain ⟨vmin, _, hmin⟩ := Finset.exists_min_image Finset.univ h hne
    obtain ⟨vmax, _, hmax⟩ := Finset.exists_max_image Finset.univ h hne
    let m : ℤ := h vmin
    let h₀ : V → ℤ := fun v => h v - m
    have hh₀ : IsFeasibleHeight src dst c h₀ := isFeasibleHeight_sub_const m hh
    have hbd : ∀ v : V, 0 ≤ h₀ v ∧ h₀ v ≤ ((h vmax - m).toNat : ℤ) := fun v => by
      have h1 := hmin v (Finset.mem_univ v)
      have h2 := hmax v (Finset.mem_univ v)
      dsimp only [h₀, m]
      have hnn : 0 ≤ h vmax - h vmin := by omega
      rw [Int.toNat_of_nonneg hnn]
      omega
    obtain ⟨hs, hval, happ, hsum⟩ := hbound_decomp (h vmax - m).toNat c h₀ hh₀ hbd
    refine ⟨m, hs, hval, ?_, fun v => ?_⟩
    · rw [happ]; exact switchBitInt_sub_const src dst c h m
    · have hv := hsum v
      dsimp only [h₀] at hv
      omega

end IntegerHeightSwitching

/-! ## Section 3: Exact Integer & Binary Switch Criterion for Acyclic Short Links -/

section AcyclicLinksCriterion

variable {V E : Type*}

/-- Minimum `walkA` cost of a signed walk from `x` to `y` (`⊤` when unreachable). -/
noncomputable def minWalkA (src dst : E → V) (c : E → Bool) (x y : V) : WithTop ℤ :=
  if h : ∃ k : ℕ, ∃ w : List (E × Bool), IsSignedWalk src dst x y w ∧ walkA c w = (k : ℤ)
  then ((Nat.find h : ℕ) : ℤ)
  else ⊤

/-- Minimum `walkR` cost of a signed walk from `x` to `y` (`⊤` when unreachable). -/
noncomputable def minWalkR (src dst : E → V) (c : E → Bool) (x y : V) : WithTop ℤ :=
  if h : ∃ k : ℕ, ∃ w : List (E × Bool), IsSignedWalk src dst x y w ∧ walkR c w = (k : ℤ)
  then ((Nat.find h : ℕ) : ℤ)
  else ⊤

/-- Subtract `2` in `WithTop ℤ`, fixing `⊤`. -/
def subTwoWT : WithTop ℤ → WithTop ℤ
  | ⊤ => ⊤
  | (a : ℤ) => ((a - 2 : ℤ) : WithTop ℤ)

@[simp] lemma subTwoWT_top : subTwoWT ⊤ = ⊤ := rfl
@[simp] lemma subTwoWT_coe (a : ℤ) : subTwoWT (a : WithTop ℤ) = ((a - 2 : ℤ) : WithTop ℤ) := rfl

lemma minWalkA_le_walkA {src dst : E → V} {c : E → Bool} {x y : V} {w : List (E × Bool)}
    (hw : IsSignedWalk src dst x y w) :
    minWalkA src dst c x y ≤ (walkA c w : WithTop ℤ) := by
  have hnn : 0 ≤ walkA c w := walkA_nonneg c w
  have hex : ∃ k : ℕ, ∃ l : List (E × Bool), IsSignedWalk src dst x y l ∧ walkA c l = (k : ℤ) :=
    ⟨(walkA c w).toNat, w, hw, (Int.toNat_of_nonneg hnn).symm⟩
  simp only [minWalkA, hex, ↓reduceDIte]
  have hle : Nat.find hex ≤ (walkA c w).toNat :=
    Nat.find_min' hex ⟨w, hw, (Int.toNat_of_nonneg hnn).symm⟩
  exact WithTop.coe_le_coe.mpr (by omega)

lemma minWalkR_le_walkR {src dst : E → V} {c : E → Bool} {x y : V} {w : List (E × Bool)}
    (hw : IsSignedWalk src dst x y w) :
    minWalkR src dst c x y ≤ (walkR c w : WithTop ℤ) := by
  have hnn : 0 ≤ walkR c w := walkR_nonneg c w
  have hex : ∃ k : ℕ, ∃ l : List (E × Bool), IsSignedWalk src dst x y l ∧ walkR c l = (k : ℤ) :=
    ⟨(walkR c w).toNat, w, hw, (Int.toNat_of_nonneg hnn).symm⟩
  simp only [minWalkR, hex, ↓reduceDIte]
  have hle : Nat.find hex ≤ (walkR c w).toNat :=
    Nat.find_min' hex ⟨w, hw, (Int.toNat_of_nonneg hnn).symm⟩
  exact WithTop.coe_le_coe.mpr (by omega)

lemma exists_walk_eq_minWalkA {src dst : E → V} {c : E → Bool} {x y : V} {m : ℤ}
    (hm : minWalkA src dst c x y = (m : WithTop ℤ)) :
    0 ≤ m ∧ ∃ w : List (E × Bool), IsSignedWalk src dst x y w ∧ walkA c w = m := by
  unfold minWalkA at hm
  split_ifs at hm with hex
  · have hm_eq : ((Nat.find hex : ℕ) : ℤ) = m := WithTop.coe_eq_coe.mp hm
    obtain ⟨w, hw, hwt⟩ := Nat.find_spec hex
    exact ⟨by omega, w, hw, hwt.trans hm_eq⟩
  · exact absurd hm (WithTop.top_ne_coe)

lemma exists_walk_eq_minWalkR {src dst : E → V} {c : E → Bool} {x y : V} {m : ℤ}
    (hm : minWalkR src dst c x y = (m : WithTop ℤ)) :
    0 ≤ m ∧ ∃ w : List (E × Bool), IsSignedWalk src dst x y w ∧ walkR c w = m := by
  unfold minWalkR at hm
  split_ifs at hm with hex
  · have hm_eq : ((Nat.find hex : ℕ) : ℤ) = m := WithTop.coe_eq_coe.mp hm
    obtain ⟨w, hw, hwt⟩ := Nat.find_spec hex
    exact ⟨by omega, w, hw, hwt.trans hm_eq⟩
  · exact absurd hm (WithTop.top_ne_coe)

lemma minWalkA_nonneg (src dst : E → V) (c : E → Bool) (x y : V) :
    (0 : WithTop ℤ) ≤ minWalkA src dst c x y := by
  unfold minWalkA
  split_ifs
  · exact WithTop.coe_le_coe.mpr (Nat.cast_nonneg _)
  · exact le_top

lemma minWalkA_self (src dst : E → V) (c : E → Bool) (x : V) :
    minWalkA src dst c x x = 0 := by
  apply le_antisymm
  · have h := minWalkA_le_walkA (src := src) (dst := dst) (c := c) (w := []) (x := x) (y := x) rfl
    simpa using h
  · exact minWalkA_nonneg src dst c x x

lemma minWalkA_triangle (src dst : E → V) (c : E → Bool) (x y z : V) :
    minWalkA src dst c x z ≤ minWalkA src dst c x y + minWalkA src dst c y z := by
  cases hxy : minWalkA src dst c x y with
  | top => simp
  | coe a =>
    cases hyz : minWalkA src dst c y z with
    | top => simp
    | coe b =>
      obtain ⟨_, w₁, hw₁, hwt₁⟩ := exists_walk_eq_minWalkA hxy
      obtain ⟨_, w₂, hw₂, hwt₂⟩ := exists_walk_eq_minWalkA hyz
      have hle := minWalkA_le_walkA (c := c) (isSignedWalk_append hw₁ hw₂)
      rw [walkA_append, hwt₁, hwt₂] at hle
      exact hle

lemma minWalkA_bin_triangle (src dst : E → V) (c : E → Bool) (x y z : V) :
    min (minWalkA src dst c x z) (1 : WithTop ℤ) ≤
      min (minWalkA src dst c x y) (1 : WithTop ℤ) +
      min (minWalkA src dst c y z) (1 : WithTop ℤ) := by
  have hnn1 : (0 : WithTop ℤ) ≤ min (minWalkA src dst c x y) (1 : WithTop ℤ) :=
    le_min (minWalkA_nonneg _ _ _ _ _) (WithTop.coe_le_coe.mpr (by decide))
  have hnn2 : (0 : WithTop ℤ) ≤ min (minWalkA src dst c y z) (1 : WithTop ℤ) :=
    le_min (minWalkA_nonneg _ _ _ _ _) (WithTop.coe_le_coe.mpr (by decide))
  by_cases h1 : (1 : WithTop ℤ) ≤ minWalkA src dst c x y
  · rw [min_eq_right h1]
    calc min (minWalkA src dst c x z) (1 : WithTop ℤ) ≤ (1 : WithTop ℤ) := min_le_right _ _
      _ = (1 : WithTop ℤ) + 0 := (add_zero _).symm
      _ ≤ (1 : WithTop ℤ) + min (minWalkA src dst c y z) (1 : WithTop ℤ) :=
        add_le_add_right hnn2 _
  · by_cases h2 : (1 : WithTop ℤ) ≤ minWalkA src dst c y z
    · rw [min_eq_right h2]
      calc min (minWalkA src dst c x z) (1 : WithTop ℤ) ≤ (1 : WithTop ℤ) := min_le_right _ _
        _ = 0 + (1 : WithTop ℤ) := (zero_add _).symm
        _ ≤ min (minWalkA src dst c x y) (1 : WithTop ℤ) + (1 : WithTop ℤ) :=
          add_le_add_left hnn1 _
    · push Not at h1 h2
      rw [min_eq_left (le_of_lt h1), min_eq_left (le_of_lt h2)]
      exact (min_le_left _ _).trans (minWalkA_triangle src dst c x y z)

/-- Terminal cost matrix `B_π` for unrestricted integer height switching. -/
noncomputable def markMatrixB (src dst : E → V) (c : E → Bool) (S : Finset V)
    (π : {v : V // v ∈ S} ≃ Fin S.card) (x y : {v : V // v ∈ S}) : WithTop ℤ :=
  if (π x).1 < (π y).1 then
    min (minWalkA src dst c x.1 y.1) (subTwoWT (minWalkR src dst c y.1 x.1))
  else
    minWalkA src dst c x.1 y.1

/-- Terminal cost matrix `B_π^{bin}` for a single binary prefix switch (`a ↦ min(a, 1)`). -/
noncomputable def markMatrixBBin (src dst : E → V) (c : E → Bool) (S : Finset V)
    (π : {v : V // v ∈ S} ≃ Fin S.card) (x y : {v : V // v ∈ S}) : WithTop ℤ :=
  if (π x).1 < (π y).1 then
    min (min (minWalkA src dst c x.1 y.1) (1 : WithTop ℤ)) (subTwoWT (minWalkR src dst c y.1 x.1))
  else
    min (minWalkA src dst c x.1 y.1) (1 : WithTop ℤ)

/-- Cyclic cost of a terminal walk `L` under cost matrix `B : α → α → WithTop ℤ`. -/
def closedMarkCostGo {α : Type*} (B : α → α → WithTop ℤ) (first : α) : α → List α → WithTop ℤ
  | curr, [] => B curr first
  | curr, next :: rest => B curr next + closedMarkCostGo B first next rest

/-- Total cyclic weight of a closed terminal walk `L` under `B` (0 on empty list). -/
def closedMarkCost {α : Type*} (B : α → α → WithTop ℤ) : List α → WithTop ℤ
  | [] => 0
  | a :: as => closedMarkCostGo B a a as

private lemma closedMarkCostGo_ge_telescope {α : Type*} {B : α → α → WithTop ℤ} {h : α → ℤ}
    (hB : ∀ x y : α, ((h x - h y : ℤ) : WithTop ℤ) ≤ B x y) (first : α) :
    ∀ (curr : α) (rest : List α),
      ((h curr - h first : ℤ) : WithTop ℤ) ≤ closedMarkCostGo B first curr rest
  | curr, [] => hB curr first
  | curr, next :: rest => by
    simp only [closedMarkCostGo]
    have h1 := hB curr next
    have h2 := closedMarkCostGo_ge_telescope hB first next rest
    have hadd : ((h curr - h first : ℤ) : WithTop ℤ) =
        ((h curr - h next : ℤ) : WithTop ℤ) + ((h next - h first : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add]
      congr 1; omega
    rw [hadd]
    exact add_le_add h1 h2

lemma closedMarkCost_nonneg_of_potential {α : Type*} {B : α → α → WithTop ℤ} {h : α → ℤ}
    (hB : ∀ x y : α, ((h x - h y : ℤ) : WithTop ℤ) ≤ B x y) (L : List α) :
    (0 : WithTop ℤ) ≤ closedMarkCost B L := by
  cases L with
  | nil => simp [closedMarkCost]
  | cons a as =>
    have h1 := closedMarkCostGo_ge_telescope hB a a as
    simpa [closedMarkCost, sub_self] using h1

private lemma closedMarkCostGo_append {α : Type*} (B : α → α → WithTop ℤ) (first : α) :
    ∀ (curr : α) (l₁ : List α) (x : α) (l₂ : List α),
      closedMarkCostGo B first curr (l₁ ++ x :: l₂) =
        closedMarkCostGo B x curr l₁ + closedMarkCostGo B first x l₂
  | curr, [], x, l₂ => by simp [closedMarkCostGo]
  | curr, y :: l₁, x, l₂ => by
    simp only [List.cons_append, closedMarkCostGo,
      closedMarkCostGo_append B first y l₁ x l₂, add_assoc]

private lemma closedMarkCost_split_dup {α : Type*} (B : α → α → WithTop ℤ)
    (p₁ p₂ p₃ : List α) (x : α) :
    closedMarkCost B (p₁ ++ x :: p₂ ++ x :: p₃) =
      closedMarkCost B (x :: p₂) + closedMarkCost B (p₁ ++ x :: p₃) := by
  cases p₁ with
  | nil =>
    change closedMarkCostGo B x x (p₂ ++ x :: p₃) =
      closedMarkCostGo B x x p₂ + closedMarkCostGo B x x p₃
    rw [closedMarkCostGo_append]
  | cons a as =>
    simp only [List.cons_append, closedMarkCost]
    have hrew : as ++ x :: p₂ ++ x :: p₃ = as ++ x :: (p₂ ++ x :: p₃) := by
      simp [List.append_assoc]
    rw [hrew, closedMarkCostGo_append B a a as x (p₂ ++ x :: p₃),
      closedMarkCostGo_append B a x p₂ x p₃,
      closedMarkCostGo_append B a a as x p₃]
    ac_rfl

/-- Nonnegativity of `closedMarkCost B` on all lists reduces to duplicate-free lists. -/
lemma closedMarkCost_nonneg_of_nodup {α : Type*} {B : α → α → WithTop ℤ}
    (hnd : ∀ L : List α, L ≠ [] → L.Nodup → (0 : WithTop ℤ) ≤ closedMarkCost B L) :
    ∀ L : List α, (0 : WithTop ℤ) ≤ closedMarkCost B L := by
  intro L
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | h n ih =>
    by_cases hne : L = []
    · subst hne; simp [closedMarkCost]
    · by_cases hLnd : L.Nodup
      · exact hnd L hne hLnd
      · have hdup : ¬ (L.map id).Nodup := by simpa using hLnd
        obtain ⟨p₁, a, p₂, b, p₃, rfl, hab⟩ := exists_dup_split_list id hdup
        dsimp only [id] at hab; subst hab
        rw [closedMarkCost_split_dup]
        have h1 : (0 : WithTop ℤ) ≤ closedMarkCost B (a :: p₂) :=
          ih (a :: p₂).length (by rw [← hn]; simp; omega) (a :: p₂) rfl
        have h2 : (0 : WithTop ℤ) ≤ closedMarkCost B (p₁ ++ a :: p₃) :=
          ih (p₁ ++ a :: p₃).length (by rw [← hn]; simp) (p₁ ++ a :: p₃) rfl
        calc (0 : WithTop ℤ) = 0 + 0 := (add_zero 0).symm
          _ ≤ closedMarkCost B (a :: p₂) + closedMarkCost B (p₁ ++ a :: p₃) :=
            add_le_add h1 h2

/-- Helper: cyclic rotation of a closed constraint walk starting at any member step. -/
private lemma rotate_closed_constrWalk {I' : Type*} {cSrc cDst : I' → V} {cWt : I' → ℤ}
    {u : V} {w₁ w₂ : List I'} {i : I'}
    (hw : IsConstrWalk cSrc cDst u u (w₁ ++ i :: w₂)) :
    IsConstrWalk cSrc cDst (cSrc i) (cSrc i) (i :: w₂ ++ w₁) ∧
    constrWalkWt cWt (i :: w₂ ++ w₁) = constrWalkWt cWt (w₁ ++ i :: w₂) := by
  obtain ⟨v, hw₁, hw₂⟩ := isConstrWalk_split_append hw
  have hv : v = cSrc i := hw₂.1.symm
  subst hv
  refine ⟨isConstrWalk_append hw₂ hw₁, ?_⟩
  simp only [List.cons_append, constrWalkWt_cons, constrWalkWt_append]
  omega

/-- Helper: compress any constraint walk between marks whose steps are either ordinary signed
steps (`Sum.inl s`) or marked shortcuts (`Sum.inr m`) into a list of marks bounded below by `B`. -/
private lemma compress_constrWalk_to_markList {I_ord I_mark : Type*}
    {cSrcO cDstO : I_ord → V} {cWtO : I_ord → ℤ}
    {S : Finset V} {B : {v : V // v ∈ S} → {v : V // v ∈ S} → WithTop ℤ}
    {mSrc mDst : I_mark → {v : V // v ∈ S}} {mWt : I_mark → ℤ}
    (hord_le : ∀ (x y : {v : V // v ∈ S}) (w : List I_ord),
      IsConstrWalk cSrcO cDstO x.1 y.1 w →
      B x y ≤ (constrWalkWt cWtO w : WithTop ℤ))
    (hmark_le : ∀ m : I_mark, B (mSrc m) (mDst m) ≤ (mWt m : WithTop ℤ)) :
    let cSrc : I_ord ⊕ I_mark → V := Sum.elim cSrcO (fun m => (mSrc m).1)
    let cDst : I_ord ⊕ I_mark → V := Sum.elim cDstO (fun m => (mDst m).1)
    let cWt : I_ord ⊕ I_mark → ℤ := Sum.elim cWtO mWt
    ∀ (first curr : {v : V // v ∈ S}) (w : List (I_ord ⊕ I_mark)),
      IsConstrWalk cSrc cDst curr.1 first.1 w →
      ∃ L : List {v : V // v ∈ S},
        closedMarkCostGo B first curr L ≤ (constrWalkWt cWt w : WithTop ℤ) := by
  intro cSrc cDst cWt first curr w hw
  induction hn : w.length using Nat.strong_induction_on generalizing curr w with
  | h n ih =>
    by_cases hex : ∃ m : I_mark, Sum.inr m ∈ w
    · -- Split at the first `Sum.inr m` in `w`.
      have hfirst : ∀ l : List (I_ord ⊕ I_mark), (∃ m, Sum.inr m ∈ l) →
          ∃ (pref : List I_ord) (m : I_mark) (suff : List (I_ord ⊕ I_mark)),
            l = pref.map Sum.inl ++ Sum.inr m :: suff := by
        intro l
        induction l with
        | nil => rintro ⟨_, h⟩; exact (List.not_mem_nil h).elim
        | cons a as ihl =>
          intro h
          cases a with
          | inr m => exact ⟨[], m, as, rfl⟩
          | inl o =>
            have has : ∃ m, Sum.inr m ∈ as := by
              rcases h with ⟨m, hm⟩
              rcases List.mem_cons.mp hm with h1 | h2
              · cases h1
              · exact ⟨m, h2⟩
            obtain ⟨pref, m, suff, rfl⟩ := ihl has
            exact ⟨o :: pref, m, suff, rfl⟩
      obtain ⟨pref, m, suff, rfl⟩ := hfirst w hex
      obtain ⟨x, hpref_w, hrest_w⟩ := isConstrWalk_split_append hw
      have hxm : x = (mSrc m).1 := hrest_w.1.symm
      have hpref_ord : IsConstrWalk cSrcO cDstO curr.1 (mSrc m).1 pref := by
        subst hxm
        have haux : ∀ (v : V) (l : List I_ord),
            IsConstrWalk cSrc cDst v (mSrc m).1 (l.map Sum.inl) →
            IsConstrWalk cSrcO cDstO v (mSrc m).1 l := by
          intro v l
          induction l generalizing v with
          | nil => intro h; exact h
          | cons o os ihp => intro h; exact ⟨h.1, ihp _ h.2⟩
        exact haux curr.1 pref hpref_w
      have hpref_wt : constrWalkWt cWt (pref.map Sum.inl) = constrWalkWt cWtO pref := by
        simp [constrWalkWt, cWt]
      have hord_bound : B curr (mSrc m) ≤ (constrWalkWt cWtO pref : WithTop ℤ) :=
        hord_le curr (mSrc m) pref hpref_ord
      have hmark_bound : B (mSrc m) (mDst m) ≤ (mWt m : WithTop ℤ) := hmark_le m
      have hlen_lt : suff.length < n := by rw [← hn]; simp; omega
      obtain ⟨L', hL'⟩ := ih suff.length hlen_lt (mDst m) suff hrest_w.2 rfl
      refine ⟨mSrc m :: mDst m :: L', ?_⟩
      simp only [closedMarkCostGo, constrWalkWt_append, constrWalkWt_cons, hpref_wt]
      have hcast : ((constrWalkWt cWtO pref + (cWt (Sum.inr m) + constrWalkWt cWt suff) : ℤ) : WithTop ℤ) =
          (constrWalkWt cWtO pref : WithTop ℤ) +
          ((mWt m : WithTop ℤ) + (constrWalkWt cWt suff : WithTop ℤ)) := by
        simp only [cWt, Sum.elim_inr, WithTop.coe_add]
      rw [hcast]
      exact add_le_add hord_bound (add_le_add hmark_bound hL')
    · -- Pure `Sum.inl` walk from `curr` to `first`.
      push Not at hex
      have hpure : ∀ l : List (I_ord ⊕ I_mark), (∀ m, Sum.inr m ∉ l) →
          ∃ lo : List I_ord, l = lo.map Sum.inl := by
        intro l
        induction l with
        | nil => intro _; exact ⟨[], rfl⟩
        | cons a as ihl =>
          intro h
          cases a with
          | inr m => exact (h m (List.mem_cons_self ..)).elim
          | inl o =>
            obtain ⟨lo, rfl⟩ := ihl fun m hm => h m (List.mem_cons_of_mem _ hm)
            exact ⟨o :: lo, rfl⟩
      obtain ⟨lo, rfl⟩ := hpure w hex
      have hlo_w : IsConstrWalk cSrcO cDstO curr.1 first.1 lo := by
        have haux : ∀ (v : V) (l : List I_ord),
            IsConstrWalk cSrc cDst v first.1 (l.map Sum.inl) →
            IsConstrWalk cSrcO cDstO v first.1 l := by
          intro v l
          induction l generalizing v with
          | nil => intro h; exact h
          | cons o os ihp => intro h; exact ⟨h.1, ihp _ h.2⟩
        exact haux curr.1 lo hw
      have hwt_eq : constrWalkWt cWt (lo.map Sum.inl) = constrWalkWt cWtO lo := by
        simp [constrWalkWt, cWt]
      refine ⟨[], ?_⟩
      simp only [closedMarkCostGo, hwt_eq]
      exact hord_le curr first lo hlo_w

/-- Helper: convert an `IsConstrWalk` on `E × Bool` directly to `IsSignedWalk` with matching `walkA`. -/
private lemma signedWalk_of_constrWalk {src dst : E → V} {c : E → Bool}
    {u v : V} {w : List (E × Bool)}
    (hw : IsConstrWalk (stepSrc src dst) (stepDst src dst) u v w) :
    IsSignedWalk src dst u v w ∧ constrWalkWt (stepA c) w = walkA c w := by
  induction w generalizing u with
  | nil => exact ⟨hw, rfl⟩
  | cons s ws ih =>
    obtain ⟨h1, h2⟩ := ih hw.2
    exact ⟨⟨hw.1, h1⟩, by simp [constrWalkWt_cons, walkA_cons, h2]⟩

/-- Helper: `IsSignedWalk` telescoping of `IsFeasibleHeight` gives `h x - h y ≤ minWalkA c x y`. -/
private lemma height_diff_le_minWalkA {src dst : E → V} {c : E → Bool} {h : V → ℤ}
    (hh : IsFeasibleHeight src dst c h) (x y : V) :
    ((h x - h y : ℤ) : WithTop ℤ) ≤ minWalkA src dst c x y := by
  cases hm : minWalkA src dst c x y with
  | top => exact le_top
  | coe m =>
    obtain ⟨_, w, hw, hwt⟩ := exists_walk_eq_minWalkA hm
    have htele : h x - h y ≤ walkA c w := by
      have hA := (switchBitInt_path_sum hh hw).2
      have hnn := walkA_nonneg (switchBitInt src dst c h) w
      omega
    exact WithTop.coe_le_coe.mpr (by omega)

/-- **Theorem 4 (Integer Height Switching — Exact Criterion):**
On any finite directed multigraph `(V, E, src, dst)` with edge bits `c : E → Bool` and mark set
`S : Finset V`, there exists a feasible integer height `h : V → ℤ` making the short-link digraph
`linkDigraph src dst (switchBitInt src dst c h) S` acyclic if and only if there exists a linear
order `π : {v : V // v ∈ S} ≃ Fin S.card` under which every closed terminal walk has nonnegative
total `markMatrixB` cost. -/
theorem exists_int_switch_acyclic_links_iff [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (c : E → Bool) (S : Finset V) :
    (∃ h : V → ℤ,
      IsFeasibleHeight src dst c h ∧
      ∀ cyc : List {v : V // v ∈ S},
        ¬ IsDirCycle (linkDigraph src dst (switchBitInt src dst c h) S) cyc) ↔
    (∃ π : {v : V // v ∈ S} ≃ Fin S.card,
      ∀ L : List {v : V // v ∈ S}, (0 : WithTop ℤ) ≤ closedMarkCost (markMatrixB src dst c S π) L) := by
  constructor
  · rintro ⟨h, hh, hacyc⟩
    obtain ⟨π, hπ⟩ := exists_topological_order_of_acyclic S.card
      (linkDigraph src dst (switchBitInt src dst c h) S) (Fintype.card_coe S) hacyc
    refine ⟨π, closedMarkCost_nonneg_of_potential (h := fun x : {v : V // v ∈ S} => h x.1) ?_⟩
    intro x y
    unfold markMatrixB
    split_ifs with hlt
    · refine le_min (height_diff_le_minWalkA hh x.1 y.1) ?_
      cases hm : minWalkR src dst c y.1 x.1 with
      | top => exact le_top
      | coe m =>
        obtain ⟨_, w, hw, hwt⟩ := exists_walk_eq_minWalkR hm
        have hne : y.1 ≠ x.1 := fun heq => by
          have : y = x := Subtype.ext heq
          subst this; omega
        have hnotlink : ¬ HasShortLink src dst (switchBitInt src dst c h) y.1 x.1 := by
          intro hl
          have hord := hπ y x hl
          omega
        have hR2 : 2 ≤ walkR (switchBitInt src dst c h) w := by
          by_contra hlt2
          exact hnotlink ⟨hne, w, hw, by omega⟩
        have hshift := (switchBitInt_path_sum hh hw).1
        exact WithTop.coe_le_coe.mpr (by omega)
    · exact height_diff_le_minWalkA hh x.1 y.1
  · rintro ⟨π, hBnn⟩
    let I_mark :=
      {p : {v : V // v ∈ S} × {v : V // v ∈ S} //
        (π p.1).1 < (π p.2).1 ∧ minWalkR src dst c p.2.1 p.1.1 ≠ ⊤}
    let cSrcO : E × Bool → V := stepSrc src dst
    let cDstO : E × Bool → V := stepDst src dst
    let cWtO : E × Bool → ℤ := stepA c
    let mSrc : I_mark → {v : V // v ∈ S} := fun m => m.1.1
    let mDst : I_mark → {v : V // v ∈ S} := fun m => m.1.2
    let mWt : I_mark → ℤ := fun m => (minWalkR src dst c m.1.2.1 m.1.1.1).untop m.2.2 - 2
    let cSrc : (E × Bool) ⊕ I_mark → V := Sum.elim cSrcO (fun m => (mSrc m).1)
    let cDst : (E × Bool) ⊕ I_mark → V := Sum.elim cDstO (fun m => (mDst m).1)
    let cWt : (E × Bool) ⊕ I_mark → ℤ := Sum.elim cWtO mWt
    have hord_le : ∀ (x y : {v : V // v ∈ S}) (w : List (E × Bool)),
        IsConstrWalk cSrcO cDstO x.1 y.1 w →
        markMatrixB src dst c S π x y ≤ (constrWalkWt cWtO w : WithTop ℤ) := by
      intro x y w hw
      obtain ⟨hsw, hwt⟩ := signedWalk_of_constrWalk (c := c) hw
      rw [hwt]
      have hleA := minWalkA_le_walkA (c := c) hsw
      unfold markMatrixB
      split_ifs
      · exact (min_le_left _ _).trans hleA
      · exact hleA
    have hmark_le : ∀ m : I_mark, markMatrixB src dst c S π (mSrc m) (mDst m) ≤ (mWt m : WithTop ℤ) := by
      intro m
      unfold markMatrixB
      simp only [mSrc, mDst, m.2.1, ↓reduceIte]
      have hcoe : ((mWt m : ℤ) : WithTop ℤ) = subTwoWT (minWalkR src dst c m.1.2.1 m.1.1.1) := by
        cases hm : minWalkR src dst c m.1.2.1 m.1.1.1 with
        | top => exact (m.2.2 hm).elim
        | coe a =>
          have hu : (minWalkR src dst c m.1.2.1 m.1.1.1).untop m.2.2 = a := by
            rw [← WithTop.coe_eq_coe, WithTop.coe_untop, hm]
          simp [mWt, hu]
      rw [hcoe]
      exact min_le_right _ _
    have hno_neg : ∀ (u : V) (w : List ((E × Bool) ⊕ I_mark)),
        IsConstrWalk cSrc cDst u u w → 0 ≤ constrWalkWt cWt w := by
      intro u w hw
      by_cases hex : ∃ m : I_mark, Sum.inr m ∈ w
      · obtain ⟨m₀, hm₀⟩ := hex
        obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hm₀
        obtain ⟨hrot_w, hrot_wt⟩ := rotate_closed_constrWalk (cWt := cWt) hw
        obtain ⟨L, hL⟩ := compress_constrWalk_to_markList hord_le hmark_le
          (mSrc m₀) (mSrc m₀) (Sum.inr m₀ :: w₂ ++ w₁) hrot_w
        have h0 : (0 : WithTop ℤ) ≤ closedMarkCost (markMatrixB src dst c S π) (mSrc m₀ :: L) :=
          hBnn (mSrc m₀ :: L)
        have hle : (0 : WithTop ℤ) ≤ (constrWalkWt cWt (Sum.inr m₀ :: w₂ ++ w₁) : WithTop ℤ) :=
          h0.trans hL
        have hnn : (0 : ℤ) ≤ constrWalkWt cWt (Sum.inr m₀ :: w₂ ++ w₁) :=
          WithTop.coe_le_coe.mp hle
        omega
      · push Not at hex
        have hstep_nn : ∀ x ∈ w, 0 ≤ cWt x := fun x hx => by
          cases x with
          | inl s => exact stepA_nonneg c s
          | inr m => exact (hex m hx).elim
        clear hw hex
        induction w with
        | nil => simp
        | cons x xs ih =>
          have h1 := hstep_nn x (List.mem_cons_self ..)
          have h2 := ih fun y hy => hstep_nn y (List.mem_cons_of_mem _ hy)
          simp only [constrWalkWt_cons]; omega
    obtain ⟨h, hh⟩ := (exists_int_potential_iff_no_neg_closed_walk cSrc cDst cWt).mpr hno_neg
    have hfeas : IsFeasibleHeight src dst c h := fun s => hh (Sum.inl s)
    refine ⟨h, hfeas, ?_⟩
    -- Every arc in `linkDigraph` strictly increases `π`, hence no directed cycle exists.
    have hinc : ∀ x y : {v : V // v ∈ S},
        (linkDigraph src dst (switchBitInt src dst c h) S).adj x y → (π x).1 < (π y).1 := by
      intro x y hadj
      rcases hadj with ⟨hne, w, hw, hR1⟩
      by_contra hnotlt
      have hne_π : (π x).1 ≠ (π y).1 := fun heq =>
        hne (congrArg Subtype.val (π.injective (Fin.ext heq)))
      have hlt_yx : (π y).1 < (π x).1 := by omega
      have hne_top : minWalkR src dst c x.1 y.1 ≠ ⊤ := by
        intro htop
        have hle := minWalkR_le_walkR (c := c) hw
        rw [htop] at hle
        exact WithTop.top_ne_coe (le_antisymm hle le_top)
      let m : I_mark := ⟨(y, x), hlt_yx, hne_top⟩
      have hm_ineq := hh (Sum.inr m)
      have hm_le : ((minWalkR src dst c x.1 y.1).untop hne_top : ℤ) ≤ walkR c w := by
        have hle := minWalkR_le_walkR (c := c) hw
        have hcoe : (((minWalkR src dst c x.1 y.1).untop hne_top : ℤ) : WithTop ℤ) =
            minWalkR src dst c x.1 y.1 := WithTop.coe_untop _ _
        rw [← hcoe] at hle
        exact WithTop.coe_le_coe.mp hle
      have hshift := (switchBitInt_path_sum hfeas hw).1
      simp only [cSrc, cDst, cWt, mSrc, mDst, mWt, m, Sum.elim_inr] at hm_ineq
      omega
    intro cyc hcyc
    rcases hcyc with ⟨hne, _, hwalk, hclose⟩
    have hmono : ∀ {l : List {v : V // v ∈ S}} (hl : l ≠ []),
        IsDirWalk (linkDigraph src dst (switchBitInt src dst c h) S) l →
        (π (l.head hl)).1 ≤ (π (l.getLast hl)).1 := by
      intro l
      induction l with
      | nil => intro hl _; exact (hl rfl).elim
      | cons a rest ih =>
        cases rest with
        | nil => intro _ _; exact le_rfl
        | cons b bs =>
          intro _ hw
          have h1 := hinc a b hw.1
          have h2 := ih (List.cons_ne_nil b bs) hw.2
          simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b bs)] at h2 ⊢
          omega
    have h1 := hmono hne hwalk
    have h2 := hinc _ _ hclose
    omega

/-- **Theorem 4 (Single Binary Prefix Switch — Exact Criterion):**
On any finite directed multigraph `(V, E, src, dst)` with edge bits `c : E → Bool` and mark set
`S : Finset V`, there exists a single binary prefix switch `hb : V → Bool` (`IsPrefixH src dst c hb`)
making `linkDigraph src dst (switchBit src dst c hb) S` acyclic if and only if there exists a linear
order `π : {v : V // v ∈ S} ≃ Fin S.card` under which every closed terminal walk has nonnegative
total `markMatrixBBin` cost (`a` truncated to `min(a, 1)`). -/
theorem exists_binary_switch_acyclic_links_iff [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (c : E → Bool) (S : Finset V) :
    (∃ hb : V → Bool,
      IsPrefixH src dst c hb ∧
      ∀ cyc : List {v : V // v ∈ S},
        ¬ IsDirCycle (linkDigraph src dst (switchBit src dst c hb) S) cyc) ↔
    (∃ π : {v : V // v ∈ S} ≃ Fin S.card,
      ∀ L : List {v : V // v ∈ S}, (0 : WithTop ℤ) ≤ closedMarkCost (markMatrixBBin src dst c S π) L) := by
  constructor
  · rintro ⟨hb, hpref, hacyc⟩
    obtain ⟨hfeas, hsw_eq⟩ := isFeasibleHeight_of_isPrefixH hpref
    let h : V → ℤ := fun v => bitInt (hb v)
    rw [← hsw_eq] at hacyc
    obtain ⟨π, hπ⟩ := exists_topological_order_of_acyclic S.card
      (linkDigraph src dst (switchBitInt src dst c h) S) (Fintype.card_coe S) hacyc
    refine ⟨π, closedMarkCost_nonneg_of_potential (h := fun x : {v : V // v ∈ S} => h x.1) ?_⟩
    intro x y
    have hle1 : ((h x.1 - h y.1 : ℤ) : WithTop ℤ) ≤ (1 : WithTop ℤ) := by
      have h0x := bitInt_nonneg (hb x.1); have h1x := bitInt_le_one (hb x.1)
      have h0y := bitInt_nonneg (hb y.1); have h1y := bitInt_le_one (hb y.1)
      exact WithTop.coe_le_coe.mpr (by dsimp only [h]; omega)
    have hleA1 : ((h x.1 - h y.1 : ℤ) : WithTop ℤ) ≤ min (minWalkA src dst c x.1 y.1) (1 : WithTop ℤ) :=
      le_min (height_diff_le_minWalkA hfeas x.1 y.1) hle1
    unfold markMatrixBBin
    split_ifs with hlt
    · refine le_min hleA1 ?_
      cases hm : minWalkR src dst c y.1 x.1 with
      | top => exact le_top
      | coe m =>
        obtain ⟨_, w, hw, hwt⟩ := exists_walk_eq_minWalkR hm
        have hne : y.1 ≠ x.1 := fun heq => by
          have : y = x := Subtype.ext heq
          subst this; omega
        have hnotlink : ¬ HasShortLink src dst (switchBitInt src dst c h) y.1 x.1 := by
          intro hl; have hord := hπ y x hl; omega
        have hR2 : 2 ≤ walkR (switchBitInt src dst c h) w := by
          by_contra hlt2; exact hnotlink ⟨hne, w, hw, by omega⟩
        have hshift := (switchBitInt_path_sum hfeas hw).1
        dsimp only [h] at hR2 ⊢
        exact WithTop.coe_le_coe.mpr (by omega)
    · exact hleA1
  · rintro ⟨π, hBnn⟩
    let I_ord := (E × Bool) ⊕ (V × V)
    let I_mark :=
      {p : {v : V // v ∈ S} × {v : V // v ∈ S} //
        (π p.1).1 < (π p.2).1 ∧ minWalkR src dst c p.2.1 p.1.1 ≠ ⊤}
    let cSrcO : I_ord → V := Sum.elim (stepSrc src dst) Prod.fst
    let cDstO : I_ord → V := Sum.elim (stepDst src dst) Prod.snd
    let cWtO : I_ord → ℤ := Sum.elim (stepA c) (fun _ => 1)
    let mSrc : I_mark → {v : V // v ∈ S} := fun m => m.1.1
    let mDst : I_mark → {v : V // v ∈ S} := fun m => m.1.2
    let mWt : I_mark → ℤ := fun m => (minWalkR src dst c m.1.2.1 m.1.1.1).untop m.2.2 - 2
    let cSrc : I_ord ⊕ I_mark → V := Sum.elim cSrcO (fun m => (mSrc m).1)
    let cDst : I_ord ⊕ I_mark → V := Sum.elim cDstO (fun m => (mDst m).1)
    let cWt : I_ord ⊕ I_mark → ℤ := Sum.elim cWtO mWt
    have hord_le : ∀ (x y : {v : V // v ∈ S}) (w : List I_ord),
        IsConstrWalk cSrcO cDstO x.1 y.1 w →
        markMatrixBBin src dst c S π x y ≤ (constrWalkWt cWtO w : WithTop ℤ) := by
      intro x y w hw
      have hbase : min (minWalkA src dst c x.1 y.1) (1 : WithTop ℤ) ≤ (constrWalkWt cWtO w : WithTop ℤ) := by
        by_cases hunit : ∃ p : V × V, Sum.inr p ∈ w
        · obtain ⟨p, hp⟩ := hunit
          have hge1 : (1 : ℤ) ≤ constrWalkWt cWtO w := by
            have hstep_nn : ∀ z : I_ord, 0 ≤ cWtO z := fun z => by
              cases z with
              | inl s => exact stepA_nonneg c s
              | inr _ => simp [cWtO]
            have hwalk_nn : ∀ l : List I_ord, 0 ≤ constrWalkWt cWtO l := by
              intro l
              induction l with
              | nil => simp
              | cons a as ih =>
                have ha := hstep_nn a
                simp only [constrWalkWt_cons]; omega
            obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hp
            have h1 := hwalk_nn w₁
            have h2 := hwalk_nn w₂
            simp only [constrWalkWt_append, constrWalkWt_cons]
            have hp1 : cWtO (Sum.inr p) = 1 := rfl
            omega
          exact (min_le_right _ _).trans (WithTop.coe_le_coe.mpr hge1)
        · push Not at hunit
          have hpure : ∀ l : List I_ord, (∀ p, Sum.inr p ∉ l) → ∃ ls : List (E × Bool), l = ls.map Sum.inl := by
            intro l
            induction l with
            | nil => intro _; exact ⟨[], rfl⟩
            | cons a as ihl =>
              intro h
              cases a with
              | inr p => exact (h p (List.mem_cons_self ..)).elim
              | inl s =>
                obtain ⟨ls, rfl⟩ := ihl fun p hp => h p (List.mem_cons_of_mem _ hp)
                exact ⟨s :: ls, rfl⟩
          obtain ⟨ls, rfl⟩ := hpure w hunit
          have hls_w : IsConstrWalk (stepSrc src dst) (stepDst src dst) x.1 y.1 ls := by
            have haux : ∀ (v : V) (l : List (E × Bool)),
                IsConstrWalk cSrcO cDstO v y.1 (l.map Sum.inl) →
                IsConstrWalk (stepSrc src dst) (stepDst src dst) v y.1 l := by
              intro v l
              induction l generalizing v with
              | nil => intro h; exact h
              | cons s ss ihs => intro h; exact ⟨h.1, ihs _ h.2⟩
            exact haux x.1 ls hw
          obtain ⟨hsw, hwt⟩ := signedWalk_of_constrWalk (c := c) hls_w
          have hwt_eq : constrWalkWt cWtO (ls.map Sum.inl) = walkA c ls := by
            simp only [constrWalkWt, List.map_map, Function.comp_def, cWtO, Sum.elim_inl]
            exact hwt
          rw [hwt_eq]
          exact (min_le_left _ _).trans (minWalkA_le_walkA (c := c) hsw)
      unfold markMatrixBBin
      split_ifs
      · exact (min_le_left _ _).trans hbase
      · exact hbase
    have hmark_le : ∀ m : I_mark, markMatrixBBin src dst c S π (mSrc m) (mDst m) ≤ (mWt m : WithTop ℤ) := by
      intro m
      unfold markMatrixBBin
      simp only [mSrc, mDst, m.2.1, ↓reduceIte]
      have hcoe : ((mWt m : ℤ) : WithTop ℤ) = subTwoWT (minWalkR src dst c m.1.2.1 m.1.1.1) := by
        cases hm : minWalkR src dst c m.1.2.1 m.1.1.1 with
        | top => exact (m.2.2 hm).elim
        | coe a =>
          have hu : (minWalkR src dst c m.1.2.1 m.1.1.1).untop m.2.2 = a := by
            rw [← WithTop.coe_eq_coe, WithTop.coe_untop, hm]
          simp [mWt, hu]
      rw [hcoe]
      exact min_le_right _ _
    have hno_neg : ∀ (u : V) (w : List (I_ord ⊕ I_mark)),
        IsConstrWalk cSrc cDst u u w → 0 ≤ constrWalkWt cWt w := by
      intro u w hw
      by_cases hex : ∃ m : I_mark, Sum.inr m ∈ w
      · obtain ⟨m₀, hm₀⟩ := hex
        obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hm₀
        obtain ⟨hrot_w, hrot_wt⟩ := rotate_closed_constrWalk (cWt := cWt) hw
        obtain ⟨L, hL⟩ := compress_constrWalk_to_markList hord_le hmark_le
          (mSrc m₀) (mSrc m₀) (Sum.inr m₀ :: w₂ ++ w₁) hrot_w
        have h0 : (0 : WithTop ℤ) ≤ closedMarkCost (markMatrixBBin src dst c S π) (mSrc m₀ :: L) :=
          hBnn (mSrc m₀ :: L)
        have hnn : (0 : ℤ) ≤ constrWalkWt cWt (Sum.inr m₀ :: w₂ ++ w₁) :=
          WithTop.coe_le_coe.mp (h0.trans hL)
        omega
      · push Not at hex
        have hstep_nn : ∀ x ∈ w, 0 ≤ cWt x := fun x hx => by
          cases x with
          | inl o => cases o with | inl s => exact stepA_nonneg c s | inr _ => simp [cWt, cWtO]
          | inr m => exact (hex m hx).elim
        clear hw hex
        induction w with
        | nil => simp
        | cons x xs ih =>
          have h1 := hstep_nn x (List.mem_cons_self ..)
          have h2 := ih fun y hy => hstep_nn y (List.mem_cons_of_mem _ hy)
          simp only [constrWalkWt_cons]; omega
    obtain ⟨h, hh⟩ := (exists_int_potential_iff_no_neg_closed_walk cSrc cDst cWt).mpr hno_neg
    have hfeas : IsFeasibleHeight src dst c h := fun s => hh (Sum.inl (Sum.inl s))
    have hrange : ∀ u v : V, h u - h v ≤ 1 := fun u v => hh (Sum.inl (Sum.inr (u, v)))
    -- Normalize `h` into `{0, 1}` to obtain a single binary prefix `hb`.
    have hbin_ex : ∃ hb : V → Bool,
        IsPrefixH src dst c hb ∧ switchBit src dst c hb = switchBitInt src dst c h := by
      by_cases hemp : IsEmpty V
      · refine ⟨fun v => hemp.elim v, fun e => hemp.elim (src e), ?_⟩
        funext e; exact hemp.elim (src e)
      · have hne : (Finset.univ : Finset V).Nonempty := by
          rw [Finset.univ_nonempty_iff]; exact not_isEmpty_iff.mp hemp
        obtain ⟨vmin, _, hmin⟩ := Finset.exists_min_image Finset.univ h hne
        let h₀ : V → ℤ := fun v => h v - h vmin
        have hh₀ : IsFeasibleHeight src dst c h₀ := isFeasibleHeight_sub_const (h vmin) hfeas
        have hbin : ∀ v : V, h₀ v = 0 ∨ h₀ v = 1 := fun v => by
          have h1 := hmin v (Finset.mem_univ v)
          have h2 := hrange v vmin
          dsimp only [h₀]; omega
        obtain ⟨hpref, hsw, _⟩ := isPrefixH_of_binary_feasible hh₀ hbin
        exact ⟨_, hpref, hsw.trans (switchBitInt_sub_const src dst c h (h vmin))⟩
    obtain ⟨hb, hpref, hsw_eq⟩ := hbin_ex
    refine ⟨hb, hpref, ?_⟩
    rw [hsw_eq]
    have hinc : ∀ x y : {v : V // v ∈ S},
        (linkDigraph src dst (switchBitInt src dst c h) S).adj x y → (π x).1 < (π y).1 := by
      intro x y hadj
      rcases hadj with ⟨hne, w, hw, hR1⟩
      by_contra hnotlt
      have hne_π : (π x).1 ≠ (π y).1 := fun heq =>
        hne (congrArg Subtype.val (π.injective (Fin.ext heq)))
      have hlt_yx : (π y).1 < (π x).1 := by omega
      have hne_top : minWalkR src dst c x.1 y.1 ≠ ⊤ := by
        intro htop
        have hle := minWalkR_le_walkR (c := c) hw
        rw [htop] at hle
        exact WithTop.top_ne_coe (le_antisymm hle le_top)
      let m : I_mark := ⟨(y, x), hlt_yx, hne_top⟩
      have hm_ineq := hh (Sum.inr m)
      have hm_le : ((minWalkR src dst c x.1 y.1).untop hne_top : ℤ) ≤ walkR c w := by
        have hle := minWalkR_le_walkR (c := c) hw
        have hcoe : (((minWalkR src dst c x.1 y.1).untop hne_top : ℤ) : WithTop ℤ) =
            minWalkR src dst c x.1 y.1 := WithTop.coe_untop _ _
        rw [← hcoe] at hle
        exact WithTop.coe_le_coe.mp hle
      have hshift := (switchBitInt_path_sum hfeas hw).1
      simp only [cSrc, cDst, cWt, mSrc, mDst, mWt, m, Sum.elim_inr] at hm_ineq
      omega
    intro cyc hcyc
    rcases hcyc with ⟨hne, _, hwalk, hclose⟩
    have hmono : ∀ {l : List {v : V // v ∈ S}} (hl : l ≠ []),
        IsDirWalk (linkDigraph src dst (switchBitInt src dst c h) S) l →
        (π (l.head hl)).1 ≤ (π (l.getLast hl)).1 := by
      intro l
      induction l with
      | nil => intro hl _; exact (hl rfl).elim
      | cons a rest ih =>
        cases rest with
        | nil => intro _ _; exact le_rfl
        | cons b bs =>
          intro _ hw
          have h1 := hinc a b hw.1
          have h2 := ih (List.cons_ne_nil b bs) hw.2
          simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b bs)] at h2 ⊢
          omega
    have h1 := hmono hne hwalk
    have h2 := hinc _ _ hclose
    omega

/-! ### `Fin 3` / Three-Mark Specialization (4-Inequality Test over the 6 Orders) -/

/-- Unified 3-mark 4-inequality reduction for any nonnegative triangle-inequality distance `a`
and arbitrary `r` on `Fin 3`. -/
private lemma three_mark_closedCost_iff
    (a r : Fin 3 → Fin 3 → WithTop ℤ)
    (ha_nn : ∀ i j, (0 : WithTop ℤ) ≤ a i j)
    (ha_tri : ∀ i j k, a i k ≤ a i j + a j k) :
    let B (i j : Fin 3) : WithTop ℤ :=
      if i.1 < j.1 then min (a i j) (subTwoWT (r j i)) else a i j
    (∀ L : List (Fin 3), (0 : WithTop ℤ) ≤ closedMarkCost B L) ↔
    ((2 : WithTop ℤ) ≤ a 1 0 + r 1 0 ∧
     (2 : WithTop ℤ) ≤ a 2 0 + r 2 0 ∧
     (2 : WithTop ℤ) ≤ a 2 1 + r 2 1 ∧
     (4 : WithTop ℤ) ≤ r 1 0 + r 2 1 + a 2 0) := by
  intro B
  have hsub2_add : ∀ x y : WithTop ℤ, (0 : WithTop ℤ) ≤ x + subTwoWT y ↔ (2 : WithTop ℤ) ≤ x + y := by
    intro x y
    cases x with
    | top => simp
    | coe a' =>
      cases y with
      | top => simp
      | coe b' =>
        simp only [subTwoWT_coe, ← WithTop.coe_add, ← WithTop.coe_zero,
          show (2 : WithTop ℤ) = ((2 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe]
        omega
  have hsub2_tri : ∀ x y z : WithTop ℤ,
      (0 : WithTop ℤ) ≤ subTwoWT x + subTwoWT y + z ↔ (4 : WithTop ℤ) ≤ x + y + z := by
    intro x y z
    cases x with
    | top => simp
    | coe a' =>
      cases y with
      | top => simp
      | coe b' =>
        cases z with
        | top => simp
        | coe c' =>
          simp only [subTwoWT_coe, ← WithTop.coe_add, ← WithTop.coe_zero,
            show (4 : WithTop ℤ) = ((4 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe]
          omega
  constructor
  · intro hall
    have h01 := hall [0, 1]
    have h02 := hall [0, 2]
    have h12 := hall [1, 2]
    have h012 := hall [0, 1, 2]
    simp only [closedMarkCost, closedMarkCostGo, B, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (0 : ℕ) < 1 by decide, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
      show ¬ (1 : ℕ) < 0 by decide, show ¬ (2 : ℕ) < 0 by decide, show ¬ (2 : ℕ) < 1 by decide,
      ↓reduceIte] at h01 h02 h12 h012
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (0 : WithTop ℤ) ≤ a 1 0 + subTwoWT (r 1 0) :=
        h01.trans (by rw [add_comm]; exact add_le_add le_rfl (min_le_right _ _))
      exact (hsub2_add _ _).mp this
    · have : (0 : WithTop ℤ) ≤ a 2 0 + subTwoWT (r 2 0) :=
        h02.trans (by rw [add_comm]; exact add_le_add le_rfl (min_le_right _ _))
      exact (hsub2_add _ _).mp this
    · have : (0 : WithTop ℤ) ≤ a 2 1 + subTwoWT (r 2 1) :=
        h12.trans (by rw [add_comm]; exact add_le_add le_rfl (min_le_right _ _))
      exact (hsub2_add _ _).mp this
    · have h1 : (0 : WithTop ℤ) ≤ subTwoWT (r 1 0) + subTwoWT (r 2 1) + a 2 0 :=
        h012.trans (by
          rw [add_assoc]
          exact add_le_add (min_le_right _ _) (add_le_add (min_le_right _ _) le_rfl))
      exact (hsub2_tri _ _ _).mp h1
  · rintro ⟨h10, h20, h21, h3⟩
    have hadd_nn : ∀ x y : WithTop ℤ, (0 : WithTop ℤ) ≤ x → (0 : WithTop ℤ) ≤ y → (0 : WithTop ℤ) ≤ x + y := by
      intro x y hx hy
      calc (0 : WithTop ℤ) = 0 + 0 := (add_zero 0).symm
        _ ≤ x + y := add_le_add hx hy
    have hpair01 : (0 : WithTop ℤ) ≤ B 0 1 + B 1 0 := by
      simp only [B, Fin.val_zero, Fin.val_one, show (0 : ℕ) < 1 by decide,
        show ¬ (1 : ℕ) < 0 by decide, ↓reduceIte, min_add]
      exact le_min (hadd_nn _ _ (ha_nn 0 1) (ha_nn 1 0))
        (by rw [add_comm]; exact (hsub2_add _ _).mpr h10)
    have hpair02 : (0 : WithTop ℤ) ≤ B 0 2 + B 2 0 := by
      simp only [B, Fin.val_zero, Fin.val_two, show (0 : ℕ) < 2 by decide,
        show ¬ (2 : ℕ) < 0 by decide, ↓reduceIte, min_add]
      exact le_min (hadd_nn _ _ (ha_nn 0 2) (ha_nn 2 0))
        (by rw [add_comm]; exact (hsub2_add _ _).mpr h20)
    have hpair12 : (0 : WithTop ℤ) ≤ B 1 2 + B 2 1 := by
      simp only [B, Fin.val_one, Fin.val_two, show (1 : ℕ) < 2 by decide,
        show ¬ (2 : ℕ) < 1 by decide, ↓reduceIte, min_add]
      exact le_min (hadd_nn _ _ (ha_nn 1 2) (ha_nn 2 1))
        (by rw [add_comm]; exact (hsub2_add _ _).mpr h21)
    have hcyc012 : (0 : WithTop ℤ) ≤ B 0 1 + (B 1 2 + B 2 0) := by
      simp only [B, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (0 : ℕ) < 1 by decide, show (1 : ℕ) < 2 by decide,
        show ¬ (2 : ℕ) < 0 by decide, ↓reduceIte, min_add, add_min]
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
      · exact hadd_nn _ _ (ha_nn 0 1) (hadd_nn _ _ (ha_nn 1 2) (ha_nn 2 0))
      · have htri : a 1 0 ≤ a 1 2 + a 2 0 := ha_tri 1 2 0
        have hstep : (0 : WithTop ℤ) ≤ a 1 0 + subTwoWT (r 1 0) := (hsub2_add _ _).mpr h10
        calc (0 : WithTop ℤ) ≤ a 1 0 + subTwoWT (r 1 0) := hstep
          _ ≤ (a 1 2 + a 2 0) + subTwoWT (r 1 0) := add_le_add htri le_rfl
          _ = subTwoWT (r 1 0) + (a 1 2 + a 2 0) := by ac_rfl
      · have htri : a 2 1 ≤ a 2 0 + a 0 1 := ha_tri 2 0 1
        have hstep : (0 : WithTop ℤ) ≤ a 2 1 + subTwoWT (r 2 1) := (hsub2_add _ _).mpr h21
        calc (0 : WithTop ℤ) ≤ a 2 1 + subTwoWT (r 2 1) := hstep
          _ ≤ (a 2 0 + a 0 1) + subTwoWT (r 2 1) := add_le_add htri le_rfl
          _ = a 0 1 + (subTwoWT (r 2 1) + a 2 0) := by ac_rfl
      · rw [← add_assoc]
        exact (hsub2_tri _ _ _).mpr h3
    have hcyc021 : (0 : WithTop ℤ) ≤ B 0 2 + (B 2 1 + B 1 0) := by
      simp only [B, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (0 : ℕ) < 2 by decide, show ¬ (2 : ℕ) < 1 by decide,
        show ¬ (1 : ℕ) < 0 by decide, ↓reduceIte, min_add]
      refine le_min (hadd_nn _ _ (ha_nn 0 2) (hadd_nn _ _ (ha_nn 2 1) (ha_nn 1 0))) ?_
      have htri : a 2 0 ≤ a 2 1 + a 1 0 := ha_tri 2 1 0
      have hstep : (0 : WithTop ℤ) ≤ a 2 0 + subTwoWT (r 2 0) := (hsub2_add _ _).mpr h20
      calc (0 : WithTop ℤ) ≤ a 2 0 + subTwoWT (r 2 0) := hstep
        _ ≤ (a 2 1 + a 1 0) + subTwoWT (r 2 0) := add_le_add htri le_rfl
        _ = subTwoWT (r 2 0) + (a 2 1 + a 1 0) := by ac_rfl
    refine closedMarkCost_nonneg_of_nodup fun L hne hnd => ?_
    have hlen : L.length ≤ 3 := by simpa using hnd.length_le_card
    cases L with
    | nil => exact (hne rfl).elim
    | cons x rest =>
      cases rest with
      | nil =>
        simp only [closedMarkCost, closedMarkCostGo, B, lt_irrefl, ↓reduceIte]
        exact ha_nn x x
      | cons y rest' =>
        cases rest' with
        | nil =>
          simp only [closedMarkCost, closedMarkCostGo]
          have hxy : x ≠ y := by simp at hnd; exact hnd
          fin_cases x <;> fin_cases y
          · exact (hxy rfl).elim
          · exact hpair01
          · exact hpair02
          · rw [add_comm]; exact hpair01
          · exact (hxy rfl).elim
          · exact hpair12
          · rw [add_comm]; exact hpair02
          · rw [add_comm]; exact hpair12
          · exact (hxy rfl).elim
        | cons z rest'' =>
          cases rest'' with
          | cons _ _ => simp at hlen; omega
          | nil =>
            simp only [closedMarkCost, closedMarkCostGo]
            have hne3 : x ≠ y ∧ x ≠ z ∧ y ≠ z := by simp at hnd; tauto
            fin_cases x <;> fin_cases y <;> fin_cases z <;> try (exfalso; omega)
            · exact hcyc012
            · exact hcyc021
            · calc (0 : WithTop ℤ) ≤ B 0 2 + (B 2 1 + B 1 0) := hcyc021
                _ = B 1 0 + (B 0 2 + B 2 1) := by ac_rfl
            · calc (0 : WithTop ℤ) ≤ B 0 1 + (B 1 2 + B 2 0) := hcyc012
                _ = B 1 2 + (B 2 0 + B 0 1) := by ac_rfl
            · calc (0 : WithTop ℤ) ≤ B 0 1 + (B 1 2 + B 2 0) := hcyc012
                _ = B 2 0 + (B 0 1 + B 1 2) := by ac_rfl
            · calc (0 : WithTop ℤ) ≤ B 0 2 + (B 2 1 + B 1 0) := hcyc021
                _ = B 2 1 + (B 1 0 + B 0 2) := by ac_rfl

/-- **Three-Mark Exact 4-Inequality Criterion (Integer Height Switching):**
For three distinct marks `m : Fin 3 → V` (`S = {m 0, m 1, m 2}`), a feasible integer height switch
makes the short-link digraph on `S` acyclic if and only if one of the 6 linear orderings
`σ : Equiv.Perm (Fin 3)` (putting `x = m (σ 0) ≺ y = m (σ 1) ≺ z = m (σ 2)`) satisfies the
four inequalities:
`a(y, x) + r(y, x) ≥ 2`, `a(z, x) + r(z, x) ≥ 2`, `a(z, y) + r(z, y) ≥ 2`, and
`r(y, x) + r(z, y) + a(z, x) ≥ 4`. -/
theorem exists_int_switch_three_marks_iff [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (c : E → Bool) (m : Fin 3 → V) (hm : Function.Injective m) :
    let S : Finset V := Finset.univ.image m
    (∃ h : V → ℤ,
      IsFeasibleHeight src dst c h ∧
      ∀ cyc : List {v : V // v ∈ S},
        ¬ IsDirCycle (linkDigraph src dst (switchBitInt src dst c h) S) cyc) ↔
    (∃ σ : Equiv.Perm (Fin 3),
      let x := m (σ 0); let y := m (σ 1); let z := m (σ 2)
      (2 : WithTop ℤ) ≤ minWalkA src dst c y x + minWalkR src dst c y x ∧
      (2 : WithTop ℤ) ≤ minWalkA src dst c z x + minWalkR src dst c z x ∧
      (2 : WithTop ℤ) ≤ minWalkA src dst c z y + minWalkR src dst c z y ∧
      (4 : WithTop ℤ) ≤ minWalkR src dst c y x + minWalkR src dst c z y + minWalkA src dst c z x) := by
  intro S
  have hcard : S.card = 3 := by
    rw [Finset.card_image_of_injective _ hm, Finset.card_univ, Fintype.card_fin]
  let eFin : Fin 3 ≃ {v : V // v ∈ S} :=
    { toFun := fun i => ⟨m i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      invFun := fun v => (Finset.mem_image.mp v.2).choose
      left_inv := fun i => hm (Finset.mem_image.mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)).choose_spec.2
      right_inv := fun v => Subtype.ext (Finset.mem_image.mp v.2).choose_spec.2 }
  rw [exists_int_switch_acyclic_links_iff]
  constructor
  · rintro ⟨π, hπ⟩
    let σ : Equiv.Perm (Fin 3) := (eFin.trans (π.trans (finCongr hcard))).symm
    refine ⟨σ, ?_⟩
    have hσ_pos : ∀ i : Fin 3, (π (eFin (σ i))).1 = i.1 := fun i => by
      have h1 : (eFin.trans (π.trans (finCongr hcard))) (σ i) = i := Equiv.apply_symm_apply _ i
      simpa [Equiv.trans_apply, finCongr] using congrArg Fin.val h1
    let a : Fin 3 → Fin 3 → WithTop ℤ := fun i j => minWalkA src dst c (m (σ i)) (m (σ j))
    let r : Fin 3 → Fin 3 → WithTop ℤ := fun i j => minWalkR src dst c (m (σ i)) (m (σ j))
    have hB_eq : ∀ i j : Fin 3,
        markMatrixB src dst c S π (eFin (σ i)) (eFin (σ j)) =
          if i.1 < j.1 then min (a i j) (subTwoWT (r j i)) else a i j := fun i j => by
      unfold markMatrixB
      rw [hσ_pos i, hσ_pos j]
      rfl
    have hcost_map : ∀ L : List (Fin 3),
        closedMarkCost (fun i j => if i.1 < j.1 then min (a i j) (subTwoWT (r j i)) else a i j) L =
        closedMarkCost (markMatrixB src dst c S π) (L.map fun i => eFin (σ i)) := by
      intro L
      cases L with
      | nil => rfl
      | cons i0 rest =>
        simp only [closedMarkCost, List.map_cons]
        suffices ∀ (curr : Fin 3) (l : List (Fin 3)),
            closedMarkCostGo (fun i j => if i.1 < j.1 then min (a i j) (subTwoWT (r j i)) else a i j) i0 curr l =
            closedMarkCostGo (markMatrixB src dst c S π) (eFin (σ i0)) (eFin (σ curr))
              (l.map fun i => eFin (σ i)) from this i0 rest
        intro curr l
        induction l generalizing curr with
        | nil => simp only [closedMarkCostGo, List.map_nil, hB_eq]
        | cons nxt rs ih => simp only [closedMarkCostGo, List.map_cons, hB_eq, ih nxt]
    exact (three_mark_closedCost_iff a r (fun i j => minWalkA_nonneg _ _ _ _ _)
      (fun i j k => minWalkA_triangle _ _ _ _ _ _)).mp
      (fun L => by rw [hcost_map L]; exact hπ _)
  · rintro ⟨σ, h4⟩
    let π : {v : V // v ∈ S} ≃ Fin S.card :=
      (eFin.symm.trans σ.symm).trans (finCongr hcard.symm)
    refine ⟨π, ?_⟩
    have hπ_val : ∀ v : {v : V // v ∈ S}, (π v).1 = (σ.symm (eFin.symm v)).1 := fun v => rfl
    have heFin_val : ∀ v : {v : V // v ∈ S}, v.1 = m (σ (σ.symm (eFin.symm v))) := fun v => by
      simp only [Equiv.apply_symm_apply]
      exact (congrArg Subtype.val (eFin.apply_symm_apply v)).symm
    let a : Fin 3 → Fin 3 → WithTop ℤ := fun i j => minWalkA src dst c (m (σ i)) (m (σ j))
    let r : Fin 3 → Fin 3 → WithTop ℤ := fun i j => minWalkR src dst c (m (σ i)) (m (σ j))
    have hall := (three_mark_closedCost_iff a r (fun i j => minWalkA_nonneg _ _ _ _ _)
      (fun i j k => minWalkA_triangle _ _ _ _ _ _)).mpr h4
    have hB_eq : ∀ u v : {v : V // v ∈ S},
        markMatrixB src dst c S π u v =
          (fun i j : Fin 3 => if i.1 < j.1 then min (a i j) (subTwoWT (r j i)) else a i j)
            (σ.symm (eFin.symm u)) (σ.symm (eFin.symm v)) := fun u v => by
      simp only [markMatrixB, hπ_val, a, r]
      rw [← heFin_val u, ← heFin_val v]
    intro L
    have hcost_eq : closedMarkCost (markMatrixB src dst c S π) L =
        closedMarkCost (fun i j : Fin 3 => if i.1 < j.1 then min (a i j) (subTwoWT (r j i)) else a i j)
          (L.map fun v => σ.symm (eFin.symm v)) := by
      cases L with
      | nil => rfl
      | cons v0 rest =>
        simp only [closedMarkCost, List.map_cons]
        suffices ∀ (curr : {v : V // v ∈ S}) (l : List {v : V // v ∈ S}),
            closedMarkCostGo (markMatrixB src dst c S π) v0 curr l =
            closedMarkCostGo (fun i j : Fin 3 => if i.1 < j.1 then min (a i j) (subTwoWT (r j i)) else a i j)
              (σ.symm (eFin.symm v0)) (σ.symm (eFin.symm curr)) (l.map fun v => σ.symm (eFin.symm v))
          from this v0 rest
        intro curr l
        induction l generalizing curr with
        | nil => simp [closedMarkCostGo, hB_eq]
        | cons nxt rs ih => simp [closedMarkCostGo, hB_eq, ih nxt]
    rw [hcost_eq]
    exact hall _

/-- **Three-Mark Exact 4-Inequality Criterion (Single Binary Prefix Switch):**
Identical 4-inequality characterization with `minWalkA` truncated to `min(minWalkA, 1)`. -/
theorem exists_binary_switch_three_marks_iff [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (c : E → Bool) (m : Fin 3 → V) (hm : Function.Injective m) :
    let S : Finset V := Finset.univ.image m
    (∃ hb : V → Bool,
      IsPrefixH src dst c hb ∧
      ∀ cyc : List {v : V // v ∈ S},
        ¬ IsDirCycle (linkDigraph src dst (switchBit src dst c hb) S) cyc) ↔
    (∃ σ : Equiv.Perm (Fin 3),
      let x := m (σ 0); let y := m (σ 1); let z := m (σ 2)
      let a1 (u v : V) : WithTop ℤ := min (minWalkA src dst c u v) (1 : WithTop ℤ)
      (2 : WithTop ℤ) ≤ a1 y x + minWalkR src dst c y x ∧
      (2 : WithTop ℤ) ≤ a1 z x + minWalkR src dst c z x ∧
      (2 : WithTop ℤ) ≤ a1 z y + minWalkR src dst c z y ∧
      (4 : WithTop ℤ) ≤ minWalkR src dst c y x + minWalkR src dst c z y + a1 z x) := by
  intro S
  have hcard : S.card = 3 := by
    rw [Finset.card_image_of_injective _ hm, Finset.card_univ, Fintype.card_fin]
  let eFin : Fin 3 ≃ {v : V // v ∈ S} :=
    { toFun := fun i => ⟨m i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      invFun := fun v => (Finset.mem_image.mp v.2).choose
      left_inv := fun i => hm (Finset.mem_image.mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)).choose_spec.2
      right_inv := fun v => Subtype.ext (Finset.mem_image.mp v.2).choose_spec.2 }
  rw [exists_binary_switch_acyclic_links_iff]
  constructor
  · rintro ⟨π, hπ⟩
    let σ : Equiv.Perm (Fin 3) := (eFin.trans (π.trans (finCongr hcard))).symm
    refine ⟨σ, ?_⟩
    have hσ_pos : ∀ i : Fin 3, (π (eFin (σ i))).1 = i.1 := fun i => by
      have h1 : (eFin.trans (π.trans (finCongr hcard))) (σ i) = i := Equiv.apply_symm_apply _ i
      simpa [Equiv.trans_apply, finCongr] using congrArg Fin.val h1
    let a : Fin 3 → Fin 3 → WithTop ℤ := fun i j => min (minWalkA src dst c (m (σ i)) (m (σ j))) (1 : WithTop ℤ)
    let r : Fin 3 → Fin 3 → WithTop ℤ := fun i j => minWalkR src dst c (m (σ i)) (m (σ j))
    have hB_eq : ∀ i j : Fin 3,
        markMatrixBBin src dst c S π (eFin (σ i)) (eFin (σ j)) =
          if i.1 < j.1 then min (a i j) (subTwoWT (r j i)) else a i j := fun i j => by
      unfold markMatrixBBin
      rw [hσ_pos i, hσ_pos j]
      rfl
    have hcost_map : ∀ L : List (Fin 3),
        closedMarkCost (fun i j => if i.1 < j.1 then min (a i j) (subTwoWT (r j i)) else a i j) L =
        closedMarkCost (markMatrixBBin src dst c S π) (L.map fun i => eFin (σ i)) := by
      intro L
      cases L with
      | nil => rfl
      | cons i0 rest =>
        simp only [closedMarkCost, List.map_cons]
        suffices ∀ (curr : Fin 3) (l : List (Fin 3)),
            closedMarkCostGo (fun i j => if i.1 < j.1 then min (a i j) (subTwoWT (r j i)) else a i j) i0 curr l =
            closedMarkCostGo (markMatrixBBin src dst c S π) (eFin (σ i0)) (eFin (σ curr))
              (l.map fun i => eFin (σ i)) from this i0 rest
        intro curr l
        induction l generalizing curr with
        | nil => simp only [closedMarkCostGo, List.map_nil, hB_eq]
        | cons nxt rs ih => simp only [closedMarkCostGo, List.map_cons, hB_eq, ih nxt]
    exact (three_mark_closedCost_iff a r
      (fun i j => le_min (minWalkA_nonneg _ _ _ _ _) (WithTop.coe_le_coe.mpr (by decide)))
      (fun i j k => minWalkA_bin_triangle _ _ _ _ _ _)).mp
      (fun L => by rw [hcost_map L]; exact hπ _)
  · rintro ⟨σ, h4⟩
    let π : {v : V // v ∈ S} ≃ Fin S.card :=
      (eFin.symm.trans σ.symm).trans (finCongr hcard.symm)
    refine ⟨π, ?_⟩
    have hπ_val : ∀ v : {v : V // v ∈ S}, (π v).1 = (σ.symm (eFin.symm v)).1 := fun v => rfl
    have heFin_val : ∀ v : {v : V // v ∈ S}, v.1 = m (σ (σ.symm (eFin.symm v))) := fun v => by
      simp only [Equiv.apply_symm_apply]
      exact (congrArg Subtype.val (eFin.apply_symm_apply v)).symm
    let a : Fin 3 → Fin 3 → WithTop ℤ := fun i j => min (minWalkA src dst c (m (σ i)) (m (σ j))) (1 : WithTop ℤ)
    let r : Fin 3 → Fin 3 → WithTop ℤ := fun i j => minWalkR src dst c (m (σ i)) (m (σ j))
    have hall := (three_mark_closedCost_iff a r
      (fun i j => le_min (minWalkA_nonneg _ _ _ _ _) (WithTop.coe_le_coe.mpr (by decide)))
      (fun i j k => minWalkA_bin_triangle _ _ _ _ _ _)).mpr h4
    have hB_eq : ∀ u v : {v : V // v ∈ S},
        markMatrixBBin src dst c S π u v =
          (fun i j : Fin 3 => if i.1 < j.1 then min (a i j) (subTwoWT (r j i)) else a i j)
            (σ.symm (eFin.symm u)) (σ.symm (eFin.symm v)) := fun u v => by
      simp only [markMatrixBBin, hπ_val, a, r]
      rw [← heFin_val u, ← heFin_val v]
    intro L
    have hcost_eq : closedMarkCost (markMatrixBBin src dst c S π) L =
        closedMarkCost (fun i j : Fin 3 => if i.1 < j.1 then min (a i j) (subTwoWT (r j i)) else a i j)
          (L.map fun v => σ.symm (eFin.symm v)) := by
      cases L with
      | nil => rfl
      | cons v0 rest =>
        simp only [closedMarkCost, List.map_cons]
        suffices ∀ (curr : {v : V // v ∈ S}) (l : List {v : V // v ∈ S}),
            closedMarkCostGo (markMatrixBBin src dst c S π) v0 curr l =
            closedMarkCostGo (fun i j : Fin 3 => if i.1 < j.1 then min (a i j) (subTwoWT (r j i)) else a i j)
              (σ.symm (eFin.symm v0)) (σ.symm (eFin.symm curr)) (l.map fun v => σ.symm (eFin.symm v))
          from this v0 rest
        intro curr l
        induction l generalizing curr with
        | nil => simp [closedMarkCostGo, hB_eq]
        | cons nxt rs ih => simp [closedMarkCostGo, hB_eq, ih nxt]
    rw [hcost_eq]
    exact hall _

end AcyclicLinksCriterion

/-! ## Section 4: Periodic Transition Toll Lemma -/

section PeriodicTransitionTolls

variable {V E : Type*}

private lemma isConstrWalk_reverse_iff {src dst : E → V} {u v : V} {w : List E} :
    IsConstrWalk dst src v u w.reverse ↔ IsConstrWalk src dst u v w := by
  induction w generalizing u with
  | nil => simp [IsConstrWalk, eq_comm]
  | cons e ws ih =>
    simp only [List.reverse_cons]
    constructor
    · intro h
      obtain ⟨x, hrev, hlast⟩ := isConstrWalk_split_append h
      have hsrc : src e = u := hlast.2
      have hdst : dst e = x := hlast.1
      exact ⟨hsrc, (ih (u := dst e)).mp (hdst ▸ hrev)⟩
    · rintro ⟨hsrc, hrest⟩
      exact isConstrWalk_append ((ih (u := dst e)).mpr hrest) ⟨rfl, hsrc⟩

/-- **Periodic Transition Toll Lemma:**
On any finite state graph `(V, E, src, dst)` with transition lengths `ℓ : E → ℤ` and tolls
`b : E → ℤ`, an integral potential `h : V → ℤ` shifting every transition length to
`ℓ(e) + h(src e) - h(dst e) ≥ b(e)` exists if and only if every closed transition walk has total
length at least its total toll. -/
theorem exists_toll_potential_of_closed_word_bound [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (ℓ b : E → ℤ) :
    (∃ h : V → ℤ, ∀ e : E, b e ≤ ℓ e + h (src e) - h (dst e)) ↔
    (∀ (u : V) (w : List E), IsConstrWalk src dst u u w → (w.map b).sum ≤ (w.map ℓ).sum) := by
  have hiff := exists_int_potential_iff_no_neg_closed_walk (V := V) (I := E) dst src (fun e => ℓ e - b e)
  have hpot : (∃ h : V → ℤ, ∀ e : E, b e ≤ ℓ e + h (src e) - h (dst e)) ↔
      (∃ h : V → ℤ, ∀ e : E, h (dst e) - h (src e) ≤ ℓ e - b e) := by
    constructor <;> rintro ⟨h, hh⟩ <;> exact ⟨h, fun e => by have := hh e; omega⟩
  rw [hpot, hiff]
  have hsum_sub : ∀ l : List E, constrWalkWt (fun e => ℓ e - b e) l = (l.map ℓ).sum - (l.map b).sum := by
    intro l
    induction l with
    | nil => simp
    | cons e ws ih =>
      simp only [constrWalkWt_cons, List.map_cons, List.sum_cons, ih]
      omega
  have hsum_rev : ∀ (f : E → ℤ) (l : List E), (l.reverse.map f).sum = (l.map f).sum := by
    intro f l; rw [List.map_reverse, List.sum_reverse]
  constructor
  · intro hclosed u w hw
    have hr := hclosed u w.reverse (isConstrWalk_reverse_iff.mpr hw)
    rw [hsum_sub, hsum_rev ℓ, hsum_rev b] at hr
    omega
  · intro hclosed u w hw
    have hw' : IsConstrWalk src dst u u w.reverse :=
      (isConstrWalk_reverse_iff (src := src) (dst := dst) (u := u) (v := u) (w := w.reverse)).mp
        (by simpa using hw)
    have hle := hclosed u w.reverse hw'
    rw [hsum_rev ℓ, hsum_rev b] at hle
    rw [hsum_sub]
    omega

/-- **Uniform-Toll Short-Return Exclusion Corollary:**
For positive integers `q, s ≥ 1`, if every closed transition word on a finite state graph passes
the uniform toll `t = q / s + 1` (equivalently, possesses a shifting potential making every
transition length at least `q / s + 1`), then:
1. such a shifting potential `h : V → ℤ` exists, and
2. NO closed transition walk using at least `s` transitions has total length `≤ q`. -/
theorem no_short_return_of_uniform_toll [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (ℓ : E → ℤ) {q s : ℕ} (hs : 1 ≤ s)
    (htoll : ∀ (u : V) (w : List E), IsConstrWalk src dst u u w →
      (w.length : ℤ) * ((q / s + 1 : ℕ) : ℤ) ≤ (w.map ℓ).sum) :
    (∃ h : V → ℤ, ∀ e : E, ((q / s + 1 : ℕ) : ℤ) ≤ ℓ e + h (src e) - h (dst e)) ∧
    (∀ (u : V) (w : List E), IsConstrWalk src dst u u w → s ≤ w.length →
      (q : ℤ) < (w.map ℓ).sum) := by
  let t : ℤ := ((q / s + 1 : ℕ) : ℤ)
  have hconst : ∀ w : List E, (w.map fun _ : E => t).sum = (w.length : ℤ) * t := by
    intro w
    induction w with
    | nil => simp
    | cons _ ws ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring
  have hpot : ∃ h : V → ℤ, ∀ e : E, t ≤ ℓ e + h (src e) - h (dst e) := by
    rw [exists_toll_potential_of_closed_word_bound]
    intro u w hw
    rw [hconst w]
    exact htoll u w hw
  refine ⟨hpot, fun u w hw hslen => ?_⟩
  have h1 := htoll u w hw
  have hdiv : q < s * (q / s + 1) := by
    have hdm := Nat.div_add_mod q s
    have hmod : q % s < s := Nat.mod_lt q (by omega)
    nlinarith
  have hmul : s * (q / s + 1) ≤ w.length * (q / s + 1) := Nat.mul_le_mul_right _ hslen
  have hltZ : (q : ℤ) < (w.length : ℤ) * ((q / s + 1 : ℕ) : ℤ) := by
    exact_mod_cast (lt_of_lt_of_le hdiv hmul)
  omega

/-- Direct changed-return form: if a closed return decomposes into `k ≥ s` transition steps
whose individual transition lengths sum to at most the total return length `L`, and the uniform
toll `q / s + 1` passes on all closed transition words, then `q < L`. -/
theorem no_short_changed_return_of_uniform_toll [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (ℓ : E → ℤ) {q s : ℕ} (hs : 1 ≤ s)
    (htoll : ∀ (u : V) (w : List E), IsConstrWalk src dst u u w →
      (w.length : ℤ) * ((q / s + 1 : ℕ) : ℤ) ≤ (w.map ℓ).sum)
    {u : V} {w : List E} {L : ℤ}
    (hw : IsConstrWalk src dst u u w) (hslen : s ≤ w.length) (hL : (w.map ℓ).sum ≤ L) :
    (q : ℤ) < L := by
  have hlt := (no_short_return_of_uniform_toll src dst ℓ hs htoll).2 u w hw hslen
  omega

end PeriodicTransitionTolls

end DATG.Core.HeightSwitching
