/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.MapSectors
import Mathlib.Tactic

/-!
# DATG.Core.RootedSectors — Connected-Mark Label Spaces, Rooted Marked Triangles & Three-Mark Paths

Pure, maximum-generality combinatorial-map and directed-graph engine for connected-mark `ZMod 3`
cyclic label spaces, block-rank exact 3-order constructions, universal order and boundary-DAG
gluing, rooted marked triangle extensions, three-mark connected paths, and connected-skeleton
sector tests (zero topology axioms, purely algebraic over `CombMap` / `OrientedCombMap` and
`HoleRotation.Digraph`):

1. **Section 1 — Connected-Mark `ZMod 3` Cyclic Labeling Lemma:**
   - `IsCyclicLabeling`, `IsCyclicLabelingDigraph`, `MarkAdj`.
   - `exists_cyclicLabeling_of_connected_marks`: in any connected planar oriented combinatorial map,
     if all defective faces (`¬ (3 ∣ faceLoad M f)`) meet a connected subgraph on `S`, then
     `O = V \ S` has a `ZMod 3` cyclic labeling.
2. **Section 2 — Block-Rank Exact-Triple Engine & Two-Triangle Label-Space Theorem:**
   - `exact_three_orders_of_block_ranks`: converts any 3-voter block rank `rank : Fin 3 → V → Fin 3`
     with 2 non-reversing voters per arc and acyclic rank blocks into exact 3-way DAG flips and
     exact 2-of-3 linear orders.
   - `exact_three_orders_of_two_cyclic_labelings`: two cyclically `ZMod 3`-labeled parts with
     acyclic cross-fiber bipartite subdigraphs yield exact 3-way DAG flips and exact 2-of-3 linear
     orders (`E_j(i) = j - i`), with immediate corollary `exact_three_orders_of_injective_mark_labeling`.
3. **Section 3 — Universal Order Gluing, Multi-Piece Boundary-DAG Gluing & Rooted Triangle Profiles:**
   - `glue_orders_of_agreeing_overlap`: gap-concatenation gluing of compatible linear orders across
     any shared subset `V₁ ∩ V₂`.
   - `isAcyclic_of_piece_boundary_dag`, `isAcyclic_union_of_two_cut_no_back`, and
     `transGen_union_of_edge_cut`: universal edge-partitioned boundary-DAG acyclicity gluing and
     reachability preservation across edge-cut attachments.
   - `rankFin3`, `IsExactTripleOn`: complete classification of exact labeled 3-order triples on any
     3-vertex tournament into the unique cyclic profile and the three transitive profiles.
4. **Section 4 — Planar Triangular-Shore Algebra & Rooted Marked Triangle Extension Theorems:**
   - `TriShore`, `shore_subset_of_outer_simple_circuit`, `triShore_subset_of_mem_int`,
     `triShore_same_side_trichotomy`, `triShore_opposite_side_disjoint`,
     `triShore_adjacent_edges_disjoint`.
   - `planar_rooted_triangle_exact_three_orders_extension`: EVERY exact labeled 3-order triple on a
     marked triangle covering all defective faces extends to the whole map (unbounded defects).
   - `planar_rooted_triangle_nonconstant_two_dicoloring_extension`: EVERY nonconstant 2-coloring on
     a marked triangle covering all defective faces extends to an `IsAcyclicColoring _ 2` in which
     all ordinary common neighbors of the equal-colored pair receive the opposite color.
5. **Section 5 — Three-Mark Connected Paths & Unified Connected 3-Mark Theorem:**
   - `planar_directed_three_path_exact_three_orders`,
     `planar_fork_no_opposite_two_step_exact_three_orders`,
     `planar_fork_le_one_common_exact_three_orders`, and
     `planar_fork_pruned_T_exact_three_orders`.
   - `planar_three_path_two_dicoloring`: integral acyclic 2-coloring for ALL orientations of a
     3-mark path (ends blue, center red), handling zero common neighbors, cyclic strip separation,
     end disks with/without diagonals, and single-connector blue-switch repair.
   - `planar_connected_three_marks_two_dicoloring`: unified connected 3-mark acyclic 2-coloring.
6. **Section 6 — Larger Connected-Skeleton Sector Test:**
   - `sector_skeleton_palette_two_dicoloring`: exact iff criterion via Red boundary DAG and Blue
     transition DAG (supporting repeated boundary occurrences).
   - `sector_skeleton_avoiding_two_dicoloring`,
     `planar_dag_tree_marks_no_common_two_dicoloring`, and
     `two_dicoloring_of_cyclic_labeling_disjoint_mark_nbrs`.
-/

namespace DATG.Core.RootedSectors

/-! ### Pure `ZMod 3` / `Fin 3` Decidable Combinatorics (Before `open scoped Classical`) -/

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Helper: `x ≠ x + 1` in `ZMod 3`. -/
lemma zmod3_ne_add_one (x : ZMod 3) : x ≠ x + 1 := by
  rcases zmod3_cases x with rfl | rfl | rfl <;> decide

/-- Helper: `x + 1 + 1 ≠ x` in `ZMod 3`. -/
lemma zmod3_ne_add_two (x : ZMod 3) : x + 1 + 1 ≠ x := by
  rcases zmod3_cases x with rfl | rfl | rfl <;> decide

/-- Helper: `a = b + 1` and `b = a + 1` is impossible in `ZMod 3`. -/
lemma zmod3_no_two_cycle {a b : ZMod 3} (h1 : b = a + 1) (h2 : a = b + 1) : False := by
  rw [h1] at h2
  exact zmod3_ne_add_two a h2.symm

/-- Ordinary label `a ∈ ZMod 3` block position `(a - i).val : Fin 3` in voter `i : Fin 3`. -/
def ordBlockRank (i : Fin 3) (a : ZMod 3) : Fin 3 :=
  ⟨(a - (i.1 : ZMod 3)).val, ZMod.val_lt _⟩

/-- Mark-word `E_j` block position `(j + i).val : Fin 3` in voter `i : Fin 3`
(corresponding to ordinary label `E_j(i) = j - i` at position `(j - 2i) = j + i` in `ZMod 3`). -/
def markWordERank (i : Fin 3) (j : ZMod 3) : Fin 3 :=
  ⟨(j + (i.1 : ZMod 3)).val, ZMod.val_lt _⟩

/-- Fourth word `T = (1, 2, 0)` always sits in the middle block `1 : Fin 3`. -/
def markWordTRank (_i : Fin 3) : Fin 3 := ⟨1, by decide⟩

lemma ordBlockRank_votes (a : ZMod 3) :
    (Finset.univ.filter fun i : Fin 3 =>
      (ordBlockRank i a).1 ≤ (ordBlockRank i (a + 1)).1).card = 2 := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> decide

lemma markWordERank_votes (j : ZMod 3) :
    (Finset.univ.filter fun i : Fin 3 =>
      (markWordERank i j).1 ≤ (markWordERank i (j + 1)).1).card = 2 := by
  rcases zmod3_cases j with rfl | rfl | rfl <;> decide

lemma cross_ord_to_E_votes (a j : ZMod 3) :
    (Finset.univ.filter fun i : Fin 3 =>
      (ordBlockRank i a).1 ≤ (markWordERank i j).1).card = 2 := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases j with rfl | rfl | rfl <;> decide

lemma cross_E_to_ord_votes (a j : ZMod 3) :
    (Finset.univ.filter fun i : Fin 3 =>
      (markWordERank i j).1 ≤ (ordBlockRank i a).1).card = 2 := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases j with rfl | rfl | rfl <;> decide

lemma cross_ord_to_T_votes (a : ZMod 3) :
    (Finset.univ.filter fun i : Fin 3 =>
      (ordBlockRank i a).1 ≤ (markWordTRank i).1).card = 2 := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> decide

lemma cross_T_to_ord_votes (a : ZMod 3) :
    (Finset.univ.filter fun i : Fin 3 =>
      (markWordTRank i).1 ≤ (ordBlockRank i a).1).card = 2 := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> decide

lemma cross_E_to_T_votes (j : ZMod 3) :
    (Finset.univ.filter fun i : Fin 3 =>
      (markWordERank i j).1 ≤ (markWordTRank i).1).card = 2 := by
  rcases zmod3_cases j with rfl | rfl | rfl <;> decide

lemma cross_T_to_E_votes (j : ZMod 3) :
    (Finset.univ.filter fun i : Fin 3 =>
      (markWordTRank i).1 ≤ (markWordERank i j).1).card = 2 := by
  rcases zmod3_cases j with rfl | rfl | rfl <;> decide

lemma ordBlockRank_eq_iff (i : Fin 3) (a : ZMod 3) (r : Fin 3) :
    ordBlockRank i a = r ↔ a = (i.1 : ZMod 3) + (r.1 : ZMod 3) := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases zmod3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases r with rfl | rfl | rfl <;> decide

lemma markWordERank_eq_iff (i : Fin 3) (j : ZMod 3) (r : Fin 3) :
    markWordERank i j = r ↔ j = (r.1 : ZMod 3) - (i.1 : ZMod 3) := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases zmod3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases r with rfl | rfl | rfl <;> decide

lemma ordBlockRank_eq_markWordERank_iff (i : Fin 3) (a j : ZMod 3) :
    ordBlockRank i a = markWordERank i j ↔ a = j - (i.1 : ZMod 3) := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases zmod3_cases a with rfl | rfl | rfl <;>
    rcases zmod3_cases j with rfl | rfl | rfl <;> decide

/-- Canonical 3-order rank on the transitive tournament `0 → 1 → 2, 0 → 2` when corner `tCorner`
gets word `T` and the other two corners get `E_j, E_{j+1}` in increasing order. -/
def transProfileRank (tCorner : Fin 3) (j : ZMod 3) (i : Fin 3) (p : Fin 3) : Fin 3 :=
  match tCorner with
  | ⟨0, _⟩ => if p = 0 then markWordTRank i else if p = 1 then markWordERank i j else markWordERank i (j + 1)
  | ⟨1, _⟩ => if p = 1 then markWordTRank i else if p = 0 then markWordERank i j else markWordERank i (j + 1)
  | ⟨2, _⟩ => if p = 2 then markWordTRank i else if p = 0 then markWordERank i j else markWordERank i (j + 1)

/-- Strict comparison induced by `transProfileRank tCorner j i` breaking ties in transitive order `p < q`. -/
def transProfileLt (tCorner : Fin 3) (j : ZMod 3) (i : Fin 3) (p q : Fin 3) : Prop :=
  (transProfileRank tCorner j i p).1 < (transProfileRank tCorner j i q).1 ∨
  (transProfileRank tCorner j i p = transProfileRank tCorner j i q ∧ p.1 < q.1)

lemma transProfileLt_shift (tCorner : Fin 3) (j : ZMod 3) (i p q : Fin 3) :
    transProfileLt tCorner j i p q ↔
    transProfileLt tCorner 0 ⟨(j + (i.1 : ZMod 3)).val, ZMod.val_lt _⟩ p q := by
  dsimp only [transProfileLt]
  rcases fin3_cases tCorner with rfl | rfl | rfl <;>
    rcases zmod3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases p with rfl | rfl | rfl <;>
    rcases fin3_cases q with rfl | rfl | rfl <;> decide

lemma fin3_shift_left_inv (j : ZMod 3) (i : Fin 3) :
    (⟨((((j + (i.1 : ZMod 3)).val : ℕ) : ZMod 3) - j).val, ZMod.val_lt _⟩ : Fin 3) = i := by
  rcases zmod3_cases j with rfl | rfl | rfl <;> rcases fin3_cases i with rfl | rfl | rfl <;> decide

lemma fin3_shift_right_inv (j : ZMod 3) (i : Fin 3) :
    (⟨(j + ((((i.1 : ZMod 3) - j).val : ℕ) : ZMod 3)).val, ZMod.val_lt _⟩ : Fin 3) = i := by
  rcases zmod3_cases j with rfl | rfl | rfl <;> rcases fin3_cases i with rfl | rfl | rfl <;> decide

/-- Helper: concrete `Fin 3` linear order equivalence when `f a < f b < f c`. -/
lemma fin3_lt_iff_of_chain (f : Fin 3 → ℕ) (a b c : Fin 3)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : f a < f b) (h2 : f b < f c) (p q : Fin 3) :
    f p < f q ↔ (p = a ∧ q = b) ∨ (p = a ∧ q = c) ∨ (p = b ∧ q = c) := by
  have hall : ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := by
    intro x
    rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl <;>
      rcases fin3_cases c with rfl | rfl | rfl <;>
      rcases fin3_cases x with rfl | rfl | rfl <;> simp_all
  rcases hall p with rfl | rfl | rfl <;> rcases hall q with rfl | rfl | rfl <;>
    simp [hab, hbc, hac, hab.symm, hbc.symm, hac.symm] <;> omega

lemma markWordERank_lt_iff_chain (i p q : Fin 3) :
    (markWordERank i (p.1 : ZMod 3)).1 < (markWordERank i (q.1 : ZMod 3)).1 ↔
      match i with
      | ⟨0, _⟩ => (p = 0 ∧ q = 1) ∨ (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 2)
      | ⟨1, _⟩ => (p = 2 ∧ q = 0) ∨ (p = 2 ∧ q = 1) ∨ (p = 0 ∧ q = 1)
      | ⟨2, _⟩ => (p = 1 ∧ q = 2) ∨ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 0) := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases p with rfl | rfl | rfl <;>
    rcases fin3_cases q with rfl | rfl | rfl <;> decide

lemma transProfileLt_zero_iff_chain (tCorner i p q : Fin 3) :
    transProfileLt tCorner 0 i p q ↔
      match tCorner, i with
      | ⟨0, _⟩, ⟨0, _⟩ => (p = 1 ∧ q = 0) ∨ (p = 1 ∧ q = 2) ∨ (p = 0 ∧ q = 2)
      | ⟨0, _⟩, ⟨1, _⟩ => (p = 0 ∧ q = 1) ∨ (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 2)
      | ⟨0, _⟩, ⟨2, _⟩ => (p = 2 ∧ q = 0) ∨ (p = 2 ∧ q = 1) ∨ (p = 0 ∧ q = 1)
      | ⟨1, _⟩, ⟨0, _⟩ => (p = 0 ∧ q = 1) ∨ (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 2)
      | ⟨1, _⟩, ⟨1, _⟩ => (p = 0 ∧ q = 1) ∨ (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 2)
      | ⟨1, _⟩, ⟨2, _⟩ => (p = 2 ∧ q = 1) ∨ (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 0)
      | ⟨2, _⟩, ⟨0, _⟩ => (p = 0 ∧ q = 1) ∨ (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 2)
      | ⟨2, _⟩, ⟨1, _⟩ => (p = 0 ∧ q = 2) ∨ (p = 0 ∧ q = 1) ∨ (p = 2 ∧ q = 1)
      | ⟨2, _⟩, ⟨2, _⟩ => (p = 1 ∧ q = 2) ∨ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 0) := by
  dsimp only [transProfileLt]
  rcases fin3_cases tCorner with rfl | rfl | rfl <;>
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases p with rfl | rfl | rfl <;>
    rcases fin3_cases q with rfl | rfl | rfl <;> decide

lemma transProfileRank_votes (tCorner : Fin 3) (j : ZMod 3) (p q : Fin 3) (hpq : p.1 < q.1) :
    (Finset.univ.filter fun i : Fin 3 =>
      (transProfileRank tCorner j i p).1 ≤ (transProfileRank tCorner j i q).1).card = 2 := by
  rcases fin3_cases tCorner with rfl | rfl | rfl <;>
    rcases zmod3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases p with rfl | rfl | rfl <;>
    rcases fin3_cases q with rfl | rfl | rfl <;>
    first | decide | (exfalso; revert hpq; decide)

lemma transProfileRank_cross_ord_votes (tCorner : Fin 3) (j : ZMod 3) (a : ZMod 3) (p : Fin 3) :
    (Finset.univ.filter fun i : Fin 3 =>
      (ordBlockRank i a).1 ≤ (transProfileRank tCorner j i p).1).card = 2 ∧
    (Finset.univ.filter fun i : Fin 3 =>
      (transProfileRank tCorner j i p).1 ≤ (ordBlockRank i a).1).card = 2 := by
  rcases fin3_cases tCorner with rfl | rfl | rfl <;>
    rcases zmod3_cases j with rfl | rfl | rfl <;>
    rcases zmod3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases p with rfl | rfl | rfl <;> decide

/-- Exact characterization of when two distinct corners `p ≠ q` share the same `transProfileRank`
block with an ordinary label `a` in voter `i`: ONLY when one corner is `tCorner`, and then `j`
is forced to `2 - a` (for the smaller other corner) or `1 - a` (for the larger other corner)! -/
lemma transProfileRank_tie_eq_j (tCorner : Fin 3) (j a : ZMod 3) (i p q : Fin 3) (hpq : p ≠ q)
    (hrpq : transProfileRank tCorner j i p = transProfileRank tCorner j i q)
    (hra : ordBlockRank i a = transProfileRank tCorner j i p) :
    (p = tCorner ∨ q = tCorner) ∧
    ((p < q ∧ ((tCorner = 0 ∧ q = 1) ∨ (tCorner = 1 ∧ p = 0) ∨ (tCorner = 2 ∧ p = 0)) ∧ j = 2 - a) ∨
     (q < p ∧ ((tCorner = 0 ∧ p = 1) ∨ (tCorner = 1 ∧ q = 0) ∨ (tCorner = 2 ∧ q = 0)) ∧ j = 2 - a) ∨
     (p < q ∧ ((tCorner = 0 ∧ q = 2) ∨ (tCorner = 1 ∧ q = 2) ∨ (tCorner = 2 ∧ p = 1)) ∧ j = 1 - a) ∨
     (q < p ∧ ((tCorner = 0 ∧ p = 2) ∨ (tCorner = 1 ∧ p = 2) ∨ (tCorner = 2 ∧ q = 1)) ∧ j = 1 - a)) := by
  rcases fin3_cases tCorner with rfl | rfl | rfl <;>
    rcases zmod3_cases j with rfl | rfl | rfl <;>
    rcases zmod3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases p with rfl | rfl | rfl <;>
    rcases fin3_cases q with rfl | rfl | rfl <;>
    first | (exfalso; exact hpq rfl) | (exfalso; revert hrpq; decide) |
      (exfalso; revert hra; decide) | decide

lemma transProfileRank_not_all_eq (tCorner : Fin 3) (j : ZMod 3) (i : Fin 3) :
    ¬ (transProfileRank tCorner j i 0 = transProfileRank tCorner j i 1 ∧
       transProfileRank tCorner j i 1 = transProfileRank tCorner j i 2) := by
  rcases fin3_cases tCorner with rfl | rfl | rfl <;>
    rcases zmod3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases i with rfl | rfl | rfl <;> decide

/-- Strict lexicographic order on `ℕ × ℕ × ℕ`. -/
def lex3Lt (x y : ℕ × ℕ × ℕ) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2 < y.2.2)))

lemma lex3Lt_irrefl (x : ℕ × ℕ × ℕ) : ¬ lex3Lt x x := by
  unfold lex3Lt; omega

lemma lex3Lt_trans {x y z : ℕ × ℕ × ℕ} (h1 : lex3Lt x y) (h2 : lex3Lt y z) : lex3Lt x z := by
  unfold lex3Lt at *; omega

open scoped BigOperators Classical
open DATG.Core.PlanarDuality
open DATG.Core.DirectedConnectivity
open DATG.Core.SignedTraversal
open DATG.Core.MapPeriods
open DATG.Core.MapSectors

/-! ## Section 1: Connected-Mark `ZMod 3` Cyclic Labeling Lemma -/

section ConnectedMarkCyclicLabeling

/-- A `ZMod 3` cyclic labeling on a vertex subset `O` of a directed graph `(V, E, src, dst)`:
every arc with both endpoints in `O` increases `label` by `+1` in `ZMod 3`. -/
def IsCyclicLabeling {V E : Type*} (src dst : E → V) (O : Set V) (label : V → ZMod 3) : Prop :=
  ∀ e : E, src e ∈ O → dst e ∈ O → label (dst e) = label (src e) + 1

/-- Digraph-level `ZMod 3` cyclic labeling on a vertex subset `O` of `D : HoleRotation.Digraph V`. -/
def IsCyclicLabelingDigraph {V : Type*} (D : HoleRotation.Digraph V) (O : Set V)
    (label : V → ZMod 3) : Prop :=
  ∀ u v : V, u ∈ O → v ∈ O → D.adj u v → label v = label u + 1

/-- Bridge between edge-indexed and digraph-level `ZMod 3` cyclic labeling on simple oriented maps. -/
lemma isCyclicLabeling_iff_digraph {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) (hS : M.IsSimpleMap) (O : Set M.Vertex) (label : M.Vertex → ZMod 3) :
    IsCyclicLabeling M.src M.tgt O label ↔
      IsCyclicLabelingDigraph (M.toDigraph hS) O label := by
  constructor
  · intro h u v hu hv ⟨e, hs, ht⟩
    rw [← hs, ← ht]
    exact h e (hs.symm ▸ hu) (ht.symm ▸ hv)
  · intro h e hs ht
    exact h (M.src e) (M.tgt e) hs ht ⟨e, rfl, rfl⟩

/-- Underlying undirected adjacency inside a vertex set `S` of a combinatorial map `M`. -/
def MarkAdj {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (S : Finset M.Vertex) (u v : M.Vertex) : Prop :=
  u ∈ S ∧ v ∈ S ∧ ∃ d : D, M.vertOf d = u ∧ M.vertOf (M.α d) = v

/-- **Connected-Mark `ZMod 3` Cyclic Labeling Lemma:**
In any connected planar `OrientedCombMap`, if every defective face (`¬ (3 ∣ faceLoad M f)`) is
incident with a vertex set `S` inducing a connected subgraph, then `O = {v | v ∉ S}` has a
`ZMod 3` cyclic labeling `label : M.Vertex → ZMod 3`. -/
theorem exists_cyclicLabeling_of_connected_marks {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (S : Finset M.Vertex)
    (hS_conn : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (MarkAdj M.toCombMap S) u v)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f) :
    ∃ label : M.Vertex → ZMod 3, IsCyclicLabeling M.src M.tgt {v | v ∉ S} label := by
  have hzero : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ (S : Set M.Vertex)) →
      (walkK w : ZMod 3) = 0 := by
    intro u w hsc hav
    obtain ⟨U, _, _, hmf, hmt, _, hKz3, _, hfib⟩ := exists_shore_of_simple_circuit M hconn hP hsc
    rw [hKz3]
    have havS : ∀ v ∈ S, v ∉ w.map (stepSrc M.src M.tgt) := fun v hv hm => hav v hm hv
    have hstep_adj : ∀ x y : M.Vertex, MarkAdj M.toCombMap S x y →
        ∀ fx fy : M.Face, FaceIncident M.toCombMap x fx → FaceIncident M.toCombMap y fy →
          (fx ∈ U ↔ fy ∈ U) := by
      rintro x y ⟨hxS, hyS, d, hdx, hdy⟩ fx fy hfx hfy
      have hn1 : dartToStep M d ∉ w := fun hm =>
        havS x hxS (List.mem_map.mpr ⟨dartToStep M d, hm, (stepSrc_dartToStep M d).trans hdx⟩)
      have hn2 : dartToStep M (M.α d) ∉ w := fun hm =>
        havS y hyS (List.mem_map.mpr ⟨dartToStep M (M.α d), hm, (stepSrc_dartToStep M (M.α d)).trans hdy⟩)
      have hbr : M.faceOf d ∈ U ↔ M.faceOf (M.α d) ∈ U :=
        face_mem_iff_of_not_mem_circuit M hmf hmt hn1 hn2
      have h1 : fx ∈ U ↔ M.faceOf d ∈ U :=
        hfib x (havS x hxS) fx (M.faceOf d) hfx (hdx ▸ faceIncident_of_dart M.toCombMap d)
      have h2 : M.faceOf (M.α d) ∈ U ↔ fy ∈ U :=
        hfib y (havS y hyS) (M.faceOf (M.α d)) fy (hdy ▸ faceIncident_of_dart M.toCombMap (M.α d)) hfy
      exact h1.trans (hbr.trans h2)
    have hsame_S : ∀ x ∈ S, ∀ y ∈ S, ∀ fx fy : M.Face,
        FaceIncident M.toCombMap x fx → FaceIncident M.toCombMap y fy → (fx ∈ U ↔ fy ∈ U) := by
      intro x hxS y hyS fx fy hfx hfy
      have hreach := hS_conn x hxS y hyS
      induction hreach generalizing fx fy with
      | refl => exact hfib x (havS x hxS) fx fy hfx hfy
      | @tail z w' hxz hzw ih =>
        obtain ⟨dz, hdz⟩ := orbitOf_surjective M.σ z
        have hinc_z : FaceIncident M.toCombMap z (M.faceOf dz) :=
          hdz ▸ faceIncident_of_dart M.toCombMap dz
        exact (ih hzw.1 fx (M.faceOf dz) hfx hinc_z).trans
          (hstep_adj z w' hzw (M.faceOf dz) fy hinc_z hfy)
    have hdvd_zero : ∀ f : M.Face, 3 ∣ faceLoad M f → (faceLoad M f : ZMod 3) = 0 := by
      rintro f ⟨q, hq⟩
      rw [hq]; push_cast
      have h3 : (3 : ZMod 3) = 0 := rfl
      rw [h3, zero_mul]
    by_cases hex : ∃ f₀ ∈ U, ∃ v₀ ∈ S, FaceIncident M.toCombMap v₀ f₀
    · obtain ⟨f₀, hf₀U, v₀, hv₀S, hinc₀⟩ := hex
      have htot0 : ∑ f : M.Face, (faceLoad M f : ZMod 3) = 0 := by
        have h1 : (∑ f : M.Face, (faceLoad M f : ZMod 3)) =
            ((∑ f : M.Face, faceLoad M f : ℕ) : ZMod 3) := by push_cast; rfl
        rw [h1, sum_faceLoad]; push_cast
        have h3 : (3 : ZMod 3) = 0 := rfl
        rw [h3, zero_mul]
      have hcompl0 : ∑ f ∈ Uᶜ, (faceLoad M f : ZMod 3) = 0 := by
        refine Finset.sum_eq_zero fun f hf => hdvd_zero f ?_
        by_contra hndvd
        obtain ⟨v, hvS, hinc⟩ := hdef f hndvd
        exact Finset.mem_compl.mp hf ((hsame_S v₀ hv₀S v hvS f₀ f hinc₀ hinc).mp hf₀U)
      have hadd := Finset.sum_add_sum_compl U (fun f => (faceLoad M f : ZMod 3))
      rw [hcompl0, add_zero] at hadd
      exact hadd.trans htot0
    · push Not at hex
      refine Finset.sum_eq_zero fun f hfU => hdvd_zero f ?_
      by_contra hndvd
      obtain ⟨v, hvS, hinc⟩ := hdef f hndvd
      exact hex f hfU v hvS hinc
  obtain ⟨pot, hpot⟩ := exists_zmod3_potential_of_zero_circuits (src := M.src) (dst := M.tgt)
    (S : Set M.Vertex) hzero
  refine ⟨pot, fun e hsu hdv => ?_⟩
  have hsub := hpot e hsu hdv
  calc pot (M.tgt e) = (pot (M.tgt e) - pot (M.src e)) + pot (M.src e) := by ring
    _ = 1 + pot (M.src e) := by rw [hsub]
    _ = pot (M.src e) + 1 := by ring

end ConnectedMarkCyclicLabeling

/-! ## Section 2: Block-Rank Exact-Triple Engine & Two-Triangle Label-Space Theorem -/

section BlockRankAndTwoTriangles

/-- Induced subdigraph of `(V, E, src, dst)` restricted to a vertex predicate `P : V → Prop`. -/
def blockDigraph {V E : Type*} (src dst : E → V) (hloop : ∀ e, src e ≠ dst e)
    (P : V → Prop) : DATG.Core.Coverage.Digraph {v : V // P v} where
  adj x y := ∃ e : E, src e = x.1 ∧ dst e = y.1
  loopless x h := by obtain ⟨e, hs, ht⟩ := h; exact hloop e (hs.trans ht.symm)

/-- **Block-Rank Exact-Triple Engine (`exact_three_orders_of_block_ranks`):**
Given a finite loopless directed graph `(V, E, src, dst)` and a 3-voter block rank
`rank : Fin 3 → V → Fin 3` such that:
1. every arc `e` has `rank i (src e) ≤ rank i (dst e)` in **exactly 2** of the 3 voters, and
2. for every voter `i` and rank `r`, the input arcs inside `{v | rank i v = r}` are acyclic,
produces BOTH:
- a 3-way arc partition `col : E → Fin 3` whose three single-class reversals are acyclic, AND
- three linear orders `ord : Fin 3 → V ≃ Fin |V|` respecting `rank` strictly across blocks,
  matching `col` on every arc, and giving every arc **exactly 2** forward votes! -/
theorem exact_three_orders_of_block_ranks {V E : Type*} [Fintype V] [DecidableEq V]
    {src dst : E → V} (hloop : ∀ e : E, src e ≠ dst e)
    (rank : Fin 3 → V → Fin 3)
    (hvote : ∀ e : E,
      (Finset.univ.filter fun i : Fin 3 => (rank i (src e)).1 ≤ (rank i (dst e)).1).card = 2)
    (hblk : ∀ (i r : Fin 3) (cyc : List {v : V // rank i v = r}),
      ¬ IsDirCycle (blockDigraph src dst hloop (fun v => rank i v = r)) cyc) :
    ∃ (col : E → Fin 3) (ord : Fin 3 → V ≃ Fin (Fintype.card V)),
      (∀ i : Fin 3, ∀ cyc : List V,
        ¬ IsDirCycle (flipDigraph src dst (fun e => decide (col e = i)) hloop) cyc) ∧
      (∀ (i : Fin 3) (e : E),
        if col e = i then (ord i (dst e)).1 < (ord i (src e)).1
        else (ord i (src e)).1 < (ord i (dst e)).1) ∧
      (∀ e : E,
        (Finset.univ.filter fun i : Fin 3 => (ord i (src e)).1 < (ord i (dst e)).1).card = 2) ∧
      (∀ (i : Fin 3) (x y : V), (rank i x).1 < (rank i y).1 → (ord i x).1 < (ord i y).1) := by
  -- For each voter `i`, define the block-ordered digraph `B i`.
  let B : Fin 3 → DATG.Core.Coverage.Digraph V := fun i =>
    { adj := fun x y => (rank i x).1 < (rank i y).1 ∨
        (rank i x = rank i y ∧ ∃ e : E, src e = x ∧ dst e = y)
      loopless := fun x h => by
        rcases h with hlt | ⟨_, e, hs, ht⟩
        · exact lt_irrefl _ hlt
        · exact hloop e (hs.trans ht.symm) }
  have hB_acyc : ∀ (i : Fin 3) (cyc : List V), ¬ IsDirCycle (B i) cyc := by
    intro i cyc hcyc
    rcases hcyc with ⟨hne, hnd, hw, hlast⟩
    have hmono_walk : ∀ {l : List V}, IsDirWalk (B i) l →
        ∀ a b : V, (hl : l ≠ []) → l.head hl = a → b ∈ l → (rank i a).1 ≤ (rank i b).1 := by
      intro l
      induction l with
      | nil => intro _ _ _ hl; exact (hl rfl).elim
      | cons x t ih =>
        intro hwl a b _ hhd hb
        simp only [List.head_cons] at hhd
        subst hhd
        rcases List.mem_cons.mp hb with rfl | hbt
        · exact le_rfl
        · cases t with
          | nil => exact (List.not_mem_nil hbt).elim
          | cons y rest =>
            have hxy : (rank i x).1 ≤ (rank i y).1 := by
              rcases hwl.1 with hlt | ⟨heq, _⟩
              · exact le_of_lt hlt
              · rw [heq]
            exact le_trans hxy (ih hwl.2 y b (List.cons_ne_nil y rest) rfl hbt)
    have hstep_le : ∀ x y : V, (B i).adj x y → (rank i x).1 ≤ (rank i y).1 := by
      intro x y h
      rcases h with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · rw [heq]
    have hhd_le_last : (rank i (cyc.head hne)).1 ≤ (rank i (cyc.getLast hne)).1 :=
      hmono_walk hw _ _ hne rfl (List.getLast_mem hne)
    have hlast_le_hd : (rank i (cyc.getLast hne)).1 ≤ (rank i (cyc.head hne)).1 :=
      hstep_le _ _ hlast
    have hconst : ∀ v ∈ cyc, rank i v = rank i (cyc.head hne) := by
      intro v hv
      have h1 : (rank i (cyc.head hne)).1 ≤ (rank i v).1 := hmono_walk hw _ _ hne rfl hv
      have h2 : (rank i v).1 ≤ (rank i (cyc.getLast hne)).1 := by
        obtain ⟨p, q, rfl⟩ := List.append_of_mem hv
        have hq_walk : IsDirWalk (B i) (v :: q) := isDirWalk_of_append_right hw
        have hq_last : (v :: q).getLast (List.cons_ne_nil v q) =
            (p ++ v :: q).getLast hne := by
          simp [List.getLast_append_of_ne_nil]
        rw [← hq_last]
        exact hmono_walk hq_walk v _ (List.cons_ne_nil v q) rfl (List.getLast_mem _)
      exact Fin.ext (by omega)
    let r₀ : Fin 3 := rank i (cyc.head hne)
    have hlift_ex : ∀ (l : List V), (∀ x ∈ l, rank i x = r₀) → IsDirWalk (B i) l →
        ∃ lSub : List {v : V // rank i v = r₀},
          lSub.map Subtype.val = l ∧
          IsDirWalk (blockDigraph src dst hloop (fun v => rank i v = r₀)) lSub := by
      intro l
      induction l with
      | nil => intro _ _; exact ⟨[], rfl, trivial⟩
      | cons x t ih =>
        intro hl hwl
        have hx : rank i x = r₀ := hl x (List.mem_cons_self ..)
        cases t with
        | nil => exact ⟨[⟨x, hx⟩], rfl, trivial⟩
        | cons y rest =>
          have hy : rank i y = r₀ := hl y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hadj : ∃ e : E, src e = x ∧ dst e = y := by
            rcases hwl.1 with hlt | ⟨_, hex⟩
            · rw [hx, hy] at hlt; exact (lt_irrefl _ hlt).elim
            · exact hex
          obtain ⟨tSub, htMap, htWalk⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hwl.2
          cases tSub with
          | nil => simp at htMap
          | cons ySub restSub =>
            have hyEq : ySub.1 = y := by
              have := congrArg List.head? htMap; simpa using this
            refine ⟨⟨x, hx⟩ :: ySub :: restSub, by simpa using htMap, ?_, htWalk⟩
            change ∃ e : E, src e = x ∧ dst e = ySub.1
            rwa [hyEq]
    obtain ⟨cycSub, hmap_val, hsub_walk⟩ := hlift_ex cyc hconst hw
    have hsub_ne : cycSub ≠ [] := by
      intro hemp; rw [hemp] at hmap_val; exact hne hmap_val.symm
    have hsub_nd : cycSub.Nodup := List.Nodup.of_map Subtype.val (hmap_val ▸ hnd)
    have hsub_close : (blockDigraph src dst hloop (fun v => rank i v = r₀)).adj
        (cycSub.getLast hsub_ne) (cycSub.head hsub_ne) := by
      have hmap_ne : cycSub.map Subtype.val ≠ [] := by rwa [hmap_val]
      have hlast_eq : (cycSub.getLast hsub_ne).1 = cyc.getLast hne := by
        calc (cycSub.getLast hsub_ne).1
            = (cycSub.map Subtype.val).getLast hmap_ne := (List.getLast_map hmap_ne).symm
          _ = cyc.getLast hne := by congr 1
      have hhead_eq : (cycSub.head hsub_ne).1 = cyc.head hne := by
        calc (cycSub.head hsub_ne).1
            = (cycSub.map Subtype.val).head hmap_ne := (List.head_map hmap_ne).symm
          _ = cyc.head hne := by congr 1
      rcases hlast with hlt | ⟨_, hex⟩
      · omega
      · change ∃ e : E, src e = (cycSub.getLast hsub_ne).1 ∧ dst e = (cycSub.head hsub_ne).1
        rw [hlast_eq, hhead_eq]; exact hex
    exact hblk i r₀ cycSub ⟨hsub_ne, hsub_nd, hsub_walk, hsub_close⟩
  -- Extract topological order `ord i` of `B i` for each voter `i : Fin 3`.
  have hord_ex : ∀ i : Fin 3, ∃ ord : V ≃ Fin (Fintype.card V),
      ∀ x y : V, (B i).adj x y → (ord x).1 < (ord y).1 := fun i =>
    exists_topological_order_of_acyclic (Fintype.card V) (B i) rfl (hB_acyc i)
  let ord : Fin 3 → V ≃ Fin (Fintype.card V) := fun i => (hord_ex i).choose
  have hord_spec : ∀ i x y, (B i).adj x y → (ord i x).1 < (ord i y).1 :=
    fun i => (hord_ex i).choose_spec
  -- Every arc has a unique dissenting voter `col e`.
  have hdiss_uniq : ∀ e : E, ∃! i : Fin 3, (rank i (dst e)).1 < (rank i (src e)).1 := by
    intro e
    have hcomp : (Finset.univ.filter fun i : Fin 3 => (rank i (dst e)).1 < (rank i (src e)).1) =
        (Finset.univ.filter fun i : Fin 3 => (rank i (src e)).1 ≤ (rank i (dst e)).1)ᶜ := by
      ext i; simp [not_le]
    have hcard1 : (Finset.univ.filter fun i : Fin 3 => (rank i (dst e)).1 < (rank i (src e)).1).card = 1 := by
      rw [hcomp, Finset.card_compl, Fintype.card_fin, hvote e]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
    have him : i ∈ Finset.univ.filter fun j : Fin 3 => (rank j (dst e)).1 < (rank j (src e)).1 := by
      rw [hi]; exact Finset.mem_singleton_self i
    refine ⟨i, (Finset.mem_filter.mp him).2, fun j hj => ?_⟩
    have hjm : j ∈ Finset.univ.filter fun k : Fin 3 => (rank k (dst e)).1 < (rank k (src e)).1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [hi, Finset.mem_singleton] at hjm
    exact hjm
  let col : E → Fin 3 := fun e => (hdiss_uniq e).choose
  have hcol_lt : ∀ e : E, (rank (col e) (dst e)).1 < (rank (col e) (src e)).1 :=
    fun e => (hdiss_uniq e).choose_spec.1
  have hcol_eq : ∀ (e : E) (i : Fin 3), (rank i (dst e)).1 < (rank i (src e)).1 ↔ col e = i := by
    intro e i
    constructor
    · intro hlt; exact ((hdiss_uniq e).choose_spec.2 i hlt).symm
    · rintro rfl; exact hcol_lt e
  have hdir : ∀ (i : Fin 3) (e : E),
      if col e = i then (ord i (dst e)).1 < (ord i (src e)).1
      else (ord i (src e)).1 < (ord i (dst e)).1 := by
    intro i e
    by_cases hci : col e = i
    · simp only [hci, ↓reduceIte]
      exact hord_spec i (dst e) (src e) (Or.inl ((hcol_eq e i).mpr hci))
    · simp only [hci, ↓reduceIte]
      have hle : (rank i (src e)).1 ≤ (rank i (dst e)).1 :=
        not_lt.mp (fun hlt => hci ((hcol_eq e i).mp hlt))
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hord_spec i (src e) (dst e) (Or.inl hlt)
      · exact hord_spec i (src e) (dst e) (Or.inr ⟨Fin.ext heq, e, rfl, rfl⟩)
  have hacyc : ∀ (i : Fin 3) (cyc : List V),
      ¬ IsDirCycle (flipDigraph src dst (fun e => decide (col e = i)) hloop) cyc := by
    intro i cyc hcyc
    have hstep_lt : ∀ x y : V,
        (flipDigraph src dst (fun e => decide (col e = i)) hloop).adj x y →
        (ord i x).1 < (ord i y).1 := by
      rintro x y ⟨e, hs, ht⟩
      have hd := hdir i e
      by_cases hci : col e = i
      · simp only [hci, decide_true, ↓reduceIte] at hs ht hd
        rw [← hs, ← ht]; exact hd
      · simp only [hci, decide_false, Bool.false_eq_true, ↓reduceIte] at hs ht hd
        rw [← hs, ← ht]; exact hd
    rcases hcyc with ⟨hne, _, hw, hlast⟩
    have hwalk_le : ∀ {l : List V},
        IsDirWalk (flipDigraph src dst (fun e => decide (col e = i)) hloop) l →
        (hl : l ≠ []) → (ord i (l.head hl)).1 ≤ (ord i (l.getLast hl)).1 := by
      intro l
      induction l with
      | nil => intro _ hl; exact (hl rfl).elim
      | cons x t ih =>
        intro hwl _
        cases t with
        | nil => exact le_rfl
        | cons y rest =>
          have h1 := hstep_lt x y hwl.1
          have h2 := ih hwl.2 (List.cons_ne_nil y rest)
          simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil y rest)] at h2 ⊢
          omega
    have h1 := hwalk_le hw hne
    have h2 := hstep_lt _ _ hlast
    omega
  refine ⟨col, ord, hacyc, hdir, fun e => ?_, fun i x y hlt => hord_spec i x y (Or.inl hlt)⟩
  have hset : (Finset.univ.filter fun i : Fin 3 => (ord i (src e)).1 < (ord i (dst e)).1) =
      Finset.univ.erase (col e) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    have hd := hdir i e
    by_cases hci : col e = i
    · simp only [hci, ↓reduceIte] at hd
      exact ⟨fun hlt => by omega, fun hne => (hne hci.symm).elim⟩
    · simp only [hci, ↓reduceIte] at hd
      exact ⟨fun _ => Ne.symm hci, fun _ => hd⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- **Theorem 5 — Two Directed Triangles as Label Spaces (`exact_three_orders_of_two_cyclic_labelings`):**
For ANY finite loopless directed graph `(V, E, src, dst)` whose vertices partition into `O = V \ S`
and `S`, each equipped with a `ZMod 3` cyclic labeling `labO, labS`, such that the induced
bipartite subdigraph on every cross-fiber pair `(O_a, S_b)` is acyclic, there exist BOTH:
1. a 3-way arc partition `col : E → Fin 3` whose three single-class reversals are all acyclic, AND
2. three linear orders `ord : Fin 3 → V ≃ Fin |V|` giving every arc **exactly 2** forward votes! -/
theorem exact_three_orders_of_two_cyclic_labelings {V E : Type*} [Fintype V] [DecidableEq V]
    {src dst : E → V} (hloop : ∀ e : E, src e ≠ dst e)
    (S : Finset V) (labO labS : V → ZMod 3)
    (hO : IsCyclicLabeling src dst {v | v ∉ S} labO)
    (hS : IsCyclicLabeling src dst {v | v ∈ S} labS)
    (htie : ∀ (a b : ZMod 3) (cyc : List {v : V // (v ∉ S ∧ labO v = a) ∨ (v ∈ S ∧ labS v = b)}),
      ¬ IsDirCycle
        (blockDigraph src dst hloop (fun v => (v ∉ S ∧ labO v = a) ∨ (v ∈ S ∧ labS v = b))) cyc) :
    ∃ (col : E → Fin 3) (ord : Fin 3 → V ≃ Fin (Fintype.card V)),
      (∀ i : Fin 3, ∀ cyc : List V,
        ¬ IsDirCycle (flipDigraph src dst (fun e => decide (col e = i)) hloop) cyc) ∧
      (∀ (i : Fin 3) (e : E),
        if col e = i then (ord i (dst e)).1 < (ord i (src e)).1
        else (ord i (src e)).1 < (ord i (dst e)).1) ∧
      (∀ e : E,
        (Finset.univ.filter fun i : Fin 3 => (ord i (src e)).1 < (ord i (dst e)).1).card = 2) := by
  let rank : Fin 3 → V → Fin 3 := fun i v =>
    if v ∈ S then markWordERank i (labS v) else ordBlockRank i (labO v)
  have hvote : ∀ e : E,
      (Finset.univ.filter fun i : Fin 3 => (rank i (src e)).1 ≤ (rank i (dst e)).1).card = 2 := by
    intro e
    by_cases hs : src e ∈ S <;> by_cases ht : dst e ∈ S
    · simp only [rank, hs, ht, ↓reduceIte, hS e hs ht]
      exact markWordERank_votes (labS (src e))
    · simp only [rank, hs, ht, ↓reduceIte]
      exact cross_E_to_ord_votes (labO (dst e)) (labS (src e))
    · simp only [rank, hs, ht, ↓reduceIte]
      exact cross_ord_to_E_votes (labO (src e)) (labS (dst e))
    · simp only [rank, hs, ht, ↓reduceIte, hO e hs ht]
      exact ordBlockRank_votes (labO (src e))
  have hblk : ∀ (i r : Fin 3) (cyc : List {v : V // rank i v = r}),
      ¬ IsDirCycle (blockDigraph src dst hloop (fun v => rank i v = r)) cyc := by
    intro i r cyc hcyc
    let a : ZMod 3 := (i.1 : ZMod 3) + (r.1 : ZMod 3)
    let b : ZMod 3 := (r.1 : ZMod 3) - (i.1 : ZMod 3)
    have hiff : ∀ v : V, rank i v = r ↔ (v ∉ S ∧ labO v = a) ∨ (v ∈ S ∧ labS v = b) := by
      intro v; dsimp only [rank]
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte, not_true_eq_false, false_and, false_or, true_and]
        exact markWordERank_eq_iff i (labS v) r
      · simp only [hv, ↓reduceIte, not_false_eq_true, true_and, false_and, or_false]
        exact ordBlockRank_eq_iff i (labO v) r
    let lift : {v : V // rank i v = r} →
        {v : V // (v ∉ S ∧ labO v = a) ∨ (v ∈ S ∧ labS v = b)} :=
      fun x => ⟨x.1, (hiff x.1).mp x.2⟩
    have hlift_inj : Function.Injective lift := fun x y h =>
      Subtype.ext (by simpa [lift] using congrArg Subtype.val h)
    rcases hcyc with ⟨hne, hnd, hw, hlast⟩
    refine htie a b (cyc.map lift) ⟨by simp [hne], hnd.map hlift_inj, ?_, ?_⟩
    · clear hlast hnd hne
      induction cyc with
      | nil => trivial
      | cons x t ih =>
        cases t with
        | nil => trivial
        | cons y rest => exact ⟨hw.1, ih hw.2⟩
    · rw [List.getLast_map, List.head_map]; exact hlast
  obtain ⟨col, ord, hacyc, hdir, hvotes, _⟩ :=
    exact_three_orders_of_block_ranks hloop rank hvote hblk
  exact ⟨col, ord, hacyc, hdir, hvotes⟩

/-- **Injective-Label Corollary of Theorem 5 (`exact_three_orders_of_injective_mark_labeling`):**
If `O = V \ S` has a cyclic labeling, `S` has an **injective** cyclic labeling (for example a
directed triangle or a directed 3-vertex path), and `(src, dst)` is loopless and digon-free,
then every cross-fiber block `(O_a, S_b)` has `|S_b| ≤ 1` and is automatically acyclic, yielding
exact 3-way DAG flips and exact 2-of-3 linear orders! -/
theorem exact_three_orders_of_injective_mark_labeling {V E : Type*} [Fintype V] [DecidableEq V]
    {src dst : E → V}
    (hloop : ∀ e : E, src e ≠ dst e)
    (hnd : ∀ e₁ e₂ : E, ¬ (src e₁ = dst e₂ ∧ dst e₁ = src e₂))
    (S : Finset V) (labO labS : V → ZMod 3)
    (hO : IsCyclicLabeling src dst {v | v ∉ S} labO)
    (hS : IsCyclicLabeling src dst {v | v ∈ S} labS)
    (hS_inj : ∀ u ∈ S, ∀ v ∈ S, labS u = labS v → u = v) :
    ∃ (col : E → Fin 3) (ord : Fin 3 → V ≃ Fin (Fintype.card V)),
      (∀ i : Fin 3, ∀ cyc : List V,
        ¬ IsDirCycle (flipDigraph src dst (fun e => decide (col e = i)) hloop) cyc) ∧
      (∀ (i : Fin 3) (e : E),
        if col e = i then (ord i (dst e)).1 < (ord i (src e)).1
        else (ord i (src e)).1 < (ord i (dst e)).1) ∧
      (∀ e : E,
        (Finset.univ.filter fun i : Fin 3 => (ord i (src e)).1 < (ord i (dst e)).1).card = 2) := by
  refine exact_three_orders_of_two_cyclic_labelings hloop S labO labS hO hS ?_
  intro a b cyc hcyc
  -- Inside `(O_a, S_b)`, `O_a` is independent and `|S_b| ≤ 1`, so no cycle can exist!
  have hno_OO : ∀ x y : {v : V // (v ∉ S ∧ labO v = a) ∨ (v ∈ S ∧ labS v = b)},
      x.1 ∉ S → y.1 ∉ S → ¬ (blockDigraph src dst hloop _).adj x y := by
    rintro x y hx hy ⟨e, hs, ht⟩
    have h1 := hO e (hs.symm ▸ hx) (ht.symm ▸ hy)
    have hax : labO x.1 = a := (x.2.resolve_right (fun h => hx h.1)).2
    have hay : labO y.1 = a := (y.2.resolve_right (fun h => hy h.1)).2
    rw [hs, ht, hax, hay] at h1
    exact zmod3_ne_add_one a h1
  have hS_uniq : ∀ x y : {v : V // (v ∉ S ∧ labO v = a) ∨ (v ∈ S ∧ labS v = b)},
      x.1 ∈ S → y.1 ∈ S → x = y := by
    intro x y hx hy
    have hbx : labS x.1 = b := (x.2.resolve_left (fun h => h.1 hx)).2
    have hby : labS y.1 = b := (y.2.resolve_left (fun h => h.1 hy)).2
    exact Subtype.ext (hS_inj x.1 hx y.1 hy (hbx.trans hby.symm))
  have hlen2 := dicycle_length_ge_two hcyc
  rcases hcyc with ⟨hne, hnd_c, hw, hlast⟩
  cases cyc with
  | nil => exact (hne rfl).elim
  | cons x₀ rest =>
    cases rest with
    | nil => simp at hlen2
    | cons x₁ rest' =>
      cases rest' with
      | nil =>
        obtain ⟨e₁, hs₁, ht₁⟩ := hw.1
        obtain ⟨e₂, hs₂, ht₂⟩ := hlast
        exact hnd e₁ e₂ ⟨hs₁.trans ht₂.symm, ht₁.trans hs₂.symm⟩
      | cons x₂ rest'' =>
        -- Three distinct vertices `x₀, x₁, x₂` with `x₀ → x₁ → x₂`: at least two lie outside `S`!
        have hne01 : x₀ ≠ x₁ := by
          rw [List.nodup_cons] at hnd_c; exact fun h => hnd_c.1 (h ▸ List.mem_cons_self ..)
        have hne12 : x₁ ≠ x₂ := by
          rw [List.nodup_cons, List.nodup_cons] at hnd_c
          exact fun h => hnd_c.2.1 (h ▸ List.mem_cons_self ..)
        have hne02 : x₀ ≠ x₂ := by
          rw [List.nodup_cons] at hnd_c
          exact fun h => hnd_c.1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        by_cases h0 : x₀.1 ∈ S
        · have h1 : x₁.1 ∉ S := fun h => hne01 (hS_uniq x₀ x₁ h0 h)
          have h2 : x₂.1 ∉ S := fun h => hne02 (hS_uniq x₀ x₂ h0 h)
          exact hno_OO x₁ x₂ h1 h2 hw.2.1
        · by_cases h1 : x₁.1 ∈ S
          · -- `x₀ ∉ S`, `x₁ ∈ S`, `x₂ ∉ S`. Look at the rest of the cycle after `x₂`!
            have h2 : x₂.1 ∉ S := fun h => hne12 (hS_uniq x₁ x₂ h1 h)
            cases rest'' with
            | nil =>
              -- `x₂ → x₀` is the closing arc!
              exact hno_OO x₂ x₀ h2 h0 hlast
            | cons x₃ rest''' =>
              have hne13 : x₁ ≠ x₃ := by
                rw [List.nodup_cons, List.nodup_cons] at hnd_c
                exact fun h => hnd_c.2.1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have h3 : x₃.1 ∉ S := fun h => hne13 (hS_uniq x₁ x₃ h1 h)
              exact hno_OO x₂ x₃ h2 h3 hw.2.2.1
          · exact hno_OO x₀ x₁ h0 h1 hw.1

end BlockRankAndTwoTriangles

/-! ## Section 3: Universal Order Gluing, Multi-Piece Boundary-DAG Gluing & Rooted Profiles -/

section GluingAndProfiles

/-- **Lexicographic Key Acyclicity Lemma:**
Any digraph with a `lex3Lt`-strictly increasing key into `ℕ × ℕ × ℕ` is acyclic (`HoleRotation` form). -/
lemma isAcyclic_of_strict_key {V : Type*} (D : HoleRotation.Digraph V) (S : Finset V)
    (key : V → ℕ × ℕ × ℕ)
    (hinc : ∀ u ∈ S, ∀ v ∈ S, D.adj u v → lex3Lt (key u) (key v)) :
    D.IsAcyclic S := by
  have htr : ∀ a b : V, Relation.TransGen (D.stepIn S) a b → lex3Lt (key a) (key b) := by
    intro a b h
    induction h with
    | single hab => exact hinc _ hab.1 _ hab.2.1 hab.2.2
    | tail _ hbc ih => exact lex3Lt_trans ih (hinc _ hbc.1 _ hbc.2.1 hbc.2.2)
  intro v hv
  exact lex3Lt_irrefl _ (htr v v hv)

/-- Helper: lift an acyclic `HoleRotation.Digraph` on a `Finset S` to a topological order
`ord : ↥S ≃ Fin S.card`. -/
lemma exists_topological_order_on_finset {V : Type*} [DecidableEq V]
    (D : HoleRotation.Digraph V) (S : Finset V) (hA : D.IsAcyclic S) :
    ∃ ord : {v : V // v ∈ S} ≃ Fin S.card,
      ∀ x y : {v : V // v ∈ S}, D.adj x.1 y.1 → (ord x).1 < (ord y).1 := by
  let H : DATG.Core.Coverage.Digraph {v : V // v ∈ S} :=
    { adj := fun x y => D.adj x.1 y.1
      loopless := fun x => D.loopless x.1 }
  have hH_acyc : ∀ cyc : List {v : V // v ∈ S}, ¬ IsDirCycle H cyc := by
    intro cyc ⟨hne, _, hw, hlast⟩
    have hreach : ∀ (l : List {v : V // v ∈ S}) (hl : l ≠ []), IsDirWalk H l →
        Relation.ReflTransGen (D.stepIn S) (l.head hl).1 (l.getLast hl).1 := by
      intro l
      induction l with
      | nil => intro hl; exact (hl rfl).elim
      | cons x t ih =>
        intro _ hwl
        cases t with
        | nil => exact Relation.ReflTransGen.refl
        | cons y rest =>
          have hstep : D.stepIn S x.1 y.1 := ⟨x.2, y.2, hwl.1⟩
          have htail := ih (List.cons_ne_nil y rest) hwl.2
          simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil y rest)] at htail ⊢
          exact Relation.ReflTransGen.head hstep htail
    have h1 := hreach cyc hne hw
    have h2 : D.stepIn S (cyc.getLast hne).1 (cyc.head hne).1 :=
      ⟨(cyc.getLast hne).2, (cyc.head hne).2, hlast⟩
    exact hA (cyc.head hne).1 (Relation.TransGen.tail' h1 h2)
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic S.card H (Fintype.card_coe S) hH_acyc
  exact ⟨ord, hord⟩

/-- **Universal Order-Gluing Lemma (`glue_orders_of_agreeing_overlap`):**
Given two finite vertex sets `V₁, V₂ : Finset V` and two linear orders `ord₁ : ↥V₁ ≃ Fin V₁.card`
and `ord₂ : ↥V₂ ≃ Fin V₂.card` that agree on the relative order of every pair in `V₁ ∩ V₂`, there
exists a glued linear order `ord : ↥(V₁ ∪ V₂) ≃ Fin (V₁ ∪ V₂).card` extending BOTH `ord₁` and
`ord₂` (preserving every pairwise comparison inside `V₁` and every pairwise comparison inside `V₂`)! -/
theorem glue_orders_of_agreeing_overlap {V : Type*} [DecidableEq V]
    (V₁ V₂ : Finset V)
    (ord₁ : {v : V // v ∈ V₁} ≃ Fin V₁.card)
    (ord₂ : {v : V // v ∈ V₂} ≃ Fin V₂.card)
    (hagree : ∀ (x y : V) (hx1 : x ∈ V₁) (hy1 : y ∈ V₁) (hx2 : x ∈ V₂) (hy2 : y ∈ V₂),
      (ord₁ ⟨x, hx1⟩).1 < (ord₁ ⟨y, hy1⟩).1 ↔ (ord₂ ⟨x, hx2⟩).1 < (ord₂ ⟨y, hy2⟩).1) :
    ∃ ord : {v : V // v ∈ V₁ ∪ V₂} ≃ Fin (V₁ ∪ V₂).card,
      (∀ (x y : V) (hx1 : x ∈ V₁) (hy1 : y ∈ V₁),
        (ord ⟨x, Finset.mem_union_left V₂ hx1⟩).1 < (ord ⟨y, Finset.mem_union_left V₂ hy1⟩).1 ↔
        (ord₁ ⟨x, hx1⟩).1 < (ord₁ ⟨y, hy1⟩).1) ∧
      (∀ (x y : V) (hx2 : x ∈ V₂) (hy2 : y ∈ V₂),
        (ord ⟨x, Finset.mem_union_right V₁ hx2⟩).1 < (ord ⟨y, Finset.mem_union_right V₁ hy2⟩).1 ↔
        (ord₂ ⟨x, hx2⟩).1 < (ord₂ ⟨y, hy2⟩).1) := by
  let T : Finset V := V₁ ∩ V₂
  let slot₁ : ∀ v : V, v ∈ V₁ → ℕ := fun v hv =>
    (T.filter fun t => ∃ ht : t ∈ V₁, (ord₁ ⟨t, ht⟩).1 ≤ (ord₁ ⟨v, hv⟩).1).card
  let slot₂ : ∀ v : V, v ∈ V₂ → ℕ := fun v hv =>
    (T.filter fun t => ∃ ht : t ∈ V₂, (ord₂ ⟨t, ht⟩).1 ≤ (ord₂ ⟨v, hv⟩).1).card
  have hslot_eq : ∀ (v : V) (hv1 : v ∈ V₁) (hv2 : v ∈ V₂), slot₁ v hv1 = slot₂ v hv2 := by
    intro v hv1 hv2
    dsimp only [slot₁, slot₂]
    congr 1; ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨htT, ht1, hle⟩
      have ht2 : t ∈ V₂ := (Finset.mem_inter.mp htT).2
      refine ⟨htT, ht2, ?_⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact le_of_lt ((hagree t v ht1 hv1 ht2 hv2).mp hlt)
      · have htv : t = v := congrArg Subtype.val (ord₁.injective (Fin.ext heq))
        subst htv; exact le_rfl
    · rintro ⟨htT, ht2, hle⟩
      have ht1 : t ∈ V₁ := (Finset.mem_inter.mp htT).1
      refine ⟨htT, ht1, ?_⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact le_of_lt ((hagree t v ht1 hv1 ht2 hv2).mpr hlt)
      · have htv : t = v := congrArg Subtype.val (ord₂.injective (Fin.ext heq))
        subst htv; exact le_rfl
  let key : {v : V // v ∈ V₁ ∪ V₂} → ℕ × ℕ × ℕ := fun x =>
    if h1 : x.1 ∈ V₁ then
      if x.1 ∈ V₂ then (slot₁ x.1 h1, 0, 0)
      else (slot₁ x.1 h1, 1, (ord₁ ⟨x.1, h1⟩).1)
    else
      have h2 : x.1 ∈ V₂ := (Finset.mem_union.mp x.2).resolve_left h1
      (slot₂ x.1 h2, 2, (ord₂ ⟨x.1, h2⟩).1)
  have hkey₁ : ∀ (x y : V) (hx1 : x ∈ V₁) (hy1 : y ∈ V₁),
      (ord₁ ⟨x, hx1⟩).1 < (ord₁ ⟨y, hy1⟩).1 →
      lex3Lt (key ⟨x, Finset.mem_union_left V₂ hx1⟩) (key ⟨y, Finset.mem_union_left V₂ hy1⟩) := by
    intro x y hx1 hy1 hlt
    have hsub : (T.filter fun t => ∃ ht : t ∈ V₁, (ord₁ ⟨t, ht⟩).1 ≤ (ord₁ ⟨x, hx1⟩).1) ⊆
        (T.filter fun t => ∃ ht : t ∈ V₁, (ord₁ ⟨t, ht⟩).1 ≤ (ord₁ ⟨y, hy1⟩).1) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htT, ht1, hle⟩
      exact Finset.mem_filter.mpr ⟨htT, ht1, le_trans hle (le_of_lt hlt)⟩
    have hle_slot : slot₁ x hx1 ≤ slot₁ y hy1 := Finset.card_le_card hsub
    dsimp only [key]
    simp only [hx1, hy1, ↓reduceDIte]
    rcases lt_or_eq_of_le hle_slot with hslt | hseq
    · split_ifs <;> exact Or.inl hslt
    · have hy2 : y ∉ V₂ := by
        intro hy2
        have hy_in : y ∈ T.filter fun t => ∃ ht : t ∈ V₁, (ord₁ ⟨t, ht⟩).1 ≤ (ord₁ ⟨y, hy1⟩).1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hy1, hy2⟩, hy1, le_rfl⟩
        have hy_not : y ∉ T.filter fun t => ∃ ht : t ∈ V₁, (ord₁ ⟨t, ht⟩).1 ≤ (ord₁ ⟨x, hx1⟩).1 := by
          intro hm; rcases Finset.mem_filter.mp hm with ⟨_, _, hle⟩; omega
        have hstrict := Finset.card_lt_card ⟨hsub, fun h => hy_not (h hy_in)⟩
        change slot₁ x hx1 < slot₁ y hy1 at hstrict
        omega
      simp only [hy2, ↓reduceIte]
      split_ifs with hx2
      · exact Or.inr ⟨hseq, Or.inl (by dsimp only; omega)⟩
      · exact Or.inr ⟨hseq, Or.inr ⟨rfl, hlt⟩⟩
  have hkey₂ : ∀ (x y : V) (hx2 : x ∈ V₂) (hy2 : y ∈ V₂),
      (ord₂ ⟨x, hx2⟩).1 < (ord₂ ⟨y, hy2⟩).1 →
      lex3Lt (key ⟨x, Finset.mem_union_right V₁ hx2⟩) (key ⟨y, Finset.mem_union_right V₁ hy2⟩) := by
    intro x y hx2 hy2 hlt
    have hsub : (T.filter fun t => ∃ ht : t ∈ V₂, (ord₂ ⟨t, ht⟩).1 ≤ (ord₂ ⟨x, hx2⟩).1) ⊆
        (T.filter fun t => ∃ ht : t ∈ V₂, (ord₂ ⟨t, ht⟩).1 ≤ (ord₂ ⟨y, hy2⟩).1) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htT, ht2, hle⟩
      exact Finset.mem_filter.mpr ⟨htT, ht2, le_trans hle (le_of_lt hlt)⟩
    have hle_slot : slot₂ x hx2 ≤ slot₂ y hy2 := Finset.card_le_card hsub
    have hkx : key ⟨x, Finset.mem_union_right V₁ hx2⟩ =
        if x ∈ V₁ then (slot₂ x hx2, 0, 0) else (slot₂ x hx2, 2, (ord₂ ⟨x, hx2⟩).1) := by
      dsimp only [key]
      by_cases hx1 : x ∈ V₁
      · simp [hx1, hx2, hslot_eq x hx1 hx2]
      · simp [hx1]
    have hky : key ⟨y, Finset.mem_union_right V₁ hy2⟩ =
        if y ∈ V₁ then (slot₂ y hy2, 0, 0) else (slot₂ y hy2, 2, (ord₂ ⟨y, hy2⟩).1) := by
      dsimp only [key]
      by_cases hy1 : y ∈ V₁
      · simp [hy1, hy2, hslot_eq y hy1 hy2]
      · simp [hy1]
    rw [hkx, hky]
    rcases lt_or_eq_of_le hle_slot with hslt | hseq
    · split_ifs <;> exact Or.inl hslt
    · have hy1 : y ∉ V₁ := by
        intro hy1
        have hy_in : y ∈ T.filter fun t => ∃ ht : t ∈ V₂, (ord₂ ⟨t, ht⟩).1 ≤ (ord₂ ⟨y, hy2⟩).1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hy1, hy2⟩, hy2, le_rfl⟩
        have hy_not : y ∉ T.filter fun t => ∃ ht : t ∈ V₂, (ord₂ ⟨t, ht⟩).1 ≤ (ord₂ ⟨x, hx2⟩).1 := by
          intro hm; rcases Finset.mem_filter.mp hm with ⟨_, _, hle⟩; omega
        have hstrict := Finset.card_lt_card ⟨hsub, fun h => hy_not (h hy_in)⟩
        change slot₂ x hx2 < slot₂ y hy2 at hstrict
        omega
      simp only [hy1, ↓reduceIte]
      split_ifs with hx1
      · exact Or.inr ⟨hseq, Or.inl (by dsimp only; omega)⟩
      · exact Or.inr ⟨hseq, Or.inr ⟨rfl, hlt⟩⟩
  -- Build a strict DAG `G` on `↥(V₁ ∪ V₂)` from `key`, then take a topological order `ord`.
  let G : DATG.Core.Coverage.Digraph {v : V // v ∈ V₁ ∪ V₂} :=
    { adj := fun x y => lex3Lt (key x) (key y)
      loopless := fun x h => lex3Lt_irrefl _ h }
  have hG_acyc : ∀ cyc : List {v : V // v ∈ V₁ ∪ V₂}, ¬ IsDirCycle G cyc := by
    intro cyc ⟨hne, _, hw, hlast⟩
    have hle : ∀ {l : List {v : V // v ∈ V₁ ∪ V₂}} (hl : l ≠ []),
        IsDirWalk G l → key (l.head hl) = key (l.getLast hl) ∨ lex3Lt (key (l.head hl)) (key (l.getLast hl)) := by
      intro l
      induction l with
      | nil => intro hl; exact (hl rfl).elim
      | cons a t ih =>
        intro _ hwl
        cases t with
        | nil => exact Or.inl rfl
        | cons b rest =>
          have h2 := ih (List.cons_ne_nil b rest) hwl.2
          simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b rest)] at h2 ⊢
          rcases h2 with heq | hlt
          · exact Or.inr (heq ▸ hwl.1)
          · exact Or.inr (lex3Lt_trans hwl.1 hlt)
    rcases hle hne hw with heq | hlt
    · exact lex3Lt_irrefl _ (heq ▸ (show lex3Lt _ _ from hlast))
    · exact lex3Lt_irrefl _ (lex3Lt_trans hlt hlast)
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic (V₁ ∪ V₂).card G
    (Fintype.card_coe (V₁ ∪ V₂)) hG_acyc
  refine ⟨ord, ?_, ?_⟩
  · intro x y hx1 hy1
    constructor
    · intro hlt
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
      · have := hord _ _ (hkey₁ y x hy1 hx1 hgt); omega
      · have hxy : x = y := (congrArg Subtype.val (ord₁.injective (Fin.ext heq))).symm
        subst hxy; exact lt_irrefl _ hlt
    · intro hlt; exact hord _ _ (hkey₁ x y hx1 hy1 hlt)
  · intro x y hx2 hy2
    constructor
    · intro hlt
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
      · have := hord _ _ (hkey₂ y x hy2 hx2 hgt); omega
      · have hxy : x = y := (congrArg Subtype.val (ord₂.injective (Fin.ext heq))).symm
        subst hxy; exact lt_irrefl _ hlt
    · intro hlt; exact hord _ _ (hkey₂ x y hx2 hy2 hlt)

/-- **Multi-Piece Edge-Partitioned Boundary-DAG Gluing Theorem (`isAcyclic_of_piece_boundary_dag`):**
Suppose a finite vertex subset `C : Finset V` of `D : HoleRotation.Digraph V` is covered by a
boundary `K ⊆ C` together with `m` pairwise-disjoint interior pieces `I : Fin m → Finset V`
(disjoint from `K`), and each piece `i : Fin m` carries a subdigraph `Di i` on `K ∪ I i` such that:
1. every arc of `D` inside `C` belongs to some `Di i` (with both endpoints in `K ∪ I i`),
2. each `Di i` is acyclic on `K ∪ I i`, and
3. there exists an injective boundary rank `ordK : {v : V // v ∈ K} ≃ Fin K.card` such that for
   every `i : Fin m` and every `u, v ∈ K`, `TransGen ((Di i).stepIn (K ∪ I i)) u v → ordK u < ordK v`.
Then `D.IsAcyclic C`! -/
theorem isAcyclic_of_piece_boundary_dag {V : Type*} [DecidableEq V]
    (D : HoleRotation.Digraph V) (C K : Finset V)
    {m : ℕ} (I : Fin m → Finset V)
    (hI_disj : ∀ i j : Fin m, i ≠ j → Disjoint (I i) (I j))
    (Di : Fin m → HoleRotation.Digraph V)
    (hedge_cov : ∀ u ∈ C, ∀ v ∈ C, D.adj u v →
      ∃ i : Fin m, u ∈ K ∪ I i ∧ v ∈ K ∪ I i ∧ (Di i).adj u v)
    (hDi_acyc : ∀ i : Fin m, (Di i).IsAcyclic (K ∪ I i))
    (ordK : {v : V // v ∈ K} ≃ Fin K.card)
    (hbdry : ∀ (i : Fin m) (u v : V) (hu : u ∈ K) (hv : v ∈ K),
      Relation.TransGen ((Di i).stepIn (K ∪ I i)) u v → (ordK ⟨u, hu⟩).1 < (ordK ⟨v, hv⟩).1) :
    D.IsAcyclic C := by
  -- For each piece `i`, extend `Di i` with the strict boundary order `ordK`; still acyclic!
  have hpiece_ord : ∀ i : Fin m, ∃ ord : {v : V // v ∈ K ∪ I i} ≃ Fin (K ∪ I i).card,
      (∀ x y : {v : V // v ∈ K ∪ I i}, (Di i).adj x.1 y.1 → (ord x).1 < (ord y).1) ∧
      (∀ (x y : V) (hx : x ∈ K) (hy : y ∈ K),
        (ordK ⟨x, hx⟩).1 < (ordK ⟨y, hy⟩).1 →
        (ord ⟨x, Finset.mem_union_left _ hx⟩).1 < (ord ⟨y, Finset.mem_union_left _ hy⟩).1) := by
    intro i
    let D' : HoleRotation.Digraph V :=
      { adj := fun x y => (Di i).adj x y ∨
          (∃ (hx : x ∈ K) (hy : y ∈ K), (ordK ⟨x, hx⟩).1 < (ordK ⟨y, hy⟩).1)
        loopless := fun x h => by
          rcases h with h1 | ⟨hx, _, hlt⟩
          · exact (Di i).loopless x h1
          · exact lt_irrefl _ hlt }
    have hD'_acyc : D'.IsAcyclic (K ∪ I i) := by
      intro v hcyc
      -- Every closed `D'`-walk either stays in `Di i` or visits `K` with strictly increasing `ordK`.
      obtain ⟨k, f, hk_pos, hf0, hfk, hstep⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp hcyc
      by_cases hhit : ∃ t < k, f t ∈ K
      · -- Extend `f` periodically with period `k`.
        let fp : ℕ → V := fun n => f (n % k)
        have hfp_step : ∀ n : ℕ, D'.stepIn (K ∪ I i) (fp n) (fp (n + 1)) := by
          intro n
          have hlt : n % k < k := Nat.mod_lt n hk_pos
          by_cases hlast : n % k + 1 < k
          · have hmod : (n + 1) % k = n % k + 1 := by
              conv_lhs => rw [← Nat.div_add_mod n k]
              rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
            simp only [fp, hmod]; exact hstep (n % k) hlt
          · have hlast' : n % k + 1 = k := by omega
            have hmod : (n + 1) % k = 0 := by
              have hdm := Nat.div_add_mod n k
              have hmul : n + 1 = k * (n / k + 1) := by rw [mul_add, mul_one]; omega
              rw [hmul, Nat.mul_mod_right]
            simp only [fp, hmod]
            have hs := hstep (n % k) hlt
            rw [hlast', hfk, ← hf0] at hs; exact hs
        -- Helper: between any `a < b` with `fp a ∈ K`, `fp b ∈ K`, and no `K` in between, `ordK (fp a) < ordK (fp b)`.
        have hseg_lt : ∀ (a b : ℕ) (ha : fp a ∈ K) (hb : fp b ∈ K), a < b →
            (∀ t, a < t → t < b → fp t ∉ K) →
            (ordK ⟨fp a, ha⟩).1 < (ordK ⟨fp b, hb⟩).1 := by
          intro a b ha hb hab hmid
          by_cases h1 : b = a + 1
          · subst h1
            rcases (hfp_step a).2.2 with hadj | ⟨_, _, hlt⟩
            · exact hbdry i _ _ ha hb (Relation.TransGen.single ⟨(hfp_step a).1, (hfp_step a).2.1, hadj⟩)
            · exact hlt
          · -- All steps from `a` to `b` have an endpoint outside `K`, hence lie in `Di i`!
            have hall_Di : ∀ t, a ≤ t → t < b → (Di i).stepIn (K ∪ I i) (fp t) (fp (t + 1)) := by
              intro t hat htb
              have hs := hfp_step t
              refine ⟨hs.1, hs.2.1, ?_⟩
              rcases hs.2.2 with hadj | ⟨htK, ht1K, _⟩
              · exact hadj
              · exfalso
                by_cases hta : t = a
                · exact hmid (a + 1) (by omega) (by omega) (hta ▸ ht1K)
                · exact hmid t (by omega) htb htK
            have htr_Di : ∀ d : ℕ, 0 < d → a + d ≤ b →
                Relation.TransGen ((Di i).stepIn (K ∪ I i)) (fp a) (fp (a + d)) := by
              intro d hd hle
              induction d with
              | zero => omega
              | succ d ih =>
                by_cases hd0 : d = 0
                · subst hd0; exact Relation.TransGen.single (hall_Di a le_rfl (by omega))
                · exact Relation.TransGen.tail (ih (by omega) (by omega))
                    (hall_Di (a + d) (by omega) (by omega))
            have htr := htr_Di (b - a) (by omega) (by omega)
            rw [show a + (b - a) = b by omega] at htr
            exact hbdry i _ _ ha hb htr
        have hfp_ord_eq : ∀ {n₁ n₂ : ℕ} (_ : n₁ = n₂) (h₁ : fp n₁ ∈ K) (h₂ : fp n₂ ∈ K),
            (ordK ⟨fp n₁, h₁⟩).1 = (ordK ⟨fp n₂, h₂⟩).1 := by rintro _ _ rfl _ _; rfl
        -- By strong induction on `b - a`, ANY `a < b` with `fp a ∈ K, fp b ∈ K` has `ordK (fp a) < ordK (fp b)`.
        have hany_lt : ∀ (d : ℕ) (a : ℕ) (ha : fp a ∈ K) (hb : fp (a + d) ∈ K),
            0 < d → (ordK ⟨fp a, ha⟩).1 < (ordK ⟨fp (a + d), hb⟩).1 := by
          intro d
          induction d using Nat.strong_induction_on with
          | h d ih =>
            intro a ha hb hd
            by_cases hexm : ∃ t, a < t ∧ t < a + d ∧ fp t ∈ K
            · obtain ⟨t, hat, htd, htK⟩ := hexm
              have h1 := ih (t - a) (by omega) a ha (by simpa [show a + (t - a) = t by omega] using htK) (by omega)
              have h2 := ih (a + d - t) (by omega) t htK (by simpa [show t + (a + d - t) = a + d by omega] using hb) (by omega)
              have he1 := hfp_ord_eq (show a + (t - a) = t by omega)
                (by simpa [show a + (t - a) = t by omega] using htK) htK
              have he2 := hfp_ord_eq (show t + (a + d - t) = a + d by omega)
                (by simpa [show t + (a + d - t) = a + d by omega] using hb) hb
              omega
            · push Not at hexm
              exact hseg_lt a (a + d) ha hb (by omega) hexm
        obtain ⟨t₀, ht₀, hft₀⟩ := hhit
        have hfp_t0 : fp t₀ ∈ K := by simpa [fp, Nat.mod_eq_of_lt ht₀] using hft₀
        have hfp_t0k : fp (t₀ + k) ∈ K := by simpa [fp, Nat.add_mod_right, Nat.mod_eq_of_lt ht₀] using hft₀
        have hlt := hany_lt k t₀ hfp_t0 hfp_t0k hk_pos
        have heq_f : fp (t₀ + k) = fp t₀ := by simp [fp, Nat.add_mod_right]
        have heq_o : (ordK ⟨fp (t₀ + k), hfp_t0k⟩).1 = (ordK ⟨fp t₀, hfp_t0⟩).1 :=
          congrArg (fun z : {v : V // v ∈ K} => (ordK z).1) (Subtype.ext heq_f)
        omega
      · push Not at hhit
        refine hDi_acyc i v ((HoleRotation.Digraph.transGen_iff_exists_walk).mpr
          ⟨k, f, hk_pos, hf0, hfk, fun t ht => ?_⟩)
        have hs := hstep t ht
        refine ⟨hs.1, hs.2.1, ?_⟩
        rcases hs.2.2 with hadj | ⟨htK, _, _⟩
        · exact hadj
        · exact (hhit t ht htK).elim
    obtain ⟨ord, hord⟩ := exists_topological_order_on_finset D' (K ∪ I i) hD'_acyc
    exact ⟨ord, fun x y hadj => hord x y (Or.inl hadj),
      fun x y hx hy hlt => hord _ _ (Or.inr ⟨hx, hy, hlt⟩)⟩
  let ordP : ∀ i : Fin m, {v : V // v ∈ K ∪ I i} ≃ Fin (K ∪ I i).card :=
    fun i => (hpiece_ord i).choose
  have hordP_arc : ∀ (i : Fin m) (x y : {v : V // v ∈ K ∪ I i}),
      (Di i).adj x.1 y.1 → (ordP i x).1 < (ordP i y).1 := fun i => (hpiece_ord i).choose_spec.1
  have hordP_K : ∀ (i : Fin m) (x y : V) (hx : x ∈ K) (hy : y ∈ K),
      (ordK ⟨x, hx⟩).1 < (ordK ⟨y, hy⟩).1 →
      (ordP i ⟨x, Finset.mem_union_left _ hx⟩).1 < (ordP i ⟨y, Finset.mem_union_left _ hy⟩).1 :=
    fun i => (hpiece_ord i).choose_spec.2
  -- Slot of `v ∈ K ∪ I i` in piece `i`: number of `t ∈ K` with `ordP i t ≤ ordP i v`.
  let slotP : ∀ (i : Fin m) (v : V), v ∈ K ∪ I i → ℕ := fun i v hv =>
    (K.filter fun t => ∃ ht : t ∈ K,
      (ordP i ⟨t, Finset.mem_union_left _ ht⟩).1 ≤ (ordP i ⟨v, hv⟩).1).card
  have hslot_K : ∀ (i : Fin m) (v : V) (hv : v ∈ K),
      slotP i v (Finset.mem_union_left _ hv) = (ordK ⟨v, hv⟩).1 + 1 := by
    intro i v hv
    dsimp only [slotP]
    have heq : (K.filter fun t => ∃ ht : t ∈ K,
          (ordP i ⟨t, Finset.mem_union_left _ ht⟩).1 ≤
          (ordP i ⟨v, Finset.mem_union_left _ hv⟩).1) =
        K.filter fun t => ∃ ht : t ∈ K, (ordK ⟨t, ht⟩).1 ≤ (ordK ⟨v, hv⟩).1 := by
      ext t; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨htK, _, hle⟩
        refine ⟨htK, htK, ?_⟩
        by_contra hgt
        have := hordP_K i v t hv htK (not_le.mp hgt); omega
      · rintro ⟨htK, _, hle⟩
        refine ⟨htK, htK, ?_⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact le_of_lt (hordP_K i t v htK hv hlt)
        · have htv : t = v := congrArg Subtype.val (ordK.injective (Fin.ext heq))
          subst htv; exact le_rfl
    rw [heq]
    have hbij : (K.filter fun t => ∃ ht : t ∈ K, (ordK ⟨t, ht⟩).1 ≤ (ordK ⟨v, hv⟩).1).card =
        (Finset.range ((ordK ⟨v, hv⟩).1 + 1)).card := by
      refine Finset.card_bij (fun t ht => (ordK ⟨t, (Finset.mem_filter.mp ht).1⟩).1)
        (fun t ht => Finset.mem_range.mpr (by
          rcases (Finset.mem_filter.mp ht).2 with ⟨_, hle⟩; omega))
        (fun t₁ ht₁ t₂ ht₂ hEq => congrArg Subtype.val (ordK.injective (Fin.ext hEq)))
        (fun r hr => by
          have hr_lt : r < K.card := lt_of_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr) |>.trans_lt (ordK ⟨v, hv⟩).2) le_rfl
          let x := ordK.symm ⟨r, hr_lt⟩
          refine ⟨x.1, Finset.mem_filter.mpr ⟨x.2, x.2, ?_⟩, ?_⟩
          · have h1 : ordK x = ⟨r, hr_lt⟩ := ordK.apply_symm_apply _
            have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            rw [show (ordK ⟨x.1, x.2⟩).1 = r from congrArg Fin.val h1]; exact h2
          · exact congrArg Fin.val (ordK.apply_symm_apply _))
    rw [hbij, Finset.card_range]
  -- Global lexicographic key on `V`.
  let key : V → ℕ × ℕ × ℕ := fun v =>
    if hvK : v ∈ K then ((ordK ⟨v, hvK⟩).1 + 1, 0, 0)
    else if hex : ∃ i : Fin m, v ∈ I i then
      let i := hex.choose
      (slotP i v (Finset.mem_union_right _ hex.choose_spec), i.1 + 1,
        (ordP i ⟨v, Finset.mem_union_right _ hex.choose_spec⟩).1)
    else (0, 0, 0)
  have hkey_piece : ∀ (i : Fin m) (v : V) (hv : v ∈ K ∪ I i),
      key v = if v ∈ K then (slotP i v hv, 0, 0)
              else (slotP i v hv, i.1 + 1, (ordP i ⟨v, hv⟩).1) := by
    intro i v hv
    dsimp only [key]
    by_cases hvK : v ∈ K
    · simp only [hvK, ↓reduceDIte, ↓reduceIte]
      have hs := hslot_K i v hvK
      rw [hs]
    · have hvI : v ∈ I i := (Finset.mem_union.mp hv).resolve_left hvK
      have hex : ∃ j : Fin m, v ∈ I j := ⟨i, hvI⟩
      have hch : hex.choose = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hI_disj _ _ hne) hex.choose_spec hvI
      simp only [hvK, ↓reduceDIte, hex, ↓reduceIte]
      generalize_proofs hp1 hp2
      subst hch; rfl
  refine isAcyclic_of_strict_key D C key fun u huC v hvC hadj => ?_
  obtain ⟨i, hui, hvi, hadji⟩ := hedge_cov u huC v hvC hadj
  have hord_lt : (ordP i ⟨u, hui⟩).1 < (ordP i ⟨v, hvi⟩).1 := hordP_arc i _ _ hadji
  have hsub : (K.filter fun t => ∃ ht : t ∈ K,
        (ordP i ⟨t, Finset.mem_union_left _ ht⟩).1 ≤ (ordP i ⟨u, hui⟩).1) ⊆
      (K.filter fun t => ∃ ht : t ∈ K,
        (ordP i ⟨t, Finset.mem_union_left _ ht⟩).1 ≤ (ordP i ⟨v, hvi⟩).1) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htK, _, hle⟩
    exact Finset.mem_filter.mpr ⟨htK, htK, le_trans hle (le_of_lt hord_lt)⟩
  have hle_slot : slotP i u hui ≤ slotP i v hvi := Finset.card_le_card hsub
  rw [hkey_piece i u hui, hkey_piece i v hvi]
  rcases lt_or_eq_of_le hle_slot with hslt | hseq
  · split_ifs <;> exact Or.inl hslt
  · have hvK : v ∉ K := by
      intro hvK
      have hv_in : v ∈ K.filter fun t => ∃ ht : t ∈ K,
          (ordP i ⟨t, Finset.mem_union_left _ ht⟩).1 ≤ (ordP i ⟨v, hvi⟩).1 :=
        Finset.mem_filter.mpr ⟨hvK, hvK, le_rfl⟩
      have hv_not : v ∉ K.filter fun t => ∃ ht : t ∈ K,
          (ordP i ⟨t, Finset.mem_union_left _ ht⟩).1 ≤ (ordP i ⟨u, hui⟩).1 := by
        intro hm; rcases Finset.mem_filter.mp hm with ⟨_, _, hle⟩; omega
      have hstrict := Finset.card_lt_card ⟨hsub, fun h => hv_not (h hv_in)⟩
      change slotP i u hui < slotP i v hvi at hstrict
      omega
    simp only [hvK, ↓reduceIte]
    split_ifs with huK
    · exact Or.inr ⟨hseq, Or.inl (by dsimp only; omega)⟩
    · exact Or.inr ⟨hseq, Or.inr ⟨rfl, hord_lt⟩⟩

/-- **Two-Vertex Cut Gluing Without Back-Path (`isAcyclic_union_of_two_cut_no_back`):**
If `A ∩ B ⊆ {x, y}`, there are no edges between `A \ B` and `B \ A`, both `A` and `B` are acyclic,
and neither `A` nor `B` has a directed path from `y` to `x`, then `A ∪ B` is acyclic! -/
theorem isAcyclic_union_of_two_cut_no_back {V : Type*} [DecidableEq V]
    (D : HoleRotation.Digraph V) {A B : Finset V} {x y : V}
    (hinter : ∀ v, v ∈ A → v ∈ B → v = x ∨ v = y)
    (hcross : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → ¬ D.undirAdj a b)
    (hA : D.IsAcyclic A) (hB : D.IsAcyclic B)
    (hnoA : ¬ Relation.TransGen (D.stepIn A) y x)
    (hnoB : ¬ Relation.TransGen (D.stepIn B) y x) :
    D.IsAcyclic (A ∪ B) := by
  let K : Finset V := A ∩ B
  let I : Fin 2 → Finset V := ![A \ B, B \ A]
  have hKU0 : K ∪ I 0 = A := by
    ext v; simp [K, I, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hKU1 : K ∪ I 1 = B := by
    ext v; simp [K, I, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  -- Build a boundary order `ordK : ↥K ≃ Fin K.card` putting `x` before `y` if both lie in `K`.
  let H_K : DATG.Core.Coverage.Digraph {v : V // v ∈ K} :=
    { adj := fun u v => u.1 = x ∧ v.1 = y ∧ x ≠ y
      loopless := fun u h => h.2.2 (h.1.symm.trans h.2.1) }
  have hHK_acyc : ∀ cyc : List {v : V // v ∈ K}, ¬ IsDirCycle H_K cyc := by
    intro cyc hcyc
    have hlen := dicycle_length_ge_two hcyc
    rcases hcyc with ⟨hne, _, hw, hlast⟩
    cases cyc with
    | nil => exact (hne rfl).elim
    | cons u rest =>
      cases rest with
      | nil => simp at hlen
      | cons v rest' =>
        have h1 := hw.1
        cases rest' with
        | nil => exact h1.2.2 (h1.1.symm.trans hlast.2.1)
        | cons w _ => exact h1.2.2 (hw.2.1.1.symm.trans h1.2.1)
  obtain ⟨ordK, hordK⟩ := exists_topological_order_of_acyclic K.card H_K (Fintype.card_coe K) hHK_acyc
  refine isAcyclic_of_piece_boundary_dag D (A ∪ B) K I ?_ (fun _ => D) ?_ ?_ ordK ?_
  · intro i j hij; fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_sdiff.mp hv1).2 (Finset.mem_sdiff.mp hv2).1
    · exact Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_sdiff.mp hv1).2 (Finset.mem_sdiff.mp hv2).1
    · exact (hij rfl).elim
  · intro u hu v hv hadj
    by_cases huA : u ∈ A
    · by_cases hvA : v ∈ A
      · exact ⟨0, hKU0.symm ▸ huA, hKU0.symm ▸ hvA, hadj⟩
      · have hvB : v ∈ B := (Finset.mem_union.mp hv).resolve_left hvA
        by_cases huB : u ∈ B
        · exact ⟨1, hKU1.symm ▸ huB, hKU1.symm ▸ hvB, hadj⟩
        · exact (hcross u huA huB v hvB hvA (Or.inl hadj)).elim
    · have huB : u ∈ B := (Finset.mem_union.mp hu).resolve_left huA
      by_cases hvB : v ∈ B
      · exact ⟨1, hKU1.symm ▸ huB, hKU1.symm ▸ hvB, hadj⟩
      · have hvA : v ∈ A := (Finset.mem_union.mp hv).resolve_right hvB
        exact (hcross v hvA hvB u huB huA (Or.inr hadj)).elim
  · intro i; fin_cases i
    · simpa [hKU0] using hA
    · simpa [hKU1] using hB
  · intro i u v hu hv htr
    have hu_eq : u = x ∨ u = y := hinter u (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2
    have hv_eq : v = x ∨ v = y := hinter v (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
    have htr' : Relation.TransGen (D.stepIn A) u v ∨ Relation.TransGen (D.stepIn B) u v := by
      fin_cases i
      · left; simpa [hKU0] using htr
      · right; simpa [hKU1] using htr
    have hne_uv : u ≠ v := by
      intro heq; subst heq
      rcases htr' with h | h; exact hA u h; exact hB u h
    rcases hu_eq with rfl | rfl <;> rcases hv_eq with rfl | rfl
    · exact (hne_uv rfl).elim
    · exact hordK ⟨u, hu⟩ ⟨v, hv⟩ ⟨rfl, rfl, hne_uv⟩
    · exfalso; rcases htr' with h | h; exact hnoA h; exact hnoB h
    · exact (hne_uv rfl).elim

/-- **Edge-Cut Reachability Preservation (`transGen_union_of_edge_cut`):**
If `A ∩ B ⊆ {x, y}` with no edges between `A \ B` and `B \ A`, `D.IsAcyclic B`, and whenever
both `x, y ∈ A ∩ B` we have `D.adj x y`, then attaching `B` to `A` adds **NO** new directed
reachability relations between vertices of `A`! -/
theorem transGen_union_of_edge_cut {V : Type*} [DecidableEq V]
    (D : HoleRotation.Digraph V) {A B : Finset V} {x y : V}
    (hinter : ∀ v, v ∈ A → v ∈ B → v = x ∨ v = y)
    (hcross : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → ¬ D.undirAdj a b)
    (hB : D.IsAcyclic B)
    (hedge : x ∈ A ∩ B → y ∈ A ∩ B → D.adj x y) :
    ∀ p ∈ A, ∀ q ∈ A,
      Relation.TransGen (D.stepIn (A ∪ B)) p q ↔ Relation.TransGen (D.stepIn A) p q := by
  intro p hp q hq
  constructor
  · intro htr
    obtain ⟨k, f, hk_pos, hf0, hfk, hstep⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
    suffices ∀ (d : ℕ) (a : ℕ), a + d ≤ k → 0 < d → f a ∈ A → f (a + d) ∈ A →
        Relation.TransGen (D.stepIn A) (f a) (f (a + d)) by
      have h := this k 0 (by omega) hk_pos (hf0.symm ▸ hp) (by simpa [hfk] using hq)
      simpa [hf0, hfk] using h
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a had hd hfa hfb
      by_cases h1 : d = 1
      · subst h1
        exact Relation.TransGen.single ⟨hfa, hfb, (hstep a (by omega)).2.2⟩
      · by_cases hexA : ∃ t, a < t ∧ t < a + d ∧ f t ∈ A
        · obtain ⟨t, hat, htd, hft⟩ := hexA
          have hleft := ih (t - a) (by omega) a (by omega) (by omega) hfa
            (by simpa [show a + (t - a) = t by omega] using hft)
          have hright := ih (a + d - t) (by omega) t (by omega) (by omega) hft
            (by simpa [show t + (a + d - t) = a + d by omega] using hfb)
          have hleft' : Relation.TransGen (D.stepIn A) (f a) (f t) := by
            convert hleft using 2; omega
          have hright' : Relation.TransGen (D.stepIn A) (f t) (f (a + d)) := by
            convert hright using 2; omega
          exact Relation.TransGen.trans hleft' hright'
        · push Not at hexA
          -- Every intermediate vertex `f t` (`a < t < a + d`) lies in `B \ A`.
          have hmidB : ∀ t, a < t → t < a + d → f t ∈ B ∧ f t ∉ A := fun t hat htd => by
            have hntA := hexA t hat htd
            have hmem := (hstep t (by omega)).1
            exact ⟨(Finset.mem_union.mp hmem).resolve_left hntA, hntA⟩
          have hfaB : f a ∈ B := by
            by_contra hnaB
            have h1B := hmidB (a + 1) (by omega) (by omega)
            exact hcross _ hfa hnaB _ h1B.1 h1B.2 (Or.inl (hstep a (by omega)).2.2)
          have hfbB : f (a + d) ∈ B := by
            by_contra hnbB
            have h1B := hmidB (a + d - 1) (by omega) (by omega)
            have hs := hstep (a + d - 1) (by omega)
            rw [show a + d - 1 + 1 = a + d by omega] at hs
            exact hcross _ hfb hnbB _ h1B.1 h1B.2 (Or.inr hs.2.2)
          -- The entire subpath from `a` to `a + d` stays in `B`!
          have htrB : Relation.TransGen (D.stepIn B) (f a) (f (a + d)) := by
            refine (HoleRotation.Digraph.transGen_iff_exists_walk).mpr
              ⟨d, fun i => f (a + i), hd, by simp, rfl, fun i hi => ?_⟩
            have hs := hstep (a + i) (by omega)
            have h1m : f (a + i) ∈ B := by
              by_cases hi0 : i = 0
              · subst hi0; simpa using hfaB
              · exact (hmidB (a + i) (by omega) (by omega)).1
            have h2m : f (a + (i + 1)) ∈ B := by
              by_cases hil : i + 1 = d
              · rw [hil]; exact hfbB
              · exact (hmidB (a + (i + 1)) (by omega) (by omega)).1
            exact ⟨h1m, h2m, by simpa [Nat.add_assoc] using hs.2.2⟩
          have hfa_xy : f a = x ∨ f a = y := hinter _ hfa hfaB
          have hfb_xy : f (a + d) = x ∨ f (a + d) = y := hinter _ hfb hfbB
          rcases hfa_xy with haX | haY <;> rcases hfb_xy with hbX | hbY
          · exfalso; exact hB x (by rwa [haX, hbX] at htrB)
          · have hxAB : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨haX ▸ hfa, haX ▸ hfaB⟩
            have hyAB : y ∈ A ∩ B := Finset.mem_inter.mpr ⟨hbY ▸ hfb, hbY ▸ hfbB⟩
            exact Relation.TransGen.single ⟨hfa, hfb, by rw [haX, hbY]; exact hedge hxAB hyAB⟩
          · exfalso
            have hxAB : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hbX ▸ hfb, hbX ▸ hfbB⟩
            have hyAB : y ∈ A ∩ B := Finset.mem_inter.mpr ⟨haY ▸ hfa, haY ▸ hfaB⟩
            have hxyB : D.stepIn B x y := ⟨(Finset.mem_inter.mp hxAB).2, (Finset.mem_inter.mp hyAB).2, hedge hxAB hyAB⟩
            rw [haY, hbX] at htrB
            exact hB y (Relation.TransGen.tail htrB hxyB)
          · exfalso; exact hB y (by rwa [haY, hbY] at htrB)
  · intro htr
    clear hp hq
    induction htr with
    | single h =>
      exact Relation.TransGen.single ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩
    | tail _ h ih =>
      exact Relation.TransGen.tail ih ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩

/-- Rank bijection `Fin 3 ≃ Fin 3` induced by any function `f : Fin 3 → ℕ` (ordering strictly
by `<` whenever `f` is injective). -/
noncomputable def rankFin3 (f : Fin 3 → ℕ) : Fin 3 ≃ Fin 3 :=
  let G : DATG.Core.Coverage.Digraph (Fin 3) :=
    { adj := fun x y => f x < f y
      loopless := fun x h => lt_irrefl _ h }
  (exists_topological_order_of_acyclic 3 G (Fintype.card_fin 3) (by
    intro cyc ⟨hne, _, hw, hlast⟩
    have hle : ∀ {l : List (Fin 3)} (hl : l ≠ []), IsDirWalk G l → f (l.head hl) ≤ f (l.getLast hl) := by
      intro l; induction l with
      | nil => intro hl; exact (hl rfl).elim
      | cons a t ih =>
        intro _ hwl; cases t with
        | nil => exact le_rfl
        | cons b rest =>
          have h2 := ih (List.cons_ne_nil b rest) hwl.2
          simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b rest)] at h2 ⊢
          exact le_trans (le_of_lt hwl.1) h2
    exact not_lt_of_ge (hle hne hw) hlast)).choose

lemma rankFin3_lt_iff (f : Fin 3 → ℕ) (hf : Function.Injective f) (p q : Fin 3) :
    (rankFin3 f p).1 < (rankFin3 f q).1 ↔ f p < f q := by
  have hspec := (exists_topological_order_of_acyclic 3
    ({ adj := fun x y : Fin 3 => f x < f y, loopless := fun _ => lt_irrefl _ } :
      DATG.Core.Coverage.Digraph (Fin 3)) (Fintype.card_fin 3) (by
      intro cyc ⟨hne, _, hw, hlast⟩
      have hle : ∀ {l : List (Fin 3)} (hl : l ≠ []),
          IsDirWalk ({ adj := fun x y : Fin 3 => f x < f y, loopless := fun _ => lt_irrefl _ } :
            DATG.Core.Coverage.Digraph (Fin 3)) l → f (l.head hl) ≤ f (l.getLast hl) := by
        intro l; induction l with
        | nil => intro hl; exact (hl rfl).elim
        | cons a t ih =>
          intro _ hwl; cases t with
          | nil => exact le_rfl
          | cons b rest =>
            have h2 := ih (List.cons_ne_nil b rest) hwl.2
            simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b rest)] at h2 ⊢
            exact le_trans (le_of_lt hwl.1) h2
      exact not_lt_of_ge (hle hne hw) hlast)).choose_spec
  constructor
  · intro hlt
    by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
    · have := hspec q p hgt; change (rankFin3 f q).1 < (rankFin3 f p).1 at this; omega
    · have hpq : p = q := hf heq.symm; subst hpq; exact lt_irrefl _ hlt
  · intro hlt; exact hspec p q hlt

/-- Exactness predicate for a labeled triple of linear orders `rootOrd : Fin 3 → Fin 3 ≃ Fin 3`
relative to a 3-vertex tournament adjacency `adjT : Fin 3 → Fin 3 → Prop`: every tournament arc
goes forward in **exactly 2** of the 3 voters. -/
def IsExactTripleOn (adjT : Fin 3 → Fin 3 → Prop) (rootOrd : Fin 3 → Fin 3 ≃ Fin 3) : Prop :=
  ∀ p q : Fin 3, adjT p q →
    (Finset.univ.filter fun i : Fin 3 => (rootOrd i p).1 < (rootOrd i q).1).card = 2

/-- Helper: two permutations `σ₁ σ₂ : Fin 3 ≃ Fin 3` are equal iff they agree on `<`. -/
lemma fin3_equiv_eq_of_lt_iff (σ₁ σ₂ : Fin 3 ≃ Fin 3)
    (h : ∀ p q : Fin 3, (σ₁ p).1 < (σ₁ q).1 ↔ (σ₂ p).1 < (σ₂ q).1) : σ₁ = σ₂ := by
  ext p
  have hcnt : ∀ (σ : Fin 3 ≃ Fin 3) (x : Fin 3),
      (Finset.univ.filter fun y : Fin 3 => (σ y).1 < (σ x).1).card = (σ x).1 := by
    intro σ x
    have hbij : (Finset.univ.filter fun y : Fin 3 => (σ y).1 < (σ x).1).card =
        (Finset.range (σ x).1).card := by
      refine Finset.card_bij (fun y _ => (σ y).1)
        (fun y hy => Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
        (fun y₁ _ y₂ _ heq => σ.injective (Fin.ext heq))
        (fun r hr => by
          have hr3 : r < 3 := lt_trans (Finset.mem_range.mp hr) (σ x).2
          refine ⟨σ.symm ⟨r, hr3⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [Finset.mem_range.mp hr]
          · simp)
    rw [hbij, Finset.card_range]
  rw [← hcnt σ₁ p, ← hcnt σ₂ p]
  congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h y p

/-- **Classification of Exact Labeled Profiles on the Cyclic Triangle `0 → 1 → 2 → 0`:**
Any exact triple `rootOrd` on the cyclic 3-cycle agrees up to a permutation `π : Fin 3 ≃ Fin 3`
of the 3 voters with the canonical cyclic triple `ord₀ i p = (p + i) mod 3` (`markWordERank`). -/
theorem cyclic_exact_profile_perm (rootOrd : Fin 3 → Fin 3 ≃ Fin 3)
    (hex : IsExactTripleOn (fun p q : Fin 3 => (q.1 : ZMod 3) = (p.1 : ZMod 3) + 1) rootOrd) :
    ∃ π : Fin 3 ≃ Fin 3, ∀ (i p q : Fin 3),
      (rootOrd (π i) p).1 < (rootOrd (π i) q).1 ↔
      (markWordERank i (p.1 : ZMod 3)).1 < (markWordERank i (q.1 : ZMod 3)).1 := by
  -- For each arc `a → a+1` (`a : Fin 3`), there is a unique voter `d a : Fin 3` reversing it.
  have hrev_uniq : ∀ a : Fin 3, ∃! i : Fin 3,
      (rootOrd i ⟨(a.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩).1 < (rootOrd i a).1 := by
    intro a
    let b : Fin 3 := ⟨(a.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
    have hab : (b.1 : ZMod 3) = (a.1 : ZMod 3) + 1 := by fin_cases a <;> decide
    have h2 := hex a b hab
    have hne : a ≠ b := by fin_cases a <;> decide
    have hcomp : (Finset.univ.filter fun i : Fin 3 => (rootOrd i b).1 < (rootOrd i a).1) =
        (Finset.univ.filter fun i : Fin 3 => (rootOrd i a).1 < (rootOrd i b).1)ᶜ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_lt]
      have hne_o : (rootOrd i a).1 ≠ (rootOrd i b).1 := fun h => hne ((rootOrd i).injective (Fin.ext h))
      omega
    have hcard1 : (Finset.univ.filter fun i : Fin 3 => (rootOrd i b).1 < (rootOrd i a).1).card = 1 := by
      rw [hcomp, Finset.card_compl, Fintype.card_fin, h2]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
    have him : i ∈ Finset.univ.filter fun j : Fin 3 => (rootOrd j b).1 < (rootOrd j a).1 := by
      rw [hi]; exact Finset.mem_singleton_self i
    refine ⟨i, (Finset.mem_filter.mp him).2, fun j hj => ?_⟩
    have hjm : j ∈ Finset.univ.filter fun k : Fin 3 => (rootOrd k b).1 < (rootOrd k a).1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [hi, Finset.mem_singleton] at hjm; exact hjm
  -- Note: no single voter can reverse 2 or more arcs of a cyclic 3-cycle!
  have hno_two : ∀ (i : Fin 3) (a b : Fin 3), a ≠ b →
      (rootOrd i ⟨(a.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩).1 < (rootOrd i a).1 →
      ¬ ((rootOrd i ⟨(b.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩).1 < (rootOrd i b).1) := by
    intro i a b hab h1 h2
    -- If voter `i` reverses 2 arcs, let `c` be the third vertex; then `rootOrd i` has a 3-cycle or
    -- Wait: reversing 2 arcs of a 3-cycle IS a transitive order! Wait: check total reversals!
    -- Total reversals across the 3 arcs is 3 (1 each). Every linear order reverses at least 1 arc of
    -- the cyclic 3-cycle! By pigeonhole, each of the 3 voters reverses EXACTLY 1 arc!
    exfalso
    have hsum_rev : ∀ j : Fin 3,
        1 ≤ (Finset.univ.filter fun x : Fin 3 =>
          (rootOrd j ⟨(x.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩).1 < (rootOrd j x).1).card := by
      intro j
      refine Finset.card_pos.mpr ?_
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      have h01 : (rootOrd j 0).1 < (rootOrd j 1).1 := by
        have h := hemp (x := (0 : Fin 3)) (Finset.mem_univ _); dsimp at h
        have hne : (rootOrd j 0).1 ≠ (rootOrd j 1).1 := fun e => by
          exact absurd ((rootOrd j).injective (Fin.ext e)) (by decide)
        omega
      have h12 : (rootOrd j 1).1 < (rootOrd j 2).1 := by
        have h := hemp (x := (1 : Fin 3)) (Finset.mem_univ _); dsimp at h
        have hne : (rootOrd j 1).1 ≠ (rootOrd j 2).1 := fun e => by
          exact absurd ((rootOrd j).injective (Fin.ext e)) (by decide)
        omega
      have h20 : (rootOrd j 2).1 < (rootOrd j 0).1 := by
        have h := hemp (x := (2 : Fin 3)) (Finset.mem_univ _); dsimp at h
        have hne : (rootOrd j 2).1 ≠ (rootOrd j 0).1 := fun e => by
          exact absurd ((rootOrd j).injective (Fin.ext e)) (by decide)
        omega
      omega
    have htot : (∑ j : Fin 3, (Finset.univ.filter fun x : Fin 3 =>
        (rootOrd j ⟨(x.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩).1 < (rootOrd j x).1).card) = 3 := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have heach : ∀ x : Fin 3, (∑ j : Fin 3,
          if (rootOrd j ⟨(x.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩).1 < (rootOrd j x).1 then 1 else 0) = 1 := by
        intro x
        rw [← Finset.card_filter]
        obtain ⟨j₀, hj₀, hj₀u⟩ := hrev_uniq x
        have hset : (Finset.univ.filter fun j : Fin 3 =>
            (rootOrd j ⟨(x.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩).1 < (rootOrd j x).1) = {j₀} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨hj₀u j, fun h => h ▸ hj₀⟩
        rw [hset, Finset.card_singleton]
      calc ∑ x : Fin 3, ∑ j : Fin 3,
              (if (rootOrd j ⟨(x.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩).1 < (rootOrd j x).1 then 1 else 0)
          = ∑ _x : Fin 3, (1 : ℕ) := Finset.sum_congr rfl fun x _ => heach x
        _ = 3 := by simp
    have hge2 : 2 ≤ (Finset.univ.filter fun x : Fin 3 =>
        (rootOrd i ⟨(x.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩).1 < (rootOrd i x).1).card := by
      calc 2 = ({a, b} : Finset (Fin 3)).card := (Finset.card_pair hab).symm
        _ ≤ _ := Finset.card_le_card fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    have hsum_ge : 4 ≤ ∑ j : Fin 3, (Finset.univ.filter fun x : Fin 3 =>
        (rootOrd j ⟨(x.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩).1 < (rootOrd j x).1).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : 2 ≤ ∑ j ∈ Finset.univ.erase i, (Finset.univ.filter fun x : Fin 3 =>
          (rootOrd j ⟨(x.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩).1 < (rootOrd j x).1).card := by
        calc 2 = ∑ _j ∈ Finset.univ.erase i, 1 := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
          _ ≤ _ := Finset.sum_le_sum fun j _ => hsum_rev j
      omega
    omega
  -- Map voter `i` (where `markWordERank i` reverses arc `a_i → a_i + 1` with `a_i = (2 - i) % 3`)
  -- to the unique voter `(hrev_uniq a_i).choose`!
  let revArc : Fin 3 → Fin 3 := fun i => ⟨(2 + 3 - i.1) % 3, Nat.mod_lt _ (by decide)⟩
  let toF : Fin 3 → Fin 3 := fun i => (hrev_uniq (revArc i)).choose
  have htoF_inj : Function.Injective toF := by
    intro i₁ i₂ heq
    by_contra hne
    have hra : revArc i₁ ≠ revArc i₂ := by
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all [revArc]
    have h1 := (hrev_uniq (revArc i₁)).choose_spec.1
    have h2 := (hrev_uniq (revArc i₂)).choose_spec.1
    rw [show (hrev_uniq (revArc i₁)).choose = toF i₁ from rfl] at h1
    rw [show (hrev_uniq (revArc i₂)).choose = toF i₂ from rfl, ← heq] at h2
    exact hno_two (toF i₁) (revArc i₁) (revArc i₂) hra h1 h2
  let π : Fin 3 ≃ Fin 3 := Equiv.ofBijective toF (Finite.injective_iff_bijective.mp htoF_inj)
  refine ⟨π, fun i p q => ?_⟩
  -- For voter `π i`, its unique reversed cyclic arc is `revArc i`!
  have hrev_i : (rootOrd (π i) ⟨((revArc i).1 + 1) % 3, Nat.mod_lt _ (by decide)⟩).1 <
      (rootOrd (π i) (revArc i)).1 := (hrev_uniq (revArc i)).choose_spec.1
  have hfwd_i : ∀ a : Fin 3, a ≠ revArc i →
      (rootOrd (π i) a).1 < (rootOrd (π i) ⟨(a.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩).1 := by
    intro a hne
    have hnot := hno_two (π i) (revArc i) a hne.symm hrev_i
    have hneq_ab : a ≠ ⟨(a.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by fin_cases a <;> decide
    have hne_o : (rootOrd (π i) a).1 ≠
        (rootOrd (π i) ⟨(a.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩).1 :=
      fun h => hneq_ab ((rootOrd (π i)).injective (Fin.ext h))
    omega
  rw [markWordERank_lt_iff_chain i p q]
  rcases fin3_cases i with rfl | rfl | rfl
  · -- `i = 0`, `revArc 0 = 2`, so `0 < 1 < 2`.
    have h01 := hfwd_i 0 (by decide)
    have h12 := hfwd_i 1 (by decide)
    exact fin3_lt_iff_of_chain (fun x => (rootOrd (π 0) x).1) 0 1 2 (by decide) (by decide) (by decide) h01 h12 p q
  · -- `i = 1`, `revArc 1 = 1`, so `2 < 0 < 1`.
    have h20 := hfwd_i 2 (by decide)
    have h01 := hfwd_i 0 (by decide)
    exact fin3_lt_iff_of_chain (fun x => (rootOrd (π 1) x).1) 2 0 1 (by decide) (by decide) (by decide) h20 h01 p q
  · -- `i = 2`, `revArc 2 = 0`, so `1 < 2 < 0`.
    have h12 := hfwd_i 1 (by decide)
    have h20 := hfwd_i 2 (by decide)
    exact fin3_lt_iff_of_chain (fun x => (rootOrd (π 2) x).1) 1 2 0 (by decide) (by decide) (by decide) h12 h20 p q

/-- **Classification of Exact Labeled Profiles on the Transitive Triangle `0 → 1 → 2, 0 → 2`:**
For EVERY exact labeled triple `rootOrd` on the transitive tournament `p.1 < q.1`, there exists a
corner `tCorner : Fin 3` (independent of `j`!) such that for EVERY `j : ZMod 3`, there exists a
voter permutation `π : Fin 3 ≃ Fin 3` matching `rootOrd (π i)` to `transProfileLt tCorner j i`! -/
theorem transitive_exact_profile_perm (rootOrd : Fin 3 → Fin 3 ≃ Fin 3)
    (hex : IsExactTripleOn (fun p q : Fin 3 => p.1 < q.1) rootOrd) :
    ∃ tCorner : Fin 3, ∀ j : ZMod 3, ∃ π : Fin 3 ≃ Fin 3, ∀ (i p q : Fin 3),
      (rootOrd (π i) p).1 < (rootOrd (π i) q).1 ↔ transProfileLt tCorner j i p q := by
  -- Helper: unique voter reversing an arc `p < q`.
  have hrev_uniq : ∀ p q : Fin 3, p.1 < q.1 →
      ∃! i : Fin 3, (rootOrd i q).1 < (rootOrd i p).1 := by
    intro p q hpq
    have h2 := hex p q hpq
    have hne : p ≠ q := fun h => by rw [h] at hpq; exact lt_irrefl _ hpq
    have hcomp : (Finset.univ.filter fun i : Fin 3 => (rootOrd i q).1 < (rootOrd i p).1) =
        (Finset.univ.filter fun i : Fin 3 => (rootOrd i p).1 < (rootOrd i q).1)ᶜ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_lt]
      have hne_o : (rootOrd i p).1 ≠ (rootOrd i q).1 := fun h => hne ((rootOrd i).injective (Fin.ext h))
      omega
    have hcard1 : (Finset.univ.filter fun i : Fin 3 => (rootOrd i q).1 < (rootOrd i p).1).card = 1 := by
      rw [hcomp, Finset.card_compl, Fintype.card_fin, h2]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
    have him : i ∈ Finset.univ.filter fun k : Fin 3 => (rootOrd k q).1 < (rootOrd k p).1 := by
      rw [hi]; exact Finset.mem_singleton_self i
    refine ⟨i, (Finset.mem_filter.mp him).2, fun k hk => ?_⟩
    have hkm : k ∈ Finset.univ.filter fun m : Fin 3 => (rootOrd m q).1 < (rootOrd m p).1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    rw [hi, Finset.mem_singleton] at hkm; exact hkm
  obtain ⟨k02, hk02_rev, hk02_u⟩ := hrev_uniq 0 2 (by decide)
  obtain ⟨k01, hk01_rev, hk01_u⟩ := hrev_uniq 0 1 (by decide)
  obtain ⟨k12, hk12_rev, hk12_u⟩ := hrev_uniq 1 2 (by decide)
  have hne_o : ∀ (k p q : Fin 3), p ≠ q → (rootOrd k p).1 ≠ (rootOrd k q).1 :=
    fun k p q hne h => hne ((rootOrd k).injective (Fin.ext h))
  -- Voter `i ≠ k_pq` has `p < q`.
  have hfwd : ∀ (k p q : Fin 3), p.1 < q.1 →
      (∀ m, (rootOrd m q).1 < (rootOrd m p).1 → m = k) →
      ∀ m : Fin 3, m ≠ k → (rootOrd m p).1 < (rootOrd m q).1 := by
    intro k p q hpq hu m hm
    have hne : p ≠ q := fun h => by rw [h] at hpq; exact lt_irrefl _ hpq
    have hno := hne_o m p q hne
    by_contra hge
    exact hm (hu m (by omega))
  -- Case split on where `1` sits relative to `2 < 0` in voter `k02`:
  have hne01_k := hne_o k02 0 1 (by decide)
  have hne12_k := hne_o k02 1 2 (by decide)
  -- Helper: build bijection `Fin 3 ≃ Fin 3` from three pairwise distinct targets `v0, v1, v2`.
  have mkPerm : ∀ (v0 v1 v2 : Fin 3), v0 ≠ v1 → v1 ≠ v2 → v0 ≠ v2 →
      ∃ π : Fin 3 ≃ Fin 3, π 0 = v0 ∧ π 1 = v1 ∧ π 2 = v2 := by
    intro v0 v1 v2 h01 h12 h02
    let f : Fin 3 → Fin 3 := ![v0, v1, v2]
    have hinj : Function.Injective f := by
      intro a b hab
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
      · rfl
      · exact (h01 hab).elim
      · exact (h02 hab).elim
      · exact (h01 hab.symm).elim
      · rfl
      · exact (h12 hab).elim
      · exact (h02 hab.symm).elim
      · exact (h12 hab.symm).elim
      · rfl
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl⟩
  -- For any `tCorner` and `j`, shift voters by `i ↦ i + j`.
  have hshift_ex : ∀ (tCorner : Fin 3) (a0 a1 a2 : Fin 3), a0 ≠ a1 → a1 ≠ a2 → a0 ≠ a2 →
      (∀ p q : Fin 3, (rootOrd a0 p).1 < (rootOrd a0 q).1 ↔
        transProfileLt tCorner 0 0 p q) →
      (∀ p q : Fin 3, (rootOrd a1 p).1 < (rootOrd a1 q).1 ↔
        transProfileLt tCorner 0 1 p q) →
      (∀ p q : Fin 3, (rootOrd a2 p).1 < (rootOrd a2 q).1 ↔
        transProfileLt tCorner 0 2 p q) →
      ∀ j : ZMod 3, ∃ π : Fin 3 ≃ Fin 3, ∀ (i p q : Fin 3),
        (rootOrd (π i) p).1 < (rootOrd (π i) q).1 ↔ transProfileLt tCorner j i p q := by
    intro tCorner a0 a1 a2 h01 h12 h02 ha0 ha1 ha2 j
    obtain ⟨π0, hπ0, hπ1, hπ2⟩ := mkPerm a0 a1 a2 h01 h12 h02
    let sh : Fin 3 ≃ Fin 3 :=
      { toFun := fun i => ⟨(j + (i.1 : ZMod 3)).val, ZMod.val_lt _⟩
        invFun := fun i => ⟨((i.1 : ZMod 3) - j).val, ZMod.val_lt _⟩
        left_inv := fin3_shift_left_inv j
        right_inv := fin3_shift_right_inv j }
    refine ⟨sh.trans π0, fun i p q => ?_⟩
    rw [transProfileLt_shift tCorner j i p q, Equiv.trans_apply]
    change (rootOrd (π0 (sh i)) p).1 < (rootOrd (π0 (sh i)) q).1 ↔ transProfileLt tCorner 0 (sh i) p q
    rcases fin3_cases (sh i) with hsi | hsi | hsi <;> rw [hsi]
    · rw [hπ0]; exact ha0 p q
    · rw [hπ1]; exact ha1 p q
    · rw [hπ2]; exact ha2 p q
  by_cases h1lt2 : (rootOrd k02 1).1 < (rootOrd k02 2).1
  · -- Case A: `1 < 2 < 0` in `k02` -> `k01 = k02`, `k12 ≠ k02` -> `tCorner = 2`!
    have hk01_eq : k01 = k02 := (hk01_u k02 (by omega)).symm
    have hk12_ne : k12 ≠ k02 := fun h => by rw [h] at hk12_rev; omega
    obtain ⟨k_oth, hk_ne1, hk_ne2⟩ : ∃ k : Fin 3, k ≠ k02 ∧ k ≠ k12 := by
      rcases fin3_cases k02 with rfl | rfl | rfl <;> rcases fin3_cases k12 with rfl | rfl | rfl <;>
        first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ |
          exact ⟨2, by decide, by decide⟩
    refine ⟨2, hshift_ex 2 k_oth k12 k02 hk_ne2 hk12_ne hk_ne1 ?_ ?_ ?_⟩
    · have h01 := hfwd k01 0 1 (by decide) hk01_u k_oth (hk01_eq ▸ hk_ne1)
      have h12 := hfwd k12 1 2 (by decide) hk12_u k_oth hk_ne2
      intro p q; rw [transProfileLt_zero_iff_chain]
      exact fin3_lt_iff_of_chain (fun x => (rootOrd k_oth x).1) 0 1 2 (by decide) (by decide) (by decide) h01 h12 p q
    · have h02 := hfwd k02 0 2 (by decide) hk02_u k12 hk12_ne
      intro p q; rw [transProfileLt_zero_iff_chain]
      exact fin3_lt_iff_of_chain (fun x => (rootOrd k12 x).1) 0 2 1 (by decide) (by decide) (by decide) h02 hk12_rev p q
    · intro p q; rw [transProfileLt_zero_iff_chain]
      exact fin3_lt_iff_of_chain (fun x => (rootOrd k02 x).1) 1 2 0 (by decide) (by decide) (by decide) h1lt2 hk02_rev p q
  · by_cases h1lt0 : (rootOrd k02 1).1 < (rootOrd k02 0).1
    · -- Case B: `2 < 1 < 0` in `k02` -> `k01 = k02`, `k12 = k02` -> `tCorner = 1`!
      have hk01_eq : k01 = k02 := (hk01_u k02 h1lt0).symm
      have hk12_eq : k12 = k02 := (hk12_u k02 (by omega)).symm
      obtain ⟨k_a, k_b, hab, ha_ne, hb_ne⟩ : ∃ a b : Fin 3, a ≠ b ∧ a ≠ k02 ∧ b ≠ k02 := by
        rcases fin3_cases k02 with rfl | rfl | rfl
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      refine ⟨1, hshift_ex 1 k_a k_b k02 hab hb_ne ha_ne ?_ ?_ ?_⟩
      · have h01 := hfwd k01 0 1 (by decide) hk01_u k_a (hk01_eq ▸ ha_ne)
        have h12 := hfwd k12 1 2 (by decide) hk12_u k_a (hk12_eq ▸ ha_ne)
        intro p q; rw [transProfileLt_zero_iff_chain]
        exact fin3_lt_iff_of_chain (fun x => (rootOrd k_a x).1) 0 1 2 (by decide) (by decide) (by decide) h01 h12 p q
      · have h01 := hfwd k01 0 1 (by decide) hk01_u k_b (hk01_eq ▸ hb_ne)
        have h12 := hfwd k12 1 2 (by decide) hk12_u k_b (hk12_eq ▸ hb_ne)
        intro p q; rw [transProfileLt_zero_iff_chain]
        exact fin3_lt_iff_of_chain (fun x => (rootOrd k_b x).1) 0 1 2 (by decide) (by decide) (by decide) h01 h12 p q
      · intro p q; rw [transProfileLt_zero_iff_chain]
        exact fin3_lt_iff_of_chain (fun x => (rootOrd k02 x).1) 2 1 0 (by decide) (by decide) (by decide) (by omega) h1lt0 p q
    · -- Case C: `2 < 0 < 1` in `k02` -> `k12 = k02`, `k01 ≠ k02` -> `tCorner = 0`!
      have hk12_eq : k12 = k02 := (hk12_u k02 (by omega)).symm
      have hk01_ne : k01 ≠ k02 := fun h => by rw [h] at hk01_rev; omega
      obtain ⟨k_oth, hk_ne1, hk_ne2⟩ : ∃ k : Fin 3, k ≠ k02 ∧ k ≠ k01 := by
        rcases fin3_cases k02 with rfl | rfl | rfl <;> rcases fin3_cases k01 with rfl | rfl | rfl <;>
          first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ |
            exact ⟨2, by decide, by decide⟩
      refine ⟨0, hshift_ex 0 k01 k_oth k02 hk_ne2.symm hk_ne1 hk01_ne ?_ ?_ ?_⟩
      · have h02 := hfwd k02 0 2 (by decide) hk02_u k01 hk01_ne
        intro p q; rw [transProfileLt_zero_iff_chain]
        exact fin3_lt_iff_of_chain (fun x => (rootOrd k01 x).1) 1 0 2 (by decide) (by decide) (by decide) hk01_rev h02 p q
      · have h01 := hfwd k01 0 1 (by decide) hk01_u k_oth hk_ne2
        have h12 := hfwd k12 1 2 (by decide) hk12_u k_oth (hk12_eq ▸ hk_ne1)
        intro p q; rw [transProfileLt_zero_iff_chain]
        exact fin3_lt_iff_of_chain (fun x => (rootOrd k_oth x).1) 0 1 2 (by decide) (by decide) (by decide) h01 h12 p q
      · intro p q; rw [transProfileLt_zero_iff_chain]
        exact fin3_lt_iff_of_chain (fun x => (rootOrd k02 x).1) 2 0 1 (by decide) (by decide) (by decide) hk02_rev (by omega) p q

end GluingAndProfiles

/-! ## Section 4: Planar Triangular-Shore Algebra & Rooted Marked Triangle Extensions (Theorem 6) -/

section PlanarTriShoreAndTheorem6

variable {D : Type*} [Fintype D] [DecidableEq D]

/-! ### 4A. Dual-Cut Triviality, General Cycle-Shore Containment & `TriShore` Algebra -/

/-- Forward-dart representative of an undirected edge `{d, α d}` in an oriented map `M`. -/
def fwdOfDart (M : OrientedCombMap D) (d : D) : M.FwdDarts :=
  if h : M.dir d = true then ⟨d, h⟩
  else ⟨M.α d, by rw [M.dir_α, Bool.eq_false_iff.mpr h]; rfl⟩

lemma fwdOfDart_eq_iff (M : OrientedCombMap D) (d₁ d₂ : D) :
    fwdOfDart M d₁ = fwdOfDart M d₂ ↔ d₁ = d₂ ∨ d₁ = M.α d₂ := by
  have h1 : (fwdOfDart M d₁).1 = (dartToStep M d₁).1.1 := by
    unfold fwdOfDart dartToStep; split_ifs <;> rfl
  have h2 : (fwdOfDart M d₂).1 = (dartToStep M d₂).1.1 := by
    unfold fwdOfDart dartToStep; split_ifs <;> rfl
  rw [← dartToStep_fst_eq_iff M d₁ d₂]
  constructor
  · intro h; exact Subtype.ext (by rw [← h1, ← h2, congrArg Subtype.val h])
  · intro h; exact Subtype.ext (by rw [h1, h2, congrArg Subtype.val h])

/-- In any connected simple oriented map, any face set `U` whose undirected dual cut has size `≤ 2`
is trivial (`∅` or `Finset.univ`). -/
lemma face_set_trivial_of_cut_subset_lt_three (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hS : M.IsSimpleMap)
    (U : Finset M.Face) (B : Finset M.FwdDarts) (hB : B.card ≤ 2)
    (hcut : ∀ e : M.FwdDarts,
      ((M.faceOf e.1 ∈ U ∧ M.faceOf (M.α e.1) ∉ U) ∨
       (M.faceOf e.1 ∉ U ∧ M.faceOf (M.α e.1) ∈ U)) → e ∈ B) :
    U = ∅ ∨ U = Finset.univ := by
  by_contra h
  push Not at h
  have h3 := OrientedCombMap.simple_dual_cut_card_ge_three (M := M) hconn hS h.1 h.2
  have hsub : undirCut (fun e : M.FwdDarts => (M.faceOf e.1, M.faceOf (M.α e.1))) U ⊆ B := by
    intro e he
    exact hcut e ((mem_undirCut (U := U)).mp he)
  have hle : undirCutCard (fun e : M.FwdDarts => (M.faceOf e.1, M.faceOf (M.α e.1))) U ≤ B.card :=
    Finset.card_le_card hsub
  omega

/-- Dart-level specialization: if every dart crossing from `U` to `Uᶜ` lies on at most two
undirected edges `{d₁, α d₁}` and `{d₂, α d₂}`, then `U = ∅ ∨ U = Finset.univ`. -/
lemma face_set_trivial_of_dart_cut_le_two (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hS : M.IsSimpleMap)
    (U : Finset M.Face) (d₁ d₂ : D)
    (hcut : ∀ d : D, M.faceOf d ∈ U → M.faceOf (M.α d) ∉ U →
      d = d₁ ∨ d = M.α d₁ ∨ d = d₂ ∨ d = M.α d₂) :
    U = ∅ ∨ U = Finset.univ := by
  refine face_set_trivial_of_cut_subset_lt_three M hconn hS U
    ({fwdOfDart M d₁, fwdOfDart M d₂} : Finset M.FwdDarts) Finset.card_le_two ?_
  intro e he
  have hmem : ∀ d : D, M.faceOf d ∈ U → M.faceOf (M.α d) ∉ U →
      fwdOfDart M d ∈ ({fwdOfDart M d₁, fwdOfDart M d₂} : Finset M.FwdDarts) := by
    intro d h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton, fwdOfDart_eq_iff]
    rcases hcut d h1 h2 with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hfe : fwdOfDart M e.1 = e := by
      unfold fwdOfDart; simp [e.2]
    rw [← hfe]; exact hmem e.1 h1 h2
  · have hfe : fwdOfDart M (M.α e.1) = e := by
      unfold fwdOfDart
      have hdir : M.dir (M.α e.1) = false := by rw [M.dir_α, e.2]; rfl
      simp [hdir, M.α_invol]
    rw [← hfe]; exact hmem (M.α e.1) h2 (by rwa [M.α_invol])

/-- **Universal Cycle-Shore Containment Lemma (`shore_subset_of_cycle_shore`):**
If `S : Finset M.Face` is a dual face shore whose outward-crossing darts form a vertex-simple
`k`-cycle `cyc : Fin k → D` (`k ≥ 1`), and `U : Finset M.Face` misses at least one exterior face
adjacent to `cyc` and has NO crossing dart with both sides outside `S`, then `U ⊆ S`! -/
theorem shore_subset_of_cycle_shore (M : OrientedCombMap D) (hconn : M.numComps = 1)
    {k : ℕ} (hk : 0 < k) (cyc : Fin k → D)
    (hvert_inj : Function.Injective fun i : Fin k => M.vertOf (cyc i))
    (hchain : ∀ i : Fin k, M.vertOf (M.α (cyc i)) = M.vertOf (cyc ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩))
    (S U : Finset M.Face)
    (hcross : ∀ d : D, (M.faceOf d ∈ S ∧ M.faceOf (M.α d) ∉ S) ↔ ∃ i : Fin k, d = cyc i)
    (hmiss : ∃ i₀ : Fin k, M.faceOf (M.α (cyc i₀)) ∉ U)
    (hno_out : ∀ d : D, M.faceOf d ∉ S → M.faceOf (M.α d) ∉ S →
      (M.faceOf d ∈ U ↔ M.faceOf (M.α d) ∈ U)) :
    U ⊆ S := by
  by_contra hnsub
  have hAne : (U \ S).Nonempty := Finset.sdiff_nonempty.mpr hnsub
  obtain ⟨i₀, hi₀⟩ := hmiss
  -- Reorient `M` so all darts crossing `S → Sᶜ` are forward darts.
  let dirS : D → Bool := fun d =>
    if M.faceOf d ∈ S ∧ M.faceOf (M.α d) ∉ S then true
    else if M.faceOf d ∉ S ∧ M.faceOf (M.α d) ∈ S then false
    else M.dir d
  have hdirS_α : ∀ d : D, dirS (M.α d) = !dirS d := by
    intro d; dsimp only [dirS]; rw [M.α_invol]
    by_cases h1 : M.faceOf d ∈ S <;> by_cases h2 : M.faceOf (M.α d) ∈ S
    · simp [h1, h2, M.dir_α]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2, M.dir_α]
  let MS : OrientedCombMap D := ⟨M.toCombMap, dirS, hdirS_α⟩
  have hcyc_dir : ∀ i : Fin k, MS.dir (cyc i) = true := by
    intro i
    have hc := (hcross (cyc i)).mpr ⟨i, rfl⟩
    change dirS (cyc i) = true
    simp [dirS, hc.1, hc.2]
  let A : Finset M.Face := U \ S
  have hAc_ne : Aᶜ.Nonempty :=
    ⟨M.faceOf (M.α (cyc i₀)), Finset.mem_compl.mpr fun h => hi₀ (Finset.mem_sdiff.mp h).1⟩
  have hAc_nu : Aᶜ ≠ Finset.univ := by
    intro h; obtain ⟨f, hf⟩ := hAne
    exact Finset.mem_compl.mp (h ▸ Finset.mem_univ f) hf
  have hAc_in : MS.dualInDarts Aᶜ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
    change M.faceOf e.1 ∉ Aᶜ at h1
    change M.faceOf (M.α e.1) ∈ Aᶜ at h2
    rw [Finset.mem_compl, not_not] at h1
    rw [Finset.mem_compl] at h2
    rcases Finset.mem_sdiff.mp h1 with ⟨heU, heNS⟩
    by_cases hαS : M.faceOf (M.α e.1) ∈ S
    · have hfalse : MS.dir e.1 = false := by
        change dirS e.1 = false; simp [dirS, heNS, hαS]
      exact Bool.noConfusion (e.2.symm.trans hfalse)
    · have hαNU : M.faceOf (M.α e.1) ∉ U := fun h => h2 (Finset.mem_sdiff.mpr ⟨h, hαS⟩)
      exact hαNU ((hno_out e.1 heNS hαS).mp heU)
  have hAc_shore : MS.IsDualDicutShore Aᶜ := ⟨hAc_ne, hAc_nu, hAc_in⟩
  have hC'_dicyc : MS.IsDicycle (MS.dualOutDarts Aᶜ) :=
    MS.dual_dicut_is_dicycle hconn hAc_shore
  -- Every dart in `C' := MS.dualOutDarts Aᶜ` crosses `S → Sᶜ`, hence equals `cyc i` for some `i`.
  have hC'_sub : ∀ e ∈ MS.dualOutDarts Aᶜ, ∃ i : Fin k, e.1 = cyc i := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
    change M.faceOf e.1 ∈ Aᶜ at h1
    change M.faceOf (M.α e.1) ∉ Aᶜ at h2
    rw [Finset.mem_compl] at h1
    rw [Finset.mem_compl, not_not] at h2
    rcases Finset.mem_sdiff.mp h2 with ⟨hαU, hαNS⟩
    have heS : M.faceOf e.1 ∈ S := by
      by_contra heNS
      have heNU : M.faceOf e.1 ∉ U := fun h => h1 (Finset.mem_sdiff.mpr ⟨h, heNS⟩)
      exact heNU ((hno_out e.1 heNS hαNS).mpr hαU)
    exact (hcross e.1).mp ⟨heS, hαNS⟩
  -- Since `C'` is a nonempty dicycle inside the vertex-simple cycle `cyc`, `C'` contains ALL `cyc i`!
  obtain ⟨e₁, he₁⟩ := hC'_dicyc.1
  obtain ⟨i₁, hi₁⟩ := hC'_sub e₁ he₁
  have hall : ∀ m : ℕ, (⟨cyc ⟨(i₁.1 + m) % k, Nat.mod_lt _ hk⟩,
      hcyc_dir _⟩ : MS.FwdDarts) ∈ MS.dualOutDarts Aᶜ := by
    intro m
    induction m with
    | zero =>
      have hidx : (⟨(i₁.1 + 0) % k, Nat.mod_lt _ hk⟩ : Fin k) = i₁ := by
        ext; simp [Nat.mod_eq_of_lt i₁.2]
      have heq : (⟨cyc ⟨(i₁.1 + 0) % k, Nat.mod_lt _ hk⟩, hcyc_dir _⟩ : MS.FwdDarts) = e₁ := by
        apply Subtype.ext; exact (congrArg cyc hidx).trans hi₁.symm
      rwa [heq]
    | succ m ih =>
      let j : Fin k := ⟨(i₁.1 + m) % k, Nat.mod_lt _ hk⟩
      let ej : MS.FwdDarts := ⟨cyc j, hcyc_dir j⟩
      let v : M.Vertex := MS.tgt ej
      have hin : 0 < MS.inDegC (MS.dualOutDarts Aᶜ) v :=
        Finset.card_pos.mpr ⟨ej, Finset.mem_filter.mpr ⟨ih, rfl⟩⟩
      have hout : 0 < MS.outDegC (MS.dualOutDarts Aᶜ) v := by rw [hC'_dicyc.2 v]; exact hin
      obtain ⟨e', he'⟩ := Finset.card_pos.mp hout
      rcases Finset.mem_filter.mp he' with ⟨he'C, he'src⟩
      obtain ⟨j', hj'⟩ := hC'_sub e' he'C
      have hv_eq : M.vertOf (cyc j') = M.vertOf (cyc ⟨(j.1 + 1) % k, Nat.mod_lt _ hk⟩) := by
        calc M.vertOf (cyc j') = MS.src e' := by rw [← hj']; rfl
          _ = v := he'src
          _ = M.vertOf (M.α (cyc j)) := rfl
          _ = M.vertOf (cyc ⟨(j.1 + 1) % k, Nat.mod_lt _ hk⟩) := hchain j
      have hj'_eq : j' = ⟨(j.1 + 1) % k, Nat.mod_lt _ hk⟩ := hvert_inj hv_eq
      have hmod : (j.1 + 1) % k = (i₁.1 + (m + 1)) % k := by
        dsimp only [j]
        rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hfin : (⟨(i₁.1 + (m + 1)) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨(j.1 + 1) % k, Nat.mod_lt _ hk⟩ :=
        Fin.ext hmod.symm
      have heq : (⟨cyc ⟨(i₁.1 + (m + 1)) % k, Nat.mod_lt _ hk⟩, hcyc_dir _⟩ : MS.FwdDarts) = e' := by
        apply Subtype.ext; exact (congrArg cyc hfin).trans (hj'_eq ▸ hj'.symm)
      rwa [heq]
  -- Pick `m` landing on `i₀`!
  let m₀ : ℕ := (i₀.1 + k - i₁.1) % k
  have hidx0 : (⟨(i₁.1 + m₀) % k, Nat.mod_lt _ hk⟩ : Fin k) = i₀ := by
    ext; dsimp only [m₀]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i₁.1 + (i₀.1 + k - i₁.1) = i₀.1 + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
  have he₀_mem : (⟨cyc i₀, hcyc_dir i₀⟩ : MS.FwdDarts) ∈ MS.dualOutDarts Aᶜ := by
    have h := hall m₀
    convert h using 2; exact congrArg cyc hidx0.symm
  have hα_in_A : M.faceOf (M.α (cyc i₀)) ∈ A := by
    have h := (Finset.mem_filter.mp he₀_mem).2.2
    change M.faceOf (M.α (cyc i₀)) ∉ Aᶜ at h
    exact (Finset.mem_compl.not.mp h) |> not_not.mp
  exact hi₀ (Finset.mem_sdiff.mp hα_in_A).1

/-- A **Planar Triangular Shore (`TriShore M a b c`)**: a proper nonempty dual face shore `faces`
inside `M` whose crossing darts form a vertex-simple 3-cycle on the pairwise distinct triangle
`{a, b, c}`. Completely symmetric in `(a, b, c)`! -/
structure TriShore (M : CombMap D) (a b c : M.Vertex) where
  hab : a ≠ b
  hbc : b ≠ c
  hca : c ≠ a
  cyc : Fin 3 → D
  hvert_mem : ∀ i : Fin 3, M.vertOf (cyc i) ∈ ({a, b, c} : Finset M.Vertex)
  hvert_inj : Function.Injective fun i : Fin 3 => M.vertOf (cyc i)
  hchain : ∀ i : Fin 3, M.vertOf (M.α (cyc i)) = M.vertOf (cyc ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩)
  faces : Finset M.Face
  hne : faces.Nonempty
  hnu : faces ≠ Finset.univ
  hcross : ∀ d : D, (M.faceOf d ∈ faces ∧ M.faceOf (M.α d) ∉ faces) ↔ ∃ i : Fin 3, d = cyc i

namespace TriShore

variable {M : CombMap D} {a b c : M.Vertex}

/-- Complementary triangular shore `T.compl` on the SAME three vertices `{a, b, c}`! -/
noncomputable def compl (T : TriShore M a b c) : TriShore M a b c where
  hab := T.hab
  hbc := T.hbc
  hca := T.hca
  cyc := fun i => match i with
    | ⟨0, _⟩ => M.α (T.cyc 2)
    | ⟨1, _⟩ => M.α (T.cyc 1)
    | ⟨2, _⟩ => M.α (T.cyc 0)
  hvert_mem := fun i => by
    rcases fin3_cases i with rfl | rfl | rfl
    · simpa [T.hchain 2] using T.hvert_mem 0
    · simpa [T.hchain 1] using T.hvert_mem 2
    · simpa [T.hchain 0] using T.hvert_mem 1
  hvert_inj := fun i j hij => by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    · rfl
    · exfalso; dsimp only at hij; rw [T.hchain 2, T.hchain 1] at hij
      exact absurd (T.hvert_inj hij) (by decide)
    · exfalso; dsimp only at hij; rw [T.hchain 2, T.hchain 0] at hij
      exact absurd (T.hvert_inj hij) (by decide)
    · exfalso; dsimp only at hij; rw [T.hchain 1, T.hchain 2] at hij
      exact absurd (T.hvert_inj hij) (by decide)
    · rfl
    · exfalso; dsimp only at hij; rw [T.hchain 1, T.hchain 0] at hij
      exact absurd (T.hvert_inj hij) (by decide)
    · exfalso; dsimp only at hij; rw [T.hchain 0, T.hchain 2] at hij
      exact absurd (T.hvert_inj hij) (by decide)
    · exfalso; dsimp only at hij; rw [T.hchain 0, T.hchain 1] at hij
      exact absurd (T.hvert_inj hij) (by decide)
    · rfl
  hchain := fun i => by
    rcases fin3_cases i with rfl | rfl | rfl
    · change M.vertOf (M.α (M.α (T.cyc 2))) = M.vertOf (M.α (T.cyc 1))
      rw [M.α_invol, T.hchain 1]; rfl
    · change M.vertOf (M.α (M.α (T.cyc 1))) = M.vertOf (M.α (T.cyc 0))
      rw [M.α_invol, T.hchain 0]; rfl
    · change M.vertOf (M.α (M.α (T.cyc 0))) = M.vertOf (M.α (T.cyc 2))
      rw [M.α_invol, T.hchain 2]; rfl
  faces := T.facesᶜ
  hne := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
    exact T.hnu h
  hnu := by
    intro h; obtain ⟨f, hf⟩ := T.hne
    exact Finset.mem_compl.mp (h ▸ Finset.mem_univ f) hf
  hcross := fun d => by
    simp only [Finset.mem_compl, not_not]
    rw [and_comm]
    have h := T.hcross (M.α d)
    rw [M.α_invol] at h
    rw [h]
    constructor
    · rintro ⟨i, hi⟩
      have hd : d = M.α (T.cyc i) := by rw [← hi, M.α_invol]
      rcases fin3_cases i with rfl | rfl | rfl
      · exact ⟨2, hd⟩
      · exact ⟨1, hd⟩
      · exact ⟨0, hd⟩
    · rintro ⟨i, hi⟩
      rcases fin3_cases i with rfl | rfl | rfl
      · exact ⟨2, by rw [hi, M.α_invol]⟩
      · exact ⟨1, by rw [hi, M.α_invol]⟩
      · exact ⟨0, by rw [hi, M.α_invol]⟩

/-- Reorder the three corners of a `TriShore` into any permutation `a', b', c'` of `{a, b, c}`. -/
def perm (T : TriShore M a b c) {a' b' c' : M.Vertex}
    (hab' : a' ≠ b') (hbc' : b' ≠ c') (hca' : c' ≠ a')
    (heq : ({a, b, c} : Finset M.Vertex) = {a', b', c'}) : TriShore M a' b' c' where
  hab := hab'
  hbc := hbc'
  hca := hca'
  cyc := T.cyc
  hvert_mem := fun i => heq ▸ T.hvert_mem i
  hvert_inj := T.hvert_inj
  hchain := T.hchain
  faces := T.faces
  hne := T.hne
  hnu := T.hnu
  hcross := T.hcross

lemma perm_faces (T : TriShore M a b c) {a' b' c' : M.Vertex}
    (hab' : a' ≠ b') (hbc' : b' ≠ c') (hca' : c' ≠ a')
    (heq : ({a, b, c} : Finset M.Vertex) = {a', b', c'}) :
    (T.perm hab' hbc' hca' heq).faces = T.faces := rfl

lemma vert_surj (T : TriShore M a b c) :
    ∀ v ∈ ({a, b, c} : Finset M.Vertex), ∃ i : Fin 3, M.vertOf (T.cyc i) = v := by
  have hsub : Finset.univ.image (fun i : Fin 3 => M.vertOf (T.cyc i)) ⊆ ({a, b, c} : Finset M.Vertex) := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact T.hvert_mem i
  have hc1 : (Finset.univ.image (fun i : Fin 3 => M.vertOf (T.cyc i))).card = 3 := by
    rw [Finset.card_image_of_injective _ T.hvert_inj, Finset.card_univ, Fintype.card_fin]
  have hc2 : ({a, b, c} : Finset M.Vertex).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [T.hab, T.hca.symm]), Finset.card_pair T.hbc]
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro v hv
  rw [← heq] at hv
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
  exact ⟨i, hi⟩

lemma bdry_endpoints (T : TriShore M a b c) (i : Fin 3) :
    M.vertOf (T.cyc i) ∈ ({a, b, c} : Finset M.Vertex) ∧
    M.vertOf (M.α (T.cyc i)) ∈ ({a, b, c} : Finset M.Vertex) ∧
    M.vertOf (T.cyc i) ≠ M.vertOf (M.α (T.cyc i)) := by
  refine ⟨T.hvert_mem i, ?_, ?_⟩
  · rw [T.hchain i]; exact T.hvert_mem _
  · rw [T.hchain i]; intro h
    have h1 := T.hvert_inj h
    rcases fin3_cases i with rfl | rfl | rfl <;> exact absurd h1 (by decide)

lemma edge_on_bdry (T : TriShore M a b c) {p q : M.Vertex}
    (hp : p ∈ ({a, b, c} : Finset M.Vertex)) (hq : q ∈ ({a, b, c} : Finset M.Vertex))
    (hpq : p ≠ q) :
    ∃ i : Fin 3,
      (M.vertOf (T.cyc i) = p ∧ M.vertOf (M.α (T.cyc i)) = q) ∨
      (M.vertOf (T.cyc i) = q ∧ M.vertOf (M.α (T.cyc i)) = p) := by
  obtain ⟨ip, hip⟩ := T.vert_surj p hp
  obtain ⟨iq, hiq⟩ := T.vert_surj q hq
  have hne : ip ≠ iq := fun h => hpq (hip.symm.trans (h ▸ hiq))
  rcases fin3_cases ip with rfl | rfl | rfl <;> rcases fin3_cases iq with rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨0, Or.inl ⟨hip, (T.hchain 0).trans hiq⟩⟩
  · exact ⟨2, Or.inr ⟨hiq, (T.hchain 2).trans hip⟩⟩
  · exact ⟨0, Or.inr ⟨hiq, (T.hchain 0).trans hip⟩⟩
  · exact (hne rfl).elim
  · exact ⟨1, Or.inl ⟨hip, (T.hchain 1).trans hiq⟩⟩
  · exact ⟨2, Or.inl ⟨hip, (T.hchain 2).trans hiq⟩⟩
  · exact ⟨1, Or.inr ⟨hiq, (T.hchain 1).trans hip⟩⟩
  · exact (hne rfl).elim

/-- Any vertex `v ∉ {a, b, c}` has all its incident faces on the same side of `T.faces`. -/
lemma fiber_inv (T : TriShore M a b c) (v : M.Vertex)
    (hv : v ∉ ({a, b, c} : Finset M.Vertex)) :
    ∀ f₁ f₂ : M.Face, FaceIncident M v f₁ → FaceIncident M v f₂ →
      (f₁ ∈ T.faces ↔ f₂ ∈ T.faces) := by
  have hstep : ∀ d : D, M.vertOf d = v → (M.faceOf d ∈ T.faces ↔ M.faceOf (M.σ d) ∈ T.faces) := by
    intro d hd
    let d' := M.σ d
    have hd'v : M.vertOf d' = v := (M.vertOf_σ d).trans hd
    rw [← M.faceOf_α_σ d]
    have hn1 : ¬ (M.faceOf d' ∈ T.faces ∧ M.faceOf (M.α d') ∉ T.faces) := by
      intro h; obtain ⟨i, hi⟩ := (T.hcross d').mp h
      exact hv (hd'v ▸ hi ▸ T.hvert_mem i)
    have hn2 : ¬ (M.faceOf (M.α d') ∈ T.faces ∧ M.faceOf d' ∉ T.faces) := by
      intro h
      have h' : M.faceOf (M.α d') ∈ T.faces ∧ M.faceOf (M.α (M.α d')) ∉ T.faces := by
        simpa [M.α_invol] using h
      obtain ⟨i, hi⟩ := (T.hcross (M.α d')).mp h'
      have hαi : M.vertOf (M.α (T.cyc i)) = v := by rw [← hi, M.α_invol]; exact hd'v
      exact hv (hαi ▸ (T.bdry_endpoints i).2.1)
    tauto
  rintro f₁ f₂ ⟨d₁, hv₁, hf₁⟩ ⟨d₂, hv₂, hf₂⟩
  have hsc : M.σ.SameCycle d₁ d₂ := orbitOf_eq_iff.mp (hv₁.trans hv₂.symm)
  obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow M.σ d₁ d₂).mp hsc
  rw [← hf₁, ← hf₂, ← hk]
  clear hf₁ hf₂ hk hsc hv₂ f₁ f₂ d₂
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hvk : M.vertOf ((M.σ ^ k) d₁) = v := by
      have : M.σ.SameCycle d₁ ((M.σ ^ k) d₁) := (sameCycle_iff_exists_nat_pow M.σ _ _).mpr ⟨k, rfl⟩
      exact (orbitOf_eq_iff.mpr this.symm).trans hv₁
    exact ih.trans (hstep _ hvk)

/-- Interior vertices of `T`: vertices outside `{a, b, c}` all of whose incident faces lie in `T.faces`. -/
noncomputable def intVerts (T : TriShore M a b c) : Finset M.Vertex :=
  Finset.univ.filter fun v =>
    v ∉ ({a, b, c} : Finset M.Vertex) ∧ ∀ f : M.Face, FaceIncident M v f → f ∈ T.faces

lemma perm_intVerts (T : TriShore M a b c) {a' b' c' : M.Vertex}
    (hab' : a' ≠ b') (hbc' : b' ≠ c') (hca' : c' ≠ a')
    (heq : ({a, b, c} : Finset M.Vertex) = {a', b', c'}) :
    (T.perm hab' hbc' hca' heq).intVerts = T.intVerts := by
  ext v
  simp only [intVerts, perm, Finset.mem_filter, Finset.mem_univ, true_and, ← heq]

lemma mem_intVerts_iff (T : TriShore M a b c) (v : M.Vertex) :
    v ∈ T.intVerts ↔ v ∉ ({a, b, c} : Finset M.Vertex) ∧
      ∃ f : M.Face, FaceIncident M v f ∧ f ∈ T.faces := by
  simp only [intVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv, hall⟩
    obtain ⟨d, hd⟩ := orbitOf_surjective M.σ v
    have hinc : FaceIncident M v (M.faceOf d) := ⟨d, hd, rfl⟩
    exact ⟨hv, M.faceOf d, hinc, hall _ hinc⟩
  · rintro ⟨hv, f₀, hinc₀, hf₀⟩
    exact ⟨hv, fun f hf => (T.fiber_inv v hv f₀ f hinc₀ hf).mp hf₀⟩

lemma mem_intVerts_all_faces (T : TriShore M a b c) {v : M.Vertex} (hv : v ∈ T.intVerts)
    {f : M.Face} (hinc : FaceIncident M v f) : f ∈ T.faces :=
  ((Finset.mem_filter.mp hv).2.2) f hinc

lemma not_mem_bdry_of_mem_intVerts (T : TriShore M a b c) {v : M.Vertex} (hv : v ∈ T.intVerts) :
    v ∉ ({a, b, c} : Finset M.Vertex) := (Finset.mem_filter.mp hv).2.1

lemma mem_compl_intVerts_iff (T : TriShore M a b c) {v : M.Vertex}
    (hv : v ∉ ({a, b, c} : Finset M.Vertex)) :
    v ∈ T.compl.intVerts ↔ v ∉ T.intVerts := by
  rw [T.compl.mem_intVerts_iff, T.mem_intVerts_iff]
  constructor
  · rintro ⟨_, f₀, hinc₀, hf₀⟩ ⟨_, f₁, hinc₁, hf₁⟩
    exact Finset.mem_compl.mp hf₀ ((T.fiber_inv v hv f₁ f₀ hinc₁ hinc₀).mp hf₁)
  · intro hnot
    obtain ⟨d, hd⟩ := orbitOf_surjective M.σ v
    have hinc : FaceIncident M v (M.faceOf d) := ⟨d, hd, rfl⟩
    refine ⟨hv, M.faceOf d, hinc, Finset.mem_compl.mpr fun hf => hnot ⟨hv, M.faceOf d, hinc, hf⟩⟩

/-- Every dart `d` has its face `M.faceOf d` incident to BOTH endpoints `vertOf d` and `vertOf (α d)`! -/
lemma faceIncident_tgt_of_dart (M : CombMap D) (d : D) :
    FaceIncident M (M.vertOf (M.α d)) (M.faceOf d) := by
  refine ⟨M.φ d, ?_, orbitOf_apply M.φ d⟩
  have hα : M.α d = M.σ (M.φ d) := by simp [CombMap.φ_apply]
  rw [hα, M.vertOf_σ]

/-- No edge of `M` crosses between `T.intVerts` and `T.compl.intVerts`! -/
lemma no_cross_edge (T : TriShore M a b c) {u v : M.Vertex}
    (hu : u ∈ T.intVerts) (hv : v ∈ T.compl.intVerts) :
    ∀ d : D, ¬ (M.vertOf d = u ∧ M.vertOf (M.α d) = v) := by
  rintro d ⟨hdu, hdv⟩
  have h1 : M.faceOf d ∈ T.faces := T.mem_intVerts_all_faces hu ⟨d, hdu, rfl⟩
  have h2 : M.faceOf d ∈ T.compl.faces :=
    T.compl.mem_intVerts_all_faces hv (hdv ▸ faceIncident_tgt_of_dart M d)
  exact Finset.mem_compl.mp h2 h1

lemma intVerts_disjoint_compl (T : TriShore M a b c) :
    Disjoint T.intVerts T.compl.intVerts :=
  Finset.disjoint_left.mpr fun _ h1 h2 =>
    (T.mem_compl_intVerts_iff (T.not_mem_bdry_of_mem_intVerts h1)).mp h2 h1

lemma mem_bdry_or_intVerts_or_compl (T : TriShore M a b c) (v : M.Vertex) :
    v ∈ ({a, b, c} : Finset M.Vertex) ∨ v ∈ T.intVerts ∨ v ∈ T.compl.intVerts := by
  by_cases hb : v ∈ ({a, b, c} : Finset M.Vertex)
  · exact Or.inl hb
  · by_cases hi : v ∈ T.intVerts
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr ((T.mem_compl_intVerts_iff hb).mpr hi))

end TriShore

/-- Construct a `TriShore M.toCombMap a b c` from any three pairwise-distinct mutually adjacent
vertices in a connected planar simple oriented combinatorial map `M`. -/
theorem exists_triShore (M : OrientedCombMap D) (hconn : M.numComps = 1)
    (hP : M.IsPlanarMap) {a b c : M.Vertex} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (d_ab d_bc d_ca : D)
    (h_ab : M.vertOf d_ab = a ∧ M.vertOf (M.α d_ab) = b)
    (h_bc : M.vertOf d_bc = b ∧ M.vertOf (M.α d_bc) = c)
    (h_ca : M.vertOf d_ca = c ∧ M.vertOf (M.α d_ca) = a) :
    Nonempty (TriShore M.toCombMap a b c) := by
  let w : List (M.FwdDarts × Bool) := [dartToStep M d_ab, dartToStep M d_bc, dartToStep M d_ca]
  have hsc : IsSimpleCircuit M.src M.tgt a w := by
    refine ⟨by simp [w], ?_, ?_, ?_⟩
    · simp only [w, IsSignedWalk, stepSrc_dartToStep, stepDst_dartToStep, h_ab.1, h_ab.2,
        h_bc.1, h_bc.2, h_ca.1, h_ca.2, and_self]
    · simp only [w, List.map_cons, List.map_nil, stepSrc_dartToStep, h_ab.1, h_bc.1, h_ca.1,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        List.nodup_nil, and_true]
      exact ⟨⟨hab, hca.symm⟩, hbc⟩
    · simp only [w, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true, dartToStep_fst_eq_iff]
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
      · intro h; exact hab (h_ab.1.symm.trans ((congrArg M.vertOf h).trans h_bc.1))
      · intro h; exact hca (h_bc.2.symm.trans ((congrArg M.vertOf h.symm).trans h_ab.1))
      · intro h; exact hca.symm (h_ab.1.symm.trans ((congrArg M.vertOf h).trans h_ca.1))
      · intro h; exact hbc (h_ab.2.symm.trans ((congrArg (fun d => M.vertOf (M.α d)) h).trans (by rw [M.α_invol]; exact h_ca.1)))
      · intro h; exact hbc (h_bc.1.symm.trans ((congrArg M.vertOf h).trans h_ca.1))
      · intro h; exact hab (h_ca.2.symm.trans ((congrArg M.vertOf h.symm).trans h_bc.1))
  obtain ⟨U, hUne, hUnu, hmf, hmt, _, _, _, _⟩ := exists_shore_of_simple_circuit M hconn hP hsc
  let cyc : Fin 3 → D := ![d_ab, d_bc, d_ca]
  refine ⟨{
    hab := hab
    hbc := hbc
    hca := hca
    cyc := cyc
    hvert_mem := fun i => by
      rcases fin3_cases i with rfl | rfl | rfl
      · simp [cyc, h_ab.1]
      · simp [cyc, h_bc.1]
      · simp [cyc, h_ca.1]
    hvert_inj := fun i j hij => by
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [cyc, h_ab.1, h_bc.1, h_ca.1, hab, hbc, hca, hab.symm, hbc.symm, hca.symm] at hij ⊢
    hchain := fun i => by
      rcases fin3_cases i with rfl | rfl | rfl
      · simp [cyc, h_ab.2, h_bc.1]
      · simp [cyc, h_bc.2, h_ca.1]
      · simp [cyc, h_ca.2, h_ab.1]
    faces := U
    hne := hUne
    hnu := hUnu
    hcross := fun d => by
      have hstep_mem : dartToStep M d ∈ w ↔ M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∉ U := by
        unfold dartToStep
        by_cases hd : M.dir d = true
        · simp only [hd, ↓reduceDIte]; exact hmf ⟨d, hd⟩
        · simp only [hd]
          have h := hmt ⟨M.α d, by rw [M.dir_α, Bool.eq_false_iff.mpr hd]; rfl⟩
          simpa [M.α_invol, and_comm] using h
      rw [← hstep_mem]
      simp only [w, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (h | h | h)
        · exact ⟨0, dartToStep_injective M h⟩
        · exact ⟨1, dartToStep_injective M h⟩
        · exact ⟨2, dartToStep_injective M h⟩
      · rintro ⟨i, rfl⟩
        rcases fin3_cases i with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
  }⟩

/-- Construct a `TriShore M.toCombMap a b c` whose interior avoids a given fourth vertex `z ∉ {a, b, c}`. -/
theorem exists_triShore_avoiding (M : OrientedCombMap D) (hconn : M.numComps = 1)
    (hP : M.IsPlanarMap) {a b c : M.Vertex} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (d_ab d_bc d_ca : D)
    (h_ab : M.vertOf d_ab = a ∧ M.vertOf (M.α d_ab) = b)
    (h_bc : M.vertOf d_bc = b ∧ M.vertOf (M.α d_bc) = c)
    (h_ca : M.vertOf d_ca = c ∧ M.vertOf (M.α d_ca) = a)
    (z : M.Vertex) (hz : z ∉ ({a, b, c} : Finset M.Vertex)) :
    ∃ T : TriShore M.toCombMap a b c, z ∉ T.intVerts := by
  obtain ⟨T⟩ := exists_triShore M hconn hP hab hbc hca d_ab d_bc d_ca h_ab h_bc h_ca
  by_cases hzi : z ∈ T.intVerts
  · exact ⟨T.compl, fun h => (T.mem_compl_intVerts_iff hz).mp h hzi⟩
  · exact ⟨T, hzi⟩

/-- **Nested-Triangle Containment (`triShore_subset_of_mem_int`):**
If `T : TriShore M a b c`, `x ∈ T.intVerts`, and `U : TriShore M a b x` avoids `c` (`c ∉ U.intVerts`),
then `U.faces ⊂ T.faces`, `U.intVerts ⊆ T.intVerts`, and `x ∉ U.intVerts`! -/
theorem triShore_subset_of_mem_int (M : OrientedCombMap D) (hconn : M.numComps = 1)
    (hS : M.IsSimpleMap) {a b c x : M.Vertex}
    (T : TriShore M.toCombMap a b c) (hx : x ∈ T.intVerts)
    (U : TriShore M.toCombMap a b x) (hcU : c ∉ U.intVerts) :
    U.faces ⊂ T.faces ∧ U.intVerts ⊆ T.intVerts := by
  have hcx : c ≠ x := fun h => T.not_mem_bdry_of_mem_intVerts hx (by simp [h])
  have hc_not_Ubdry : c ∉ ({a, b, x} : Finset M.Vertex) := by
    simp [T.hca, T.hbc.symm, hcx]
  have hc_compl : c ∈ U.compl.intVerts := (U.mem_compl_intVerts_iff hc_not_Ubdry).mpr hcU
  obtain ⟨i_c, hi_c⟩ := T.vert_surj c (by simp)
  have hsub : U.faces ⊆ T.faces := by
    refine shore_subset_of_cycle_shore M hconn (by decide) T.cyc T.hvert_inj T.hchain
      T.faces U.faces T.hcross ?_ ?_
    · -- Exterior face of `T.cyc i_c`? Better: `T.cyc ((i_c + 2) % 3)` ends at `c`!
      let ip : Fin 3 := ⟨(i_c.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
      have hip_tgt : M.vertOf (M.α (T.cyc ip)) = c := by
        rw [T.hchain ip]
        have hmod : (ip.1 + 1) % 3 = i_c.1 := by rcases fin3_cases i_c with rfl | rfl | rfl <;> decide
        simpa [show (⟨(ip.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = i_c from Fin.ext hmod] using hi_c
      refine ⟨ip, ?_⟩
      have hinc : FaceIncident M.toCombMap c (M.faceOf (M.α (T.cyc ip))) :=
        ⟨M.α (T.cyc ip), hip_tgt, rfl⟩
      exact Finset.mem_compl.mp (U.compl.mem_intVerts_all_faces hc_compl hinc)
    · -- No dart with both faces outside `T.faces` can cross `U.faces`.
      intro d hd1 hd2
      have hnot_cross : ∀ d' : D, M.faceOf d' ∉ T.faces → M.faceOf (M.α d') ∉ T.faces →
          ¬ (M.faceOf d' ∈ U.faces ∧ M.faceOf (M.α d') ∉ U.faces) := by
        intro d' h1 h2 hcr
        obtain ⟨j, rfl⟩ := (U.hcross d').mp hcr
        have hep := U.bdry_endpoints j
        -- Either one endpoint is `x ∈ T.intVerts` (impossible since `faceOf d' ∉ T.faces`),
        -- or both endpoints lie in `{a, b}` (impossible by simplicity since `{a, b}` crosses `T`!).
        by_cases h1x : M.vertOf (U.cyc j) = x
        · exact h1 (T.mem_intVerts_all_faces hx ⟨U.cyc j, h1x, rfl⟩)
        · by_cases h2x : M.vertOf (M.α (U.cyc j)) = x
          · exact h2 (T.mem_intVerts_all_faces hx ⟨M.α (U.cyc j), h2x, rfl⟩)
          · have h1ab : M.vertOf (U.cyc j) = a ∨ M.vertOf (U.cyc j) = b := by
              have hm := hep.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h | h; exact Or.inl h; exact Or.inr h; exact (h1x h).elim
            have h2ab : M.vertOf (M.α (U.cyc j)) = a ∨ M.vertOf (M.α (U.cyc j)) = b := by
              have hm := hep.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h | h; exact Or.inl h; exact Or.inr h; exact (h2x h).elim
            obtain ⟨i_ab, hi_ab⟩ := T.edge_on_bdry (by simp) (by simp) T.hab
            have hT_ab := (T.hcross (T.cyc i_ab)).mpr ⟨i_ab, rfl⟩
            have heq_edge : U.cyc j = T.cyc i_ab ∨ U.cyc j = M.α (T.cyc i_ab) := by
              rcases h1ab with h1a | h1b <;> rcases h2ab with h2a | h2b
              · exact (hep.2.2 (h1a.trans h2a.symm)).elim
              · rcases hi_ab with ⟨hsa, htb⟩ | ⟨hsb, hta⟩
                · exact Or.inl (hS.2 _ _ (h1a.trans hsa.symm) (h2b.trans htb.symm))
                · exact Or.inr (hS.2 _ _ (h1a.trans hta.symm) (h2b.trans (by rw [M.α_invol]; exact hsb.symm)))
              · rcases hi_ab with ⟨hsa, htb⟩ | ⟨hsb, hta⟩
                · exact Or.inr (hS.2 _ _ (h1b.trans htb.symm) (h2a.trans (by rw [M.α_invol]; exact hsa.symm)))
                · exact Or.inl (hS.2 _ _ (h1b.trans hsb.symm) (h2a.trans hta.symm))
              · exact (hep.2.2 (h1b.trans h2b.symm)).elim
            rcases heq_edge with heq | heq
            · exact h1 (heq ▸ hT_ab.1)
            · exact h2 (by rw [heq, M.α_invol]; exact hT_ab.1)
      have hn1 := hnot_cross d hd1 hd2
      have hn2 := hnot_cross (M.α d) hd2 (by rwa [M.α_invol])
      rw [M.α_invol] at hn2
      tauto
  -- Strictness: `M.faceOf (T.cyc i_c) ∈ T.faces`, and it is incident to `c`, hence `∉ U.faces`.
  have hstrict : U.faces ⊂ T.faces := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
    have hfT : M.faceOf (T.cyc i_c) ∈ T.faces := ((T.hcross (T.cyc i_c)).mpr ⟨i_c, rfl⟩).1
    have hinc : FaceIncident M.toCombMap c (M.faceOf (T.cyc i_c)) := ⟨T.cyc i_c, hi_c, rfl⟩
    exact Finset.mem_compl.mp (U.compl.mem_intVerts_all_faces hc_compl hinc) (heq ▸ hfT)
  refine ⟨hstrict, fun v hv => ?_⟩
  have hvc : v ≠ c := fun h => hcU (h ▸ hv)
  have hv_not_U : v ∉ ({a, b, x} : Finset M.Vertex) := U.not_mem_bdry_of_mem_intVerts hv
  have hv_not_T : v ∉ ({a, b, c} : Finset M.Vertex) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not_U ⊢
    exact ⟨hv_not_U.1, hv_not_U.2.1, hvc⟩
  obtain ⟨_, f, hinc, hfU⟩ := (U.mem_intVerts_iff v).mp hv
  exact (T.mem_intVerts_iff v).mpr ⟨hv_not_T, f, hinc, hsub hfU⟩

/-- **Same-Side Trichotomy (`triShore_same_side_trichotomy`):**
If `U₁ : TriShore M a b x₁` and `U₂ : TriShore M a b x₂` (`x₁ ≠ x₂`) both lie on the SAME side
of edge `d_ab` (`a—b`), i.e., `M.faceOf (M.α d_ab) ∉ U₁.faces` and `∉ U₂.faces`, then they MUST
nest: `x₂ ∈ U₁.intVerts ∨ x₁ ∈ U₂.intVerts`! -/
theorem triShore_same_side_trichotomy (M : OrientedCombMap D) (hconn : M.numComps = 1)
    (hS : M.IsSimpleMap) {a b x₁ x₂ : M.Vertex} (hxne : x₁ ≠ x₂)
    (d_ab : D) (h_ab : M.vertOf d_ab = a ∧ M.vertOf (M.α d_ab) = b)
    (U₁ : TriShore M.toCombMap a b x₁) (U₂ : TriShore M.toCombMap a b x₂)
    (hside₁ : M.faceOf (M.α d_ab) ∉ U₁.faces) (hside₂ : M.faceOf (M.α d_ab) ∉ U₂.faces) :
    x₂ ∈ U₁.intVerts ∨ x₁ ∈ U₂.intVerts := by
  -- Helper: since `d_ab` is the unique edge `a—b` and `faceOf (α d_ab) ∉ U.faces`, `faceOf d_ab ∈ U.faces`!
  have hface_in : ∀ {x : M.Vertex} (U : TriShore M.toCombMap a b x),
      M.faceOf (M.α d_ab) ∉ U.faces → M.faceOf d_ab ∈ U.faces := by
    intro x U hnot
    obtain ⟨i, hi⟩ := U.edge_on_bdry (by simp) (by simp) U.hab
    have hcr := (U.hcross (U.cyc i)).mpr ⟨i, rfl⟩
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq : U.cyc i = d_ab := hS.2 _ _ (h1.trans h_ab.1.symm) (h2.trans h_ab.2.symm)
      exact heq ▸ hcr.1
    · have heq : U.cyc i = M.α d_ab :=
        hS.2 _ _ (h1.trans h_ab.2.symm) (h2.trans (by rw [M.α_invol]; exact h_ab.1.symm))
      exact (hnot (heq ▸ hcr.1)).elim
  have hf1 : M.faceOf d_ab ∈ U₁.faces := hface_in U₁ hside₁
  have hf2 : M.faceOf d_ab ∈ U₂.faces := hface_in U₂ hside₂
  by_contra hneither
  push Not at hneither
  have hx1_nb : x₁ ∉ ({a, b, x₂} : Finset M.Vertex) := by
    simp [U₁.hca, U₁.hbc.symm, hxne]
  have hx2_nb : x₂ ∉ ({a, b, x₁} : Finset M.Vertex) := by
    simp [U₂.hca, U₂.hbc.symm, hxne.symm]
  have hx1_c : x₁ ∈ U₂.compl.intVerts := (U₂.mem_compl_intVerts_iff hx1_nb).mpr hneither.2
  have hx2_c : x₂ ∈ U₁.compl.intVerts := (U₁.mem_compl_intVerts_iff hx2_nb).mpr hneither.1
  let X : Finset M.Face := U₁.faces ∩ U₂.faces
  have htriv : X = ∅ ∨ X = Finset.univ := by
    refine face_set_trivial_of_dart_cut_le_two M hconn hS X d_ab d_ab fun d hd1 hd2 => ?_
    rcases Finset.mem_inter.mp hd1 with ⟨hd1_1, hd1_2⟩
    have hnot_both : M.faceOf (M.α d) ∉ U₁.faces ∨ M.faceOf (M.α d) ∉ U₂.faces := by
      by_contra h; push Not at h; exact hd2 (Finset.mem_inter.mpr h)
    have hedge_ab : ∀ {x y : M.Vertex} (U : TriShore M.toCombMap a b x)
        (V : TriShore M.toCombMap a b y),
        x ∈ V.compl.intVerts →
        M.faceOf d ∈ U.faces → M.faceOf d ∈ V.faces → M.faceOf (M.α d) ∉ U.faces →
        d = d_ab ∨ d = M.α d_ab := by
      intro x y U V hxVc hdu hdv hαnu
      obtain ⟨j, rfl⟩ := (U.hcross d).mp ⟨hdu, hαnu⟩
      have hep := U.bdry_endpoints j
      have h1nx : M.vertOf (U.cyc j) ≠ x := fun h =>
        Finset.mem_compl.mp (V.compl.mem_intVerts_all_faces hxVc ⟨U.cyc j, h, rfl⟩) hdv
      have h2nx : M.vertOf (M.α (U.cyc j)) ≠ x := fun h =>
        Finset.mem_compl.mp (V.compl.mem_intVerts_all_faces hxVc
          ⟨M.φ (U.cyc j), by
            have hα : M.α (U.cyc j) = M.σ (M.φ (U.cyc j)) := by simp [CombMap.φ_apply]
            exact (M.vertOf_σ (M.φ (U.cyc j))).symm.trans (hα ▸ h),
            orbitOf_apply M.φ (U.cyc j)⟩) hdv
      have h1ab : M.vertOf (U.cyc j) = a ∨ M.vertOf (U.cyc j) = b := by
        have hm := hep.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h; exact Or.inl h; exact Or.inr h; exact (h1nx h).elim
      have h2ab : M.vertOf (M.α (U.cyc j)) = a ∨ M.vertOf (M.α (U.cyc j)) = b := by
        have hm := hep.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h; exact Or.inl h; exact Or.inr h; exact (h2nx h).elim
      rcases h1ab with h1a | h1b <;> rcases h2ab with h2a | h2b
      · exact (hep.2.2 (h1a.trans h2a.symm)).elim
      · exact Or.inl (hS.2 _ _ (h1a.trans h_ab.1.symm) (h2b.trans h_ab.2.symm))
      · exact Or.inr (hS.2 _ _ (h1b.trans h_ab.2.symm) (h2a.trans (by rw [M.α_invol]; exact h_ab.1.symm)))
      · exact (hep.2.2 (h1b.trans h2b.symm)).elim
    rcases hnot_both with hα1 | hα2
    · rcases hedge_ab U₁ U₂ hx1_c hd1_1 hd1_2 hα1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hedge_ab U₂ U₁ hx2_c hd1_2 hd1_1 hα2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  rcases htriv with hemp | huniv
  · exact Finset.notMem_empty (M.faceOf d_ab) (hemp ▸ Finset.mem_inter.mpr ⟨hf1, hf2⟩)
  · have hm : M.faceOf (M.α d_ab) ∈ X := huniv ▸ Finset.mem_univ _
    exact hside₁ (Finset.mem_inter.mp hm).1

/-- **Opposite-Side Disjointness (`triShore_opposite_side_disjoint`):**
If `U₁ : TriShore M a b x₁` and `U₂ : TriShore M a b x₂` sit on OPPOSITE sides of edge `d_ab`
(`M.faceOf d_ab ∈ U₁.faces`, `M.faceOf (M.α d_ab) ∈ U₂.faces`) and BOTH miss a common face `f₀`,
then `Disjoint U₁.faces U₂.faces`! -/
theorem triShore_opposite_side_disjoint (M : OrientedCombMap D) (hconn : M.numComps = 1)
    (hS : M.IsSimpleMap) {a b x₁ x₂ : M.Vertex}
    (d_ab : D) (h_ab : M.vertOf d_ab = a ∧ M.vertOf (M.α d_ab) = b)
    (U₁ : TriShore M.toCombMap a b x₁) (U₂ : TriShore M.toCombMap a b x₂)
    (h1_in : M.faceOf d_ab ∈ U₁.faces) (h1_out : M.faceOf (M.α d_ab) ∉ U₁.faces)
    (h2_in : M.faceOf (M.α d_ab) ∈ U₂.faces) (h2_out : M.faceOf d_ab ∉ U₂.faces)
    (f₀ : M.Face) (hf1 : f₀ ∉ U₁.faces) (hf2 : f₀ ∉ U₂.faces) :
    Disjoint U₁.faces U₂.faces := by
  by_cases hxeq : x₁ = x₂
  · subst hxeq
    -- Symmetric complement `W := U₁.compl.faces ∩ U₂.compl.faces` can only be crossed by `{a x₁, b x₁}` (≤ 2 edges)!
    obtain ⟨i1, hi1⟩ := U₁.edge_on_bdry (by simp) (by simp) U₁.hca.symm
    obtain ⟨i2, hi2⟩ := U₁.edge_on_bdry (by simp) (by simp) U₁.hbc
    let W : Finset M.Face := U₁.facesᶜ ∩ U₂.facesᶜ
    have htriv : W = ∅ ∨ W = Finset.univ := by
      refine face_set_trivial_of_dart_cut_le_two M hconn hS W (U₁.cyc i1) (U₁.cyc i2) fun d hd1 hd2 => ?_
      rcases Finset.mem_inter.mp hd1 with ⟨h1c, h2c⟩
      have h1o : M.faceOf d ∉ U₁.faces := Finset.mem_compl.mp h1c
      have h2o : M.faceOf d ∉ U₂.faces := Finset.mem_compl.mp h2c
      have hα_or : M.faceOf (M.α d) ∈ U₁.faces ∨ M.faceOf (M.α d) ∈ U₂.faces := by
        by_contra h; push Not at h
        exact hd2 (Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr h.1, Finset.mem_compl.mpr h.2⟩)
      have hnot_ab : ¬ ((M.vertOf d = a ∧ M.vertOf (M.α d) = b) ∨ (M.vertOf d = b ∧ M.vertOf (M.α d) = a)) := by
        rintro (⟨hsa, htb⟩ | ⟨hsb, hta⟩)
        · have heq : d = d_ab := hS.2 _ _ (hsa.trans h_ab.1.symm) (htb.trans h_ab.2.symm)
          exact h1o (heq ▸ h1_in)
        · have heq : d = M.α d_ab :=
            hS.2 _ _ (hsb.trans h_ab.2.symm) (hta.trans (by rw [M.α_invol]; exact h_ab.1.symm))
          exact h2o (heq ▸ h2_in)
      have hmem_ax_bx : M.vertOf d ∈ ({a, b, x₁} : Finset M.Vertex) ∧
          M.vertOf (M.α d) ∈ ({a, b, x₁} : Finset M.Vertex) ∧ M.vertOf d ≠ M.vertOf (M.α d) := by
        rcases hα_or with hα1 | hα2
        · obtain ⟨j, hj⟩ := (U₁.hcross (M.α d)).mp ⟨hα1, by rwa [M.α_invol]⟩
          have hep := U₁.bdry_endpoints j
          rw [← hj, M.α_invol] at hep
          exact ⟨hep.2.1, hep.1, hep.2.2.symm⟩
        · obtain ⟨j, hj⟩ := (U₂.hcross (M.α d)).mp ⟨hα2, by rwa [M.α_invol]⟩
          have hep := U₂.bdry_endpoints j
          rw [← hj, M.α_invol] at hep
          exact ⟨hep.2.1, hep.1, hep.2.2.symm⟩
      -- Since `d` is on `{a, b, x₁}` and not on `{a, b}`, it is on `{a, x₁}` (`U₁.cyc i1`) or `{b, x₁}` (`U₁.cyc i2`)!
      have hm1 := hmem_ax_bx.1; have hm2 := hmem_ax_bx.2.1; have hne := hmem_ax_bx.2.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      have hmatch : ∀ {p q : M.Vertex} {idx : Fin 3},
          ((M.vertOf (U₁.cyc idx) = p ∧ M.vertOf (M.α (U₁.cyc idx)) = q) ∨
           (M.vertOf (U₁.cyc idx) = q ∧ M.vertOf (M.α (U₁.cyc idx)) = p)) →
          ((M.vertOf d = p ∧ M.vertOf (M.α d) = q) ∨ (M.vertOf d = q ∧ M.vertOf (M.α d) = p)) →
          d = U₁.cyc idx ∨ d = M.α (U₁.cyc idx) := by
        intro p q idx hidx hd
        rcases hidx with ⟨hp, hq⟩ | ⟨hq, hp⟩ <;> rcases hd with ⟨hdp, hdq⟩ | ⟨hdq, hdp⟩
        · exact Or.inl (hS.2 _ _ (hdp.trans hp.symm) (hdq.trans hq.symm))
        · exact Or.inr (hS.2 _ _ (hdq.trans hq.symm) (hdp.trans (by rw [M.α_invol]; exact hp.symm)))
        · exact Or.inr (hS.2 _ _ (hdp.trans hp.symm) (hdq.trans (by rw [M.α_invol]; exact hq.symm)))
        · exact Or.inl (hS.2 _ _ (hdq.trans hq.symm) (hdp.trans hp.symm))
      rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · exact (hnot_ab (Or.inl ⟨h1, h2⟩)).elim
      · rcases hmatch hi1 (Or.inl ⟨h1, h2⟩) with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · exact (hnot_ab (Or.inr ⟨h1, h2⟩)).elim
      · exact (hne (h1.trans h2.symm)).elim
      · rcases hmatch hi2 (Or.inl ⟨h1, h2⟩) with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
      · rcases hmatch hi1 (Or.inr ⟨h1, h2⟩) with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · rcases hmatch hi2 (Or.inr ⟨h1, h2⟩) with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
      · exact (hne (h1.trans h2.symm)).elim
    rcases htriv with hemp | huniv
    · exact (Finset.notMem_empty f₀ (hemp ▸ Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hf1, Finset.mem_compl.mpr hf2⟩)).elim
    · have hm := huniv ▸ Finset.mem_univ (M.faceOf d_ab)
      exact (Finset.mem_compl.mp (Finset.mem_inter.mp hm).1 h1_in).elim
  · -- `x₁ ≠ x₂`: helper for containment into complement when apex lies outside the other interior.
    have hdisj_of_compl : ∀ {y₁ y₂ : M.Vertex} (V₁ : TriShore M.toCombMap a b y₁)
        (V₂ : TriShore M.toCombMap a b y₂) (d0 : D),
        M.vertOf d0 = a ∧ M.vertOf (M.α d0) = b →
        (M.faceOf d0 ∈ V₁.faces ∧ M.faceOf (M.α d0) ∉ V₁.faces) ∨
        (M.faceOf (M.α d0) ∈ V₁.faces ∧ M.faceOf d0 ∉ V₁.faces) →
        (M.faceOf (M.α d0) ∈ V₂.faces ∧ M.faceOf d0 ∉ V₂.faces) ∨
        (M.faceOf d0 ∈ V₂.faces ∧ M.faceOf (M.α d0) ∉ V₂.faces) →
        (∃ i₀ : Fin 3, M.faceOf (M.α (V₂.compl.cyc i₀)) ∉ V₁.faces) →
        y₁ ∈ V₂.compl.intVerts → Disjoint V₁.faces V₂.faces := by
      intro y₁ y₂ V₁ V₂ d0 hd0 _ _ hmiss hy1c
      have hsub : V₁.faces ⊆ V₂.compl.faces := by
        refine shore_subset_of_cycle_shore M hconn (by decide) V₂.compl.cyc V₂.compl.hvert_inj
          V₂.compl.hchain V₂.compl.faces V₁.faces V₂.compl.hcross hmiss ?_
        intro d hd1 hd2
        have hn : ∀ d' : D, M.faceOf d' ∉ V₂.compl.faces → M.faceOf (M.α d') ∉ V₂.compl.faces →
            ¬ (M.faceOf d' ∈ V₁.faces ∧ M.faceOf (M.α d') ∉ V₁.faces) := by
          intro d' h1 h2 hcr
          obtain ⟨j, rfl⟩ := (V₁.hcross d').mp hcr
          have hep := V₁.bdry_endpoints j
          by_cases h1y : M.vertOf (V₁.cyc j) = y₁
          · exact h1 (V₂.compl.mem_intVerts_all_faces hy1c ⟨V₁.cyc j, h1y, rfl⟩)
          · by_cases h2y : M.vertOf (M.α (V₁.cyc j)) = y₁
            · exact h2 (V₂.compl.mem_intVerts_all_faces hy1c ⟨M.α (V₁.cyc j), h2y, rfl⟩)
            · -- Edge `{a, b}` crosses `V₂.compl`, so one of its faces lies in `V₂.compl.faces`!
              obtain ⟨i_ab, hi_ab⟩ := V₂.compl.edge_on_bdry (by simp) (by simp) V₂.compl.hab
              have hV2c := (V₂.compl.hcross (V₂.compl.cyc i_ab)).mpr ⟨i_ab, rfl⟩
              have h1ab : M.vertOf (V₁.cyc j) = a ∨ M.vertOf (V₁.cyc j) = b := by
                have hm := hep.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h | h | h; exact Or.inl h; exact Or.inr h; exact (h1y h).elim
              have h2ab : M.vertOf (M.α (V₁.cyc j)) = a ∨ M.vertOf (M.α (V₁.cyc j)) = b := by
                have hm := hep.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h | h | h; exact Or.inl h; exact Or.inr h; exact (h2y h).elim
              have heq_e : V₁.cyc j = V₂.compl.cyc i_ab ∨ V₁.cyc j = M.α (V₂.compl.cyc i_ab) := by
                rcases h1ab with h1a | h1b <;> rcases h2ab with h2a | h2b
                · exact (hep.2.2 (h1a.trans h2a.symm)).elim
                · rcases hi_ab with ⟨hsa, htb⟩ | ⟨hsb, hta⟩
                  · exact Or.inl (hS.2 _ _ (h1a.trans hsa.symm) (h2b.trans htb.symm))
                  · exact Or.inr (hS.2 _ _ (h1a.trans hta.symm) (h2b.trans (by rw [M.α_invol]; exact hsb.symm)))
                · rcases hi_ab with ⟨hsa, htb⟩ | ⟨hsb, hta⟩
                  · exact Or.inr (hS.2 _ _ (h1b.trans htb.symm) (h2a.trans (by rw [M.α_invol]; exact hsa.symm)))
                  · exact Or.inl (hS.2 _ _ (h1b.trans hsb.symm) (h2a.trans hta.symm))
                · exact (hep.2.2 (h1b.trans h2b.symm)).elim
              rcases heq_e with heq | heq
              · exact h1 (heq ▸ hV2c.1)
              · exact h2 (by rw [heq, M.α_invol]; exact hV2c.1)
        have hn1 := hn d hd1 hd2
        have hn2 := hn (M.α d) hd2 (by rwa [M.α_invol])
        rw [M.α_invol] at hn2
        tauto
      exact Finset.disjoint_left.mpr fun f hf1' hf2' => Finset.mem_compl.mp (hsub hf1') hf2'
    have hx1_nb : x₁ ∉ ({a, b, x₂} : Finset M.Vertex) := by simp [U₁.hca, U₁.hbc.symm, hxeq]
    have hx2_nb : x₂ ∉ ({a, b, x₁} : Finset M.Vertex) := by simp [U₂.hca, U₂.hbc.symm, Ne.symm hxeq]
    by_cases hx1c : x₁ ∈ U₂.compl.intVerts
    · obtain ⟨i₀, hi₀⟩ := (U₂.compl.hcross d_ab).mp
        ⟨Finset.mem_compl.mpr h2_out, by simp only [TriShore.compl, Finset.mem_compl, not_not]; exact h2_in⟩
      exact hdisj_of_compl U₁ U₂ d_ab h_ab (Or.inl ⟨h1_in, h1_out⟩) (Or.inl ⟨h2_in, h2_out⟩)
        ⟨i₀, hi₀ ▸ h1_out⟩ hx1c
    · by_cases hx2c : x₂ ∈ U₁.compl.intVerts
      · obtain ⟨i₀, hi₀⟩ := (U₁.compl.hcross (M.α d_ab)).mp
          ⟨Finset.mem_compl.mpr h1_out, by simp only [TriShore.compl, Finset.mem_compl, not_not, M.α_invol]; exact h1_in⟩
        exact (hdisj_of_compl U₂ U₁ d_ab h_ab (Or.inr ⟨h2_in, h2_out⟩) (Or.inr ⟨h1_in, h1_out⟩)
          ⟨i₀, by rw [← hi₀, M.α_invol]; exact h2_out⟩ hx2c).symm
      · -- Both `x₁ ∈ U₂.intVerts` and `x₂ ∈ U₁.intVerts`: then `U₁.facesᶜ ∩ U₂.facesᶜ` has ZERO crossing darts!
        have hx1_in : x₁ ∈ U₂.intVerts := not_not.mp ((U₂.mem_compl_intVerts_iff hx1_nb).not.mp hx1c)
        have hx2_in : x₂ ∈ U₁.intVerts := not_not.mp ((U₁.mem_compl_intVerts_iff hx2_nb).not.mp hx2c)
        let W : Finset M.Face := U₁.facesᶜ ∩ U₂.facesᶜ
        have htriv : W = ∅ ∨ W = Finset.univ := by
          refine face_set_trivial_of_dart_cut_le_two M hconn hS W d_ab d_ab fun d hd1 hd2 => ?_
          exfalso
          rcases Finset.mem_inter.mp hd1 with ⟨h1c, h2c⟩
          have h1o : M.faceOf d ∉ U₁.faces := Finset.mem_compl.mp h1c
          have h2o : M.faceOf d ∉ U₂.faces := Finset.mem_compl.mp h2c
          have hα_or : M.faceOf (M.α d) ∈ U₁.faces ∨ M.faceOf (M.α d) ∈ U₂.faces := by
            by_contra h; push Not at h
            exact hd2 (Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr h.1, Finset.mem_compl.mpr h.2⟩)
          have hno_cross : ∀ {y₁ y₂ : M.Vertex} (V₁ : TriShore M.toCombMap a b y₁)
              (V₂ : TriShore M.toCombMap a b y₂),
              y₁ ∈ V₂.intVerts →
              M.faceOf d ∉ V₁.faces → M.faceOf d ∉ V₂.faces → M.faceOf (M.α d) ∈ V₁.faces →
              (M.faceOf d_ab ∈ V₁.faces ∨ M.faceOf d_ab ∈ V₂.faces) →
              (M.faceOf (M.α d_ab) ∈ V₁.faces ∨ M.faceOf (M.α d_ab) ∈ V₂.faces) → False := by
            intro y₁ y₂ V₁ V₂ hy1 hdo1 hdo2 hα1 hdab1 hdab2
            obtain ⟨j, hj⟩ := (V₁.hcross (M.α d)).mp ⟨hα1, by rwa [M.α_invol]⟩
            have hep := V₁.bdry_endpoints j
            rw [← hj, M.α_invol] at hep
            by_cases h1y : M.vertOf (M.α d) = y₁
            · exact hdo2 (V₂.mem_intVerts_all_faces hy1 (h1y ▸ TriShore.faceIncident_tgt_of_dart M.toCombMap d))
            · by_cases h2y : M.vertOf d = y₁
              · exact hdo2 (V₂.mem_intVerts_all_faces hy1 ⟨d, h2y, rfl⟩)
              · have h1ab : M.vertOf (M.α d) = a ∨ M.vertOf (M.α d) = b := by
                  have hm := hep.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h | h | h; exact Or.inl h; exact Or.inr h; exact (h1y h).elim
                have h2ab : M.vertOf d = a ∨ M.vertOf d = b := by
                  have hm := hep.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h | h | h; exact Or.inl h; exact Or.inr h; exact (h2y h).elim
                rcases h2ab with h2a | h2b <;> rcases h1ab with h1a | h1b
                · exact hep.2.2 (h1a.trans h2a.symm)
                · have heq : d = d_ab := hS.2 _ _ (h2a.trans h_ab.1.symm) (h1b.trans h_ab.2.symm)
                  rcases hdab1 with h | h; exact hdo1 (heq ▸ h); exact hdo2 (heq ▸ h)
                · have heq : d = M.α d_ab :=
                    hS.2 _ _ (h2b.trans h_ab.2.symm) (h1a.trans (by rw [M.α_invol]; exact h_ab.1.symm))
                  rcases hdab2 with h | h; exact hdo1 (heq ▸ h); exact hdo2 (heq ▸ h)
                · exact hep.2.2 (h1b.trans h2b.symm)
          rcases hα_or with hα1 | hα2
          · exact hno_cross U₁ U₂ hx1_in h1o h2o hα1 (Or.inl h1_in) (Or.inr h2_in)
          · exact hno_cross U₂ U₁ hx2_in h2o h1o hα2 (Or.inr h1_in) (Or.inl h2_in)
        rcases htriv with hemp | huniv
        · exact (Finset.notMem_empty f₀ (hemp ▸ Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hf1, Finset.mem_compl.mpr hf2⟩)).elim
        · have hm := huniv ▸ Finset.mem_univ (M.faceOf d_ab)
          exact (Finset.mem_compl.mp (Finset.mem_inter.mp hm).1 h1_in).elim

/-- **Adjacent-Edges Disjointness (`triShore_adjacent_edges_disjoint`):**
If `U₁ : TriShore M a c x₁` avoids `b` (`x₁ ≠ b`, `b ∉ U₁.intVerts`) and `U₂ : TriShore M b c x₂`
avoids `a` (`x₂ ≠ a`, `a ∉ U₂.intVerts`), then `Disjoint U₁.faces U₂.faces` (even when `x₁ = x₂`!)! -/
theorem triShore_adjacent_edges_disjoint (M : OrientedCombMap D) (hconn : M.numComps = 1)
    (hS : M.IsSimpleMap) {a b c x₁ x₂ : M.Vertex} (hab : a ≠ b)
    (U₁ : TriShore M.toCombMap a c x₁) (hx1b : x₁ ≠ b) (hbU1 : b ∉ U₁.intVerts)
    (U₂ : TriShore M.toCombMap b c x₂) (hx2a : x₂ ≠ a) (haU2 : a ∉ U₂.intVerts) :
    Disjoint U₁.faces U₂.faces := by
  have hb_nb : b ∉ ({a, c, x₁} : Finset M.Vertex) := by simp [hab.symm, U₂.hab, hx1b.symm]
  have ha_nb : a ∉ ({b, c, x₂} : Finset M.Vertex) := by simp [hab, U₁.hab, hx2a.symm]
  have hb_c : b ∈ U₁.compl.intVerts := (U₁.mem_compl_intVerts_iff hb_nb).mpr hbU1
  have ha_c : a ∈ U₂.compl.intVerts := (U₂.mem_compl_intVerts_iff ha_nb).mpr haU2
  obtain ⟨i1, hi1⟩ := U₁.edge_on_bdry (by simp) (by simp) U₁.hbc
  obtain ⟨i2, hi2⟩ := U₂.edge_on_bdry (by simp) (by simp) U₂.hbc
  let X : Finset M.Face := U₁.faces ∩ U₂.faces
  have htriv : X = ∅ ∨ X = Finset.univ := by
    refine face_set_trivial_of_dart_cut_le_two M hconn hS X (U₁.cyc i1) (U₂.cyc i2) fun d hd1 hd2 => ?_
    rcases Finset.mem_inter.mp hd1 with ⟨hd1_1, hd1_2⟩
    have hnot_both : M.faceOf (M.α d) ∉ U₁.faces ∨ M.faceOf (M.α d) ∉ U₂.faces := by
      by_contra h; push Not at h; exact hd2 (Finset.mem_inter.mpr h)
    have hmatch : ∀ {p q : M.Vertex} (d0 : D),
        ((M.vertOf d0 = p ∧ M.vertOf (M.α d0) = q) ∨ (M.vertOf d0 = q ∧ M.vertOf (M.α d0) = p)) →
        ((M.vertOf d = p ∧ M.vertOf (M.α d) = q) ∨ (M.vertOf d = q ∧ M.vertOf (M.α d) = p)) →
        d = d0 ∨ d = M.α d0 := by
      intro p q d0 hd0 hd
      rcases hd0 with ⟨hp, hq⟩ | ⟨hq, hp⟩ <;> rcases hd with ⟨hdp, hdq⟩ | ⟨hdq, hdp⟩
      · exact Or.inl (hS.2 _ _ (hdp.trans hp.symm) (hdq.trans hq.symm))
      · exact Or.inr (hS.2 _ _ (hdq.trans hq.symm) (hdp.trans (by rw [M.α_invol]; exact hp.symm)))
      · exact Or.inr (hS.2 _ _ (hdp.trans hp.symm) (hdq.trans (by rw [M.α_invol]; exact hq.symm)))
      · exact Or.inl (hS.2 _ _ (hdq.trans hq.symm) (hdp.trans hp.symm))
    rcases hnot_both with hα1 | hα2
    · obtain ⟨j, rfl⟩ := (U₁.hcross d).mp ⟨hd1_1, hα1⟩
      have hep := U₁.bdry_endpoints j
      have h1na : M.vertOf (U₁.cyc j) ≠ a := fun h =>
        Finset.mem_compl.mp (U₂.compl.mem_intVerts_all_faces ha_c ⟨U₁.cyc j, h, rfl⟩) hd1_2
      have h2na : M.vertOf (M.α (U₁.cyc j)) ≠ a := fun h =>
        Finset.mem_compl.mp (U₂.compl.mem_intVerts_all_faces ha_c
          ⟨M.φ (U₁.cyc j), by
            have hα : M.α (U₁.cyc j) = M.σ (M.φ (U₁.cyc j)) := by simp [CombMap.φ_apply]
            exact (M.vertOf_σ (M.φ (U₁.cyc j))).symm.trans (hα ▸ h),
            orbitOf_apply M.φ (U₁.cyc j)⟩) hd1_2
      have h1cx : M.vertOf (U₁.cyc j) = c ∨ M.vertOf (U₁.cyc j) = x₁ := by
        have hm := hep.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h; exact (h1na h).elim; exact Or.inl h; exact Or.inr h
      have h2cx : M.vertOf (M.α (U₁.cyc j)) = c ∨ M.vertOf (M.α (U₁.cyc j)) = x₁ := by
        have hm := hep.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h; exact (h2na h).elim; exact Or.inl h; exact Or.inr h
      rcases h1cx with h1 | h1 <;> rcases h2cx with h2 | h2
      · exact (hep.2.2 (h1.trans h2.symm)).elim
      · rcases hmatch (U₁.cyc i1) hi1 (Or.inl ⟨h1, h2⟩) with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · rcases hmatch (U₁.cyc i1) hi1 (Or.inr ⟨h1, h2⟩) with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · exact (hep.2.2 (h1.trans h2.symm)).elim
    · obtain ⟨j, rfl⟩ := (U₂.hcross d).mp ⟨hd1_2, hα2⟩
      have hep := U₂.bdry_endpoints j
      have h1nb : M.vertOf (U₂.cyc j) ≠ b := fun h =>
        Finset.mem_compl.mp (U₁.compl.mem_intVerts_all_faces hb_c ⟨U₂.cyc j, h, rfl⟩) hd1_1
      have h2nb : M.vertOf (M.α (U₂.cyc j)) ≠ b := fun h =>
        Finset.mem_compl.mp (U₁.compl.mem_intVerts_all_faces hb_c
          ⟨M.φ (U₂.cyc j), by
            have hα : M.α (U₂.cyc j) = M.σ (M.φ (U₂.cyc j)) := by simp [CombMap.φ_apply]
            exact (M.vertOf_σ (M.φ (U₂.cyc j))).symm.trans (hα ▸ h),
            orbitOf_apply M.φ (U₂.cyc j)⟩) hd1_1
      have h1cx : M.vertOf (U₂.cyc j) = c ∨ M.vertOf (U₂.cyc j) = x₂ := by
        have hm := hep.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h; exact (h1nb h).elim; exact Or.inl h; exact Or.inr h
      have h2cx : M.vertOf (M.α (U₂.cyc j)) = c ∨ M.vertOf (M.α (U₂.cyc j)) = x₂ := by
        have hm := hep.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h; exact (h2nb h).elim; exact Or.inl h; exact Or.inr h
      rcases h1cx with h1 | h1 <;> rcases h2cx with h2 | h2
      · exact (hep.2.2 (h1.trans h2.symm)).elim
      · rcases hmatch (U₂.cyc i2) hi2 (Or.inl ⟨h1, h2⟩) with h | h
        exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
      · rcases hmatch (U₂.cyc i2) hi2 (Or.inr ⟨h1, h2⟩) with h | h
        exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
      · exact (hep.2.2 (h1.trans h2.symm)).elim
  rcases htriv with hemp | huniv
  · exact Finset.disjoint_iff_inter_eq_empty.mpr hemp
  · obtain ⟨da, hda⟩ := orbitOf_surjective M.σ a
    have hma : M.faceOf da ∈ X := huniv ▸ Finset.mem_univ _
    exact (Finset.mem_compl.mp (U₂.compl.mem_intVerts_all_faces ha_c ⟨da, hda, rfl⟩)
      (Finset.mem_inter.mp hma).2).elim

/-! ### 4B. Universal Block-Acyclicity, Two-Label Hub Acyclicity & Triangle Gluing Helpers -/

/-- **Universal Block Acyclicity (`no_dicycle_of_indep_compl_le_two`):**
In any loopless digon-free directed graph `(src, dst)`, a block `P` whose complement outside
`{r₁, r₂}` is independent and contains no undirected common neighbor of `r₁, r₂` (when `r₁ ≠ r₂`)
is acyclic! -/
theorem no_dicycle_of_indep_compl_le_two {V E : Type*}
    {src dst : E → V} (hloop : ∀ e : E, src e ≠ dst e)
    (hnd : ∀ e₁ e₂ : E, ¬ (src e₁ = dst e₂ ∧ dst e₁ = src e₂))
    (P : V → Prop) (r₁ r₂ : V)
    (hind : ∀ u v : V, P u → P v → u ≠ r₁ → u ≠ r₂ → v ≠ r₁ → v ≠ r₂ →
      ¬ (∃ e : E, src e = u ∧ dst e = v))
    (hnocom : r₁ ≠ r₂ → ∀ x : V, P x → x ≠ r₁ → x ≠ r₂ →
      ¬ ((∃ e : E, (src e = r₁ ∧ dst e = x) ∨ (src e = x ∧ dst e = r₁)) ∧
         (∃ e : E, (src e = r₂ ∧ dst e = x) ∨ (src e = x ∧ dst e = r₂)))) :
    ∀ cyc : List {v : V // P v}, ¬ IsDirCycle (blockDigraph src dst hloop P) cyc := by
  intro cyc hcyc
  have hlen2 := dicycle_length_ge_two hcyc
  rcases hcyc with ⟨hne, hnodup, hw, hlast⟩
  have hpos : 0 < cyc.length := by omega
  -- Helper: adjacent consecutive vertices along `cyc` cyclically.
  have hadj_get : ∀ i : Fin cyc.length,
      (blockDigraph src dst hloop P).adj (cyc.get i)
        (cyc.get ⟨(i.1 + 1) % cyc.length, Nat.mod_lt _ hpos⟩) := by
    intro i
    by_cases hlast_i : i.1 + 1 < cyc.length
    · have hmod : (i.1 + 1) % cyc.length = i.1 + 1 := Nat.mod_eq_of_lt hlast_i
      have hget : cyc.get ⟨(i.1 + 1) % cyc.length, Nat.mod_lt _ hpos⟩ = cyc.get ⟨i.1 + 1, hlast_i⟩ := by
        congr 1; exact Fin.ext hmod
      rw [hget]
      clear hlast hnodup hne hlen2 hpos hmod hget
      induction cyc with
      | nil => exact (Nat.not_lt_zero _ i.2).elim
      | cons a t ih =>
        cases t with
        | nil => simp at hlast_i
        | cons b rest =>
          cases i with | mk iv hiv =>
          cases iv with
          | zero => exact hw.1
          | succ m =>
            exact ih hw.2 ⟨m, by simpa using hiv⟩ (by simpa using hlast_i)
    · have hi_eq : i.1 = cyc.length - 1 := by omega
      have hmod : (i.1 + 1) % cyc.length = 0 := by
        rw [show i.1 + 1 = cyc.length by omega, Nat.mod_self]
      have h1 : cyc.get i = cyc.getLast hne := by
        rw [List.getLast_eq_getElem]; simp [hi_eq]
      have h2 : cyc.get ⟨(i.1 + 1) % cyc.length, Nat.mod_lt _ hpos⟩ = cyc.head hne := by
        rw [List.head_eq_getElem]; simp [hmod]
      rw [h1, h2]; exact hlast
  -- First, NO vertex of `cyc` can lie outside `{r₁, r₂}`!
  have hall_in : ∀ x ∈ cyc, x.1 = r₁ ∨ x.1 = r₂ := by
    intro x hx
    by_contra hout
    push Not at hout
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    let ip : Fin cyc.length := ⟨(i.1 + cyc.length - 1) % cyc.length, Nat.mod_lt _ hpos⟩
    let is : Fin cyc.length := ⟨(i.1 + 1) % cyc.length, Nat.mod_lt _ hpos⟩
    have hip_next : (⟨(ip.1 + 1) % cyc.length, Nat.mod_lt _ hpos⟩ : Fin cyc.length) = i := by
      ext; dsimp only [ip]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i.1 + cyc.length - 1 + 1 = i.1 + cyc.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hprev : (blockDigraph src dst hloop P).adj (cyc.get ip) (cyc.get i) := by
      have h := hadj_get ip; rwa [hip_next] at h
    have hnext : (blockDigraph src dst hloop P).adj (cyc.get i) (cyc.get is) := hadj_get i
    have hp_in : (cyc.get ip).1 = r₁ ∨ (cyc.get ip).1 = r₂ := by
      by_contra hp; push Not at hp
      exact hind _ _ (cyc.get ip).2 (cyc.get i).2 hp.1 hp.2 hout.1 hout.2 hprev
    have hs_in : (cyc.get is).1 = r₁ ∨ (cyc.get is).1 = r₂ := by
      by_contra hs; push Not at hs
      exact hind _ _ (cyc.get i).2 (cyc.get is).2 hout.1 hout.2 hs.1 hs.2 hnext
    rcases hprev with ⟨ep, hep1, hep2⟩
    rcases hnext with ⟨eSucc, heS1, heS2⟩
    by_cases heq_ps : (cyc.get ip).1 = (cyc.get is).1
    · exact hnd ep eSucc ⟨hep1.trans (heq_ps.trans heS2.symm), hep2.trans heS1.symm⟩
    · rcases hp_in with hp1 | hp2 <;> rcases hs_in with hs1 | hs2
      · exact heq_ps (hp1.trans hs1.symm)
      · exact hnocom (fun h => heq_ps (hp1.trans (h.trans hs2.symm))) (cyc.get i).1 (cyc.get i).2
          hout.1 hout.2 ⟨⟨ep, Or.inl ⟨hep1.trans hp1, hep2⟩⟩, ⟨eSucc, Or.inr ⟨heS1, heS2.trans hs2⟩⟩⟩
      · exact hnocom (fun h => heq_ps (hp2.trans (h.symm.trans hs1.symm))) (cyc.get i).1 (cyc.get i).2
          hout.1 hout.2 ⟨⟨eSucc, Or.inr ⟨heS1, heS2.trans hs1⟩⟩, ⟨ep, Or.inl ⟨hep1.trans hp2, hep2⟩⟩⟩
      · exact heq_ps (hp2.trans hs2.symm)
  -- Since every element of `cyc` lies in `{r₁, r₂}` and `cyc` is `Nodup` of length ≥ 2, `cyc = [a, b]` -> digon!
  cases cyc with
  | nil => exact (hne rfl).elim
  | cons a rest =>
    cases rest with
    | nil => simp at hlen2
    | cons b rest' =>
      cases rest' with
      | nil =>
        rcases hw.1 with ⟨e1, h1s, h1t⟩
        rcases hlast with ⟨e2, h2s, h2t⟩
        exact hnd e1 e2 ⟨h1s.trans h2t.symm, h1t.trans h2s.symm⟩
      | cons c _ =>
        have ha := hall_in a (by simp)
        have hb := hall_in b (by simp)
        have hc := hall_in c (by simp)
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
        have hab : a.1 ≠ b.1 := fun h => hnodup.1.1 (Subtype.ext h)
        have hac : a.1 ≠ c.1 := fun h => hnodup.1.2.1 (Subtype.ext h)
        have hbc : b.1 ≠ c.1 := fun h => hnodup.2.1.1 (Subtype.ext h)
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
        · exact hab (ha.trans hb.symm)
        · exact hab (ha.trans hb.symm)
        · exact hac (ha.trans hc.symm)
        · exact hbc (hb.trans hc.symm)
        · exact hbc (hb.trans hc.symm)
        · exact hac (ha.trans hc.symm)
        · exact hab (ha.trans hb.symm)
        · exact hab (ha.trans hb.symm)

/-- **Universal Two-Label Hub Acyclicity Lemma (`isAcyclic_two_label_with_hubs`):**
If `D` is an oriented digraph, `H` is acyclic, `W_c` is disjoint from `H` and cyclically `ZMod 3`-labeled
with all labels in `{L₁, L₂}` (`L₁ ≠ L₂`), no `L₂`-vertex in `W_c` touches `H`, and there is NO 2-step
directed path `h₁ → v → h₂` with `h₁, h₂ ∈ H` and `v ∈ W_c`, then `D.IsAcyclic (H ∪ W_c)`! -/
theorem isAcyclic_two_label_with_hubs {V : Type*} [DecidableEq V]
    (D : HoleRotation.Digraph V) (H W_c : Finset V) (lab : V → ZMod 3)
    (L₁ L₂ : ZMod 3)
    (hlab : IsCyclicLabelingDigraph D {v | v ∈ W_c} lab)
    (hvals : ∀ v ∈ W_c, lab v = L₁ ∨ lab v = L₂)
    (hL2_noH : ∀ v ∈ W_c, lab v = L₂ → ∀ h ∈ H, ¬ D.undirAdj h v)
    (hH_acyc : D.IsAcyclic H)
    (hno_two : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ v ∈ W_c, D.adj h₁ v → D.adj v h₂ → False) :
    D.IsAcyclic (H ∪ W_c) := by
  -- No 2-step directed path exists inside `W_c` (labels would need 3 distinct values in `ZMod 3`!).
  have hno_W2 : ∀ u v w : V, u ∈ W_c → v ∈ W_c → w ∈ W_c → D.adj u v → D.adj v w → False := by
    intro u v w hu hv hw huv hvw
    have h1 := hlab u v hu hv huv
    have h2 := hlab v w hv hw hvw
    rcases hvals u hu with hu1 | hu2 <;> rcases hvals v hv with hv1 | hv2 <;>
      rcases hvals w hw with hw1 | hw2
    · exact zmod3_ne_add_one L₁ (hv1.symm.trans (h1.trans (by rw [hu1])))
    · exact zmod3_ne_add_one L₁ (hv1.symm.trans (h1.trans (by rw [hu1])))
    · rw [hu1, hv2] at h1; rw [hv2, hw1] at h2; exact zmod3_no_two_cycle h1 h2
    · exact zmod3_ne_add_one L₂ (hw2.symm.trans (h2.trans (by rw [hv2])))
    · exact zmod3_ne_add_one L₁ (hw1.symm.trans (h2.trans (by rw [hv1])))
    · rw [hu2, hv1] at h1; rw [hv1, hw2] at h2; exact zmod3_no_two_cycle h1 h2
    · exact zmod3_ne_add_one L₂ (hv2.symm.trans (h1.trans (by rw [hu2])))
    · exact zmod3_ne_add_one L₂ (hv2.symm.trans (h1.trans (by rw [hu2])))
  intro v₀ hcyc
  obtain ⟨k, f, hk_pos, hf0, hfk, hstep⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp hcyc
  let fp : ℕ → V := fun n => f (n % k)
  have hfp_step : ∀ n : ℕ, D.stepIn (H ∪ W_c) (fp n) (fp (n + 1)) := by
    intro n
    have hlt : n % k < k := Nat.mod_lt n hk_pos
    by_cases hlast : n % k + 1 < k
    · have hmod : (n + 1) % k = n % k + 1 := by
        conv_lhs => rw [← Nat.div_add_mod n k]
        rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
      simp only [fp, hmod]; exact hstep (n % k) hlt
    · have hlast' : n % k + 1 = k := by omega
      have hmod : (n + 1) % k = 0 := by
        have hdm := Nat.div_add_mod n k
        have hmul : n + 1 = k * (n / k + 1) := by rw [mul_add, mul_one]; omega
        rw [hmul, Nat.mul_mod_right]
      simp only [fp, hmod]
      have hs := hstep (n % k) hlt
      rw [hlast', hfk, ← hf0] at hs; exact hs
  by_cases hhit : ∃ n : ℕ, fp n ∈ W_c
  · obtain ⟨n, hnW⟩ := hhit
    -- Look at `fp (n + k - 1)` (predecessor of `fp (n + k) = fp n`), `fp (n + k)`, `fp (n + k + 1)`.
    have hfp_nk : fp (n + k) = fp n := by simp [fp, Nat.add_mod_right]
    let m : ℕ := n + k
    have hm_ge : 2 ≤ m + k := by omega
    have hstep_prev : D.stepIn (H ∪ W_c) (fp (m + k - 1)) (fp (m + k)) := by
      have h := hfp_step (m + k - 1)
      rwa [show m + k - 1 + 1 = m + k by omega] at h
    have hstep_next : D.stepIn (H ∪ W_c) (fp (m + k)) (fp (m + k + 1)) := hfp_step (m + k)
    have hcurW : fp (m + k) ∈ W_c := by
      have : fp (m + k) = fp n := by dsimp only [fp, m]; rw [Nat.add_mod_right, Nat.add_mod_right]
      rwa [this]
    by_cases hprevW : fp (m + k - 1) ∈ W_c
    · by_cases hnextW : fp (m + k + 1) ∈ W_c
      · exact hno_W2 _ _ _ hprevW hcurW hnextW hstep_prev.2.2 hstep_next.2.2
      · have hnextH : fp (m + k + 1) ∈ H := (Finset.mem_union.mp hstep_next.2.1).resolve_right hnextW
        have hcur_L1 : lab (fp (m + k)) = L₁ := by
          rcases hvals _ hcurW with h | h
          · exact h
          · exact (hL2_noH _ hcurW h _ hnextH (Or.inr hstep_next.2.2)).elim
        have hprev_L2 : lab (fp (m + k - 1)) = L₂ := by
          have h1 := hlab _ _ hprevW hcurW hstep_prev.2.2
          rcases hvals _ hprevW with h | h
          · rw [h, hcur_L1] at h1; exact (zmod3_ne_add_one L₁ h1).elim
          · exact h
        have hstep_pp : D.stepIn (H ∪ W_c) (fp (m + k - 2)) (fp (m + k - 1)) := by
          have h := hfp_step (m + k - 2)
          rwa [show m + k - 2 + 1 = m + k - 1 by omega] at h
        rcases Finset.mem_union.mp hstep_pp.1 with hppH | hppW
        · exact hL2_noH _ hprevW hprev_L2 _ hppH (Or.inl hstep_pp.2.2)
        · exact hno_W2 _ _ _ hppW hprevW hcurW hstep_pp.2.2 hstep_prev.2.2
    · have hprevH : fp (m + k - 1) ∈ H := (Finset.mem_union.mp hstep_prev.1).resolve_right hprevW
      by_cases hnextW : fp (m + k + 1) ∈ W_c
      · have hcur_L1 : lab (fp (m + k)) = L₁ := by
          rcases hvals _ hcurW with h | h
          · exact h
          · exact (hL2_noH _ hcurW h _ hprevH (Or.inl hstep_prev.2.2)).elim
        have hnext_L2 : lab (fp (m + k + 1)) = L₂ := by
          have h1 := hlab _ _ hcurW hnextW hstep_next.2.2
          rcases hvals _ hnextW with h | h
          · rw [h, hcur_L1] at h1; exact (zmod3_ne_add_one L₁ h1).elim
          · exact h
        have hstep_nn : D.stepIn (H ∪ W_c) (fp (m + k + 1)) (fp (m + k + 2)) := hfp_step (m + k + 1)
        rcases Finset.mem_union.mp hstep_nn.2.1 with hnnH | hnnW
        · exact hL2_noH _ hnextW hnext_L2 _ hnnH (Or.inr hstep_nn.2.2)
        · exact hno_W2 _ _ _ hcurW hnextW hnnW hstep_next.2.2 hstep_nn.2.2
      · have hnextH : fp (m + k + 1) ∈ H := (Finset.mem_union.mp hstep_next.2.1).resolve_right hnextW
        exact hno_two _ hprevH _ hnextH _ hcurW hstep_prev.2.2 hstep_next.2.2
  · -- Walk stays strictly inside `H`, contradicting `hH_acyc`!
    push Not at hhit
    have hHcyc : Relation.TransGen (D.stepIn H) v₀ v₀ :=
      (HoleRotation.Digraph.transGen_iff_exists_walk).mpr
        ⟨k, f, hk_pos, hf0, hfk, fun i hi => by
          have hs := hstep i hi
          have h1 : f i ∈ H := (Finset.mem_union.mp hs.1).resolve_right
            (by have := hhit i; simpa [fp, Nat.mod_eq_of_lt hi] using this)
          have h2 : f (i + 1) ∈ H := by
            by_cases hl : i + 1 < k
            · exact (Finset.mem_union.mp hs.2.1).resolve_right
                (by have := hhit (i + 1); simpa [fp, Nat.mod_eq_of_lt hl] using this)
            · have heq : i + 1 = k := by omega
              rw [heq, hfk, ← hf0]
              exact (Finset.mem_union.mp (hstep 0 hk_pos).1).resolve_right
                (by have := hhit 0; simpa [fp, Nat.mod_eq_of_lt hk_pos] using this)
          exact ⟨h1, h2, hs.2.2⟩⟩
    exact hH_acyc v₀ hHcyc

/-- **Triangle-Cut 2-Coloring Gluing (`isAcyclicColoringOn_union_of_tri_cut`):**
If `D` is an oriented digraph, `S₁ ∩ S₂ = {p, q, r}` is a triangle (all 3 pairs undirectedly
adjacent) with no edges between `S₁ \ S₂` and `S₂ \ S₁`, and `col₁, col₂ : V → Fin 2` are acyclic
2-colorings on `S₁, S₂` that AGREE and are NONCONSTANT on `{p, q, r}`, then the merged coloring
`if v ∈ S₁ then col₁ v else col₂ v` is an acyclic 2-coloring on `S₁ ∪ S₂`! -/
theorem isAcyclicColoringOn_union_of_tri_cut {V : Type*} [DecidableEq V]
    (D : HoleRotation.Digraph V)
    {S₁ S₂ : Finset V} {p q r : V}
    (hp1 : p ∈ S₁) (hq1 : q ∈ S₁) (hr1 : r ∈ S₁)
    (hp2 : p ∈ S₂) (hq2 : q ∈ S₂) (hr2 : r ∈ S₂)
    (hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = p ∨ v = q ∨ v = r)
    (hcross : ∀ u ∈ S₁, u ∉ S₂ → ∀ v ∈ S₂, v ∉ S₁ → ¬ D.undirAdj u v)
    (hpq : D.undirAdj p q) (hqr : D.undirAdj q r) (hrp : D.undirAdj r p)
    (col₁ col₂ : V → Fin 2)
    (hagree_p : col₁ p = col₂ p) (hagree_q : col₁ q = col₂ q) (hagree_r : col₁ r = col₂ r)
    (hnonconst : ¬ (col₁ p = col₁ q ∧ col₁ q = col₁ r))
    (hc1 : D.IsAcyclicColoringOn S₁ 2 col₁)
    (hc2 : D.IsAcyclicColoringOn S₂ 2 col₂) :
    D.IsAcyclicColoringOn (S₁ ∪ S₂) 2 (fun v => if v ∈ S₁ then col₁ v else col₂ v) := by
  let col : V → Fin 2 := fun v => if v ∈ S₁ then col₁ v else col₂ v
  have hcol_S1 : ∀ v ∈ S₁, col v = col₁ v := fun v hv => by simp [col, hv]
  have hcol_S2 : ∀ v ∈ S₂, col v = col₂ v := by
    intro v hv
    by_cases hv1 : v ∈ S₁
    · simp only [col, hv1, ↓reduceIte]
      rcases hinter v hv1 hv with rfl | rfl | rfl <;> assumption
    · simp [col, hv1]
  intro k
  have hfilt : (S₁ ∪ S₂).filter (fun v => col v = k) =
      (S₁.filter fun v => col₁ v = k) ∪ (S₂.filter fun v => col₂ v = k) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hv1 | hv2, hck⟩
      · exact Or.inl ⟨hv1, (hcol_S1 v hv1).symm.trans hck⟩
      · exact Or.inr ⟨hv2, (hcol_S2 v hv2).symm.trans hck⟩
    · rintro (⟨hv1, h1⟩ | ⟨hv2, h2⟩)
      · exact ⟨Or.inl hv1, (hcol_S1 v hv1).trans h1⟩
      · exact ⟨Or.inr hv2, (hcol_S2 v hv2).trans h2⟩
  rw [hfilt]
  let A := S₁.filter fun v => col₁ v = k
  let B := S₂.filter fun v => col₂ v = k
  have hAB_cross : ∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ D.undirAdj u v := by
    intro u huA huNB v hvB hvNA
    have hu1 : u ∈ S₁ := (Finset.mem_filter.mp huA).1
    have hu_k : col₁ u = k := (Finset.mem_filter.mp huA).2
    have huNS2 : u ∉ S₂ := fun hu2 => huNB (Finset.mem_filter.mpr
      ⟨hu2, (hcol_S2 u hu2).symm.trans ((hcol_S1 u hu1).trans hu_k)⟩)
    have hv2 : v ∈ S₂ := (Finset.mem_filter.mp hvB).1
    have hv_k : col₂ v = k := (Finset.mem_filter.mp hvB).2
    have hvNS1 : v ∉ S₁ := fun hv1 => hvNA (Finset.mem_filter.mpr
      ⟨hv1, (hcol_S1 v hv1).symm.trans ((hcol_S2 v hv2).trans hv_k)⟩)
    exact hcross u hu1 huNS2 v hv2 hvNS1
  -- Helper: gluing across an edge `{x, y}` when `A ∩ B ⊆ {x, y}` and `D.undirAdj x y`.
  have hglue2 : ∀ {x y : V}, D.undirAdj x y → (∀ v, v ∈ A → v ∈ B → v = x ∨ v = y) →
      D.IsAcyclic (A ∪ B) := by
    intro x y hxy hsub2
    rcases hxy with hdir | hdir
    · refine isAcyclic_union_of_two_cut_no_back D (x := x) (y := y) hsub2 hAB_cross (hc1 k) (hc2 k) ?_ ?_
      · intro htr
        have hxA : x ∈ A := by
          obtain ⟨m, f, hm, hf0, hfm, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
          have := (hst (m - 1) (by omega)).2.1
          rwa [show m - 1 + 1 = m by omega, hfm] at this
        have hyA : y ∈ A := by
          obtain ⟨m, f, hm, hf0, _, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
          have := (hst 0 hm).1; rwa [hf0] at this
        exact hc1 k y (Relation.TransGen.tail htr ⟨hxA, hyA, hdir⟩)
      · intro htr
        have hxB : x ∈ B := by
          obtain ⟨m, f, hm, hf0, hfm, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
          have := (hst (m - 1) (by omega)).2.1
          rwa [show m - 1 + 1 = m by omega, hfm] at this
        have hyB : y ∈ B := by
          obtain ⟨m, f, hm, hf0, _, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
          have := (hst 0 hm).1; rwa [hf0] at this
        exact hc2 k y (Relation.TransGen.tail htr ⟨hxB, hyB, hdir⟩)
    · refine isAcyclic_union_of_two_cut_no_back D (x := y) (y := x)
        (fun v h1 h2 => (hsub2 v h1 h2).symm) hAB_cross (hc1 k) (hc2 k) ?_ ?_
      · intro htr
        have hyA : y ∈ A := by
          obtain ⟨m, f, hm, hf0, hfm, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
          have := (hst (m - 1) (by omega)).2.1
          rwa [show m - 1 + 1 = m by omega, hfm] at this
        have hxA : x ∈ A := by
          obtain ⟨m, f, hm, hf0, _, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
          have := (hst 0 hm).1; rwa [hf0] at this
        exact hc1 k x (Relation.TransGen.tail htr ⟨hyA, hxA, hdir⟩)
      · intro htr
        have hyB : y ∈ B := by
          obtain ⟨m, f, hm, hf0, hfm, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
          have := (hst (m - 1) (by omega)).2.1
          rwa [show m - 1 + 1 = m by omega, hfm] at this
        have hxB : x ∈ B := by
          obtain ⟨m, f, hm, hf0, _, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
          have := (hst 0 hm).1; rwa [hf0] at this
        exact hc2 k x (Relation.TransGen.tail htr ⟨hyB, hxB, hdir⟩)
  -- Since `col₁` is nonconstant on `{p, q, r}`, at least one of `p, q, r` does NOT have color `k`!
  have hnot_all : col₁ p ≠ k ∨ col₁ q ≠ k ∨ col₁ r ≠ k := by
    by_contra h; push Not at h
    exact hnonconst ⟨h.1.trans h.2.1.symm, h.2.1.trans h.2.2.symm⟩
  rcases hnot_all with hp_ne | hq_ne | hr_ne
  · exact hglue2 hqr fun v hvA hvB => by
      rcases hinter v (Finset.mem_filter.mp hvA).1 (Finset.mem_filter.mp hvB).1 with rfl | rfl | rfl
      · exact (hp_ne (Finset.mem_filter.mp hvA).2).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
  · exact hglue2 hrp fun v hvA hvB => by
      rcases hinter v (Finset.mem_filter.mp hvA).1 (Finset.mem_filter.mp hvB).1 with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact (hq_ne (Finset.mem_filter.mp hvA).2).elim
      · exact Or.inl rfl
  · exact hglue2 hpq fun v hvA hvB => by
      rcases hinter v (Finset.mem_filter.mp hvA).1 (Finset.mem_filter.mp hvB).1 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hr_ne (Finset.mem_filter.mp hvA).2).elim

/-- Classify ANY 3-vertex tournament relation `R` on `Fin 3` as either cyclic (`0→1→2→0`)
or transitive (`0→1→2, 0→2`) up to a permutation `σ : Fin 3 ≃ Fin 3`. -/
lemma tournament3_classify (R : Fin 3 → Fin 3 → Prop)
    (hirr : ∀ p, ¬ R p p)
    (hanti : ∀ p q, R p q → ¬ R q p)
    (htot : ∀ p q, p ≠ q → R p q ∨ R q p) :
    (∃ σ : Fin 3 ≃ Fin 3, ∀ p q : Fin 3,
      R (σ p) (σ q) ↔ (q.1 : ZMod 3) = (p.1 : ZMod 3) + 1) ∨
    (∃ σ : Fin 3 ≃ Fin 3, ∀ p q : Fin 3,
      R (σ p) (σ q) ↔ p.1 < q.1) := by
  have mkPerm : ∀ (v0 v1 v2 : Fin 3), v0 ≠ v1 → v1 ≠ v2 → v0 ≠ v2 →
      ∃ σ : Fin 3 ≃ Fin 3, σ 0 = v0 ∧ σ 1 = v1 ∧ σ 2 = v2 := by
    intro v0 v1 v2 h01 h12 h02
    let f : Fin 3 → Fin 3 := ![v0, v1, v2]
    have hinj : Function.Injective f := by
      intro a b hab
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
        simp [f, h01, h12, h02, h01.symm, h12.symm, h02.symm] at hab ⊢
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl⟩
  have hcyc_of : ∀ (v0 v1 v2 : Fin 3), v0 ≠ v1 → v1 ≠ v2 → v0 ≠ v2 →
      R v0 v1 → R v1 v2 → R v2 v0 →
      ∃ σ : Fin 3 ≃ Fin 3, ∀ p q : Fin 3, R (σ p) (σ q) ↔ (q.1 : ZMod 3) = (p.1 : ZMod 3) + 1 := by
    intro v0 v1 v2 h01 h12 h02 r01 r12 r20
    obtain ⟨σ, s0, s1, s2⟩ := mkPerm v0 v1 v2 h01 h12 h02
    refine ⟨σ, fun p q => ?_⟩
    rcases fin3_cases p with rfl | rfl | rfl <;> rcases fin3_cases q with rfl | rfl | rfl <;>
      simp [s0, s1, s2, hirr, r01, r12, r20, hanti _ _ r01, hanti _ _ r12, hanti _ _ r20] <;> decide
  have htr_of : ∀ (v0 v1 v2 : Fin 3), v0 ≠ v1 → v1 ≠ v2 → v0 ≠ v2 →
      R v0 v1 → R v1 v2 → R v0 v2 →
      ∃ σ : Fin 3 ≃ Fin 3, ∀ p q : Fin 3, R (σ p) (σ q) ↔ p.1 < q.1 := by
    intro v0 v1 v2 h01 h12 h02 r01 r12 r02
    obtain ⟨σ, s0, s1, s2⟩ := mkPerm v0 v1 v2 h01 h12 h02
    refine ⟨σ, fun p q => ?_⟩
    rcases fin3_cases p with rfl | rfl | rfl <;> rcases fin3_cases q with rfl | rfl | rfl <;>
      simp [s0, s1, s2, hirr, r01, r12, r02, hanti _ _ r01, hanti _ _ r12, hanti _ _ r02]
  rcases htot 0 1 (by decide) with h01 | h10 <;>
    rcases htot 1 2 (by decide) with h12 | h21 <;>
    rcases htot 2 0 (by decide) with h20 | h02
  · exact Or.inl (hcyc_of 0 1 2 (by decide) (by decide) (by decide) h01 h12 h20)
  · exact Or.inr (htr_of 0 1 2 (by decide) (by decide) (by decide) h01 h12 h02)
  · exact Or.inr (htr_of 2 0 1 (by decide) (by decide) (by decide) h20 h01 h21)
  · exact Or.inr (htr_of 0 2 1 (by decide) (by decide) (by decide) h02 h21 h01)
  · exact Or.inr (htr_of 1 2 0 (by decide) (by decide) (by decide) h12 h20 h10)
  · exact Or.inr (htr_of 1 0 2 (by decide) (by decide) (by decide) h10 h02 h12)
  · exact Or.inr (htr_of 2 1 0 (by decide) (by decide) (by decide) h21 h10 h20)
  · exact Or.inl (hcyc_of 0 2 1 (by decide) (by decide) (by decide) h02 h21 h10)

/-! ### 4C. Theorem 6 Base Cases & Disk Induction (Orders AND Nonconstant 2-Coloring) -/

/-- **Theorem 6 Base Case (Exact Rooted 3-Orders):**
On a vertex set `S_disk = {a, b, c} ∪ W` (`W` disjoint from `{a, b, c}`, cyclically `ZMod 3`-labeled)
where `{a, b, c}` is a triangle and EVERY root pair has at most one undirected common neighbor in `W`,
EVERY exact labeled 3-order triple `rootOrd` on `{a, b, c}` extends to an exact 2-of-3 triple on `S_disk`! -/
theorem rooted_triDisk_base_exact_three_orders (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    {a b c : M.Vertex} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h_ab : (M.toDigraph hS).undirAdj a b)
    (h_bc : (M.toDigraph hS).undirAdj b c)
    (h_ca : (M.toDigraph hS).undirAdj c a)
    (W : Finset M.Vertex)
    (hW_disj : Disjoint ({a, b, c} : Finset M.Vertex) W)
    (labO : M.Vertex → ZMod 3)
    (hlabO : IsCyclicLabeling M.src M.tgt {v | v ∈ W} labO)
    (hle1 : ∀ p q : Fin 3, p ≠ q →
      ∀ x₁ ∈ W, ∀ x₂ ∈ W,
        (M.toDigraph hS).undirAdj (![a, b, c] p) x₁ → (M.toDigraph hS).undirAdj (![a, b, c] q) x₁ →
        (M.toDigraph hS).undirAdj (![a, b, c] p) x₂ → (M.toDigraph hS).undirAdj (![a, b, c] q) x₂ →
        x₁ = x₂)
    (rootOrd : Fin 3 → Fin 3 ≃ Fin 3)
    (hex : IsExactTripleOn (fun p q : Fin 3 => (M.toDigraph hS).adj (![a, b, c] p) (![a, b, c] q)) rootOrd) :
    let R : Finset M.Vertex := {a, b, c}
    let S_disk : Finset M.Vertex := R ∪ W
    ∃ ord : Fin 3 → {v : M.Vertex // v ∈ S_disk} ≃ Fin S_disk.card,
      (∀ (e : M.FwdDarts) (hs : M.src e ∈ S_disk) (ht : M.tgt e ∈ S_disk),
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i ⟨M.src e, hs⟩).1 < (ord i ⟨M.tgt e, ht⟩).1).card = 2) ∧
      (∀ (i p q : Fin 3),
        (ord i ⟨![a, b, c] p, Finset.mem_union_left _ (by rcases fin3_cases p with rfl | rfl | rfl <;> simp [R])⟩).1 <
        (ord i ⟨![a, b, c] q, Finset.mem_union_left _ (by rcases fin3_cases q with rfl | rfl | rfl <;> simp [R])⟩).1 ↔
        (rootOrd i p).1 < (rootOrd i q).1) := by
  intro R S_disk
  let rootV : Fin 3 → M.Vertex := ![a, b, c]
  have hrootV_inj : Function.Injective rootV := by
    intro p q h
    rcases fin3_cases p with rfl | rfl | rfl <;> rcases fin3_cases q with rfl | rfl | rfl <;>
      simp [rootV, hab, hbc, hca, hab.symm, hbc.symm, hca.symm] at h ⊢
  have hrootV_mem : ∀ p : Fin 3, rootV p ∈ R := fun p => by
    rcases fin3_cases p with rfl | rfl | rfl <;> simp [rootV, R]
  have hmemR_iff : ∀ v : M.Vertex, v ∈ R ↔ ∃ p : Fin 3, rootV p = v := fun v => by
    constructor
    · intro hv; simp only [R, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨p, rfl⟩; exact hrootV_mem p
  -- Induced edge type on `S_disk`.
  let E_d := {e : M.FwdDarts // M.src e ∈ S_disk ∧ M.tgt e ∈ S_disk}
  let src_d : E_d → {v : M.Vertex // v ∈ S_disk} := fun e => ⟨M.src e.1, e.2.1⟩
  let dst_d : E_d → {v : M.Vertex // v ∈ S_disk} := fun e => ⟨M.tgt e.1, e.2.2⟩
  have hloop_d : ∀ e : E_d, src_d e ≠ dst_d e := fun e h =>
    isSimpleMap_loopless M hS e.1 (congrArg Subtype.val h)
  have hnd_d : ∀ e₁ e₂ : E_d, ¬ (src_d e₁ = dst_d e₂ ∧ dst_d e₁ = src_d e₂) := fun e₁ e₂ h =>
    isSimpleMap_noDigons M hS e₁.1 e₂.1 ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩
  -- Classify the induced 3-vertex tournament on `rootV`.
  have htourn := tournament3_classify (fun p q => (M.toDigraph hS).adj (rootV p) (rootV q))
    (fun p => (M.toDigraph hS).loopless (rootV p))
    (fun p q => M.toDigraph_isOriented hS (rootV p) (rootV q))
    (fun p q hpq => by
      rcases fin3_cases p with rfl | rfl | rfl <;> rcases fin3_cases q with rfl | rfl | rfl
      · exact (hpq rfl).elim
      · exact h_ab
      · exact h_ca.symm
      · exact h_ab.symm
      · exact (hpq rfl).elim
      · exact h_bc
      · exact h_ca
      · exact h_bc.symm
      · exact (hpq rfl).elim)
  have hcard_d : Fintype.card {v : M.Vertex // v ∈ S_disk} = S_disk.card := Fintype.card_coe S_disk
  let heqFin : Fin (Fintype.card {v : M.Vertex // v ∈ S_disk}) ≃ Fin S_disk.card :=
    finCongr hcard_d
  rcases htourn with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · -- **Case 1: Cyclic root triangle `σ 0 → σ 1 → σ 2 → σ 0`.**
    let rOrd' : Fin 3 → Fin 3 ≃ Fin 3 := fun i => σ.trans (rootOrd i)
    have hex' : IsExactTripleOn (fun p q : Fin 3 => (q.1 : ZMod 3) = (p.1 : ZMod 3) + 1) rOrd' := by
      intro p q hpq
      exact hex (σ p) (σ q) ((hσ p q).mpr hpq)
    obtain ⟨π, hπ⟩ := cyclic_exact_profile_perm rOrd' hex'
    -- Define `labS` on `R`: `rootV (σ p) ↦ (p.1 : ZMod 3)`.
    let cornerOf : ∀ v : M.Vertex, v ∈ R → Fin 3 := fun v hv => σ.symm ((hmemR_iff v).mp hv).choose
    have hcorner_spec : ∀ p : Fin 3, cornerOf (rootV (σ p)) (hrootV_mem (σ p)) = p := fun p => by
      dsimp only [cornerOf]
      have heq := hrootV_inj (((hmemR_iff (rootV (σ p))).mp (hrootV_mem (σ p))).choose_spec)
      rw [heq]; exact σ.symm_apply_apply p
    let rank : Fin 3 → {v : M.Vertex // v ∈ S_disk} → Fin 3 := fun i v =>
      if hv : v.1 ∈ R then markWordERank i ((cornerOf v.1 hv).1 : ZMod 3)
      else ordBlockRank i (labO v.1)
    have hvote : ∀ e : E_d,
        (Finset.univ.filter fun i : Fin 3 => (rank i (src_d e)).1 ≤ (rank i (dst_d e)).1).card = 2 := by
      intro e
      by_cases hs : M.src e.1 ∈ R <;> by_cases ht : M.tgt e.1 ∈ R
      · simp only [rank, src_d, dst_d, hs, ht, ↓reduceDIte]
        have hadj : (M.toDigraph hS).adj (rootV (σ (cornerOf (M.src e.1) hs)))
            (rootV (σ (cornerOf (M.tgt e.1) ht))) := by
          have h1 : rootV (σ (cornerOf (M.src e.1) hs)) = M.src e.1 := by
            dsimp only [cornerOf]; rw [σ.apply_symm_apply]; exact ((hmemR_iff _).mp hs).choose_spec
          have h2 : rootV (σ (cornerOf (M.tgt e.1) ht)) = M.tgt e.1 := by
            dsimp only [cornerOf]; rw [σ.apply_symm_apply]; exact ((hmemR_iff _).mp ht).choose_spec
          rw [h1, h2]; exact ⟨e.1, rfl, rfl⟩
        rw [(hσ _ _).mp hadj]
        exact markWordERank_votes _
      · simp only [rank, src_d, dst_d, hs, ht, ↓reduceDIte]
        exact cross_E_to_ord_votes _ _
      · simp only [rank, src_d, dst_d, hs, ht, ↓reduceDIte]
        exact cross_ord_to_E_votes _ _
      · simp only [rank, src_d, dst_d, hs, ht, ↓reduceDIte]
        have hsW : M.src e.1 ∈ W := (Finset.mem_union.mp e.2.1).resolve_left hs
        have htW : M.tgt e.1 ∈ W := (Finset.mem_union.mp e.2.2).resolve_left ht
        rw [hlabO e.1 hsW htW]
        exact ordBlockRank_votes _
    have hblk : ∀ (i r : Fin 3) (cyc : List {v : {u : M.Vertex // u ∈ S_disk} // rank i v = r}),
        ¬ IsDirCycle (blockDigraph src_d dst_d hloop_d (fun v => rank i v = r)) cyc := by
      intro i r
      -- At most one root vertex sits in block `(i, r)` (the unique `p` with `(p + i) = r`)!
      let p₀ : Fin 3 := ⟨((r.1 : ZMod 3) - (i.1 : ZMod 3)).val, ZMod.val_lt _⟩
      let r₀ : {v : M.Vertex // v ∈ S_disk} := ⟨rootV (σ p₀), Finset.mem_union_left _ (hrootV_mem _)⟩
      refine no_dicycle_of_indep_compl_le_two hloop_d hnd_d (fun v => rank i v = r) r₀ r₀ ?_
        (fun h => (h rfl).elim)
      rintro u v hu hv hur _ hvr _ ⟨e, hes, het⟩
      have huNR : u.1 ∉ R := by
        intro huR; apply hur
        have hcr : markWordERank i ((cornerOf u.1 huR).1 : ZMod 3) = r := by
          simpa [rank, huR] using hu
        have hceq : ((cornerOf u.1 huR).1 : ZMod 3) = (r.1 : ZMod 3) - (i.1 : ZMod 3) :=
          (markWordERank_eq_iff i _ r).mp hcr
        have hp_eq : cornerOf u.1 huR = p₀ := by
          ext; dsimp only [p₀]; rw [← hceq, ZMod.val_natCast_of_lt (cornerOf u.1 huR).2]
        apply Subtype.ext
        calc u.1 = rootV (σ (cornerOf u.1 huR)) := by
              dsimp only [cornerOf]; rw [σ.apply_symm_apply]; exact (((hmemR_iff _).mp huR).choose_spec).symm
          _ = r₀.1 := by rw [hp_eq]
      have hvNR : v.1 ∉ R := by
        intro hvR; apply hvr
        have hcr : markWordERank i ((cornerOf v.1 hvR).1 : ZMod 3) = r := by
          simpa [rank, hvR] using hv
        have hceq : ((cornerOf v.1 hvR).1 : ZMod 3) = (r.1 : ZMod 3) - (i.1 : ZMod 3) :=
          (markWordERank_eq_iff i _ r).mp hcr
        have hp_eq : cornerOf v.1 hvR = p₀ := by
          ext; dsimp only [p₀]; rw [← hceq, ZMod.val_natCast_of_lt (cornerOf v.1 hvR).2]
        apply Subtype.ext
        calc v.1 = rootV (σ (cornerOf v.1 hvR)) := by
              dsimp only [cornerOf]; rw [σ.apply_symm_apply]; exact (((hmemR_iff _).mp hvR).choose_spec).symm
          _ = r₀.1 := by rw [hp_eq]
      have huW : u.1 ∈ W := (Finset.mem_union.mp u.2).resolve_left huNR
      have hvW : v.1 ∈ W := (Finset.mem_union.mp v.2).resolve_left hvNR
      have hlu : labO u.1 = (i.1 : ZMod 3) + (r.1 : ZMod 3) :=
        (ordBlockRank_eq_iff i _ r).mp (by simpa [rank, huNR] using hu)
      have hlv : labO v.1 = (i.1 : ZMod 3) + (r.1 : ZMod 3) :=
        (ordBlockRank_eq_iff i _ r).mp (by simpa [rank, hvNR] using hv)
      have hs_eq : M.src e.1 = u.1 := congrArg Subtype.val hes
      have ht_eq : M.tgt e.1 = v.1 := congrArg Subtype.val het
      have hstep := hlabO e.1 (hs_eq.symm ▸ huW) (ht_eq.symm ▸ hvW)
      rw [hs_eq, ht_eq, hlu, hlv] at hstep
      exact zmod3_ne_add_one _ hstep
    obtain ⟨_, ord0, _, _, hvotes0, hstrict0⟩ :=
      exact_three_orders_of_block_ranks hloop_d rank hvote hblk
    let ord : Fin 3 → {v : M.Vertex // v ∈ S_disk} ≃ Fin S_disk.card :=
      fun i => (ord0 (π.symm i)).trans heqFin
    refine ⟨ord, ?_, ?_⟩
    · intro e hs ht
      have hv := hvotes0 ⟨e, hs, ht⟩
      have hcard_eq :
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i ⟨M.src e, hs⟩).1 < (ord i ⟨M.tgt e, ht⟩).1).card =
          (Finset.univ.filter fun j : Fin 3 =>
            (ord0 j ⟨M.src e, hs⟩).1 < (ord0 j ⟨M.tgt e, ht⟩).1).card := by
        refine Finset.card_bij (fun i _ => π.symm i)
          (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ord, Equiv.trans_apply,
              heqFin, finCongr_apply, Fin.val_cast] at hi ⊢
            exact hi)
          (fun i₁ _ i₂ _ h => π.symm.injective h)
          (fun j hj => ⟨π j, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ord, Equiv.trans_apply,
              heqFin, finCongr_apply, Fin.val_cast, Equiv.symm_apply_apply] at hj ⊢
            exact hj, Equiv.symm_apply_apply π j⟩)
      rw [hcard_eq]; exact hv
    · intro i p q
      simp only [ord, Equiv.trans_apply, heqFin, finCongr_apply, Fin.val_cast]
      let j := π.symm i
      let p' := σ.symm p
      let q' := σ.symm q
      have hiff_root : (rootOrd i p).1 < (rootOrd i q).1 ↔
          (markWordERank j (p'.1 : ZMod 3)).1 < (markWordERank j (q'.1 : ZMod 3)).1 := by
        have h := hπ j p' q'
        simpa [rOrd', j, p', q', Equiv.apply_symm_apply] using h
      rw [hiff_root]
      have hrank_p : rank j ⟨rootV p, Finset.mem_union_left _ (hrootV_mem p)⟩ =
          markWordERank j (p'.1 : ZMod 3) := by
        simp only [rank, hrootV_mem p, ↓reduceDIte]
        have hcp : cornerOf (rootV p) (hrootV_mem p) = p' := by
          have := hcorner_spec p'; simpa [p'] using this
        rw [hcp]
      have hrank_q : rank j ⟨rootV q, Finset.mem_union_left _ (hrootV_mem q)⟩ =
          markWordERank j (q'.1 : ZMod 3) := by
        simp only [rank, hrootV_mem q, ↓reduceDIte]
        have hcq : cornerOf (rootV q) (hrootV_mem q) = q' := by
          have := hcorner_spec q'; simpa [q'] using this
        rw [hcq]
      constructor
      · intro hlt
        by_contra hge
        rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
        · have hrev := hstrict0 j ⟨rootV q, _⟩ ⟨rootV p, _⟩ (by rwa [hrank_p, hrank_q])
          dsimp only [j, rootV] at hrev; omega
        · have hpeq : p' = q' := by
            have h1 : (markWordERank j (p'.1 : ZMod 3)) = markWordERank j (q'.1 : ZMod 3) := Fin.ext heq.symm
            have h2 := (markWordERank_eq_iff j (p'.1 : ZMod 3) (markWordERank j (q'.1 : ZMod 3))).mp h1
            have h3 := (markWordERank_eq_iff j (q'.1 : ZMod 3) (markWordERank j (q'.1 : ZMod 3))).mp rfl
            rw [← h3] at h2
            exact Fin.ext (by
              rw [← ZMod.val_natCast_of_lt p'.2, ← ZMod.val_natCast_of_lt q'.2, h2])
          have hpq : p = q := σ.symm.injective hpeq
          subst hpq; exact lt_irrefl _ hlt
      · intro hlt
        exact hstrict0 j ⟨rootV p, _⟩ ⟨rootV q, _⟩ (by rwa [hrank_p, hrank_q])
  · -- **Case 2: Transitive root triangle `σ 0 → σ 1 → σ 2, σ 0 → σ 2`.**
    let rOrd' : Fin 3 → Fin 3 ≃ Fin 3 := fun i => σ.trans (rootOrd i)
    have hex' : IsExactTripleOn (fun p q : Fin 3 => p.1 < q.1) rOrd' := by
      intro p q hpq
      exact hex (σ p) (σ q) ((hσ p q).mpr hpq)
    obtain ⟨tCorner, htCorner⟩ := transitive_exact_profile_perm rOrd' hex'
    -- The two non-`tCorner` corners `q₁ < q₂` determine at most 2 forbidden values of `j : ZMod 3`!
    let q₁ : Fin 3 := if tCorner = 0 then 1 else 0
    let q₂ : Fin 3 := if tCorner = 2 then 1 else 2
    have hforb1 : ∃ f₁ : ZMod 3, ∀ x ∈ W,
        (M.toDigraph hS).undirAdj (rootV (σ tCorner)) x →
        (M.toDigraph hS).undirAdj (rootV (σ q₁)) x → 2 - labO x = f₁ := by
      by_cases hex1 : ∃ x ∈ W, (M.toDigraph hS).undirAdj (rootV (σ tCorner)) x ∧
          (M.toDigraph hS).undirAdj (rootV (σ q₁)) x
      · obtain ⟨x₁, hx1W, h1a, h1b⟩ := hex1
        refine ⟨2 - labO x₁, fun x hxW hxa hxb => ?_⟩
        have hne : σ tCorner ≠ σ q₁ := fun h => by
          have := σ.injective h; rcases fin3_cases tCorner with rfl | rfl | rfl <;> simp [q₁] at this
        rw [hle1 _ _ hne x hxW x₁ hx1W hxa hxb h1a h1b]
      · push Not at hex1; exact ⟨0, fun x hxW h1 h2 => (hex1 x hxW h1 h2).elim⟩
    have hforb2 : ∃ f₂ : ZMod 3, ∀ x ∈ W,
        (M.toDigraph hS).undirAdj (rootV (σ tCorner)) x →
        (M.toDigraph hS).undirAdj (rootV (σ q₂)) x → 1 - labO x = f₂ := by
      by_cases hex2 : ∃ x ∈ W, (M.toDigraph hS).undirAdj (rootV (σ tCorner)) x ∧
          (M.toDigraph hS).undirAdj (rootV (σ q₂)) x
      · obtain ⟨x₂, hx2W, h2a, h2b⟩ := hex2
        refine ⟨1 - labO x₂, fun x hxW hxa hxb => ?_⟩
        have hne : σ tCorner ≠ σ q₂ := fun h => by
          have := σ.injective h; rcases fin3_cases tCorner with rfl | rfl | rfl <;> simp [q₂] at this
        rw [hle1 _ _ hne x hxW x₂ hx2W hxa hxb h2a h2b]
      · push Not at hex2; exact ⟨0, fun x hxW h1 h2 => (hex2 x hxW h1 h2).elim⟩
    obtain ⟨f₁, hf₁⟩ := hforb1
    obtain ⟨f₂, hf₂⟩ := hforb2
    obtain ⟨j, hj1, hj2⟩ := exists_zmod3_avoiding_two f₁ f₂
    obtain ⟨π, hπ⟩ := htCorner j
    let cornerOf : ∀ v : M.Vertex, v ∈ R → Fin 3 := fun v hv => σ.symm ((hmemR_iff v).mp hv).choose
    have hcorner_spec : ∀ p : Fin 3, cornerOf (rootV (σ p)) (hrootV_mem (σ p)) = p := fun p => by
      dsimp only [cornerOf]
      have heq := hrootV_inj (((hmemR_iff (rootV (σ p))).mp (hrootV_mem (σ p))).choose_spec)
      rw [heq]; exact σ.symm_apply_apply p
    let rank : Fin 3 → {v : M.Vertex // v ∈ S_disk} → Fin 3 := fun i v =>
      if hv : v.1 ∈ R then transProfileRank tCorner j i (cornerOf v.1 hv)
      else ordBlockRank i (labO v.1)
    have hvote : ∀ e : E_d,
        (Finset.univ.filter fun i : Fin 3 => (rank i (src_d e)).1 ≤ (rank i (dst_d e)).1).card = 2 := by
      intro e
      by_cases hs : M.src e.1 ∈ R <;> by_cases ht : M.tgt e.1 ∈ R
      · simp only [rank, src_d, dst_d, hs, ht, ↓reduceDIte]
        have hadj : (M.toDigraph hS).adj (rootV (σ (cornerOf (M.src e.1) hs)))
            (rootV (σ (cornerOf (M.tgt e.1) ht))) := by
          have h1 : rootV (σ (cornerOf (M.src e.1) hs)) = M.src e.1 := by
            dsimp only [cornerOf]; rw [σ.apply_symm_apply]; exact ((hmemR_iff _).mp hs).choose_spec
          have h2 : rootV (σ (cornerOf (M.tgt e.1) ht)) = M.tgt e.1 := by
            dsimp only [cornerOf]; rw [σ.apply_symm_apply]; exact ((hmemR_iff _).mp ht).choose_spec
          rw [h1, h2]; exact ⟨e.1, rfl, rfl⟩
        exact transProfileRank_votes tCorner j _ _ ((hσ _ _).mp hadj)
      · simp only [rank, src_d, dst_d, hs, ht, ↓reduceDIte]
        exact (transProfileRank_cross_ord_votes tCorner j _ _).2
      · simp only [rank, src_d, dst_d, hs, ht, ↓reduceDIte]
        exact (transProfileRank_cross_ord_votes tCorner j _ _).1
      · simp only [rank, src_d, dst_d, hs, ht, ↓reduceDIte]
        have hsW : M.src e.1 ∈ W := (Finset.mem_union.mp e.2.1).resolve_left hs
        have htW : M.tgt e.1 ∈ W := (Finset.mem_union.mp e.2.2).resolve_left ht
        rw [hlabO e.1 hsW htW]
        exact ordBlockRank_votes _
    -- Every block `(i, r)` contains at most 2 root vertices, and if 2, NO common neighbor in `W`!
    have hblk : ∀ (i r : Fin 3) (cyc : List {v : {u : M.Vertex // u ∈ S_disk} // rank i v = r}),
        ¬ IsDirCycle (blockDigraph src_d dst_d hloop_d (fun v => rank i v = r)) cyc := by
      intro i r
      -- Collect the corners `p : Fin 3` in block `(i, r)`; at most 2 by `transProfileRank_not_all_eq`.
      have hroot_le2 : ∃ (p₁ p₂ : Fin 3), ∀ p : Fin 3,
          transProfileRank tCorner j i p = r → p = p₁ ∨ p = p₂ := by
        by_cases h0 : transProfileRank tCorner j i 0 = r
        · by_cases h1 : transProfileRank tCorner j i 1 = r
          · refine ⟨0, 1, fun p hp => ?_⟩
            rcases fin3_cases p with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exfalso; exact transProfileRank_not_all_eq tCorner j i ⟨h0.trans h1.symm, h1.trans hp.symm⟩
          · refine ⟨0, 2, fun p hp => ?_⟩
            rcases fin3_cases p with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact (h1 hp).elim
            · exact Or.inr rfl
        · refine ⟨1, 2, fun p hp => ?_⟩
          rcases fin3_cases p with rfl | rfl | rfl
          · exact (h0 hp).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
      -- Better: choose `r₁, r₂` so that if `r₁ ≠ r₂`, BOTH `r₁` and `r₂` actually satisfy `rank i = r`!
      have hpair : ∃ r₁ r₂ : {v : M.Vertex // v ∈ S_disk},
          (∀ v : {u : M.Vertex // u ∈ S_disk}, rank i v = r → v.1 ∈ R → v = r₁ ∨ v = r₂) ∧
          (r₁ ≠ r₂ → r₁.1 ∈ R ∧ r₂.1 ∈ R ∧ rank i r₁ = r ∧ rank i r₂ = r) := by
        let S_r : Finset (Fin 3) := Finset.univ.filter fun p : Fin 3 => transProfileRank tCorner j i p = r
        have hcard_le2 : S_r.card ≤ 2 := by
          by_contra hgt
          have hle3 : S_r.card ≤ 3 := by
            calc S_r.card ≤ Fintype.card (Fin 3) := Finset.card_le_univ _
              _ = 3 := Fintype.card_fin 3
          have h3 : S_r = Finset.univ := Finset.eq_univ_of_card S_r (by rw [Fintype.card_fin]; omega)
          have h0 : transProfileRank tCorner j i 0 = r :=
            (Finset.mem_filter.mp (show (0 : Fin 3) ∈ S_r by rw [h3]; exact Finset.mem_univ 0)).2
          have h1 : transProfileRank tCorner j i 1 = r :=
            (Finset.mem_filter.mp (show (1 : Fin 3) ∈ S_r by rw [h3]; exact Finset.mem_univ 1)).2
          have h2 : transProfileRank tCorner j i 2 = r :=
            (Finset.mem_filter.mp (show (2 : Fin 3) ∈ S_r by rw [h3]; exact Finset.mem_univ 2)).2
          exact transProfileRank_not_all_eq tCorner j i ⟨h0.trans h1.symm, h1.trans h2.symm⟩
        by_cases hemp : S_r = ∅
        · let r₀ : {v : M.Vertex // v ∈ S_disk} := ⟨rootV (σ 0), Finset.mem_union_left _ (hrootV_mem _)⟩
          refine ⟨r₀, r₀, fun v hv hvR => ?_, fun h => (h rfl).elim⟩
          exfalso
          have hmem : cornerOf v.1 hvR ∈ S_r :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [rank, hvR] using hv⟩
          rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
        · obtain ⟨p₁, hp₁⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          by_cases hother : ∃ p₂ ∈ S_r, p₂ ≠ p₁
          · obtain ⟨p₂, hp₂, hne12⟩ := hother
            let r₁ : {v : M.Vertex // v ∈ S_disk} := ⟨rootV (σ p₁), Finset.mem_union_left _ (hrootV_mem _)⟩
            let r₂ : {v : M.Vertex // v ∈ S_disk} := ⟨rootV (σ p₂), Finset.mem_union_left _ (hrootV_mem _)⟩
            have hSr_eq : S_r = {p₁, p₂} := by
              have hsub : ({p₁, p₂} : Finset (Fin 3)) ⊆ S_r := by
                intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
                · exact hp₁
                · rw [Finset.mem_singleton.mp hp']; exact hp₂
              exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne12.symm]; exact hcard_le2)).symm
            refine ⟨r₁, r₂, fun v hv hvR => ?_, fun _ => ?_⟩
            · have hm : cornerOf v.1 hvR ∈ S_r :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [rank, hvR] using hv⟩
              rw [hSr_eq, Finset.mem_insert, Finset.mem_singleton] at hm
              have hv_eq : v.1 = rootV (σ (cornerOf v.1 hvR)) := by
                dsimp only [cornerOf]; rw [σ.apply_symm_apply]; exact (((hmemR_iff _).mp hvR).choose_spec).symm
              rcases hm with h | h
              · left; exact Subtype.ext (hv_eq.trans (by rw [h]))
              · right; exact Subtype.ext (hv_eq.trans (by rw [h]))
            · refine ⟨hrootV_mem _, hrootV_mem _, ?_, ?_⟩
              · simp only [rank, r₁, hrootV_mem _, ↓reduceDIte, hcorner_spec p₁]
                exact (Finset.mem_filter.mp hp₁).2
              · simp only [rank, r₂, hrootV_mem _, ↓reduceDIte, hcorner_spec p₂]
                exact (Finset.mem_filter.mp hp₂).2
          · push Not at hother
            let r₁ : {v : M.Vertex // v ∈ S_disk} := ⟨rootV (σ p₁), Finset.mem_union_left _ (hrootV_mem _)⟩
            refine ⟨r₁, r₁, fun v hv hvR => ?_, fun h => (h rfl).elim⟩
            have hm : cornerOf v.1 hvR ∈ S_r :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [rank, hvR] using hv⟩
            have hpeq : cornerOf v.1 hvR = p₁ := hother _ hm
            have hv_eq : v.1 = rootV (σ (cornerOf v.1 hvR)) := by
              dsimp only [cornerOf]; rw [σ.apply_symm_apply]; exact (((hmemR_iff _).mp hvR).choose_spec).symm
            exact Or.inl (Subtype.ext (hv_eq.trans (by rw [hpeq])))
      obtain ⟨r₁, r₂, hr_mem, hr_spec⟩ := hpair
      refine no_dicycle_of_indep_compl_le_two hloop_d hnd_d (fun v => rank i v = r) r₁ r₂ ?_ ?_
      · rintro u v hu hv hur1 hur2 hvr1 hvr2 ⟨e, hes, het⟩
        have huNR : u.1 ∉ R := fun h => by rcases hr_mem u hu h with rfl | rfl; exact hur1 rfl; exact hur2 rfl
        have hvNR : v.1 ∉ R := fun h => by rcases hr_mem v hv h with rfl | rfl; exact hvr1 rfl; exact hvr2 rfl
        have huW : u.1 ∈ W := (Finset.mem_union.mp u.2).resolve_left huNR
        have hvW : v.1 ∈ W := (Finset.mem_union.mp v.2).resolve_left hvNR
        have hlu : labO u.1 = (i.1 : ZMod 3) + (r.1 : ZMod 3) :=
          (ordBlockRank_eq_iff i _ r).mp (by simpa [rank, huNR] using hu)
        have hlv : labO v.1 = (i.1 : ZMod 3) + (r.1 : ZMod 3) :=
          (ordBlockRank_eq_iff i _ r).mp (by simpa [rank, hvNR] using hv)
        have hs_eq : M.src e.1 = u.1 := congrArg Subtype.val hes
        have ht_eq : M.tgt e.1 = v.1 := congrArg Subtype.val het
        have hstep := hlabO e.1 (hs_eq.symm ▸ huW) (ht_eq.symm ▸ hvW)
        rw [hs_eq, ht_eq, hlu, hlv] at hstep
        exact zmod3_ne_add_one _ hstep
      · intro hne12 x hx hxr1 hxr2 ⟨⟨e1, he1⟩, ⟨e2, he2⟩⟩
        obtain ⟨hr1R, hr2R, hr1k, hr2k⟩ := hr_spec hne12
        have hxNR : x.1 ∉ R := fun h => by rcases hr_mem x hx h with rfl | rfl; exact hxr1 rfl; exact hxr2 rfl
        have hxW : x.1 ∈ W := (Finset.mem_union.mp x.2).resolve_left hxNR
        let p₁ := cornerOf r₁.1 hr1R
        let p₂ := cornerOf r₂.1 hr2R
        have hr1_eq : rootV (σ p₁) = r₁.1 := by
          dsimp only [p₁, cornerOf]; rw [σ.apply_symm_apply]; exact ((hmemR_iff _).mp hr1R).choose_spec
        have hr2_eq : rootV (σ p₂) = r₂.1 := by
          dsimp only [p₂, cornerOf]; rw [σ.apply_symm_apply]; exact ((hmemR_iff _).mp hr2R).choose_spec
        have hpne : p₁ ≠ p₂ := fun h => hne12 (Subtype.ext (hr1_eq.symm.trans (h ▸ hr2_eq)))
        have hrp1 : transProfileRank tCorner j i p₁ = r := by simpa [rank, hr1R, p₁] using hr1k
        have hrp2 : transProfileRank tCorner j i p₂ = r := by simpa [rank, hr2R, p₂] using hr2k
        have hrx : ordBlockRank i (labO x.1) = transProfileRank tCorner j i p₁ := by
          rw [hrp1]; simpa [rank, hxNR] using hx
        have hadj1 : (M.toDigraph hS).undirAdj (rootV (σ p₁)) x.1 := by
          rw [hr1_eq]
          rcases he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨e1.1, congrArg Subtype.val h1, congrArg Subtype.val h2⟩
          · exact Or.inr ⟨e1.1, congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        have hadj2 : (M.toDigraph hS).undirAdj (rootV (σ p₂)) x.1 := by
          rw [hr2_eq]
          rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨e2.1, congrArg Subtype.val h1, congrArg Subtype.val h2⟩
          · exact Or.inr ⟨e2.1, congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        have htie := transProfileRank_tie_eq_j tCorner j (labO x.1) i p₁ p₂ hpne (hrp1.trans hrp2.symm) hrx
        have hpair_of1 : ∀ (tc a b : Fin 3), a ≠ b → (a = tc ∨ b = tc) →
            ((tc = 0 ∧ b = 1) ∨ (tc = 1 ∧ a = 0) ∨ (tc = 2 ∧ a = 0) ∨
             (tc = 0 ∧ a = 1) ∨ (tc = 1 ∧ b = 0) ∨ (tc = 2 ∧ b = 0)) →
            (a = tc ∧ b = (if tc = 0 then 1 else 0)) ∨ (a = (if tc = 0 then 1 else 0) ∧ b = tc) := by
          intro tc a b hab htc hcond
          rcases fin3_cases tc with rfl | rfl | rfl <;>
            rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
            first | exact (hab rfl).elim | (exfalso; revert htc hcond; decide) | decide
        have hpair_of2 : ∀ (tc a b : Fin 3), a ≠ b → (a = tc ∨ b = tc) →
            ((tc = 0 ∧ b = 2) ∨ (tc = 1 ∧ b = 2) ∨ (tc = 2 ∧ a = 1) ∨
             (tc = 0 ∧ a = 2) ∨ (tc = 1 ∧ a = 2) ∨ (tc = 2 ∧ b = 1)) →
            (a = tc ∧ b = (if tc = 2 then 1 else 2)) ∨ (a = (if tc = 2 then 1 else 2) ∧ b = tc) := by
          intro tc a b hab htc hcond
          rcases fin3_cases tc with rfl | rfl | rfl <;>
            rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
            first | exact (hab rfl).elim | (exfalso; revert htc hcond; decide) | decide
        rcases htie.2 with ⟨_, hc, hj_eq⟩ | ⟨_, hc, hj_eq⟩ | ⟨_, hc, hj_eq⟩ | ⟨_, hc, hj_eq⟩
        · have hpair1 : (p₁ = tCorner ∧ p₂ = q₁) ∨ (p₁ = q₁ ∧ p₂ = tCorner) :=
            hpair_of1 tCorner p₁ p₂ hpne htie.1 (by rcases hc with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)))
          rcases hpair1 with ⟨hp1_eq, hp2_eq⟩ | ⟨hp1_eq, hp2_eq⟩
          · exact hj1 (hj_eq.trans (hf₁ x.1 hxW (hp1_eq ▸ hadj1) (hp2_eq ▸ hadj2)))
          · exact hj1 (hj_eq.trans (hf₁ x.1 hxW (hp2_eq ▸ hadj2) (hp1_eq ▸ hadj1)))
        · have hpair1 : (p₁ = tCorner ∧ p₂ = q₁) ∨ (p₁ = q₁ ∧ p₂ = tCorner) :=
            hpair_of1 tCorner p₁ p₂ hpne htie.1 (by rcases hc with h | h | h; exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
          rcases hpair1 with ⟨hp1_eq, hp2_eq⟩ | ⟨hp1_eq, hp2_eq⟩
          · exact hj1 (hj_eq.trans (hf₁ x.1 hxW (hp1_eq ▸ hadj1) (hp2_eq ▸ hadj2)))
          · exact hj1 (hj_eq.trans (hf₁ x.1 hxW (hp2_eq ▸ hadj2) (hp1_eq ▸ hadj1)))
        · have hpair2 : (p₁ = tCorner ∧ p₂ = q₂) ∨ (p₁ = q₂ ∧ p₂ = tCorner) :=
            hpair_of2 tCorner p₁ p₂ hpne htie.1 (by rcases hc with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)))
          rcases hpair2 with ⟨hp1_eq, hp2_eq⟩ | ⟨hp1_eq, hp2_eq⟩
          · exact hj2 (hj_eq.trans (hf₂ x.1 hxW (hp1_eq ▸ hadj1) (hp2_eq ▸ hadj2)))
          · exact hj2 (hj_eq.trans (hf₂ x.1 hxW (hp2_eq ▸ hadj2) (hp1_eq ▸ hadj1)))
        · have hpair2 : (p₁ = tCorner ∧ p₂ = q₂) ∨ (p₁ = q₂ ∧ p₂ = tCorner) :=
            hpair_of2 tCorner p₁ p₂ hpne htie.1 (by rcases hc with h | h | h; exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
          rcases hpair2 with ⟨hp1_eq, hp2_eq⟩ | ⟨hp1_eq, hp2_eq⟩
          · exact hj2 (hj_eq.trans (hf₂ x.1 hxW (hp1_eq ▸ hadj1) (hp2_eq ▸ hadj2)))
          · exact hj2 (hj_eq.trans (hf₂ x.1 hxW (hp2_eq ▸ hadj2) (hp1_eq ▸ hadj1)))
    obtain ⟨col0, ord0, _, hdir0, hvotes0, hstrict0⟩ :=
      exact_three_orders_of_block_ranks hloop_d rank hvote hblk
    let ord : Fin 3 → {v : M.Vertex // v ∈ S_disk} ≃ Fin S_disk.card :=
      fun i => (ord0 (π.symm i)).trans heqFin
    refine ⟨ord, ?_, ?_⟩
    · intro e hs ht
      have hv := hvotes0 ⟨e, hs, ht⟩
      have hcard_eq :
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i ⟨M.src e, hs⟩).1 < (ord i ⟨M.tgt e, ht⟩).1).card =
          (Finset.univ.filter fun k : Fin 3 =>
            (ord0 k ⟨M.src e, hs⟩).1 < (ord0 k ⟨M.tgt e, ht⟩).1).card := by
        refine Finset.card_bij (fun i _ => π.symm i)
          (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ord, Equiv.trans_apply,
              heqFin, finCongr_apply, Fin.val_cast] at hi ⊢; exact hi)
          (fun i₁ _ i₂ _ h => π.symm.injective h)
          (fun k hk => ⟨π k, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ord, Equiv.trans_apply,
              heqFin, finCongr_apply, Fin.val_cast, Equiv.symm_apply_apply] at hk ⊢
            exact hk, Equiv.symm_apply_apply π k⟩)
      rw [hcard_eq]; exact hv
    · intro i p q
      simp only [ord, Equiv.trans_apply, heqFin, finCongr_apply, Fin.val_cast]
      let k := π.symm i
      let p' := σ.symm p
      let q' := σ.symm q
      have hiff_root : (rootOrd i p).1 < (rootOrd i q).1 ↔ transProfileLt tCorner j k p' q' := by
        have h := hπ k p' q'
        simpa [rOrd', k, p', q', Equiv.apply_symm_apply] using h
      rw [hiff_root]
      have hrank_p : rank k ⟨rootV p, Finset.mem_union_left _ (hrootV_mem p)⟩ =
          transProfileRank tCorner j k p' := by
        simp only [rank, hrootV_mem p, ↓reduceDIte]
        have hcp : cornerOf (rootV p) (hrootV_mem p) = p' := by
          have := hcorner_spec p'; simpa [p'] using this
        rw [hcp]
      have hrank_q : rank k ⟨rootV q, Finset.mem_union_left _ (hrootV_mem q)⟩ =
          transProfileRank tCorner j k q' := by
        simp only [rank, hrootV_mem q, ↓reduceDIte]
        have hcq : cornerOf (rootV q) (hrootV_mem q) = q' := by
          have := hcorner_spec q'; simpa [q'] using this
        rw [hcq]
      -- Helper: `transProfileLt tCorner j k p' q' → ord0 k p < ord0 k q`!
      have hfwd : ∀ a₁ a₂ : Fin 3, transProfileLt tCorner j k (σ.symm a₁) (σ.symm a₂) →
          (ord0 k ⟨rootV a₁, Finset.mem_union_left _ (hrootV_mem a₁)⟩).1 <
          (ord0 k ⟨rootV a₂, Finset.mem_union_left _ (hrootV_mem a₂)⟩).1 := by
        intro a₁ a₂ hlt
        have hra1 : rank k ⟨rootV a₁, Finset.mem_union_left _ (hrootV_mem a₁)⟩ =
            transProfileRank tCorner j k (σ.symm a₁) := by
          simp only [rank, hrootV_mem a₁, ↓reduceDIte]
          rw [show cornerOf (rootV a₁) (hrootV_mem a₁) = σ.symm a₁ by simpa using hcorner_spec (σ.symm a₁)]
        have hra2 : rank k ⟨rootV a₂, Finset.mem_union_left _ (hrootV_mem a₂)⟩ =
            transProfileRank tCorner j k (σ.symm a₂) := by
          simp only [rank, hrootV_mem a₂, ↓reduceDIte]
          rw [show cornerOf (rootV a₂) (hrootV_mem a₂) = σ.symm a₂ by simpa using hcorner_spec (σ.symm a₂)]
        rcases hlt with hstr | ⟨heq_r, hlt_idx⟩
        · exact hstrict0 k _ _ (by rwa [hra1, hra2])
        · -- Tied in block `k` with `(σ.symm a₁).1 < (σ.symm a₂).1`, so there IS an arc `rootV a₁ → rootV a₂`!
          have hadj : (M.toDigraph hS).adj (rootV a₁) (rootV a₂) := by
            have h := (hσ (σ.symm a₁) (σ.symm a₂)).mpr hlt_idx
            simpa using h
          obtain ⟨e, hes, het⟩ := hadj
          let ed : E_d := ⟨e, hes.symm ▸ Finset.mem_union_left _ (hrootV_mem a₁),
            het.symm ▸ Finset.mem_union_left _ (hrootV_mem a₂)⟩
          have hd := hdir0 k ed
          -- Could `col0 ed = k`? If so, `ord0 k (dst ed) < ord0 k (src ed)`, meaning `rank k (dst ed) < rank k (src ed)`!
          -- Wait: by construction in `exact_three_orders_of_block_ranks`, `col0 ed = k ↔ rank k (dst ed) < rank k (src ed)`!
          -- Here `rank k (src ed) = rank k (dst ed)`! If `col0 ed = k`, then `rank k` disagrees with `hdir0`? Wait: check!
          -- No, `hdir0` doesn't say `col0 ed = k → rank <`, it says `if col0 ed = k then ord0 dst < ord0 src else ord0 src < ord0 dst`!
          -- Wait: check if `col0 ed` could equal `k` when `rank k src = rank k dst`!
          -- In `exact_three_orders_of_block_ranks`, EVERY `i` with `rank i src ≤ rank i dst` has `col0 ed ≠ i`?
          -- We know `(filter fun i => ord0 i src < ord0 i dst).card = 2`, and `rank i dst < rank i src` happens for
          -- AT LEAST 1 voter `i₀` (since `transProfileRank_votes` gives card 2 for `≤`, so card 1 for `>`!).
          -- For that unique voter `i₀` with `rank i₀ dst < rank i₀ src`, `hstrict0` forces `ord0 i₀ dst < ord0 i₀ src`,
          -- which forces `col0 ed = i₀`! Since `rank k src = rank k dst`, `k ≠ i₀`, so `col0 ed ≠ k`!!
          have hcol_ne : col0 ed ≠ k := by
            intro hck
            have hlt_rev : (ord0 k (dst_d ed)).1 < (ord0 k (src_d ed)).1 := by simpa [hck] using hd
            -- Find the voter `i₀` with `rank i₀ (dst_d ed) < rank i₀ (src_d ed)`.
            have hnot_le : ∃ i₀ : Fin 3, (rank i₀ (dst_d ed)).1 < (rank i₀ (src_d ed)).1 := by
              by_contra hall; push Not at hall
              have h3 : (Finset.univ.filter fun i : Fin 3 =>
                  (rank i (src_d ed)).1 ≤ (rank i (dst_d ed)).1) = Finset.univ := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hall i
              have hv := hvote ed
              rw [h3, Finset.card_univ, Fintype.card_fin] at hv
              omega
            obtain ⟨i₀, hi₀⟩ := hnot_le
            have hne_ik : i₀ ≠ k := by
              intro h; subst h
              have h1 : src_d ed = ⟨rootV a₁, Finset.mem_union_left _ (hrootV_mem a₁)⟩ := Subtype.ext hes
              have h2 : dst_d ed = ⟨rootV a₂, Finset.mem_union_left _ (hrootV_mem a₂)⟩ := Subtype.ext het
              rw [h1, h2, hra1, hra2, heq_r] at hi₀; exact lt_irrefl _ hi₀
            have hord_i0 : (ord0 i₀ (dst_d ed)).1 < (ord0 i₀ (src_d ed)).1 := hstrict0 i₀ _ _ hi₀
            have hci0 : col0 ed = i₀ := by
              by_contra hne
              have hd0 := hdir0 i₀ ed; simp only [hne, ↓reduceIte] at hd0; omega
            exact hne_ik (hci0.symm.trans hck)
          simp only [hcol_ne, ↓reduceIte] at hd
          have h1 : src_d ed = ⟨rootV a₁, Finset.mem_union_left _ (hrootV_mem a₁)⟩ := Subtype.ext hes
          have h2 : dst_d ed = ⟨rootV a₂, Finset.mem_union_left _ (hrootV_mem a₂)⟩ := Subtype.ext het
          rwa [h1, h2] at hd
      constructor
      · intro hlt
        by_contra hnt
        have hpq : p ≠ q := fun h => by subst h; exact lt_irrefl _ hlt
        -- `transProfileLt` is a strict total order (`rootOrd i` is linear and matches `transProfileLt`!),
        -- so `¬ transProfileLt p' q' ∧ p ≠ q → transProfileLt q' p'`!
        have hqp : transProfileLt tCorner j k q' p' := by
          have h := (hπ k q' p').mp
          have hne_r : (rootOrd i p).1 ≠ (rootOrd i q).1 := fun e => hpq ((rootOrd i).injective (Fin.ext e))
          have hnot_lt : ¬ (rootOrd i p).1 < (rootOrd i q).1 := fun h1 => hnt (hiff_root.mp h1)
          exact h (by simpa [rOrd', k, p', q', Equiv.apply_symm_apply] using (show (rootOrd i q).1 < (rootOrd i p).1 by omega))
        have hrev := hfwd q p hqp
        dsimp only [k, rootV] at hrev; omega
      · exact hfwd p q

/-- **Theorem 6 Base Case (Nonconstant 2-Coloring):**
On a vertex set `S_disk = {a, b, c} ∪ W` (`W` disjoint from `{a, b, c}`, cyclically `ZMod 3`-labeled)
where `{a, b, c}` is a triangle and EVERY root pair has at most one undirected common neighbor in `W`,
coloring `a, b` Blue (`1`) and `c` Red (`0`) extends to an acyclic 2-coloring on `S_disk` in which
EVERY undirected common neighbor of `{a, b}` in `W` receives Red (`0`)! -/
theorem rooted_triDisk_base_nonconstant_two_dicoloring (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    {a b c : M.Vertex} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (W : Finset M.Vertex)
    (hW_disj : Disjoint ({a, b, c} : Finset M.Vertex) W)
    (labO : M.Vertex → ZMod 3)
    (hlabO : IsCyclicLabeling M.src M.tgt {v | v ∈ W} labO)
    (hle1_ab : ∀ x₁ ∈ W, ∀ x₂ ∈ W,
      (M.toDigraph hS).undirAdj a x₁ → (M.toDigraph hS).undirAdj b x₁ →
      (M.toDigraph hS).undirAdj a x₂ → (M.toDigraph hS).undirAdj b x₂ → x₁ = x₂)
    (hle1_ac : ∀ x₁ ∈ W, ∀ x₂ ∈ W,
      (M.toDigraph hS).undirAdj a x₁ → (M.toDigraph hS).undirAdj c x₁ →
      (M.toDigraph hS).undirAdj a x₂ → (M.toDigraph hS).undirAdj c x₂ → x₁ = x₂)
    (hle1_bc : ∀ x₁ ∈ W, ∀ x₂ ∈ W,
      (M.toDigraph hS).undirAdj b x₁ → (M.toDigraph hS).undirAdj c x₁ →
      (M.toDigraph hS).undirAdj b x₂ → (M.toDigraph hS).undirAdj c x₂ → x₁ = x₂) :
    let S_disk : Finset M.Vertex := ({a, b, c} : Finset M.Vertex) ∪ W
    ∃ col : M.Vertex → Fin 2,
      col a = 1 ∧ col b = 1 ∧ col c = 0 ∧
      (M.toDigraph hS).IsAcyclicColoringOn S_disk 2 col ∧
      (∀ x ∈ W, (M.toDigraph hS).undirAdj a x → (M.toDigraph hS).undirAdj b x → col x = 0) := by
  intro S_disk
  let G := M.toDigraph hS
  have hnd : ∀ u v : M.Vertex, G.adj u v → ¬ G.adj v u := M.toDigraph_isOriented hS
  have hlabG : IsCyclicLabelingDigraph G {v | v ∈ W} labO :=
    (isCyclicLabeling_iff_digraph M hS _ labO).mp hlabO
  -- Extract the `≤ 1` forbidden label for each pair `{a, c}`, `{b, c}`, `{a, b}`.
  have hfac : ∃ l_ac : ZMod 3, ∀ x ∈ W, G.undirAdj a x → G.undirAdj c x → labO x = l_ac := by
    by_cases h : ∃ x ∈ W, G.undirAdj a x ∧ G.undirAdj c x
    · obtain ⟨x₀, hx₀, h1, h2⟩ := h
      exact ⟨labO x₀, fun x hx ha hc => congrArg labO (hle1_ac x hx x₀ hx₀ ha hc h1 h2)⟩
    · push Not at h; exact ⟨0, fun x hx ha hc => (h x hx ha hc).elim⟩
  have hfbc : ∃ l_bc : ZMod 3, ∀ x ∈ W, G.undirAdj b x → G.undirAdj c x → labO x = l_bc := by
    by_cases h : ∃ x ∈ W, G.undirAdj b x ∧ G.undirAdj c x
    · obtain ⟨x₀, hx₀, h1, h2⟩ := h
      exact ⟨labO x₀, fun x hx hb hc => congrArg labO (hle1_bc x hx x₀ hx₀ hb hc h1 h2)⟩
    · push Not at h; exact ⟨0, fun x hx hb hc => (h x hx hb hc).elim⟩
  have hfab : ∃ l_ab : ZMod 3, ∀ x ∈ W, G.undirAdj a x → G.undirAdj b x → labO x = l_ab := by
    by_cases h : ∃ x ∈ W, G.undirAdj a x ∧ G.undirAdj b x
    · obtain ⟨x₀, hx₀, h1, h2⟩ := h
      exact ⟨labO x₀, fun x hx ha hb => congrArg labO (hle1_ab x hx x₀ hx₀ ha hb h1 h2)⟩
    · push Not at h; exact ⟨0, fun x hx ha hb => (h x hx ha hb).elim⟩
  obtain ⟨l_ac, hl_ac⟩ := hfac
  obtain ⟨l_bc, hl_bc⟩ := hfbc
  obtain ⟨l_ab, hl_ab⟩ := hfab
  obtain ⟨f, hf_ac, hf_bc⟩ := exists_zmod3_avoiding_two l_ac l_bc
  obtain ⟨B, hB_f, hB_ab⟩ := exists_zmod3_avoiding_two f l_ab
  obtain ⟨R, hR_f, hR_B⟩ := exists_zmod3_avoiding_two f B
  have hcov3 : ∀ z : ZMod 3, z = f ∨ z = B ∨ z = R := by
    intro z
    by_contra h; push Not at h
    -- Four distinct elements `f, B, R, z` in `ZMod 3` (card 3) is impossible!
    have h4 : ({f, B, R, z} : Finset (ZMod 3)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hB_f.symm, hR_f.symm, Ne.symm h.1]),
        Finset.card_insert_of_notMem (by simp [hR_B.symm, Ne.symm h.2.1]),
        Finset.card_pair (Ne.symm h.2.2)]
    have hle : ({f, B, R, z} : Finset (ZMod 3)).card ≤ Fintype.card (ZMod 3) := Finset.card_le_univ _
    rw [ZMod.card] at hle; omega
  let col : M.Vertex → Fin 2 := fun v =>
    if v = a ∨ v = b then 1
    else if v = c then 0
    else if labO v = B then 1
    else if labO v = R then 0
    else if G.undirAdj c v then 1 else 0
  have hca_val : col a = 1 := by simp [col]
  have hcb_val : col b = 1 := by simp [col]
  have hcc_val : col c = 0 := by simp [col, hca, hbc.symm]
  have hW_ne : ∀ v ∈ W, v ≠ a ∧ v ≠ b ∧ v ≠ c := fun v hv => by
    have hnot := Finset.disjoint_right.mp hW_disj hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hnot
  -- Helper: acyclic on any set of size ≤ 2 in an oriented digraph.
  have hacyc_pair : ∀ (x y : M.Vertex), G.IsAcyclic ({x, y} : Finset M.Vertex) := by
    intro x y v hcyc
    obtain ⟨k, g, hk_pos, hg0, hgk, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp hcyc
    have hne01 : g 0 ≠ g 1 := fun h => G.loopless _ (h ▸ (hst 0 hk_pos).2.2)
    have hm0 : g 0 = x ∨ g 0 = y := by simpa using (hst 0 hk_pos).1
    have hm1 : g 1 = x ∨ g 1 = y := by simpa using (hst 0 hk_pos).2.1
    have hk2 : 2 ≤ k := by
      by_contra hlt; have hk1 : k = 1 := by omega
      rw [hk1] at hgk; exact hne01 (hg0.trans hgk.symm)
    have hm2 : g 2 = x ∨ g 2 = y := by simpa using (hst 1 (by omega)).2.1
    have hne12 : g 1 ≠ g 2 := fun h => G.loopless _ (h ▸ (hst 1 (by omega)).2.2)
    have h02 : g 0 = g 2 := by
      rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · exact (hne01 (h0.trans h1.symm)).elim
      · exact (hne01 (h0.trans h1.symm)).elim
      · exact h0.trans h2.symm
      · exact (hne12 (h1.trans h2.symm)).elim
      · exact (hne12 (h1.trans h2.symm)).elim
      · exact h0.trans h2.symm
      · exact (hne01 (h0.trans h1.symm)).elim
      · exact (hne01 (h0.trans h1.symm)).elim
    exact hnd (g 0) (g 1) (hst 0 hk_pos).2.2 (h02 ▸ (hst 1 (by omega)).2.2)
  refine ⟨col, hca_val, hcb_val, hcc_val, ?_, ?_⟩
  · intro k
    have hk_cases : k = 0 ∨ k = 1 := by rcases k with ⟨kv, hkv⟩; interval_cases kv <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hk_cases with rfl | rfl
    · -- **Red (`col = 0`)**: `H = {c}`, `W_0 = W.filter (col = 0)` has labels in `{R, f}`!
      let H : Finset M.Vertex := {c}
      let W0 : Finset M.Vertex := W.filter fun v => col v = 0
      have hfilt : S_disk.filter (fun v => col v = 0) = H ∪ W0 := by
        ext v; simp only [S_disk, H, W0, Finset.mem_filter, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨(rfl | rfl | rfl) | hvW, hc0⟩
          · rw [hca_val] at hc0; exact absurd hc0 (by decide)
          · rw [hcb_val] at hc0; exact absurd hc0 (by decide)
          · exact Or.inl rfl
          · exact Or.inr ⟨hvW, hc0⟩
        · rintro (rfl | ⟨hvW, hc0⟩)
          · exact ⟨Or.inl (Or.inr (Or.inr rfl)), hcc_val⟩
          · exact ⟨Or.inr hvW, hc0⟩
      rw [hfilt]
      refine isAcyclic_two_label_with_hubs G H W0 labO R f ?_ ?_ ?_ ?_ ?_
      · intro u v hu hv hadj
        exact hlabG u v (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 hadj
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvW, hc0⟩
        have hne := hW_ne v hvW
        rcases hcov3 (labO v) with h | h | h
        · exact Or.inr h
        · exfalso; simp only [col, hne.1, hne.2.1, hne.2.2, or_self, ↓reduceIte, h] at hc0
          exact absurd hc0 (by decide)
        · exact Or.inl h
      · intro v hv hlf h hh hadj
        rw [Finset.mem_singleton.mp hh] at hadj
        rcases Finset.mem_filter.mp hv with ⟨hvW, hc0⟩
        have hne := hW_ne v hvW
        simp only [col, hne.1, hne.2.1, hne.2.2, or_self, ↓reduceIte, hlf, hB_f.symm, hR_f.symm,
          hadj] at hc0
        exact absurd hc0 (by decide)
      · simpa [H] using hacyc_pair c c
      · intro h1 hh1 h2 hh2 v _ h1v hv2
        rw [Finset.mem_singleton.mp hh1] at h1v
        rw [Finset.mem_singleton.mp hh2] at hv2
        exact hnd c v h1v hv2
    · -- **Blue (`col = 1`)**: `H = {a, b}`, `W_1 = W.filter (col = 1)` has labels in `{B, f}`!
      let H : Finset M.Vertex := {a, b}
      let W1 : Finset M.Vertex := W.filter fun v => col v = 1
      have hfilt : S_disk.filter (fun v => col v = 1) = H ∪ W1 := by
        ext v; simp only [S_disk, H, W1, Finset.mem_filter, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨(rfl | rfl | rfl) | hvW, hc1⟩
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · rw [hcc_val] at hc1; exact absurd hc1 (by decide)
          · exact Or.inr ⟨hvW, hc1⟩
        · rintro ((rfl | rfl) | ⟨hvW, hc1⟩)
          · exact ⟨Or.inl (Or.inl rfl), hca_val⟩
          · exact ⟨Or.inl (Or.inr (Or.inl rfl)), hcb_val⟩
          · exact ⟨Or.inr hvW, hc1⟩
      rw [hfilt]
      refine isAcyclic_two_label_with_hubs G H W1 labO B f ?_ ?_ ?_ (hacyc_pair a b) ?_
      · intro u v hu hv hadj
        exact hlabG u v (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 hadj
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvW, hc1⟩
        have hne := hW_ne v hvW
        rcases hcov3 (labO v) with h | h | h
        · exact Or.inr h
        · exact Or.inl h
        · exfalso; simp only [col, hne.1, hne.2.1, hne.2.2, or_self, ↓reduceIte, h, hR_B] at hc1
          exact absurd hc1 (by decide)
      · intro v hv hlf h hh hadj
        rcases Finset.mem_filter.mp hv with ⟨hvW, hc1⟩
        have hne := hW_ne v hvW
        have hcv : G.undirAdj c v := by
          by_contra hnc
          simp only [col, hne.1, hne.2.1, hne.2.2, or_self, ↓reduceIte, hlf, hB_f.symm, hR_f.symm,
            hnc] at hc1
          exact absurd hc1 (by decide)
        rcases Finset.mem_insert.mp hh with rfl | hh'
        · exact hf_ac (hlf.symm.trans (hl_ac v hvW hadj hcv))
        · rw [Finset.mem_singleton.mp hh'] at hadj
          exact hf_bc (hlf.symm.trans (hl_bc v hvW hadj hcv))
      · intro h1 hh1 h2 hh2 v hvW1 h1v hv2
        rcases Finset.mem_filter.mp hvW1 with ⟨hvW, hc1⟩
        have hne := hW_ne v hvW
        -- First `v` must have label `B` (since `f`-Blue doesn't touch `{a, b}`, and `R` is Red!).
        have hlvB : labO v = B := by
          rcases hcov3 (labO v) with h | h | h
          · exfalso
            have hcv : G.undirAdj c v := by
              by_contra hnc
              simp only [col, hne.1, hne.2.1, hne.2.2, or_self, ↓reduceIte, h, hB_f.symm, hR_f.symm,
                hnc] at hc1
              exact absurd hc1 (by decide)
            rcases Finset.mem_insert.mp hh1 with rfl | hh1'
            · exact hf_ac (h.symm.trans (hl_ac v hvW (Or.inl h1v) hcv))
            · rw [Finset.mem_singleton.mp hh1'] at h1v
              exact hf_bc (h.symm.trans (hl_bc v hvW (Or.inl h1v) hcv))
          · exact h
          · exfalso; simp only [col, hne.1, hne.2.1, hne.2.2, or_self, ↓reduceIte, h, hR_B] at hc1
            exact absurd hc1 (by decide)
        rcases Finset.mem_insert.mp hh1 with rfl | hh1' <;>
          rcases Finset.mem_insert.mp hh2 with rfl | hh2'
        · exact hnd _ v h1v hv2
        · rw [Finset.mem_singleton.mp hh2'] at hv2
          exact hB_ab (hlvB.symm.trans (hl_ab v hvW (Or.inl h1v) (Or.inr hv2)))
        · rw [Finset.mem_singleton.mp hh1'] at h1v
          exact hB_ab (hlvB.symm.trans (hl_ab v hvW (Or.inr hv2) (Or.inl h1v)))
        · rw [Finset.mem_singleton.mp hh1'] at h1v
          rw [Finset.mem_singleton.mp hh2'] at hv2
          exact hnd b v h1v hv2
  · -- Every `{a, b}` common neighbor `x ∈ W` receives color `0`!
    intro x hxW hax hbx
    have hne := hW_ne x hxW
    have hlx_ne_B : labO x ≠ B := fun h => hB_ab (h.symm.trans (hl_ab x hxW hax hbx))
    simp only [col, hne.1, hne.2.1, hne.2.2, or_self, ↓reduceIte, hlx_ne_B]
    split_ifs with hlR hcx
    · rfl
    · exfalso
      have hlf : labO x = f := by
        rcases hcov3 (labO x) with h | h | h
        · exact h
        · exact (hlx_ne_B h).elim
        · exact (hlR h).elim
      exact hf_ac (hlf.symm.trans (hl_ac x hxW hax hcx))
    · rfl

/-- Helper: undirected adjacency in `M.toDigraph hS` yields a dart `d` from `u` to `v`. -/
lemma exists_dart_of_undirAdj (M : OrientedCombMap D) (hS : M.IsSimpleMap) {u v : M.Vertex}
    (h : (M.toDigraph hS).undirAdj u v) :
    ∃ d : D, M.vertOf d = u ∧ M.vertOf (M.α d) = v := by
  rcases h with ⟨e, hs, ht⟩ | ⟨e, hs, ht⟩
  · exact ⟨e.1, hs, ht⟩
  · exact ⟨M.α e.1, ht, by rw [M.α_invol]; exact hs⟩

/-- Helper: any two corners of a `TriShore` are undirectedly adjacent in `M.toDigraph hS`. -/
lemma triShore_corners_undirAdj (M : OrientedCombMap D) (hS : M.IsSimpleMap) {a b c : M.Vertex}
    (T : TriShore M.toCombMap a b c) {p q : M.Vertex}
    (hp : p ∈ ({a, b, c} : Finset M.Vertex)) (hq : q ∈ ({a, b, c} : Finset M.Vertex))
    (hpq : p ≠ q) :
    (M.toDigraph hS).undirAdj p q := by
  obtain ⟨i, hi⟩ := T.edge_on_bdry hp hq hpq
  have hof_dart : ∀ d : D, M.vertOf d = p → M.vertOf (M.α d) = q →
      (M.toDigraph hS).undirAdj p q := fun d h1 h2 => by
    by_cases hd : M.dir d = true
    · exact Or.inl ⟨⟨d, hd⟩, h1, h2⟩
    · exact Or.inr ⟨⟨M.α d, by rw [M.dir_α, Bool.eq_false_iff.mpr hd]; rfl⟩,
        h2, by simp [OrientedCombMap.tgt, M.α_invol, h1]⟩
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hof_dart (T.cyc i) h1 h2
  · exact (hof_dart (M.α (T.cyc i)) h2 (by rw [M.α_invol]; exact h1))

/-- Helper: if no strictly smaller triangular disk inside `T` contains any vertex of `W`,
then every pair of distinct root corners has at most one undirected common neighbor in `W`! -/
lemma le_one_common_of_no_triShore_split (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a b c : M.Vertex} (T : TriShore M.toCombMap a b c) (W : Finset M.Vertex)
    (hW_sub : W ⊆ T.intVerts)
    (hnosplit : ∀ (p q : Fin 3) (x : M.Vertex), p ≠ q → x ∈ W →
      ∀ U : TriShore M.toCombMap (![a, b, c] p) (![a, b, c] q) x,
        U.faces ⊂ T.faces → U.intVerts ⊆ T.intVerts → (W ∩ U.intVerts).Nonempty →
        ∃ r : Fin 3, r ≠ p ∧ r ≠ q ∧ ![a, b, c] r ∈ U.intVerts) :
    ∀ p q : Fin 3, p ≠ q → ∀ x₁ ∈ W, ∀ x₂ ∈ W,
      (M.toDigraph hS).undirAdj (![a, b, c] p) x₁ → (M.toDigraph hS).undirAdj (![a, b, c] q) x₁ →
      (M.toDigraph hS).undirAdj (![a, b, c] p) x₂ → (M.toDigraph hS).undirAdj (![a, b, c] q) x₂ →
      x₁ = x₂ := by
  let rootV : Fin 3 → M.Vertex := ![a, b, c]
  have hrootV_inj : Function.Injective rootV := fun i j hij => by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [rootV, T.hab, T.hbc, T.hca, T.hab.symm, T.hbc.symm, T.hca.symm] at hij ⊢
  intro p q hpq x₁ hx1 x₂ hx2 ha1 hb1 ha2 hb2
  by_contra hne
  obtain ⟨r, hrp, hrq, hr_uniq, hR_eq⟩ : ∃ r : Fin 3, r ≠ p ∧ r ≠ q ∧
      (∀ r' : Fin 3, r' ≠ p → r' ≠ q → r' = r) ∧
      ({a, b, c} : Finset M.Vertex) = {rootV p, rootV q, rootV r} := by
    rcases fin3_cases p with rfl | rfl | rfl <;> rcases fin3_cases q with rfl | rfl | rfl
    · exact (hpq rfl).elim
    · exact ⟨2, by decide, by decide, fun r' h1 h2 => by rcases fin3_cases r' with rfl | rfl | rfl <;> simp_all, by ext v; simp [rootV]⟩
    · exact ⟨1, by decide, by decide, fun r' h1 h2 => by rcases fin3_cases r' with rfl | rfl | rfl <;> simp_all, by ext v; simp [rootV]; tauto⟩
    · exact ⟨2, by decide, by decide, fun r' h1 h2 => by rcases fin3_cases r' with rfl | rfl | rfl <;> simp_all, by ext v; simp [rootV]; tauto⟩
    · exact (hpq rfl).elim
    · exact ⟨0, by decide, by decide, fun r' h1 h2 => by rcases fin3_cases r' with rfl | rfl | rfl <;> simp_all, by ext v; simp [rootV]; tauto⟩
    · exact ⟨1, by decide, by decide, fun r' h1 h2 => by rcases fin3_cases r' with rfl | rfl | rfl <;> simp_all, by ext v; simp [rootV]; tauto⟩
    · exact ⟨0, by decide, by decide, fun r' h1 h2 => by rcases fin3_cases r' with rfl | rfl | rfl <;> simp_all, by ext v; simp [rootV]; tauto⟩
    · exact (hpq rfl).elim
  have hvpq : rootV p ≠ rootV q := fun h => hpq (hrootV_inj h)
  have hvqr : rootV q ≠ rootV r := fun h => hrq.symm (hrootV_inj h)
  have hvrp : rootV r ≠ rootV p := fun h => hrp (hrootV_inj h)
  let T' : TriShore M.toCombMap (rootV p) (rootV q) (rootV r) := T.perm hvpq hvqr hvrp hR_eq
  obtain ⟨i_pq, hi_pq⟩ := T'.edge_on_bdry (by simp) (by simp) hvpq
  have hd_pq_cr := (T'.hcross (T'.cyc i_pq)).mpr ⟨i_pq, rfl⟩
  have mkU : ∀ x ∈ W, (M.toDigraph hS).undirAdj (rootV p) x → (M.toDigraph hS).undirAdj (rootV q) x →
      ∃ U : TriShore M.toCombMap (rootV p) (rootV q) x,
        U.faces ⊂ T.faces ∧ U.intVerts ⊆ T.intVerts ∧ rootV r ∉ U.intVerts := by
    intro x hxW hpx hqx
    have hx_nb : x ∉ ({rootV p, rootV q, rootV r} : Finset M.Vertex) :=
      hR_eq ▸ T.not_mem_bdry_of_mem_intVerts (hW_sub hxW)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_nb
    obtain ⟨d1, hd1⟩ := exists_dart_of_undirAdj M hS (triShore_corners_undirAdj M hS T' (by simp) (by simp) hvpq)
    obtain ⟨d2, hd2⟩ := exists_dart_of_undirAdj M hS hqx
    obtain ⟨d3, hd3⟩ := exists_dart_of_undirAdj M hS hpx.symm
    obtain ⟨U, hUr⟩ := exists_triShore_avoiding M hconn hP hvpq (Ne.symm hx_nb.2.1) hx_nb.1
      d1 d2 d3 hd1 hd2 hd3 (rootV r) (by simp [hvrp, hvqr.symm, Ne.symm hx_nb.2.2])
    have hx_Ti : x ∈ T'.intVerts := by
      have := hW_sub hxW; simpa [T', TriShore.perm, TriShore.intVerts, hR_eq] using this
    have ⟨hss, hsint⟩ := triShore_subset_of_mem_int M hconn hS T' hx_Ti U hUr
    refine ⟨U, hss, fun v hv => ?_, hUr⟩
    have hv' := hsint hv
    simpa [T', TriShore.perm, TriShore.intVerts, hR_eq] using hv'
  obtain ⟨U₁, hU1_ss, hU1_int, hU1_r⟩ := mkU x₁ hx1 ha1 hb1
  obtain ⟨U₂, hU2_ss, hU2_int, hU2_r⟩ := mkU x₂ hx2 ha2 hb2
  have hside1 : M.faceOf (M.α (T'.cyc i_pq)) ∉ U₁.faces := fun h => hd_pq_cr.2 (hU1_ss.1 h)
  have hside2 : M.faceOf (M.α (T'.cyc i_pq)) ∉ U₂.faces := fun h => hd_pq_cr.2 (hU2_ss.1 h)
  have htrich : x₂ ∈ U₁.intVerts ∨ x₁ ∈ U₂.intVerts := by
    rcases hi_pq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact triShore_same_side_trichotomy M hconn hS hne (T'.cyc i_pq) ⟨h1, h2⟩ U₁ U₂ hside1 hside2
    · let U₁' := U₁.perm hvpq.symm U₁.hca.symm U₁.hbc.symm (by ext v; simp; tauto)
      let U₂' := U₂.perm hvpq.symm U₂.hca.symm U₂.hbc.symm (by ext v; simp; tauto)
      have htr := triShore_same_side_trichotomy M hconn hS hne (T'.cyc i_pq) ⟨h1, h2⟩ U₁' U₂' hside1 hside2
      rwa [U₁.perm_intVerts, U₂.perm_intVerts] at htr
  rcases htrich with h2in1 | h1in2
  · obtain ⟨r', h1, h2, h3⟩ := hnosplit p q x₁ hpq hx1 U₁ hU1_ss hU1_int ⟨x₂, Finset.mem_inter.mpr ⟨hx2, h2in1⟩⟩
    exact hU1_r ((hr_uniq r' h1 h2) ▸ h3)
  · obtain ⟨r', h1, h2, h3⟩ := hnosplit p q x₂ hpq hx2 U₂ hU2_ss hU2_int ⟨x₁, Finset.mem_inter.mpr ⟨hx1, h1in2⟩⟩
    exact hU2_r ((hr_uniq r' h1 h2) ▸ h3)

/-- **Theorem 6 Disk Induction (Exact Rooted 3-Orders):**
Inside ANY `TriShore M a b c`, for ANY subset `W ⊆ T.intVerts` cyclically `ZMod 3`-labeled,
EVERY exact labeled 3-order triple `rootOrd` on `{a, b, c}` extends to an exact 2-of-3 triple on
`{a, b, c} ∪ W`! -/
theorem rooted_triDisk_exact_three_orders (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (n : ℕ) :
    ∀ {a b c : M.Vertex} (T : TriShore M.toCombMap a b c) (W : Finset M.Vertex),
      W.card ≤ n → W ⊆ T.intVerts →
      ∀ (labO : M.Vertex → ZMod 3), IsCyclicLabeling M.src M.tgt {v | v ∈ W} labO →
      ∀ (rootOrd : Fin 3 → Fin 3 ≃ Fin 3),
        IsExactTripleOn (fun p q : Fin 3 => (M.toDigraph hS).adj (![a, b, c] p) (![a, b, c] q)) rootOrd →
        let S_disk : Finset M.Vertex := ({a, b, c} : Finset M.Vertex) ∪ W
        ∃ ord : Fin 3 → {v : M.Vertex // v ∈ S_disk} ≃ Fin S_disk.card,
          (∀ (e : M.FwdDarts) (hs : M.src e ∈ S_disk) (ht : M.tgt e ∈ S_disk),
            (Finset.univ.filter fun i : Fin 3 =>
              (ord i ⟨M.src e, hs⟩).1 < (ord i ⟨M.tgt e, ht⟩).1).card = 2) ∧
          (∀ (i p q : Fin 3),
            (ord i ⟨![a, b, c] p, Finset.mem_union_left _ (by rcases fin3_cases p with rfl | rfl | rfl <;> simp)⟩).1 <
            (ord i ⟨![a, b, c] q, Finset.mem_union_left _ (by rcases fin3_cases q with rfl | rfl | rfl <;> simp)⟩).1 ↔
            (rootOrd i p).1 < (rootOrd i q).1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c T W hWn hW_sub labO hlabO rootOrd hex S_disk
    let rootV : Fin 3 → M.Vertex := ![a, b, c]
    have hW_disj : Disjoint ({a, b, c} : Finset M.Vertex) W :=
      Finset.disjoint_right.mpr fun v hv => T.not_mem_bdry_of_mem_intVerts (hW_sub hv)
    -- Check if there is a splitting triangle `{rootV p, rootV q, x}` with `x ∈ W` and `(W ∩ U.intVerts).Nonempty`.
    by_cases hsplit : ∃ (p q : Fin 3) (x : M.Vertex), p ≠ q ∧ x ∈ W ∧
        ∃ U : TriShore M.toCombMap (rootV p) (rootV q) x,
          U.faces ⊂ T.faces ∧ U.intVerts ⊆ T.intVerts ∧ (W ∩ U.intVerts).Nonempty ∧
          (∀ r : Fin 3, r ≠ p → r ≠ q → rootV r ∉ U.intVerts)
    · obtain ⟨p, q, x, hpq, hxW, U, hU_ssub, hU_int, hWU_ne, hthird⟩ := hsplit
      -- Identify the third root corner `r`.
      obtain ⟨r, hrp, hrq, hR_eq⟩ : ∃ r : Fin 3, r ≠ p ∧ r ≠ q ∧
          ({a, b, c} : Finset M.Vertex) = {rootV p, rootV q, rootV r} := by
        rcases fin3_cases p with rfl | rfl | rfl <;> rcases fin3_cases q with rfl | rfl | rfl
        · exact (hpq rfl).elim
        · exact ⟨2, by decide, by decide, by ext v; simp [rootV]⟩
        · exact ⟨1, by decide, by decide, by ext v; simp [rootV]; tauto⟩
        · exact ⟨2, by decide, by decide, by ext v; simp [rootV]; tauto⟩
        · exact (hpq rfl).elim
        · exact ⟨0, by decide, by decide, by ext v; simp [rootV]; tauto⟩
        · exact ⟨1, by decide, by decide, by ext v; simp [rootV]; tauto⟩
        · exact ⟨0, by decide, by decide, by ext v; simp [rootV]; tauto⟩
        · exact (hpq rfl).elim
      let W₁ : Finset M.Vertex := W ∩ U.intVerts
      let W₂ : Finset M.Vertex := W \ U.intVerts
      have hx_not_U : x ∉ U.intVerts := fun h => U.not_mem_bdry_of_mem_intVerts h (by simp)
      have hx_W2 : x ∈ W₂ := Finset.mem_sdiff.mpr ⟨hxW, hx_not_U⟩
      have hW1_lt : W₁.card < W.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun h => hx_not_U (Finset.mem_inter.mp (h ▸ hxW)).2⟩)
      have hW2_lt : W₂.card < W.card := by
        obtain ⟨y, hy⟩ := hWU_ne
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h ▸ (Finset.mem_inter.mp hy).1)).2 (Finset.mem_inter.mp hy).2⟩)
      -- Solve `W₂` on `T`!
      obtain ⟨ord₂, hvotes₂, hmatch₂⟩ := ih W₂.card (by omega) T W₂ le_rfl
        (Finset.sdiff_subset.trans hW_sub) labO
        (fun e hs ht => hlabO e (Finset.mem_sdiff.mp hs).1 (Finset.mem_sdiff.mp ht).1) rootOrd hex
      let S₂ : Finset M.Vertex := ({a, b, c} : Finset M.Vertex) ∪ W₂
      let S₁ : Finset M.Vertex := ({rootV p, rootV q, x} : Finset M.Vertex) ∪ W₁
      let subV : Fin 3 → M.Vertex := ![rootV p, rootV q, x]
      have hsubV_S2 : ∀ k : Fin 3, subV k ∈ S₂ := fun k => by
        rcases fin3_cases k with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (by rcases fin3_cases p with rfl | rfl | rfl <;> simp [subV, rootV])
        · exact Finset.mem_union_left _ (by rcases fin3_cases q with rfl | rfl | rfl <;> simp [subV, rootV])
        · exact Finset.mem_union_right _ hx_W2
      have hsubV_inj : Function.Injective subV := by
        intro k1 k2 h
        rcases fin3_cases k1 with rfl | rfl | rfl <;> rcases fin3_cases k2 with rfl | rfl | rfl <;>
          simp [subV, U.hab, U.hbc, U.hca, U.hab.symm, U.hbc.symm, U.hca.symm] at h ⊢
      let subRootOrd : Fin 3 → Fin 3 ≃ Fin 3 := fun i =>
        rankFin3 (fun k => (ord₂ i ⟨subV k, hsubV_S2 k⟩).1)
      have hsubRoot_iff : ∀ i k₁ k₂ : Fin 3,
          (subRootOrd i k₁).1 < (subRootOrd i k₂).1 ↔
          (ord₂ i ⟨subV k₁, hsubV_S2 k₁⟩).1 < (ord₂ i ⟨subV k₂, hsubV_S2 k₂⟩).1 := fun i =>
        rankFin3_lt_iff _ fun k₁ k₂ h =>
          hsubV_inj (congrArg Subtype.val ((ord₂ i).injective (Fin.ext h)))
      have hsub_ex : IsExactTripleOn (fun k₁ k₂ : Fin 3 => (M.toDigraph hS).adj (subV k₁) (subV k₂)) subRootOrd := by
        intro k₁ k₂ ⟨e, hes, het⟩
        have hv := hvotes₂ e (hes.symm ▸ hsubV_S2 k₁) (het.symm ▸ hsubV_S2 k₂)
        convert hv using 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hsubRoot_iff]
        have h1 : (⟨subV k₁, hsubV_S2 k₁⟩ : {v : M.Vertex // v ∈ S₂}) = ⟨M.src e, hes.symm ▸ hsubV_S2 k₁⟩ :=
          Subtype.ext hes.symm
        have h2 : (⟨subV k₂, hsubV_S2 k₂⟩ : {v : M.Vertex // v ∈ S₂}) = ⟨M.tgt e, het.symm ▸ hsubV_S2 k₂⟩ :=
          Subtype.ext het.symm
        rw [h1, h2]
      -- Solve `W₁` on `U` with `subRootOrd`!
      obtain ⟨ord₁, hvotes₁, hmatch₁⟩ := ih W₁.card (by omega) U W₁ le_rfl
        Finset.inter_subset_right labO
        (fun e hs ht => hlabO e (Finset.mem_inter.mp hs).1 (Finset.mem_inter.mp ht).1) subRootOrd hsub_ex
      -- Verify `S₁ ∪ S₂ = S_disk`, `S₁ ∩ S₂ = {rootV p, rootV q, x}`, and no cross edges!
      have hunion : S₁ ∪ S₂ = S_disk := by
        ext v; simp only [S₁, S₂, S_disk, W₁, W₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (((rfl | rfl | rfl) | ⟨hvW, _⟩) | (hvR | ⟨hvW, _⟩))
          · exact Or.inl (by rcases fin3_cases p with rfl | rfl | rfl <;> simp [rootV])
          · exact Or.inl (by rcases fin3_cases q with rfl | rfl | rfl <;> simp [rootV])
          · exact Or.inr hxW
          · exact Or.inr hvW
          · exact Or.inl hvR
          · exact Or.inr hvW
        · rintro (hvR | hvW)
          · exact Or.inr (Or.inl hvR)
          · by_cases hvU : v ∈ U.intVerts
            · exact Or.inl (Or.inr ⟨hvW, hvU⟩)
            · exact Or.inr (Or.inr ⟨hvW, hvU⟩)
      have hinter_eq : ∀ v, v ∈ S₁ → v ∈ S₂ → v = rootV p ∨ v = rootV q ∨ v = x := by
        intro v hv1 hv2
        rcases Finset.mem_union.mp hv1 with hvUbd | hvW1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hvUbd; exact hvUbd
        · exfalso
          rcases Finset.mem_inter.mp hvW1 with ⟨hvW, hvUi⟩
          rcases Finset.mem_union.mp hv2 with hvR | hvW2
          · exact Finset.disjoint_left.mp hW_disj hvR hvW
          · exact (Finset.mem_sdiff.mp hvW2).2 hvUi
      have hnocross : ∀ u ∈ S₁, u ∉ S₂ → ∀ v ∈ S₂, v ∉ S₁ →
          ∀ d : D, ¬ (M.vertOf d = u ∧ M.vertOf (M.α d) = v) := by
        intro u hu1 huN2 v hv2 hvN1 d
        have hu_Ui : u ∈ U.intVerts := by
          rcases Finset.mem_union.mp hu1 with hb | hw
          · exfalso; apply huN2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl
            · exact hsubV_S2 0
            · exact hsubV_S2 1
            · exact hsubV_S2 2
          · exact (Finset.mem_inter.mp hw).2
        have hv_Uc : v ∈ U.compl.intVerts := by
          have hv_nb : v ∉ ({rootV p, rootV q, x} : Finset M.Vertex) :=
            fun h => hvN1 (Finset.mem_union_left _ h)
          refine (U.mem_compl_intVerts_iff hv_nb).mpr ?_
          intro hvUi
          rcases Finset.mem_union.mp hv2 with hvR | hvW2
          · rw [hR_eq] at hvR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvR
            rcases hvR with rfl | rfl | rfl
            · exact hv_nb (by simp)
            · exact hv_nb (by simp)
            · exact hthird r hrp hrq hvUi
          · exact (Finset.mem_sdiff.mp hvW2).2 hvUi
        exact U.no_cross_edge hu_Ui hv_Uc d
      -- Glue `ord₁ i` and `ord₂ i` for each `i : Fin 3`!
      have hglue_ex : ∀ i : Fin 3, ∃ ord_i : {v : M.Vertex // v ∈ S₁ ∪ S₂} ≃ Fin (S₁ ∪ S₂).card,
          (∀ (u v : M.Vertex) (hu : u ∈ S₁) (hv : v ∈ S₁),
            (ord_i ⟨u, Finset.mem_union_left _ hu⟩).1 < (ord_i ⟨v, Finset.mem_union_left _ hv⟩).1 ↔
            (ord₁ i ⟨u, hu⟩).1 < (ord₁ i ⟨v, hv⟩).1) ∧
          (∀ (u v : M.Vertex) (hu : u ∈ S₂) (hv : v ∈ S₂),
            (ord_i ⟨u, Finset.mem_union_right _ hu⟩).1 < (ord_i ⟨v, Finset.mem_union_right _ hv⟩).1 ↔
            (ord₂ i ⟨u, hu⟩).1 < (ord₂ i ⟨v, hv⟩).1) := by
        intro i
        refine glue_orders_of_agreeing_overlap S₁ S₂ (ord₁ i) (ord₂ i) ?_
        intro u v hu1 hv1 hu2 hv2
        have hku : ∃ k : Fin 3, subV k = u := by
          rcases hinter_eq u hu1 hu2 with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        have hkv : ∃ k : Fin 3, subV k = v := by
          rcases hinter_eq v hv1 hv2 with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        obtain ⟨k₁, rfl⟩ := hku
        obtain ⟨k₂, rfl⟩ := hkv
        exact (hmatch₁ i k₁ k₂).trans (hsubRoot_iff i k₁ k₂)
      let ordU : Fin 3 → {v : M.Vertex // v ∈ S₁ ∪ S₂} ≃ Fin (S₁ ∪ S₂).card :=
        fun i => (hglue_ex i).choose
      have hordU_spec : ∀ i : Fin 3,
          (∀ (u v : M.Vertex) (hu : u ∈ S₁) (hv : v ∈ S₁),
            (ordU i ⟨u, Finset.mem_union_left _ hu⟩).1 < (ordU i ⟨v, Finset.mem_union_left _ hv⟩).1 ↔
            (ord₁ i ⟨u, hu⟩).1 < (ord₁ i ⟨v, hv⟩).1) ∧
          (∀ (u v : M.Vertex) (hu : u ∈ S₂) (hv : v ∈ S₂),
            (ordU i ⟨u, Finset.mem_union_right _ hu⟩).1 < (ordU i ⟨v, Finset.mem_union_right _ hv⟩).1 ↔
            (ord₂ i ⟨u, hu⟩).1 < (ord₂ i ⟨v, hv⟩).1) := fun i => (hglue_ex i).choose_spec
      let eSub : {v : M.Vertex // v ∈ S_disk} ≃ {v : M.Vertex // v ∈ S₁ ∪ S₂} :=
        Equiv.subtypeEquivRight fun v => by rw [hunion]
      let eFin : Fin (S₁ ∪ S₂).card ≃ Fin S_disk.card := finCongr (congrArg Finset.card hunion)
      let ord : Fin 3 → {v : M.Vertex // v ∈ S_disk} ≃ Fin S_disk.card :=
        fun i => (eSub.trans (ordU i)).trans eFin
      refine ⟨ord, ?_, ?_⟩
      · intro e hs ht
        have hs' : M.src e ∈ S₁ ∪ S₂ := hunion.symm ▸ hs
        have ht' : M.tgt e ∈ S₁ ∪ S₂ := hunion.symm ▸ ht
        have hboth : (M.src e ∈ S₁ ∧ M.tgt e ∈ S₁) ∨ (M.src e ∈ S₂ ∧ M.tgt e ∈ S₂) := by
          by_cases hs1 : M.src e ∈ S₁ <;> by_cases ht1 : M.tgt e ∈ S₁
          · exact Or.inl ⟨hs1, ht1⟩
          · have ht2 : M.tgt e ∈ S₂ := (Finset.mem_union.mp ht').resolve_left ht1
            by_cases hs2 : M.src e ∈ S₂
            · exact Or.inr ⟨hs2, ht2⟩
            · exact (hnocross _ hs1 hs2 _ ht2 ht1 e.1 ⟨rfl, rfl⟩).elim
          · have hs2 : M.src e ∈ S₂ := (Finset.mem_union.mp hs').resolve_left hs1
            by_cases ht2 : M.tgt e ∈ S₂
            · exact Or.inr ⟨hs2, ht2⟩
            · exact (hnocross _ ht1 ht2 _ hs2 hs1 (M.α e.1) ⟨rfl, by rw [M.α_invol]; rfl⟩).elim
          · exact Or.inr ⟨(Finset.mem_union.mp hs').resolve_left hs1,
              (Finset.mem_union.mp ht').resolve_left ht1⟩
        rcases hboth with ⟨hs1, ht1⟩ | ⟨hs2, ht2⟩
        · convert hvotes₁ e hs1 ht1 using 2; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ord, Equiv.trans_apply, eFin,
            finCongr_apply, Fin.val_cast, eSub]
          exact (hordU_spec i).1 _ _ hs1 ht1
        · convert hvotes₂ e hs2 ht2 using 2; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ord, Equiv.trans_apply, eFin,
            finCongr_apply, Fin.val_cast, eSub]
          exact (hordU_spec i).2 _ _ hs2 ht2
      · intro i k₁ k₂
        simp only [ord, Equiv.trans_apply, eFin, finCongr_apply, Fin.val_cast, eSub]
        have hk1 : rootV k₁ ∈ S₂ := Finset.mem_union_left _ (by rcases fin3_cases k₁ with rfl | rfl | rfl <;> simp [rootV])
        have hk2 : rootV k₂ ∈ S₂ := Finset.mem_union_left _ (by rcases fin3_cases k₂ with rfl | rfl | rfl <;> simp [rootV])
        exact ((hordU_spec i).2 _ _ hk1 hk2).trans (hmatch₂ i k₁ k₂)
    · -- **Base case (no split exists):** every root pair has `≤ 1` common neighbor in `W`!
      push Not at hsplit
      have hle1 := le_one_common_of_no_triShore_split M hconn hP hS T W hW_sub hsplit
      exact rooted_triDisk_base_exact_three_orders M hS T.hab T.hbc T.hca
        (triShore_corners_undirAdj M hS T (by simp) (by simp) T.hab)
        (triShore_corners_undirAdj M hS T (by simp) (by simp) T.hbc)
        (triShore_corners_undirAdj M hS T (by simp) (by simp) T.hca)
        W hW_disj labO hlabO hle1 rootOrd hex

/-- **Theorem 6 Disk Induction (Nonconstant 2-Coloring):**
Inside ANY `TriShore M a b c`, for ANY `W ⊆ T.intVerts` cyclically `ZMod 3`-labeled, coloring
`a, b` Blue (`1`) and `c` Red (`0`) extends to an acyclic 2-coloring on `{a, b, c} ∪ W` in which
EVERY undirected common neighbor of `{a, b}` in `W` receives Red (`0`)! -/
theorem rooted_triDisk_nonconstant_two_dicoloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (n : ℕ) :
    ∀ {a b c : M.Vertex} (T : TriShore M.toCombMap a b c) (W : Finset M.Vertex),
      W.card ≤ n → W ⊆ T.intVerts →
      ∀ (labO : M.Vertex → ZMod 3), IsCyclicLabeling M.src M.tgt {v | v ∈ W} labO →
        let S_disk : Finset M.Vertex := ({a, b, c} : Finset M.Vertex) ∪ W
        ∃ col : M.Vertex → Fin 2,
          col a = 1 ∧ col b = 1 ∧ col c = 0 ∧
          (M.toDigraph hS).IsAcyclicColoringOn S_disk 2 col ∧
          (∀ x ∈ W, (M.toDigraph hS).undirAdj a x → (M.toDigraph hS).undirAdj b x → col x = 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c T W hWn hW_sub labO hlabO S_disk
    let G := M.toDigraph hS
    have hnd : ∀ u v : M.Vertex, G.adj u v → ¬ G.adj v u := M.toDigraph_isOriented hS
    have hW_disj : Disjoint ({a, b, c} : Finset M.Vertex) W :=
      Finset.disjoint_right.mpr fun v hv => T.not_mem_bdry_of_mem_intVerts (hW_sub hv)
    let rootV : Fin 3 → M.Vertex := ![a, b, c]
    by_cases hsplit : ∃ (p q : Fin 3) (x : M.Vertex), p ≠ q ∧ x ∈ W ∧
        ∃ U : TriShore M.toCombMap (rootV p) (rootV q) x,
          U.faces ⊂ T.faces ∧ U.intVerts ⊆ T.intVerts ∧ (W ∩ U.intVerts).Nonempty ∧
          (∀ r : Fin 3, r ≠ p → r ≠ q → rootV r ∉ U.intVerts)
    · obtain ⟨p, q, x, hpq, hxW, U, hU_ssub, hU_int, hWU_ne, hthird⟩ := hsplit
      obtain ⟨r, hrp, hrq, hR_eq⟩ : ∃ r : Fin 3, r ≠ p ∧ r ≠ q ∧
          ({a, b, c} : Finset M.Vertex) = {rootV p, rootV q, rootV r} := by
        rcases fin3_cases p with rfl | rfl | rfl <;> rcases fin3_cases q with rfl | rfl | rfl
        · exact (hpq rfl).elim
        · exact ⟨2, by decide, by decide, by ext v; simp [rootV]⟩
        · exact ⟨1, by decide, by decide, by ext v; simp [rootV]; tauto⟩
        · exact ⟨2, by decide, by decide, by ext v; simp [rootV]; tauto⟩
        · exact (hpq rfl).elim
        · exact ⟨0, by decide, by decide, by ext v; simp [rootV]; tauto⟩
        · exact ⟨1, by decide, by decide, by ext v; simp [rootV]; tauto⟩
        · exact ⟨0, by decide, by decide, by ext v; simp [rootV]; tauto⟩
        · exact (hpq rfl).elim
      let W₁ : Finset M.Vertex := W ∩ U.intVerts
      let W₂ : Finset M.Vertex := W \ U.intVerts
      have hx_not_U : x ∉ U.intVerts := fun h => U.not_mem_bdry_of_mem_intVerts h (by simp)
      have hx_W2 : x ∈ W₂ := Finset.mem_sdiff.mpr ⟨hxW, hx_not_U⟩
      have hW1_lt : W₁.card < W.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun h => hx_not_U (Finset.mem_inter.mp (h ▸ hxW)).2⟩)
      have hW2_lt : W₂.card < W.card := by
        obtain ⟨y, hy⟩ := hWU_ne
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h ▸ (Finset.mem_inter.mp hy).1)).2 (Finset.mem_inter.mp hy).2⟩)
      -- Solve `W₂` on `T`!
      obtain ⟨col₂, hc2a, hc2b, hc2c, hacyc₂, hcom₂⟩ := ih W₂.card (by omega) T W₂ le_rfl
        (Finset.sdiff_subset.trans hW_sub) labO
        (fun e hs ht => hlabO e (Finset.mem_sdiff.mp hs).1 (Finset.mem_sdiff.mp ht).1)
      let S₂ : Finset M.Vertex := ({a, b, c} : Finset M.Vertex) ∪ W₂
      let S₁ : Finset M.Vertex := ({rootV p, rootV q, x} : Finset M.Vertex) ∪ W₁
      -- Check that `col₂` is NONCONSTANT on `{rootV p, rootV q, x}` and solve `W₁` on `U`!
      -- Helper: solve `W₁` on `U` matching ANY nonconstant `col₂` on `{rootV p, rootV q, x}` (via color flip if needed).
      have hcol1_ex : ∃ col₁ : M.Vertex → Fin 2,
          col₁ (rootV p) = col₂ (rootV p) ∧ col₁ (rootV q) = col₂ (rootV q) ∧ col₁ x = col₂ x ∧
          G.IsAcyclicColoringOn S₁ 2 col₁ ∧
          (∀ y ∈ W₁, G.undirAdj a y → G.undirAdj b y → col₁ y = 0) := by
        -- Case split on which pair `{p, q}` is: `{0, 1}` (equal-colored `{a, b}`!) vs mixed `{0, 2}` / `{1, 2}`!
        have hpx_adj : G.undirAdj (rootV p) x := triShore_corners_undirAdj M hS U (by simp) (by simp) U.hca.symm
        have hqx_adj : G.undirAdj (rootV q) x := triShore_corners_undirAdj M hS U (by simp) (by simp) U.hbc
        by_cases hsame_pq : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)
        · -- `{rootV p, rootV q} = {a, b}`, so `x ∈ W₂` is an `{a, b}` common neighbor -> `col₂ x = 0`!
          have hx_col0 : col₂ x = 0 := by
            rcases hsame_pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hcom₂ x hx_W2 hpx_adj hqx_adj
            · exact hcom₂ x hx_W2 hqx_adj hpx_adj
          obtain ⟨col₁, h1p, h1q, h1x, h1ac, h1com⟩ := ih W₁.card (by omega) U W₁ le_rfl
            Finset.inter_subset_right labO
            (fun e hs ht => hlabO e (Finset.mem_inter.mp hs).1 (Finset.mem_inter.mp ht).1)
          refine ⟨col₁, ?_, ?_, h1x.trans hx_col0.symm, h1ac, fun y hy ha hb => ?_⟩
          · rcases hsame_pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h1p.trans hc2a.symm
            · exact h1p.trans hc2b.symm
          · rcases hsame_pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h1q.trans hc2b.symm
            · exact h1q.trans hc2a.symm
          · rcases hsame_pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h1com y hy ha hb
            · exact h1com y hy hb ha
        · -- Mixed pair: `r` is `0` (`a`) or `1` (`b`), so `rootV r ∈ U.compl.intVerts` has NO edges to `W₁`!
          have hno_ab_W1 : ∀ y ∈ W₁, G.undirAdj a y → G.undirAdj b y → False := by
            intro y hy ha hb
            have hr01 : r = 0 ∨ r = 1 := by
              rcases fin3_cases p with rfl | rfl | rfl <;> rcases fin3_cases q with rfl | rfl | rfl <;>
                rcases fin3_cases r with rfl | rfl | rfl <;>
                first | (exfalso; revert hpq hrp hrq hsame_pq; decide) | exact Or.inl rfl | exact Or.inr rfl
            have hr_nb : rootV r ∉ ({rootV p, rootV q, x} : Finset M.Vertex) := by
              have hxr : x ≠ rootV r := fun h => T.not_mem_bdry_of_mem_intVerts (hW_sub hxW)
                (h ▸ by rcases fin3_cases r with rfl | rfl | rfl <;> simp [rootV])
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨?_, ?_, hxr.symm⟩
              · rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases p with rfl | rfl | rfl <;>
                  simp [rootV, T.hab, T.hbc, T.hca, T.hab.symm, T.hbc.symm, T.hca.symm] at hrp ⊢
              · rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases q with rfl | rfl | rfl <;>
                  simp [rootV, T.hab, T.hbc, T.hca, T.hab.symm, T.hbc.symm, T.hca.symm] at hrq ⊢
            have hr_Uc : rootV r ∈ U.compl.intVerts :=
              (U.mem_compl_intVerts_iff hr_nb).mpr (hthird r hrp hrq)
            have hy_Ui : y ∈ U.intVerts := (Finset.mem_inter.mp hy).2
            rcases hr01 with hr0 | hr1
            · obtain ⟨d, hd1, hd2⟩ := exists_dart_of_undirAdj M hS ha.symm
              exact U.no_cross_edge hy_Ui hr_Uc d ⟨hd1, hd2.trans (by simp [rootV, hr0])⟩
            · obtain ⟨d, hd1, hd2⟩ := exists_dart_of_undirAdj M hS hb.symm
              exact U.no_cross_edge hy_Ui hr_Uc d ⟨hd1, hd2.trans (by simp [rootV, hr1])⟩
          -- One of `{rootV p, rootV q}` has color `1` and the other has color `0`!
          have hpq_diff : col₂ (rootV p) ≠ col₂ (rootV q) := by
            rcases fin3_cases p with rfl | rfl | rfl <;> rcases fin3_cases q with rfl | rfl | rfl <;>
              simp [rootV, hc2a, hc2b, hc2c] at hpq hsame_pq ⊢
          -- Permute `(rootV p, rootV q, x)` so the two equal-colored corners come first, and flip colors if they have color `0`!
          have hsolve_flip : ∀ (u₁ u₂ u₃ : M.Vertex) (hu12 : u₁ ≠ u₂) (hu23 : u₂ ≠ u₃) (hu31 : u₃ ≠ u₁)
              (hset : ({rootV p, rootV q, x} : Finset M.Vertex) = {u₁, u₂, u₃})
              (k_eq k_un : Fin 2), k_eq ≠ k_un → col₂ u₁ = k_eq → col₂ u₂ = k_eq → col₂ u₃ = k_un →
              ∃ col₁ : M.Vertex → Fin 2,
                col₁ (rootV p) = col₂ (rootV p) ∧ col₁ (rootV q) = col₂ (rootV q) ∧ col₁ x = col₂ x ∧
                G.IsAcyclicColoringOn S₁ 2 col₁ := by
            intro u₁ u₂ u₃ hu12 hu23 hu31 hset k_eq k_un hkne h1 h2 h3
            let U' := U.perm hu12 hu23 hu31 hset
            have hW1_U' : W₁ ⊆ U'.intVerts := by
              intro v hv; have := (Finset.mem_inter.mp hv).2
              simpa [U', TriShore.perm, TriShore.intVerts, hset] using this
            obtain ⟨c0, hc01, hc02, hc03, h0ac, _⟩ := ih W₁.card (by omega) U' W₁ le_rfl hW1_U' labO
              (fun e hs ht => hlabO e (Finset.mem_inter.mp hs).1 (Finset.mem_inter.mp ht).1)
            let swap : Fin 2 → Fin 2 := fun k => if k_eq = 1 then k else 1 - k
            let col₁ : M.Vertex → Fin 2 := fun v => swap (c0 v)
            have hS1_eq : ({u₁, u₂, u₃} : Finset M.Vertex) ∪ W₁ = S₁ := by rw [← hset]
            have hcol1_u1 : col₁ u₁ = col₂ u₁ := by
              dsimp only [col₁, swap]; rw [hc01, h1]
              rcases Fin.exists_fin_two.mp ⟨k_eq, rfl⟩ with h | h <;> simp [h]
            have hcol1_u2 : col₁ u₂ = col₂ u₂ := by
              dsimp only [col₁, swap]; rw [hc02, h2]
              rcases Fin.exists_fin_two.mp ⟨k_eq, rfl⟩ with h | h <;> simp [h]
            have hcol1_u3 : col₁ u₃ = col₂ u₃ := by
              dsimp only [col₁, swap]; rw [hc03, h3]
              have hk1 : k_eq = 0 ∨ k_eq = 1 := by rcases k_eq with ⟨v, hv⟩; interval_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]
              have hk2 : k_un = 0 ∨ k_un = 1 := by rcases k_un with ⟨v, hv⟩; interval_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]
              rcases hk1 with rfl | rfl <;> rcases hk2 with rfl | rfl <;> first | exact (hkne rfl).elim | decide
            have hagree : ∀ v ∈ ({rootV p, rootV q, x} : Finset M.Vertex), col₁ v = col₂ v := by
              intro v hv; rw [hset] at hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> assumption
            refine ⟨col₁, hagree _ (by simp), hagree _ (by simp), hagree _ (by simp), ?_⟩
            intro k
            rw [← hS1_eq]
            have hswap_bij : ∃ k' : Fin 2, ∀ z : Fin 2, swap z = k ↔ z = k' := by
              fin_cases k_eq <;> fin_cases k
              · exact ⟨1, fun z => by fin_cases z <;> decide⟩
              · exact ⟨0, fun z => by fin_cases z <;> decide⟩
              · exact ⟨0, fun z => by fin_cases z <;> decide⟩
              · exact ⟨1, fun z => by fin_cases z <;> decide⟩
            obtain ⟨k', hk'⟩ := hswap_bij
            convert h0ac k' using 1
            ext v; simp only [Finset.mem_filter, col₁, hk']
          by_cases hxp : col₂ x = col₂ (rootV p)
          · obtain ⟨col₁, hp1, hq1, hx1, hac1⟩ := hsolve_flip (rootV p) x (rootV q)
              U.hca.symm U.hbc.symm U.hab.symm (by ext v; simp; tauto)
              (col₂ (rootV p)) (col₂ (rootV q)) hpq_diff rfl hxp rfl
            exact ⟨col₁, hp1, hq1, hx1, hac1, fun y hy ha hb => (hno_ab_W1 y hy ha hb).elim⟩
          · have hxq : col₂ x = col₂ (rootV q) := by
              have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun ⟨v, hv⟩ => by interval_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]
              rcases hfin2 (col₂ x) with h1 | h1 <;> rcases hfin2 (col₂ (rootV p)) with h2 | h2 <;>
                rcases hfin2 (col₂ (rootV q)) with h3 | h3
              · exact (hxp (h1.trans h2.symm)).elim
              · exact (hxp (h1.trans h2.symm)).elim
              · exact h1.trans h3.symm
              · exact (hpq_diff (h2.trans h3.symm)).elim
              · exact (hpq_diff (h2.trans h3.symm)).elim
              · exact h1.trans h3.symm
              · exact (hxp (h1.trans h2.symm)).elim
              · exact (hxp (h1.trans h2.symm)).elim
            obtain ⟨col₁, hp1, hq1, hx1, hac1⟩ := hsolve_flip (rootV q) x (rootV p)
              U.hbc U.hca U.hab (by ext v; simp; tauto)
              (col₂ (rootV q)) (col₂ (rootV p)) hpq_diff.symm rfl hxq rfl
            exact ⟨col₁, hp1, hq1, hx1, hac1, fun y hy ha hb => (hno_ab_W1 y hy ha hb).elim⟩
      obtain ⟨col₁, h1p, h1q, h1x, hacyc₁, hcom₁⟩ := hcol1_ex
      have hunion : S₁ ∪ S₂ = S_disk := by
        ext v; simp only [S₁, S₂, S_disk, W₁, W₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (((rfl | rfl | rfl) | ⟨hvW, _⟩) | (hvR | ⟨hvW, _⟩))
          · exact Or.inl (by rcases fin3_cases p with rfl | rfl | rfl <;> simp [rootV])
          · exact Or.inl (by rcases fin3_cases q with rfl | rfl | rfl <;> simp [rootV])
          · exact Or.inr hxW
          · exact Or.inr hvW
          · exact Or.inl hvR
          · exact Or.inr hvW
        · rintro (hvR | hvW)
          · exact Or.inr (Or.inl hvR)
          · by_cases hvU : v ∈ U.intVerts
            · exact Or.inl (Or.inr ⟨hvW, hvU⟩)
            · exact Or.inr (Or.inr ⟨hvW, hvU⟩)
      have hinter_eq : ∀ v, v ∈ S₁ → v ∈ S₂ → v = rootV p ∨ v = rootV q ∨ v = x := by
        intro v hv1 hv2
        rcases Finset.mem_union.mp hv1 with hvUbd | hvW1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hvUbd; exact hvUbd
        · exfalso
          rcases Finset.mem_inter.mp hvW1 with ⟨hvW, hvUi⟩
          rcases Finset.mem_union.mp hv2 with hvR | hvW2
          · exact Finset.disjoint_left.mp hW_disj hvR hvW
          · exact (Finset.mem_sdiff.mp hvW2).2 hvUi
      have hnocross : ∀ u ∈ S₁, u ∉ S₂ → ∀ v ∈ S₂, v ∉ S₁ → ¬ G.undirAdj u v := by
        intro u hu1 huN2 v hv2 hvN1 hadj
        have hu_Ui : u ∈ U.intVerts := by
          rcases Finset.mem_union.mp hu1 with hb | hw
          · exfalso; apply huN2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl
            · exact Finset.mem_union_left _ (by rcases fin3_cases p with rfl | rfl | rfl <;> simp [rootV])
            · exact Finset.mem_union_left _ (by rcases fin3_cases q with rfl | rfl | rfl <;> simp [rootV])
            · exact Finset.mem_union_right _ hx_W2
          · exact (Finset.mem_inter.mp hw).2
        have hv_Uc : v ∈ U.compl.intVerts := by
          have hv_nb : v ∉ ({rootV p, rootV q, x} : Finset M.Vertex) :=
            fun h => hvN1 (Finset.mem_union_left _ h)
          refine (U.mem_compl_intVerts_iff hv_nb).mpr ?_
          intro hvUi
          rcases Finset.mem_union.mp hv2 with hvR | hvW2
          · rw [hR_eq] at hvR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvR
            rcases hvR with rfl | rfl | rfl
            · exact hv_nb (by simp)
            · exact hv_nb (by simp)
            · exact hthird r hrp hrq hvUi
          · exact (Finset.mem_sdiff.mp hvW2).2 hvUi
        obtain ⟨d, hd1, hd2⟩ := exists_dart_of_undirAdj M hS hadj
        exact U.no_cross_edge hu_Ui hv_Uc d ⟨hd1, hd2⟩
      have hnonconst : ¬ (col₁ (rootV p) = col₁ (rootV q) ∧ col₁ (rootV q) = col₁ x) := by
        rw [h1p, h1q, h1x]
        intro ⟨h1, h2⟩
        by_cases hsame_pq : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)
        · have hpx_adj : G.undirAdj (rootV p) x := triShore_corners_undirAdj M hS U (by simp) (by simp) U.hca.symm
          have hqx_adj : G.undirAdj (rootV q) x := triShore_corners_undirAdj M hS U (by simp) (by simp) U.hbc
          rcases hsame_pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hx0 := hcom₂ x hx_W2 hpx_adj hqx_adj
            simp [rootV, hc2b, hx0] at h2
          · have hx0 := hcom₂ x hx_W2 hqx_adj hpx_adj
            simp [rootV, hc2a, hx0] at h2
        · rcases fin3_cases p with rfl | rfl | rfl <;> rcases fin3_cases q with rfl | rfl | rfl <;>
            simp [rootV, hc2a, hc2b, hc2c] at hpq hsame_pq h1
      let col : M.Vertex → Fin 2 := fun v => if v ∈ S₁ then col₁ v else col₂ v
      have hcol_S2 : ∀ v ∈ S₂, col v = col₂ v := fun v hv => by
        by_cases hv1 : v ∈ S₁
        · simp only [col, hv1, ↓reduceIte]
          rcases hinter_eq v hv1 hv with rfl | rfl | rfl <;> assumption
        · simp [col, hv1]
      have hac := isAcyclicColoringOn_union_of_tri_cut G
        (p := rootV p) (q := rootV q) (r := x)
        (Finset.mem_union_left _ (by simp)) (Finset.mem_union_left _ (by simp)) (Finset.mem_union_left _ (by simp))
        (Finset.mem_union_left _ (by rcases fin3_cases p with rfl | rfl | rfl <;> simp [rootV]))
        (Finset.mem_union_left _ (by rcases fin3_cases q with rfl | rfl | rfl <;> simp [rootV]))
        (Finset.mem_union_right _ hx_W2)
        hinter_eq hnocross
        (triShore_corners_undirAdj M hS U (by simp) (by simp) U.hab)
        (triShore_corners_undirAdj M hS U (by simp) (by simp) U.hbc)
        (triShore_corners_undirAdj M hS U (by simp) (by simp) U.hca)
        col₁ col₂ h1p h1q h1x hnonconst hacyc₁ hacyc₂
      rw [hunion] at hac
      refine ⟨col, (hcol_S2 a (Finset.mem_union_left _ (by simp))).trans hc2a,
        (hcol_S2 b (Finset.mem_union_left _ (by simp))).trans hc2b,
        (hcol_S2 c (Finset.mem_union_left _ (by simp))).trans hc2c, hac, ?_⟩
      intro y hyW hay hby
      by_cases hyU : y ∈ U.intVerts
      · have hy1 : y ∈ W₁ := Finset.mem_inter.mpr ⟨hyW, hyU⟩
        have hyS1 : y ∈ S₁ := Finset.mem_union_right _ hy1
        simp only [col, hyS1, ↓reduceIte]
        exact hcom₁ y hy1 hay hby
      · have hy2 : y ∈ W₂ := Finset.mem_sdiff.mpr ⟨hyW, hyU⟩
        exact (hcol_S2 y (Finset.mem_union_right _ hy2)).trans (hcom₂ y hy2 hay hby)
    · -- **Base case (no split exists):** every root pair has `≤ 1` common neighbor in `W`!
      push Not at hsplit
      have hle1 := le_one_common_of_no_triShore_split M hconn hP hS T W hW_sub hsplit
      exact rooted_triDisk_base_nonconstant_two_dicoloring M hS T.hab T.hbc T.hca W hW_disj labO hlabO
        (hle1 0 1 (by decide)) (hle1 0 2 (by decide)) (hle1 1 2 (by decide))

/-! ### 4D. Full-Map Theorem 6 Exports -/

/-- **Theorem 6A (`planar_rooted_triangle_exact_three_orders_extension`):**
In ANY connected simple planar oriented combinatorial map `M`, if all defective faces
(`¬ (3 ∣ faceLoad M f)`) meet a triangle `{a, b, c}` (unbounded number of defective faces!),
then EVERY exact labeled 3-order triple `rootOrd` on `{a, b, c}` extends to the ENTIRE map `M`
(yielding both exact 2-of-3 linear orders AND a 3-way DAG-flip partition `col : M.FwdDarts → Fin 3`)! -/
theorem planar_rooted_triangle_exact_three_orders_extension (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a b c : M.Vertex} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h_ab : (M.toDigraph hS).undirAdj a b)
    (h_bc : (M.toDigraph hS).undirAdj b c)
    (h_ca : (M.toDigraph hS).undirAdj c a)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      ∃ v ∈ ({a, b, c} : Finset M.Vertex), FaceIncident M.toCombMap v f)
    (rootOrd : Fin 3 → Fin 3 ≃ Fin 3)
    (hex : IsExactTripleOn (fun p q : Fin 3 => (M.toDigraph hS).adj (![a, b, c] p) (![a, b, c] q)) rootOrd) :
    ∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
      (∀ i : Fin 3, ∀ cyc : List M.Vertex,
        ¬ IsDirCycle (flipDigraph M.src M.tgt (fun e => decide (col e = i)) (isSimpleMap_loopless M hS)) cyc) ∧
      (∀ (i : Fin 3) (e : M.FwdDarts),
        if col e = i then (ord i (M.tgt e)).1 < (ord i (M.src e)).1
        else (ord i (M.src e)).1 < (ord i (M.tgt e)).1) ∧
      (∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 => (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) ∧
      (∀ (i p q : Fin 3),
        (ord i (![a, b, c] p)).1 < (ord i (![a, b, c] q)).1 ↔ (rootOrd i p).1 < (rootOrd i q).1) := by
  let R : Finset M.Vertex := {a, b, c}
  obtain ⟨d_ab, hd_ab⟩ := exists_dart_of_undirAdj M hS h_ab
  obtain ⟨d_bc, hd_bc⟩ := exists_dart_of_undirAdj M hS h_bc
  obtain ⟨d_ca, hd_ca⟩ := exists_dart_of_undirAdj M hS h_ca
  -- Connectedness of `{a, b, c}` gives a global `ZMod 3` cyclic labeling on `O = V \ {a, b, c}`!
  have hR_conn : ∀ u ∈ R, ∀ v ∈ R, Relation.ReflTransGen (MarkAdj M.toCombMap R) u v := by
    intro u hu v hv
    have hma_ab : MarkAdj M.toCombMap R a b := ⟨by simp [R], by simp [R], d_ab, hd_ab⟩
    have hma_bc : MarkAdj M.toCombMap R b c := ⟨by simp [R], by simp [R], d_bc, hd_bc⟩
    have hma_ca : MarkAdj M.toCombMap R c a := ⟨by simp [R], by simp [R], d_ca, hd_ca⟩
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hma_ab
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hma_ab) hma_bc
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hma_bc) hma_ca
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hma_bc
    · exact Relation.ReflTransGen.single hma_ca
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hma_ca) hma_ab
    · exact Relation.ReflTransGen.refl
  obtain ⟨labO, hlabO⟩ := exists_cyclicLabeling_of_connected_marks M hconn hP R hR_conn hdef
  obtain ⟨T⟩ := exists_triShore M hconn hP hab hbc hca d_ab d_bc d_ca hd_ab hd_bc hd_ca
  -- Solve both sides `T` and `T.compl` with the SAME `rootOrd`, then glue along `R`!
  obtain ⟨ord₁, hvotes₁, hmatch₁⟩ := rooted_triDisk_exact_three_orders M hconn hP hS
    T.intVerts.card T T.intVerts le_rfl (Finset.Subset.refl _) labO
    (fun e hs ht => hlabO e (T.not_mem_bdry_of_mem_intVerts hs) (T.not_mem_bdry_of_mem_intVerts ht))
    rootOrd hex
  obtain ⟨ord₂, hvotes₂, hmatch₂⟩ := rooted_triDisk_exact_three_orders M hconn hP hS
    T.compl.intVerts.card T.compl T.compl.intVerts le_rfl (Finset.Subset.refl _) labO
    (fun e hs ht => hlabO e (T.compl.not_mem_bdry_of_mem_intVerts hs) (T.compl.not_mem_bdry_of_mem_intVerts ht))
    rootOrd hex
  let S₁ : Finset M.Vertex := R ∪ T.intVerts
  let S₂ : Finset M.Vertex := R ∪ T.compl.intVerts
  have huniv : S₁ ∪ S₂ = Finset.univ := by
    ext v; simp only [S₁, S₂, Finset.mem_union, Finset.mem_univ, iff_true]
    rcases T.mem_bdry_or_intVerts_or_compl v with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  have hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v ∈ R := by
    intro v hv1 hv2
    rcases Finset.mem_union.mp hv1 with h | h1
    · exact h
    · rcases Finset.mem_union.mp hv2 with h | h2
      · exact h
      · exact (Finset.disjoint_left.mp T.intVerts_disjoint_compl h1 h2).elim
  have hglue_ex : ∀ i : Fin 3, ∃ ord_i : {v : M.Vertex // v ∈ S₁ ∪ S₂} ≃ Fin (S₁ ∪ S₂).card,
      (∀ (u v : M.Vertex) (hu : u ∈ S₁) (hv : v ∈ S₁),
        (ord_i ⟨u, Finset.mem_union_left _ hu⟩).1 < (ord_i ⟨v, Finset.mem_union_left _ hv⟩).1 ↔
        (ord₁ i ⟨u, hu⟩).1 < (ord₁ i ⟨v, hv⟩).1) ∧
      (∀ (u v : M.Vertex) (hu : u ∈ S₂) (hv : v ∈ S₂),
        (ord_i ⟨u, Finset.mem_union_right _ hu⟩).1 < (ord_i ⟨v, Finset.mem_union_right _ hv⟩).1 ↔
        (ord₂ i ⟨u, hu⟩).1 < (ord₂ i ⟨v, hv⟩).1) := by
    intro i
    refine glue_orders_of_agreeing_overlap S₁ S₂ (ord₁ i) (ord₂ i) ?_
    intro u v hu1 hv1 hu2 hv2
    have huR : u ∈ R := hinter u hu1 hu2
    have hvR : v ∈ R := hinter v hv1 hv2
    have hpu : ∃ p : Fin 3, ![a, b, c] p = u := by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at huR
      rcases huR with rfl | rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
    have hpv : ∃ q : Fin 3, ![a, b, c] q = v := by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hvR
      rcases hvR with rfl | rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
    obtain ⟨p, rfl⟩ := hpu; obtain ⟨q, rfl⟩ := hpv
    exact (hmatch₁ i p q).trans (hmatch₂ i p q).symm
  let eV : M.Vertex ≃ {v : M.Vertex // v ∈ S₁ ∪ S₂} :=
    { toFun := fun v => ⟨v, huniv ▸ Finset.mem_univ v⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eF : Fin (S₁ ∪ S₂).card ≃ Fin (Fintype.card M.Vertex) :=
    finCongr (by rw [huniv, Finset.card_univ])
  let ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex) :=
    fun i => (eV.trans (hglue_ex i).choose).trans eF
  have hord_S1 : ∀ (i : Fin 3) (u v : M.Vertex) (hu : u ∈ S₁) (hv : v ∈ S₁),
      (ord i u).1 < (ord i v).1 ↔ (ord₁ i ⟨u, hu⟩).1 < (ord₁ i ⟨v, hv⟩).1 := fun i u v hu hv => by
    simpa [ord, eV, eF] using (hglue_ex i).choose_spec.1 u v hu hv
  have hord_S2 : ∀ (i : Fin 3) (u v : M.Vertex) (hu : u ∈ S₂) (hv : v ∈ S₂),
      (ord i u).1 < (ord i v).1 ↔ (ord₂ i ⟨u, hu⟩).1 < (ord₂ i ⟨v, hv⟩).1 := fun i u v hu hv => by
    simpa [ord, eV, eF] using (hglue_ex i).choose_spec.2 u v hu hv
  have hvotes : ∀ e : M.FwdDarts,
      (Finset.univ.filter fun i : Fin 3 => (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2 := by
    intro e
    have hboth : (M.src e ∈ S₁ ∧ M.tgt e ∈ S₁) ∨ (M.src e ∈ S₂ ∧ M.tgt e ∈ S₂) := by
      rcases T.mem_bdry_or_intVerts_or_compl (M.src e) with hsR | hs1 | hs2 <;>
        rcases T.mem_bdry_or_intVerts_or_compl (M.tgt e) with htR | ht1 | ht2
      · exact Or.inl ⟨Finset.mem_union_left _ hsR, Finset.mem_union_left _ htR⟩
      · exact Or.inl ⟨Finset.mem_union_left _ hsR, Finset.mem_union_right _ ht1⟩
      · exact Or.inr ⟨Finset.mem_union_left _ hsR, Finset.mem_union_right _ ht2⟩
      · exact Or.inl ⟨Finset.mem_union_right _ hs1, Finset.mem_union_left _ htR⟩
      · exact Or.inl ⟨Finset.mem_union_right _ hs1, Finset.mem_union_right _ ht1⟩
      · exact (T.no_cross_edge hs1 ht2 e.1 ⟨rfl, rfl⟩).elim
      · exact Or.inr ⟨Finset.mem_union_right _ hs2, Finset.mem_union_left _ htR⟩
      · exact (T.no_cross_edge ht1 hs2 (M.α e.1) ⟨rfl, by rw [M.α_invol]; rfl⟩).elim
      · exact Or.inr ⟨Finset.mem_union_right _ hs2, Finset.mem_union_right _ ht2⟩
    rcases hboth with ⟨hs1, ht1⟩ | ⟨hs2, ht2⟩
    · convert hvotes₁ e hs1 ht1 using 2; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hord_S1 i _ _ hs1 ht1
    · convert hvotes₂ e hs2 ht2 using 2; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hord_S2 i _ _ hs2 ht2
  -- Extract the unique dissenting voter `col e` from `ord`!
  have hdiss_uniq : ∀ e : M.FwdDarts, ∃! i : Fin 3, (ord i (M.tgt e)).1 < (ord i (M.src e)).1 := by
    intro e
    have hcomp : (Finset.univ.filter fun i : Fin 3 => (ord i (M.tgt e)).1 < (ord i (M.src e)).1) =
        (Finset.univ.filter fun i : Fin 3 => (ord i (M.src e)).1 < (ord i (M.tgt e)).1)ᶜ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_lt]
      have hne : (ord i (M.src e)).1 ≠ (ord i (M.tgt e)).1 :=
        fun h => isSimpleMap_loopless M hS e ((ord i).injective (Fin.ext h))
      omega
    have hcard1 : (Finset.univ.filter fun i : Fin 3 => (ord i (M.tgt e)).1 < (ord i (M.src e)).1).card = 1 := by
      rw [hcomp, Finset.card_compl, Fintype.card_fin, hvotes e]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
    have him : i ∈ Finset.univ.filter fun j : Fin 3 => (ord j (M.tgt e)).1 < (ord j (M.src e)).1 := by
      rw [hi]; exact Finset.mem_singleton_self i
    refine ⟨i, (Finset.mem_filter.mp him).2, fun j hj => ?_⟩
    have hjm : j ∈ Finset.univ.filter fun k : Fin 3 => (ord k (M.tgt e)).1 < (ord k (M.src e)).1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [hi, Finset.mem_singleton] at hjm; exact hjm
  let col : M.FwdDarts → Fin 3 := fun e => (hdiss_uniq e).choose
  have hdir : ∀ (i : Fin 3) (e : M.FwdDarts),
      if col e = i then (ord i (M.tgt e)).1 < (ord i (M.src e)).1
      else (ord i (M.src e)).1 < (ord i (M.tgt e)).1 := by
    intro i e
    by_cases hci : col e = i
    · simp only [hci, ↓reduceIte]; exact hci ▸ (hdiss_uniq e).choose_spec.1
    · simp only [hci, ↓reduceIte]
      have hne : (ord i (M.src e)).1 ≠ (ord i (M.tgt e)).1 :=
        fun h => isSimpleMap_loopless M hS e ((ord i).injective (Fin.ext h))
      have hnot_rev : ¬ (ord i (M.tgt e)).1 < (ord i (M.src e)).1 :=
        fun h => hci ((hdiss_uniq e).choose_spec.2 i h).symm
      omega
  have hacyc : ∀ (i : Fin 3) (cyc : List M.Vertex),
      ¬ IsDirCycle (flipDigraph M.src M.tgt (fun e => decide (col e = i)) (isSimpleMap_loopless M hS)) cyc := by
    intro i cyc hcyc
    have hstep_lt : ∀ x y : M.Vertex,
        (flipDigraph M.src M.tgt (fun e => decide (col e = i)) (isSimpleMap_loopless M hS)).adj x y →
        (ord i x).1 < (ord i y).1 := by
      rintro x y ⟨e, hs, ht⟩
      have hd := hdir i e
      by_cases hci : col e = i
      · simp only [hci, decide_true, ↓reduceIte] at hs ht hd
        rw [← hs, ← ht]; exact hd
      · simp only [hci, decide_false, Bool.false_eq_true, ↓reduceIte] at hs ht hd
        rw [← hs, ← ht]; exact hd
    rcases hcyc with ⟨hne, _, hw, hlast⟩
    have hwalk_le : ∀ {l : List M.Vertex},
        IsDirWalk (flipDigraph M.src M.tgt (fun e => decide (col e = i)) (isSimpleMap_loopless M hS)) l →
        (hl : l ≠ []) → (ord i (l.head hl)).1 ≤ (ord i (l.getLast hl)).1 := by
      intro l; induction l with
      | nil => intro _ hl; exact (hl rfl).elim
      | cons x t ih =>
        intro hwl _
        cases t with
        | nil => exact le_rfl
        | cons y rest =>
          have h1 := hstep_lt x y hwl.1
          have h2 := ih hwl.2 (List.cons_ne_nil y rest)
          simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil y rest)] at h2 ⊢
          omega
    have h1 := hwalk_le hw hne
    have h2 := hstep_lt _ _ hlast
    omega
  refine ⟨col, ord, hacyc, hdir, hvotes, fun i p q => ?_⟩
  have hp1 : ![a, b, c] p ∈ S₁ := Finset.mem_union_left _ (by rcases fin3_cases p with rfl | rfl | rfl <;> simp [R])
  have hq1 : ![a, b, c] q ∈ S₁ := Finset.mem_union_left _ (by rcases fin3_cases q with rfl | rfl | rfl <;> simp [R])
  exact (hord_S1 i _ _ hp1 hq1).trans (hmatch₁ i p q)

/-- **Theorem 6B (`planar_rooted_triangle_nonconstant_two_dicoloring_extension`):**
In ANY connected simple planar oriented combinatorial map `M`, if all defective faces
(`¬ (3 ∣ faceLoad M f)`) meet a triangle `{a, b, c}` (unbounded number of defective faces!),
then EVERY nonconstant 2-coloring `cR : Fin 3 → Fin 2` on `{a, b, c}` extends to an
`IsAcyclicColoring (M.toDigraph hS) 2` in which EVERY ordinary common neighbor of the
equal-colored pair receives the opposite color! -/
theorem planar_rooted_triangle_nonconstant_two_dicoloring_extension (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a b c : M.Vertex} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h_ab : (M.toDigraph hS).undirAdj a b)
    (h_bc : (M.toDigraph hS).undirAdj b c)
    (h_ca : (M.toDigraph hS).undirAdj c a)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      ∃ v ∈ ({a, b, c} : Finset M.Vertex), FaceIncident M.toCombMap v f)
    (cR : Fin 3 → Fin 2)
    (hnonconst : ¬ (cR 0 = cR 1 ∧ cR 1 = cR 2)) :
    ∃ col : M.Vertex → Fin 2,
      col a = cR 0 ∧ col b = cR 1 ∧ col c = cR 2 ∧
      (M.toDigraph hS).IsAcyclicColoring 2 col ∧
      (∀ (p q : Fin 3) (x : M.Vertex), p ≠ q → cR p = cR q →
        x ∉ ({a, b, c} : Finset M.Vertex) →
        (M.toDigraph hS).undirAdj (![a, b, c] p) x →
        (M.toDigraph hS).undirAdj (![a, b, c] q) x →
        col x ≠ cR p) := by
  let G := M.toDigraph hS
  have hnd : ∀ u v : M.Vertex, G.adj u v → ¬ G.adj v u := M.toDigraph_isOriented hS
  let R : Finset M.Vertex := {a, b, c}
  obtain ⟨d_ab, hd_ab⟩ := exists_dart_of_undirAdj M hS h_ab
  obtain ⟨d_bc, hd_bc⟩ := exists_dart_of_undirAdj M hS h_bc
  obtain ⟨d_ca, hd_ca⟩ := exists_dart_of_undirAdj M hS h_ca
  have hR_conn : ∀ u ∈ R, ∀ v ∈ R, Relation.ReflTransGen (MarkAdj M.toCombMap R) u v := by
    intro u hu v hv
    have hma_ab : MarkAdj M.toCombMap R a b := ⟨by simp [R], by simp [R], d_ab, hd_ab⟩
    have hma_bc : MarkAdj M.toCombMap R b c := ⟨by simp [R], by simp [R], d_bc, hd_bc⟩
    have hma_ca : MarkAdj M.toCombMap R c a := ⟨by simp [R], by simp [R], d_ca, hd_ca⟩
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hma_ab
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hma_ab) hma_bc
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hma_bc) hma_ca
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hma_bc
    · exact Relation.ReflTransGen.single hma_ca
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hma_ca) hma_ab
    · exact Relation.ReflTransGen.refl
  obtain ⟨labO, hlabO⟩ := exists_cyclicLabeling_of_connected_marks M hconn hP R hR_conn hdef
  obtain ⟨T⟩ := exists_triShore M hconn hP hab hbc hca d_ab d_bc d_ca hd_ab hd_bc hd_ca
  -- Helper: solve the canonical case where `(u₁, u₂)` have color `k_eq`, `u₃` has `k_un ≠ k_eq`!
  have hsolve : ∀ (u₁ u₂ u₃ : M.Vertex) (hu12 : u₁ ≠ u₂) (hu23 : u₂ ≠ u₃) (hu31 : u₃ ≠ u₁)
      (hset : R = {u₁, u₂, u₃}) (k_eq k_un : Fin 2), k_eq ≠ k_un →
      ∃ col : M.Vertex → Fin 2,
        col u₁ = k_eq ∧ col u₂ = k_eq ∧ col u₃ = k_un ∧
        G.IsAcyclicColoring 2 col ∧
        (∀ x : M.Vertex, x ∉ R → G.undirAdj u₁ x → G.undirAdj u₂ x → col x = k_un) := by
    intro u₁ u₂ u₃ hu12 hu23 hu31 hset k_eq k_un hkne
    let T' : TriShore M.toCombMap u₁ u₂ u₃ := T.perm hu12 hu23 hu31 hset
    obtain ⟨c1, hc11, hc12, hc13, hac1, hcom1⟩ := rooted_triDisk_nonconstant_two_dicoloring M hconn hP hS
      T'.intVerts.card T' T'.intVerts le_rfl (Finset.Subset.refl _) labO
      (fun e hs ht => hlabO e (hset.symm ▸ T'.not_mem_bdry_of_mem_intVerts hs)
        (hset.symm ▸ T'.not_mem_bdry_of_mem_intVerts ht))
    obtain ⟨c2, hc21, hc22, hc23, hac2, hcom2⟩ := rooted_triDisk_nonconstant_two_dicoloring M hconn hP hS
      T'.compl.intVerts.card T'.compl T'.compl.intVerts le_rfl (Finset.Subset.refl _) labO
      (fun e hs ht => hlabO e (hset.symm ▸ T'.compl.not_mem_bdry_of_mem_intVerts hs)
        (hset.symm ▸ T'.compl.not_mem_bdry_of_mem_intVerts ht))
    let S₁ : Finset M.Vertex := ({u₁, u₂, u₃} : Finset M.Vertex) ∪ T'.intVerts
    let S₂ : Finset M.Vertex := ({u₁, u₂, u₃} : Finset M.Vertex) ∪ T'.compl.intVerts
    have huniv : S₁ ∪ S₂ = Finset.univ := by
      ext v; simp only [S₁, S₂, Finset.mem_union, Finset.mem_univ, iff_true]
      rcases T'.mem_bdry_or_intVerts_or_compl v with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    have hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = u₁ ∨ v = u₂ ∨ v = u₃ := by
      intro v hv1 hv2
      rcases Finset.mem_union.mp hv1 with h | h1
      · simpa only [Finset.mem_insert, Finset.mem_singleton] using h
      · rcases Finset.mem_union.mp hv2 with h | h2
        · simpa only [Finset.mem_insert, Finset.mem_singleton] using h
        · exact (Finset.disjoint_left.mp T'.intVerts_disjoint_compl h1 h2).elim
    have hnocross : ∀ x ∈ S₁, x ∉ S₂ → ∀ y ∈ S₂, y ∉ S₁ → ¬ G.undirAdj x y := by
      intro x hx1 hxN2 y hy2 hyN1 hadj
      have hx_in : x ∈ T'.intVerts :=
        (Finset.mem_union.mp hx1).resolve_left fun h => hxN2 (Finset.mem_union_left _ h)
      have hy_in : y ∈ T'.compl.intVerts :=
        (Finset.mem_union.mp hy2).resolve_left fun h => hyN1 (Finset.mem_union_left _ h)
      obtain ⟨d, hd1, hd2⟩ := exists_dart_of_undirAdj M hS hadj
      exact T'.no_cross_edge hx_in hy_in d ⟨hd1, hd2⟩
    let cMerge : M.Vertex → Fin 2 := fun v => if v ∈ S₁ then c1 v else c2 v
    have hmerge_ac : G.IsAcyclicColoring 2 cMerge := by
      have hac := isAcyclicColoringOn_union_of_tri_cut G (p := u₁) (q := u₂) (r := u₃)
        (Finset.mem_union_left _ (by simp)) (Finset.mem_union_left _ (by simp)) (Finset.mem_union_left _ (by simp))
        (Finset.mem_union_left _ (by simp)) (Finset.mem_union_left _ (by simp)) (Finset.mem_union_left _ (by simp))
        hinter hnocross
        (triShore_corners_undirAdj M hS T' (by simp) (by simp) hu12)
        (triShore_corners_undirAdj M hS T' (by simp) (by simp) hu23)
        (triShore_corners_undirAdj M hS T' (by simp) (by simp) hu31)
        c1 c2 (hc11.trans hc21.symm) (hc12.trans hc22.symm) (hc13.trans hc23.symm)
        (by rw [hc11, hc12, hc13]; decide) hac1 hac2
      rw [HoleRotation.Digraph.IsAcyclicColoring, ← huniv]
      exact hac
    let swap : Fin 2 → Fin 2 := fun k => if k_eq = 1 then k else 1 - k
    let col : M.Vertex → Fin 2 := fun v => swap (cMerge v)
    have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun ⟨v, hv⟩ => by interval_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hswap_1 : swap 1 = k_eq := by
      dsimp only [swap]; rcases hfin2 k_eq with rfl | rfl <;> decide
    have hswap_0 : swap 0 = k_un := by
      dsimp only [swap]
      rcases hfin2 k_eq with rfl | rfl <;> rcases hfin2 k_un with rfl | rfl <;>
        first | exact (hkne rfl).elim | decide
    refine ⟨col, ?_, ?_, ?_, ?_, ?_⟩
    · simp [col, cMerge, S₁, hc11, hswap_1]
    · simp [col, cMerge, S₁, hc12, hswap_1]
    · simp [col, cMerge, S₁, hc13, hswap_0]
    · intro k
      have hswap_bij : ∃ k' : Fin 2, ∀ z : Fin 2, swap z = k ↔ z = k' := by
        fin_cases k_eq <;> fin_cases k
        · exact ⟨1, fun z => by fin_cases z <;> decide⟩
        · exact ⟨0, fun z => by fin_cases z <;> decide⟩
        · exact ⟨0, fun z => by fin_cases z <;> decide⟩
        · exact ⟨1, fun z => by fin_cases z <;> decide⟩
      obtain ⟨k', hk'⟩ := hswap_bij
      convert hmerge_ac k' using 1
      ext v; simp only [Finset.mem_filter, col, hk']
    · intro x hxNR h1x h2x
      have hx_nb : x ∉ ({u₁, u₂, u₃} : Finset M.Vertex) := hset ▸ hxNR
      by_cases hx1 : x ∈ T'.intVerts
      · have hxS1 : x ∈ S₁ := Finset.mem_union_right _ hx1
        simp only [col, cMerge, hxS1, ↓reduceIte, hcom1 x hx1 h1x h2x, hswap_0]
      · have hx2 : x ∈ T'.compl.intVerts := (T'.mem_compl_intVerts_iff hx_nb).mpr hx1
        have hxNS1 : x ∉ S₁ := fun h => by
          rcases Finset.mem_union.mp h with hb | hi; exact hx_nb hb; exact hx1 hi
        simp only [col, cMerge, hxNS1, ↓reduceIte, hcom2 x hx2 h1x h2x, hswap_0]
  -- Case split on which two corners of `{a, b, c}` receive the same color in `cR`!
  have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun ⟨v, hv⟩ => by interval_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]
  by_cases h01 : cR 0 = cR 1
  · have h12 : cR 0 ≠ cR 2 := fun h => hnonconst ⟨h01, h01.symm.trans h⟩
    obtain ⟨col, ha, hb, hc, hac, hcom⟩ := hsolve a b c hab hbc hca rfl (cR 0) (cR 2) h12
    refine ⟨col, ha, hb.trans h01, hc, hac, fun p q x hpq hcpq hxNR hpx hqx => ?_⟩
    have hpq01 : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by
      rcases fin3_cases p with rfl | rfl | rfl <;> rcases fin3_cases q with rfl | rfl | rfl
      · exact (hpq rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact (h12 hcpq).elim
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hpq rfl).elim
      · exact (h12 (h01.trans hcpq)).elim
      · exact (h12 hcpq.symm).elim
      · exact (h12 (h01.trans hcpq.symm)).elim
      · exact (hpq rfl).elim
    rcases hpq01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hcom x hxNR hpx hqx]; exact h12.symm
    · rw [hcom x hxNR hqx hpx, ← h01]; exact h12.symm
  · by_cases h02 : cR 0 = cR 2
    · obtain ⟨col, ha, hc, hb, hac, hcom⟩ := hsolve a c b hca.symm hbc.symm hab.symm
        (by ext v; simp [R]; tauto) (cR 0) (cR 1) h01
      refine ⟨col, ha, hb, hc.trans h02, hac, fun p q x hpq hcpq hxNR hpx hqx => ?_⟩
      have hpq02 : (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) := by
        rcases fin3_cases p with rfl | rfl | rfl <;> rcases fin3_cases q with rfl | rfl | rfl
        · exact (hpq rfl).elim
        · exact (h01 hcpq).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact (h01 hcpq.symm).elim
        · exact (hpq rfl).elim
        · exact (h01 (h02.trans hcpq.symm)).elim
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (h01 (h02.trans hcpq)).elim
        · exact (hpq rfl).elim
      rcases hpq02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hcom x hxNR hpx hqx]; exact Ne.symm h01
      · rw [hcom x hxNR hqx hpx, ← h02]; exact Ne.symm h01
    · have h12 : cR 1 = cR 2 := by
        rcases hfin2 (cR 0) with h0 | h0 <;> rcases hfin2 (cR 1) with h1 | h1 <;>
          rcases hfin2 (cR 2) with h2 | h2
        · exact (h01 (h0.trans h1.symm)).elim
        · exact (h01 (h0.trans h1.symm)).elim
        · exact (h02 (h0.trans h2.symm)).elim
        · exact h1.trans h2.symm
        · exact h1.trans h2.symm
        · exact (h02 (h0.trans h2.symm)).elim
        · exact (h01 (h0.trans h1.symm)).elim
        · exact (h01 (h0.trans h1.symm)).elim
      obtain ⟨col, hb, hc, ha, hac, hcom⟩ := hsolve b c a hbc hca hab
        (by ext v; simp [R]; tauto) (cR 1) (cR 0) (Ne.symm h01)
      refine ⟨col, ha, hb, hc.trans h12, hac, fun p q x hpq hcpq hxNR hpx hqx => ?_⟩
      have hpq12 : (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) := by
        rcases fin3_cases p with rfl | rfl | rfl <;> rcases fin3_cases q with rfl | rfl | rfl
        · exact (hpq rfl).elim
        · exact (h01 hcpq).elim
        · exact (h02 hcpq).elim
        · exact (h01 hcpq.symm).elim
        · exact (hpq rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact (h02 hcpq.symm).elim
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hpq rfl).elim
      rcases hpq12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hcom x hxNR hpx hqx]; exact h01
      · rw [hcom x hxNR hqx hpx, ← h12]; exact h01

end PlanarTriShoreAndTheorem6

/-! ## Section 5: Three-Mark Connected Paths & Unified Connected 3-Mark Theorem (Theorem 7) -/

section ThreeMarkPathsAndTheorem7

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Helper: connectedness of `{a, c, b}` from edges `a—c` and `c—b`. -/
lemma markAdj_three_path_conn (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    {a c b : M.Vertex}
    (hac : (M.toDigraph hS).undirAdj a c)
    (hcb : (M.toDigraph hS).undirAdj c b) :
    ∀ u ∈ ({a, c, b} : Finset M.Vertex), ∀ v ∈ ({a, c, b} : Finset M.Vertex),
      Relation.ReflTransGen (MarkAdj M.toCombMap {a, c, b}) u v := by
  let S : Finset M.Vertex := {a, c, b}
  obtain ⟨d_ac, hd_ac⟩ := exists_dart_of_undirAdj M hS hac
  obtain ⟨d_cb, hd_cb⟩ := exists_dart_of_undirAdj M hS hcb
  have hma_ac : MarkAdj M.toCombMap S a c := ⟨by simp [S], by simp [S], d_ac, hd_ac⟩
  have hma_ca : MarkAdj M.toCombMap S c a := ⟨by simp [S], by simp [S], M.α d_ac, hd_ac.2, by rw [M.α_invol]; exact hd_ac.1⟩
  have hma_cb : MarkAdj M.toCombMap S c b := ⟨by simp [S], by simp [S], d_cb, hd_cb⟩
  have hma_bc : MarkAdj M.toCombMap S b c := ⟨by simp [S], by simp [S], M.α d_cb, hd_cb.2, by rw [M.α_invol]; exact hd_cb.1⟩
  intro u hu v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single hma_ac
  · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hma_ac) hma_cb
  · exact Relation.ReflTransGen.single hma_ca
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single hma_cb
  · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hma_bc) hma_ca
  · exact Relation.ReflTransGen.single hma_bc
  · exact Relation.ReflTransGen.refl

/-! ### 5A. Exact 3-Orders on Directed 3-Paths and Forks -/

/-- **Theorem 7A (`planar_directed_three_path_exact_three_orders`):**
In ANY connected simple planar oriented map `M` whose defective faces meet a directed 3-vertex path
`a → c → b` (with `¬ adj a b`, covering both directed paths and directed triangles), exact 3-way
DAG flips and exact 2-of-3 linear orders exist directly via Theorem 5 (`exact_three_orders_of_injective_mark_labeling`)! -/
theorem planar_directed_three_path_exact_three_orders (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a c b : M.Vertex} (hac_ne : a ≠ c) (hcb_ne : c ≠ b) (hab_ne : a ≠ b)
    (hac : (M.toDigraph hS).adj a c) (hcb : (M.toDigraph hS).adj c b)
    (hno_ab : ¬ (M.toDigraph hS).adj a b)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      ∃ v ∈ ({a, c, b} : Finset M.Vertex), FaceIncident M.toCombMap v f) :
    ∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
      (∀ i : Fin 3, ∀ cyc : List M.Vertex,
        ¬ IsDirCycle (flipDigraph M.src M.tgt (fun e => decide (col e = i)) (isSimpleMap_loopless M hS)) cyc) ∧
      (∀ (i : Fin 3) (e : M.FwdDarts),
        if col e = i then (ord i (M.tgt e)).1 < (ord i (M.src e)).1
        else (ord i (M.src e)).1 < (ord i (M.tgt e)).1) ∧
      (∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 => (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) := by
  let S : Finset M.Vertex := {a, c, b}
  obtain ⟨labO, hlabO⟩ := exists_cyclicLabeling_of_connected_marks M hconn hP S
    (markAdj_three_path_conn M hS (Or.inl hac) (Or.inl hcb)) hdef
  let labS : M.Vertex → ZMod 3 := fun v => if v = a then 0 else if v = c then 1 else 2
  have hnd := M.toDigraph_isOriented hS
  refine exact_three_orders_of_injective_mark_labeling
    (isSimpleMap_loopless M hS) (isSimpleMap_noDigons M hS) S labO labS hlabO ?_ ?_
  · intro e hs ht
    have hadj : (M.toDigraph hS).adj (M.src e) (M.tgt e) := ⟨e, rfl, rfl⟩
    have hloop := isSimpleMap_loopless M hS e
    have hs' : M.src e ∈ S := hs
    have ht' : M.tgt e ∈ S := ht
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs' ht'
    rcases hs' with hs | hs | hs <;> rcases ht' with ht | ht | ht
    · exact (hloop (hs.trans ht.symm)).elim
    · simp only [labS, hs, ht, hac_ne.symm, ↓reduceIte]; decide
    · exfalso; rw [hs, ht] at hadj; exact hno_ab hadj
    · exfalso; rw [hs, ht] at hadj; exact hnd a c hac hadj
    · exact (hloop (hs.trans ht.symm)).elim
    · simp only [labS, hs, ht, hac_ne.symm, hab_ne.symm, hcb_ne.symm, ↓reduceIte]; decide
    · simp only [labS, hs, ht, hab_ne.symm, hcb_ne.symm, ↓reduceIte]; decide
    · exfalso; rw [hs, ht] at hadj; exact hnd c b hcb hadj
    · exact (hloop (hs.trans ht.symm)).elim
  · intro u hu v hv heq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · rfl
    · simp [labS, hac_ne.symm] at heq
    · simp [labS, hab_ne.symm, hcb_ne.symm] at heq; exact absurd heq (by decide)
    · simp [labS, hac_ne.symm] at heq
    · rfl
    · simp [labS, hac_ne.symm, hab_ne.symm, hcb_ne.symm] at heq; exact absurd heq (by decide)
    · simp [labS, hab_ne.symm, hcb_ne.symm] at heq; exact absurd heq (by decide)
    · simp [labS, hac_ne.symm, hab_ne.symm, hcb_ne.symm] at heq; exact absurd heq (by decide)
    · rfl

/-- **Theorem 7B (`planar_fork_no_opposite_two_step_exact_three_orders`):**
In ANY connected simple planar oriented map `M` whose defective faces meet a fork (`a → c ← b` or
`a ← c → b` with `¬ undirAdj a b`), if no `ZMod 3`-fiber of `O = V \ {a, c, b}` supports BOTH a
2-step `a → x → b` and an opposite 2-step `b → y → a`, then exact 3-way DAG flips and exact 2-of-3
linear orders exist directly via Theorem 5! -/
theorem planar_fork_no_opposite_two_step_exact_three_orders (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a c b : M.Vertex} (hac_ne : a ≠ c) (hcb_ne : c ≠ b) (hab_ne : a ≠ b)
    (hfork : ((M.toDigraph hS).adj a c ∧ (M.toDigraph hS).adj b c) ∨
             ((M.toDigraph hS).adj c a ∧ (M.toDigraph hS).adj c b))
    (hno_ab : ¬ (M.toDigraph hS).undirAdj a b)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      ∃ v ∈ ({a, c, b} : Finset M.Vertex), FaceIncident M.toCombMap v f)
    (hno_opp : ∀ labO : M.Vertex → ZMod 3,
      IsCyclicLabeling M.src M.tgt {v | v ∉ ({a, c, b} : Finset M.Vertex)} labO →
      ∀ (j : ZMod 3) (x y : M.Vertex),
        x ∉ ({a, c, b} : Finset M.Vertex) → y ∉ ({a, c, b} : Finset M.Vertex) →
        labO x = j → labO y = j →
        (M.toDigraph hS).adj a x → (M.toDigraph hS).adj x b →
        (M.toDigraph hS).adj b y → (M.toDigraph hS).adj y a → False) :
    ∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
      (∀ i : Fin 3, ∀ cyc : List M.Vertex,
        ¬ IsDirCycle (flipDigraph M.src M.tgt (fun e => decide (col e = i)) (isSimpleMap_loopless M hS)) cyc) ∧
      (∀ (i : Fin 3) (e : M.FwdDarts),
        if col e = i then (ord i (M.tgt e)).1 < (ord i (M.src e)).1
        else (ord i (M.src e)).1 < (ord i (M.tgt e)).1) ∧
      (∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 => (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) := by
  let S : Finset M.Vertex := {a, c, b}
  have hac_u : (M.toDigraph hS).undirAdj a c := by rcases hfork with ⟨h1, _⟩ | ⟨h1, _⟩; exact Or.inl h1; exact Or.inr h1
  have hcb_u : (M.toDigraph hS).undirAdj c b := by rcases hfork with ⟨_, h2⟩ | ⟨_, h2⟩; exact Or.inr h2; exact Or.inl h2
  obtain ⟨labO, hlabO⟩ := exists_cyclicLabeling_of_connected_marks M hconn hP S
    (markAdj_three_path_conn M hS hac_u hcb_u) hdef
  -- Assign `labS`: `a, b ↦ 0, c ↦ 1` if `a, b → c`; `c ↦ 0, a, b ↦ 1` if `c → a, b`.
  have hex_labS : ∃ labS : M.Vertex → ZMod 3,
      IsCyclicLabeling M.src M.tgt {v | v ∈ S} labS ∧
      labS a = labS b ∧ labS c ≠ labS a := by
    rcases hfork with ⟨hac, hbc⟩ | ⟨hca, hcb⟩
    · refine ⟨fun v => if v = c then 1 else 0, ?_, by simp [hac_ne, hcb_ne.symm], by simp [hac_ne]⟩
      intro e hs ht
      have hadj : (M.toDigraph hS).adj (M.src e) (M.tgt e) := ⟨e, rfl, rfl⟩
      have hloop := isSimpleMap_loopless M hS e
      have hnd := M.toDigraph_isOriented hS
      have hs' : M.src e ∈ S := hs
      have ht' : M.tgt e ∈ S := ht
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs' ht'
      rcases hs' with hs | hs | hs <;> rcases ht' with ht | ht | ht
      · exact (hloop (hs.trans ht.symm)).elim
      · simp [hs, ht, hac_ne]
      · exfalso; rw [hs, ht] at hadj; exact hno_ab (Or.inl hadj)
      · exfalso; rw [hs, ht] at hadj; exact hnd a c hac hadj
      · exact (hloop (hs.trans ht.symm)).elim
      · exfalso; rw [hs, ht] at hadj; exact hnd b c hbc hadj
      · exfalso; rw [hs, ht] at hadj; exact hno_ab (Or.inr hadj)
      · simp [hs, ht, hcb_ne.symm]
      · exact (hloop (hs.trans ht.symm)).elim
    · refine ⟨fun v => if v = c then 0 else 1, ?_, by simp [hac_ne, hcb_ne.symm], by simp [hac_ne]⟩
      intro e hs ht
      have hadj : (M.toDigraph hS).adj (M.src e) (M.tgt e) := ⟨e, rfl, rfl⟩
      have hloop := isSimpleMap_loopless M hS e
      have hnd := M.toDigraph_isOriented hS
      have hs' : M.src e ∈ S := hs
      have ht' : M.tgt e ∈ S := ht
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs' ht'
      rcases hs' with hs | hs | hs <;> rcases ht' with ht | ht | ht
      · exact (hloop (hs.trans ht.symm)).elim
      · exfalso; rw [hs, ht] at hadj; exact hnd c a hca hadj
      · exfalso; rw [hs, ht] at hadj; exact hno_ab (Or.inl hadj)
      · simp [hs, ht, hac_ne]
      · exact (hloop (hs.trans ht.symm)).elim
      · simp [hs, ht, hcb_ne.symm]
      · exfalso; rw [hs, ht] at hadj; exact hno_ab (Or.inr hadj)
      · exfalso; rw [hs, ht] at hadj; exact hnd c b hcb hadj
      · exact (hloop (hs.trans ht.symm)).elim
  obtain ⟨labS, hlabS, hlabS_ab, hlabS_ca⟩ := hex_labS
  refine exact_three_orders_of_two_cyclic_labelings (isSimpleMap_loopless M hS) S labO labS hlabO hlabS ?_
  intro j b_lab cyc hcyc
  -- Check whether `b_lab = labS a` (so `S_b = {a, b}`, bipartite with `O_j`!) or `|S_b| ≤ 1`!
  by_cases hba : b_lab = labS a
  · -- `S_b = {a, b}` (independent since `¬ undirAdj a b`) and `O_j` is independent!
    have hmem_S_ab : ∀ x : {v : M.Vertex // (v ∉ S ∧ labO v = j) ∨ (v ∈ S ∧ labS v = b_lab)},
        x.1 ∈ S → x.1 = a ∨ x.1 = b := by
      intro x hxS
      have hlb : labS x.1 = b_lab := (x.2.resolve_left fun h => h.1 hxS).2
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases hxS with h | h | h
      · exact Or.inl h
      · exfalso; exact hlabS_ca (h ▸ hlb.trans hba)
      · exact Or.inr h
    have hno_OO : ∀ x y : {v : M.Vertex // (v ∉ S ∧ labO v = j) ∨ (v ∈ S ∧ labS v = b_lab)},
        x.1 ∉ S → y.1 ∉ S → ¬ (blockDigraph M.src M.tgt (isSimpleMap_loopless M hS) _).adj x y := by
      rintro x y hx hy ⟨e, hs, ht⟩
      have h1 := hlabO e (hs.symm ▸ hx) (ht.symm ▸ hy)
      rw [hs, ht, (x.2.resolve_right fun h => hx h.1).2, (y.2.resolve_right fun h => hy h.1).2] at h1
      exact zmod3_ne_add_one j h1
    have hno_SS : ∀ x y : {v : M.Vertex // (v ∉ S ∧ labO v = j) ∨ (v ∈ S ∧ labS v = b_lab)},
        x.1 ∈ S → y.1 ∈ S → ¬ (blockDigraph M.src M.tgt (isSimpleMap_loopless M hS) _).adj x y := by
      rintro x y hx hy ⟨e, hs, ht⟩
      have hloop := isSimpleMap_loopless M hS e
      rcases hmem_S_ab x hx with hxa | hxb <;> rcases hmem_S_ab y hy with hya | hyb
      · exact hloop (hs.trans (hxa.trans (hya.symm.trans ht.symm)))
      · exact hno_ab (Or.inl ⟨e, hs.trans hxa, ht.trans hyb⟩)
      · exact hno_ab (Or.inr ⟨e, hs.trans hxb, ht.trans hya⟩)
      · exact hloop (hs.trans (hxb.trans (hyb.symm.trans ht.symm)))
    -- Every vertex of `cyc` strictly alternates between `{a, b}` and `O_j`!
    -- Since `cyc` is `Nodup` and digon-free, `cyc` must contain BOTH `a` and `b`, giving `a → x → b` and `b → y → a`!
    have hlen2 := dicycle_length_ge_two hcyc
    rcases hcyc with ⟨hne, hnd_c, hw, hlast⟩
    have hpos : 0 < cyc.length := by omega
    have hadj_get : ∀ i : Fin cyc.length,
        (blockDigraph M.src M.tgt (isSimpleMap_loopless M hS) _).adj (cyc.get i)
          (cyc.get ⟨(i.1 + 1) % cyc.length, Nat.mod_lt _ hpos⟩) := by
      intro i
      by_cases hl : i.1 + 1 < cyc.length
      · have hget : cyc.get ⟨(i.1 + 1) % cyc.length, Nat.mod_lt _ hpos⟩ = cyc.get ⟨i.1 + 1, hl⟩ := by
          congr 1; exact Fin.ext (Nat.mod_eq_of_lt hl)
        rw [hget]
        clear hlast hnd_c hne hlen2 hpos hget
        induction cyc with
        | nil => exact (Nat.not_lt_zero _ i.2).elim
        | cons u t ih =>
          cases t with
          | nil => simp at hl
          | cons v rest =>
            cases i with | mk iv hiv =>
            cases iv with
            | zero => exact hw.1
            | succ m => exact ih hw.2 ⟨m, by simpa using hiv⟩ (by simpa using hl)
      · have h1 : cyc.get i = cyc.getLast hne := by
          rw [List.getLast_eq_getElem]; simp [show i.1 = cyc.length - 1 by omega]
        have h2 : cyc.get ⟨(i.1 + 1) % cyc.length, Nat.mod_lt _ hpos⟩ = cyc.head hne := by
          rw [List.head_eq_getElem]; simp [show (i.1 + 1) % cyc.length = 0 by rw [show i.1 + 1 = cyc.length by omega, Nat.mod_self]]
        rw [h1, h2]; exact hlast
    have hstep_flip : ∀ i : Fin cyc.length,
        ((cyc.get i).1 ∈ S ↔ (cyc.get ⟨(i.1 + 1) % cyc.length, Nat.mod_lt _ hpos⟩).1 ∉ S) := fun i => by
      have ha := hadj_get i
      constructor
      · intro h1 h2; exact hno_SS _ _ h1 h2 ha
      · intro h1; by_contra h2; exact hno_OO _ _ h2 h1 ha
    -- Find an index `i₀` in `S` (either `0` or `1`!).
    have hexS : ∃ i₀ : Fin cyc.length, (cyc.get i₀).1 ∈ S := by
      by_cases h0 : (cyc.get ⟨0, hpos⟩).1 ∈ S
      · exact ⟨⟨0, hpos⟩, h0⟩
      · exact ⟨⟨(0 + 1) % cyc.length, Nat.mod_lt _ hpos⟩, not_not.mp ((hstep_flip ⟨0, hpos⟩).not.mp h0)⟩
    obtain ⟨i₀, hi₀⟩ := hexS
    -- Follow 2 steps from any `i` with `cyc.get i ∈ S`: `cyc.get i → O_j → cyc.get (i+2) ∈ S`!
    -- Since `cyc` has no digons (`hS`), `cyc.get (i+2) ≠ cyc.get i`, so it MUST be the OTHER of `{a, b}`!
    let i1 : Fin cyc.length := ⟨(i₀.1 + 1) % cyc.length, Nat.mod_lt _ hpos⟩
    let i2 : Fin cyc.length := ⟨(i1.1 + 1) % cyc.length, Nat.mod_lt _ hpos⟩
    let i3 : Fin cyc.length := ⟨(i2.1 + 1) % cyc.length, Nat.mod_lt _ hpos⟩
    let i4 : Fin cyc.length := ⟨(i3.1 + 1) % cyc.length, Nat.mod_lt _ hpos⟩
    have hi1_nS : (cyc.get i1).1 ∉ S := (hstep_flip i₀).mp hi₀
    have hi2_S : (cyc.get i2).1 ∈ S := not_not.mp ((hstep_flip i1).not.mp hi1_nS)
    have hi3_nS : (cyc.get i3).1 ∉ S := (hstep_flip i2).mp hi2_S
    have hi4_S : (cyc.get i4).1 ∈ S := not_not.mp ((hstep_flip i3).not.mp hi3_nS)
    have h01 : (M.toDigraph hS).adj (cyc.get i₀).1 (cyc.get i1).1 := hadj_get i₀
    have h12 : (M.toDigraph hS).adj (cyc.get i1).1 (cyc.get i2).1 := hadj_get i1
    have h23 : (M.toDigraph hS).adj (cyc.get i2).1 (cyc.get i3).1 := hadj_get i2
    have h34 : (M.toDigraph hS).adj (cyc.get i3).1 (cyc.get i4).1 := hadj_get i3
    have hne02 : (cyc.get i₀).1 ≠ (cyc.get i2).1 := fun h => M.toDigraph_isOriented hS _ _ h01 (h ▸ h12)
    have hne24 : (cyc.get i2).1 ≠ (cyc.get i4).1 := fun h => M.toDigraph_isOriented hS _ _ h23 (h ▸ h34)
    have hl1 : labO (cyc.get i1).1 = j := ((cyc.get i1).2.resolve_right fun h => hi1_nS h.1).2
    have hl3 : labO (cyc.get i3).1 = j := ((cyc.get i3).2.resolve_right fun h => hi3_nS h.1).2
    rcases hmem_S_ab _ hi₀ with h0a | h0b <;> rcases hmem_S_ab _ hi2_S with h2a | h2b <;>
      rcases hmem_S_ab _ hi4_S with h4a | h4b
    · exact hne02 (h0a.trans h2a.symm)
    · exact hne02 (h0a.trans h2a.symm)
    · exact hno_opp labO hlabO j _ _ hi1_nS hi3_nS hl1 hl3 (h0a ▸ h01) (h2b ▸ h12) (h2b ▸ h23) (h4a ▸ h34)
    · exact hne24 (h2b.trans h4b.symm)
    · exact hne24 (h2a.trans h4a.symm)
    · exact hno_opp labO hlabO j _ _ hi3_nS hi1_nS hl3 hl1 (h2a ▸ h23) (h4b ▸ h34) (h0b ▸ h01) (h2a ▸ h12)
    · exact hne02 (h0b.trans h2b.symm)
    · exact hne02 (h0b.trans h2b.symm)
  · -- `b_lab ≠ labS a`, so at most ONE vertex `c` of `S` lies in `S_b`!
    refine no_dicycle_of_indep_compl_le_two (isSimpleMap_loopless M hS) (isSimpleMap_noDigons M hS)
      (fun v => (v ∉ S ∧ labO v = j) ∨ (v ∈ S ∧ labS v = b_lab)) c c ?_ (fun h => (h rfl).elim) cyc hcyc
    rintro u v hu hv huc _ hvc _ ⟨e, hes, het⟩
    have huNS : u ∉ S := by
      intro huS; have hlb := (hu.resolve_left fun h => h.1 huS).2
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
      rcases huS with rfl | rfl | rfl
      · exact hba hlb.symm
      · exact huc rfl
      · exact hba (hlb.symm.trans hlabS_ab.symm)
    have hvNS : v ∉ S := by
      intro hvS; have hlb := (hv.resolve_left fun h => h.1 hvS).2
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hvS
      rcases hvS with rfl | rfl | rfl
      · exact hba hlb.symm
      · exact hvc rfl
      · exact hba (hlb.symm.trans hlabS_ab.symm)
    have h1 := hlabO e (hes.symm ▸ huNS) (het.symm ▸ hvNS)
    rw [hes, het, (hu.resolve_right fun h => huNS h.1).2, (hv.resolve_right fun h => hvNS h.1).2] at h1
    exact zmod3_ne_add_one j h1

/-- **Theorem 7C (`planar_fork_le_one_common_exact_three_orders`):**
In ANY connected simple planar oriented map `M` whose defective faces meet a fork (`a → c ← b` or
`a ← c → b` with `¬ undirAdj a b`), if `a` and `b` have AT MOST ONE ordinary common neighbor
(automatic in every 5-connected triangulation!), then exact 3-way DAG flips and exact 2-of-3 linear
orders exist! -/
theorem planar_fork_le_one_common_exact_three_orders (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a c b : M.Vertex} (hac_ne : a ≠ c) (hcb_ne : c ≠ b) (hab_ne : a ≠ b)
    (hfork : ((M.toDigraph hS).adj a c ∧ (M.toDigraph hS).adj b c) ∨
             ((M.toDigraph hS).adj c a ∧ (M.toDigraph hS).adj c b))
    (hno_ab : ¬ (M.toDigraph hS).undirAdj a b)
    (hle1 : ∀ x₁ x₂ : M.Vertex,
      x₁ ∉ ({a, c, b} : Finset M.Vertex) → x₂ ∉ ({a, c, b} : Finset M.Vertex) →
      (M.toDigraph hS).undirAdj a x₁ → (M.toDigraph hS).undirAdj b x₁ →
      (M.toDigraph hS).undirAdj a x₂ → (M.toDigraph hS).undirAdj b x₂ → x₁ = x₂)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      ∃ v ∈ ({a, c, b} : Finset M.Vertex), FaceIncident M.toCombMap v f) :
    ∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
      (∀ i : Fin 3, ∀ cyc : List M.Vertex,
        ¬ IsDirCycle (flipDigraph M.src M.tgt (fun e => decide (col e = i)) (isSimpleMap_loopless M hS)) cyc) ∧
      (∀ (i : Fin 3) (e : M.FwdDarts),
        if col e = i then (ord i (M.tgt e)).1 < (ord i (M.src e)).1
        else (ord i (M.src e)).1 < (ord i (M.tgt e)).1) ∧
      (∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 => (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) := by
  refine planar_fork_no_opposite_two_step_exact_three_orders M hconn hP hS hac_ne hcb_ne hab_ne
    hfork hno_ab hdef fun _ _ _ x y hx hy _ _ hax hxb hby hya => ?_
  have hxy : x = y := hle1 x y hx hy (Or.inl hax) (Or.inr hxb) (Or.inr hya) (Or.inl hby)
  subst hxy
  exact M.toDigraph_isOriented hS a x hax hya

/-- **Theorem 7D (`planar_fork_pruned_T_exact_three_orders`):**
Pruned `T`-at-`c` order construction on a fork `a — c — b` (`¬ undirAdj a b`) with ARBITRARILY MANY
common neighbors of `a, b`: given a pruned core `W ⊆ V \ {a, c, b}` (every omitted vertex lying inside
a triangular disk on `ac` or `bc`, which is restored via Theorem 6), if there exist distinct
`j_a ≠ j_b` in `ZMod 3` avoiding the `{a, c}`- and `{b, c}`-common-neighbor labels `2 - labO x` in `W`,
then exact 2-of-3 linear orders exist on `S_core = {a, c, b} ∪ W`! -/
theorem planar_fork_pruned_T_exact_three_orders (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    {a c b : M.Vertex} (hac_ne : a ≠ c) (hcb_ne : c ≠ b) (hab_ne : a ≠ b)
    (hno_ab : ¬ (M.toDigraph hS).undirAdj a b)
    (W : Finset M.Vertex) (hW_disj : Disjoint ({a, c, b} : Finset M.Vertex) W)
    (labO : M.Vertex → ZMod 3) (hlabO : IsCyclicLabeling M.src M.tgt {v | v ∈ W} labO)
    (j_a j_b : ZMod 3) (hj_ne : j_a ≠ j_b)
    (hav_a : ∀ x ∈ W, (M.toDigraph hS).undirAdj a x → (M.toDigraph hS).undirAdj c x → 2 - labO x ≠ j_a)
    (hav_b : ∀ x ∈ W, (M.toDigraph hS).undirAdj b x → (M.toDigraph hS).undirAdj c x → 2 - labO x ≠ j_b) :
    let S_core : Finset M.Vertex := ({a, c, b} : Finset M.Vertex) ∪ W
    ∃ ord : Fin 3 → {v : M.Vertex // v ∈ S_core} ≃ Fin S_core.card,
      ∀ (e : M.FwdDarts) (hs : M.src e ∈ S_core) (ht : M.tgt e ∈ S_core),
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i ⟨M.src e, hs⟩).1 < (ord i ⟨M.tgt e, ht⟩).1).card = 2 := by
  intro S_core
  let E_c := {e : M.FwdDarts // M.src e ∈ S_core ∧ M.tgt e ∈ S_core}
  let src_c : E_c → {v : M.Vertex // v ∈ S_core} := fun e => ⟨M.src e.1, e.2.1⟩
  let dst_c : E_c → {v : M.Vertex // v ∈ S_core} := fun e => ⟨M.tgt e.1, e.2.2⟩
  have hloop_c : ∀ e : E_c, src_c e ≠ dst_c e := fun e h =>
    isSimpleMap_loopless M hS e.1 (congrArg Subtype.val h)
  have hnd_c : ∀ e₁ e₂ : E_c, ¬ (src_c e₁ = dst_c e₂ ∧ dst_c e₁ = src_c e₂) := fun e₁ e₂ h =>
    isSimpleMap_noDigons M hS e₁.1 e₂.1 ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩
  let rank : Fin 3 → {v : M.Vertex // v ∈ S_core} → Fin 3 := fun i v =>
    if v.1 = c then markWordTRank i
    else if v.1 = a then markWordERank i j_a
    else if v.1 = b then markWordERank i j_b
    else ordBlockRank i (labO v.1)
  have hvote : ∀ e : E_c,
      (Finset.univ.filter fun i : Fin 3 => (rank i (src_c e)).1 ≤ (rank i (dst_c e)).1).card = 2 := by
    intro e
    have hW_ne : ∀ v ∈ W, v ≠ a ∧ v ≠ c ∧ v ≠ b := fun v hv => by
      have h := Finset.disjoint_right.mp hW_disj hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact ⟨h.1, h.2.1, h.2.2⟩
    by_cases hsc : M.src e.1 = c <;> by_cases htc : M.tgt e.1 = c
    · exact (isSimpleMap_loopless M hS e.1 (hsc.trans htc.symm)).elim
    · by_cases hta : M.tgt e.1 = a
      · simp only [rank, src_c, dst_c, hsc, hta, hac_ne, ↓reduceIte]; exact cross_T_to_E_votes j_a
      · by_cases htb : M.tgt e.1 = b
        · simp only [rank, src_c, dst_c, hsc, htb, hcb_ne.symm, hab_ne.symm, ↓reduceIte]; exact cross_T_to_E_votes j_b
        · simp only [rank, src_c, dst_c, hsc, htc, hta, htb, ↓reduceIte]; exact cross_T_to_ord_votes _
    · by_cases hsa : M.src e.1 = a
      · simp only [rank, src_c, dst_c, htc, hsa, hac_ne, ↓reduceIte]; exact cross_E_to_T_votes j_a
      · by_cases hsb : M.src e.1 = b
        · simp only [rank, src_c, dst_c, htc, hsb, hcb_ne.symm, hab_ne.symm, ↓reduceIte]; exact cross_E_to_T_votes j_b
        · simp only [rank, src_c, dst_c, hsc, htc, hsa, hsb, ↓reduceIte]; exact cross_ord_to_T_votes _
    · by_cases hsa : M.src e.1 = a
      · have hta : M.tgt e.1 ≠ a := fun h => isSimpleMap_loopless M hS e.1 (hsa.trans h.symm)
        have htb : M.tgt e.1 ≠ b := fun h => hno_ab (Or.inl ⟨e.1, hsa, h⟩)
        simp only [rank, src_c, dst_c, htc, hsa, hac_ne, hta, htb, ↓reduceIte]
        exact cross_E_to_ord_votes _ j_a
      · by_cases hsb : M.src e.1 = b
        · have hta : M.tgt e.1 ≠ a := fun h => hno_ab (Or.inr ⟨e.1, hsb, h⟩)
          have htb : M.tgt e.1 ≠ b := fun h => isSimpleMap_loopless M hS e.1 (hsb.trans h.symm)
          simp only [rank, src_c, dst_c, htc, hsb, hcb_ne.symm, hab_ne.symm, hta, htb, ↓reduceIte]
          exact cross_E_to_ord_votes _ j_b
        · by_cases hta : M.tgt e.1 = a
          · simp only [rank, src_c, dst_c, hsc, hsa, hsb, hta, hac_ne, ↓reduceIte]
            exact cross_ord_to_E_votes _ j_a
          · by_cases htb : M.tgt e.1 = b
            · simp only [rank, src_c, dst_c, hsc, hsa, hsb, htb, hcb_ne.symm, hab_ne.symm, ↓reduceIte]
              exact cross_ord_to_E_votes _ j_b
            · simp only [rank, src_c, dst_c, hsc, htc, hsa, hsb, hta, htb, ↓reduceIte]
              have hsW : M.src e.1 ∈ W := (Finset.mem_union.mp e.2.1).resolve_left (by simp [hsa, hsc, hsb])
              have htW : M.tgt e.1 ∈ W := (Finset.mem_union.mp e.2.2).resolve_left (by simp [hta, htc, htb])
              rw [hlabO e.1 hsW htW]; exact ordBlockRank_votes _
  have hblk : ∀ (i r : Fin 3) (cyc : List {v : {u : M.Vertex // u ∈ S_core} // rank i v = r}),
      ¬ IsDirCycle (blockDigraph src_c dst_c hloop_c (fun v => rank i v = r)) cyc := by
    intro i r
    have hnot_ab_tie : ¬ (markWordERank i j_a = r ∧ markWordERank i j_b = r) := fun ⟨h1, h2⟩ =>
      hj_ne (((markWordERank_eq_iff i j_a r).mp h1).trans ((markWordERank_eq_iff i j_b r).mp h2).symm)
    let cS : {v : M.Vertex // v ∈ S_core} := ⟨c, Finset.mem_union_left _ (by simp)⟩
    let aS : {v : M.Vertex // v ∈ S_core} := ⟨a, Finset.mem_union_left _ (by simp)⟩
    let bS : {v : M.Vertex // v ∈ S_core} := ⟨b, Finset.mem_union_left _ (by simp)⟩
    -- Helper: prove acyclicity with hub pair `(r₁, r₂)`.
    have hsolve_pair : ∀ (r₁ r₂ : {v : M.Vertex // v ∈ S_core}),
        (∀ v : {u : M.Vertex // u ∈ S_core}, rank i v = r → v.1 ∈ ({a, c, b} : Finset M.Vertex) → v = r₁ ∨ v = r₂) →
        (r₁ ≠ r₂ → ∀ x : {u : M.Vertex // u ∈ S_core}, rank i x = r → x ≠ r₁ → x ≠ r₂ →
          ¬ ((M.toDigraph hS).undirAdj r₁.1 x.1 ∧ (M.toDigraph hS).undirAdj r₂.1 x.1)) →
        ∀ cyc : List {v : {u : M.Vertex // u ∈ S_core} // rank i v = r},
          ¬ IsDirCycle (blockDigraph src_c dst_c hloop_c (fun v => rank i v = r)) cyc := by
      intro r₁ r₂ hsub hnocom
      refine no_dicycle_of_indep_compl_le_two hloop_c hnd_c (fun v => rank i v = r) r₁ r₂ ?_ ?_
      · rintro u v hu hv hur1 hur2 hvr1 hvr2 ⟨e, hes, het⟩
        have huNR : u.1 ∉ ({a, c, b} : Finset M.Vertex) := fun h => by rcases hsub u hu h with rfl | rfl; exact hur1 rfl; exact hur2 rfl
        have hvNR : v.1 ∉ ({a, c, b} : Finset M.Vertex) := fun h => by rcases hsub v hv h with rfl | rfl; exact hvr1 rfl; exact hvr2 rfl
        have huW : u.1 ∈ W := (Finset.mem_union.mp u.2).resolve_left huNR
        have hvW : v.1 ∈ W := (Finset.mem_union.mp v.2).resolve_left hvNR
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huNR hvNR
        have hlu : labO u.1 = (i.1 : ZMod 3) + (r.1 : ZMod 3) :=
          (ordBlockRank_eq_iff i _ r).mp (by simpa [rank, huNR.1, huNR.2.1, huNR.2.2] using hu)
        have hlv : labO v.1 = (i.1 : ZMod 3) + (r.1 : ZMod 3) :=
          (ordBlockRank_eq_iff i _ r).mp (by simpa [rank, hvNR.1, hvNR.2.1, hvNR.2.2] using hv)
        have hs_eq : M.src e.1 = u.1 := congrArg Subtype.val hes
        have ht_eq : M.tgt e.1 = v.1 := congrArg Subtype.val het
        have hstep := hlabO e.1 (hs_eq.symm ▸ huW) (ht_eq.symm ▸ hvW)
        rw [hs_eq, ht_eq, hlu, hlv] at hstep
        exact zmod3_ne_add_one _ hstep
      · intro hne x hx hxr1 hxr2 ⟨⟨e1, he1⟩, ⟨e2, he2⟩⟩
        refine hnocom hne x hx hxr1 hxr2 ⟨?_, ?_⟩
        · rcases he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨e1.1, congrArg Subtype.val h1, congrArg Subtype.val h2⟩
          · exact Or.inr ⟨e1.1, congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        · rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨e2.1, congrArg Subtype.val h1, congrArg Subtype.val h2⟩
          · exact Or.inr ⟨e2.1, congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    by_cases hr1 : r = ⟨1, by decide⟩
    · -- `c` sits in block `r = 1`; at most one of `{a, b}` also sits in block `1`!
      by_cases ha1 : markWordERank i j_a = r
      · refine hsolve_pair aS cS ?_ ?_
        · intro v hv hvR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvR
          rcases hvR with h | h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
          · exfalso; apply hnot_ab_tie; refine ⟨ha1, ?_⟩
            simpa [rank, h, hcb_ne.symm, hab_ne.symm] using hv
        · intro _ x hx hxa hxc ⟨hax, hcx⟩
          have hxb : x.1 ≠ b := fun h => hnot_ab_tie ⟨ha1, by simpa [rank, h, hcb_ne.symm, hab_ne.symm] using hx⟩
          have hxNR : x.1 ∉ ({a, c, b} : Finset M.Vertex) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hxa (Subtype.ext h), fun h => hxc (Subtype.ext h), hxb⟩
          have hxW : x.1 ∈ W := (Finset.mem_union.mp x.2).resolve_left hxNR
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxNR
          have hlx : labO x.1 = (i.1 : ZMod 3) + (r.1 : ZMod 3) :=
            (ordBlockRank_eq_iff i _ r).mp (by simpa [rank, hxNR.1, hxNR.2.1, hxNR.2.2] using hx)
          have hja : j_a = (r.1 : ZMod 3) - (i.1 : ZMod 3) := (markWordERank_eq_iff i j_a r).mp ha1
          have h2eq : 2 - labO x.1 = j_a := by rw [hlx, hja, hr1]; ring
          exact hav_a x.1 hxW hax hcx h2eq
      · by_cases hb1 : markWordERank i j_b = r
        · refine hsolve_pair bS cS ?_ ?_
          · intro v hv hvR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvR
            rcases hvR with h | h | h
            · exfalso; exact ha1 (by simpa [rank, h, hac_ne] using hv)
            · exact Or.inr (Subtype.ext h)
            · exact Or.inl (Subtype.ext h)
          · intro _ x hx hxb hxc ⟨hbx, hcx⟩
            have hxa : x.1 ≠ a := fun h => ha1 (by simpa [rank, h, hac_ne] using hx)
            have hxNR : x.1 ∉ ({a, c, b} : Finset M.Vertex) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hxa, fun h => hxc (Subtype.ext h), fun h => hxb (Subtype.ext h)⟩
            have hxW : x.1 ∈ W := (Finset.mem_union.mp x.2).resolve_left hxNR
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxNR
            have hlx : labO x.1 = (i.1 : ZMod 3) + (r.1 : ZMod 3) :=
              (ordBlockRank_eq_iff i _ r).mp (by simpa [rank, hxNR.1, hxNR.2.1, hxNR.2.2] using hx)
            have hjb : j_b = (r.1 : ZMod 3) - (i.1 : ZMod 3) := (markWordERank_eq_iff i j_b r).mp hb1
            have h2eq : 2 - labO x.1 = j_b := by rw [hlx, hjb, hr1]; ring
            exact hav_b x.1 hxW hbx hcx h2eq
        · refine hsolve_pair cS cS ?_ (fun h => (h rfl).elim)
          intro v hv hvR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvR
          rcases hvR with h | h | h
          · exact (ha1 (by simpa [rank, h, hac_ne] using hv)).elim
          · exact Or.inl (Subtype.ext h)
          · exact (hb1 (by simpa [rank, h, hcb_ne.symm, hab_ne.symm] using hv)).elim
    · -- `r ≠ 1`, so `c` is NOT in block `r`, and at most one of `{a, b}` lies in block `r`!
      by_cases ha1 : markWordERank i j_a = r
      · refine hsolve_pair aS aS ?_ (fun h => (h rfl).elim)
        intro v hv hvR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvR
        rcases hvR with h | h | h
        · exact Or.inl (Subtype.ext h)
        · exact (hr1 (by simpa [rank, h, markWordTRank] using hv.symm)).elim
        · exact (hnot_ab_tie ⟨ha1, by simpa [rank, h, hcb_ne.symm, hab_ne.symm] using hv⟩).elim
      · refine hsolve_pair bS bS ?_ (fun h => (h rfl).elim)
        intro v hv hvR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvR
        rcases hvR with h | h | h
        · exact (ha1 (by simpa [rank, h, hac_ne] using hv)).elim
        · exact (hr1 (by simpa [rank, h, markWordTRank] using hv.symm)).elim
        · exact Or.inl (Subtype.ext h)
  obtain ⟨_, ord0, _, _, hvotes0, _⟩ := exact_three_orders_of_block_ranks hloop_c rank hvote hblk
  let heqFin : Fin (Fintype.card {v : M.Vertex // v ∈ S_core}) ≃ Fin S_core.card :=
    finCongr (Fintype.card_coe S_core)
  refine ⟨fun i => (ord0 i).trans heqFin, fun e hs ht => ?_⟩
  have hv := hvotes0 ⟨e, hs, ht⟩
  simpa [Equiv.trans_apply, heqFin] using hv

/-! ### 5B. Three-Mark Path 2-Dicoloring — Zero Common Neighbors (`p = 0`) -/

/-- Helper: in `ZMod 3`, if a finite set `M_set` has cardinality `≤ 4`, there exists a label
`f : ZMod 3` occurring at most ONCE in `M_set` under any labeling `lab : V → ZMod 3`! -/
lemma exists_zmod3_fiber_card_le_one {V : Type*} [DecidableEq V] (M_set : Finset V)
    (lab : V → ZMod 3) (hcard : M_set.card ≤ 4) :
    ∃ f : ZMod 3, (M_set.filter fun v => lab v = f).card ≤ 1 := by
  by_contra hall
  push Not at hall
  have hsum : ∑ f : ZMod 3, (M_set.filter fun v => lab v = f).card = M_set.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp
    · intro x _ y _ hxy
      exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
        hxy ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  have hge6 : 6 ≤ ∑ f : ZMod 3, (M_set.filter fun v => lab v = f).card := by
    calc 6 = ∑ _f : ZMod 3, (2 : ℕ) := by decide
      _ ≤ ∑ f : ZMod 3, (M_set.filter fun v => lab v = f).card :=
          Finset.sum_le_sum fun f _ => hall f
  omega

/-- Helper: for any subset `W` avoiding `{a, b, c}` where no `ac`-triangle (avoiding `b`) splits `W`,
`{a, c}` has at most 2 common neighbors in `W` (at most 1 per side of edge `ac`)! -/
lemma card_common_nbrs_le_two_of_no_edge_split (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a c b : M.Vertex} (hac_ne : a ≠ c) (hcb_ne : c ≠ b) (hab_ne : a ≠ b)
    (hac : (M.toDigraph hS).undirAdj a c)
    (W : Finset M.Vertex) (hW_disj : Disjoint ({a, c, b} : Finset M.Vertex) W)
    (hnosplit : ∀ x ∈ W, ∀ U : TriShore M.toCombMap a c x, b ∉ U.intVerts →
      ¬ (W ∩ U.intVerts).Nonempty) :
    (W.filter fun x => (M.toDigraph hS).undirAdj a x ∧ (M.toDigraph hS).undirAdj c x).card ≤ 2 := by
  let G := M.toDigraph hS
  obtain ⟨d_ac, hd_ac⟩ := exists_dart_of_undirAdj M hS hac
  let C := W.filter fun x => G.undirAdj a x ∧ G.undirAdj c x
  -- Every `x ∈ C` gives a `TriShore U_x : TriShore M a c x` avoiding `b`, sitting on side `faceOf d_ac` or `faceOf (α d_ac)`.
  have hU_ex : ∀ x ∈ C, ∃ U : TriShore M.toCombMap a c x,
      b ∉ U.intVerts ∧ (M.faceOf (M.α d_ac) ∉ U.faces ∨ M.faceOf d_ac ∉ U.faces) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxW, hax, hcx⟩
    have hx_nb := Finset.disjoint_right.mp hW_disj hxW
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_nb
    obtain ⟨d2, hd2⟩ := exists_dart_of_undirAdj M hS hcx
    obtain ⟨d3, hd3⟩ := exists_dart_of_undirAdj M hS hax.symm
    obtain ⟨U, hUb⟩ := exists_triShore_avoiding M hconn hP hac_ne (Ne.symm hx_nb.2.1) hx_nb.1
      d_ac d2 d3 hd_ac hd2 hd3 b (by simp [hab_ne.symm, hcb_ne.symm, Ne.symm hx_nb.2.2])
    refine ⟨U, hUb, ?_⟩
    obtain ⟨i, hi⟩ := U.edge_on_bdry (by simp) (by simp) hac_ne
    have hcr := (U.hcross (U.cyc i)).mpr ⟨i, rfl⟩
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq : U.cyc i = d_ac := hS.2 _ _ (h1.trans hd_ac.1.symm) (h2.trans hd_ac.2.symm)
      exact Or.inl (heq ▸ hcr.2)
    · have heq : U.cyc i = M.α d_ac :=
        hS.2 _ _ (h1.trans hd_ac.2.symm) (h2.trans (by rw [M.α_invol]; exact hd_ac.1.symm))
      exact Or.inr (by rw [← M.α_invol d_ac, ← heq]; exact hcr.2)
  let C1 : Finset M.Vertex := C.filter fun x => ∃ U : TriShore M.toCombMap a c x, b ∉ U.intVerts ∧ M.faceOf (M.α d_ac) ∉ U.faces
  let C2 : Finset M.Vertex := C.filter fun x => ∃ U : TriShore M.toCombMap a c x, b ∉ U.intVerts ∧ M.faceOf d_ac ∉ U.faces
  have hC1_le1 : C1.card ≤ 1 := Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => by
    by_contra hne
    rcases Finset.mem_filter.mp hx₁ with ⟨hx1C, U₁, hU1b, h1side⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨hx2C, U₂, hU2b, h2side⟩
    have hx1W : x₁ ∈ W := (Finset.mem_filter.mp hx1C).1
    have hx2W : x₂ ∈ W := (Finset.mem_filter.mp hx2C).1
    rcases triShore_same_side_trichotomy M hconn hS hne d_ac hd_ac U₁ U₂ h1side h2side with h21 | h12
    · exact hnosplit x₁ hx1W U₁ hU1b ⟨x₂, Finset.mem_inter.mpr ⟨hx2W, h21⟩⟩
    · exact hnosplit x₂ hx2W U₂ hU2b ⟨x₁, Finset.mem_inter.mpr ⟨hx1W, h12⟩⟩
  have hC2_le1 : C2.card ≤ 1 := Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => by
    by_contra hne
    rcases Finset.mem_filter.mp hx₁ with ⟨hx1C, U₁, hU1b, h1side⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨hx2C, U₂, hU2b, h2side⟩
    have hx1W : x₁ ∈ W := (Finset.mem_filter.mp hx1C).1
    have hx2W : x₂ ∈ W := (Finset.mem_filter.mp hx2C).1
    let U₁' := U₁.perm hac_ne.symm U₁.hca.symm U₁.hbc.symm (by ext v; simp; tauto)
    let U₂' := U₂.perm hac_ne.symm U₂.hca.symm U₂.hbc.symm (by ext v; simp; tauto)
    have hd_rev : M.vertOf (M.α d_ac) = c ∧ M.vertOf (M.α (M.α d_ac)) = a := ⟨hd_ac.2, by rw [M.α_invol]; exact hd_ac.1⟩
    have htr := triShore_same_side_trichotomy M hconn hS hne (M.α d_ac) hd_rev U₁' U₂'
      (by rw [M.α_invol, U₁.perm_faces]; exact h1side) (by rw [M.α_invol, U₂.perm_faces]; exact h2side)
    rw [U₁.perm_intVerts, U₂.perm_intVerts] at htr
    rcases htr with h21 | h12
    · exact hnosplit x₁ hx1W U₁ hU1b ⟨x₂, Finset.mem_inter.mpr ⟨hx2W, h21⟩⟩
    · exact hnosplit x₂ hx2W U₂ hU2b ⟨x₁, Finset.mem_inter.mpr ⟨hx1W, h12⟩⟩
  have hsub : C ⊆ C1 ∪ C2 := by
    intro x hx
    obtain ⟨U, hUb, h1 | h2⟩ := hU_ex x hx
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, U, hUb, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, U, hUb, h2⟩)
  calc C.card ≤ (C1 ∪ C2).card := Finset.card_le_card hsub
    _ ≤ C1.card + C2.card := Finset.card_union_le C1 C2
    _ ≤ 2 := by omega

/-- **Theorem 7 (`p = 0` Case — Strong Induction on `W.card`):**
On `{a, c, b} ∪ W` where `a, c, b` is a 3-mark path (`¬ undirAdj a b`), `W` is disjoint from
`{a, c, b}`, cyclically `ZMod 3`-labeled, and contains NO `{a, b}` common neighbor, there exists an
acyclic 2-coloring on `{a, c, b} ∪ W` with `col a = 1`, `col b = 1`, `col c = 0`! -/
theorem three_path_zero_common_ind (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a c b : M.Vertex} (hac_ne : a ≠ c) (hcb_ne : c ≠ b) (hab_ne : a ≠ b)
    (hac : (M.toDigraph hS).undirAdj a c) (hcb : (M.toDigraph hS).undirAdj c b)
    (hno_ab : ¬ (M.toDigraph hS).undirAdj a b)
    (n : ℕ) :
    ∀ (W : Finset M.Vertex), W.card ≤ n →
      Disjoint ({a, c, b} : Finset M.Vertex) W →
      (∀ x ∈ W, ¬ ((M.toDigraph hS).undirAdj a x ∧ (M.toDigraph hS).undirAdj b x)) →
      ∀ (labO : M.Vertex → ZMod 3), IsCyclicLabeling M.src M.tgt {v | v ∈ W} labO →
        ∃ col : M.Vertex → Fin 2,
          col a = 1 ∧ col b = 1 ∧ col c = 0 ∧
          (M.toDigraph hS).IsAcyclicColoringOn (({a, c, b} : Finset M.Vertex) ∪ W) 2 col := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hWn hW_disj hno_com labO hlabO
    let G := M.toDigraph hS
    have hnd := M.toDigraph_isOriented hS
    -- Helper: handle splitting off a triangular disk `U : TriShore M p c x` avoiding the other pole `q`!
    have hsplit_edge : ∀ (p q : M.Vertex) (hpc : p ≠ c) (hqc : q ≠ c) (hpq : p ≠ q)
        (hset : ({a, c, b} : Finset M.Vertex) = {p, c, q})
        (x : M.Vertex) (hxW : x ∈ W) (U : TriShore M.toCombMap p c x),
        q ∉ U.intVerts → (W ∩ U.intVerts).Nonempty →
        ∃ col : M.Vertex → Fin 2,
          col a = 1 ∧ col b = 1 ∧ col c = 0 ∧
          G.IsAcyclicColoringOn (({a, c, b} : Finset M.Vertex) ∪ W) 2 col := by
      intro p q hpc hqc hpq hset x hxW U hqU hWU_ne
      let W₁ := W ∩ U.intVerts
      let W₂ := W \ U.intVerts
      have hx_nU : x ∉ U.intVerts := fun h => U.not_mem_bdry_of_mem_intVerts h (by simp)
      have hx_W2 : x ∈ W₂ := Finset.mem_sdiff.mpr ⟨hxW, hx_nU⟩
      have hW2_lt : W₂.card < W.card := by
        obtain ⟨y, hy⟩ := hWU_ne
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h ▸ (Finset.mem_inter.mp hy).1)).2 (Finset.mem_inter.mp hy).2⟩)
      obtain ⟨col₂, hc2a, hc2b, hc2c, hac2⟩ := ih W₂.card (by omega) W₂ le_rfl
        (Disjoint.mono_right Finset.sdiff_subset hW_disj)
        (fun y hy => hno_com y (Finset.mem_sdiff.mp hy).1) labO
        (fun e hs ht => hlabO e (Finset.mem_sdiff.mp hs).1 (Finset.mem_sdiff.mp ht).1)
      have hcp : col₂ p = 1 := by
        have hp_mem : p ∈ ({a, c, b} : Finset M.Vertex) := by rw [hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
        rcases hp_mem with rfl | rfl | rfl; exact hc2a; exact (hpc rfl).elim; exact hc2b
      -- Solve `W₁` on `U : TriShore M p c x` matching `col₂` on `{p, c, x}` via Theorem 6!
      let S₁ : Finset M.Vertex := ({p, c, x} : Finset M.Vertex) ∪ W₁
      let S₂ : Finset M.Vertex := ({a, c, b} : Finset M.Vertex) ∪ W₂
      have hcol1_ex : ∃ col₁ : M.Vertex → Fin 2,
          col₁ p = col₂ p ∧ col₁ c = col₂ c ∧ col₁ x = col₂ x ∧ G.IsAcyclicColoringOn S₁ 2 col₁ := by
        have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun ⟨v, hv⟩ => by interval_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hfin2 (col₂ x) with hx0 | hx1
        · -- `c, x` Red (`0`), `p` Blue (`1`): solve `(c, x, p)` and flip `0 ↔ 1`!
          let U' := U.perm U.hbc U.hca U.hab (by ext v; simp; tauto)
          have hW1_U' : W₁ ⊆ U'.intVerts := by rw [U.perm_intVerts]; exact Finset.inter_subset_right
          obtain ⟨c0, hc0c, hc0x, hc0p, hac0, _⟩ := rooted_triDisk_nonconstant_two_dicoloring M hconn hP hS
            W₁.card U' W₁ le_rfl hW1_U' labO
            (fun e hs ht => hlabO e (Finset.mem_inter.mp hs).1 (Finset.mem_inter.mp ht).1)
          let col₁ : M.Vertex → Fin 2 := fun v => 1 - c0 v
          refine ⟨col₁, by simp [col₁, hc0p, hcp], by simp [col₁, hc0c, hc2c], by simp [col₁, hc0x, hx0], ?_⟩
          intro k
          have hS1_eq : ({c, x, p} : Finset M.Vertex) ∪ W₁ = S₁ := by ext v; simp [S₁]; tauto
          rw [← hS1_eq]
          convert hac0 (1 - k) using 1
          ext v; simp only [Finset.mem_filter, col₁]
          rcases hfin2 (c0 v) with h | h <;> rcases hfin2 k with rfl | rfl <;> simp [h]
        · -- `p, x` Blue (`1`), `c` Red (`0`): solve `(p, x, c)` directly!
          let U' := U.perm U.hca.symm U.hbc.symm U.hab.symm (by ext v; simp; tauto)
          have hW1_U' : W₁ ⊆ U'.intVerts := by rw [U.perm_intVerts]; exact Finset.inter_subset_right
          obtain ⟨col₁, h1p, h1x, h1c, hac1, _⟩ := rooted_triDisk_nonconstant_two_dicoloring M hconn hP hS
            W₁.card U' W₁ le_rfl hW1_U' labO
            (fun e hs ht => hlabO e (Finset.mem_inter.mp hs).1 (Finset.mem_inter.mp ht).1)
          have hS1_eq : ({p, x, c} : Finset M.Vertex) ∪ W₁ = S₁ := by ext v; simp [S₁]; tauto
          exact ⟨col₁, h1p.trans hcp.symm, h1c.trans hc2c.symm, h1x.trans hx1.symm, hS1_eq ▸ hac1⟩
      obtain ⟨col₁, h1p, h1c, h1x, hac1⟩ := hcol1_ex
      have hunion : S₁ ∪ S₂ = ({a, c, b} : Finset M.Vertex) ∪ W := by
        ext v; simp only [S₁, S₂, W₁, W₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (((rfl | rfl | rfl) | ⟨hvW, _⟩) | (hvR | ⟨hvW, _⟩))
          · left; have hm : v ∈ ({a, c, b} : Finset M.Vertex) := by rw [hset]; simp
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
          · left; simp
          · right; exact hxW
          · right; exact hvW
          · left; exact hvR
          · right; exact hvW
        · rintro (hvR | hvW)
          · exact Or.inr (Or.inl hvR)
          · by_cases hvU : v ∈ U.intVerts
            · exact Or.inl (Or.inr ⟨hvW, hvU⟩)
            · exact Or.inr (Or.inr ⟨hvW, hvU⟩)
      have hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = p ∨ v = c ∨ v = x := by
        intro v hv1 hv2
        rcases Finset.mem_union.mp hv1 with hb | hw1
        · simpa only [Finset.mem_insert, Finset.mem_singleton] using hb
        · exfalso
          rcases Finset.mem_inter.mp hw1 with ⟨hvW, hvUi⟩
          rcases Finset.mem_union.mp hv2 with hvR | hvW2
          · exact Finset.disjoint_left.mp hW_disj hvR hvW
          · exact (Finset.mem_sdiff.mp hvW2).2 hvUi
      have hnocross : ∀ u ∈ S₁, u ∉ S₂ → ∀ v ∈ S₂, v ∉ S₁ → ¬ G.undirAdj u v := by
        intro u hu1 huN2 v hv2 hvN1 hadj
        have hu_Ui : u ∈ U.intVerts := by
          rcases Finset.mem_union.mp hu1 with hb | hw
          · exfalso; apply huN2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl
            · exact Finset.mem_union_left _ (by rw [hset]; simp)
            · exact Finset.mem_union_left _ (by simp)
            · exact Finset.mem_union_right _ hx_W2
          · exact (Finset.mem_inter.mp hw).2
        have hv_Uc : v ∈ U.compl.intVerts := by
          have hv_nb : v ∉ ({p, c, x} : Finset M.Vertex) := fun h => hvN1 (Finset.mem_union_left _ h)
          refine (U.mem_compl_intVerts_iff hv_nb).mpr fun hvUi => ?_
          rcases Finset.mem_union.mp hv2 with hvR | hvW2
          · rw [hset] at hvR; simp only [Finset.mem_insert, Finset.mem_singleton] at hvR
            rcases hvR with rfl | rfl | rfl
            · exact hv_nb (by simp)
            · exact hv_nb (by simp)
            · exact hqU hvUi
          · exact (Finset.mem_sdiff.mp hvW2).2 hvUi
        obtain ⟨d, hd1, hd2⟩ := exists_dart_of_undirAdj M hS hadj
        exact U.no_cross_edge hu_Ui hv_Uc d ⟨hd1, hd2⟩
      have hac := isAcyclicColoringOn_union_of_tri_cut G (p := p) (q := c) (r := x)
        (Finset.mem_union_left _ (by simp)) (Finset.mem_union_left _ (by simp)) (Finset.mem_union_left _ (by simp))
        (Finset.mem_union_left _ (by rw [hset]; simp)) (Finset.mem_union_left _ (by simp)) (Finset.mem_union_right _ hx_W2)
        hinter hnocross
        (triShore_corners_undirAdj M hS U (by simp) (by simp) U.hab)
        (triShore_corners_undirAdj M hS U (by simp) (by simp) U.hbc)
        (triShore_corners_undirAdj M hS U (by simp) (by simp) U.hca)
        col₁ col₂ h1p h1c h1x (by rw [h1p, h1c, hcp, hc2c]; rintro ⟨h, _⟩; exact absurd h (by decide)) hac1 hac2
      rw [hunion] at hac
      let col : M.Vertex → Fin 2 := fun v => if v ∈ S₁ then col₁ v else col₂ v
      have hcol_S2 : ∀ v ∈ S₂, col v = col₂ v := fun v hv => by
        by_cases hv1 : v ∈ S₁
        · simp only [col, hv1, ↓reduceIte]
          rcases hinter v hv1 hv with rfl | rfl | rfl <;> assumption
        · simp [col, hv1]
      exact ⟨col, (hcol_S2 a (Finset.mem_union_left _ (by simp))).trans hc2a,
        (hcol_S2 b (Finset.mem_union_left _ (by simp))).trans hc2b,
        (hcol_S2 c (Finset.mem_union_left _ (by simp))).trans hc2c, hac⟩
    by_cases hsp_a : ∃ x ∈ W, ∃ U : TriShore M.toCombMap a c x, b ∉ U.intVerts ∧ (W ∩ U.intVerts).Nonempty
    · obtain ⟨x, hxW, U, hUb, hne⟩ := hsp_a
      exact hsplit_edge a b hac_ne hcb_ne.symm hab_ne rfl x hxW U hUb hne
    · by_cases hsp_b : ∃ x ∈ W, ∃ U : TriShore M.toCombMap b c x, a ∉ U.intVerts ∧ (W ∩ U.intVerts).Nonempty
      · obtain ⟨x, hxW, U, hUa, hne⟩ := hsp_b
        exact hsplit_edge b a hcb_ne.symm hac_ne hab_ne.symm (by ext v; simp; tauto) x hxW U hUa hne
      · -- **Base case (`p = 0`, no `ac`- or `bc`-split):** at most 4 mixed common neighbors in `W`!
        push Not at hsp_a hsp_b
        have hc_ac := card_common_nbrs_le_two_of_no_edge_split M hconn hP hS hac_ne hcb_ne hab_ne hac W hW_disj
          (fun x hxW U hUb hne => Finset.nonempty_iff_ne_empty.mp hne (hsp_a x hxW U hUb))
        have hc_bc := card_common_nbrs_le_two_of_no_edge_split M hconn hP hS hcb_ne.symm hac_ne.symm hab_ne.symm hcb.symm W
          (by convert hW_disj using 1; ext v; simp; tauto)
          (fun x hxW U hUa hne => Finset.nonempty_iff_ne_empty.mp hne (hsp_b x hxW U hUa))
        let M_mix : Finset M.Vertex := W.filter fun x => G.undirAdj c x ∧ (G.undirAdj a x ∨ G.undirAdj b x)
        have hM_card : M_mix.card ≤ 4 := by
          have hsub : M_mix ⊆ (W.filter fun x => G.undirAdj a x ∧ G.undirAdj c x) ∪
              (W.filter fun x => G.undirAdj b x ∧ G.undirAdj c x) := by
            intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxW, hcx, hax | hbx⟩
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxW, hax, hcx⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxW, hbx, hcx⟩)
          calc M_mix.card ≤ _ := Finset.card_le_card hsub
            _ ≤ _ + _ := Finset.card_union_le _ _
            _ ≤ 4 := by dsimp only [G] at *; omega
        obtain ⟨f, hf_le1⟩ := exists_zmod3_fiber_card_le_one M_mix labO hM_card
        -- Choose `B ≠ f` (aligned with the single blue spoke if `M_mix ∩ lab⁻¹(f)` has a unique vertex `v₀`!).
        have hB_ex : ∃ B : ZMod 3, B ≠ f ∧
            ∀ v ∈ M_mix, labO v = f →
              (∀ u ∈ ({a, b} : Finset M.Vertex), G.adj u v → B = f - 1) ∧
              (∀ u ∈ ({a, b} : Finset M.Vertex), G.adj v u → B = f + 1) := by
          by_cases hexv : ∃ v₀ ∈ M_mix, labO v₀ = f
          · obtain ⟨v₀, hv₀M, hv₀f⟩ := hexv
            have hv₀_uniq : ∀ v ∈ M_mix, labO v = f → v = v₀ := fun v hvM hvf =>
              Finset.card_le_one.mp hf_le1 v (Finset.mem_filter.mpr ⟨hvM, hvf⟩)
                v₀ (Finset.mem_filter.mpr ⟨hv₀M, hv₀f⟩)
            rcases Finset.mem_filter.mp hv₀M with ⟨hv₀W, _, hv₀a | hv₀b⟩
            · -- `v₀` touches `a` and NOT `b` (`p = 0`!).
              have hnot_b : ¬ G.undirAdj b v₀ := fun hb => hno_com v₀ hv₀W ⟨hv₀a, hb⟩
              rcases hv₀a with hav | hva
              · refine ⟨f - 1, by rcases zmod3_cases f with rfl | rfl | rfl <;> decide, fun v hvM hvf => ?_⟩
                rw [hv₀_uniq v hvM hvf]
                refine ⟨fun _ _ _ => rfl, fun u hu hvu => ?_⟩
                rcases Finset.mem_insert.mp hu with hua | hu'
                · rw [hua] at hvu; exact (hnd a v₀ hav hvu).elim
                · rw [Finset.mem_singleton.mp hu'] at hvu; exact (hnot_b (Or.inr hvu)).elim
              · refine ⟨f + 1, by rcases zmod3_cases f with rfl | rfl | rfl <;> decide, fun v hvM hvf => ?_⟩
                rw [hv₀_uniq v hvM hvf]
                refine ⟨fun u hu huv => ?_, fun _ _ _ => rfl⟩
                rcases Finset.mem_insert.mp hu with hua | hu'
                · rw [hua] at huv; exact (hnd v₀ a hva huv).elim
                · rw [Finset.mem_singleton.mp hu'] at huv; exact (hnot_b (Or.inl huv)).elim
            · -- `v₀` touches `b` and NOT `a` (`p = 0`!).
              have hnot_a : ¬ G.undirAdj a v₀ := fun ha => hno_com v₀ hv₀W ⟨ha, hv₀b⟩
              rcases hv₀b with hbv | hvb
              · refine ⟨f - 1, by rcases zmod3_cases f with rfl | rfl | rfl <;> decide, fun v hvM hvf => ?_⟩
                rw [hv₀_uniq v hvM hvf]
                refine ⟨fun _ _ _ => rfl, fun u hu hvu => ?_⟩
                rcases Finset.mem_insert.mp hu with hua | hu'
                · rw [hua] at hvu; exact (hnot_a (Or.inr hvu)).elim
                · rw [Finset.mem_singleton.mp hu'] at hvu; exact (hnd b v₀ hbv hvu).elim
              · refine ⟨f + 1, by rcases zmod3_cases f with rfl | rfl | rfl <;> decide, fun v hvM hvf => ?_⟩
                rw [hv₀_uniq v hvM hvf]
                refine ⟨fun u hu huv => ?_, fun _ _ _ => rfl⟩
                rcases Finset.mem_insert.mp hu with hua | hu'
                · rw [hua] at huv; exact (hnot_a (Or.inl huv)).elim
                · rw [Finset.mem_singleton.mp hu'] at huv; exact (hnd v₀ b hvb huv).elim
          · push Not at hexv
            exact ⟨f + 1, by rcases zmod3_cases f with rfl | rfl | rfl <;> decide,
              fun v hvM hvf => (hexv v hvM hvf).elim⟩
        obtain ⟨B, hB_f, hB_align⟩ := hB_ex
        obtain ⟨R, hR_f, hR_B⟩ := exists_zmod3_avoiding_two f B
        have hcov3 : ∀ z : ZMod 3, z = f ∨ z = B ∨ z = R := by
          intro z; by_contra h; push Not at h
          have h4 : ({f, B, R, z} : Finset (ZMod 3)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hB_f.symm, hR_f.symm, Ne.symm h.1]),
              Finset.card_insert_of_notMem (by simp [hR_B.symm, Ne.symm h.2.1]),
              Finset.card_pair (Ne.symm h.2.2)]
          have hle : ({f, B, R, z} : Finset (ZMod 3)).card ≤ Fintype.card (ZMod 3) := Finset.card_le_univ _
          rw [ZMod.card] at hle; omega
        let col : M.Vertex → Fin 2 := fun v =>
          if v = a ∨ v = b then 1
          else if v = c then 0
          else if labO v = B then 1
          else if labO v = R then 0
          else if G.undirAdj c v then 1 else 0
        have hca : col a = 1 := by simp [col]
        have hcb_v : col b = 1 := by simp [col]
        have hcc : col c = 0 := by simp [col, hac_ne.symm, hcb_ne]
        have hW_ne : ∀ v ∈ W, v ≠ a ∧ v ≠ c ∧ v ≠ b := fun v hv => by
          have h := Finset.disjoint_right.mp hW_disj hv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact ⟨h.1, h.2.1, h.2.2⟩
        have hlabG : IsCyclicLabelingDigraph G {v | v ∈ W} labO :=
          (isCyclicLabeling_iff_digraph M hS _ labO).mp hlabO
        have hacyc_indep : ∀ (X : Finset M.Vertex), (∀ u ∈ X, ∀ v ∈ X, ¬ G.adj u v) → G.IsAcyclic X := by
          intro X hind v hcyc
          obtain ⟨k, g, hk, _, _, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp hcyc
          exact hind _ (hst 0 hk).1 _ (hst 0 hk).2.1 (hst 0 hk).2.2
        refine ⟨col, hca, hcb_v, hcc, fun k => ?_⟩
        have hk2 : k = 0 ∨ k = 1 := by rcases k with ⟨kv, hkv⟩; interval_cases kv <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hk2 with rfl | rfl
        · -- **Red (`col = 0`)**: `H = {c}`, `W0` labels in `{R, f}`, no `f`-Red touches `c`!
          let W0 := W.filter fun v => col v = 0
          have hfilt : (({a, c, b} : Finset M.Vertex) ∪ W).filter (fun v => col v = 0) = {c} ∪ W0 := by
            ext v; simp only [W0, Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(rfl | rfl | rfl) | hvW, hc0⟩
              · rw [hca] at hc0; exact absurd hc0 (by decide)
              · exact Or.inl rfl
              · rw [hcb_v] at hc0; exact absurd hc0 (by decide)
              · exact Or.inr ⟨hvW, hc0⟩
            · rintro (rfl | ⟨hvW, hc0⟩)
              · exact ⟨Or.inl (Or.inr (Or.inl rfl)), hcc⟩
              · exact ⟨Or.inr hvW, hc0⟩
          rw [hfilt]
          refine isAcyclic_two_label_with_hubs G {c} W0 labO R f
            (fun u v hu hv => hlabG u v (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1) ?_ ?_ ?_ ?_
          · intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvW, hc0⟩; have hne := hW_ne v hvW
            rcases hcov3 (labO v) with h | h | h
            · exact Or.inr h
            · exfalso; simp only [col, hne.1, hne.2.1, hne.2.2, or_self, ↓reduceIte, h] at hc0
              exact absurd hc0 (by decide)
            · exact Or.inl h
          · intro v hv hlf h hh hadj; rw [Finset.mem_singleton.mp hh] at hadj
            rcases Finset.mem_filter.mp hv with ⟨hvW, hc0⟩; have hne := hW_ne v hvW
            simp only [col, hne.1, hne.2.1, hne.2.2, or_self, ↓reduceIte, hlf, hB_f.symm, hR_f.symm, hadj] at hc0
            exact absurd hc0 (by decide)
          · exact hacyc_indep {c} fun u hu v hv hadj => by
              rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hadj; exact G.loopless c hadj
          · intro h1 hh1 h2 hh2 v _ h1v hv2
            rw [Finset.mem_singleton.mp hh1] at h1v; rw [Finset.mem_singleton.mp hh2] at hv2
            exact hnd c v h1v hv2
        · -- **Blue (`col = 1`)**: any unique `f`-vertex `v₀ ∈ M_mix` is a Blue source or Blue sink,
          -- so no Blue cycle visits `v₀`; removing `v₀` leaves `{a, b} ∪ W1'` handled by `isAcyclic_two_label_with_hubs`!
          let S1 := (({a, c, b} : Finset M.Vertex) ∪ W).filter fun v => col v = 1
          let W1' := (W.filter fun v => col v = 1).filter fun v => ¬ (v ∈ M_mix ∧ labO v = f)
          have hblue_no_mix : ∀ v ∈ S1, v ∈ M_mix → labO v = f →
              (∀ w ∈ S1, ¬ G.adj v w) ∨ (∀ w ∈ S1, ¬ G.adj w v) := by
            intro v _ hvM hvf
            have hvW : v ∈ W := (Finset.mem_filter.mp hvM).1
            have hne := hW_ne v hvW
            have halign := hB_align v hvM hvf
            -- Look at `B = f - 1` vs `B = f + 1` (if `B = f - 1`, `v` is a Blue sink; if `B = f + 1`, Blue source!).
            have hB_cases : B = f - 1 ∨ B = f + 1 := by
              rcases zmod3_cases f with rfl | rfl | rfl <;> rcases zmod3_cases B with rfl | rfl | rfl <;>
                first | exact (hB_f rfl).elim | decide
            rcases hB_cases with hBm | hBp
            · -- `B = f - 1`: `v` has NO outgoing Blue edges (`v → w` impossible for `w ∈ {a, b}` and for `w ∈ W_Blue`!).
              left; intro w hw hvw
              rcases Finset.mem_filter.mp hw with ⟨hwU, hwc1⟩
              rcases Finset.mem_union.mp hwU with hwR | hwW
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
                rcases hwR with hwa | hwc | hwb
                · rw [hwa] at hvw
                  have := halign.2 a (by simp) hvw; rw [hBm] at this
                  exact absurd this (by rcases zmod3_cases f with rfl | rfl | rfl <;> decide)
                · rw [hwc, hcc] at hwc1; exact absurd hwc1 (by decide)
                · rw [hwb] at hvw
                  have := halign.2 b (by simp) hvw; rw [hBm] at this
                  exact absurd this (by rcases zmod3_cases f with rfl | rfl | rfl <;> decide)
              · have hlw : labO w = f + 1 := by rw [← hvf]; exact hlabG v w hvW hwW hvw
                have hneW := hW_ne w hwW
                have hlw_neB : labO w ≠ B := by rw [hlw, hBm]; rcases zmod3_cases f with rfl | rfl | rfl <;> decide
                have hlw_neF : labO w ≠ f := by rw [hlw]; exact (zmod3_ne_add_one f).symm
                have hlwR : labO w = R := by
                  rcases hcov3 (labO w) with h | h | h; exact (hlw_neF h).elim; exact (hlw_neB h).elim; exact h
                simp only [col, hneW.1, hneW.2.1, hneW.2.2, or_self, ↓reduceIte, hlwR, hR_B] at hwc1
                exact absurd hwc1 (by decide)
            · -- `B = f + 1`: `v` has NO incoming Blue edges!
              right; intro w hw hwv
              rcases Finset.mem_filter.mp hw with ⟨hwU, hwc1⟩
              rcases Finset.mem_union.mp hwU with hwR | hwW
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
                rcases hwR with hwa | hwc | hwb
                · rw [hwa] at hwv
                  have := halign.1 a (by simp) hwv; rw [hBp] at this
                  exact absurd this (by rcases zmod3_cases f with rfl | rfl | rfl <;> decide)
                · rw [hwc, hcc] at hwc1; exact absurd hwc1 (by decide)
                · rw [hwb] at hwv
                  have := halign.1 b (by simp) hwv; rw [hBp] at this
                  exact absurd this (by rcases zmod3_cases f with rfl | rfl | rfl <;> decide)
              · have hlw : labO w = f - 1 := by
                  have h1 := hlabG w v hwW hvW hwv; rw [hvf] at h1
                  calc labO w = (labO w + 1) - 1 := by ring
                    _ = f - 1 := by rw [← h1]
                have hneW := hW_ne w hwW
                have hlw_neB : labO w ≠ B := by rw [hlw, hBp]; rcases zmod3_cases f with rfl | rfl | rfl <;> decide
                have hlw_neF : labO w ≠ f := by rw [hlw]; rcases zmod3_cases f with rfl | rfl | rfl <;> decide
                have hlwR : labO w = R := by
                  rcases hcov3 (labO w) with h | h | h; exact (hlw_neF h).elim; exact (hlw_neB h).elim; exact h
                simp only [col, hneW.1, hneW.2.1, hneW.2.2, or_self, ↓reduceIte, hlwR, hR_B] at hwc1
                exact absurd hwc1 (by decide)
          -- Hence any Blue cycle in `S1` avoids `{v ∈ M_mix | labO v = f}`, so stays in `{a, b} ∪ W1'`!
          have hW1'_acyc : G.IsAcyclic (({a, b} : Finset M.Vertex) ∪ W1') := by
            refine isAcyclic_two_label_with_hubs G {a, b} W1' labO B f
              (fun u v hu hv => hlabG u v (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
                (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1) ?_ ?_ ?_ ?_
            · intro v hv
              rcases Finset.mem_filter.mp (Finset.mem_filter.mp hv).1 with ⟨hvW, hvc1⟩
              have hne := hW_ne v hvW
              rcases hcov3 (labO v) with h | h | h
              · exact Or.inr h
              · exact Or.inl h
              · exfalso; simp only [col, hne.1, hne.2.1, hne.2.2, or_self, ↓reduceIte, h, hR_B] at hvc1
                exact absurd hvc1 (by decide)
            · intro v hv hlf h hh hadj
              rcases Finset.mem_filter.mp hv with ⟨hv1, hnotmix⟩
              rcases Finset.mem_filter.mp hv1 with ⟨hvW, hvc1⟩
              have hne := hW_ne v hvW
              have hcv : G.undirAdj c v := by
                by_contra hnc
                simp only [col, hne.1, hne.2.1, hne.2.2, or_self, ↓reduceIte, hlf, hB_f.symm, hR_f.symm, hnc] at hvc1
                exact absurd hvc1 (by decide)
              apply hnotmix; refine ⟨Finset.mem_filter.mpr ⟨hvW, hcv, ?_⟩, hlf⟩
              rcases Finset.mem_insert.mp hh with rfl | hh'
              · exact Or.inl hadj
              · rw [Finset.mem_singleton.mp hh'] at hadj; exact Or.inr hadj
            · exact hacyc_indep {a, b} fun u hu v hv hadj => by
                rcases Finset.mem_insert.mp hu with hua | hu' <;> rcases Finset.mem_insert.mp hv with hva | hv'
                · rw [hua, hva] at hadj; exact G.loopless a hadj
                · rw [hua, Finset.mem_singleton.mp hv'] at hadj; exact hno_ab (Or.inl hadj)
                · rw [Finset.mem_singleton.mp hu', hva] at hadj; exact hno_ab (Or.inr hadj)
                · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at hadj; exact G.loopless b hadj
            · intro h1 hh1 h2 hh2 v hv h1v hv2
              have hvW : v ∈ W := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
              rcases Finset.mem_insert.mp hh1 with rfl | hh1' <;> rcases Finset.mem_insert.mp hh2 with rfl | hh2'
              · exact hnd _ v h1v hv2
              · rw [Finset.mem_singleton.mp hh2'] at hv2; exact hno_com v hvW ⟨Or.inl h1v, Or.inr hv2⟩
              · rw [Finset.mem_singleton.mp hh1'] at h1v; exact hno_com v hvW ⟨Or.inr hv2, Or.inl h1v⟩
              · rw [Finset.mem_singleton.mp hh1'] at h1v; rw [Finset.mem_singleton.mp hh2'] at hv2
                exact hnd b v h1v hv2
          intro v₀ hcyc
          obtain ⟨m, g, hm, hg0, hgm, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp hcyc
          have hmem_sub : ∀ i < m, g i ∈ ({a, b} : Finset M.Vertex) ∪ W1' := by
            intro i hi
            have hgi : g i ∈ S1 := (hst i hi).1
            have hnot_mix : ¬ (g i ∈ M_mix ∧ labO (g i) = f) := by
              rintro ⟨hM, hlf⟩
              rcases hblue_no_mix (g i) hgi hM hlf with hno_out | hno_in
              · exact hno_out (g (i + 1)) (hst i hi).2.1 (hst i hi).2.2
              · by_cases hi0 : i = 0
                · subst hi0
                  have hs_last := hst (m - 1) (by omega)
                  rw [show m - 1 + 1 = m by omega, hgm, ← hg0] at hs_last
                  exact hno_in (g (m - 1)) hs_last.1 hs_last.2.2
                · have hs_prev := hst (i - 1) (by omega)
                  rw [show i - 1 + 1 = i by omega] at hs_prev
                  exact hno_in (g (i - 1)) hs_prev.1 hs_prev.2.2
            rcases Finset.mem_filter.mp hgi with ⟨hU, hc1⟩
            rcases Finset.mem_union.mp hU with hR | hW
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hR
              rcases hR with h | h | h
              · exact Finset.mem_union_left _ (by simp [h])
              · rw [h, hcc] at hc1; exact absurd hc1 (by decide)
              · exact Finset.mem_union_left _ (by simp [h])
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hW, hc1⟩, hnot_mix⟩)
          refine hW1'_acyc v₀ ((HoleRotation.Digraph.transGen_iff_exists_walk).mpr ⟨m, g, hm, hg0, hgm, fun i hi => ?_⟩)
          refine ⟨hmem_sub i hi, ?_, (hst i hi).2.2⟩
          by_cases hl : i + 1 < m
          · exact hmem_sub (i + 1) hl
          · rw [show i + 1 = m by omega, hgm, ← hg0]; exact hmem_sub 0 hm

/-! ### 5C. Cyclic Two-Pole Sector Decomposition (`p ≥ 1`), End Disks & Unified 3-Mark 2-Dicoloring -/

/-- Singleton-cut gluing and reachability preservation: if `A ∩ B ⊆ {x}` with no edges between
`A \ B` and `B \ A`, and both `A` and `B` are acyclic, then:
1. `A ∪ B` is acyclic,
2. reachability between vertices of `A` is unchanged in `A ∪ B`, and
3. every path from `A \ {x}` to `B \ {x}` passes through `x` via `A` then `B`! -/
private lemma transGen_union_of_singleton_cut {V : Type*} [DecidableEq V]
    (D : HoleRotation.Digraph V) {A B : Finset V} {x : V}
    (hinter : ∀ v, v ∈ A → v ∈ B → v = x)
    (hcross : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → ¬ D.undirAdj a b)
    (hA : D.IsAcyclic A) (hB : D.IsAcyclic B) :
    D.IsAcyclic (A ∪ B) ∧
    (∀ p ∈ A, ∀ q ∈ A, Relation.TransGen (D.stepIn (A ∪ B)) p q ↔ Relation.TransGen (D.stepIn A) p q) ∧
    (∀ p ∈ A, p ≠ x → ∀ q ∈ B, q ≠ x → Relation.TransGen (D.stepIn (A ∪ B)) p q →
      Relation.TransGen (D.stepIn A) p x ∧ Relation.TransGen (D.stepIn B) x q) := by
  have hac : D.IsAcyclic (A ∪ B) :=
    isAcyclic_union_of_two_cut_no_back D (x := x) (y := x)
      (fun v hv1 hv2 => Or.inl (hinter v hv1 hv2)) hcross hA hB (hA x) (hB x)
  -- Helper: any walk inside `A ∪ B` starting and ending in `A` stays in `A`!
  have hpresA : ∀ p ∈ A, ∀ q ∈ A,
      Relation.TransGen (D.stepIn (A ∪ B)) p q ↔ Relation.TransGen (D.stepIn A) p q := by
    intro p hp q hq
    constructor
    · intro htr
      obtain ⟨L, f, hL_pos, hf0, hfL, hstep⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
      suffices ∀ (d : ℕ) (a : ℕ), a + d ≤ L → 0 < d → f a ∈ A → f (a + d) ∈ A →
          Relation.TransGen (D.stepIn A) (f a) (f (a + d)) by
        have h := this L 0 (by omega) hL_pos (hf0.symm ▸ hp) (by simpa [hfL] using hq)
        simpa [hf0, hfL] using h
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro a had hd hfa hfb
        by_cases h1 : d = 1
        · subst h1; exact Relation.TransGen.single ⟨hfa, hfb, (hstep a (by omega)).2.2⟩
        · by_cases hexA : ∃ t, a < t ∧ t < a + d ∧ f t ∈ A
          · obtain ⟨t, hat, htd, hft⟩ := hexA
            have hl := ih (t - a) (by omega) a (by omega) (by omega) hfa
              (by simpa [show a + (t - a) = t by omega] using hft)
            have hr := ih (a + d - t) (by omega) t (by omega) (by omega) hft
              (by simpa [show t + (a + d - t) = a + d by omega] using hfb)
            have hl' : Relation.TransGen (D.stepIn A) (f a) (f t) := by convert hl using 2; omega
            have hr' : Relation.TransGen (D.stepIn A) (f t) (f (a + d)) := by convert hr using 2; omega
            exact Relation.TransGen.trans hl' hr'
          · push Not at hexA
            exfalso
            have hmidB : ∀ t, a < t → t < a + d → f t ∈ B ∧ f t ∉ A := fun t hat htd =>
              ⟨(Finset.mem_union.mp (hstep t (by omega)).1).resolve_left (hexA t hat htd), hexA t hat htd⟩
            have hfaB : f a ∈ B := by
              by_contra hnaB
              have h1B := hmidB (a + 1) (by omega) (by omega)
              exact hcross _ hfa hnaB _ h1B.1 h1B.2 (Or.inl (hstep a (by omega)).2.2)
            have hfbB : f (a + d) ∈ B := by
              by_contra hnbB
              have h1B := hmidB (a + d - 1) (by omega) (by omega)
              have hs := hstep (a + d - 1) (by omega)
              rw [show a + d - 1 + 1 = a + d by omega] at hs
              exact hcross _ hfb hnbB _ h1B.1 h1B.2 (Or.inr hs.2.2)
            have htrB : Relation.TransGen (D.stepIn B) (f a) (f (a + d)) := by
              refine (HoleRotation.Digraph.transGen_iff_exists_walk).mpr
                ⟨d, fun i => f (a + i), hd, by simp, rfl, fun i hi => ?_⟩
              have hs := hstep (a + i) (by omega)
              have h1m : f (a + i) ∈ B := by
                by_cases hi0 : i = 0; subst hi0; simpa using hfaB; exact (hmidB (a + i) (by omega) (by omega)).1
              have h2m : f (a + (i + 1)) ∈ B := by
                by_cases hil : i + 1 = d; rw [hil]; exact hfbB; exact (hmidB (a + (i + 1)) (by omega) (by omega)).1
              exact ⟨h1m, h2m, by simpa [Nat.add_assoc] using hs.2.2⟩
            have hfx1 : f a = x := hinter _ hfa hfaB
            have hfx2 : f (a + d) = x := hinter _ hfb hfbB
            exact hB x (by rwa [hfx1, hfx2] at htrB)
    · intro htr
      clear hp hq
      induction htr with
      | single h => exact Relation.TransGen.single ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩
      | tail _ h ih => exact Relation.TransGen.tail ih ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩
  -- Symmetric version for `B`:
  have hpresB : ∀ p ∈ B, ∀ q ∈ B,
      Relation.TransGen (D.stepIn (A ∪ B)) p q ↔ Relation.TransGen (D.stepIn B) p q := by
    intro p hp q hq
    have hsw : A ∪ B = B ∪ A := Finset.union_comm A B
    rw [hsw]
    constructor
    · intro htr
      obtain ⟨L, f, hL_pos, hf0, hfL, hstep⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
      suffices ∀ (d : ℕ) (a : ℕ), a + d ≤ L → 0 < d → f a ∈ B → f (a + d) ∈ B →
          Relation.TransGen (D.stepIn B) (f a) (f (a + d)) by
        have h := this L 0 (by omega) hL_pos (hf0.symm ▸ hp) (by simpa [hfL] using hq)
        simpa [hf0, hfL] using h
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro a had hd hfa hfb
        by_cases h1 : d = 1
        · subst h1; exact Relation.TransGen.single ⟨hfa, hfb, (hstep a (by omega)).2.2⟩
        · by_cases hexB : ∃ t, a < t ∧ t < a + d ∧ f t ∈ B
          · obtain ⟨t, hat, htd, hft⟩ := hexB
            have hl := ih (t - a) (by omega) a (by omega) (by omega) hfa
              (by simpa [show a + (t - a) = t by omega] using hft)
            have hr := ih (a + d - t) (by omega) t (by omega) (by omega) hft
              (by simpa [show t + (a + d - t) = a + d by omega] using hfb)
            have hl' : Relation.TransGen (D.stepIn B) (f a) (f t) := by convert hl using 2; omega
            have hr' : Relation.TransGen (D.stepIn B) (f t) (f (a + d)) := by convert hr using 2; omega
            exact Relation.TransGen.trans hl' hr'
          · push Not at hexB
            exfalso
            have hmidA : ∀ t, a < t → t < a + d → f t ∈ A ∧ f t ∉ B := fun t hat htd =>
              ⟨(Finset.mem_union.mp (hstep t (by omega)).1).resolve_left (hexB t hat htd), hexB t hat htd⟩
            have hfaA : f a ∈ A := by
              by_contra hnaA
              have h1A := hmidA (a + 1) (by omega) (by omega)
              exact hcross _ h1A.1 h1A.2 _ hfa hnaA (Or.inr (hstep a (by omega)).2.2)
            have hfbA : f (a + d) ∈ A := by
              by_contra hnbA
              have h1A := hmidA (a + d - 1) (by omega) (by omega)
              have hs := hstep (a + d - 1) (by omega)
              rw [show a + d - 1 + 1 = a + d by omega] at hs
              exact hcross _ h1A.1 h1A.2 _ hfb hnbA (Or.inl hs.2.2)
            have htrA : Relation.TransGen (D.stepIn A) (f a) (f (a + d)) := by
              refine (HoleRotation.Digraph.transGen_iff_exists_walk).mpr
                ⟨d, fun i => f (a + i), hd, by simp, rfl, fun i hi => ?_⟩
              have hs := hstep (a + i) (by omega)
              have h1m : f (a + i) ∈ A := by
                by_cases hi0 : i = 0; subst hi0; simpa using hfaA; exact (hmidA (a + i) (by omega) (by omega)).1
              have h2m : f (a + (i + 1)) ∈ A := by
                by_cases hil : i + 1 = d; rw [hil]; exact hfbA; exact (hmidA (a + (i + 1)) (by omega) (by omega)).1
              exact ⟨h1m, h2m, by simpa [Nat.add_assoc] using hs.2.2⟩
            have hfx1 : f a = x := hinter _ hfaA hfa
            have hfx2 : f (a + d) = x := hinter _ hfbA hfb
            exact hA x (by rwa [hfx1, hfx2] at htrA)
    · intro htr
      clear hp hq
      induction htr with
      | single h => exact Relation.TransGen.single ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩
      | tail _ h ih => exact Relation.TransGen.tail ih ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩
  refine ⟨hac, hpresA, fun p hpA hpx q hqB hqx htr => ?_⟩
  obtain ⟨L, f, hL_pos, hf0, hfL, hstep⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
  have hpNB : p ∉ B := fun hpB => hpx (hinter p hpA hpB)
  have hqNA : q ∉ A := fun hqA => hqx (hinter q hqA hqB)
  -- Find first `t ≤ L` with `f t ∈ B`!
  have hexB : ∃ t, t ≤ L ∧ f t ∈ B := ⟨L, le_rfl, hfL.symm ▸ hqB⟩
  let t0 := Nat.find hexB
  have ht0_spec : t0 ≤ L ∧ f t0 ∈ B := Nat.find_spec hexB
  have ht0_pos : 0 < t0 := by
    by_contra h0; have hz : t0 = 0 := by omega
    exact hpNB (by rw [← hf0, ← hz]; exact ht0_spec.2)
  have hprev_NB : f (t0 - 1) ∉ B := fun hb => Nat.find_min hexB (by omega) ⟨by omega, hb⟩
  have hprev_A : f (t0 - 1) ∈ A :=
    (Finset.mem_union.mp (hstep (t0 - 1) (by omega)).1).resolve_right hprev_NB
  have hs0 := hstep (t0 - 1) (by omega)
  rw [show t0 - 1 + 1 = t0 by omega] at hs0
  have hft0_A : f t0 ∈ A := by
    by_contra hna
    exact hcross _ hprev_A hprev_NB _ ht0_spec.2 hna (Or.inl hs0.2.2)
  have hft0_x : f t0 = x := hinter _ hft0_A ht0_spec.2
  have ht0_lt_L : t0 < L := by
    by_contra hge
    have heq : t0 = L := by omega
    exact hqx (by rw [← hfL, ← heq]; exact hft0_x)
  have htr1 : Relation.TransGen (D.stepIn (A ∪ B)) p x :=
    (HoleRotation.Digraph.transGen_iff_exists_walk).mpr
      ⟨t0, f, ht0_pos, hf0, hft0_x, fun i hi => hstep i (by omega)⟩
  have htr2 : Relation.TransGen (D.stepIn (A ∪ B)) x q :=
    (HoleRotation.Digraph.transGen_iff_exists_walk).mpr
      ⟨L - t0, fun i => f (t0 + i), by omega, by simpa using hft0_x,
        by dsimp only; rw [show t0 + (L - t0) = L by omega]; exact hfL,
        fun i hi => by simpa [Nat.add_assoc] using hstep (t0 + i) (by omega)⟩
  exact ⟨(hpresA p hpA x (hft0_x ▸ hft0_A)).mp htr1, (hpresB x (hft0_x ▸ ht0_spec.2) q hqB).mp htr2⟩

/-- **Oriented Cycle Acyclicity Lemma (`isAcyclic_oriented_cycle`):**
Any oriented relation `R` supported on the edges of a `k`-cycle (`k ≥ 2`) that misses at least one
clockwise step `i₁ → succ i₁` AND at least one counterclockwise step `succ i₂ → i₂` has NO directed
cycle! -/
private lemma isAcyclic_oriented_cycle {k : ℕ} (hk2 : 2 ≤ k) (R : Fin k → Fin k → Prop)
    (hcyc_edge : ∀ u v : Fin k, R u v → v = finSucc (by omega) u ∨ u = finSucc (by omega) v)
    (hori : ∀ u v : Fin k, R u v → ¬ R v u)
    (hmiss_cw : ∃ i₁ : Fin k, ¬ R i₁ (finSucc (by omega) i₁))
    (hmiss_ccw : ∃ i₂ : Fin k, ¬ R (finSucc (by omega) i₂) i₂) :
    ∀ u : Fin k, ¬ Relation.TransGen R u u := by
  have hkpos : 0 < k := by omega
  let succK := finSucc hkpos
  let predK := finPred hkpos
  have hsp : ∀ i : Fin k, succK (predK i) = i := finSucc_finPred hkpos
  have hps : ∀ i : Fin k, predK (succK i) = i := finPred_finSucc hkpos
  -- Convert `R` to a `HoleRotation.Digraph (Fin k)` to use `transGen_iff_exists_walk`.
  let Dk : HoleRotation.Digraph (Fin k) :=
    { adj := R
      loopless := fun u hu => hori u u hu hu }
  intro u₀ htr
  have htrD : Relation.TransGen (Dk.stepIn Finset.univ) u₀ u₀ := by
    have hlift : ∀ a b : Fin k, Relation.TransGen R a b → Relation.TransGen (Dk.stepIn Finset.univ) a b := by
      intro a b hab
      induction hab with
      | single h => exact Relation.TransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, h⟩
      | tail _ h ih => exact Relation.TransGen.tail ih ⟨Finset.mem_univ _, Finset.mem_univ _, h⟩
    exact hlift u₀ u₀ htr
  obtain ⟨L, f, hL_pos, hf0, hfL, hstep⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htrD
  let fp : ℕ → Fin k := fun n => f (n % L)
  have hfp_R : ∀ n : ℕ, R (fp n) (fp (n + 1)) := by
    intro n
    have hlt : n % L < L := Nat.mod_lt n hL_pos
    by_cases hlast : n % L + 1 < L
    · have hmod : (n + 1) % L = n % L + 1 := by
        conv_lhs => rw [← Nat.div_add_mod n L]
        rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
      simpa [fp, hmod] using (hstep (n % L) hlt).2.2
    · have hlast' : n % L + 1 = L := by omega
      have hmod : (n + 1) % L = 0 := by
        have hdm := Nat.div_add_mod n L
        have hmul : n + 1 = L * (n / L + 1) := by rw [mul_add, mul_one]; omega
        rw [hmul, Nat.mul_mod_right]
      have hs := (hstep (n % L) hlt).2.2
      rw [hlast', hfL, ← hf0] at hs
      simpa [fp, hmod] using hs
  -- Helper: every step is either `succK` or `predK`.
  have hstep_dir : ∀ n : ℕ, fp (n + 1) = succK (fp n) ∨ fp (n + 1) = predK (fp n) := fun n => by
    rcases hcyc_edge _ _ (hfp_R n) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by rw [h2, hps])
  -- Helper: direction cannot reverse between consecutive steps `n` and `n + 1`!
  have hconst_cw : fp 1 = succK (fp 0) → ∀ n : ℕ, fp (n + 1) = succK (fp n) := by
    intro h0 n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rcases hstep_dir (n + 1) with h1 | h2
      · exact h1
      · exfalso
        have hback : fp (n + 2) = fp n := by rw [h2, ih, hps]
        exact hori (fp n) (fp (n + 1)) (hfp_R n) (hback ▸ hfp_R (n + 1))
  have hconst_ccw : fp 1 = predK (fp 0) → ∀ n : ℕ, fp (n + 1) = predK (fp n) := by
    intro h0 n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rcases hstep_dir (n + 1) with h1 | h2
      · exfalso
        have hback : fp (n + 2) = fp n := by rw [h1, ih, hsp]
        exact hori (fp n) (fp (n + 1)) (hfp_R n) (hback ▸ hfp_R (n + 1))
      · exact h2
  rcases hstep_dir 0 with hcw | hccw
  · have hall := hconst_cw hcw
    have hval : ∀ n : ℕ, (fp n).1 = ((fp 0).1 + n) % k := by
      intro n; induction n with
      | zero => simp [Nat.mod_eq_of_lt (fp 0).2]
      | succ n ih =>
        rw [hall n]; change ((fp n).1 + 1) % k = _
        rw [ih, Nat.mod_add_mod, Nat.add_assoc]
    obtain ⟨i₁, hi₁⟩ := hmiss_cw
    let n₀ : ℕ := (i₁.1 + k - (fp 0).1) % k
    have hhit : fp n₀ = i₁ := by
      apply Fin.ext; rw [hval n₀]; dsimp only [n₀]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show (fp 0).1 + (i₁.1 + k - (fp 0).1) = i₁.1 + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i₁.2]
    have hR := hfp_R n₀
    rw [hall n₀, hhit] at hR
    exact hi₁ hR
  · have hall := hconst_ccw hccw
    have hval : ∀ n : ℕ, ((fp n).1 + n) % k = (fp 0).1 := by
      intro n; induction n with
      | zero => simp [Nat.mod_eq_of_lt (fp 0).2]
      | succ n ih =>
        rw [hall n]; change (((fp n).1 + k - 1) % k + (n + 1)) % k = (fp 0).1
        rw [Nat.mod_add_mod, show (fp n).1 + k - 1 + (n + 1) = (fp n).1 + n + k by omega,
          Nat.add_mod_right, ih]
    obtain ⟨i₂, hi₂⟩ := hmiss_ccw
    let target := succK i₂
    let n₀ : ℕ := ((fp 0).1 + k - target.1) % k
    have hhit : fp n₀ = target := by
      apply Fin.ext
      have h1 := hval n₀
      have h2 : (target.1 + n₀) % k = (fp 0).1 := by
        dsimp only [n₀]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show target.1 + ((fp 0).1 + k - target.1) = (fp 0).1 + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (fp 0).2]
      have hsub1 : ((fp n₀).1 + n₀) % k = (target.1 + n₀) % k := h1.trans h2.symm
      have hfp_lt := (fp n₀).2
      have htg_lt := target.2
      have hdiv : ((fp n₀).1 + k - target.1) % k = 0 := by
        have hm := congrArg (fun z => (z + k - n₀ % k) % k) hsub1
        have hcalc : ∀ x < k, ((x + n₀) % k + k - n₀ % k) % k = x := fun x hx => by
          rw [Nat.add_mod x n₀ k, Nat.mod_eq_of_lt hx]
          have hnm : n₀ % k < k := Nat.mod_lt n₀ hkpos
          by_cases hlt : x + n₀ % k < k
          · rw [Nat.mod_eq_of_lt hlt, show x + n₀ % k + k - n₀ % k = x + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hx]
          · rw [show (x + n₀ % k) % k = x + n₀ % k - k by
              have hlt2 : x + n₀ % k - k < k := by omega
              conv_lhs => rw [show x + n₀ % k = (x + n₀ % k - k) + k by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2],
              show x + n₀ % k - k + k - n₀ % k = x by omega, Nat.mod_eq_of_lt hx]
        rw [hcalc (fp n₀).1 hfp_lt, hcalc target.1 htg_lt] at hm
        rw [hm, show target.1 + k - target.1 = k by omega, Nat.mod_self]
      have hmod0 : ((fp n₀).1 + k - target.1) = k ∨ ((fp n₀).1 + k - target.1) = 0 := by
        have hlt2 : (fp n₀).1 + k - target.1 < 2 * k := by omega
        by_cases hlt1 : (fp n₀).1 + k - target.1 < k
        · rw [Nat.mod_eq_of_lt hlt1] at hdiv; exact Or.inr hdiv
        · have hsub_lt : (fp n₀).1 + k - target.1 - k < k := by omega
          have hmod' : ((fp n₀).1 + k - target.1) % k = (fp n₀).1 + k - target.1 - k := by
            conv_lhs => rw [show (fp n₀).1 + k - target.1 = ((fp n₀).1 + k - target.1 - k) + k by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
          rw [hmod'] at hdiv; left; omega
      omega
    have hR := hfp_R n₀
    rw [hall n₀, hhit] at hR
    dsimp only [target] at hR
    rw [hps] at hR
    exact hi₂ hR

/-- Streamlined two-pole length-2 pillar sector decomposition when `¬ undirAdj a b`, `c ∈ U`, and
`2 ≤ U.card` (with pillar `0` anchored at `c` and exposing the exact 4-cycle shores `Sec i`). -/
private structure TwoPoleSectorData (M : OrientedCombMap D) (a b c : M.Vertex) (U : Finset M.Vertex) where
  k : ℕ
  hk2 : 2 ≤ k
  hkpos : 0 < k
  p : Fin k → D
  hp_a : ∀ i : Fin k, M.vertOf (p i) = a
  hp_tgt : ∀ i : Fin k, M.vertOf (M.α (p i)) ∈ U
  hp_inj : Function.Injective p
  hp_surj : ∀ d : D, M.vertOf d = a → M.vertOf (M.α d) ∈ U → ∃ i : Fin k, p i = d
  hp0 : M.vertOf (M.α (p ⟨0, hkpos⟩)) = c
  hvp_inj : Function.Injective (fun i : Fin k => M.vertOf (M.α (p i)))
  hvp_surj : ∀ u ∈ U, ∃ i : Fin k, M.vertOf (M.α (p i)) = u
  qMid : Fin k → D
  hqMid_s : ∀ i : Fin k, M.vertOf (qMid i) = M.vertOf (M.α (p i))
  hqMid_t : ∀ i : Fin k, M.vertOf (M.α (qMid i)) = b
  DP : Finset D
  hmem_DP_iff : ∀ d : D, d ∈ DP ↔
    (M.vertOf d = a ∧ M.vertOf (M.α d) ∈ U) ∨
    (M.vertOf (M.α d) = a ∧ M.vertOf d ∈ U) ∨
    (M.vertOf d = b ∧ M.vertOf (M.α d) ∈ U) ∨
    (M.vertOf (M.α d) = b ∧ M.vertOf d ∈ U)
  Sec : Fin k → Finset M.Face
  faceSec : M.Face → Fin k
  hfaceSec_iff : ∀ (f : M.Face) (i : Fin k), f ∈ Sec i ↔ faceSec f = i
  hSec_cross : ∀ (i : Fin k) (d : D),
    (M.faceOf d ∈ Sec i ∧ M.faceOf (M.α d) ∉ Sec i) ↔
      d = p i ∨ d = qMid i ∨
      d = M.α (qMid (finSucc hkpos i)) ∨ d = M.α (p (finSucc hkpos i))
  hnonPillar_sec : ∀ d : D, d ∉ DP → faceSec (M.faceOf d) = faceSec (M.faceOf (M.α d))
  hint_same_sec : ∀ v : M.Vertex, v ≠ a → v ≠ b → v ∉ U →
    ∀ d₁ d₂ : D, M.vertOf d₁ = v → M.vertOf d₂ = v →
      faceSec (M.faceOf d₁) = faceSec (M.faceOf d₂)
  hcommon_sec : ∀ (m : Fin k) (d : D),
    M.vertOf d = M.vertOf (M.α (p m)) → d ∉ DP →
      faceSec (M.faceOf d) = finPred hkpos m ∨ faceSec (M.faceOf d) = m

/-- Construct `TwoPoleSectorData M a b c U` when `¬ undirAdj a b`, `c ∈ U`, and `2 ≤ U.card`. -/
private lemma exists_two_pole_sector_data (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a b c : M.Vertex} (hab : a ≠ b)
    (U : Finset M.Vertex)
    (hU_def : ∀ v : M.Vertex, v ∈ U ↔
      (M.toDigraph hS).undirAdj a v ∧ (M.toDigraph hS).undirAdj b v)
    (hcU : c ∈ U) (hU_ge2 : 2 ≤ U.card) :
    Nonempty (TwoPoleSectorData M a b c U) := by
  have ha_notU : a ∉ U := fun h => by
    obtain ⟨d, h1, h2⟩ := exists_dart_of_undirAdj M hS ((hU_def a).mp h).1
    exact hS.1 d (h1.trans h2.symm)
  have hb_notU : b ∉ U := fun h => by
    obtain ⟨d, h1, h2⟩ := exists_dart_of_undirAdj M hS ((hU_def b).mp h).2
    exact hS.1 d (h1.trans h2.symm)
  let Pa : Finset D := Finset.univ.filter fun d : D =>
    M.vertOf d = a ∧ M.vertOf (M.α d) ∈ U
  have hPa_card : Pa.card = U.card := by
    refine Finset.card_bij (fun d _ => M.vertOf (M.α d))
      (fun d hd => (Finset.mem_filter.mp hd).2.2)
      (fun d₁ hd₁ d₂ hd₂ heq =>
        hS.2 d₁ d₂ ((Finset.mem_filter.mp hd₁).2.1.trans (Finset.mem_filter.mp hd₂).2.1.symm) heq)
      (fun u hu => by
        obtain ⟨d, h1, h2⟩ := exists_dart_of_undirAdj M hS ((hU_def u).mp hu).1
        exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2.symm ▸ hu⟩, h2⟩)
  set k := Pa.card
  have hk2 : 2 ≤ k := by omega
  have hkpos : 0 < k := by omega
  obtain ⟨d₀, hd₀_a, hd₀_c⟩ := exists_dart_of_undirAdj M hS ((hU_def c).mp hcU).1
  have hd₀_Pa : d₀ ∈ Pa := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀_a, hd₀_c.symm ▸ hcU⟩
  let Na := orbitSize M.σ (orbitOf M.σ d₀)
  have horb_a := orbitPowBijection M.σ d₀
  have hNa_pos : 0 < Na := orbitSize_pos M.σ (orbitOf M.σ d₀)
  let posSet : Finset ℕ := (Finset.range Na).filter fun t => (M.σ ^ t) d₀ ∈ Pa
  have hposSet_card : posSet.card = k := by
    refine Finset.card_bij (fun t _ => (M.σ ^ t) d₀)
      (fun t ht => (Finset.mem_filter.mp ht).2)
      (fun t₁ ht₁ t₂ ht₂ heq => by
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1
        exact congrArg Fin.val (horb_a.1 (a₁ := ⟨t₁, h1⟩) (a₂ := ⟨t₂, h2⟩) heq))
      (fun d hd => by
        have hda : M.vertOf d = a := (Finset.mem_filter.mp hd).2.1
        obtain ⟨i, hi⟩ := (horb_a.2.2 d).mp (hda.trans hd₀_a.symm)
        exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, hi.symm ▸ hd⟩, hi⟩)
  let idxEmb : Fin k ↪o ℕ := posSet.orderEmbOfFin hposSet_card
  let idx : Fin k → ℕ := fun i => idxEmb i
  have hidx_mem : ∀ i : Fin k, idx i ∈ posSet := fun i => Finset.orderEmbOfFin_mem posSet hposSet_card i
  have hidx_lt_Na : ∀ i : Fin k, idx i < Na := fun i => Finset.mem_range.mp (Finset.mem_filter.mp (hidx_mem i)).1
  have hidx_strict : StrictMono idx := idxEmb.strictMono
  have hidx0 : idx ⟨0, hkpos⟩ = 0 := by
    have h0mem : 0 ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hNa_pos, by simpa using hd₀_Pa⟩
    have h0r : 0 ∈ Set.range idxEmb := by rw [Finset.range_orderEmbOfFin posSet hposSet_card]; exact h0mem
    obtain ⟨j, hj⟩ := h0r
    have hle : idx ⟨0, hkpos⟩ ≤ 0 := (idxEmb.monotone (show (⟨0, hkpos⟩ : Fin k) ≤ j from Nat.zero_le j.1)).trans (le_of_eq hj)
    omega
  let p : Fin k → D := fun i => (M.σ ^ (idx i)) d₀
  have hp_Pa : ∀ i : Fin k, p i ∈ Pa := fun i => (Finset.mem_filter.mp (hidx_mem i)).2
  have hp_a : ∀ i : Fin k, M.vertOf (p i) = a := fun i => (Finset.mem_filter.mp (hp_Pa i)).2.1
  have hp_tgt : ∀ i : Fin k, M.vertOf (M.α (p i)) ∈ U := fun i => (Finset.mem_filter.mp (hp_Pa i)).2.2
  have hp_inj : Function.Injective p := fun i j hij =>
    hidx_strict.injective (congrArg Fin.val (horb_a.1 (a₁ := ⟨idx i, hidx_lt_Na i⟩) (a₂ := ⟨idx j, hidx_lt_Na j⟩) hij))
  have hp_surj_Pa : ∀ d ∈ Pa, ∃ i : Fin k, p i = d := by
    intro d hd
    have hda : M.vertOf d = a := (Finset.mem_filter.mp hd).2.1
    obtain ⟨j, hj⟩ := (horb_a.2.2 d).mp (hda.trans hd₀_a.symm)
    have hjm : j.1 ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, hj.symm ▸ hd⟩
    have hjr : j.1 ∈ Set.range idxEmb := by rw [Finset.range_orderEmbOfFin posSet hposSet_card]; exact hjm
    obtain ⟨i, hi⟩ := hjr
    exact ⟨i, by dsimp only [p, idx]; rw [hi, hj]⟩
  let vp : Fin k → M.Vertex := fun i => M.vertOf (M.α (p i))
  have hp0 : vp ⟨0, hkpos⟩ = c := by dsimp only [vp, p]; rw [hidx0, pow_zero]; exact hd₀_c
  have hvp_inj : Function.Injective vp := fun i j hij =>
    hp_inj (hS.2 (p i) (p j) ((hp_a i).trans (hp_a j).symm) hij)
  have hvp_surj : ∀ u ∈ U, ∃ i : Fin k, vp i = u := by
    intro u hu
    obtain ⟨d, h1, h2⟩ := exists_dart_of_undirAdj M hS ((hU_def u).mp hu).1
    obtain ⟨i, hi⟩ := hp_surj_Pa d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2.symm ▸ hu⟩)
    exact ⟨i, by dsimp only [vp]; rw [hi, h2]⟩
  have hq_ex : ∀ i : Fin k, ∃ d : D, M.vertOf d = vp i ∧ M.vertOf (M.α d) = b := by
    intro i
    obtain ⟨d₂, hdb, hdv⟩ := exists_dart_of_undirAdj M hS ((hU_def (vp i)).mp (hp_tgt i)).2
    exact ⟨M.α d₂, hdv, by rw [M.α_invol]; exact hdb⟩
  let qMid : Fin k → D := fun i => (hq_ex i).choose
  have hqMid_s : ∀ i : Fin k, M.vertOf (qMid i) = vp i := fun i => (hq_ex i).choose_spec.1
  have hqMid_t : ∀ i : Fin k, M.vertOf (M.α (qMid i)) = b := fun i => (hq_ex i).choose_spec.2
  have hvp_ne_a : ∀ i : Fin k, vp i ≠ a := fun i h => ha_notU (h ▸ hp_tgt i)
  have hvp_ne_b : ∀ i : Fin k, vp i ≠ b := fun i h => hb_notU (h ▸ hp_tgt i)
  let pillarWalk : Fin k → List (M.FwdDarts × Bool) := fun i =>
    [dartToStep M (p i), dartToStep M (qMid i)]
  have hpw_walk : ∀ i : Fin k, IsSignedWalk M.src M.tgt a b (pillarWalk i) := fun i =>
    ⟨(stepSrc_dartToStep M (p i)).trans (hp_a i),
      (stepSrc_dartToStep M (qMid i)).trans ((hqMid_s i).trans (stepDst_dartToStep M (p i)).symm),
      (stepDst_dartToStep M (qMid i)).trans (hqMid_t i)⟩
  have hpw_mem : ∀ (i : Fin k) (d : D), dartToStep M d ∈ pillarWalk i ↔ d = p i ∨ d = qMid i := by
    intro i d
    simp only [pillarWalk, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h => h.elim (fun h1 => Or.inl (dartToStep_injective M h1)) (fun h1 => Or.inr (dartToStep_injective M h1)),
      fun h => h.elim (fun h1 => Or.inl (h1 ▸ rfl)) (fun h1 => Or.inr (h1 ▸ rfl))⟩
  let DP : Finset D := Finset.univ.filter fun d : D =>
    ∃ i : Fin k, dartToStep M d ∈ pillarWalk i ∨ dartToStep M (M.α d) ∈ pillarWalk i
  have hmem_DP_iff : ∀ d : D, d ∈ DP ↔
      (M.vertOf d = a ∧ M.vertOf (M.α d) ∈ U) ∨
      (M.vertOf (M.α d) = a ∧ M.vertOf d ∈ U) ∨
      (M.vertOf d = b ∧ M.vertOf (M.α d) ∈ U) ∨
      (M.vertOf (M.α d) = b ∧ M.vertOf d ∈ U) := by
    intro d
    simp only [DP, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, h1 | h2⟩
      · rcases (hpw_mem i d).mp h1 with rfl | rfl
        · exact Or.inl ⟨hp_a i, hp_tgt i⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hqMid_t i, (hqMid_s i).symm ▸ hp_tgt i⟩))
      · rcases (hpw_mem i (M.α d)).mp h2 with heq | heq
        · have hd_eq : d = M.α (p i) := M.α.injective (by simpa [M.α_invol] using heq)
          subst hd_eq; exact Or.inr (Or.inl ⟨by rw [M.α_invol]; exact hp_a i, hp_tgt i⟩)
        · have hd_eq : d = M.α (qMid i) := M.α.injective (by simpa [M.α_invol] using heq)
          subst hd_eq; exact Or.inr (Or.inr (Or.inl ⟨hqMid_t i, by rw [M.α_invol, hqMid_s i]; exact hp_tgt i⟩))
    · rintro (h1 | h2 | h3 | h4)
      · obtain ⟨i, hi⟩ := hp_surj_Pa d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        exact ⟨i, Or.inl ((hpw_mem i d).mpr (Or.inl hi.symm))⟩
      · obtain ⟨i, hi⟩ := hp_surj_Pa (M.α d) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [M.α_invol] using h2⟩)
        exact ⟨i, Or.inr ((hpw_mem i (M.α d)).mpr (Or.inl hi.symm))⟩
      · obtain ⟨i, hi⟩ := hvp_surj _ h3.2
        have hd_eq : M.α d = qMid i :=
          hS.2 (M.α d) (qMid i) ((hqMid_s i).trans hi).symm (by rw [M.α_invol, hqMid_t i]; exact h3.1)
        exact ⟨i, Or.inr ((hpw_mem i (M.α d)).mpr (Or.inr hd_eq))⟩
      · obtain ⟨i, hi⟩ := hvp_surj _ h4.2
        have hd_eq : d = qMid i := hS.2 d (qMid i) ((hqMid_s i).trans hi).symm (h4.1.trans (hqMid_t i).symm)
        exact ⟨i, Or.inl ((hpw_mem i d).mpr (Or.inr hd_eq))⟩
  have hpw_disj : ∀ (i j : Fin k) (d : D), dartToStep M d ∈ pillarWalk i →
      (dartToStep M d ∈ pillarWalk j → i = j) ∧ (dartToStep M (M.α d) ∉ pillarWalk j) := by
    intro i j d h1
    constructor
    · intro h2
      rcases (hpw_mem i d).mp h1 with rfl | rfl <;> rcases (hpw_mem j _).mp h2 with h2' | h2'
      · exact hp_inj h2'
      · exact (ha_notU (((hp_a i).symm.trans ((congrArg M.vertOf h2').trans (hqMid_s j))).symm ▸ hp_tgt j)).elim
      · exact (ha_notU (((hqMid_s i).symm.trans ((congrArg M.vertOf h2').trans (hp_a j))) ▸ hp_tgt i)).elim
      · exact hvp_inj ((hqMid_s i).symm.trans ((congrArg M.vertOf h2').trans (hqMid_s j)))
    · intro h2
      rcases (hpw_mem i d).mp h1 with rfl | rfl <;> rcases (hpw_mem j _).mp h2 with h2' | h2'
      · exact ha_notU (((congrArg M.vertOf h2').trans (hp_a j)) ▸ hp_tgt i)
      · exact hab ((hp_a i).symm.trans (by rw [← M.α_invol (p i), h2']; exact hqMid_t j))
      · exact hab (((hqMid_t i).symm.trans ((congrArg M.vertOf h2').trans (hp_a j))).symm)
      · exact hvp_ne_b j (((hqMid_t i).symm.trans ((congrArg M.vertOf h2').trans (hqMid_s j))).symm)
  let succK : Fin k → Fin k := finSucc hkpos
  let predK : Fin k → Fin k := finPred hkpos
  have hsucc_pred : ∀ i : Fin k, succK (predK i) = i := finSucc_finPred hkpos
  have hpred_succ : ∀ i : Fin k, predK (succK i) = i := finPred_finSucc hkpos
  let secCirc : Fin k → List (M.FwdDarts × Bool) := fun i =>
    pillarWalk i ++ walkRev (pillarWalk (succK i))
  have hsc_sec : ∀ i : Fin k, IsSimpleCircuit M.src M.tgt a (secCirc i) := by
    intro i
    have hne_ij : i ≠ succK i := (finSucc_ne_self hk2 i).symm
    have hwalk : IsSignedWalk M.src M.tgt a a (secCirc i) :=
      isSignedWalk_append (hpw_walk i) (isSignedWalk_rev (hpw_walk (succK i)))
    have hne_nil : secCirc i ≠ [] := by simp [secCirc, pillarWalk]
    have hdst_p : ∀ j : Fin k, stepDst M.src M.tgt (dartToStep M (p j)) = vp j := fun j => stepDst_dartToStep M (p j)
    have hndV : ((secCirc i).map (stepSrc M.src M.tgt)).Nodup := by
      have hvv : vp i ≠ vp (succK i) := fun h => hne_ij (hvp_inj h)
      simp only [secCirc, pillarWalk, walkRev, List.map_cons, List.map_nil, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, stepSrc_stepRev, stepSrc_dartToStep,
        hdst_p, stepDst_dartToStep, hp_a, hqMid_s, hqMid_t, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, not_or, and_true]
      exact ⟨⟨(hvp_ne_a i).symm, hab, (hvp_ne_a (succK i)).symm⟩, ⟨hvp_ne_b i, hvv⟩, (hvp_ne_b (succK i)).symm⟩
    have hndE : ((secCirc i).map Prod.fst).Nodup := by
      have hne_edge : ∀ (j₁ j₂ : Fin k) (d₁ d₂ : D),
          dartToStep M d₁ ∈ pillarWalk j₁ → dartToStep M d₂ ∈ pillarWalk j₂ →
          (dartToStep M d₁).1 = (dartToStep M d₂).1 → j₁ = j₂ ∧ d₁ = d₂ := by
        intro j₁ j₂ d₁ d₂ h1 h2 heq
        rcases (dartToStep_fst_eq_iff M d₁ d₂).mp heq with rfl | rfl
        · exact ⟨(hpw_disj j₁ j₂ d₁ h1).1 h2, rfl⟩
        · exact ((hpw_disj j₂ j₁ d₂ h2).2 h1).elim
      have hfst_rev : ∀ s : M.FwdDarts × Bool, (stepRev s).1 = s.1 := fun _ => rfl
      simp only [secCirc, pillarWalk, walkRev, List.map_cons, List.map_nil, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, hfst_rev, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, not_or, and_true]
      refine ⟨⟨fun h => by
          have hd := (hne_edge i i (p i) (qMid i) (by simp [pillarWalk]) (by simp [pillarWalk]) h).2
          exact ha_notU (((hp_a i).symm.trans ((congrArg M.vertOf hd).trans (hqMid_s i))).symm ▸ hp_tgt i),
        fun h => hne_ij (hne_edge i (succK i) (p i) (qMid (succK i)) (by simp [pillarWalk]) (by simp [pillarWalk]) h).1,
        fun h => hne_ij (hne_edge i (succK i) (p i) (p (succK i)) (by simp [pillarWalk]) (by simp [pillarWalk]) h).1⟩,
        ⟨fun h => hne_ij (hne_edge i (succK i) (qMid i) (qMid (succK i)) (by simp [pillarWalk]) (by simp [pillarWalk]) h).1,
         fun h => hne_ij (hne_edge i (succK i) (qMid i) (p (succK i)) (by simp [pillarWalk]) (by simp [pillarWalk]) h).1⟩,
        fun h => by
          have hd := (hne_edge (succK i) (succK i) (qMid (succK i)) (p (succK i))
            (by simp [pillarWalk]) (by simp [pillarWalk]) h).2
          exact ha_notU (((hqMid_s (succK i)).symm.trans ((congrArg M.vertOf hd).trans (hp_a (succK i)))) ▸ hp_tgt (succK i))⟩
    exact ⟨hne_nil, hwalk, hndV, hndE⟩
  have hshore_ex : ∀ i : Fin k, ∃ S : Finset M.Face,
      (∀ d : D, dartToStep M d ∈ secCirc i ↔ M.faceOf d ∈ S ∧ M.faceOf (M.α d) ∉ S) ∧
      (∀ d : D, dartToStep M d ∉ secCirc i → dartToStep M (M.α d) ∉ secCirc i →
        (M.faceOf d ∈ S ↔ M.faceOf (M.α d) ∈ S)) := by
    intro i
    obtain ⟨S, _, _, hmf, hmt, _, _, _, _⟩ := exists_shore_of_simple_circuit M hconn hP (hsc_sec i)
    exact ⟨S, fun d => dartToStep_mem_iff_of_shore M hmf hmt d,
      fun d h1 h2 => face_mem_iff_of_not_mem_circuit M hmf hmt h1 h2⟩
  let Sec : Fin k → Finset M.Face := fun i => (hshore_ex i).choose
  have hSec_mem : ∀ (i : Fin k) (d : D),
      dartToStep M d ∈ secCirc i ↔ M.faceOf d ∈ Sec i ∧ M.faceOf (M.α d) ∉ Sec i := fun i => (hshore_ex i).choose_spec.1
  have hSec_eq : ∀ (i : Fin k) (d : D),
      dartToStep M d ∉ secCirc i → dartToStep M (M.α d) ∉ secCirc i →
      (M.faceOf d ∈ Sec i ↔ M.faceOf (M.α d) ∈ Sec i) := fun i => (hshore_ex i).choose_spec.2
  have hmem_secCirc : ∀ (i : Fin k) (d : D),
      dartToStep M d ∈ secCirc i ↔
        dartToStep M d ∈ pillarWalk i ∨ dartToStep M (M.α d) ∈ pillarWalk (succK i) := by
    intro i d
    simp only [secCirc, List.mem_append, walkRev, List.mem_reverse, List.mem_map]
    constructor
    · rintro (h | ⟨s, hs, hrev⟩)
      · exact Or.inl h
      · right; have h1 : s = stepRev (dartToStep M d) := by rw [← hrev, stepRev_stepRev]
        rw [h1, stepRev_dartToStep] at hs; exact hs
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨dartToStep M (M.α d), h, by rw [stepRev_dartToStep, M.α_invol]⟩
  have hSec_cross : ∀ (i : Fin k) (d : D),
      (M.faceOf d ∈ Sec i ∧ M.faceOf (M.α d) ∉ Sec i) ↔
        d = p i ∨ d = qMid i ∨ d = M.α (qMid (succK i)) ∨ d = M.α (p (succK i)) := by
    intro i d
    rw [← hSec_mem i d, hmem_secCirc i d, hpw_mem i d, hpw_mem (succK i) (M.α d)]
    have hα_eq : ∀ x : D, M.α d = x ↔ d = M.α x := fun x =>
      ⟨fun h => by rw [← h, M.α_invol], fun h => by rw [h, M.α_invol]⟩
    rw [hα_eq, hα_eq]; tauto
  let covCnt : M.Face → ℕ := fun f => ∑ i : Fin k, if f ∈ Sec i then 1 else 0
  have hcovCnt_α : ∀ d : D, covCnt (M.faceOf d) = covCnt (M.faceOf (M.α d)) := by
    intro d
    by_cases hDP : d ∈ DP
    · obtain ⟨m, hm | hm⟩ := (Finset.mem_filter.mp hDP).2
      · have hne_mp : m ≠ predK m := (finPred_ne_self hk2 m).symm
        have h_m := (hSec_mem m d).mp ((hmem_secCirc m d).mpr (Or.inl hm))
        have h_p : M.faceOf (M.α d) ∈ Sec (predK m) ∧ M.faceOf d ∉ Sec (predK m) := by
          have h1 := (hSec_mem (predK m) (M.α d)).mp
            ((hmem_secCirc (predK m) (M.α d)).mpr (Or.inr (by rw [M.α_invol, hsucc_pred]; exact hm)))
          rwa [M.α_invol] at h1
        have h_other : ∀ i : Fin k, i ≠ m → i ≠ predK m → (M.faceOf d ∈ Sec i ↔ M.faceOf (M.α d) ∈ Sec i) := by
          intro i him hip; refine hSec_eq i d ?_ ?_
          · intro hmem; rcases (hmem_secCirc i d).mp hmem with h1 | h2
            · exact him ((hpw_disj m i d hm).1 h1).symm
            · exact (hpw_disj m (succK i) d hm).2 h2
          · intro hmem; rcases (hmem_secCirc i (M.α d)).mp hmem with h1 | h2
            · exact (hpw_disj m i d hm).2 h1
            · rw [M.α_invol] at h2; exact hip (by rw [← hpred_succ i, ← (hpw_disj m (succK i) d hm).1 h2])
        dsimp only [covCnt]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_mp.symm, Finset.mem_univ _⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_mp.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ i ∈ (Finset.univ.erase m).erase (predK m), (if M.faceOf d ∈ Sec i then 1 else 0) =
            ∑ i ∈ (Finset.univ.erase m).erase (predK m), (if M.faceOf (M.α d) ∈ Sec i then 1 else 0) :=
          Finset.sum_congr rfl fun i hi => by
            have h1 := Finset.mem_erase.mp hi; have h2 := Finset.mem_erase.mp h1.2
            simp [h_other i h2.1 h1.1]
        simp only [h_m.1, h_m.2, h_p.1, h_p.2, ↓reduceIte, hrest]; omega
      · have hne_mp : m ≠ predK m := (finPred_ne_self hk2 m).symm
        have h_m : M.faceOf (M.α d) ∈ Sec m ∧ M.faceOf d ∉ Sec m := by
          have h1 := (hSec_mem m (M.α d)).mp ((hmem_secCirc m (M.α d)).mpr (Or.inl hm))
          rwa [M.α_invol] at h1
        have h_p := (hSec_mem (predK m) d).mp
          ((hmem_secCirc (predK m) d).mpr (Or.inr (by rw [hsucc_pred]; exact hm)))
        have h_other : ∀ i : Fin k, i ≠ m → i ≠ predK m → (M.faceOf d ∈ Sec i ↔ M.faceOf (M.α d) ∈ Sec i) := by
          intro i him hip; refine hSec_eq i d ?_ ?_
          · intro hmem; rcases (hmem_secCirc i d).mp hmem with h1 | h2
            · exact (hpw_disj m i (M.α d) hm).2 (by rwa [M.α_invol])
            · exact hip (by rw [← hpred_succ i, ← (hpw_disj m (succK i) (M.α d) hm).1 h2])
          · intro hmem; rcases (hmem_secCirc i (M.α d)).mp hmem with h1 | h2
            · exact him ((hpw_disj m i (M.α d) hm).1 h1).symm
            · exact (hpw_disj m (succK i) (M.α d) hm).2 h2
        dsimp only [covCnt]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_mp.symm, Finset.mem_univ _⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_mp.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ i ∈ (Finset.univ.erase m).erase (predK m), (if M.faceOf d ∈ Sec i then 1 else 0) =
            ∑ i ∈ (Finset.univ.erase m).erase (predK m), (if M.faceOf (M.α d) ∈ Sec i then 1 else 0) :=
          Finset.sum_congr rfl fun i hi => by
            have h1 := Finset.mem_erase.mp hi; have h2 := Finset.mem_erase.mp h1.2
            simp [h_other i h2.1 h1.1]
        simp only [h_m.1, h_m.2, h_p.1, h_p.2, ↓reduceIte, hrest]; omega
    · dsimp only [covCnt]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : dartToStep M d ∉ secCirc i := fun hm =>
        hDP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases (hmem_secCirc i d).mp hm with ha | hb; exact ⟨i, Or.inl ha⟩; exact ⟨succK i, Or.inr hb⟩⟩)
      have h2 : dartToStep M (M.α d) ∉ secCirc i := fun hm =>
        hDP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases (hmem_secCirc i (M.α d)).mp hm with ha | hb
          · exact ⟨i, Or.inr ha⟩
          · rw [M.α_invol] at hb; exact ⟨succK i, Or.inl hb⟩⟩)
      simp [hSec_eq i d h1 h2]
  have hcovCnt_const : ∀ f₁ f₂ : M.Face, covCnt f₁ = covCnt f₂ := by
    intro f₁ f₂
    obtain ⟨d₁, rfl⟩ := orbitOf_surjective M.φ f₁
    obtain ⟨d₂, rfl⟩ := orbitOf_surjective M.φ f₂
    have hsub : Subsingleton M.Comp := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hconn)
    have hrel : M.compRel d₁ d₂ := M.compOf_eq_iff.mp (hsub.elim _ _)
    induction hrel with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · change covCnt (M.faceOf x) = covCnt (M.faceOf (M.σ x))
        rw [hcovCnt_α (M.σ x), M.faceOf_α_σ]
      · exact hcovCnt_α x
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hpow_a_mod : ∀ n : ℕ, (M.σ ^ n) d₀ = (M.σ ^ (n % Na)) d₀ := by
    intro n
    have hmul : ∀ q : ℕ, (M.σ ^ (Na * q)) d₀ = d₀ := fun q => by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, horb_a.2.1, ih]
    conv_lhs => rw [← Nat.mod_add_div n Na]
    rw [pow_add, Equiv.Perm.mul_apply, hmul]
  have hd₀_in_Sec : ∀ i : Fin k, M.faceOf d₀ ∈ Sec i ↔ i = ⟨0, hkpos⟩ := by
    intro i
    have hp0_d : p ⟨0, hkpos⟩ = d₀ := by dsimp only [p]; rw [hidx0, pow_zero]; rfl
    by_cases hi0 : i = ⟨0, hkpos⟩
    · subst hi0
      have h1 := (hSec_cross ⟨0, hkpos⟩ d₀).mpr (Or.inl hp0_d.symm)
      exact ⟨fun _ => rfl, fun _ => h1.1⟩
    · constructor
      · intro hmem; exfalso
        by_cases hlast : succK i = ⟨0, hkpos⟩
        · have h1 := (hSec_cross i (M.α d₀)).mpr (Or.inr (Or.inr (Or.inr (by rw [hlast, hp0_d]))))
          rw [M.α_invol] at h1; exact h1.2 hmem
        · have hi_lt_k := i.2
          have hi_gt0 : 0 < i.1 := by by_contra h0; exact hi0 (Fin.ext (show i.1 = 0 by omega))
          have hi_lt : i.1 + 1 < k := by
            by_contra hge; apply hlast; apply Fin.ext
            dsimp only [succK, finSucc]; rw [show i.1 + 1 = k by omega, Nat.mod_self]
          have hsucc_val : (succK i).1 = i.1 + 1 := Nat.mod_eq_of_lt hi_lt
          have hidx_i_gt0 : 0 < idx i := by rw [← hidx0]; exact hidx_strict (show (⟨0, hkpos⟩ : Fin k) < i from hi_gt0)
          have hidx_lt : idx i < idx (succK i) := hidx_strict (show i < succK i by change i.1 < (succK i).1; omega)
          have hidx_s_lt : idx (succK i) < Na := hidx_lt_Na (succK i)
          have hstart_not : M.faceOf (p (succK i)) ∉ Sec i := by
            have h1 := (hSec_cross i (M.α (p (succK i)))).mpr (Or.inr (Or.inr (Or.inr rfl)))
            rw [M.α_invol] at h1; exact h1.2
          have hx_av_a : ∀ x : D, M.vertOf x = a → x ≠ p i → x ≠ p (succK i) →
              dartToStep M x ∉ secCirc i ∧ dartToStep M (M.α x) ∉ secCirc i := by
            intro x hxa h1 h2
            constructor
            · intro hm; rcases (hmem_secCirc i x).mp hm with ha' | hb'
              · rcases (hpw_mem i x).mp ha' with rfl | rfl
                · exact h1 rfl
                · exact ha_notU (hxa ▸ (hqMid_s i).symm ▸ hp_tgt i)
              · rcases (hpw_mem (succK i) (M.α x)).mp hb' with hEq | hEq
                · exact hS.1 x (hxa.trans (hEq ▸ hp_a (succK i)).symm)
                · have htb : M.vertOf (M.α (M.α x)) = b := hEq ▸ hqMid_t (succK i)
                  rw [M.α_invol] at htb; exact hab (hxa.symm.trans htb)
            · intro hm; rcases (hmem_secCirc i (M.α x)).mp hm with ha' | hb'
              · rcases (hpw_mem i (M.α x)).mp ha' with hEq | hEq
                · exact hS.1 x (hxa.trans (hEq ▸ hp_a i).symm)
                · have htb : M.vertOf (M.α (M.α x)) = b := hEq ▸ hqMid_t i
                  rw [M.α_invol] at htb; exact hab (hxa.symm.trans htb)
              · rw [M.α_invol] at hb'
                rcases (hpw_mem (succK i) x).mp hb' with rfl | rfl
                · exact h2 rfl
                · exact ha_notU (hxa ▸ (hqMid_s (succK i)).symm ▸ hp_tgt (succK i))
          have hstep : M.faceOf ((M.σ ^ (Na - idx (succK i))) (p (succK i))) ∈ Sec i ↔
              M.faceOf (p (succK i)) ∈ Sec i := by
            have hind : ∀ r : ℕ, r ≤ Na - idx (succK i) →
                (M.faceOf ((M.σ ^ r) (p (succK i))) ∈ Sec i ↔ M.faceOf (p (succK i)) ∈ Sec i) := by
              intro r hr; induction r with
              | zero => simp
              | succ r ihr =>
                have hprev := ihr (by omega)
                have heq : (M.σ ^ (r + 1)) (p (succK i)) = (M.σ ^ ((idx (succK i) + (r + 1)) % Na)) d₀ := by
                  dsimp only [p]; rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, hpow_a_mod]
                have hxa : M.vertOf ((M.σ ^ (r + 1)) (p (succK i))) = a := by
                  rw [heq]; exact ((horb_a.2.2 _).mpr ⟨⟨(idx (succK i) + (r + 1)) % Na, Nat.mod_lt _ hNa_pos⟩, rfl⟩).trans hd₀_a
                have hne1 : (M.σ ^ (r + 1)) (p (succK i)) ≠ p i := by
                  rw [heq]; intro h
                  have hv := congrArg Fin.val (horb_a.1 (a₁ := ⟨(idx (succK i) + (r + 1)) % Na, Nat.mod_lt _ hNa_pos⟩)
                    (a₂ := ⟨idx i, hidx_lt_Na i⟩) h)
                  dsimp only at hv
                  by_cases hlt : idx (succK i) + (r + 1) < Na
                  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
                  · rw [show idx (succK i) + (r + 1) = Na by omega, Nat.mod_self] at hv; omega
                have hne2 : (M.σ ^ (r + 1)) (p (succK i)) ≠ p (succK i) := by
                  rw [heq]; intro h
                  have hv := congrArg Fin.val (horb_a.1 (a₁ := ⟨(idx (succK i) + (r + 1)) % Na, Nat.mod_lt _ hNa_pos⟩)
                    (a₂ := ⟨idx (succK i), hidx_s_lt⟩) h)
                  dsimp only at hv
                  by_cases hlt : idx (succK i) + (r + 1) < Na
                  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
                  · rw [show idx (succK i) + (r + 1) = Na by omega, Nat.mod_self] at hv; omega
                have hav := hx_av_a _ hxa hne1 hne2
                have hfl := hSec_eq i _ hav.1 hav.2
                have hασ : M.faceOf (M.α ((M.σ ^ (r + 1)) (p (succK i)))) = M.faceOf ((M.σ ^ r) (p (succK i))) := by
                  rw [pow_succ', Equiv.Perm.mul_apply]; exact M.faceOf_α_σ _
                rw [hασ] at hfl; exact hfl.trans hprev
            exact hind _ (le_refl _)
          have hend : (M.σ ^ (Na - idx (succK i))) (p (succK i)) = d₀ := by
            dsimp only [p]
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hidx_s_lt), horb_a.2.1]
          rw [hend] at hstep; exact hstart_not (hstep.mp hmem)
      · intro h; exact (hi0 h).elim
  have hcovCnt_one : ∀ f : M.Face, covCnt f = 1 := fun f => by
    rw [hcovCnt_const f (M.faceOf d₀)]
    dsimp only [covCnt]
    have hsum : (∑ i : Fin k, if M.faceOf d₀ ∈ Sec i then 1 else 0) =
        ∑ i : Fin k, if i = ⟨0, hkpos⟩ then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => by simp only [hd₀_in_Sec i]
    rw [hsum]; simp
  have hfaceSec_ex : ∀ f : M.Face, ∃! i : Fin k, f ∈ Sec i := fun f => by
    have h1 : (Finset.univ.filter fun i : Fin k => f ∈ Sec i).card = 1 := by
      rw [Finset.card_filter]; exact hcovCnt_one f
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hi_mem : i ∈ Finset.univ.filter fun j : Fin k => f ∈ Sec j := by rw [hi]; exact Finset.mem_singleton_self i
    refine ⟨i, (Finset.mem_filter.mp hi_mem).2, fun j hj => ?_⟩
    have hm : j ∈ Finset.univ.filter fun i : Fin k => f ∈ Sec i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [hi, Finset.mem_singleton] at hm; exact hm
  let faceSec : M.Face → Fin k := fun f => (hfaceSec_ex f).choose
  have hfaceSec_iff : ∀ (f : M.Face) (i : Fin k), f ∈ Sec i ↔ faceSec f = i := fun f i =>
    ⟨fun hf => ((hfaceSec_ex f).choose_spec.2 i hf).symm, fun h => h ▸ (hfaceSec_ex f).choose_spec.1⟩
  have hnonPillar_sec : ∀ d : D, d ∉ DP → faceSec (M.faceOf d) = faceSec (M.faceOf (M.α d)) := by
    intro d hd
    let i := faceSec (M.faceOf d)
    have h1 : dartToStep M d ∉ secCirc i := fun hm =>
      hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases (hmem_secCirc i d).mp hm with ha | hb; exact ⟨i, Or.inl ha⟩; exact ⟨succK i, Or.inr hb⟩⟩)
    have h2 : dartToStep M (M.α d) ∉ secCirc i := fun hm =>
      hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases (hmem_secCirc i (M.α d)).mp hm with ha | hb
        · exact ⟨i, Or.inr ha⟩
        · rw [M.α_invol] at hb; exact ⟨succK i, Or.inl hb⟩⟩)
    exact ((hfaceSec_iff (M.faceOf (M.α d)) i).mp
      ((hSec_eq i d h1 h2).mp ((hfaceSec_iff (M.faceOf d) i).mpr rfl))).symm
  have hint_same_sec : ∀ (v : M.Vertex), v ≠ a → v ≠ b → v ∉ U →
      ∀ d₁ d₂ : D, M.vertOf d₁ = v → M.vertOf d₂ = v →
        faceSec (M.faceOf d₁) = faceSec (M.faceOf d₂) := by
    intro v hva hvb hvU d₁ d₂ h1 h2
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.σ d₁ d₂).mp (orbitOf_eq_iff.mp (h1.trans h2.symm))
    rw [← hn]; clear hn h2 d₂
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hvn : M.vertOf ((M.σ ^ (n + 1)) d₁) = v := by
        have hsc : M.σ.SameCycle d₁ ((M.σ ^ (n + 1)) d₁) := (sameCycle_iff_exists_nat_pow M.σ _ _).mpr ⟨n + 1, rfl⟩
        exact (orbitOf_eq_iff.mpr hsc.symm).trans h1
      have hnotDP : (M.σ ^ (n + 1)) d₁ ∉ DP := by
        rw [hmem_DP_iff, hvn]; push Not
        exact ⟨fun h => (hva h).elim, fun _ => hvU, fun h => (hvb h).elim, fun _ => hvU⟩
      rw [pow_succ', Equiv.Perm.mul_apply] at hnotDP
      rw [hnonPillar_sec _ hnotDP, M.faceOf_α_σ]; exact ih
  have hcommon_sec : ∀ (m : Fin k) (d : D), M.vertOf d = vp m → d ∉ DP →
      faceSec (M.faceOf d) = predK m ∨ faceSec (M.faceOf d) = m := by
    intro m d hdv hnd
    let da_m := M.α (p m)
    let db_m := qMid m
    let Nm := orbitSize M.σ (orbitOf M.σ da_m)
    have horb_m := orbitPowBijection M.σ da_m
    have hda_v : M.vertOf da_m = vp m := rfl
    have hdb_v : M.vertOf db_m = vp m := hqMid_s m
    obtain ⟨rm, hrm⟩ := (horb_m.2.2 db_m).mp (hdb_v.trans hda_v.symm)
    have hda_sec : faceSec (M.faceOf da_m) = predK m :=
      (hfaceSec_iff _ _).mp ((hSec_cross (predK m) da_m).mpr (Or.inr (Or.inr (Or.inr (by dsimp only [da_m]; rw [hsucc_pred]))))).1
    have hdb_sec : faceSec (M.faceOf db_m) = m :=
      (hfaceSec_iff _ _).mp ((hSec_cross m db_m).mpr (Or.inr (Or.inl rfl))).1
    have hnotDP_of_ne : ∀ x : D, M.vertOf x = vp m → x ≠ da_m → x ≠ db_m → x ∉ DP := by
      intro x hxv hne1 hne2 hmem
      rw [hmem_DP_iff, hxv] at hmem
      rcases hmem with ⟨h, _⟩ | ⟨h1, _⟩ | ⟨h, _⟩ | ⟨h1, _⟩
      · exact hvp_ne_a m h
      · exact hne1 (hS.2 x da_m hxv (by dsimp only [da_m]; rw [M.α_invol]; exact h1.trans (hp_a m).symm))
      · exact hvp_ne_b m h
      · exact hne2 (hS.2 x db_m (hxv.trans hdb_v.symm) (h1.trans (hqMid_t m).symm))
    have hpow_v : ∀ t : ℕ, t < Nm → M.vertOf ((M.σ ^ t) da_m) = vp m := fun t ht =>
      ((horb_m.2.2 _).mpr ⟨⟨t, ht⟩, rfl⟩).trans hda_v
    have hpart1 : ∀ t : ℕ, t < rm.1 → faceSec (M.faceOf ((M.σ ^ t) da_m)) = predK m := by
      intro t ht; induction t with
      | zero => simpa using hda_sec
      | succ t iht =>
        have hlt_Nm : t + 1 < Nm := lt_trans ht rm.2
        have hne1 : (M.σ ^ (t + 1)) da_m ≠ da_m := fun h => by
          have hv := congrArg Fin.val (horb_m.1 (a₁ := ⟨t + 1, hlt_Nm⟩) (a₂ := ⟨0, orbitSize_pos _ _⟩) (by simpa using h))
          dsimp only at hv; omega
        have hne2 : (M.σ ^ (t + 1)) da_m ≠ db_m := fun h => by
          have hv := congrArg Fin.val (horb_m.1 (a₁ := ⟨t + 1, hlt_Nm⟩) (a₂ := rm) (h.trans hrm.symm))
          dsimp only at hv; omega
        have hnd' := hnotDP_of_ne _ (hpow_v (t + 1) hlt_Nm) hne1 hne2
        rw [hnonPillar_sec _ hnd', pow_succ', Equiv.Perm.mul_apply, M.faceOf_α_σ]; exact iht (by omega)
    have hpart2 : ∀ r : ℕ, rm.1 + r < Nm → faceSec (M.faceOf ((M.σ ^ (rm.1 + r)) da_m)) = m := by
      intro r hr; induction r with
      | zero => rw [Nat.add_zero, hrm]; exact hdb_sec
      | succ r ihr =>
        have hne1 : (M.σ ^ (rm.1 + (r + 1))) da_m ≠ da_m := fun h => by
          have hv := congrArg Fin.val (horb_m.1 (a₁ := ⟨rm.1 + (r + 1), hr⟩) (a₂ := ⟨0, orbitSize_pos _ _⟩) (by simpa using h))
          dsimp only at hv; omega
        have hne2 : (M.σ ^ (rm.1 + (r + 1))) da_m ≠ db_m := fun h => by
          have hv := congrArg Fin.val (horb_m.1 (a₁ := ⟨rm.1 + (r + 1), hr⟩) (a₂ := rm) (h.trans hrm.symm))
          dsimp only at hv; omega
        have hnd' := hnotDP_of_ne _ (hpow_v _ hr) hne1 hne2
        rw [hnonPillar_sec _ hnd', show rm.1 + (r + 1) = (rm.1 + r) + 1 by omega,
          pow_succ', Equiv.Perm.mul_apply, M.faceOf_α_σ]; exact ihr (by omega)
    obtain ⟨j, rfl⟩ := (horb_m.2.2 d).mp (hdv.trans hda_v.symm)
    by_cases hj0 : j.1 = 0
    · exfalso; apply hnd; rw [hj0, pow_zero, Equiv.Perm.coe_one, id_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m, Or.inr (by dsimp only [da_m]; rw [M.α_invol]; exact (hpw_mem m _).mpr (Or.inl rfl))⟩⟩
    · by_cases hjm : j.1 = rm.1
      · exfalso; apply hnd; rw [hjm, hrm]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m, Or.inl ((hpw_mem m _).mpr (Or.inr rfl))⟩⟩
      · by_cases hlt : j.1 < rm.1
        · exact Or.inl (hpart1 j.1 hlt)
        · have ht : j.1 = rm.1 + (j.1 - rm.1) := by omega
          rw [ht]; exact Or.inr (hpart2 (j.1 - rm.1) (by omega))
  exact ⟨⟨k, hk2, hkpos, p, hp_a, hp_tgt, hp_inj,
    fun d h1 h2 => hp_surj_Pa d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩),
    hp0, hvp_inj, hvp_surj, qMid, hqMid_s, hqMid_t, DP, hmem_DP_iff,
    Sec, faceSec, hfaceSec_iff, hSec_cross, hnonPillar_sec, hint_same_sec, hcommon_sec⟩⟩

/-- Interior vertices of sector `i`: vertices outside `{a, b} ∪ U` whose incident faces all lie in `Sec i`. -/
private noncomputable def secVerts {M : OrientedCombMap D} {a b c : M.Vertex} {U : Finset M.Vertex}
    (pd : TwoPoleSectorData M a b c U) (i : Fin pd.k) : Finset M.Vertex :=
  Finset.univ.filter fun v => v ≠ a ∧ v ≠ b ∧ v ∉ U ∧ ∀ d : D, M.vertOf d = v → pd.faceSec (M.faceOf d) = i

/-- The 4 boundary vertices of sector `i`. -/
private noncomputable def secBdry {M : OrientedCombMap D} {a b c : M.Vertex} {U : Finset M.Vertex}
    (pd : TwoPoleSectorData M a b c U) (i : Fin pd.k) : Finset M.Vertex :=
  {a, b, M.vertOf (M.α (pd.p i)), M.vertOf (M.α (pd.p (finSucc pd.hkpos i)))}

/-- Edge-partitioned sector subdigraph `secDigraph pd i`. -/
private def secDigraph {M : OrientedCombMap D} (hS : M.IsSimpleMap) {a b c : M.Vertex} {U : Finset M.Vertex}
    (pd : TwoPoleSectorData M a b c U) (i : Fin pd.k) : HoleRotation.Digraph M.Vertex where
  adj u v := ∃ e : M.FwdDarts, M.src e = u ∧ M.tgt e = v ∧
    ((e.1 ∈ pd.DP ∧ u ∈ secBdry pd i ∧ v ∈ secBdry pd i) ∨
     (e.1 ∉ pd.DP ∧ pd.faceSec (M.faceOf e.1) = i))
  loopless u h := by obtain ⟨e, hs, ht, _⟩ := h; exact hS.1 e.1 (hs.trans ht.symm)

/-- Sector `i` contains a diagonal edge between `vp i` and `vp (succK i)` inside `Sec i`. -/
private def hasDiag {M : OrientedCombMap D} {a b c : M.Vertex} {U : Finset M.Vertex}
    (pd : TwoPoleSectorData M a b c U) (i : Fin pd.k) : Prop :=
  ∃ d : D, M.vertOf d = M.vertOf (M.α (pd.p i)) ∧
    M.vertOf (M.α d) = M.vertOf (M.α (pd.p (finSucc pd.hkpos i))) ∧
    d ∉ pd.DP ∧ pd.faceSec (M.faceOf d) = i

private lemma secVerts_disjoint {M : OrientedCombMap D} {a b c : M.Vertex} {U : Finset M.Vertex}
    (pd : TwoPoleSectorData M a b c U) (i j : Fin pd.k) (hij : i ≠ j) :
    Disjoint (secVerts pd i) (secVerts pd j) :=
  Finset.disjoint_left.mpr fun v hvi hvj => by
    obtain ⟨d, hd⟩ := orbitOf_surjective M.σ v
    have h1 := (Finset.mem_filter.mp hvi).2.2.2.2 d hd
    have h2 := (Finset.mem_filter.mp hvj).2.2.2.2 d hd
    exact hij (h1.symm.trans h2)

private lemma mem_bdry_or_secVerts {M : OrientedCombMap D} {a b c : M.Vertex} {U : Finset M.Vertex}
    (pd : TwoPoleSectorData M a b c U) (v : M.Vertex) :
    v ∈ ({a, b} : Finset M.Vertex) ∪ U ∨ ∃ i : Fin pd.k, v ∈ secVerts pd i := by
  by_cases hv : v ∈ ({a, b} : Finset M.Vertex) ∪ U
  · exact Or.inl hv
  · right
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
    exact ⟨pd.faceSec (M.faceOf d₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1.1, hv.1.2, hv.2,
      fun d hd => pd.hint_same_sec v hv.1.1 hv.1.2 hv.2 d d₀ hd hd₀⟩⟩

private lemma secDigraph_endpoints {M : OrientedCombMap D} (hS : M.IsSimpleMap)
    {a b c : M.Vertex} {U : Finset M.Vertex}
    (pd : TwoPoleSectorData M a b c U) (i : Fin pd.k) {u v : M.Vertex}
    (hadj : (secDigraph hS pd i).adj u v) :
    u ∈ secBdry pd i ∪ secVerts pd i ∧ v ∈ secBdry pd i ∪ secVerts pd i := by
  obtain ⟨e, hs, ht, ⟨_, hu, hv⟩ | ⟨hnd, hfs⟩⟩ := hadj
  · exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_left _ hv⟩
  · have hmem : ∀ d : D, d ∉ pd.DP → pd.faceSec (M.faceOf d) = i →
        M.vertOf d ∈ secBdry pd i ∪ secVerts pd i := by
      intro d hd hdi
      set w := M.vertOf d
      by_cases hwa : w = a
      · exact Finset.mem_union_left _ (by simp [secBdry, hwa])
      · by_cases hwb : w = b
        · exact Finset.mem_union_left _ (by simp [secBdry, hwb])
        · by_cases hwU : w ∈ U
          · obtain ⟨m, hm⟩ := pd.hvp_surj w hwU
            rcases pd.hcommon_sec m d hm.symm hd with h1 | h2
            · have hm_eq : finSucc pd.hkpos i = m := by rw [← hdi, h1, finSucc_finPred]
              exact Finset.mem_union_left _ (by simp [secBdry, ← hm, hm_eq])
            · have hm_eq : i = m := hdi.symm.trans h2
              exact Finset.mem_union_left _ (by simp [secBdry, ← hm, hm_eq])
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa, hwb, hwU,
              fun d' hd' => (pd.hint_same_sec w hwa hwb hwU d' d hd' rfl).trans hdi⟩)
    have hα_nd : M.α e.1 ∉ pd.DP := by
      intro hmem'; rw [pd.hmem_DP_iff] at hmem'
      apply hnd; rw [pd.hmem_DP_iff]; rw [M.α_invol] at hmem'; tauto
    have hα_fs : pd.faceSec (M.faceOf (M.α e.1)) = i := (pd.hnonPillar_sec e.1 hnd).symm.trans hfs
    exact ⟨hs ▸ hmem e.1 hnd hfs, ht ▸ hmem (M.α e.1) hα_nd hα_fs⟩

private lemma edge_mem_some_secDigraph {M : OrientedCombMap D} (hS : M.IsSimpleMap)
    {a b c : M.Vertex} {U : Finset M.Vertex}
    (pd : TwoPoleSectorData M a b c U) {u v : M.Vertex}
    (hadj : (M.toDigraph hS).adj u v) :
    ∃ i : Fin pd.k, (secDigraph hS pd i).adj u v := by
  obtain ⟨e, hs, ht⟩ := hadj
  by_cases hDP : e.1 ∈ pd.DP
  · have hDP' := (pd.hmem_DP_iff e.1).mp hDP
    rcases hDP' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨m, hm⟩ := pd.hvp_surj _ h2
      exact ⟨m, e, hs, ht, Or.inl ⟨hDP, by simp [secBdry, ← hs, OrientedCombMap.src, h1],
        by simp [secBdry, ← ht, OrientedCombMap.tgt, ← hm]⟩⟩
    · obtain ⟨m, hm⟩ := pd.hvp_surj _ h2
      exact ⟨m, e, hs, ht, Or.inl ⟨hDP, by simp [secBdry, ← hs, OrientedCombMap.src, ← hm],
        by simp [secBdry, ← ht, OrientedCombMap.tgt, h1]⟩⟩
    · obtain ⟨m, hm⟩ := pd.hvp_surj _ h2
      exact ⟨m, e, hs, ht, Or.inl ⟨hDP, by simp [secBdry, ← hs, OrientedCombMap.src, h1],
        by simp [secBdry, ← ht, OrientedCombMap.tgt, ← hm]⟩⟩
    · obtain ⟨m, hm⟩ := pd.hvp_surj _ h2
      exact ⟨m, e, hs, ht, Or.inl ⟨hDP, by simp [secBdry, ← hs, OrientedCombMap.src, ← hm],
        by simp [secBdry, ← ht, OrientedCombMap.tgt, h1]⟩⟩
  · exact ⟨pd.faceSec (M.faceOf e.1), e, hs, ht, Or.inr ⟨hDP, rfl⟩⟩

private lemma hasDiag_iff_secDigraph_undirAdj {M : OrientedCombMap D} (hS : M.IsSimpleMap)
    {a b c : M.Vertex} {U : Finset M.Vertex}
    (haU : a ∉ U) (hbU : b ∉ U)
    (pd : TwoPoleSectorData M a b c U) (i : Fin pd.k) :
    hasDiag pd i ↔
      (secDigraph hS pd i).undirAdj (M.vertOf (M.α (pd.p i))) (M.vertOf (M.α (pd.p (finSucc pd.hkpos i)))) := by
  let x := M.vertOf (M.α (pd.p i))
  let y := M.vertOf (M.α (pd.p (finSucc pd.hkpos i)))
  have hxU : x ∈ U := pd.hp_tgt i
  have hyU : y ∈ U := pd.hp_tgt (finSucc pd.hkpos i)
  constructor
  · rintro ⟨d, hdx, hdy, hnd, hfs⟩
    by_cases hd : M.dir d = true
    · exact Or.inl ⟨⟨d, hd⟩, hdx, hdy, Or.inr ⟨hnd, hfs⟩⟩
    · have hα_nd : M.α d ∉ pd.DP := by
        intro hm; rw [pd.hmem_DP_iff, M.α_invol] at hm; apply hnd; rw [pd.hmem_DP_iff]; tauto
      exact Or.inr ⟨⟨M.α d, by rw [M.dir_α, Bool.eq_false_iff.mpr hd]; rfl⟩,
        hdy, by simp [OrientedCombMap.tgt, M.α_invol, hdx],
        Or.inr ⟨hα_nd, (pd.hnonPillar_sec d hnd).symm.trans hfs⟩⟩
  · intro hadj
    have hnotDP : ∀ e : M.FwdDarts, M.src e ∈ U → M.tgt e ∈ U → e.1 ∉ pd.DP := by
      intro e hsu htu hm
      rcases (pd.hmem_DP_iff e.1).mp hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact haU (h ▸ hsu)
      · exact haU (h ▸ htu)
      · exact hbU (h ▸ hsu)
      · exact hbU (h ▸ htu)
    rcases hadj with ⟨e, hs, ht, hcase⟩ | ⟨e, hs, ht, hcase⟩
    · have hnd := hnotDP e (hs.symm ▸ hxU) (ht.symm ▸ hyU)
      rcases hcase with ⟨hDP, _⟩ | ⟨_, hfs⟩
      · exact (hnd hDP).elim
      · exact ⟨e.1, hs, ht, hnd, hfs⟩
    · have hnd := hnotDP e (hs.symm ▸ hyU) (ht.symm ▸ hxU)
      rcases hcase with ⟨hDP, _⟩ | ⟨_, hfs⟩
      · exact (hnd hDP).elim
      · have hα_nd : M.α e.1 ∉ pd.DP := by
          intro hm; rw [pd.hmem_DP_iff, M.α_invol] at hm; apply hnd; rw [pd.hmem_DP_iff]; tauto
        exact ⟨M.α e.1, ht, by rw [M.α_invol]; exact hs, hα_nd, (pd.hnonPillar_sec e.1 hnd).symm.trans hfs⟩

/-- Every vertex in `{a, b} ∪ U` has at least one incident face OUTSIDE `pd.Sec i` (for `k ≥ 2`). -/
private lemma exists_face_not_mem_Sec_of_bdry {M : OrientedCombMap D} {a b c : M.Vertex} {U : Finset M.Vertex}
    (pd : TwoPoleSectorData M a b c U) (i : Fin pd.k) (w : M.Vertex)
    (hw : w ∈ ({a, b} : Finset M.Vertex) ∪ U) :
    ∃ f : M.Face, FaceIncident M.toCombMap w f ∧ f ∉ pd.Sec i := by
  rcases Finset.mem_union.mp hw with hab | hwU
  · rcases Finset.mem_insert.mp hab with rfl | hb
    · let j := finSucc pd.hkpos i
      have hne : j ≠ i := finSucc_ne_self pd.hk2 i
      refine ⟨M.faceOf (pd.p j), ⟨pd.p j, pd.hp_a j, rfl⟩, fun hmem => ?_⟩
      have h1 : pd.faceSec (M.faceOf (pd.p j)) = j :=
        (pd.hfaceSec_iff _ j).mp ((pd.hSec_cross j (pd.p j)).mpr (Or.inl rfl)).1
      exact hne (h1.symm.trans ((pd.hfaceSec_iff _ i).mp hmem))
    · rw [Finset.mem_singleton.mp hb]
      exact ⟨M.faceOf (M.α (pd.qMid i)), ⟨M.α (pd.qMid i), pd.hqMid_t i, rfl⟩,
        ((pd.hSec_cross i (pd.qMid i)).mpr (Or.inr (Or.inl rfl))).2⟩
  · obtain ⟨m, hm⟩ := pd.hvp_surj w hwU
    by_cases hmi : m = i
    · subst hmi
      exact ⟨M.faceOf (M.α (pd.p m)), ⟨M.α (pd.p m), hm, rfl⟩,
        ((pd.hSec_cross m (pd.p m)).mpr (Or.inl rfl)).2⟩
    · refine ⟨M.faceOf (pd.qMid m), ⟨pd.qMid m, (pd.hqMid_s m).trans hm, rfl⟩, fun hmem => ?_⟩
      have h1 : pd.faceSec (M.faceOf (pd.qMid m)) = m :=
        (pd.hfaceSec_iff _ m).mp ((pd.hSec_cross m (pd.qMid m)).mpr (Or.inr (Or.inl rfl))).1
      exact hmi (h1.symm.trans ((pd.hfaceSec_iff _ i).mp hmem))

/-- The 4-cycle of crossing darts bounding `pd.Sec i` (in format matching `shore_subset_of_cycle_shore`). -/
private def secCyc4 {M : OrientedCombMap D} {a b c : M.Vertex} {U : Finset M.Vertex}
    (pd : TwoPoleSectorData M a b c U) (i : Fin pd.k) : Fin 4 → D
  | ⟨0, _⟩ => pd.p i
  | ⟨1, _⟩ => pd.qMid i
  | ⟨2, _⟩ => M.α (pd.qMid (finSucc pd.hkpos i))
  | ⟨3, _⟩ => M.α (pd.p (finSucc pd.hkpos i))

/-- **Triangular Subdisk Containment in a Quad Sector (`triShore_subset_of_quadSector`):**
For `v ∈ secVerts pd i`, `pole ∈ {a, b}`, `u ∈ {vp i, vp (succK i)}`, any `TriShore M pole u v`
avoiding the opposite pole `opp` lies completely inside `pd.Sec i` (`U_tri.faces ⊆ pd.Sec i` and
`U_tri.intVerts ⊆ secVerts pd i`)! -/
private lemma triShore_subset_of_quadSector (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hS : M.IsSimpleMap)
    {a b c : M.Vertex} (hab : a ≠ b) {U : Finset M.Vertex} (haU : a ∉ U) (hbU : b ∉ U)
    (pd : TwoPoleSectorData M a b c U) (i : Fin pd.k)
    {pole opp u v : M.Vertex}
    (hpole : (pole = a ∧ opp = b) ∨ (pole = b ∧ opp = a))
    (hu : u = M.vertOf (M.α (pd.p i)) ∨ u = M.vertOf (M.α (pd.p (finSucc pd.hkpos i))))
    (hv : v ∈ secVerts pd i)
    (T_sub : TriShore M.toCombMap pole u v) (hopp : opp ∉ T_sub.intVerts) :
    T_sub.faces ⊆ pd.Sec i ∧ T_sub.intVerts ⊆ secVerts pd i := by
  let succK := finSucc pd.hkpos
  let x := M.vertOf (M.α (pd.p i))
  let y := M.vertOf (M.α (pd.p (succK i)))
  have hxy : x ≠ y := fun h => finSucc_ne_self pd.hk2 i (pd.hvp_inj h).symm
  have hxa : x ≠ a := fun h => haU (h ▸ pd.hp_tgt i)
  have hxb : x ≠ b := fun h => hbU (h ▸ pd.hp_tgt i)
  have hya : y ≠ a := fun h => haU (h ▸ pd.hp_tgt (succK i))
  have hyb : y ≠ b := fun h => hbU (h ▸ pd.hp_tgt (succK i))
  have hv_spec := Finset.mem_filter.mp hv
  have hopp_nb : opp ∉ ({pole, u, v} : Finset M.Vertex) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    rcases hpole with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨hab.symm, ?_, hv_spec.2.2.1.symm⟩
      rcases hu with rfl | rfl; exact hxb.symm; exact hyb.symm
    · refine ⟨hab, ?_, hv_spec.2.1.symm⟩
      rcases hu with rfl | rfl; exact hxa.symm; exact hya.symm
  have hopp_compl : opp ∈ T_sub.compl.intVerts := (T_sub.mem_compl_intVerts_iff hopp_nb).mpr hopp
  have hfaces : T_sub.faces ⊆ pd.Sec i := by
    refine shore_subset_of_cycle_shore M hconn (by decide : 0 < 4) (secCyc4 pd i) ?_ ?_ (pd.Sec i) T_sub.faces ?_ ?_ ?_
    · intro r₁ r₂ hEq
      have hfin4 : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := fun ⟨n, hn⟩ => by
        interval_cases n
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      rcases hfin4 r₁ with rfl | rfl | rfl | rfl <;> rcases hfin4 r₂ with rfl | rfl | rfl | rfl <;>
        simp only [secCyc4, pd.hp_a, pd.hqMid_s, pd.hqMid_t] at hEq
      all_goals first | rfl | exact (hab hEq).elim | exact (hab hEq.symm).elim |
        exact (hxa hEq.symm).elim | exact (hxa hEq).elim |
        exact (hxb hEq).elim | exact (hxb hEq.symm).elim |
        exact (hya hEq.symm).elim | exact (hya hEq).elim |
        exact (hyb hEq).elim | exact (hyb hEq.symm).elim |
        exact (hxy hEq).elim | exact (hxy hEq.symm).elim
    · intro r
      have hfin4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
        rcases r with ⟨n, hn⟩; interval_cases n
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      rcases hfin4 with rfl | rfl | rfl | rfl
      · change M.vertOf (M.α (pd.p i)) = M.vertOf (pd.qMid i); exact (pd.hqMid_s i).symm
      · change M.vertOf (M.α (pd.qMid i)) = M.vertOf (M.α (pd.qMid (succK i))); exact (pd.hqMid_t i).trans (pd.hqMid_t (succK i)).symm
      · change M.vertOf (M.α (M.α (pd.qMid (succK i)))) = M.vertOf (M.α (pd.p (succK i)))
        rw [M.α_invol]; exact pd.hqMid_s (succK i)
      · change M.vertOf (M.α (M.α (pd.p (succK i)))) = M.vertOf (pd.p i)
        rw [M.α_invol]; exact (pd.hp_a (succK i)).trans (pd.hp_a i).symm
    · intro d
      rw [pd.hSec_cross i d]
      constructor
      · rintro (h | h | h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
      · rintro ⟨r, hr⟩
        rcases r with ⟨n, hn⟩; interval_cases n
        · exact Or.inl hr
        · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr (Or.inl hr))
        · exact Or.inr (Or.inr (Or.inr hr))
    · rcases hpole with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · refine ⟨1, fun hmem => Finset.mem_compl.mp (T_sub.compl.mem_intVerts_all_faces hopp_compl ?_) hmem⟩
        exact ⟨M.α (pd.qMid i), pd.hqMid_t i, rfl⟩
      · refine ⟨3, fun hmem => Finset.mem_compl.mp (T_sub.compl.mem_intVerts_all_faces hopp_compl ?_) hmem⟩
        refine ⟨M.α (M.α (pd.p (succK i))), ?_, rfl⟩
        rw [M.α_invol]; exact pd.hp_a (succK i)
    · intro d h1 h2
      -- Cannot cross `T_sub.faces` with both sides outside `pd.Sec i`!
      have hno_cross_dir : ∀ d' : D, M.faceOf d' ∉ pd.Sec i → M.faceOf (M.α d') ∉ pd.Sec i →
          ¬ (M.faceOf d' ∈ T_sub.faces ∧ M.faceOf (M.α d') ∉ T_sub.faces) := by
        intro d' hn1 hn2 hcr
        obtain ⟨r, hr⟩ := (T_sub.hcross d').mp hcr
        have hend := T_sub.bdry_endpoints r
        rw [← hr] at hend
        have hv_all : ∀ f, FaceIncident M.toCombMap v f → f ∈ pd.Sec i := fun f ⟨d₀, hdv, hdf⟩ =>
          (pd.hfaceSec_iff f i).mpr (hdf ▸ hv_spec.2.2.2.2 d₀ hdv)
        have hnot_v1 : M.vertOf d' ≠ v := fun h => hn1 (hv_all _ ⟨d', h, rfl⟩)
        have hnot_v2 : M.vertOf (M.α d') ≠ v := fun h => hn1 (hv_all _ (h ▸ TriShore.faceIncident_tgt_of_dart M.toCombMap d'))
        have h1_pu : M.vertOf d' = pole ∨ M.vertOf d' = u := by
          have := hend.1; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h; exact Or.inl h; exact Or.inr h; exact (hnot_v1 h).elim
        have h2_pu : M.vertOf (M.α d') = pole ∨ M.vertOf (M.α d') = u := by
          have := hend.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h; exact Or.inl h; exact Or.inr h; exact (hnot_v2 h).elim
        -- So `{M.vertOf d', M.vertOf (M.α d')} = {pole, u}`, which is one of the 4 boundary edges of `pd.Sec i`!
        have hedge_hit : ∀ qd : D, (M.vertOf qd = pole ∧ M.vertOf (M.α qd) = u) ∨
            (M.vertOf qd = u ∧ M.vertOf (M.α qd) = pole) →
            M.faceOf qd ∈ pd.Sec i ∨ M.faceOf (M.α qd) ∈ pd.Sec i := by
          intro qd hpu
          have hpair : ∃ d_bd : D, (M.vertOf d_bd = pole ∧ M.vertOf (M.α d_bd) = u) ∧
              (M.faceOf d_bd ∈ pd.Sec i ∨ M.faceOf (M.α d_bd) ∈ pd.Sec i) := by
            rcases hpole with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hu with rfl | rfl
            · exact ⟨pd.p i, ⟨pd.hp_a i, rfl⟩, Or.inl ((pd.hSec_cross i _).mpr (Or.inl rfl)).1⟩
            · exact ⟨pd.p (succK i), ⟨pd.hp_a (succK i), rfl⟩,
                Or.inr ((pd.hSec_cross i _).mpr (Or.inr (Or.inr (Or.inr rfl)))).1⟩
            · exact ⟨M.α (pd.qMid i), ⟨pd.hqMid_t i, by rw [M.α_invol]; exact pd.hqMid_s i⟩,
                Or.inr (by rw [M.α_invol]; exact ((pd.hSec_cross i _).mpr (Or.inr (Or.inl rfl))).1)⟩
            · exact ⟨M.α (pd.qMid (succK i)), ⟨pd.hqMid_t (succK i), by rw [M.α_invol]; exact pd.hqMid_s (succK i)⟩,
                Or.inl ((pd.hSec_cross i _).mpr (Or.inr (Or.inr (Or.inl rfl)))).1⟩
          obtain ⟨d_bd, ⟨hdb1, hdb2⟩, hbd_in⟩ := hpair
          rcases hpu with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
          · have heq : qd = d_bd := hS.2 qd d_bd (hq1.trans hdb1.symm) (hq2.trans hdb2.symm)
            rw [heq]; exact hbd_in
          · have heq : M.α qd = d_bd := hS.2 (M.α qd) d_bd (hq2.trans hdb1.symm) (by rw [M.α_invol]; exact hq1.trans hdb2.symm)
            have hq' : qd = M.α d_bd := by rw [← heq, M.α_invol]
            rw [hq', M.α_invol]; exact hbd_in.symm
        rcases h1_pu with h1p | h1u <;> rcases h2_pu with h2p | h2u
        · exact hend.2.2 (h1p.trans h2p.symm)
        · rcases hedge_hit d' (Or.inl ⟨h1p, h2u⟩) with h | h; exact hn1 h; exact hn2 h
        · rcases hedge_hit d' (Or.inr ⟨h1u, h2p⟩) with h | h; exact hn1 h; exact hn2 h
        · exact hend.2.2 (h1u.trans h2u.symm)
      constructor
      · intro hm; by_contra hnm; exact hno_cross_dir d h1 h2 ⟨hm, hnm⟩
      · intro hm; by_contra hnm; exact hno_cross_dir (M.α d) h2 (by rwa [M.α_invol]) ⟨hm, by rwa [M.α_invol]⟩
  refine ⟨hfaces, fun w hw => ?_⟩
  have hw_notB : w ∉ ({a, b} : Finset M.Vertex) ∪ U := fun hm => by
    obtain ⟨f, hinc, hfn⟩ := exists_face_not_mem_Sec_of_bdry pd i w hm
    exact hfn (hfaces (T_sub.mem_intVerts_all_faces hw hinc))
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_notB
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_notB.1.1, hw_notB.1.2, hw_notB.2,
    fun d hd => (pd.hfaceSec_iff (M.faceOf d) i).mp (hfaces (T_sub.mem_intVerts_all_faces hw ⟨d, hd, rfl⟩))⟩

/-- **Quad-Sector Diagonal Split (`quadSector_diagonal_split`):**
Whenever `hasDiag pd i` holds in `pd.Sec i`, the diagonal `x — y` (`x = vp i`, `y = vp (succK i)`)
partitions `pd.Sec i` into two disjoint triangular shores `T_a : TriShore M a x y` (avoiding `b`)
and `T_b : TriShore M b x y` (avoiding `a`), whose interiors partition `secVerts pd i`! -/
private lemma quadSector_diagonal_split (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a b c : M.Vertex} (hab : a ≠ b) {U : Finset M.Vertex} (haU : a ∉ U) (hbU : b ∉ U)
    (pd : TwoPoleSectorData M a b c U) (i : Fin pd.k) (hdiag : hasDiag pd i) :
    let x := M.vertOf (M.α (pd.p i))
    let y := M.vertOf (M.α (pd.p (finSucc pd.hkpos i)))
    ∃ (T_a : TriShore M.toCombMap a x y) (T_b : TriShore M.toCombMap b x y),
      b ∉ T_a.intVerts ∧ a ∉ T_b.intVerts ∧
      T_a.faces ⊆ pd.Sec i ∧ T_b.faces ⊆ pd.Sec i ∧
      Disjoint T_a.faces T_b.faces ∧ T_a.faces ∪ T_b.faces = pd.Sec i ∧
      T_a.intVerts ⊆ secVerts pd i ∧ T_b.intVerts ⊆ secVerts pd i ∧
      Disjoint T_a.intVerts T_b.intVerts ∧ T_a.intVerts ∪ T_b.intVerts = secVerts pd i := by
  intro x y
  let succK := finSucc pd.hkpos
  obtain ⟨d_xy, hdx, hdy, hd_nd, hd_fs⟩ := hdiag
  have hxy : x ≠ y := fun h => finSucc_ne_self pd.hk2 i (pd.hvp_inj h).symm
  have hxa : x ≠ a := fun h => haU (h ▸ pd.hp_tgt i)
  have hxb : x ≠ b := fun h => hbU (h ▸ pd.hp_tgt i)
  have hya : y ≠ a := fun h => haU (h ▸ pd.hp_tgt (succK i))
  have hyb : y ≠ b := fun h => hbU (h ▸ pd.hp_tgt (succK i))
  obtain ⟨T_a, hTa_b⟩ := exists_triShore_avoiding M hconn hP hxa.symm hxy hya
    (pd.p i) d_xy (M.α (pd.p (succK i)))
    ⟨pd.hp_a i, rfl⟩ ⟨hdx, hdy⟩ ⟨rfl, by rw [M.α_invol]; exact pd.hp_a (succK i)⟩
    b (by simp [hab.symm, hxb.symm, hyb.symm])
  obtain ⟨T_b, hTb_a⟩ := exists_triShore_avoiding M hconn hP hxb.symm hxy hyb
    (M.α (pd.qMid i)) d_xy (pd.qMid (succK i))
    ⟨pd.hqMid_t i, by rw [M.α_invol]; exact pd.hqMid_s i⟩ ⟨hdx, hdy⟩ ⟨pd.hqMid_s (succK i), pd.hqMid_t (succK i)⟩
    a (by simp [hab, hxa.symm, hya.symm])
  have hTa_b_c : b ∈ T_a.compl.intVerts := (T_a.mem_compl_intVerts_iff (by simp [hab.symm, hxb.symm, hyb.symm])).mpr hTa_b
  have hTb_a_c : a ∈ T_b.compl.intVerts := (T_b.mem_compl_intVerts_iff (by simp [hab, hxa.symm, hya.symm])).mpr hTb_a
  have hd_in : M.faceOf d_xy ∈ pd.Sec i := (pd.hfaceSec_iff _ i).mpr hd_fs
  have hdα_in : M.faceOf (M.α d_xy) ∈ pd.Sec i := (pd.hfaceSec_iff _ i).mpr ((pd.hnonPillar_sec d_xy hd_nd).symm.trans hd_fs)
  -- Helper: check `secCyc4` properties once for `shore_subset_of_cycle_shore`.
  have hcyc_inj : Function.Injective fun r : Fin 4 => M.vertOf (secCyc4 pd i r) := fun r₁ r₂ hEq => by
    have hfin4 : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := fun ⟨n, hn⟩ => by
      interval_cases n
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hfin4 r₁ with rfl | rfl | rfl | rfl <;> rcases hfin4 r₂ with rfl | rfl | rfl | rfl <;>
      simp only [secCyc4, pd.hp_a, pd.hqMid_s, pd.hqMid_t] at hEq
    all_goals first | rfl | exact (hab hEq).elim | exact (hab hEq.symm).elim |
      exact (hxa hEq.symm).elim | exact (hxa hEq).elim |
      exact (hxb hEq).elim | exact (hxb hEq.symm).elim |
      exact (hya hEq.symm).elim | exact (hya hEq).elim |
      exact (hyb hEq).elim | exact (hyb hEq.symm).elim |
      exact (hxy hEq).elim | exact (hxy hEq.symm).elim
  have hcyc_chain : ∀ r : Fin 4, M.vertOf (M.α (secCyc4 pd i r)) =
      M.vertOf (secCyc4 pd i ⟨(r.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩) := fun r => by
    have hfin4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
      rcases r with ⟨n, hn⟩; interval_cases n
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hfin4 with rfl | rfl | rfl | rfl
    · change M.vertOf (M.α (pd.p i)) = M.vertOf (pd.qMid i); exact (pd.hqMid_s i).symm
    · change M.vertOf (M.α (pd.qMid i)) = M.vertOf (M.α (pd.qMid (succK i))); exact (pd.hqMid_t i).trans (pd.hqMid_t (succK i)).symm
    · change M.vertOf (M.α (M.α (pd.qMid (succK i)))) = M.vertOf (M.α (pd.p (succK i)))
      rw [M.α_invol]; exact pd.hqMid_s (succK i)
    · change M.vertOf (M.α (M.α (pd.p (succK i)))) = M.vertOf (pd.p i)
      rw [M.α_invol]; exact (pd.hp_a (succK i)).trans (pd.hp_a i).symm
  have hcyc_cross : ∀ d : D, (M.faceOf d ∈ pd.Sec i ∧ M.faceOf (M.α d) ∉ pd.Sec i) ↔
      ∃ r : Fin 4, d = secCyc4 pd i r := fun d => by
    rw [pd.hSec_cross i d]
    constructor
    · rintro (h | h | h | h); exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩; exact ⟨3, h⟩
    · rintro ⟨⟨n, hn⟩, hr⟩; interval_cases n
      · exact Or.inl hr
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr (Or.inl hr))
      · exact Or.inr (Or.inr (Or.inr hr))
  -- 1. `T_a.faces ⊆ pd.Sec i`:
  have hTa_sub : T_a.faces ⊆ pd.Sec i := by
    refine shore_subset_of_cycle_shore M hconn (by decide : 0 < 4) (secCyc4 pd i) hcyc_inj hcyc_chain
      (pd.Sec i) T_a.faces hcyc_cross ?_ ?_
    · refine ⟨1, fun hm => Finset.mem_compl.mp (T_a.compl.mem_intVerts_all_faces hTa_b_c ?_) hm⟩
      exact ⟨M.α (pd.qMid i), pd.hqMid_t i, rfl⟩
    · have hno : ∀ d : D, M.faceOf d ∉ pd.Sec i → M.faceOf (M.α d) ∉ pd.Sec i →
          ¬ (M.faceOf d ∈ T_a.faces ∧ M.faceOf (M.α d) ∉ T_a.faces) := by
        intro d hn1 hn2 hcr
        obtain ⟨r, hr⟩ := (T_a.hcross d).mp hcr
        have hend := T_a.bdry_endpoints r; rw [← hr] at hend
        have h1 := hend.1; have h2 := hend.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
        · exact hend.2.2 (h1.trans h2.symm)
        · have heq := hS.2 d (pd.p i) (h1.trans (pd.hp_a i).symm) h2
          exact hn1 (heq ▸ ((pd.hSec_cross i _).mpr (Or.inl rfl)).1)
        · have heq := hS.2 d (pd.p (succK i)) (h1.trans (pd.hp_a (succK i)).symm) h2
          exact hn2 (heq ▸ ((pd.hSec_cross i _).mpr (Or.inr (Or.inr (Or.inr rfl)))).1)
        · have heq := hS.2 (M.α d) (pd.p i) (h2.trans (pd.hp_a i).symm) (by rw [M.α_invol]; exact h1)
          exact hn2 (heq ▸ ((pd.hSec_cross i _).mpr (Or.inl rfl)).1)
        · exact hend.2.2 (h1.trans h2.symm)
        · have heq := hS.2 d d_xy (h1.trans hdx.symm) (h2.trans hdy.symm)
          exact hn1 (heq ▸ hd_in)
        · have heq := hS.2 (M.α d) (pd.p (succK i)) (h2.trans (pd.hp_a (succK i)).symm) (by rw [M.α_invol]; exact h1)
          have h' : d = M.α (pd.p (succK i)) := by rw [← heq, M.α_invol]
          exact hn1 (h' ▸ ((pd.hSec_cross i _).mpr (Or.inr (Or.inr (Or.inr rfl)))).1)
        · have heq := hS.2 (M.α d) d_xy (h2.trans hdx.symm) (by rw [M.α_invol]; exact h1.trans hdy.symm)
          exact hn2 (heq ▸ hd_in)
        · exact hend.2.2 (h1.trans h2.symm)
      intro d hn1 hn2
      exact ⟨fun hm => by by_contra hnm; exact hno d hn1 hn2 ⟨hm, hnm⟩,
        fun hm => by by_contra hnm; exact hno (M.α d) hn2 (by rwa [M.α_invol]) ⟨hm, by rwa [M.α_invol]⟩⟩
  -- 2. `T_b.faces ⊆ pd.Sec i`:
  have hTb_sub : T_b.faces ⊆ pd.Sec i := by
    refine shore_subset_of_cycle_shore M hconn (by decide : 0 < 4) (secCyc4 pd i) hcyc_inj hcyc_chain
      (pd.Sec i) T_b.faces hcyc_cross ?_ ?_
    · refine ⟨3, fun hm => Finset.mem_compl.mp (T_b.compl.mem_intVerts_all_faces hTb_a_c ?_) hm⟩
      refine ⟨M.α (M.α (pd.p (succK i))), ?_, rfl⟩; rw [M.α_invol]; exact pd.hp_a (succK i)
    · have hno : ∀ d : D, M.faceOf d ∉ pd.Sec i → M.faceOf (M.α d) ∉ pd.Sec i →
          ¬ (M.faceOf d ∈ T_b.faces ∧ M.faceOf (M.α d) ∉ T_b.faces) := by
        intro d hn1 hn2 hcr
        obtain ⟨r, hr⟩ := (T_b.hcross d).mp hcr
        have hend := T_b.bdry_endpoints r; rw [← hr] at hend
        have h1 := hend.1; have h2 := hend.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
        · exact hend.2.2 (h1.trans h2.symm)
        · have heq := hS.2 (M.α d) (pd.qMid i) (h2.trans (pd.hqMid_s i).symm) (by rw [M.α_invol]; exact h1.trans (pd.hqMid_t i).symm)
          exact hn2 (heq ▸ ((pd.hSec_cross i _).mpr (Or.inr (Or.inl rfl))).1)
        · have heq := hS.2 d (M.α (pd.qMid (succK i))) (h1.trans (pd.hqMid_t (succK i)).symm)
            (by rw [M.α_invol]; exact h2.trans (pd.hqMid_s (succK i)).symm)
          exact hn1 (heq ▸ ((pd.hSec_cross i _).mpr (Or.inr (Or.inr (Or.inl rfl)))).1)
        · have heq := hS.2 d (pd.qMid i) (h1.trans (pd.hqMid_s i).symm) (h2.trans (pd.hqMid_t i).symm)
          exact hn1 (heq ▸ ((pd.hSec_cross i _).mpr (Or.inr (Or.inl rfl))).1)
        · exact hend.2.2 (h1.trans h2.symm)
        · have heq := hS.2 d d_xy (h1.trans hdx.symm) (h2.trans hdy.symm)
          exact hn1 (heq ▸ hd_in)
        · have heq := hS.2 d (pd.qMid (succK i)) (h1.trans (pd.hqMid_s (succK i)).symm) (h2.trans (pd.hqMid_t (succK i)).symm)
          exact hn2 (heq ▸ ((pd.hSec_cross i _).mpr (Or.inr (Or.inr (Or.inl rfl)))).1)
        · have heq := hS.2 (M.α d) d_xy (h2.trans hdx.symm) (by rw [M.α_invol]; exact h1.trans hdy.symm)
          exact hn2 (heq ▸ hd_in)
        · exact hend.2.2 (h1.trans h2.symm)
      intro d hn1 hn2
      exact ⟨fun hm => by by_contra hnm; exact hno d hn1 hn2 ⟨hm, hnm⟩,
        fun hm => by by_contra hnm; exact hno (M.α d) hn2 (by rwa [M.α_invol]) ⟨hm, by rwa [M.α_invol]⟩⟩
  -- 3. `Disjoint T_a.faces T_b.faces` (cut of `T_a.faces ∩ T_b.faces` lies solely on `{d_xy, α d_xy}`!):
  have hdisj_f : Disjoint T_a.faces T_b.faces := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    have htriv := face_set_trivial_of_dart_cut_le_two M hconn hS (T_a.faces ∩ T_b.faces) d_xy d_xy fun d hd hα => by
      rcases Finset.mem_inter.mp hd with ⟨hda, hdb⟩
      have hna : M.vertOf d ≠ a ∧ M.vertOf (M.α d) ≠ a :=
        ⟨fun h => Finset.mem_compl.mp (T_b.compl.mem_intVerts_all_faces hTb_a_c ⟨d, h, rfl⟩) hdb,
         fun h => Finset.mem_compl.mp (T_b.compl.mem_intVerts_all_faces hTb_a_c (h ▸ TriShore.faceIncident_tgt_of_dart M.toCombMap d)) hdb⟩
      have hnb : M.vertOf d ≠ b ∧ M.vertOf (M.α d) ≠ b :=
        ⟨fun h => Finset.mem_compl.mp (T_a.compl.mem_intVerts_all_faces hTa_b_c ⟨d, h, rfl⟩) hda,
         fun h => Finset.mem_compl.mp (T_a.compl.mem_intVerts_all_faces hTa_b_c (h ▸ TriShore.faceIncident_tgt_of_dart M.toCombMap d)) hda⟩
      have hxy_end : (M.vertOf d = x ∧ M.vertOf (M.α d) = y) ∨ (M.vertOf d = y ∧ M.vertOf (M.α d) = x) := by
        by_cases hαa : M.faceOf (M.α d) ∈ T_a.faces
        · have hαb : M.faceOf (M.α d) ∉ T_b.faces := fun h => hα (Finset.mem_inter.mpr ⟨hαa, h⟩)
          obtain ⟨r, hr⟩ := (T_b.hcross d).mp ⟨hdb, hαb⟩
          have hend := T_b.bdry_endpoints r; rw [← hr] at hend
          have h1 := hend.1; have h2 := hend.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
          all_goals first | exact (hnb.1 h1).elim | exact (hnb.2 h2).elim |
            exact (hend.2.2 (h1.trans h2.symm)).elim | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        · obtain ⟨r, hr⟩ := (T_a.hcross d).mp ⟨hda, hαa⟩
          have hend := T_a.bdry_endpoints r; rw [← hr] at hend
          have h1 := hend.1; have h2 := hend.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
          all_goals first | exact (hna.1 h1).elim | exact (hna.2 h2).elim |
            exact (hend.2.2 (h1.trans h2.symm)).elim | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
      rcases hxy_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (hS.2 d d_xy (h1.trans hdx.symm) (h2.trans hdy.symm))
      · have heq := hS.2 (M.α d) d_xy (h2.trans hdx.symm) (by rw [M.α_invol]; exact h1.trans hdy.symm)
        exact Or.inr (Or.inl (by rw [← heq, M.α_invol]))
    rcases htriv with hem | huniv
    · exact hem
    · exfalso; apply T_a.hnu; exact Finset.eq_univ_iff_forall.mpr fun f =>
        (Finset.mem_inter.mp (huniv.symm ▸ Finset.mem_univ f)).1
  -- 4. `T_a.faces ∪ T_b.faces = pd.Sec i`:
  have hpi_in_Ta : M.faceOf (pd.p i) ∈ T_a.faces := by
    obtain ⟨r, hr⟩ := T_a.edge_on_bdry (by simp) (by simp) hxa.symm
    have hcr := (T_a.hcross (T_a.cyc r)).mpr ⟨r, rfl⟩
    have hα_out : M.faceOf (M.α (pd.p i)) ∉ T_a.faces :=
      fun hm => ((pd.hSec_cross i _).mpr (Or.inl rfl)).2 (hTa_sub hm)
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq := hS.2 (T_a.cyc r) (pd.p i) (h1.trans (pd.hp_a i).symm) h2
      exact heq ▸ hcr.1
    · have heq := hS.2 (T_a.cyc r) (M.α (pd.p i)) h1 (by rw [M.α_invol]; exact h2.trans (pd.hp_a i).symm)
      exact (hα_out (heq ▸ hcr.1)).elim
  have hps_in_Ta : M.faceOf (M.α (pd.p (succK i))) ∈ T_a.faces := by
    obtain ⟨r, hr⟩ := T_a.edge_on_bdry (by simp) (by simp) hya.symm
    have hcr := (T_a.hcross (T_a.cyc r)).mpr ⟨r, rfl⟩
    have hα_out : M.faceOf (pd.p (succK i)) ∉ T_a.faces :=
      fun hm => by
        have h := ((pd.hSec_cross i (M.α (pd.p (succK i)))).mpr (Or.inr (Or.inr (Or.inr rfl)))).2
        rw [M.α_invol] at h; exact h (hTa_sub hm)
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq := hS.2 (T_a.cyc r) (pd.p (succK i)) (h1.trans (pd.hp_a (succK i)).symm) h2
      exact (hα_out (heq ▸ hcr.1)).elim
    · have heq := hS.2 (T_a.cyc r) (M.α (pd.p (succK i))) h1 (by rw [M.α_invol]; exact h2.trans (pd.hp_a (succK i)).symm)
      exact heq ▸ hcr.1
  have hqi_in_Tb : M.faceOf (pd.qMid i) ∈ T_b.faces := by
    obtain ⟨r, hr⟩ := T_b.edge_on_bdry (by simp) (by simp) hxb.symm
    have hcr := (T_b.hcross (T_b.cyc r)).mpr ⟨r, rfl⟩
    have hα_out : M.faceOf (M.α (pd.qMid i)) ∉ T_b.faces :=
      fun hm => ((pd.hSec_cross i (pd.qMid i)).mpr (Or.inr (Or.inl rfl))).2 (hTb_sub hm)
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq := hS.2 (T_b.cyc r) (M.α (pd.qMid i)) (h1.trans (pd.hqMid_t i).symm) (by rw [M.α_invol]; exact h2.trans (pd.hqMid_s i).symm)
      exact (hα_out (heq ▸ hcr.1)).elim
    · have heq := hS.2 (T_b.cyc r) (pd.qMid i) (h1.trans (pd.hqMid_s i).symm) (h2.trans (pd.hqMid_t i).symm)
      exact heq ▸ hcr.1
  have hqs_in_Tb : M.faceOf (M.α (pd.qMid (succK i))) ∈ T_b.faces := by
    obtain ⟨r, hr⟩ := T_b.edge_on_bdry (by simp) (by simp) hyb.symm
    have hcr := (T_b.hcross (T_b.cyc r)).mpr ⟨r, rfl⟩
    have hα_out : M.faceOf (pd.qMid (succK i)) ∉ T_b.faces := fun hm => by
      have h := ((pd.hSec_cross i (M.α (pd.qMid (succK i)))).mpr (Or.inr (Or.inr (Or.inl rfl)))).2
      rw [M.α_invol] at h; exact h (hTb_sub hm)
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq := hS.2 (T_b.cyc r) (M.α (pd.qMid (succK i))) (h1.trans (pd.hqMid_t (succK i)).symm)
        (by rw [M.α_invol]; exact h2.trans (pd.hqMid_s (succK i)).symm)
      exact heq ▸ hcr.1
    · have heq := hS.2 (T_b.cyc r) (pd.qMid (succK i)) (h1.trans (pd.hqMid_s (succK i)).symm)
        (h2.trans (pd.hqMid_t (succK i)).symm)
      exact (hα_out (heq ▸ hcr.1)).elim
  have hunion_f : T_a.faces ∪ T_b.faces = pd.Sec i := by
    have hdiff_empty : pd.Sec i \ (T_a.faces ∪ T_b.faces) = ∅ := by
      have htriv := face_set_trivial_of_dart_cut_le_two M hconn hS (pd.Sec i \ (T_a.faces ∪ T_b.faces)) d_xy d_xy fun d hd hα => by
        rcases Finset.mem_sdiff.mp hd with ⟨hdS, hdN⟩
        by_cases hαS : M.faceOf (M.α d) ∈ pd.Sec i
        · have hαU : M.faceOf (M.α d) ∈ T_a.faces ∪ T_b.faces := by
            by_contra hnot; exact hα (Finset.mem_sdiff.mpr ⟨hαS, hnot⟩)
          rcases Finset.mem_union.mp hαU with hαa | hαb
          · have hda : M.faceOf d ∉ T_a.faces := fun h => hdN (Finset.mem_union_left _ h)
            obtain ⟨r, hr⟩ := (T_a.hcross (M.α d)).mp ⟨hαa, by rwa [M.α_invol]⟩
            have hend := T_a.bdry_endpoints r; rw [← hr] at hend
            have h1 := hend.1; have h2 := hend.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
            · exact (hend.2.2 (h1.trans h2.symm)).elim
            · have heq := hS.2 (M.α d) (pd.p i) (h1.trans (pd.hp_a i).symm) h2
              have : M.faceOf d ∉ pd.Sec i := by rw [← M.α_invol d, heq]; exact ((pd.hSec_cross i _).mpr (Or.inl rfl)).2
              exact (this hdS).elim
            · have heq := hS.2 (M.α d) (pd.p (succK i)) (h1.trans (pd.hp_a (succK i)).symm) h2
              have hd' : d = M.α (pd.p (succK i)) := by rw [← heq, M.α_invol]
              exact (hda (hd' ▸ hps_in_Ta)).elim
            · have heq := hS.2 d (pd.p i) (by rw [← M.α_invol d]; exact h2.trans (pd.hp_a i).symm) h1
              exact (hda (heq ▸ hpi_in_Ta)).elim
            · exact (hend.2.2 (h1.trans h2.symm)).elim
            · have heq := hS.2 (M.α d) d_xy (h1.trans hdx.symm) (h2.trans hdy.symm)
              exact Or.inr (Or.inl (by rw [← heq, M.α_invol]))
            · have heq := hS.2 d (pd.p (succK i)) (by rw [← M.α_invol d]; exact h2.trans (pd.hp_a (succK i)).symm) h1
              have hnot := ((pd.hSec_cross i (M.α (pd.p (succK i)))).mpr (Or.inr (Or.inr (Or.inr rfl)))).2
              rw [M.α_invol] at hnot; exact (hnot (heq ▸ hdS)).elim
            · have heq := hS.2 d d_xy (by rw [← M.α_invol d]; exact h2.trans hdx.symm) (h1.trans hdy.symm)
              exact Or.inl heq
            · exact (hend.2.2 (h1.trans h2.symm)).elim
          · have hdb : M.faceOf d ∉ T_b.faces := fun h => hdN (Finset.mem_union_right _ h)
            obtain ⟨r, hr⟩ := (T_b.hcross (M.α d)).mp ⟨hαb, by rwa [M.α_invol]⟩
            have hend := T_b.bdry_endpoints r; rw [← hr] at hend
            have h1 := hend.1; have h2 := hend.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
            · exact (hend.2.2 (h1.trans h2.symm)).elim
            · have heq := hS.2 d (pd.qMid i) (by rw [← M.α_invol d]; exact h2.trans (pd.hqMid_s i).symm) (h1.trans (pd.hqMid_t i).symm)
              exact (hdb (heq ▸ hqi_in_Tb)).elim
            · have heq := hS.2 (M.α d) (M.α (pd.qMid (succK i))) (h1.trans (pd.hqMid_t (succK i)).symm)
                (by rw [M.α_invol (pd.qMid _)]; exact h2.trans (pd.hqMid_s (succK i)).symm)
              have hd' : d = pd.qMid (succK i) := M.α.injective heq
              have hnot := ((pd.hSec_cross i (M.α (pd.qMid (succK i)))).mpr (Or.inr (Or.inr (Or.inl rfl)))).2
              rw [M.α_invol] at hnot; exact (hnot (hd' ▸ hdS)).elim
            · have heq := hS.2 (M.α d) (pd.qMid i) (h1.trans (pd.hqMid_s i).symm) (h2.trans (pd.hqMid_t i).symm)
              have hd' : d = M.α (pd.qMid i) := by rw [← heq, M.α_invol]
              exact (((pd.hSec_cross i (pd.qMid i)).mpr (Or.inr (Or.inl rfl))).2 (hd' ▸ hdS)).elim
            · exact (hend.2.2 (h1.trans h2.symm)).elim
            · have heq := hS.2 (M.α d) d_xy (h1.trans hdx.symm) (h2.trans hdy.symm)
              exact Or.inr (Or.inl (by rw [← heq, M.α_invol]))
            · have heq := hS.2 d (M.α (pd.qMid (succK i))) (by rw [← M.α_invol d]; exact h2.trans (pd.hqMid_t (succK i)).symm)
                (by rw [M.α_invol]; exact h1.trans (pd.hqMid_s (succK i)).symm)
              exact (hdb (heq ▸ hqs_in_Tb)).elim
            · have heq := hS.2 d d_xy (by rw [← M.α_invol d]; exact h2.trans hdx.symm) (h1.trans hdy.symm)
              exact Or.inl heq
            · exact (hend.2.2 (h1.trans h2.symm)).elim
        · rcases (pd.hSec_cross i d).mp ⟨hdS, hαS⟩ with rfl | rfl | rfl | rfl
          · exact (hdN (Finset.mem_union_left _ hpi_in_Ta)).elim
          · exact (hdN (Finset.mem_union_right _ hqi_in_Tb)).elim
          · exact (hdN (Finset.mem_union_right _ hqs_in_Tb)).elim
          · exact (hdN (Finset.mem_union_left _ hps_in_Ta)).elim
      rcases htriv with hem | huniv
      · exact hem
      · exfalso; obtain ⟨f, hf⟩ := T_a.hne
        exact (Finset.mem_sdiff.mp (huniv.symm ▸ Finset.mem_univ f)).2 (Finset.mem_union_left _ hf)
    refine Finset.Subset.antisymm (Finset.union_subset hTa_sub hTb_sub) fun f hf => ?_
    by_contra hnf
    exact Finset.notMem_empty f (hdiff_empty ▸ Finset.mem_sdiff.mpr ⟨hf, hnf⟩)
  -- 5. Interior vertex partition of `secVerts pd i`:
  have hTa_int : T_a.intVerts ⊆ secVerts pd i := fun w hw => by
    have hnot : w ∉ ({a, b} : Finset M.Vertex) ∪ U := fun hm => by
      obtain ⟨f, hinc, hfn⟩ := exists_face_not_mem_Sec_of_bdry pd i w hm
      exact hfn (hTa_sub (T_a.mem_intVerts_all_faces hw hinc))
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot.1.1, hnot.1.2, hnot.2,
      fun d hd => (pd.hfaceSec_iff _ i).mp (hTa_sub (T_a.mem_intVerts_all_faces hw ⟨d, hd, rfl⟩))⟩
  have hTb_int : T_b.intVerts ⊆ secVerts pd i := fun w hw => by
    have hnot : w ∉ ({a, b} : Finset M.Vertex) ∪ U := fun hm => by
      obtain ⟨f, hinc, hfn⟩ := exists_face_not_mem_Sec_of_bdry pd i w hm
      exact hfn (hTb_sub (T_b.mem_intVerts_all_faces hw hinc))
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot.1.1, hnot.1.2, hnot.2,
      fun d hd => (pd.hfaceSec_iff _ i).mp (hTb_sub (T_b.mem_intVerts_all_faces hw ⟨d, hd, rfl⟩))⟩
  have hdisj_v : Disjoint T_a.intVerts T_b.intVerts := Finset.disjoint_left.mpr fun w hwa hwb => by
    obtain ⟨d, hd⟩ := orbitOf_surjective M.σ w
    exact Finset.disjoint_left.mp hdisj_f
      (T_a.mem_intVerts_all_faces hwa ⟨d, hd, rfl⟩) (T_b.mem_intVerts_all_faces hwb ⟨d, hd, rfl⟩)
  have hunion_v : T_a.intVerts ∪ T_b.intVerts = secVerts pd i := by
    refine Finset.Subset.antisymm (Finset.union_subset hTa_int hTb_int) fun w hw => ?_
    have hws := Finset.mem_filter.mp hw
    obtain ⟨d, hd⟩ := orbitOf_surjective M.σ w
    have hf_in : M.faceOf d ∈ T_a.faces ∪ T_b.faces := hunion_f.symm ▸ (pd.hfaceSec_iff _ i).mpr (hws.2.2.2.2 d hd)
    have hw_na : w ∉ ({a, x, y} : Finset M.Vertex) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hws.2.1, fun h => hws.2.2.2.1 (h ▸ pd.hp_tgt i), fun h => hws.2.2.2.1 (h ▸ pd.hp_tgt (succK i))⟩
    have hw_nb : w ∉ ({b, x, y} : Finset M.Vertex) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hws.2.2.1, fun h => hws.2.2.2.1 (h ▸ pd.hp_tgt i), fun h => hws.2.2.2.1 (h ▸ pd.hp_tgt (succK i))⟩
    rcases Finset.mem_union.mp hf_in with hfa | hfb
    · exact Finset.mem_union_left _ ((T_a.mem_intVerts_iff w).mpr ⟨hw_na, M.faceOf d, ⟨d, hd, rfl⟩, hfa⟩)
    · exact Finset.mem_union_right _ ((T_b.mem_intVerts_iff w).mpr ⟨hw_nb, M.faceOf d, ⟨d, hd, rfl⟩, hfb⟩)
  exact ⟨T_a, T_b, hTa_b, hTb_a, hTa_sub, hTb_sub, hdisj_f, hunion_f, hTa_int, hTb_int, hdisj_v, hunion_v⟩

/-- Helper: `secDigraph` is a subdigraph of `M.toDigraph hS`. -/
private lemma secDigraph_le_toDigraph {M : OrientedCombMap D} (hS : M.IsSimpleMap)
    {a b c : M.Vertex} {U : Finset M.Vertex}
    (pd : TwoPoleSectorData M a b c U) (i : Fin pd.k) {u v : M.Vertex}
    (h : (secDigraph hS pd i).adj u v) : (M.toDigraph hS).adj u v := by
  obtain ⟨e, hs, ht, _⟩ := h; exact ⟨e, hs, ht⟩

/-- Helper: an oriented 2-edge tree `{a, b, x}` (`¬ undirAdj a b`) is always acyclic! -/
private lemma isAcyclic_two_edge_tree {V : Type*} [DecidableEq V]
    (D : HoleRotation.Digraph V) (hnd : ∀ u v : V, D.adj u v → ¬ D.adj v u)
    {a b x : V} (hno_ab : ¬ D.undirAdj a b) :
    D.IsAcyclic ({a, b, x} : Finset V) := by
  intro v₀ htr
  obtain ⟨L, f, hL_pos, hf0, hfL, hstep⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
  let fp : ℕ → V := fun n => f (n % L)
  have hfp_step : ∀ n : ℕ, D.stepIn ({a, b, x} : Finset V) (fp n) (fp (n + 1)) := by
    intro n
    have hlt : n % L < L := Nat.mod_lt n hL_pos
    by_cases hlast : n % L + 1 < L
    · have hmod : (n + 1) % L = n % L + 1 := by
        conv_lhs => rw [← Nat.div_add_mod n L]
        rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
      simpa [fp, hmod] using hstep (n % L) hlt
    · have hlast' : n % L + 1 = L := by omega
      have hmod : (n + 1) % L = 0 := by
        have hdm := Nat.div_add_mod n L
        have hmul : n + 1 = L * (n / L + 1) := by rw [mul_add, mul_one]; omega
        rw [hmul, Nat.mul_mod_right]
      have hs := hstep (n % L) hlt
      rw [hlast', hfL, ← hf0] at hs; simpa [fp, hmod] using hs
  -- Every arc inside `{a, b, x}` has one endpoint equal to `x` and the other in `{a, b}`!
  have halternate : ∀ n : ℕ, (fp n = x → fp (n + 1) ≠ x) ∧ (fp n ≠ x → fp (n + 1) = x) := by
    intro n
    have hs := hfp_step n
    have h1 := hs.1; have h2 := hs.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    refine ⟨fun hnx hnx1 => D.loopless x (by have h := hs.2.2; rwa [hnx, hnx1] at h), fun hnx => ?_⟩
    rcases h1 with h1 | h1 | h1
    · rcases h2 with h2 | h2 | h2
      · exact (D.loopless a (by have h := hs.2.2; rwa [h1, h2] at h)).elim
      · exact (hno_ab (Or.inl (by have h := hs.2.2; rwa [h1, h2] at h))).elim
      · exact h2
    · rcases h2 with h2 | h2 | h2
      · exact (hno_ab (Or.inr (by have h := hs.2.2; rwa [h1, h2] at h))).elim
      · exact (D.loopless b (by have h := hs.2.2; rwa [h1, h2] at h)).elim
      · exact h2
    · exact (hnx h1).elim
  -- Every `fp n = x` step lands in `{a, b}` and returns to `x`, impossible since `L` can't avoid returning to a neighbor?
  -- Wait: if `fp n = a`, then `fp (n + 1) = x`, AND `fp (n + L - 1) = x`!
  -- Actually `x` has `fp n = x` for at least one `n ∈ {0, 1}`, say `n0`. Then `fp (n0 + 1) ∈ {a, b}`,
  -- `fp (n0 + 2) = x`, and wait: `a → x → b → x → a` is NOT a cycle unless BOTH `a → x` AND `x → a`?
  -- Wait: `x → b → x` gives `D.adj x b ∧ D.adj b x` (`hnd`!), contradiction!!
  have hhit_x : ∃ n : ℕ, fp n = x := by
    by_cases h0 : fp 0 = x; exact ⟨0, h0⟩; exact ⟨1, (halternate 0).2 h0⟩
  obtain ⟨n0, hn0⟩ := hhit_x
  have h1 := (halternate n0).1 hn0
  have h2 := (halternate (n0 + 1)).2 h1
  exact hnd x (fp (n0 + 1)) (hn0 ▸ (hfp_step n0).2.2) (h2 ▸ (hfp_step (n0 + 1)).2.2)

/-- **Colorer 1 — Middle Strip (Normal Mode):**
For any sector `i` whose boundary avoids `c`, choosing `B_i ∉ {labO (vp i), labO (vp (succK i))}`
gives an acyclic 2-coloring on `secBdry pd i ∪ secVerts pd i` with `a, b` Blue, `vp i, vp (succK i)`
Red, ZERO Blue `a ↔ b` paths, and Red boundary reachability equal to direct `secDigraph` edges! -/
private lemma middle_strip_normal_coloring (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    {a b c : M.Vertex} {U : Finset M.Vertex} (haU : a ∉ U) (hbU : b ∉ U)
    (hU_def : ∀ v : M.Vertex, v ∈ U ↔
      (M.toDigraph hS).undirAdj a v ∧ (M.toDigraph hS).undirAdj b v)
    (hno_ab : ¬ (M.toDigraph hS).undirAdj a b)
    (pd : TwoPoleSectorData M a b c U) (i : Fin pd.k)
    (hxc : M.vertOf (M.α (pd.p i)) ≠ c)
    (hyc : M.vertOf (M.α (pd.p (finSucc pd.hkpos i))) ≠ c)
    (hcU : c ∈ U)
    (labO : M.Vertex → ZMod 3)
    (hlabO : IsCyclicLabeling M.src M.tgt {v | v ∉ ({a, c, b} : Finset M.Vertex)} labO) :
    let Di := secDigraph hS pd i
    let x := M.vertOf (M.α (pd.p i))
    let y := M.vertOf (M.α (pd.p (finSucc pd.hkpos i)))
    let S_sec := secBdry pd i ∪ secVerts pd i
    ∃ col : M.Vertex → Fin 2,
      col a = 1 ∧ col b = 1 ∧ col x = 0 ∧ col y = 0 ∧
      Di.IsAcyclicColoringOn S_sec 2 col ∧
      (¬ Relation.TransGen (Di.stepIn (S_sec.filter fun v => col v = 1)) a b ∧
       ¬ Relation.TransGen (Di.stepIn (S_sec.filter fun v => col v = 1)) b a) ∧
      (∀ u ∈ ({x, y} : Finset M.Vertex), ∀ v ∈ ({x, y} : Finset M.Vertex),
        Relation.TransGen (Di.stepIn (S_sec.filter fun v => col v = 0)) u v → Di.adj u v) := by
  intro Di x y S_sec
  let G := M.toDigraph hS
  have hnd := M.toDigraph_isOriented hS
  have hlabG : IsCyclicLabelingDigraph G {v | v ∉ ({a, c, b} : Finset M.Vertex)} labO :=
    (isCyclicLabeling_iff_digraph M hS _ labO).mp hlabO
  have hxa : x ≠ a := fun h => haU (h ▸ pd.hp_tgt i)
  have hxb : x ≠ b := fun h => hbU (h ▸ pd.hp_tgt i)
  have hya : y ≠ a := fun h => haU (h ▸ pd.hp_tgt (finSucc pd.hkpos i))
  have hyb : y ≠ b := fun h => hbU (h ▸ pd.hp_tgt (finSucc pd.hkpos i))
  obtain ⟨Bi, hBi_x, hBi_y⟩ := exists_zmod3_avoiding_two (labO x) (labO y)
  let col : M.Vertex → Fin 2 := fun v =>
    if v = a ∨ v = b then 1 else if labO v = Bi then 1 else 0
  have hca : col a = 1 := by simp [col]
  have hcb : col b = 1 := by simp [col]
  have hcx : col x = 0 := by simp [col, hxa, hxb, hBi_x.symm]
  have hcy : col y = 0 := by simp [col, hya, hyb, hBi_y.symm]
  have hnot_acb : ∀ v ∈ S_sec, v ≠ a → v ≠ b → v ∉ ({a, c, b} : Finset M.Vertex) := by
    intro v hv hva hvb hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hva rfl
    · rcases Finset.mem_union.mp hv with hb | hs
      · simp only [secBdry, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with h | h | h | h
        · exact hva h
        · exact hvb h
        · exact hxc h.symm
        · exact hyc h.symm
      · exact (Finset.mem_filter.mp hs).2.2.2.1 hcU
    · exact hvb rfl
  -- **Red (`col = 0`)**: all labels `≠ Bi`, so every step goes `Bi + 1 → Bi + 2` (max path length 1)!
  let Red := S_sec.filter fun v => col v = 0
  have hRed_prop : ∀ v ∈ Red, v ≠ a ∧ v ≠ b ∧ labO v ≠ Bi := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨_, hc0⟩
    have hva : v ≠ a := fun h => by rw [h, hca] at hc0; exact absurd hc0 (by decide)
    have hvb : v ≠ b := fun h => by rw [h, hcb] at hc0; exact absurd hc0 (by decide)
    have hlb : labO v ≠ Bi := fun h => by simp only [col, hva, hvb, or_self, ↓reduceIte, h] at hc0; exact absurd hc0 (by decide)
    exact ⟨hva, hvb, hlb⟩
  have hRed_step : ∀ u v : M.Vertex, Di.stepIn Red u v → labO u = Bi + 1 ∧ labO v = Bi + 2 := by
    rintro u v ⟨hu, hv, hadj⟩
    have hpu := hRed_prop u hu; have hpv := hRed_prop v hv
    have hinc := hlabG u v (hnot_acb u (Finset.mem_filter.mp hu).1 hpu.1 hpu.2.1)
      (hnot_acb v (Finset.mem_filter.mp hv).1 hpv.1 hpv.2.1) (secDigraph_le_toDigraph hS pd i hadj)
    rcases zmod3_consecutive_hits Bi (labO u) with h | h | h
    · exact (hpu.2.2 h.symm).elim
    · refine ⟨h.symm, ?_⟩; rw [hinc, ← h]; ring
    · exfalso; apply hpv.2.2; rw [hinc, ← h]; rcases zmod3_cases Bi with rfl | rfl | rfl <;> decide
  have hRed_no2 : ∀ u v w : M.Vertex, Di.stepIn Red u v → Di.stepIn Red v w → False := fun u v w h1 h2 => by
    have := (hRed_step u v h1).2.symm.trans (hRed_step v w h2).1
    rcases zmod3_cases Bi with rfl | rfl | rfl <;> exact absurd this (by decide)
  have hRed_single : ∀ u v : M.Vertex, Relation.TransGen (Di.stepIn Red) u v → Di.stepIn Red u v := by
    intro u v htr
    induction htr with
    | single h => exact h
    | tail _ h ih => exact (hRed_no2 _ _ _ ih h).elim
  have hRed_ac : Di.IsAcyclic Red := fun v hcyc => Di.loopless v (hRed_single v v hcyc).2.2
  -- **Blue (`col = 1`)**: `{a, b}` independent, `W_B ⊆ secVerts pd i` independent, no `v ∈ W_B` touches both `a, b`!
  let Blue := S_sec.filter fun v => col v = 1
  have hBlue_WB : ∀ v ∈ Blue, v ≠ a → v ≠ b → v ∈ secVerts pd i ∧ labO v = Bi := by
    intro v hv hva hvb
    rcases Finset.mem_filter.mp hv with ⟨hvS, hc1⟩
    have hv_sec : v ∈ secVerts pd i := by
      rcases Finset.mem_union.mp hvS with hb | hs
      · simp only [secBdry, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with h | h | h | h
        · exact (hva h).elim
        · exact (hvb h).elim
        · rw [h, hcx] at hc1; exact absurd hc1 (by decide)
        · rw [h, hcy] at hc1; exact absurd hc1 (by decide)
      · exact hs
    have hlb : labO v = Bi := by
      by_contra hne
      simp only [col, hva, hvb, or_self, ↓reduceIte, hne] at hc1; exact absurd hc1 (by decide)
    exact ⟨hv_sec, hlb⟩
  have hBlue_inv : ∀ p q : M.Vertex, Relation.TransGen (Di.stepIn Blue) p q →
      (p = a → q ∈ secVerts pd i ∧ labO q = Bi ∧ G.adj a q) ∧
      (p = b → q ∈ secVerts pd i ∧ labO q = Bi ∧ G.adj b q) := by
    intro p q htr
    induction htr with
    | @single q h =>
      have hadj := secDigraph_le_toDigraph hS pd i h.2.2
      refine ⟨fun hpa => ?_, fun hpb => ?_⟩
      · subst hpa
        have hqa : q ≠ p := fun he => G.loopless p (he ▸ hadj)
        have hqb : q ≠ b := fun he => hno_ab (Or.inl (he ▸ hadj))
        have hw := hBlue_WB q h.2.1 hqa hqb
        exact ⟨hw.1, hw.2, hadj⟩
      · subst hpb
        have hqa : q ≠ a := fun he => hno_ab (Or.inr (he ▸ hadj))
        have hqb : q ≠ p := fun he => G.loopless p (he ▸ hadj)
        have hw := hBlue_WB q h.2.1 hqa hqb
        exact ⟨hw.1, hw.2, hadj⟩
    | @tail r q _ hrq ih =>
      have hadj := secDigraph_le_toDigraph hS pd i hrq.2.2
      refine ⟨fun hpa => ?_, fun hpb => ?_⟩
      · exfalso
        obtain ⟨hr_sec, hrl, har⟩ := ih.1 hpa
        have hrs := (Finset.mem_filter.mp hr_sec).2
        have hqa : q ≠ a := fun h => hnd a r har (h ▸ hadj)
        have hqb : q ≠ b := fun h => hrs.2.2.1 ((hU_def r).mpr ⟨Or.inl har, Or.inr (h ▸ hadj)⟩)
        have hqw := hBlue_WB q hrq.2.1 hqa hqb
        have hqs := (Finset.mem_filter.mp hqw.1).2
        have hinc := hlabG r q (hnot_acb r (Finset.mem_union_right _ hr_sec) hrs.1 hrs.2.1)
          (hnot_acb q (Finset.mem_union_right _ hqw.1) hqs.1 hqs.2.1) hadj
        rw [hrl, hqw.2] at hinc; exact zmod3_ne_add_one Bi hinc
      · exfalso
        obtain ⟨hr_sec, hrl, hbr⟩ := ih.2 hpb
        have hrs := (Finset.mem_filter.mp hr_sec).2
        have hqa : q ≠ a := fun h => hrs.2.2.1 ((hU_def r).mpr ⟨Or.inr (h ▸ hadj), Or.inl hbr⟩)
        have hqb : q ≠ b := fun h => hnd b r hbr (h ▸ hadj)
        have hqw := hBlue_WB q hrq.2.1 hqa hqb
        have hqs := (Finset.mem_filter.mp hqw.1).2
        have hinc := hlabG r q (hnot_acb r (Finset.mem_union_right _ hr_sec) hrs.1 hrs.2.1)
          (hnot_acb q (Finset.mem_union_right _ hqw.1) hqs.1 hqs.2.1) hadj
        rw [hrl, hqw.2] at hinc; exact zmod3_ne_add_one Bi hinc
  have hBlue_ac : Di.IsAcyclic Blue := by
    intro v hcyc
    by_cases hva : v = a
    · exact (Finset.mem_filter.mp ((hBlue_inv v v hcyc).1 hva).1).2.1 hva
    · by_cases hvb : v = b
      · exact (Finset.mem_filter.mp ((hBlue_inv v v hcyc).2 hvb).1).2.2.1 hvb
      · obtain ⟨L, f, hL_pos, hf0, hfL, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp hcyc
        have hv_wb := hBlue_WB v (hf0 ▸ (hst 0 hL_pos).1) hva hvb
        have hvs := (Finset.mem_filter.mp hv_wb.1).2
        have hf1_ab : f 1 = a ∨ f 1 = b := by
          by_contra hnot; push Not at hnot
          have hf1_wb := hBlue_WB (f 1) (hst 0 hL_pos).2.1 hnot.1 hnot.2
          have hf1s := (Finset.mem_filter.mp hf1_wb.1).2
          have hinc := hlabG v (f 1) (hnot_acb v (Finset.mem_union_right _ hv_wb.1) hvs.1 hvs.2.1)
            (hnot_acb (f 1) (Finset.mem_union_right _ hf1_wb.1) hf1s.1 hf1s.2.1)
            (secDigraph_le_toDigraph hS pd i (hf0 ▸ (hst 0 hL_pos).2.2))
          rw [hv_wb.2, hf1_wb.2] at hinc; exact zmod3_ne_add_one Bi hinc
        have hL_ge2 : 2 ≤ L := by
          by_contra hlt; have hL1 : L = 1 := by omega
          have h10 : f 1 = v := by rw [← hL1, hfL]
          rcases hf1_ab with h | h; exact hva (h10.symm.trans h); exact hvb (h10.symm.trans h)
        have hrest : Relation.TransGen (Di.stepIn Blue) (f 1) v :=
          (HoleRotation.Digraph.transGen_iff_exists_walk).mpr
            ⟨L - 1, fun t => f (1 + t), by omega, rfl,
              by dsimp only; rw [show 1 + (L - 1) = L by omega]; exact hfL,
              fun t ht => by simpa [Nat.add_assoc] using hst (1 + t) (by omega)⟩
        have hadj0 := secDigraph_le_toDigraph hS pd i (hf0 ▸ (hst 0 hL_pos).2.2)
        rcases hf1_ab with hf1a | hf1b
        · exact hnd v a (hf1a ▸ hadj0) ((hBlue_inv (f 1) v hrest).1 hf1a).2.2
        · exact hnd v b (hf1b ▸ hadj0) ((hBlue_inv (f 1) v hrest).2 hf1b).2.2
  refine ⟨col, hca, hcb, hcx, hcy, fun k => ?_,
    ⟨fun h => (Finset.mem_filter.mp ((hBlue_inv a b h).1 rfl).1).2.2.1 rfl,
     fun h => (Finset.mem_filter.mp ((hBlue_inv b a h).2 rfl).1).2.1 rfl⟩,
    fun u _ v _ htr => (hRed_single u v htr).2.2⟩
  rcases k with ⟨kv, hkv⟩; interval_cases kv
  · exact hRed_ac
  · exact hBlue_ac

/-- **Colorer 2 — Middle Strip (Blue-Switch Mode on `x = vp i`):**
When `vp i ≠ c`, `vp (succK i) ≠ c`, and `labO (vp i) ≠ labO (vp (succK i))`, setting
`B_i := labO (vp i)` colors `a, b, vp i` Blue (`1`) and `vp (succK i)` Red (`0`), keeping both
colors acyclic AND forcing every Blue boundary path in `secDigraph pd i` to lie inside the
2-edge tree `{a, b, vp i}`! -/
private lemma middle_strip_blue_switch_coloring (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    {a b c : M.Vertex} {U : Finset M.Vertex} (haU : a ∉ U) (hbU : b ∉ U)
    (hU_def : ∀ v : M.Vertex, v ∈ U ↔
      (M.toDigraph hS).undirAdj a v ∧ (M.toDigraph hS).undirAdj b v)
    (hno_ab : ¬ (M.toDigraph hS).undirAdj a b)
    (pd : TwoPoleSectorData M a b c U) (i : Fin pd.k)
    (hxc : M.vertOf (M.α (pd.p i)) ≠ c)
    (hyc : M.vertOf (M.α (pd.p (finSucc pd.hkpos i))) ≠ c)
    (hcU : c ∈ U)
    (labO : M.Vertex → ZMod 3)
    (hlabO : IsCyclicLabeling M.src M.tgt {v | v ∉ ({a, c, b} : Finset M.Vertex)} labO)
    (hlab_ne : labO (M.vertOf (M.α (pd.p i))) ≠ labO (M.vertOf (M.α (pd.p (finSucc pd.hkpos i))))) :
    let Di := secDigraph hS pd i
    let x := M.vertOf (M.α (pd.p i))
    let y := M.vertOf (M.α (pd.p (finSucc pd.hkpos i)))
    let S_sec := secBdry pd i ∪ secVerts pd i
    ∃ col : M.Vertex → Fin 2,
      col a = 1 ∧ col b = 1 ∧ col x = 1 ∧ col y = 0 ∧
      Di.IsAcyclicColoringOn S_sec 2 col ∧
      (∀ u ∈ ({a, b, x} : Finset M.Vertex), ∀ v ∈ ({a, b, x} : Finset M.Vertex),
        Relation.TransGen (Di.stepIn (S_sec.filter fun v => col v = 1)) u v →
        Relation.TransGen ((M.toDigraph hS).stepIn ({a, b, x} : Finset M.Vertex)) u v) := by
  intro Di x y S_sec
  let G := M.toDigraph hS
  have hnd := M.toDigraph_isOriented hS
  have hlabG : IsCyclicLabelingDigraph G {v | v ∉ ({a, c, b} : Finset M.Vertex)} labO :=
    (isCyclicLabeling_iff_digraph M hS _ labO).mp hlabO
  have hxa : x ≠ a := fun h => haU (h ▸ pd.hp_tgt i)
  have hxb : x ≠ b := fun h => hbU (h ▸ pd.hp_tgt i)
  have hya : y ≠ a := fun h => haU (h ▸ pd.hp_tgt (finSucc pd.hkpos i))
  have hyb : y ≠ b := fun h => hbU (h ▸ pd.hp_tgt (finSucc pd.hkpos i))
  obtain ⟨Bi, hBi_eq⟩ : ∃ Bi : ZMod 3, Bi = labO x := ⟨labO x, rfl⟩
  let col : M.Vertex → Fin 2 := fun v =>
    if v = a ∨ v = b then 1 else if labO v = Bi then 1 else 0
  have hca : col a = 1 := by simp [col]
  have hcb : col b = 1 := by simp [col]
  have hcx : col x = 1 := by simp [col, hBi_eq]
  have hcy : col y = 0 := by simp [col, hya, hyb, hBi_eq]; exact hlab_ne.symm
  have hnot_acb : ∀ v ∈ S_sec, v ≠ a → v ≠ b → v ∉ ({a, c, b} : Finset M.Vertex) := by
    intro v hv hva hvb hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hva rfl
    · rcases Finset.mem_union.mp hv with hb | hs
      · simp only [secBdry, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with h | h | h | h
        · exact hva h
        · exact hvb h
        · exact hxc h.symm
        · exact hyc h.symm
      · exact (Finset.mem_filter.mp hs).2.2.2.1 hcU
    · exact hvb rfl
  -- **Red (`col = 0`)**: all labels `≠ Bi`, so max path length is 1 -> acyclic!
  let Red := S_sec.filter fun v => col v = 0
  have hRed_prop : ∀ v ∈ Red, v ≠ a ∧ v ≠ b ∧ labO v ≠ Bi := by
    intro v hv; rcases Finset.mem_filter.mp hv with ⟨_, hc0⟩
    have hva : v ≠ a := fun h => by rw [h, hca] at hc0; exact absurd hc0 (by decide)
    have hvb : v ≠ b := fun h => by rw [h, hcb] at hc0; exact absurd hc0 (by decide)
    have hlb : labO v ≠ Bi := fun h => by simp only [col, hva, hvb, or_self, ↓reduceIte, h] at hc0; exact absurd hc0 (by decide)
    exact ⟨hva, hvb, hlb⟩
  have hRed_step : ∀ u v : M.Vertex, Di.stepIn Red u v → labO u = Bi + 1 ∧ labO v = Bi + 2 := by
    rintro u v ⟨hu, hv, hadj⟩
    have hpu := hRed_prop u hu; have hpv := hRed_prop v hv
    have hinc := hlabG u v (hnot_acb u (Finset.mem_filter.mp hu).1 hpu.1 hpu.2.1)
      (hnot_acb v (Finset.mem_filter.mp hv).1 hpv.1 hpv.2.1) (secDigraph_le_toDigraph hS pd i hadj)
    rcases zmod3_consecutive_hits Bi (labO u) with h | h | h
    · exact (hpu.2.2 h.symm).elim
    · refine ⟨h.symm, ?_⟩; rw [hinc, ← h]; ring
    · exfalso; apply hpv.2.2; rw [hinc, ← h]; rcases zmod3_cases Bi with rfl | rfl | rfl <;> decide
  have hRed_ac : Di.IsAcyclic Red := fun v hcyc => by
    have h1 : ∀ u w : M.Vertex, Relation.TransGen (Di.stepIn Red) u w → Di.stepIn Red u w := by
      intro u w htr; induction htr with
      | single h => exact h
      | tail _ h ih =>
        have := (hRed_step _ _ ih).2.symm.trans (hRed_step _ _ h).1
        rcases zmod3_cases Bi with rfl | rfl | rfl <;> exact absurd this (by decide)
    exact Di.loopless v (h1 v v hcyc).2.2
  -- **Blue (`col = 1`)**: NO Blue interior vertex `v ∈ W_B` can have both an incoming AND outgoing Blue edge!
  let Blue := S_sec.filter fun v => col v = 1
  have hBlue_lab : ∀ v ∈ Blue, v ≠ a → v ≠ b → labO v = Bi := by
    intro v hv hva hvb
    rcases Finset.mem_filter.mp hv with ⟨_, hc1⟩
    by_contra hne
    simp only [col, hva, hvb, or_self, ↓reduceIte, hne] at hc1; exact absurd hc1 (by decide)
  have hBlue_not_y : y ∉ Blue := fun hy => by
    have := (Finset.mem_filter.mp hy).2; rw [hcy] at this; exact absurd this (by decide)
  have hBlue_no_mid : ∀ v ∈ Blue, v ∉ ({a, b, x} : Finset M.Vertex) →
      ∀ u ∈ Blue, ∀ w ∈ Blue, Di.adj u v → Di.adj v w → False := by
    intro v hv hvN u hu w hw huv hvw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvN
    have hv_sec : v ∈ secVerts pd i := by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp hv).1 with hb | hs
      · simp only [secBdry, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with h | h | h | h
        · exact (hvN.1 h).elim
        · exact (hvN.2.1 h).elim
        · exact (hvN.2.2 h).elim
        · rw [h] at hv; exact (hBlue_not_y hv).elim
      · exact hs
    have hvs := (Finset.mem_filter.mp hv_sec).2
    have hlv := hBlue_lab v hv hvN.1 hvN.2.1
    have hu_ab : u = a ∨ u = b := by
      by_contra hnot; push Not at hnot
      have hinc := hlabG u v (hnot_acb u (Finset.mem_filter.mp hu).1 hnot.1 hnot.2)
        (hnot_acb v (Finset.mem_filter.mp hv).1 hvN.1 hvN.2.1) (secDigraph_le_toDigraph hS pd i huv)
      rw [hBlue_lab u hu hnot.1 hnot.2, hlv] at hinc; exact zmod3_ne_add_one Bi hinc
    have hw_ab : w = a ∨ w = b := by
      by_contra hnot; push Not at hnot
      have hinc := hlabG v w (hnot_acb v (Finset.mem_filter.mp hv).1 hvN.1 hvN.2.1)
        (hnot_acb w (Finset.mem_filter.mp hw).1 hnot.1 hnot.2) (secDigraph_le_toDigraph hS pd i hvw)
      rw [hlv, hBlue_lab w hw hnot.1 hnot.2] at hinc; exact zmod3_ne_add_one Bi hinc
    have huvG := secDigraph_le_toDigraph hS pd i huv
    have hvwG := secDigraph_le_toDigraph hS pd i hvw
    rcases hu_ab with hua | hub <;> rcases hw_ab with hwa | hwb
    · rw [hua] at huvG; rw [hwa] at hvwG; exact hnd a v huvG hvwG
    · rw [hua] at huvG; rw [hwb] at hvwG; exact hvs.2.2.1 ((hU_def v).mpr ⟨Or.inl huvG, Or.inr hvwG⟩)
    · rw [hub] at huvG; rw [hwa] at hvwG; exact hvs.2.2.1 ((hU_def v).mpr ⟨Or.inr hvwG, Or.inl huvG⟩)
    · rw [hub] at huvG; rw [hwb] at hvwG; exact hnd b v huvG hvwG
  have htree_ac : G.IsAcyclic ({a, b, x} : Finset M.Vertex) := isAcyclic_two_edge_tree G hnd hno_ab
  have hBlue_ac : Di.IsAcyclic Blue := by
    intro v₀ hcyc
    obtain ⟨L, f, hL_pos, hf0, hfL, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp hcyc
    have hall_abx : ∀ t < L, f t ∈ ({a, b, x} : Finset M.Vertex) := by
      intro t ht; by_contra hnot
      by_cases ht0 : t = 0
      · subst ht0
        have hp := hst (L - 1) (by omega)
        rw [show L - 1 + 1 = L by omega, hfL, ← hf0] at hp
        exact hBlue_no_mid (f 0) (hst 0 hL_pos).1 hnot (f (L - 1)) hp.1 (f 1) (hst 0 hL_pos).2.1 hp.2.2 (hst 0 hL_pos).2.2
      · have hp := hst (t - 1) (by omega); rw [show t - 1 + 1 = t by omega] at hp
        exact hBlue_no_mid (f t) (hst t ht).1 hnot (f (t - 1)) hp.1 (f (t + 1)) (hst t ht).2.1 hp.2.2 (hst t ht).2.2
    refine htree_ac v₀ ((HoleRotation.Digraph.transGen_iff_exists_walk).mpr ⟨L, f, hL_pos, hf0, hfL, fun t ht => ?_⟩)
    refine ⟨hall_abx t ht, ?_, secDigraph_le_toDigraph hS pd i (hst t ht).2.2⟩
    by_cases hl : t + 1 < L
    · exact hall_abx (t + 1) hl
    · rw [show t + 1 = L by omega, hfL, ← hf0]; exact hall_abx 0 hL_pos
  refine ⟨col, hca, hcb, hcx, hcy, fun k => ?_, fun u hu v hv htr => ?_⟩
  · rcases k with ⟨kv, hkv⟩; interval_cases kv
    · exact hRed_ac
    · exact hBlue_ac
  · obtain ⟨L, f, hL_pos, hf0, hfL, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
    have hall : ∀ t ≤ L, f t ∈ ({a, b, x} : Finset M.Vertex) := by
      intro t ht
      by_cases ht0 : t = 0; · subst ht0; exact hf0.symm ▸ hu
      · by_cases htL : t = L; · subst htL; exact hfL.symm ▸ hv
        · by_contra hnot
          have hp := hst (t - 1) (by omega); rw [show t - 1 + 1 = t by omega] at hp
          exact hBlue_no_mid (f t) (hst t (by omega)).1 hnot (f (t - 1)) hp.1 (f (t + 1))
            (hst t (by omega)).2.1 hp.2.2 (hst t (by omega)).2.2
    exact (HoleRotation.Digraph.transGen_iff_exists_walk).mpr
      ⟨L, f, hL_pos, hf0, hfL, fun t ht =>
        ⟨hall t (by omega), hall (t + 1) (by omega), secDigraph_le_toDigraph hS pd i (hst t ht).2.2⟩⟩

/-- **Colorer 3A — Diagonal End Disk (Normal Mode: `a, b` Blue, `vp i, vp (succK i)` Red):**
Splits `Sec i` along its diagonal into `T_a` and `T_b`, solves both via Theorem 6, giving ZERO
Blue `a ↔ b` paths and Red boundary reachability agreeing with the diagonal edge! -/
private lemma diag_endDisk_normal_coloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a b c : M.Vertex} (hab : a ≠ b) {U : Finset M.Vertex} (haU : a ∉ U) (hbU : b ∉ U) (hcU : c ∈ U)
    (hno_ab : ¬ (M.toDigraph hS).undirAdj a b)
    (pd : TwoPoleSectorData M a b c U) (i : Fin pd.k) (hdiag : hasDiag pd i)
    (labO : M.Vertex → ZMod 3)
    (hlabO : IsCyclicLabeling M.src M.tgt {v | v ∉ ({a, c, b} : Finset M.Vertex)} labO) :
    let Di := secDigraph hS pd i
    let x := M.vertOf (M.α (pd.p i))
    let y := M.vertOf (M.α (pd.p (finSucc pd.hkpos i)))
    let S_sec := secBdry pd i ∪ secVerts pd i
    ∃ col : M.Vertex → Fin 2,
      col a = 1 ∧ col b = 1 ∧ col x = 0 ∧ col y = 0 ∧
      Di.IsAcyclicColoringOn S_sec 2 col ∧
      (¬ Relation.TransGen (Di.stepIn (S_sec.filter fun v => col v = 1)) a b ∧
       ¬ Relation.TransGen (Di.stepIn (S_sec.filter fun v => col v = 1)) b a) ∧
      (∀ u ∈ ({x, y} : Finset M.Vertex), ∀ v ∈ ({x, y} : Finset M.Vertex),
        Relation.TransGen (Di.stepIn (S_sec.filter fun v => col v = 0)) u v → Di.adj u v) := by
  intro Di x y S_sec
  let G := M.toDigraph hS
  obtain ⟨T_a, T_b, hTa_b, hTb_a, _, _, _, _, hTa_int, hTb_int, hdisj_v, hunion_v⟩ :=
    quadSector_diagonal_split M hconn hP hS hab haU hbU pd i hdiag
  have hxy_adj : Di.undirAdj x y := (hasDiag_iff_secDigraph_undirAdj hS haU hbU pd i).mp hdiag
  have hsec_not_acb : ∀ v ∈ secVerts pd i, v ∉ ({a, c, b} : Finset M.Vertex) := by
    intro v hv hm; have hs := (Finset.mem_filter.mp hv).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact hs.1 rfl
    · exact hs.2.2.1 hcU
    · exact hs.2.1 rfl
  -- Solve `T_a` with `(x, y)` color `0` (Red) and `a` color `1` (Blue), and `T_b` with `(x, y)` color `0` and `b` color `1`!
  let T_a' := T_a.perm T_a.hbc T_a.hca T_a.hab (by ext v; simp; tauto)
  let T_b' := T_b.perm T_b.hbc T_b.hca T_b.hab (by ext v; simp; tauto)
  obtain ⟨ca0, hca0x, hca0y, hca0a, haca0, _⟩ := rooted_triDisk_nonconstant_two_dicoloring M hconn hP hS
    T_a'.intVerts.card T_a' T_a'.intVerts le_rfl (Finset.Subset.refl _) labO
    (fun e hs ht => by
      rw [T_a.perm_intVerts] at hs ht
      exact hlabO e (hsec_not_acb _ (hTa_int hs)) (hsec_not_acb _ (hTa_int ht)))
  obtain ⟨cb0, hcb0x, hcb0y, hcb0b, hacb0, _⟩ := rooted_triDisk_nonconstant_two_dicoloring M hconn hP hS
    T_b'.intVerts.card T_b' T_b'.intVerts le_rfl (Finset.Subset.refl _) labO
    (fun e hs ht => by
      rw [T_b.perm_intVerts] at hs ht
      exact hlabO e (hsec_not_acb _ (hTb_int hs)) (hsec_not_acb _ (hTb_int ht)))
  change ca0 x = 1 at hca0x; change ca0 y = 1 at hca0y
  change cb0 x = 1 at hcb0x; change cb0 y = 1 at hcb0y
  let col_a : M.Vertex → Fin 2 := fun v => 1 - ca0 v
  let col_b : M.Vertex → Fin 2 := fun v => 1 - cb0 v
  let S_a : Finset M.Vertex := ({a, x, y} : Finset M.Vertex) ∪ T_a.intVerts
  let S_b : Finset M.Vertex := ({b, x, y} : Finset M.Vertex) ∪ T_b.intVerts
  have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun ⟨n, hn⟩ => by interval_cases n <;> [exact Or.inl rfl; exact Or.inr rfl]
  have haca : G.IsAcyclicColoringOn S_a 2 col_a := fun k => by
    have heq : ({x, y, a} : Finset M.Vertex) ∪ T_a'.intVerts = S_a := by
      rw [T_a.perm_intVerts]; ext v; simp only [S_a, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | h)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h
      · rintro ((rfl | rfl | rfl) | h)
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr h
    rw [← heq]; convert haca0 (1 - k) using 1; ext v; simp only [Finset.mem_filter, col_a]
    rcases hfin2 (ca0 v) with h | h <;> rcases hfin2 k with rfl | rfl <;> simp only [h] <;>
      exact ⟨fun ⟨hm, he⟩ => ⟨hm, by revert he; decide⟩, fun ⟨hm, he⟩ => ⟨hm, by revert he; decide⟩⟩
  have hacb : G.IsAcyclicColoringOn S_b 2 col_b := fun k => by
    have heq : ({x, y, b} : Finset M.Vertex) ∪ T_b'.intVerts = S_b := by
      rw [T_b.perm_intVerts]; ext v; simp only [S_b, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | h)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h
      · rintro ((rfl | rfl | rfl) | h)
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr h
    rw [← heq]; convert hacb0 (1 - k) using 1; ext v; simp only [Finset.mem_filter, col_b]
    rcases hfin2 (cb0 v) with h | h <;> rcases hfin2 k with rfl | rfl <;> simp only [h] <;>
      exact ⟨fun ⟨hm, he⟩ => ⟨hm, by revert he; decide⟩, fun ⟨hm, he⟩ => ⟨hm, by revert he; decide⟩⟩
  have hS_union : S_a ∪ S_b = S_sec := by
    ext v; simp only [S_a, S_b, S_sec, secBdry, ← hunion_v, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (((h | h | h) | h) | ((h | h | h) | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr h)
    · rintro ((h | h | h | h) | (h | h))
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  have hS_inter : ∀ v, v ∈ S_a → v ∈ S_b → v = x ∨ v = y := by
    intro v hva hvb
    rcases Finset.mem_union.mp hva with ha1 | ha2 <;> rcases Finset.mem_union.mp hvb with hb1 | hb2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
      rcases ha1 with rfl | rfl | rfl
      · rcases hb1 with h | h | h
        · exact (hab h).elim
        · exact Or.inl h
        · exact Or.inr h
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha1
      rcases ha1 with rfl | rfl | rfl
      · exact (hTb_a hb2).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb1
      rcases hb1 with rfl | rfl | rfl
      · exact (hTa_b ha2).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact (Finset.disjoint_left.mp hdisj_v ha2 hb2).elim
  have hnocross : ∀ u ∈ S_a, u ∉ S_b → ∀ v ∈ S_b, v ∉ S_a → ¬ G.undirAdj u v := by
    intro u huA huNB v hvB hvNA hadj
    obtain ⟨d, hd1, hd2⟩ := exists_dart_of_undirAdj M hS hadj
    have hu_nb : u ∉ ({b, x, y} : Finset M.Vertex) := fun h => huNB (Finset.mem_union_left _ h)
    have hv_nb : v ∉ ({a, x, y} : Finset M.Vertex) := fun h => hvNA (Finset.mem_union_left _ h)
    rcases Finset.mem_union.mp huA with hua | hui
    · have hu_eq : u = a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hua
        rcases hua with rfl | rfl | rfl
        · rfl
        · exact (hu_nb (by simp)).elim
        · exact (hu_nb (by simp)).elim
      have hv_in : v ∈ T_b.intVerts := (Finset.mem_union.mp hvB).resolve_left fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl
        · exact hno_ab (hu_eq ▸ hadj)
        · exact hv_nb (by simp)
        · exact hv_nb (by simp)
      exact T_b.no_cross_edge hv_in ((T_b.mem_compl_intVerts_iff (hu_eq ▸ hu_nb)).mpr hTb_a) (M.α d)
        ⟨hd2, by rw [M.α_invol]; exact hd1.trans hu_eq⟩
    · have hv_c : v ∈ T_a.compl.intVerts := (T_a.mem_compl_intVerts_iff hv_nb).mpr fun hvTi =>
        hvNA (Finset.mem_union_right _ hvTi)
      exact T_a.no_cross_edge hui hv_c d ⟨hd1, hd2⟩
  let col : M.Vertex → Fin 2 := fun v => if v ∈ S_a then col_a v else col_b v
  have hcol_Sa : ∀ v ∈ S_a, col v = col_a v := fun v hv => by simp [col, hv]
  have hcol_Sb : ∀ v ∈ S_b, col v = col_b v := fun v hv => by
    by_cases hva : v ∈ S_a
    · simp only [col, hva, ↓reduceIte]
      rcases hS_inter v hva hv with rfl | rfl
      · simp [col_a, col_b, hca0x, hcb0x]
      · simp [col_a, col_b, hca0y, hcb0y]
    · simp [col, hva]
  have hca : col a = 1 := (hcol_Sa a (Finset.mem_union_left _ (by simp))).trans (by simp [col_a, hca0a])
  have hcb : col b = 1 := (hcol_Sb b (Finset.mem_union_left _ (by simp))).trans (by simp [col_b, hcb0b])
  have hcx : col x = 0 := (hcol_Sa x (Finset.mem_union_left _ (by simp))).trans (by simp [col_a, hca0x])
  have hcy : col y = 0 := (hcol_Sa y (Finset.mem_union_left _ (by simp))).trans (by simp [col_a, hca0y])
  -- Lift `Di`-paths into `G`-paths!
  have hlift_G : ∀ (A : Finset M.Vertex) (u v : M.Vertex),
      Relation.TransGen (Di.stepIn A) u v → Relation.TransGen (G.stepIn A) u v := fun A u v htr => by
    induction htr with
    | single h => exact Relation.TransGen.single ⟨h.1, h.2.1, secDigraph_le_toDigraph hS pd i h.2.2⟩
    | tail _ h ih => exact Relation.TransGen.tail ih ⟨h.1, h.2.1, secDigraph_le_toDigraph hS pd i h.2.2⟩
  -- **Blue (`col = 1`)**: `Blue_a` and `Blue_b` are completely disjoint with zero cross edges!
  let Ba := S_a.filter fun v => col_a v = 1
  let Bb := S_b.filter fun v => col_b v = 1
  have hB_eq : S_sec.filter (fun v => col v = 1) = Ba ∪ Bb := by
    rw [← hS_union]; ext v; simp only [Ba, Bb, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hvA | hvB, hc1⟩
      · exact Or.inl ⟨hvA, (hcol_Sa v hvA).symm.trans hc1⟩
      · exact Or.inr ⟨hvB, (hcol_Sb v hvB).symm.trans hc1⟩
    · rintro (⟨hvA, h1⟩ | ⟨hvB, h1⟩)
      · exact ⟨Or.inl hvA, (hcol_Sa v hvA).trans h1⟩
      · exact ⟨Or.inr hvB, (hcol_Sb v hvB).trans h1⟩
  have hB_disj : Disjoint Ba Bb := Finset.disjoint_left.mpr fun v hva hvb => by
    rcases hS_inter v (Finset.mem_filter.mp hva).1 (Finset.mem_filter.mp hvb).1 with rfl | rfl
    · have := (Finset.mem_filter.mp hva).2; simp [col_a, hca0x] at this
    · have := (Finset.mem_filter.mp hva).2; simp [col_a, hca0y] at this
  have hB_nocross : ∀ u ∈ Ba, ∀ v ∈ Bb, ¬ G.undirAdj u v := fun u hu v hv =>
    hnocross u (Finset.mem_filter.mp hu).1 (fun h => Finset.disjoint_left.mp hB_disj hu
      (Finset.mem_filter.mpr ⟨h, (hcol_Sb u h).symm.trans ((hcol_Sa u (Finset.mem_filter.mp hu).1).trans (Finset.mem_filter.mp hu).2)⟩))
      v (Finset.mem_filter.mp hv).1 (fun h => Finset.disjoint_left.mp hB_disj
        (Finset.mem_filter.mpr ⟨h, (hcol_Sa v h).symm.trans ((hcol_Sb v (Finset.mem_filter.mp hv).1).trans (Finset.mem_filter.mp hv).2)⟩) hv)
  have hB_acG : G.IsAcyclic (Ba ∪ Bb) :=
    isAcyclic_union_of_two_cut_no_back G (x := a) (y := a)
      (fun v h1 h2 => (Finset.disjoint_left.mp hB_disj h1 h2).elim)
      (fun u hu _ v hv _ => hB_nocross u hu v hv) (haca 1) (hacb 1) (haca 1 a) (hacb 1 a)
  have hB_side : ∀ p q : M.Vertex, Relation.TransGen (G.stepIn (Ba ∪ Bb)) p q →
      (p ∈ Ba → q ∈ Ba) ∧ (p ∈ Bb → q ∈ Bb) := by
    intro p q htr
    induction htr with
    | @single q h =>
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · rcases Finset.mem_union.mp h.2.1 with hq | hq; exact hq; exact (hB_nocross p hp q hq (Or.inl h.2.2)).elim
      · rcases Finset.mem_union.mp h.2.1 with hq | hq; exact (hB_nocross q hq p hp (Or.inr h.2.2)).elim; exact hq
    | @tail r q _ hrq ih =>
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · rcases Finset.mem_union.mp hrq.2.1 with hq | hq; exact hq; exact (hB_nocross r (ih.1 hp) q hq (Or.inl hrq.2.2)).elim
      · rcases Finset.mem_union.mp hrq.2.1 with hq | hq; exact (hB_nocross q hq r (ih.2 hp) (Or.inr hrq.2.2)).elim; exact hq
  -- **Red (`col = 0`)**: `Red_a ∩ Red_b = {x, y}`, glued along the diagonal edge `x — y`!
  let Ra := S_a.filter fun v => col_a v = 0
  let Rb := S_b.filter fun v => col_b v = 0
  have hR_eq : S_sec.filter (fun v => col v = 0) = Ra ∪ Rb := by
    rw [← hS_union]; ext v; simp only [Ra, Rb, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hvA | hvB, hc0⟩
      · exact Or.inl ⟨hvA, (hcol_Sa v hvA).symm.trans hc0⟩
      · exact Or.inr ⟨hvB, (hcol_Sb v hvB).symm.trans hc0⟩
    · rintro (⟨hvA, h0⟩ | ⟨hvB, h0⟩)
      · exact ⟨Or.inl hvA, (hcol_Sa v hvA).trans h0⟩
      · exact ⟨Or.inr hvB, (hcol_Sb v hvB).trans h0⟩
  have hR_inter : ∀ v, v ∈ Ra → v ∈ Rb → v = x ∨ v = y := fun v h1 h2 =>
    hS_inter v (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
  have hR_nocross : ∀ u ∈ Ra, u ∉ Rb → ∀ v ∈ Rb, v ∉ Ra → ¬ G.undirAdj u v := fun u hu huNB v hv hvNA =>
    hnocross u (Finset.mem_filter.mp hu).1 (fun h => huNB (Finset.mem_filter.mpr
      ⟨h, (hcol_Sb u h).symm.trans ((hcol_Sa u (Finset.mem_filter.mp hu).1).trans (Finset.mem_filter.mp hu).2)⟩))
      v (Finset.mem_filter.mp hv).1 (fun h => hvNA (Finset.mem_filter.mpr
      ⟨h, (hcol_Sa v h).symm.trans ((hcol_Sb v (Finset.mem_filter.mp hv).1).trans (Finset.mem_filter.mp hv).2)⟩))
  have hxRa : x ∈ Ra := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), by simp [col_a, hca0x]⟩
  have hyRa : y ∈ Ra := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), by simp [col_a, hca0y]⟩
  have hxRb : x ∈ Rb := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), by simp [col_b, hcb0x]⟩
  have hyRb : y ∈ Rb := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), by simp [col_b, hcb0y]⟩
  have hR_res : G.IsAcyclic (Ra ∪ Rb) ∧
      (∀ u ∈ ({x, y} : Finset M.Vertex), ∀ v ∈ ({x, y} : Finset M.Vertex),
        Relation.TransGen (G.stepIn (Ra ∪ Rb)) u v → Di.adj u v) := by
    rcases hxy_adj with hxyD | hyxD
    · have hxyG := secDigraph_le_toDigraph hS pd i hxyD
      have hnoA : ¬ Relation.TransGen (G.stepIn Ra) y x := fun h =>
        haca 0 y (Relation.TransGen.tail h ⟨hxRa, hyRa, hxyG⟩)
      have hnoB : ¬ Relation.TransGen (G.stepIn Rb) y x := fun h =>
        hacb 0 y (Relation.TransGen.tail h ⟨hxRb, hyRb, hxyG⟩)
      have hacR := isAcyclic_union_of_two_cut_no_back G hR_inter hR_nocross (haca 0) (hacb 0) hnoA hnoB
      have hnoU : ¬ Relation.TransGen (G.stepIn (Ra ∪ Rb)) y x := fun h =>
        hnoA ((transGen_union_of_edge_cut G hR_inter hR_nocross (hacb 0) (fun _ _ => hxyG) y hyRa x hxRa).mp h)
      refine ⟨hacR, fun u hu v hv htr => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact (hacR x htr).elim
      · rw [Finset.mem_singleton.mp hv']; exact hxyD
      · rw [Finset.mem_singleton.mp hu'] at htr; exact (hnoU htr).elim
      · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at htr; exact (hacR y htr).elim
    · have hyxG := secDigraph_le_toDigraph hS pd i hyxD
      have hR_inter' : ∀ v, v ∈ Ra → v ∈ Rb → v = y ∨ v = x := fun v h1 h2 => (hR_inter v h1 h2).symm
      have hnoA : ¬ Relation.TransGen (G.stepIn Ra) x y := fun h =>
        haca 0 x (Relation.TransGen.tail h ⟨hyRa, hxRa, hyxG⟩)
      have hnoB : ¬ Relation.TransGen (G.stepIn Rb) x y := fun h =>
        hacb 0 x (Relation.TransGen.tail h ⟨hyRb, hxRb, hyxG⟩)
      have hacR := isAcyclic_union_of_two_cut_no_back G hR_inter' hR_nocross (haca 0) (hacb 0) hnoA hnoB
      have hnoU : ¬ Relation.TransGen (G.stepIn (Ra ∪ Rb)) x y := fun h =>
        hnoA ((transGen_union_of_edge_cut G hR_inter' hR_nocross (hacb 0) (fun _ _ => hyxG) x hxRa y hyRa).mp h)
      refine ⟨hacR, fun u hu v hv htr => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact (hacR x htr).elim
      · rw [Finset.mem_singleton.mp hv'] at htr; exact (hnoU htr).elim
      · rw [Finset.mem_singleton.mp hu']; exact hyxD
      · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at htr; exact (hacR y htr).elim
  have haBa : a ∈ Ba := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), by simp [col_a, hca0a]⟩
  have hbBb : b ∈ Bb := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), by simp [col_b, hcb0b]⟩
  refine ⟨col, hca, hcb, hcx, hcy, fun k => ?_,
    ⟨fun h => Finset.disjoint_left.mp hB_disj ((hB_side a b (hB_eq ▸ hlift_G _ a b h)).1 haBa) hbBb,
     fun h => Finset.disjoint_left.mp hB_disj haBa ((hB_side b a (hB_eq ▸ hlift_G _ b a h)).2 hbBb)⟩,
    fun u hu v hv htr => hR_res.2 u hu v hv (hR_eq ▸ hlift_G _ u v htr)⟩
  rcases k with ⟨kv, hkv⟩; interval_cases kv
  · intro v hcyc; exact hR_res.1 v (hR_eq ▸ hlift_G _ v v hcyc)
  · intro v hcyc; exact hB_acG v (hB_eq ▸ hlift_G _ v v hcyc)

/-- **Colorer 3B — Diagonal End Disk (Blue-Switch Mode: `a, b, vp (succK i)` Blue, `vp i` Red):**
Splits `Sec i` along its diagonal into `T_a` and `T_b`, solves both via Theorem 6 with `a, b, y`
Blue and `x` Red; both colors glue across singleton cuts (`{x}` for Red, `{y}` for Blue), forcing
all Blue boundary reachability inside the 2-edge tree `{a, b, y}`! -/
private lemma diag_endDisk_blue_switch_coloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a b c : M.Vertex} (hab : a ≠ b) {U : Finset M.Vertex} (haU : a ∉ U) (hbU : b ∉ U) (hcU : c ∈ U)
    (hU_def : ∀ v : M.Vertex, v ∈ U ↔
      (M.toDigraph hS).undirAdj a v ∧ (M.toDigraph hS).undirAdj b v)
    (hno_ab : ¬ (M.toDigraph hS).undirAdj a b)
    (pd : TwoPoleSectorData M a b c U) (i : Fin pd.k) (hdiag : hasDiag pd i)
    (labO : M.Vertex → ZMod 3)
    (hlabO : IsCyclicLabeling M.src M.tgt {v | v ∉ ({a, c, b} : Finset M.Vertex)} labO) :
    let Di := secDigraph hS pd i
    let x := M.vertOf (M.α (pd.p i))
    let y := M.vertOf (M.α (pd.p (finSucc pd.hkpos i)))
    let S_sec := secBdry pd i ∪ secVerts pd i
    ∃ col : M.Vertex → Fin 2,
      col a = 1 ∧ col b = 1 ∧ col x = 0 ∧ col y = 1 ∧
      Di.IsAcyclicColoringOn S_sec 2 col ∧
      (∀ u ∈ ({a, b, y} : Finset M.Vertex), ∀ v ∈ ({a, b, y} : Finset M.Vertex),
        Relation.TransGen (Di.stepIn (S_sec.filter fun v => col v = 1)) u v →
        Relation.TransGen ((M.toDigraph hS).stepIn ({a, b, y} : Finset M.Vertex)) u v) := by
  intro Di x y S_sec
  let G := M.toDigraph hS
  obtain ⟨T_a, T_b, hTa_b, hTb_a, _, _, _, _, hTa_int, hTb_int, hdisj_v, hunion_v⟩ :=
    quadSector_diagonal_split M hconn hP hS hab haU hbU pd i hdiag
  have hsec_not_acb : ∀ v ∈ secVerts pd i, v ∉ ({a, c, b} : Finset M.Vertex) := by
    intro v hv hm; have hs := (Finset.mem_filter.mp hv).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl; exact hs.1 rfl; exact hs.2.2.1 hcU; exact hs.2.1 rfl
  let T_a' := T_a.perm T_a.hca.symm T_a.hbc.symm T_a.hab.symm (by ext v; simp; tauto)
  let T_b' := T_b.perm T_b.hca.symm T_b.hbc.symm T_b.hab.symm (by ext v; simp; tauto)
  obtain ⟨col_a, hcaa, hcay, hcax, haca0, _⟩ := rooted_triDisk_nonconstant_two_dicoloring M hconn hP hS
    T_a'.intVerts.card T_a' T_a'.intVerts le_rfl (Finset.Subset.refl _) labO
    (fun e hs ht => by
      rw [T_a.perm_intVerts] at hs ht
      exact hlabO e (hsec_not_acb _ (hTa_int hs)) (hsec_not_acb _ (hTa_int ht)))
  obtain ⟨col_b, hcbb, hcby, hcbx, hacb0, _⟩ := rooted_triDisk_nonconstant_two_dicoloring M hconn hP hS
    T_b'.intVerts.card T_b' T_b'.intVerts le_rfl (Finset.Subset.refl _) labO
    (fun e hs ht => by
      rw [T_b.perm_intVerts] at hs ht
      exact hlabO e (hsec_not_acb _ (hTb_int hs)) (hsec_not_acb _ (hTb_int ht)))
  let S_a : Finset M.Vertex := ({a, x, y} : Finset M.Vertex) ∪ T_a.intVerts
  let S_b : Finset M.Vertex := ({b, x, y} : Finset M.Vertex) ∪ T_b.intVerts
  have haca : G.IsAcyclicColoringOn S_a 2 col_a := by
    have heq : ({a, y, x} : Finset M.Vertex) ∪ T_a'.intVerts = S_a := by
      rw [T_a.perm_intVerts]; ext v; simp only [S_a, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr h
      · rintro ((rfl | rfl | rfl) | h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr h
    rwa [heq] at haca0
  have hacb : G.IsAcyclicColoringOn S_b 2 col_b := by
    have heq : ({b, y, x} : Finset M.Vertex) ∪ T_b'.intVerts = S_b := by
      rw [T_b.perm_intVerts]; ext v; simp only [S_b, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr h
      · rintro ((rfl | rfl | rfl) | h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr h
    rwa [heq] at hacb0
  have hS_union : S_a ∪ S_b = S_sec := by
    ext v; simp only [S_a, S_b, S_sec, secBdry, ← hunion_v, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (((h | h | h) | h) | ((h | h | h) | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr h)
    · rintro ((h | h | h | h) | (h | h))
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  have hS_inter : ∀ v, v ∈ S_a → v ∈ S_b → v = x ∨ v = y := by
    intro v hva hvb
    rcases Finset.mem_union.mp hva with ha1 | ha2 <;> rcases Finset.mem_union.mp hvb with hb1 | hb2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
      rcases ha1 with rfl | rfl | rfl
      · rcases hb1 with h | h | h; exact (hab h).elim; exact Or.inl h; exact Or.inr h
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha1
      rcases ha1 with rfl | rfl | rfl; exact (hTb_a hb2).elim; exact Or.inl rfl; exact Or.inr rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb1
      rcases hb1 with rfl | rfl | rfl; exact (hTa_b ha2).elim; exact Or.inl rfl; exact Or.inr rfl
    · exact (Finset.disjoint_left.mp hdisj_v ha2 hb2).elim
  have hnocross : ∀ u ∈ S_a, u ∉ S_b → ∀ v ∈ S_b, v ∉ S_a → ¬ G.undirAdj u v := by
    intro u huA huNB v hvB hvNA hadj
    obtain ⟨d, hd1, hd2⟩ := exists_dart_of_undirAdj M hS hadj
    have hu_nb : u ∉ ({b, x, y} : Finset M.Vertex) := fun h => huNB (Finset.mem_union_left _ h)
    have hv_nb : v ∉ ({a, x, y} : Finset M.Vertex) := fun h => hvNA (Finset.mem_union_left _ h)
    rcases Finset.mem_union.mp huA with hua | hui
    · have hu_eq : u = a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hua
        rcases hua with rfl | rfl | rfl; rfl; exact (hu_nb (by simp)).elim; exact (hu_nb (by simp)).elim
      have hv_in : v ∈ T_b.intVerts := (Finset.mem_union.mp hvB).resolve_left fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl; exact hno_ab (hu_eq ▸ hadj); exact hv_nb (by simp); exact hv_nb (by simp)
      exact T_b.no_cross_edge hv_in ((T_b.mem_compl_intVerts_iff (hu_eq ▸ hu_nb)).mpr hTb_a) (M.α d)
        ⟨hd2, by rw [M.α_invol]; exact hd1.trans hu_eq⟩
    · exact T_a.no_cross_edge hui ((T_a.mem_compl_intVerts_iff hv_nb).mpr fun hvTi => hvNA (Finset.mem_union_right _ hvTi)) d ⟨hd1, hd2⟩
  let col : M.Vertex → Fin 2 := fun v => if v ∈ S_a then col_a v else col_b v
  have hcol_Sa : ∀ v ∈ S_a, col v = col_a v := fun v hv => by simp [col, hv]
  have hcol_Sb : ∀ v ∈ S_b, col v = col_b v := fun v hv => by
    by_cases hva : v ∈ S_a
    · simp only [col, hva, ↓reduceIte]
      rcases hS_inter v hva hv with rfl | rfl
      · exact hcax.trans hcbx.symm
      · exact hcay.trans hcby.symm
    · simp [col, hva]
  have hca : col a = 1 := (hcol_Sa a (Finset.mem_union_left _ (by simp))).trans hcaa
  have hcb : col b = 1 := (hcol_Sb b (Finset.mem_union_left _ (by simp))).trans hcbb
  have hcx : col x = 0 := (hcol_Sa x (Finset.mem_union_left _ (by simp))).trans hcax
  have hcy : col y = 1 := (hcol_Sa y (Finset.mem_union_left _ (by simp))).trans hcay
  have hlift_G : ∀ (A : Finset M.Vertex) (u v : M.Vertex),
      Relation.TransGen (Di.stepIn A) u v → Relation.TransGen (G.stepIn A) u v := fun A u v htr => by
    induction htr with
    | single h => exact Relation.TransGen.single ⟨h.1, h.2.1, secDigraph_le_toDigraph hS pd i h.2.2⟩
    | tail _ h ih => exact Relation.TransGen.tail ih ⟨h.1, h.2.1, secDigraph_le_toDigraph hS pd i h.2.2⟩
  -- **Red (`col = 0`)**: singleton cut `{x}`!
  let Ra := S_a.filter fun v => col_a v = 0
  let Rb := S_b.filter fun v => col_b v = 0
  have hR_eq : S_sec.filter (fun v => col v = 0) = Ra ∪ Rb := by
    rw [← hS_union]; ext v; simp only [Ra, Rb, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hvA | hvB, hc0⟩; exact Or.inl ⟨hvA, (hcol_Sa v hvA).symm.trans hc0⟩; exact Or.inr ⟨hvB, (hcol_Sb v hvB).symm.trans hc0⟩
    · rintro (⟨hvA, h0⟩ | ⟨hvB, h0⟩); exact ⟨Or.inl hvA, (hcol_Sa v hvA).trans h0⟩; exact ⟨Or.inr hvB, (hcol_Sb v hvB).trans h0⟩
  have hR_inter : ∀ v, v ∈ Ra → v ∈ Rb → v = x := fun v h1 h2 => by
    rcases hS_inter v (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 with rfl | rfl
    · rfl
    · have := (Finset.mem_filter.mp h1).2; rw [hcay] at this; exact absurd this (by decide)
  have hR_nocross : ∀ u ∈ Ra, u ∉ Rb → ∀ v ∈ Rb, v ∉ Ra → ¬ G.undirAdj u v := fun u hu huNB v hv hvNA =>
    hnocross u (Finset.mem_filter.mp hu).1 (fun h => huNB (Finset.mem_filter.mpr
      ⟨h, (hcol_Sb u h).symm.trans ((hcol_Sa u (Finset.mem_filter.mp hu).1).trans (Finset.mem_filter.mp hu).2)⟩))
      v (Finset.mem_filter.mp hv).1 (fun h => hvNA (Finset.mem_filter.mpr
      ⟨h, (hcol_Sa v h).symm.trans ((hcol_Sb v (Finset.mem_filter.mp hv).1).trans (Finset.mem_filter.mp hv).2)⟩))
  have hR_acG : G.IsAcyclic (Ra ∪ Rb) :=
    (transGen_union_of_singleton_cut G hR_inter hR_nocross (haca 0) (hacb 0)).1
  -- **Blue (`col = 1`)**: singleton cut `{y}`!
  let Ba := S_a.filter fun v => col_a v = 1
  let Bb := S_b.filter fun v => col_b v = 1
  have hB_eq : S_sec.filter (fun v => col v = 1) = Ba ∪ Bb := by
    rw [← hS_union]; ext v; simp only [Ba, Bb, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hvA | hvB, hc1⟩; exact Or.inl ⟨hvA, (hcol_Sa v hvA).symm.trans hc1⟩; exact Or.inr ⟨hvB, (hcol_Sb v hvB).symm.trans hc1⟩
    · rintro (⟨hvA, h1⟩ | ⟨hvB, h1⟩); exact ⟨Or.inl hvA, (hcol_Sa v hvA).trans h1⟩; exact ⟨Or.inr hvB, (hcol_Sb v hvB).trans h1⟩
  have hB_inter : ∀ v, v ∈ Ba → v ∈ Bb → v = y := fun v h1 h2 => by
    rcases hS_inter v (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 with rfl | rfl
    · have := (Finset.mem_filter.mp h1).2; rw [hcax] at this; exact absurd this (by decide)
    · rfl
  have hB_nocross : ∀ u ∈ Ba, u ∉ Bb → ∀ v ∈ Bb, v ∉ Ba → ¬ G.undirAdj u v := fun u hu huNB v hv hvNA =>
    hnocross u (Finset.mem_filter.mp hu).1 (fun h => huNB (Finset.mem_filter.mpr
      ⟨h, (hcol_Sb u h).symm.trans ((hcol_Sa u (Finset.mem_filter.mp hu).1).trans (Finset.mem_filter.mp hu).2)⟩))
      v (Finset.mem_filter.mp hv).1 (fun h => hvNA (Finset.mem_filter.mpr
      ⟨h, (hcol_Sa v h).symm.trans ((hcol_Sb v (Finset.mem_filter.mp hv).1).trans (Finset.mem_filter.mp hv).2)⟩))
  have hB_cut := transGen_union_of_singleton_cut G hB_inter hB_nocross (haca 1) (hacb 1)
  have hB_cut_sw := transGen_union_of_singleton_cut G
    (fun v h1 h2 => hB_inter v h2 h1) (fun u hu huNA v hv hvNB h => hB_nocross v hv hvNB u hu huNA h.symm)
    (hacb 1) (haca 1)
  have haBa : a ∈ Ba := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), hcaa⟩
  have hyBa : y ∈ Ba := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), hcay⟩
  have hbBb : b ∈ Bb := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), hcbb⟩
  have hyBb : y ∈ Bb := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), hcby⟩
  have hay_u : G.undirAdj a y := ((hU_def y).mp (pd.hp_tgt (finSucc pd.hkpos i))).1
  have hby_u : G.undirAdj b y := ((hU_def y).mp (pd.hp_tgt (finSucc pd.hkpos i))).2
  have ha_ne_y : a ≠ y := fun h => haU (h ▸ pd.hp_tgt (finSucc pd.hkpos i))
  have hb_ne_y : b ≠ y := fun h => hbU (h ▸ pd.hp_tgt (finSucc pd.hkpos i))
  have hBa_ay : Relation.TransGen (G.stepIn Ba) a y → G.adj a y := fun h =>
    hay_u.resolve_right fun hya => haca 1 a (Relation.TransGen.tail h ⟨hyBa, haBa, hya⟩)
  have hBa_ya : Relation.TransGen (G.stepIn Ba) y a → G.adj y a := fun h =>
    hay_u.resolve_left fun hay => haca 1 y (Relation.TransGen.tail h ⟨haBa, hyBa, hay⟩)
  have hBb_by : Relation.TransGen (G.stepIn Bb) b y → G.adj b y := fun h =>
    hby_u.resolve_right fun hyb => hacb 1 b (Relation.TransGen.tail h ⟨hyBb, hbBb, hyb⟩)
  have hBb_yb : Relation.TransGen (G.stepIn Bb) y b → G.adj y b := fun h =>
    hby_u.resolve_left fun hby => hacb 1 y (Relation.TransGen.tail h ⟨hbBb, hyBb, hby⟩)
  refine ⟨col, hca, hcb, hcx, hcy, fun k => ?_, fun u hu v hv htr => ?_⟩
  · rcases k with ⟨kv, hkv⟩; interval_cases kv
    · intro v hcyc; exact hR_acG v (hR_eq ▸ hlift_G _ v v hcyc)
    · intro v hcyc; exact hB_cut.1 v (hB_eq ▸ hlift_G _ v v hcyc)
  · have htrG : Relation.TransGen (G.stepIn (Ba ∪ Bb)) u v := hB_eq ▸ hlift_G _ u v htr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu_eq | hu_eq | hu_eq <;> rcases hv with hv_eq | hv_eq | hv_eq <;>
      rw [hu_eq, hv_eq] at htrG ⊢
    · exact (hB_cut.1 a htrG).elim
    · obtain ⟨h1, h2⟩ := hB_cut.2.2 a haBa ha_ne_y b hbBb hb_ne_y htrG
      exact Relation.TransGen.tail (Relation.TransGen.single ⟨by simp, by simp, hBa_ay h1⟩) ⟨by simp, by simp, hBb_yb h2⟩
    · exact Relation.TransGen.single ⟨by simp, by simp, hBa_ay ((hB_cut.2.1 a haBa y hyBa).mp htrG)⟩
    · rw [Finset.union_comm] at htrG
      obtain ⟨h1, h2⟩ := hB_cut_sw.2.2 b hbBb hb_ne_y a haBa ha_ne_y htrG
      exact Relation.TransGen.tail (Relation.TransGen.single ⟨by simp, by simp, hBb_by h1⟩) ⟨by simp, by simp, hBa_ya h2⟩
    · exact (hB_cut.1 b htrG).elim
    · rw [Finset.union_comm] at htrG
      exact Relation.TransGen.single ⟨by simp, by simp, hBb_by ((hB_cut_sw.2.1 b hbBb y hyBb).mp htrG)⟩
    · exact Relation.TransGen.single ⟨by simp, by simp, hBa_ya ((hB_cut.2.1 y hyBa a haBa).mp htrG)⟩
    · rw [Finset.union_comm] at htrG
      exact Relation.TransGen.single ⟨by simp, by simp, hBb_yb ((hB_cut_sw.2.1 y hyBb b hbBb).mp htrG)⟩
    · exact (hB_cut.1 y htrG).elim

/-- **Colorer 4 — Non-Diagonal End Disk Strong Induction (`nondiag_endDisk_ind`):**
On an end sector `i` (`{vp i, vp (succK i)} = {c, x}`) with `¬ hasDiag pd i`, for ANY `W ⊆ secVerts pd i`
and EITHER choice of `block_cx : Bool`, there exists an acyclic 2-coloring of `secDigraph pd i` on
`{a, b, c, x} ∪ W` with `a, b` Blue (`1`), `c, x` Red (`0`), ZERO Blue `a ↔ b` paths, AND the
chosen Red direction (`c ⇝ x` if `block_cx = true`, `x ⇝ c` if `block_cx = false`) blocked! -/
private lemma nondiag_endDisk_ind (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a b c x : M.Vertex} (hac_ne : a ≠ c) (hcb_ne : c ≠ b) (hab_ne : a ≠ b)
    {U : Finset M.Vertex} (haU : a ∉ U) (hbU : b ∉ U) (hcU : c ∈ U)
    (hU_def : ∀ v : M.Vertex, v ∈ U ↔
      (M.toDigraph hS).undirAdj a v ∧ (M.toDigraph hS).undirAdj b v)
    (hno_ab : ¬ (M.toDigraph hS).undirAdj a b)
    (pd : TwoPoleSectorData M a b c U) (i : Fin pd.k)
    (hsec_cx : ({M.vertOf (M.α (pd.p i)), M.vertOf (M.α (pd.p (finSucc pd.hkpos i)))} : Finset M.Vertex) = {c, x})
    (hxc : x ≠ c) (hnodiag : ¬ hasDiag pd i)
    (labO : M.Vertex → ZMod 3)
    (hlabO : IsCyclicLabeling M.src M.tgt {v | v ∉ ({a, c, b} : Finset M.Vertex)} labO)
    (block_cx : Bool) (n : ℕ) :
    ∀ (W : Finset M.Vertex), W.card ≤ n → W ⊆ secVerts pd i →
      let Di := secDigraph hS pd i
      let S_sec : Finset M.Vertex := ({a, b, c, x} : Finset M.Vertex) ∪ W
      ∃ col : M.Vertex → Fin 2,
        col a = 1 ∧ col b = 1 ∧ col c = 0 ∧ col x = 0 ∧
        Di.IsAcyclicColoringOn S_sec 2 col ∧
        (¬ Relation.TransGen (Di.stepIn (S_sec.filter fun v => col v = 1)) a b ∧
         ¬ Relation.TransGen (Di.stepIn (S_sec.filter fun v => col v = 1)) b a) ∧
        (if block_cx then ¬ Relation.TransGen (Di.stepIn (S_sec.filter fun v => col v = 0)) c x
         else ¬ Relation.TransGen (Di.stepIn (S_sec.filter fun v => col v = 0)) x c) := by
  let G := M.toDigraph hS
  let Di := secDigraph hS pd i
  have hnd := M.toDigraph_isOriented hS
  have hlabG : IsCyclicLabelingDigraph G {v | v ∉ ({a, c, b} : Finset M.Vertex)} labO :=
    (isCyclicLabeling_iff_digraph M hS _ labO).mp hlabO
  have hbdry_eq : secBdry pd i = {a, b, c, x} := by
    ext v; simp only [secBdry, Finset.mem_insert, Finset.mem_singleton]
    have hcx' : v = M.vertOf (M.α (pd.p i)) ∨ v = M.vertOf (M.α (pd.p (finSucc pd.hkpos i))) ↔ v = c ∨ v = x := by
      have := Finset.ext_iff.mp hsec_cx v
      simpa only [Finset.mem_insert, Finset.mem_singleton] using this
    tauto
  have hxU : x ∈ U := by
    have hmem : x ∈ ({M.vertOf (M.α (pd.p i)), M.vertOf (M.α (pd.p (finSucc pd.hkpos i)))} : Finset M.Vertex) := by
      rw [hsec_cx]; simp
    rcases Finset.mem_insert.mp hmem with rfl | hx'
    · exact pd.hp_tgt i
    · rw [Finset.mem_singleton.mp hx']; exact pd.hp_tgt (finSucc pd.hkpos i)
  have hxa : x ≠ a := fun h => haU (h ▸ hxU)
  have hxb : x ≠ b := fun h => hbU (h ▸ hxU)
  have hcx_cases : (M.vertOf (M.α (pd.p i)) = c ∧ M.vertOf (M.α (pd.p (finSucc pd.hkpos i))) = x) ∨
      (M.vertOf (M.α (pd.p i)) = x ∧ M.vertOf (M.α (pd.p (finSucc pd.hkpos i))) = c) := by
    have h1 : M.vertOf (M.α (pd.p i)) ∈ ({c, x} : Finset M.Vertex) := hsec_cx ▸ (by simp)
    have h2 : M.vertOf (M.α (pd.p (finSucc pd.hkpos i))) ∈ ({c, x} : Finset M.Vertex) := hsec_cx ▸ (by simp)
    have hne : M.vertOf (M.α (pd.p i)) ≠ M.vertOf (M.α (pd.p (finSucc pd.hkpos i))) :=
      fun h => finSucc_ne_self pd.hk2 i (pd.hvp_inj h).symm
    rcases Finset.mem_insert.mp h1 with h1 | h1 <;> rcases Finset.mem_insert.mp h2 with h2 | h2
    · exact (hne (h1.trans h2.symm)).elim
    · exact Or.inl ⟨h1, Finset.mem_singleton.mp h2⟩
    · exact Or.inr ⟨Finset.mem_singleton.mp h1, h2⟩
    · exact (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)).elim
  have hno_cx_Di : ¬ Di.undirAdj c x := by
    have hnd' := (hasDiag_iff_secDigraph_undirAdj hS haU hbU pd i).not.mp hnodiag
    rcases hcx_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hnd'; exact hnd'
    · rw [h1, h2] at hnd'; exact fun h => hnd' h.symm
  -- Helper: on any pair with at least one endpoint in `secVerts pd i` (or on `{a, c}` / `{b, c}`), `Di.adj ↔ G.adj`!
  have hDi_iff_G_int : ∀ u v : M.Vertex, (u ∈ secVerts pd i ∨ v ∈ secVerts pd i) → (Di.adj u v ↔ G.adj u v) := by
    intro u v hor
    refine ⟨secDigraph_le_toDigraph hS pd i, fun ⟨e, hs, ht⟩ => ?_⟩
    refine ⟨e, hs, ht, Or.inr ?_⟩
    have hnotDP : e.1 ∉ pd.DP := by
      intro hm; rcases (pd.hmem_DP_iff e.1).mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      all_goals
        rcases hor with hu | hv
        · have hus := (Finset.mem_filter.mp hu).2
          first | exact hus.1 (hs.symm.trans h1) | exact hus.2.1 (hs.symm.trans h1) |
            exact hus.2.2.1 (by rw [← hs]; exact h2)
        · have hvs := (Finset.mem_filter.mp hv).2
          first | exact hvs.1 (ht.symm.trans h1) | exact hvs.2.1 (ht.symm.trans h1) |
            exact hvs.2.2.1 (by rw [← ht]; exact h2)
    refine ⟨hnotDP, ?_⟩
    rcases hor with hu | hv
    · exact (Finset.mem_filter.mp hu).2.2.2.2 e.1 hs
    · exact (pd.hnonPillar_sec e.1 hnotDP).trans ((Finset.mem_filter.mp hv).2.2.2.2 (M.α e.1) ht)
  have hDi_iff_G_bdry : ∀ u v : M.Vertex, u ∈ ({a, b} : Finset M.Vertex) → v = c →
      (Di.adj u v ↔ G.adj u v) ∧ (Di.adj v u ↔ G.adj v u) := by
    intro u v hu hv; subst v
    have hu_mem : u ∈ secBdry pd i := by rw [hbdry_eq]; rcases Finset.mem_insert.mp hu with rfl | h <;> [simp; simp [Finset.mem_singleton.mp h]]
    have hc_mem : c ∈ secBdry pd i := by rw [hbdry_eq]; simp
    constructor
    · refine ⟨secDigraph_le_toDigraph hS pd i, fun ⟨e, hs, ht⟩ => ⟨e, hs, ht, Or.inl ⟨?_, hu_mem, hc_mem⟩⟩⟩
      rw [pd.hmem_DP_iff]
      have htc : M.vertOf (M.α e.1) ∈ U := by change M.tgt e ∈ U; rw [ht]; exact hcU
      rcases Finset.mem_insert.mp hu with hua | h
      · exact Or.inl ⟨hs.trans hua, htc⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hs.trans (Finset.mem_singleton.mp h), htc⟩))
    · refine ⟨secDigraph_le_toDigraph hS pd i, fun ⟨e, hs, ht⟩ => ⟨e, hs, ht, Or.inl ⟨?_, hc_mem, hu_mem⟩⟩⟩
      rw [pd.hmem_DP_iff]
      have hsc : M.vertOf e.1 ∈ U := by change M.src e ∈ U; rw [hs]; exact hcU
      rcases Finset.mem_insert.mp hu with hua | h
      · exact Or.inr (Or.inl ⟨ht.trans hua, hsc⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨ht.trans (Finset.mem_singleton.mp h), hsc⟩))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hWn hW_sub
    dsimp only
    have hW_ne : ∀ v ∈ W, v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ x := fun v hv => by
      have hs := (Finset.mem_filter.mp (hW_sub hv)).2
      exact ⟨hs.1, hs.2.1, fun h => hs.2.2.1 (h ▸ hcU), fun h => hs.2.2.1 (h ▸ hxU)⟩
    -- Helper: handle splitting off a triangular disk `U_tri : TriShore M pole c v` (`pole ∈ {a, b}`, `opp ∉ U_tri.intVerts`)!
    have hsplit : ∀ (pole opp : M.Vertex)
        (hpole : (pole = a ∧ opp = b) ∨ (pole = b ∧ opp = a))
        (v : M.Vertex) (hvW : v ∈ W) (U_tri : TriShore M.toCombMap pole c v),
        opp ∉ U_tri.intVerts → (W ∩ U_tri.intVerts).Nonempty →
        ∃ col : M.Vertex → Fin 2,
          col a = 1 ∧ col b = 1 ∧ col c = 0 ∧ col x = 0 ∧
          Di.IsAcyclicColoringOn (({a, b, c, x} : Finset M.Vertex) ∪ W) 2 col ∧
          (¬ Relation.TransGen (Di.stepIn ((({a, b, c, x} : Finset M.Vertex) ∪ W).filter fun w => col w = 1)) a b ∧
           ¬ Relation.TransGen (Di.stepIn ((({a, b, c, x} : Finset M.Vertex) ∪ W).filter fun w => col w = 1)) b a) ∧
          (if block_cx then ¬ Relation.TransGen (Di.stepIn ((({a, b, c, x} : Finset M.Vertex) ∪ W).filter fun w => col w = 0)) c x
           else ¬ Relation.TransGen (Di.stepIn ((({a, b, c, x} : Finset M.Vertex) ∪ W).filter fun w => col w = 0)) x c) := by
      intro pole opp hpole v hvW U_tri hopp hWU_ne
      have hc_eq : c = M.vertOf (M.α (pd.p i)) ∨ c = M.vertOf (M.α (pd.p (finSucc pd.hkpos i))) := by
        rcases hcx_cases with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1.symm; exact Or.inr h2.symm
      have ⟨_, hU_int⟩ := triShore_subset_of_quadSector M hconn hS hab_ne haU hbU pd i hpole hc_eq (hW_sub hvW) U_tri hopp
      have hx_nU : x ∉ U_tri.intVerts := fun hm => (Finset.mem_filter.mp (hU_int hm)).2.2.2.1 hxU
      let W₁ := W ∩ U_tri.intVerts
      let W₂ := W \ U_tri.intVerts
      have hv_nU : v ∉ U_tri.intVerts := fun h => U_tri.not_mem_bdry_of_mem_intVerts h (by simp)
      have hv_W2 : v ∈ W₂ := Finset.mem_sdiff.mpr ⟨hvW, hv_nU⟩
      have hW2_lt : W₂.card < W.card := by
        obtain ⟨y, hy⟩ := hWU_ne
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h ▸ (Finset.mem_inter.mp hy).1)).2 (Finset.mem_inter.mp hy).2⟩)
      obtain ⟨col₂, hc2a, hc2b, hc2c, hc2x, hac2, hB2, hR2⟩ := ih W₂.card (by omega) W₂ le_rfl (Finset.sdiff_subset.trans hW_sub)
      have hcp2 : col₂ pole = 1 := by rcases hpole with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hc2a; exact hc2b
      let S₁ : Finset M.Vertex := ({pole, c, v} : Finset M.Vertex) ∪ W₁
      let S₂ : Finset M.Vertex := ({a, b, c, x} : Finset M.Vertex) ∪ W₂
      -- On `S₁`, `Di.adj ↔ G.adj`!
      have hDi_S1 : ∀ p ∈ S₁, ∀ q ∈ S₁, Di.adj p q ↔ G.adj p q := by
        intro p hp q hq
        by_cases hp_in : p ∈ secVerts pd i
        · exact hDi_iff_G_int p q (Or.inl hp_in)
        · by_cases hq_in : q ∈ secVerts pd i
          · exact hDi_iff_G_int p q (Or.inr hq_in)
          · have hp_pc : p = pole ∨ p = c := by
              rcases Finset.mem_union.mp hp with hb | hw
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (hp_in (hW_sub hvW)).elim
              · exact (hp_in (hW_sub (Finset.mem_inter.mp hw).1)).elim
            have hq_pc : q = pole ∨ q = c := by
              rcases Finset.mem_union.mp hq with hb | hw
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (hq_in (hW_sub hvW)).elim
              · exact (hq_in (hW_sub (Finset.mem_inter.mp hw).1)).elim
            have hpole_ab : pole ∈ ({a, b} : Finset M.Vertex) := by rcases hpole with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
            rcases hp_pc with hpp | hpc <;> rcases hq_pc with hqp | hqc
            · rw [hpp, hqp]; exact ⟨fun h => (Di.loopless _ h).elim, fun h => (G.loopless _ h).elim⟩
            · rw [hpp, hqc]; exact (hDi_iff_G_bdry pole c hpole_ab rfl).1
            · rw [hpc, hqp]; exact (hDi_iff_G_bdry pole c hpole_ab rfl).2
            · rw [hpc, hqc]; exact ⟨fun h => (Di.loopless _ h).elim, fun h => (G.loopless _ h).elim⟩
      have hlab_W1 : IsCyclicLabeling M.src M.tgt {w | w ∈ W₁} labO := fun e hs ht => by
        have h1 := hW_ne _ (Finset.mem_inter.mp hs).1
        have h2 := hW_ne _ (Finset.mem_inter.mp ht).1
        exact hlabO e (by simp [h1.1, h1.2.1, h1.2.2.1]) (by simp [h2.1, h2.2.1, h2.2.2.1])
      -- Solve `W₁` on `U_tri` matching `col₂` on `{pole, c, v}` via Theorem 6!
      have hcol1_ex : ∃ col₁ : M.Vertex → Fin 2,
          col₁ pole = col₂ pole ∧ col₁ c = col₂ c ∧ col₁ v = col₂ v ∧ G.IsAcyclicColoringOn S₁ 2 col₁ := by
        have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun ⟨m, hm⟩ => by interval_cases m <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hfin2 (col₂ v) with hv0 | hv1
        · let U' := U_tri.perm U_tri.hbc U_tri.hca U_tri.hab (by
            ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inr h1)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inl h3))),
              fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim (fun h3 => Or.inr (Or.inr h3)) Or.inl)⟩)
          obtain ⟨c0, hc0c, hc0v, hc0p, hac0, _⟩ := rooted_triDisk_nonconstant_two_dicoloring M hconn hP hS
            W₁.card U' W₁ le_rfl (by rw [U_tri.perm_intVerts]; exact Finset.inter_subset_right) labO hlab_W1
          let col₁ : M.Vertex → Fin 2 := fun w => 1 - c0 w
          refine ⟨col₁, by simp [col₁, hc0p, hcp2], by simp [col₁, hc0c, hc2c], by simp [col₁, hc0v, hv0], fun k => ?_⟩
          have hS1_eq : ({c, v, pole} : Finset M.Vertex) ∪ W₁ = S₁ := by
            ext w; simp only [S₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.elim (fun h' => Or.inl (h'.elim (fun h1 => Or.inr (Or.inl h1))
                (fun h2 => h2.elim (fun h3 => Or.inr (Or.inr h3)) Or.inl))) Or.inr,
              fun h => h.elim (fun h' => Or.inl (h'.elim (fun h1 => Or.inr (Or.inr h1))
                (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inl h3))))) Or.inr⟩
          rw [← hS1_eq]; convert hac0 (1 - k) using 1; ext w; simp only [Finset.mem_filter, col₁]
          rcases hfin2 (c0 w) with h | h <;> rcases hfin2 k with rfl | rfl <;> simp only [h] <;>
            exact ⟨fun ⟨hm, he⟩ => ⟨hm, by revert he; decide⟩, fun ⟨hm, he⟩ => ⟨hm, by revert he; decide⟩⟩
        · let U' := U_tri.perm U_tri.hca.symm U_tri.hbc.symm U_tri.hab.symm (by
            ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.elim Or.inl (fun h2 => h2.elim (fun h3 => Or.inr (Or.inr h3)) (fun h3 => Or.inr (Or.inl h3))),
              fun h => h.elim Or.inl (fun h2 => h2.elim (fun h3 => Or.inr (Or.inr h3)) (fun h3 => Or.inr (Or.inl h3)))⟩)
          obtain ⟨col₁, h1p, h1v, h1c, hac1, _⟩ := rooted_triDisk_nonconstant_two_dicoloring M hconn hP hS
            W₁.card U' W₁ le_rfl (by rw [U_tri.perm_intVerts]; exact Finset.inter_subset_right) labO hlab_W1
          have hS1_eq : ({pole, v, c} : Finset M.Vertex) ∪ W₁ = S₁ := by
            ext w; simp only [S₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.elim (fun h' => Or.inl (h'.elim Or.inl (fun h2 => h2.elim (fun h3 => Or.inr (Or.inr h3)) (fun h3 => Or.inr (Or.inl h3))))) Or.inr,
              fun h => h.elim (fun h' => Or.inl (h'.elim Or.inl (fun h2 => h2.elim (fun h3 => Or.inr (Or.inr h3)) (fun h3 => Or.inr (Or.inl h3))))) Or.inr⟩
          exact ⟨col₁, h1p.trans hcp2.symm, h1c.trans hc2c.symm, h1v.trans hv1.symm, hS1_eq ▸ hac1⟩
      obtain ⟨col₁, h1p, h1c, h1v, hac1G⟩ := hcol1_ex
      have hac1 : Di.IsAcyclicColoringOn S₁ 2 col₁ := fun k w hcyc => by
        have hlift : ∀ p q : M.Vertex, Relation.TransGen (Di.stepIn (S₁.filter fun z => col₁ z = k)) p q →
            Relation.TransGen (G.stepIn (S₁.filter fun z => col₁ z = k)) p q := by
          intro p q htr; induction htr with
          | single h => exact Relation.TransGen.single ⟨h.1, h.2.1, secDigraph_le_toDigraph hS pd i h.2.2⟩
          | tail _ h ih' => exact Relation.TransGen.tail ih' ⟨h.1, h.2.1, secDigraph_le_toDigraph hS pd i h.2.2⟩
        exact hac1G k w (hlift w w hcyc)
      have hunion : S₁ ∪ S₂ = ({a, b, c, x} : Finset M.Vertex) ∪ W := by
        ext w; simp only [S₁, S₂, W₁, W₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (((rfl | rfl | rfl) | ⟨hwW, _⟩) | (hwR | ⟨hwW, _⟩))
          · left; rcases hpole with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
          · left; simp
          · right; exact hvW
          · right; exact hwW
          · left; exact hwR
          · right; exact hwW
        · rintro (hwR | hwW)
          · exact Or.inr (Or.inl hwR)
          · by_cases hwU : w ∈ U_tri.intVerts
            · exact Or.inl (Or.inr ⟨hwW, hwU⟩)
            · exact Or.inr (Or.inr ⟨hwW, hwU⟩)
      have hinter : ∀ w, w ∈ S₁ → w ∈ S₂ → w = pole ∨ w = c ∨ w = v := by
        intro w hw1 hw2
        rcases Finset.mem_union.mp hw1 with hb | hw
        · simpa only [Finset.mem_insert, Finset.mem_singleton] using hb
        · exfalso
          rcases Finset.mem_inter.mp hw with ⟨hwW, hwUi⟩
          rcases Finset.mem_union.mp hw2 with hwR | hwW2
          · have hne := hW_ne w hwW
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
            rcases hwR with h | h | h | h; exact hne.1 h; exact hne.2.1 h; exact hne.2.2.1 h; exact hne.2.2.2 h
          · exact (Finset.mem_sdiff.mp hwW2).2 hwUi
      have hnocross : ∀ u ∈ S₁, u ∉ S₂ → ∀ w ∈ S₂, w ∉ S₁ → ¬ Di.undirAdj u w := by
        intro u hu1 huN2 w hw2 hwN1 hadj
        have hadjG : G.undirAdj u w := hadj.elim (fun h => Or.inl (secDigraph_le_toDigraph hS pd i h))
          (fun h => Or.inr (secDigraph_le_toDigraph hS pd i h))
        have hu_Ui : u ∈ U_tri.intVerts := by
          rcases Finset.mem_union.mp hu1 with hb | hw
          · exfalso; apply huN2; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl
            · exact Finset.mem_union_left _ (by rcases hpole with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
            · exact Finset.mem_union_left _ (by simp)
            · exact Finset.mem_union_right _ hv_W2
          · exact (Finset.mem_inter.mp hw).2
        have hw_nb : w ∉ ({pole, c, v} : Finset M.Vertex) := fun h => hwN1 (Finset.mem_union_left _ h)
        have hw_Uc : w ∈ U_tri.compl.intVerts := (U_tri.mem_compl_intVerts_iff hw_nb).mpr fun hwUi => by
          rcases Finset.mem_union.mp hw2 with hwR | hwW2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
            rcases hwR with rfl | rfl | rfl | rfl
            · rcases hpole with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hw_nb (by simp); exact hopp hwUi
            · rcases hpole with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hopp hwUi; exact hw_nb (by simp)
            · exact hw_nb (by simp)
            · exact hx_nU hwUi
          · exact (Finset.mem_sdiff.mp hwW2).2 hwUi
        obtain ⟨d, hd1, hd2⟩ := exists_dart_of_undirAdj M hS hadjG
        exact U_tri.no_cross_edge hu_Ui hw_Uc d ⟨hd1, hd2⟩
      have htri_Di : Di.undirAdj pole c ∧ Di.undirAdj c v ∧ Di.undirAdj v pole := by
        have h1 := triShore_corners_undirAdj M hS U_tri (by simp) (by simp) U_tri.hab
        have h2 := triShore_corners_undirAdj M hS U_tri (by simp) (by simp) U_tri.hbc
        have h3 := triShore_corners_undirAdj M hS U_tri (by simp) (by simp) U_tri.hca
        have hp_S1 : pole ∈ S₁ := Finset.mem_union_left _ (by simp)
        have hc_S1 : c ∈ S₁ := Finset.mem_union_left _ (by simp)
        have hv_S1 : v ∈ S₁ := Finset.mem_union_left _ (by simp)
        exact ⟨h1.elim (fun h => Or.inl ((hDi_S1 pole hp_S1 c hc_S1).mpr h)) (fun h => Or.inr ((hDi_S1 c hc_S1 pole hp_S1).mpr h)),
          h2.elim (fun h => Or.inl ((hDi_S1 c hc_S1 v hv_S1).mpr h)) (fun h => Or.inr ((hDi_S1 v hv_S1 c hc_S1).mpr h)),
          h3.elim (fun h => Or.inl ((hDi_S1 v hv_S1 pole hp_S1).mpr h)) (fun h => Or.inr ((hDi_S1 pole hp_S1 v hv_S1).mpr h))⟩
      have hac := isAcyclicColoringOn_union_of_tri_cut Di (p := pole) (q := c) (r := v)
        (Finset.mem_union_left _ (by simp)) (Finset.mem_union_left _ (by simp)) (Finset.mem_union_left _ (by simp))
        (Finset.mem_union_left _ (by rcases hpole with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp))
        (Finset.mem_union_left _ (by simp)) (Finset.mem_union_right _ hv_W2)
        hinter hnocross htri_Di.1 htri_Di.2.1 htri_Di.2.2
        col₁ col₂ h1p h1c h1v (by rw [h1p, h1c, hcp2, hc2c]; rintro ⟨h, _⟩; exact absurd h (by decide)) hac1 hac2
      let col : M.Vertex → Fin 2 := fun w => if w ∈ S₁ then col₁ w else col₂ w
      have hcol_S1 : ∀ w ∈ S₁, col w = col₁ w := fun w hw => by simp [col, hw]
      have hcol_S2 : ∀ w ∈ S₂, col w = col₂ w := fun w hw => by
        by_cases hw1 : w ∈ S₁
        · simp only [col, hw1, ↓reduceIte]
          rcases hinter w hw1 hw with rfl | rfl | rfl <;> assumption
        · simp [col, hw1]
      -- Reachability preservation from `S₂` to `S₁ ∪ S₂` for BOTH colors via edge-cut / singleton-cut!
      have hpres_col : ∀ (k : Fin 2) (p q : M.Vertex), p ∈ S₂.filter (fun w => col₂ w = k) →
          q ∈ S₂.filter (fun w => col₂ w = k) →
          (Relation.TransGen (Di.stepIn ((S₁ ∪ S₂).filter fun w => col w = k)) p q ↔
           Relation.TransGen (Di.stepIn (S₂.filter fun w => col₂ w = k)) p q) := by
        intro k p q hp hq
        let Ak := S₂.filter fun w => col₂ w = k
        let Bk := S₁.filter fun w => col₁ w = k
        have hU_eq : (S₁ ∪ S₂).filter (fun w => col w = k) = Ak ∪ Bk := by
          ext w; simp only [Ak, Bk, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hw1 | hw2, hck⟩
            · exact Or.inr ⟨hw1, (hcol_S1 w hw1).symm.trans hck⟩
            · exact Or.inl ⟨hw2, (hcol_S2 w hw2).symm.trans hck⟩
          · rintro (⟨hw2, h2⟩ | ⟨hw1, h1⟩)
            · exact ⟨Or.inr hw2, (hcol_S2 w hw2).trans h2⟩
            · exact ⟨Or.inl hw1, (hcol_S1 w hw1).trans h1⟩
        have hnc_k : ∀ u ∈ Ak, u ∉ Bk → ∀ w ∈ Bk, w ∉ Ak → ¬ Di.undirAdj u w := fun u hu huNB w hw hwNA hadj =>
          hnocross w (Finset.mem_filter.mp hw).1 (fun h => hwNA (Finset.mem_filter.mpr
            ⟨h, (hcol_S2 w h).symm.trans ((hcol_S1 w (Finset.mem_filter.mp hw).1).trans (Finset.mem_filter.mp hw).2)⟩))
            u (Finset.mem_filter.mp hu).1 (fun h => huNB (Finset.mem_filter.mpr
            ⟨h, (hcol_S1 u h).symm.trans ((hcol_S2 u (Finset.mem_filter.mp hu).1).trans (Finset.mem_filter.mp hu).2)⟩)) hadj.symm
        rw [hU_eq]
        have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun ⟨m, hm⟩ => by interval_cases m <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hfin2 k with rfl | rfl <;> rcases hfin2 (col₂ v) with hv0 | hv1
        · -- `k = 0`, `col₂ v = 0`: cut `{c, v}` (edge `htri_Di.2.1`)!
          have hint_cv : ∀ w, w ∈ Ak → w ∈ Bk → w = c ∨ w = v := fun w hwA hwB => by
            rcases hinter w (Finset.mem_filter.mp hwB).1 (Finset.mem_filter.mp hwA).1 with rfl | rfl | rfl
            · have := (Finset.mem_filter.mp hwA).2; rw [hcp2] at this; exact absurd this (by decide)
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases htri_Di.2.1 with hcv | hvc
          · exact transGen_union_of_edge_cut Di hint_cv hnc_k (hac1 0) (fun _ _ => hcv) p hp q hq
          · exact transGen_union_of_edge_cut Di (fun w h1 h2 => (hint_cv w h1 h2).symm) hnc_k (hac1 0) (fun _ _ => hvc) p hp q hq
        · -- `k = 0`, `col₂ v = 1`: singleton cut `{c}`!
          have hint_c : ∀ w, w ∈ Ak → w ∈ Bk → w = c := fun w hwA hwB => by
            rcases hinter w (Finset.mem_filter.mp hwB).1 (Finset.mem_filter.mp hwA).1 with rfl | rfl | rfl
            · have := (Finset.mem_filter.mp hwA).2; rw [hcp2] at this; exact absurd this (by decide)
            · rfl
            · have := (Finset.mem_filter.mp hwA).2; rw [hv1] at this; exact absurd this (by decide)
          exact (transGen_union_of_singleton_cut Di hint_c hnc_k (hac2 0) (hac1 0)).2.1 p hp q hq
        · -- `k = 1`, `col₂ v = 0`: singleton cut `{pole}`!
          have hint_p : ∀ w, w ∈ Ak → w ∈ Bk → w = pole := fun w hwA hwB => by
            rcases hinter w (Finset.mem_filter.mp hwB).1 (Finset.mem_filter.mp hwA).1 with rfl | rfl | rfl
            · rfl
            · have := (Finset.mem_filter.mp hwA).2; rw [hc2c] at this; exact absurd this (by decide)
            · have := (Finset.mem_filter.mp hwA).2; rw [hv0] at this; exact absurd this (by decide)
          exact (transGen_union_of_singleton_cut Di hint_p hnc_k (hac2 1) (hac1 1)).2.1 p hp q hq
        · -- `k = 1`, `col₂ v = 1`: cut `{pole, v}` (edge `htri_Di.2.2`)!
          have hint_pv : ∀ w, w ∈ Ak → w ∈ Bk → w = v ∨ w = pole := fun w hwA hwB => by
            rcases hinter w (Finset.mem_filter.mp hwB).1 (Finset.mem_filter.mp hwA).1 with rfl | rfl | rfl
            · exact Or.inr rfl
            · have := (Finset.mem_filter.mp hwA).2; rw [hc2c] at this; exact absurd this (by decide)
            · exact Or.inl rfl
          rcases htri_Di.2.2 with hvp | hpv
          · exact transGen_union_of_edge_cut Di hint_pv hnc_k (hac1 1) (fun _ _ => hvp) p hp q hq
          · exact transGen_union_of_edge_cut Di (fun w h1 h2 => (hint_pv w h1 h2).symm) hnc_k (hac1 1) (fun _ _ => hpv) p hp q hq
      have ha_S2_1 : a ∈ S₂.filter (fun w => col₂ w = 1) := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), hc2a⟩
      have hb_S2_1 : b ∈ S₂.filter (fun w => col₂ w = 1) := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), hc2b⟩
      have hc_S2_0 : c ∈ S₂.filter (fun w => col₂ w = 0) := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), hc2c⟩
      have hx_S2_0 : x ∈ S₂.filter (fun w => col₂ w = 0) := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), hc2x⟩
      refine ⟨col, (hcol_S2 a (Finset.mem_union_left _ (by simp))).trans hc2a,
        (hcol_S2 b (Finset.mem_union_left _ (by simp))).trans hc2b,
        (hcol_S2 c (Finset.mem_union_left _ (by simp))).trans hc2c,
        (hcol_S2 x (Finset.mem_union_left _ (by simp))).trans hc2x,
        hunion ▸ hac,
        ⟨fun h => hB2.1 ((hpres_col 1 a b ha_S2_1 hb_S2_1).mp (hunion.symm ▸ h)),
         fun h => hB2.2 ((hpres_col 1 b a hb_S2_1 ha_S2_1).mp (hunion.symm ▸ h))⟩, ?_⟩
      cases block_cx
      · exact fun h => hR2 ((hpres_col 0 x c hx_S2_0 hc_S2_0).mp (hunion.symm ▸ h))
      · exact fun h => hR2 ((hpres_col 0 c x hc_S2_0 hx_S2_0).mp (hunion.symm ▸ h))
    -- Check for any `ac`- or `bc`-split inside `W`!
    by_cases hsp_a : ∃ v ∈ W, ∃ U_tri : TriShore M.toCombMap a c v, b ∉ U_tri.intVerts ∧ (W ∩ U_tri.intVerts).Nonempty
    · obtain ⟨v, hvW, U_tri, hbU', hne⟩ := hsp_a
      exact hsplit a b (Or.inl ⟨rfl, rfl⟩) v hvW U_tri hbU' hne
    · by_cases hsp_b : ∃ v ∈ W, ∃ U_tri : TriShore M.toCombMap b c v, a ∉ U_tri.intVerts ∧ (W ∩ U_tri.intVerts).Nonempty
      · obtain ⟨v, hvW, U_tri, haU', hne⟩ := hsp_b
        exact hsplit b a (Or.inr ⟨rfl, rfl⟩) v hvW U_tri haU' hne
      · -- **Base case (no `ac`- or `bc`-split in `W ⊆ secVerts pd i`):**
        -- At most ONE `{a, c}` common neighbor and at most ONE `{b, c}` common neighbor in `W`!
        push Not at hsp_a hsp_b
        have hle1_pole : ∀ (pole opp : M.Vertex) (hpole : (pole = a ∧ opp = b) ∨ (pole = b ∧ opp = a))
            (hpc_ne : pole ≠ c)
            (hno : ∀ v ∈ W, ∀ U_tri : TriShore M.toCombMap pole c v, opp ∉ U_tri.intVerts → W ∩ U_tri.intVerts = ∅),
            ∀ v₁ ∈ W, ∀ v₂ ∈ W, G.undirAdj pole v₁ → G.undirAdj c v₁ → G.undirAdj pole v₂ → G.undirAdj c v₂ →
              v₁ = v₂ := by
          intro pole opp hpole hpc_ne hno v₁ hv1 v₂ hv2 hp1 hc1 hp2 hc2
          by_contra hne
          have hmkU : ∀ v ∈ W, G.undirAdj pole v → G.undirAdj c v →
              ∃ U_tri : TriShore M.toCombMap pole c v, opp ∉ U_tri.intVerts ∧ U_tri.faces ⊆ pd.Sec i := by
            intro v hvW hpv hcv
            have hv_ne := hW_ne v hvW
            have hpc_adj : G.undirAdj pole c := by
              rcases hpole with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact ((hU_def c).mp hcU).1
              · exact ((hU_def c).mp hcU).2
            obtain ⟨d1, hd1⟩ := exists_dart_of_undirAdj M hS hpc_adj
            obtain ⟨d2, hd2⟩ := exists_dart_of_undirAdj M hS hcv
            obtain ⟨d3, hd3⟩ := exists_dart_of_undirAdj M hS hpv.symm
            have hvc : c ≠ v := hv_ne.2.2.1.symm
            have hvp : v ≠ pole := by rcases hpole with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hv_ne.1; exact hv_ne.2.1
            have hopp_nb : opp ∉ ({pole, c, v} : Finset M.Vertex) := by
              rcases hpole with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp [hab_ne.symm, hcb_ne.symm, hv_ne.2.1.symm]
              · simp [hab_ne, hac_ne, hv_ne.1.symm]
            obtain ⟨U_tri, hUopp⟩ := exists_triShore_avoiding M hconn hP hpc_ne hvc hvp d1 d2 d3 hd1 hd2 hd3 opp hopp_nb
            have hc_eq : c = M.vertOf (M.α (pd.p i)) ∨ c = M.vertOf (M.α (pd.p (finSucc pd.hkpos i))) := by
              rcases hcx_cases with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1.symm; exact Or.inr h2.symm
            have ⟨hf, _⟩ := triShore_subset_of_quadSector M hconn hS hab_ne haU hbU pd i hpole hc_eq (hW_sub hvW) U_tri hUopp
            exact ⟨U_tri, hUopp, hf⟩
          obtain ⟨U₁, hU1_opp, hU1_f⟩ := hmkU v₁ hv1 hp1 hc1
          obtain ⟨U₂, hU2_opp, hU2_f⟩ := hmkU v₂ hv2 hp2 hc2
          -- Pick the boundary dart on `{pole, c}` whose `M.α`-face lies OUTSIDE `pd.Sec i`!
          have hd_ex : (∃ d : D, M.vertOf d = pole ∧ M.vertOf (M.α d) = c ∧ M.faceOf (M.α d) ∉ pd.Sec i) ∨
              (∃ d : D, M.vertOf d = c ∧ M.vertOf (M.α d) = pole ∧ M.faceOf (M.α d) ∉ pd.Sec i) := by
            rcases hpole with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hcx_cases with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inl ⟨pd.p i, pd.hp_a i, h1, ((pd.hSec_cross i _).mpr (Or.inl rfl)).2⟩
            · exact Or.inr ⟨M.α (pd.p (finSucc pd.hkpos i)), h2, by rw [M.α_invol]; exact pd.hp_a _,
                ((pd.hSec_cross i _).mpr (Or.inr (Or.inr (Or.inr rfl)))).2⟩
            · exact Or.inr ⟨pd.qMid i, (pd.hqMid_s i).trans h1, pd.hqMid_t i,
                ((pd.hSec_cross i _).mpr (Or.inr (Or.inl rfl))).2⟩
            · exact Or.inl ⟨M.α (pd.qMid (finSucc pd.hkpos i)), pd.hqMid_t _,
                by rw [M.α_invol]; exact (pd.hqMid_s _).trans h2,
                ((pd.hSec_cross i _).mpr (Or.inr (Or.inr (Or.inl rfl)))).2⟩
          have htr : v₂ ∈ U₁.intVerts ∨ v₁ ∈ U₂.intVerts := by
            rcases hd_ex with ⟨d, hd1, hd2, hnot⟩ | ⟨d, hd1, hd2, hnot⟩
            · exact triShore_same_side_trichotomy M hconn hS hne d ⟨hd1, hd2⟩ U₁ U₂
                (fun h => hnot (hU1_f h)) (fun h => hnot (hU2_f h))
            · let U₁' := U₁.perm hpc_ne.symm U₁.hca.symm U₁.hbc.symm (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; exact or_left_comm)
              let U₂' := U₂.perm hpc_ne.symm U₂.hca.symm U₂.hbc.symm (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; exact or_left_comm)
              have h := triShore_same_side_trichotomy M hconn hS hne d ⟨hd1, hd2⟩ U₁' U₂'
                (fun hm => hnot (hU1_f hm)) (fun hm => hnot (hU2_f hm))
              rwa [U₁.perm_intVerts, U₂.perm_intVerts] at h
          rcases htr with h21 | h12
          · exact Finset.notMem_empty v₂ (hno v₁ hv1 U₁ hU1_opp ▸ Finset.mem_inter.mpr ⟨hv2, h21⟩)
          · exact Finset.notMem_empty v₁ (hno v₂ hv2 U₂ hU2_opp ▸ Finset.mem_inter.mpr ⟨hv1, h12⟩)
        have hle1_ac := hle1_pole a b (Or.inl ⟨rfl, rfl⟩) hac_ne hsp_a
        have hle1_bc := hle1_pole b a (Or.inr ⟨rfl, rfl⟩) hcb_ne.symm hsp_b
        -- Pick flexible label `f` avoiding the `≤ 1` `{a, c}` common neighbor and `≤ 1` `{b, c}` common neighbor in `W`!
        let l_ac : ZMod 3 := if h : ∃ v ∈ W, G.undirAdj a v ∧ G.undirAdj c v then labO h.choose else 0
        let l_bc : ZMod 3 := if h : ∃ v ∈ W, G.undirAdj b v ∧ G.undirAdj c v then labO h.choose else 0
        obtain ⟨f, hf_ac, hf_bc⟩ := exists_zmod3_avoiding_two l_ac l_bc
        have hf_no_ac : ∀ v ∈ W, labO v = f → G.undirAdj c v → ¬ G.undirAdj a v := fun v hvW hlf hcv hav => by
          have hex : ∃ w ∈ W, G.undirAdj a w ∧ G.undirAdj c w := ⟨v, hvW, hav, hcv⟩
          have heq := hle1_ac v hvW hex.choose hex.choose_spec.1 hav hcv hex.choose_spec.2.1 hex.choose_spec.2.2
          apply hf_ac; simp only [l_ac, hex, ↓reduceDIte]; exact hlf.symm.trans (congrArg labO heq)
        have hf_no_bc : ∀ v ∈ W, labO v = f → G.undirAdj c v → ¬ G.undirAdj b v := fun v hvW hlf hcv hbv => by
          have hex : ∃ w ∈ W, G.undirAdj b w ∧ G.undirAdj c w := ⟨v, hvW, hbv, hcv⟩
          have heq := hle1_bc v hvW hex.choose hex.choose_spec.1 hbv hcv hex.choose_spec.2.1 hex.choose_spec.2.2
          apply hf_bc; simp only [l_bc, hex, ↓reduceDIte]; exact hlf.symm.trans (congrArg labO heq)
        -- Choose `R, B : ZMod 3` distinct from `f` and from each other depending on `labO x` and `block_cx`!
        let R : ZMod 3 := if labO x ≠ f then labO x else if block_cx then f + 1 else f - 1
        let B : ZMod 3 := if labO x ≠ f then
            (exists_zmod3_avoiding_two f (labO x)).choose
          else if block_cx then f - 1 else f + 1
        have hR_ne_f : R ≠ f := by
          dsimp only [R]; split_ifs with h1 h2
          · exact h1
          · rcases zmod3_cases f with rfl | rfl | rfl <;> decide
          · rcases zmod3_cases f with rfl | rfl | rfl <;> decide
        have hB_ne_f : B ≠ f := by
          dsimp only [B]; split_ifs with h1 h2
          · exact (exists_zmod3_avoiding_two f (labO x)).choose_spec.1
          · rcases zmod3_cases f with rfl | rfl | rfl <;> decide
          · rcases zmod3_cases f with rfl | rfl | rfl <;> decide
        have hR_ne_B : R ≠ B := by
          dsimp only [R, B]; split_ifs with h1 h2
          · exact (exists_zmod3_avoiding_two f (labO x)).choose_spec.2.symm
          · rcases zmod3_cases f with rfl | rfl | rfl <;> decide
          · rcases zmod3_cases f with rfl | rfl | rfl <;> decide
        have hcov3 : ∀ z : ZMod 3, z = f ∨ z = B ∨ z = R := fun z => by
          by_contra h; push Not at h
          have h4 : ({f, B, R, z} : Finset (ZMod 3)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hB_ne_f.symm, hR_ne_f.symm, Ne.symm h.1]),
              Finset.card_insert_of_notMem (by simp [hR_ne_B.symm, Ne.symm h.2.1]),
              Finset.card_pair (Ne.symm h.2.2)]
          have hle : ({f, B, R, z} : Finset (ZMod 3)).card ≤ Fintype.card (ZMod 3) := Finset.card_le_univ _
          rw [ZMod.card] at hle; omega
        let col : M.Vertex → Fin 2 := fun v =>
          if v = a ∨ v = b then 1
          else if v = c ∨ v = x then 0
          else if labO v = B then 1
          else if labO v = R then 0
          else if Di.undirAdj c v then 1 else 0
        have hca : col a = 1 := by simp [col]
        have hcb : col b = 1 := by simp [col]
        have hcc : col c = 0 := by simp [col, hac_ne.symm, hcb_ne]
        have hcx : col x = 0 := by simp [col, hxa, hxb]
        let S_sec : Finset M.Vertex := ({a, b, c, x} : Finset M.Vertex) ∪ W
        have hlab_Di_W : IsCyclicLabelingDigraph Di {v | v ∈ W} labO := fun u v hu hv hadj => by
          have h1 := hW_ne u hu; have h2 := hW_ne v hv
          exact hlabG u v (by simp [h1.1, h1.2.1, h1.2.2.1]) (by simp [h2.1, h2.2.1, h2.2.2.1]) (secDigraph_le_toDigraph hS pd i hadj)
        have hacyc_indep : ∀ (X : Finset M.Vertex), (∀ u ∈ X, ∀ v ∈ X, ¬ Di.adj u v) → Di.IsAcyclic X := fun X hind v hcyc => by
          obtain ⟨m, g, hm, _, _, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp hcyc
          exact hind _ (hst 0 hm).1 _ (hst 0 hm).2.1 (hst 0 hm).2.2
        -- **Blue (`col = 1`)**: `{a, b} ∪ W_B` acyclic AND zero `a ↔ b` paths!
        let Blue := S_sec.filter fun v => col v = 1
        let WB := W.filter fun v => col v = 1
        have hBlue_eq : Blue = ({a, b} : Finset M.Vertex) ∪ WB := by
          ext v; simp only [Blue, WB, S_sec, Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨(rfl | rfl | rfl | rfl) | hvW, hc1⟩
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr rfl)
            · rw [hcc] at hc1; exact absurd hc1 (by decide)
            · rw [hcx] at hc1; exact absurd hc1 (by decide)
            · exact Or.inr ⟨hvW, hc1⟩
          · rintro ((rfl | rfl) | ⟨hvW, hc1⟩)
            · exact ⟨Or.inl (Or.inl rfl), hca⟩
            · exact ⟨Or.inl (Or.inr (Or.inl rfl)), hcb⟩
            · exact ⟨Or.inr hvW, hc1⟩
        have hWB_lab : ∀ v ∈ WB, labO v = B ∨ labO v = f := fun v hv => by
          rcases Finset.mem_filter.mp hv with ⟨hvW, hc1⟩; have hne := hW_ne v hvW
          rcases hcov3 (labO v) with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · exfalso; simp only [col, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, or_self, ↓reduceIte, h, hR_ne_B] at hc1
            exact absurd hc1 (by decide)
        have hWB_f_noab : ∀ v ∈ WB, labO v = f → ∀ h ∈ ({a, b} : Finset M.Vertex), ¬ Di.undirAdj h v := by
          intro v hv hlf h hh hadj
          rcases Finset.mem_filter.mp hv with ⟨hvW, hc1⟩; have hne := hW_ne v hvW
          have hcv : Di.undirAdj c v := by
            by_contra hnc; simp only [col, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, or_self, ↓reduceIte,
              hlf, hB_ne_f.symm, hR_ne_f.symm, hnc] at hc1; exact absurd hc1 (by decide)
          have hcvG : G.undirAdj c v := hcv.elim (fun e => Or.inl (secDigraph_le_toDigraph hS pd i e))
            (fun e => Or.inr (secDigraph_le_toDigraph hS pd i e))
          have hadjG : G.undirAdj h v := hadj.elim (fun e => Or.inl (secDigraph_le_toDigraph hS pd i e))
            (fun e => Or.inr (secDigraph_le_toDigraph hS pd i e))
          rcases Finset.mem_insert.mp hh with rfl | hh'
          · exact hf_no_ac v hvW hlf hcvG hadjG
          · rw [Finset.mem_singleton.mp hh'] at hadjG; exact hf_no_bc v hvW hlf hcvG hadjG
        have hBlue_ac : Di.IsAcyclic Blue := by
          rw [hBlue_eq]
          refine isAcyclic_two_label_with_hubs Di {a, b} WB labO B f
            (fun u v hu hv => hlab_Di_W u v (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1)
            hWB_lab hWB_f_noab
            (hacyc_indep {a, b} fun u hu v hv hadj => by
              have hG := secDigraph_le_toDigraph hS pd i hadj
              rcases Finset.mem_insert.mp hu with hua | hu' <;> rcases Finset.mem_insert.mp hv with hva | hv'
              · rw [hua, hva] at hG; exact G.loopless a hG
              · rw [hua, Finset.mem_singleton.mp hv'] at hG; exact hno_ab (Or.inl hG)
              · rw [Finset.mem_singleton.mp hu', hva] at hG; exact hno_ab (Or.inr hG)
              · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at hG; exact G.loopless b hG)
            (fun h1 hh1 h2 hh2 v hv h1v hv2 => by
              have hvW := (Finset.mem_filter.mp hv).1
              have hnotU := (Finset.mem_filter.mp (hW_sub hvW)).2.2.2.1
              have h1G := secDigraph_le_toDigraph hS pd i h1v
              have h2G := secDigraph_le_toDigraph hS pd i hv2
              rcases Finset.mem_insert.mp hh1 with rfl | hh1' <;> rcases Finset.mem_insert.mp hh2 with rfl | hh2'
              · exact hnd _ v h1G h2G
              · rw [Finset.mem_singleton.mp hh2'] at h2G; exact hnotU ((hU_def v).mpr ⟨Or.inl h1G, Or.inr h2G⟩)
              · rw [Finset.mem_singleton.mp hh1'] at h1G; exact hnotU ((hU_def v).mpr ⟨Or.inr h2G, Or.inl h1G⟩)
              · rw [Finset.mem_singleton.mp hh1'] at h1G; rw [Finset.mem_singleton.mp hh2'] at h2G; exact hnd b v h1G h2G)
        -- Blue `a ↔ b` non-reachability invariant!
        have hBlue_inv : ∀ p q : M.Vertex, Relation.TransGen (Di.stepIn Blue) p q →
            (p = a → q ∈ WB ∧ ((labO q = B ∧ G.adj a q) ∨ (labO q = f ∧ f = B + 1))) ∧
            (p = b → q ∈ WB ∧ ((labO q = B ∧ G.adj b q) ∨ (labO q = f ∧ f = B + 1))) := by
          intro p q htr
          induction htr with
          | @single q h =>
            have hG := secDigraph_le_toDigraph hS pd i h.2.2
            refine ⟨fun hpa => ?_, fun hpb => ?_⟩
            · subst hpa
              have hqa : q ≠ p := fun he => G.loopless p (he ▸ hG)
              have hqb : q ≠ b := fun he => hno_ab (Or.inl (he ▸ hG))
              have hqWB : q ∈ WB := (Finset.mem_union.mp (hBlue_eq ▸ h.2.1)).resolve_left (by simp [hqa, hqb])
              refine ⟨hqWB, Or.inl ⟨?_, hG⟩⟩
              rcases hWB_lab q hqWB with hlB | hlf; exact hlB
              exact (hWB_f_noab q hqWB hlf p (by simp) (Or.inl h.2.2)).elim
            · subst hpb
              have hqa : q ≠ a := fun he => hno_ab (Or.inr (he ▸ hG))
              have hqb : q ≠ p := fun he => G.loopless p (he ▸ hG)
              have hqWB : q ∈ WB := (Finset.mem_union.mp (hBlue_eq ▸ h.2.1)).resolve_left (by simp [hqa, hqb])
              refine ⟨hqWB, Or.inl ⟨?_, hG⟩⟩
              rcases hWB_lab q hqWB with hlB | hlf; exact hlB
              exact (hWB_f_noab q hqWB hlf p (by simp) (Or.inl h.2.2)).elim
          | @tail r q _ hrq ih =>
            have hG := secDigraph_le_toDigraph hS pd i hrq.2.2
            have hstep_pole : ∀ (pole opp : M.Vertex), (pole = a ∧ opp = b) ∨ (pole = b ∧ opp = a) →
                (r ∈ WB ∧ ((labO r = B ∧ G.adj pole r) ∨ (labO r = f ∧ f = B + 1))) →
                q ∈ WB ∧ ((labO q = B ∧ G.adj pole q) ∨ (labO q = f ∧ f = B + 1)) := by
              intro pole opp hpole ⟨hrWB, hrcase⟩
              have hrW := (Finset.mem_filter.mp hrWB).1
              have hnotU := (Finset.mem_filter.mp (hW_sub hrW)).2.2.2.1
              rcases hrcase with ⟨hrB, hpr⟩ | ⟨hrf, hfB1⟩
              · have hq_n_pole : q ≠ pole := fun he => hnd pole r hpr (he ▸ hG)
                have hq_n_opp : q ≠ opp := fun he => by
                  rcases hpole with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hnotU ((hU_def r).mpr ⟨Or.inl hpr, Or.inr (he ▸ hG)⟩)
                  · exact hnotU ((hU_def r).mpr ⟨Or.inr (he ▸ hG), Or.inl hpr⟩)
                have hq_nab : q ∉ ({a, b} : Finset M.Vertex) := by
                  rcases hpole with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hq_n_pole, hq_n_opp]
                have hqWB : q ∈ WB := (Finset.mem_union.mp (hBlue_eq ▸ hrq.2.1)).resolve_left hq_nab
                have hinc := hlab_Di_W r q hrW (Finset.mem_filter.mp hqWB).1 hrq.2.2
                rw [hrB] at hinc
                rcases hWB_lab q hqWB with hlB | hlf
                · exact (zmod3_ne_add_one B (hlB.symm.trans hinc)).elim
                · exact ⟨hqWB, Or.inr ⟨hlf, hlf.symm.trans hinc⟩⟩
              · exfalso
                have hq_nab : q ∉ ({a, b} : Finset M.Vertex) := fun hmem =>
                  hWB_f_noab r hrWB hrf q hmem (Or.inr hrq.2.2)
                have hqWB : q ∈ WB := (Finset.mem_union.mp (hBlue_eq ▸ hrq.2.1)).resolve_left hq_nab
                have hinc := hlab_Di_W r q hrW (Finset.mem_filter.mp hqWB).1 hrq.2.2
                rw [hrf, hfB1] at hinc
                rcases hWB_lab q hqWB with hlB | hlf
                · exact zmod3_ne_add_two B (hinc.symm.trans hlB)
                · rw [hfB1] at hlf; exact zmod3_ne_add_one (B + 1) (hlf.symm.trans hinc)
            exact ⟨fun hpa => hstep_pole a b (Or.inl ⟨rfl, rfl⟩) (ih.1 hpa),
              fun hpb => hstep_pole b a (Or.inr ⟨rfl, rfl⟩) (ih.2 hpb)⟩
        have hno_Blue_ab : ¬ Relation.TransGen (Di.stepIn Blue) a b ∧ ¬ Relation.TransGen (Di.stepIn Blue) b a :=
          ⟨fun h => (hW_ne b (Finset.mem_filter.mp ((hBlue_inv a b h).1 rfl).1).1).2.1 rfl,
           fun h => (hW_ne a (Finset.mem_filter.mp ((hBlue_inv b a h).2 rfl).1).1).1 rfl⟩
        -- **Red (`col = 0`)**: `{c, x} ∪ W_R` acyclic AND chosen direction blocked!
        let Red := S_sec.filter fun v => col v = 0
        let WR := W.filter fun v => col v = 0
        have hRed_eq : Red = ({c, x} : Finset M.Vertex) ∪ WR := by
          ext v; simp only [Red, WR, S_sec, Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨(rfl | rfl | rfl | rfl) | hvW, hc0⟩
            · rw [hca] at hc0; exact absurd hc0 (by decide)
            · rw [hcb] at hc0; exact absurd hc0 (by decide)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨hvW, hc0⟩
          · rintro ((rfl | rfl) | ⟨hvW, hc0⟩)
            · exact ⟨Or.inl (Or.inr (Or.inr (Or.inl rfl))), hcc⟩
            · exact ⟨Or.inl (Or.inr (Or.inr (Or.inr rfl))), hcx⟩
            · exact ⟨Or.inr hvW, hc0⟩
        have hWR_lab : ∀ v ∈ WR, labO v = R ∨ labO v = f := fun v hv => by
          rcases Finset.mem_filter.mp hv with ⟨hvW, hc0⟩; have hne := hW_ne v hvW
          rcases hcov3 (labO v) with h | h | h
          · exact Or.inr h
          · exfalso; simp only [col, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, or_self, ↓reduceIte, h] at hc0
            exact absurd hc0 (by decide)
          · exact Or.inl h
        have hWR_f_noc : ∀ v ∈ WR, labO v = f → ¬ Di.undirAdj c v := fun v hv hlf hcv => by
          rcases Finset.mem_filter.mp hv with ⟨hvW, hc0⟩; have hne := hW_ne v hvW
          simp only [col, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, or_self, ↓reduceIte, hlf, hB_ne_f.symm, hR_ne_f.symm, hcv] at hc0
          exact absurd hc0 (by decide)
        have hlab_Di_xW : IsCyclicLabelingDigraph Di {v | v ∈ ({x} : Finset M.Vertex) ∪ WR} labO := fun u v hu hv hadj => by
          have hnot : ∀ w ∈ ({x} : Finset M.Vertex) ∪ WR, w ∉ ({a, c, b} : Finset M.Vertex) := fun w hw => by
            rcases Finset.mem_union.mp hw with hwx | hwR
            · rw [Finset.mem_singleton.mp hwx]; simp [hxa, hxc, hxb]
            · have hne := hW_ne w (Finset.mem_filter.mp hwR).1; simp [hne.1, hne.2.1, hne.2.2.1]
          exact hlabG u v (hnot u hu) (hnot v hv) (secDigraph_le_toDigraph hS pd i hadj)
        have hc_WR_ac : Di.IsAcyclic (({c} : Finset M.Vertex) ∪ WR) :=
          isAcyclic_two_label_with_hubs Di {c} WR labO R f
            (fun u v hu hv => hlab_Di_W u v (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1)
            hWR_lab
            (fun v hv hlf h hh => by rw [Finset.mem_singleton.mp hh]; exact hWR_f_noc v hv hlf)
            (hacyc_indep {c} fun u hu v hv hadj => by
              rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hadj; exact Di.loopless c hadj)
            (fun h1 hh1 h2 hh2 v _ h1v hv2 => by
              rw [Finset.mem_singleton.mp hh1] at h1v; rw [Finset.mem_singleton.mp hh2] at hv2
              exact hnd c v (secDigraph_le_toDigraph hS pd i h1v) (secDigraph_le_toDigraph hS pd i hv2))
        have hRed_res : Di.IsAcyclic Red ∧
            (if block_cx then ¬ Relation.TransGen (Di.stepIn Red) c x
             else ¬ Relation.TransGen (Di.stepIn Red) x c) := by
          by_cases hxf : labO x ≠ f
          · -- Subcase 1: `labO x = R ≠ f`! Both `¬ c ⇝ x` AND `¬ x ⇝ c` hold!
            have hlxR : labO x = R := by simp [R, hxf]
            have hRed_eq' : Red = ({c} : Finset M.Vertex) ∪ (({x} : Finset M.Vertex) ∪ WR) := by
              rw [hRed_eq]; ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; exact or_assoc
            have hRed_ac : Di.IsAcyclic Red := by
              rw [hRed_eq']
              refine isAcyclic_two_label_with_hubs Di {c} (({x} : Finset M.Vertex) ∪ WR) labO R f hlab_Di_xW ?_ ?_ ?_ ?_
              · intro v hv; rcases Finset.mem_union.mp hv with hx' | hwR
                · rw [Finset.mem_singleton.mp hx']; exact Or.inl hlxR
                · exact hWR_lab v hwR
              · intro v hv hlf h hh; rw [Finset.mem_singleton.mp hh]
                rcases Finset.mem_union.mp hv with hx' | hwR
                · rw [Finset.mem_singleton.mp hx'] at hlf; exact (hxf hlf).elim
                · exact hWR_f_noc v hwR hlf
              · exact hacyc_indep {c} fun u hu v hv hadj => by
                  rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hadj; exact Di.loopless c hadj
              · intro h1 hh1 h2 hh2 v _ h1v hv2
                rw [Finset.mem_singleton.mp hh1] at h1v; rw [Finset.mem_singleton.mp hh2] at hv2
                exact hnd c v (secDigraph_le_toDigraph hS pd i h1v) (secDigraph_le_toDigraph hS pd i hv2)
            -- Invariant 1 (`c ⇝ q` stays in `WR`, never hits `x`!):
            have hcx_inv : ∀ p q : M.Vertex, Relation.TransGen (Di.stepIn Red) p q →
                p = c → q ∈ WR ∧ ((labO q = R ∧ Di.adj c q) ∨ (labO q = f ∧ f = R + 1)) := by
              intro p q htr
              induction htr with
              | @single q h =>
                intro hpc; subst hpc
                have hqc : q ≠ p := fun he => Di.loopless p (he ▸ h.2.2)
                have hqx : q ≠ x := fun he => hno_cx_Di (Or.inl (he ▸ h.2.2))
                have hqWR : q ∈ WR := (Finset.mem_union.mp (hRed_eq ▸ h.2.1)).resolve_left (by simp [hqc, hqx])
                rcases hWR_lab q hqWR with hlR | hlf
                · exact ⟨hqWR, Or.inl ⟨hlR, h.2.2⟩⟩
                · exact (hWR_f_noc q hqWR hlf (Or.inl h.2.2)).elim
              | @tail r q _ hrq ih =>
                intro hpc
                obtain ⟨hrWR, hrcase⟩ := ih hpc
                rcases hrcase with ⟨hrR, hcr⟩ | ⟨hrf, hfR1⟩
                · have hqc : q ≠ c := fun he => hnd c r (secDigraph_le_toDigraph hS pd i hcr) (secDigraph_le_toDigraph hS pd i (he ▸ hrq.2.2))
                  have hqx : q ≠ x := fun he => by
                    have hinc := hlab_Di_xW r q (Finset.mem_union_right _ hrWR) (he ▸ Finset.mem_union_left _ (by simp)) hrq.2.2
                    rw [hrR, he, hlxR] at hinc; exact zmod3_ne_add_one R hinc
                  have hqWR : q ∈ WR := (Finset.mem_union.mp (hRed_eq ▸ hrq.2.1)).resolve_left (by simp [hqc, hqx])
                  have hinc := hlab_Di_xW r q (Finset.mem_union_right _ hrWR) (Finset.mem_union_right _ hqWR) hrq.2.2
                  rw [hrR] at hinc
                  rcases hWR_lab q hqWR with hlR | hlf
                  · exact (zmod3_ne_add_one R (hlR.symm.trans hinc)).elim
                  · exact ⟨hqWR, Or.inr ⟨hlf, hlf.symm.trans hinc⟩⟩
                · exfalso
                  have hqc : q ≠ c := fun he => hWR_f_noc r hrWR hrf (Or.inr (he ▸ hrq.2.2))
                  have hqxW : q ∈ ({x} : Finset M.Vertex) ∪ WR := (Finset.mem_union.mp (hRed_eq' ▸ hrq.2.1)).resolve_left (by simp [hqc])
                  have hinc := hlab_Di_xW r q (Finset.mem_union_right _ hrWR) hqxW hrq.2.2
                  rw [hrf, hfR1] at hinc
                  rcases Finset.mem_union.mp hqxW with hqx | hqWR
                  · rw [Finset.mem_singleton.mp hqx, hlxR] at hinc; exact zmod3_ne_add_two R hinc.symm
                  · rcases hWR_lab q hqWR with hlR | hlf
                    · exact zmod3_ne_add_two R (hinc.symm.trans hlR)
                    · rw [hfR1] at hlf; exact zmod3_ne_add_one (R + 1) (hlf.symm.trans hinc)
            -- Invariant 2 (`x ⇝ q` stays in `WR`, never hits `c`!):
            have hxc_inv : ∀ p q : M.Vertex, Relation.TransGen (Di.stepIn Red) p q →
                p = x → q ∈ WR ∧ labO q = f ∧ f = R + 1 := by
              intro p q htr
              induction htr with
              | @single q h =>
                intro hpx; subst hpx
                have hqc : q ≠ c := fun he => hno_cx_Di (Or.inr (he ▸ h.2.2))
                have hqx : q ≠ p := fun he => Di.loopless p (he ▸ h.2.2)
                have hqWR : q ∈ WR := (Finset.mem_union.mp (hRed_eq ▸ h.2.1)).resolve_left (by simp [hqc, hqx])
                have hinc := hlab_Di_xW p q (Finset.mem_union_left _ (by simp)) (Finset.mem_union_right _ hqWR) h.2.2
                rw [hlxR] at hinc
                rcases hWR_lab q hqWR with hlR | hlf
                · exact (zmod3_ne_add_one R (hlR.symm.trans hinc)).elim
                · exact ⟨hqWR, hlf, hlf.symm.trans hinc⟩
              | @tail r q _ hrq ih =>
                intro hpx; exfalso
                obtain ⟨hrWR, hrf, hfR1⟩ := ih hpx
                have hqc : q ≠ c := fun he => hWR_f_noc r hrWR hrf (Or.inr (he ▸ hrq.2.2))
                have hqxW : q ∈ ({x} : Finset M.Vertex) ∪ WR := (Finset.mem_union.mp (hRed_eq' ▸ hrq.2.1)).resolve_left (by simp [hqc])
                have hinc := hlab_Di_xW r q (Finset.mem_union_right _ hrWR) hqxW hrq.2.2
                rw [hrf, hfR1] at hinc
                rcases Finset.mem_union.mp hqxW with hqx | hqWR
                · rw [Finset.mem_singleton.mp hqx, hlxR] at hinc; exact zmod3_ne_add_two R hinc.symm
                · rcases hWR_lab q hqWR with hlR | hlf
                  · exact zmod3_ne_add_two R (hinc.symm.trans hlR)
                  · rw [hfR1] at hlf; exact zmod3_ne_add_one (R + 1) (hlf.symm.trans hinc)
            refine ⟨hRed_ac, ?_⟩
            cases block_cx
            · exact fun h => (hW_ne c (Finset.mem_filter.mp (hxc_inv x c h rfl).1).1).2.2.1 rfl
            · exact fun h => (hW_ne x (Finset.mem_filter.mp (hcx_inv c x h rfl).1).1).2.2.2 rfl
          · -- Subcase 2 & 3: `labO x = f`!
            have hlxf : labO x = f := not_not.mp hxf
            cases hblk : block_cx
            · -- `block_cx = false`: `R = f - 1`, `x` is a Red SINK (`∀ u ∈ Red, ¬ Di.adj x u`)!
              have hR_val : R = f - 1 := by simp [R, hlxf, hblk]
              have hx_sink : ∀ u ∈ Red, ¬ Di.adj x u := fun u hu hxu => by
                have huc : u ≠ c := fun he => hno_cx_Di (Or.inr (he ▸ hxu))
                have hux : u ≠ x := fun he => Di.loopless x (he ▸ hxu)
                have huWR : u ∈ WR := (Finset.mem_union.mp (hRed_eq ▸ hu)).resolve_left (by simp [huc, hux])
                have hinc := hlab_Di_xW x u (Finset.mem_union_left _ (by simp)) (Finset.mem_union_right _ huWR) hxu
                rw [hlxf] at hinc
                rcases hWR_lab u huWR with hlR | hlf
                · rw [hlR, hR_val] at hinc; rcases zmod3_cases f with rfl | rfl | rfl <;> exact absurd hinc (by decide)
                · exact zmod3_ne_add_one f (hlf.symm.trans hinc)
              refine ⟨fun v₀ hcyc => ?_, fun htr => ?_⟩
              · obtain ⟨L, g, hL_pos, hg0, hgL, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp hcyc
                have hnox : ∀ t < L, g t ∈ ({c} : Finset M.Vertex) ∪ WR := fun t ht => by
                  have hgnx : g t ≠ x := fun he => hx_sink (g (t + 1)) (hst t ht).2.1 (he ▸ (hst t ht).2.2)
                  rcases Finset.mem_union.mp (hRed_eq ▸ (hst t ht).1) with hcx' | hwR
                  · rcases Finset.mem_insert.mp hcx' with h | h
                    · exact Finset.mem_union_left _ (by simp [h])
                    · exact (hgnx (Finset.mem_singleton.mp h)).elim
                  · exact Finset.mem_union_right _ hwR
                refine hc_WR_ac v₀ ((HoleRotation.Digraph.transGen_iff_exists_walk).mpr ⟨L, g, hL_pos, hg0, hgL, fun t ht => ?_⟩)
                refine ⟨hnox t ht, ?_, (hst t ht).2.2⟩
                by_cases hl : t + 1 < L
                · exact hnox (t + 1) hl
                · rw [show t + 1 = L by omega, hgL, ← hg0]; exact hnox 0 hL_pos
              · obtain ⟨L, g, hL_pos, hg0, _, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
                exact hx_sink (g 1) (hst 0 hL_pos).2.1 (hg0 ▸ (hst 0 hL_pos).2.2)
            · -- `block_cx = true`: `R = f + 1`, `x` is a Red SOURCE (`∀ u ∈ Red, ¬ Di.adj u x`)!
              have hR_val : R = f + 1 := by simp [R, hlxf, hblk]
              have hx_src : ∀ u ∈ Red, ¬ Di.adj u x := fun u hu hux => by
                have huc : u ≠ c := fun he => hno_cx_Di (Or.inl (he ▸ hux))
                have hux' : u ≠ x := fun he => Di.loopless x (he ▸ hux)
                have huWR : u ∈ WR := (Finset.mem_union.mp (hRed_eq ▸ hu)).resolve_left (by simp [huc, hux'])
                have hinc := hlab_Di_xW u x (Finset.mem_union_right _ huWR) (Finset.mem_union_left _ (by simp)) hux
                rw [hlxf] at hinc
                rcases hWR_lab u huWR with hlR | hlf
                · rw [hlR, hR_val] at hinc; rcases zmod3_cases f with rfl | rfl | rfl <;> exact absurd hinc (by decide)
                · rw [hlf] at hinc; exact zmod3_ne_add_one f hinc
              refine ⟨fun v₀ hcyc => ?_, fun htr => ?_⟩
              · obtain ⟨L, g, hL_pos, hg0, hgL, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp hcyc
                have hnox : ∀ t < L, g t ∈ ({c} : Finset M.Vertex) ∪ WR := fun t ht => by
                  have hgnx : g t ≠ x := fun he => by
                    by_cases ht0 : t = 0
                    · subst ht0; have hp := hst (L - 1) (by omega); rw [show L - 1 + 1 = L by omega, hgL, ← hg0] at hp
                      exact hx_src (g (L - 1)) hp.1 (he ▸ hp.2.2)
                    · have hp := hst (t - 1) (by omega); rw [show t - 1 + 1 = t by omega] at hp
                      exact hx_src (g (t - 1)) hp.1 (he ▸ hp.2.2)
                  rcases Finset.mem_union.mp (hRed_eq ▸ (hst t ht).1) with hcx' | hwR
                  · rcases Finset.mem_insert.mp hcx' with h | h
                    · exact Finset.mem_union_left _ (by simp [h])
                    · exact (hgnx (Finset.mem_singleton.mp h)).elim
                  · exact Finset.mem_union_right _ hwR
                refine hc_WR_ac v₀ ((HoleRotation.Digraph.transGen_iff_exists_walk).mpr ⟨L, g, hL_pos, hg0, hgL, fun t ht => ?_⟩)
                refine ⟨hnox t ht, ?_, (hst t ht).2.2⟩
                by_cases hl : t + 1 < L
                · exact hnox (t + 1) hl
                · rw [show t + 1 = L by omega, hgL, ← hg0]; exact hnox 0 hL_pos
              · obtain ⟨L, g, hL_pos, _, hgL, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
                have hp := hst (L - 1) (by omega); rw [show L - 1 + 1 = L by omega, hgL] at hp
                exact hx_src (g (L - 1)) hp.1 hp.2.2
        refine ⟨col, hca, hcb, hcc, hcx, fun k => ?_, hno_Blue_ab, hRed_res.2⟩
        rcases k with ⟨kv, hkv⟩; interval_cases kv
        · exact hRed_res.1
        · exact hBlue_ac

/-- **Theorem 7 (`planar_three_path_two_dicoloring` — Integral Acyclic 2-Coloring for ALL Orientations of a 3-Mark Path):**
In ANY connected simple planar oriented combinatorial map `M`, if all defective faces
(`¬ (3 ∣ faceLoad M f)`) meet a 3-vertex path `a — c — b` (`¬ undirAdj a b`), then `M.toDigraph hS`
has an `IsAcyclicColoring _ 2` coloring the ends `a, b` Blue (`1`) and the center `c` Red (`0`)! -/
theorem planar_three_path_two_dicoloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a c b : M.Vertex} (hac_ne : a ≠ c) (hcb_ne : c ≠ b) (hab_ne : a ≠ b)
    (hac : (M.toDigraph hS).undirAdj a c) (hcb : (M.toDigraph hS).undirAdj c b)
    (hno_ab : ¬ (M.toDigraph hS).undirAdj a b)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      ∃ v ∈ ({a, c, b} : Finset M.Vertex), FaceIncident M.toCombMap v f) :
    ∃ col : M.Vertex → Fin 2,
      col a = 1 ∧ col b = 1 ∧ col c = 0 ∧ (M.toDigraph hS).IsAcyclicColoring 2 col := by
  let G := M.toDigraph hS
  have hnd := M.toDigraph_isOriented hS
  let S : Finset M.Vertex := {a, c, b}
  obtain ⟨d_ac, hd_ac⟩ := exists_dart_of_undirAdj M hS hac
  obtain ⟨d_cb, hd_cb⟩ := exists_dart_of_undirAdj M hS hcb
  have hS_conn : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (MarkAdj M.toCombMap S) u v := by
    intro u hu v hv
    have hm_ac : MarkAdj M.toCombMap S a c := ⟨by simp [S], by simp [S], d_ac, hd_ac⟩
    have hm_ca : MarkAdj M.toCombMap S c a := ⟨by simp [S], by simp [S], M.α d_ac, hd_ac.2, by rw [M.α_invol]; exact hd_ac.1⟩
    have hm_cb : MarkAdj M.toCombMap S c b := ⟨by simp [S], by simp [S], d_cb, hd_cb⟩
    have hm_bc : MarkAdj M.toCombMap S b c := ⟨by simp [S], by simp [S], M.α d_cb, hd_cb.2, by rw [M.α_invol]; exact hd_cb.1⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hm_ac
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hm_ac) hm_cb
    · exact Relation.ReflTransGen.single hm_ca
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hm_cb
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hm_bc) hm_ca
    · exact Relation.ReflTransGen.single hm_bc
    · exact Relation.ReflTransGen.refl
  obtain ⟨labO, hlabO⟩ := exists_cyclicLabeling_of_connected_marks M hconn hP S hS_conn hdef
  have hlabG : IsCyclicLabelingDigraph G {v | v ∉ S} labO := (isCyclicLabeling_iff_digraph M hS _ labO).mp hlabO
  let U : Finset M.Vertex := Finset.univ.filter fun v => G.undirAdj a v ∧ G.undirAdj b v
  have hU_def : ∀ v : M.Vertex, v ∈ U ↔ G.undirAdj a v ∧ G.undirAdj b v := fun v => by simp [U]
  have hcU : c ∈ U := (hU_def c).mpr ⟨hac, hcb.symm⟩
  have haU : a ∉ U := fun h => by
    obtain ⟨d, h1, h2⟩ := exists_dart_of_undirAdj M hS ((hU_def a).mp h).1; exact hS.1 d (h1.trans h2.symm)
  have hbU : b ∉ U := fun h => by
    obtain ⟨d, h1, h2⟩ := exists_dart_of_undirAdj M hS ((hU_def b).mp h).2; exact hS.1 d (h1.trans h2.symm)
  by_cases hU_ge2 : 2 ≤ U.card
  · -- **`p ≥ 1` (`U.card ≥ 2`):** cyclic two-pole sector decomposition anchored at `c = vp 0`!
    obtain ⟨pd⟩ := exists_two_pole_sector_data M hconn hP hS hab_ne U hU_def hcU hU_ge2
    let succK := finSucc pd.hkpos
    let predK := finPred pd.hkpos
    let vp : Fin pd.k → M.Vertex := fun i => M.vertOf (M.α (pd.p i))
    let i0 : Fin pd.k := ⟨0, pd.hkpos⟩
    let ilast : Fin pd.k := predK i0
    let i1 : Fin pd.k := succK i0
    have hvp0 : vp i0 = c := pd.hp0
    have hi0_ne_ilast : i0 ≠ ilast := (finPred_ne_self pd.hk2 i0).symm
    have hi0_ne_i1 : i0 ≠ i1 := (finSucc_ne_self pd.hk2 i0).symm
    have hsucc_ilast : succK ilast = i0 := finSucc_finPred pd.hkpos i0
    have hvp_ne_a : ∀ m : Fin pd.k, vp m ≠ a := fun m h => haU (h ▸ pd.hp_tgt m)
    have hvp_ne_b : ∀ m : Fin pd.k, vp m ≠ b := fun m h => hbU (h ▸ pd.hp_tgt m)
    have hmod2_succ : pd.k = 2 → ∀ m₁ m₂ : Fin pd.k, m₁ ≠ m₂ → succK m₁ = m₂ := by
      intro hk2_eq m₁ m₂ hne
      apply Fin.ext; dsimp only [succK, finSucc]
      have h1 : m₁.1 < 2 := hk2_eq ▸ m₁.2
      have h2 : m₂.1 < 2 := hk2_eq ▸ m₂.2
      have hnv : m₁.1 ≠ m₂.1 := fun h => hne (Fin.ext h)
      have hgoal : (m₁.1 + 1) % 2 = m₂.1 := by omega
      exact (congrArg (fun n => (m₁.1 + 1) % n) hk2_eq).trans hgoal
    -- Helper: glue compatible sector colorings via `isAcyclic_of_piece_boundary_dag`!
    have hglue_global : ∀ (colK : M.Vertex → Fin 2) (colS : Fin pd.k → M.Vertex → Fin 2),
        colK a = 1 → colK b = 1 → colK c = 0 →
        (∀ i v, v ∈ secBdry pd i → colS i v = colK v) →
        (∀ i, (secDigraph hS pd i).IsAcyclicColoringOn (secBdry pd i ∪ secVerts pd i) 2 (colS i)) →
        (∃ ordR : {v : M.Vertex // v ∈ (({a, b} : Finset M.Vertex) ∪ U).filter fun v => colK v = 0} ≃
            Fin ((({a, b} : Finset M.Vertex) ∪ U).filter fun v => colK v = 0).card,
          ∀ (i : Fin pd.k) (u v : M.Vertex)
            (hu : u ∈ (({a, b} : Finset M.Vertex) ∪ U).filter fun v => colK v = 0)
            (hv : v ∈ (({a, b} : Finset M.Vertex) ∪ U).filter fun v => colK v = 0),
            Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => colS i w = 0)) u v →
            (ordR ⟨u, hu⟩).1 < (ordR ⟨v, hv⟩).1) →
        (∃ ordB : {v : M.Vertex // v ∈ (({a, b} : Finset M.Vertex) ∪ U).filter fun v => colK v = 1} ≃
            Fin ((({a, b} : Finset M.Vertex) ∪ U).filter fun v => colK v = 1).card,
          ∀ (i : Fin pd.k) (u v : M.Vertex)
            (hu : u ∈ (({a, b} : Finset M.Vertex) ∪ U).filter fun v => colK v = 1)
            (hv : v ∈ (({a, b} : Finset M.Vertex) ∪ U).filter fun v => colK v = 1),
            Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => colS i w = 1)) u v →
            (ordB ⟨u, hu⟩).1 < (ordB ⟨v, hv⟩).1) →
        ∃ col : M.Vertex → Fin 2, col a = 1 ∧ col b = 1 ∧ col c = 0 ∧ G.IsAcyclicColoring 2 col := by
      intro colK colS hKa hKb hKc hagree hsec_ac ⟨ordR, hbdryR⟩ ⟨ordB, hbdryB⟩
      let K_all : Finset M.Vertex := ({a, b} : Finset M.Vertex) ∪ U
      let col : M.Vertex → Fin 2 := fun v =>
        if v ∈ K_all then colK v
        else if h : ∃ i : Fin pd.k, v ∈ secVerts pd i then colS h.choose v else 0
      have hcol_K : ∀ v ∈ K_all, col v = colK v := fun v hv => by simp [col, hv]
      have hcol_sec : ∀ (i : Fin pd.k) (v : M.Vertex), v ∈ secBdry pd i ∪ secVerts pd i → col v = colS i v := by
        intro i v hv
        rcases Finset.mem_union.mp hv with hb | hs
        · have hvK : v ∈ K_all := by
            simp only [secBdry, Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl
            · exact Finset.mem_union_left _ (by simp)
            · exact Finset.mem_union_left _ (by simp)
            · exact Finset.mem_union_right _ (pd.hp_tgt i)
            · exact Finset.mem_union_right _ (pd.hp_tgt (succK i))
          exact (hcol_K v hvK).trans (hagree i v hb).symm
        · have hvNK : v ∉ K_all := by
            have h := (Finset.mem_filter.mp hs).2; simp [K_all, h.1, h.2.1, h.2.2.1]
          have hex : ∃ j : Fin pd.k, v ∈ secVerts pd j := ⟨i, hs⟩
          have hch : hex.choose = i := by
            by_contra hne; exact Finset.disjoint_left.mp (secVerts_disjoint pd _ _ hne) hex.choose_spec hs
          simp only [col, hvNK, ↓reduceIte, hex, ↓reduceDIte, hch]
      -- Apply `isAcyclic_of_piece_boundary_dag` uniformly to color `k_col ∈ {0, 1}`!
      have hcol_ac : ∀ (k_col : Fin 2)
          (ordK : {v : M.Vertex // v ∈ K_all.filter fun v => colK v = k_col} ≃ Fin (K_all.filter fun v => colK v = k_col).card),
          (∀ (i : Fin pd.k) (u v : M.Vertex)
            (hu : u ∈ K_all.filter fun v => colK v = k_col)
            (hv : v ∈ K_all.filter fun v => colK v = k_col),
            Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => colS i w = k_col)) u v →
            (ordK ⟨u, hu⟩).1 < (ordK ⟨v, hv⟩).1) →
          G.IsAcyclic (Finset.univ.filter fun v => col v = k_col) := by
        intro k_col ordK hbdryK
        let K_c := K_all.filter fun v => colK v = k_col
        let I_c : Fin pd.k → Finset M.Vertex := fun i => (secVerts pd i).filter fun v => colS i v = k_col
        -- Inside `secDigraph pd i`, `stepIn (K_c ∪ I_c i)` equals `stepIn ((secBdry pd i ∪ secVerts pd i).filter (colS i = k_col))`!
        have hstep_eq : ∀ (i : Fin pd.k) (u v : M.Vertex),
            (secDigraph hS pd i).stepIn (K_c ∪ I_c i) u v →
            (secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => colS i w = k_col) u v := by
          rintro i u v ⟨hu, hv, hadj⟩
          obtain ⟨huS, hvS⟩ := secDigraph_endpoints hS pd i hadj
          have hcu : colS i u = k_col := by
            rcases Finset.mem_union.mp hu with hK | hI
            · rcases Finset.mem_filter.mp hK with ⟨hKa', hck⟩
              exact (hcol_sec i u huS).symm.trans ((hcol_K u hKa').trans hck)
            · exact (Finset.mem_filter.mp hI).2
          have hcv : colS i v = k_col := by
            rcases Finset.mem_union.mp hv with hK | hI
            · rcases Finset.mem_filter.mp hK with ⟨hKa', hck⟩
              exact (hcol_sec i v hvS).symm.trans ((hcol_K v hKa').trans hck)
            · exact (Finset.mem_filter.mp hI).2
          exact ⟨Finset.mem_filter.mpr ⟨huS, hcu⟩, Finset.mem_filter.mpr ⟨hvS, hcv⟩, hadj⟩
        have htr_sub : ∀ (i : Fin pd.k) (u v : M.Vertex),
            Relation.TransGen ((secDigraph hS pd i).stepIn (K_c ∪ I_c i)) u v →
            Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => colS i w = k_col)) u v := by
          intro i u v htr
          induction htr with
          | single h => exact Relation.TransGen.single (hstep_eq i _ _ h)
          | tail _ h ih => exact Relation.TransGen.tail ih (hstep_eq i _ _ h)
        refine isAcyclic_of_piece_boundary_dag G (Finset.univ.filter fun v => col v = k_col) K_c I_c
          (fun i j hij => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (secVerts_disjoint pd i j hij))
          (fun i => secDigraph hS pd i) ?_ (fun i v hcyc => hsec_ac i k_col v (htr_sub i v v hcyc)) ordK
          (fun i u v hu hv htr => hbdryK i u v hu hv (htr_sub i u v htr))
        intro u hu v hv hadj
        obtain ⟨i, hadji⟩ := edge_mem_some_secDigraph hS pd hadj
        obtain ⟨huS, hvS⟩ := secDigraph_endpoints hS pd i hadji
        have hmem_KI : ∀ w, w ∈ secBdry pd i ∪ secVerts pd i → col w = k_col → w ∈ K_c ∪ I_c i := fun w hwS hcw => by
          rcases Finset.mem_union.mp hwS with hb | hs
          · have hwK : w ∈ K_all := by
              simp only [secBdry, Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl | rfl | rfl
              · exact Finset.mem_union_left _ (by simp)
              · exact Finset.mem_union_left _ (by simp)
              · exact Finset.mem_union_right _ (pd.hp_tgt i)
              · exact Finset.mem_union_right _ (pd.hp_tgt (succK i))
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwK, (hcol_K w hwK).symm.trans hcw⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, (hcol_sec i w hwS).symm.trans hcw⟩)
        exact ⟨i, hmem_KI u huS (Finset.mem_filter.mp hu).2, hmem_KI v hvS (Finset.mem_filter.mp hv).2, hadji⟩
      refine ⟨col, (hcol_K a (Finset.mem_union_left _ (by simp))).trans hKa,
        (hcol_K b (Finset.mem_union_left _ (by simp))).trans hKb,
        (hcol_K c (Finset.mem_union_right _ hcU)).trans hKc, fun k_col => ?_⟩
      rcases k_col with ⟨kv, hkv⟩; interval_cases kv
      · exact hcol_ac 0 ordR hbdryR
      · exact hcol_ac 1 ordB hbdryB
    -- Helper: convert any acyclic digraph `H` on a Finset `K` to an order `ordK` strictly increasing on `H.adj`!
    have hord_of_acyc : ∀ (K : Finset M.Vertex) (H : HoleRotation.Digraph M.Vertex), H.IsAcyclic K →
        ∃ ordK : {v : M.Vertex // v ∈ K} ≃ Fin K.card,
          ∀ (u v : M.Vertex) (hu : u ∈ K) (hv : v ∈ K),
            Relation.TransGen (H.stepIn K) u v → (ordK ⟨u, hu⟩).1 < (ordK ⟨v, hv⟩).1 := by
      intro K H hHac
      obtain ⟨ordK, hordK⟩ := exists_topological_order_on_finset H K hHac
      refine ⟨ordK, fun u v hu hv htr => ?_⟩
      induction htr with
      | single h => exact hordK ⟨u, hu⟩ ⟨_, h.2.1⟩ h.2.2
      | tail _ h ih => exact lt_trans (ih h.1) (hordK ⟨_, h.1⟩ ⟨_, h.2.1⟩ h.2.2)
    -- Helper: build an order on `K ⊆ U` from an oriented cycle relation `R : Fin pd.k → Fin pd.k → Prop` satisfying `isAcyclic_oriented_cycle`!
    have hord_of_cyc : ∀ (K : Finset M.Vertex) (hKU : K ⊆ U) (R : Fin pd.k → Fin pd.k → Prop),
        (∀ u v : Fin pd.k, R u v → v = succK u ∨ u = succK v) →
        (∀ u v : Fin pd.k, R u v → ¬ R v u) →
        (∃ j₁ : Fin pd.k, ¬ R j₁ (succK j₁)) →
        (∃ j₂ : Fin pd.k, ¬ R (succK j₂) j₂) →
        ∃ ordK : {v : M.Vertex // v ∈ K} ≃ Fin K.card,
          ∀ (m₁ m₂ : Fin pd.k) (h1 : vp m₁ ∈ K) (h2 : vp m₂ ∈ K), R m₁ m₂ →
            (ordK ⟨vp m₁, h1⟩).1 < (ordK ⟨vp m₂, h2⟩).1 := by
      intro K hKU R hce hori hm1 hm2
      let H : HoleRotation.Digraph M.Vertex :=
        { adj := fun u v => ∃ m₁ m₂ : Fin pd.k, vp m₁ = u ∧ vp m₂ = v ∧ R m₁ m₂
          loopless := fun u ⟨m₁, m₂, h1, h2, hR⟩ =>
            hori m₁ m₁ (pd.hvp_inj (h1.trans h2.symm) ▸ hR) (pd.hvp_inj (h1.trans h2.symm) ▸ hR) }
      have hH_ac : H.IsAcyclic K := fun v₀ hcyc => by
        obtain ⟨m₀, hm₀⟩ := pd.hvp_surj v₀ (hKU (by
          obtain ⟨L, f, hL, hf0, _, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp hcyc
          exact hf0 ▸ (hst 0 hL).1))
        have hlift : ∀ x y : M.Vertex, Relation.TransGen (H.stepIn K) x y →
            ∀ mx my : Fin pd.k, vp mx = x → vp my = y → Relation.TransGen R mx my := by
          intro x y htr; induction htr with
          | single h =>
            intro mx my hmx hmy
            obtain ⟨a1, a2, ha1, ha2, hR⟩ := h.2.2
            rw [pd.hvp_inj (hmx.trans ha1.symm), pd.hvp_inj (hmy.trans ha2.symm)]
            exact Relation.TransGen.single hR
          | @tail r y _ hry ih =>
            intro mx my hmx hmy
            obtain ⟨a1, a2, ha1, ha2, hR⟩ := hry.2.2
            exact Relation.TransGen.tail (ih mx a1 hmx ha1) (pd.hvp_inj (hmy.trans ha2.symm) ▸ hR)
        exact isAcyclic_oriented_cycle pd.hk2 R hce hori hm1 hm2 m₀ (hlift v₀ v₀ hcyc m₀ m₀ hm₀ hm₀)
      obtain ⟨ordK, hordK⟩ := hord_of_acyc K H hH_ac
      exact ⟨ordK, fun m₁ m₂ h1 h2 hR => hordK (vp m₁) (vp m₂) h1 h2 (Relation.TransGen.single ⟨h1, h2, m₁, m₂, rfl, rfl, hR⟩)⟩
    -- **CASE SPLIT: Case I (at least one non-diagonal end disk) vs Case II (both end disks diagonal, so `k ≥ 3`)!**
    by_cases hcase1 : ¬ hasDiag pd i0 ∨ ¬ hasDiag pd ilast
    · -- **CASE I: `¬ hasDiag pd i0 ∨ ¬ hasDiag pd ilast`!**
      -- Pick the designated non-diagonal end sector `e_nd ∈ {i0, ilast}`!
      obtain ⟨e_nd, he_nd_end, he_nd_nodiag⟩ : ∃ e_nd : Fin pd.k, (e_nd = i0 ∨ e_nd = ilast) ∧ ¬ hasDiag pd e_nd := by
        rcases hcase1 with h | h; exact ⟨i0, Or.inl rfl, h⟩; exact ⟨ilast, Or.inr rfl, h⟩
      -- Helper: for any end sector `e ∈ {i0, ilast}`, get its `{c, x}` identity!
      have hend_cx : ∀ e : Fin pd.k, e = i0 ∨ e = ilast →
          ∃ x : M.Vertex, x ≠ c ∧ ({vp e, vp (succK e)} : Finset M.Vertex) = {c, x} := fun e he => by
        rcases he with rfl | rfl
        · exact ⟨vp i1, fun h => hi0_ne_i1 (pd.hvp_inj (hvp0.trans h.symm)), by rw [hvp0]⟩
        · exact ⟨vp ilast, fun h => hi0_ne_ilast (pd.hvp_inj (hvp0.trans h.symm)), by rw [hsucc_ilast, hvp0]; ext v; simp; tauto⟩
      -- Color all sectors `i ≠ e_nd` FIRST, recording for each `i ≠ e_nd` its allowed direction on `{i, succK i}`!
      have hoth_col : ∀ i : Fin pd.k, i ≠ e_nd →
          ∃ (col_i : M.Vertex → Fin 2) (dir_fwd dir_bwd : Prop),
            ¬ (dir_fwd ∧ dir_bwd) ∧
            col_i a = 1 ∧ col_i b = 1 ∧ col_i (vp i) = 0 ∧ col_i (vp (succK i)) = 0 ∧
            (secDigraph hS pd i).IsAcyclicColoringOn (secBdry pd i ∪ secVerts pd i) 2 col_i ∧
            (¬ Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => col_i w = 1)) a b ∧
             ¬ Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => col_i w = 1)) b a) ∧
            (Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => col_i w = 0)) (vp i) (vp (succK i)) → dir_fwd) ∧
            (Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => col_i w = 0)) (vp (succK i)) (vp i) → dir_bwd) := by
        intro i hi_ne
        by_cases hmid : vp i ≠ c ∧ vp (succK i) ≠ c
        · obtain ⟨col_i, h1, h2, h3, h4, hac, hB, hR⟩ :=
            middle_strip_normal_coloring M hS haU hbU hU_def hno_ab pd i hmid.1 hmid.2 hcU labO hlabO
          exact ⟨col_i, (secDigraph hS pd i).adj (vp i) (vp (succK i)), (secDigraph hS pd i).adj (vp (succK i)) (vp i),
            fun ⟨h1', h2'⟩ => hnd _ _ (secDigraph_le_toDigraph hS pd i h1') (secDigraph_le_toDigraph hS pd i h2'),
            h1, h2, h3, h4, hac, hB,
            fun h => hR (vp i) (by simp [vp]) (vp (succK i)) (by simp [vp, succK]) h,
            fun h => hR (vp (succK i)) (by simp [vp, succK]) (vp i) (by simp [vp]) h⟩
        · by_cases hdiag_i : hasDiag pd i
          · obtain ⟨col_i, h1, h2, h3, h4, hac, hB, hR⟩ :=
              diag_endDisk_normal_coloring M hconn hP hS hab_ne haU hbU hcU hno_ab pd i hdiag_i labO hlabO
            exact ⟨col_i, (secDigraph hS pd i).adj (vp i) (vp (succK i)), (secDigraph hS pd i).adj (vp (succK i)) (vp i),
              fun ⟨h1', h2'⟩ => hnd _ _ (secDigraph_le_toDigraph hS pd i h1') (secDigraph_le_toDigraph hS pd i h2'),
              h1, h2, h3, h4, hac, hB,
              fun h => hR (vp i) (by simp [vp]) (vp (succK i)) (by simp [vp, succK]) h,
              fun h => hR (vp (succK i)) (by simp [vp, succK]) (vp i) (by simp [vp]) h⟩
          · -- The other end disk is ALSO non-diagonal! Run `nondiag_endDisk_ind` with `block_cx := true` (blocks `c ⇝ x`)!
            have hi_end : i = i0 ∨ i = ilast := by
              by_contra hnot; push Not at hnot; apply hmid
              refine ⟨fun h => hnot.1 (pd.hvp_inj (h.trans hvp0.symm)), fun h => hnot.2 ?_⟩
              have hs0 : succK i = i0 := pd.hvp_inj (h.trans hvp0.symm)
              change i = predK i0; rw [← finPred_finSucc pd.hkpos i]; exact congrArg predK hs0
            obtain ⟨x, hxc, hsec_cx⟩ := hend_cx i hi_end
            have hS_eq : ({a, b, c, x} : Finset M.Vertex) ∪ secVerts pd i = secBdry pd i ∪ secVerts pd i := by
              ext w; simp only [secBdry, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
              have hcxw : (w = M.vertOf (M.α (pd.p i)) ∨ w = M.vertOf (M.α (pd.p (finSucc pd.hkpos i)))) ↔ (w = c ∨ w = x) := by
                have := Finset.ext_iff.mp hsec_cx w
                simpa only [vp, succK, Finset.mem_insert, Finset.mem_singleton] using this
              constructor
              · rintro ((rfl | rfl | rfl | rfl) | hw)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr (Or.inl rfl))
                · exact Or.inl (Or.inr (Or.inr (hcxw.mpr (Or.inl rfl))))
                · exact Or.inl (Or.inr (Or.inr (hcxw.mpr (Or.inr rfl))))
                · exact Or.inr hw
              · rintro ((rfl | rfl | h3 | h4) | hw)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr (Or.inl rfl))
                · exact Or.inl (Or.inr (Or.inr (hcxw.mp (Or.inl h3))))
                · exact Or.inl (Or.inr (Or.inr (hcxw.mp (Or.inr h4))))
                · exact Or.inr hw
            obtain ⟨col_i, h1, h2, h3, h4, hac, hB, hR⟩ :=
              nondiag_endDisk_ind M hconn hP hS hac_ne hcb_ne hab_ne haU hbU hcU hU_def hno_ab pd i
                hsec_cx hxc hdiag_i labO hlabO true (secVerts pd i).card (secVerts pd i) le_rfl (Finset.Subset.refl _)
            rw [hS_eq] at hac hB hR
            rcases hi_end with rfl | rfl
            · -- `i = i0`: `vp i0 = c`, `vp i1 = x` (`hR` blocks `c ⇝ x` = forward!)
              have hx_eq : x = vp i1 := by
                have hm : vp i1 ∈ ({c, x} : Finset M.Vertex) := hsec_cx ▸ (by simp [i1])
                rcases Finset.mem_insert.mp hm with h | h
                · exact (hi0_ne_i1 (pd.hvp_inj (hvp0.trans h.symm))).elim
                · exact (Finset.mem_singleton.mp h).symm
              exact ⟨col_i, False, True, fun h => h.1, h1, h2, hvp0.symm ▸ h3, hx_eq ▸ h4, hac, hB,
                fun h => hR (by rwa [hvp0, ← hx_eq] at h), fun _ => trivial⟩
            · -- `i = ilast`: `vp ilast = x`, `vp (succK ilast) = c` (`hR` blocks `c ⇝ x` = backward!)
              have hx_eq : x = vp ilast := by
                have hm : vp ilast ∈ ({c, x} : Finset M.Vertex) := hsec_cx ▸ (by simp)
                rcases Finset.mem_insert.mp hm with h | h
                · exact (hi0_ne_ilast (pd.hvp_inj (hvp0.trans h.symm))).elim
                · exact (Finset.mem_singleton.mp h).symm
              exact ⟨col_i, True, False, fun h => h.2, h1, h2, hx_eq ▸ h4, (hsucc_ilast.symm ▸ hvp0).symm ▸ h3, hac, hB,
                fun _ => trivial, fun h => hR (by rwa [hsucc_ilast, hvp0, ← hx_eq] at h)⟩
      -- Decide whether to block `e_nd → succK e_nd` (`block_fwd = true`) or `succK e_nd → e_nd` (`block_fwd = false`)!
      -- If `∀ i ≠ e_nd, dir_fwd i`, then block `e_nd → succK e_nd` (`block_fwd = true`); else block `succK e_nd → e_nd`!
      let dirF : ∀ i : Fin pd.k, i ≠ e_nd → Prop := fun i h => (hoth_col i h).choose_spec.choose
      let dirB : ∀ i : Fin pd.k, i ≠ e_nd → Prop := fun i h => (hoth_col i h).choose_spec.choose_spec.choose
      have hoth_spec : ∀ (i : Fin pd.k) (h : i ≠ e_nd),
          ¬ (dirF i h ∧ dirB i h) ∧
          (hoth_col i h).choose a = 1 ∧ (hoth_col i h).choose b = 1 ∧
          (hoth_col i h).choose (vp i) = 0 ∧ (hoth_col i h).choose (vp (succK i)) = 0 ∧
          (secDigraph hS pd i).IsAcyclicColoringOn (secBdry pd i ∪ secVerts pd i) 2 (hoth_col i h).choose ∧
          (¬ Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => (hoth_col i h).choose w = 1)) a b ∧
           ¬ Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => (hoth_col i h).choose w = 1)) b a) ∧
          (Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => (hoth_col i h).choose w = 0)) (vp i) (vp (succK i)) → dirF i h) ∧
          (Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => (hoth_col i h).choose w = 0)) (vp (succK i)) (vp i) → dirB i h) :=
        fun i h => (hoth_col i h).choose_spec.choose_spec.choose_spec
      let all_fwd : Bool := decide (∀ (i : Fin pd.k) (h : i ≠ e_nd), dirF i h)
      -- Choose `block_cx` for `e_nd` so `all_fwd = true` blocks `e_nd → succK e_nd` and `all_fwd = false` blocks `succK e_nd → e_nd`!
      obtain ⟨x_nd, hxnd_c, hsec_nd⟩ := hend_cx e_nd he_nd_end
      let blk_nd : Bool := if e_nd = i0 then all_fwd else !all_fwd
      obtain ⟨col_nd, hnda, hndb, hndc, hndx, hnd_ac, hnd_B, hnd_R⟩ :=
        nondiag_endDisk_ind M hconn hP hS hac_ne hcb_ne hab_ne haU hbU hcU hU_def hno_ab pd e_nd
          hsec_nd hxnd_c he_nd_nodiag labO hlabO blk_nd (secVerts pd e_nd).card (secVerts pd e_nd) le_rfl (Finset.Subset.refl _)
      have hS_nd_eq : ({a, b, c, x_nd} : Finset M.Vertex) ∪ secVerts pd e_nd = secBdry pd e_nd ∪ secVerts pd e_nd := by
        ext w; simp only [secBdry, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        have hcxw : (w = M.vertOf (M.α (pd.p e_nd)) ∨ w = M.vertOf (M.α (pd.p (finSucc pd.hkpos e_nd)))) ↔ (w = c ∨ w = x_nd) := by
          have := Finset.ext_iff.mp hsec_nd w
          simpa only [vp, succK, Finset.mem_insert, Finset.mem_singleton] using this
        constructor
        · rintro ((rfl | rfl | rfl | rfl) | hw)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (hcxw.mpr (Or.inl rfl))))
          · exact Or.inl (Or.inr (Or.inr (hcxw.mpr (Or.inr rfl))))
          · exact Or.inr hw
        · rintro ((rfl | rfl | h3 | h4) | hw)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (hcxw.mp (Or.inl h3))))
          · exact Or.inl (Or.inr (Or.inr (hcxw.mp (Or.inr h4))))
          · exact Or.inr hw
      rw [hS_nd_eq] at hnd_ac hnd_B hnd_R
      -- Check `col_nd (vp e_nd) = 0`, `col_nd (vp (succK e_nd)) = 0`, and which direction `hnd_R` blocks!
      have hnd_ends : col_nd (vp e_nd) = 0 ∧ col_nd (vp (succK e_nd)) = 0 ∧
          (all_fwd = true → ¬ Relation.TransGen ((secDigraph hS pd e_nd).stepIn ((secBdry pd e_nd ∪ secVerts pd e_nd).filter fun w => col_nd w = 0)) (vp e_nd) (vp (succK e_nd))) ∧
          (all_fwd = false → ¬ Relation.TransGen ((secDigraph hS pd e_nd).stepIn ((secBdry pd e_nd ∪ secVerts pd e_nd).filter fun w => col_nd w = 0)) (vp (succK e_nd)) (vp e_nd)) := by
        rcases he_nd_end with rfl | rfl
        · have hx_eq : x_nd = vp i1 := by
            have hm : vp i1 ∈ ({c, x_nd} : Finset M.Vertex) := hsec_nd ▸ (by simp [i1])
            rcases Finset.mem_insert.mp hm with h | h; exact (hi0_ne_i1 (pd.hvp_inj (hvp0.trans h.symm))).elim; exact (Finset.mem_singleton.mp h).symm
          have hblk_eq : blk_nd = all_fwd := by simp [blk_nd]
          rw [hblk_eq] at hnd_R
          refine ⟨hvp0.symm ▸ hndc, hx_eq ▸ hndx, fun h => ?_, fun h => ?_⟩
          · simp only [h, ↓reduceIte] at hnd_R; rw [hvp0, ← hx_eq]; exact hnd_R
          · simp only [h, Bool.false_eq_true, ↓reduceIte] at hnd_R; rw [hvp0, ← hx_eq]; exact hnd_R
        · have hx_eq : x_nd = vp ilast := by
            have hm : vp ilast ∈ ({c, x_nd} : Finset M.Vertex) := hsec_nd ▸ (by simp)
            rcases Finset.mem_insert.mp hm with h | h; exact (hi0_ne_ilast (pd.hvp_inj (hvp0.trans h.symm))).elim; exact (Finset.mem_singleton.mp h).symm
          have hblk_eq : blk_nd = !all_fwd := by simp [blk_nd, hi0_ne_ilast.symm]
          rw [hblk_eq] at hnd_R
          refine ⟨hx_eq ▸ hndx, (hsucc_ilast.symm ▸ hvp0).symm ▸ hndc, fun h => ?_, fun h => ?_⟩
          · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnd_R; rw [hsucc_ilast, hvp0, ← hx_eq]; exact hnd_R
          · simp only [h, Bool.not_false, ↓reduceIte] at hnd_R; rw [hsucc_ilast, hvp0, ← hx_eq]; exact hnd_R
      -- Build the oriented cycle relation `R_cyc` on `Fin pd.k`!
      -- Notice when `k = 2`, the single other sector `e_oth = succK e_nd` ALSO connects `e_nd` and `succK e_nd`,
      -- and our choice of `all_fwd` makes `e_nd` block the OPPOSITE direction to `e_oth`, so `R_cyc` is STILL oriented!
      let R_cyc : Fin pd.k → Fin pd.k → Prop := fun u v =>
        (v = succK u ∧ if h : u = e_nd then all_fwd = false else dirF u h) ∨
        (u = succK v ∧ if h : v = e_nd then all_fwd = true else dirB v h)
      have hR_cyc_edge : ∀ u v : Fin pd.k, R_cyc u v → v = succK u ∨ u = succK v := fun u v h =>
        h.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.1)
      have hR_cyc_ori : ∀ u v : Fin pd.k, R_cyc u v → ¬ R_cyc v u := by
        intro u v huv hvu
        -- Case split on `u → v` being `succK` vs `predK`!
        have hsucc2 : ∀ z : Fin pd.k, succK (succK z) = z → pd.k = 2 := fun z hz => by
          have hv : ((z.1 + 1) % pd.k + 1) % pd.k = z.1 := congrArg Fin.val hz
          rw [Nat.mod_add_mod] at hv
          have hzlt := z.2; have hk2 := pd.hk2
          by_cases hlt : z.1 + 2 < pd.k
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have hlt2 : z.1 + 2 - pd.k < pd.k := by omega
            have hm : (z.1 + 2) % pd.k = z.1 + 2 - pd.k := by
              conv_lhs => rw [show z.1 + 2 = (z.1 + 2 - pd.k) + pd.k by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            rw [hm] at hv; omega
        rcases huv with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hvu with ⟨h2eq, h2⟩ | ⟨h2eq, h2⟩
        · -- `v = succK u` and `u = succK (succK u)`, so `k = 2` and `v ≠ u`!
          have hne_vu : succK u ≠ u := finSucc_ne_self pd.hk2 u
          by_cases hu : u = e_nd
          · subst u; simp only [↓reduceDIte] at h1
            have hv_ne : succK e_nd ≠ e_nd := hne_vu
            simp only [hv_ne, ↓reduceDIte] at h2
            have hk2_eq := hsucc2 e_nd h2eq.symm
            have hall_f : ∀ (j : Fin pd.k) (hj : j ≠ e_nd), dirF j hj := fun j hj => by
              have hje : j = succK e_nd := (hmod2_succ hk2_eq e_nd j hj.symm).symm
              subst hje; exact h2
            have : all_fwd = true := decide_eq_true hall_f
            rw [this] at h1; exact Bool.noConfusion h1
          · simp only [hu, ↓reduceDIte] at h1
            have hk2_eq := hsucc2 u h2eq.symm
            have hsu_e : succK u = e_nd := hmod2_succ hk2_eq u e_nd hu
            simp only [hsu_e, ↓reduceDIte] at h2
            have hall_f : ∀ (j : Fin pd.k) (hj : j ≠ e_nd), dirF j hj := fun j hj => by
              have hje : j = u := by
                have h1' := hmod2_succ hk2_eq e_nd j hj.symm
                have h2' := hmod2_succ hk2_eq e_nd u (Ne.symm hu)
                exact h1'.symm.trans h2'
              subst hje; exact h1
            have : all_fwd = true := decide_eq_true hall_f
            rw [this] at h2; exact Bool.noConfusion h2
        · -- `v = succK u` and `u = u` (same edge, opposite directions!)
          by_cases hu : u = e_nd
          · simp only [hu, ↓reduceDIte] at h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
          · simp only [hu, ↓reduceDIte] at h1 h2; exact (hoth_spec u hu).1 ⟨h1, h2⟩
        · by_cases hv : v = e_nd
          · simp only [hv, ↓reduceDIte] at h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
          · simp only [hv, ↓reduceDIte] at h1 h2; exact (hoth_spec v hv).1 ⟨h2, h1⟩
        · -- `u = succK v` and `v = succK (succK v)`, so `k = 2`!
          have hk2_eq := hsucc2 v h2eq.symm
          by_cases hv : v = e_nd
          · subst v; simp only [↓reduceDIte] at h1
            have hsu_ne : succK e_nd ≠ e_nd := finSucc_ne_self pd.hk2 e_nd
            simp only [hsu_ne, ↓reduceDIte] at h2
            have hf : dirF (succK e_nd) hsu_ne := (of_decide_eq_true h1) (succK e_nd) hsu_ne
            exact (hoth_spec (succK e_nd) hsu_ne).1 ⟨hf, h2⟩
          · simp only [hv, ↓reduceDIte] at h1
            have hsv_e : succK v = e_nd := hmod2_succ hk2_eq v e_nd hv
            simp only [hsv_e, ↓reduceDIte] at h2
            have hf : dirF v hv := (of_decide_eq_true h2) v hv
            exact (hoth_spec v hv).1 ⟨hf, h1⟩
      have hR_miss_cw : ∃ j₁ : Fin pd.k, ¬ R_cyc j₁ (succK j₁) := by
        cases haf : all_fwd
        · have hnot : ¬ ∀ (i : Fin pd.k) (h : i ≠ e_nd), dirF i h := of_decide_eq_false haf
          push Not at hnot; obtain ⟨j₁, hj1_ne, hj1_nf⟩ := hnot
          refine ⟨j₁, fun h => ?_⟩
          rcases h with ⟨_, h1⟩ | ⟨heq, h2⟩
          · simp only [hj1_ne, ↓reduceDIte] at h1; exact hj1_nf h1
          · have hsucc2_j : pd.k = 2 := by
              have hv : ((j₁.1 + 1) % pd.k + 1) % pd.k = j₁.1 := congrArg Fin.val heq.symm
              rw [Nat.mod_add_mod] at hv; have hlt1 := j₁.2; have hk2 := pd.hk2
              by_cases hlt : j₁.1 + 2 < pd.k
              · rw [Nat.mod_eq_of_lt hlt] at hv; omega
              · have hlt2 : j₁.1 + 2 - pd.k < pd.k := by omega
                have hm : (j₁.1 + 2) % pd.k = j₁.1 + 2 - pd.k := by
                  conv_lhs => rw [show j₁.1 + 2 = (j₁.1 + 2 - pd.k) + pd.k by omega]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
                rw [hm] at hv; omega
            have hse : succK j₁ = e_nd := hmod2_succ hsucc2_j j₁ e_nd hj1_ne
            simp only [hse, ↓reduceDIte, haf] at h2; exact Bool.noConfusion h2
        · refine ⟨e_nd, fun h => ?_⟩
          rcases h with ⟨_, h1⟩ | ⟨heq, h2⟩
          · simp only [↓reduceDIte, haf] at h1; exact Bool.noConfusion h1
          · have hse_ne : succK e_nd ≠ e_nd := finSucc_ne_self pd.hk2 e_nd
            simp only [hse_ne, ↓reduceDIte] at h2
            exact (hoth_spec (succK e_nd) hse_ne).1 ⟨(of_decide_eq_true haf) (succK e_nd) hse_ne, h2⟩
      have hR_miss_ccw : ∃ j₂ : Fin pd.k, ¬ R_cyc (succK j₂) j₂ := by
        cases haf : all_fwd
        · refine ⟨e_nd, fun h => ?_⟩
          rcases h with ⟨heq, h1⟩ | ⟨_, h2⟩
          · have hse_ne : succK e_nd ≠ e_nd := finSucc_ne_self pd.hk2 e_nd
            simp only [hse_ne, ↓reduceDIte] at h1
            have hk2_eq : pd.k = 2 := by
              have hv : ((e_nd.1 + 1) % pd.k + 1) % pd.k = e_nd.1 := congrArg Fin.val heq.symm
              rw [Nat.mod_add_mod] at hv; have hlt1 := e_nd.2; have hk2 := pd.hk2
              by_cases hlt : e_nd.1 + 2 < pd.k
              · rw [Nat.mod_eq_of_lt hlt] at hv; omega
              · have hlt2 : e_nd.1 + 2 - pd.k < pd.k := by omega
                have hm : (e_nd.1 + 2) % pd.k = e_nd.1 + 2 - pd.k := by
                  conv_lhs => rw [show e_nd.1 + 2 = (e_nd.1 + 2 - pd.k) + pd.k by omega]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
                rw [hm] at hv; omega
            have hall_f : ∀ (j : Fin pd.k) (hj : j ≠ e_nd), dirF j hj := fun j hj => by
              have hje : j = succK e_nd := (hmod2_succ hk2_eq e_nd j hj.symm).symm
              subst hje; exact h1
            have : all_fwd = true := decide_eq_true hall_f
            rw [this] at haf; exact Bool.noConfusion haf
          · simp only [↓reduceDIte, haf] at h2; exact Bool.noConfusion h2
        · let j₂ := succK e_nd
          have hj2_ne : j₂ ≠ e_nd := finSucc_ne_self pd.hk2 e_nd
          refine ⟨j₂, fun h => ?_⟩
          have hf_j2 : dirF j₂ hj2_ne := (of_decide_eq_true haf) j₂ hj2_ne
          rcases h with ⟨heq, h1⟩ | ⟨_, h2⟩
          · have hne_sj : succK j₂ = e_nd := by
              have h1' := congrArg predK heq
              dsimp only [predK, succK, j₂] at h1' ⊢
              rw [finPred_finSucc, finPred_finSucc] at h1'
              exact h1'.symm
            simp only [hne_sj, ↓reduceDIte, haf] at h1; exact Bool.noConfusion h1
          · simp only [hj2_ne, ↓reduceDIte] at h2; exact (hoth_spec j₂ hj2_ne).1 ⟨hf_j2, h2⟩
      -- Assemble `colK` (`a, b` Blue `1`, all `U` Red `0`) and `colS`!
      let colK : M.Vertex → Fin 2 := fun v => if v = a ∨ v = b then 1 else 0
      let colS : Fin pd.k → M.Vertex → Fin 2 := fun i =>
        if h : i = e_nd then col_nd else (hoth_col i h).choose
      have hKR_sub : ((({a, b} : Finset M.Vertex) ∪ U).filter fun v => colK v = 0) ⊆ U := fun v hv => by
        rcases Finset.mem_filter.mp hv with ⟨hKU, hc0⟩
        rcases Finset.mem_union.mp hKU with hab' | hvU
        · rcases Finset.mem_insert.mp hab' with rfl | hb'
          · simp [colK] at hc0
          · rw [Finset.mem_singleton.mp hb'] at hc0; simp [colK] at hc0
        · exact hvU
      obtain ⟨ordR, hordR⟩ := hord_of_cyc _ hKR_sub R_cyc hR_cyc_edge hR_cyc_ori hR_miss_cw hR_miss_ccw
      let ordB := Fintype.equivFinOfCardEq (Fintype.card_coe ((({a, b} : Finset M.Vertex) ∪ U).filter fun v => colK v = 1))
      refine hglue_global colK colS (by simp [colK]) (by simp [colK]) (by simp [colK, hac_ne.symm, hcb_ne]) ?_ ?_ ⟨ordR, ?_⟩ ⟨ordB, ?_⟩
      · intro i v hv
        simp only [secBdry, Finset.mem_insert, Finset.mem_singleton] at hv
        by_cases hi : i = e_nd
        · subst i; simp only [colS, ↓reduceDIte]
          rcases hv with rfl | rfl | rfl | rfl
          · exact hnda.trans (by simp [colK])
          · exact hndb.trans (by simp [colK])
          · exact hnd_ends.1.trans (by change (0 : Fin 2) = colK (vp e_nd); simp [colK, hvp_ne_a e_nd, hvp_ne_b e_nd])
          · exact hnd_ends.2.1.trans (by change (0 : Fin 2) = colK (vp (succK e_nd)); simp [colK, hvp_ne_a (succK e_nd), hvp_ne_b (succK e_nd)])
        · simp only [colS, hi, ↓reduceDIte]
          have hsp := hoth_spec i hi
          rcases hv with rfl | rfl | rfl | rfl
          · exact hsp.2.1.trans (by simp [colK])
          · exact hsp.2.2.1.trans (by simp [colK])
          · exact hsp.2.2.2.1.trans (by change (0 : Fin 2) = colK (vp i); simp [colK, hvp_ne_a i, hvp_ne_b i])
          · exact hsp.2.2.2.2.1.trans (by change (0 : Fin 2) = colK (vp (succK i)); simp [colK, hvp_ne_a (succK i), hvp_ne_b (succK i)])
      · intro i; by_cases hi : i = e_nd
        · subst hi; simpa [colS] using hnd_ac
        · simpa [colS, hi] using (hoth_spec i hi).2.2.2.2.2.1
      · intro i u v hu hv htr
        have hu_mem : u ∈ ({vp i, vp (succK i)} : Finset M.Vertex) := by
          obtain ⟨L, f, hL, hf0, _, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
          have h1 := (Finset.mem_filter.mp (hf0 ▸ (hst 0 hL).1)).1
          rcases Finset.mem_union.mp h1 with hb | hs
          · simp only [secBdry, Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl
            · exact (haU (hKR_sub hu)).elim
            · exact (hbU (hKR_sub hu)).elim
            · simp [vp]
            · simp [vp, succK]
          · exact ((Finset.mem_filter.mp hs).2.2.2.1 (hKR_sub hu)).elim
        have hv_mem : v ∈ ({vp i, vp (succK i)} : Finset M.Vertex) := by
          obtain ⟨L, f, hL, _, hfL, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
          have h1' : v ∈ secBdry pd i ∪ secVerts pd i := by
            have hs := (hst (L - 1) (by omega)).2.1; rw [show L - 1 + 1 = L by omega, hfL] at hs; exact (Finset.mem_filter.mp hs).1
          rcases Finset.mem_union.mp h1' with hb | hs
          · simp only [secBdry, Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl
            · exact (haU (hKR_sub hv)).elim
            · exact (hbU (hKR_sub hv)).elim
            · simp [vp]
            · simp [vp, succK]
          · exact ((Finset.mem_filter.mp hs).2.2.2.1 (hKR_sub hv)).elim
        have hsec_ac_i : (secDigraph hS pd i).IsAcyclic ((secBdry pd i ∪ secVerts pd i).filter fun w => colS i w = 0) := by
          by_cases hi : i = e_nd
          · subst hi; simp only [colS, ↓reduceDIte]; exact hnd_ac 0
          · simp only [colS, hi, ↓reduceDIte]; exact (hoth_spec i hi).2.2.2.2.2.1 0
        rcases Finset.mem_insert.mp hu_mem with rfl | hu' <;> rcases Finset.mem_insert.mp hv_mem with rfl | hv'
        · exact (hsec_ac_i _ htr).elim
        · have hv_eq := Finset.mem_singleton.mp hv'; subst hv_eq
          refine hordR i (succK i) hu hv (Or.inl ⟨rfl, ?_⟩)
          by_cases hi : i = e_nd
          · subst hi; simp only [colS, ↓reduceDIte] at htr ⊢
            cases haf : all_fwd
            · rfl
            · exact (hnd_ends.2.2.1 haf htr).elim
          · simp only [colS, hi, ↓reduceDIte] at htr ⊢
            exact (hoth_spec i hi).2.2.2.2.2.2.2.1 htr
        · have hu_eq := Finset.mem_singleton.mp hu'; subst hu_eq
          refine hordR (succK i) i hu hv (Or.inr ⟨rfl, ?_⟩)
          by_cases hi : i = e_nd
          · subst hi; simp only [colS, ↓reduceDIte] at htr ⊢
            cases haf : all_fwd
            · exact (hnd_ends.2.2.2 haf htr).elim
            · rfl
          · simp only [colS, hi, ↓reduceDIte] at htr ⊢
            exact (hoth_spec i hi).2.2.2.2.2.2.2.2 htr
        · have hu_eq := Finset.mem_singleton.mp hu'; have hv_eq := Finset.mem_singleton.mp hv'
          subst hu_eq; subst hv_eq; exact (hsec_ac_i _ htr).elim
      · intro i u v hu hv htr
        exfalso
        have hu_ab : u = a ∨ u = b := by
          have := (Finset.mem_filter.mp hu).2; by_contra hnot; push Not at hnot; simp [colK, hnot.1, hnot.2] at this
        have hv_ab : v = a ∨ v = b := by
          have := (Finset.mem_filter.mp hv).2; by_contra hnot; push Not at hnot; simp [colK, hnot.1, hnot.2] at this
        have hB_i : (secDigraph hS pd i).IsAcyclic ((secBdry pd i ∪ secVerts pd i).filter fun w => colS i w = 1) ∧
            (¬ Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => colS i w = 1)) a b ∧
             ¬ Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => colS i w = 1)) b a) := by
          by_cases hi : i = e_nd
          · subst hi; simp only [colS, ↓reduceDIte]; exact ⟨hnd_ac 1, hnd_B⟩
          · simp only [colS, hi, ↓reduceDIte]; exact ⟨(hoth_spec i hi).2.2.2.2.2.1 1, (hoth_spec i hi).2.2.2.2.2.2.1⟩
        rcases hu_ab with hua | hub <;> rcases hv_ab with hva | hvb
        · rw [hua, hva] at htr; exact hB_i.1 a htr
        · rw [hua, hvb] at htr; exact hB_i.2.1 htr
        · rw [hub, hva] at htr; exact hB_i.2.2 htr
        · rw [hub, hvb] at htr; exact hB_i.1 b htr
    · -- **CASE II: BOTH end disks have diagonals (`hasDiag pd i0 ∧ hasDiag pd ilast`)!**
      push Not at hcase1
      obtain ⟨hd0, hdl⟩ := hcase1
      -- First prove `pd.k ≥ 3` (for `k = 2`, `hS.2` forbids diagonals in both `Sec 0` and `Sec 1`!).
      have hk3 : 3 ≤ pd.k := by
        by_contra hlt
        have hk2_eq : pd.k = 2 := by have := pd.hk2; omega
        have hi1_eq : i1 = ilast := hmod2_succ hk2_eq i0 ilast hi0_ne_ilast
        obtain ⟨d1, hd1s, hd1t, hd1nd, hd1fs⟩ := hd0
        obtain ⟨d2, hd2s, hd2t, hd2nd, hd2fs⟩ := hdl
        have hα2s : M.vertOf (M.α d2) = M.vertOf (M.α (pd.p i0)) :=
          hd2t.trans (congrArg (fun j => M.vertOf (M.α (pd.p j))) hsucc_ilast)
        have hα2t : M.vertOf (M.α (M.α d2)) = M.vertOf (M.α (pd.p i1)) := by rw [M.α_invol, hd2s, hi1_eq]
        have heq : d1 = M.α d2 := hS.2 d1 (M.α d2) (hd1s.trans hα2s.symm) (hd1t.trans hα2t.symm)
        have hsec_eq : i0 = ilast := hd1fs.symm.trans ((congrArg (fun x => pd.faceSec (M.faceOf x)) heq).trans
          ((pd.hnonPillar_sec d2 hd2nd).symm.trans hd2fs))
        exact hi0_ne_ilast hsec_eq
      -- Distinctness of `i0, i1, succK i1, ilast` helpers:
      have hi1_ne_ilast : i1 ≠ ilast := by
        intro h; have hv := congrArg Fin.val h; dsimp only [i1, ilast, i0, succK, predK, finSucc, finPred] at hv
        rw [Nat.mod_eq_of_lt (by omega : 1 < pd.k), Nat.mod_eq_of_lt (by omega : 0 + pd.k - 1 < pd.k)] at hv; omega
      have hsucc_i1_ne_i0 : succK i1 ≠ i0 := fun h => hi1_ne_ilast (by
        change i1 = predK i0; rw [← finPred_finSucc pd.hkpos i1]; exact congrArg predK h)
      -- Normal coloring for EVERY sector `i : Fin pd.k`:
      have hnorm_col : ∀ i : Fin pd.k,
          ∃ col_i : M.Vertex → Fin 2,
            col_i a = 1 ∧ col_i b = 1 ∧ col_i (vp i) = 0 ∧ col_i (vp (succK i)) = 0 ∧
            (secDigraph hS pd i).IsAcyclicColoringOn (secBdry pd i ∪ secVerts pd i) 2 col_i ∧
            (¬ Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => col_i w = 1)) a b ∧
             ¬ Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => col_i w = 1)) b a) ∧
            (∀ u ∈ ({vp i, vp (succK i)} : Finset M.Vertex), ∀ v ∈ ({vp i, vp (succK i)} : Finset M.Vertex),
              Relation.TransGen ((secDigraph hS pd i).stepIn ((secBdry pd i ∪ secVerts pd i).filter fun w => col_i w = 0)) u v →
              (secDigraph hS pd i).adj u v) := by
        intro i
        by_cases hi0 : i = i0
        · subst hi0; exact diag_endDisk_normal_coloring M hconn hP hS hab_ne haU hbU hcU hno_ab pd i0 hd0 labO hlabO
        · by_cases hil : i = ilast
          · subst hil; exact diag_endDisk_normal_coloring M hconn hP hS hab_ne haU hbU hcU hno_ab pd ilast hdl labO hlabO
          · exact middle_strip_normal_coloring M hS haU hbU hU_def hno_ab pd i
              (fun h => hi0 (pd.hvp_inj (h.trans hvp0.symm)))
              (fun h => hil (by rw [← finPred_finSucc pd.hkpos i, pd.hvp_inj (h.trans hvp0.symm)]))
              hcU labO hlabO
      -- Normal Red cycle relation `R_norm` on `Fin pd.k`!
      let R_norm : Fin pd.k → Fin pd.k → Prop := fun u v =>
        (v = succK u ∧ (secDigraph hS pd u).adj (vp u) (vp v)) ∨
        (u = succK v ∧ (secDigraph hS pd v).adj (vp u) (vp v))
      have hRn_edge : ∀ u v : Fin pd.k, R_norm u v → v = succK u ∨ u = succK v := fun u v h =>
        h.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.1)
      have hRn_ori : ∀ u v : Fin pd.k, R_norm u v → ¬ R_norm v u := by
        intro u v huv hvu
        have h1 : G.adj (vp u) (vp v) := by
          rcases huv with ⟨_, h⟩ | ⟨_, h⟩ <;> exact secDigraph_le_toDigraph hS pd _ h
        have h2 : G.adj (vp v) (vp u) := by
          rcases hvu with ⟨_, h⟩ | ⟨_, h⟩ <;> exact secDigraph_le_toDigraph hS pd _ h
        exact hnd _ _ h1 h2
      by_cases hfull_cyc : (∀ j : Fin pd.k, R_norm j (succK j)) ∨ (∀ j : Fin pd.k, R_norm (succK j) j)
      · -- **Subcase II-B (Full directed Red `k`-cycle):** Single-connector Blue-switch on `x₁ := vp i1`!
        have hi1_adj : G.undirAdj (vp i1) (vp (succK i1)) := by
          rcases hfull_cyc with hcw | hccw
          · rcases hcw i1 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Or.inl (secDigraph_le_toDigraph hS pd _ h)
          · rcases hccw i1 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Or.inr (secDigraph_le_toDigraph hS pd _ h)
        have hx1_notS : vp i1 ∉ S := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => haU (h ▸ pd.hp_tgt i1), fun h => hi0_ne_i1 (pd.hvp_inj (hvp0.trans h.symm)), fun h => hbU (h ▸ pd.hp_tgt i1)⟩
        have hx2_notS : vp (succK i1) ∉ S := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => haU (h ▸ pd.hp_tgt (succK i1)), fun h => hsucc_i1_ne_i0 (pd.hvp_inj (h.trans hvp0.symm)),
            fun h => hbU (h ▸ pd.hp_tgt (succK i1))⟩
        have hlab_ne12 : labO (vp i1) ≠ labO (vp (succK i1)) := by
          rcases hi1_adj with h12 | h21
          · rw [hlabG _ _ hx1_notS hx2_notS h12]; exact zmod3_ne_add_one _
          · rw [hlabG _ _ hx2_notS hx1_notS h21]; exact (zmod3_ne_add_one _).symm
        obtain ⟨col0, hc0a, hc0b, hc0c, hc0x1, hac0, hB0⟩ :=
          diag_endDisk_blue_switch_coloring M hconn hP hS hab_ne haU hbU hcU hU_def hno_ab pd i0 hd0 labO hlabO
        obtain ⟨col1, hc1a, hc1b, hc1x1, hc1x2, hac1, hB1⟩ :=
          middle_strip_blue_switch_coloring M hS haU hbU hU_def hno_ab pd i1
            (fun h => hi0_ne_i1 (pd.hvp_inj (hvp0.trans h.symm)))
            (fun h => hsucc_i1_ne_i0 (pd.hvp_inj (h.trans hvp0.symm)))
            hcU labO hlabO hlab_ne12
        let colK : M.Vertex → Fin 2 := fun v => if v = a ∨ v = b ∨ v = vp i1 then 1 else 0
        let colS : Fin pd.k → M.Vertex → Fin 2 := fun i =>
          if i = i0 then col0 else if i = i1 then col1 else (hnorm_col i).choose
        -- Red boundary DAG: `R_sub u v := u ≠ i1 ∧ v ≠ i1 ∧ R_norm u v` (misses `i1` in BOTH directions!).
        let R_sub : Fin pd.k → Fin pd.k → Prop := fun u v => u ≠ i1 ∧ v ≠ i1 ∧ R_norm u v
        have hKR_sub : ((({a, b} : Finset M.Vertex) ∪ U).filter fun v => colK v = 0) ⊆ U := fun v hv => by
          rcases Finset.mem_filter.mp hv with ⟨hKU, hc0⟩
          rcases Finset.mem_union.mp hKU with hab' | hvU
          · rcases Finset.mem_insert.mp hab' with rfl | hb'; simp [colK] at hc0; rw [Finset.mem_singleton.mp hb'] at hc0; simp [colK] at hc0
          · exact hvU
        obtain ⟨ordR, hordR⟩ := hord_of_cyc _ hKR_sub R_sub
          (fun u v h => hRn_edge u v h.2.2) (fun u v h1 h2 => hRn_ori u v h1.2.2 h2.2.2)
          ⟨i1, fun h => h.1 rfl⟩ ⟨i0, fun h => h.1 rfl⟩
        -- Blue boundary DAG: `{a, b, vp i1}` is a 2-edge tree -> acyclic in `G`!
        have hKB_eq : (({a, b} : Finset M.Vertex) ∪ U).filter (fun v => colK v = 1) = {a, b, vp i1} := by
          ext v; simp only [colK, Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hc1⟩; by_contra hnot; simp [hnot] at hc1
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inl (Or.inl rfl), by simp⟩
            · exact ⟨Or.inl (Or.inr rfl), by simp⟩
            · exact ⟨Or.inr (pd.hp_tgt i1), by simp⟩
        obtain ⟨ordB, hordB⟩ := hord_of_acyc _ G (hKB_eq.symm ▸ isAcyclic_two_edge_tree G hnd hno_ab)
        have hc_ne_x1 : c ≠ vp i1 := fun h => hi0_ne_i1 (pd.hvp_inj (hvp0.trans h))
        refine hglue_global colK colS (by simp [colK]) (by simp [colK])
          (by simp [colK, hac_ne.symm, hcb_ne, hc_ne_x1])
          ?_ ?_ ⟨ordR, ?_⟩ ⟨ordB, ?_⟩
        · intro i v hv
          simp only [secBdry, Finset.mem_insert, Finset.mem_singleton] at hv
          by_cases hi0' : i = i0
          · subst hi0'; simp only [colS, ↓reduceIte]
            rcases hv with rfl | rfl | rfl | rfl
            · exact hc0a.trans (by simp [colK])
            · exact hc0b.trans (by simp [colK])
            · have hne01 : vp i0 ≠ vp i1 := fun h => hi0_ne_i1 (pd.hvp_inj h)
              exact hc0c.trans (by change (0 : Fin 2) = colK (vp i0); simp [colK, hvp_ne_a i0, hvp_ne_b i0, hne01])
            · exact hc0x1.trans (by change (1 : Fin 2) = colK (vp i1); simp [colK])
          · by_cases hi1' : i = i1
            · subst hi1'; simp only [colS, hi0', ↓reduceIte]
              rcases hv with rfl | rfl | rfl | rfl
              · exact hc1a.trans (by simp [colK])
              · exact hc1b.trans (by simp [colK])
              · exact hc1x1.trans (by change (1 : Fin 2) = colK (vp i1); simp [colK])
              · have hne21 : vp (succK i1) ≠ vp i1 := fun h => finSucc_ne_self pd.hk2 i1 (pd.hvp_inj h)
                exact hc1x2.trans (by change (0 : Fin 2) = colK (vp (succK i1)); simp [colK, hvp_ne_a (succK i1), hvp_ne_b (succK i1), hne21])
            · simp only [colS, hi0', hi1', ↓reduceIte]
              have hsp := (hnorm_col i).choose_spec
              have hsucc_ne_i1 : succK i ≠ i1 := fun h => hi0' (by
                rw [← finPred_finSucc pd.hkpos i]; change predK (succK i) = i0; rw [h]; exact finPred_finSucc pd.hkpos i0)
              have hne_i1 : vp i ≠ vp i1 := fun h => hi1' (pd.hvp_inj h)
              have hne_s1 : vp (succK i) ≠ vp i1 := fun h => hsucc_ne_i1 (pd.hvp_inj h)
              rcases hv with rfl | rfl | rfl | rfl
              · exact hsp.1.trans (by simp [colK])
              · exact hsp.2.1.trans (by simp [colK])
              · exact hsp.2.2.1.trans (by change (0 : Fin 2) = colK (vp i); simp [colK, hvp_ne_a i, hvp_ne_b i, hne_i1])
              · exact hsp.2.2.2.1.trans (by change (0 : Fin 2) = colK (vp (succK i)); simp [colK, hvp_ne_a (succK i), hvp_ne_b (succK i), hne_s1])
        · intro i
          by_cases hi0' : i = i0; · subst hi0'; simpa [colS] using hac0
          · by_cases hi1' : i = i1; · subst hi1'; simpa [colS, hi0'] using hac1
            · simp only [colS, hi0', hi1', ↓reduceIte]; exact (hnorm_col i).choose_spec.2.2.2.2.1
        · intro i u v hu hv htr
          have hsec_ac_i : (secDigraph hS pd i).IsAcyclic ((secBdry pd i ∪ secVerts pd i).filter fun w => colS i w = 0) := by
            by_cases hi0' : i = i0; · subst hi0'; simp only [colS, ↓reduceIte]; exact hac0 0
            · by_cases hi1' : i = i1; · subst hi1'; simp only [colS, hi0', ↓reduceIte]; exact hac1 0
              · simp only [colS, hi0', hi1', ↓reduceIte]; exact (hnorm_col i).choose_spec.2.2.2.2.1 0
          have hu_mem : u ∈ ({vp i, vp (succK i)} : Finset M.Vertex) := by
            obtain ⟨L, f, hL, hf0, _, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
            rcases Finset.mem_union.mp (Finset.mem_filter.mp (hf0 ▸ (hst 0 hL).1)).1 with hb | hs
            · simp only [secBdry, Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl | rfl | rfl; exact (haU (hKR_sub hu)).elim; exact (hbU (hKR_sub hu)).elim; simp [vp]; simp [vp, succK]
            · exact ((Finset.mem_filter.mp hs).2.2.2.1 (hKR_sub hu)).elim
          have hv_mem : v ∈ ({vp i, vp (succK i)} : Finset M.Vertex) := by
            obtain ⟨L, f, hL, _, hfL, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
            have hs := (hst (L - 1) (by omega)).2.1; rw [show L - 1 + 1 = L by omega, hfL] at hs
            rcases Finset.mem_union.mp (Finset.mem_filter.mp hs).1 with hb | hs'
            · simp only [secBdry, Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl | rfl | rfl; exact (haU (hKR_sub hv)).elim; exact (hbU (hKR_sub hv)).elim; simp [vp]; simp [vp, succK]
            · exact ((Finset.mem_filter.mp hs').2.2.2.1 (hKR_sub hv)).elim
          have hu_nx1 : u ≠ vp i1 := fun h => by have := (Finset.mem_filter.mp hu).2; rw [h] at this; simp [colK] at this
          have hv_nx1 : v ≠ vp i1 := fun h => by have := (Finset.mem_filter.mp hv).2; rw [h] at this; simp [colK] at this
          by_cases hi0' : i = i0
          · subst hi0'; exfalso
            have hu0 : u = vp i0 := by
              rcases Finset.mem_insert.mp hu_mem with h | h; exact h; exact (hu_nx1 (Finset.mem_singleton.mp h)).elim
            have hv0 : v = vp i0 := by
              rcases Finset.mem_insert.mp hv_mem with h | h; exact h; exact (hv_nx1 (Finset.mem_singleton.mp h)).elim
            exact hsec_ac_i (vp i0) (by rwa [hu0, hv0] at htr)
          · by_cases hi1' : i = i1
            · subst hi1'; exfalso
              have hu2 : u = vp (succK i1) := by
                rcases Finset.mem_insert.mp hu_mem with h | h; exact (hu_nx1 h).elim; exact Finset.mem_singleton.mp h
              have hv2 : v = vp (succK i1) := by
                rcases Finset.mem_insert.mp hv_mem with h | h; exact (hv_nx1 h).elim; exact Finset.mem_singleton.mp h
              exact hsec_ac_i (vp (succK i1)) (by rwa [hu2, hv2] at htr)
            · simp only [colS, hi0', hi1', ↓reduceIte] at htr
              have hsucc_ne_i1 : succK i ≠ i1 := fun h => hi0' (by
                rw [← finPred_finSucc pd.hkpos i]; change predK (succK i) = i0; rw [h]; exact finPred_finSucc pd.hkpos i0)
              have hadj := (hnorm_col i).choose_spec.2.2.2.2.2.2 u hu_mem v hv_mem htr
              rcases Finset.mem_insert.mp hu_mem with rfl | hu' <;> rcases Finset.mem_insert.mp hv_mem with rfl | hv'
              · exact ((secDigraph hS pd i).loopless _ hadj).elim
              · have hv_eq := Finset.mem_singleton.mp hv'; subst hv_eq
                exact hordR i (succK i) hu hv ⟨hi1', hsucc_ne_i1, Or.inl ⟨rfl, hadj⟩⟩
              · have hu_eq := Finset.mem_singleton.mp hu'; subst hu_eq
                exact hordR (succK i) i hu hv ⟨hsucc_ne_i1, hi1', Or.inr ⟨rfl, hadj⟩⟩
              · have hu_eq := Finset.mem_singleton.mp hu'; have hv_eq := Finset.mem_singleton.mp hv'
                subst hu_eq; subst hv_eq; exact ((secDigraph hS pd i).loopless _ hadj).elim
        · intro i u v hu hv htr
          have hu' : u ∈ ({a, b, vp i1} : Finset M.Vertex) := hKB_eq ▸ hu
          have hv' : v ∈ ({a, b, vp i1} : Finset M.Vertex) := hKB_eq ▸ hv
          by_cases hi0' : i = i0
          · subst hi0'; simp only [colS, ↓reduceIte] at htr
            exact hordB u v hu hv (hKB_eq.symm ▸ hB0 u hu' v hv' htr)
          · by_cases hi1' : i = i1
            · subst hi1'; simp only [colS, hi0', ↓reduceIte] at htr
              exact hordB u v hu hv (hKB_eq.symm ▸ hB1 u hu' v hv' htr)
            · exfalso
              simp only [colS, hi0', hi1', ↓reduceIte] at htr
              have hsp := (hnorm_col i).choose_spec
              have hsucc_ne_i1 : succK i ≠ i1 := fun h => hi0' (by
                rw [← finPred_finSucc pd.hkpos i]; change predK (succK i) = i0; rw [h]; exact finPred_finSucc pd.hkpos i0)
              have hx1_nb : vp i1 ∉ secBdry pd i ∪ secVerts pd i := by
                intro hm; rcases Finset.mem_union.mp hm with hb | hs
                · simp only [secBdry, Finset.mem_insert, Finset.mem_singleton] at hb
                  rcases hb with h | h | h | h
                  · exact haU (h ▸ pd.hp_tgt i1)
                  · exact hbU (h ▸ pd.hp_tgt i1)
                  · exact hi1' (pd.hvp_inj h.symm)
                  · exact hsucc_ne_i1 (pd.hvp_inj h.symm)
                · exact (Finset.mem_filter.mp hs).2.2.2.1 (pd.hp_tgt i1)
              have hu_ab : u = a ∨ u = b := by
                obtain ⟨L, f, hL, hf0, _, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
                have huS := (Finset.mem_filter.mp (hf0 ▸ (hst 0 hL).1)).1
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
                rcases hu' with h | h | h; exact Or.inl h; exact Or.inr h; exact (hx1_nb (h ▸ huS)).elim
              have hv_ab : v = a ∨ v = b := by
                obtain ⟨L, f, hL, _, hfL, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
                have hs := (hst (L - 1) (by omega)).2.1; rw [show L - 1 + 1 = L by omega, hfL] at hs
                have hvS := (Finset.mem_filter.mp hs).1
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
                rcases hv' with h | h | h; exact Or.inl h; exact Or.inr h; exact (hx1_nb (h ▸ hvS)).elim
              rcases hu_ab with hua | hub <;> rcases hv_ab with hva | hvb
              · rw [hua, hva] at htr; exact hsp.2.2.2.2.1 1 a htr
              · rw [hua, hvb] at htr; exact hsp.2.2.2.2.2.1.1 htr
              · rw [hub, hva] at htr; exact hsp.2.2.2.2.2.1.2 htr
              · rw [hub, hvb] at htr; exact hsp.2.2.2.2.1 1 b htr
      · -- **Subcase II-A (`R_norm` is NOT a full directed `k`-cycle):** Normal coloring on ALL sectors!
        push Not at hfull_cyc
        let colK : M.Vertex → Fin 2 := fun v => if v = a ∨ v = b then 1 else 0
        let colS : Fin pd.k → M.Vertex → Fin 2 := fun i => (hnorm_col i).choose
        have hKR_sub : ((({a, b} : Finset M.Vertex) ∪ U).filter fun v => colK v = 0) ⊆ U := fun v hv => by
          rcases Finset.mem_filter.mp hv with ⟨hKU, hc0⟩
          rcases Finset.mem_union.mp hKU with hab' | hvU
          · rcases Finset.mem_insert.mp hab' with rfl | hb'; simp [colK] at hc0; rw [Finset.mem_singleton.mp hb'] at hc0; simp [colK] at hc0
          · exact hvU
        obtain ⟨ordR, hordR⟩ := hord_of_cyc _ hKR_sub R_norm hRn_edge hRn_ori hfull_cyc.1 hfull_cyc.2
        let ordB := Fintype.equivFinOfCardEq (Fintype.card_coe ((({a, b} : Finset M.Vertex) ∪ U).filter fun v => colK v = 1))
        refine hglue_global colK colS (by simp [colK]) (by simp [colK]) (by simp [colK, hac_ne.symm, hcb_ne]) ?_ ?_ ⟨ordR, ?_⟩ ⟨ordB, ?_⟩
        · intro i v hv
          simp only [secBdry, Finset.mem_insert, Finset.mem_singleton] at hv
          have hsp := (hnorm_col i).choose_spec
          rcases hv with rfl | rfl | rfl | rfl
          · exact hsp.1.trans (by simp [colK])
          · exact hsp.2.1.trans (by simp [colK])
          · exact hsp.2.2.1.trans (by change (0 : Fin 2) = colK (vp i); simp [colK, hvp_ne_a i, hvp_ne_b i])
          · exact hsp.2.2.2.1.trans (by change (0 : Fin 2) = colK (vp (succK i)); simp [colK, hvp_ne_a (succK i), hvp_ne_b (succK i)])
        · exact fun i => (hnorm_col i).choose_spec.2.2.2.2.1
        · intro i u v hu hv htr
          have hsp := (hnorm_col i).choose_spec
          have hu_mem : u ∈ ({vp i, vp (succK i)} : Finset M.Vertex) := by
            obtain ⟨L, f, hL, hf0, _, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
            rcases Finset.mem_union.mp (Finset.mem_filter.mp (hf0 ▸ (hst 0 hL).1)).1 with hb | hs
            · simp only [secBdry, Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl | rfl | rfl; exact (haU (hKR_sub hu)).elim; exact (hbU (hKR_sub hu)).elim; simp [vp]; simp [vp, succK]
            · exact ((Finset.mem_filter.mp hs).2.2.2.1 (hKR_sub hu)).elim
          have hv_mem : v ∈ ({vp i, vp (succK i)} : Finset M.Vertex) := by
            obtain ⟨L, f, hL, _, hfL, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp htr
            have hs := (hst (L - 1) (by omega)).2.1; rw [show L - 1 + 1 = L by omega, hfL] at hs
            rcases Finset.mem_union.mp (Finset.mem_filter.mp hs).1 with hb | hs'
            · simp only [secBdry, Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl | rfl | rfl; exact (haU (hKR_sub hv)).elim; exact (hbU (hKR_sub hv)).elim; simp [vp]; simp [vp, succK]
            · exact ((Finset.mem_filter.mp hs').2.2.2.1 (hKR_sub hv)).elim
          have hadj := hsp.2.2.2.2.2.2 u hu_mem v hv_mem htr
          rcases Finset.mem_insert.mp hu_mem with rfl | hu' <;> rcases Finset.mem_insert.mp hv_mem with rfl | hv'
          · exact ((secDigraph hS pd i).loopless _ hadj).elim
          · have hv_eq := Finset.mem_singleton.mp hv'; subst hv_eq
            exact hordR i (succK i) hu hv (Or.inl ⟨rfl, hadj⟩)
          · have hu_eq := Finset.mem_singleton.mp hu'; subst hu_eq
            exact hordR (succK i) i hu hv (Or.inr ⟨rfl, hadj⟩)
          · have hu_eq := Finset.mem_singleton.mp hu'; have hv_eq := Finset.mem_singleton.mp hv'
            subst hu_eq; subst hv_eq; exact ((secDigraph hS pd i).loopless _ hadj).elim
        · intro i u v hu hv htr; exfalso
          have hu_ab : u = a ∨ u = b := by
            have := (Finset.mem_filter.mp hu).2; by_contra hnot; push Not at hnot; simp [colK, hnot.1, hnot.2] at this
          have hv_ab : v = a ∨ v = b := by
            have := (Finset.mem_filter.mp hv).2; by_contra hnot; push Not at hnot; simp [colK, hnot.1, hnot.2] at this
          have hsp := (hnorm_col i).choose_spec
          rcases hu_ab with hua | hub <;> rcases hv_ab with hva | hvb
          · rw [hua, hva] at htr; exact hsp.2.2.2.2.1 1 a htr
          · rw [hua, hvb] at htr; exact hsp.2.2.2.2.2.1.1 htr
          · rw [hub, hva] at htr; exact hsp.2.2.2.2.2.1.2 htr
          · rw [hub, hvb] at htr; exact hsp.2.2.2.2.1 1 b htr
  · -- **`p = 0` (`U.card < 2`, hence `U = {c}`):** delegate directly to `three_path_zero_common_ind`!
    let W : Finset M.Vertex := Finset.univ \ S
    have hno_com : ∀ x ∈ W, ¬ (G.undirAdj a x ∧ G.undirAdj b x) := fun x hxW hcom => by
      have hxU : x ∈ U := (hU_def x).mpr hcom
      have hxc : x ≠ c := fun h => (Finset.mem_sdiff.mp hxW).2 (by simp [S, h])
      have h2 : 2 ≤ U.card := by
        calc 2 = ({x, c} : Finset M.Vertex).card := (Finset.card_pair hxc).symm
          _ ≤ U.card := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hxU, Finset.singleton_subset_iff.mpr hcU⟩)
      exact hU_ge2 h2
    obtain ⟨col, hca, hcb', hcc, hacW⟩ := three_path_zero_common_ind M hconn hP hS hac_ne hcb_ne hab_ne hac hcb hno_ab
      W.card W le_rfl (Finset.disjoint_sdiff) hno_com labO
      (fun e hs ht => hlabO e (Finset.mem_sdiff.mp hs).2 (Finset.mem_sdiff.mp ht).2)
    have huniv : S ∪ W = Finset.univ := by ext v; simp [W]
    exact ⟨col, hca, hcb', hcc, by rw [HoleRotation.Digraph.IsAcyclicColoring, ← huniv]; exact hacW⟩

/-- **Unified Connected 3-Mark Acyclic 2-Coloring Theorem (`planar_connected_three_marks_two_dicoloring`):**
In ANY connected simple planar oriented combinatorial map `M`, if all defective faces
(`¬ (3 ∣ faceLoad M f)`) meet a vertex subset `S` of size `≤ 3` inducing a connected subgraph, then
`M.toDigraph hS` has an `IsAcyclicColoring _ 2`!
Unifies `MapSectors.planar_two_mark_two_dicoloring` (`|S| ≤ 2`), Theorem 6 (triangle), and
Theorem 7 (all orientations of a 3-vertex path)! -/
theorem planar_connected_three_marks_two_dicoloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (S : Finset M.Vertex) (hScard : S.card ≤ 3)
    (hS_conn : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (MarkAdj M.toCombMap S) u v)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f) :
    ∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col := by
  by_cases hle2 : S.card ≤ 2
  · obtain ⟨col, hac, _⟩ := planar_two_mark_two_dicoloring M hconn hP hS S hle2 hdef
    exact ⟨col, hac⟩
  · have hcard3 : S.card = 3 := by omega
    obtain ⟨u₁, u₂, u₃, h12, h13, h23, hSeq⟩ := Finset.card_eq_three.mp hcard3
    let G := M.toDigraph hS
    -- Helper: `MarkAdj` implies `G.undirAdj`!
    have hmark_to_adj : ∀ x y : M.Vertex, MarkAdj M.toCombMap S x y → G.undirAdj x y := by
      rintro x y ⟨_, _, d, hdx, hdy⟩
      by_cases hd : M.dir d = true
      · exact Or.inl ⟨⟨d, hd⟩, hdx, hdy⟩
      · exact Or.inr ⟨⟨M.α d, by rw [M.dir_α, Bool.eq_false_iff.mpr hd]; rfl⟩,
          hdy, by simp [OrientedCombMap.tgt, M.α_invol, hdx]⟩
    -- Every vertex of `S` has degree `≥ 1` inside `S` (since `S` is connected of size 3)!
    have hdeg1 : ∀ x ∈ S, ∃ y ∈ S, y ≠ x ∧ G.undirAdj x y := by
      intro x hx
      obtain ⟨z, hzS, hzx⟩ : ∃ z ∈ S, z ≠ x := by
        by_cases h1 : x = u₁
        · exact ⟨u₂, hSeq ▸ (by simp), h1 ▸ h12.symm⟩
        · exact ⟨u₁, hSeq ▸ (by simp), Ne.symm h1⟩
      have hreach := hS_conn x hx z hzS
      have hstep : ∀ a b : M.Vertex, Relation.ReflTransGen (MarkAdj M.toCombMap S) a b → a ≠ b →
          ∃ y ∈ S, y ≠ a ∧ G.undirAdj a y := by
        intro a b hab
        induction hab using Relation.ReflTransGen.head_induction_on with
        | refl => intro h; exact (h rfl).elim
        | @head a' w hstep' _ ih =>
          intro hne
          by_cases haw : a' = w
          · subst haw; exact ih hne
          · exact ⟨w, hstep'.2.1, Ne.symm haw, hmark_to_adj a' w hstep'⟩
      exact hstep x z hreach hzx.symm
    -- Hence among the 3 pairs `{u₁, u₂}, {u₂, u₃}, {u₃, u₁}`, at least two are adjacent, so some center `c` touches both ends `a, b`!
    have hpath : ∃ a c b : M.Vertex, a ≠ c ∧ c ≠ b ∧ a ≠ b ∧ S = {a, c, b} ∧ G.undirAdj a c ∧ G.undirAdj c b := by
      obtain ⟨y1, hy1S, hy1ne, h1y⟩ := hdeg1 u₁ (hSeq ▸ by simp)
      obtain ⟨y2, hy2S, hy2ne, h2y⟩ := hdeg1 u₂ (hSeq ▸ by simp)
      obtain ⟨y3, hy3S, hy3ne, h3y⟩ := hdeg1 u₃ (hSeq ▸ by simp)
      rw [hSeq] at hy1S hy2S hy3S
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1S hy2S hy3S
      rcases hy1S with h1 | h1 | h1
      · exact (hy1ne h1).elim
      · rw [h1] at h1y
        rcases hy3S with h3 | h3 | h3
        · rw [h3] at h3y
          exact ⟨u₂, u₁, u₃, h12.symm, h13, h23, by rw [hSeq]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h1y.symm, h3y.symm⟩
        · rw [h3] at h3y
          exact ⟨u₁, u₂, u₃, h12, h23, h13, hSeq, h1y, h3y.symm⟩
        · exact (hy3ne h3).elim
      · rw [h1] at h1y
        rcases hy2S with h2 | h2 | h2
        · rw [h2] at h2y
          exact ⟨u₃, u₁, u₂, h13.symm, h12, h23.symm, by rw [hSeq]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h1y.symm, h2y.symm⟩
        · exact (hy2ne h2).elim
        · rw [h2] at h2y
          exact ⟨u₁, u₃, u₂, h13, h23.symm, h12, by rw [hSeq]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h1y, h2y.symm⟩
    obtain ⟨a, c, b, hac_ne, hcb_ne, hab_ne, hS_acb, hac, hcb⟩ := hpath
    have hdef_acb : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
        ∃ v ∈ ({a, c, b} : Finset M.Vertex), FaceIncident M.toCombMap v f := fun f hf => hS_acb ▸ hdef f hf
    by_cases hab : G.undirAdj a b
    · have hdef_abc : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
          ∃ v ∈ ({a, b, c} : Finset M.Vertex), FaceIncident M.toCombMap v f := fun f hf => by
        obtain ⟨v, hv, hinc⟩ := hdef_acb f hf
        exact ⟨v, by simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto, hinc⟩
      obtain ⟨col, _, _, _, hac_col, _⟩ :=
        planar_rooted_triangle_nonconstant_two_dicoloring_extension M hconn hP hS
          hab_ne hcb_ne.symm hac_ne.symm hab hcb.symm hac.symm hdef_abc ![1, 1, 0] (by decide)
      exact ⟨col, hac_col⟩
    · obtain ⟨col, _, _, _, hac_col⟩ :=
        planar_three_path_two_dicoloring M hconn hP hS hac_ne hcb_ne hab_ne hac hcb hab hdef_acb
      exact ⟨col, hac_col⟩

end ThreeMarkPathsAndTheorem7

/-! ## Section 6: Larger Connected-Skeleton Sector Test (§7.4) -/

section ConnectedSkeletonSectorTest

/-- **Exact Connected-Skeleton Sector Palette Criterion (`sector_skeleton_palette_two_dicoloring`):**
Given a finite digraph `D`, a mark subset `S ⊆ K` inside a skeleton vertex set `K`, `m` pairwise
disjoint interior disk components `I : Fin m → Finset V` covering `Finset.univ \ K` with no edges
between distinct `I i` and `I j`, per-component `ZMod 3` labelings `lab i` on `I i` together with
(possibly multi-valued!) boundary-occurrence label relations `occLab : Fin m → V → ZMod 3 → Prop`
such that every arc incident to `I i` increases labels by `+1` in `ZMod 3`, and a chosen blue label
`blueLab : Fin m → ZMod 3` per component:
Color `v` Blue (`1`) if `v ∈ S`, or `v ∈ K \ S` has some boundary occurrence matching `blueLab i`,
or `v ∈ I i` has `lab i v = blueLab i`; color all other vertices Red (`0`).
Then `col` is an `IsAcyclicColoring D 2` **IF AND ONLY IF**:
1. the Red skeleton `K_R` is acyclic in `D`, AND
2. the Blue transition relation `blueStep` on the Blue skeleton `K_B` (direct arcs in `K_B` plus
   2-step paths `x → u → y` through a Blue outsider `u ∈ O_B`) has NO directed cycle! -/
theorem sector_skeleton_palette_two_dicoloring {V : Type*} [Fintype V] [DecidableEq V]
    (D : HoleRotation.Digraph V) (S K : Finset V) (_hSK : S ⊆ K)
    {m : ℕ} (I : Fin m → Finset V)
    (hI_disj_K : ∀ i : Fin m, Disjoint (I i) K)
    (hI_disj : ∀ i j : Fin m, i ≠ j → Disjoint (I i) (I j))
    (hcov : ∀ v : V, v ∈ K ∨ ∃ i : Fin m, v ∈ I i)
    (hno_inter : ∀ (i j : Fin m), i ≠ j → ∀ u ∈ I i, ∀ v ∈ I j, ¬ D.adj u v)
    (lab : Fin m → V → ZMod 3)
    (occLab : Fin m → V → ZMod 3 → Prop)
    (hlab_I : ∀ i : Fin m, IsCyclicLabelingDigraph D {v | v ∈ I i} (lab i))
    (hlab_KtoI : ∀ (i : Fin m) (x : V) (u : V), x ∈ K → x ∉ S → u ∈ I i → D.adj x u →
      ∃ lx : ZMod 3, occLab i x lx ∧ lab i u = lx + 1)
    (hlab_ItoK : ∀ (i : Fin m) (u : V) (y : V), u ∈ I i → y ∈ K → y ∉ S → D.adj u y →
      ∃ ly : ZMod 3, occLab i y ly ∧ ly = lab i u + 1)
    (blueLab : Fin m → ZMod 3) :
    let K_B : Finset V := K.filter fun v => v ∈ S ∨ ∃ i : Fin m, occLab i v (blueLab i)
    let K_R : Finset V := K \ K_B
    let O_B : Finset V := Finset.univ.filter fun v => ∃ i : Fin m, v ∈ I i ∧ lab i v = blueLab i
    let col : V → Fin 2 := fun v => if v ∈ K_B ∨ v ∈ O_B then 1 else 0
    let blueStep : V → V → Prop := fun x y =>
      x ∈ K_B ∧ y ∈ K_B ∧ (D.adj x y ∨ ∃ u ∈ O_B, D.adj x u ∧ D.adj u y)
    D.IsAcyclicColoring 2 col ↔
      D.IsAcyclic K_R ∧ (∀ x ∈ K_B, ¬ Relation.TransGen blueStep x x) := by
  intro K_B K_R O_B col blueStep
  have hO_B_disj_K : Disjoint O_B K := Finset.disjoint_left.mpr fun v hvO hvK => by
    obtain ⟨i, hvi, _⟩ := (Finset.mem_filter.mp hvO).2
    exact Finset.disjoint_left.mp (hI_disj_K i) hvi hvK
  have hO_B_indep : ∀ u ∈ O_B, ∀ v ∈ O_B, ¬ D.adj u v := by
    intro u hu v hv huv
    obtain ⟨i, hui, hli⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨j, hvj, hlj⟩ := (Finset.mem_filter.mp hv).2
    by_cases hij : i = j
    · subst hij
      have h1 := hlab_I i u v hui hvj huv
      rw [hli, hlj] at h1
      exact zmod3_ne_add_one _ h1
    · exact hno_inter i j hij u hui v hvj huv
  have hRed_eq : Finset.univ.filter (fun v => col v = 0) =
      K_R ∪ (Finset.univ.filter fun v => ∃ i : Fin m, v ∈ I i ∧ lab i v ≠ blueLab i) := by
    ext v; simp only [col, K_R, O_B, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hc0
      have hnot : ¬ (v ∈ K_B ∨ ∃ i : Fin m, v ∈ I i ∧ lab i v = blueLab i) := by
        intro h; simp only [h, ↓reduceIte] at hc0; exact absurd hc0 (by decide)
      push Not at hnot
      rcases hcov v with hvK | ⟨i, hvi⟩
      · exact Or.inl ⟨hvK, hnot.1⟩
      · exact Or.inr ⟨i, hvi, hnot.2 i hvi⟩
    · rintro (⟨hvK, hvNKB⟩ | ⟨i, hvi, hne⟩)
      · have hnoO : ¬ ∃ i : Fin m, v ∈ I i ∧ lab i v = blueLab i := fun ⟨i, hvi, _⟩ =>
          Finset.disjoint_left.mp (hI_disj_K i) hvi hvK
        simp [hvNKB, hnoO]
      · have hvNKB : v ∉ K_B := fun h => Finset.disjoint_left.mp (hI_disj_K i) hvi (Finset.mem_filter.mp h).1
        have hnoO : ¬ ∃ j : Fin m, v ∈ I j ∧ lab j v = blueLab j := fun ⟨j, hvj, hlj⟩ => by
          have hij : i = j := by by_contra h; exact Finset.disjoint_left.mp (hI_disj i j h) hvi hvj
          subst hij; exact hne hlj
        simp [hvNKB, hnoO]
  have hBlue_eq : Finset.univ.filter (fun v => col v = 1) = K_B ∪ O_B := by
    ext v; simp only [col, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases h : v ∈ K_B ∨ v ∈ O_B <;> simp [h]
  constructor
  · intro hac
    have hRed_ac : D.IsAcyclic (K_R ∪ (Finset.univ.filter fun v => ∃ i : Fin m, v ∈ I i ∧ lab i v ≠ blueLab i)) := by
      have := hac 0; rwa [hRed_eq] at this
    have hBlue_ac : D.IsAcyclic (K_B ∪ O_B) := by
      have := hac 1; rwa [hBlue_eq] at this
    have hred_lift : ∀ x y : V, Relation.TransGen (D.stepIn K_R) x y →
        Relation.TransGen (D.stepIn (K_R ∪ (Finset.univ.filter fun v => ∃ i : Fin m, v ∈ I i ∧ lab i v ≠ blueLab i))) x y := by
      intro x y hxy
      induction hxy with
      | single h => exact Relation.TransGen.single ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩
      | tail _ h ih => exact Relation.TransGen.tail ih ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩
    have hblue_lift : ∀ x y : V, Relation.TransGen blueStep x y →
        Relation.TransGen (D.stepIn (K_B ∪ O_B)) x y := by
      intro x y hxy
      induction hxy with
      | single h =>
        rcases h.2.2 with hadj | ⟨u, huO, h1, h2⟩
        · exact Relation.TransGen.single ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, hadj⟩
        · exact Relation.TransGen.tail
            (Relation.TransGen.single ⟨Finset.mem_union_left _ h.1, Finset.mem_union_right _ huO, h1⟩)
            ⟨Finset.mem_union_right _ huO, Finset.mem_union_left _ h.2.1, h2⟩
      | tail _ h ih =>
        rcases h.2.2 with hadj | ⟨u, huO, h1, h2⟩
        · exact Relation.TransGen.tail ih ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, hadj⟩
        · exact Relation.TransGen.tail
            (Relation.TransGen.tail ih ⟨Finset.mem_union_left _ h.1, Finset.mem_union_right _ huO, h1⟩)
            ⟨Finset.mem_union_right _ huO, Finset.mem_union_left _ h.2.1, h2⟩
    exact ⟨fun x hx => hRed_ac x (hred_lift x x hx), fun x _ htr => hBlue_ac x (hblue_lift x x htr)⟩
  · rintro ⟨hKR_ac, hKB_ac⟩ k
    have hk2 : k = 0 ∨ k = 1 := by rcases k with ⟨kv, hkv⟩; interval_cases kv <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hk2 with rfl | rfl
    · -- **Red (`col = 0`)**: NO Red interior vertex `u ∈ I i` can have both an incoming and outgoing Red step!
      rw [hRed_eq]
      let O_R : Finset V := Finset.univ.filter fun v => ∃ i : Fin m, v ∈ I i ∧ lab i v ≠ blueLab i
      have hno_Red_mid : ∀ u ∈ O_R, ∀ x ∈ K_R ∪ O_R, ∀ y ∈ K_R ∪ O_R,
          D.adj x u → D.adj u y → False := by
        intro u hu x hx y hy hxu huy
        obtain ⟨i, hui, hlu_ne⟩ := (Finset.mem_filter.mp hu).2
        have hstep_in : ∃ lx : ZMod 3, lx ≠ blueLab i ∧ lab i u = lx + 1 := by
          rcases Finset.mem_union.mp hx with hxKR | hxOR
          · rcases Finset.mem_sdiff.mp hxKR with ⟨hxK, hxNKB⟩
            have hxNS : x ∉ S := fun hxS => hxNKB (Finset.mem_filter.mpr ⟨hxK, Or.inl hxS⟩)
            obtain ⟨lx, hocc, hlx⟩ := hlab_KtoI i x u hxK hxNS hui hxu
            exact ⟨lx, fun heq => hxNKB (Finset.mem_filter.mpr ⟨hxK, Or.inr ⟨i, heq ▸ hocc⟩⟩), hlx⟩
          · obtain ⟨j, hxj, hlj_ne⟩ := (Finset.mem_filter.mp hxOR).2
            have hij : j = i := by by_contra h; exact hno_inter j i h x hxj u hui hxu
            subst hij
            exact ⟨lab j x, hlj_ne, hlab_I j x u hxj hui hxu⟩
        have hstep_out : ∃ ly : ZMod 3, ly ≠ blueLab i ∧ ly = lab i u + 1 := by
          rcases Finset.mem_union.mp hy with hyKR | hyOR
          · rcases Finset.mem_sdiff.mp hyKR with ⟨hyK, hyNKB⟩
            have hyNS : y ∉ S := fun hyS => hyNKB (Finset.mem_filter.mpr ⟨hyK, Or.inl hyS⟩)
            obtain ⟨ly, hocc, hly⟩ := hlab_ItoK i u y hui hyK hyNS huy
            exact ⟨ly, fun heq => hyNKB (Finset.mem_filter.mpr ⟨hyK, Or.inr ⟨i, heq ▸ hocc⟩⟩), hly⟩
          · obtain ⟨j, hyj, hlj_ne⟩ := (Finset.mem_filter.mp hyOR).2
            have hij : i = j := by by_contra h; exact hno_inter i j h u hui y hyj huy
            subst hij
            exact ⟨lab i y, hlj_ne, hlab_I i u y hui hyj huy⟩
        obtain ⟨lx, hlx_ne, h1⟩ := hstep_in
        obtain ⟨ly, hly_ne, h2⟩ := hstep_out
        rcases zmod3_consecutive_hits lx (blueLab i) with h | h | h
        · exact hlx_ne h
        · exact hlu_ne (h1.trans h)
        · exact hly_ne (h2.trans (h1 ▸ h))
      intro v₀ hcyc
      obtain ⟨L, f, hL_pos, hf0, hfL, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp hcyc
      have hall_KR : ∀ t < L, f t ∈ K_R := by
        intro t ht
        rcases Finset.mem_union.mp (hst t ht).1 with hKR | hOR
        · exact hKR
        · exfalso
          by_cases ht0 : t = 0
          · subst ht0
            have hprev := hst (L - 1) (by omega)
            rw [show L - 1 + 1 = L by omega, hfL, ← hf0] at hprev
            exact hno_Red_mid (f 0) hOR (f (L - 1)) hprev.1 (f 1) (hst 0 hL_pos).2.1 hprev.2.2 (hst 0 hL_pos).2.2
          · have hprev := hst (t - 1) (by omega)
            rw [show t - 1 + 1 = t by omega] at hprev
            exact hno_Red_mid (f t) hOR (f (t - 1)) hprev.1 (f (t + 1)) (hst t ht).2.1 hprev.2.2 (hst t ht).2.2
      refine hKR_ac v₀ ((HoleRotation.Digraph.transGen_iff_exists_walk).mpr ⟨L, f, hL_pos, hf0, hfL, fun t ht => ?_⟩)
      refine ⟨hall_KR t ht, ?_, (hst t ht).2.2⟩
      by_cases hl : t + 1 < L
      · exact hall_KR (t + 1) hl
      · rw [show t + 1 = L by omega, hfL, ← hf0]; exact hall_KR 0 hL_pos
    · -- **Blue (`col = 1`)**: split any closed Blue walk at its visits to `K_B`!
      rw [hBlue_eq]
      intro v₀ hcyc
      obtain ⟨L, f, hL_pos, hf0, hfL, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp hcyc
      let fp : ℕ → V := fun n => f (n % L)
      have hfp_step : ∀ n : ℕ, D.stepIn (K_B ∪ O_B) (fp n) (fp (n + 1)) := by
        intro n
        have hlt : n % L < L := Nat.mod_lt n hL_pos
        by_cases hlast : n % L + 1 < L
        · have hmod : (n + 1) % L = n % L + 1 := by
            conv_lhs => rw [← Nat.div_add_mod n L]
            rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
          simp only [fp, hmod]; exact hst (n % L) hlt
        · have hlast' : n % L + 1 = L := by omega
          have hmod : (n + 1) % L = 0 := by
            have hdm := Nat.div_add_mod n L
            have hmul : n + 1 = L * (n / L + 1) := by rw [mul_add, mul_one]; omega
            rw [hmul, Nat.mul_mod_right]
          simp only [fp, hmod]
          have hs := hst (n % L) hlt
          rw [hlast', hfL, ← hf0] at hs; exact hs
      have hhit : ∃ t < L, fp t ∈ K_B := by
        by_cases h0 : fp 0 ∈ K_B
        · exact ⟨0, hL_pos, h0⟩
        · have h0O : fp 0 ∈ O_B := (Finset.mem_union.mp (hfp_step 0).1).resolve_left h0
          have h1KB : fp 1 ∈ K_B := by
            by_contra h1N
            exact hO_B_indep _ h0O _ ((Finset.mem_union.mp (hfp_step 0).2.1).resolve_left h1N) (hfp_step 0).2.2
          exact ⟨1 % L, Nat.mod_lt 1 hL_pos, by simpa [fp] using h1KB⟩
      obtain ⟨t₀, _, ht₀KB⟩ := hhit
      -- Prove by strong induction on `d` that `fp a ∈ K_B → fp (a + d) ∈ K_B → 0 < d → TransGen blueStep (fp a) (fp (a + d))`!
      have hcompress : ∀ d : ℕ, ∀ a : ℕ, 0 < d → fp a ∈ K_B → fp (a + d) ∈ K_B →
          Relation.TransGen blueStep (fp a) (fp (a + d)) := by
        intro d
        induction d using Nat.strong_induction_on with
        | h d ih =>
          intro a hd ha hb
          by_cases h1 : d = 1
          · subst h1
            exact Relation.TransGen.single ⟨ha, hb, Or.inl (hfp_step a).2.2⟩
          · by_cases hmid : fp (a + 1) ∈ K_B
            · have hleft : Relation.TransGen blueStep (fp a) (fp (a + 1)) :=
                Relation.TransGen.single ⟨ha, hmid, Or.inl (hfp_step a).2.2⟩
              have hright := ih (d - 1) (by omega) (a + 1) (by omega) hmid
                (by simpa [show a + 1 + (d - 1) = a + d by omega] using hb)
              have hright' : Relation.TransGen blueStep (fp (a + 1)) (fp (a + d)) := by
                convert hright using 2; omega
              exact Relation.TransGen.trans hleft hright'
            · have h1O : fp (a + 1) ∈ O_B := (Finset.mem_union.mp (hfp_step a).2.1).resolve_left hmid
              have h2KB : fp (a + 2) ∈ K_B := by
                by_contra h2N
                exact hO_B_indep _ h1O _ ((Finset.mem_union.mp (hfp_step (a + 1)).2.1).resolve_left h2N)
                  (hfp_step (a + 1)).2.2
              have hstep2 : blueStep (fp a) (fp (a + 2)) :=
                ⟨ha, h2KB, Or.inr ⟨fp (a + 1), h1O, (hfp_step a).2.2, (hfp_step (a + 1)).2.2⟩⟩
              by_cases h2 : d = 2
              · subst h2; exact Relation.TransGen.single hstep2
              · have hright := ih (d - 2) (by omega) (a + 2) (by omega) h2KB
                  (by simpa [show a + 2 + (d - 2) = a + d by omega] using hb)
                have hright' : Relation.TransGen blueStep (fp (a + 2)) (fp (a + d)) := by
                  convert hright using 2; omega
                exact Relation.TransGen.trans (Relation.TransGen.single hstep2) hright'
      have hloop_eq : fp (t₀ + L) = fp t₀ := by simp [fp, Nat.add_mod_right]
      exact hKB_ac (fp t₀) ht₀KB (hloop_eq ▸ hcompress L t₀ hL_pos ht₀KB (hloop_eq.symm ▸ ht₀KB))

/-- **Avoiding-Palette Corollary (§7.4 `sector_skeleton_avoiding_two_dicoloring`):**
In the setting of `sector_skeleton_palette_two_dicoloring`, if `D` is oriented, `D.IsAcyclic S`,
`D.IsAcyclic (K \ S)`, no interior vertex `u ∈ I i` is adjacent to two distinct marks of `S`,
and each component `i` has a label `blueLab i` avoided by all boundary occurrences of `K \ S`
(automatic when at most 2 boundary labels appear on `I i`), then `D.IsAcyclicColoring 2 col`! -/
theorem sector_skeleton_avoiding_two_dicoloring {V : Type*} [Fintype V] [DecidableEq V]
    (D : HoleRotation.Digraph V)
    (hnd : ∀ u v : V, D.adj u v → ¬ D.adj v u)
    (S K : Finset V) (hSK : S ⊆ K)
    {m : ℕ} (I : Fin m → Finset V)
    (hI_disj_K : ∀ i : Fin m, Disjoint (I i) K)
    (hI_disj : ∀ i j : Fin m, i ≠ j → Disjoint (I i) (I j))
    (hcov : ∀ v : V, v ∈ K ∨ ∃ i : Fin m, v ∈ I i)
    (hno_inter : ∀ (i j : Fin m), i ≠ j → ∀ u ∈ I i, ∀ v ∈ I j, ¬ D.adj u v)
    (lab : Fin m → V → ZMod 3)
    (occLab : Fin m → V → ZMod 3 → Prop)
    (hlab_I : ∀ i : Fin m, IsCyclicLabelingDigraph D {v | v ∈ I i} (lab i))
    (hlab_KtoI : ∀ (i : Fin m) (x : V) (u : V), x ∈ K → x ∉ S → u ∈ I i → D.adj x u →
      ∃ lx : ZMod 3, occLab i x lx ∧ lab i u = lx + 1)
    (hlab_ItoK : ∀ (i : Fin m) (u : V) (y : V), u ∈ I i → y ∈ K → y ∉ S → D.adj u y →
      ∃ ly : ZMod 3, occLab i y ly ∧ ly = lab i u + 1)
    (blueLab : Fin m → ZMod 3)
    (havoid : ∀ (i : Fin m) (v : V), v ∈ K → v ∉ S → ¬ occLab i v (blueLab i))
    (hno_two_marks : ∀ (i : Fin m) (u : V), u ∈ I i → ∀ s₁ ∈ S, ∀ s₂ ∈ S,
      D.undirAdj s₁ u → D.undirAdj s₂ u → s₁ = s₂)
    (hS_ac : D.IsAcyclic S) (hKS_ac : D.IsAcyclic (K \ S)) :
    ∃ col : V → Fin 2, D.IsAcyclicColoring 2 col ∧ (∀ s ∈ S, col s = 1) := by
  let K_B : Finset V := K.filter fun v => v ∈ S ∨ ∃ i : Fin m, occLab i v (blueLab i)
  have hKB_eq : K_B = S := by
    ext v; simp only [K_B, Finset.mem_filter]
    constructor
    · rintro ⟨hvK, hvS | ⟨i, hocc⟩⟩
      · exact hvS
      · by_contra hvNS; exact havoid i v hvK hvNS hocc
    · intro hvS; exact ⟨hSK hvS, Or.inl hvS⟩
  let K_R : Finset V := K \ K_B
  have hKR_eq : K_R = K \ S := by rw [← hKB_eq]
  let O_B : Finset V := Finset.univ.filter fun v => ∃ i : Fin m, v ∈ I i ∧ lab i v = blueLab i
  let col : V → Fin 2 := fun v => if v ∈ K_B ∨ v ∈ O_B then 1 else 0
  refine ⟨col, ?_, fun s hs => by simp [col, hKB_eq, hs]⟩
  refine (sector_skeleton_palette_two_dicoloring D S K hSK I hI_disj_K hI_disj hcov hno_inter
    lab occLab hlab_I hlab_KtoI hlab_ItoK blueLab).mpr ⟨by change D.IsAcyclic K_R; rw [hKR_eq]; exact hKS_ac, ?_⟩
  intro x _ htr
  -- Every `blueStep y z` collapses to a direct arc `D.stepIn S y z`!
  have hstep_S : ∀ y z : V, (y ∈ K_B ∧ z ∈ K_B ∧ (D.adj y z ∨ ∃ u ∈ O_B, D.adj y u ∧ D.adj u z)) →
      D.stepIn S y z := by
    rintro y z ⟨hy, hz, hadj | ⟨u, huO, hyu, huz⟩⟩
    · exact ⟨hKB_eq ▸ hy, hKB_eq ▸ hz, hadj⟩
    · exfalso
      obtain ⟨i, hui, _⟩ := (Finset.mem_filter.mp huO).2
      have hyz : y = z := hno_two_marks i u hui y (hKB_eq ▸ hy) z (hKB_eq ▸ hz) (Or.inl hyu) (Or.inr huz)
      subst hyz; exact hnd y u hyu huz
  have hlift : ∀ a b : V,
      Relation.TransGen (fun y z => y ∈ K_B ∧ z ∈ K_B ∧ (D.adj y z ∨ ∃ u ∈ O_B, D.adj y u ∧ D.adj u z)) a b →
      Relation.TransGen (D.stepIn S) a b := by
    intro a b hab
    induction hab with
    | single h => exact Relation.TransGen.single (hstep_S _ _ h)
    | tail _ h ih => exact Relation.TransGen.tail ih (hstep_S _ _ h)
  exact hS_ac x (hlift x x htr)

/-- **Disjoint-Neighborhood Cyclic-Labeling Corollary (§7.4 `two_dicoloring_of_cyclic_labeling_disjoint_mark_nbrs`):**
In ANY finite oriented digraph `D` (no planarity needed!), if `S` induces a DAG (e.g., an independent
set), `O = V \ S` has a `ZMod 3` cyclic labeling `lab`, and every ordinary vertex sees AT MOST ONE
mark in `S`, then coloring `S ∪ {v ∉ S | lab v = 0}` Blue and the remaining two labels Red yields
an `IsAcyclicColoring D 2`! -/
theorem two_dicoloring_of_cyclic_labeling_disjoint_mark_nbrs {V : Type*} [Fintype V] [DecidableEq V]
    (D : HoleRotation.Digraph V) (hnd : ∀ u v : V, D.adj u v → ¬ D.adj v u)
    (S : Finset V) (hS_ac : D.IsAcyclic S)
    (lab : V → ZMod 3) (hlab : IsCyclicLabelingDigraph D {v | v ∉ S} lab)
    (hdisj_nbrs : ∀ v : V, v ∉ S → ∀ s₁ ∈ S, ∀ s₂ ∈ S,
      D.undirAdj s₁ v → D.undirAdj s₂ v → s₁ = s₂) :
    ∃ col : V → Fin 2, D.IsAcyclicColoring 2 col ∧ (∀ s ∈ S, col s = 1) := by
  refine sector_skeleton_avoiding_two_dicoloring D hnd S S (Finset.Subset.refl S) (m := 1)
    (fun _ => Finset.univ \ S)
    (fun _ => Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_sdiff.mp hv1).2 hv2)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun v => by by_cases hv : v ∈ S; exact Or.inl hv; exact Or.inr ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun _ => lab) (fun _ _ _ => False)
    (fun _ u v hu hv => hlab u v (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).2)
    (fun _ _ _ h1 h2 => (h2 h1).elim)
    (fun _ _ _ _ h1 h2 => (h2 h1).elim)
    (fun _ => 0)
    (fun _ _ _ _ h => h)
    (fun _ u hu => hdisj_nbrs u (Finset.mem_sdiff.mp hu).2)
    hS_ac
    (by
      rw [Finset.sdiff_self]
      intro v hcyc
      obtain ⟨k, f, hk, _, _, hst⟩ := (HoleRotation.Digraph.transGen_iff_exists_walk).mp hcyc
      exact Finset.notMem_empty _ (hst 0 hk).1)

/-- **DAG-Tree of Adjacent Marks Corollary (§7.4 `planar_dag_tree_marks_no_common_two_dicoloring`):**
In ANY connected simple planar oriented combinatorial map `M`, if all defective faces meet a
connected mark set `S` inducing a DAG (`(M.toDigraph hS).IsAcyclic S`, e.g., ANY oriented tree of
adjacent marks!) with no outside vertex adjacent to two distinct marks of `S`, then `M.toDigraph hS`
has an `IsAcyclicColoring _ 2` coloring all marks the same color! -/
theorem planar_dag_tree_marks_no_common_two_dicoloring {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (S : Finset M.Vertex)
    (hS_conn : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (MarkAdj M.toCombMap S) u v)
    (hS_ac : (M.toDigraph hS).IsAcyclic S)
    (hno_com : ∀ v : M.Vertex, v ∉ S → ∀ s₁ ∈ S, ∀ s₂ ∈ S,
      (M.toDigraph hS).undirAdj s₁ v → (M.toDigraph hS).undirAdj s₂ v → s₁ = s₂)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f) :
    ∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col ∧ (∀ s ∈ S, col s = 1) := by
  obtain ⟨lab, hlab⟩ := exists_cyclicLabeling_of_connected_marks M hconn hP S hS_conn hdef
  exact two_dicoloring_of_cyclic_labeling_disjoint_mark_nbrs (M.toDigraph hS)
    (M.toDigraph_isOriented hS) S hS_ac lab
    ((isCyclicLabeling_iff_digraph M hS _ lab).mp hlab) hno_com

end ConnectedSkeletonSectorTest

end DATG.Core.RootedSectors
