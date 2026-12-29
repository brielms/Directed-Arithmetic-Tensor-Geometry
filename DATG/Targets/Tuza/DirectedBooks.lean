/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.FluxSplitting
import DATG.Targets.Tuza.OrientedTuzaThreeHalves
import Mathlib.Tactic

/-!
# DATG.Targets.Tuza.DirectedBooks — Arbitrary-Multiplicity Directed-Book `C₃`-Tuza & Signed 2-Balancing

Public Tuza-target exports bridging Sovereign Core Engine #38 (`DATG.Core.FluxSplitting` §9.2:
`book_incidence_cover_le_pack_add_oddHit`, `book_incidence_bipartite_cover_eq_pack`, and
`euler_tour_two_coloring_balance`) directly to directed-triangle sets (`DirTri D`, `triArcs D`,
`tauC3 D`, `nuC3 D`) in `DATG.Targets.Tuza.OrientedTuzaThreeHalves` (digons allowed, arbitrary
book multiplicity!):

1. **`directed_book_tau_le_nu_add_oddHit`:**
   Whenever every directed triangle of `D` uses at most `2` shared arcs (equivalently
   `HasPrivateArc D`, at ARBITRARY book multiplicity!) and a set `R` of `r` arcs hits every odd
   simple circuit of the shared-arc multigraph `SharedPairEdge (triArcs D) R`, there exist an
   arc hitting set `C` and an arc-disjoint triangle packing `P` with `|C| ≤ |P| + r`, hence
   `tauC3 D ≤ nuC3 D + R.card`!
2. **`directed_book_bipartite_tau_eq_nu`:**
   Exact min-max equality `tauC3 D = nuC3 D` (witnessed by optimal `C` and `P` with
   `C.card = P.card = tauC3 D = nuC3 D`) whenever the shared-arc multigraph is bipartite, at
   arbitrary book multiplicity!
3. **`directed_book_signed_two_balance`:**
   Signed 2-balancing of the 2-shared-arc book-incidence multigraph: every finite digraph admits a
   `Bool` (`±1`) assignment on its 2-shared-arc directed triangles whose discrepancy at every shared
   arc is `≤ 1` on any non-Eulerian component, `0` everywhere on any even-size Eulerian component,
   and `0` off a single shared arc of discrepancy `2` on any odd-size Eulerian component.
-/

namespace DATG.Targets.Tuza.DirectedBooks

open scoped BigOperators Classical
open DATG.Core.HoleRotation
open DATG.Core.TotalUnimodularity
open DATG.Core.SignedTraversal
open DATG.Core.FluxSplitting
open DATG.Targets.Tuza.OrientedTuzaThreeHalves

section BookTuza

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Shared arcs of a digraph `D`: arcs belonging to at least `2` directed triangles of `D`. -/
noncomputable def sharedArcs (D : Digraph V) : Finset (Arc D) :=
  sharedElems (triArcs D)

lemma mem_sharedArcs_iff (D : Digraph V) (e : Arc D) :
    e ∈ sharedArcs D ↔ 2 ≤ (trisContaining D e).card := by
  unfold sharedArcs sharedElems trisContaining
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_triArcs]

/-- Every directed triangle uses at most `2` shared arcs if and only if `HasPrivateArc D`. -/
theorem hasPrivateArc_iff_card_shared_le_two (D : Digraph V) :
    HasPrivateArc D ↔ ∀ t : DirTri D, (triArcs D t ∩ sharedArcs D).card ≤ 2 := by
  constructor
  · intro hpriv t
    obtain ⟨e, hte, huniq⟩ := hpriv t
    have he_mem : e ∈ triArcs D t := mem_triArcs.mpr hte
    have he_not : e ∉ sharedArcs D := by
      rw [mem_sharedArcs_iff]
      have hsub : trisContaining D e ⊆ {t} := fun t' ht' =>
        Finset.mem_singleton.mpr (huniq t' (mem_trisContaining.mp ht'))
      have hle : (trisContaining D e).card ≤ 1 := by
        calc (trisContaining D e).card ≤ ({t} : Finset (DirTri D)).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton t
      omega
    have hsub : triArcs D t ∩ sharedArcs D ⊆ (triArcs D t).erase e := by
      intro a ha
      rcases Finset.mem_inter.mp ha with ⟨ha1, ha2⟩
      exact Finset.mem_erase.mpr ⟨fun h => he_not (h ▸ ha2), ha1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem he_mem, triArcs_card t] at hle
    exact hle
  · intro hle2 t
    have hne : (triArcs D t \ sharedArcs D).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : triArcs D t ⊆ sharedArcs D := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have h3 : (triArcs D t ∩ sharedArcs D).card = 3 := by
        rw [Finset.inter_eq_left.mpr hsub, triArcs_card t]
      have := hle2 t
      omega
    obtain ⟨e, he⟩ := hne
    rcases Finset.mem_sdiff.mp he with ⟨he_tri, he_nsh⟩
    refine ⟨e, mem_triArcs.mp he_tri, fun t' ht' => ?_⟩
    by_contra hne_t
    apply he_nsh
    rw [mem_sharedArcs_iff]
    have hsub : ({t, t'} : Finset (DirTri D)) ⊆ trisContaining D e := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact mem_trisContaining.mpr (mem_triArcs.mp he_tri)
      · rw [Finset.mem_singleton.mp h]; exact mem_trisContaining.mpr ht'
    have h2 : 2 ≤ (trisContaining D e).card := by
      calc 2 = ({t, t'} : Finset (DirTri D)).card := (Finset.card_pair (Ne.symm hne_t)).symm
        _ ≤ (trisContaining D e).card := Finset.card_le_card hsub
    exact h2

omit [DecidableEq V] in
/-- Weak duality `nuC3 D ≤ tauC3 D` for directed triangles of any finite digraph `D`. -/
lemma nuC3_le_tauC3 (D : Digraph V) : nuC3 D ≤ tauC3 D := by
  have hcover_ne :
      {v : ℕ | ∃ x : Arc D → ℕ, IsIntCover (c3Matrix D) (fun _ => 1) x ∧ ∑ e, 1 * x e = v}.Nonempty := by
    refine ⟨Fintype.card (Arc D), fun _ => 1, fun t => ?_, by simp⟩
    obtain ⟨e, he⟩ := c3Matrix_row_nonempty D t
    calc (1 : ℤ) = c3Matrix D t e * ((1 : ℕ) : ℤ) := by rw [he]; simp
      _ ≤ ∑ a : Arc D, c3Matrix D t a * ((1 : ℕ) : ℤ) :=
          Finset.single_le_sum (f := fun a : Arc D => c3Matrix D t a * ((1 : ℕ) : ℤ))
            (fun a _ => by dsimp only [c3Matrix]; split_ifs <;> decide)
            (Finset.mem_univ e)
  refine le_csInf hcover_ne ?_
  rintro v ⟨x, hx, rfl⟩
  refine csSup_le ⟨0, fun _ => 0, fun _ => by simp, by simp⟩ ?_
  rintro u ⟨y, hy, rfl⟩
  have hreal := weak_packing_covering_le (isFracCover_of_isIntCover hx) (isFracPacking_of_isIntPacking hy)
  have hu : (∑ t : DirTri D, ((1 : ℕ) : ℝ) * (y t : ℝ)) = ((∑ t : DirTri D, 1 * y t : ℕ) : ℝ) := by
    push_cast; rfl
  have hv : (∑ e : Arc D, ((1 : ℕ) : ℝ) * (x e : ℝ)) = ((∑ e : Arc D, 1 * x e : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hu, hv] at hreal
  exact_mod_cast hreal

/-- Any arc set `C` hitting every directed triangle upper-bounds `tauC3 D`. -/
private lemma tauC3_le_card_of_cover (D : Digraph V) {C : Finset (Arc D)}
    (hcov : ∀ t : DirTri D, ∃ e ∈ C, e ∈ triArcs D t) :
    tauC3 D ≤ C.card := by
  let x : Arc D → ℕ := fun e => if e ∈ C then 1 else 0
  have hx : IsIntCover (c3Matrix D) (fun _ => 1) x := fun t => by
    obtain ⟨e₀, he₀C, he₀t⟩ := hcov t
    have h1 : c3Matrix D t e₀ = 1 := by simp [c3Matrix, mem_triArcs.mp he₀t]
    have hx0 : x e₀ = 1 := by simp [x, he₀C]
    calc (1 : ℤ) = c3Matrix D t e₀ * (x e₀ : ℤ) := by rw [h1, hx0]; simp
      _ ≤ ∑ e : Arc D, c3Matrix D t e * (x e : ℤ) :=
          Finset.single_le_sum (f := fun e : Arc D => c3Matrix D t e * (x e : ℤ))
            (fun e _ => mul_nonneg
              (by dsimp only [c3Matrix]; split_ifs <;> decide)
              (Int.natCast_nonneg _)) (Finset.mem_univ e₀)
  have hsum : ∑ e : Arc D, 1 * x e = C.card := by simp [x]
  exact Nat.sInf_le ⟨x, hx, hsum⟩

/-- Any pairwise arc-disjoint family `P` of directed triangles lower-bounds `nuC3 D`. -/
private lemma card_le_nuC3_of_disjoint (D : Digraph V) {P : Finset (DirTri D)}
    (hdisj : ∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ → Disjoint (triArcs D t₁) (triArcs D t₂)) :
    P.card ≤ nuC3 D := by
  rw [nuC3_eq_indepNum_dual]
  exact card_le_indepNum fun t₁ ht₁ t₂ ht₂ ⟨hne, e, he1, he2⟩ =>
    Finset.disjoint_left.mp (hdisj t₁ ht₁ t₂ ht₂ hne) (mem_triArcs.mpr he1) (mem_triArcs.mpr he2)

/-- **Directed-Book Odd-Cycle-Hitting Tuza Bound (`directed_book_tau_le_nu_add_oddHit`):**
For ANY finite loopless digraph `D` (digons allowed, arbitrary book multiplicity!) in which every
directed triangle uses at most `2` shared arcs, if a subset `R : Finset (Arc D)` hits every odd
simple circuit of the induced shared-arc multigraph `SharedPairEdge (triArcs D) R`, then:
1. there exist an arc cover `C` and an arc-disjoint directed-triangle packing `P` with
   `C.card ≤ P.card + R.card`, AND
2. `tauC3 D ≤ nuC3 D + R.card`! -/
theorem directed_book_tau_le_nu_add_oddHit (D : Digraph V)
    (hle2 : ∀ t : DirTri D, (triArcs D t ∩ sharedArcs D).card ≤ 2)
    (R : Finset (Arc D))
    (hoddHit : ∀ (x : Arc D) (w : List (SharedPairEdge (triArcs D) R × Bool)),
      IsSimpleCircuit (fun e : SharedPairEdge (triArcs D) R => e.1.2.1)
        (fun e : SharedPairEdge (triArcs D) R => e.1.2.2) x w → Even w.length) :
    (∃ (C : Finset (Arc D)) (P : Finset (DirTri D)),
      (∀ t : DirTri D, ∃ e ∈ C, triHasArc D t e) ∧
      (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ → Disjoint (triArcs D t₁) (triArcs D t₂)) ∧
      C.card ≤ P.card + R.card) ∧
    tauC3 D ≤ nuC3 D + R.card := by
  obtain ⟨C, P, hcov, hdisj, hle⟩ :=
    book_incidence_cover_le_pack_add_oddHit (triArcs D) (triArcs_card (D := D)) hle2 R hoddHit
  have htau : tauC3 D ≤ C.card := tauC3_le_card_of_cover D hcov
  have hnu : P.card ≤ nuC3 D := card_le_nuC3_of_disjoint D hdisj
  refine ⟨⟨C, P, fun t => ?_, hdisj, hle⟩, by omega⟩
  obtain ⟨e, heC, het⟩ := hcov t
  exact ⟨e, heC, mem_triArcs.mp het⟩

/-- **Exact Bipartite Directed-Book Min-Max Equality (`directed_book_bipartite_tau_eq_nu`):**
Whenever every directed triangle of `D` uses at most `2` shared arcs and the shared-arc multigraph
has no odd simple circuit (at ARBITRARY book multiplicity, digons allowed!):
`tauC3 D = nuC3 D`, witnessed by an optimal arc cover `C` and optimal arc-disjoint packing `P`
with `C.card = P.card = tauC3 D = nuC3 D`! -/
theorem directed_book_bipartite_tau_eq_nu (D : Digraph V)
    (hle2 : ∀ t : DirTri D, (triArcs D t ∩ sharedArcs D).card ≤ 2)
    (hbip : ∀ (x : Arc D) (w : List (SharedPairEdge (triArcs D) ∅ × Bool)),
      IsSimpleCircuit (fun e : SharedPairEdge (triArcs D) ∅ => e.1.2.1)
        (fun e : SharedPairEdge (triArcs D) ∅ => e.1.2.2) x w → Even w.length) :
    (∃ (C : Finset (Arc D)) (P : Finset (DirTri D)),
      (∀ t : DirTri D, ∃ e ∈ C, triHasArc D t e) ∧
      (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ → Disjoint (triArcs D t₁) (triArcs D t₂)) ∧
      C.card = P.card) ∧
    tauC3 D = nuC3 D := by
  obtain ⟨C, P, hcov, hdisj, heq⟩ :=
    book_incidence_bipartite_cover_eq_pack (triArcs D) (triArcs_card (D := D)) hle2 hbip
  have htau : tauC3 D ≤ C.card := tauC3_le_card_of_cover D hcov
  have hnu : P.card ≤ nuC3 D := card_le_nuC3_of_disjoint D hdisj
  have hweak : nuC3 D ≤ tauC3 D := nuC3_le_tauC3 D
  refine ⟨⟨C, P, fun t => ?_, hdisj, heq⟩, by omega⟩
  obtain ⟨e, heC, het⟩ := hcov t
  exact ⟨e, heC, mem_triArcs.mp het⟩

/-! ## Section 2: Signed Euler-Tour 2-Balancing of Directed-Book Incidences -/

/-- Directed triangles of `D` that contain exactly `2` shared arcs (the edges of the book-incidence
multigraph linking their two shared spine arcs). -/
abbrev BookTriEdge (D : Digraph V) : Type _ :=
  {t : DirTri D // (triArcs D t ∩ sharedArcs D).card = 2}

/-- First shared spine arc of a 2-shared-arc directed triangle. -/
noncomputable def bookSpineU (D : Digraph V) (t : BookTriEdge D) : Arc D :=
  (Finset.card_eq_two.mp t.2).choose

/-- Second shared spine arc of a 2-shared-arc directed triangle. -/
noncomputable def bookSpineV (D : Digraph V) (t : BookTriEdge D) : Arc D :=
  (Finset.card_eq_two.mp t.2).choose_spec.choose

lemma bookSpine_spec (D : Digraph V) (t : BookTriEdge D) :
    bookSpineU D t ≠ bookSpineV D t ∧
    triArcs D t.1 ∩ sharedArcs D = {bookSpineU D t, bookSpineV D t} :=
  (Finset.card_eq_two.mp t.2).choose_spec.choose_spec

/-- At every shared arc `a ∈ sharedArcs D`, `colDeg` in the book-incidence multigraph equals the
exact count of color-`b` triangles in `BookTriEdge D` containing `a`. -/
lemma colDeg_bookSpine_eq (D : Digraph V) (col : BookTriEdge D → Bool) (b : Bool)
    {a : Arc D} (ha : a ∈ sharedArcs D) :
    colDeg (bookSpineU D) (bookSpineV D) col b a =
      (Finset.univ.filter fun t : BookTriEdge D => col t = b ∧ triHasArc D t.1 a).card := by
  unfold colDeg
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsp := (bookSpine_spec D t).2
    have hiff : triHasArc D t.1 a ↔ bookSpineU D t = a ∨ bookSpineV D t = a := by
      have h1 : triHasArc D t.1 a ↔ a ∈ triArcs D t.1 ∩ sharedArcs D := by
        simp [mem_triArcs, ha]
      rw [h1, hsp, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
    tauto
  · exact Finset.disjoint_filter.mpr fun t _ h1 h2 =>
      (bookSpine_spec D t).1 (h1.2.trans h2.2.symm)

/-- **Signed Book-Incidence 2-Balancing Theorem (`directed_book_signed_two_balance`):**
For ANY finite loopless digraph `D`, there exists a `Bool` (`±1`) signing `col : BookTriEdge D → Bool`
of all 2-shared-arc directed triangles such that on every connected component `C` of the
book-incidence multigraph `(Arc D, BookTriEdge D, bookSpineU D, bookSpineV D)`:
1. if `C` contains an odd-degree spine arc, then every arc `a ∈ C` has signed discrepancy `≤ 1`,
2. if every arc in `C` has even book-degree and `C` has an even number of 2-shared triangles, then
   every arc `a ∈ C` has signed discrepancy `0`,
3. if every arc in `C` has even book-degree and `C` has an odd number of 2-shared triangles, then
   a single spine arc `r ∈ C` has discrepancy `2` and every other `a ∈ C` has discrepancy `0`. -/
theorem directed_book_signed_two_balance (D : Digraph V) :
    ∃ col : BookTriEdge D → Bool,
      ∀ a₀ : Arc D,
        let u := bookSpineU D
        let v := bookSpineV D
        let C : Finset (Arc D) := Finset.univ.filter fun a => MultiCompRel u v a₀ a
        let EC : Finset (BookTriEdge D) := Finset.univ.filter fun t => u t ∈ C
        ((∃ y ∈ C, Odd (degM u v y)) →
          ∀ a ∈ C, |(colDeg u v col true a : ℤ) - (colDeg u v col false a : ℤ)| ≤ 1) ∧
        ((∀ y ∈ C, Even (degM u v y)) → Even EC.card →
          ∀ a ∈ C, (colDeg u v col true a : ℤ) - (colDeg u v col false a : ℤ) = 0) ∧
        ((∀ y ∈ C, Even (degM u v y)) → Odd EC.card →
          ∃ r ∈ C,
            |(colDeg u v col true r : ℤ) - (colDeg u v col false r : ℤ)| = 2 ∧
            ∀ a ∈ C, a ≠ r → (colDeg u v col true a : ℤ) - (colDeg u v col false a : ℤ) = 0) :=
  euler_tour_two_coloring_balance (bookSpineU D) (bookSpineV D)

end BookTuza

end DATG.Targets.Tuza.DirectedBooks
