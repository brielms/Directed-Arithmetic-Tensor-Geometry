/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.BlossomMatching
import DATG.Core.MatroidIntersection
import DATG.Core.TotalUnimodularity
import DATG.Core.IndependentSets
import DATG.Core.HypergraphNeighborhoodPacking
import DATG.Core.DirectedTreewidth
import DATG.Targets.Tuza.BoundedTreewidth
import DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap
import Mathlib.Tactic

/-!
# DATG.Targets.Tuza.UndirectedFrontier — Undirected Tuza Frontier Theorems

Lean 4.35 certification of Carbon #7 Pillar #3 (Undirected Tuza Frontier):

1. **Undirected Triangle Subfamily API & Link-Matching-Cover Metatheorem (`Section 1`, Lemma 3.0):**
   - `UndirTri`, `triEdges`, `UndirMultCap`, `tauUndir`, `nuUndir`, `tauStarUndir`, `nuStarUndir`,
     strong LP duality `tauStarUndir_eq_nuStarUndir` via `TotalUnimodularity.lp_packing_covering_duality`.
   - Link graph `triLink`, conflict edges `confEdges`, `HasLinkMatchingCover`, and
     `link_matching_cover_reduction`.
2. **All $4$-Degenerate & Partial $4$-Tree Hereditary Tuza (`Section 2`, Theorem 3.1):**
   - `fourDegenerate_hereditary_tuza_le_two` and `partialFourTree_hereditary_tuza_le_two`
     (zero automaton!), plus the sharp `d = 5` obstruction `K_5 \ K_2` (`obs5_no_linkMatchingCover`).
3. **All $8$-Degenerate $K_4$-Free & All $9$-Degenerate Cap-3 $K_4$-Free Hereditary Tuza (`Section 3`, Theorem 3.2):**
   - `eightDegenerate_k4Free_hereditary_tuza_le_two` & `partialEightTree_k4Free_hereditary_tuza_le_two`
     via König (`MatroidIntersection`), Tutte–Berge (`BlossomMatching`), Ramsey `R(3, 3) = 6`,
     and analytic Wagner `M_8` link covers.
   - `nineDegenerate_k4Free_capThree_hereditary_tuza_le_two` &
     `partialNineTree_k4Free_capThree_hereditary_tuza_le_two` via Staton's `5 / 14` theorem
     (`IndependentSets`), Tutte–Berge edge-extension, and analytic 4-matching decomposition.
4. **Exact $W_5$-Rigidity & Global $K_4$-Free Undirected Fractional Tuza (`Section 4`, Theorem 3.3):**
   - `k4Free_no_incidence_six_cycle` and `k4Free_conflict_c5_forces_W5`.
   - `k4Free_undir_frac_five_thirds` (`3 * nuStarUndir G H ≤ 5 * nuUndir G H`) and
     `k4Free_undir_frac_of_multCap` (`(3 * d - 2) * nuStarUndir G H ≤ (5 * d - 4) * nuUndir G H`,
     specializing to `7 * nuStarUndir ≤ 11 * nuUndir` at `d = 3`).
5. **Complete Cap-2 Undirected Hierarchy & Cap-3 $K_4$-Free Packing Floor (`Section 5`, Theorem 3.4):**
   - `capTwo_undir_tuza_le_two`, `capTwo_k4Free_tuza_three_halves`,
     `capTwo_k4Free_w5Free_tuza_ten_sevenths` via `IndependentSets` and Eulerian boundary parity.
   - `capThree_k4Free_tenProfile_packing_floor` and `capThree_k4Free_packing_floor` via
     `HypergraphNeighborhoodPacking`.
-/

namespace DATG.Targets.Tuza.UndirectedFrontier

open DATG.Core.BlossomMatching
open DATG.Core.MatroidIntersection
open DATG.Core.TotalUnimodularity
open DATG.Core.IndependentSets
open DATG.Core.HypergraphNeighborhoodPacking
open DATG.Core.DirectedTreewidth
open scoped BigOperators Classical

/-! ## Section 1: Undirected Triangle Subfamily API, LP Duality & Link-Matching-Cover Metatheorem -/

section SubfamilyAPI

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Undirected triangles (`3`-cliques) of a simple graph `G`, reusing `DATG.Targets.Tuza.UndirTriangle`. -/
abbrev UndirTri (G : SimpleGraph V) : Type _ :=
  DATG.Targets.Tuza.UndirTriangle G

/-- The `3`-element finset of `Sym2 V` edges belonging to an undirected triangle `t`. -/
noncomputable def triEdges {G : SimpleGraph V} (t : UndirTri G) : Finset (Sym2 V) :=
  t.1.offDiag.image (fun p => s(p.1, p.2))

omit [Fintype V] in
lemma mem_triEdges_iff {G : SimpleGraph V} {t : UndirTri G} {u v : V} :
    s(u, v) ∈ triEdges t ↔ u ≠ v ∧ u ∈ t.1 ∧ v ∈ t.1 := by
  simp only [triEdges, Finset.mem_image, Finset.mem_offDiag, Prod.exists, Sym2.eq_iff]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hab, ha, hb⟩
    · exact ⟨hab.symm, hb, ha⟩
  · rintro ⟨huv, hu, hv⟩
    exact ⟨u, v, ⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩

omit [Fintype V] in
lemma triEdges_eq_of_verts {G : SimpleGraph V} {t : UndirTri G} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ht : t.1 = {a, b, c}) :
    triEdges t = {s(a, b), s(b, c), s(a, c)} := by
  ext e
  induction e using Sym2.ind with | h u v =>
  rw [mem_triEdges_iff, ht]
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  constructor
  · rintro ⟨huv, hu, hv⟩
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (huv rfl).elim | tauto
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
    · exact ⟨hab, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨hab.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
    · exact ⟨hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · exact ⟨hbc.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
    · exact ⟨hac, Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨hac.symm, Or.inr (Or.inr rfl), Or.inl rfl⟩

omit [Fintype V] in
lemma triEdges_card {G : SimpleGraph V} (t : UndirTri G) : (triEdges t).card = 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, ht⟩ := Finset.card_eq_three.mp t.2.1
  rw [triEdges_eq_of_verts hab hac hbc ht]
  have h1 : s(a, b) ≠ s(b, c) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hac h1
  have h2 : s(a, b) ≠ s(a, c) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hbc h2
    · exact hac h1
  have h3 : s(b, c) ≠ s(a, c) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1.symm
    · exact hbc h1
  rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]

omit [Fintype V] in
lemma triEdges_nonempty {G : SimpleGraph V} (t : UndirTri G) : (triEdges t).Nonempty :=
  Finset.card_pos.mp (by rw [triEdges_card]; omega)

lemma triEdges_subset_edgeFinset {G : SimpleGraph V} (t : UndirTri G) :
    triEdges t ⊆ G.edgeFinset := by
  intro e he
  induction e using Sym2.ind with | h u v =>
  obtain ⟨huv, hu, hv⟩ := mem_triEdges_iff.mp he
  exact SimpleGraph.mem_edgeFinset.mpr (t.2.2 u hu v hv huv)

omit [Fintype V] in
lemma mem_verts_of_mem_triEdges {G : SimpleGraph V} {t : UndirTri G} {e : Sym2 V}
    (he : e ∈ triEdges t) {x : V} (hx : x ∈ e) : x ∈ t.1 := by
  induction e using Sym2.ind with | h u v =>
  obtain ⟨_, hu, hv⟩ := mem_triEdges_iff.mp he
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

omit [Fintype V] in
lemma triEdges_not_isDiag {G : SimpleGraph V} {t : UndirTri G} {e : Sym2 V}
    (he : e ∈ triEdges t) : ¬ e.IsDiag := by
  induction e using Sym2.ind with | h u v =>
  rw [Sym2.mk_isDiag_iff]
  exact (mem_triEdges_iff.mp he).1

omit [Fintype V] in
lemma undirTri_unique_of_two_edges {G : SimpleGraph V} {t₁ t₂ : UndirTri G}
    {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂)
    (h11 : e₁ ∈ triEdges t₁) (h12 : e₂ ∈ triEdges t₁)
    (h21 : e₁ ∈ triEdges t₂) (h22 : e₂ ∈ triEdges t₂) :
    t₁ = t₂ := by
  induction e₁ using Sym2.ind with | h a b =>
  induction e₂ using Sym2.ind with | h c d =>
  obtain ⟨hab, ha1, hb1⟩ := mem_triEdges_iff.mp h11
  obtain ⟨hcd, hc1, hd1⟩ := mem_triEdges_iff.mp h12
  obtain ⟨_, ha2, hb2⟩ := mem_triEdges_iff.mp h21
  obtain ⟨_, hc2, hd2⟩ := mem_triEdges_iff.mp h22
  have hsub1 : ({a, b, c, d} : Finset V) ⊆ t₁.1 := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hsub2 : ({a, b, c, d} : Finset V) ⊆ t₂.1 := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h3 : 3 ≤ ({a, b, c, d} : Finset V).card := by
    by_cases hca : c = a
    · have hdb : d ≠ b := fun h => hne (by rw [hca, h])
      have hda : d ≠ a := fun h => hcd (hca.trans h.symm)
      have hsub : ({a, b, d} : Finset V) ⊆ {a, b, c, d} := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      refine le_trans ?_ (Finset.card_le_card hsub)
      rw [Finset.card_insert_of_notMem (by simp [hab, hda.symm]), Finset.card_pair hdb.symm]
    · by_cases hcb : c = b
      · have hda : d ≠ a := fun h => hne (by rw [hcb, h, Sym2.eq_swap])
        have hdb : d ≠ b := fun h => hcd (hcb.trans h.symm)
        have hsub : ({a, b, d} : Finset V) ⊆ {a, b, c, d} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        refine le_trans ?_ (Finset.card_le_card hsub)
        rw [Finset.card_insert_of_notMem (by simp [hab, hda.symm]), Finset.card_pair hdb.symm]
      · have hsub : ({a, b, c} : Finset V) ⊆ {a, b, c, d} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        refine le_trans ?_ (Finset.card_le_card hsub)
        rw [Finset.card_insert_of_notMem (by simp [hab, Ne.symm hca]), Finset.card_pair (Ne.symm hcb)]
  have heq1 : ({a, b, c, d} : Finset V) = t₁.1 :=
    Finset.eq_of_subset_of_card_le hsub1 (by rw [t₁.2.1]; exact h3)
  have heq2 : ({a, b, c, d} : Finset V) = t₂.1 :=
    Finset.eq_of_subset_of_card_le hsub2 (by rw [t₂.2.1]; exact h3)
  exact Subtype.ext (heq1.symm.trans heq2)

omit [Fintype V] in
lemma card_inter_triEdges_le_one {G : SimpleGraph V} {t₁ t₂ : UndirTri G} (hne : t₁ ≠ t₂) :
    (triEdges t₁ ∩ triEdges t₂).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
  by_contra hee
  exact hne (undirTri_unique_of_two_edges hee
    (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
    (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2)

omit [Fintype V] in
lemma undirTri_third_vertex {G : SimpleGraph V} {t : UndirTri G} {a b : V}
    (he : s(a, b) ∈ triEdges t) :
    ∃ c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t.1 = {a, b, c} ∧
      triEdges t = {s(a, b), s(b, c), s(a, c)} := by
  obtain ⟨hab, ha, hb⟩ := mem_triEdges_iff.mp he
  have hcard1 : ((t.1.erase a).erase b).card = 1 := by
    have h1 := Finset.card_erase_add_one ha
    have hb' : b ∈ t.1.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have h2 := Finset.card_erase_add_one hb'
    have h3 := t.2.1
    omega
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard1
  have hc_mem : c ∈ (t.1.erase a).erase b := hc_eq ▸ Finset.mem_singleton_self c
  have hcb : c ≠ b := (Finset.mem_erase.mp hc_mem).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
  have hc_t : c ∈ t.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).2
  have hteq : t.1 = {a, b, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [t.2.1, Finset.card_insert_of_notMem (by simp [hab, hca.symm]), Finset.card_pair hcb.symm]
  exact ⟨c, hab, hca.symm, hcb.symm, hteq, triEdges_eq_of_verts hab hca.symm hcb.symm hteq⟩

/-- Number of triangles in subfamily `H` containing undirected edge `e`. -/
noncomputable def undirEdgeMult (G : SimpleGraph V) (H : Finset (UndirTri G)) (e : Sym2 V) : ℕ :=
  (H.filter fun t => e ∈ triEdges t).card

/-- Uniform edge-multiplicity cap `d` for a selected undirected triangle family `H`. -/
def UndirMultCap (G : SimpleGraph V) (H : Finset (UndirTri G)) (d : ℕ) : Prop :=
  ∀ e : Sym2 V, undirEdgeMult G H e ≤ d

/-- An edge set `C ⊆ E(G)` covers triangle subfamily `H` if it hits every `t ∈ H`. -/
def IsUndirTriCover (G : SimpleGraph V) (H : Finset (UndirTri G)) (C : Finset (Sym2 V)) : Prop :=
  C ⊆ G.edgeFinset ∧ ∀ t ∈ H, ∃ e ∈ C, e ∈ triEdges t

/-- A subfamily `P ⊆ H` is a triangle packing if its triangles are pairwise edge-disjoint. -/
def IsUndirTriPacking (G : SimpleGraph V) (H P : Finset (UndirTri G)) : Prop :=
  P ⊆ H ∧ ∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ → Disjoint (triEdges t₁) (triEdges t₂)

/-- Minimum edge-transversal number `τ(H)` of an undirected triangle subfamily `H`. -/
noncomputable def tauUndir (G : SimpleGraph V) (H : Finset (UndirTri G)) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (Sym2 V), IsUndirTriCover G H C ∧ C.card = k}

/-- Maximum edge-disjoint packing number `ν(H)` of an undirected triangle subfamily `H`. -/
noncomputable def nuUndir (G : SimpleGraph V) (H : Finset (UndirTri G)) : ℕ :=
  (H.powerset.filter (IsUndirTriPacking G H)).sup Finset.card

/-- Triangle–edge `{0, 1}` incidence matrix of a selected undirected triangle subfamily `H`. -/
noncomputable def undirSelMatrix (G : SimpleGraph V) (H : Finset (UndirTri G)) :
    Matrix {t : UndirTri G // t ∈ H} {e : Sym2 V // e ∈ G.edgeFinset} ℤ :=
  fun t e => if e.1 ∈ triEdges t.1 then 1 else 0

/-- Fractional transversal number `τ*(H)` of an undirected triangle subfamily `H`. -/
noncomputable def tauStarUndir (G : SimpleGraph V) (H : Finset (UndirTri G)) : ℝ :=
  tauStar (undirSelMatrix G H) (fun _ => 1) (fun _ => 1)

/-- Fractional packing number `ν*(H)` of an undirected triangle subfamily `H`. -/
noncomputable def nuStarUndir (G : SimpleGraph V) (H : Finset (UndirTri G)) : ℝ :=
  nuStar (undirSelMatrix G H) (fun _ => 1) (fun _ => 1)

lemma undirSelMatrix_zero_one (G : SimpleGraph V) (H : Finset (UndirTri G))
    (t : {t : UndirTri G // t ∈ H}) (e : {e : Sym2 V // e ∈ G.edgeFinset}) :
    undirSelMatrix G H t e = 0 ∨ undirSelMatrix G H t e = 1 := by
  dsimp only [undirSelMatrix]; split_ifs <;> simp

lemma undirSelMatrix_row_nonempty (G : SimpleGraph V) (H : Finset (UndirTri G))
    (t : {t : UndirTri G // t ∈ H}) :
    ∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, undirSelMatrix G H t e = 1 := by
  obtain ⟨e, he⟩ := triEdges_nonempty t.1
  exact ⟨⟨e, triEdges_subset_edgeFinset t.1 he⟩, by simp [undirSelMatrix, he]⟩

/-- **Strong LP Duality (`τ*(H) = ν*(H)`)** for every undirected triangle subfamily `H`,
bridged directly to `TotalUnimodularity.lp_packing_covering_duality`. -/
theorem tauStarUndir_eq_nuStarUndir (G : SimpleGraph V) (H : Finset (UndirTri G)) :
    tauStarUndir G H = nuStarUndir G H :=
  lp_packing_covering_duality
    (fun t e => by rcases undirSelMatrix_zero_one G H t e with h | h <;> omega)
    (fun _ => 1) (fun _ => 1)
    (fun t _ => by
      obtain ⟨e, he⟩ := undirSelMatrix_row_nonempty G H t
      exact ⟨e, by omega⟩)

omit [Fintype V] in
lemma isUndirTriPacking_empty (G : SimpleGraph V) (H : Finset (UndirTri G)) :
    IsUndirTriPacking G H ∅ :=
  ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim⟩

omit [Fintype V] in
lemma card_le_nuUndir {G : SimpleGraph V} {H P : Finset (UndirTri G)}
    (hP : IsUndirTriPacking G H P) : P.card ≤ nuUndir G H :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP.1, hP⟩)

omit [Fintype V] in
lemma exists_max_undirTriPacking (G : SimpleGraph V) (H : Finset (UndirTri G)) :
    ∃ P : Finset (UndirTri G), IsUndirTriPacking G H P ∧ P.card = nuUndir G H := by
  have hne : (H.powerset.filter (IsUndirTriPacking G H)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isUndirTriPacking_empty G H⟩⟩
  obtain ⟨P, hP, hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨P, (Finset.mem_filter.mp hP).2, hsup.symm⟩

omit [Fintype V] in
lemma nuUndir_mono {G : SimpleGraph V} {H₁ H₂ : Finset (UndirTri G)} (hsub : H₁ ⊆ H₂) :
    nuUndir G H₁ ≤ nuUndir G H₂ := by
  obtain ⟨P, hP, hcard⟩ := exists_max_undirTriPacking G H₁
  rw [← hcard]
  exact card_le_nuUndir ⟨hP.1.trans hsub, hP.2⟩

lemma tauUndir_le_card {G : SimpleGraph V} {H : Finset (UndirTri G)} {C : Finset (Sym2 V)}
    (hC : IsUndirTriCover G H C) : tauUndir G H ≤ C.card :=
  Nat.sInf_le ⟨C, hC, rfl⟩

lemma exists_min_undirTriCover (G : SimpleGraph V) (H : Finset (UndirTri G)) :
    ∃ C : Finset (Sym2 V), IsUndirTriCover G H C ∧ C.card = tauUndir G H := by
  have hex : {k : ℕ | ∃ C : Finset (Sym2 V), IsUndirTriCover G H C ∧ C.card = k}.Nonempty := by
    refine ⟨G.edgeFinset.card, G.edgeFinset, ⟨Finset.Subset.rfl, fun t _ => ?_⟩, rfl⟩
    obtain ⟨e, he⟩ := triEdges_nonempty t
    exact ⟨e, triEdges_subset_edgeFinset t he, he⟩
  exact Nat.sInf_mem hex

lemma tauUndir_empty (G : SimpleGraph V) : tauUndir G ∅ = 0 := by
  have hle : tauUndir G ∅ ≤ 0 :=
    tauUndir_le_card ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim⟩
  omega

omit [Fintype V] in
lemma nuUndir_empty (G : SimpleGraph V) : nuUndir G ∅ = 0 := by
  obtain ⟨P, hP, hc⟩ := exists_max_undirTriPacking G ∅
  rw [Finset.subset_empty.mp hP.1] at hc
  exact hc.symm

lemma tauUndir_le_card_family (G : SimpleGraph V) (H : Finset (UndirTri G)) :
    tauUndir G H ≤ H.card := by
  let C : Finset (Sym2 V) := H.image fun t => (triEdges_nonempty t).choose
  have hcov : IsUndirTriCover G H C := by
    refine ⟨fun e he => ?_, fun t ht => ?_⟩
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
      exact triEdges_subset_edgeFinset t (triEdges_nonempty t).choose_spec
    · exact ⟨(triEdges_nonempty t).choose, Finset.mem_image_of_mem _ ht, (triEdges_nonempty t).choose_spec⟩
  exact (tauUndir_le_card hcov).trans Finset.card_image_le

/-- Trivial universal bound `τ(H) ≤ 3 * ν(H)` for every undirected triangle subfamily `H`. -/
theorem tauUndir_le_three_mul_nuUndir (G : SimpleGraph V) (H : Finset (UndirTri G)) :
    tauUndir G H ≤ 3 * nuUndir G H := by
  obtain ⟨P, hP, hPcard⟩ := exists_max_undirTriPacking G H
  let C : Finset (Sym2 V) := P.biUnion triEdges
  have hcov : IsUndirTriCover G H C := by
    refine ⟨fun e he => ?_, fun t ht => ?_⟩
    · obtain ⟨s, _, hes⟩ := Finset.mem_biUnion.mp he
      exact triEdges_subset_edgeFinset s hes
    · by_cases htP : t ∈ P
      · obtain ⟨e, he⟩ := triEdges_nonempty t
        exact ⟨e, Finset.mem_biUnion.mpr ⟨t, htP, he⟩, he⟩
      · by_contra hno
        push Not at hno
        have hdisj : ∀ s ∈ P, Disjoint (triEdges t) (triEdges s) := fun s hs =>
          Finset.disjoint_left.mpr fun e het hes => hno e (Finset.mem_biUnion.mpr ⟨s, hs, hes⟩) het
        have hP' : IsUndirTriPacking G H (insert t P) := by
          refine ⟨Finset.insert_subset ht hP.1, fun t₁ h1 t₂ h2 hne => ?_⟩
          rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
            rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact (hne rfl).elim
          · exact hdisj t₂ h2'
          · exact (hdisj t₁ h1').symm
          · exact hP.2 t₁ h1' t₂ h2' hne
        have hle := card_le_nuUndir hP'
        rw [Finset.card_insert_of_notMem htP, hPcard] at hle
        omega
  calc tauUndir G H ≤ C.card := tauUndir_le_card hcov
    _ ≤ ∑ s ∈ P, (triEdges s).card := Finset.card_biUnion_le
    _ = ∑ _s ∈ P, 3 := Finset.sum_congr rfl fun s _ => triEdges_card s
    _ = 3 * nuUndir G H := by rw [Finset.sum_const, smul_eq_mul, mul_comm, hPcard]

/-! ### Link Graph, Incident Conflict Edges, & Lemma 3.0 (Link-Matching-Cover Metatheorem) -/

/-- The `H`-link graph of vertex `z`: edges `{u, v}` with `{z, u, v} ∈ H`. -/
def triLink (G : SimpleGraph V) (H : Finset (UndirTri G)) (z : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ≠ z ∧ v ≠ z ∧ ∃ t ∈ H, t.1 = {z, u, v}
  symm := ⟨fun u v ⟨huv, huz, hvz, t, htH, ht⟩ =>
    ⟨huv.symm, hvz, huz, t, htH, by rw [ht]; ext x; simp; tauto⟩⟩
  loopless := ⟨fun u ⟨huu, _⟩ => huu rfl⟩

/-- Incident conflict edges of a matching `M` in a simple graph `L`: edges of `L \ M`
touching at least one vertex covered by `M`. -/
noncomputable def confEdges {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (M : Finset (Sym2 W)) : Finset (Sym2 W) :=
  (L.edgeFinset \ M).filter fun e => ∃ w ∈ e, IsCovered M w

lemma mem_confEdges {W : Type*} [Fintype W] [DecidableEq W]
    {L : SimpleGraph W} {M : Finset (Sym2 W)} {e : Sym2 W} :
    e ∈ confEdges L M ↔ e ∈ L.edgeFinset ∧ e ∉ M ∧ ∃ w ∈ e, IsCovered M w := by
  simp [confEdges, Finset.mem_filter, Finset.mem_sdiff, and_assoc]

/-- Link-Matching-Cover property on a finite simple graph `L`: existence of a nonempty matching
`M` and vertex set `U` of size `|U| ≤ |M|` hitting every edge of `confEdges L M`. -/
def HasLinkMatchingCover {W : Type*} [Fintype W] [DecidableEq W] (L : SimpleGraph W) : Prop :=
  ∃ (M : Finset (Sym2 W)) (U : Finset W),
    IsMatching L M ∧ M.Nonempty ∧ U.card ≤ M.card ∧
    ∀ e ∈ confEdges L M, ∃ w ∈ U, w ∈ e

/-- **Lemma 3.0 (Link-Matching-Cover Reduction Metatheorem):**
If vertex `z` has a nonempty matching `M` in `triLink G H z` and a vertex cover `U` of
`confEdges (triLink G H z) M` with `U.card ≤ M.card`, then peeling `C_z := M ∪ {s(z, w) | w ∈ U}`
produces a strictly smaller subfamily `H' ⊂ H` satisfying
`tauUndir G H ≤ tauUndir G H' + 2 * M.card` and `nuUndir G H' + M.card ≤ nuUndir G H`. -/
theorem link_matching_cover_reduction (G : SimpleGraph V) (H : Finset (UndirTri G)) (z : V)
    (hL : HasLinkMatchingCover (triLink G H z)) :
    ∃ (H' : Finset (UndirTri G)) (p : ℕ),
      H' ⊆ H ∧ H'.card < H.card ∧ 1 ≤ p ∧
      tauUndir G H ≤ tauUndir G H' + 2 * p ∧
      nuUndir G H' + p ≤ nuUndir G H := by
  obtain ⟨M, U, hM, hMne, hUM, hUcov⟩ := hL
  let L := triLink G H z
  have hM_sub_G : M ⊆ G.edgeFinset := by
    intro e he
    induction e using Sym2.ind with | h u v =>
    obtain ⟨huv, _, _, t, _, ht⟩ := SimpleGraph.mem_edgeFinset.mp (hM.1 he)
    exact SimpleGraph.mem_edgeFinset.mpr (t.2.2 u (by rw [ht]; simp) v (by rw [ht]; simp) huv)
  -- For each edge `e ∈ M`, extract the unique triangle `t ∈ H` with vertices `{z} ∪ e`.
  have hexT : ∀ e ∈ M, ∃ t ∈ H, e ∈ triEdges t ∧ z ∈ t.1 := by
    intro e he
    induction e using Sym2.ind with | h u v =>
    obtain ⟨huv, huz, hvz, t, htH, ht⟩ := SimpleGraph.mem_edgeFinset.mp (hM.1 he)
    exact ⟨t, htH, mem_triEdges_iff.mpr ⟨huv, by rw [ht]; simp, by rw [ht]; simp⟩, by rw [ht]; simp⟩
  let pickT (e : Sym2 V) : UndirTri G :=
    if h : e ∈ M then (hexT e h).choose else (hexT hMne.choose hMne.choose_spec).choose
  have hpickT_mem : ∀ e ∈ M, pickT e ∈ H ∧ e ∈ triEdges (pickT e) ∧ z ∈ (pickT e).1 := fun e he => by
    simp only [pickT, he, ↓reduceDIte]
    exact (hexT e he).choose_spec
  have hpickT_verts : ∀ e ∈ M, ∀ x ∈ (pickT e).1, x = z ∨ x ∈ e := by
    intro e he x hx
    induction e using Sym2.ind with | h u v =>
    have hspec := hpickT_mem s(u, v) he
    obtain ⟨huv, huz, hvz, t', _, ht'⟩ := SimpleGraph.mem_edgeFinset.mp (hM.1 he)
    have hsub : ({z, u, v} : Finset V) ⊆ (pickT s(u, v)).1 := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hspec.2.2
      · exact (mem_triEdges_iff.mp hspec.2.1).2.1
      · exact (mem_triEdges_iff.mp hspec.2.1).2.2
    have hcard3 : ({z, u, v} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huz.symm, hvz.symm]), Finset.card_pair huv]
    have heq : ({z, u, v} : Finset V) = (pickT s(u, v)).1 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [(pickT s(u, v)).2.1, hcard3])
    rw [← heq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Sym2.mem_mk_left _ _)
    · exact Or.inr (Sym2.mem_mk_right _ _)
  have hpickT_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      Disjoint (triEdges (pickT e₁)) (triEdges (pickT e₂)) := by
    intro e₁ h1 e₂ h2 hne
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    induction f using Sym2.ind with | h a b =>
    obtain ⟨hab, ha1, hb1⟩ := mem_triEdges_iff.mp hf1
    obtain ⟨_, ha2, hb2⟩ := mem_triEdges_iff.mp hf2
    have ha_or1 := hpickT_verts e₁ h1 a ha1
    have hb_or1 := hpickT_verts e₁ h1 b hb1
    have ha_or2 := hpickT_verts e₂ h2 a ha2
    have hb_or2 := hpickT_verts e₂ h2 b hb2
    rcases ha_or1 with rfl | hae1
    · have hbz : b ≠ a := hab.symm
      have hbe1 : b ∈ e₁ := hb_or1.resolve_left hbz
      have hbe2 : b ∈ e₂ := hb_or2.resolve_left hbz
      exact hne (hM.edge_unique h1 h2 hbe1 hbe2)
    · rcases ha_or2 with rfl | hae2
      · have hbz : b ≠ a := hab.symm
        have hbe1 : b ∈ e₁ := hb_or1.resolve_left hbz
        have hbe2 : b ∈ e₂ := hb_or2.resolve_left hbz
        exact hne (hM.edge_unique h1 h2 hbe1 hbe2)
      · exact hne (hM.edge_unique h1 h2 hae1 hae2)
  have hpickT_inj : Set.InjOn pickT M := by
    intro e₁ h1 e₂ h2 heq
    by_contra hne
    obtain ⟨f, hf⟩ := triEdges_nonempty (pickT e₁)
    exact Finset.disjoint_left.mp (hpickT_disj e₁ h1 e₂ h2 hne) hf (heq ▸ hf)
  let Pz : Finset (UndirTri G) := M.image pickT
  have hPz_card : Pz.card = M.card := Finset.card_image_of_injOn hpickT_inj
  have hPz_pack : IsUndirTriPacking G H Pz := by
    refine ⟨fun t ht => ?_, fun t₁ h1 t₂ h2 hne => ?_⟩
    · obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp ht
      exact (hpickT_mem e heM).1
    · obtain ⟨e₁, h1M, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, h2M, rfl⟩ := Finset.mem_image.mp h2
      exact hpickT_disj e₁ h1M e₂ h2M fun h => hne (congrArg pickT h)
  -- Define `Cz := M ∪ {s(z, w) | w ∈ U ∧ G.Adj z w}` and `H' := {t ∈ H | Disjoint (triEdges t) Cz}`.
  let spokes : Finset (Sym2 V) := (U.filter (G.Adj z)).image fun w => s(z, w)
  let Cz : Finset (Sym2 V) := M ∪ spokes
  have hCz_sub : Cz ⊆ G.edgeFinset := by
    refine Finset.union_subset hM_sub_G fun e he => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hw).2
  have hCz_card : Cz.card ≤ 2 * M.card := by
    have hsp : spokes.card ≤ U.card :=
      Finset.card_image_le.trans (Finset.card_filter_le U _)
    have hu : Cz.card ≤ M.card + spokes.card := Finset.card_union_le M spokes
    omega
  let H' : Finset (UndirTri G) := H.filter fun t => Disjoint (triEdges t) Cz
  have hH'_sub : H' ⊆ H := Finset.filter_subset _ _
  have hH'_lt : H'.card < H.card := by
    obtain ⟨e₀, he₀⟩ := hMne
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hH'_sub, fun heq => ?_⟩)
    have ht0 : pickT e₀ ∈ H' := heq ▸ (hpickT_mem e₀ he₀).1
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp ht0).2
      (hpickT_mem e₀ he₀).2.1 (Finset.mem_union_left _ he₀)
  -- Cover upper bound: `tauUndir G H ≤ tauUndir G H' + 2 * M.card`.
  have htau : tauUndir G H ≤ tauUndir G H' + 2 * M.card := by
    obtain ⟨C', hC', hC'card⟩ := exists_min_undirTriCover G H'
    have hcov : IsUndirTriCover G H (C' ∪ Cz) := by
      refine ⟨Finset.union_subset hC'.1 hCz_sub, fun t htH => ?_⟩
      by_cases hd : Disjoint (triEdges t) Cz
      · obtain ⟨e, heC', het⟩ := hC'.2 t (Finset.mem_filter.mpr ⟨htH, hd⟩)
        exact ⟨e, Finset.mem_union_left _ heC', het⟩
      · obtain ⟨e, het, heCz⟩ := Finset.not_disjoint_iff.mp hd
        exact ⟨e, Finset.mem_union_right _ heCz, het⟩
    calc tauUndir G H ≤ (C' ∪ Cz).card := tauUndir_le_card hcov
      _ ≤ C'.card + Cz.card := Finset.card_union_le C' Cz
      _ ≤ tauUndir G H' + 2 * M.card := by omega
  -- Packing lower bound: every `t' ∈ H'` is edge-disjoint from every `t ∈ Pz`.
  have hH'_disj_Pz : ∀ t' ∈ H', ∀ t ∈ Pz, Disjoint (triEdges t') (triEdges t) := by
    intro t' ht' t ht
    obtain ⟨ht'H, ht'Cz⟩ := Finset.mem_filter.mp ht'
    obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.disjoint_left]
    intro f hft' hft
    induction f using Sym2.ind with | h a b =>
    obtain ⟨hab, ha', hb'⟩ := mem_triEdges_iff.mp hft'
    obtain ⟨_, ha, hb⟩ := mem_triEdges_iff.mp hft
    have ha_or := hpickT_verts e heM a ha
    have hb_or := hpickT_verts e heM b hb
    -- Case 1: neither `a` nor `b` is `z`, so `s(a, b) = e ∈ M ⊆ Cz`, contradicting `ht'Cz`.
    have hcase_spoke : ∀ (w : V), w ∈ e → s(z, w) ∈ triEdges t' → False := by
      intro w hwe hzw
      obtain ⟨y, hzw_ne, hzy_ne, hwy_ne, ht'eq, _⟩ := undirTri_third_vertex hzw
      have hwy_adj : L.Adj w y := ⟨hwy_ne, hzw_ne.symm, hzy_ne.symm, t', ht'H, ht'eq⟩
      have hwy_edge : s(w, y) ∈ L.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hwy_adj
      have hwy_tri : s(w, y) ∈ triEdges t' :=
        mem_triEdges_iff.mpr ⟨hwy_ne, by rw [ht'eq]; simp, by rw [ht'eq]; simp⟩
      have hwy_notM : s(w, y) ∉ M := fun hmem =>
        Finset.disjoint_left.mp ht'Cz hwy_tri (Finset.mem_union_left _ hmem)
      have hwy_conf : s(w, y) ∈ confEdges L M :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwy_edge, hwy_notM⟩, w, Sym2.mem_mk_left w y, e, heM, hwe⟩
      obtain ⟨x, hxU, hxwy⟩ := hUcov s(w, y) hwy_conf
      rcases Sym2.mem_iff.mp hxwy with rfl | rfl
      · have hzxG : G.Adj z x := t'.2.2 z (by rw [ht'eq]; simp) x (by rw [ht'eq]; simp) hzw_ne
        exact Finset.disjoint_left.mp ht'Cz hzw
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxU, hzxG⟩, rfl⟩))
      · have hzyG : G.Adj z x := t'.2.2 z (by rw [ht'eq]; simp) x (by rw [ht'eq]; simp) hzy_ne
        have hzy_tri : s(z, x) ∈ triEdges t' :=
          mem_triEdges_iff.mpr ⟨hzy_ne, by rw [ht'eq]; simp, by rw [ht'eq]; simp⟩
        exact Finset.disjoint_left.mp ht'Cz hzy_tri
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxU, hzyG⟩, rfl⟩))
    rcases ha_or with rfl | hae
    · exact hcase_spoke b (hb_or.resolve_left hab.symm) hft'
    · rcases hb_or with rfl | hbe
      · exact hcase_spoke a hae (by simpa [Sym2.eq_swap] using hft')
      · -- Both `a, b ∈ e` with `a ≠ b`, so `s(a, b) = e ∈ M ⊆ Cz`!
        have heq_e : s(a, b) = e := by
          induction e using Sym2.ind with | h u v =>
          rcases Sym2.mem_iff.mp hae with rfl | rfl <;> rcases Sym2.mem_iff.mp hbe with rfl | rfl
          · exact (hab rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hab rfl).elim
        exact Finset.disjoint_left.mp ht'Cz hft' (Finset.mem_union_left _ (heq_e ▸ heM))
  have hnu : nuUndir G H' + M.card ≤ nuUndir G H := by
    obtain ⟨P', hP', hP'card⟩ := exists_max_undirTriPacking G H'
    have hdisjP : Disjoint P' Pz := Finset.disjoint_left.mpr fun t ht1 ht2 => by
      obtain ⟨e, he⟩ := triEdges_nonempty t
      exact Finset.disjoint_left.mp (hH'_disj_Pz t (hP'.1 ht1) t ht2) he he
    have hpack : IsUndirTriPacking G H (P' ∪ Pz) := by
      refine ⟨Finset.union_subset (hP'.1.trans hH'_sub) hPz_pack.1, fun t₁ h1 t₂ h2 hne => ?_⟩
      rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
      · exact hP'.2 t₁ h1' t₂ h2' hne
      · exact hH'_disj_Pz t₁ (hP'.1 h1') t₂ h2'
      · exact (hH'_disj_Pz t₂ (hP'.1 h2') t₁ h1').symm
      · exact hPz_pack.2 t₁ h1' t₂ h2' hne
    have hle := card_le_nuUndir hpack
    rw [Finset.card_union_of_disjoint hdisjP, hP'card, hPz_card] at hle
    exact hle
  exact ⟨H', M.card, hH'_sub, hH'_lt, Finset.card_pos.mpr hMne, htau, hnu⟩

/-! ### Degeneracy & General Link-Matching-Cover Reduction Lemmas -/

/-- A finite simple graph `G` is `k`-degenerate if every nonempty vertex subset `S` contains a
vertex with at most `k` neighbors inside `S`. -/
def IsKDegenerate (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ z ∈ S, (S.filter (G.Adj z)).card ≤ k

/-- Every partial `k`-tree is `k`-degenerate (immediate from `DirectedTreewidth.isPartialKTree_degenerate`). -/
lemma isKDegenerate_of_isPartialKTree {G : SimpleGraph V} {k : ℕ} (h : IsPartialKTree G k) :
    IsKDegenerate G k :=
  fun S hS => isPartialKTree_degenerate h S hS

/-- Transfer `HasLinkMatchingCover` across a graph isomorphism. -/
lemma hasLinkMatchingCover_congr {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₁] [DecidableEq W₂] {L₁ : SimpleGraph W₁} {L₂ : SimpleGraph W₂}
    (iso : L₁ ≃g L₂) (h : HasLinkMatchingCover L₁) : HasLinkMatchingCover L₂ := by
  obtain ⟨M, U, hM, hMne, hUM, hUcov⟩ := h
  let M' : Finset (Sym2 W₂) := M.image (Sym2.map iso)
  let U' : Finset W₂ := U.image iso
  have hM'_card : M'.card = M.card := Finset.card_image_of_injective M (Sym2.map.injective iso.injective)
  have hU'_card : U'.card = U.card := Finset.card_image_of_injective U iso.injective
  refine ⟨M', U', ⟨?_, ?_⟩, hMne.image _, by omega, ?_⟩
  · intro e he
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he
    induction e₁ using Sym2.ind with | h a b =>
    exact SimpleGraph.mem_edgeFinset.mpr (iso.map_adj_iff.mpr (SimpleGraph.mem_edgeFinset.mp (hM.1 he₁)))
  · intro v
    refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
    obtain ⟨h1M, hv1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2M, hv2⟩ := Finset.mem_filter.mp h2
    obtain ⟨f₁, hf1, rfl⟩ := Finset.mem_image.mp h1M
    obtain ⟨f₂, hf2, rfl⟩ := Finset.mem_image.mp h2M
    obtain ⟨a₁, ha1, ha1eq⟩ := Sym2.mem_map.mp hv1
    obtain ⟨a₂, ha2, ha2eq⟩ := Sym2.mem_map.mp hv2
    have haeq : a₁ = a₂ := iso.injective (ha1eq.trans ha2eq.symm)
    exact congrArg _ (hM.edge_unique hf1 hf2 ha1 (haeq ▸ ha2))
  · intro e he
    obtain ⟨heDiff, w, hwe, f, hfM', hwf⟩ := Finset.mem_filter.mp he
    obtain ⟨heL2, henotM'⟩ := Finset.mem_sdiff.mp heDiff
    obtain ⟨f₁, hf₁M, rfl⟩ := Finset.mem_image.mp hfM'
    obtain ⟨w₁, hw₁f, rfl⟩ := Sym2.mem_map.mp hwf
    induction e using Sym2.ind with | h x y =>
    let e₁ : Sym2 W₁ := s(iso.symm x, iso.symm y)
    have he₁L1 : e₁ ∈ L₁.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr (iso.symm.map_adj_iff.mpr (SimpleGraph.mem_edgeFinset.mp heL2))
    have hmap_e1 : Sym2.map iso e₁ = s(x, y) := by simp [e₁]
    have he₁notM : e₁ ∉ M := fun hm => henotM' (hmap_e1 ▸ Finset.mem_image_of_mem _ hm)
    have hw₁e1 : w₁ ∈ e₁ := by
      rcases Sym2.mem_iff.mp hwe with h | h
      · have h1 : w₁ = iso.symm x := by rw [← h, iso.symm_apply_apply]
        rw [h1]; exact Sym2.mem_mk_left _ _
      · have h1 : w₁ = iso.symm y := by rw [← h, iso.symm_apply_apply]
        rw [h1]; exact Sym2.mem_mk_right _ _
    have hconf1 : e₁ ∈ confEdges L₁ M :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he₁L1, he₁notM⟩, w₁, hw₁e1, f₁, hf₁M, hw₁f⟩
    obtain ⟨u₁, hu₁U, hu₁e1⟩ := hUcov e₁ hconf1
    exact ⟨iso u₁, Finset.mem_image_of_mem _ hu₁U, hmap_e1 ▸ Sym2.mem_map.mpr ⟨u₁, hu₁e1, rfl⟩⟩

/-- Lifting `HasLinkMatchingCover` from an adjacency-closed vertex subset `S` (such as the set
of non-isolated vertices or a connected component) to the whole graph `L`. -/
lemma hasLinkMatchingCover_of_closed_sub {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (S : Finset W)
    (hclosed : ∀ u ∈ S, ∀ v : W, L.Adj u v → v ∈ S)
    (hS : HasLinkMatchingCover (L.induce (S : Set W))) :
    HasLinkMatchingCover L := by
  obtain ⟨M, U, hM, hMne, hUM, hUcov⟩ := hS
  let M' : Finset (Sym2 W) := M.image (Sym2.map Subtype.val)
  let U' : Finset W := U.image Subtype.val
  have hM'_card : M'.card = M.card :=
    Finset.card_image_of_injective M (Sym2.map.injective Subtype.val_injective)
  have hU'_card : U'.card = U.card :=
    Finset.card_image_of_injective U Subtype.val_injective
  refine ⟨M', U', ⟨?_, ?_⟩, hMne.image _, by omega, ?_⟩
  · intro e he
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he
    induction e₁ using Sym2.ind with | h a b =>
    have hadj : (L.induce (S : Set W)).Adj a b := SimpleGraph.mem_edgeFinset.mp (hM.1 he₁)
    exact SimpleGraph.mem_edgeFinset.mpr hadj
  · intro v
    refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
    obtain ⟨h1M, hv1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2M, hv2⟩ := Finset.mem_filter.mp h2
    obtain ⟨f₁, hf1, rfl⟩ := Finset.mem_image.mp h1M
    obtain ⟨f₂, hf2, rfl⟩ := Finset.mem_image.mp h2M
    obtain ⟨a₁, ha1, ha1eq⟩ := Sym2.mem_map.mp hv1
    obtain ⟨a₂, ha2, ha2eq⟩ := Sym2.mem_map.mp hv2
    have haeq : a₁ = a₂ := Subtype.ext (ha1eq.trans ha2eq.symm)
    exact congrArg _ (hM.edge_unique hf1 hf2 ha1 (haeq ▸ ha2))
  · intro e he
    obtain ⟨heDiff, w, hwe, f, hfM', hwf⟩ := Finset.mem_filter.mp he
    obtain ⟨heL, henotM'⟩ := Finset.mem_sdiff.mp heDiff
    obtain ⟨f₁, hf₁M, rfl⟩ := Finset.mem_image.mp hfM'
    obtain ⟨w₁, hw₁f, rfl⟩ := Sym2.mem_map.mp hwf
    induction e using Sym2.ind with | h x y =>
    have hxy : L.Adj x y := SimpleGraph.mem_edgeFinset.mp heL
    have hxS : x ∈ S := by
      rcases Sym2.mem_iff.mp hwe with h | h
      · exact h ▸ w₁.2
      · exact hclosed y (h ▸ w₁.2) x hxy.symm
    have hyS : y ∈ S := by
      rcases Sym2.mem_iff.mp hwe with h | h
      · exact hclosed x (h ▸ w₁.2) y hxy
      · exact h ▸ w₁.2
    let e₁ : Sym2 (S : Set W) := s(⟨x, hxS⟩, ⟨y, hyS⟩)
    have hmap : Sym2.map Subtype.val e₁ = s(x, y) := rfl
    have he₁L : e₁ ∈ (L.induce (S : Set W)).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
    have he₁notM : e₁ ∉ M := fun hm => henotM' (hmap ▸ Finset.mem_image_of_mem _ hm)
    have hw₁e1 : w₁ ∈ e₁ := by
      rcases Sym2.mem_iff.mp hwe with h | h
      · have : w₁ = ⟨x, hxS⟩ := Subtype.ext h
        rw [this]; exact Sym2.mem_mk_left _ _
      · have : w₁ = ⟨y, hyS⟩ := Subtype.ext h
        rw [this]; exact Sym2.mem_mk_right _ _
    have hconf1 : e₁ ∈ confEdges (L.induce (S : Set W)) M :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he₁L, he₁notM⟩, w₁, hw₁e1, f₁, hf₁M, hw₁f⟩
    obtain ⟨u₁, hu₁U, hu₁e1⟩ := hUcov e₁ hconf1
    exact ⟨u₁.1, Finset.mem_image_of_mem _ hu₁U, hmap ▸ Sym2.mem_map.mpr ⟨u₁, hu₁e1, rfl⟩⟩

/-- Any vertex `u` of degree `1` immediately yields a 1-edge matching cover `(M = {s(u, v)}, U = {v})`. -/
lemma hasLinkMatchingCover_of_deg_one {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) {u : W} (hdeg : L.degree u = 1) :
    HasLinkMatchingCover L := by
  have hnb : (L.neighborFinset u).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hnb
  have huv : L.Adj u v :=
    (SimpleGraph.mem_neighborFinset L u v).mp (hv_eq ▸ Finset.mem_singleton_self v)
  refine ⟨{s(u, v)}, {v}, ⟨?_, ?_⟩, Finset.singleton_nonempty _, by simp, ?_⟩
  · exact Finset.singleton_subset_iff.mpr (SimpleGraph.mem_edgeFinset.mpr huv)
  · intro x; exact (Finset.card_filter_le _ _).trans (by simp)
  · intro e he
    obtain ⟨heDiff, w, hwe, f, hfM, hwf⟩ := Finset.mem_filter.mp he
    obtain ⟨heL, henotM⟩ := Finset.mem_sdiff.mp heDiff
    rw [Finset.mem_singleton] at hfM henotM
    subst hfM
    induction e using Sym2.ind with | h a b =>
    have hab : L.Adj a b := SimpleGraph.mem_edgeFinset.mp heL
    rcases Sym2.mem_iff.mp hwf with hwu | hwv
    · -- `w = u`: since `deg(u) = 1`, the other endpoint of `e` must be `v`, contradicting `e ≠ s(u, v)`!
      exfalso
      rw [hwu] at hwe
      rcases Sym2.mem_iff.mp hwe with hua | hub
      · have hbv : b = v := Finset.mem_singleton.mp (hv_eq ▸ (SimpleGraph.mem_neighborFinset L u b).mpr (hua ▸ hab))
        exact henotM (by rw [← hua, hbv])
      · have hav : a = v := Finset.mem_singleton.mp (hv_eq ▸ (SimpleGraph.mem_neighborFinset L u a).mpr (hub ▸ hab.symm))
        exact henotM (by rw [← hub, hav, Sym2.eq_swap])
    · rw [hwv] at hwe
      exact ⟨v, Finset.mem_singleton_self v, hwe⟩

/-- Whenever `|W| ≤ α(L) + ν(L)` on a graph `L` with at least one edge, a maximum matching `M`
and the complement `U = W \ I` of a maximum independent set `I` satisfy `HasLinkMatchingCover L`. -/
lemma hasLinkMatchingCover_of_card_le_indep_add_matching {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hne : L.edgeFinset.Nonempty)
    (hle : Fintype.card W ≤ indepNum L + matchingNumber L) :
    HasLinkMatchingCover L := by
  have hMne_set : (L.edgeFinset.powerset.filter (IsMatching L)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), IsMatching.empty L⟩⟩
  obtain ⟨M, hM_mem, hM_eq⟩ := Finset.exists_mem_eq_sup _ hMne_set Finset.card
  have hM : IsMatching L M := (Finset.mem_filter.mp hM_mem).2
  have hMcard : M.card = matchingNumber L := hM_eq.symm
  have hMpos : M.Nonempty := by
    obtain ⟨e₀, he₀⟩ := hne
    have h1 : IsMatching L {e₀} :=
      ⟨Finset.singleton_subset_iff.mpr he₀, fun _ => (Finset.card_filter_le _ _).trans (by simp)⟩
    have hge1 : 1 ≤ matchingNumber L :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1.1, h1⟩)
    exact Finset.card_pos.mp (by omega)
  obtain ⟨I, hI, hIcard⟩ := exists_maxIndep L
  let U : Finset W := Finset.univ \ I
  have hUcard : U.card ≤ M.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hIcard, hMcard]
    omega
  refine ⟨M, U, hM, hMpos, hUcard, fun e he => ?_⟩
  have heL : e ∈ L.edgeFinset := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
  induction e using Sym2.ind with | h a b =>
  have hab : L.Adj a b := SimpleGraph.mem_edgeFinset.mp heL
  by_cases haI : a ∈ I
  · have hbI : b ∉ I := fun hb => hI a haI b hb hab
    exact ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbI⟩, Sym2.mem_mk_right a b⟩
  · exact ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haI⟩, Sym2.mem_mk_left a b⟩

/-- **König Bipartite Link Cover (`MatroidIntersection`):**
Every finite nonempty bipartite graph `L` satisfies `HasLinkMatchingCover L`. -/
lemma bipartite_hasLinkMatchingCover {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hne : L.edgeFinset.Nonempty)
    (c : W → Bool) (hc : ∀ u v : W, L.Adj u v → c u ≠ c v) :
    HasLinkMatchingCover L := by
  let B := {p : W × W // c p.1 = false ∧ c p.2 = true ∧ L.Adj p.1 p.2}
  let left : B → W := fun p => p.1.1
  let right : B → W := fun p => p.1.2
  obtain ⟨MB, CL, CR, hL_inj, hR_inj, hcovB, hcardB⟩ :=
    konig_bipartite_matching_of_matroid_intersection left right
  have hBne : Nonempty B := by
    obtain ⟨e₀, he₀⟩ := hne
    induction e₀ using Sym2.ind with | h u v =>
    have huv : L.Adj u v := SimpleGraph.mem_edgeFinset.mp he₀
    have hne_c := hc u v huv
    cases hcu : c u <;> cases hcv : c v
    · exact (hne_c (hcu.trans hcv.symm)).elim
    · exact ⟨⟨(u, v), hcu, hcv, huv⟩⟩
    · exact ⟨⟨(v, u), hcv, hcu, huv.symm⟩⟩
    · exact (hne_c (hcu.trans hcv.symm)).elim
  have hMB_ne : MB.Nonempty := by
    obtain ⟨p₀⟩ := hBne
    rcases hcovB p₀ with h1 | h2
    · have hpos : 0 < CL.card := Finset.card_pos.mpr ⟨left p₀, h1⟩
      exact Finset.card_pos.mp (by omega)
    · have hpos : 0 < CR.card := Finset.card_pos.mpr ⟨right p₀, h2⟩
      exact Finset.card_pos.mp (by omega)
  let toE (p : B) : Sym2 W := s(p.1.1, p.1.2)
  have htoE_inj : Function.Injective toE := by
    intro p q hpq
    rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exfalso
      have h1' := p.2.1; have h2' := q.2.2.1
      rw [h1] at h1'; rw [h1'] at h2'; exact Bool.noConfusion h2'
  let M : Finset (Sym2 W) := MB.image toE
  let U : Finset W := CL ∪ CR
  have hMcard : M.card = MB.card := Finset.card_image_of_injective MB htoE_inj
  have hUcard : U.card ≤ M.card := by
    have hu : U.card ≤ CL.card + CR.card := Finset.card_union_le CL CR
    omega
  refine ⟨M, U, ⟨?_, ?_⟩, hMB_ne.image toE, hUcard, ?_⟩
  · intro e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr p.2.2.2
  · intro v
    refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
    obtain ⟨h1M, hv1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2M, hv2⟩ := Finset.mem_filter.mp h2
    obtain ⟨p₁, hp1, rfl⟩ := Finset.mem_image.mp h1M
    obtain ⟨p₂, hp2, rfl⟩ := Finset.mem_image.mp h2M
    rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with h | h
    · exact congrArg toE (hL_inj p₁ hp1 p₂ hp2 h)
    · exfalso; have h1' := p₁.2.1; have h2' := p₂.2.2.1; rw [h] at h1'; rw [h1'] at h2'; exact Bool.noConfusion h2'
    · exfalso; have h1' := p₁.2.2.1; have h2' := p₂.2.1; rw [h] at h1'; rw [h1'] at h2'; exact Bool.noConfusion h2'
    · exact congrArg toE (hR_inj p₁ hp1 p₂ hp2 h)
  · intro e he
    have heL : e ∈ L.edgeFinset := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
    induction e using Sym2.ind with | h u v =>
    have huv : L.Adj u v := SimpleGraph.mem_edgeFinset.mp heL
    have hne_c := hc u v huv
    cases hcu : c u <;> cases hcv : c v
    · exact (hne_c (hcu.trans hcv.symm)).elim
    · rcases hcovB ⟨(u, v), hcu, hcv, huv⟩ with h1 | h2
      · exact ⟨u, Finset.mem_union_left _ h1, Sym2.mem_mk_left u v⟩
      · exact ⟨v, Finset.mem_union_right _ h2, Sym2.mem_mk_right u v⟩
    · rcases hcovB ⟨(v, u), hcv, hcu, huv.symm⟩ with h1 | h2
      · exact ⟨v, Finset.mem_union_left _ h1, Sym2.mem_mk_right u v⟩
      · exact ⟨u, Finset.mem_union_right _ h2, Sym2.mem_mk_left u v⟩
    · exact (hne_c (hcu.trans hcv.symm)).elim

/-- Master induction principle lifting any link-matching-cover theorem on `triLink G H z`
to hereditary undirected Tuza `tauUndir G H ≤ 2 * nuUndir G H`. -/
lemma hereditary_tuza_le_two_of_link_step (G : SimpleGraph V) (P : Finset (UndirTri G) → Prop)
    (hP_hered : ∀ {H₁ H₂}, H₁ ⊆ H₂ → P H₂ → P H₁)
    (hstep : ∀ H : Finset (UndirTri G), H.Nonempty → P H → ∃ z : V, HasLinkMatchingCover (triLink G H z)) :
    ∀ H : Finset (UndirTri G), P H → tauUndir G H ≤ 2 * nuUndir G H := by
  suffices hmain : ∀ (m : ℕ) (H : Finset (UndirTri G)), H.card = m → P H →
      tauUndir G H ≤ 2 * nuUndir G H by
    intro H hPH; exact hmain H.card H rfl hPH
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H hcard hPH
    by_cases hemp : H = ∅
    · subst hemp; rw [tauUndir_empty]; omega
    · obtain ⟨z, hz⟩ := hstep H (Finset.nonempty_iff_ne_empty.mpr hemp) hPH
      obtain ⟨H', p, hsub, hlt, _, htau, hnu⟩ := link_matching_cover_reduction G H z hz
      have hIH := ih H'.card (by omega) H' rfl (hP_hered hsub hPH)
      omega

/-- Extract a low-degree active link `S = V(triLink G H z)` from `k`-degeneracy of `G`. -/
lemma exists_active_link_card_le {G : SimpleGraph V} {k : ℕ} (hdeg : IsKDegenerate G k)
    {H : Finset (UndirTri G)} (hHne : H.Nonempty) :
    ∃ (z : V) (S : Finset V),
      S.card ≤ k ∧
      (∀ u ∈ S, ∀ v : V, (triLink G H z).Adj u v → v ∈ S) ∧
      ((triLink G H z).induce (S : Set V)).edgeFinset.Nonempty := by
  let Act : Finset V := Finset.univ.filter fun v => ∃ t ∈ H, v ∈ t.1
  have hAct_ne : Act.Nonempty := by
    obtain ⟨t, htH⟩ := hHne
    obtain ⟨a, _, _, _, _, _, hteq⟩ := Finset.card_eq_three.mp t.2.1
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, htH, by rw [hteq]; simp⟩⟩
  obtain ⟨z, hzAct, hzdeg⟩ := hdeg Act hAct_ne
  obtain ⟨t₀, ht₀H, hzt₀⟩ := (Finset.mem_filter.mp hzAct).2
  let S : Finset V := Act.filter (G.Adj z)
  refine ⟨z, S, hzdeg, fun u _ v huv => ?_, ?_⟩
  · obtain ⟨huv_ne, _, hvz, t, htH, hteq⟩ := huv
    have hvAct : v ∈ Act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, htH, by rw [hteq]; simp⟩
    have hzvG : G.Adj z v := t.2.2 z (by rw [hteq]; simp) v (by rw [hteq]; simp) hvz.symm
    exact Finset.mem_filter.mpr ⟨hvAct, hzvG⟩
  · have her_card : (t₀.1.erase z).card = 2 := by
      rw [Finset.card_erase_of_mem hzt₀, t₀.2.1]
    obtain ⟨u, v, huv, her_eq⟩ := Finset.card_eq_two.mp her_card
    have hu_mem : u ∈ t₀.1 := Finset.mem_of_mem_erase (her_eq ▸ Finset.mem_insert_self u {v})
    have hv_mem : v ∈ t₀.1 := Finset.mem_of_mem_erase (her_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have huz : u ≠ z := (Finset.mem_erase.mp (her_eq ▸ Finset.mem_insert_self u {v})).1
    have hvz : v ≠ z := (Finset.mem_erase.mp (her_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
    have ht₀_eq : t₀.1 = {z, u, v} := by rw [← Finset.insert_erase hzt₀, her_eq]
    have huS : u ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, t₀, ht₀H, hu_mem⟩, t₀.2.2 z hzt₀ u hu_mem huz.symm⟩
    have hvS : v ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, t₀, ht₀H, hv_mem⟩, t₀.2.2 z hzt₀ v hv_mem hvz.symm⟩
    exact ⟨s(⟨u, huS⟩, ⟨v, hvS⟩), SimpleGraph.mem_edgeFinset.mpr ⟨huv, huz, hvz, t₀, ht₀H, ht₀_eq⟩⟩

omit [Fintype V] in
/-- In a `K₄`-free graph `G`, every triangle link `triLink G H z` is triangle-free. -/
lemma triLink_cliqueFree_three {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    (H : Finset (UndirTri G)) (z : V) :
    (triLink G H z).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp hs
  obtain ⟨hab_ne, haz, hbz, t₁, _, ht₁⟩ := hab
  obtain ⟨hac_ne, _, hcz, t₂, _, ht₂⟩ := hac
  obtain ⟨hbc_ne, _, _, t₃, _, ht₃⟩ := hbc
  have hcard4 : ({z, a, b, c} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [haz.symm, hbz.symm, hcz.symm]),
      Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]), Finset.card_pair hbc_ne]
  refine hk4 {z, a, b, c} ⟨?_, hcard4⟩
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  have hza : G.Adj z a := t₁.2.2 z (by rw [ht₁]; simp) a (by rw [ht₁]; simp) haz.symm
  have hzb : G.Adj z b := t₁.2.2 z (by rw [ht₁]; simp) b (by rw [ht₁]; simp) hbz.symm
  have habG : G.Adj a b := t₁.2.2 a (by rw [ht₁]; simp) b (by rw [ht₁]; simp) hab_ne
  have hzc : G.Adj z c := t₂.2.2 z (by rw [ht₂]; simp) c (by rw [ht₂]; simp) hcz.symm
  have hacG : G.Adj a c := t₂.2.2 a (by rw [ht₂]; simp) c (by rw [ht₂]; simp) hac_ne
  have hbcG : G.Adj b c := t₃.2.2 b (by rw [ht₃]; simp) c (by rw [ht₃]; simp) hbc_ne
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals first
    | exact (hxy rfl).elim | exact hza | exact hza.symm | exact hzb | exact hzb.symm
    | exact hzc | exact hzc.symm | exact habG | exact habG.symm | exact hacG | exact hacG.symm
    | exact hbcG | exact hbcG.symm

/-- Edge-multiplicity cap `d` on `H` forces maximum degree `≤ d` in every link `triLink G H z`. -/
lemma triLink_degree_le_of_multCap {G : SimpleGraph V} {H : Finset (UndirTri G)} {d : ℕ}
    (hcap : UndirMultCap G H d) (z u : V) :
    (triLink G H z).degree u ≤ d := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hne : ((triLink G H z).neighborFinset u).Nonempty
  · have hpick : ∀ v ∈ (triLink G H z).neighborFinset u,
        ∃ t ∈ H, t.1 = {z, u, v} ∧ s(z, u) ∈ triEdges t := by
      intro v hv
      obtain ⟨_, huz, _, t, htH, ht⟩ := (SimpleGraph.mem_neighborFinset (triLink G H z) u v).mp hv
      exact ⟨t, htH, ht, mem_triEdges_iff.mpr ⟨huz.symm, by rw [ht]; simp, by rw [ht]; simp⟩⟩
    obtain ⟨v₀, hv₀⟩ := hne
    let fallback : UndirTri G := (hpick v₀ hv₀).choose
    let f (v : V) : UndirTri G :=
      if h : v ∈ (triLink G H z).neighborFinset u then (hpick v h).choose else fallback
    have hcard_le : ((triLink G H z).neighborFinset u).card ≤ undirEdgeMult G H s(z, u) := by
      refine Finset.card_le_card_of_injOn f (fun v hv => ?_) (fun v₁ h1 v₂ h2 heq => ?_)
      · have hv' : v ∈ (triLink G H z).neighborFinset u := Finset.mem_coe.mp hv
        dsimp only [f]
        rw [dite_eq_left hv']
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨(hpick v hv').choose_spec.1, (hpick v hv').choose_spec.2.2⟩)
      · have h1' : v₁ ∈ (triLink G H z).neighborFinset u := Finset.mem_coe.mp h1
        have h2' : v₂ ∈ (triLink G H z).neighborFinset u := Finset.mem_coe.mp h2
        dsimp only [f] at heq
        rw [dite_eq_left h1', dite_eq_left h2'] at heq
        have h1s := (hpick v₁ h1').choose_spec.2.1
        have h2s := (hpick v₂ h2').choose_spec.2.1
        have hset : ({z, u, v₁} : Finset V) = {z, u, v₂} :=
          h1s.symm.trans (congrArg Subtype.val heq |>.trans h2s)
        obtain ⟨huv1, _, hv1z, _⟩ := (SimpleGraph.mem_neighborFinset (triLink G H z) u v₁).mp h1'
        have hv1_in : v₁ ∈ ({z, u, v₂} : Finset V) := hset ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1_in
        rcases hv1_in with rfl | rfl | rfl
        · exact (hv1z rfl).elim
        · exact (huv1 rfl).elim
        · rfl
    exact hcard_le.trans (hcap s(z, u))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le d

/-- Strip isolated vertices from a nonempty graph while preserving `HasLinkMatchingCover`,
triangle-freeness, and upper bounds on order and max degree. -/
lemma hasLinkMatchingCover_of_strip_isolated {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hne : L.edgeFinset.Nonempty)
    (hmin : ∀ (S : Finset W),
      let LS := L.induce (S : Set W)
      S.card ≤ Fintype.card W →
      LS.edgeFinset.Nonempty →
      (∀ v : (S : Set W), 1 ≤ LS.degree v) →
      (L.CliqueFree 3 → LS.CliqueFree 3) →
      (∀ d, (∀ v : W, L.degree v ≤ d) → ∀ v : (S : Set W), LS.degree v ≤ d) →
      HasLinkMatchingCover LS) :
    HasLinkMatchingCover L := by
  let S : Finset W := Finset.univ.filter fun u => ∃ v : W, L.Adj u v
  have hclosed : ∀ u ∈ S, ∀ v : W, L.Adj u v → v ∈ S := fun u _ v huv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huv.symm⟩
  refine hasLinkMatchingCover_of_closed_sub L S hclosed ?_
  refine hmin S (Finset.card_le_univ S) ?_ ?_ ?_ ?_
  · obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with | h a b =>
    have hab : L.Adj a b := SimpleGraph.mem_edgeFinset.mp he
    have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hab⟩
    have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hab.symm⟩
    exact ⟨s(⟨a, haS⟩, ⟨b, hbS⟩), SimpleGraph.mem_edgeFinset.mpr hab⟩
  · intro u
    obtain ⟨v, huv⟩ := (Finset.mem_filter.mp u.2).2
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.1, huv.symm⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨⟨v, hvS⟩, (SimpleGraph.mem_neighborFinset (L.induce (S : Set W)) u _).mpr huv⟩
  · intro htf t ht
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp ht
    exact htf {a.1, b.1, c.1} (SimpleGraph.is3Clique_iff.mpr ⟨a.1, b.1, c.1, hab, hac, hbc, rfl⟩)
  · intro d hd u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    calc ((L.induce (S : Set W)).neighborFinset u).card
        ≤ (L.neighborFinset u.1).card := Finset.card_le_card_of_injOn Subtype.val
            (fun b hb => (SimpleGraph.mem_neighborFinset L _ _).mpr
              ((SimpleGraph.mem_neighborFinset (L.induce (S : Set W)) _ _).mp hb))
            (fun _ _ _ _ h => Subtype.ext h)
      _ = L.degree u.1 := SimpleGraph.card_neighborFinset_eq_degree (G := L) u.1
      _ ≤ d := hd u.1

end SubfamilyAPI

/-! ## Section 2: Theorem 3.1 — All $4$-Degenerate & Partial $4$-Tree Hereditary Tuza -/

section TheoremThreeOne

/-- Every finite simple graph `L` on at most `4` vertices with at least one edge satisfies
`HasLinkMatchingCover L`. -/
lemma card_le_four_hasLinkMatchingCover {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hcard : Fintype.card W ≤ 4) (hne : L.edgeFinset.Nonempty) :
    HasLinkMatchingCover L := by
  refine hasLinkMatchingCover_of_strip_isolated L hne fun S hScard hSne hSdeg _ _ => ?_
  let LS := L.induce (S : Set W)
  have hcardS : Fintype.card (S : Set W) ≤ 4 := by
    have hcoe : Fintype.card (S : Set W) = S.card := Fintype.card_coe S
    omega
  by_cases h1 : ∃ u : (S : Set W), LS.degree u = 1
  · obtain ⟨u, hu⟩ := h1
    exact hasLinkMatchingCover_of_deg_one LS hu
  · push Not at h1
    have hdeg2 : ∀ u : (S : Set W), 2 ≤ LS.degree u := fun u => by
      have hge1 : 1 ≤ LS.degree u := hSdeg u
      have hne1 : LS.degree u ≠ 1 := h1 u
      omega
    have hcard_ge3 : 3 ≤ Fintype.card (S : Set W) := by
      obtain ⟨e, he⟩ := hSne
      induction e using Sym2.ind with | h a _ =>
      have hsub : insert a (LS.neighborFinset a) ⊆ Finset.univ := Finset.subset_univ _
      have ha_not : a ∉ LS.neighborFinset a := fun hm =>
        LS.loopless.irrefl a ((SimpleGraph.mem_neighborFinset LS a a).mp hm)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem ha_not, SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_univ] at hle
      have := hdeg2 a; omega
    by_cases h3 : Fintype.card (S : Set W) = 3
    · -- `|S| = 3`, `δ ≥ 2` ⇒ `K₃`: pick any edge `{a, b}` and `U = {c}`!
      obtain ⟨a, b, c, hab, hac, hbc, huniv⟩ := Finset.card_eq_three.mp
        (show (Finset.univ : Finset (S : Set W)).card = 3 by rw [Finset.card_univ, h3])
      have ha_adj : LS.Adj a b := by
        have hnb_sub : LS.neighborFinset a ⊆ {b, c} := fun x hx => by
          have hax := (SimpleGraph.mem_neighborFinset LS a x).mp hx
          have hxm : x ∈ ({a, b, c} : Finset _) := huniv ▸ Finset.mem_univ x
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxm ⊢
          exact hxm.resolve_left (LS.ne_of_adj hax).symm
        have heq : LS.neighborFinset a = {b, c} :=
          Finset.eq_of_subset_of_card_le hnb_sub (by
            rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hbc]; exact hdeg2 a)
        exact (SimpleGraph.mem_neighborFinset LS a b).mp (heq ▸ Finset.mem_insert_self b {c})
      refine ⟨{s(a, b)}, {c}, ⟨Finset.singleton_subset_iff.mpr (SimpleGraph.mem_edgeFinset.mpr ha_adj),
        fun _ => (Finset.card_filter_le _ _).trans (by simp)⟩,
        Finset.singleton_nonempty _, by simp, fun e he => ?_⟩
      obtain ⟨heL, henot⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1
      rw [Finset.mem_singleton] at henot
      induction e using Sym2.ind with | h x y =>
      have hxy := LS.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heL)
      have hxm : x ∈ ({a, b, c} : Finset _) := huniv ▸ Finset.mem_univ x
      have hym : y ∈ ({a, b, c} : Finset _) := huniv ▸ Finset.mem_univ y
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxm hym
      rcases hxm with hx | hx | hx <;> rcases hym with hy | hy | hy
      all_goals subst hx; subst hy
      all_goals first
        | exact (hxy rfl).elim
        | exact (henot rfl).elim
        | exact (henot Sym2.eq_swap).elim
        | exact ⟨_, Finset.mem_singleton_self _, Sym2.mem_mk_left _ _⟩
        | exact ⟨_, Finset.mem_singleton_self _, Sym2.mem_mk_right _ _⟩
    · -- `|S| = 4`, `δ ≥ 2`: find a perfect `2`-matching `{e₁, e₂}` and cover `E \ M` by endpoints of `e₁`!
      have h4 : Fintype.card (S : Set W) = 4 := by omega
      obtain ⟨e₀, he₀⟩ := hSne
      induction e₀ using Sym2.ind with | h a b =>
      have hab_adj : LS.Adj a b := SimpleGraph.mem_edgeFinset.mp he₀
      have hab : a ≠ b := LS.ne_of_adj hab_adj
      have hrem_card : ((Finset.univ : Finset (S : Set W)) \ {a, b}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h4, Finset.card_pair hab]
      obtain ⟨c, d, hcd, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
      have hc_ab : c ∉ ({a, b} : Finset _) := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self c {d})).2
      have hd_ab : d ∉ ({a, b} : Finset _) := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))).2
      have hca : c ≠ a := fun h => hc_ab (by simp [h])
      have hcb : c ≠ b := fun h => hc_ab (by simp [h])
      have hda : d ≠ a := fun h => hd_ab (by simp [h])
      have hdb : d ≠ b := fun h => hd_ab (by simp [h])
      have huniv4 : ∀ x : (S : Set W), x = a ∨ x = b ∨ x = c ∨ x = d := fun x => by
        by_cases hxab : x ∈ ({a, b} : Finset _)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxab; tauto
        · have hxrem : x ∈ ({c, d} : Finset _) := hrem_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxab⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxrem; tauto
      -- Helper: any 2-matching `{s(p, q), s(r, s)}` covering all 4 vertices yields `HasLinkMatchingCover`.
      have hpm : ∀ (p q r t : (S : Set W)),
          p ≠ q → p ≠ r → p ≠ t → q ≠ r → q ≠ t → r ≠ t →
          LS.Adj p q → LS.Adj r t → HasLinkMatchingCover LS := by
        intro p q r t hpq hpr hpt hqr hqt hrt hpqA hrtA
        have hMne_e : s(p, q) ≠ s(r, t) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hpr h1; exact hpt h1]
        have hall4 : ∀ x : (S : Set W), x = p ∨ x = q ∨ x = r ∨ x = t := by
          have hcard4' : ({p, q, r, t} : Finset (S : Set W)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hpq, hpr, hpt]),
              Finset.card_insert_of_notMem (by simp [hqr, hqt]), Finset.card_pair hrt]
          have heq : ({p, q, r, t} : Finset (S : Set W)) = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [hcard4', h4])
          intro x
          have : x ∈ ({p, q, r, t} : Finset _) := heq ▸ Finset.mem_univ x
          simpa [Finset.mem_insert, Finset.mem_singleton] using this
        refine ⟨{s(p, q), s(r, t)}, {p, q}, ⟨?_, ?_⟩, Finset.insert_nonempty _ _,
          by rw [Finset.card_pair hpq, Finset.card_pair hMne_e], ?_⟩
        · intro e he; rcases Finset.mem_insert.mp he with rfl | h'
          · exact SimpleGraph.mem_edgeFinset.mpr hpqA
          · rw [Finset.mem_singleton.mp h']; exact SimpleGraph.mem_edgeFinset.mpr hrtA
        · intro x
          refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
          obtain ⟨h1M, hx1⟩ := Finset.mem_filter.mp h1
          obtain ⟨h2M, hx2⟩ := Finset.mem_filter.mp h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1M h2M
          rcases h1M with rfl | rfl <;> rcases h2M with rfl | rfl
          · rfl
          · exfalso; rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hx2 with h | h <;>
              first | exact hpr h | exact hpt h | exact hqr h | exact hqt h
          · exfalso; rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hx2 with h | h <;>
              first | exact hpr h.symm | exact hpt h.symm | exact hqr h.symm | exact hqt h.symm
          · rfl
        · intro e he
          obtain ⟨heL, henot⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at henot
          induction e using Sym2.ind with | h x y =>
          have hxy := LS.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heL)
          rcases hall4 x with hx | hx | hx | hx <;> rcases hall4 y with hy | hy | hy | hy
          all_goals subst hx; subst hy
          all_goals first
            | exact (hxy rfl).elim
            | exact (henot.2 rfl).elim
            | exact (henot.2 Sym2.eq_swap).elim
            | exact ⟨_, Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩
            | exact ⟨_, Finset.mem_insert_self _ _, Sym2.mem_mk_right _ _⟩
            | exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Sym2.mem_mk_left _ _⟩
            | exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Sym2.mem_mk_right _ _⟩
      by_cases hcdA : LS.Adj c d
      · exact hpm a b c d hab hca.symm hda.symm hcb.symm hdb.symm hcd hab_adj hcdA
      · -- Since `c ≁ d` and `deg(c), deg(d) ≥ 2`, both `c` and `d` must be adjacent to both `a` and `b`!
        have hNc : LS.neighborFinset c = {a, b} := by
          have hsub : LS.neighborFinset c ⊆ {a, b} := fun x hx => by
            have hcx := (SimpleGraph.mem_neighborFinset LS c x).mp hx
            rcases huniv4 x with rfl | rfl | rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · exact (LS.loopless.irrefl _ hcx).elim
            · exact (hcdA hcx).elim
          exact Finset.eq_of_subset_of_card_le hsub (by
            rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hab]; exact hdeg2 c)
        have hNd : LS.neighborFinset d = {a, b} := by
          have hsub : LS.neighborFinset d ⊆ {a, b} := fun x hx => by
            have hdx := (SimpleGraph.mem_neighborFinset LS d x).mp hx
            rcases huniv4 x with rfl | rfl | rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · exact (hcdA hdx.symm).elim
            · exact (LS.loopless.irrefl _ hdx).elim
          exact Finset.eq_of_subset_of_card_le hsub (by
            rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hab]; exact hdeg2 d)
        have hacA : LS.Adj a c := ((SimpleGraph.mem_neighborFinset LS c a).mp (hNc ▸ Finset.mem_insert_self a {b})).symm
        have hbdA : LS.Adj b d := ((SimpleGraph.mem_neighborFinset LS d b).mp (hNd ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).symm
        exact hpm a c b d hca.symm hab hda.symm hcb hcd hdb.symm hacA hbdA

/-- **Theorem 3.1 (All $4$-Degenerate Hereditary Undirected Tuza — Zero Automaton):**
For EVERY finite $4$-degenerate simple graph `G` and EVERY triangle subfamily `H`,
`tauUndir G H ≤ 2 * nuUndir G H`. -/
theorem fourDegenerate_hereditary_tuza_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h4 : IsKDegenerate G 4) (H : Finset (UndirTri G)) :
    tauUndir G H ≤ 2 * nuUndir G H :=
  hereditary_tuza_le_two_of_link_step G (fun _ => True) (fun _ _ => trivial)
    (fun H' hH' _ => by
      obtain ⟨z, S, hScard, hclosed, hSne⟩ := exists_active_link_card_le h4 hH'
      refine ⟨z, hasLinkMatchingCover_of_closed_sub (triLink G H' z) S hclosed ?_⟩
      exact card_le_four_hasLinkMatchingCover _ (by
        have hcoe : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
        omega) hSne)
    H trivial

/-- **Corollary (Theorem 3.1 — Partial $4$-Trees / `tw ≤ 4` Hereditary Undirected Tuza):**
Every finite partial `4`-tree `G` (`IsPartialKTree G 4`) satisfies `tauUndir G H ≤ 2 * nuUndir G H`
for EVERY triangle subfamily `H`. -/
theorem partialFourTree_hereditary_tuza_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h4 : IsPartialKTree G 4) (H : Finset (UndirTri G)) :
    tauUndir G H ≤ 2 * nuUndir G H :=
  fourDegenerate_hereditary_tuza_le_two (isKDegenerate_of_isPartialKTree h4) H

/-- Sharp `d = 5` non-`K₄`-free single-vertex link obstruction: `K₅ \ {1, 2}` (8 edges on `Fin 5`). -/
def obs5Graph : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ ¬ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private lemma obs5Graph_adj_iff (i j : Fin 5) :
    obs5Graph.Adj i j ↔ i ≠ j ∧ ¬ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) := Iff.rfl

/-- **Sharpness at `d = 5` (`K₅ \ K₂`):** `obs5Graph` has NO link-matching cover (`τ_vc(Conf) > |M|`). -/
theorem obs5_no_linkMatchingCover : ¬ HasLinkMatchingCover obs5Graph := by
  rintro ⟨M, U, hM, hMne, hUM, hUcov⟩
  have hMle2 : M.card ≤ 2 := by
    have hcov := hM.card_coveredVerts
    have hle5 : (coveredVerts M).card ≤ 5 := (Finset.card_le_univ _).trans (by simp)
    omega
  have hMge1 : 1 ≤ M.card := Finset.card_pos.mpr hMne
  -- Helper: any edge `s(a, b)` of `obs5Graph` with `s(a, b) ∉ M` and `IsCovered M a` must hit `U`.
  have hhit : ∀ a b : Fin 5, obs5Graph.Adj a b → s(a, b) ∉ M → IsCovered M a → a ∈ U ∨ b ∈ U := by
    intro a b hab hnot ha
    have hconf : s(a, b) ∈ confEdges obs5Graph M :=
      mem_confEdges.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hab, hnot, a, Sym2.mem_mk_left a b, ha⟩
    obtain ⟨w, hwU, hwab⟩ := hUcov s(a, b) hconf
    rcases Sym2.mem_iff.mp hwab with rfl | rfl
    · exact Or.inl hwU
    · exact Or.inr hwU
  have hM_eq_or : M.card = 1 ∨ M.card = 2 := by omega
  rcases hM_eq_or with hM1 | hM2
  · -- `|M| = 1`, `|U| ≤ 1`: for every edge `s(a, b)` of `obs5Graph`, pick two distinct remaining
    -- vertices `q₁, q₂ ∉ {a, b}` with `a ~ q₁` and `b ~ q₂`.
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hM1
    induction e using Sym2.ind with | h a b =>
    have hab : obs5Graph.Adj a b := SimpleGraph.mem_edgeFinset.mp (hM.1 (Finset.mem_singleton_self _))
    have ha_cov : IsCovered ({s(a, b)} : Finset (Sym2 (Fin 5))) a :=
      ⟨s(a, b), Finset.mem_singleton_self _, Sym2.mem_mk_left a b⟩
    have hb_cov : IsCovered ({s(a, b)} : Finset (Sym2 (Fin 5))) b :=
      ⟨s(a, b), Finset.mem_singleton_self _, Sym2.mem_mk_right a b⟩
    have hUle1 : U.card ≤ 1 := by omega
    have hrem3 : (Finset.univ \ ({a, b} : Finset (Fin 5))).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hab.1]
    have hnonadj_ab : ∀ x ∈ ({a, b} : Finset (Fin 5)),
        ((Finset.univ \ ({a, b} : Finset (Fin 5))).filter fun y => ¬ obs5Graph.Adj x y).card ≤ 1 := by
      intro x hx
      refine Finset.card_le_one.mpr fun y₁ h1 y₂ h2 => ?_
      obtain ⟨hy1s, hna1⟩ := Finset.mem_filter.mp h1
      obtain ⟨hy2s, hna2⟩ := Finset.mem_filter.mp h2
      have hxy1 : x ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy1s).2 (h ▸ hx)
      have hxy2 : x ≠ y₂ := fun h => (Finset.mem_sdiff.mp hy2s).2 (h ▸ hx)
      rw [obs5Graph_adj_iff] at hna1 hna2
      push Not at hna1 hna2
      have h1p := hna1 hxy1
      have h2p := hna2 hxy2
      rcases h1p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2p with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · rfl
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · rfl
    have hgood_ge2 : ∀ x ∈ ({a, b} : Finset (Fin 5)),
        2 ≤ ((Finset.univ \ ({a, b} : Finset (Fin 5))).filter fun y => obs5Graph.Adj x y).card := by
      intro x hx
      have hsp := Finset.card_filter_add_card_filter_not (s := Finset.univ \ ({a, b} : Finset (Fin 5)))
        (p := fun y => obs5Graph.Adj x y)
      have hle1 := hnonadj_ab x hx
      omega
    have hga := hgood_ge2 a (by simp)
    obtain ⟨q₁, hq1⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) hga)
    have hgb := hgood_ge2 b (by simp)
    have hq2_pos : 0 < (((Finset.univ \ ({a, b} : Finset (Fin 5))).filter fun y => obs5Graph.Adj b y).erase q₁).card := by
      by_cases hmem : q₁ ∈ (Finset.univ \ ({a, b} : Finset (Fin 5))).filter fun y => obs5Graph.Adj b y
      · have := Finset.card_erase_add_one hmem; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    obtain ⟨q₂, hq2⟩ := Finset.card_pos.mp hq2_pos
    have hq12 : q₂ ≠ q₁ := (Finset.mem_erase.mp hq2).1
    obtain ⟨hq1s, haq1⟩ := Finset.mem_filter.mp hq1
    obtain ⟨hq2s, hbq2⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hq2).2
    have hq1_not : q₁ ∉ ({a, b} : Finset (Fin 5)) := (Finset.mem_sdiff.mp hq1s).2
    have hq2_not : q₂ ∉ ({a, b} : Finset (Fin 5)) := (Finset.mem_sdiff.mp hq2s).2
    have hq1a : q₁ ≠ a := fun h => hq1_not (by simp [h])
    have hq1b : q₁ ≠ b := fun h => hq1_not (by simp [h])
    have hq2a : q₂ ≠ a := fun h => hq2_not (by simp [h])
    have hq2b : q₂ ≠ b := fun h => hq2_not (by simp [h])
    have hn1 : s(a, q₁) ≠ s(a, b) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hq1b h; exact hab.1 h]
    have hn2 : s(b, q₂) ≠ s(a, b) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hab.1 h.symm; exact hq2a h]
    have h1 : a ∈ U ∨ q₁ ∈ U := hhit a q₁ haq1 (by simp [hn1]) ha_cov
    have h2 : b ∈ U ∨ q₂ ∈ U := hhit b q₂ hbq2 (by simp [hn2]) hb_cov
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have := Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2))
      rw [Finset.card_pair hab.1] at this; omega
    · have := Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2))
      rw [Finset.card_pair hq2a.symm] at this; omega
    · have := Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2))
      rw [Finset.card_pair hq1b] at this; omega
    · have := Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2))
      rw [Finset.card_pair hq12.symm] at this; omega
  · -- `|M| = 2`, `|U| ≤ 2`: `V \ U` has size `≥ 3`, forcing a vertex of degree `≥ 2` in `obs5[V \ U]`.
    have hall_conf : ∀ x y : Fin 5, obs5Graph.Adj x y → s(x, y) ∉ M → x ∈ U ∨ y ∈ U := by
      intro x y hxy hnot
      by_cases hx : IsCovered M x
      · exact hhit x y hxy hnot hx
      · have hy : IsCovered M y := by
          by_contra hny
          have hsub : coveredVerts M ⊆ (Finset.univ.erase x).erase y := fun v hv =>
            Finset.mem_erase.mpr ⟨fun h => hny (h ▸ (Finset.mem_filter.mp hv).2),
              Finset.mem_erase.mpr ⟨fun h => hx (h ▸ (Finset.mem_filter.mp hv).2), Finset.mem_univ v⟩⟩
          have hle := Finset.card_le_card hsub
          have hne : x ≠ y := hxy.1
          rw [hM.card_coveredVerts, hM2,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y⟩),
            Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at hle
          omega
        exact (hhit y x hxy.symm (by simpa [Sym2.eq_swap] using hnot) hy).symm
    have hdegU : ∀ x : Fin 5, x ∉ U →
        (Finset.univ.filter fun y : Fin 5 => y ∉ U ∧ obs5Graph.Adj x y).card ≤ 1 := by
      intro x hxU
      refine Finset.card_le_one.mpr fun y₁ h1 y₂ h2 => ?_
      obtain ⟨_, hy1U, hxy1⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, hy2U, hxy2⟩ := Finset.mem_filter.mp h2
      have hm1 : s(x, y₁) ∈ M := by
        by_contra hnot; rcases hall_conf x y₁ hxy1 hnot with h | h <;> [exact hxU h; exact hy1U h]
      have hm2 : s(x, y₂) ∈ M := by
        by_contra hnot; rcases hall_conf x y₂ hxy2 hnot with h | h <;> [exact hxU h; exact hy2U h]
      have heq := hM.edge_unique hm1 hm2 (Sym2.mem_mk_left x y₁) (Sym2.mem_mk_left x y₂)
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (hxy2.1 h).elim
    have hS3 : 3 ≤ (Finset.univ \ U).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hS3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hScard
    have haU : a ∉ U := (Finset.mem_sdiff.mp (hSsub (by simp))).2
    have hbU : b ∉ U := (Finset.mem_sdiff.mp (hSsub (by simp))).2
    have hcU : c ∉ U := (Finset.mem_sdiff.mp (hSsub (by simp))).2
    have htri_deg : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
        (obs5Graph.Adj x y ∧ obs5Graph.Adj x z) ∨
        (obs5Graph.Adj y x ∧ obs5Graph.Adj y z) ∨
        (obs5Graph.Adj z x ∧ obs5Graph.Adj z y) := by
      intro x y z h1 h2 h3
      by_cases hx12 : (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
      · have hz1 : z ≠ 1 := fun hz => by rcases hx12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h2 hz.symm; exact h3 hz.symm]
        have hz2 : z ≠ 2 := fun hz => by rcases hx12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h3 hz.symm; exact h2 hz.symm]
        exact Or.inr (Or.inr ⟨⟨h2.symm, by tauto⟩, ⟨h3.symm, by tauto⟩⟩)
      · by_cases hxz : (x = 1 ∧ z = 2) ∨ (x = 2 ∧ z = 1)
        · have hy1 : y ≠ 1 := fun hy => by rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h1 hy.symm; exact h3 hy]
          have hy2 : y ≠ 2 := fun hy => by rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h3 hy; exact h1 hy.symm]
          exact Or.inr (Or.inl ⟨⟨h1.symm, by tauto⟩, ⟨h3, by tauto⟩⟩)
        · exact Or.inl ⟨⟨h1, hx12⟩, ⟨h2, hxz⟩⟩
    have hkill : ∀ x y z : Fin 5, x ∉ U → y ∉ U → z ∉ U → y ≠ z →
        obs5Graph.Adj x y → obs5Graph.Adj x z → False := fun x y z hx hy hz hyz h1 h2 => by
      have hsub : ({y, z} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun w => w ∉ U ∧ obs5Graph.Adj x w) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption, by assumption⟩
      have hle := (Finset.card_le_card hsub).trans (hdegU x hx)
      rw [Finset.card_pair hyz] at hle; omega
    rcases htri_deg a b c hab hac hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hkill a b c haU hbU hcU hbc h1 h2
    · exact hkill b a c hbU haU hcU hac h1 h2
    · exact hkill c a b hcU haU hbU hab h1 h2

end TheoremThreeOne

/-! ## Section 3: Theorem 3.2 — All $8$-Degenerate $K_4$-Free & All $9$-Degenerate Cap-3 $K_4$-Free Hereditary Tuza -/

section TheoremThreeTwo

/-- Unified matching-plus-almost-independent-set criterion for `HasLinkMatchingCover`:
if `M` is a nonempty matching of `L`, `I ⊆ W` satisfies `|W| ≤ |I| + |M|`, and every edge of `L`
with both endpoints in `I` lies in `M`, then `U = W \ I` satisfies `HasLinkMatchingCover L`. -/
lemma hasLinkMatchingCover_of_matching_indep_cover {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (M : Finset (Sym2 W)) (I : Finset W)
    (hM : IsMatching L M) (hMne : M.Nonempty)
    (hcard : Fintype.card W ≤ I.card + M.card)
    (hI : ∀ x ∈ I, ∀ y ∈ I, L.Adj x y → s(x, y) ∈ M) :
    HasLinkMatchingCover L := by
  let U : Finset W := Finset.univ \ I
  have hUcard : U.card ≤ M.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]; omega
  refine ⟨M, U, hM, hMne, hUcard, fun e he => ?_⟩
  obtain ⟨heL, henotM, _⟩ := mem_confEdges.mp he
  induction e using Sym2.ind with | h x y =>
  have hxy : L.Adj x y := SimpleGraph.mem_edgeFinset.mp heL
  by_cases hx : x ∈ I
  · by_cases hy : y ∈ I
    · exact (henotM (hI x hx y hy hxy)).elim
    · exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩, Sym2.mem_mk_right x y⟩
  · exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩, Sym2.mem_mk_left x y⟩

/-- Helper to build an explicit 3-edge matching from 6 pairwise distinct vertices with 3 edges. -/
private lemma isMatching_three {W : Type*} [Fintype W] [DecidableEq W] {L : SimpleGraph W}
    {a₁ b₁ a₂ b₂ a₃ b₃ : W}
    (h1 : L.Adj a₁ b₁) (h2 : L.Adj a₂ b₂) (h3 : L.Adj a₃ b₃)
    (hd12 : Disjoint ({a₁, b₁} : Finset W) {a₂, b₂})
    (hd13 : Disjoint ({a₁, b₁} : Finset W) {a₃, b₃})
    (hd23 : Disjoint ({a₂, b₂} : Finset W) {a₃, b₃}) :
    IsMatching L ({s(a₁, b₁), s(a₂, b₂), s(a₃, b₃)} : Finset (Sym2 W)) ∧
    ({s(a₁, b₁), s(a₂, b₂), s(a₃, b₃)} : Finset (Sym2 W)).card = 3 := by
  have hne : ∀ {x₁ y₁ x₂ y₂ : W}, Disjoint ({x₁, y₁} : Finset W) {x₂, y₂} →
      ∀ v : W, ¬ (v ∈ s(x₁, y₁) ∧ v ∈ s(x₂, y₂)) := fun {x₁ y₁ x₂ y₂} hd v ⟨hv1, hv2⟩ => by
    have h1' : v ∈ ({x₁, y₁} : Finset W) := by rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> simp
    have h2' : v ∈ ({x₂, y₂} : Finset W) := by rcases Sym2.mem_iff.mp hv2 with rfl | rfl <;> simp
    exact Finset.disjoint_left.mp hd h1' h2'
  have he12 : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => hne hd12 a₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have he13 : s(a₁, b₁) ≠ s(a₃, b₃) := fun h => hne hd13 a₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have he23 : s(a₂, b₂) ≠ s(a₃, b₃) := fun h => hne hd23 a₂ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact SimpleGraph.mem_edgeFinset.mpr ‹_›
  · intro v
    refine Finset.card_le_one.mpr fun e₁ h1' e₂ h2' => ?_
    obtain ⟨h1M, hv1⟩ := Finset.mem_filter.mp h1'
    obtain ⟨h2M, hv2⟩ := Finset.mem_filter.mp h2'
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1M h2M
    rcases h1M with rfl | rfl | rfl <;> rcases h2M with rfl | rfl | rfl
    · rfl
    · exact (hne hd12 v ⟨hv1, hv2⟩).elim
    · exact (hne hd13 v ⟨hv1, hv2⟩).elim
    · exact (hne hd12.symm v ⟨hv1, hv2⟩).elim
    · rfl
    · exact (hne hd23 v ⟨hv1, hv2⟩).elim
    · exact (hne hd13.symm v ⟨hv1, hv2⟩).elim
    · exact (hne hd23.symm v ⟨hv1, hv2⟩).elim
    · rfl
  · rw [Finset.card_insert_of_notMem (by simp [he12, he13]), Finset.card_pair he23]

/-- Helper to build an explicit 4-edge matching from 8 pairwise distinct vertices with 4 edges. -/
private lemma isMatching_four {W : Type*} [Fintype W] [DecidableEq W] {L : SimpleGraph W}
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : W}
    (h1 : L.Adj a₁ b₁) (h2 : L.Adj a₂ b₂) (h3 : L.Adj a₃ b₃) (h4 : L.Adj a₄ b₄)
    (hd12 : Disjoint ({a₁, b₁} : Finset W) {a₂, b₂})
    (hd13 : Disjoint ({a₁, b₁} : Finset W) {a₃, b₃})
    (hd14 : Disjoint ({a₁, b₁} : Finset W) {a₄, b₄})
    (hd23 : Disjoint ({a₂, b₂} : Finset W) {a₃, b₃})
    (hd24 : Disjoint ({a₂, b₂} : Finset W) {a₄, b₄})
    (hd34 : Disjoint ({a₃, b₃} : Finset W) {a₄, b₄}) :
    IsMatching L ({s(a₁, b₁), s(a₂, b₂), s(a₃, b₃), s(a₄, b₄)} : Finset (Sym2 W)) ∧
    ({s(a₁, b₁), s(a₂, b₂), s(a₃, b₃), s(a₄, b₄)} : Finset (Sym2 W)).card = 4 := by
  have hne : ∀ {x₁ y₁ x₂ y₂ : W}, Disjoint ({x₁, y₁} : Finset W) {x₂, y₂} →
      ∀ v : W, ¬ (v ∈ s(x₁, y₁) ∧ v ∈ s(x₂, y₂)) := fun {x₁ y₁ x₂ y₂} hd v ⟨hv1, hv2⟩ => by
    have h1' : v ∈ ({x₁, y₁} : Finset W) := by rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> simp
    have h2' : v ∈ ({x₂, y₂} : Finset W) := by rcases Sym2.mem_iff.mp hv2 with rfl | rfl <;> simp
    exact Finset.disjoint_left.mp hd h1' h2'
  have he12 : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => hne hd12 a₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have he13 : s(a₁, b₁) ≠ s(a₃, b₃) := fun h => hne hd13 a₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have he14 : s(a₁, b₁) ≠ s(a₄, b₄) := fun h => hne hd14 a₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have he23 : s(a₂, b₂) ≠ s(a₃, b₃) := fun h => hne hd23 a₂ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have he24 : s(a₂, b₂) ≠ s(a₄, b₄) := fun h => hne hd24 a₂ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have he34 : s(a₃, b₃) ≠ s(a₄, b₄) := fun h => hne hd34 a₃ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact SimpleGraph.mem_edgeFinset.mpr ‹_›
  · intro v
    refine Finset.card_le_one.mpr fun e₁ h1' e₂ h2' => ?_
    obtain ⟨h1M, hv1⟩ := Finset.mem_filter.mp h1'
    obtain ⟨h2M, hv2⟩ := Finset.mem_filter.mp h2'
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1M h2M
    rcases h1M with rfl | rfl | rfl | rfl <;> rcases h2M with rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | exact (hne hd12 v ⟨hv1, hv2⟩).elim | exact (hne hd12.symm v ⟨hv1, hv2⟩).elim
      | exact (hne hd13 v ⟨hv1, hv2⟩).elim | exact (hne hd13.symm v ⟨hv1, hv2⟩).elim
      | exact (hne hd14 v ⟨hv1, hv2⟩).elim | exact (hne hd14.symm v ⟨hv1, hv2⟩).elim
      | exact (hne hd23 v ⟨hv1, hv2⟩).elim | exact (hne hd23.symm v ⟨hv1, hv2⟩).elim
      | exact (hne hd24 v ⟨hv1, hv2⟩).elim | exact (hne hd24.symm v ⟨hv1, hv2⟩).elim
      | exact (hne hd34 v ⟨hv1, hv2⟩).elim | exact (hne hd34.symm v ⟨hv1, hv2⟩).elim
  · rw [Finset.card_insert_of_notMem (by simp [he12, he13, he14]),
      Finset.card_insert_of_notMem (by simp [he23, he24]), Finset.card_pair he34]

/-- **Ramsey `R(3, 3) = 6`:** every finite triangle-free graph on `≥ 6` vertices has `α(L) ≥ 3`. -/
lemma ramsey_three_three {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (htf : L.CliqueFree 3) (hcard : 6 ≤ Fintype.card W) :
    3 ≤ indepNum L := by
  have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  by_cases hdeg : 3 ≤ L.degree v
  · have hind : ∀ x ∈ L.neighborFinset v, ∀ y ∈ L.neighborFinset v, ¬ L.Adj x y := fun x hx y hy hxy =>
      htf {v, x, y} (SimpleGraph.is3Clique_iff.mpr ⟨v, x, y,
        (SimpleGraph.mem_neighborFinset L v x).mp hx,
        (SimpleGraph.mem_neighborFinset L v y).mp hy, hxy, rfl⟩)
    calc 3 ≤ L.degree v := hdeg
      _ = (L.neighborFinset v).card := (SimpleGraph.card_neighborFinset_eq_degree (G := L) v).symm
      _ ≤ indepNum L := card_le_indepNum hind
  · let Non : Finset W := (Finset.univ.erase v) \ L.neighborFinset v
    have hNon_card : 3 ≤ Non.card := by
      have hsub : L.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
        Finset.mem_erase.mpr ⟨(L.ne_of_adj ((SimpleGraph.mem_neighborFinset L v w).mp hw)).symm,
          Finset.mem_univ w⟩
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    by_cases hpair : ∃ a ∈ Non, ∃ b ∈ Non, a ≠ b ∧ ¬ L.Adj a b
    · obtain ⟨a, ha, b, hb, hab, hnab⟩ := hpair
      have hav : a ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp ha).1).1
      have hbv : b ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).1
      have hna : ¬ L.Adj v a := fun h => (Finset.mem_sdiff.mp ha).2 ((SimpleGraph.mem_neighborFinset L v a).mpr h)
      have hnb : ¬ L.Adj v b := fun h => (Finset.mem_sdiff.mp hb).2 ((SimpleGraph.mem_neighborFinset L v b).mpr h)
      have hind : ∀ x ∈ ({v, a, b} : Finset W), ∀ y ∈ ({v, a, b} : Finset W), ¬ L.Adj x y := by
        intro x hx y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact L.loopless.irrefl _
        · exact hna
        · exact hnb
        · exact fun h => hna h.symm
        · exact L.loopless.irrefl _
        · exact hnab
        · exact fun h => hnb h.symm
        · exact fun h => hnab h.symm
        · exact L.loopless.irrefl _
      have hc3 : ({v, a, b} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hav.symm, hbv.symm]), Finset.card_pair hab]
      exact hc3 ▸ card_le_indepNum hind
    · push Not at hpair
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hNon_card
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTcard
      exfalso
      exact htf {a, b, c} (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c,
        hpair a (hTsub (by simp)) b (hTsub (by simp)) hab,
        hpair a (hTsub (by simp)) c (hTsub (by simp)) hac,
        hpair b (hTsub (by simp)) c (hTsub (by simp)) hbc, rfl⟩)

/-- In a triangle-free graph `L`, every vertex has degree `≤ indepNum L`. -/
lemma degree_le_indepNum_of_cliqueFree {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (htf : L.CliqueFree 3) (v : W) :
    L.degree v ≤ indepNum L := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_le_indepNum fun a ha b hb hab => htf {v, a, b} (SimpleGraph.is3Clique_iff.mpr ⟨v, a, b,
    (SimpleGraph.mem_neighborFinset L v a).mp ha,
    (SimpleGraph.mem_neighborFinset L v b).mp hb, hab, rfl⟩)

/-- In a triangle-free graph `L` with `δ(L) ≥ 2`, every odd connected component has size `≥ 5`. -/
lemma oddComp_card_ge_five_of_minDeg_two {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (htf : L.CliqueFree 3) (hdeg : ∀ v : W, 2 ≤ L.degree v)
    (C : L.ConnectedComponent) (hodd : Odd (compVerts L C).card) :
    5 ≤ (compVerts L C).card := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hodd
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : (compVerts L C).card = 1)
    have hsub : L.neighborFinset v ⊆ {v} := fun w hw => by
      have hvw : L.Adj v w := (SimpleGraph.mem_neighborFinset L v w).mp hw
      have hwm : w ∈ compVerts L C :=
        mem_compVerts.mpr ((adj_same_comp hvw).symm.trans (mem_compVerts.mp (hv ▸ Finset.mem_singleton_self v)))
      rwa [hv] at hwm
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton] at hle
    have := hdeg v; omega
  · obtain ⟨a, b, c, hab, hac, hbc, heq⟩ := Finset.card_eq_three.mp (by omega : (compVerts L C).card = 3)
    have hcl : ∀ x ∈ ({a, b, c} : Finset W), L.neighborFinset x ⊆ ({a, b, c} : Finset W).erase x := by
      intro x hx w hw
      have hxw : L.Adj x w := (SimpleGraph.mem_neighborFinset L x w).mp hw
      have hwm : w ∈ compVerts L C :=
        mem_compVerts.mpr ((adj_same_comp hxw).symm.trans (mem_compVerts.mp (heq ▸ hx)))
      exact Finset.mem_erase.mpr ⟨(L.ne_of_adj hxw).symm, heq ▸ hwm⟩
    have ha_eq : L.neighborFinset a = {b, c} := by
      have her : ({a, b, c} : Finset W).erase a = {b, c} := by
        ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl⟩; exact (hne rfl).elim; exact Or.inl rfl; exact Or.inr rfl
        · rintro (rfl | rfl); exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hac.symm, Or.inr (Or.inr rfl)⟩
      exact Finset.eq_of_subset_of_card_le (her ▸ hcl a (by simp))
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hbc]; exact hdeg a)
    have hb_eq : L.neighborFinset b = {a, c} := by
      have her : ({a, b, c} : Finset W).erase b = {a, c} := by
        ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl⟩; exact Or.inl rfl; exact (hne rfl).elim; exact Or.inr rfl
        · rintro (rfl | rfl); exact ⟨hab, Or.inl rfl⟩; exact ⟨hbc.symm, Or.inr (Or.inr rfl)⟩
      exact Finset.eq_of_subset_of_card_le (her ▸ hcl b (by simp))
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hac]; exact hdeg b)
    exact htf {a, b, c} (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c,
      (SimpleGraph.mem_neighborFinset L a b).mp (ha_eq ▸ by simp),
      (SimpleGraph.mem_neighborFinset L a c).mp (ha_eq ▸ by simp),
      (SimpleGraph.mem_neighborFinset L b c).mp (hb_eq ▸ by simp), rfl⟩)

/-- Tutte–Berge odd-component decomposition into singletons (`S1`) and odd components of size
`≥ 3` (`S3`), together with the independent set `Iso` of singleton vertices in `W \ U`. -/
lemma tutte_berge_singletons_and_odd3 {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (U : Finset W) :
    let HU := deleteVerts L U
    let S1 := (Finset.univ : Finset HU.ConnectedComponent).filter fun C => (compVerts HU C).card = 1
    let S3 := (Finset.univ : Finset HU.ConnectedComponent).filter fun C => Odd (compVerts HU C).card ∧ 3 ≤ (compVerts HU C).card
    let Iso : Finset W := (Finset.univ \ U).filter fun v => ∀ w : W, L.Adj v w → w ∈ U
    oddComponents HU = S1.card + S3.card ∧
    S1.card + 3 * S3.card ≤ Fintype.card W - U.card ∧
    Iso.card = S1.card ∧
    (∀ v ∈ Iso, ∀ w : W, L.Adj v w → w ∈ U) ∧
    (∀ u ∈ Iso, ∀ v ∈ Iso, ¬ L.Adj u v) := by
  intro HU S1 S3 Iso
  have hdisj : Disjoint S1 S3 := Finset.disjoint_left.mpr fun C h1 h3 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2.2; omega
  have hunion : Finset.univ.filter (fun C : HU.ConnectedComponent => Odd (compVerts HU C).card) = S1 ∪ S3 := by
    ext C; simp only [S1, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hodd
      obtain ⟨k, hk⟩ := hodd
      by_cases hk0 : k = 0
      · left; omega
      · right; exact ⟨⟨k, hk⟩, by omega⟩
    · rintro (h1 | ⟨hodd, _⟩)
      · exact ⟨0, by omega⟩
      · exact hodd
  have hodd_eq : oddComponents HU = S1.card + S3.card := by
    dsimp only [oddComponents]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hsum_le : S1.card + 3 * S3.card ≤ Fintype.card W - U.card := by
    have hsum := sum_compVerts_card HU
    have hcard_sub : Fintype.card {v : W // v ∉ U} = Fintype.card W - U.card := card_vertDel U
    rw [hcard_sub] at hsum
    have h1 : S1.card = ∑ _C ∈ S1, 1 := by simp
    have h3 : 3 * S3.card = ∑ _C ∈ S3, 3 := by simp [mul_comm]
    calc S1.card + 3 * S3.card
        = (∑ _C ∈ S1, 1) + ∑ _C ∈ S3, 3 := by rw [h1, h3]
      _ ≤ (∑ C ∈ S1, (compVerts HU C).card) + ∑ C ∈ S3, (compVerts HU C).card :=
          add_le_add
            (Finset.sum_le_sum fun C hC => by rw [(Finset.mem_filter.mp hC).2])
            (Finset.sum_le_sum fun C hC => (Finset.mem_filter.mp hC).2.2)
      _ = ∑ C ∈ S1 ∪ S3, (compVerts HU C).card := (Finset.sum_union hdisj).symm
      _ ≤ ∑ C : HU.ConnectedComponent, (compVerts HU C).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = Fintype.card W - U.card := hsum
  have hIso_card : Iso.card = S1.card := by
    refine Finset.card_bij (fun v hv => HU.connectedComponentMk ⟨v, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2⟩)
      (fun v hv => ?_) (fun v₁ h1 v₂ h2 heq => ?_) (fun C hC => ?_)
    · obtain ⟨hvs, hnbr⟩ := Finset.mem_filter.mp hv
      have hvnU : v ∉ U := (Finset.mem_sdiff.mp hvs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq1 : compVerts HU (HU.connectedComponentMk ⟨v, hvnU⟩) = {⟨v, hvnU⟩} := by
        ext x
        simp only [mem_compVerts, Finset.mem_singleton]
        constructor
        · intro hreach
          obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hreach.symm
          cases w with
          | nil => rfl
          | @cons _ y _ hadj _ => exact (y.2 (hnbr y.1 hadj)).elim
        · rintro rfl; rfl
      rw [heq1, Finset.card_singleton]
    · obtain ⟨h1s, h1nbr⟩ := Finset.mem_filter.mp h1
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
      cases w with
      | nil => rfl
      | @cons _ y _ hadj _ => exact (y.2 (h1nbr y.1 hadj)).elim
    · have hc1 : (compVerts HU C).card = 1 := (Finset.mem_filter.mp hC).2
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc1
      have hxC : HU.connectedComponentMk x = C := mem_compVerts.mp (hx_eq ▸ Finset.mem_singleton_self x)
      refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩, fun w hxw => ?_⟩, ?_⟩
      · by_contra hwnU
        have hmem : (⟨w, hwnU⟩ : {u : W // u ∉ U}) ∈ compVerts HU C :=
          mem_compVerts.mpr ((adj_same_comp (show HU.Adj x ⟨w, hwnU⟩ from hxw)).symm.trans hxC)
        rw [hx_eq, Finset.mem_singleton] at hmem
        exact L.loopless.irrefl x.1 (congrArg Subtype.val hmem ▸ hxw)
      · exact hxC
  refine ⟨hodd_eq, hsum_le, hIso_card, fun v hv => (Finset.mem_filter.mp hv).2,
    fun u hu v hv huv => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 ((Finset.mem_filter.mp hu).2 v huv)⟩

/-- Helper: when `δ(L) ≥ 2` and `U.card = 1`, `deleteVerts L U` has no singleton components. -/
lemma deleteVerts_S1_zero_of_card_one {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hdeg : ∀ v : W, 2 ≤ L.degree v) {U : Finset W} (hU1 : U.card = 1) :
    ((Finset.univ \ U).filter fun v => ∀ w : W, L.Adj v w → w ∈ U).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hall
  have hsub : L.neighborFinset v ⊆ U := fun w hw => hall w ((SimpleGraph.mem_neighborFinset L v w).mp hw)
  have hle := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, hU1] at hle
  have := hdeg v; omega

/-- Helper: when `δ(L) ≥ 2` and `L` is triangle-free, `|W| = 5` satisfies `HasLinkMatchingCover L`. -/
lemma triangleFree_card_five_hasLinkMatchingCover {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hcard : Fintype.card W = 5) (htf : L.CliqueFree 3)
    (hdeg : ∀ v : W, 2 ≤ L.degree v) :
    HasLinkMatchingCover L := by
  have hne : L.edgeFinset.Nonempty := by
    obtain ⟨v⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (show 0 < (L.neighborFinset v).card by rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg v; omega)
    exact ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset L v w).mp hw)⟩
  by_cases ha : indepNum L ≤ 2
  · obtain ⟨iso⟩ := triangleFree_card_five_indepNum_le_two_iso_cycle5 L hcard htf ha
    refine hasLinkMatchingCover_congr iso.symm ?_
    -- On `cycleGraph5`: `M = {s(0, 1), s(2, 3)}` and `I = {0, 2, 3}` (only edge inside `I` is `s(2, 3) ∈ M`!).
    have h01 : cycleGraph5.Adj 0 1 := by simp [cycleGraph5]
    have h23 : cycleGraph5.Adj 2 3 := by simp [cycleGraph5]
    have hM : IsMatching cycleGraph5 ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 5))) := by
      refine ⟨fun e he => ?_, fun v => Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_⟩
      · rcases Finset.mem_insert.mp he with rfl | h'
        · exact SimpleGraph.mem_edgeFinset.mpr h01
        · rw [Finset.mem_singleton.mp h']; exact SimpleGraph.mem_edgeFinset.mpr h23
      · obtain ⟨h1M, hv1⟩ := Finset.mem_filter.mp h1
        obtain ⟨h2M, hv2⟩ := Finset.mem_filter.mp h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1M h2M
        rcases h1M with rfl | rfl <;> rcases h2M with rfl | rfl
        · rfl
        · exfalso; rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with h | h <;> exact absurd h (by decide)
        · exfalso; rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with h | h <;> exact absurd h (by decide)
        · rfl
    refine hasLinkMatchingCover_of_matching_indep_cover cycleGraph5 {s(0, 1), s(2, 3)} {0, 2, 3}
      hM (Finset.insert_nonempty _ _) (by decide) ?_
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact Or.inr rfl
      | exact Or.inr Sym2.eq_swap
      | (exfalso; simp [cycleGraph5] at hxy)
  · -- `3 ≤ indepNum L`: show `2 ≤ matchingNumber L`, so `α + ν ≥ 5`!
    have hnu2 : 2 ≤ matchingNumber L := by
      by_contra hlt
      obtain ⟨U, hTB⟩ := tutte_berge_formula L
      obtain ⟨hodd, hsum, hIso_c, _, _⟩ := tutte_berge_singletons_and_odd3 L U
      have hUle : U.card ≤ 1 := by omega
      interval_cases hUc : U.card
      · have hU0 : U = ∅ := Finset.card_eq_zero.mp hUc
        subst hU0
        have hS1_0 : ((Finset.univ \ (∅ : Finset W)).filter fun v => ∀ w : W, L.Adj v w → w ∈ (∅ : Finset W)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _ hall
          obtain ⟨w, hw⟩ := Finset.card_pos.mp
            (show 0 < (L.neighborFinset v).card by rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg v; omega)
          exact Finset.notMem_empty w (hall w ((SimpleGraph.mem_neighborFinset L v w).mp hw))
        omega
      · have hS1_0 := deleteVerts_S1_zero_of_card_one L hdeg hUc
        omega
    exact hasLinkMatchingCover_of_card_le_indep_add_matching L hne (by omega)

/-- Helper: when `δ(L) ≥ 2` and `L` is triangle-free, `|W| = 6` satisfies `HasLinkMatchingCover L`. -/
lemma triangleFree_card_six_hasLinkMatchingCover {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hcard : Fintype.card W = 6) (htf : L.CliqueFree 3)
    (hdeg : ∀ v : W, 2 ≤ L.degree v) :
    HasLinkMatchingCover L := by
  have hne : L.edgeFinset.Nonempty := by
    obtain ⟨v⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (show 0 < (L.neighborFinset v).card by rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg v; omega)
    exact ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset L v w).mp hw)⟩
  have halpha : 3 ≤ indepNum L := ramsey_three_three L htf (by omega)
  by_cases hnu : 3 ≤ matchingNumber L
  · exact hasLinkMatchingCover_of_card_le_indep_add_matching L hne (by omega)
  · obtain ⟨U, hTB⟩ := tutte_berge_formula L
    obtain ⟨hodd, hsum, hIso_c, hIso_nbr, hIso_ind⟩ := tutte_berge_singletons_and_odd3 L U
    have hUle2 : U.card ≤ 2 := by omega
    interval_cases hUc : U.card
    · -- `U = ∅`: every odd component has size `≥ 5`, impossible for `≥ 2` odd components on 6 vertices!
      have hU0 : U = ∅ := Finset.card_eq_zero.mp hUc
      subst hU0
      have hodd_ge2 : 2 ≤ oddComponents (deleteVerts L ∅) := by omega
      have h5 : ∀ C : (deleteVerts L ∅).ConnectedComponent,
          Odd (compVerts (deleteVerts L ∅) C).card → 5 ≤ (compVerts (deleteVerts L ∅) C).card := by
        let e : deleteVerts L ∅ ≃g L :=
          { toFun := Subtype.val
            invFun := fun x => ⟨x, Finset.notMem_empty x⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        have htf' : (deleteVerts L ∅).CliqueFree 3 := fun s hs => by
          obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
          exact htf {a.1, b.1, c.1} (SimpleGraph.is3Clique_iff.mpr ⟨a.1, b.1, c.1, hab, hac, hbc, rfl⟩)
        have hdeg' : ∀ x : {v : W // v ∉ (∅ : Finset W)}, 2 ≤ (deleteVerts L ∅).degree x := fun x => by
          have : (deleteVerts L ∅).degree x = L.degree x.1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_bij (fun y _ => y.1)
              (fun y hy => (SimpleGraph.mem_neighborFinset L _ _).mpr ((SimpleGraph.mem_neighborFinset (deleteVerts L ∅) _ _).mp hy))
              (fun _ _ _ _ h => Subtype.ext h)
              (fun y hy => ⟨⟨y, Finset.notMem_empty y⟩, (SimpleGraph.mem_neighborFinset (deleteVerts L ∅) _ _).mpr
                ((SimpleGraph.mem_neighborFinset L _ _).mp hy), rfl⟩)
          rw [this]; exact hdeg x.1
        exact oddComp_card_ge_five_of_minDeg_two _ htf' hdeg'
      have hsum5 : 5 * oddComponents (deleteVerts L ∅) ≤ Fintype.card {v : W // v ∉ (∅ : Finset W)} := by
        rw [← sum_compVerts_card]
        calc 5 * oddComponents (deleteVerts L ∅)
            = ∑ _C ∈ Finset.univ.filter (fun C : (deleteVerts L ∅).ConnectedComponent => Odd (compVerts (deleteVerts L ∅) C).card), 5 := by
                simp [oddComponents, mul_comm]
          _ ≤ ∑ C ∈ Finset.univ.filter (fun C : (deleteVerts L ∅).ConnectedComponent => Odd (compVerts (deleteVerts L ∅) C).card),
                (compVerts (deleteVerts L ∅) C).card :=
                Finset.sum_le_sum fun C hC => h5 C (Finset.mem_filter.mp hC).2
          _ ≤ ∑ C : (deleteVerts L ∅).ConnectedComponent, (compVerts (deleteVerts L ∅) C).card :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [card_vertDel, Finset.card_empty, hcard] at hsum5; omega
    · have hS1_0 := deleteVerts_S1_zero_of_card_one L hdeg hUc
      omega
    · -- `U.card = 2`: all 4 vertices outside `U` are singletons touching both vertices of `U`,
      -- forcing `U` independent and `L` bipartite!
      let Iso : Finset W := (Finset.univ \ U).filter fun v => ∀ w : W, L.Adj v w → w ∈ U
      have hIso_c' : Iso.card = ((Finset.univ \ U).filter fun v => ∀ w : W, L.Adj v w → w ∈ U).card := rfl
      have hIso4 : Iso.card = 4 := by omega
      have hIso_eq : Iso = Finset.univ \ U :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hcard, hUc, hIso4])
      obtain ⟨u₁, u₂, hu12, hUeq⟩ := Finset.card_eq_two.mp hUc
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < Iso.card)
      have hNz : L.neighborFinset z = {u₁, u₂} := by
        refine Finset.eq_of_subset_of_card_le (fun w hw => hUeq ▸ hIso_nbr z hz w ((SimpleGraph.mem_neighborFinset L z w).mp hw)) ?_
        rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hu12]; exact hdeg z
      have hnu12 : ¬ L.Adj u₁ u₂ := fun hadj =>
        htf {z, u₁, u₂} (SimpleGraph.is3Clique_iff.mpr ⟨z, u₁, u₂,
          (SimpleGraph.mem_neighborFinset L z u₁).mp (hNz ▸ by simp),
          (SimpleGraph.mem_neighborFinset L z u₂).mp (hNz ▸ by simp), hadj, rfl⟩)
      refine bipartite_hasLinkMatchingCover L hne (fun x => decide (x ∈ U)) fun x y hxy heq => ?_
      have hiff : (x ∈ U) ↔ (y ∈ U) := by simpa using heq
      by_cases hxU : x ∈ U
      · have hyU : y ∈ U := hiff.mp hxU
        rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hxU hyU
        rcases hxU with rfl | rfl <;> rcases hyU with rfl | rfl
        · exact L.loopless.irrefl _ hxy
        · exact hnu12 hxy
        · exact hnu12 hxy.symm
        · exact L.loopless.irrefl _ hxy
      · have hyU : y ∉ U := fun h => hxU (hiff.mpr h)
        have hxIso : x ∈ Iso := by rw [hIso_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩
        exact hyU (hIso_nbr x hxIso y hxy)

/-- Helper: in any `4`-vertex triangle-free subset `H` with `∀ h ∈ H, 1 ≤ deg_H(h) ≤ 2`,
we can label `H = {h₀, h₁, h₂, h₃}` with `h₀ ~ h₁`, `h₂ ~ h₃`, `h₀ ≁ h₂`, `h₁ ≁ h₃`. -/
private lemma four_vert_tf_matching_decomp {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (htf : L.CliqueFree 3) (H : Finset W) (hH4 : H.card = 4)
    (hdeg1 : ∀ h ∈ H, 1 ≤ (H.filter (L.Adj h)).card)
    (hdeg2 : ∀ h ∈ H, (H.filter (L.Adj h)).card ≤ 2) :
    ∃ (h₀ h₁ h₂ h₃ : W),
      h₀ ≠ h₁ ∧ h₀ ≠ h₂ ∧ h₀ ≠ h₃ ∧ h₁ ≠ h₂ ∧ h₁ ≠ h₃ ∧ h₂ ≠ h₃ ∧
      H = {h₀, h₁, h₂, h₃} ∧ L.Adj h₀ h₁ ∧ L.Adj h₂ h₃ ∧ ¬ L.Adj h₀ h₂ ∧ ¬ L.Adj h₁ h₃ := by
  obtain ⟨a, haH⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (H.filter (L.Adj a)).card by have := hdeg1 a haH; omega)
  obtain ⟨hbH, habA⟩ := Finset.mem_filter.mp hb
  have hab : a ≠ b := L.ne_of_adj habA
  have hrem2 : (H \ {a, b}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.insert_subset haH (Finset.singleton_subset_iff.mpr hbH)),
      hH4, Finset.card_pair hab]
  obtain ⟨c, d, hcd, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
  have hcH : c ∈ H := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self c {d})).1
  have hdH : d ∈ H := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))).1
  have hcnab : c ∉ ({a, b} : Finset W) := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self c {d})).2
  have hdnab : d ∉ ({a, b} : Finset W) := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))).2
  have hca : c ≠ a := fun h => hcnab (by simp [h])
  have hcb : c ≠ b := fun h => hcnab (by simp [h])
  have hda : d ≠ a := fun h => hdnab (by simp [h])
  have hdb : d ≠ b := fun h => hdnab (by simp [h])
  have hHeq : H = {a, b, c, d} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_ |>.symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [hH4, Finset.card_insert_of_notMem (by simp [hab, hca.symm, hda.symm]),
        Finset.card_insert_of_notMem (by simp [hcb.symm, hdb.symm]), Finset.card_pair hcd]
  have hntri : ∀ x y z : W, L.Adj x y → L.Adj x z → ¬ L.Adj y z := fun x y z h1 h2 h3 =>
    htf {x, y, z} (SimpleGraph.is3Clique_iff.mpr ⟨x, y, z, h1, h2, h3, rfl⟩)
  -- Helper: no vertex in `H` can be adjacent to all three other vertices!
  have hno3 : ∀ x p q r : W, x ∈ H → p ∈ H → q ∈ H → r ∈ H →
      p ≠ q → p ≠ r → q ≠ r → L.Adj x p → L.Adj x q → L.Adj x r → False := by
    intro x p q r hx hp hq hr hpq hpr hqr h1 h2 h3
    have hsub : ({p, q, r} : Finset W) ⊆ H.filter (L.Adj x) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
    have hle := (Finset.card_le_card hsub).trans (hdeg2 x hx)
    rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr] at hle; omega
  by_cases hcdA : L.Adj c d
  · by_cases hacA : L.Adj a c
    · -- `a ~ c` ⇒ `a ≁ d` and `b ≁ c`! Swap `(c, d)` so `a ~ d'` (`a ≁ d` becomes `h₀ ≁ h₂`!)
      have hnad : ¬ L.Adj a d := fun h => hntri a c d hacA h hcdA
      have hnbc : ¬ L.Adj b c := fun h => hntri c a b hacA.symm h.symm habA
      exact ⟨a, b, d, c, hab, hda.symm, hca.symm, hdb.symm, hcb.symm, hcd.symm,
        by rw [hHeq]; ext x; simp; tauto, habA, hcdA.symm, hnad, hnbc⟩
    · by_cases hbdA : L.Adj b d
      · -- `a ≁ c` and `b ~ d` ⇒ `a ≁ d` and `b ≁ c`, so swap `(a, b)`!
        have hnad : ¬ L.Adj a d := fun h => hntri d a b h.symm hbdA.symm habA
        have hnbc : ¬ L.Adj b c := fun h => hntri b c d h hbdA hcdA
        exact ⟨b, a, c, d, hab.symm, hcb.symm, hdb.symm, hca.symm, hda.symm, hcd,
          by rw [hHeq]; ext x; simp; tauto, habA.symm, hcdA, hnbc, hnad⟩
      · exact ⟨a, b, c, d, hab, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd,
          hHeq, habA, hcdA, hacA, hbdA⟩
  · -- `c ≁ d`: each of `c, d` touches some vertex in `{a, b}` (cannot touch both by `htf`,
    -- and cannot touch the same vertex else that vertex has degree 3 in `H`!).
    obtain ⟨xc, hxc⟩ := Finset.card_pos.mp (show 0 < (H.filter (L.Adj c)).card by have := hdeg1 c hcH; omega)
    obtain ⟨hxcH, hcxc⟩ := Finset.mem_filter.mp hxc
    obtain ⟨xd, hxd⟩ := Finset.card_pos.mp (show 0 < (H.filter (L.Adj d)).card by have := hdeg1 d hdH; omega)
    obtain ⟨hxdH, hdxd⟩ := Finset.mem_filter.mp hxd
    have hxc_ab : xc = a ∨ xc = b := by
      rw [hHeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxcH
      rcases hxcH with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (L.loopless.irrefl c (h ▸ hcxc)).elim
      · exact (hcdA (h ▸ hcxc)).elim
    have hxd_ab : xd = a ∨ xd = b := by
      rw [hHeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxdH
      rcases hxdH with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hcdA (h ▸ hdxd).symm).elim
      · exact (L.loopless.irrefl d (h ▸ hdxd)).elim
    rcases hxc_ab with h1 | h1 <;> rcases hxd_ab with h2 | h2
    · rw [h1] at hcxc; rw [h2] at hdxd
      exact (hno3 a b c d haH hbH hcH hdH hcb.symm hdb.symm hcd habA hcxc.symm hdxd.symm).elim
    · rw [h1] at hcxc; rw [h2] at hdxd
      have hnad : ¬ L.Adj a d := fun h => hntri d a b h.symm hdxd habA
      have hnbc : ¬ L.Adj c b := fun h => hntri c a b hcxc h habA
      exact ⟨a, c, d, b, hca.symm, hda.symm, hab, hcd, hcb, hdb,
        by rw [hHeq]; ext x; simp; tauto, hcxc.symm, hdxd, hnad, hnbc⟩
    · rw [h1] at hcxc; rw [h2] at hdxd
      have hnac : ¬ L.Adj a c := fun h => hntri c a b h.symm hcxc habA
      have hnbd : ¬ L.Adj b d := fun h => hntri d a b hdxd h.symm habA
      exact ⟨b, c, d, a, hcb.symm, hdb.symm, hab.symm, hcd, hca, hda,
        by rw [hHeq]; ext x; simp; tauto, hcxc.symm, hdxd, hnbd, fun h => hnac h.symm⟩
    · rw [h1] at hcxc; rw [h2] at hdxd
      exact (hno3 b a c d hbH haH hcH hdH hca.symm hda.symm hcd habA.symm hcxc.symm hdxd.symm).elim

/-- Analytic `n = 7, α = 3` triangle-free link lemma (closing `2K₂`, `P₄`, and `C₄` residuals). -/
lemma triangleFree_card_seven_alpha_three_hasLinkMatchingCover {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hcard : Fintype.card W = 7) (htf : L.CliqueFree 3)
    (hdeg2 : ∀ v : W, 2 ≤ L.degree v) (halpha : indepNum L = 3) :
    HasLinkMatchingCover L := by
  have hdeg3 : ∀ v : W, L.degree v ≤ 3 := fun v => halpha ▸ degree_le_indepNum_of_cliqueFree L htf v
  -- Since `7` is odd and `∑ deg = 2|E|` is even, some vertex `v` has degree `2`.
  have hex_deg2 : ∃ v : W, L.degree v = 2 := by
    by_contra hno; push Not at hno
    have hall3 : ∀ v : W, L.degree v = 3 := fun v => by have := hdeg2 v; have := hdeg3 v; have := hno v; omega
    have hsum : ∑ v : W, L.degree v = 2 * L.edgeFinset.card := L.sum_degrees_eq_twice_card_edges
    have h21 : ∑ v : W, L.degree v = 21 := by
      simp only [hall3, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
    omega
  obtain ⟨v, hv2⟩ := hex_deg2
  obtain ⟨x₁, x₂, hx12, hNv⟩ := Finset.card_eq_two.mp
    (show (L.neighborFinset v).card = 2 by rw [SimpleGraph.card_neighborFinset_eq_degree, hv2])
  have hvx1 : L.Adj v x₁ := (SimpleGraph.mem_neighborFinset L v x₁).mp (hNv ▸ by simp)
  have hvx2 : L.Adj v x₂ := (SimpleGraph.mem_neighborFinset L v x₂).mp (hNv ▸ by simp)
  have hvx1_ne : v ≠ x₁ := L.ne_of_adj hvx1
  have hvx2_ne : v ≠ x₂ := L.ne_of_adj hvx2
  have hnx12 : ¬ L.Adj x₁ x₂ := fun h => htf {v, x₁, x₂} (SimpleGraph.is3Clique_iff.mpr ⟨v, x₁, x₂, hvx1, hvx2, h, rfl⟩)
  let H : Finset W := Finset.univ \ {v, x₁, x₂}
  have hH4 : H.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_insert_of_notMem (by simp [hvx1_ne, hvx2_ne]), Finset.card_pair hx12]
  have hvnH : ∀ h ∈ H, ¬ L.Adj v h := fun h hh hadj => by
    have hm : h ∈ ({x₁, x₂} : Finset W) := hNv ▸ (SimpleGraph.mem_neighborFinset L v h).mpr hadj
    exact (Finset.mem_sdiff.mp hh).2 (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
  -- `H` has `α(H) ≤ 2`, so every `h ∈ H` has `1 ≤ deg_H(h) ≤ 2`.
  have hHind : ∀ I ⊆ H, (∀ a ∈ I, ∀ b ∈ I, ¬ L.Adj a b) → I.card ≤ 2 := by
    intro I hIH hI
    have hvnot : v ∉ I := fun hm => (Finset.mem_sdiff.mp (hIH hm)).2 (by simp)
    have hI' : ∀ a ∈ insert v I, ∀ b ∈ insert v I, ¬ L.Adj a b := fun a ha b hb => by
      rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact L.loopless.irrefl _
      · exact hvnH b (hIH hb')
      · exact fun h => hvnH a (hIH ha') h.symm
      · exact hI a ha' b hb'
    have hle := card_le_indepNum hI'
    rw [Finset.card_insert_of_notMem hvnot, halpha] at hle; omega
  have hHdeg1 : ∀ h ∈ H, 1 ≤ (H.filter (L.Adj h)).card := by
    intro h hh
    by_contra h0
    have hdeg0 : ∀ w ∈ H, ¬ L.Adj h w := fun w hw hadj => by
      have hpos : 0 < (H.filter (L.Adj h)).card := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hadj⟩⟩
      omega
    obtain ⟨a, b, c, hab, hac, hbc, her⟩ := Finset.card_eq_three.mp
      (by rw [Finset.card_erase_of_mem hh, hH4] : (H.erase h).card = 3)
    have haE : a ∈ H.erase h := by rw [her]; simp
    have hbE : b ∈ H.erase h := by rw [her]; simp
    have hcE : c ∈ H.erase h := by rw [her]; simp
    have haH : a ∈ H := Finset.mem_of_mem_erase haE
    have hbH : b ∈ H := Finset.mem_of_mem_erase hbE
    have hcH : c ∈ H := Finset.mem_of_mem_erase hcE
    have hah : a ≠ h := (Finset.mem_erase.mp haE).1
    have hbh : b ≠ h := (Finset.mem_erase.mp hbE).1
    have hch : c ≠ h := (Finset.mem_erase.mp hcE).1
    by_cases h1 : L.Adj a b
    · by_cases h2 : L.Adj a c
      · by_cases h3 : L.Adj b c
        · exact htf {a, b, c} (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c, h1, h2, h3, rfl⟩)
        · have hle := hHind {h, b, c} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
            (fun x hx y hy => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
              all_goals first | exact L.loopless.irrefl _ | exact hdeg0 _ ‹_› | exact fun hd => hdeg0 _ ‹_› hd.symm
                              | exact h3 | exact fun hd => h3 hd.symm)
          rw [Finset.card_insert_of_notMem (by simp [hbh.symm, hch.symm]), Finset.card_pair hbc] at hle; omega
      · have hle := hHind {h, a, c} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
          (fun x hx y hy => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            all_goals first | exact L.loopless.irrefl _ | exact hdeg0 _ ‹_› | exact fun hd => hdeg0 _ ‹_› hd.symm
                            | exact h2 | exact fun hd => h2 hd.symm)
        rw [Finset.card_insert_of_notMem (by simp [hah.symm, hch.symm]), Finset.card_pair hac] at hle; omega
    · have hle := hHind {h, a, b} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
        (fun x hx y hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          all_goals first | exact L.loopless.irrefl _ | exact hdeg0 _ ‹_› | exact fun hd => hdeg0 _ ‹_› hd.symm
                          | exact h1 | exact fun hd => h1 hd.symm)
      rw [Finset.card_insert_of_notMem (by simp [hah.symm, hbh.symm]), Finset.card_pair hab] at hle; omega
  have hHdeg2 : ∀ h ∈ H, (H.filter (L.Adj h)).card ≤ 2 := fun h hh =>
    hHind (H.filter (L.Adj h)) (Finset.filter_subset _ _) fun a ha b hb hab =>
      htf {h, a, b} (SimpleGraph.is3Clique_iff.mpr ⟨h, a, b,
        (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, hab, rfl⟩)
  -- Also no two non-adjacent `p, q ∈ H` can both avoid `{x₁, x₂}` (else `{x₁, x₂, p, q}` is a 4-IS!).
  have hmiss_adj : ∀ p ∈ H, ∀ q ∈ H, p ≠ q → ¬ L.Adj p q →
      L.Adj x₁ p ∨ L.Adj x₂ p ∨ L.Adj x₁ q ∨ L.Adj x₂ q := by
    intro p hp q hq hpq hnpq
    by_contra hall; push Not at hall
    obtain ⟨h1p, h2p, h1q, h2q⟩ := hall
    have hp1 : p ≠ x₁ := fun h => (Finset.mem_sdiff.mp hp).2 (by simp [h])
    have hp2 : p ≠ x₂ := fun h => (Finset.mem_sdiff.mp hp).2 (by simp [h])
    have hq1 : q ≠ x₁ := fun h => (Finset.mem_sdiff.mp hq).2 (by simp [h])
    have hq2 : q ≠ x₂ := fun h => (Finset.mem_sdiff.mp hq).2 (by simp [h])
    have hind4 : ∀ a ∈ ({x₁, x₂, p, q} : Finset W), ∀ b ∈ ({x₁, x₂, p, q} : Finset W), ¬ L.Adj a b := by
      intro a ha b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      all_goals first | exact L.loopless.irrefl _ | exact hnx12 | exact fun h => hnx12 h.symm
                      | exact h1p | exact fun h => h1p h.symm | exact h2p | exact fun h => h2p h.symm
                      | exact h1q | exact fun h => h1q h.symm | exact h2q | exact fun h => h2q h.symm
                      | exact hnpq | exact fun h => hnpq h.symm
    have hc4 : ({x₁, x₂, p, q} : Finset W).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hx12, hp1.symm, hq1.symm]),
        Finset.card_insert_of_notMem (by simp [hp2.symm, hq2.symm]), Finset.card_pair hpq]
    have hle := card_le_indepNum hind4
    omega
  obtain ⟨h₀, h₁, h₂, h₃, h01, h02, h03, h12, h13, h23, hHeq, ha01, ha23, hna02, hna13⟩ :=
    four_vert_tf_matching_decomp L htf H hH4 hHdeg1 hHdeg2
  have hmemH : h₀ ∈ H ∧ h₁ ∈ H ∧ h₂ ∈ H ∧ h₃ ∈ H := by
    rw [hHeq]; exact ⟨by simp, by simp, by simp, by simp⟩
  have hdisj_H : ∀ h ∈ H, h ≠ v ∧ h ≠ x₁ ∧ h ≠ x₂ := fun h hh => by
    have hn := (Finset.mem_sdiff.mp hh).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; exact hn
  -- Config 1 helper: given any relabeling `(p, q)` of `(x₁, x₂)` and `(a₀, a₁, a₂, a₃)` of `H` with
  -- `a₀ ~ a₁`, `a₂ ~ a₃`, `a₀ ≁ a₂`, `p ~ a₀`, `q ≁ a₀`, `q ≁ a₂`: `M = {s(v, q), s(p, a₀), s(a₂, a₃)}` & `I = {v, q, a₀, a₂}` wins!
  have hcfg1 : ∀ (p q a₀ a₁ a₂ a₃ : W),
      L.Adj v p → L.Adj v q → p ≠ q →
      a₀ ∈ H → a₁ ∈ H → a₂ ∈ H → a₃ ∈ H →
      a₀ ≠ a₁ → a₀ ≠ a₂ → a₀ ≠ a₃ → a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
      L.Adj a₂ a₃ → ¬ L.Adj a₀ a₂ →
      L.Adj p a₀ → ¬ L.Adj q a₀ → ¬ L.Adj q a₂ →
      HasLinkMatchingCover L := by
    intro p q a₀ a₁ a₂ a₃ hvp hvq hpq ha0H ha1H ha2H ha3H _ ha02 _ _ _ ha23_ne ha23A hna02' hpa0 hnq0 hnq2
    have hvq_ne : v ≠ q := L.ne_of_adj hvq
    have hd0 : ∀ h ∈ H, h ≠ v ∧ h ≠ p ∧ h ≠ q := fun h hh => by
      have h3 := hdisj_H h hh
      have hp_in : p ∈ ({x₁, x₂} : Finset W) := hNv ▸ (SimpleGraph.mem_neighborFinset L v p).mpr hvp
      have hq_in : q ∈ ({x₁, x₂} : Finset W) := hNv ▸ (SimpleGraph.mem_neighborFinset L v q).mpr hvq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in hq_in
      refine ⟨h3.1, ?_, ?_⟩
      · rcases hp_in with rfl | rfl <;> [exact h3.2.1; exact h3.2.2]
      · rcases hq_in with rfl | rfl <;> [exact h3.2.1; exact h3.2.2]
    have h0 := hd0 a₀ ha0H; have h2 := hd0 a₂ ha2H; have h3 := hd0 a₃ ha3H
    have ⟨hM, hMc⟩ := isMatching_three hvq hpa0 ha23A
      (by simp [Finset.disjoint_left, L.ne_of_adj hvp, hpq.symm, h0.1.symm, h0.2.2.symm])
      (by simp [Finset.disjoint_left, h2.1.symm, h2.2.2.symm, h3.1.symm, h3.2.2.symm])
      (by simp [Finset.disjoint_left, h2.2.1.symm, h3.2.1.symm, ha02, ‹a₀ ≠ a₃›])
    have hIc : ({v, q, a₀, a₂} : Finset W).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hvq_ne, h0.1.symm, h2.1.symm]),
        Finset.card_insert_of_notMem (by simp [h0.2.2.symm, h2.2.2.symm]), Finset.card_pair ha02]
    refine hasLinkMatchingCover_of_matching_indep_cover L {s(v, q), s(p, a₀), s(a₂, a₃)} {v, q, a₀, a₂}
      hM (Finset.insert_nonempty _ _) (by rw [hcard, hIc, hMc]) ?_
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | exact (L.loopless.irrefl _ hxy).elim
      | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
      | exact (hvnH _ ‹_› hxy).elim | exact (hvnH _ ‹_› hxy.symm).elim
      | exact (hnq0 hxy).elim | exact (hnq0 hxy.symm).elim
      | exact (hnq2 hxy).elim | exact (hnq2 hxy.symm).elim
      | exact (hna02' hxy).elim | exact (hna02' hxy.symm).elim
  -- Config 2 helper: given `(p, q)` with `{p, q} = {x₁, x₂}`, `q ~ h₃, h₃ ≁ h₀, h₃ ≁ h₁` ⇒ `M = {s(v, p), s(h₀, h₁), s(q, h₃)}` & `I = {v, h₀, h₁, h₃}` wins!
  have hcfg2 : ∀ (p q : W), L.Adj v p → L.Adj v q → p ≠ q →
      L.Adj q h₃ → ¬ L.Adj h₃ h₀ → ¬ L.Adj h₃ h₁ → HasLinkMatchingCover L := by
    intro p q hvp hvq hpq hqh3 hnh30 hnh31
    have hh0 := hmemH.1; have hh1 := hmemH.2.1; have hh3 := hmemH.2.2.2
    have hd_pq : ∀ h ∈ H, h ≠ v ∧ h ≠ p ∧ h ≠ q := fun h hh => by
      have h3 := hdisj_H h hh
      have hp_in : p ∈ ({x₁, x₂} : Finset W) := hNv ▸ (SimpleGraph.mem_neighborFinset L v p).mpr hvp
      have hq_in : q ∈ ({x₁, x₂} : Finset W) := hNv ▸ (SimpleGraph.mem_neighborFinset L v q).mpr hvq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in hq_in
      refine ⟨h3.1, ?_, ?_⟩
      · rcases hp_in with rfl | rfl <;> [exact h3.2.1; exact h3.2.2]
      · rcases hq_in with rfl | rfl <;> [exact h3.2.1; exact h3.2.2]
    have d0 := hd_pq h₀ hh0; have d1 := hd_pq h₁ hh1; have d3 := hd_pq h₃ hh3
    have ⟨hM, hMc⟩ := isMatching_three hvp ha01 hqh3
      (by simp [Finset.disjoint_left, d0.1.symm, d0.2.1.symm, d1.1.symm, d1.2.1.symm])
      (by simp [Finset.disjoint_left, L.ne_of_adj hvq, hpq, d3.1.symm, d3.2.1.symm])
      (by simp [Finset.disjoint_left, d0.2.2, d1.2.2, h03, h13])
    have hIc : ({v, h₀, h₁, h₃} : Finset W).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [d0.1.symm, d1.1.symm, d3.1.symm]),
        Finset.card_insert_of_notMem (by simp [h01, h03]), Finset.card_pair h13]
    refine hasLinkMatchingCover_of_matching_indep_cover L {s(v, p), s(h₀, h₁), s(q, h₃)} {v, h₀, h₁, h₃}
      hM (Finset.insert_nonempty _ _) (by rw [hcard, hIc, hMc]) ?_
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy] at hxy ⊢
    all_goals first
      | exact (L.loopless.irrefl _ hxy).elim
      | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
      | exact (hvnH h₀ hh0 hxy).elim | exact (hvnH h₀ hh0 hxy.symm).elim
      | exact (hvnH h₁ hh1 hxy).elim | exact (hvnH h₁ hh1 hxy.symm).elim
      | exact (hvnH h₃ hh3 hxy).elim | exact (hvnH h₃ hh3 hxy.symm).elim
      | exact (hnh30 hxy).elim | exact (hnh30 hxy.symm).elim
      | exact (hnh31 hxy).elim | exact (hnh31 hxy.symm).elim
  -- Now finish by checking the 8 boolean adjacencies of `x₁, x₂` to `{h₀, h₁, h₂, h₃}`!
  have hnt : ∀ a b c : W, L.Adj a b → L.Adj a c → ¬ L.Adj b c := fun a b c h1 h2 h3 =>
    htf {a, b, c} (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c, h1, h2, h3, rfl⟩)
  -- Try all 8 orientations of Config 1; if all 8 fail, deduce Config 2!
  by_cases c1 : L.Adj x₁ h₀ ∧ ¬ L.Adj x₂ h₀ ∧ ¬ L.Adj x₂ h₂
  · exact hcfg1 x₁ x₂ h₀ h₁ h₂ h₃ hvx1 hvx2 hx12 hmemH.1 hmemH.2.1 hmemH.2.2.1 hmemH.2.2.2
      h01 h02 h03 h12 h13 h23 ha23 hna02 c1.1 c1.2.1 c1.2.2
  by_cases c2 : L.Adj x₁ h₂ ∧ ¬ L.Adj x₂ h₂ ∧ ¬ L.Adj x₂ h₀
  · exact hcfg1 x₁ x₂ h₂ h₃ h₀ h₁ hvx1 hvx2 hx12 hmemH.2.2.1 hmemH.2.2.2 hmemH.1 hmemH.2.1
      h23 h02.symm h12.symm h03.symm h13.symm h01 ha01 (fun h => hna02 h.symm) c2.1 c2.2.1 c2.2.2
  by_cases c3 : L.Adj x₁ h₁ ∧ ¬ L.Adj x₂ h₁ ∧ ¬ L.Adj x₂ h₃
  · exact hcfg1 x₁ x₂ h₁ h₀ h₃ h₂ hvx1 hvx2 hx12 hmemH.2.1 hmemH.1 hmemH.2.2.2 hmemH.2.2.1
      h01.symm h13 h12 h03 h02 h23.symm ha23.symm hna13 c3.1 c3.2.1 c3.2.2
  by_cases c4 : L.Adj x₁ h₃ ∧ ¬ L.Adj x₂ h₃ ∧ ¬ L.Adj x₂ h₁
  · exact hcfg1 x₁ x₂ h₃ h₂ h₁ h₀ hvx1 hvx2 hx12 hmemH.2.2.2 hmemH.2.2.1 hmemH.2.1 hmemH.1
      h23.symm h13.symm h03.symm h12.symm h02.symm h01.symm ha01.symm (fun h => hna13 h.symm) c4.1 c4.2.1 c4.2.2
  by_cases c5 : L.Adj x₂ h₀ ∧ ¬ L.Adj x₁ h₀ ∧ ¬ L.Adj x₁ h₂
  · exact hcfg1 x₂ x₁ h₀ h₁ h₂ h₃ hvx2 hvx1 hx12.symm hmemH.1 hmemH.2.1 hmemH.2.2.1 hmemH.2.2.2
      h01 h02 h03 h12 h13 h23 ha23 hna02 c5.1 c5.2.1 c5.2.2
  by_cases c6 : L.Adj x₂ h₂ ∧ ¬ L.Adj x₁ h₂ ∧ ¬ L.Adj x₁ h₀
  · exact hcfg1 x₂ x₁ h₂ h₃ h₀ h₁ hvx2 hvx1 hx12.symm hmemH.2.2.1 hmemH.2.2.2 hmemH.1 hmemH.2.1
      h23 h02.symm h12.symm h03.symm h13.symm h01 ha01 (fun h => hna02 h.symm) c6.1 c6.2.1 c6.2.2
  by_cases c7 : L.Adj x₂ h₁ ∧ ¬ L.Adj x₁ h₁ ∧ ¬ L.Adj x₁ h₃
  · exact hcfg1 x₂ x₁ h₁ h₀ h₃ h₂ hvx2 hvx1 hx12.symm hmemH.2.1 hmemH.1 hmemH.2.2.2 hmemH.2.2.1
      h01.symm h13 h12 h03 h02 h23.symm ha23.symm hna13 c7.1 c7.2.1 c7.2.2
  by_cases c8 : L.Adj x₂ h₃ ∧ ¬ L.Adj x₁ h₃ ∧ ¬ L.Adj x₁ h₁
  · exact hcfg1 x₂ x₁ h₃ h₂ h₁ h₀ hvx2 hvx1 hx12.symm hmemH.2.2.2 hmemH.2.2.1 hmemH.2.1 hmemH.1
      h23.symm h13.symm h03.symm h12.symm h02.symm h01.symm ha01.symm (fun h => hna13 h.symm) c8.1 c8.2.1 c8.2.2
  -- All 8 Config 1 orientations failed! By `hmiss_adj` on `{h₀, h₂}` and `{h₁, h₃}`, plus `htf`:
  have hm02 := hmiss_adj h₀ hmemH.1 h₂ hmemH.2.2.1 h02 hna02
  have hm13 := hmiss_adj h₁ hmemH.2.1 h₃ hmemH.2.2.2 h13 hna13
  have h1_01 : ¬ (L.Adj x₁ h₀ ∧ L.Adj x₁ h₁) := fun ⟨a, b⟩ => hnt x₁ h₀ h₁ a b ha01
  have h1_23 : ¬ (L.Adj x₁ h₂ ∧ L.Adj x₁ h₃) := fun ⟨a, b⟩ => hnt x₁ h₂ h₃ a b ha23
  have h2_01 : ¬ (L.Adj x₂ h₀ ∧ L.Adj x₂ h₁) := fun ⟨a, b⟩ => hnt x₂ h₀ h₁ a b ha01
  have h2_23 : ¬ (L.Adj x₂ h₂ ∧ L.Adj x₂ h₃) := fun ⟨a, b⟩ => hnt x₂ h₂ h₃ a b ha23
  -- From `c1..c8`, `hm02`, `hm13`, and `h1_01..h2_23`: either `x₁` hits `{h₀, h₃}`, `x₂` hits `{h₀, h₃}`,
  -- or BOTH `x₁` and `x₂` hit `{h₁, h₂}`!
  by_cases h103 : L.Adj x₁ h₀ ∧ L.Adj x₁ h₃
  · exact hcfg2 x₂ x₁ hvx2 hvx1 hx12.symm h103.2 (fun h => hnt x₁ h₀ h₃ h103.1 h103.2 h.symm) (fun h => hna13 h.symm)
  by_cases h203 : L.Adj x₂ h₀ ∧ L.Adj x₂ h₃
  · exact hcfg2 x₁ x₂ hvx1 hvx2 hx12 h203.2 (fun h => hnt x₂ h₀ h₃ h203.1 h203.2 h.symm) (fun h => hna13 h.symm)
  have h10_no : ¬ L.Adj x₁ h₀ := fun h10 => by
    have h11 : ¬ L.Adj x₁ h₁ := fun h => h1_01 ⟨h10, h⟩
    have h13' : ¬ L.Adj x₁ h₃ := fun h => h103 ⟨h10, h⟩
    have h2_02 : L.Adj x₂ h₀ ∨ L.Adj x₂ h₂ := by
      by_contra hno; push Not at hno; exact c1 ⟨h10, hno.1, hno.2⟩
    rcases h2_02 with h20 | h22
    · have h21 : ¬ L.Adj x₂ h₁ := fun h => h2_01 ⟨h20, h⟩
      have h23' : ¬ L.Adj x₂ h₃ := fun h => h203 ⟨h20, h⟩
      rcases hm13 with h | h | h | h <;> contradiction
    · have h23' : ¬ L.Adj x₂ h₃ := fun h => h2_23 ⟨h22, h⟩
      have h21 : L.Adj x₂ h₁ := by rcases hm13 with h | h | h | h; exact (h11 h).elim; exact h; exact (h13' h).elim; exact (h23' h).elim
      exact c7 ⟨h21, h11, h13'⟩
  have h20_no : ¬ L.Adj x₂ h₀ := fun h20 => by
    have h21 : ¬ L.Adj x₂ h₁ := fun h => h2_01 ⟨h20, h⟩
    have h23' : ¬ L.Adj x₂ h₃ := fun h => h203 ⟨h20, h⟩
    have h1_02 : L.Adj x₁ h₀ ∨ L.Adj x₁ h₂ := by
      by_contra hno; push Not at hno; exact c5 ⟨h20, hno.1, hno.2⟩
    rcases h1_02 with h10 | h12'
    · exact h10_no h10
    · have h13' : ¬ L.Adj x₁ h₃ := fun h => h1_23 ⟨h12', h⟩
      have h11 : L.Adj x₁ h₁ := by rcases hm13 with h | h | h | h; exact h; exact (h21 h).elim; exact (h13' h).elim; exact (h23' h).elim
      exact c3 ⟨h11, h21, h23'⟩
  have h12_and_22 : L.Adj x₁ h₂ ∧ L.Adj x₂ h₂ := by
    have h2 : L.Adj x₁ h₂ ∨ L.Adj x₂ h₂ := by rcases hm02 with h | h | h | h; exact (h10_no h).elim; exact (h20_no h).elim; exact Or.inl h; exact Or.inr h
    rcases h2 with h12' | h22'
    · exact ⟨h12', by by_contra h; exact c2 ⟨h12', h, h20_no⟩⟩
    · exact ⟨by by_contra h; exact c6 ⟨h22', h, h10_no⟩, h22'⟩
  have h13_no : ¬ L.Adj x₁ h₃ := fun h => h1_23 ⟨h12_and_22.1, h⟩
  have h23_no : ¬ L.Adj x₂ h₃ := fun h => h2_23 ⟨h12_and_22.2, h⟩
  have h11 : L.Adj x₁ h₁ := by
    have h1 : L.Adj x₁ h₁ ∨ L.Adj x₂ h₁ := by rcases hm13 with h | h | h | h; exact Or.inl h; exact Or.inr h; exact (h13_no h).elim; exact (h23_no h).elim
    rcases h1 with h | h; exact h; by_contra hn; exact c7 ⟨h, hn, h13_no⟩
  have h12' := h12_and_22.1
  have h22' := h12_and_22.2
  -- Symmetric Config 2 with `h₀ ↔ h₁` and `h₂ ↔ h₃`: `M = {s(v, x₁), s(h₁, h₀), s(x₂, h₂)}` & `I = {v, h₁, h₀, h₂}`!
  have hnh21 : ¬ L.Adj h₂ h₁ := fun h => hnt x₁ h₁ h₂ h11 h12' h.symm
  have hh0 := hmemH.1; have hh1 := hmemH.2.1; have hh2 := hmemH.2.2.1
  have d0 := hdisj_H h₀ hh0; have d1 := hdisj_H h₁ hh1; have d2 := hdisj_H h₂ hh2
  have ⟨hM, hMc⟩ := isMatching_three hvx1 ha01.symm h22'
    (by simp [Finset.disjoint_left, d1.1.symm, d1.2.1.symm, d0.1.symm, d0.2.1.symm])
    (by simp [Finset.disjoint_left, hvx2_ne, hx12, d2.1.symm, d2.2.1.symm])
    (by simp [Finset.disjoint_left, d1.2.2, d0.2.2, h12, h02])
  have hIc : ({v, h₁, h₀, h₂} : Finset W).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [d1.1.symm, d0.1.symm, d2.1.symm]),
      Finset.card_insert_of_notMem (by simp [h01.symm, h12]), Finset.card_pair h02]
  refine hasLinkMatchingCover_of_matching_indep_cover L {s(v, x₁), s(h₁, h₀), s(x₂, h₂)} {v, h₁, h₀, h₂}
    hM (Finset.insert_nonempty _ _) (by rw [hcard, hIc, hMc]) ?_
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy] at hxy ⊢
  all_goals first
    | exact (L.loopless.irrefl _ hxy).elim
    | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
    | exact (hvnH h₀ hh0 hxy).elim | exact (hvnH h₀ hh0 hxy.symm).elim
    | exact (hvnH h₁ hh1 hxy).elim | exact (hvnH h₁ hh1 hxy.symm).elim
    | exact (hvnH h₂ hh2 hxy).elim | exact (hvnH h₂ hh2 hxy.symm).elim
    | exact (hnh21 hxy).elim | exact (hnh21 hxy.symm).elim
    | exact (hna02 hxy).elim | exact (hna02 hxy.symm).elim

/-- `|W| = 7` triangle-free with `δ(L) ≥ 2` satisfies `HasLinkMatchingCover L`. -/
lemma triangleFree_card_seven_hasLinkMatchingCover {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hcard : Fintype.card W = 7) (htf : L.CliqueFree 3)
    (hdeg : ∀ v : W, 2 ≤ L.degree v) :
    HasLinkMatchingCover L := by
  have hne : L.edgeFinset.Nonempty := by
    obtain ⟨v⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (show 0 < (L.neighborFinset v).card by rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg v; omega)
    exact ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset L v w).mp hw)⟩
  have halpha3 : 3 ≤ indepNum L := ramsey_three_three L htf (by omega)
  by_cases ha3 : indepNum L = 3
  · exact triangleFree_card_seven_alpha_three_hasLinkMatchingCover L hcard htf hdeg ha3
  · -- `4 ≤ indepNum L`: show `3 ≤ matchingNumber L` or `L` bipartite!
    by_cases hnu : 3 ≤ matchingNumber L
    · exact hasLinkMatchingCover_of_card_le_indep_add_matching L hne (by omega)
    · obtain ⟨U, hTB⟩ := tutte_berge_formula L
      obtain ⟨hodd, hsum, hIso_c, hIso_nbr, _⟩ := tutte_berge_singletons_and_odd3 L U
      have hUle2 : U.card ≤ 2 := by omega
      interval_cases hUc : U.card
      · have hU0 : U = ∅ := Finset.card_eq_zero.mp hUc
        subst hU0
        have hS1_0 : ((Finset.univ \ (∅ : Finset W)).filter fun v => ∀ w : W, L.Adj v w → w ∈ (∅ : Finset W)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _ hall
          obtain ⟨w, hw⟩ := Finset.card_pos.mp
            (show 0 < (L.neighborFinset v).card by rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg v; omega)
          exact Finset.notMem_empty w (hall w ((SimpleGraph.mem_neighborFinset L v w).mp hw))
        omega
      · have hS1_0 := deleteVerts_S1_zero_of_card_one L hdeg hUc
        omega
      · -- `U.card = 2`: all 5 vertices outside `U` are singletons ⇒ `L` is bipartite!
        let Iso : Finset W := (Finset.univ \ U).filter fun v => ∀ w : W, L.Adj v w → w ∈ U
        have hIso_c' : Iso.card = ((Finset.univ \ U).filter fun v => ∀ w : W, L.Adj v w → w ∈ U).card := rfl
        have hIso5 : Iso.card = 5 := by omega
        have hIso_eq : Iso = Finset.univ \ U :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hcard, hUc, hIso5])
        obtain ⟨u₁, u₂, hu12, hUeq⟩ := Finset.card_eq_two.mp hUc
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < Iso.card)
        have hNz : L.neighborFinset z = {u₁, u₂} := by
          refine Finset.eq_of_subset_of_card_le (fun w hw => hUeq ▸ hIso_nbr z hz w ((SimpleGraph.mem_neighborFinset L z w).mp hw)) ?_
          rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hu12]; exact hdeg z
        have hnu12 : ¬ L.Adj u₁ u₂ := fun hadj =>
          htf {z, u₁, u₂} (SimpleGraph.is3Clique_iff.mpr ⟨z, u₁, u₂,
            (SimpleGraph.mem_neighborFinset L z u₁).mp (hNz ▸ by simp),
            (SimpleGraph.mem_neighborFinset L z u₂).mp (hNz ▸ by simp), hadj, rfl⟩)
        refine bipartite_hasLinkMatchingCover L hne (fun x => decide (x ∈ U)) fun x y hxy heq => ?_
        have hiff : (x ∈ U) ↔ (y ∈ U) := by simpa using heq
        by_cases hxU : x ∈ U
        · have hyU : y ∈ U := hiff.mp hxU
          rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hxU hyU
          rcases hxU with rfl | rfl <;> rcases hyU with rfl | rfl
          · exact L.loopless.irrefl _ hxy
          · exact hnu12 hxy
          · exact hnu12 hxy.symm
          · exact L.loopless.irrefl _ hxy
        · have hyU : y ∉ U := fun h => hxU (hiff.mpr h)
          have hxIso : x ∈ Iso := by rw [hIso_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩
          exact hyU (hIso_nbr x hxIso y hxy)

/-- Analytic 3-regular `n = 8, α = 3` triangle-free link lemma (Wagner Möbius 8-ladder `M₈`). -/
private lemma triangleFree_threeReg_card_eight_alpha_three_hasLinkMatchingCover {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hcard : Fintype.card W = 8) (htf : L.CliqueFree 3)
    (hreg : ∀ v : W, L.degree v = 3) (halpha : indepNum L = 3) :
    HasLinkMatchingCover L := by
  obtain ⟨v⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, hNv⟩ := Finset.card_eq_three.mp
    (show (L.neighborFinset v).card = 3 by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v])
  have hvx1 : L.Adj v x₁ := (SimpleGraph.mem_neighborFinset L v x₁).mp (hNv ▸ by simp)
  have hvx2 : L.Adj v x₂ := (SimpleGraph.mem_neighborFinset L v x₂).mp (hNv ▸ by simp)
  have hvx3 : L.Adj v x₃ := (SimpleGraph.mem_neighborFinset L v x₃).mp (hNv ▸ by simp)
  have hX_ind : ∀ a ∈ ({x₁, x₂, x₃} : Finset W), ∀ b ∈ ({x₁, x₂, x₃} : Finset W), ¬ L.Adj a b := fun a ha b hb hab =>
    htf {v, a, b} (SimpleGraph.is3Clique_iff.mpr ⟨v, a, b,
      (SimpleGraph.mem_neighborFinset L v a).mp (hNv ▸ ha),
      (SimpleGraph.mem_neighborFinset L v b).mp (hNv ▸ hb), hab, rfl⟩)
  let H : Finset W := Finset.univ \ {v, x₁, x₂, x₃}
  have hH4 : H.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_insert_of_notMem (by simp [L.ne_of_adj hvx1, L.ne_of_adj hvx2, L.ne_of_adj hvx3]),
      Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23]
  have hvnH : ∀ h ∈ H, ¬ L.Adj v h := fun h hh hadj => by
    have hm : h ∈ ({x₁, x₂, x₃} : Finset W) := hNv ▸ (SimpleGraph.mem_neighborFinset L v h).mpr hadj
    exact (Finset.mem_sdiff.mp hh).2 (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
  have hX_degH : ∀ x ∈ ({x₁, x₂, x₃} : Finset W), (H.filter (L.Adj x)).card = 2 := by
    intro x hx
    have hvx : L.Adj x v := ((SimpleGraph.mem_neighborFinset L v x).mp (hNv ▸ hx)).symm
    have heq : H.filter (L.Adj x) = (L.neighborFinset x).erase v := by
      ext w
      simp only [H, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨⟨hwv, _⟩, hxw⟩; exact ⟨hwv, hxw⟩
      · rintro ⟨hwv, hxw⟩
        refine ⟨⟨hwv, ?_, ?_, ?_⟩, hxw⟩
        · intro h; exact hX_ind x hx x₁ (by simp) (h ▸ hxw)
        · intro h; exact hX_ind x hx x₂ (by simp) (h ▸ hxw)
        · intro h; exact hX_ind x hx x₃ (by simp) (h ▸ hxw)
    rw [heq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset L x v).mpr hvx),
      SimpleGraph.card_neighborFinset_eq_degree, hreg x]
  have hsum_degH : ∑ h ∈ H, (H.filter (L.Adj h)).card = 6 := by
    have hcut : ∑ h ∈ H, (({x₁, x₂, x₃} : Finset W).filter (L.Adj h)).card = 6 := by
      calc ∑ h ∈ H, (({x₁, x₂, x₃} : Finset W).filter (L.Adj h)).card
          = ∑ h ∈ H, ∑ x ∈ ({x₁, x₂, x₃} : Finset W), if L.Adj h x then 1 else 0 := by
              refine Finset.sum_congr rfl fun h _ => Finset.card_filter _ _
        _ = ∑ x ∈ ({x₁, x₂, x₃} : Finset W), ∑ h ∈ H, if L.Adj x h then 1 else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => by
                simp [L.adj_comm]
        _ = ∑ x ∈ ({x₁, x₂, x₃} : Finset W), (H.filter (L.Adj x)).card := by
              refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
        _ = ∑ _x ∈ ({x₁, x₂, x₃} : Finset W), 2 := Finset.sum_congr rfl fun x hx => hX_degH x hx
        _ = 6 := by rw [Finset.sum_const, Finset.card_insert_of_notMem (by simp [hx12, hx13]),
              Finset.card_pair hx23]; rfl
    have hsplit : ∀ h ∈ H, (H.filter (L.Adj h)).card + (({x₁, x₂, x₃} : Finset W).filter (L.Adj h)).card = 3 := by
      intro h hh
      have hdisj : Disjoint (H.filter (L.Adj h)) (({x₁, x₂, x₃} : Finset W).filter (L.Adj h)) :=
        Finset.disjoint_left.mpr fun w h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2
          (by simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢; have := (Finset.mem_filter.mp h2).1; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto)
      have hunion : H.filter (L.Adj h) ∪ ({x₁, x₂, x₃} : Finset W).filter (L.Adj h) = L.neighborFinset h := by
        ext w; simp only [H, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          true_and, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
        · intro hadj
          by_cases hw : w = x₁ ∨ w = x₂ ∨ w = x₃
          · exact Or.inr ⟨hw, hadj⟩
          · refine Or.inl ⟨?_, hadj⟩
            rintro (rfl | h'); exact hvnH h hh hadj.symm; exact hw h'
      rw [← Finset.card_union_of_disjoint hdisj, hunion, SimpleGraph.card_neighborFinset_eq_degree, hreg h]
    have h12 : (∑ h ∈ H, (H.filter (L.Adj h)).card) + ∑ h ∈ H, (({x₁, x₂, x₃} : Finset W).filter (L.Adj h)).card = 12 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ h ∈ H, ((H.filter (L.Adj h)).card + (({x₁, x₂, x₃} : Finset W).filter (L.Adj h)).card)
          = ∑ _h ∈ H, 3 := Finset.sum_congr rfl hsplit
        _ = 12 := by rw [Finset.sum_const, hH4]; rfl
    omega
  have hHind : ∀ I ⊆ H, (∀ a ∈ I, ∀ b ∈ I, ¬ L.Adj a b) → I.card ≤ 2 := by
    intro I hIH hI
    have hvnot : v ∉ I := fun hm => (Finset.mem_sdiff.mp (hIH hm)).2 (by simp)
    have hI' : ∀ a ∈ insert v I, ∀ b ∈ insert v I, ¬ L.Adj a b := fun a ha b hb => by
      rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact L.loopless.irrefl _
      · exact hvnH b (hIH hb')
      · exact fun h => hvnH a (hIH ha') h.symm
      · exact hI a ha' b hb'
    have hle := card_le_indepNum hI'
    rw [Finset.card_insert_of_notMem hvnot, halpha] at hle; omega
  have hHdeg2 : ∀ h ∈ H, (H.filter (L.Adj h)).card ≤ 2 := fun h hh =>
    hHind (H.filter (L.Adj h)) (Finset.filter_subset _ _) fun a ha b hb hab =>
      htf {h, a, b} (SimpleGraph.is3Clique_iff.mpr ⟨h, a, b,
        (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, hab, rfl⟩)
  have hHdeg1 : ∀ h ∈ H, 1 ≤ (H.filter (L.Adj h)).card := by
    intro h hh; by_contra h0
    have h0' : (H.filter (L.Adj h)).card = 0 := by omega
    have hsum_er : ∑ u ∈ H.erase h, (H.filter (L.Adj u)).card = 6 := by
      have := Finset.add_sum_erase H (fun u => (H.filter (L.Adj u)).card) hh; omega
    have hall2 : ∀ u ∈ H.erase h, (H.filter (L.Adj u)).card = 2 := by
      intro u hu; by_contra hne2
      have hlt2 : (H.filter (L.Adj u)).card ≤ 1 := by have := hHdeg2 u (Finset.mem_of_mem_erase hu); omega
      have hrest : ∑ w ∈ (H.erase h).erase u, (H.filter (L.Adj w)).card ≤ 4 :=
        calc ∑ w ∈ (H.erase h).erase u, (H.filter (L.Adj w)).card
            ≤ ∑ _w ∈ (H.erase h).erase u, 2 := Finset.sum_le_sum fun w hw => hHdeg2 w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
          _ = 4 := by rw [Finset.sum_const, Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hh, hH4]; rfl
      have := Finset.add_sum_erase (H.erase h) (fun w => (H.filter (L.Adj w)).card) hu
      omega
    obtain ⟨a, b, c, hab, hac, hbc, her⟩ := Finset.card_eq_three.mp
      (by rw [Finset.card_erase_of_mem hh, hH4] : (H.erase h).card = 3)
    have hnah : ∀ u ∈ H, ¬ L.Adj h u := fun u hu hadj => by
      have := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hadj⟩⟩; omega
    have haE : a ∈ H.erase h := by rw [her]; simp
    have hbE : b ∈ H.erase h := by rw [her]; simp
    have hsub_a : H.filter (L.Adj a) ⊆ {b, c} := fun w hw => by
      obtain ⟨hwH, haw⟩ := Finset.mem_filter.mp hw
      have hwh : w ≠ h := fun e => hnah a (Finset.mem_of_mem_erase haE) (e ▸ haw.symm)
      have hwa : w ≠ a := (L.ne_of_adj haw).symm
      have hm : w ∈ ({a, b, c} : Finset W) := her ▸ Finset.mem_erase.mpr ⟨hwh, hwH⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
    have hsub_b : H.filter (L.Adj b) ⊆ {a, c} := fun w hw => by
      obtain ⟨hwH, hbw⟩ := Finset.mem_filter.mp hw
      have hwh : w ≠ h := fun e => hnah b (Finset.mem_of_mem_erase hbE) (e ▸ hbw.symm)
      have hwb : w ≠ b := (L.ne_of_adj hbw).symm
      have hm : w ∈ ({a, b, c} : Finset W) := her ▸ Finset.mem_erase.mpr ⟨hwh, hwH⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
    have ha_eq : H.filter (L.Adj a) = {b, c} :=
      Finset.eq_of_subset_of_card_le hsub_a (by rw [Finset.card_pair hbc, hall2 a haE])
    have hb_eq : H.filter (L.Adj b) = {a, c} :=
      Finset.eq_of_subset_of_card_le hsub_b (by rw [Finset.card_pair hac, hall2 b hbE])
    exact htf {a, b, c} (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c,
      (Finset.mem_filter.mp (show b ∈ H.filter (L.Adj a) by rw [ha_eq]; simp)).2,
      (Finset.mem_filter.mp (show c ∈ H.filter (L.Adj a) by rw [ha_eq]; simp)).2,
      (Finset.mem_filter.mp (show c ∈ H.filter (L.Adj b) by rw [hb_eq]; simp)).2, rfl⟩)
  obtain ⟨h₀, h₁, h₂, h₃, h01, h02, h03, h12, h13, h23, hHeq, ha01, ha23, hna02, hna13⟩ :=
    four_vert_tf_matching_decomp L htf H hH4 hHdeg1 hHdeg2
  have hdeg_sum_4 : (H.filter (L.Adj h₀)).card + (H.filter (L.Adj h₁)).card +
      (H.filter (L.Adj h₂)).card + (H.filter (L.Adj h₃)).card = 6 := by
    have hs : ∑ h ∈ ({h₀, h₁, h₂, h₃} : Finset W), (H.filter (L.Adj h)).card = 6 := by
      have htmp := Finset.sum_congr hHeq
        (fun _ _ => rfl : ∀ h ∈ ({h₀, h₁, h₂, h₃} : Finset W), (H.filter (L.Adj h)).card = (H.filter (L.Adj h)).card)
      exact htmp.symm.trans hsum_degH
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hs
    omega
  have hdeg_exact : ∀ a b c d : W, H = {a, b, c, d} → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (H.filter (L.Adj a)).card = (if L.Adj a b then 1 else 0) + (if L.Adj a c then 1 else 0) +
        (if L.Adj a d then 1 else 0) := by
    intro a b c d hEq hab hac had hbc hbd hcd
    rw [Finset.card_filter, hEq, Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd,
      ite_eq_right (L.loopless.irrefl a)]; omega
  have hd0 := hdeg_exact h₀ h₁ h₂ h₃ hHeq h01 h02 h03 h12 h13 h23
  have hd1 := hdeg_exact h₁ h₀ h₂ h₃ (by rw [hHeq]; ext; simp; tauto) h01.symm h12 h13 h02 h03 h23
  have hd2 := hdeg_exact h₂ h₃ h₀ h₁ (by rw [hHeq]; ext; simp; tauto) h23 h02.symm h12.symm h03.symm h13.symm h01
  have hd3 := hdeg_exact h₃ h₂ h₀ h₁ (by rw [hHeq]; ext; simp; tauto) h23.symm h03.symm h13.symm h02.symm h12.symm h01
  have hna20 : ¬ L.Adj h₂ h₀ := fun h => hna02 h.symm
  have hna31 : ¬ L.Adj h₃ h₁ := fun h => hna13 h.symm
  have hxor : (L.Adj h₁ h₂ ∧ ¬ L.Adj h₀ h₃) ∨ (L.Adj h₀ h₃ ∧ ¬ L.Adj h₁ h₂) := by
    by_cases h12A : L.Adj h₁ h₂ <;> by_cases h03A : L.Adj h₀ h₃
    · simp [ha01, ha01.symm, ha23, ha23.symm, hna02, hna20, hna13, hna31,
        h12A, h12A.symm, h03A, h03A.symm] at hd0 hd1 hd2 hd3; omega
    · exact Or.inl ⟨h12A, h03A⟩
    · exact Or.inr ⟨h03A, h12A⟩
    · have h21A : ¬ L.Adj h₂ h₁ := fun h => h12A h.symm
      have h30A : ¬ L.Adj h₃ h₀ := fun h => h03A h.symm
      simp [ha01, ha01.symm, ha23, ha23.symm, hna02, hna20, hna13, hna31,
        h12A, h21A, h03A, h30A] at hd0 hd1 hd2 hd3; omega
  have hP4_close : ∀ (p₀ p₁ p₂ p₃ : W),
      p₀ ≠ p₁ → p₀ ≠ p₂ → p₀ ≠ p₃ → p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      H = {p₀, p₁, p₂, p₃} →
      L.Adj p₀ p₁ → L.Adj p₁ p₂ → L.Adj p₂ p₃ →
      ¬ L.Adj p₀ p₂ → ¬ L.Adj p₀ p₃ → ¬ L.Adj p₁ p₃ →
      HasLinkMatchingCover L := by
    intro p₀ p₁ p₂ p₃ hp01 hp02 hp03 hp12 hp13 hp23 hHp ha01' ha12' ha23' hna02' hna03' hna13'
    have hp0H : p₀ ∈ H := by rw [hHp]; simp
    have hp1H : p₁ ∈ H := by rw [hHp]; simp
    have hp2H : p₂ ∈ H := by rw [hHp]; simp
    have hp3H : p₃ ∈ H := by rw [hHp]; simp
    have hX_pair : ∀ x ∈ ({x₁, x₂, x₃} : Finset W),
        H.filter (L.Adj x) = {p₀, p₂} ∨ H.filter (L.Adj x) = {p₁, p₃} ∨ H.filter (L.Adj x) = {p₀, p₃} := by
      intro x hx
      have h2 := hX_degH x hx
      obtain ⟨u, w, huw, huw_eq⟩ := Finset.card_eq_two.mp h2
      have huF : u ∈ H.filter (L.Adj x) := by rw [huw_eq]; simp
      have hwF : w ∈ H.filter (L.Adj x) := by rw [huw_eq]; simp
      have huH : u ∈ H := (Finset.mem_filter.mp huF).1
      have hwH : w ∈ H := (Finset.mem_filter.mp hwF).1
      have hxu : L.Adj x u := (Finset.mem_filter.mp huF).2
      have hxw : L.Adj x w := (Finset.mem_filter.mp hwF).2
      have hnuw : ¬ L.Adj u w := fun h => htf {x, u, w} (SimpleGraph.is3Clique_iff.mpr ⟨x, u, w, hxu, hxw, h, rfl⟩)
      rw [hHp, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at huH hwH
      rcases huH with rfl | rfl | rfl | rfl <;> rcases hwH with rfl | rfl | rfl | rfl
      all_goals first
        | exact (huw rfl).elim
        | exact (hnuw ha01').elim | exact (hnuw ha01'.symm).elim
        | exact (hnuw ha12').elim | exact (hnuw ha12'.symm).elim
        | exact (hnuw ha23').elim | exact (hnuw ha23'.symm).elim
        | exact Or.inl huw_eq
        | exact Or.inl (huw_eq.trans (Finset.pair_comm _ _))
        | exact Or.inr (Or.inl huw_eq)
        | exact Or.inr (Or.inl (huw_eq.trans (Finset.pair_comm _ _)))
        | exact Or.inr (Or.inr huw_eq)
        | exact Or.inr (Or.inr (huw_eq.trans (Finset.pair_comm _ _)))
    have hX_inj : ∀ a ∈ ({x₁, x₂, x₃} : Finset W), ∀ b ∈ ({x₁, x₂, x₃} : Finset W), a ≠ b →
        H.filter (L.Adj a) ≠ H.filter (L.Adj b) := by
      intro a ha b hb hab heq
      have hdisj_p : ∀ p ∈ H, p ≠ a ∧ p ≠ b := fun p hp => by
        have hn := (Finset.mem_sdiff.mp hp).2
        exact ⟨fun e => hn (e ▸ Finset.mem_insert_of_mem ha), fun e => hn (e ▸ Finset.mem_insert_of_mem hb)⟩
      have hkill_pair : ∀ u w : W, u ∈ H → w ∈ H → u ≠ w → ¬ L.Adj u w →
          u ∉ H.filter (L.Adj a) → w ∉ H.filter (L.Adj a) → False := by
        intro u w huH hwH huw hnuw hua hwa
        have hna_u : ¬ L.Adj a u := fun h => hua (Finset.mem_filter.mpr ⟨huH, h⟩)
        have hna_w : ¬ L.Adj a w := fun h => hwa (Finset.mem_filter.mpr ⟨hwH, h⟩)
        have hnb_u : ¬ L.Adj b u := fun h => hua (heq.symm ▸ Finset.mem_filter.mpr ⟨huH, h⟩)
        have hnb_w : ¬ L.Adj b w := fun h => hwa (heq.symm ▸ Finset.mem_filter.mpr ⟨hwH, h⟩)
        have hdu := hdisj_p u huH; have hdw := hdisj_p w hwH
        have hnab : ¬ L.Adj a b := hX_ind a ha b hb
        have hind4 : ∀ p ∈ ({a, b, u, w} : Finset W), ∀ q ∈ ({a, b, u, w} : Finset W), ¬ L.Adj p q := by
          intro p hp q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq]
          all_goals first | exact L.loopless.irrefl _ | exact hnab | exact fun h => hnab h.symm
                          | exact hna_u | exact fun h => hna_u h.symm | exact hna_w | exact fun h => hna_w h.symm
                          | exact hnb_u | exact fun h => hnb_u h.symm | exact hnb_w | exact fun h => hnb_w h.symm
                          | exact hnuw | exact fun h => hnuw h.symm
        have hc4 : ({a, b, u, w} : Finset W).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hdu.1.symm, hdw.1.symm]),
            Finset.card_insert_of_notMem (by simp [hdu.2.symm, hdw.2.symm]), Finset.card_pair huw]
        have hle := card_le_indepNum hind4; omega
      rcases hX_pair a ha with h02e | h13e | h03e
      · exact hkill_pair p₁ p₃ hp1H hp3H hp13 hna13'
          (by rw [h02e]; simp [hp01.symm, hp12]) (by rw [h02e]; simp [hp03.symm, hp23.symm])
      · exact hkill_pair p₀ p₂ hp0H hp2H hp02 hna02'
          (by rw [h13e]; simp [hp01, hp03]) (by rw [h13e]; simp [hp12.symm, hp23])
      · obtain ⟨c, hcX, hca, hcb⟩ : ∃ c ∈ ({x₁, x₂, x₃} : Finset W), c ≠ a ∧ c ≠ b := by
          have hcard1 : (({x₁, x₂, x₃} : Finset W) \ {a, b}).card = 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)),
              Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23, Finset.card_pair hab]
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (({x₁, x₂, x₃} : Finset W) \ {a, b}).card)
          obtain ⟨hcX, hcnab⟩ := Finset.mem_sdiff.mp hc
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcnab
          exact ⟨c, hcX, hcnab.1, hcnab.2⟩
        have hp0_deg : ({p₁, a, b} : Finset W) ⊆ L.neighborFinset p₀ := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw | hw <;> rw [hw]
          · exact (SimpleGraph.mem_neighborFinset L p₀ p₁).mpr ha01'
          · exact (SimpleGraph.mem_neighborFinset L p₀ a).mpr (Finset.mem_filter.mp (show p₀ ∈ H.filter (L.Adj a) by rw [h03e]; simp)).2.symm
          · exact (SimpleGraph.mem_neighborFinset L p₀ b).mpr (Finset.mem_filter.mp (show p₀ ∈ H.filter (L.Adj b) by rw [← heq, h03e]; simp)).2.symm
        have hp0_eq : L.neighborFinset p₀ = {p₁, a, b} := by
          have dp1 := hdisj_p p₁ hp1H
          exact (Finset.eq_of_subset_of_card_le hp0_deg (by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hreg p₀,
              Finset.card_insert_of_notMem (by simp [dp1.1, dp1.2]), Finset.card_pair hab])).symm
        have hp3_deg : ({p₂, a, b} : Finset W) ⊆ L.neighborFinset p₃ := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw | hw <;> rw [hw]
          · exact (SimpleGraph.mem_neighborFinset L p₃ p₂).mpr ha23'.symm
          · exact (SimpleGraph.mem_neighborFinset L p₃ a).mpr (Finset.mem_filter.mp (show p₃ ∈ H.filter (L.Adj a) by rw [h03e]; simp)).2.symm
          · exact (SimpleGraph.mem_neighborFinset L p₃ b).mpr (Finset.mem_filter.mp (show p₃ ∈ H.filter (L.Adj b) by rw [← heq, h03e]; simp)).2.symm
        have hp3_eq : L.neighborFinset p₃ = {p₂, a, b} := by
          have dp2 := hdisj_p p₂ hp2H
          exact (Finset.eq_of_subset_of_card_le hp3_deg (by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hreg p₃,
              Finset.card_insert_of_notMem (by simp [dp2.1, dp2.2]), Finset.card_pair hab])).symm
        have hnc0 : ¬ L.Adj c p₀ := fun h => by
          have hm : c ∈ ({p₁, a, b} : Finset W) := hp0_eq ▸ (SimpleGraph.mem_neighborFinset L p₀ c).mpr h.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h0 | h1 | h2
          · exact (Finset.mem_sdiff.mp hp1H).2 (h0 ▸ Finset.mem_insert_of_mem hcX)
          · exact hca h1
          · exact hcb h2
        have hnc3 : ¬ L.Adj c p₃ := fun h => by
          have hm : c ∈ ({p₂, a, b} : Finset W) := hp3_eq ▸ (SimpleGraph.mem_neighborFinset L p₃ c).mpr h.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h0 | h1 | h2
          · exact (Finset.mem_sdiff.mp hp2H).2 (h0 ▸ Finset.mem_insert_of_mem hcX)
          · exact hca h1
          · exact hcb h2
        rcases hX_pair c hcX with h | h | h
        · exact hnc0 (Finset.mem_filter.mp (show p₀ ∈ H.filter (L.Adj c) by rw [h]; simp)).2
        · exact hnc3 (Finset.mem_filter.mp (show p₃ ∈ H.filter (L.Adj c) by rw [h]; simp)).2
        · exact hnc0 (Finset.mem_filter.mp (show p₀ ∈ H.filter (L.Adj c) by rw [h]; simp)).2
    have hsurj : ∀ target ∈ ({({p₀, p₂} : Finset W), {p₁, p₃}, {p₀, p₃}} : Finset (Finset W)),
        ∃ x ∈ ({x₁, x₂, x₃} : Finset W), H.filter (L.Adj x) = target := by
      have hne12 : ({p₀, p₂} : Finset W) ≠ {p₁, p₃} := fun h => by
        have hm : p₀ ∈ ({p₁, p₃} : Finset W) := h ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim hp01 hp03
      have hne13 : ({p₀, p₂} : Finset W) ≠ {p₀, p₃} := fun h => by
        have hm : p₂ ∈ ({p₀, p₃} : Finset W) := h ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim hp02.symm hp23
      have hne23 : ({p₁, p₃} : Finset W) ≠ {p₀, p₃} := fun h => by
        have hm : p₁ ∈ ({p₀, p₃} : Finset W) := h ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim hp01.symm hp13
      have hsub : (({x₁, x₂, x₃} : Finset W).image fun x => H.filter (L.Adj x)) ⊆
          {({p₀, p₂} : Finset W), {p₁, p₃}, {p₀, p₃}} := by
        intro s hs; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hX_pair x hx
      have heq_im : (({x₁, x₂, x₃} : Finset W).image fun x => H.filter (L.Adj x)) =
          {({p₀, p₂} : Finset W), {p₁, p₃}, {p₀, p₃}} :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_image_of_injOn (fun a ha b hb heq => by
            by_contra hne; exact hX_inj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hne heq),
            Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23,
            Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23])
      intro target ht
      obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp (heq_im ▸ ht)
      exact ⟨x, hx, hfx⟩
    obtain ⟨y₁, hy1, hf1⟩ := hsurj {p₀, p₂} (by simp)
    obtain ⟨y₂, hy2, hf2⟩ := hsurj {p₁, p₃} (by simp)
    obtain ⟨y₃, hy3, hf3⟩ := hsurj {p₀, p₃} (by simp)
    have hy12 : y₁ ≠ y₂ := fun h => by
      have hm : p₀ ∈ ({p₁, p₃} : Finset W) := (hf1.symm.trans (h ▸ hf2)) ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.elim hp01 hp03
    have hy13 : y₁ ≠ y₃ := fun h => by
      have hm : p₂ ∈ ({p₀, p₃} : Finset W) := (hf1.symm.trans (h ▸ hf3)) ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.elim hp02.symm hp23
    have hy23 : y₂ ≠ y₃ := fun h => by
      have hm : p₁ ∈ ({p₀, p₃} : Finset W) := (hf2.symm.trans (h ▸ hf3)) ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.elim hp01.symm hp13
    have hvy3 : L.Adj v y₃ := (SimpleGraph.mem_neighborFinset L v y₃).mp (hNv ▸ hy3)
    have hy1p0 : L.Adj y₁ p₀ := (Finset.mem_filter.mp (show p₀ ∈ H.filter (L.Adj y₁) by rw [hf1]; simp)).2
    have hy2p1 : L.Adj y₂ p₁ := (Finset.mem_filter.mp (show p₁ ∈ H.filter (L.Adj y₂) by rw [hf2]; simp)).2
    have hdHp : ∀ p ∈ H, p ≠ v ∧ p ≠ y₁ ∧ p ≠ y₂ ∧ p ≠ y₃ := fun p hp => by
      have hn := (Finset.mem_sdiff.mp hp).2
      exact ⟨fun e => hn (by rw [e]; simp), fun e => hn (e ▸ Finset.mem_insert_of_mem hy1),
        fun e => hn (e ▸ Finset.mem_insert_of_mem hy2), fun e => hn (e ▸ Finset.mem_insert_of_mem hy3)⟩
    have dp0 := hdHp p₀ hp0H; have dp1 := hdHp p₁ hp1H
    have dp2 := hdHp p₂ hp2H; have dp3 := hdHp p₃ hp3H
    have hvy1_ne : v ≠ y₁ := L.ne_of_adj ((SimpleGraph.mem_neighborFinset L v y₁).mp (hNv ▸ hy1))
    have hvy2_ne : v ≠ y₂ := L.ne_of_adj ((SimpleGraph.mem_neighborFinset L v y₂).mp (hNv ▸ hy2))
    have ⟨hM, hMc⟩ := isMatching_four ha23' hvy3 hy1p0 hy2p1
      (by simp [Finset.disjoint_left, dp2.1, dp2.2.2.2, dp3.1, dp3.2.2.2])
      (by simp [Finset.disjoint_left, dp2.2.1, hp02.symm, dp3.2.1, hp03.symm])
      (by simp [Finset.disjoint_left, dp2.2.2.1, hp12.symm, dp3.2.2.1, hp13.symm])
      (by simp [Finset.disjoint_left, hvy1_ne, dp0.1.symm, hy13.symm, dp0.2.2.2.symm])
      (by simp [Finset.disjoint_left, hvy2_ne, dp1.1.symm, hy23.symm, dp1.2.2.2.symm])
      (by simp [Finset.disjoint_left, hy12, dp1.2.1.symm, dp0.2.2.1, hp01])
    have hIc : ({v, p₀, p₂, p₃} : Finset W).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [dp0.1.symm, dp2.1.symm, dp3.1.symm]),
        Finset.card_insert_of_notMem (by simp [hp02, hp03]), Finset.card_pair hp23]
    refine hasLinkMatchingCover_of_matching_indep_cover L
      {s(p₂, p₃), s(v, y₃), s(y₁, p₀), s(y₂, p₁)} {v, p₀, p₂, p₃}
      hM (Finset.insert_nonempty _ _) (by rw [hcard, hIc, hMc]) ?_
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy] at hxy ⊢
    all_goals first
      | exact (L.loopless.irrefl _ hxy).elim
      | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
      | exact (hvnH p₀ hp0H hxy).elim | exact (hvnH p₀ hp0H hxy.symm).elim
      | exact (hvnH p₂ hp2H hxy).elim | exact (hvnH p₂ hp2H hxy.symm).elim
      | exact (hvnH p₃ hp3H hxy).elim | exact (hvnH p₃ hp3H hxy.symm).elim
      | exact (hna02' hxy).elim | exact (hna02' hxy.symm).elim
      | exact (hna03' hxy).elim | exact (hna03' hxy.symm).elim
  rcases hxor with ⟨h12A, hna03⟩ | ⟨h03A, hna12⟩
  · exact hP4_close h₀ h₁ h₂ h₃ h01 h02 h03 h12 h13 h23 hHeq ha01 h12A ha23 hna02 hna03 hna13
  · exact hP4_close h₁ h₀ h₃ h₂ h01.symm h13 h12 h03 h02 h23.symm
      (by rw [hHeq]; ext; simp; tauto) ha01.symm h03A ha23.symm hna13 hna12 hna02

/-- Analytic `n = 8, α = 3` triangle-free link lemma (closing `C₅` residual and 3-regular Wagner `M₈`). -/
lemma triangleFree_card_eight_alpha_three_hasLinkMatchingCover {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hcard : Fintype.card W = 8) (htf : L.CliqueFree 3)
    (hdeg2 : ∀ v : W, 2 ≤ L.degree v) (halpha : indepNum L = 3) :
    HasLinkMatchingCover L := by
  have hdeg3 : ∀ v : W, L.degree v ≤ 3 := fun v => halpha ▸ degree_le_indepNum_of_cliqueFree L htf v
  by_cases hex2 : ∃ v : W, L.degree v = 2
  · -- Subcase (a): `deg(v) = 2`, `N(v) = {x₁, x₂}`, residual `H = C₅` via `IndependentSets`!
    obtain ⟨v, hv2⟩ := hex2
    obtain ⟨x₁, x₂, hx12, hNv⟩ := Finset.card_eq_two.mp
      (show (L.neighborFinset v).card = 2 by rw [SimpleGraph.card_neighborFinset_eq_degree, hv2])
    have hvx1 : L.Adj v x₁ := (SimpleGraph.mem_neighborFinset L v x₁).mp (hNv ▸ by simp)
    have hvx2 : L.Adj v x₂ := (SimpleGraph.mem_neighborFinset L v x₂).mp (hNv ▸ by simp)
    have hvx1_ne : v ≠ x₁ := L.ne_of_adj hvx1
    have hvx2_ne : v ≠ x₂ := L.ne_of_adj hvx2
    have hnx12 : ¬ L.Adj x₁ x₂ := fun h => htf {v, x₁, x₂} (SimpleGraph.is3Clique_iff.mpr ⟨v, x₁, x₂, hvx1, hvx2, h, rfl⟩)
    let H : Finset W := Finset.univ \ {v, x₁, x₂}
    have hH5 : H.card = 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_insert_of_notMem (by simp [hvx1_ne, hvx2_ne]), Finset.card_pair hx12]
    have hvnH : ∀ h ∈ H, ¬ L.Adj v h := fun h hh hadj => by
      have hm : h ∈ ({x₁, x₂} : Finset W) := hNv ▸ (SimpleGraph.mem_neighborFinset L v h).mpr hadj
      exact (Finset.mem_sdiff.mp hh).2 (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
    let LH := L.induce (H : Set W)
    have hLH_card : Fintype.card (H : Set W) = 5 := (Fintype.card_coe H).trans hH5
    have hLH_tf : LH.CliqueFree 3 := fun s hs => by
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
      exact htf {a.1, b.1, c.1} (SimpleGraph.is3Clique_iff.mpr ⟨a.1, b.1, c.1, hab, hac, hbc, rfl⟩)
    have hLH_ind : indepNum LH ≤ 2 := by
      obtain ⟨J, hJ, hJc⟩ := exists_maxIndep LH
      rw [← hJc]
      let Jl : Finset W := J.image Subtype.val
      have hvnot : v ∉ Jl := fun hm => by
        obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp hm; exact (Finset.mem_sdiff.mp a.2).2 (by simp [ha_eq])
      have hI' : ∀ a ∈ insert v Jl, ∀ b ∈ insert v Jl, ¬ L.Adj a b := fun a ha b hb => by
        rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact L.loopless.irrefl _
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb'; exact hvnH u.1 u.2
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha'; exact fun h => hvnH u.1 u.2 h.symm
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha'
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb'
          exact hJ u hu w hw
      have hle := card_le_indepNum hI'
      rw [Finset.card_insert_of_notMem hvnot, Finset.card_image_of_injective J Subtype.val_injective, halpha] at hle
      omega
    obtain ⟨iso⟩ := triangleFree_card_five_indepNum_le_two_iso_cycle5 LH hLH_card hLH_tf hLH_ind
    -- Each of `x₁, x₂` has `≤ 2` neighbors in `H` (since `deg ≤ 3` and both touch `v`),
    -- so `|N_H(x₁) ∪ N_H(x₂)| ≤ 4 < 5`: pick an uncovered vertex `r : Fin 5`!
    have hcov_le4 : (H.filter fun h => L.Adj x₁ h ∨ L.Adj x₂ h).card ≤ 4 := by
      have hsub : H.filter (fun h => L.Adj x₁ h ∨ L.Adj x₂ h) ⊆
          ((L.neighborFinset x₁).erase v) ∪ ((L.neighborFinset x₂).erase v) := fun h hh => by
        obtain ⟨hhH, h1 | h2⟩ := Finset.mem_filter.mp hh
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
            ⟨fun e => (Finset.mem_sdiff.mp hhH).2 (by simp [e]), (SimpleGraph.mem_neighborFinset L x₁ h).mpr h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
            ⟨fun e => (Finset.mem_sdiff.mp hhH).2 (by simp [e]), (SimpleGraph.mem_neighborFinset L x₂ h).mpr h2⟩)
      have h1 : ((L.neighborFinset x₁).erase v).card ≤ 2 := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset L x₁ v).mpr hvx1.symm),
          SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg3 x₁; omega
      have h2 : ((L.neighborFinset x₂).erase v).card ≤ 2 := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset L x₂ v).mpr hvx2.symm),
          SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg3 x₂; omega
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    obtain ⟨hmiss, hmissH, hmiss_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (H.filter fun h => L.Adj x₁ h ∨ L.Adj x₂ h).card < H.card by omega)
    have hmiss_na : ¬ L.Adj x₁ hmiss ∧ ¬ L.Adj x₂ hmiss := by
      have hn : ¬ (hmiss ∈ H ∧ (L.Adj x₁ hmiss ∨ L.Adj x₂ hmiss)) := fun h =>
        hmiss_not (Finset.mem_filter.mpr h)
      tauto
    -- Rotate `cycleGraph5` so `c 4 = hmiss`: set `c(i) = iso.symm ⟨(r + 1 + i) % 5⟩` where `r = iso ⟨hmiss, hmissH⟩`!
    let r : Fin 5 := iso ⟨hmiss, hmissH⟩
    let c (i : Fin 5) : W := (iso.symm ⟨(r.val + 1 + i.val) % 5, Nat.mod_lt _ (by decide)⟩).1
    have hcH : ∀ i : Fin 5, c i ∈ H := fun i => (iso.symm _).2
    have hrot_inj : ∀ r₀ i j : Fin 5, (r₀.val + 1 + i.val) % 5 = (r₀.val + 1 + j.val) % 5 → i = j := by decide
    have hrot_adj : ∀ r₀ i j : Fin 5,
        cycleGraph5.Adj ⟨(r₀.val + 1 + i.val) % 5, Nat.mod_lt _ (by decide)⟩
          ⟨(r₀.val + 1 + j.val) % 5, Nat.mod_lt _ (by decide)⟩ ↔ cycleGraph5.Adj i j := by
      intro r₀ i j; simp only [cycleGraph5]; revert r₀ i j; decide
    have hrot_4 : ∀ r₀ : Fin 5, (⟨(r₀.val + 1 + (4 : Fin 5).val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = r₀ := by decide
    have hc_inj : Function.Injective c := fun i j hij => by
      have heq : (⟨(r.val + 1 + i.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
          ⟨(r.val + 1 + j.val) % 5, Nat.mod_lt _ (by decide)⟩ :=
        iso.symm.injective (Subtype.ext hij)
      exact hrot_inj r i j (congrArg Fin.val heq)
    have hc_adj : ∀ i j : Fin 5, L.Adj (c i) (c j) ↔ cycleGraph5.Adj i j := fun i j => by
      change LH.Adj (iso.symm _) (iso.symm _) ↔ _
      rw [iso.symm.map_adj_iff]
      exact hrot_adj r i j
    have hc4_eq : c 4 = hmiss := by
      dsimp only [c]
      rw [hrot_4 r]; exact congrArg Subtype.val (iso.symm_apply_apply ⟨hmiss, hmissH⟩)
    -- Since `c 4 ≁ c 1` and `x₁, x₂` avoid `c 4`, at least one of `x₁, x₂` must be adjacent to `c 1`!
    have hc1_hit : L.Adj x₁ (c 1) ∨ L.Adj x₂ (c 1) := by
      by_contra hno; push Not at hno
      have hd1 := Finset.mem_sdiff.mp (hcH 1); have hd4 := Finset.mem_sdiff.mp (hcH 4)
      have h14 : c 1 ≠ c 4 := fun h => absurd (hc_inj h) (by decide)
      have hna14 : ¬ L.Adj (c 1) (c 4) := by rw [hc_adj]; simp [cycleGraph5]
      have hna1_c4 : ¬ L.Adj x₁ (c 4) := by rw [hc4_eq]; exact hmiss_na.1
      have hna2_c4 : ¬ L.Adj x₂ (c 4) := by rw [hc4_eq]; exact hmiss_na.2
      have h1_ne : c 1 ≠ x₁ ∧ c 1 ≠ x₂ := ⟨fun h => hd1.2 (by simp [h]), fun h => hd1.2 (by simp [h])⟩
      have h4_ne : c 4 ≠ x₁ ∧ c 4 ≠ x₂ := ⟨fun h => hd4.2 (by simp [h]), fun h => hd4.2 (by simp [h])⟩
      have hind4 : ∀ a ∈ ({x₁, x₂, c 1, c 4} : Finset W), ∀ b ∈ ({x₁, x₂, c 1, c 4} : Finset W), ¬ L.Adj a b := by
        intro a ha b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;> rw [ha, hb]
        all_goals first | exact L.loopless.irrefl _ | exact hnx12 | exact fun h => hnx12 h.symm
                        | exact hno.1 | exact fun h => hno.1 h.symm | exact hno.2 | exact fun h => hno.2 h.symm
                        | exact hna1_c4 | exact fun h => hna1_c4 h.symm
                        | exact hna2_c4 | exact fun h => hna2_c4 h.symm
                        | exact hna14 | exact fun h => hna14 h.symm
      have hc4' : ({x₁, x₂, c 1, c 4} : Finset W).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hx12, h1_ne.1.symm, h4_ne.1.symm]),
          Finset.card_insert_of_notMem (by simp [h1_ne.2.symm, h4_ne.2.symm]), Finset.card_pair h14]
      have hle := card_le_indepNum hind4; omega
    -- Given `p, q` with `{p, q} = {x₁, x₂}` and `L.Adj q (c 1)`:
    -- `M = {s(c 0, c 4), s(v, p), s(c 2, c 3), s(c 1, q)}` and `I = {v, c 0, c 2, c 4}` wins!
    have hwin : ∀ (p q : W), L.Adj v p → L.Adj v q → p ≠ q → L.Adj q (c 1) → HasLinkMatchingCover L := by
      intro p q hvp hvq hpq hqc1
      have hdH : ∀ i : Fin 5, c i ≠ v ∧ c i ≠ p ∧ c i ≠ q := fun i => by
        have hn := (Finset.mem_sdiff.mp (hcH i)).2
        have hp_in : p ∈ ({x₁, x₂} : Finset W) := hNv ▸ (SimpleGraph.mem_neighborFinset L v p).mpr hvp
        have hq_in : q ∈ ({x₁, x₂} : Finset W) := hNv ▸ (SimpleGraph.mem_neighborFinset L v q).mpr hvq
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn hp_in hq_in
        refine ⟨hn.1, ?_, ?_⟩
        · rcases hp_in with rfl | rfl <;> [exact hn.2.1; exact hn.2.2]
        · rcases hq_in with rfl | rfl <;> [exact hn.2.1; exact hn.2.2]
      have hc04 : L.Adj (c 0) (c 4) := (hc_adj 0 4).mpr (by simp [cycleGraph5])
      have hc23 : L.Adj (c 2) (c 3) := (hc_adj 2 3).mpr (by simp [cycleGraph5])
      have hna02 : ¬ L.Adj (c 0) (c 2) := by rw [hc_adj]; simp [cycleGraph5]
      have hna24 : ¬ L.Adj (c 2) (c 4) := by rw [hc_adj]; simp [cycleGraph5]
      have hci_ne : ∀ i j : Fin 5, i ≠ j → c i ≠ c j := fun i j h h' => h (hc_inj h')
      have ⟨hM, hMc⟩ := isMatching_four hc04 hvp hc23 hqc1.symm
        (by simp [Finset.disjoint_left, (hdH 0).1, (hdH 0).2.1, (hdH 4).1, (hdH 4).2.1])
        (by simp [Finset.disjoint_left, hci_ne 0 2 (by decide), hci_ne 0 3 (by decide),
          hci_ne 4 2 (by decide), hci_ne 4 3 (by decide)])
        (by simp [Finset.disjoint_left, hci_ne 0 1 (by decide), (hdH 0).2.2,
          hci_ne 4 1 (by decide), (hdH 4).2.2])
        (by simp [Finset.disjoint_left, (hdH 2).1.symm, (hdH 2).2.1.symm, (hdH 3).1.symm, (hdH 3).2.1.symm])
        (by simp [Finset.disjoint_left, (hdH 1).1.symm, (hdH 1).2.1.symm, L.ne_of_adj hvq, hpq])
        (by simp [Finset.disjoint_left, hci_ne 2 1 (by decide), (hdH 2).2.2, hci_ne 3 1 (by decide), (hdH 3).2.2])
      have hIc : ({v, c 0, c 2, c 4} : Finset W).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [(hdH 0).1.symm, (hdH 2).1.symm, (hdH 4).1.symm]),
          Finset.card_insert_of_notMem (by simp [hci_ne 0 2 (by decide), hci_ne 0 4 (by decide)]),
          Finset.card_pair (hci_ne 2 4 (by decide))]
      refine hasLinkMatchingCover_of_matching_indep_cover L
        {s(c 0, c 4), s(v, p), s(c 2, c 3), s(c 1, q)} {v, c 0, c 2, c 4}
        hM (Finset.insert_nonempty _ _) (by rw [hcard, hIc, hMc]) ?_
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals first
        | exact (L.loopless.irrefl _ hxy).elim
        | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
        | exact (hvnH _ (hcH _) hxy).elim | exact (hvnH _ (hcH _) hxy.symm).elim
        | exact (hna02 hxy).elim | exact (hna02 hxy.symm).elim
        | exact (hna24 hxy).elim | exact (hna24 hxy.symm).elim
    rcases hc1_hit with h1 | h2
    · exact hwin x₂ x₁ hvx2 hvx1 hx12.symm h1
    · exact hwin x₁ x₂ hvx1 hvx2 hx12 h2
  · -- Subcase (b): L is 3-regular on 8 vertices (α = 3, triangle-free) ⇒ Wagner M₈!
    push Not at hex2
    have hreg : ∀ v : W, L.degree v = 3 := fun v => by have := hdeg2 v; have := hdeg3 v; have := hex2 v; omega
    exact triangleFree_threeReg_card_eight_alpha_three_hasLinkMatchingCover L hcard htf hreg halpha

/-- `|W| = 8` triangle-free with `δ(L) ≥ 2` satisfies `HasLinkMatchingCover L`. -/
lemma triangleFree_card_eight_hasLinkMatchingCover {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hcard : Fintype.card W = 8) (htf : L.CliqueFree 3)
    (hdeg : ∀ v : W, 2 ≤ L.degree v) :
    HasLinkMatchingCover L := by
  have hne : L.edgeFinset.Nonempty := by
    obtain ⟨v⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (show 0 < (L.neighborFinset v).card by rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg v; omega)
    exact ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset L v w).mp hw)⟩
  have halpha3 : 3 ≤ indepNum L := ramsey_three_three L htf (by omega)
  by_cases ha3 : indepNum L = 3
  · exact triangleFree_card_eight_alpha_three_hasLinkMatchingCover L hcard htf hdeg ha3
  · by_cases hok : 8 ≤ indepNum L + matchingNumber L
    · exact hasLinkMatchingCover_of_card_le_indep_add_matching L hne (by omega)
    · -- `4 ≤ indepNum L` and `indepNum L + matchingNumber L < 8` ⇒ `matchingNumber L ≤ 3`!
      obtain ⟨U, hTB⟩ := tutte_berge_formula L
      obtain ⟨hodd, hsum, hIso_c, hIso_nbr, hIso_ind⟩ := tutte_berge_singletons_and_odd3 L U
      have hUle3 : U.card ≤ 3 := by omega
      interval_cases hUc : U.card
      · -- `U = ∅`: `odd(L) ≥ 2`, each `≥ 5` ⇒ `10 ≤ 8`, contradiction!
        have hU0 : U = ∅ := Finset.card_eq_zero.mp hUc
        subst hU0
        have hodd_ge2 : 2 ≤ oddComponents (deleteVerts L ∅) := by omega
        have htf' : (deleteVerts L ∅).CliqueFree 3 := fun s hs => by
          obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
          exact htf {a.1, b.1, c.1} (SimpleGraph.is3Clique_iff.mpr ⟨a.1, b.1, c.1, hab, hac, hbc, rfl⟩)
        have hdeg' : ∀ x : {v : W // v ∉ (∅ : Finset W)}, 2 ≤ (deleteVerts L ∅).degree x := fun x => by
          have : (deleteVerts L ∅).degree x = L.degree x.1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_bij (fun y _ => y.1)
              (fun y hy => (SimpleGraph.mem_neighborFinset L _ _).mpr ((SimpleGraph.mem_neighborFinset (deleteVerts L ∅) _ _).mp hy))
              (fun _ _ _ _ h => Subtype.ext h)
              (fun y hy => ⟨⟨y, Finset.notMem_empty y⟩, (SimpleGraph.mem_neighborFinset (deleteVerts L ∅) _ _).mpr
                ((SimpleGraph.mem_neighborFinset L _ _).mp hy), rfl⟩)
          rw [this]; exact hdeg x.1
        have hsum5 : 5 * oddComponents (deleteVerts L ∅) ≤ Fintype.card {v : W // v ∉ (∅ : Finset W)} := by
          rw [← sum_compVerts_card]
          calc 5 * oddComponents (deleteVerts L ∅)
              = ∑ _C ∈ Finset.univ.filter (fun C : (deleteVerts L ∅).ConnectedComponent => Odd (compVerts (deleteVerts L ∅) C).card), 5 := by
                  simp [oddComponents, mul_comm]
            _ ≤ ∑ C ∈ Finset.univ.filter (fun C : (deleteVerts L ∅).ConnectedComponent => Odd (compVerts (deleteVerts L ∅) C).card),
                  (compVerts (deleteVerts L ∅) C).card :=
                  Finset.sum_le_sum fun C hC => oddComp_card_ge_five_of_minDeg_two _ htf' hdeg' C (Finset.mem_filter.mp hC).2
            _ ≤ ∑ C : (deleteVerts L ∅).ConnectedComponent, (compVerts (deleteVerts L ∅) C).card :=
                  Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [card_vertDel, Finset.card_empty, hcard] at hsum5; omega
      · have hS1_0 := deleteVerts_S1_zero_of_card_one L hdeg hUc
        omega
      · -- `U.card = 2`: `S1 + S3 ≥ 4` and `S1 + 3 * S3 ≤ 6` ⇒ `S3 ≤ 1` and `S1 ≥ 3`!
        let Iso : Finset W := (Finset.univ \ U).filter fun v => ∀ w : W, L.Adj v w → w ∈ U
        have hIso_c' : Iso.card = ((Finset.univ \ U).filter fun v => ∀ w : W, L.Adj v w → w ∈ U).card := rfl
        have hIso_ge3 : 3 ≤ Iso.card := by omega
        obtain ⟨u₁, u₂, hu12, hUeq⟩ := Finset.card_eq_two.mp hUc
        obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < Iso.card)
        have hNz : ∀ z ∈ Iso, L.neighborFinset z = {u₁, u₂} := fun z hz =>
          Finset.eq_of_subset_of_card_le
            (fun w hw => hUeq ▸ hIso_nbr z hz w ((SimpleGraph.mem_neighborFinset L z w).mp hw))
            (by rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hu12]; exact hdeg z)
        have hnu12 : ¬ L.Adj u₁ u₂ := fun hadj =>
          htf {z₀, u₁, u₂} (SimpleGraph.is3Clique_iff.mpr ⟨z₀, u₁, u₂,
            (SimpleGraph.mem_neighborFinset L z₀ u₁).mp (hNz z₀ hz₀ ▸ by simp),
            (SimpleGraph.mem_neighborFinset L z₀ u₂).mp (hNz z₀ hz₀ ▸ by simp), hadj, rfl⟩)
        let Rem : Finset W := (Finset.univ \ U) \ Iso
        have hRem_card : Rem.card = 6 - Iso.card := by
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
            Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hcard, hUc]
        by_cases hIso4 : 4 ≤ Iso.card
        · -- `|Rem| ≤ 2`: either `Rem` is independent (`L` bipartite!), or `Rem = {a, b}` with `a ~ b`
          -- (then `Iso ∪ {b}` is a 5-IS and `{s(a, b), s(u₁, z₁), s(u₂, z₂)}` is a 3-matching ⇒ `α + ν ≥ 8`!).
          by_cases hedgeR : ∃ a ∈ Rem, ∃ b ∈ Rem, L.Adj a b
          · obtain ⟨a, haR, b, hbR, habA⟩ := hedgeR
            have hab : a ≠ b := L.ne_of_adj habA
            have hRem_eq : Rem = {a, b} := Finset.eq_of_subset_of_card_le
              (Finset.insert_subset haR (Finset.singleton_subset_iff.mpr hbR))
              (by rw [Finset.card_pair hab]; omega) |>.symm
            have hIso4_eq : Iso.card = 4 := by
              have : Rem.card = 2 := by rw [hRem_eq, Finset.card_pair hab]
              omega
            -- `insert b Iso` is an independent set of size `5`:
            have hb_notIso : b ∉ Iso := (Finset.mem_sdiff.mp hbR).2
            have hind5 : ∀ x ∈ insert b Iso, ∀ y ∈ insert b Iso, ¬ L.Adj x y := fun x hx y hy hxy => by
              rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact L.loopless.irrefl _ hxy
              · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hbR).1).2 (hIso_nbr y hy' x hxy.symm)
              · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hbR).1).2 (hIso_nbr x hx' y hxy)
              · exact hIso_ind x hx' y hy' hxy
            have halpha5 : 5 ≤ indepNum L := by
              have hle := card_le_indepNum hind5
              rw [Finset.card_insert_of_notMem hb_notIso, hIso4_eq] at hle; exact hle
            -- Pick two distinct `z₁, z₂ ∈ Iso` to build a 3-matching `{s(a, b), s(u₁, z₁), s(u₂, z₂)}`!
            obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < Iso.card)
            have hu1z1 : L.Adj u₁ z₁ := ((SimpleGraph.mem_neighborFinset L z₁ u₁).mp (hNz z₁ hz₁ ▸ by simp)).symm
            have hu2z2 : L.Adj u₂ z₂ := ((SimpleGraph.mem_neighborFinset L z₂ u₂).mp (hNz z₂ hz₂ ▸ by simp)).symm
            have hdR : ∀ x ∈ Rem, x ≠ u₁ ∧ x ≠ u₂ ∧ x ≠ z₁ ∧ x ≠ z₂ := fun x hx => by
              have h1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
              have h2 := (Finset.mem_sdiff.mp hx).2
              rw [hUeq, Finset.mem_insert, Finset.mem_singleton, not_or] at h1
              exact ⟨h1.1, h1.2, fun e => h2 (e ▸ hz₁), fun e => h2 (e ▸ hz₂)⟩
            have da := hdR a haR; have db := hdR b hbR
            have hz1nU : z₁ ≠ u₁ ∧ z₁ ≠ u₂ := by
              have h := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz₁).1).2
              rw [hUeq, Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
            have hz2nU : z₂ ≠ u₁ ∧ z₂ ≠ u₂ := by
              have h := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz₂).1).2
              rw [hUeq, Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
            have ⟨hM3, hM3c⟩ := isMatching_three habA hu1z1 hu2z2
              (by simp [Finset.disjoint_left, da.1, da.2.2.1, db.1, db.2.2.1])
              (by simp [Finset.disjoint_left, da.2.1, da.2.2.2, db.2.1, db.2.2.2])
              (by simp [Finset.disjoint_left, hu12, hz2nU.1.symm, hz1nU.2, hz12])
            have hnu3 : 3 ≤ matchingNumber L := hM3c ▸ Finset.le_sup (f := Finset.card)
              (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM3.1, hM3⟩)
            omega
          · -- No edge inside `Rem` ⇒ `V \ U = Iso ∪ Rem` is independent and `U` is independent ⇒ bipartite!
            push Not at hedgeR
            refine bipartite_hasLinkMatchingCover L hne (fun x => decide (x ∈ U)) fun x y hxy heq => ?_
            have hiff : (x ∈ U) ↔ (y ∈ U) := by simpa using heq
            by_cases hxU : x ∈ U
            · have hyU : y ∈ U := hiff.mp hxU
              rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hxU hyU
              rcases hxU with rfl | rfl <;> rcases hyU with rfl | rfl
              · exact L.loopless.irrefl _ hxy
              · exact hnu12 hxy
              · exact hnu12 hxy.symm
              · exact L.loopless.irrefl _ hxy
            · have hyU : y ∉ U := fun h => hxU (hiff.mpr h)
              by_cases hxI : x ∈ Iso
              · exact hyU (hIso_nbr x hxI y hxy)
              · by_cases hyI : y ∈ Iso
                · exact hxU (hIso_nbr y hyI x hxy.symm)
                · exact hedgeR x (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩, hxI⟩)
                    y (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyU⟩, hyI⟩) hxy
        · -- `Iso.card = 3`, `Rem.card = 3` (a connected triangle-free 3-vertex path `x - y - z`!):
          have hIso3 : Iso.card = 3 := by omega
          have hRem3 : Rem.card = 3 := by omega
          obtain ⟨a, b, c, hab, hac, hbc, hReq⟩ := Finset.card_eq_three.mp hRem3
          -- Every `r ∈ Rem` has a neighbor in `Rem` (else `r ∈ Iso`!).
          have hRem_deg1 : ∀ r ∈ Rem, ∃ w ∈ Rem, L.Adj r w := by
            intro r hr
            by_contra hno; push Not at hno
            have hr_notIso : r ∉ Iso := (Finset.mem_sdiff.mp hr).2
            apply hr_notIso
            refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1, fun w hrw => ?_⟩
            by_contra hwnU
            by_cases hwI : w ∈ Iso
            · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).2 (hIso_nbr w hwI r hrw.symm)
            · exact hno w (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwnU⟩, hwI⟩) hrw
          -- On 3 triangle-free vertices `{a, b, c}` each with degree `≥ 1`, it's a path `p - q - r` (`p ≁ r`)!
          have hpath : ∃ p q r : W, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ Rem = {p, q, r} ∧
              L.Adj p q ∧ L.Adj q r ∧ ¬ L.Adj p r := by
            have haR : a ∈ Rem := by rw [hReq]; simp
            have hbR : b ∈ Rem := by rw [hReq]; simp
            have hcR : c ∈ Rem := by rw [hReq]; simp
            by_cases habA : L.Adj a b
            · by_cases hbcA : L.Adj b c
              · exact ⟨a, b, c, hab, hac, hbc, hReq, habA, hbcA,
                  fun h => htf {a, b, c} (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c, habA, h, hbcA, rfl⟩)⟩
              · obtain ⟨wc, hwcR, hcwc⟩ := hRem_deg1 c hcR
                rw [hReq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwcR
                have hca : L.Adj a c := by
                  rcases hwcR with h | h | h
                  · exact (h ▸ hcwc).symm
                  · exact (hbcA (h ▸ hcwc).symm).elim
                  · exact (L.loopless.irrefl c (h ▸ hcwc)).elim
                exact ⟨b, a, c, hab.symm, hbc, hac, by rw [hReq]; ext; simp; tauto, habA.symm, hca, hbcA⟩
            · by_cases hbcA : L.Adj b c
              · obtain ⟨wa, hwaR, hawa⟩ := hRem_deg1 a haR
                rw [hReq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwaR
                have hacA : L.Adj a c := by
                  rcases hwaR with h | h | h
                  · exact (L.loopless.irrefl a (h ▸ hawa)).elim
                  · exact (habA (h ▸ hawa)).elim
                  · exact h ▸ hawa
                exact ⟨a, c, b, hac, hab, hbc.symm, by rw [hReq]; ext; simp; tauto, hacA, hbcA.symm, habA⟩
              · obtain ⟨wb, hwbR, hbwb⟩ := hRem_deg1 b hbR
                rw [hReq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwbR
                rcases hwbR with h | h | h
                · exact (habA (h ▸ hbwb).symm).elim
                · exact (L.loopless.irrefl b (h ▸ hbwb)).elim
                · exact (hbcA (h ▸ hbwb)).elim
          obtain ⟨p, q, r, hpq, hpr, hqr, hPeq, hpqA, hqrA, hnpr⟩ := hpath
          -- `insert p (insert r Iso)` is an independent set of size `5`, and
          -- `{s(p, q), s(u₁, z₁), s(u₂, z₂)}` is a `3`-matching ⇒ `α(L) + ν(L) ≥ 8`!
          have hpR : p ∈ Rem := hPeq ▸ by simp
          have hqR : q ∈ Rem := hPeq ▸ by simp
          have hrR : r ∈ Rem := hPeq ▸ by simp
          have hp_notIso : p ∉ Iso := (Finset.mem_sdiff.mp hpR).2
          have hr_notIso : r ∉ Iso := (Finset.mem_sdiff.mp hrR).2
          have hind5 : ∀ x ∈ insert p (insert r Iso), ∀ y ∈ insert p (insert r Iso), ¬ L.Adj x y := by
            intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with hx0 | hx1 <;> rcases Finset.mem_insert.mp hy with hy0 | hy1
            · rw [hx0, hy0] at hxy; exact L.loopless.irrefl _ hxy
            · rw [hx0] at hxy
              rcases Finset.mem_insert.mp hy1 with hy0 | hyI
              · rw [hy0] at hxy; exact hnpr hxy
              · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hpR).1).2 (hIso_nbr y hyI p hxy.symm)
            · rw [hy0] at hxy
              rcases Finset.mem_insert.mp hx1 with hx0 | hxI
              · rw [hx0] at hxy; exact hnpr hxy.symm
              · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hpR).1).2 (hIso_nbr x hxI p hxy)
            · rcases Finset.mem_insert.mp hx1 with hx0 | hxI <;> rcases Finset.mem_insert.mp hy1 with hy0 | hyI
              · rw [hx0, hy0] at hxy; exact L.loopless.irrefl _ hxy
              · rw [hx0] at hxy; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hrR).1).2 (hIso_nbr y hyI r hxy.symm)
              · rw [hy0] at hxy; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hrR).1).2 (hIso_nbr x hxI r hxy)
              · exact hIso_ind x hxI y hyI hxy
          have halpha5 : 5 ≤ indepNum L := by
            have hle := card_le_indepNum hind5
            rw [Finset.card_insert_of_notMem (by simp [hpr, hp_notIso]),
              Finset.card_insert_of_notMem hr_notIso, hIso3] at hle; exact hle
          obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < Iso.card)
          have hu1z1 : L.Adj u₁ z₁ := ((SimpleGraph.mem_neighborFinset L z₁ u₁).mp (hNz z₁ hz₁ ▸ by simp)).symm
          have hu2z2 : L.Adj u₂ z₂ := ((SimpleGraph.mem_neighborFinset L z₂ u₂).mp (hNz z₂ hz₂ ▸ by simp)).symm
          have hdR : ∀ x ∈ Rem, x ≠ u₁ ∧ x ≠ u₂ ∧ x ≠ z₁ ∧ x ≠ z₂ := fun x hx => by
            have h1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
            have h2 := (Finset.mem_sdiff.mp hx).2
            rw [hUeq, Finset.mem_insert, Finset.mem_singleton, not_or] at h1
            exact ⟨h1.1, h1.2, fun e => h2 (e ▸ hz₁), fun e => h2 (e ▸ hz₂)⟩
          have dp := hdR p hpR; have dq := hdR q hqR
          have hz1nU : z₁ ≠ u₁ ∧ z₁ ≠ u₂ := by
            have h := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz₁).1).2
            rw [hUeq, Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
          have hz2nU : z₂ ≠ u₁ ∧ z₂ ≠ u₂ := by
            have h := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz₂).1).2
            rw [hUeq, Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
          have ⟨hM3, hM3c⟩ := isMatching_three hpqA hu1z1 hu2z2
            (by simp [Finset.disjoint_left, dp.1, dp.2.2.1, dq.1, dq.2.2.1])
            (by simp [Finset.disjoint_left, dp.2.1, dp.2.2.2, dq.2.1, dq.2.2.2])
            (by simp [Finset.disjoint_left, hu12, hz2nU.1.symm, hz1nU.2, hz12])
          have hnu3 : 3 ≤ matchingNumber L := hM3c ▸ Finset.le_sup (f := Finset.card)
            (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM3.1, hM3⟩)
          omega
      · -- `U.card = 3`: `Iso.card = 5` (5-IS!), show `matchingNumber L ≥ 3` (or `L` bipartite), so `α + ν ≥ 8`!
        let Iso : Finset W := (Finset.univ \ U).filter fun v => ∀ w : W, L.Adj v w → w ∈ U
        have hIso_c' : Iso.card = ((Finset.univ \ U).filter fun v => ∀ w : W, L.Adj v w → w ∈ U).card := rfl
        have hIso5 : Iso.card = 5 := by omega
        have halpha5 : 5 ≤ indepNum L := hIso5 ▸ card_le_indepNum hIso_ind
        have hIso_eq : Iso = Finset.univ \ U :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hcard, hUc, hIso5])
        obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hUeq⟩ := Finset.card_eq_three.mp hUc
        -- Check if any `u ∈ U` has NO neighbor in `Iso`: if so, `L` is bipartite!
        by_cases hzero : ∃ u ∈ U, ∀ z ∈ Iso, ¬ L.Adj u z
        · obtain ⟨u, huU, huno⟩ := hzero
          have hpair_eq : (U.erase u).card = 2 := by rw [Finset.card_erase_of_mem huU, hUc]
          obtain ⟨a, b, hab, her⟩ := Finset.card_eq_two.mp hpair_eq
          have hNz : ∀ z ∈ Iso, L.neighborFinset z = {a, b} := fun z hz =>
            Finset.eq_of_subset_of_card_le
              (fun w hw => by
                have hzw := (SimpleGraph.mem_neighborFinset L z w).mp hw
                have hwU : w ∈ U := hIso_nbr z hz w hzw
                have hwu : w ≠ u := fun e => huno z hz (e ▸ hzw.symm)
                exact her ▸ Finset.mem_erase.mpr ⟨hwu, hwU⟩)
              (by rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hab]; exact hdeg z)
          obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < Iso.card)
          have hnab : ¬ L.Adj a b := fun hadj =>
            htf {z₀, a, b} (SimpleGraph.is3Clique_iff.mpr ⟨z₀, a, b,
              (SimpleGraph.mem_neighborFinset L z₀ a).mp (hNz z₀ hz₀ ▸ by simp),
              (SimpleGraph.mem_neighborFinset L z₀ b).mp (hNz z₀ hz₀ ▸ by simp), hadj, rfl⟩)
          refine bipartite_hasLinkMatchingCover L hne (fun x => decide (x = a ∨ x = b)) fun x y hxy heq => ?_
          have hiff : (x = a ∨ x = b) ↔ (y = a ∨ y = b) := decide_eq_decide.mp heq
          by_cases hx : x = a ∨ x = b
          · have hy := hiff.mp hx
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact L.loopless.irrefl _ hxy
            · exact hnab hxy
            · exact hnab hxy.symm
            · exact L.loopless.irrefl _ hxy
          · have hy := fun h => hx (hiff.mpr h)
            have hmem : ∀ z : W, ¬ (z = a ∨ z = b) → z = u ∨ z ∈ Iso := fun z hz => by
              by_cases hzU : z ∈ U
              · by_cases hzu : z = u
                · exact Or.inl hzu
                · have : z ∈ ({a, b} : Finset W) := her ▸ Finset.mem_erase.mpr ⟨hzu, hzU⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact (hz this).elim
              · exact Or.inr (hIso_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzU⟩)
            rcases hmem x hx with rfl | hxI <;> rcases hmem y hy with rfl | hyI
            · exact L.loopless.irrefl _ hxy
            · exact huno y hyI hxy
            · exact huno x hxI hxy.symm
            · exact hIso_ind x hxI y hyI hxy
        · -- Every `u ∈ U` has ≥ 1 neighbor in `Iso`, and any two `u_i, u_j` have `|N_Iso(u_i) ∪ N_Iso(u_j)| ≥ 2`
          -- (else ≥ 4 vertices of `Iso` only touch the third `u_k`, violating `deg ≥ 2`!): construct a 3-matching!
          push Not at hzero
          have hpair_ge2 : ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
              2 ≤ (Iso.filter fun z => L.Adj a z ∨ L.Adj b z).card := by
            intro a ha b hb hab
            by_contra hlt
            have hrem_pos : 0 < (Iso.filter fun z => ¬ (L.Adj a z ∨ L.Adj b z)).card := by
              have hsp := Finset.card_filter_add_card_filter_not (s := Iso) (p := fun z => L.Adj a z ∨ L.Adj b z)
              omega
            obtain ⟨z, hz⟩ := Finset.card_pos.mp hrem_pos
            obtain ⟨hzI, hna⟩ := Finset.mem_filter.mp hz
            push Not at hna
            have hsub : L.neighborFinset z ⊆ (U.erase a).erase b := fun w hw => by
              have hzw := (SimpleGraph.mem_neighborFinset L z w).mp hw
              exact Finset.mem_erase.mpr ⟨fun e => hna.2 (e ▸ hzw.symm),
                Finset.mem_erase.mpr ⟨fun e => hna.1 (e ▸ hzw.symm), hIso_nbr z hzI w hzw⟩⟩
            have hle := Finset.card_le_card hsub
            rw [SimpleGraph.card_neighborFinset_eq_degree,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
              Finset.card_erase_of_mem ha, hUc] at hle
            have := hdeg z; omega
          -- Explicit 3-matching from `{u₁, u₂, u₃}` into `Iso`:
          have hexM3 : ∃ z₁ ∈ Iso, ∃ z₂ ∈ Iso, ∃ z₃ ∈ Iso,
              z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧ L.Adj u₁ z₁ ∧ L.Adj u₂ z₂ ∧ L.Adj u₃ z₃ := by
            obtain ⟨z₁, hz₁I, h1z1⟩ := hzero u₁ (hUeq ▸ by simp)
            by_cases h2other : ∃ z₂ ∈ Iso, z₂ ≠ z₁ ∧ L.Adj u₂ z₂
            · obtain ⟨z₂, hz₂I, hz21, h2z2⟩ := h2other
              by_cases h3other : ∃ z₃ ∈ Iso, z₃ ≠ z₁ ∧ z₃ ≠ z₂ ∧ L.Adj u₃ z₃
              · obtain ⟨z₃, hz₃I, hz31, hz32, h3z3⟩ := h3other
                exact ⟨z₁, hz₁I, z₂, hz₂I, z₃, hz₃I, hz21.symm, hz31.symm, hz32.symm, h1z1, h2z2, h3z3⟩
              · -- `N_Iso(u₃) ⊆ {z₁, z₂}`: pick `z₃ ∈ Iso \ {z₁, z₂}` (exists since `|Iso| = 5`),
                -- `z₃` has `deg ≥ 2` into `U`, so `z₃` touches BOTH `u₁` and `u₂`!
                push Not at h3other
                obtain ⟨w, hwI, h3w⟩ := hzero u₃ (hUeq ▸ by simp)
                have hrem3 : 3 ≤ (Iso \ {z₁, z₂}).card := by
                  rw [Finset.card_sdiff_of_subset (Finset.insert_subset hz₁I (Finset.singleton_subset_iff.mpr hz₂I)),
                    Finset.card_pair hz21.symm, hIso5]
                obtain ⟨z₃, hz₃⟩ := Finset.card_pos.mp (by omega : 0 < (Iso \ {z₁, z₂}).card)
                obtain ⟨hz₃I, hz₃n⟩ := Finset.mem_sdiff.mp hz₃
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz₃n
                have hnot3 : ¬ L.Adj u₃ z₃ := h3other z₃ hz₃I hz₃n.1 hz₃n.2
                have hNz3 : L.neighborFinset z₃ = {u₁, u₂} := by
                  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_)
                    (by rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hu12]; exact hdeg z₃)
                  have hxU := hUeq ▸ hIso_nbr z₃ hz₃I x ((SimpleGraph.mem_neighborFinset L z₃ x).mp hx)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hxU ⊢
                  rcases hxU with h1 | h2 | h3
                  · exact Or.inl h1
                  · exact Or.inr h2
                  · exact (hnot3 ((SimpleGraph.mem_neighborFinset L z₃ u₃).mp (h3 ▸ hx)).symm).elim
                have h1z3 : L.Adj u₁ z₃ := ((SimpleGraph.mem_neighborFinset L z₃ u₁).mp (hNz3 ▸ by simp)).symm
                have h2z3 : L.Adj u₂ z₃ := ((SimpleGraph.mem_neighborFinset L z₃ u₂).mp (hNz3 ▸ by simp)).symm
                by_cases hw1 : w = z₁
                · exact ⟨z₃, hz₃I, z₂, hz₂I, z₁, hz₁I, hz₃n.2, hz₃n.1, hz21, h1z3, h2z2, hw1 ▸ h3w⟩
                · have hw2 : w = z₂ := by by_contra hne; exact h3other w hwI hw1 hne h3w
                  exact ⟨z₁, hz₁I, z₃, hz₃I, z₂, hz₂I, Ne.symm hz₃n.1, hz21.symm, hz₃n.2, h1z1, h2z3, hw2 ▸ h3w⟩
            · -- `N_Iso(u₂) = {z₁}`! By `hpair_ge2 u₁ u₂`, `u₁` has another neighbor `z₁' ≠ z₁` in `Iso`,
              -- and by `hpair_ge2 u₂ u₃`, `u₃` has another neighbor `z₃ ≠ z₁` in `Iso`!
              push Not at h2other
              obtain ⟨w, hwI, h2w⟩ := hzero u₂ (hUeq ▸ by simp)
              have hw1 : w = z₁ := by by_contra hne; exact h2other w hwI hne h2w
              have h2z1 : L.Adj u₂ z₁ := hw1 ▸ h2w
              have hrem4 : 4 ≤ (Iso.erase z₁).card := by rw [Finset.card_erase_of_mem hz₁I, hIso5]
              obtain ⟨z₂, hz₂, z₃, hz₃, hz23⟩ := Finset.one_lt_card.mp (by omega : 1 < (Iso.erase z₁).card)
              -- Every `z ∈ Iso.erase z₁` avoids `u₂`, so by `deg ≥ 2` it touches BOTH `u₁` and `u₃`!
              have h13_all : ∀ z ∈ Iso.erase z₁, L.Adj u₁ z ∧ L.Adj u₃ z := fun z hz => by
                obtain ⟨hz1ne, hzI⟩ := Finset.mem_erase.mp hz
                have hn2 : ¬ L.Adj u₂ z := h2other z hzI hz1ne
                have hNz : L.neighborFinset z = {u₁, u₃} := by
                  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_)
                    (by rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hu13]; exact hdeg z)
                  have hxU := hUeq ▸ hIso_nbr z hzI x ((SimpleGraph.mem_neighborFinset L z x).mp hx)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hxU ⊢
                  rcases hxU with h1 | h2 | h3
                  · exact Or.inl h1
                  · exact (hn2 ((SimpleGraph.mem_neighborFinset L z u₂).mp (h2 ▸ hx)).symm).elim
                  · exact Or.inr h3
                exact ⟨((SimpleGraph.mem_neighborFinset L z u₁).mp (hNz ▸ by simp)).symm,
                       ((SimpleGraph.mem_neighborFinset L z u₃).mp (hNz ▸ by simp)).symm⟩
              exact ⟨z₂, (Finset.mem_erase.mp hz₂).2, z₁, hz₁I, z₃, (Finset.mem_erase.mp hz₃).2,
                (Finset.mem_erase.mp hz₂).1, hz23, (Finset.mem_erase.mp hz₃).1.symm,
                (h13_all z₂ hz₂).1, h2z1, (h13_all z₃ hz₃).2⟩
          obtain ⟨z₁, hz₁I, z₂, hz₂I, z₃, hz₃I, hz12, hz13, hz23, ha1, ha2, ha3'⟩ := hexM3
          have hznU : ∀ z ∈ Iso, z ≠ u₁ ∧ z ≠ u₂ ∧ z ≠ u₃ := fun z hz => by
            have h := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
            rw [hUeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or] at h
            exact ⟨h.1, h.2.1, h.2.2⟩
          have d1 := hznU z₁ hz₁I; have d2 := hznU z₂ hz₂I; have d3 := hznU z₃ hz₃I
          have ⟨hM3, hM3c⟩ := isMatching_three ha1 ha2 ha3'
            (by simp [Finset.disjoint_left, hu12, d2.1.symm, d1.2.1, hz12])
            (by simp [Finset.disjoint_left, hu13, d3.1.symm, d1.2.2, hz13])
            (by simp [Finset.disjoint_left, hu23, d3.2.1.symm, d2.2.2, hz23])
          have hnu3 : 3 ≤ matchingNumber L := hM3c ▸ Finset.le_sup (f := Finset.card)
            (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM3.1, hM3⟩)
          omega

/-- **Universal `d ≤ 8` Triangle-Free Link Lemma (Theorem 3.2(1)):**
Every finite triangle-free simple graph `L` on at most `8` vertices with at least one edge
satisfies `HasLinkMatchingCover L`. -/
theorem triangleFree_card_le_eight_hasLinkMatchingCover {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hcard : Fintype.card W ≤ 8) (htf : L.CliqueFree 3)
    (hne : L.edgeFinset.Nonempty) :
    HasLinkMatchingCover L := by
  refine hasLinkMatchingCover_of_strip_isolated L hne fun S hScard hSne hSdeg hStf _ => ?_
  let LS := L.induce (S : Set W)
  have hcardS : Fintype.card (S : Set W) ≤ 8 := by
    have hcoe : Fintype.card (S : Set W) = S.card := Fintype.card_coe S; omega
  by_cases hle4 : Fintype.card (S : Set W) ≤ 4
  · exact card_le_four_hasLinkMatchingCover LS hle4 hSne
  · by_cases h1 : ∃ u : (S : Set W), LS.degree u = 1
    · obtain ⟨u, hu⟩ := h1; exact hasLinkMatchingCover_of_deg_one LS hu
    · push Not at h1
      have hdeg2 : ∀ u : (S : Set W), 2 ≤ LS.degree u := fun u => by
        have hge1 : 1 ≤ LS.degree u := hSdeg u; have hne1 : LS.degree u ≠ 1 := h1 u; omega
      have htfS : LS.CliqueFree 3 := hStf htf
      have hcases : Fintype.card (S : Set W) = 5 ∨ Fintype.card (S : Set W) = 6 ∨
          Fintype.card (S : Set W) = 7 ∨ Fintype.card (S : Set W) = 8 := by omega
      rcases hcases with h5 | h6 | h7 | h8
      · exact triangleFree_card_five_hasLinkMatchingCover LS h5 htfS hdeg2
      · exact triangleFree_card_six_hasLinkMatchingCover LS h6 htfS hdeg2
      · exact triangleFree_card_seven_hasLinkMatchingCover LS h7 htfS hdeg2
      · exact triangleFree_card_eight_hasLinkMatchingCover LS h8 htfS hdeg2

/-- **Theorem 3.2(2) — All $8$-Degenerate $K_4$-Free Hereditary Undirected Tuza:**
For EVERY finite `8`-degenerate `K₄`-free simple graph `G` (including all `tw ≤ 8`, `MAD < 9`,
`Δ ≤ 8` `K₄`-free graphs) and EVERY triangle subfamily `H`, `tauUndir G H ≤ 2 * nuUndir G H`. -/
theorem eightDegenerate_k4Free_hereditary_tuza_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h8 : IsKDegenerate G 8) (hk4 : G.CliqueFree 4) (H : Finset (UndirTri G)) :
    tauUndir G H ≤ 2 * nuUndir G H :=
  hereditary_tuza_le_two_of_link_step G (fun _ => True) (fun _ _ => trivial)
    (fun H' hH' _ => by
      obtain ⟨z, S, hScard, hclosed, hSne⟩ := exists_active_link_card_le h8 hH'
      refine ⟨z, hasLinkMatchingCover_of_closed_sub (triLink G H' z) S hclosed ?_⟩
      have htfS : ((triLink G H' z).induce (S : Set V)).CliqueFree 3 := fun s hs => by
        obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
        exact triLink_cliqueFree_three hk4 H' z {a.1, b.1, c.1}
          (SimpleGraph.is3Clique_iff.mpr ⟨a.1, b.1, c.1, hab, hac, hbc, rfl⟩)
      exact triangleFree_card_le_eight_hasLinkMatchingCover _
        (by have hcoe : Fintype.card (S : Set V) = S.card := Fintype.card_coe S; omega) htfS hSne)
    H trivial

/-- **Corollary — Partial $8$-Trees (`tw ≤ 8`) $K_4$-Free Hereditary Undirected Tuza.** -/
theorem partialEightTree_k4Free_hereditary_tuza_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h8 : IsPartialKTree G 8) (hk4 : G.CliqueFree 4) (H : Finset (UndirTri G)) :
    tauUndir G H ≤ 2 * nuUndir G H :=
  eightDegenerate_k4Free_hereditary_tuza_le_two (isKDegenerate_of_isPartialKTree h8) hk4 H

/-! ### Subcubic `n = 9` Triangle-Free Analytic Book Proof (Theorem 3.2(3)) -/

/-- **Every-Edge-Extends Lemma:** in any `9`-vertex triangle-free simple graph `L` with
`2 ≤ L.degree v ≤ 3` and `indepNum L = 4`, EVERY edge `s(u, v) ∈ E(L)` extends to a `4`-matching
of `L` (i.e. `L - {u, v}` has a `3`-matching). -/
lemma triangleFree_subcubic_card_nine_every_edge_extends {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hcard : Fintype.card W = 9) (htf : L.CliqueFree 3)
    (hdeg2 : ∀ v : W, 2 ≤ L.degree v) (hdeg3 : ∀ v : W, L.degree v ≤ 3)
    (halpha : indepNum L = 4) {u v : W} (huv : L.Adj u v) :
    ∃ M : Finset (Sym2 W), IsMatching L M ∧ M.card = 4 ∧ s(u, v) ∈ M := by
  have huv_ne : u ≠ v := L.ne_of_adj huv
  let L' := deleteVerts L ({u, v} : Finset W)
  have hL'_card : Fintype.card {x : W // x ∉ ({u, v} : Finset W)} = 7 := by
    rw [card_vertDel, hcard, Finset.card_pair huv_ne]
  -- By triangle-freeness, no vertex `x ∉ {u, v}` touches both `u` and `v`, so `δ(L') ≥ 1`.
  have hL'_deg1 : ∀ x : {x : W // x ∉ ({u, v} : Finset W)}, 1 ≤ L'.degree x := by
    intro x
    have hnotboth : ¬ (L.Adj x.1 u ∧ L.Adj x.1 v) := fun ⟨h1, h2⟩ =>
      htf {x.1, u, v} (SimpleGraph.is3Clique_iff.mpr ⟨x.1, u, v, h1, h2, huv, rfl⟩)
    have hhit_le1 : ((L.neighborFinset x.1) ∩ {u, v}).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have ha1 := (SimpleGraph.mem_neighborFinset L x.1 a).mp (Finset.mem_inter.mp ha).1
      have hb1 := (SimpleGraph.mem_neighborFinset L x.1 b).mp (Finset.mem_inter.mp hb).1
      have ha2 := (Finset.mem_inter.mp ha).2
      have hb2 := (Finset.mem_inter.mp hb).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha2 hb2
      rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
      · rfl
      · exact (hnotboth ⟨ha1, hb1⟩).elim
      · exact (hnotboth ⟨hb1, ha1⟩).elim
      · rfl
    have hdiff_ge1 : 1 ≤ ((L.neighborFinset x.1) \ {u, v}).card := by
      have hsp := Finset.card_sdiff_add_card_inter (L.neighborFinset x.1) {u, v}
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hsp
      have := hdeg2 x.1; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((L.neighborFinset x.1) \ {u, v}).card)
    obtain ⟨hyN, hynuv⟩ := Finset.mem_sdiff.mp hy
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨⟨y, hynuv⟩,
      (SimpleGraph.mem_neighborFinset L' x ⟨y, hynuv⟩).mpr ((SimpleGraph.mem_neighborFinset L x.1 y).mp hyN)⟩
  have hL'_deg3 : ∀ x : {x : W // x ∉ ({u, v} : Finset W)}, L'.degree x ≤ 3 := fun x => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    calc (L'.neighborFinset x).card
        ≤ (L.neighborFinset x.1).card := Finset.card_le_card_of_injOn Subtype.val
            (fun y hy => (SimpleGraph.mem_neighborFinset L _ _).mpr ((SimpleGraph.mem_neighborFinset L' _ _).mp hy))
            (fun _ _ _ _ h => Subtype.ext h)
      _ = L.degree x.1 := SimpleGraph.card_neighborFinset_eq_degree (G := L) x.1
      _ ≤ 3 := hdeg3 x.1
  -- Show `3 ≤ matchingNumber L'` via Tutte–Berge!
  have hnu3 : 3 ≤ matchingNumber L' := by
    by_contra hlt
    obtain ⟨B, hTB⟩ := tutte_berge_formula L'
    obtain ⟨hodd, hsum, hIso_c, hIso_nbr, hIso_ind⟩ := tutte_berge_singletons_and_odd3 L' B
    rw [hL'_card] at hTB hsum
    have hBle2 : B.card ≤ 2 := by omega
    interval_cases hBc : B.card
    · have hB0 : B = ∅ := Finset.card_eq_zero.mp hBc
      subst hB0
      have hS1_0 : ((Finset.univ \ (∅ : Finset _)).filter fun x => ∀ y, L'.Adj x y → y ∈ (∅ : Finset _)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hall
        obtain ⟨y, hy⟩ := Finset.card_pos.mp
          (show 0 < (L'.neighborFinset x).card by rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hL'_deg1 x; omega)
        exact Finset.notMem_empty y (hall y ((SimpleGraph.mem_neighborFinset L' x y).mp hy))
      omega
    · -- `B = {w}`: `S1 + S3 ≥ 4` and `S1 + 3 * S3 ≤ 6`, while `S1 ≤ L'.degree w ≤ 3`,
      -- forcing `S1 = 3, S3 = 1` and `L'.degree w = 3` (all 3 edges of `w` go to the 3 singletons!).
      -- Then the 3 singletons AND the 2 leaves of the 3-vertex `P₃` component (5 distinct vertices!)
      -- all have `L'.degree = 1`, hence each needs an edge to `{u, v}` — contradicting `|E({u, v}, L')| ≤ 4`!
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hBc
      let Iso : Finset {x : W // x ∉ ({u, v} : Finset W)} :=
        (Finset.univ \ {w}).filter fun x => ∀ y, L'.Adj x y → y ∈ ({w} : Finset _)
      have hIso_c' : Iso.card = ((Finset.univ \ {w}).filter fun x => ∀ y, L'.Adj x y → y ∈ ({w} : Finset _)).card := rfl
      have hIso_sub_w : Iso ⊆ L'.neighborFinset w := fun x hx => by
        obtain ⟨_, hall⟩ := Finset.mem_filter.mp hx
        obtain ⟨y, hy⟩ := Finset.card_pos.mp
          (show 0 < (L'.neighborFinset x).card by rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hL'_deg1 x; omega)
        have hxy := (SimpleGraph.mem_neighborFinset L' x y).mp hy
        have hyw : y = w := Finset.mem_singleton.mp (hall y hxy)
        exact (SimpleGraph.mem_neighborFinset L' w x).mpr (hyw ▸ hxy.symm)
      have hIso_le3 : Iso.card ≤ 3 :=
        (Finset.card_le_card hIso_sub_w).trans (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hL'_deg3 w)
      have hIso3 : Iso.card = 3 := by omega
      have hNw_eq : L'.neighborFinset w = Iso :=
        (Finset.eq_of_subset_of_card_le hIso_sub_w (by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hIso3]; exact hL'_deg3 w)).symm
      -- Every vertex in `Iso` has `L'.degree = 1` (only neighbor in `L'` is `w`)!
      have hIso_deg1 : ∀ x ∈ Iso, L'.degree x = 1 := fun x hx => by
        have hsub : L'.neighborFinset x ⊆ {w} := fun y hy =>
          (Finset.mem_filter.mp hx).2 y ((SimpleGraph.mem_neighborFinset L' x y).mp hy)
        have hle := (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_singleton w))
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
        have := hL'_deg1 x; omega
      -- The remaining `3` vertices `Rem := (Finset.univ \ {w}) \ Iso` have NO edge to `w` or `Iso`!
      let Rem : Finset {x : W // x ∉ ({u, v} : Finset W)} := (Finset.univ \ {w}) \ Iso
      have hRem3 : Rem.card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hL'_card,
          Finset.card_singleton, hIso3]
      have hRem_closed : ∀ x ∈ Rem, ∀ y, L'.Adj x y → y ∈ Rem := fun x hx y hxy => by
        have hyw : y ≠ w := fun e =>
          (Finset.mem_sdiff.mp hx).2 (hNw_eq ▸ (SimpleGraph.mem_neighborFinset L' w x).mpr (e ▸ hxy.symm))
        have hyI : y ∉ Iso := fun hyI =>
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 ((Finset.mem_filter.mp hyI).2 x hxy.symm)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, Finset.notMem_singleton.mpr hyw⟩, hyI⟩
      -- On 3 triangle-free vertices `Rem` with `δ ≥ 1`, at least 2 vertices have `L'.degree = 1`!
      obtain ⟨a, b, c, hab, hac, hbc, hReq⟩ := Finset.card_eq_three.mp hRem3
      have hL'_tf : L'.CliqueFree 3 := fun s hs => by
        obtain ⟨p, q, r, hpq, hpr, hqr, _⟩ := SimpleGraph.is3Clique_iff.mp hs
        exact htf {p.1, q.1, r.1} (SimpleGraph.is3Clique_iff.mpr ⟨p.1, q.1, r.1, hpq, hpr, hqr, rfl⟩)
      have hRem_two_deg1 : ∃ p ∈ Rem, ∃ q ∈ Rem, p ≠ q ∧ L'.degree p = 1 ∧ L'.degree q = 1 := by
        have hdeg_le2 : ∀ x ∈ Rem, L'.degree x ≤ 2 := fun x hx => by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hsub : L'.neighborFinset x ⊆ Rem.erase x := fun y hy =>
            Finset.mem_erase.mpr ⟨(L'.ne_of_adj ((SimpleGraph.mem_neighborFinset L' x y).mp hy)).symm,
              hRem_closed x hx y ((SimpleGraph.mem_neighborFinset L' x y).mp hy)⟩
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hx, hRem3])
        have hsum_le4 : L'.degree a + L'.degree b + L'.degree c ≤ 4 := by
          by_contra hgt
          -- If degree sum ≥ 5 on 3 vertices with max degree ≤ 2, it's 6 (all deg 2 ⇒ `K₃`) or 5 (impossible parity)!
          have hpar : Even (L'.degree a + L'.degree b + L'.degree c) := by
            have h1 : L'.degree a + L'.degree b + L'.degree c = ∑ x ∈ Rem, L'.degree x := by
              rw [hReq, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; omega
            -- Use `sum_incident_eq_two_inner_add_cut` on `Rem` (with `cutEdges L' Rem = ∅`)!
            have hcut0 : cutEdges L' Rem = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
              obtain ⟨heL, p, hp, q, hqN, rfl⟩ := mem_cutEdges.mp he
              exact hqN (hRem_closed p hp q (SimpleGraph.mem_edgeFinset.mp heL))
            have hhs := sum_incident_eq_two_inner_add_cut L' Rem (fun _ => (1 : ℕ))
            simp only [Finset.sum_const, smul_eq_mul, mul_one, hcut0, Finset.card_empty, add_zero] at hhs
            have hdeg_inc : ∀ x : {x : W // x ∉ ({u, v} : Finset W)}, (incidentEdges L' x).card = L'.degree x := fun x => by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              refine Finset.card_bij (fun e _ => if h : ∃ y, e = s(x, y) then h.choose else x) ?_ ?_ ?_
              · intro e he
                obtain ⟨heL, hxe⟩ := mem_incidentEdges.mp he
                induction e using Sym2.ind with | h p q =>
                have hpq : L'.Adj p q := SimpleGraph.mem_edgeFinset.mp heL
                have hex : ∃ y, s(p, q) = s(x, y) := by
                  rcases Sym2.mem_iff.mp hxe with rfl | rfl
                  · exact ⟨q, rfl⟩
                  · exact ⟨p, Sym2.eq_swap⟩
                rw [dite_eq_left hex]
                have heq := hex.choose_spec
                have hxa : L'.Adj x hex.choose := by
                  have : s(x, hex.choose) ∈ L'.edgeFinset := heq ▸ heL
                  exact SimpleGraph.mem_edgeFinset.mp this
                exact (SimpleGraph.mem_neighborFinset L' x _).mpr hxa
              · intro e₁ h1 e₂ h2 hEq
                obtain ⟨he1L, hx1⟩ := mem_incidentEdges.mp h1
                obtain ⟨he2L, hx2⟩ := mem_incidentEdges.mp h2
                have hex1 : ∃ y, e₁ = s(x, y) := by
                  induction e₁ using Sym2.ind with | h p q =>
                  rcases Sym2.mem_iff.mp hx1 with rfl | rfl; exact ⟨q, rfl⟩; exact ⟨p, Sym2.eq_swap⟩
                have hex2 : ∃ y, e₂ = s(x, y) := by
                  induction e₂ using Sym2.ind with | h p q =>
                  rcases Sym2.mem_iff.mp hx2 with rfl | rfl; exact ⟨q, rfl⟩; exact ⟨p, Sym2.eq_swap⟩
                rw [dite_eq_left hex1, dite_eq_left hex2] at hEq
                exact hex1.choose_spec.trans (by rw [hEq]; exact hex2.choose_spec.symm)
              · intro y hy
                have hxy : L'.Adj x y := (SimpleGraph.mem_neighborFinset L' x y).mp hy
                refine ⟨s(x, y), mem_incidentEdges.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hxy, Sym2.mem_mk_left _ _⟩, ?_⟩
                have hex : ∃ z, s(x, y) = s(x, z) := ⟨y, rfl⟩
                rw [dite_eq_left hex]
                rcases Sym2.eq_iff.mp hex.choose_spec with ⟨_, h⟩ | ⟨_, h2⟩
                · exact h.symm
                · exact (L'.ne_of_adj hxy h2.symm).elim
            have hsum_eq : ∑ x ∈ Rem, L'.degree x = 2 * (innerEdges L' Rem).card := by
              rw [← hhs]; exact Finset.sum_congr rfl fun x _ => (hdeg_inc x).symm
            exact ⟨(innerEdges L' Rem).card, by omega⟩
          have ha2 := hdeg_le2 a (hReq ▸ by simp)
          have hb2 := hdeg_le2 b (hReq ▸ by simp)
          have hc2 := hdeg_le2 c (hReq ▸ by simp)
          have hall2 : L'.degree a = 2 ∧ L'.degree b = 2 ∧ L'.degree c = 2 := by
            obtain ⟨m, hm⟩ := hpar; omega
          have ha_eq : L'.neighborFinset a = {b, c} :=
            Finset.eq_of_subset_of_card_le
              (fun y hy => by
                have hyR := hRem_closed a (hReq ▸ by simp) y ((SimpleGraph.mem_neighborFinset L' a y).mp hy)
                have hya : y ≠ a := (L'.ne_of_adj ((SimpleGraph.mem_neighborFinset L' a y).mp hy)).symm
                rw [hReq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hyR
                simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
              (by rw [SimpleGraph.card_neighborFinset_eq_degree, hall2.1, Finset.card_pair hbc])
          have hb_eq : L'.neighborFinset b = {a, c} :=
            Finset.eq_of_subset_of_card_le
              (fun y hy => by
                have hyR := hRem_closed b (hReq ▸ by simp) y ((SimpleGraph.mem_neighborFinset L' b y).mp hy)
                have hyb : y ≠ b := (L'.ne_of_adj ((SimpleGraph.mem_neighborFinset L' b y).mp hy)).symm
                rw [hReq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hyR
                simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
              (by rw [SimpleGraph.card_neighborFinset_eq_degree, hall2.2.1, Finset.card_pair hac])
          exact hL'_tf {a, b, c} (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c,
            (SimpleGraph.mem_neighborFinset L' a b).mp (ha_eq ▸ by simp),
            (SimpleGraph.mem_neighborFinset L' a c).mp (ha_eq ▸ by simp),
            (SimpleGraph.mem_neighborFinset L' b c).mp (hb_eq ▸ by simp), rfl⟩)
        have ha1 := hL'_deg1 a; have hb1 := hL'_deg1 b; have hc1 := hL'_deg1 c
        by_cases hda : L'.degree a = 1
        · by_cases hdb : L'.degree b = 1
          · exact ⟨a, hReq ▸ by simp, b, hReq ▸ by simp, hab, hda, hdb⟩
          · exact ⟨a, hReq ▸ by simp, c, hReq ▸ by simp, hac, hda, by omega⟩
        · exact ⟨b, hReq ▸ by simp, c, hReq ▸ by simp, hbc, by omega, by omega⟩
      obtain ⟨p, hpR, q, hqR, hpq, hp1, hq1⟩ := hRem_two_deg1
      -- Now `D1 := insert p (insert q Iso)` has `5` distinct vertices of `L'`, each with `L'.degree = 1`,
      -- so each must be adjacent in `L` to `u` or `v`!
      let D1 : Finset {x : W // x ∉ ({u, v} : Finset W)} := insert p (insert q Iso)
      have hD1_card : D1.card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hpq, (Finset.mem_sdiff.mp hpR).2]),
          Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hqR).2, hIso3]
      have hD1_hit : ∀ x ∈ D1, L.Adj u x.1 ∨ L.Adj v x.1 := fun x hx => by
        have hx1 : L'.degree x = 1 := by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hp1
          · rcases Finset.mem_insert.mp hx1 with rfl | hxI
            · exact hq1
            · exact hIso_deg1 x hxI
        by_contra hno; push Not at hno
        have hsub : L.neighborFinset x.1 ⊆ (L'.neighborFinset x).image Subtype.val := fun y hy => by
          have hxy : L.Adj x.1 y := (SimpleGraph.mem_neighborFinset L x.1 y).mp hy
          have hynuv : y ∉ ({u, v} : Finset W) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun e => hno.1 (e ▸ hxy.symm), fun e => hno.2 (e ▸ hxy.symm)⟩
          exact Finset.mem_image.mpr ⟨⟨y, hynuv⟩, (SimpleGraph.mem_neighborFinset L' x ⟨y, hynuv⟩).mpr hxy, rfl⟩
        have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree, hx1] at hle
        have := hdeg2 x.1; omega
      have hD1_sub : D1.image Subtype.val ⊆ ((L.neighborFinset u).erase v) ∪ ((L.neighborFinset v).erase u) := by
        intro z hz
        obtain ⟨x, hxD, rfl⟩ := Finset.mem_image.mp hz
        have hxnuv := x.2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnuv
        rcases hD1_hit x hxD with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxnuv.2, (SimpleGraph.mem_neighborFinset L u x.1).mpr h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxnuv.1, (SimpleGraph.mem_neighborFinset L v x.1).mpr h2⟩)
      have hu2 : ((L.neighborFinset u).erase v).card ≤ 2 := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset L u v).mpr huv),
          SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg3 u; omega
      have hv2 : ((L.neighborFinset v).erase u).card ≤ 2 := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset L v u).mpr huv.symm),
          SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg3 v; omega
      have hle4 : (D1.image Subtype.val).card ≤ 4 :=
        (Finset.card_le_card hD1_sub).trans ((Finset.card_union_le _ _).trans (by omega))
      rw [Finset.card_image_of_injective D1 Subtype.val_injective, hD1_card] at hle4
      omega
    · -- `B.card = 2`: `S1 = 5` ⇒ `Iso` lifted to `W` is a `5`-IS in `L`, contradicting `indepNum L = 4`!
      let Iso := (Finset.univ \ B).filter fun x => ∀ y, L'.Adj x y → y ∈ B
      have hIso_c' : Iso.card = ((Finset.univ \ B).filter fun x => ∀ y, L'.Adj x y → y ∈ B).card := rfl
      have hIso5 : Iso.card = 5 := by omega
      have hind5 : ∀ a ∈ Iso.image Subtype.val, ∀ b ∈ Iso.image Subtype.val, ¬ L.Adj a b := fun a ha b hb hab => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        exact hIso_ind x hx y hy hab
      have hle := card_le_indepNum hind5
      rw [Finset.card_image_of_injective Iso Subtype.val_injective, hIso5, halpha] at hle
      omega
  -- Lift a 3-matching `M'` of `L'` and insert `s(u, v)` to get a 4-matching of `L`!
  have hMne_set : (L'.edgeFinset.powerset.filter (IsMatching L')).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), IsMatching.empty L'⟩⟩
  obtain ⟨M', hM'_mem, hM'_eq⟩ := Finset.exists_mem_eq_sup _ hMne_set Finset.card
  have hM' : IsMatching L' M' := (Finset.mem_filter.mp hM'_mem).2
  have hM'_card : 3 ≤ M'.card := by rw [← hM'_eq]; exact hnu3
  obtain ⟨M3, hM3_sub, hM3_card⟩ := Finset.exists_subset_card_eq hM'_card
  have hM3 : IsMatching L' M3 := hM'.subset hM3_sub
  let Mlift : Finset (Sym2 W) := M3.image (Sym2.map Subtype.val)
  have hMlift_card : Mlift.card = 3 :=
    (Finset.card_image_of_injective M3 (Sym2.map.injective Subtype.val_injective)).trans hM3_card
  have huv_not : s(u, v) ∉ Mlift := fun hm => by
    obtain ⟨e', _, heq⟩ := Finset.mem_image.mp hm
    have hum : u ∈ Sym2.map Subtype.val e' := heq ▸ Sym2.mem_mk_left u v
    obtain ⟨a, _, ha⟩ := Sym2.mem_map.mp hum
    exact a.2 (by rw [ha]; simp)
  refine ⟨insert s(u, v) Mlift, ⟨?_, ?_⟩, by rw [Finset.card_insert_of_notMem huv_not, hMlift_card],
    Finset.mem_insert_self _ _⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | h'
    · exact SimpleGraph.mem_edgeFinset.mpr huv
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp h'
      induction e' using Sym2.ind with | h a b =>
      have hadj : L'.Adj a b := SimpleGraph.mem_edgeFinset.mp (hM3.1 he')
      exact SimpleGraph.mem_edgeFinset.mpr hadj
  · intro x
    refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
    obtain ⟨h1M, hx1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2M, hx2⟩ := Finset.mem_filter.mp h2
    rcases Finset.mem_insert.mp h1M with rfl | h1' <;> rcases Finset.mem_insert.mp h2M with rfl | h2'
    · rfl
    · exfalso
      obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp h2'
      obtain ⟨a, _, ha⟩ := Sym2.mem_map.mp hx2
      rcases Sym2.mem_iff.mp hx1 with rfl | rfl
      · exact a.2 (by rw [ha]; simp)
      · exact a.2 (by rw [ha]; simp)
    · exfalso
      obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp h1'
      obtain ⟨a, _, ha⟩ := Sym2.mem_map.mp hx1
      rcases Sym2.mem_iff.mp hx2 with rfl | rfl
      · exact a.2 (by rw [ha]; simp)
      · exact a.2 (by rw [ha]; simp)
    · obtain ⟨f₁, hf1, rfl⟩ := Finset.mem_image.mp h1'
      obtain ⟨f₂, hf2, rfl⟩ := Finset.mem_image.mp h2'
      obtain ⟨a₁, ha1, ha1e⟩ := Sym2.mem_map.mp hx1
      obtain ⟨a₂, ha2, ha2e⟩ := Sym2.mem_map.mp hx2
      have haeq : a₁ = a₂ := Subtype.ext (ha1e.trans ha2e.symm)
      exact congrArg _ (hM3.edge_unique hf1 hf2 ha1 (haeq ▸ ha2))

/-- **Analytic `n = 9` Subcubic Triangle-Free Link Theorem (Theorem 3.2(3)):**
Every `9`-vertex triangle-free simple graph `L` with `2 ≤ L.degree v ≤ 3` satisfies
`HasLinkMatchingCover L` (pure analytic proof via Staton's `5 / 14`, Tutte–Berge, Every-Edge-Extends,
and the crossing `2 + 2` partition construction). -/
lemma triangleFree_subcubic_card_nine_hasLinkMatchingCover {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hcard : Fintype.card W = 9) (htf : L.CliqueFree 3)
    (hdeg2 : ∀ v : W, 2 ≤ L.degree v) (hdeg3 : ∀ v : W, L.degree v ≤ 3) :
    HasLinkMatchingCover L := by
  have hne : L.edgeFinset.Nonempty := by
    obtain ⟨v⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (show 0 < (L.neighborFinset v).card by rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg2 v; omega)
    exact ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset L v w).mp hw)⟩
  -- Step 1: Staton's 5/14 theorem gives `5 * 9 = 45 ≤ 14 * indepNum L`, hence `4 ≤ indepNum L`.
  have halpha4 : 4 ≤ indepNum L := by
    have hst := staton_subcubic_triangleFree_indep L htf hdeg3
    rw [hcard] at hst; omega
  -- Step 2: Tutte–Berge gives `4 ≤ matchingNumber L`!
  have hnu4 : 4 ≤ matchingNumber L := by
    by_contra hlt
    obtain ⟨U, hTB⟩ := tutte_berge_formula L
    obtain ⟨hodd, hsum, hIso_c, hIso_nbr, _⟩ := tutte_berge_singletons_and_odd3 L U
    rw [hcard] at hTB hsum
    have hUle3 : U.card ≤ 3 := by omega
    interval_cases hUc : U.card
    · have hU0 : U = ∅ := Finset.card_eq_zero.mp hUc
      subst hU0
      have hodd_ge3 : 3 ≤ oddComponents (deleteVerts L ∅) := by omega
      have htf' : (deleteVerts L ∅).CliqueFree 3 := fun s hs => by
        obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
        exact htf {a.1, b.1, c.1} (SimpleGraph.is3Clique_iff.mpr ⟨a.1, b.1, c.1, hab, hac, hbc, rfl⟩)
      have hdeg' : ∀ x : {v : W // v ∉ (∅ : Finset W)}, 2 ≤ (deleteVerts L ∅).degree x := fun x => by
        have : (deleteVerts L ∅).degree x = L.degree x.1 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_bij (fun y _ => y.1)
            (fun y hy => (SimpleGraph.mem_neighborFinset L _ _).mpr ((SimpleGraph.mem_neighborFinset (deleteVerts L ∅) _ _).mp hy))
            (fun _ _ _ _ h => Subtype.ext h)
            (fun y hy => ⟨⟨y, Finset.notMem_empty y⟩, (SimpleGraph.mem_neighborFinset (deleteVerts L ∅) _ _).mpr
              ((SimpleGraph.mem_neighborFinset L _ _).mp hy), rfl⟩)
        rw [this]; exact hdeg2 x.1
      have hsum5 : 5 * oddComponents (deleteVerts L ∅) ≤ Fintype.card {v : W // v ∉ (∅ : Finset W)} := by
        rw [← sum_compVerts_card]
        calc 5 * oddComponents (deleteVerts L ∅)
            = ∑ _C ∈ Finset.univ.filter (fun C : (deleteVerts L ∅).ConnectedComponent => Odd (compVerts (deleteVerts L ∅) C).card), 5 := by
                simp [oddComponents, mul_comm]
          _ ≤ ∑ C ∈ Finset.univ.filter (fun C : (deleteVerts L ∅).ConnectedComponent => Odd (compVerts (deleteVerts L ∅) C).card),
                (compVerts (deleteVerts L ∅) C).card :=
                Finset.sum_le_sum fun C hC => oddComp_card_ge_five_of_minDeg_two _ htf' hdeg' C (Finset.mem_filter.mp hC).2
          _ ≤ ∑ C : (deleteVerts L ∅).ConnectedComponent, (compVerts (deleteVerts L ∅) C).card :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [card_vertDel, Finset.card_empty, hcard] at hsum5; omega
    · have hS1_0 := deleteVerts_S1_zero_of_card_one L hdeg2 hUc
      omega
    · -- `U.card = 2`: `S1 + S3 ≥ 5` and `S1 + 3 * S3 ≤ 7` ⇒ `S1 ≥ 4`, so `|E(Iso, U)| ≥ 8 > 6 = 2 * 3`!
      let Iso : Finset W := (Finset.univ \ U).filter fun v => ∀ w : W, L.Adj v w → w ∈ U
      have hIso_c' : Iso.card = ((Finset.univ \ U).filter fun v => ∀ w : W, L.Adj v w → w ∈ U).card := rfl
      have hIso4 : 4 ≤ Iso.card := by omega
      have h8 : 8 ≤ ∑ z ∈ Iso, (U.filter (L.Adj z)).card := by
        calc 8 ≤ 2 * Iso.card := by omega
          _ = ∑ _z ∈ Iso, 2 := by simp [mul_comm]
          _ ≤ ∑ z ∈ Iso, (U.filter (L.Adj z)).card := Finset.sum_le_sum fun z hz => by
              have hsub : L.neighborFinset z ⊆ U.filter (L.Adj z) := fun w hw =>
                Finset.mem_filter.mpr ⟨hIso_nbr z hz w ((SimpleGraph.mem_neighborFinset L z w).mp hw),
                  (SimpleGraph.mem_neighborFinset L z w).mp hw⟩
              have hle := Finset.card_le_card hsub
              rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
              exact (hdeg2 z).trans hle
      have hle6 : ∑ z ∈ Iso, (U.filter (L.Adj z)).card ≤ 6 := by
        calc ∑ z ∈ Iso, (U.filter (L.Adj z)).card
            = ∑ z ∈ Iso, ∑ u ∈ U, if L.Adj z u then 1 else 0 := Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
          _ = ∑ u ∈ U, ∑ z ∈ Iso, if L.Adj u z then 1 else 0 := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [L.adj_comm]
          _ = ∑ u ∈ U, (Iso.filter (L.Adj u)).card := Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
          _ ≤ ∑ u ∈ U, L.degree u := Finset.sum_le_sum fun u _ => by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_le_card fun z hz => (SimpleGraph.mem_neighborFinset L u z).mpr (Finset.mem_filter.mp hz).2
          _ ≤ ∑ _u ∈ U, 3 := Finset.sum_le_sum fun u _ => hdeg3 u
          _ = 6 := by rw [Finset.sum_const, hUc]; rfl
      omega
    · -- `U.card = 3`: `S1 = 6` ⇒ `|E(Iso, U)| ≥ 12 > 9 = 3 * 3`!
      let Iso : Finset W := (Finset.univ \ U).filter fun v => ∀ w : W, L.Adj v w → w ∈ U
      have hIso_c' : Iso.card = ((Finset.univ \ U).filter fun v => ∀ w : W, L.Adj v w → w ∈ U).card := rfl
      have hIso6 : 6 ≤ Iso.card := by omega
      have h12 : 12 ≤ ∑ z ∈ Iso, (U.filter (L.Adj z)).card := by
        calc 12 ≤ 2 * Iso.card := by omega
          _ = ∑ _z ∈ Iso, 2 := by simp [mul_comm]
          _ ≤ ∑ z ∈ Iso, (U.filter (L.Adj z)).card := Finset.sum_le_sum fun z hz => by
              have hsub : L.neighborFinset z ⊆ U.filter (L.Adj z) := fun w hw =>
                Finset.mem_filter.mpr ⟨hIso_nbr z hz w ((SimpleGraph.mem_neighborFinset L z w).mp hw),
                  (SimpleGraph.mem_neighborFinset L z w).mp hw⟩
              have hle := Finset.card_le_card hsub
              rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
              exact (hdeg2 z).trans hle
      have hle9 : ∑ z ∈ Iso, (U.filter (L.Adj z)).card ≤ 9 := by
        calc ∑ z ∈ Iso, (U.filter (L.Adj z)).card
            = ∑ z ∈ Iso, ∑ u ∈ U, if L.Adj z u then 1 else 0 := Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
          _ = ∑ u ∈ U, ∑ z ∈ Iso, if L.Adj u z then 1 else 0 := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [L.adj_comm]
          _ = ∑ u ∈ U, (Iso.filter (L.Adj u)).card := Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
          _ ≤ ∑ u ∈ U, L.degree u := Finset.sum_le_sum fun u _ => by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_le_card fun z hz => (SimpleGraph.mem_neighborFinset L u z).mpr (Finset.mem_filter.mp hz).2
          _ ≤ ∑ _u ∈ U, 3 := Finset.sum_le_sum fun u _ => hdeg3 u
          _ = 9 := by rw [Finset.sum_const, hUc]; rfl
      omega
  -- Step 3: If `5 ≤ indepNum L`, then `α + ν ≥ 9`, done immediately!
  by_cases ha5 : 5 ≤ indepNum L
  · exact hasLinkMatchingCover_of_card_le_indep_add_matching L hne (by omega)
  have halpha : indepNum L = 4 := by omega
  -- Step 4: Case A — if some 4-IS `I` and some `s ∉ I` satisfy `deg_I(s) ≤ 1`, Every-Edge-Extends wins!
  by_cases hCaseA : ∃ (I : Finset W), I.card = 4 ∧ (∀ a ∈ I, ∀ b ∈ I, ¬ L.Adj a b) ∧
      ∃ s : W, s ∉ I ∧ (I.filter (L.Adj s)).card ≤ 1
  · obtain ⟨I, hIc, hIind, s, hsI, hsdeg⟩ := hCaseA
    have hspos : 1 ≤ (I.filter (L.Adj s)).card := by
      by_contra h0
      have hna : ∀ a ∈ I, ¬ L.Adj s a := fun a ha hadj => by
        have := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hadj⟩⟩; omega
      have hind5 : ∀ a ∈ insert s I, ∀ b ∈ insert s I, ¬ L.Adj a b := fun a ha b hb => by
        rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact L.loopless.irrefl _
        · exact hna b hb'
        · exact fun h => hna a ha' h.symm
        · exact hIind a ha' b hb'
      have hle := card_le_indepNum hind5
      rw [Finset.card_insert_of_notMem hsI, hIc, halpha] at hle; omega
    obtain ⟨i₀, hi0_eq⟩ := Finset.card_eq_one.mp (by omega : (I.filter (L.Adj s)).card = 1)
    have hsi0 : L.Adj s i₀ := (Finset.mem_filter.mp (hi0_eq ▸ Finset.mem_singleton_self i₀)).2
    obtain ⟨M, hM, hMc, hsi0M⟩ :=
      triangleFree_subcubic_card_nine_every_edge_extends L hcard htf hdeg2 hdeg3 halpha hsi0
    refine hasLinkMatchingCover_of_matching_indep_cover L M (insert s I) hM
      (Finset.card_pos.mp (by omega)) (by rw [Finset.card_insert_of_notMem hsI, hIc, hMc, hcard]) ?_
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxI <;> rcases Finset.mem_insert.mp hy with rfl | hyI
    · exact (L.loopless.irrefl _ hxy).elim
    · have hy0 : y = i₀ := Finset.mem_singleton.mp (hi0_eq ▸ Finset.mem_filter.mpr ⟨hyI, hxy⟩)
      exact hy0 ▸ hsi0M
    · have hx0 : x = i₀ := Finset.mem_singleton.mp (hi0_eq ▸ Finset.mem_filter.mpr ⟨hxI, hxy.symm⟩)
      rw [hx0, Sym2.eq_swap]; exact hsi0M
    · exact (hIind x hxI y hyI hxy).elim
  · -- Step 5: Case B — EVERY 4-IS `I` satisfies `∀ s ∉ I, 2 ≤ deg_I(s)`!
    push Not at hCaseA
    obtain ⟨I, hIind, hIc⟩ := exists_maxIndep L
    rw [halpha] at hIc
    let S : Finset W := Finset.univ \ I
    have hS5 : S.card = 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hcard, hIc]
    have hdegI_ge2 : ∀ s ∈ S, 2 ≤ (I.filter (L.Adj s)).card := fun s hs =>
      hCaseA I hIc hIind s (Finset.mem_sdiff.mp hs).2
    -- Every `s ∈ S` has `deg_S(s) ≤ 1` (since `deg_I(s) ≥ 2` and `deg_L(s) ≤ 3`)!
    have hdegS_le1 : ∀ s ∈ S, (S.filter (L.Adj s)).card ≤ 1 := fun s hs => by
      have hdisj : Disjoint (I.filter (L.Adj s)) (S.filter (L.Adj s)) :=
        Finset.disjoint_left.mpr fun w h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      have hsub : I.filter (L.Adj s) ∪ S.filter (L.Adj s) ⊆ L.neighborFinset s := fun w hw => by
        rcases Finset.mem_union.mp hw with h1 | h2 <;>
          exact (SimpleGraph.mem_neighborFinset L s w).mpr (Finset.mem_filter.mp ‹_›).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at hle
      have := hdegI_ge2 s hs; have := hdeg3 s; omega
    -- `S` cannot be independent (else `5 ≤ indepNum L = 4`), so pick an edge `s₁ ~ s₂` in `S`!
    have hex_e1 : ∃ s₁ ∈ S, ∃ s₂ ∈ S, L.Adj s₁ s₂ := by
      by_contra hno; push Not at hno
      have hle := card_le_indepNum hno; rw [hS5, halpha] at hle; omega
    obtain ⟨s₁, hs1S, s₂, hs2S, hs12A⟩ := hex_e1
    have hs12 : s₁ ≠ s₂ := L.ne_of_adj hs12A
    -- Case B0: if `s₁ ~ s₂` is the ONLY edge inside `S`, Every-Edge-Extends on `s(s₁, s₂)` + `I₅ = S` wins!
    by_cases hex_e2 : ∃ s₃ ∈ S \ {s₁, s₂}, ∃ s₄ ∈ S \ {s₁, s₂}, L.Adj s₃ s₄
    · -- Case B1/B2: `E(L[S]) = {s(s₁, s₂), s(s₃, s₄)}` plus isolated `s₅ ∈ S`!
      obtain ⟨s₃, hs3R, s₄, hs4R, hs34A⟩ := hex_e2
      have hs34 : s₃ ≠ s₄ := L.ne_of_adj hs34A
      have hs3S : s₃ ∈ S := (Finset.mem_sdiff.mp hs3R).1
      have hs4S : s₄ ∈ S := (Finset.mem_sdiff.mp hs4R).1
      have hs3n : s₃ ≠ s₁ ∧ s₃ ≠ s₂ := by simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hs3R).2
      have hs4n : s₄ ≠ s₁ ∧ s₄ ≠ s₂ := by simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hs4R).2
      have hrem1 : (S \ {s₁, s₂, s₃, s₄}).card = 1 := by
        have hsub4 : ({s₁, s₂, s₃, s₄} : Finset W) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        rw [Finset.card_sdiff_of_subset hsub4, hS5,
          Finset.card_insert_of_notMem (by simp [hs12, hs3n.1.symm, hs4n.1.symm]),
          Finset.card_insert_of_notMem (by simp [hs3n.2.symm, hs4n.2.symm]), Finset.card_pair hs34]
      obtain ⟨s₅, hs5_eq⟩ := Finset.card_eq_one.mp hrem1
      have hs5m : s₅ ∈ S \ {s₁, s₂, s₃, s₄} := hs5_eq ▸ Finset.mem_singleton_self s₅
      have hs5S : s₅ ∈ S := (Finset.mem_sdiff.mp hs5m).1
      have hs5n : s₅ ≠ s₁ ∧ s₅ ≠ s₂ ∧ s₅ ≠ s₃ ∧ s₅ ≠ s₄ := by
        simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hs5m).2
      have hSeq : S = {s₁, s₂, s₃, s₄, s₅} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
        · rw [hS5, Finset.card_insert_of_notMem (by simp [hs12, hs3n.1.symm, hs4n.1.symm, hs5n.1.symm]),
            Finset.card_insert_of_notMem (by simp [hs3n.2.symm, hs4n.2.symm, hs5n.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hs34, hs5n.2.2.1.symm]), Finset.card_pair hs5n.2.2.2.symm]
      -- Since `deg_S ≤ 1`, the ONLY edges inside `S` are `s(s₁, s₂)` and `s(s₃, s₄)`!
      have hS_only : ∀ a ∈ S, ∀ b ∈ S, L.Adj a b → s(a, b) = s(s₁, s₂) ∨ s(a, b) = s(s₃, s₄) := by
        intro a ha b hb hab
        have huniq : ∀ x y z : W, x ∈ S → y ∈ S → z ∈ S → L.Adj x y → L.Adj x z → y = z :=
          fun x y z hx hy hz h1 h2 => Finset.card_le_one.mp (hdegS_le1 x hx)
            y (Finset.mem_filter.mpr ⟨hy, h1⟩) z (Finset.mem_filter.mpr ⟨hz, h2⟩)
        have ha' : a = s₁ ∨ a = s₂ ∨ a = s₃ ∨ a = s₄ ∨ a = s₅ := by
          simpa [hSeq] using ha
        have hb' : b = s₁ ∨ b = s₂ ∨ b = s₃ ∨ b = s₄ ∨ b = s₅ := by
          simpa [hSeq] using hb
        rcases ha' with h | h | h | h | h
        · rw [h] at hab ⊢; exact Or.inl (by rw [huniq s₁ b s₂ hs1S hb hs2S hab hs12A])
        · rw [h] at hab ⊢; exact Or.inl (by rw [huniq s₂ b s₁ hs2S hb hs1S hab hs12A.symm, Sym2.eq_swap])
        · rw [h] at hab ⊢; exact Or.inr (by rw [huniq s₃ b s₄ hs3S hb hs4S hab hs34A])
        · rw [h] at hab ⊢; exact Or.inr (by rw [huniq s₄ b s₃ hs4S hb hs3S hab hs34A.symm, Sym2.eq_swap])
        · exfalso; rw [h] at hab
          rcases hb' with h2 | h2 | h2 | h2 | h2
          · rw [h2] at hab; exact hs5n.2.1 (huniq s₁ s₅ s₂ hs1S hs5S hs2S hab.symm hs12A)
          · rw [h2] at hab; exact hs5n.1 (huniq s₂ s₅ s₁ hs2S hs5S hs1S hab.symm hs12A.symm)
          · rw [h2] at hab; exact hs5n.2.2.2 (huniq s₃ s₅ s₄ hs3S hs5S hs4S hab.symm hs34A)
          · rw [h2] at hab; exact hs5n.2.2.1 (huniq s₄ s₅ s₃ hs4S hs5S hs3S hab.symm hs34A.symm)
          · rw [h2] at hab; exact L.loopless.irrefl _ hab
      -- By triangle-freeness and `deg_I ≥ 2`, `N_I(s₁) ⊔ N_I(s₂) = I` (each size 2) and `N_I(s₃) ⊔ N_I(s₄) = I` (each size 2)!
      have hpart_I : ∀ a b : W, a ∈ S → b ∈ S → L.Adj a b →
          Disjoint (I.filter (L.Adj a)) (I.filter (L.Adj b)) ∧
          (I.filter (L.Adj a)) ∪ (I.filter (L.Adj b)) = I ∧
          (I.filter (L.Adj a)).card = 2 ∧ (I.filter (L.Adj b)).card = 2 := by
        intro a b ha hb hab
        have hd : Disjoint (I.filter (L.Adj a)) (I.filter (L.Adj b)) :=
          Finset.disjoint_left.mpr fun i h1 h2 => htf {a, b, i} (SimpleGraph.is3Clique_iff.mpr
            ⟨a, b, i, hab, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2, rfl⟩)
        have hsub : (I.filter (L.Adj a)) ∪ (I.filter (L.Adj b)) ⊆ I :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hcard_u := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hd, hIc] at hcard_u
        have hga := hdegI_ge2 a ha; have hgb := hdegI_ge2 b hb
        have heq : (I.filter (L.Adj a)) ∪ (I.filter (L.Adj b)) = I :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_union_of_disjoint hd, hIc]; omega)
        exact ⟨hd, heq, by omega, by omega⟩
      obtain ⟨hd12, hu12, hc1, hc2⟩ := hpart_I s₁ s₂ hs1S hs2S hs12A
      obtain ⟨hd34, hu34, hc3, hc4⟩ := hpart_I s₃ s₄ hs3S hs4S hs34A
      let A₁ := I.filter (L.Adj s₁); let A₂ := I.filter (L.Adj s₂)
      let B₁ := I.filter (L.Adj s₃); let B₂ := I.filter (L.Adj s₄)
      -- Subcase B1: if `A₁ = B₁` or `A₁ = B₂`, we produce a 4-IS `I'` with `deg_{I'}(s₅) ≤ 1`, contradicting `hCaseA`!
      have hno_eq : ∀ p₁ p₂ q₁ q₂ : W,
          p₁ ∈ S → p₂ ∈ S → q₁ ∈ S → q₂ ∈ S →
          L.Adj p₁ p₂ → L.Adj q₁ q₂ → ¬ L.Adj p₁ q₁ → ¬ L.Adj p₂ q₂ →
          p₁ ≠ q₁ → p₂ ≠ q₂ →
          I.filter (L.Adj p₁) = I.filter (L.Adj q₁) →
          ¬ L.Adj s₅ p₁ → ¬ L.Adj s₅ q₁ → ¬ L.Adj s₅ p₂ → ¬ L.Adj s₅ q₂ →
          s₅ ≠ p₁ → s₅ ≠ q₁ → s₅ ≠ p₂ → s₅ ≠ q₂ → False := by
        intro p₁ p₂ q₁ q₂ hp1 hp2 hq1 hq2 hp12 hq12 hnpq1 hnpq2 hpq1 hpq2 heq1
          h5p1 h5q1 h5p2 h5q2 h5ne1 h5ne2 h5ne3 h5ne4
        obtain ⟨hdP, huP, hcP1, hcP2⟩ := hpart_I p₁ p₂ hp1 hp2 hp12
        obtain ⟨hdQ, huQ, hcQ1, hcQ2⟩ := hpart_I q₁ q₂ hq1 hq2 hq12
        have heq2 : I.filter (L.Adj p₂) = I.filter (L.Adj q₂) := by
          have h1 : I.filter (L.Adj p₂) = I \ I.filter (L.Adj p₁) :=
            calc I.filter (L.Adj p₂)
                = (I.filter (L.Adj p₁) ∪ I.filter (L.Adj p₂)) \ I.filter (L.Adj p₁) :=
                  (Finset.union_sdiff_cancel_left hdP).symm
              _ = I \ I.filter (L.Adj p₁) := by rw [huP]
          have h2 : I.filter (L.Adj q₂) = I \ I.filter (L.Adj q₁) :=
            calc I.filter (L.Adj q₂)
                = (I.filter (L.Adj q₁) ∪ I.filter (L.Adj q₂)) \ I.filter (L.Adj q₁) :=
                  (Finset.union_sdiff_cancel_left hdQ).symm
              _ = I \ I.filter (L.Adj q₁) := by rw [huQ]
          rw [h1, h2, heq1]
        -- Since `deg_I(s₅) ≤ deg_L(s₅) ≤ 3`, one of `I.filter (L.Adj p₁)` or `I.filter (L.Adj p₂)` has `≤ 1` neighbor of `s₅`!
        have hdeg5_le3 : (I.filter (L.Adj s₅)).card ≤ 3 :=
          (Finset.card_le_card fun i hi => (SimpleGraph.mem_neighborFinset L s₅ i).mpr (Finset.mem_filter.mp hi).2).trans
            (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg3 s₅)
        have hsplit5 : ((I.filter (L.Adj p₁)).filter (L.Adj s₅)).card +
            ((I.filter (L.Adj p₂)).filter (L.Adj s₅)).card = (I.filter (L.Adj s₅)).card := by
          rw [← Finset.card_union_of_disjoint (hdP.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
            ← Finset.filter_union, huP]
        have hmk_contra : ∀ (r₁ r₂ : W) (T : Finset W),
            r₁ ∈ S → r₂ ∈ S → r₁ ≠ r₂ → ¬ L.Adj r₁ r₂ →
            T ⊆ I → T.card = 2 →
            (∀ i ∈ T, ¬ L.Adj r₁ i ∧ ¬ L.Adj r₂ i) →
            ¬ L.Adj s₅ r₁ → ¬ L.Adj s₅ r₂ → s₅ ≠ r₁ → s₅ ≠ r₂ →
            (T.filter (L.Adj s₅)).card ≤ 1 → False := by
          intro r₁ r₂ T hr1 hr2 hr12 hnr12 hTI hTc hTna h5r1 h5r2 h5neA h5neB hT5
          have hr1T : r₁ ∉ T := fun h => (Finset.mem_sdiff.mp hr1).2 (hTI h)
          have hr2T : r₂ ∉ T := fun h => (Finset.mem_sdiff.mp hr2).2 (hTI h)
          have hs5T : s₅ ∉ T := fun h => (Finset.mem_sdiff.mp hs5S).2 (hTI h)
          let I' : Finset W := insert r₁ (insert r₂ T)
          have hI'c : I'.card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hr12, hr1T]),
              Finset.card_insert_of_notMem hr2T, hTc]
          have hI'ind : ∀ x ∈ I', ∀ y ∈ I', ¬ L.Adj x y := fun x hx y hy => by
            rcases Finset.mem_insert.mp hx with rfl | hx1 <;> rcases Finset.mem_insert.mp hy with rfl | hy1
            · exact L.loopless.irrefl _
            · rcases Finset.mem_insert.mp hy1 with rfl | hyT
              · exact hnr12
              · exact (hTna y hyT).1
            · rcases Finset.mem_insert.mp hx1 with rfl | hxT
              · exact fun h => hnr12 h.symm
              · exact fun h => (hTna x hxT).1 h.symm
            · rcases Finset.mem_insert.mp hx1 with rfl | hxT <;> rcases Finset.mem_insert.mp hy1 with rfl | hyT
              · exact L.loopless.irrefl _
              · exact (hTna y hyT).2
              · exact fun h => (hTna x hxT).2 h.symm
              · exact hIind x (hTI hxT) y (hTI hyT)
          have hs5nI' : s₅ ∉ I' := by simp [I', h5neA, h5neB, hs5T]
          have hfilt_eq : I'.filter (L.Adj s₅) = T.filter (L.Adj s₅) := by
            ext x; simp only [I', Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | rfl | hxT, h5x⟩
              · exact (h5r1 h5x).elim
              · exact (h5r2 h5x).elim
              · exact ⟨hxT, h5x⟩
            · rintro ⟨hxT, h5x⟩; exact ⟨Or.inr (Or.inr hxT), h5x⟩
          have hge2 := hCaseA I' hI'c hI'ind s₅ hs5nI'
          rw [hfilt_eq] at hge2; omega
        by_cases hle1 : ((I.filter (L.Adj p₂)).filter (L.Adj s₅)).card ≤ 1
        · exact hmk_contra p₁ q₁ (I.filter (L.Adj p₂)) hp1 hq1 hpq1 hnpq1
            (Finset.filter_subset _ _) hcP2
            (fun i hi => ⟨fun h => Finset.disjoint_left.mp hdP (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, h⟩) hi,
              fun h => Finset.disjoint_left.mp hdQ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, h⟩) (heq2 ▸ hi)⟩)
            h5p1 h5q1 h5ne1 h5ne2 hle1
        · exact hmk_contra p₂ q₂ (I.filter (L.Adj p₁)) hp2 hq2 hpq2 hnpq2
            (Finset.filter_subset _ _) hcP1
            (fun i hi => ⟨fun h => Finset.disjoint_left.mp hdP hi (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, h⟩),
              fun h => Finset.disjoint_left.mp hdQ (heq1 ▸ hi) (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, h⟩)⟩)
            h5p2 h5q2 h5ne3 h5ne4 (by omega)
      have hna_cross : ∀ x y : W, x ∈ S → y ∈ S → s(x, y) ≠ s(s₁, s₂) → s(x, y) ≠ s(s₃, s₄) → ¬ L.Adj x y :=
        fun x y hx hy h1 h2 hadj => (hS_only x hx y hy hadj).elim h1 h2
      have hA1_ne_B1 : A₁ ≠ B₁ := fun heq => hno_eq s₁ s₂ s₃ s₄ hs1S hs2S hs3S hs4S hs12A hs34A
        (hna_cross s₁ s₃ hs1S hs3S (by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hs3n.2 h; exact hs12 h])
          (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs3n.1 h.symm; exact hs4n.1 h.symm]))
        (hna_cross s₂ s₄ hs2S hs4S (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hs12 h.symm; exact hs4n.1 h])
          (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs3n.2 h.symm; exact hs4n.2 h.symm]))
        hs3n.1.symm hs4n.2.symm heq
        (hna_cross s₅ s₁ hs5S hs1S (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.1 h; exact hs5n.2.1 h])
          (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.2.2.1 h; exact hs5n.2.2.2 h]))
        (hna_cross s₅ s₃ hs5S hs3S (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.1 h; exact hs5n.2.1 h])
          (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.2.2.1 h; exact hs5n.2.2.2 h]))
        (hna_cross s₅ s₂ hs5S hs2S (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.1 h; exact hs5n.2.1 h])
          (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.2.2.1 h; exact hs5n.2.2.2 h]))
        (hna_cross s₅ s₄ hs5S hs4S (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.1 h; exact hs5n.2.1 h])
          (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.2.2.1 h; exact hs5n.2.2.2 h]))
        hs5n.1 hs5n.2.2.1 hs5n.2.1 hs5n.2.2.2
      have hA1_ne_B2 : A₁ ≠ B₂ := fun heq => hno_eq s₁ s₂ s₄ s₃ hs1S hs2S hs4S hs3S hs12A hs34A.symm
        (hna_cross s₁ s₄ hs1S hs4S (by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hs4n.2 h; exact hs12 h])
          (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs3n.1 h.symm; exact hs4n.1 h.symm]))
        (hna_cross s₂ s₃ hs2S hs3S (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hs12 h.symm; exact hs3n.1 h])
          (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs3n.2 h.symm; exact hs4n.2 h.symm]))
        hs4n.1.symm hs3n.2.symm heq
        (hna_cross s₅ s₁ hs5S hs1S (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.1 h; exact hs5n.2.1 h])
          (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.2.2.1 h; exact hs5n.2.2.2 h]))
        (hna_cross s₅ s₄ hs5S hs4S (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.1 h; exact hs5n.2.1 h])
          (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.2.2.1 h; exact hs5n.2.2.2 h]))
        (hna_cross s₅ s₂ hs5S hs2S (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.1 h; exact hs5n.2.1 h])
          (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.2.2.1 h; exact hs5n.2.2.2 h]))
        (hna_cross s₅ s₃ hs5S hs3S (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.1 h; exact hs5n.2.1 h])
          (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.2.2.1 h; exact hs5n.2.2.2 h]))
        hs5n.1 hs5n.2.2.2 hs5n.2.1 hs5n.2.2.1
      -- Subcase B2: the two 2+2 partitions cross, so each intersection `A_a ∩ B_b` has size 1!
      have hcard_int1 : ∀ (X Y : Finset W), X ⊆ I → Y ⊆ I → X.card = 2 → Y.card = 2 →
          X ≠ Y → X ≠ I \ Y → (X ∩ Y).card = 1 := by
        intro X Y hXI hYI hXc hYc hne1 hne2
        have hle : (X ∩ Y).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hXc)
        have hne2' : (X ∩ Y).card ≠ 2 := fun h2 =>
          hne1 ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
            (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
        have hne0 : (X ∩ Y).card ≠ 0 := fun h0 => by
          have hd : Disjoint X Y := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
          have hsub : X ⊆ I \ Y := fun z hz => Finset.mem_sdiff.mpr ⟨hXI hz, Finset.disjoint_left.mp hd hz⟩
          exact hne2 (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_sdiff_of_subset hYI, hIc, hYc, hXc]))
        omega
      have hB2_eq : B₂ = I \ B₁ := by rw [← hu34, Finset.union_sdiff_cancel_left hd34]
      have hA2_eq : A₂ = I \ A₁ := by rw [← hu12, Finset.union_sdiff_cancel_left hd12]
      have h11_c : (A₁ ∩ B₁).card = 1 := hcard_int1 A₁ B₁ (Finset.filter_subset _ _) (Finset.filter_subset _ _) hc1 hc3 hA1_ne_B1 (hB2_eq ▸ hA1_ne_B2)
      have h12_c : (A₁ ∩ B₂).card = 1 := hcard_int1 A₁ B₂ (Finset.filter_subset _ _) (Finset.filter_subset _ _) hc1 hc4 hA1_ne_B2
        (by intro h; apply hA1_ne_B1; rw [h, hB2_eq, Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _)])
      have h21_c : (A₂ ∩ B₁).card = 1 := hcard_int1 A₂ B₁ (Finset.filter_subset _ _) (Finset.filter_subset _ _) hc2 hc3
        (by intro h; apply hA1_ne_B2; rw [hB2_eq, ← h, hA2_eq, Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _)])
        (by intro h; apply hA1_ne_B1; rw [← hB2_eq] at h; rw [hA2_eq] at h;
            have h' := congrArg (fun Z => I \ Z) h
            rw [Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _), hB2_eq,
              Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _)] at h'; exact h')
      have h22_c : (A₂ ∩ B₂).card = 1 := hcard_int1 A₂ B₂ (Finset.filter_subset _ _) (Finset.filter_subset _ _) hc2 hc4
        (by intro h; apply hA1_ne_B1; rw [hA2_eq, hB2_eq] at h
            have h' := congrArg (fun Z => I \ Z) h
            rw [Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _),
              Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _)] at h'; exact h')
        (by intro h; apply hA1_ne_B2; rw [hB2_eq, Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _)] at h
            rw [hA2_eq] at h; have h' := congrArg (fun Z => I \ Z) h
            rw [Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _), ← hB2_eq] at h'; exact h')
      obtain ⟨j₁, hj1⟩ := Finset.card_eq_one.mp h11_c
      obtain ⟨j₂, hj2⟩ := Finset.card_eq_one.mp h12_c
      obtain ⟨j₃, hj3⟩ := Finset.card_eq_one.mp h21_c
      obtain ⟨j₄, hj4⟩ := Finset.card_eq_one.mp h22_c
      -- Explicit Subcase B2 closing helper!
      have hB2_win : ∀ (p₁ p₂ q₁ q₂ i₁ i₂ i₃ i₄ : W),
          p₁ ∈ S → p₂ ∈ S → q₁ ∈ S → q₂ ∈ S →
          p₁ ≠ p₂ → p₁ ≠ q₁ → p₁ ≠ q₂ → p₂ ≠ q₁ → p₂ ≠ q₂ → q₁ ≠ q₂ →
          s₅ ≠ p₁ → s₅ ≠ p₂ → s₅ ≠ q₁ → s₅ ≠ q₂ →
          i₁ ∈ I → i₂ ∈ I → i₃ ∈ I → i₄ ∈ I →
          i₁ ≠ i₂ → i₁ ≠ i₃ → i₁ ≠ i₄ → i₂ ≠ i₃ → i₂ ≠ i₄ → i₃ ≠ i₄ →
          L.Adj p₁ i₁ → L.Adj p₁ i₂ → L.Adj p₂ i₃ → L.Adj p₂ i₄ →
          L.Adj q₁ i₁ → L.Adj q₁ i₃ → L.Adj q₂ i₂ → L.Adj q₂ i₄ →
          ¬ L.Adj p₁ i₃ → ¬ L.Adj p₁ i₄ → ¬ L.Adj q₂ i₃ →
          ¬ L.Adj p₁ q₂ → ¬ L.Adj s₅ p₁ → ¬ L.Adj s₅ q₂ →
          L.Adj s₅ i₃ → ¬ L.Adj s₅ i₄ →
          HasLinkMatchingCover L := by
        intro p₁ p₂ q₁ q₂ i₁ i₂ i₃ i₄ hp1S hp2S hq1S hq2S hp12 hp1q1 hp1q2 hp2q1 hp2q2 hq12
          h5p1 h5p2 h5q1 h5q2 hi1I hi2I hi3I hi4I h12 h13 h14 h23 h24 h34
          hp1i1 hp1i2 hp2i3 hp2i4 hq1i1 hq1i3 hq2i2 hq2i4 hnp1i3 hnp1i4 hnq2i3 hnp1q2 h5np1 h5nq2 h5i3 h5ni4
        have hSI : ∀ s ∈ S, ∀ i ∈ I, s ≠ i := fun s hs i hi e => (Finset.mem_sdiff.mp hs).2 (e ▸ hi)
        have ⟨hM, hMc⟩ := isMatching_four hq2i4 h5i3 hp1i2 hq1i1
          (by simp [Finset.disjoint_left, h5q2.symm, hSI q₂ hq2S i₃ hi3I, (hSI s₅ hs5S i₄ hi4I).symm, h34.symm])
          (by simp [Finset.disjoint_left, hp1q2.symm, hSI q₂ hq2S i₂ hi2I, (hSI p₁ hp1S i₄ hi4I).symm, h24.symm])
          (by simp [Finset.disjoint_left, hq12.symm, hSI q₂ hq2S i₁ hi1I, (hSI q₁ hq1S i₄ hi4I).symm, h14.symm])
          (by simp [Finset.disjoint_left, h5p1, hSI s₅ hs5S i₂ hi2I, (hSI p₁ hp1S i₃ hi3I).symm, h23.symm])
          (by simp [Finset.disjoint_left, h5q1, hSI s₅ hs5S i₁ hi1I, (hSI q₁ hq1S i₃ hi3I).symm, h13.symm])
          (by simp [Finset.disjoint_left, hp1q1, hSI p₁ hp1S i₁ hi1I, (hSI q₁ hq1S i₂ hi2I).symm, h12.symm])
        have hI5c : ({p₁, q₂, s₅, i₃, i₄} : Finset W).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [hp1q2, h5p1.symm, hSI p₁ hp1S i₃ hi3I, hSI p₁ hp1S i₄ hi4I]),
            Finset.card_insert_of_notMem (by simp [h5q2.symm, hSI q₂ hq2S i₃ hi3I, hSI q₂ hq2S i₄ hi4I]),
            Finset.card_insert_of_notMem (by simp [hSI s₅ hs5S i₃ hi3I, hSI s₅ hs5S i₄ hi4I]),
            Finset.card_pair h34]
        refine hasLinkMatchingCover_of_matching_indep_cover L
          {s(q₂, i₄), s(s₅, i₃), s(p₁, i₂), s(q₁, i₁)} {p₁, q₂, s₅, i₃, i₄}
          hM (Finset.insert_nonempty _ _) (by rw [hcard, hI5c, hMc]) ?_
        intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact (L.loopless.irrefl _ hxy).elim
          | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
          | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
          | exact (hnp1q2 hxy).elim | exact (hnp1q2 hxy.symm).elim
          | exact (h5np1 hxy).elim | exact (h5np1 hxy.symm).elim
          | exact (h5nq2 hxy).elim | exact (h5nq2 hxy.symm).elim
          | exact (hnp1i3 hxy).elim | exact (hnp1i3 hxy.symm).elim
          | exact (hnp1i4 hxy).elim | exact (hnp1i4 hxy.symm).elim
          | exact (hnq2i3 hxy).elim | exact (hnq2i3 hxy.symm).elim
          | exact (h5ni4 hxy).elim | exact (h5ni4 hxy.symm).elim
          | exact (hIind _ ‹_› _ ‹_› hxy).elim
      -- Extract memberships and pairwise distinctness of `j₁, j₂, j₃, j₄`:
      have mj1 := Finset.mem_inter.mp (hj1 ▸ Finset.mem_singleton_self j₁)
      have mj2 := Finset.mem_inter.mp (hj2 ▸ Finset.mem_singleton_self j₂)
      have mj3 := Finset.mem_inter.mp (hj3 ▸ Finset.mem_singleton_self j₃)
      have mj4 := Finset.mem_inter.mp (hj4 ▸ Finset.mem_singleton_self j₄)
      have hj1I : j₁ ∈ I := (Finset.mem_filter.mp mj1.1).1
      have hj2I : j₂ ∈ I := (Finset.mem_filter.mp mj2.1).1
      have hj3I : j₃ ∈ I := (Finset.mem_filter.mp mj3.1).1
      have hj4I : j₄ ∈ I := (Finset.mem_filter.mp mj4.1).1
      have h12j : j₁ ≠ j₂ := fun h => Finset.disjoint_left.mp hd34 mj1.2 (h ▸ mj2.2)
      have h13j : j₁ ≠ j₃ := fun h => Finset.disjoint_left.mp hd12 mj1.1 (h ▸ mj3.1)
      have h14j : j₁ ≠ j₄ := fun h => Finset.disjoint_left.mp hd12 mj1.1 (h ▸ mj4.1)
      have h23j : j₂ ≠ j₃ := fun h => Finset.disjoint_left.mp hd12 mj2.1 (h ▸ mj3.1)
      have h24j : j₂ ≠ j₄ := fun h => Finset.disjoint_left.mp hd12 mj2.1 (h ▸ mj4.1)
      have h34j : j₃ ≠ j₄ := fun h => Finset.disjoint_left.mp hd34 mj3.2 (h ▸ mj4.2)
      have hIeq4 : I = {j₁, j₂, j₃, j₄} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        · rw [hIc, Finset.card_insert_of_notMem (by simp [h12j, h13j, h14j]),
            Finset.card_insert_of_notMem (by simp [h23j, h24j]), Finset.card_pair h34j]
      have hna_s : ∀ (a : W) (X Y : Finset W) (j : W),
          X = I.filter (L.Adj a) → Disjoint X Y → j ∈ Y → j ∈ I → ¬ L.Adj a j :=
        fun a X Y j hX hd hjY hjI hadj => Finset.disjoint_left.mp hd (hX ▸ Finset.mem_filter.mpr ⟨hjI, hadj⟩) hjY
      -- Since `2 ≤ |N_I(s₅)| ≤ 3`, some `j_a ∈ {j₁, j₂, j₃, j₄}` is non-adjacent to `s₅`,
      -- and at least one of the two grid-adjacent `j_b` is adjacent to `s₅`!
      have h5_cnt : (if L.Adj s₅ j₁ then 1 else 0) + (if L.Adj s₅ j₂ then 1 else 0) +
          (if L.Adj s₅ j₃ then 1 else 0) + (if L.Adj s₅ j₄ then 1 else 0) = (I.filter (L.Adj s₅)).card := by
        rw [Finset.card_filter, hIeq4, Finset.sum_insert (by simp [h12j, h13j, h14j]),
          Finset.sum_insert (by simp [h23j, h24j]), Finset.sum_pair h34j]; omega
      have h5_ge2 := hdegI_ge2 s₅ hs5S
      have h5_le3 : (I.filter (L.Adj s₅)).card ≤ 3 :=
        (Finset.card_le_card fun i hi => (SimpleGraph.mem_neighborFinset L s₅ i).mpr (Finset.mem_filter.mp hi).2).trans
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg3 s₅)
      -- Helper for non-edges inside `S` among `{s₁, s₂, s₃, s₄, s₅}`:
      have hns13 : ¬ L.Adj s₁ s₃ := hna_cross s₁ s₃ hs1S hs3S
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hs3n.2 h; exact hs12 h])
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs3n.1 h.symm; exact hs4n.1 h.symm])
      have hns14 : ¬ L.Adj s₁ s₄ := hna_cross s₁ s₄ hs1S hs4S
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hs4n.2 h; exact hs12 h])
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs3n.1 h.symm; exact hs4n.1 h.symm])
      have hns23 : ¬ L.Adj s₂ s₃ := hna_cross s₂ s₃ hs2S hs3S
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hs12 h.symm; exact hs3n.1 h])
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs3n.2 h.symm; exact hs4n.2 h.symm])
      have hns24 : ¬ L.Adj s₂ s₄ := hna_cross s₂ s₄ hs2S hs4S
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hs12 h.symm; exact hs4n.1 h])
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs3n.2 h.symm; exact hs4n.2 h.symm])
      have hns51 : ¬ L.Adj s₅ s₁ := hna_cross s₅ s₁ hs5S hs1S
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.1 h; exact hs5n.2.1 h])
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.2.2.1 h; exact hs5n.2.2.2 h])
      have hns52 : ¬ L.Adj s₅ s₂ := hna_cross s₅ s₂ hs5S hs2S
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.1 h; exact hs5n.2.1 h])
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.2.2.1 h; exact hs5n.2.2.2 h])
      have hns53 : ¬ L.Adj s₅ s₃ := hna_cross s₅ s₃ hs5S hs3S
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.1 h; exact hs5n.2.1 h])
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.2.2.1 h; exact hs5n.2.2.2 h])
      have hns54 : ¬ L.Adj s₅ s₄ := hna_cross s₅ s₄ hs5S hs4S
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.1 h; exact hs5n.2.1 h])
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hs5n.2.2.1 h; exact hs5n.2.2.2 h])
      -- Split on the 4 booleans `L.Adj s₅ j_k`: since `2 ≤ sum ≤ 3`, one of the 8 grid-adjacent `(hit, miss)` pairs holds!
      have hcases8 :
          (L.Adj s₅ j₃ ∧ ¬ L.Adj s₅ j₄) ∨ (L.Adj s₅ j₂ ∧ ¬ L.Adj s₅ j₄) ∨
          (L.Adj s₅ j₄ ∧ ¬ L.Adj s₅ j₃) ∨ (L.Adj s₅ j₁ ∧ ¬ L.Adj s₅ j₃) ∨
          (L.Adj s₅ j₄ ∧ ¬ L.Adj s₅ j₂) ∨ (L.Adj s₅ j₁ ∧ ¬ L.Adj s₅ j₂) ∨
          (L.Adj s₅ j₂ ∧ ¬ L.Adj s₅ j₁) ∨ (L.Adj s₅ j₃ ∧ ¬ L.Adj s₅ j₁) := by
        by_cases b1 : L.Adj s₅ j₁ <;> by_cases b2 : L.Adj s₅ j₂ <;>
          by_cases b3 : L.Adj s₅ j₃ <;> by_cases b4 : L.Adj s₅ j₄ <;>
          simp [b1, b2, b3, b4] at h5_cnt ⊢ <;> omega
      rcases hcases8 with ⟨hh, hm⟩ | ⟨hh, hm⟩ | ⟨hh, hm⟩ | ⟨hh, hm⟩ | ⟨hh, hm⟩ | ⟨hh, hm⟩ | ⟨hh, hm⟩ | ⟨hh, hm⟩
      · exact hB2_win s₁ s₂ s₃ s₄ j₁ j₂ j₃ j₄ hs1S hs2S hs3S hs4S hs12 hs3n.1.symm hs4n.1.symm hs3n.2.symm hs4n.2.symm hs34
          hs5n.1 hs5n.2.1 hs5n.2.2.1 hs5n.2.2.2 hj1I hj2I hj3I hj4I h12j h13j h14j h23j h24j h34j
          (Finset.mem_filter.mp mj1.1).2 (Finset.mem_filter.mp mj2.1).2 (Finset.mem_filter.mp mj3.1).2 (Finset.mem_filter.mp mj4.1).2
          (Finset.mem_filter.mp mj1.2).2 (Finset.mem_filter.mp mj3.2).2 (Finset.mem_filter.mp mj2.2).2 (Finset.mem_filter.mp mj4.2).2
          (hna_s s₁ A₁ A₂ j₃ rfl hd12 mj3.1 hj3I) (hna_s s₁ A₁ A₂ j₄ rfl hd12 mj4.1 hj4I)
          (hna_s s₄ B₂ B₁ j₃ rfl hd34.symm mj3.2 hj3I) hns14 hns51 hns54 hh hm
      · exact hB2_win s₃ s₄ s₁ s₂ j₁ j₃ j₂ j₄ hs3S hs4S hs1S hs2S hs34 hs3n.1 hs3n.2 hs4n.1 hs4n.2 hs12
          hs5n.2.2.1 hs5n.2.2.2 hs5n.1 hs5n.2.1 hj1I hj3I hj2I hj4I h13j h12j h14j h23j.symm h34j h24j
          (Finset.mem_filter.mp mj1.2).2 (Finset.mem_filter.mp mj3.2).2 (Finset.mem_filter.mp mj2.2).2 (Finset.mem_filter.mp mj4.2).2
          (Finset.mem_filter.mp mj1.1).2 (Finset.mem_filter.mp mj2.1).2 (Finset.mem_filter.mp mj3.1).2 (Finset.mem_filter.mp mj4.1).2
          (hna_s s₃ B₁ B₂ j₂ rfl hd34 mj2.2 hj2I) (hna_s s₃ B₁ B₂ j₄ rfl hd34 mj4.2 hj4I)
          (hna_s s₂ A₂ A₁ j₂ rfl hd12.symm mj2.1 hj2I) (fun h => hns23 h.symm) hns53 hns52 hh hm
      · exact hB2_win s₁ s₂ s₄ s₃ j₂ j₁ j₄ j₃ hs1S hs2S hs4S hs3S hs12 hs4n.1.symm hs3n.1.symm hs4n.2.symm hs3n.2.symm hs34.symm
          hs5n.1 hs5n.2.1 hs5n.2.2.2 hs5n.2.2.1 hj2I hj1I hj4I hj3I h12j.symm h24j h23j h14j h13j h34j.symm
          (Finset.mem_filter.mp mj2.1).2 (Finset.mem_filter.mp mj1.1).2 (Finset.mem_filter.mp mj4.1).2 (Finset.mem_filter.mp mj3.1).2
          (Finset.mem_filter.mp mj2.2).2 (Finset.mem_filter.mp mj4.2).2 (Finset.mem_filter.mp mj1.2).2 (Finset.mem_filter.mp mj3.2).2
          (hna_s s₁ A₁ A₂ j₄ rfl hd12 mj4.1 hj4I) (hna_s s₁ A₁ A₂ j₃ rfl hd12 mj3.1 hj3I)
          (hna_s s₃ B₁ B₂ j₄ rfl hd34 mj4.2 hj4I) hns13 hns51 hns53 hh hm
      · exact hB2_win s₄ s₃ s₁ s₂ j₂ j₄ j₁ j₃ hs4S hs3S hs1S hs2S hs34.symm hs4n.1 hs4n.2 hs3n.1 hs3n.2 hs12
          hs5n.2.2.2 hs5n.2.2.1 hs5n.1 hs5n.2.1 hj2I hj4I hj1I hj3I h24j h12j.symm h23j h14j.symm h34j.symm h13j
          (Finset.mem_filter.mp mj2.2).2 (Finset.mem_filter.mp mj4.2).2 (Finset.mem_filter.mp mj1.2).2 (Finset.mem_filter.mp mj3.2).2
          (Finset.mem_filter.mp mj2.1).2 (Finset.mem_filter.mp mj1.1).2 (Finset.mem_filter.mp mj4.1).2 (Finset.mem_filter.mp mj3.1).2
          (hna_s s₄ B₂ B₁ j₁ rfl hd34.symm mj1.2 hj1I) (hna_s s₄ B₂ B₁ j₃ rfl hd34.symm mj3.2 hj3I)
          (hna_s s₂ A₂ A₁ j₁ rfl hd12.symm mj1.1 hj1I) (fun h => hns24 h.symm) hns54 hns52 hh hm
      · exact hB2_win s₃ s₄ s₂ s₁ j₃ j₁ j₄ j₂ hs3S hs4S hs2S hs1S hs34 hs3n.2 hs3n.1 hs4n.2 hs4n.1 hs12.symm
          hs5n.2.2.1 hs5n.2.2.2 hs5n.2.1 hs5n.1 hj3I hj1I hj4I hj2I h13j.symm h34j h23j.symm h14j h12j h24j.symm
          (Finset.mem_filter.mp mj3.2).2 (Finset.mem_filter.mp mj1.2).2 (Finset.mem_filter.mp mj4.2).2 (Finset.mem_filter.mp mj2.2).2
          (Finset.mem_filter.mp mj3.1).2 (Finset.mem_filter.mp mj4.1).2 (Finset.mem_filter.mp mj1.1).2 (Finset.mem_filter.mp mj2.1).2
          (hna_s s₃ B₁ B₂ j₄ rfl hd34 mj4.2 hj4I) (hna_s s₃ B₁ B₂ j₂ rfl hd34 mj2.2 hj2I)
          (hna_s s₁ A₁ A₂ j₄ rfl hd12 mj4.1 hj4I) (fun h => hns13 h.symm) hns53 hns51 hh hm
      · exact hB2_win s₂ s₁ s₃ s₄ j₃ j₄ j₁ j₂ hs2S hs1S hs3S hs4S hs12.symm hs3n.2.symm hs4n.2.symm hs3n.1.symm hs4n.1.symm hs34
          hs5n.2.1 hs5n.1 hs5n.2.2.1 hs5n.2.2.2 hj3I hj4I hj1I hj2I h34j h13j.symm h23j.symm h14j.symm h24j.symm h12j
          (Finset.mem_filter.mp mj3.1).2 (Finset.mem_filter.mp mj4.1).2 (Finset.mem_filter.mp mj1.1).2 (Finset.mem_filter.mp mj2.1).2
          (Finset.mem_filter.mp mj3.2).2 (Finset.mem_filter.mp mj1.2).2 (Finset.mem_filter.mp mj4.2).2 (Finset.mem_filter.mp mj2.2).2
          (hna_s s₂ A₂ A₁ j₁ rfl hd12.symm mj1.1 hj1I) (hna_s s₂ A₂ A₁ j₂ rfl hd12.symm mj2.1 hj2I)
          (hna_s s₄ B₂ B₁ j₁ rfl hd34.symm mj1.2 hj1I) hns24 hns52 hns54 hh hm
      · exact hB2_win s₂ s₁ s₄ s₃ j₄ j₃ j₂ j₁ hs2S hs1S hs4S hs3S hs12.symm hs4n.2.symm hs3n.2.symm hs4n.1.symm hs3n.1.symm hs34.symm
          hs5n.2.1 hs5n.1 hs5n.2.2.2 hs5n.2.2.1 hj4I hj3I hj2I hj1I h34j.symm h24j.symm h14j.symm h23j.symm h13j.symm h12j.symm
          (Finset.mem_filter.mp mj4.1).2 (Finset.mem_filter.mp mj3.1).2 (Finset.mem_filter.mp mj2.1).2 (Finset.mem_filter.mp mj1.1).2
          (Finset.mem_filter.mp mj4.2).2 (Finset.mem_filter.mp mj2.2).2 (Finset.mem_filter.mp mj3.2).2 (Finset.mem_filter.mp mj1.2).2
          (hna_s s₂ A₂ A₁ j₂ rfl hd12.symm mj2.1 hj2I) (hna_s s₂ A₂ A₁ j₁ rfl hd12.symm mj1.1 hj1I)
          (hna_s s₃ B₁ B₂ j₂ rfl hd34 mj2.2 hj2I) hns23 hns52 hns53 hh hm
      · exact hB2_win s₄ s₃ s₂ s₁ j₄ j₂ j₃ j₁ hs4S hs3S hs2S hs1S hs34.symm hs4n.2 hs4n.1 hs3n.2 hs3n.1 hs12.symm
          hs5n.2.2.2 hs5n.2.2.1 hs5n.2.1 hs5n.1 hj4I hj2I hj3I hj1I h24j.symm h34j.symm h14j.symm h23j h12j.symm h13j.symm
          (Finset.mem_filter.mp mj4.2).2 (Finset.mem_filter.mp mj2.2).2 (Finset.mem_filter.mp mj3.2).2 (Finset.mem_filter.mp mj1.2).2
          (Finset.mem_filter.mp mj4.1).2 (Finset.mem_filter.mp mj3.1).2 (Finset.mem_filter.mp mj2.1).2 (Finset.mem_filter.mp mj1.1).2
          (hna_s s₄ B₂ B₁ j₃ rfl hd34.symm mj3.2 hj3I) (hna_s s₄ B₂ B₁ j₁ rfl hd34.symm mj1.2 hj1I)
          (hna_s s₁ A₁ A₂ j₃ rfl hd12 mj3.1 hj3I) (fun h => hns14 h.symm) hns54 hns51 hh hm
    · -- Case B0: `s(s₁, s₂)` is the ONLY edge inside `S`! Extend `s(s₁, s₂)` to a 4-matching `M` and take `I₅ = S`!
      push Not at hex_e2
      obtain ⟨M, hM, hMc, hs12M⟩ :=
        triangleFree_subcubic_card_nine_every_edge_extends L hcard htf hdeg2 hdeg3 halpha hs12A
      refine hasLinkMatchingCover_of_matching_indep_cover L M S hM
        (Finset.card_pos.mp (by omega)) (by rw [hS5, hMc, hcard]) ?_
      intro x hxS y hyS hxy
      have huniq : ∀ a b c : W, a ∈ S → b ∈ S → c ∈ S → L.Adj a b → L.Adj a c → b = c :=
        fun a b c ha hb hc h1 h2 => Finset.card_le_one.mp (hdegS_le1 a ha)
          b (Finset.mem_filter.mpr ⟨hb, h1⟩) c (Finset.mem_filter.mpr ⟨hc, h2⟩)
      by_cases hx1 : x = s₁
      · rw [hx1] at hxy ⊢; rw [huniq s₁ y s₂ hs1S hyS hs2S hxy hs12A]; exact hs12M
      · by_cases hx2 : x = s₂
        · rw [hx2] at hxy ⊢; rw [huniq s₂ y s₁ hs2S hyS hs1S hxy hs12A.symm, Sym2.eq_swap]; exact hs12M
        · by_cases hy1 : y = s₁
          · rw [hy1] at hxy ⊢; rw [huniq s₁ x s₂ hs1S hxS hs2S hxy.symm hs12A, Sym2.eq_swap]; exact hs12M
          · by_cases hy2 : y = s₂
            · rw [hy2] at hxy ⊢; rw [huniq s₂ x s₁ hs2S hxS hs1S hxy.symm hs12A.symm]; exact hs12M
            · exact (hex_e2 x (Finset.mem_sdiff.mpr ⟨hxS, by simp [hx1, hx2]⟩)
                y (Finset.mem_sdiff.mpr ⟨hyS, by simp [hy1, hy2]⟩) hxy).elim

/-- **Universal Subcubic `d ≤ 9` Triangle-Free Link Lemma (Theorem 3.2(3)):**
Every finite triangle-free simple graph `L` on at most `9` vertices with `Δ(L) ≤ 3` and at least
one edge satisfies `HasLinkMatchingCover L`. -/
theorem triangleFree_subcubic_card_le_nine_hasLinkMatchingCover {W : Type*} [Fintype W] [DecidableEq W]
    (L : SimpleGraph W) (hcard : Fintype.card W ≤ 9) (htf : L.CliqueFree 3)
    (hdeg3 : ∀ v : W, L.degree v ≤ 3) (hne : L.edgeFinset.Nonempty) :
    HasLinkMatchingCover L := by
  refine hasLinkMatchingCover_of_strip_isolated L hne fun S hScard hSne hSdeg hStf hSmax => ?_
  let LS := L.induce (S : Set W)
  have hcardS : Fintype.card (S : Set W) ≤ 9 := by
    have hcoe : Fintype.card (S : Set W) = S.card := Fintype.card_coe S; omega
  by_cases hle8 : Fintype.card (S : Set W) ≤ 8
  · exact triangleFree_card_le_eight_hasLinkMatchingCover LS hle8 (hStf htf) hSne
  · by_cases h1 : ∃ u : (S : Set W), LS.degree u = 1
    · obtain ⟨u, hu⟩ := h1; exact hasLinkMatchingCover_of_deg_one LS hu
    · push Not at h1
      have hdeg2 : ∀ u : (S : Set W), 2 ≤ LS.degree u := fun u => by
        have hge1 : 1 ≤ LS.degree u := hSdeg u; have hne1 : LS.degree u ≠ 1 := h1 u; omega
      exact triangleFree_subcubic_card_nine_hasLinkMatchingCover LS (by omega)
        (hStf htf) hdeg2 (hSmax 3 hdeg3)

/-- **Theorem 3.2(3) — All $9$-Degenerate Cap-3 $K_4$-Free Hereditary Undirected Tuza:**
For EVERY finite `9`-degenerate `K₄`-free simple graph `G` (including all `tw ≤ 9`, `MAD < 10`,
`Δ ≤ 9` `K₄`-free graphs) and EVERY triangle subfamily `H` of edge multiplicity `≤ 3`,
`tauUndir G H ≤ 2 * nuUndir G H`. -/
theorem nineDegenerate_k4Free_capThree_hereditary_tuza_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h9 : IsKDegenerate G 9) (hk4 : G.CliqueFree 4)
    (H : Finset (UndirTri G)) (hcap : UndirMultCap G H 3) :
    tauUndir G H ≤ 2 * nuUndir G H :=
  hereditary_tuza_le_two_of_link_step G (fun H' => UndirMultCap G H' 3)
    (fun hsub hcap2 e => (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hcap2 e))
    (fun H' hH' hcap' => by
      obtain ⟨z, S, hScard, hclosed, hSne⟩ := exists_active_link_card_le h9 hH'
      refine ⟨z, hasLinkMatchingCover_of_closed_sub (triLink G H' z) S hclosed ?_⟩
      have htfS : ((triLink G H' z).induce (S : Set V)).CliqueFree 3 := fun s hs => by
        obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
        exact triLink_cliqueFree_three hk4 H' z {a.1, b.1, c.1}
          (SimpleGraph.is3Clique_iff.mpr ⟨a.1, b.1, c.1, hab, hac, hbc, rfl⟩)
      have hdegS : ∀ u : (S : Set V), ((triLink G H' z).induce (S : Set V)).degree u ≤ 3 := fun u => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        calc (((triLink G H' z).induce (S : Set V)).neighborFinset u).card
            ≤ ((triLink G H' z).neighborFinset u.1).card := Finset.card_le_card_of_injOn Subtype.val
                (fun b hb => (SimpleGraph.mem_neighborFinset (triLink G H' z) _ _).mpr
                  ((SimpleGraph.mem_neighborFinset ((triLink G H' z).induce (S : Set V)) _ _).mp hb))
                (fun _ _ _ _ h => Subtype.ext h)
          _ = (triLink G H' z).degree u.1 := SimpleGraph.card_neighborFinset_eq_degree (G := triLink G H' z) u.1
          _ ≤ 3 := triLink_degree_le_of_multCap hcap' z u.1
      exact triangleFree_subcubic_card_le_nine_hasLinkMatchingCover _
        (by have hcoe : Fintype.card (S : Set V) = S.card := Fintype.card_coe S; omega) htfS hdegS hSne)
    H hcap

/-- **Corollary — Partial $9$-Trees (`tw ≤ 9`) Cap-3 $K_4$-Free Hereditary Undirected Tuza.** -/
theorem partialNineTree_k4Free_capThree_hereditary_tuza_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h9 : IsPartialKTree G 9) (hk4 : G.CliqueFree 4)
    (H : Finset (UndirTri G)) (hcap : UndirMultCap G H 3) :
    tauUndir G H ≤ 2 * nuUndir G H :=
  nineDegenerate_k4Free_capThree_hereditary_tuza_le_two (isKDegenerate_of_isPartialKTree h9) hk4 H hcap

end TheoremThreeTwo

/-! ## Section 4: Theorem 3.3 — Exact $W_5$-Rigidity & Global $K_4$-Free Undirected Fractional Tuza -/

section TheoremThreeThree

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma adj_of_mem_triEdges {G : SimpleGraph V} {t : UndirTri G} {u v : V}
    (h : s(u, v) ∈ triEdges t) : G.Adj u v := by
  obtain ⟨huv, hu, hv⟩ := mem_triEdges_iff.mp h
  exact t.2.2 u hu v hv huv

omit [Fintype V] in
private lemma k4Free_mk_contra {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (g_ab : G.Adj a b) (g_ac : G.Adj a c) (g_ad : G.Adj a d)
    (g_bc : G.Adj b c) (g_bd : G.Adj b d) (g_cd : G.Adj c d) : False := by
  refine hk4 {a, b, c, d} ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy] at hxy ⊢
    all_goals first
      | exact (hxy rfl).elim
      | exact g_ab | exact g_ab.symm
      | exact g_ac | exact g_ac.symm
      | exact g_ad | exact g_ad.symm
      | exact g_bc | exact g_bc.symm
      | exact g_bd | exact g_bd.symm
      | exact g_cd | exact g_cd.symm
  · rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

omit [Fintype V] in
/-- **Theorem 3.3(1) — Exact $K_4$-Characterization of Incidence $6$-Cycles (`hno6`):**
In any `K₄`-free simple graph `G`, no three distinct triangles pairwise share three
pairwise distinct edges. -/
theorem k4Free_no_incidence_six_cycle {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {t₁ t₂ t₃ : UndirTri G} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (_h23 : t₂ ≠ t₃)
    {e₁₂ e₁₃ e₂₃ : Sym2 V} (he1 : e₁₂ ≠ e₁₃) (he2 : e₁₂ ≠ e₂₃) (he3 : e₁₃ ≠ e₂₃)
    (h1_12 : e₁₂ ∈ triEdges t₁) (h2_12 : e₁₂ ∈ triEdges t₂)
    (h1_13 : e₁₃ ∈ triEdges t₁) (h3_13 : e₁₃ ∈ triEdges t₃)
    (h2_23 : e₂₃ ∈ triEdges t₂) (h3_23 : e₂₃ ∈ triEdges t₃) : False := by
  have hcanon : ∀ {a b c : V}, a ≠ b → a ≠ c → b ≠ c → t₁.1 = {a, b, c} →
      e₁₂ = s(a, b) → e₁₃ = s(a, c) → False := by
    intro a b c hab hac hbc ht1 h12e h13e
    subst h12e; subst h13e
    obtain ⟨d, _, had, hbd, ht2, ht2e⟩ := undirTri_third_vertex h2_12
    obtain ⟨d', _, had', hcd', ht3, ht3e⟩ := undirTri_third_vertex h3_13
    have hdc : d ≠ c := fun h => h12 (Subtype.ext (by rw [ht1, ht2, h]))
    have hd'b : d' ≠ b := fun h => h13 (Subtype.ext (by rw [ht1, ht3, h]; ext x; simp; tauto))
    have hm2 : e₂₃ = s(b, d) ∨ e₂₃ = s(a, d) := by
      rw [ht2e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h2_23
      exact h2_23.resolve_left he2.symm
    have hm3 : e₂₃ = s(c, d') ∨ e₂₃ = s(a, d') := by
      rw [ht3e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h3_23
      exact h3_23.resolve_left he3.symm
    have hdd' : d = d' := by
      rcases hm2 with h2 | h2 <;> rcases hm3 with h3 | h3
      · rcases Sym2.eq_iff.mp (h2.symm.trans h3) with ⟨h, _⟩ | ⟨h, _⟩
        · exact (hbc h).elim
        · exact (hd'b h.symm).elim
      · rcases Sym2.eq_iff.mp (h2.symm.trans h3) with ⟨h, _⟩ | ⟨h, _⟩
        · exact (hab h.symm).elim
        · exact (hd'b h.symm).elim
      · rcases Sym2.eq_iff.mp (h2.symm.trans h3) with ⟨h, _⟩ | ⟨h, _⟩
        · exact (hac h).elim
        · exact (had' h).elim
      · rcases Sym2.eq_iff.mp (h2.symm.trans h3) with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (had' h).elim
    subst hdd'
    have g_ab : G.Adj a b := t₁.2.2 a (by rw [ht1]; simp) b (by rw [ht1]; simp) hab
    have g_ac : G.Adj a c := t₁.2.2 a (by rw [ht1]; simp) c (by rw [ht1]; simp) hac
    have g_bc : G.Adj b c := t₁.2.2 b (by rw [ht1]; simp) c (by rw [ht1]; simp) hbc
    have g_ad : G.Adj a d := t₂.2.2 a (by rw [ht2]; simp) d (by rw [ht2]; simp) had
    have g_bd : G.Adj b d := t₂.2.2 b (by rw [ht2]; simp) d (by rw [ht2]; simp) hbd
    have g_cd : G.Adj c d := t₃.2.2 c (by rw [ht3]; simp) d (by rw [ht3]; simp) hcd'
    exact k4Free_mk_contra hk4 hab hac had hbc hbd hdc.symm g_ab g_ac g_ad g_bc g_bd g_cd
  induction e₁₂ using Sym2.ind with | h a b =>
  obtain ⟨c, hab, hac, hbc, ht1, ht1e⟩ := undirTri_third_vertex h1_12
  rw [ht1e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h1_13
  rcases h1_13.resolve_left he1.symm with hbc_e | hac_e
  · exact hcanon hab.symm hbc hac (by rw [ht1]; ext x; simp; tauto) Sym2.eq_swap hbc_e
  · exact hcanon hab hac hbc ht1 rfl hac_e

omit [Fintype V] in
/-- Immediate corollary of `k4Free_no_incidence_six_cycle`: two triangles meeting a third
triangle `J` on distinct edges are edge-disjoint. -/
lemma undir_disjoint_of_distinct_shared_edges {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {J t₁ t₂ : UndirTri G} (h1J : t₁ ≠ J) (h2J : t₂ ≠ J)
    {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂)
    (he1J : e₁ ∈ triEdges J) (he1t : e₁ ∈ triEdges t₁)
    (he2J : e₂ ∈ triEdges J) (he2t : e₂ ∈ triEdges t₂) :
    Disjoint (triEdges t₁) (triEdges t₂) := by
  refine Finset.disjoint_left.mpr fun e₃ he3_1 he3_2 => ?_
  by_cases h12 : t₁ = t₂
  · subst h12
    exact h1J (undirTri_unique_of_two_edges hne he1t he2t he1J he2J)
  · have h31 : e₁ ≠ e₃ := fun h => h2J (undirTri_unique_of_two_edges hne (h ▸ he3_2) he2t he1J he2J)
    have h32 : e₂ ≠ e₃ := fun h => h1J (undirTri_unique_of_two_edges hne he1t (h ▸ he3_1) he1J he2J)
    exact k4Free_no_incidence_six_cycle hk4 h1J.symm h2J.symm h12 hne h31 h32
      he1J he1t he2J he2t he3_1 he3_2

omit [Fintype V] in
private lemma edge_bridge_of_disjoint_pairs {G : SimpleGraph V} {X Y : UndirTri G}
    {p₁ p₂ q₁ q₂ : V} (hp12 : p₁ ≠ p₂) (hq12 : q₁ ≠ q₂)
    (hd11 : p₁ ≠ q₁) (hd12 : p₁ ≠ q₂) (hd21 : p₂ ≠ q₁) (hd22 : p₂ ≠ q₂)
    (hpX : s(p₁, p₂) ∈ triEdges X) (hqY : s(q₁, q₂) ∈ triEdges Y)
    {e : Sym2 V} (heX : e ∈ triEdges X) (heY : e ∈ triEdges Y) :
    e = s(p₁, q₁) ∨ e = s(p₁, q₂) ∨ e = s(p₂, q₁) ∨ e = s(p₂, q₂) := by
  induction e using Sym2.ind with | h u v =>
  obtain ⟨huv, huX, hvX⟩ := mem_triEdges_iff.mp heX
  obtain ⟨_, huY, hvY⟩ := mem_triEdges_iff.mp heY
  obtain ⟨_, hp1X, hp2X⟩ := mem_triEdges_iff.mp hpX
  obtain ⟨_, hq1Y, hq2Y⟩ := mem_triEdges_iff.mp hqY
  have hitP : (u = p₁ ∨ u = p₂) ∨ (v = p₁ ∨ v = p₂) := by
    by_contra hno; push Not at hno
    have hsub : ({u, v, p₁, p₂} : Finset V) ⊆ X.1 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({u, v, p₁, p₂} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, hno.1.1, hno.1.2]),
        Finset.card_insert_of_notMem (by simp [hno.2.1, hno.2.2]), Finset.card_pair hp12]
    have hle := Finset.card_le_card hsub
    rw [h4, X.2.1] at hle; omega
  have hitQ : (u = q₁ ∨ u = q₂) ∨ (v = q₁ ∨ v = q₂) := by
    by_contra hno; push Not at hno
    have hsub : ({u, v, q₁, q₂} : Finset V) ⊆ Y.1 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({u, v, q₁, q₂} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, hno.1.1, hno.1.2]),
        Finset.card_insert_of_notMem (by simp [hno.2.1, hno.2.2]), Finset.card_pair hq12]
    have hle := Finset.card_le_card hsub
    rw [h4, Y.2.1] at hle; omega
  rcases hitP with (rfl | rfl) | (rfl | rfl) <;> rcases hitQ with (h | h) | (h | h)
  all_goals first
    | exact (hd11 h).elim | exact (hd12 h).elim | exact (hd21 h).elim | exact (hd22 h).elim
    | (rw [h]; exact Or.inl rfl) | (rw [h]; exact Or.inl Sym2.eq_swap)
    | (rw [h]; exact Or.inr (Or.inl rfl)) | (rw [h]; exact Or.inr (Or.inl Sym2.eq_swap))
    | (rw [h]; exact Or.inr (Or.inr (Or.inl rfl))) | (rw [h]; exact Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
    | (rw [h]; exact Or.inr (Or.inr (Or.inr rfl))) | (rw [h]; exact Or.inr (Or.inr (Or.inr Sym2.eq_swap)))

omit [Fintype V] in
/-- **Theorem 3.3(2) — Exact $W_5$-Rigidity of Conflict $5$-Cycles:**
If five pairwise distinct triangles `t 0, …, t 4` in a `K₄`-free simple graph `G` form a
cyclic 5-cycle across five pairwise distinct shared edges `e i ∈ triEdges (t i) ∩ triEdges (t (i+1))`,
then all five shared edges meet at a single common hub vertex `hub` and the five triangles form
a $5$-wheel `W₅` with five distinct rim vertices `rim : Fin 5 → V`. -/
theorem k4Free_conflict_c5_forces_W5 {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {t : Fin 5 → UndirTri G} (ht_inj : Function.Injective t)
    {e : Fin 5 → Sym2 V} (he_inj : Function.Injective e)
    (hshare : ∀ i : Fin 5,
      e i ∈ triEdges (t i) ∧ e i ∈ triEdges (t ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩)) :
    ∃ (hub : V) (rim : Fin 5 → V),
      Function.Injective rim ∧
      (∀ i : Fin 5, rim i ≠ hub) ∧
      (∀ i : Fin 5, e i = s(hub, rim i)) ∧
      (∀ i : Fin 5, (t ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩).1 =
        {hub, rim i, rim ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩}) := by
  have he0_0 : e 0 ∈ triEdges (t 0) := (hshare 0).1
  have he0_1 : e 0 ∈ triEdges (t 1) := (hshare 0).2
  have he1_1 : e 1 ∈ triEdges (t 1) := (hshare 1).1
  have he1_2 : e 1 ∈ triEdges (t 2) := (hshare 1).2
  have he2_2 : e 2 ∈ triEdges (t 2) := (hshare 2).1
  have he2_3 : e 2 ∈ triEdges (t 3) := (hshare 2).2
  have he3_3 : e 3 ∈ triEdges (t 3) := (hshare 3).1
  have he3_4 : e 3 ∈ triEdges (t 4) := (hshare 3).2
  have he4_4 : e 4 ∈ triEdges (t 4) := (hshare 4).1
  have he4_0 : e 4 ∈ triEdges (t 0) := (hshare 4).2
  have hcanon : ∀ {a b c : V}, a ≠ b → a ≠ c → b ≠ c → (t 1).1 = {a, b, c} →
      e 0 = s(a, b) → e 1 = s(b, c) →
      ∃ (hub : V) (rim : Fin 5 → V),
        Function.Injective rim ∧
        (∀ i : Fin 5, rim i ≠ hub) ∧
        (∀ i : Fin 5, e i = s(hub, rim i)) ∧
        (∀ i : Fin 5, (t ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩).1 =
          {hub, rim i, rim ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩}) := by
    intro a b c hab hac hbc ht1 he0 he1
    have ht0e0 : s(a, b) ∈ triEdges (t 0) := he0 ▸ he0_0
    have ht2e1 : s(b, c) ∈ triEdges (t 2) := he1 ▸ he1_2
    obtain ⟨d, _, had, hbd, ht0, ht0e⟩ := undirTri_third_vertex ht0e0
    obtain ⟨e', _, hbe', hce', ht2, ht2e⟩ := undirTri_third_vertex ht2e1
    have hdc : d ≠ c := fun h => absurd (ht_inj (show t 0 = t 1 from Subtype.ext (by rw [ht0, ht1, h]))) (by decide)
    have he'a : e' ≠ a := fun h => absurd (ht_inj (show t 2 = t 1 from Subtype.ext (by rw [ht2, ht1, h]; ext x; simp; tauto))) (by decide)
    have g_ab : G.Adj a b := (t 1).2.2 a (by rw [ht1]; simp) b (by rw [ht1]; simp) hab
    have g_ac : G.Adj a c := (t 1).2.2 a (by rw [ht1]; simp) c (by rw [ht1]; simp) hac
    have g_bc : G.Adj b c := (t 1).2.2 b (by rw [ht1]; simp) c (by rw [ht1]; simp) hbc
    have g_ad : G.Adj a d := (t 0).2.2 a (by rw [ht0]; simp) d (by rw [ht0]; simp) had
    have g_bd : G.Adj b d := (t 0).2.2 b (by rw [ht0]; simp) d (by rw [ht0]; simp) hbd
    have g_be' : G.Adj b e' := (t 2).2.2 b (by rw [ht2]; simp) e' (by rw [ht2]; simp) hbe'
    have g_ce' : G.Adj c e' := (t 2).2.2 c (by rw [ht2]; simp) e' (by rw [ht2]; simp) hce'
    have hde' : d ≠ e' := fun h =>
      k4Free_mk_contra hk4 hab hac had hbc hbd hdc.symm g_ab g_ac g_ad g_bc g_bd (h ▸ g_ce')
    -- `e 4 ∈ {s(a, d), s(b, d)}` and `e 2 ∈ {s(c, e'), s(b, e')}`.
    have he4_cases : e 4 = s(b, d) ∨ e 4 = s(a, d) := by
      rw [ht0e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he4_0
      exact he4_0.resolve_left (fun h => absurd (he_inj (h.trans he0.symm)) (by decide))
    have he2_cases : e 2 = s(c, e') ∨ e 2 = s(b, e') := by
      rw [ht2e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he2_2
      exact he2_2.resolve_left (fun h => absurd (he_inj (h.trans he1.symm)) (by decide))
    -- Rule out the 3 disjoint-endpoint cases for `(e 4, e 2)`!
    have hboth_b : e 4 = s(b, d) ∧ e 2 = s(b, e') := by
      rcases he4_cases with h4b | h4a <;> rcases he2_cases with h2c | h2b
      · -- `(s(b, d), s(c, e'))`:
        exfalso
        rcases edge_bridge_of_disjoint_pairs hbd hce' hbc hbe' hdc hde'
            (h4b ▸ he4_4) (h2c ▸ he2_3) he3_4 he3_3 with h3 | h3 | h3 | h3
        · exact absurd (he_inj (h3.trans he1.symm)) (by decide)
        · exact absurd (ht_inj (undirTri_unique_of_two_edges (fun h => absurd (he_inj h) (by decide))
            he2_3 he3_3 he2_2 (h3 ▸ (by rw [ht2e]; simp)))) (by decide)
        · have g_cd : G.Adj c d := (adj_of_mem_triEdges (h3 ▸ he3_4)).symm
          exact k4Free_mk_contra hk4 hab hac had hbc hbd hdc.symm g_ab g_ac g_ad g_bc g_bd g_cd
        · have g_de' : G.Adj d e' := adj_of_mem_triEdges (h3 ▸ he3_4)
          have hcd_in : c ∈ (t 3).1 ∧ d ∈ (t 3).1 :=
            ⟨(mem_triEdges_iff.mp (h2c ▸ he2_3)).2.1, (mem_triEdges_iff.mp (h3 ▸ he3_3)).2.1⟩
          have g_cd : G.Adj c d := (t 3).2.2 c hcd_in.1 d hcd_in.2 hdc.symm
          exact k4Free_mk_contra hk4 hbc hbd hbe' hdc.symm hce' hde' g_bc g_bd g_be' g_cd g_ce' g_de'
      · exact ⟨h4b, h2b⟩
      · -- `(s(a, d), s(c, e'))`:
        exfalso
        rcases edge_bridge_of_disjoint_pairs had hce' hac he'a.symm hdc hde'
            (h4a ▸ he4_4) (h2c ▸ he2_3) he3_4 he3_3 with h3 | h3 | h3 | h3
        · have g_cd : G.Adj c d := (t 4).2.2 c (mem_triEdges_iff.mp (h3 ▸ he3_4)).2.2
            d (mem_triEdges_iff.mp (h4a ▸ he4_4)).2.2 hdc.symm
          exact k4Free_mk_contra hk4 hab hac had hbc hbd hdc.symm g_ab g_ac g_ad g_bc g_bd g_cd
        · have g_ae' : G.Adj a e' := adj_of_mem_triEdges (h3 ▸ he3_3)
          exact k4Free_mk_contra hk4 hab hac he'a.symm hbc hbe' hce' g_ab g_ac g_ae' g_bc g_be' g_ce'
        · have g_cd : G.Adj c d := (adj_of_mem_triEdges (h3 ▸ he3_4)).symm
          exact k4Free_mk_contra hk4 hab hac had hbc hbd hdc.symm g_ab g_ac g_ad g_bc g_bd g_cd
        · have g_de' : G.Adj d e' := adj_of_mem_triEdges (h3 ▸ he3_4)
          have g_ae' : G.Adj a e' := (t 4).2.2 a (mem_triEdges_iff.mp (h4a ▸ he4_4)).2.1
            e' (mem_triEdges_iff.mp (h3 ▸ he3_4)).2.2 he'a.symm
          have g_cd : G.Adj c d := (t 3).2.2 c (mem_triEdges_iff.mp (h2c ▸ he2_3)).2.1
            d (mem_triEdges_iff.mp (h3 ▸ he3_3)).2.1 hdc.symm
          exact k4Free_mk_contra hk4 hac had he'a.symm hdc.symm hce' hde' g_ac g_ad g_ae' g_cd g_ce' g_de'
      · -- `(s(a, d), s(b, e'))`:
        exfalso
        rcases edge_bridge_of_disjoint_pairs had hbe' hab he'a.symm hbd.symm hde'
            (h4a ▸ he4_4) (h2b ▸ he2_3) he3_4 he3_3 with h3 | h3 | h3 | h3
        · exact absurd (he_inj (h3.trans he0.symm)) (by decide)
        · have g_ae' : G.Adj a e' := adj_of_mem_triEdges (h3 ▸ he3_3)
          exact k4Free_mk_contra hk4 hab hac he'a.symm hbc hbe' hce' g_ab g_ac g_ae' g_bc g_be' g_ce'
        · exact absurd (ht_inj (undirTri_unique_of_two_edges (fun h => absurd (he_inj h) (by decide))
            he4_4 he3_4 he4_0 (by rw [h3, Sym2.eq_swap, ht0e]; simp))) (by decide)
        · have g_de' : G.Adj d e' := adj_of_mem_triEdges (h3 ▸ he3_4)
          have g_ae' : G.Adj a e' := (t 4).2.2 a (mem_triEdges_iff.mp (h4a ▸ he4_4)).2.1
            e' (mem_triEdges_iff.mp (h3 ▸ he3_4)).2.2 he'a.symm
          exact k4Free_mk_contra hk4 hab had he'a.symm hbd hbe' hde' g_ab g_ad g_ae' g_bd g_be' g_de'
    obtain ⟨h4b, h2b⟩ := hboth_b
    -- Now `e 4 = s(b, d)` and `e 2 = s(b, e')`! Show `b ∈ e 3`!
    have hb_in_e3 : b ∈ e 3 := by
      by_contra hbn
      obtain ⟨f₁, _, _, _, ht4, ht4e⟩ := undirTri_third_vertex (h4b ▸ he4_4)
      obtain ⟨f₂, _, _, _, ht3, ht3e⟩ := undirTri_third_vertex (h2b ▸ he2_3)
      have he3_eq4 : e 3 = s(d, f₁) := by
        rw [ht4e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he3_4
        rcases he3_4 with h | h | h
        · exact (hbn (h ▸ Sym2.mem_mk_left _ _)).elim
        · exact h
        · exact (hbn (h ▸ Sym2.mem_mk_left _ _)).elim
      have he3_eq3 : e 3 = s(e', f₂) := by
        rw [ht3e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he3_3
        rcases he3_3 with h | h | h
        · exact (hbn (h ▸ Sym2.mem_mk_left _ _)).elim
        · exact h
        · exact (hbn (h ▸ Sym2.mem_mk_left _ _)).elim
      have hf12 : f₁ = e' ∧ f₂ = d := by
        rcases Sym2.eq_iff.mp (he3_eq4.symm.trans he3_eq3) with ⟨h, _⟩ | ⟨h1, h2⟩
        · exact (hde' h).elim
        · exact ⟨h2, h1.symm⟩
      have h34 : t 4 = t 3 := Subtype.ext (by rw [ht4, ht3, hf12.1, hf12.2]; ext x; simp; tauto)
      exact absurd (ht_inj h34) (by decide)
    -- Write `e 3 = s(b, f)` (`f ≠ b`), then `rim := ![a, c, e', f, d]` gives the full `W₅`!
    have hex_f : ∃ f : V, f ≠ b ∧ e 3 = s(b, f) := by
      have hnd := triEdges_not_isDiag he3_3
      generalize he3g : e 3 = eg at hb_in_e3 hnd
      induction eg using Sym2.ind with | h u v =>
      rw [Sym2.mk_isDiag_iff] at hnd
      rcases Sym2.mem_iff.mp hb_in_e3 with rfl | rfl
      · exact ⟨v, Ne.symm hnd, rfl⟩
      · exact ⟨u, hnd, Sym2.eq_swap⟩
    obtain ⟨f, hfb, h3b⟩ := hex_f
    let rim : Fin 5 → V
      | 0 => a
      | 1 => c
      | 2 => e'
      | 3 => f
      | 4 => d
    have he_rim : ∀ i : Fin 5, e i = s(b, rim i) := fun i => by
      fin_cases i
      · exact he0.trans Sym2.eq_swap
      · exact he1
      · exact h2b
      · exact h3b
      · exact h4b
    have hrim_inj : Function.Injective rim := fun i j hij =>
      he_inj (by rw [he_rim i, he_rim j, hij])
    have hrim_neb : ∀ i : Fin 5, rim i ≠ b := fun i => by
      fin_cases i
      · exact hab
      · exact hbc.symm
      · exact hbe'.symm
      · exact hfb
      · exact hbd.symm
    refine ⟨b, rim, hrim_inj, hrim_neb, he_rim, fun i => ?_⟩
    set j : Fin 5 := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
    have hij_ne : i ≠ j := by fin_cases i <;> decide
    have h1 : s(b, rim i) ∈ triEdges (t j) := he_rim i ▸ (hshare i).2
    have h2 : s(b, rim j) ∈ triEdges (t j) := he_rim j ▸ (hshare j).1
    have hsub : ({b, rim i, rim j} : Finset V) ⊆ (t j).1 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (mem_triEdges_iff.mp h1).2.1
      · exact (mem_triEdges_iff.mp h1).2.2
      · exact (mem_triEdges_iff.mp h2).2.2
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [(t j).2.1, Finset.card_insert_of_notMem (by simp [(hrim_neb i).symm, (hrim_neb j).symm]),
      Finset.card_pair fun h => hij_ne (hrim_inj h)]
  -- Normalize `e 0, e 1 ∈ triEdges (t 1)` so `e 0 = s(a, b)` and `e 1 = s(b, c)`!
  have he01 : e 0 ≠ e 1 := fun h => absurd (he_inj h) (by decide)
  generalize he0g : e 0 = e0v at he0_0 he0_1 he01
  induction e0v using Sym2.ind with | h a b =>
  obtain ⟨c, hab, hac, hbc, ht1, ht1e⟩ := undirTri_third_vertex he0_1
  rw [ht1e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he1_1
  rcases he1_1.resolve_left he01.symm with hbc_e | hac_e
  · exact hcanon hab hac hbc ht1 he0g hbc_e
  · exact hcanon hab.symm hbc hac (by rw [ht1]; ext x; simp; tauto) (he0g.trans Sym2.eq_swap) hac_e

/-! ### Undirected LP Dual Attainment & Active-Exchange Machinery (`K₄`-Free `5 / 3` & Cap-`d`) -/

/-- Attainment of an optimal fractional packing for `undirSelMatrix G H`. -/
private lemma exists_opt_undir_fracPacking (G : SimpleGraph V) (H : Finset (UndirTri G)) :
    ∃ y : {t : UndirTri G // t ∈ H} → ℝ,
      IsFracPacking (undirSelMatrix G H) (fun _ => 1) y ∧
      ∑ t : {t : UndirTri G // t ∈ H}, y t = nuStarUndir G H := by
  let M := undirSelMatrix G H
  have hM_nnR : ∀ r j, (0 : ℝ) ≤ (M r j : ℝ) := fun r j => by
    rcases undirSelMatrix_zero_one G H r j with h | h <;> simp [M, h]
  let BoxY : Set ({t : UndirTri G // t ∈ H} → ℝ) :=
    (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) ∩
      ⋂ j : {e : Sym2 V // e ∈ G.edgeFinset},
        {y | ∑ r : {t : UndirTri G // t ∈ H}, (M r j : ℝ) * y r ≤ (1 : ℝ)}
  have hBoxY_comp : IsCompact BoxY :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right <|
      isClosed_iInter fun j =>
        isClosed_le (continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r))
          continuous_const
  have hBoxY_ne : BoxY.Nonempty :=
    ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩, Set.mem_iInter.mpr fun _ => by simp⟩
  have hobj_cont : Continuous (fun y : {t : UndirTri G // t ∈ H} → ℝ => ∑ r, ((1 : ℕ) : ℝ) * y r) :=
    continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)
  obtain ⟨yOpt, hyOpt_mem, hyOpt_max⟩ := hBoxY_comp.exists_isMaxOn hBoxY_ne hobj_cont.continuousOn
  have hyOpt_pak : IsFracPacking M (fun _ => 1) yOpt :=
    ⟨fun r => (hyOpt_mem.1 r (Set.mem_univ r)).1,
     fun j => by simpa using Set.mem_iInter.mp hyOpt_mem.2 j⟩
  have hcov1 : IsFracCover M (fun _ => 1) (fun _ => (1 : ℝ)) := by
    refine ⟨fun _ => zero_le_one, fun r => ?_⟩
    obtain ⟨j₀, hj₀⟩ := undirSelMatrix_row_nonempty G H r
    have hle := Finset.single_le_sum (f := fun j => (M r j : ℝ) * (1 : ℝ))
      (fun j _ => mul_nonneg (hM_nnR r j) zero_le_one) (Finset.mem_univ j₀)
    simpa [M, hj₀] using hle
  have hbdd : BddAbove {v : ℝ | ∃ y, IsFracPacking M (fun _ => 1) y ∧
      ∑ r, ((1 : ℕ) : ℝ) * y r = v} :=
    ⟨∑ _j : {e : Sym2 V // e ∈ G.edgeFinset}, ((1 : ℕ) : ℝ) * (1 : ℝ),
      by rintro _ ⟨y, hy, rfl⟩; exact weak_packing_covering_le hcov1 hy⟩
  have hyOpt_eq : ∑ r, ((1 : ℕ) : ℝ) * yOpt r = nuStarUndir G H := by
    apply le_antisymm
    · exact le_csSup hbdd ⟨yOpt, hyOpt_pak, rfl⟩
    · refine csSup_le ⟨_, yOpt, hyOpt_pak, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy_box : y ∈ BoxY := by
        refine ⟨fun r _ => ⟨hy.1 r, ?_⟩, Set.mem_iInter.mpr fun j => by simpa using hy.2 j⟩
        obtain ⟨j₀, hj₀⟩ := undirSelMatrix_row_nonempty G H r
        have h1 := Finset.single_le_sum (f := fun r' => (M r' j₀ : ℝ) * y r')
          (fun r' _ => mul_nonneg (hM_nnR r' j₀) (hy.1 r')) (Finset.mem_univ r)
        have h2 := hy.2 j₀
        simp only [M, hj₀, Int.cast_one, one_mul] at h1
        simpa using h1.trans h2
      exact hyOpt_max hy_box
  exact ⟨yOpt, hyOpt_pak, by simpa using hyOpt_eq⟩

/-- Packed centers in `M` meeting an undirected triangle `R`. -/
private noncomputable def uContacts {G : SimpleGraph V} (M : Finset (UndirTri G)) (R : UndirTri G) :
    Finset (UndirTri G) :=
  M.filter fun I => ¬ Disjoint (triEdges R) (triEdges I)

/-- Private competitors of a packed center `I ∈ M` inside `H \ M`. -/
private noncomputable def uPrivComps {G : SimpleGraph V} (H M : Finset (UndirTri G)) (I : UndirTri G) :
    Finset (UndirTri G) :=
  (H \ M).filter fun P =>
    ¬ Disjoint (triEdges P) (triEdges I) ∧ ∀ J ∈ M, J ≠ I → Disjoint (triEdges P) (triEdges J)

/-- Active centers (`|uPrivComps| ≥ 1`). -/
private noncomputable def uActiveCenters {G : SimpleGraph V} (H M : Finset (UndirTri G)) :
    Finset (UndirTri G) :=
  M.filter fun I => (uPrivComps H M I).Nonempty

/-- Inactive centers (`uPrivComps = ∅`). -/
private noncomputable def uInactiveCenters {G : SimpleGraph V} (H M : Finset (UndirTri G)) :
    Finset (UndirTri G) :=
  M.filter fun I => ¬ (uPrivComps H M I).Nonempty

/-- Heavy centers (`|uPrivComps| ≥ 2`). -/
private noncomputable def uHeavyCenters {G : SimpleGraph V} (H M : Finset (UndirTri G)) :
    Finset (UndirTri G) :=
  M.filter fun I => 2 ≤ (uPrivComps H M I).card

/-- Canonical anchor edge of an active center `I ∈ M` shared by all of `uPrivComps H M I`. -/
private noncomputable def uAnchorEdge {G : SimpleGraph V} (H M : Finset (UndirTri G)) (I : UndirTri G) :
    Sym2 V :=
  if h : ∃ e ∈ triEdges I, ∀ P ∈ uPrivComps H M I, e ∈ triEdges P then
    h.choose
  else
    (triEdges_nonempty I).choose

/-- Finset of all active anchor edges. -/
private noncomputable def uAnchorsOnly {G : SimpleGraph V} (H M : Finset (UndirTri G)) :
    Finset (Sym2 V) :=
  (uActiveCenters H M).image (uAnchorEdge H M)

/-- Residual outside triangles avoiding every active anchor edge. -/
private noncomputable def uAfterAnchors {G : SimpleGraph V} (H M : Finset (UndirTri G)) :
    Finset (UndirTri G) :=
  (H \ M).filter fun R => Disjoint (triEdges R) (uAnchorsOnly H M)

omit [Fintype V] in
private lemma uHeavy_sub_uActive {G : SimpleGraph V} (H M : Finset (UndirTri G)) :
    uHeavyCenters H M ⊆ uActiveCenters H M := fun I hI => by
  obtain ⟨hIM, h2⟩ := Finset.mem_filter.mp hI
  exact Finset.mem_filter.mpr ⟨hIM, Finset.card_pos.mp (by omega)⟩

omit [Fintype V] in
private lemma uActive_add_uInactive {G : SimpleGraph V} (H M : Finset (UndirTri G)) :
    (uActiveCenters H M).card + (uInactiveCenters H M).card = M.card :=
  Finset.card_filter_add_card_filter_not (s := M) (p := fun I => (uPrivComps H M I).Nonempty)

omit [Fintype V] in
private lemma mem_uPrivComps_iff_uContacts_eq_singleton {G : SimpleGraph V}
    {H M : Finset (UndirTri G)} {I R : UndirTri G} (hIM : I ∈ M) :
    R ∈ uPrivComps H M I ↔ R ∈ H \ M ∧ uContacts M R = {I} := by
  simp only [uPrivComps, Finset.mem_filter, Finset.ext_iff, uContacts, Finset.mem_singleton]
  constructor
  · rintro ⟨hR, hnd, hall⟩
    refine ⟨hR, fun J => ⟨fun ⟨hJM, hndJ⟩ => by_contra fun hne => hndJ (hall J hJM hne), ?_⟩⟩
    rintro rfl; exact ⟨hIM, hnd⟩
  · rintro ⟨hR, heq⟩
    refine ⟨hR, ((heq I).mpr rfl).2, fun J hJM hne => ?_⟩
    by_contra hnd; exact hne ((heq J).mp ⟨hJM, hnd⟩)

omit [Fintype V] in
private lemma uPrivComps_disjoint {G : SimpleGraph V} {H M : Finset (UndirTri G)}
    {I J : UndirTri G} (hIM : I ∈ M) (hJM : J ∈ M) (hne : I ≠ J) :
    Disjoint (uPrivComps H M I) (uPrivComps H M J) :=
  Finset.disjoint_left.mpr fun R h1 h2 => by
    have c1 := ((mem_uPrivComps_iff_uContacts_eq_singleton hIM).mp h1).2
    have c2 := ((mem_uPrivComps_iff_uContacts_eq_singleton hJM).mp h2).2
    exact hne (Finset.singleton_injective (c1.symm.trans c2))

omit [Fintype V] in
private lemma uContacts_nonempty_of_max {G : SimpleGraph V} {H M : Finset (UndirTri G)}
    (hM : IsUndirTriPacking G H M) (hmax : M.card = nuUndir G H) {R : UndirTri G} (hRH : R ∈ H) :
    (uContacts M R).Nonempty := by
  by_cases hRM : R ∈ M
  · exact ⟨R, Finset.mem_filter.mpr ⟨hRM, fun hd => by
      obtain ⟨e, he⟩ := triEdges_nonempty R; exact Finset.disjoint_left.mp hd he he⟩⟩
  · by_contra hemp
    have hdisj : ∀ I ∈ M, Disjoint (triEdges R) (triEdges I) := fun I hIM => by
      by_contra hnd; exact hemp ⟨I, Finset.mem_filter.mpr ⟨hIM, hnd⟩⟩
    have hP : IsUndirTriPacking G H (insert R M) := by
      refine ⟨Finset.insert_subset hRH hM.1, fun t₁ h1 t₂ h2 hne => ?_⟩
      rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact (hne rfl).elim
      · exact hdisj t₂ h2'
      · exact (hdisj t₁ h1').symm
      · exact hM.2 t₁ h1' t₂ h2' hne
    have hle := card_le_nuUndir hP
    rw [Finset.card_insert_of_notMem hRM, hmax] at hle; omega

omit [Fintype V] in
private lemma uContacts_card_le_three {G : SimpleGraph V} {H M : Finset (UndirTri G)}
    (hM : IsUndirTriPacking G H M) (R : UndirTri G) :
    (uContacts M R).card ≤ 3 := by
  have hex : ∀ I ∈ uContacts M R, ∃ e ∈ triEdges R, e ∈ triEdges I := fun I hI =>
    Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hI).2
  have hle : (uContacts M R).card ≤ (triEdges R).card := by
    let f : UndirTri G → Sym2 V := fun I =>
      if h : I ∈ uContacts M R then (hex I h).choose else (triEdges_nonempty R).choose
    refine Finset.card_le_card_of_injOn f
      (fun I hI => by dsimp only [f]; rw [dite_eq_left (Finset.mem_coe.mp hI)]; exact (hex I (Finset.mem_coe.mp hI)).choose_spec.1)
      (fun I₁ h1 I₂ h2 heq => ?_)
    have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
    dsimp only [f] at heq
    rw [dite_eq_left h1', dite_eq_left h2'] at heq
    by_contra hne
    exact Finset.disjoint_left.mp (hM.2 I₁ (Finset.mem_filter.mp h1').1 I₂ (Finset.mem_filter.mp h2').1 hne)
      (hex I₁ h1').choose_spec.2 (heq ▸ (hex I₂ h2').choose_spec.2)
  exact hle.trans (le_of_eq (triEdges_card R))

omit [Fintype V] in
/-- Helper: replacing `S ⊆ M` by a pairwise edge-disjoint set `X ⊆ H \ M` whose contacts all
lie in `S` yields a valid packing `(M \ S) ∪ X` of size `M.card - S.card + X.card`, hence
`X.card ≤ S.card` whenever `M` is maximum! -/
private lemma uExchange_card_le {G : SimpleGraph V} {H M S X : Finset (UndirTri G)}
    (hM : IsUndirTriPacking G H M) (hmax : M.card = nuUndir G H)
    (hSM : S ⊆ M) (hXH : X ⊆ H \ M)
    (hXdisj : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → Disjoint (triEdges a) (triEdges b))
    (hXcon : ∀ a ∈ X, uContacts M a ⊆ S) :
    X.card ≤ S.card := by
  have hdisj_MS_X : Disjoint (M \ S) X :=
    Finset.disjoint_left.mpr fun t h1 h2 => (Finset.mem_sdiff.mp (hXH h2)).2 (Finset.mem_sdiff.mp h1).1
  have hpack : IsUndirTriPacking G H ((M \ S) ∪ X) := by
    refine ⟨Finset.union_subset ((Finset.sdiff_subset).trans hM.1) (hXH.trans Finset.sdiff_subset),
      fun t₁ h1 t₂ h2 hne => ?_⟩
    rcases Finset.mem_union.mp h1 with h1M | h1X <;> rcases Finset.mem_union.mp h2 with h2M | h2X
    · exact hM.2 t₁ (Finset.mem_sdiff.mp h1M).1 t₂ (Finset.mem_sdiff.mp h2M).1 hne
    · by_contra hnd
      exact (Finset.mem_sdiff.mp h1M).2 (hXcon t₂ h2X (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp h1M).1, fun hd => hnd hd.symm⟩))
    · by_contra hnd
      exact (Finset.mem_sdiff.mp h2M).2 (hXcon t₁ h1X (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp h2M).1, hnd⟩))
    · exact hXdisj t₁ h1X t₂ h2X hne
  have hle := card_le_nuUndir hpack
  rw [Finset.card_union_of_disjoint hdisj_MS_X, Finset.card_sdiff_of_subset hSM, hmax] at hle
  have hSMc : S.card ≤ M.card := Finset.card_le_card hSM
  omega

/-- In a `K₄`-free graph, all private competitors of an active center `I` in a maximum packing
share `uAnchorEdge H M I ∈ triEdges I`. -/
private lemma uAnchorEdge_spec {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H M : Finset (UndirTri G)} (hM : IsUndirTriPacking G H M) (hmax : M.card = nuUndir G H)
    {I : UndirTri G} (hIa : I ∈ uActiveCenters H M) :
    uAnchorEdge H M I ∈ triEdges I ∧ ∀ P ∈ uPrivComps H M I, uAnchorEdge H M I ∈ triEdges P := by
  obtain ⟨hIM, ⟨P₀, hP₀⟩⟩ := Finset.mem_filter.mp hIa
  obtain ⟨e₀, he0P, he0I⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hP₀).2.1
  have hex : ∃ e ∈ triEdges I, ∀ P ∈ uPrivComps H M I, e ∈ triEdges P := by
    refine ⟨e₀, he0I, fun P hP => ?_⟩
    by_contra hnot
    obtain ⟨e₁, he1P, he1I⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hP).2.1
    have he01 : e₀ ≠ e₁ := fun h => hnot (h ▸ he1P)
    have hP0I : P₀ ≠ I := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP₀).1).2 (h ▸ hIM)
    have hPI : P ≠ I := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).2 (h ▸ hIM)
    have hdisj : Disjoint (triEdges P₀) (triEdges P) :=
      undir_disjoint_of_distinct_shared_edges hk4 hP0I hPI he01 he0I he0P he1I he1P
    have hP0P : P₀ ≠ P := fun h => hnot (h ▸ he0P)
    have hle := uExchange_card_le hM hmax (S := {I}) (X := {P₀, P})
      (Finset.singleton_subset_iff.mpr hIM)
      (Finset.insert_subset (Finset.mem_filter.mp hP₀).1 (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hP).1))
      (fun a ha b hb hab => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hdisj
        · exact hdisj.symm
        · exact (hab rfl).elim)
      (fun a ha => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · rw [((mem_uPrivComps_iff_uContacts_eq_singleton hIM).mp hP₀).2]
        · rw [((mem_uPrivComps_iff_uContacts_eq_singleton hIM).mp hP).2])
    rw [Finset.card_pair hP0P, Finset.card_singleton] at hle; omega
  simpa only [uAnchorEdge, dite_eq_left hex] using hex.choose_spec

/-- Every residual row `R ∈ uAfterAnchors H M` is edge-disjoint from every private competitor
`P ∈ uPrivComps H M I` of each active contact `I ∈ uContacts M R`. -/
private lemma uAfterAnchors_disjoint_privComps {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H M : Finset (UndirTri G)} (hM : IsUndirTriPacking G H M) (hmax : M.card = nuUndir G H)
    {R I P : UndirTri G} (hR : R ∈ uAfterAnchors H M) (hIR : I ∈ uContacts M R)
    (hIa : I ∈ uActiveCenters H M) (hP : P ∈ uPrivComps H M I) :
    Disjoint (triEdges R) (triEdges P) := by
  have hIM : I ∈ M := (Finset.mem_filter.mp hIa).1
  obtain ⟨eR, heRR, heRI⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hIR).2
  have hanch := uAnchorEdge_spec hk4 hM hmax hIa
  have hne : eR ≠ uAnchorEdge H M I := fun h =>
    Finset.disjoint_left.mp (Finset.mem_filter.mp hR).2 (h ▸ heRR) (Finset.mem_image_of_mem _ hIa)
  have hRI : R ≠ I := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR).1).2 (h ▸ hIM)
  have hPI : P ≠ I := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).2 (h ▸ hIM)
  exact undir_disjoint_of_distinct_shared_edges hk4 hRI hPI hne heRI heRR hanch.1 (hanch.2 P hP)

/-- Universal `K₄`-free private-competitor conflict bound: any triangle `W` avoiding `uAnchorEdge H M I`
meets at most ONE member of `uPrivComps H M I`. -/
private lemma uPrivComps_hit_at_most_one {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H M : Finset (UndirTri G)} (hM : IsUndirTriPacking G H M) (hmax : M.card = nuUndir G H)
    {I W : UndirTri G} (hIa : I ∈ uActiveCenters H M) (hWno : uAnchorEdge H M I ∉ triEdges W) :
    ((uPrivComps H M I).filter fun P => ¬ Disjoint (triEdges P) (triEdges W)).card ≤ 1 := by
  have hanch := uAnchorEdge_spec hk4 hM hmax hIa
  refine Finset.card_le_one.mpr fun P₁ h1 P₂ h2 => ?_
  by_contra h12
  obtain ⟨hP1, hnd1⟩ := Finset.mem_filter.mp h1
  obtain ⟨hP2, hnd2⟩ := Finset.mem_filter.mp h2
  obtain ⟨f₁, hf1P, hf1W⟩ := Finset.not_disjoint_iff.mp hnd1
  obtain ⟨f₂, hf2P, hf2W⟩ := Finset.not_disjoint_iff.mp hnd2
  have ha1 : uAnchorEdge H M I ≠ f₁ := fun h => hWno (h ▸ hf1W)
  have ha2 : uAnchorEdge H M I ≠ f₂ := fun h => hWno (h ▸ hf2W)
  have hf12 : f₁ ≠ f₂ := fun h =>
    h12 (undirTri_unique_of_two_edges ha1 (hanch.2 P₁ hP1) hf1P (hanch.2 P₂ hP2) (h ▸ hf2P))
  have h1W : P₁ ≠ W := fun h => hWno (h ▸ hanch.2 P₁ hP1)
  have h2W : P₂ ≠ W := fun h => hWno (h ▸ hanch.2 P₂ hP2)
  exact k4Free_no_incidence_six_cycle hk4 h12 h1W h2W ha1 ha2 hf12
    (hanch.2 P₁ hP1) (hanch.2 P₂ hP2) hf1P hf1W hf2P hf2W

/-- **Exclusion 1a (`no_twoActive_residual_with_heavy_undir`):**
No residual row `R ∈ uAfterAnchors H M` can contact two active centers, one of which is heavy. -/
private lemma no_twoActive_residual_with_heavy_undir {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H M : Finset (UndirTri G)} (hM : IsUndirTriPacking G H M) (hmax : M.card = nuUndir G H)
    {R I₁ I₂ : UndirTri G} (hR : R ∈ uAfterAnchors H M) (h12 : I₁ ≠ I₂)
    (hcon : uContacts M R = {I₁, I₂})
    (hI1a : I₁ ∈ uActiveCenters H M) (hI2H : I₂ ∈ uHeavyCenters H M) : False := by
  have hI2a := uHeavy_sub_uActive H M hI2H
  have hI1M : I₁ ∈ M := (Finset.mem_filter.mp hI1a).1
  have hI2M : I₂ ∈ M := (Finset.mem_filter.mp hI2a).1
  obtain ⟨P₁, hP1⟩ := (Finset.mem_filter.mp hI1a).2
  have hP1no : uAnchorEdge H M I₂ ∉ triEdges P₁ := fun hm =>
    Finset.disjoint_left.mp ((Finset.mem_filter.mp hP1).2.2 I₂ hI2M h12.symm) hm
      (uAnchorEdge_spec hk4 hM hmax hI2a).1
  have hhit1 := uPrivComps_hit_at_most_one hk4 hM hmax hI2a hP1no
  have hge2 : 2 ≤ (uPrivComps H M I₂).card := (Finset.mem_filter.mp hI2H).2
  have hgood_pos : 0 < ((uPrivComps H M I₂).filter fun P₂ => Disjoint (triEdges P₂) (triEdges P₁)).card := by
    have hsp := Finset.card_filter_add_card_filter_not (s := uPrivComps H M I₂)
      (p := fun P₂ => Disjoint (triEdges P₂) (triEdges P₁))
    omega
  obtain ⟨P₂, hP2f⟩ := Finset.card_pos.mp hgood_pos
  obtain ⟨hP2, hd21⟩ := Finset.mem_filter.mp hP2f
  have hdR1 := uAfterAnchors_disjoint_privComps hk4 hM hmax hR (by rw [hcon]; simp) hI1a hP1
  have hdR2 := uAfterAnchors_disjoint_privComps hk4 hM hmax hR (by rw [hcon]; simp) hI2a hP2
  have hne_d : ∀ {a b : UndirTri G}, Disjoint (triEdges a) (triEdges b) → a ≠ b := fun {a _} hd he => by
    obtain ⟨e, he'⟩ := triEdges_nonempty a; exact Finset.disjoint_left.mp hd he' (he ▸ he')
  have hle := uExchange_card_le hM hmax (S := {I₁, I₂}) (X := {R, P₁, P₂})
    (Finset.insert_subset hI1M (Finset.singleton_subset_iff.mpr hI2M))
    (Finset.insert_subset (Finset.mem_filter.mp hR).1
      (Finset.insert_subset (Finset.mem_filter.mp hP1).1
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hP2).1)))
    (fun a ha b hb hab => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals first | exact (hab rfl).elim | exact hdR1 | exact hdR1.symm
                      | exact hdR2 | exact hdR2.symm | exact hd21 | exact hd21.symm)
    (fun a ha => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · rw [hcon]
      · rw [((mem_uPrivComps_iff_uContacts_eq_singleton hI1M).mp hP1).2]; simp
      · rw [((mem_uPrivComps_iff_uContacts_eq_singleton hI2M).mp hP2).2]; simp)
  rw [Finset.card_insert_of_notMem (by simp [hne_d hdR1, hne_d hdR2]),
    Finset.card_pair (hne_d hd21.symm), Finset.card_pair h12] at hle
  omega

/-- **Exclusion 1b (`no_threeHeavy_residual_undir`):**
No residual row `J ∈ uAfterAnchors H M` can have three heavy contacts (proved via the 3-corner
pigeonhole + `k4Free_conflict_c5_forces_W5`). -/
private lemma no_threeHeavy_residual_undir {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H M : Finset (UndirTri G)} (hM : IsUndirTriPacking G H M) (hmax : M.card = nuUndir G H)
    {J : UndirTri G} (hJ : J ∈ uAfterAnchors H M)
    (hcard3 : (uContacts M J).card = 3)
    (hallH : uContacts M J ⊆ uHeavyCenters H M) : False := by
  obtain ⟨R, S, T, hRS, hRT, hST, hcon⟩ := Finset.card_eq_three.mp hcard3
  have hRJ : R ∈ uContacts M J := by rw [hcon]; simp
  have hSJ : S ∈ uContacts M J := by rw [hcon]; simp
  have hTJ : T ∈ uContacts M J := by rw [hcon]; simp
  have hRH := hallH hRJ; have hSH := hallH hSJ; have hTH := hallH hTJ
  have hRa := uHeavy_sub_uActive H M hRH
  have hSa := uHeavy_sub_uActive H M hSH
  have hTa := uHeavy_sub_uActive H M hTH
  have hRM : R ∈ M := (Finset.mem_filter.mp hRa).1
  have hSM : S ∈ M := (Finset.mem_filter.mp hSa).1
  have hTM : T ∈ M := (Finset.mem_filter.mp hTa).1
  obtain ⟨eR, heRJ, heRR⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hRJ).2
  obtain ⟨eS, heSJ, heSS⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hSJ).2
  obtain ⟨eT, heTJ, heTT⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hTJ).2
  have heRS : eR ≠ eS := fun h => Finset.disjoint_left.mp (hM.2 R hRM S hSM hRS) heRR (h ▸ heSS)
  have heRT : eR ≠ eT := fun h => Finset.disjoint_left.mp (hM.2 R hRM T hTM hRT) heRR (h ▸ heTT)
  have heST : eS ≠ eT := fun h => Finset.disjoint_left.mp (hM.2 S hSM T hTM hST) heSS (h ▸ heTT)
  -- Label `J = {a, b, c}` with `eR = s(a, b)`, `eS = s(b, c)`, `eT = s(a, c)`!
  have hex_abc : ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      eR = s(a, b) ∧ eS = s(b, c) ∧ eT = s(a, c) := by
    generalize hRg : eR = eRv at heRJ heRS heRT
    induction eRv using Sym2.ind with | h x y =>
    obtain ⟨z, hxy, hxz, hyz, _, hJe⟩ := undirTri_third_vertex heRJ
    have hSe : eS = s(y, z) ∨ eS = s(x, z) := by
      rw [hJe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heSJ
      exact heSJ.resolve_left heRS.symm
    have hTe : eT = s(y, z) ∨ eT = s(x, z) := by
      rw [hJe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heTJ
      exact heTJ.resolve_left heRT.symm
    rcases hSe with hS1 | hS2 <;> rcases hTe with hT1 | hT2
    · exact (heST (hS1.trans hT1.symm)).elim
    · exact ⟨x, y, z, hxy, hxz, hyz, rfl, hS1, hT2⟩
    · exact ⟨y, x, z, hxy.symm, hyz, hxz, Sym2.eq_swap, hS2, hT1⟩
    · exact (heST (hS2.trans hT2.symm)).elim
  obtain ⟨a, b, c, hab, hac, hbc, heR_eq, heS_eq, heT_eq⟩ := hex_abc
  -- Key `W₅` lemma: any conflict between `uPrivComps A` and `uPrivComps B` forces the corner `v`
  -- shared by `eA, eB` to lie in BOTH `uAnchorEdge A` and `uAnchorEdge B`!
  have hconf_corner : ∀ {A B : UndirTri G} {u v w : V},
      A ∈ uActiveCenters H M → B ∈ uActiveCenters H M → A ≠ B →
      A ∈ uContacts M J → B ∈ uContacts M J →
      u ≠ v → u ≠ w → v ≠ w →
      s(u, v) ∈ triEdges A → s(u, v) ∈ triEdges J →
      s(v, w) ∈ triEdges B → s(v, w) ∈ triEdges J →
      (∃ X ∈ uPrivComps H M A, ∃ Y ∈ uPrivComps H M B, ¬ Disjoint (triEdges X) (triEdges Y)) →
      v ∈ uAnchorEdge H M A ∧ v ∈ uAnchorEdge H M B := by
    intro A B u v w hAa hBa hAB hAJ hBJ huv huw hvw heAA heAJ heBB heBJ ⟨X, hX, Y, hY, hXY⟩
    have hAM : A ∈ M := (Finset.mem_filter.mp hAa).1
    have hBM : B ∈ M := (Finset.mem_filter.mp hBa).1
    have hanchA := uAnchorEdge_spec hk4 hM hmax hAa
    have hanchB := uAnchorEdge_spec hk4 hM hmax hBa
    obtain ⟨eXY, heXY_X, heXY_Y⟩ := Finset.not_disjoint_iff.mp hXY
    have hdJX := uAfterAnchors_disjoint_privComps hk4 hM hmax hJ hAJ hAa hX
    have hdJY := uAfterAnchors_disjoint_privComps hk4 hM hmax hJ hBJ hBa hY
    have hdXB := (Finset.mem_filter.mp hX).2.2 B hBM hAB.symm
    have hdYA := (Finset.mem_filter.mp hY).2.2 A hAM hAB
    have hdAB := hM.2 A hAM B hBM hAB
    have hne_d : ∀ {p q : UndirTri G}, Disjoint (triEdges p) (triEdges q) → p ≠ q := fun {p _} hd he => by
      obtain ⟨e, he'⟩ := triEdges_nonempty p; exact Finset.disjoint_left.mp hd he' (he ▸ he')
    have hJA : J ≠ A := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hJ).1).2 (h ▸ hAM)
    have hJB : J ≠ B := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hJ).1).2 (h ▸ hBM)
    have hXA : X ≠ A := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hX).1).2 (h ▸ hAM)
    have hYB : Y ≠ B := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hY).1).2 (h ▸ hBM)
    have hXY_ne : X ≠ Y := fun h =>
      Finset.disjoint_left.mp (uPrivComps_disjoint hAM hBM hAB) hX (h ▸ hY)
    let tf : Fin 5 → UndirTri G := ![A, J, B, Y, X]
    let ef : Fin 5 → Sym2 V := ![s(u, v), s(v, w), uAnchorEdge H M B, eXY, uAnchorEdge H M A]
    have htf_inj : Function.Injective tf := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [tf] at hij ⊢
      all_goals first
        | exact hJA.symm hij | exact hJA hij
        | exact hAB hij | exact hAB.symm hij
        | exact hne_d hdYA.symm hij | exact hne_d hdYA hij
        | exact hXA.symm hij | exact hXA hij
        | exact hJB hij | exact hJB.symm hij
        | exact hne_d hdJY hij | exact hne_d hdJY.symm hij
        | exact hne_d hdJX hij | exact hne_d hdJX.symm hij
        | exact hYB.symm hij | exact hYB hij
        | exact hne_d hdXB.symm hij | exact hne_d hdXB hij
        | exact hXY_ne.symm hij | exact hXY_ne hij
    have hef_inj : Function.Injective ef := by
      have hn01 : s(u, v) ≠ s(v, w) := fun h => by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact huv h1; exact huw h1
      have hn02 : s(u, v) ≠ uAnchorEdge H M B := fun h => Finset.disjoint_left.mp hdAB heAA (h ▸ hanchB.1)
      have hn03 : s(u, v) ≠ eXY := fun h => Finset.disjoint_left.mp hdJX heAJ (h ▸ heXY_X)
      have hn04 : s(u, v) ≠ uAnchorEdge H M A := fun h =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp hJ).2 (h ▸ heAJ) (Finset.mem_image_of_mem _ hAa)
      have hn12 : s(v, w) ≠ uAnchorEdge H M B := fun h =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp hJ).2 (h ▸ heBJ) (Finset.mem_image_of_mem _ hBa)
      have hn13 : s(v, w) ≠ eXY := fun h => Finset.disjoint_left.mp hdJY heBJ (h ▸ heXY_Y)
      have hn14 : s(v, w) ≠ uAnchorEdge H M A := fun h => Finset.disjoint_left.mp hdAB (h ▸ hanchA.1) heBB
      have hn23 : uAnchorEdge H M B ≠ eXY := fun h => Finset.disjoint_left.mp hdXB (h ▸ heXY_X) hanchB.1
      have hn24 : uAnchorEdge H M B ≠ uAnchorEdge H M A := fun h => Finset.disjoint_left.mp hdAB hanchA.1 (h ▸ hanchB.1)
      have hn34 : eXY ≠ uAnchorEdge H M A := fun h => Finset.disjoint_left.mp hdYA (h ▸ heXY_Y) hanchA.1
      intro i j hij; fin_cases i <;> fin_cases j <;> simp only [ef] at hij ⊢
      all_goals first
        | exact (hn01 hij).elim | exact (hn01 hij.symm).elim | exact (hn02 hij).elim | exact (hn02 hij.symm).elim
        | exact (hn03 hij).elim | exact (hn03 hij.symm).elim | exact (hn04 hij).elim | exact (hn04 hij.symm).elim
        | exact (hn12 hij).elim | exact (hn12 hij.symm).elim | exact (hn13 hij).elim | exact (hn13 hij.symm).elim
        | exact (hn14 hij).elim | exact (hn14 hij.symm).elim | exact (hn23 hij).elim | exact (hn23 hij.symm).elim
        | exact (hn24 hij).elim | exact (hn24 hij.symm).elim | exact (hn34 hij).elim | exact (hn34 hij.symm).elim
    have hsh : ∀ i : Fin 5, ef i ∈ triEdges (tf i) ∧ ef i ∈ triEdges (tf ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) := by
      intro i; fin_cases i
      · exact ⟨heAA, heAJ⟩
      · exact ⟨heBJ, heBB⟩
      · exact ⟨hanchB.1, hanchB.2 Y hY⟩
      · exact ⟨heXY_Y, heXY_X⟩
      · exact ⟨hanchA.2 X hX, hanchA.1⟩
    obtain ⟨hub, rim, _, _, hhub_e, _⟩ := k4Free_conflict_c5_forces_W5 hk4 htf_inj hef_inj hsh
    have hh0 : hub ∈ s(u, v) := by rw [show s(u, v) = ef 0 from rfl, hhub_e 0]; exact Sym2.mem_mk_left _ _
    have hh1 : hub ∈ s(v, w) := by rw [show s(v, w) = ef 1 from rfl, hhub_e 1]; exact Sym2.mem_mk_left _ _
    have hhub_v : hub = v := by
      rcases Sym2.mem_iff.mp hh0 with rfl | rfl
      · rcases Sym2.mem_iff.mp hh1 with h | h; exact (huv h).elim; exact (huw h).elim
      · rfl
    exact ⟨by rw [← hhub_v, show uAnchorEdge H M A = ef 4 from rfl, hhub_e 4]; exact Sym2.mem_mk_left _ _,
           by rw [← hhub_v, show uAnchorEdge H M B = ef 2 from rfl, hhub_e 2]; exact Sym2.mem_mk_left _ _⟩
  -- Anchor of each heavy center cannot contain BOTH endpoints of its shared edge with `J`!
  have hnot_both_ends : ∀ {A : UndirTri G} {x y : V},
      A ∈ uActiveCenters H M → s(x, y) ∈ triEdges J →
      ¬ (x ∈ uAnchorEdge H M A ∧ y ∈ uAnchorEdge H M A) := by
    intro A x y hAa hxyJ ⟨hx, hy⟩
    have hne : uAnchorEdge H M A ≠ s(x, y) := fun h =>
      Finset.disjoint_left.mp (Finset.mem_filter.mp hJ).2 (h ▸ hxyJ) (Finset.mem_image_of_mem _ hAa)
    have hxy_ne : x ≠ y := (mem_triEdges_iff.mp hxyJ).1
    generalize hAg : uAnchorEdge H M A = eA at hx hy hne
    induction eA using Sym2.ind with | h p q =>
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
    · exact hxy_ne rfl
    · exact hne rfl
    · exact hne Sym2.eq_swap
    · exact hxy_ne rfl
  -- Hence at least TWO of the 3 pairs `(R, S)`, `(S, T)`, `(T, R)` have ZERO conflicts between their `uPrivComps`!
  have hwin_isolated : ∀ {A B C : UndirTri G},
      A ∈ uHeavyCenters H M → B ∈ uHeavyCenters H M → C ∈ uHeavyCenters H M →
      A ≠ B → A ≠ C → B ≠ C →
      uContacts M J = {A, B, C} →
      (∀ X ∈ uPrivComps H M A, ∀ Z ∈ uPrivComps H M C, Disjoint (triEdges X) (triEdges Z)) →
      (∀ Y ∈ uPrivComps H M B, ∀ Z ∈ uPrivComps H M C, Disjoint (triEdges Y) (triEdges Z)) →
      False := by
    intro A B C hAH hBH hCH hAB hAC hBC hcon' hAC_d hBC_d
    have hAa := uHeavy_sub_uActive H M hAH; have hBa := uHeavy_sub_uActive H M hBH; have hCa := uHeavy_sub_uActive H M hCH
    have hAM : A ∈ M := (Finset.mem_filter.mp hAa).1
    have hBM : B ∈ M := (Finset.mem_filter.mp hBa).1
    have hCM : C ∈ M := (Finset.mem_filter.mp hCa).1
    obtain ⟨X, hX⟩ := (Finset.mem_filter.mp hAa).2
    obtain ⟨Z, hZ⟩ := (Finset.mem_filter.mp hCa).2
    have hXnoB : uAnchorEdge H M B ∉ triEdges X := fun hm =>
      Finset.disjoint_left.mp ((Finset.mem_filter.mp hX).2.2 B hBM hAB.symm) hm
        (uAnchorEdge_spec hk4 hM hmax hBa).1
    have hhit := uPrivComps_hit_at_most_one hk4 hM hmax hBa hXnoB
    have hB2 : 2 ≤ (uPrivComps H M B).card := (Finset.mem_filter.mp hBH).2
    have hgood : 0 < ((uPrivComps H M B).filter fun Y => Disjoint (triEdges Y) (triEdges X)).card := by
      have hsp := Finset.card_filter_add_card_filter_not (s := uPrivComps H M B)
        (p := fun Y => Disjoint (triEdges Y) (triEdges X))
      omega
    obtain ⟨Y, hYf⟩ := Finset.card_pos.mp hgood
    obtain ⟨hY, hdYX⟩ := Finset.mem_filter.mp hYf
    have hdJX := uAfterAnchors_disjoint_privComps hk4 hM hmax hJ (by rw [hcon']; simp) hAa hX
    have hdJY := uAfterAnchors_disjoint_privComps hk4 hM hmax hJ (by rw [hcon']; simp) hBa hY
    have hdJZ := uAfterAnchors_disjoint_privComps hk4 hM hmax hJ (by rw [hcon']; simp) hCa hZ
    have hdXZ := hAC_d X hX Z hZ
    have hdYZ := hBC_d Y hY Z hZ
    have hne_d : ∀ {p q : UndirTri G}, Disjoint (triEdges p) (triEdges q) → p ≠ q := fun {p _} hd he => by
      obtain ⟨e, he'⟩ := triEdges_nonempty p; exact Finset.disjoint_left.mp hd he' (he ▸ he')
    have hle := uExchange_card_le hM hmax (S := {A, B, C}) (X := {J, X, Y, Z})
      (Finset.insert_subset hAM (Finset.insert_subset hBM (Finset.singleton_subset_iff.mpr hCM)))
      (Finset.insert_subset (Finset.mem_filter.mp hJ).1
        (Finset.insert_subset (Finset.mem_filter.mp hX).1
          (Finset.insert_subset (Finset.mem_filter.mp hY).1
            (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hZ).1))))
      (fun p hp q hq hpq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
        all_goals first | exact (hpq rfl).elim | exact hdJX | exact hdJX.symm
                        | exact hdJY | exact hdJY.symm | exact hdJZ | exact hdJZ.symm
                        | exact hdYX | exact hdYX.symm | exact hdXZ | exact hdXZ.symm
                        | exact hdYZ | exact hdYZ.symm)
      (fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · rw [hcon']
        · rw [((mem_uPrivComps_iff_uContacts_eq_singleton hAM).mp hX).2]; simp
        · rw [((mem_uPrivComps_iff_uContacts_eq_singleton hBM).mp hY).2]; simp
        · rw [((mem_uPrivComps_iff_uContacts_eq_singleton hCM).mp hZ).2]; simp)
    rw [Finset.card_insert_of_notMem (by simp [hne_d hdJX, hne_d hdJY, hne_d hdJZ]),
      Finset.card_insert_of_notMem (by simp [hne_d hdYX.symm, hne_d hdXZ]),
      Finset.card_pair (hne_d hdYZ),
      Finset.card_insert_of_notMem (by simp [hAB, hAC]), Finset.card_pair hBC] at hle
    omega
  by_cases cRS : ∃ X ∈ uPrivComps H M R, ∃ Y ∈ uPrivComps H M S, ¬ Disjoint (triEdges X) (triEdges Y)
  · have hb := hconf_corner hRa hSa hRS hRJ hSJ hab hac hbc (heR_eq ▸ heRR) (heR_eq ▸ heRJ) (heS_eq ▸ heSS) (heS_eq ▸ heSJ) cRS
    have hnoST : ∀ Y ∈ uPrivComps H M S, ∀ Z ∈ uPrivComps H M T, Disjoint (triEdges Y) (triEdges Z) := by
      intro Y hY Z hZ; by_contra hnd
      have hc := hconf_corner hSa hTa hST hSJ hTJ hbc hab.symm hac.symm
        (heS_eq ▸ heSS) (heS_eq ▸ heSJ) (by rw [Sym2.eq_swap]; exact heT_eq ▸ heTT) (by rw [Sym2.eq_swap]; exact heT_eq ▸ heTJ)
        ⟨Y, hY, Z, hZ, hnd⟩
      exact hnot_both_ends hSa (heS_eq ▸ heSJ) ⟨hb.2, hc.1⟩
    have hnoRT : ∀ X ∈ uPrivComps H M R, ∀ Z ∈ uPrivComps H M T, Disjoint (triEdges X) (triEdges Z) := by
      intro X hX Z hZ; by_contra hnd
      have ha := hconf_corner hRa hTa hRT hRJ hTJ hab.symm hbc hac
        (by rw [Sym2.eq_swap]; exact heR_eq ▸ heRR) (by rw [Sym2.eq_swap]; exact heR_eq ▸ heRJ)
        (heT_eq ▸ heTT) (heT_eq ▸ heTJ) ⟨X, hX, Z, hZ, hnd⟩
      exact hnot_both_ends hRa (heR_eq ▸ heRJ) ⟨ha.1, hb.1⟩
    exact hwin_isolated hRH hSH hTH hRS hRT hST hcon hnoRT hnoST
  · push Not at cRS
    by_cases cST : ∃ Y ∈ uPrivComps H M S, ∃ Z ∈ uPrivComps H M T, ¬ Disjoint (triEdges Y) (triEdges Z)
    · have hc := hconf_corner hSa hTa hST hSJ hTJ hbc hab.symm hac.symm
        (heS_eq ▸ heSS) (heS_eq ▸ heSJ) (by rw [Sym2.eq_swap]; exact heT_eq ▸ heTT) (by rw [Sym2.eq_swap]; exact heT_eq ▸ heTJ) cST
      have hnoRT : ∀ X ∈ uPrivComps H M R, ∀ Z ∈ uPrivComps H M T, Disjoint (triEdges X) (triEdges Z) := by
        intro X hX Z hZ; by_contra hnd
        have ha := hconf_corner hRa hTa hRT hRJ hTJ hab.symm hbc hac
          (by rw [Sym2.eq_swap]; exact heR_eq ▸ heRR) (by rw [Sym2.eq_swap]; exact heR_eq ▸ heRJ)
          (heT_eq ▸ heTT) (heT_eq ▸ heTJ) ⟨X, hX, Z, hZ, hnd⟩
        exact hnot_both_ends hTa (heT_eq ▸ heTJ) ⟨ha.2, hc.2⟩
      exact hwin_isolated hSH hTH hRH hST hRS.symm hRT.symm (by rw [hcon]; ext; simp; tauto)
        (fun Y hY X hX => (cRS X hX Y hY).symm) (fun Z hZ X hX => (hnoRT X hX Z hZ).symm)
    · push Not at cST
      exact hwin_isolated hRH hTH hSH hRT hRS hST.symm (by rw [hcon]; ext; simp; tauto)
        cRS (fun Z hZ Y hY => (cST Y hY Z hZ).symm)

/-- **Exclusion 2 (`heavyTwoContact_uniqueInactiveEdge_undir`):**
For a fixed inactive center `J ∈ uInactiveCenters H M`, all residual two-contact rows whose
other contact is heavy meet `J` on at most **one** edge of `J` (proved via dual-`W₅` collision). -/
private lemma heavyTwoContact_uniqueInactiveEdge_undir {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H M : Finset (UndirTri G)} (hM : IsUndirTriPacking G H M) (hmax : M.card = nuUndir G H)
    {J : UndirTri G} (hJi : J ∈ uInactiveCenters H M)
    {R S I K : UndirTri G}
    (hR : R ∈ uAfterAnchors H M) (hS : S ∈ uAfterAnchors H M)
    (hIH : I ∈ uHeavyCenters H M) (hKH : K ∈ uHeavyCenters H M)
    (hRcon : uContacts M R = {J, I}) (hScon : uContacts M S = {J, K})
    {eR eS : Sym2 V}
    (heRR : eR ∈ triEdges R) (heRJ : eR ∈ triEdges J)
    (heSS : eS ∈ triEdges S) (heSJ : eS ∈ triEdges J) :
    eR = eS := by
  by_contra hene
  have hJM : J ∈ M := (Finset.mem_filter.mp hJi).1
  have hIa := uHeavy_sub_uActive H M hIH
  have hKa := uHeavy_sub_uActive H M hKH
  have hIM : I ∈ M := (Finset.mem_filter.mp hIa).1
  have hKM : K ∈ M := (Finset.mem_filter.mp hKa).1
  have hJI : J ≠ I := fun h => (Finset.mem_filter.mp hJi).2 (h ▸ (Finset.mem_filter.mp hIa).2)
  have hJK : J ≠ K := fun h => (Finset.mem_filter.mp hJi).2 (h ▸ (Finset.mem_filter.mp hKa).2)
  have hRJ_ne : R ≠ J := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR).1).2 (h ▸ hJM)
  have hSJ_ne : S ≠ J := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS).1).2 (h ▸ hJM)
  have hdisjRS : Disjoint (triEdges R) (triEdges S) :=
    undir_disjoint_of_distinct_shared_edges hk4 hRJ_ne hSJ_ne hene heRJ heRR heSJ heSS
  have hne_d : ∀ {p q : UndirTri G}, Disjoint (triEdges p) (triEdges q) → p ≠ q := fun {p _} hd he => by
    obtain ⟨e, he'⟩ := triEdges_nonempty p; exact Finset.disjoint_left.mp hd he' (he ▸ he')
  have hIR : I ∈ uContacts M R := by rw [hRcon]; simp
  have hKS : K ∈ uContacts M S := by rw [hScon]; simp
  by_cases hIK : I = K
  · subst hIK
    obtain ⟨P, hP⟩ := (Finset.mem_filter.mp hIa).2
    have hdRP := uAfterAnchors_disjoint_privComps hk4 hM hmax hR hIR hIa hP
    have hdSP := uAfterAnchors_disjoint_privComps hk4 hM hmax hS hKS hIa hP
    have hle := uExchange_card_le hM hmax (S := {J, I}) (X := {R, S, P})
      (Finset.insert_subset hJM (Finset.singleton_subset_iff.mpr hIM))
      (Finset.insert_subset (Finset.mem_filter.mp hR).1
        (Finset.insert_subset (Finset.mem_filter.mp hS).1
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hP).1)))
      (fun p hp q hq hpq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        all_goals first | exact (hpq rfl).elim | exact hdisjRS | exact hdisjRS.symm
                        | exact hdRP | exact hdRP.symm | exact hdSP | exact hdSP.symm)
      (fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · rw [hRcon]
        · rw [hScon]
        · rw [((mem_uPrivComps_iff_uContacts_eq_singleton hIM).mp hP).2]; simp)
    rw [Finset.card_insert_of_notMem (by simp [hne_d hdisjRS, hne_d hdRP]),
      Finset.card_pair (hne_d hdSP), Finset.card_pair hJI] at hle; omega
  · -- Case `I ≠ K`: write `J = {a, b, c}` with `eR = s(a, b)`, `eS = s(b, c)`!
    have hex_abc : ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ eR = s(a, b) ∧ eS = s(b, c) := by
      generalize hRg : eR = eRv at heRJ hene
      induction eRv using Sym2.ind with | h x y =>
      obtain ⟨z, hxy, hxz, hyz, _, hJe⟩ := undirTri_third_vertex heRJ
      rw [hJe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heSJ
      rcases heSJ.resolve_left (Ne.symm hene) with hS1 | hS2
      · exact ⟨x, y, z, hxy, hxz, hyz, rfl, hS1⟩
      · exact ⟨y, x, z, hxy.symm, hyz, hxz, Sym2.eq_swap, hS2⟩
    obtain ⟨a, b, c, hab, hac, hbc, heR_eq, heS_eq⟩ := hex_abc
    -- Dual `W₅` obstruction: cannot simultaneously have `P' ∈ uPrivComps I` meeting `S` AND `Q' ∈ uPrivComps K` meeting `R`!
    have hnot_both : ¬ ((∃ P' ∈ uPrivComps H M I, ¬ Disjoint (triEdges P') (triEdges S)) ∧
        (∃ Q' ∈ uPrivComps H M K, ¬ Disjoint (triEdges Q') (triEdges R))) := by
      rintro ⟨⟨P', hP', hP'S⟩, ⟨Q', hQ', hQ'R⟩⟩
      -- Extract shared edges `eRI ∈ R ∩ I`, `eSK ∈ S ∩ K`, `eSP' ∈ S ∩ P'`, `eRQ' ∈ R ∩ Q'`.
      obtain ⟨eRI, heRI_R, heRI_I⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hIR).2
      obtain ⟨eSK, heSK_S, heSK_K⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hKS).2
      obtain ⟨eSP', heSP'_P, heSP'_S⟩ := Finset.not_disjoint_iff.mp hP'S
      obtain ⟨eRQ', heRQ'_Q, heRQ'_R⟩ := Finset.not_disjoint_iff.mp hQ'R
      have hanchI := uAnchorEdge_spec hk4 hM hmax hIa
      have hanchK := uAnchorEdge_spec hk4 hM hmax hKa
      have hdRP' := uAfterAnchors_disjoint_privComps hk4 hM hmax hR hIR hIa hP'
      have hdSQ' := uAfterAnchors_disjoint_privComps hk4 hM hmax hS hKS hKa hQ'
      have hdIS : Disjoint (triEdges I) (triEdges S) := by
        by_contra hnd; have hmem : I ∈ uContacts M S := Finset.mem_filter.mpr ⟨hIM, fun hd => hnd hd.symm⟩
        rw [hScon, Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hJI.symm hIK
      have hdKR : Disjoint (triEdges K) (triEdges R) := by
        by_contra hnd; have hmem : K ∈ uContacts M R := Finset.mem_filter.mpr ⟨hKM, fun hd => hnd hd.symm⟩
        rw [hRcon, Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hJK.symm (Ne.symm hIK)
      have hdP'J := (Finset.mem_filter.mp hP').2.2 J hJM hJI
      have hdQ'J := (Finset.mem_filter.mp hQ').2.2 J hJM hJK
      have hdP'K := (Finset.mem_filter.mp hP').2.2 K hKM (Ne.symm hIK)
      have hdJI := hM.2 J hJM I hIM hJI
      have hdJK := hM.2 J hJM K hKM hJK
      -- Helper extracting `b ∈ e2` and `b ∈ e4` from a 5-cycle `(T0, J, T2, T3, T4)` sharing `e0 = s(x, b)` and `e1 = s(b, y)`.
      have hhub_b : ∀ {T0 T2 T3 T4 : UndirTri G} {f0 f1 f2 f3 f4 : Sym2 V},
          T0 ≠ J → T0 ≠ T2 → T0 ≠ T3 → T0 ≠ T4 → J ≠ T2 → J ≠ T3 → J ≠ T4 → T2 ≠ T3 → T2 ≠ T4 → T3 ≠ T4 →
          f0 ≠ f1 → f0 ≠ f2 → f0 ≠ f3 → f0 ≠ f4 → f1 ≠ f2 → f1 ≠ f3 → f1 ≠ f4 → f2 ≠ f3 → f2 ≠ f4 → f3 ≠ f4 →
          f0 ∈ triEdges T0 → f0 ∈ triEdges J → f1 ∈ triEdges J → f1 ∈ triEdges T2 →
          f2 ∈ triEdges T2 → f2 ∈ triEdges T3 → f3 ∈ triEdges T3 → f3 ∈ triEdges T4 →
          f4 ∈ triEdges T4 → f4 ∈ triEdges T0 →
          b ∈ f0 → b ∈ f1 → (∀ z : V, z ∈ f0 → z ∈ f1 → z = b) →
          b ∈ f2 := by
        intro T0 T2 T3 T4 f0 f1 f2 f3 f4 ht01 ht02 ht03 ht04 ht12 ht13 ht14 ht23 ht24 ht34
          hf01 hf02 hf03 hf04 hf12 hf13 hf14 hf23 hf24 hf34
          h0a h0b h1a h1b h2a h2b h3a h3b h4a h4b hb0 hb1 huniq
        let tf : Fin 5 → UndirTri G := ![T0, J, T2, T3, T4]
        let ef : Fin 5 → Sym2 V := ![f0, f1, f2, f3, f4]
        have hti : Function.Injective tf := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp [tf] at hij ⊢
          all_goals first | exact ht01 hij | exact ht01 hij.symm | exact ht02 hij | exact ht02 hij.symm
                          | exact ht03 hij | exact ht03 hij.symm | exact ht04 hij | exact ht04 hij.symm
                          | exact ht12 hij | exact ht12 hij.symm | exact ht13 hij | exact ht13 hij.symm
                          | exact ht14 hij | exact ht14 hij.symm | exact ht23 hij | exact ht23 hij.symm
                          | exact ht24 hij | exact ht24 hij.symm | exact ht34 hij | exact ht34 hij.symm
        have hei : Function.Injective ef := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp [ef] at hij ⊢
          all_goals first | exact hf01 hij | exact hf01 hij.symm | exact hf02 hij | exact hf02 hij.symm
                          | exact hf03 hij | exact hf03 hij.symm | exact hf04 hij | exact hf04 hij.symm
                          | exact hf12 hij | exact hf12 hij.symm | exact hf13 hij | exact hf13 hij.symm
                          | exact hf14 hij | exact hf14 hij.symm | exact hf23 hij | exact hf23 hij.symm
                          | exact hf24 hij | exact hf24 hij.symm | exact hf34 hij | exact hf34 hij.symm
        have hsh : ∀ i : Fin 5, ef i ∈ triEdges (tf i) ∧ ef i ∈ triEdges (tf ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) := by
          intro i; fin_cases i <;> exact ⟨‹_›, ‹_›⟩
        obtain ⟨hub, _, _, _, hhe, _⟩ := k4Free_conflict_c5_forces_W5 hk4 hti hei hsh
        have hhb : hub = b := huniq hub
          (by rw [show f0 = ef 0 from rfl, hhe 0]; exact Sym2.mem_mk_left _ _)
          (by rw [show f1 = ef 1 from rfl, hhe 1]; exact Sym2.mem_mk_left _ _)
        rw [← hhb, show f2 = ef 2 from rfl, hhe 2]; exact Sym2.mem_mk_left _ _
      have huniq_b : ∀ z : V, z ∈ eR → z ∈ eS → z = b := fun z h1 h2 => by
        rw [heR_eq, Sym2.mem_iff] at h1; rw [heS_eq, Sym2.mem_iff] at h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h
        · exact (hab h).elim
        · exact (hac h).elim
        · rfl
        · exact (hbc h).elim
      have hbR : b ∈ eR := by rw [heR_eq]; exact Sym2.mem_mk_right _ _
      have hbS : b ∈ eS := by rw [heS_eq]; exact Sym2.mem_mk_left _ _
      -- Cycle 1: `(R, J, S, P', I)` forces `b ∈ eSP'`!
      have hb_eSP' : b ∈ eSP' := hhub_b (T0 := R) (T2 := S) (T3 := P') (T4 := I)
        (f0 := eR) (f1 := eS) (f2 := eSP') (f3 := uAnchorEdge H M I) (f4 := eRI)
        hRJ_ne (hne_d hdisjRS) (hne_d hdRP') (fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR).1).2 (h ▸ hIM))
        hSJ_ne.symm (hne_d hdP'J.symm) hJI
        (fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS).1).2 (by
          have : S ∈ uPrivComps H M I := h ▸ hP'
          have hc := ((mem_uPrivComps_iff_uContacts_eq_singleton hIM).mp this).2
          have : J ∈ ({I} : Finset (UndirTri G)) := hc ▸ (by rw [hScon]; simp)
          exact (hJI (Finset.mem_singleton.mp this)).elim))
        (hne_d hdIS.symm) (fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP').1).2 (h ▸ hIM))
        hene (fun h => Finset.disjoint_left.mp hdisjRS heRR (h ▸ heSP'_S))
        (fun h => Finset.disjoint_left.mp hdJI heRJ (h ▸ hanchI.1))
        (fun h => Finset.disjoint_left.mp hdJI heRJ (h ▸ heRI_I))
        (fun h => Finset.disjoint_left.mp hdP'J (h ▸ heSP'_P) heSJ)
        (fun h => Finset.disjoint_left.mp hdIS hanchI.1 (h ▸ heSS))
        (fun h => Finset.disjoint_left.mp hdisjRS (h ▸ heRI_R) heSS)
        (fun h => Finset.disjoint_left.mp hdIS (h ▸ hanchI.1) heSP'_S)
        (fun h => Finset.disjoint_left.mp hdisjRS (h ▸ heRI_R) heSP'_S)
        (fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp hR).2 (h ▸ heRI_R) (Finset.mem_image_of_mem _ hIa))
        heRR heRJ heSJ heSS heSP'_S heSP'_P (hanchI.2 P' hP') hanchI.1 heRI_I heRI_R hbR hbS huniq_b
      -- Cycle 2: `(R, J, S, K, Q')` forces `b ∈ eSK`!
      have hb_eSK : b ∈ eSK := hhub_b (T0 := R) (T2 := S) (T3 := K) (T4 := Q')
        (f0 := eR) (f1 := eS) (f2 := eSK) (f3 := uAnchorEdge H M K) (f4 := eRQ')
        hRJ_ne (hne_d hdisjRS) (hne_d hdKR.symm)
        (fun h => by
          have : R ∈ uPrivComps H M K := h ▸ hQ'
          have hc := ((mem_uPrivComps_iff_uContacts_eq_singleton hKM).mp this).2
          have : J ∈ ({K} : Finset (UndirTri G)) := hc ▸ (by rw [hRcon]; simp)
          exact hJK (Finset.mem_singleton.mp this))
        hSJ_ne.symm hJK (hne_d hdQ'J.symm)
        (fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS).1).2 (h ▸ hKM))
        (hne_d hdSQ') (fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hQ').1).2 (h ▸ hKM))
        hene (fun h => Finset.disjoint_left.mp hdisjRS heRR (h ▸ heSK_S))
        (fun h => Finset.disjoint_left.mp hdJK heRJ (h ▸ hanchK.1))
        (fun h => Finset.disjoint_left.mp hdQ'J (h ▸ heRQ'_Q) heRJ)
        (fun h => Finset.disjoint_left.mp hdJK heSJ (h ▸ heSK_K))
        (fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp hS).2 (h ▸ heSS) (Finset.mem_image_of_mem _ hKa))
        (fun h => Finset.disjoint_left.mp hdisjRS (h ▸ heRQ'_R) heSS)
        (fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp hS).2 (h ▸ heSK_S) (Finset.mem_image_of_mem _ hKa))
        (fun h => Finset.disjoint_left.mp hdisjRS (h ▸ heRQ'_R) heSK_S)
        (fun h => Finset.disjoint_left.mp hdKR hanchK.1 (h ▸ heRQ'_R))
        heRR heRJ heSJ heSS heSK_S heSK_K hanchK.1 (hanchK.2 Q' hQ') heRQ'_Q heRQ'_R hbR hbS huniq_b
      -- Both `eSP'` and `eSK` belong to `triEdges S \ {s(b, c)}` and contain `b`, hence `eSP' = eSK`, contradicting `Disjoint P' K`!
      obtain ⟨e_s, _, _, hce_s, _, hSe⟩ := undirTri_third_vertex (heS_eq ▸ heSS)
      have h1_eq : eSP' = s(b, e_s) := by
        rw [hSe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heSP'_S
        rcases heSP'_S with h | h | h
        · exact (Finset.disjoint_left.mp hdP'J (h ▸ heSP'_P) (heS_eq ▸ heSJ)).elim
        · rcases Sym2.mem_iff.mp (h ▸ hb_eSP') with h' | h'
          · exact (hbc h').elim
          · exact ((mem_triEdges_iff.mp (show s(b, e_s) ∈ triEdges S by rw [hSe]; simp)).1 h').elim
        · exact h
      have h2_eq : eSK = s(b, e_s) := by
        rw [hSe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heSK_S
        rcases heSK_S with h | h | h
        · exact (Finset.disjoint_left.mp hdJK (heS_eq ▸ heSJ) (h ▸ heSK_K)).elim
        · rcases Sym2.mem_iff.mp (h ▸ hb_eSK) with h' | h'
          · exact (hbc h').elim
          · exact ((mem_triEdges_iff.mp (show s(b, e_s) ∈ triEdges S by rw [hSe]; simp)).1 h').elim
        · exact h
      exact Finset.disjoint_left.mp hdP'K (h1_eq ▸ heSP'_P) (h2_eq ▸ heSK_K)
    -- Pick disjoint `P ∈ uPrivComps I` (avoiding `S`) and `Q ∈ uPrivComps K` (avoiding `R`)!
    have hInoS : uAnchorEdge H M I ∉ triEdges S := fun hm => by
      have hmem : I ∈ uContacts M S := Finset.mem_filter.mpr
        ⟨hIM, Finset.not_disjoint_iff.mpr ⟨_, hm, (uAnchorEdge_spec hk4 hM hmax hIa).1⟩⟩
      rw [hScon, Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hJI.symm hIK
    have hKnoR : uAnchorEdge H M K ∉ triEdges R := fun hm => by
      have hmem : K ∈ uContacts M R := Finset.mem_filter.mpr
        ⟨hKM, Finset.not_disjoint_iff.mpr ⟨_, hm, (uAnchorEdge_spec hk4 hM hmax hKa).1⟩⟩
      rw [hRcon, Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hJK.symm (Ne.symm hIK)
    have hexPQ : ∃ P ∈ uPrivComps H M I, ∃ Q ∈ uPrivComps H M K,
        Disjoint (triEdges P) (triEdges S) ∧ Disjoint (triEdges Q) (triEdges R) ∧
        Disjoint (triEdges P) (triEdges Q) := by
      by_cases hIall : ∀ P ∈ uPrivComps H M I, Disjoint (triEdges P) (triEdges S)
      · have hbadK := uPrivComps_hit_at_most_one hk4 hM hmax hKa hKnoR
        have hK2 : 2 ≤ (uPrivComps H M K).card := (Finset.mem_filter.mp hKH).2
        have hgK : 0 < ((uPrivComps H M K).filter fun Q => Disjoint (triEdges Q) (triEdges R)).card := by
          have := Finset.card_filter_add_card_filter_not (s := uPrivComps H M K)
            (p := fun Q => Disjoint (triEdges Q) (triEdges R)); omega
        obtain ⟨Q, hQf⟩ := Finset.card_pos.mp hgK
        obtain ⟨hQ, hQR⟩ := Finset.mem_filter.mp hQf
        have hInoQ : uAnchorEdge H M I ∉ triEdges Q := fun hm =>
          Finset.disjoint_left.mp ((Finset.mem_filter.mp hQ).2.2 I hIM hIK) hm
            (uAnchorEdge_spec hk4 hM hmax hIa).1
        have hbadI := uPrivComps_hit_at_most_one hk4 hM hmax hIa hInoQ
        have hI2 : 2 ≤ (uPrivComps H M I).card := (Finset.mem_filter.mp hIH).2
        have hgI : 0 < ((uPrivComps H M I).filter fun P => Disjoint (triEdges P) (triEdges Q)).card := by
          have := Finset.card_filter_add_card_filter_not (s := uPrivComps H M I)
            (p := fun P => Disjoint (triEdges P) (triEdges Q)); omega
        obtain ⟨P, hPf⟩ := Finset.card_pos.mp hgI
        obtain ⟨hP, hPQ⟩ := Finset.mem_filter.mp hPf
        exact ⟨P, hP, Q, hQ, hIall P hP, hQR, hPQ⟩
      · push Not at hIall
        have hKall : ∀ Q ∈ uPrivComps H M K, Disjoint (triEdges Q) (triEdges R) := fun Q hQ => by
          by_contra hnd; exact hnot_both ⟨hIall, ⟨Q, hQ, hnd⟩⟩
        have hbadI := uPrivComps_hit_at_most_one hk4 hM hmax hIa hInoS
        have hI2 : 2 ≤ (uPrivComps H M I).card := (Finset.mem_filter.mp hIH).2
        have hgI : 0 < ((uPrivComps H M I).filter fun P => Disjoint (triEdges P) (triEdges S)).card := by
          have := Finset.card_filter_add_card_filter_not (s := uPrivComps H M I)
            (p := fun P => Disjoint (triEdges P) (triEdges S)); omega
        obtain ⟨P, hPf⟩ := Finset.card_pos.mp hgI
        obtain ⟨hP, hPS⟩ := Finset.mem_filter.mp hPf
        have hKnoP : uAnchorEdge H M K ∉ triEdges P := fun hm =>
          Finset.disjoint_left.mp ((Finset.mem_filter.mp hP).2.2 K hKM (Ne.symm hIK)) hm
            (uAnchorEdge_spec hk4 hM hmax hKa).1
        have hbadK := uPrivComps_hit_at_most_one hk4 hM hmax hKa hKnoP
        have hK2 : 2 ≤ (uPrivComps H M K).card := (Finset.mem_filter.mp hKH).2
        have hgK : 0 < ((uPrivComps H M K).filter fun Q => Disjoint (triEdges Q) (triEdges P)).card := by
          have := Finset.card_filter_add_card_filter_not (s := uPrivComps H M K)
            (p := fun Q => Disjoint (triEdges Q) (triEdges P)); omega
        obtain ⟨Q, hQf⟩ := Finset.card_pos.mp hgK
        obtain ⟨hQ, hQP⟩ := Finset.mem_filter.mp hQf
        exact ⟨P, hP, Q, hQ, hPS, hKall Q hQ, hQP.symm⟩
    obtain ⟨P, hP, Q, hQ, hPS, hQR, hPQ⟩ := hexPQ
    have hRP := uAfterAnchors_disjoint_privComps hk4 hM hmax hR hIR hIa hP
    have hSQ := uAfterAnchors_disjoint_privComps hk4 hM hmax hS hKS hKa hQ
    have hle := uExchange_card_le hM hmax (S := {J, I, K}) (X := {R, S, P, Q})
      (Finset.insert_subset hJM (Finset.insert_subset hIM (Finset.singleton_subset_iff.mpr hKM)))
      (Finset.insert_subset (Finset.mem_filter.mp hR).1
        (Finset.insert_subset (Finset.mem_filter.mp hS).1
          (Finset.insert_subset (Finset.mem_filter.mp hP).1
            (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hQ).1))))
      (fun p hp q hq hpq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
        all_goals first | exact (hpq rfl).elim | exact hdisjRS | exact hdisjRS.symm
                        | exact hRP | exact hRP.symm | exact hQR | exact hQR.symm
                        | exact hPS | exact hPS.symm | exact hSQ | exact hSQ.symm
                        | exact hPQ | exact hPQ.symm)
      (fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · rw [hRcon]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        · rw [hScon]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        · rw [((mem_uPrivComps_iff_uContacts_eq_singleton hIM).mp hP).2]; simp
        · rw [((mem_uPrivComps_iff_uContacts_eq_singleton hKM).mp hQ).2]; simp)
    rw [Finset.card_insert_of_notMem (by simp [hne_d hdisjRS, hne_d hRP, hne_d hQR.symm]),
      Finset.card_insert_of_notMem (by simp [hne_d hPS.symm, hne_d hSQ]),
      Finset.card_pair (hne_d hPQ),
      Finset.card_insert_of_notMem (by simp [hJI, hJK]), Finset.card_pair hIK] at hle
    omega

/-- Core `K₄`-free undirected fractional packing bound parameterized by heavy-group surplus cap
`a ∈ [0, 1]` (proving both universal `5 / 3` at `a = 1` and cap-`d` `(5d - 4) / (3d - 2)` at
`a = (d - 2) / d`). -/
private lemma k4Free_undir_frac_of_surplus_cap {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    (H : Finset (UndirTri G)) {a : ℝ} (ha_nn : 0 ≤ a) (ha_le1 : a ≤ 1)
    (y : {t : UndirTri G // t ∈ H} → ℝ)
    (hy : IsFracPacking (undirSelMatrix G H) (fun _ => 1) y)
    (hsurp : ∀ (M : Finset (UndirTri G)), IsUndirTriPacking G H M → M.card = nuUndir G H →
      ∀ I ∈ uHeavyCenters H M,
        (∀ P ∈ uPrivComps H M I,
          (if hP : P ∈ H then y ⟨P, hP⟩ else 0) ≤ (if hI : I ∈ H then y ⟨I, hI⟩ else 0)) →
        (∑ P ∈ uPrivComps H M I, if hP : P ∈ H then y ⟨P, hP⟩ else 0) -
          (if hI : I ∈ H then y ⟨I, hI⟩ else 0) ≤ a) :
    (2 + a) * (2 * (∑ t : {t : UndirTri G // t ∈ H}, y t) - 3 * (nuUndir G H : ℝ)) ≤
      a * (nuUndir G H : ℝ) := by
  let y0 : UndirTri G → ℝ := fun T => if h : T ∈ H then y ⟨T, h⟩ else 0
  have hy0_nn : ∀ T : UndirTri G, 0 ≤ y0 T := fun T => by
    dsimp only [y0]; split_ifs; exact hy.1 _; exact le_rfl
  have hY_eq : ∑ T ∈ H, y0 T = ∑ t : {t : UndirTri G // t ∈ H}, y t := by
    rw [← Finset.sum_attach H y0]
    refine Finset.sum_congr rfl fun t _ => by simp [y0, t.2]
  let edgeLoad (e : Sym2 V) : ℝ := ∑ T ∈ H.filter (fun T => e ∈ triEdges T), y0 T
  have hedgeLoad_le1 : ∀ e : Sym2 V, edgeLoad e ≤ 1 := fun e => by
    by_cases heG : e ∈ G.edgeFinset
    · have h1 := hy.2 ⟨e, heG⟩
      have heq : edgeLoad e = ∑ t : {t : UndirTri G // t ∈ H},
          (undirSelMatrix G H t ⟨e, heG⟩ : ℝ) * y t := by
        dsimp only [edgeLoad]
        rw [Finset.sum_filter, ← Finset.sum_attach H]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [undirSelMatrix, y0, t.2, ↓reduceDIte]
        split_ifs <;> simp
      rw [heq]; simpa using h1
    · have hemp : H.filter (fun T => e ∈ triEdges T) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun T hT =>
          heG (triEdges_subset_edgeFinset T (Finset.mem_filter.mp hT).2)
      dsimp only [edgeLoad]; rw [hemp, Finset.sum_empty]; exact zero_le_one
  -- Pick a maximum packing `M` maximizing `∑ I ∈ M, y0 I`.
  let MaxPacks := H.powerset.filter fun M => IsUndirTriPacking G H M ∧ M.card = nuUndir G H
  obtain ⟨M₀, hM₀, hM₀c⟩ := exists_max_undirTriPacking G H
  have hMP_ne : MaxPacks.Nonempty :=
    ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM₀.1, hM₀, hM₀c⟩⟩
  obtain ⟨M, hMmem, hMmax_y⟩ := MaxPacks.exists_max_image (fun P => ∑ I ∈ P, y0 I) hMP_ne
  obtain ⟨_, hM, hmax⟩ := Finset.mem_filter.mp hMmem
  have hswap_le : ∀ I ∈ uActiveCenters H M, ∀ P ∈ uPrivComps H M I, y0 P ≤ y0 I := by
    intro I hIa P hP
    have hIM : I ∈ M := (Finset.mem_filter.mp hIa).1
    obtain ⟨hPHM, _, hPother⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPH, hPnM⟩ := Finset.mem_sdiff.mp hPHM
    let M' := insert P (M.erase I)
    have hPnE : P ∉ M.erase I := fun h => hPnM (Finset.mem_erase.mp h).2
    have hM'pack : IsUndirTriPacking G H M' := by
      refine ⟨Finset.insert_subset hPH ((Finset.erase_subset I M).trans hM.1),
        fun t₁ h1 t₂ h2 hne => ?_⟩
      simp only [M', Finset.mem_insert, Finset.mem_erase] at h1 h2
      rcases h1 with rfl | ⟨h1ne, h1M⟩ <;> rcases h2 with rfl | ⟨h2ne, h2M⟩
      · exact (hne rfl).elim
      · exact hPother t₂ h2M h2ne
      · exact (hPother t₁ h1M h1ne).symm
      · exact hM.2 t₁ h1M t₂ h2M hne
    have hM'card : M'.card = nuUndir G H := by
      dsimp only [M']; rw [Finset.card_insert_of_notMem hPnE, Finset.card_erase_of_mem hIM]
      have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨I, hIM⟩; omega
    have hle := hMmax_y M' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'pack.1, hM'pack, hM'card⟩)
    rw [Finset.sum_insert hPnE] at hle
    have hMsum := Finset.add_sum_erase M y0 hIM
    linarith
  let Priv := (uActiveCenters H M).biUnion (uPrivComps H M)
  let R2 := (H \ M).filter fun R => (uContacts M R).card = 2
  let R3 := (H \ M).filter fun R => (uContacts M R).card = 3
  have hPriv_eq : Priv = (H \ M).filter fun R => (uContacts M R).card = 1 := by
    ext R; simp only [Priv, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨I, hIa, hP⟩
      have hIM := (Finset.mem_filter.mp hIa).1
      obtain ⟨hRHM, hcon⟩ := (mem_uPrivComps_iff_uContacts_eq_singleton hIM).mp hP
      exact ⟨hRHM, by rw [hcon, Finset.card_singleton]⟩
    · rintro ⟨hRHM, hcard1⟩
      obtain ⟨I, hcon⟩ := Finset.card_eq_one.mp hcard1
      have hIM : I ∈ M := (Finset.mem_filter.mp (hcon ▸ Finset.mem_singleton_self I)).1
      have hRP : R ∈ uPrivComps H M I := (mem_uPrivComps_iff_uContacts_eq_singleton hIM).mpr ⟨hRHM, hcon⟩
      exact ⟨I, Finset.mem_filter.mpr ⟨hIM, ⟨R, hRP⟩⟩, hRP⟩
  have hPriv_disj : ((uActiveCenters H M) : Set (UndirTri G)).PairwiseDisjoint (uPrivComps H M) :=
    fun I hI J hJ hne => uPrivComps_disjoint (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).1
      (Finset.mem_filter.mp (Finset.mem_coe.mp hJ)).1 hne
  have h12 : Disjoint Priv R2 := by
    rw [hPriv_eq, Finset.disjoint_left]; intro R h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have h13 : Disjoint (Priv ∪ R2) R3 := by
    rw [hPriv_eq, Finset.disjoint_left]; intro R h1 h2
    have h3 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with ha | hb
    · have := (Finset.mem_filter.mp ha).2; omega
    · have := (Finset.mem_filter.mp hb).2; omega
  have hunion : H \ M = (Priv ∪ R2) ∪ R3 := by
    ext R; simp only [Finset.mem_union, hPriv_eq, R2, R3, Finset.mem_filter]
    constructor
    · intro hRHM
      have hpos : 1 ≤ (uContacts M R).card :=
        Finset.card_pos.mpr (uContacts_nonempty_of_max hM hmax (Finset.mem_sdiff.mp hRHM).1)
      have hle3 : (uContacts M R).card ≤ 3 := uContacts_card_le_three hM R
      have hc : (uContacts M R).card = 1 ∨ (uContacts M R).card = 2 ∨ (uContacts M R).card = 3 := by omega
      rcases hc with h | h | h
      · exact Or.inl (Or.inl ⟨hRHM, h⟩)
      · exact Or.inl (Or.inr ⟨hRHM, h⟩)
      · exact Or.inr ⟨hRHM, h⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  set Y : ℝ := ∑ T ∈ H, y0 T
  set C : ℝ := ∑ I ∈ M, y0 I
  set C_A : ℝ := ∑ I ∈ uActiveCenters H M, y0 I
  set C_H : ℝ := ∑ I ∈ uHeavyCenters H M, y0 I
  set Q : ℝ := ∑ I ∈ uActiveCenters H M, ∑ P ∈ uPrivComps H M I, y0 P
  set W2 : ℝ := ∑ R ∈ R2, y0 R
  set Z : ℝ := ∑ R ∈ R3, y0 R
  set U : ℝ := ∑ I ∈ M, ∑ e ∈ triEdges I, (1 - edgeLoad e)
  have hQ_eq : Q = ∑ R ∈ Priv, y0 R := (Finset.sum_biUnion hPriv_disj).symm
  have hF_split : Y = C + Q + W2 + Z := by
    have hHM_split : ∑ R ∈ H \ M, y0 R = Q + W2 + Z := by
      rw [hunion, Finset.sum_union h13, Finset.sum_union h12, hQ_eq]
    have hF_eq : Y = C + ∑ R ∈ H \ M, y0 R := by
      dsimp only [Y, C]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hM.1]
    linarith
  let Msup : Finset (Sym2 V) := M.biUnion triEdges
  have hM_disj_edges : (M : Set (UndirTri G)).PairwiseDisjoint triEdges :=
    fun I hI J hJ hne => hM.2 I hI J hJ hne
  have hcard_inter_M : ∀ R ∈ H \ M, (triEdges R ∩ Msup).card = (uContacts M R).card := by
    intro R hRHM
    have hRnM : R ∉ M := (Finset.mem_sdiff.mp hRHM).2
    have hex : ∀ e ∈ triEdges R ∩ Msup, ∃ I ∈ uContacts M R, e ∈ triEdges I := by
      intro e he
      obtain ⟨heR, heSup⟩ := Finset.mem_inter.mp he
      obtain ⟨I, hIM, heI⟩ := Finset.mem_biUnion.mp heSup
      exact ⟨I, Finset.mem_filter.mpr ⟨hIM, Finset.not_disjoint_iff.mpr ⟨e, heR, heI⟩⟩, heI⟩
    refine Finset.card_bij (fun e he => (hex e he).choose) (fun e he => (hex e he).choose_spec.1)
      (fun e₁ h1 e₂ h2 heq => ?_) (fun I hI => ?_)
    · by_contra hne
      set I := (hex e₁ h1).choose
      have hRneI : R ≠ I := fun h => hRnM (h ▸ (Finset.mem_filter.mp (hex e₁ h1).choose_spec.1).1)
      exact hRneI (undirTri_unique_of_two_edges hne
        (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
        (hex e₁ h1).choose_spec.2 (heq ▸ (hex e₂ h2).choose_spec.2))
    · obtain ⟨hIM, hnd⟩ := Finset.mem_filter.mp hI
      obtain ⟨e, heR, heI⟩ := Finset.not_disjoint_iff.mp hnd
      have he_in : e ∈ triEdges R ∩ Msup := Finset.mem_inter.mpr ⟨heR, Finset.mem_biUnion.mpr ⟨I, hIM, heI⟩⟩
      refine ⟨e, he_in, ?_⟩
      set I' := (hex e he_in).choose
      by_contra hne
      exact Finset.disjoint_left.mp (hM.2 I' (Finset.mem_filter.mp (hex e he_in).choose_spec.1).1 I hIM hne)
        (hex e he_in).choose_spec.2 heI
  have hS0_id : 2 * Y - 3 * (M.card : ℝ) = Q - C - Z - U := by
    have hLHS : ∑ e ∈ Msup, edgeLoad e = 3 * (M.card : ℝ) - U := by
      rw [Finset.sum_biUnion hM_disj_edges]
      have h3M : (3 * (M.card : ℝ)) = ∑ I ∈ M, ∑ _e ∈ triEdges I, (1 : ℝ) := by
        simp [triEdges_card]; ring
      rw [h3M]; dsimp only [U]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hRHS : ∑ e ∈ Msup, edgeLoad e = 3 * C + Q + 2 * W2 + 3 * Z := by
      have hswap : ∑ e ∈ Msup, edgeLoad e = ∑ T ∈ H, ((triEdges T ∩ Msup).card : ℝ) * y0 T := by
        dsimp only [edgeLoad]
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : Msup.filter (fun e => e ∈ triEdges T) = triEdges T ∩ Msup := by
          ext e; simp [Finset.mem_inter, and_comm]
        rw [hfilt]
      rw [hswap]
      have hsplitM : ∑ T ∈ H, ((triEdges T ∩ Msup).card : ℝ) * y0 T =
          (∑ I ∈ M, ((triEdges I ∩ Msup).card : ℝ) * y0 I) +
          (∑ R ∈ H \ M, ((triEdges R ∩ Msup).card : ℝ) * y0 R) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hM.1]
      rw [hsplitM]
      have hMterm : ∑ I ∈ M, ((triEdges I ∩ Msup).card : ℝ) * y0 I = 3 * C := by
        dsimp only [C]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I hIM => ?_
        rw [Finset.inter_eq_left.mpr (Finset.subset_biUnion_of_mem triEdges hIM), triEdges_card I]; norm_num
      have hHMterm : ∑ R ∈ H \ M, ((triEdges R ∩ Msup).card : ℝ) * y0 R = Q + 2 * W2 + 3 * Z := by
        rw [Finset.sum_congr rfl fun R hR => by rw [hcard_inter_M R hR]]
        rw [hunion, Finset.sum_union h13, Finset.sum_union h12]
        have hP1 : ∑ R ∈ Priv, ((uContacts M R).card : ℝ) * y0 R = Q := by
          rw [hQ_eq]
          refine Finset.sum_congr rfl fun R hR => by
            rw [hPriv_eq] at hR; rw [(Finset.mem_filter.mp hR).2]; norm_num
        have hP2 : ∑ R ∈ R2, ((uContacts M R).card : ℝ) * y0 R = 2 * W2 := by
          dsimp only [W2]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun R hR => by rw [(Finset.mem_filter.mp hR).2]; norm_num
        have hP3 : ∑ R ∈ R3, ((uContacts M R).card : ℝ) * y0 R = 3 * Z := by
          dsimp only [Z]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun R hR => by rw [(Finset.mem_filter.mp hR).2]; norm_num
        rw [hP1, hP2, hP3]
      rw [hMterm, hHMterm]; ring
    linarith
  let Hcnt : ℝ := ((uHeavyCenters H M).card : ℝ)
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun e _ =>
    sub_nonneg.mpr (hedgeLoad_le1 e)
  have hQC_le : Q - C ≤ a * Hcnt := by
    have hQ_all : Q = ∑ I ∈ M, ∑ P ∈ uPrivComps H M I, y0 P := by
      dsimp only [Q]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun I hIM hnot => ?_
      have hemp : uPrivComps H M I = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hne =>
        hnot (Finset.mem_filter.mpr ⟨hIM, hne⟩)
      simp [hemp]
    rw [hQ_all]; dsimp only [C]; rw [← Finset.sum_sub_distrib]
    calc ∑ I ∈ M, ((∑ P ∈ uPrivComps H M I, y0 P) - y0 I)
        ≤ ∑ I ∈ M, if I ∈ uHeavyCenters H M then a else 0 := by
          refine Finset.sum_le_sum fun I hIM => ?_
          by_cases hIH : I ∈ uHeavyCenters H M
          · rw [ite_eq_left hIH]
            exact hsurp M hM hmax I hIH fun P hP => hswap_le I (uHeavy_sub_uActive H M hIH) P hP
          · rw [ite_eq_right hIH]
            have hlt2 : (uPrivComps H M I).card ≤ 1 := by
              by_contra hge; exact hIH (Finset.mem_filter.mpr ⟨hIM, by omega⟩)
            by_cases hne : (uPrivComps H M I).Nonempty
            · have hcard1 : (uPrivComps H M I).card = 1 := by have := Finset.card_pos.mpr hne; omega
              obtain ⟨P, hPeq⟩ := Finset.card_eq_one.mp hcard1
              have hle := hswap_le I (Finset.mem_filter.mpr ⟨hIM, hne⟩) P (hPeq ▸ Finset.mem_singleton_self P)
              rw [hPeq, Finset.sum_singleton]; linarith
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; linarith [hy0_nn I]
      _ = a * Hcnt := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hfilt : M.filter (fun I => I ∈ uHeavyCenters H M) = uHeavyCenters H M := by
            ext I; simp [uHeavyCenters]
          rw [hfilt]
  -- Heavy non-anchor capacity bound: `2 * Hcnt ≤ 2 * C_H + U + D + (A - Q - C_A) + 2 * Z`.
  let NonAnch (I : UndirTri G) : Finset (Sym2 V) := (triEdges I).erase (uAnchorEdge H M I)
  let HNA : Finset (Sym2 V) := (uHeavyCenters H M).biUnion NonAnch
  have hHNA_disj : ((uHeavyCenters H M) : Set (UndirTri G)).PairwiseDisjoint NonAnch :=
    fun I hI J hJ hne =>
      (hM.2 I (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).1
            J (Finset.mem_filter.mp (Finset.mem_coe.mp hJ)).1 hne).mono
        (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hHNA_card : (HNA.card : ℝ) = 2 * Hcnt := by
    have hnat : HNA.card = 2 * (uHeavyCenters H M).card := by
      rw [Finset.card_biUnion hHNA_disj]
      have h2 : ∀ I ∈ uHeavyCenters H M, (NonAnch I).card = 2 := fun I hI => by
        have ha := (uAnchorEdge_spec hk4 hM hmax (uHeavy_sub_uActive H M hI)).1
        have h3 := triEdges_card I
        have := Finset.card_erase_add_one ha
        dsimp only [NonAnch]; omega
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    dsimp only [Hcnt]; exact_mod_cast hnat
  have hHNA_sub_Msup : HNA ⊆ Msup := fun e he => by
    obtain ⟨I, hIH, heI⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨I, (Finset.mem_filter.mp hIH).1, Finset.mem_of_mem_erase heI⟩
  have hHNA_disj_anch : Disjoint HNA (uAnchorsOnly H M) := by
    rw [Finset.disjoint_left]; intro e heH heA
    obtain ⟨I, hIH, heI⟩ := Finset.mem_biUnion.mp heH
    obtain ⟨K, hKa, rfl⟩ := Finset.mem_image.mp heA
    by_cases hIK : I = K
    · subst hIK; exact (Finset.mem_erase.mp heI).1 rfl
    · exact Finset.disjoint_left.mp (hM.2 I (Finset.mem_filter.mp hIH).1 K (Finset.mem_filter.mp hKa).1 hIK)
        (Finset.mem_of_mem_erase heI) (uAnchorEdge_spec hk4 hM hmax hKa).1
  have h2H_split : 2 * Hcnt = (∑ e ∈ HNA, (1 - edgeLoad e)) + ∑ T ∈ H, ((triEdges T ∩ HNA).card : ℝ) * y0 T := by
    have h1 : 2 * Hcnt = ∑ e ∈ HNA, ((1 - edgeLoad e) + edgeLoad e) := by simp [hHNA_card]
    rw [h1, Finset.sum_add_distrib]; congr 1
    dsimp only [edgeLoad]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : HNA.filter (fun e => e ∈ triEdges T) = triEdges T ∩ HNA := by
      ext e; simp [Finset.mem_inter, and_comm]
    rw [hfilt]
  have hunused_le : ∑ e ∈ HNA, (1 - edgeLoad e) ≤ U := by
    have hUeq : U = ∑ e ∈ Msup, (1 - edgeLoad e) := (Finset.sum_biUnion hM_disj_edges).symm
    rw [hUeq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hHNA_sub_Msup fun e _ _ => sub_nonneg.mpr (hedgeLoad_le1 e)
  have hpart_M : ∑ I ∈ M, ((triEdges I ∩ HNA).card : ℝ) * y0 I = 2 * C_H := by
    have heq : ∀ I ∈ M, ((triEdges I ∩ HNA).card : ℝ) * y0 I =
        if I ∈ uHeavyCenters H M then 2 * y0 I else 0 := by
      intro I hIM
      by_cases hIH : I ∈ uHeavyCenters H M
      · rw [ite_eq_left hIH]
        have hinter : triEdges I ∩ HNA = NonAnch I := by
          ext e; simp only [Finset.mem_inter, HNA, Finset.mem_biUnion]
          constructor
          · rintro ⟨heI, K, hKH, heK⟩
            by_cases hIK : I = K
            · subst hIK; exact heK
            · exact (Finset.disjoint_left.mp (hM.2 I hIM K (Finset.mem_filter.mp hKH).1 hIK)
                heI (Finset.mem_of_mem_erase heK)).elim
          · intro heI; exact ⟨Finset.mem_of_mem_erase heI, I, hIH, heI⟩
        have h2 : (NonAnch I).card = 2 := by
          have := Finset.card_erase_add_one (uAnchorEdge_spec hk4 hM hmax (uHeavy_sub_uActive H M hIH)).1
          have := triEdges_card I; dsimp only [NonAnch]; omega
        rw [hinter, h2]; norm_num
      · rw [ite_eq_right hIH]
        have hemp : triEdges I ∩ HNA = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
          obtain ⟨heI, heH⟩ := Finset.mem_inter.mp he
          obtain ⟨K, hKH, heK⟩ := Finset.mem_biUnion.mp heH
          exact Finset.disjoint_left.mp (hM.2 I hIM K (Finset.mem_filter.mp hKH).1 (fun h => hIH (h ▸ hKH)))
            heI (Finset.mem_of_mem_erase heK)
        simp [hemp]
    rw [Finset.sum_congr rfl heq, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1; dsimp only [C_H]; congr 1; ext I; simp [uHeavyCenters]
  have hpart_Priv : ∑ R ∈ Priv, ((triEdges R ∩ HNA).card : ℝ) * y0 R = 0 := by
    refine Finset.sum_eq_zero fun R hR => ?_
    obtain ⟨I, hIa, hRP⟩ := Finset.mem_biUnion.mp hR
    have hIM := (Finset.mem_filter.mp hIa).1
    have hRneI : R ≠ I := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hRP).1).2 (h ▸ hIM)
    have hemp : triEdges R ∩ HNA = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
      obtain ⟨heR, heH⟩ := Finset.mem_inter.mp he
      obtain ⟨K, hKH, heK⟩ := Finset.mem_biUnion.mp heH
      by_cases hKI : K = I
      · subst hKI
        obtain ⟨hne_a, heK'⟩ := Finset.mem_erase.mp heK
        exact hRneI (undirTri_unique_of_two_edges hne_a heR
          ((uAnchorEdge_spec hk4 hM hmax hIa).2 R hRP) heK' (uAnchorEdge_spec hk4 hM hmax hIa).1)
      · exact Finset.disjoint_left.mp ((Finset.mem_filter.mp hRP).2.2 K (Finset.mem_filter.mp hKH).1 hKI)
          heR (Finset.mem_of_mem_erase heK)
    simp [hemp]
  let R2_res := R2.filter fun R => R ∈ uAfterAnchors H M
  let R2_anch := R2.filter fun R => R ∉ uAfterAnchors H M
  have hpart_R2res : ∑ R ∈ R2_res, ((triEdges R ∩ HNA).card : ℝ) * y0 R ≤
      ((uInactiveCenters H M).card : ℝ) := by
    let R2_resH := R2_res.filter fun R => (triEdges R ∩ HNA).Nonempty
    have hR2resH_prop : ∀ R ∈ R2_resH,
        (triEdges R ∩ HNA).card = 1 ∧
        ∃ J ∈ uInactiveCenters H M, ∃ I ∈ uHeavyCenters H M, uContacts M R = {J, I} := by
      intro R hR
      obtain ⟨hRres, ⟨e, he⟩⟩ := Finset.mem_filter.mp hR
      obtain ⟨hR2, hRaa⟩ := Finset.mem_filter.mp hRres
      obtain ⟨hRHM, hcard2⟩ := Finset.mem_filter.mp hR2
      obtain ⟨heR, heH⟩ := Finset.mem_inter.mp he
      obtain ⟨I, hIH, heI⟩ := Finset.mem_biUnion.mp heH
      have hIM : I ∈ M := (Finset.mem_filter.mp hIH).1
      have hIR : I ∈ uContacts M R := Finset.mem_filter.mpr
        ⟨hIM, Finset.not_disjoint_iff.mpr ⟨e, heR, Finset.mem_of_mem_erase heI⟩⟩
      obtain ⟨J, hJR, hJI⟩ : ∃ J ∈ uContacts M R, J ≠ I := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (uContacts M R).card)
        by_cases haI : a = I
        · exact ⟨b, hb, fun h => hab (haI.trans h.symm)⟩
        · exact ⟨a, ha, haI⟩
      have hcon_eq : uContacts M R = {J, I} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hJR (Finset.singleton_subset_iff.mpr hIR))
          (by rw [Finset.card_pair hJI, hcard2])).symm
      have hJM : J ∈ M := (Finset.mem_filter.mp hJR).1
      have hJi : J ∈ uInactiveCenters H M := by
        by_contra hnot
        have hJa : J ∈ uActiveCenters H M := by
          simp only [uInactiveCenters, uActiveCenters, Finset.mem_filter] at hnot ⊢
          exact ⟨hJM, by tauto⟩
        exact no_twoActive_residual_with_heavy_undir hk4 hM hmax hRaa hJI hcon_eq hJa hIH
      have hcard1 : (triEdges R ∩ HNA).card = 1 := by
        refine le_antisymm ?_ (Finset.card_pos.mpr ⟨e, he⟩)
        refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
        obtain ⟨he1R, he1H⟩ := Finset.mem_inter.mp h1
        obtain ⟨he2R, he2H⟩ := Finset.mem_inter.mp h2
        obtain ⟨K₁, hK1H, he1K⟩ := Finset.mem_biUnion.mp he1H
        obtain ⟨K₂, hK2H, he2K⟩ := Finset.mem_biUnion.mp he2H
        have hK1c : K₁ ∈ uContacts M R := Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hK1H).1, Finset.not_disjoint_iff.mpr ⟨e₁, he1R, Finset.mem_of_mem_erase he1K⟩⟩
        have hK2c : K₂ ∈ uContacts M R := Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hK2H).1, Finset.not_disjoint_iff.mpr ⟨e₂, he2R, Finset.mem_of_mem_erase he2K⟩⟩
        have hK1neJ : K₁ ≠ J := fun h => (Finset.mem_filter.mp hJi).2
          (h ▸ (Finset.mem_filter.mp (uHeavy_sub_uActive H M hK1H)).2)
        have hK2neJ : K₂ ≠ J := fun h => (Finset.mem_filter.mp hJi).2
          (h ▸ (Finset.mem_filter.mp (uHeavy_sub_uActive H M hK2H)).2)
        rw [hcon_eq, Finset.mem_insert, Finset.mem_singleton] at hK1c hK2c
        have hK1I : K₁ = I := hK1c.resolve_left hK1neJ
        have hK2I : K₂ = I := hK2c.resolve_left hK2neJ
        rw [hK1I] at he1K; rw [hK2I] at he2K
        by_contra hne_e
        exact (fun h : R = I => (Finset.mem_sdiff.mp hRHM).2 (h ▸ hIM))
          (undirTri_unique_of_two_edges hne_e he1R he2R
            (Finset.mem_of_mem_erase he1K) (Finset.mem_of_mem_erase he2K))
      exact ⟨hcard1, J, hJi, I, hIH, hcon_eq⟩
    have hsum_eq : ∑ R ∈ R2_res, ((triEdges R ∩ HNA).card : ℝ) * y0 R = ∑ R ∈ R2_resH, y0 R := by
      rw [← Finset.sum_filter_add_sum_filter_not R2_res (fun R => (triEdges R ∩ HNA).Nonempty)]
      have hzero : ∑ R ∈ R2_res.filter (fun R => ¬ (triEdges R ∩ HNA).Nonempty),
          ((triEdges R ∩ HNA).card : ℝ) * y0 R = 0 :=
        Finset.sum_eq_zero fun R hR => by
          have hemp := Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hR).2; simp [hemp]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun R hR => by rw [(hR2resH_prop R hR).1]; norm_num
    rw [hsum_eq]
    let Bucket (J : UndirTri G) : Finset (UndirTri G) := R2_resH.filter fun R => J ∈ uContacts M R
    have hsub_b : R2_resH ⊆ (uInactiveCenters H M).biUnion Bucket := fun R hR => by
      obtain ⟨_, J, hJi, _, _, hcon⟩ := hR2resH_prop R hR
      exact Finset.mem_biUnion.mpr ⟨J, hJi, Finset.mem_filter.mpr ⟨hR, by rw [hcon]; simp⟩⟩
    have hper_J : ∀ J ∈ uInactiveCenters H M, ∑ R ∈ Bucket J, y0 R ≤ 1 := by
      intro J hJi
      by_cases hBne : (Bucket J).Nonempty
      · obtain ⟨R₀, hR₀⟩ := hBne
        obtain ⟨hR₀H, hJR₀⟩ := Finset.mem_filter.mp hR₀
        obtain ⟨e₀, he0R, he0J⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hJR₀).2
        obtain ⟨_, J₀, _, I₀, hI0H, hR0con⟩ := hR2resH_prop R₀ hR₀H
        have hJeq : J = J₀ := by
          rw [hR0con, Finset.mem_insert, Finset.mem_singleton] at hJR₀
          exact hJR₀.resolve_right fun h => (Finset.mem_filter.mp hJi).2
            (h ▸ (Finset.mem_filter.mp (uHeavy_sub_uActive H M hI0H)).2)
        subst hJeq
        have hsub_e0 : Bucket J ⊆ H.filter (fun T => e₀ ∈ triEdges T) := fun S hS => by
          obtain ⟨hSH, hJS⟩ := Finset.mem_filter.mp hS
          obtain ⟨_, J₁, _, I₁, hI1H, hScon⟩ := hR2resH_prop S hSH
          have hJ1eq : J = J₁ := by
            rw [hScon, Finset.mem_insert, Finset.mem_singleton] at hJS
            exact hJS.resolve_right fun h => (Finset.mem_filter.mp hJi).2
              (h ▸ (Finset.mem_filter.mp (uHeavy_sub_uActive H M hI1H)).2)
          subst hJ1eq
          obtain ⟨eS, heSS, heSJ⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hJS).2
          have heq := heavyTwoContact_uniqueInactiveEdge_undir hk4 hM hmax hJi
            (Finset.mem_filter.mp (Finset.mem_filter.mp hR₀H).1).2
            (Finset.mem_filter.mp (Finset.mem_filter.mp hSH).1).2
            hI0H hI1H hR0con hScon he0R he0J heSS heSJ
          have hSH' : S ∈ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hSH).1).1).1).1
          exact Finset.mem_filter.mpr ⟨hSH', heq ▸ heSS⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_e0 fun _ _ _ => hy0_nn _).trans (hedgeLoad_le1 e₀)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hBne, Finset.sum_empty]; norm_num
    have hdisjB : ((uInactiveCenters H M) : Set (UndirTri G)).PairwiseDisjoint Bucket := by
      intro J₁ h1 J₂ h2 hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro R hR1 hR2
      obtain ⟨hRH, hJ1R⟩ := Finset.mem_filter.mp hR1
      obtain ⟨_, hJ2R⟩ := Finset.mem_filter.mp hR2
      obtain ⟨_, J₀, _, I₀, hI0H, hcon⟩ := hR2resH_prop R hRH
      rw [hcon, Finset.mem_insert, Finset.mem_singleton] at hJ1R hJ2R
      have h1' : J₁ = J₀ := hJ1R.resolve_right fun h =>
        (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2 (h ▸ (Finset.mem_filter.mp (uHeavy_sub_uActive H M hI0H)).2)
      have h2' : J₂ = J₀ := hJ2R.resolve_right fun h =>
        (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2 (h ▸ (Finset.mem_filter.mp (uHeavy_sub_uActive H M hI0H)).2)
      exact hne (h1'.trans h2'.symm)
    calc ∑ R ∈ R2_resH, y0 R
        ≤ ∑ R ∈ (uInactiveCenters H M).biUnion Bucket, y0 R :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_b fun _ _ _ => hy0_nn _
      _ = ∑ J ∈ uInactiveCenters H M, ∑ R ∈ Bucket J, y0 R := Finset.sum_biUnion hdisjB
      _ ≤ ∑ _J ∈ uInactiveCenters H M, (1 : ℝ) := Finset.sum_le_sum hper_J
      _ = ((uInactiveCenters H M).card : ℝ) := by simp
  have hpart_R2anch : ∑ R ∈ R2_anch, ((triEdges R ∩ HNA).card : ℝ) * y0 R ≤
      ((uActiveCenters H M).card : ℝ) - Q - C_A := by
    have hcard_le1 : ∀ R ∈ R2_anch, (triEdges R ∩ HNA).card ≤ 1 := by
      intro R hR
      obtain ⟨hR2, hnotA⟩ := Finset.mem_filter.mp hR
      obtain ⟨hRHM, hcard2⟩ := Finset.mem_filter.mp hR2
      have hhitA : ¬ Disjoint (triEdges R) (uAnchorsOnly H M) := fun hd =>
        hnotA (Finset.mem_filter.mpr ⟨hRHM, hd⟩)
      obtain ⟨e, heR, heA⟩ := Finset.not_disjoint_iff.mp hhitA
      have heM : e ∈ Msup := by
        obtain ⟨K, hKa, rfl⟩ := Finset.mem_image.mp heA
        exact Finset.mem_biUnion.mpr ⟨K, (Finset.mem_filter.mp hKa).1, (uAnchorEdge_spec hk4 hM hmax hKa).1⟩
      have he_not : e ∉ triEdges R ∩ HNA := fun h =>
        Finset.disjoint_left.mp hHNA_disj_anch (Finset.mem_inter.mp h).2 heA
      have hsub : triEdges R ∩ HNA ⊆ (triEdges R ∩ Msup).erase e := fun f hf =>
        Finset.mem_erase.mpr ⟨fun h => he_not (h ▸ hf),
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hf).1, hHNA_sub_Msup (Finset.mem_inter.mp hf).2⟩⟩
      have hcardM := hcard_inter_M R hRHM
      have := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨heR, heM⟩)
      have := Finset.card_le_card hsub; omega
    have hle_sum : ∑ R ∈ R2_anch, ((triEdges R ∩ HNA).card : ℝ) * y0 R ≤ ∑ R ∈ R2_anch, y0 R :=
      Finset.sum_le_sum fun R hR => by
        have h1 : ((triEdges R ∩ HNA).card : ℝ) ≤ 1 := by exact_mod_cast hcard_le1 R hR
        nlinarith [hy0_nn R]
    let AnchHit (K : UndirTri G) : Finset (UndirTri G) :=
      R2_anch.filter fun R => uAnchorEdge H M K ∈ triEdges R
    have hsub_anch : R2_anch ⊆ (uActiveCenters H M).biUnion AnchHit := fun R hR => by
      obtain ⟨hR2, hnotA⟩ := Finset.mem_filter.mp hR
      obtain ⟨hRHM, _⟩ := Finset.mem_filter.mp hR2
      have hhitA : ¬ Disjoint (triEdges R) (uAnchorsOnly H M) := fun hd =>
        hnotA (Finset.mem_filter.mpr ⟨hRHM, hd⟩)
      obtain ⟨e, heR, heA⟩ := Finset.not_disjoint_iff.mp hhitA
      obtain ⟨K, hKa, rfl⟩ := Finset.mem_image.mp heA
      exact Finset.mem_biUnion.mpr ⟨K, hKa, Finset.mem_filter.mpr ⟨hR, heR⟩⟩
    have hper_K : ∀ K ∈ uActiveCenters H M,
        ∑ R ∈ AnchHit K, y0 R ≤ 1 - y0 K - ∑ P ∈ uPrivComps H M K, y0 P := by
      intro K hKa
      have hKM : K ∈ M := (Finset.mem_filter.mp hKa).1
      let eK := uAnchorEdge H M K
      let AllK := H.filter fun T => eK ∈ triEdges T
      have hK_in : K ∈ AllK := Finset.mem_filter.mpr ⟨hM.1 hKM, (uAnchorEdge_spec hk4 hM hmax hKa).1⟩
      have hP_sub : uPrivComps H M K ⊆ AllK := fun P hP =>
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).1,
          (uAnchorEdge_spec hk4 hM hmax hKa).2 P hP⟩
      have hA_sub : AnchHit K ⊆ AllK := fun R hR => by
        obtain ⟨hRa, htr⟩ := Finset.mem_filter.mp hR
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hRa).1).1).1, htr⟩
      have hK_notP : K ∉ uPrivComps H M K := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hKM
      have hK_notA : K ∉ AnchHit K := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1).2 hKM
      have hdisj_PA : Disjoint (uPrivComps H M K) (AnchHit K) :=
        Finset.disjoint_left.mpr fun R hRP hRA => by
          have h1 := ((mem_uPrivComps_iff_uContacts_eq_singleton hKM).mp hRP).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hRA).1).1).2
          rw [h1, Finset.card_singleton] at h2; omega
      have hdisj_KPA : Disjoint (insert K (uPrivComps H M K)) (AnchHit K) :=
        Finset.disjoint_insert_left.mpr ⟨hK_notA, hdisj_PA⟩
      have hunion_sub : insert K (uPrivComps H M K) ∪ AnchHit K ⊆ AllK :=
        Finset.union_subset (Finset.insert_subset hK_in hP_sub) hA_sub
      have hle_load := (Finset.sum_le_sum_of_subset_of_nonneg hunion_sub fun _ _ _ => hy0_nn _).trans
        (hedgeLoad_le1 eK)
      rw [Finset.sum_union hdisj_KPA, Finset.sum_insert hK_notP] at hle_load
      linarith
    have hsum_bi_le : ∑ R ∈ (uActiveCenters H M).biUnion AnchHit, y0 R ≤
        ∑ K ∈ uActiveCenters H M, ∑ R ∈ AnchHit K, y0 R := by
      induction (uActiveCenters H M) using Finset.induction_on with
      | empty => simp
      | insert K s hK ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hK]
        have hu : ∑ R ∈ AnchHit K ∪ s.biUnion AnchHit, y0 R ≤
            (∑ R ∈ AnchHit K, y0 R) + ∑ R ∈ s.biUnion AnchHit, y0 R := by
          rw [← Finset.sum_union_inter]
          have hnn : 0 ≤ ∑ R ∈ AnchHit K ∩ s.biUnion AnchHit, y0 R := Finset.sum_nonneg fun _ _ => hy0_nn _
          linarith
        linarith
    calc ∑ R ∈ R2_anch, ((triEdges R ∩ HNA).card : ℝ) * y0 R
        ≤ ∑ R ∈ R2_anch, y0 R := hle_sum
      _ ≤ ∑ R ∈ (uActiveCenters H M).biUnion AnchHit, y0 R :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_anch fun _ _ _ => hy0_nn _
      _ ≤ ∑ K ∈ uActiveCenters H M, ∑ R ∈ AnchHit K, y0 R := hsum_bi_le
      _ ≤ ∑ K ∈ uActiveCenters H M, (1 - y0 K - ∑ P ∈ uPrivComps H M K, y0 P) := Finset.sum_le_sum hper_K
      _ = ((uActiveCenters H M).card : ℝ) - Q - C_A := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          dsimp only [Q, C_A]; ring
  have hpart_R3 : ∑ R ∈ R3, ((triEdges R ∩ HNA).card : ℝ) * y0 R ≤ 2 * Z := by
    dsimp only [Z]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun R hR => ?_
    have hcard_le2 : (triEdges R ∩ HNA).card ≤ 2 := by
      have hle3 : (triEdges R ∩ HNA).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq (triEdges_card R))
      by_contra hgt
      have hcard3 : (triEdges R ∩ HNA).card = 3 := by omega
      have hsub_HNA : triEdges R ⊆ HNA := by
        have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [triEdges_card R, hcard3])
        rw [← heq]; exact Finset.inter_subset_right
      obtain ⟨hRHM, hcon3⟩ := Finset.mem_filter.mp hR
      have hRaa : R ∈ uAfterAnchors H M := Finset.mem_filter.mpr ⟨hRHM, hHNA_disj_anch.mono_left hsub_HNA⟩
      have hallH : uContacts M R ⊆ uHeavyCenters H M := fun I hIR => by
        obtain ⟨hIM, hnd⟩ := Finset.mem_filter.mp hIR
        obtain ⟨e, heR, heI⟩ := Finset.not_disjoint_iff.mp hnd
        obtain ⟨K, hKH, heK⟩ := Finset.mem_biUnion.mp (hsub_HNA heR)
        have hIK : I = K := by
          by_contra hne
          exact Finset.disjoint_left.mp (hM.2 I hIM K (Finset.mem_filter.mp hKH).1 hne)
            heI (Finset.mem_of_mem_erase heK)
        exact hIK ▸ hKH
      exact no_threeHeavy_residual_undir hk4 hM hmax hRaa hcon3 hallH
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le2) (hy0_nn R)
  have h2H_le : 2 * Hcnt ≤ 2 * C_H + U + ((uInactiveCenters H M).card : ℝ) +
      (((uActiveCenters H M).card : ℝ) - Q - C_A) + 2 * Z := by
    have hF_de : ∑ T ∈ H, ((triEdges T ∩ HNA).card : ℝ) * y0 T =
        (∑ I ∈ M, ((triEdges I ∩ HNA).card : ℝ) * y0 I) +
        (∑ R ∈ Priv, ((triEdges R ∩ HNA).card : ℝ) * y0 R) +
        (∑ R ∈ R2_res, ((triEdges R ∩ HNA).card : ℝ) * y0 R) +
        (∑ R ∈ R2_anch, ((triEdges R ∩ HNA).card : ℝ) * y0 R) +
        (∑ R ∈ R3, ((triEdges R ∩ HNA).card : ℝ) * y0 R) := by
      have hR2_sp : ∑ R ∈ R2, ((triEdges R ∩ HNA).card : ℝ) * y0 R =
          (∑ R ∈ R2_res, ((triEdges R ∩ HNA).card : ℝ) * y0 R) +
          (∑ R ∈ R2_anch, ((triEdges R ∩ HNA).card : ℝ) * y0 R) :=
        (Finset.sum_filter_add_sum_filter_not R2 (fun R => R ∈ uAfterAnchors H M) _).symm
      rw [← Finset.union_sdiff_of_subset hM.1, Finset.sum_union Finset.disjoint_sdiff,
        hunion, Finset.sum_union h13, Finset.sum_union h12, hR2_sp]; ring
    linarith
  have hCH_le_CA : C_H ≤ C_A :=
    Finset.sum_le_sum_of_subset_of_nonneg (uHeavy_sub_uActive H M) fun _ _ _ => hy0_nn _
  have hCA_le_C : C_A ≤ C :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hy0_nn _
  have hAD_eq : ((uActiveCenters H M).card : ℝ) + ((uInactiveCenters H M).card : ℝ) = (M.card : ℝ) := by
    exact_mod_cast uActive_add_uInactive H M
  have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun _ _ => hy0_nn _
  have hS0_b1 : 2 * Y - 3 * (M.card : ℝ) ≤ a * Hcnt - Z := by linarith
  have hS0_b2 : 2 * Y - 3 * (M.card : ℝ) ≤ (M.card : ℝ) - 2 * Hcnt + Z := by linarith
  have hcomb : (2 + a) * (2 * Y - 3 * (M.card : ℝ)) ≤ a * (M.card : ℝ) := by
    have h1 : 2 * (2 * Y - 3 * (M.card : ℝ)) ≤ 2 * (a * Hcnt - Z) := by linarith
    have h2 : a * (2 * Y - 3 * (M.card : ℝ)) ≤ a * ((M.card : ℝ) - 2 * Hcnt + Z) :=
      mul_le_mul_of_nonneg_left hS0_b2 ha_nn
    have h3 : (a - 2) * Z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hZ_nn
    nlinarith
  rw [← hY_eq, ← hmax]
  exact hcomb

/-- **Theorem 3.3(3a) — Global $K_4$-Free Undirected Fractional Tuza (`3ν* ≤ 5ν`):**
Unconditionally for EVERY finite `K₄`-free simple graph `G` (no degree, multiplicity, or width cap)
and EVERY triangle subfamily `H`, `tauStarUndir G H = nuStarUndir G H` and
`3 * nuStarUndir G H ≤ 5 * nuUndir G H`. -/
theorem k4Free_undir_frac_five_thirds {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    (H : Finset (UndirTri G)) :
    tauStarUndir G H = nuStarUndir G H ∧ 3 * nuStarUndir G H ≤ 5 * (nuUndir G H : ℝ) := by
  refine ⟨tauStarUndir_eq_nuStarUndir G H, ?_⟩
  obtain ⟨y, hy, hy_eq⟩ := exists_opt_undir_fracPacking G H
  have hmain := k4Free_undir_frac_of_surplus_cap hk4 H (a := 1) zero_le_one le_rfl y hy
    (fun M hM hmax I hIH _ => by
      have hIa := uHeavy_sub_uActive H M hIH
      have hIM : I ∈ M := (Finset.mem_filter.mp hIH).1
      let eI := uAnchorEdge H M I
      have heIG : eI ∈ G.edgeFinset := triEdges_subset_edgeFinset I (uAnchorEdge_spec hk4 hM hmax hIa).1
      let y0 : UndirTri G → ℝ := fun T => if h : T ∈ H then y ⟨T, h⟩ else 0
      have hy0_nn : ∀ T, 0 ≤ y0 T := fun T => by dsimp only [y0]; split_ifs; exact hy.1 _; exact le_rfl
      have hInotP : I ∉ uPrivComps H M I := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hIM
      have hsub : insert I (uPrivComps H M I) ⊆ H.filter fun T => eI ∈ triEdges T :=
        Finset.insert_subset (Finset.mem_filter.mpr ⟨hM.1 hIM, (uAnchorEdge_spec hk4 hM hmax hIa).1⟩)
          (fun P hP => Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).1, (uAnchorEdge_spec hk4 hM hmax hIa).2 P hP⟩)
      have hle1 : y0 I + ∑ P ∈ uPrivComps H M I, y0 P ≤ 1 := by
        rw [← Finset.sum_insert hInotP]
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := y0) hsub fun _ _ _ => hy0_nn _
        have h2 : ∑ T ∈ H.filter (fun T => eI ∈ triEdges T), y0 T =
            ∑ t : {t : UndirTri G // t ∈ H}, (undirSelMatrix G H t ⟨eI, heIG⟩ : ℝ) * y t := by
          rw [Finset.sum_filter, ← Finset.sum_attach H]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [undirSelMatrix, y0, t.2, ↓reduceDIte]; split_ifs <;> simp
        rw [h2] at h1; simpa using h1.trans (hy.2 ⟨eI, heIG⟩)
      have hnnI := hy0_nn I
      change (∑ P ∈ uPrivComps H M I, y0 P) - y0 I ≤ 1
      linarith)
  rw [hy_eq] at hmain
  linarith

/-- **Theorem 3.3(3b) — Multiplicity-Capped $K_4$-Free Undirected Fractional Tuza:**
For EVERY multiplicity cap `d ≥ 2`, EVERY finite `K₄`-free simple graph `G`, and EVERY subfamily
`H` with `UndirMultCap G H d`, `((3 * d - 2 : ℕ) : ℝ) * nuStarUndir G H ≤ ((5 * d - 4 : ℕ) : ℝ) * nuUndir G H`. -/
theorem k4Free_undir_frac_of_multCap {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H : Finset (UndirTri G)} {d : ℕ} (hd : 2 ≤ d) (hmult : UndirMultCap G H d) :
    ((3 * d - 2 : ℕ) : ℝ) * nuStarUndir G H ≤ ((5 * d - 4 : ℕ) : ℝ) * (nuUndir G H : ℝ) := by
  obtain ⟨y, hy, hy_eq⟩ := exists_opt_undir_fracPacking G H
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let a : ℝ := ((d : ℝ) - 2) / (d : ℝ)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha_nn : 0 ≤ a := div_nonneg (by linarith) (le_of_lt hd_pos)
  have ha_le1 : a ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
  have hmain := k4Free_undir_frac_of_surplus_cap hk4 H ha_nn ha_le1 y hy
    (fun M hM hmax I hIH hswap => by
      have hIa := uHeavy_sub_uActive H M hIH
      have hIM : I ∈ M := (Finset.mem_filter.mp hIH).1
      let eI := uAnchorEdge H M I
      have heIG : eI ∈ G.edgeFinset := triEdges_subset_edgeFinset I (uAnchorEdge_spec hk4 hM hmax hIa).1
      let y0 : UndirTri G → ℝ := fun T => if h : T ∈ H then y ⟨T, h⟩ else 0
      have hy0_nn : ∀ T, 0 ≤ y0 T := fun T => by dsimp only [y0]; split_ifs; exact hy.1 _; exact le_rfl
      have hInotP : I ∉ uPrivComps H M I := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hIM
      have hsub : insert I (uPrivComps H M I) ⊆ H.filter fun T => eI ∈ triEdges T :=
        Finset.insert_subset (Finset.mem_filter.mpr ⟨hM.1 hIM, (uAnchorEdge_spec hk4 hM hmax hIa).1⟩)
          (fun P hP => Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).1, (uAnchorEdge_spec hk4 hM hmax hIa).2 P hP⟩)
      have hle1 : y0 I + ∑ P ∈ uPrivComps H M I, y0 P ≤ 1 := by
        rw [← Finset.sum_insert hInotP]
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := y0) hsub fun _ _ _ => hy0_nn _
        have h2 : ∑ T ∈ H.filter (fun T => eI ∈ triEdges T), y0 T =
            ∑ t : {t : UndirTri G // t ∈ H}, (undirSelMatrix G H t ⟨eI, heIG⟩ : ℝ) * y t := by
          rw [Finset.sum_filter, ← Finset.sum_attach H]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [undirSelMatrix, y0, t.2, ↓reduceDIte]; split_ifs <;> simp
        rw [h2] at h1; simpa using h1.trans (hy.2 ⟨eI, heIG⟩)
      have hcard_le : (uPrivComps H M I).card + 1 ≤ d := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hInotP] at h1
        exact h1.trans (hmult eI)
      have hsum_le_d : ∑ P ∈ uPrivComps H M I, y0 P ≤ ((d : ℝ) - 1) * y0 I := by
        calc ∑ P ∈ uPrivComps H M I, y0 P
            ≤ ∑ _P ∈ uPrivComps H M I, y0 I := Finset.sum_le_sum fun P hP => hswap P hP
          _ = ((uPrivComps H M I).card : ℝ) * y0 I := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((d : ℝ) - 1) * y0 I := by
              refine mul_le_mul_of_nonneg_right ?_ (hy0_nn I)
              have hc : ((uPrivComps H M I).card : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hcard_le
              linarith
      change (∑ P ∈ uPrivComps H M I, y0 P) - y0 I ≤ a
      dsimp only [a]; rw [le_div_iff₀ hd_pos]; nlinarith)
  rw [hy_eq] at hmain
  have hmul := mul_le_mul_of_nonneg_right hmain (le_of_lt hd_pos)
  have hcast1 : ((3 * d - 2 : ℕ) : ℝ) = 3 * (d : ℝ) - 2 := by
    have : 2 ≤ 3 * d := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  have hcast2 : ((5 * d - 4 : ℕ) : ℝ) = 5 * (d : ℝ) - 4 := by
    have : 4 ≤ 5 * d := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  rw [hcast1, hcast2]
  have hid : (2 + a) * (2 * nuStarUndir G H - 3 * (nuUndir G H : ℝ)) * (d : ℝ) =
      (3 * (d : ℝ) - 2) * (2 * nuStarUndir G H - 3 * (nuUndir G H : ℝ)) := by
    dsimp only [a]; field_simp [ne_of_gt hd_pos]; ring
  have hid2 : a * (nuUndir G H : ℝ) * (d : ℝ) = ((d : ℝ) - 2) * (nuUndir G H : ℝ) := by
    dsimp only [a]; field_simp [ne_of_gt hd_pos]
  rw [hid, hid2] at hmul
  linarith

/-- Specialization at multiplicity cap `d = 3`: `7 * nuStarUndir G H ≤ 11 * nuUndir G H`. -/
theorem k4Free_undir_frac_capThree {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H : Finset (UndirTri G)} (hmult : UndirMultCap G H 3) :
    7 * nuStarUndir G H ≤ 11 * (nuUndir G H : ℝ) := by
  have h := k4Free_undir_frac_of_multCap hk4 (d := 3) (by omega) hmult
  norm_num at h
  exact h

end TheoremThreeThree

/-! ## Section 5: Theorem 3.4 — Cap-2 Undirected Hierarchy & Cap-3 $K_4$-Free Packing Floor -/

section TheoremThreeFour

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Conflict graph on a selected undirected triangle family `H`: two distinct triangles are
adjacent iff they share an edge. -/
def confGraph (G : SimpleGraph V) (H : Finset (UndirTri G)) :
    SimpleGraph {t : UndirTri G // t ∈ H} where
  Adj t₁ t₂ := t₁ ≠ t₂ ∧ ¬ Disjoint (triEdges t₁.1) (triEdges t₂.1)
  symm := ⟨fun _ _ ⟨hne, hnd⟩ => ⟨hne.symm, fun hd => hnd hd.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- `H` is `W₅`-free if `G` contains no `5`-wheel whose five spoke-and-rim triangles all lie in `H`. -/
def W5Free (G : SimpleGraph V) (H : Finset (UndirTri G)) : Prop :=
  ¬ ∃ (hub : V) (rim : Fin 5 → V),
      Function.Injective rim ∧ (∀ i : Fin 5, rim i ≠ hub) ∧
      ∀ i : Fin 5, ∃ t ∈ H, t.1 = {hub, rim i, rim ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩}

omit [Fintype V] in
/-- Independence number of `confGraph G H` equals `nuUndir G H`. -/
lemma indepNum_confGraph_eq_nuUndir (G : SimpleGraph V) (H : Finset (UndirTri G)) :
    indepNum (confGraph G H) = nuUndir G H := by
  apply le_antisymm
  · obtain ⟨I, hI, hIc⟩ := exists_maxIndep (confGraph G H)
    rw [← hIc]
    have hpack : IsUndirTriPacking G H (I.image Subtype.val) := by
      refine ⟨fun t ht => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht; exact x.2,
        fun t₁ h1 t₂ h2 hne => ?_⟩
      obtain ⟨x₁, hx1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨x₂, hx2, rfl⟩ := Finset.mem_image.mp h2
      by_contra hnd
      exact hI x₁ hx1 x₂ hx2 ⟨fun h => hne (congrArg Subtype.val h), hnd⟩
    rw [← Finset.card_image_of_injective I Subtype.val_injective]
    exact card_le_nuUndir hpack
  · obtain ⟨P, hP, hPc⟩ := exists_max_undirTriPacking G H
    rw [← hPc]
    let I : Finset {t : UndirTri G // t ∈ H} := Finset.univ.filter fun t => t.1 ∈ P
    have hIcard : I.card = P.card := by
      refine Finset.card_bij (fun t _ => t.1) (fun t ht => (Finset.mem_filter.mp ht).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun t ht => ⟨⟨t, hP.1 ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩)
    have hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ (confGraph G H).Adj x y := fun x hx y hy ⟨hne, hnd⟩ =>
      hnd (hP.2 x.1 (Finset.mem_filter.mp hx).2 y.1 (Finset.mem_filter.mp hy).2 (fun h => hne (Subtype.ext h)))
    rw [← hIcard]
    exact card_le_indepNum hIind

/-- Matching cover bound: `tauUndir G H ≤ H.card - matchingNumber (confGraph G H)`. -/
lemma tauUndir_le_card_sub_matchingNumber_confGraph (G : SimpleGraph V) (H : Finset (UndirTri G)) :
    tauUndir G H ≤ H.card - matchingNumber (confGraph G H) := by
  let CG := confGraph G H
  have hne : (CG.edgeFinset.powerset.filter (IsMatching CG)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), IsMatching.empty CG⟩⟩
  obtain ⟨M, hMmem, hMsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  have hM : IsMatching CG M := (Finset.mem_filter.mp hMmem).2
  have hMcard : M.card = matchingNumber (confGraph G H) := hMsup.symm
  -- For each matched pair `e ∈ M`, pick a shared edge of `G` hitting both triangles in `e`.
  have hexM : ∀ e ∈ M, ∃ f : Sym2 V, f ∈ G.edgeFinset ∧ ∀ t ∈ e, f ∈ triEdges t.1 := by
    intro e he
    have heCG := hM.1 he
    induction e using Sym2.ind with | h t₁ t₂ =>
    obtain ⟨_, hnd⟩ := SimpleGraph.mem_edgeFinset.mp heCG
    obtain ⟨f, hf1, hf2⟩ := Finset.not_disjoint_iff.mp hnd
    refine ⟨f, triEdges_subset_edgeFinset t₁.1 hf1, fun t ht => ?_⟩
    rcases Sym2.mem_iff.mp ht with rfl | rfl <;> assumption
  let Cov := (Finset.univ : Finset {t : UndirTri G // t ∈ H}).filter (IsCovered M)
  let Uncov := (Finset.univ : Finset {t : UndirTri G // t ∈ H}).filter fun t => ¬ IsCovered M t
  have hCov_card : Cov.card = 2 * M.card := by
    -- Double-count incidences `{(e, t) | e ∈ M, t ∈ e}`: each `e ∈ M` has 2 vertices, each `t ∈ Cov` lies in 1 edge!
    have hLHS : ∑ e ∈ M, (Finset.univ.filter fun t : {t : UndirTri G // t ∈ H} => t ∈ e).card = 2 * M.card := by
      have h2 : ∀ e ∈ M, (Finset.univ.filter fun t : {t : UndirTri G // t ∈ H} => t ∈ e).card = 2 := by
        intro e he
        have heCG := hM.1 he
        induction e using Sym2.ind with | h t₁ t₂ =>
        have hne12 : t₁ ≠ t₂ := (SimpleGraph.mem_edgeFinset.mp heCG).1
        have heq : (Finset.univ.filter fun t : {t : UndirTri G // t ∈ H} => t ∈ s(t₁, t₂)) = {t₁, t₂} := by
          ext t; simp [Sym2.mem_iff]
        rw [heq, Finset.card_pair hne12]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hRHS : ∑ e ∈ M, (Finset.univ.filter fun t : {t : UndirTri G // t ∈ H} => t ∈ e).card = Cov.card := by
      calc ∑ e ∈ M, (Finset.univ.filter fun t : {t : UndirTri G // t ∈ H} => t ∈ e).card
          = ∑ e ∈ M, ∑ t : {t : UndirTri G // t ∈ H}, if t ∈ e then 1 else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
        _ = ∑ t : {t : UndirTri G // t ∈ H}, ∑ e ∈ M, if t ∈ e then 1 else 0 := Finset.sum_comm
        _ = ∑ t : {t : UndirTri G // t ∈ H}, (M.filter fun e => t ∈ e).card :=
              Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
        _ = ∑ t : {t : UndirTri G // t ∈ H}, if IsCovered M t then 1 else 0 :=
              Finset.sum_congr rfl fun t _ => by
                by_cases hc : IsCovered M t
                · rw [ite_eq_left hc]
                  obtain ⟨e, heM, hte⟩ := hc
                  exact le_antisymm (hM.2 t) (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, hte⟩⟩)
                · rw [ite_eq_right hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro e heM hte; exact hc ⟨e, heM, hte⟩
        _ = Cov.card := (Finset.card_filter _ _).symm
    omega
  have hUncov_card : 2 * M.card + Uncov.card = H.card := by
    have hsp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset {t : UndirTri G // t ∈ H}))
      (p := IsCovered M)
    rw [Finset.card_univ, Fintype.card_coe H] at hsp
    change Cov.card + Uncov.card = H.card at hsp
    omega
  let C₁ : Finset (Sym2 V) := M.attach.image fun e => (hexM e.1 e.2).choose
  let C₂ : Finset (Sym2 V) := Uncov.image fun t => (triEdges_nonempty t.1).choose
  have hcov : IsUndirTriCover G H (C₁ ∪ C₂) := by
    refine ⟨Finset.union_subset ?_ ?_, fun t htH => ?_⟩
    · intro f hf; obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hf; exact (hexM e.1 e.2).choose_spec.1
    · intro f hf; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf
      exact triEdges_subset_edgeFinset t.1 (triEdges_nonempty t.1).choose_spec
    · by_cases hc : IsCovered M ⟨t, htH⟩
      · obtain ⟨e, heM, hte⟩ := hc
        exact ⟨(hexM e heM).choose, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨e, heM⟩, Finset.mem_attach _ _, rfl⟩),
          (hexM e heM).choose_spec.2 ⟨t, htH⟩ hte⟩
      · exact ⟨(triEdges_nonempty t).choose,
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨t, htH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩),
          (triEdges_nonempty t).choose_spec⟩
  have hC1 : C₁.card ≤ M.card := Finset.card_image_le.trans (by rw [Finset.card_attach])
  have hC2 : C₂.card ≤ Uncov.card := Finset.card_image_le
  have hle := (tauUndir_le_card hcov).trans (Finset.card_union_le C₁ C₂)
  omega

omit [Fintype V] in
/-- Under `UndirMultCap G H 2`, `confGraph G H` is subcubic (`Δ ≤ 3`). -/
lemma confGraph_degree_le_three_of_capTwo {G : SimpleGraph V} {H : Finset (UndirTri G)}
    (hcap : UndirMultCap G H 2) (t : {t : UndirTri G // t ∈ H}) :
    (confGraph G H).degree t ≤ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hex : ∀ u ∈ (confGraph G H).neighborFinset t, ∃ e ∈ triEdges t.1, e ∈ triEdges u.1 := fun u hu =>
    Finset.not_disjoint_iff.mp ((SimpleGraph.mem_neighborFinset (confGraph G H) t u).mp hu).2
  have hle : ((confGraph G H).neighborFinset t).card ≤ (triEdges t.1).card := by
    let f : {t : UndirTri G // t ∈ H} → Sym2 V := fun u =>
      if h : u ∈ (confGraph G H).neighborFinset t then (hex u h).choose else (triEdges_nonempty t.1).choose
    refine Finset.card_le_card_of_injOn f
      (fun u hu => by dsimp only [f]; rw [dite_eq_left (Finset.mem_coe.mp hu)]; exact (hex u (Finset.mem_coe.mp hu)).choose_spec.1)
      (fun u₁ h1 u₂ h2 heq => ?_)
    have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
    dsimp only [f] at heq
    rw [dite_eq_left h1', dite_eq_left h2'] at heq
    by_contra h12
    set e := (hex u₁ h1').choose
    have ht1 : t.1 ≠ u₁.1 := fun h => ((SimpleGraph.mem_neighborFinset (confGraph G H) t u₁).mp h1').1 (Subtype.ext h)
    have ht2 : t.1 ≠ u₂.1 := fun h => ((SimpleGraph.mem_neighborFinset (confGraph G H) t u₂).mp h2').1 (Subtype.ext h)
    have h12' : u₁.1 ≠ u₂.1 := fun h => h12 (Subtype.ext h)
    have hsub : ({t.1, u₁.1, u₂.1} : Finset (UndirTri G)) ⊆ H.filter fun s => e ∈ triEdges s := by
      intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨t.2, (hex u₁ h1').choose_spec.1⟩
      · exact Finset.mem_filter.mpr ⟨u₁.2, (hex u₁ h1').choose_spec.2⟩
      · exact Finset.mem_filter.mpr ⟨u₂.2, heq ▸ (hex u₂ h2').choose_spec.2⟩
    have hle2 := (Finset.card_le_card hsub).trans (hcap e)
    rw [Finset.card_insert_of_notMem (by simp [ht1, ht2]), Finset.card_pair h12'] at hle2
    omega
  exact hle.trans (le_of_eq (triEdges_card t.1))

omit [Fintype V] in
/-- Under `G.CliqueFree 4` and `UndirMultCap G H 2`, `confGraph G H` is triangle-free. -/
lemma confGraph_cliqueFree_three_of_k4Free_capTwo {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H : Finset (UndirTri G)} (hcap : UndirMultCap G H 2) :
    (confGraph G H).CliqueFree 3 := by
  intro s hs
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  obtain ⟨e₁₂, he12_1, he12_2⟩ := Finset.not_disjoint_iff.mp h12.2
  obtain ⟨e₁₃, he13_1, he13_3⟩ := Finset.not_disjoint_iff.mp h13.2
  obtain ⟨e₂₃, he23_2, he23_3⟩ := Finset.not_disjoint_iff.mp h23.2
  have h12n : t₁.1 ≠ t₂.1 := fun h => h12.1 (Subtype.ext h)
  have h13n : t₁.1 ≠ t₃.1 := fun h => h13.1 (Subtype.ext h)
  have h23n : t₂.1 ≠ t₃.1 := fun h => h23.1 (Subtype.ext h)
  have hno3 : ∀ e : Sym2 V, e ∈ triEdges t₁.1 → e ∈ triEdges t₂.1 → e ∈ triEdges t₃.1 → False := by
    intro e h1 h2 h3
    have hsub : ({t₁.1, t₂.1, t₃.1} : Finset (UndirTri G)) ⊆ H.filter fun s => e ∈ triEdges s := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Subtype.prop _, ‹_›⟩
    have hle := (Finset.card_le_card hsub).trans (hcap e)
    rw [Finset.card_insert_of_notMem (by simp [h12n, h13n]), Finset.card_pair h23n] at hle; omega
  have he1 : e₁₂ ≠ e₁₃ := fun h => hno3 e₁₂ he12_1 he12_2 (h ▸ he13_3)
  have he2 : e₁₂ ≠ e₂₃ := fun h => hno3 e₁₂ he12_1 he12_2 (h ▸ he23_3)
  have he3 : e₁₃ ≠ e₂₃ := fun h => hno3 e₁₃ he13_1 (h ▸ he23_2) he13_3
  exact k4Free_no_incidence_six_cycle hk4 h12n h13n h23n he1 he2 he3
    he12_1 he12_2 he13_1 he13_3 he23_2 he23_3

/-- Helper: whenever `UndirMultCap G H 2` and `confGraph G H` is triangle-free, `2 * tauUndir G H ≤ 3 * nuUndir G H`. -/
private lemma capTwo_confTriangleFree_tuza_three_halves {G : SimpleGraph V} {H : Finset (UndirTri G)}
    (hcap : UndirMultCap G H 2) (htf : (confGraph G H).CliqueFree 3) :
    2 * tauUndir G H ≤ 3 * nuUndir G H := by
  have h1 := tauUndir_le_card_sub_matchingNumber_confGraph G H
  have h2 := triangleFree_subcubic_two_card_sub_matching_le_three_indep (confGraph G H) htf
    (confGraph_degree_le_three_of_capTwo hcap)
  rw [Fintype.card_coe H, indepNum_confGraph_eq_nuUndir G H] at h2
  omega

/-- **Theorem 3.4(1a) — Cap-2 $K_4$-Free Undirected Tuza (`2τ ≤ 3ν`, sharp on `W₅`):**
For every finite `K₄`-free simple graph `G` and every triangle subfamily `H` of edge multiplicity
`≤ 2`, `2 * tauUndir G H ≤ 3 * nuUndir G H`. -/
theorem capTwo_k4Free_tuza_three_halves {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H : Finset (UndirTri G)} (hcap : UndirMultCap G H 2) :
    2 * tauUndir G H ≤ 3 * nuUndir G H :=
  capTwo_confTriangleFree_tuza_three_halves hcap (confGraph_cliqueFree_three_of_k4Free_capTwo hk4 hcap)

omit [Fintype V] in
/-- **Eulerian Boundary Parity Lemma:** Under `UndirMultCap G H 2`, every odd subset `S` of
`confGraph G H` has deficit `3 * S.card - 2 * (innerEdges (confGraph G H) S).card ≥ 3`. -/
private lemma confGraph_odd_deficit_ge_three_of_capTwo {G : SimpleGraph V} {H : Finset (UndirTri G)}
    (hcap : UndirMultCap G H 2) (S : Finset {t : UndirTri G // t ∈ H}) (hodd : Odd S.card) :
    3 + 2 * (innerEdges (confGraph G H) S).card ≤ 3 * S.card := by
  let ES : Finset (Sym2 V) := S.biUnion fun t => triEdges t.1
  let m (e : Sym2 V) : ℕ := (S.filter fun t => e ∈ triEdges t.1).card
  let B : Finset (Sym2 V) := ES.filter fun e => m e = 1
  let E2 : Finset (Sym2 V) := ES.filter fun e => m e = 2
  have hm_bounds : ∀ e ∈ ES, m e = 1 ∨ m e = 2 := by
    intro e he
    obtain ⟨t₀, ht0S, het0⟩ := Finset.mem_biUnion.mp he
    have hpos : 1 ≤ m e := Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨ht0S, het0⟩⟩
    have hle2 : m e ≤ 2 := by
      have hinj := Finset.card_le_card_of_injOn (f := Subtype.val)
        (s := S.filter fun t => e ∈ triEdges t.1) (t := H.filter fun t => e ∈ triEdges t)
        (fun t ht => Finset.mem_filter.mpr ⟨t.2, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
      exact hinj.trans (hcap e)
    omega
  have hdisj_BE2 : Disjoint B E2 := Finset.disjoint_left.mpr fun e h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hunion_ES : B ∪ E2 = ES := by
    ext e; simp only [B, E2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases hm_bounds e h with h1 | h2; exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h2⟩
  -- Double-count `{(t, e) | t ∈ S, e ∈ triEdges t.1}`: `3 * S.card = B.card + 2 * E2.card`!
  have hdouble : 3 * S.card = B.card + 2 * E2.card := by
    have h1 : 3 * S.card = ∑ e ∈ ES, m e := by
      calc 3 * S.card = ∑ _t ∈ S, 3 := by simp [mul_comm]
        _ = ∑ t ∈ S, (triEdges t.1).card := Finset.sum_congr rfl fun t _ => (triEdges_card t.1).symm
        _ = ∑ t ∈ S, (ES.filter fun e => e ∈ triEdges t.1).card := Finset.sum_congr rfl fun t ht => by
              congr 1; ext e; simp only [Finset.mem_filter]
              exact ⟨fun he => ⟨Finset.mem_biUnion.mpr ⟨t, ht, he⟩, he⟩, fun h => h.2⟩
        _ = ∑ t ∈ S, ∑ e ∈ ES, if e ∈ triEdges t.1 then 1 else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
        _ = ∑ e ∈ ES, ∑ t ∈ S, if e ∈ triEdges t.1 then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ ES, m e := Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
    rw [h1, ← hunion_ES, Finset.sum_union hdisj_BE2]
    have hB : ∑ e ∈ B, m e = B.card := by
      calc ∑ e ∈ B, m e = ∑ _e ∈ B, 1 := Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp he).2
        _ = B.card := by simp
    have hE2 : ∑ e ∈ E2, m e = 2 * E2.card := by
      calc ∑ e ∈ E2, m e = ∑ _e ∈ E2, 2 := Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp he).2
        _ = 2 * E2.card := by simp [mul_comm]
    rw [hB, hE2]
  -- Bijection `innerEdges (confGraph G H) S ≃ E2`!
  have hE2_eq : (innerEdges (confGraph G H) S).card = E2.card := by
    have hex : ∀ f ∈ innerEdges (confGraph G H) S, ∃ e ∈ E2, ∀ t ∈ f, e ∈ triEdges t.1 := by
      intro f hf
      obtain ⟨hfCG, hsub⟩ := mem_innerEdges.mp hf
      induction f using Sym2.ind with | h t₁ t₂ =>
      obtain ⟨hne, hnd⟩ := SimpleGraph.mem_edgeFinset.mp hfCG
      obtain ⟨e, he1, he2⟩ := Finset.not_disjoint_iff.mp hnd
      have ht1S : t₁ ∈ S := hsub t₁ (Sym2.mem_mk_left _ _)
      have ht2S : t₂ ∈ S := hsub t₂ (Sym2.mem_mk_right _ _)
      have heES : e ∈ ES := Finset.mem_biUnion.mpr ⟨t₁, ht1S, he1⟩
      have hm2 : m e = 2 := by
        have hge2 : 2 ≤ m e := by
          have hsub2 : ({t₁, t₂} : Finset _) ⊆ S.filter fun t => e ∈ triEdges t.1 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact Finset.mem_filter.mpr ⟨ht1S, he1⟩; exact Finset.mem_filter.mpr ⟨ht2S, he2⟩
          rw [← Finset.card_pair hne]; exact Finset.card_le_card hsub2
        rcases hm_bounds e heES with h1 | h2 <;> omega
      refine ⟨e, Finset.mem_filter.mpr ⟨heES, hm2⟩, fun t ht => ?_⟩
      rcases Sym2.mem_iff.mp ht with rfl | rfl <;> assumption
    refine Finset.card_bij (fun f hf => (hex f hf).choose) (fun f hf => (hex f hf).choose_spec.1)
      (fun f₁ h1 f₂ h2 heq => ?_) (fun e heE2 => ?_)
    · set e := (hex f₁ h1).choose
      have he2 : e ∈ E2 := (hex f₁ h1).choose_spec.1
      have hm2 : (S.filter fun t => e ∈ triEdges t.1).card = 2 := (Finset.mem_filter.mp he2).2
      obtain ⟨hf1CG, hsub1⟩ := mem_innerEdges.mp h1
      obtain ⟨hf2CG, hsub2⟩ := mem_innerEdges.mp h2
      induction f₁ using Sym2.ind with | h a b =>
      induction f₂ using Sym2.ind with | h c d =>
      have hab : a ≠ b := (SimpleGraph.mem_edgeFinset.mp hf1CG).1
      have hcd : c ≠ d := (SimpleGraph.mem_edgeFinset.mp hf2CG).1
      have h1sub : ({a, b} : Finset _) ⊆ S.filter fun t => e ∈ triEdges t.1 := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx <;> rw [hx]
        · exact Finset.mem_filter.mpr ⟨hsub1 a (Sym2.mem_mk_left _ _), (hex _ h1).choose_spec.2 a (Sym2.mem_mk_left _ _)⟩
        · exact Finset.mem_filter.mpr ⟨hsub1 b (Sym2.mem_mk_right _ _), (hex _ h1).choose_spec.2 b (Sym2.mem_mk_right _ _)⟩
      have h2sub : ({c, d} : Finset _) ⊆ S.filter fun t => e ∈ triEdges t.1 := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx <;> rw [hx]
        · exact Finset.mem_filter.mpr ⟨hsub2 c (Sym2.mem_mk_left _ _), heq ▸ (hex _ h2).choose_spec.2 c (Sym2.mem_mk_left _ _)⟩
        · exact Finset.mem_filter.mpr ⟨hsub2 d (Sym2.mem_mk_right _ _), heq ▸ (hex _ h2).choose_spec.2 d (Sym2.mem_mk_right _ _)⟩
      have heq1 := Finset.eq_of_subset_of_card_le h1sub (by rw [hm2, Finset.card_pair hab])
      have heq2 := Finset.eq_of_subset_of_card_le h2sub (by rw [hm2, Finset.card_pair hcd])
      have hpair : ({a, b} : Finset _) = {c, d} := heq1.trans heq2.symm
      have ha_in : a ∈ ({c, d} : Finset _) := hpair ▸ by simp
      have hb_in : b ∈ ({c, d} : Finset _) := hpair ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
      rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
      · exact (hab rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hab rfl).elim
    · obtain ⟨_, hm2⟩ := Finset.mem_filter.mp heE2
      obtain ⟨t₁, t₂, h12, hfeq⟩ := Finset.card_eq_two.mp hm2
      have ht1 : t₁ ∈ S ∧ e ∈ triEdges t₁.1 := Finset.mem_filter.mp (show t₁ ∈ S.filter _ by rw [hfeq]; simp)
      have ht2 : t₂ ∈ S ∧ e ∈ triEdges t₂.1 := Finset.mem_filter.mp (show t₂ ∈ S.filter _ by rw [hfeq]; simp)
      have hf_in : s(t₁, t₂) ∈ innerEdges (confGraph G H) S := mem_innerEdges.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr ⟨h12, Finset.not_disjoint_iff.mpr ⟨e, ht1.2, ht2.2⟩⟩,
         fun x hx => by rcases Sym2.mem_iff.mp hx with rfl | rfl; exact ht1.1; exact ht2.1⟩
      refine ⟨s(t₁, t₂), hf_in, ?_⟩
      have hch1 := (hex s(t₁, t₂) hf_in).choose_spec.2 t₁ (Sym2.mem_mk_left _ _)
      have hch2 := (hex s(t₁, t₂) hf_in).choose_spec.2 t₂ (Sym2.mem_mk_right _ _)
      exact Finset.card_le_one.mp (card_inter_triEdges_le_one (fun h => h12 (Subtype.ext h)))
        _ (Finset.mem_inter.mpr ⟨hch1, hch2⟩) e (Finset.mem_inter.mpr ⟨ht1.2, ht2.2⟩)
  -- Since `Odd S.card`, `B.card` is odd; rule out `B.card = 1` by Eulerian vertex-degree parity!
  have hBne1 : B.card ≠ 1 := by
    intro hB1
    obtain ⟨e₀, hBeq⟩ := Finset.card_eq_one.mp hB1
    have he0ES : e₀ ∈ ES := (Finset.mem_filter.mp (show e₀ ∈ B by rw [hBeq]; simp)).1
    obtain ⟨t₀, _, het0⟩ := Finset.mem_biUnion.mp he0ES
    have hnd0 := triEdges_not_isDiag het0
    generalize he0g : e₀ = e0v at hBeq hnd0
    induction e0v using Sym2.ind with | h u v =>
    have hdeg_even : ∀ t ∈ S, ((triEdges t.1).filter fun e => u ∈ e).card = if u ∈ t.1.1 then 2 else 0 := by
      intro t _
      by_cases hu : u ∈ t.1.1
      · rw [ite_eq_left hu]
        have hcard2 : (t.1.1.erase u).card = 2 := by
          have := Finset.card_erase_add_one hu; have := t.1.2.1; omega
        obtain ⟨a, b, hab, her⟩ := Finset.card_eq_two.mp hcard2
        have haE : a ∈ t.1.1.erase u := by rw [her]; simp
        have hbE : b ∈ t.1.1.erase u := by rw [her]; simp
        have hau : a ≠ u := (Finset.mem_erase.mp haE).1
        have hbu : b ≠ u := (Finset.mem_erase.mp hbE).1
        have hteq : t.1.1 = {u, a, b} := by
          rw [← Finset.insert_erase hu, her]
        have hte := triEdges_eq_of_verts hau.symm hbu.symm hab hteq
        have hf_eq : (triEdges t.1).filter (fun e => u ∈ e) = {s(u, a), s(u, b)} := by
          ext e; rw [Finset.mem_filter, hte]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hue⟩
            · exact Or.inl rfl
            · rcases Sym2.mem_iff.mp hue with h | h
              · exact (hau h.symm).elim
              · exact (hbu h.symm).elim
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, Sym2.mem_mk_left _ _⟩
            · exact ⟨Or.inr (Or.inr rfl), Sym2.mem_mk_left _ _⟩
        have hne_ab : s(u, a) ≠ s(u, b) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩; exact hab h; exact hbu h.symm
        rw [hf_eq, Finset.card_pair hne_ab]
      · rw [ite_eq_right hu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he hue; exact hu (mem_verts_of_mem_triEdges he hue)
    have hLHS_even : ∑ t ∈ S, ((triEdges t.1).filter fun e => u ∈ e).card =
        2 * (S.filter fun t => u ∈ t.1.1).card := by
      rw [Finset.sum_congr rfl hdeg_even]
      calc ∑ t ∈ S, (if u ∈ t.1.1 then 2 else 0)
          = ∑ _t ∈ S.filter (fun t => u ∈ t.1.1), 2 := (Finset.sum_filter _ _).symm
        _ = 2 * (S.filter fun t => u ∈ t.1.1).card := by simp [mul_comm]
    have hRHS_odd : ∑ t ∈ S, ((triEdges t.1).filter fun e => u ∈ e).card =
        1 + 2 * (E2.filter fun e => u ∈ e).card := by
      have h1 : ∑ t ∈ S, ((triEdges t.1).filter fun e => u ∈ e).card =
          ∑ e ∈ ES.filter (fun e => u ∈ e), m e := by
        calc ∑ t ∈ S, ((triEdges t.1).filter fun e => u ∈ e).card
            = ∑ t ∈ S, ((ES.filter fun e => u ∈ e).filter fun e => e ∈ triEdges t.1).card :=
                Finset.sum_congr rfl fun t ht => by
                  congr 1; ext e; simp only [Finset.mem_filter]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨⟨Finset.mem_biUnion.mpr ⟨t, ht, h1⟩, h2⟩, h1⟩,
                         fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
          _ = ∑ t ∈ S, ∑ e ∈ ES.filter (fun e => u ∈ e), if e ∈ triEdges t.1 then 1 else 0 :=
                Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
          _ = ∑ e ∈ ES.filter (fun e => u ∈ e), ∑ t ∈ S, if e ∈ triEdges t.1 then 1 else 0 := Finset.sum_comm
          _ = ∑ e ∈ ES.filter (fun e => u ∈ e), m e := Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
      rw [h1, ← hunion_ES, Finset.filter_union,
        Finset.sum_union (hdisj_BE2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      have hBf : B.filter (fun e => u ∈ e) = {s(u, v)} := by
        rw [hBeq]; ext e; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl; exact Sym2.mem_mk_left _ _
      have hB1' : ∑ e ∈ B.filter (fun e => u ∈ e), m e = 1 := by
        rw [hBf, Finset.sum_singleton]
        exact (Finset.mem_filter.mp (show s(u, v) ∈ B by rw [hBeq]; simp)).2
      have hE2' : ∑ e ∈ E2.filter (fun e => u ∈ e), m e = 2 * (E2.filter fun e => u ∈ e).card := by
        calc ∑ e ∈ E2.filter (fun e => u ∈ e), m e
            = ∑ _e ∈ E2.filter (fun e => u ∈ e), 2 :=
                Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          _ = 2 * (E2.filter fun e => u ∈ e).card := by simp [mul_comm]
      rw [hB1', hE2']
    omega
  obtain ⟨k, hk⟩ := hodd
  omega

/-- **Theorem 3.4(1b) — Cap-2 `(K₄, W₅)`-Free Undirected Tuza (`7τ ≤ 10ν`):**
For every finite `K₄`-free simple graph `G` and every `W₅`-free triangle subfamily `H` of edge
multiplicity `≤ 2`, `7 * tauUndir G H ≤ 10 * nuUndir G H`. -/
theorem capTwo_k4Free_w5Free_tuza_ten_sevenths {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H : Finset (UndirTri G)} (hcap : UndirMultCap G H 2) (hw5 : W5Free G H) :
    7 * tauUndir G H ≤ 10 * nuUndir G H := by
  have htf := confGraph_cliqueFree_three_of_k4Free_capTwo hk4 hcap
  have hdeg := confGraph_degree_le_three_of_capTwo hcap
  have hnoC5 : ∀ S : Finset {t : UndirTri G // t ∈ H},
      IsEmpty ((confGraph G H).induce (S : Set {t : UndirTri G // t ∈ H}) ≃g cycleGraph5) := by
    intro S; refine ⟨fun iso => ?_⟩
    let t : Fin 5 → UndirTri G := fun i => (iso.symm i).1.1
    have htH : ∀ i : Fin 5, t i ∈ H := fun i => (iso.symm i).1.2
    have ht_inj : Function.Injective t := fun i j hij =>
      iso.symm.injective (Subtype.ext (Subtype.ext hij))
    have hadj_cyc : ∀ i : Fin 5,
        (confGraph G H).Adj (iso.symm i).1 (iso.symm ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩).1 := fun i => by
      change ((confGraph G H).induce (S : Set _)).Adj (iso.symm i) _
      rw [iso.symm.map_adj_iff]
      simp [cycleGraph5]
    have hex_e : ∀ i : Fin 5, ∃ e : Sym2 V,
        e ∈ triEdges (t i) ∧ e ∈ triEdges (t ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) := fun i =>
      Finset.not_disjoint_iff.mp (hadj_cyc i).2
    let ef : Fin 5 → Sym2 V := fun i => (hex_e i).choose
    have hsh : ∀ i : Fin 5,
        ef i ∈ triEdges (t i) ∧ ef i ∈ triEdges (t ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) :=
      fun i => (hex_e i).choose_spec
    -- Under cap-2, `ef : Fin 5 → Sym2 V` is automatically injective!
    have hef_inj : Function.Injective ef := by
      intro i j hij
      by_contra hne
      set i' : Fin 5 := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
      set j' : Fin 5 := ⟨(j.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
      have h3idx : ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          ef i ∈ triEdges (t a) ∧ ef i ∈ triEdges (t b) ∧ ef i ∈ triEdges (t c) := by
        have h3card : ({i, i', j, j'} : Finset (Fin 5)).card ≥ 3 := by
          revert hne; fin_cases i <;> fin_cases j <;> decide
        obtain ⟨T, hTsub, hT3⟩ := Finset.exists_subset_card_eq h3card
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
        have hmem : ∀ k ∈ ({i, i', j, j'} : Finset (Fin 5)), ef i ∈ triEdges (t k) := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with h | h | h | h <;> rw [h]
          · exact (hsh i).1
          · exact (hsh i).2
          · exact hij ▸ (hsh j).1
          · exact hij ▸ (hsh j).2
        exact ⟨a, b, c, hab, hac, hbc, hmem a (hTsub (by simp)), hmem b (hTsub (by simp)), hmem c (hTsub (by simp))⟩
      obtain ⟨a, b, c, hab, hac, hbc, hae, hbe, hce⟩ := h3idx
      have hsub : ({t a, t b, t c} : Finset (UndirTri G)) ⊆ H.filter fun s => ef i ∈ triEdges s := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨htH a, hae⟩
        · exact Finset.mem_filter.mpr ⟨htH b, hbe⟩
        · exact Finset.mem_filter.mpr ⟨htH c, hce⟩
      have hle2 := (Finset.card_le_card hsub).trans (hcap (ef i))
      have hta_tb : t a ≠ t b := fun h => hab (ht_inj h)
      have hta_tc : t a ≠ t c := fun h => hac (ht_inj h)
      have htb_tc : t b ≠ t c := fun h => hbc (ht_inj h)
      rw [Finset.card_insert_of_notMem (by simp [hta_tb, hta_tc]), Finset.card_pair htb_tc] at hle2
      omega
    obtain ⟨hub, rim, hrim_inj, hrim_neb, _, htri⟩ := k4Free_conflict_c5_forces_W5 hk4 ht_inj hef_inj hsh
    exact hw5 ⟨hub, rim, hrim_inj, hrim_neb, fun i => ⟨t ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩, htH _, htri i⟩⟩
  have h1 := tauUndir_le_card_sub_matchingNumber_confGraph G H
  have h2 := triangleFree_subcubic_noDeficitOne_noC5_seven_sub_le_ten_indep (confGraph G H) htf hdeg
    (fun S hodd _ => confGraph_odd_deficit_ge_three_of_capTwo hcap S hodd) hnoC5
  rw [Fintype.card_coe H, indepNum_confGraph_eq_nuUndir G H] at h2
  omega

/-- **Theorem 3.4(2) — Unconditional Cap-2 Undirected Tuza (`K₄`'s Allowed!):**
For EVERY finite simple graph `G` and EVERY triangle subfamily `H` with `UndirMultCap G H 2`,
`tauUndir G H ≤ 2 * nuUndir G H`. -/
theorem capTwo_undir_tuza_le_two (G : SimpleGraph V) (H : Finset (UndirTri G))
    (hcap : UndirMultCap G H 2) :
    tauUndir G H ≤ 2 * nuUndir G H := by
  have hmain : ∀ n : ℕ, ∀ F : Finset (UndirTri G), F.card = n → UndirMultCap G F 2 →
      tauUndir G F ≤ 2 * nuUndir G F := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F hFcard hFcap
      by_cases htf : (confGraph G F).CliqueFree 3
      · have h32 := capTwo_confTriangleFree_tuza_three_halves hFcap htf; omega
      · -- `confGraph G F` contains a triangle `{t₁, t₂, t₃}` with 3 pairwise distinct shared edges `e₁₂, e₁₃, e₂₃`!
        -- Peel `C₀ := {e₂₃, e₁_rem}` (size ≤ 2): every survivor in `F'` is edge-disjoint from `t₁`!
        unfold SimpleGraph.CliqueFree at htf; push Not at htf
        obtain ⟨s, hs⟩ := htf
        obtain ⟨t₁, t₂, t₃, h12, h13, h23, _⟩ := SimpleGraph.is3Clique_iff.mp hs
        obtain ⟨e₁₂, he12_1, he12_2⟩ := Finset.not_disjoint_iff.mp h12.2
        obtain ⟨e₁₃, he13_1, he13_3⟩ := Finset.not_disjoint_iff.mp h13.2
        obtain ⟨e₂₃, he23_2, he23_3⟩ := Finset.not_disjoint_iff.mp h23.2
        have h12n : t₁.1 ≠ t₂.1 := fun h => h12.1 (Subtype.ext h)
        have h13n : t₁.1 ≠ t₃.1 := fun h => h13.1 (Subtype.ext h)
        have h23n : t₂.1 ≠ t₃.1 := fun h => h23.1 (Subtype.ext h)
        have hno3 : ∀ e : Sym2 V, e ∈ triEdges t₁.1 → e ∈ triEdges t₂.1 → e ∈ triEdges t₃.1 → False := by
          intro e h1 h2 h3
          have hsub : ({t₁.1, t₂.1, t₃.1} : Finset (UndirTri G)) ⊆ F.filter fun x => e ∈ triEdges x := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Subtype.prop _, ‹_›⟩
          have hle := (Finset.card_le_card hsub).trans (hFcap e)
          rw [Finset.card_insert_of_notMem (by simp [h12n, h13n]), Finset.card_pair h23n] at hle; omega
        have he1 : e₁₂ ≠ e₁₃ := fun h => hno3 e₁₂ he12_1 he12_2 (h ▸ he13_3)
        have hrem1 : (((triEdges t₁.1).erase e₁₂).erase e₁₃).card = 1 := by
          have h1 := Finset.card_erase_add_one he12_1
          have he13_er : e₁₃ ∈ (triEdges t₁.1).erase e₁₂ := Finset.mem_erase.mpr ⟨he1.symm, he13_1⟩
          have h2 := Finset.card_erase_add_one he13_er
          have h3 := triEdges_card t₁.1; omega
        obtain ⟨e₁r, he1r_eq⟩ := Finset.card_eq_one.mp hrem1
        have he1r_m : e₁r ∈ ((triEdges t₁.1).erase e₁₂).erase e₁₃ := he1r_eq ▸ Finset.mem_singleton_self e₁r
        have he1r_1 : e₁r ∈ triEdges t₁.1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he1r_m)
        have ht1_eq : triEdges t₁.1 = {e₁₂, e₁₃, e₁r} := by
          have hne1 : e₁r ≠ e₁₃ := (Finset.mem_erase.mp he1r_m).1
          have hne2 : e₁r ≠ e₁₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp he1r_m).2).1
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · rw [triEdges_card t₁.1, Finset.card_insert_of_notMem (by simp [he1, hne2.symm]), Finset.card_pair hne1.symm]
        let C₀ : Finset (Sym2 V) := {e₂₃, e₁r}
        let F' : Finset (UndirTri G) := F.filter fun t => Disjoint (triEdges t) C₀
        have ht1_not : t₁.1 ∉ F' := fun h =>
          Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 he1r_1 (by simp [C₀])
        have ht2_not : t₂.1 ∉ F' := fun h =>
          Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 he23_2 (by simp [C₀])
        have ht3_not : t₃.1 ∉ F' := fun h =>
          Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 he23_3 (by simp [C₀])
        have hF'lt : F'.card < n := by
          rw [← hFcard]
          exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ht1_not (h t₁.2)⟩
        have hF'cap : UndirMultCap G F' 2 := fun e =>
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hFcap e)
        have hih := ih F'.card hF'lt F' rfl hF'cap
        -- Every `t ∈ F'` is edge-disjoint from `t₁.1` (using cap-2 on `e₁₂, e₁₃` and `C₀` on `e₁r`)!
        have hF'_disj : ∀ t ∈ F', Disjoint (triEdges t) (triEdges t₁.1) := by
          intro t htF'
          obtain ⟨htF, htC0⟩ := Finset.mem_filter.mp htF'
          refine Finset.disjoint_left.mpr fun e het het1 => ?_
          rw [ht1_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at het1
          rcases het1 with heq | heq | heq <;> rw [heq] at het
          · have hnt1 : t ≠ t₁.1 := fun h => ht1_not (h ▸ htF')
            have hnt2 : t ≠ t₂.1 := fun h => ht2_not (h ▸ htF')
            have hsub : ({t, t₁.1, t₂.1} : Finset (UndirTri G)) ⊆ F.filter fun x => e₁₂ ∈ triEdges x := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨htF, het⟩
              · exact Finset.mem_filter.mpr ⟨t₁.2, he12_1⟩
              · exact Finset.mem_filter.mpr ⟨t₂.2, he12_2⟩
            have hle := (Finset.card_le_card hsub).trans (hFcap e₁₂)
            rw [Finset.card_insert_of_notMem (by simp [hnt1, hnt2]), Finset.card_pair h12n] at hle; omega
          · have hnt1 : t ≠ t₁.1 := fun h => ht1_not (h ▸ htF')
            have hnt3 : t ≠ t₃.1 := fun h => ht3_not (h ▸ htF')
            have hsub : ({t, t₁.1, t₃.1} : Finset (UndirTri G)) ⊆ F.filter fun x => e₁₃ ∈ triEdges x := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨htF, het⟩
              · exact Finset.mem_filter.mpr ⟨t₁.2, he13_1⟩
              · exact Finset.mem_filter.mpr ⟨t₃.2, he13_3⟩
            have hle := (Finset.card_le_card hsub).trans (hFcap e₁₃)
            rw [Finset.card_insert_of_notMem (by simp [hnt1, hnt3]), Finset.card_pair h13n] at hle; omega
          · exact Finset.disjoint_left.mp htC0 het (by simp [C₀])
        -- `tauUndir G F ≤ tauUndir G F' + 2` via `C' ∪ C₀`:
        obtain ⟨C', hC'cov, hC'c⟩ := exists_min_undirTriCover G F'
        have hC0_sub : C₀ ⊆ G.edgeFinset := fun e he => by
          simp only [C₀, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact triEdges_subset_edgeFinset t₂.1 he23_2
          · exact triEdges_subset_edgeFinset t₁.1 he1r_1
        have hcovF : IsUndirTriCover G F (C' ∪ C₀) := by
          refine ⟨Finset.union_subset hC'cov.1 hC0_sub, fun t htF => ?_⟩
          by_cases hd : Disjoint (triEdges t) C₀
          · obtain ⟨e, heC', het⟩ := hC'cov.2 t (Finset.mem_filter.mpr ⟨htF, hd⟩)
            exact ⟨e, Finset.mem_union_left _ heC', het⟩
          · obtain ⟨e, het, heC0⟩ := Finset.not_disjoint_iff.mp hd
            exact ⟨e, Finset.mem_union_right _ heC0, het⟩
        have htau_le : tauUndir G F ≤ tauUndir G F' + 2 := by
          have h1 := (tauUndir_le_card hcovF).trans (Finset.card_union_le C' C₀)
          have h2 : C₀.card ≤ 2 := Finset.card_le_two
          omega
        -- `nuUndir G F' + 1 ≤ nuUndir G F` via `insert t₁.1 P'`:
        obtain ⟨P', hP', hP'c⟩ := exists_max_undirTriPacking G F'
        have ht1_notP : t₁.1 ∉ P' := fun h => ht1_not (hP'.1 h)
        have hP_ins : IsUndirTriPacking G F (insert t₁.1 P') := by
          refine ⟨Finset.insert_subset t₁.2 (hP'.1.trans (Finset.filter_subset _ _)),
            fun a ha b hb hab => ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact (hab rfl).elim
          · exact (hF'_disj b (hP'.1 hb')).symm
          · exact hF'_disj a (hP'.1 ha')
          · exact hP'.2 a ha' b hb' hab
        have hnu_ge : nuUndir G F' + 1 ≤ nuUndir G F := by
          have hle := card_le_nuUndir hP_ins
          rw [Finset.card_insert_of_notMem ht1_notP, hP'c] at hle; exact hle
        omega
  exact hmain H.card H rfl hcap

/-! ### Theorem 3.4(3) — Cap-3 $K_4$-Free 10-Profile Packing Floor via `HypergraphNeighborhoodPacking` -/

/-- Pure 3-element natural-number sorting network for cap-3 profile weights. -/
private def undirSort3 (a b c : ℕ) : ℕ × ℕ × ℕ :=
  let x := min a (min b c)
  let z := max a (max b c)
  let y := a + b + c - x - z
  (x, y, z)

/-- Common integer denominator `12 * 2770625 = 33247500` for the 10-entry cap-3 packing table. -/
def undirPackDenom : ℕ := 33247500

/-- Exact 10-entry rational packing weight table on sorted triples `(a, b, c)` in `{1, 2, 3}³`. -/
def undirPackWeight3Sorted (a b c : ℕ) : ℚ :=
  match a, b, c with
  | 1, 1, 1 => 1
  | 1, 1, 2 => 1 / 2
  | 1, 1, 3 => 1 / 3
  | 1, 2, 2 => 2 / 5
  | 1, 2, 3 => 153 / 500
  | 1, 3, 3 => 431 / 1625
  | 2, 2, 2 => 17 / 50
  | 2, 2, 3 => 1049 / 3750
  | 2, 3, 3 => 44019 / 178750
  | 3, 3, 3 => 617603 / 2770625
  | _, _, _ => 0

/-- Symmetric 10-profile cap-3 packing weight `w₃(a, b, c)` on unsorted triples. -/
def undirPackWeight3Sym (a b c : ℕ) : ℚ :=
  let p := undirSort3 a b c
  undirPackWeight3Sorted p.1 p.2.1 p.2.2

private def undirPackWeight3IntSorted (a b c : ℕ) : ℕ :=
  match a, b, c with
  | 1, 1, 1 => 33247500
  | 1, 1, 2 => 16623750
  | 1, 1, 3 => 11082500
  | 1, 2, 2 => 13299000
  | 1, 2, 3 => 10173735
  | 1, 3, 3 => 8818260
  | 2, 2, 2 => 11304150
  | 2, 2, 3 => 9300434
  | 2, 3, 3 => 8187534
  | 3, 3, 3 => 7411236
  | _, _, _ => 0

private def undirPackWeight3Int (a b c : ℕ) : ℕ :=
  let p := undirSort3 a b c
  undirPackWeight3IntSorted p.1 p.2.1 p.2.2

private def undirPackGainInt (a b c : ℕ) : ℤ :=
  (undirPackWeight3Int (a - 1) b c : ℤ) - (undirPackWeight3Int a b c : ℤ)

private def undirPackNetLossInt (a b c : ℕ) : ℤ :=
  ((1 + (a - 1) + (b - 1) + (c - 1) : ℕ) : ℤ) * (undirPackWeight3Int a b c : ℤ)
    - (((a - 1) * ((b - 1) + (c - 1)) : ℕ) : ℤ) * undirPackGainInt a b c
    - (((b - 1) * ((a - 1) + (c - 1)) : ℕ) : ℤ) * undirPackGainInt b a c
    - (((c - 1) * ((a - 1) + (b - 1)) : ℕ) : ℤ) * undirPackGainInt c a b

private lemma undirSort3_sym12 (a b c : ℕ) : undirSort3 a b c = undirSort3 b a c := by
  dsimp only [undirSort3]; congr 1
  · omega
  · congr 1 <;> omega

private lemma undirSort3_sym23 (a b c : ℕ) : undirSort3 a b c = undirSort3 a c b := by
  dsimp only [undirSort3]; congr 1
  · omega
  · congr 1 <;> omega

private lemma undirPackWeight3Sym_sym12 (a b c : ℕ) :
    undirPackWeight3Sym a b c = undirPackWeight3Sym b a c := by
  dsimp only [undirPackWeight3Sym]; rw [undirSort3_sym12]

private lemma undirPackWeight3Sym_sym23 (a b c : ℕ) :
    undirPackWeight3Sym a b c = undirPackWeight3Sym a c b := by
  dsimp only [undirPackWeight3Sym]; rw [undirSort3_sym23]

private lemma undirPackWeight3Sorted_eq_div (a b c : ℕ) :
    undirPackWeight3Sorted a b c = (undirPackWeight3IntSorted a b c : ℚ) / (undirPackDenom : ℚ) := by
  rcases a with _ | _ | _ | _ | a <;>
  rcases b with _ | _ | _ | _ | b <;>
  rcases c with _ | _ | _ | _ | c <;>
  norm_num [undirPackWeight3Sorted, undirPackWeight3IntSorted, undirPackDenom]

private lemma undirPackWeight3Sym_eq_div (a b c : ℕ) :
    undirPackWeight3Sym a b c = (undirPackWeight3Int a b c : ℚ) / (undirPackDenom : ℚ) :=
  undirPackWeight3Sorted_eq_div _ _ _

private lemma undirPackWeight3_mono_int :
    ∀ k : Fin 2, ∀ b₁ c₁ b₂ c₂ : Fin 3,
      (undirPackGainInt (k.1 + 2) (b₁.1 + 1) (c₁.1 + 1) -
        undirPackGainInt (k.1 + 2) (b₂.1 + 1) (c₂.1 + 1)) *
      (((b₂.1 + 1 + (c₂.1 + 1) : ℕ) : ℤ) - ((b₁.1 + 1 + (c₁.1 + 1) : ℕ) : ℤ)) ≥ 0 := by
  decide

private lemma undirPackWeight3_super_int :
    ∀ a b c : Fin 3, ∀ da db dc : Fin 2,
      da.1 ≤ a.1 → db.1 ≤ b.1 → dc.1 ≤ c.1 →
      (undirPackWeight3Int (a.1 + 1) (b.1 + 1) (c.1 + 1) : ℤ) +
        (if da.1 == 1 then undirPackGainInt (a.1 + 1) (b.1 + 1) (c.1 + 1) else 0) +
        (if db.1 == 1 then undirPackGainInt (b.1 + 1) (a.1 + 1) (c.1 + 1) else 0) +
        (if dc.1 == 1 then undirPackGainInt (c.1 + 1) (a.1 + 1) (b.1 + 1) else 0) ≤
      (undirPackWeight3Int (a.1 + 1 - da.1) (b.1 + 1 - db.1) (c.1 + 1 - dc.1) : ℤ) := by
  decide

private lemma undirPackWeight3_loss_int :
    ∀ a b c : Fin 3, undirPackNetLossInt (a.1 + 1) (b.1 + 1) (c.1 + 1) ≤ (undirPackDenom : ℤ) := by
  decide

private lemma undirPackWeight3_min_int :
    ∀ a b c : Fin 3, 7411236 ≤ undirPackWeight3Int (a.1 + 1) (b.1 + 1) (c.1 + 1) := by
  decide

private lemma coordGain_undirPackWeight3Sym (a b c : ℕ) :
    coordGain undirPackWeight3Sym a b c = (undirPackGainInt a b c : ℚ) / (undirPackDenom : ℚ) := by
  dsimp only [coordGain, undirPackGainInt]
  rw [undirPackWeight3Sym_eq_div, undirPackWeight3Sym_eq_div]
  push_cast; ring

private lemma undirPackWeight3Sym_mono :
    ∀ k b₁ c₁ b₂ c₂,
      2 ≤ k → k ≤ 3 → 1 ≤ b₁ → b₁ ≤ 3 → 1 ≤ c₁ → c₁ ≤ 3 →
      1 ≤ b₂ → b₂ ≤ 3 → 1 ≤ c₂ → c₂ ≤ 3 →
      (coordGain undirPackWeight3Sym k b₁ c₁ - coordGain undirPackWeight3Sym k b₂ c₂) *
        (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ)) ≥ 0 := by
  intro k b₁ c₁ b₂ c₂ hk2 hk3 hb1 hb1' hc1 hc1' hb2 hb2' hc2 hc2'
  have hi := undirPackWeight3_mono_int ⟨k - 2, by omega⟩ ⟨b₁ - 1, by omega⟩ ⟨c₁ - 1, by omega⟩
    ⟨b₂ - 1, by omega⟩ ⟨c₂ - 1, by omega⟩
  have hq : (0 : ℚ) ≤
      ((undirPackGainInt k b₁ c₁ - undirPackGainInt k b₂ c₂ : ℤ) : ℚ) *
        (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ)) := by
    have hi' : (0 : ℤ) ≤ (undirPackGainInt k b₁ c₁ - undirPackGainInt k b₂ c₂) *
        (((b₂ + c₂ : ℕ) : ℤ) - ((b₁ + c₁ : ℕ) : ℤ)) := by
      simpa [show k - 2 + 2 = k by omega, show b₁ - 1 + 1 = b₁ by omega,
        show c₁ - 1 + 1 = c₁ by omega, show b₂ - 1 + 1 = b₂ by omega,
        show c₂ - 1 + 1 = c₂ by omega] using hi
    exact_mod_cast hi'
  rw [coordGain_undirPackWeight3Sym, coordGain_undirPackWeight3Sym]
  have hden : (0 : ℚ) < (undirPackDenom : ℚ) := by norm_num [undirPackDenom]
  have halg :
      ((undirPackGainInt k b₁ c₁ : ℚ) / (undirPackDenom : ℚ) -
        (undirPackGainInt k b₂ c₂ : ℚ) / (undirPackDenom : ℚ)) *
        (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ)) =
      (((undirPackGainInt k b₁ c₁ - undirPackGainInt k b₂ c₂ : ℤ) : ℚ) *
        (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ))) / (undirPackDenom : ℚ) := by
    push_cast; ring
  rw [ge_iff_le, halg]
  exact div_nonneg hq (le_of_lt hden)

private lemma undirPackWeight3Sym_super :
    ∀ a b c a' b' c',
      1 ≤ a' → a' ≤ a → a ≤ 3 → a - a' ≤ 1 →
      1 ≤ b' → b' ≤ b → b ≤ 3 → b - b' ≤ 1 →
      1 ≤ c' → c' ≤ c → c ≤ 3 → c - c' ≤ 1 →
      undirPackWeight3Sym a b c +
        (if a' < a then coordGain undirPackWeight3Sym a b c else 0) +
        (if b' < b then coordGain undirPackWeight3Sym b a c else 0) +
        (if c' < c then coordGain undirPackWeight3Sym c a b else 0) ≤ undirPackWeight3Sym a' b' c' := by
  intro a b c a' b' c' ha1 haa ha3 had hb1 hbb hb3 hbd hc1 hcc hc3 hcd
  have hi := undirPackWeight3_super_int ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩
    ⟨a - a', by omega⟩ ⟨b - b', by omega⟩ ⟨c - c', by omega⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hi' :
      (undirPackWeight3Int a b c : ℤ) +
        (if a' < a then undirPackGainInt a b c else 0) +
        (if b' < b then undirPackGainInt b a c else 0) +
        (if c' < c then undirPackGainInt c a b else 0) ≤ (undirPackWeight3Int a' b' c' : ℤ) := by
    simpa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega, show c - 1 + 1 = c by omega,
      show a - (a - a') = a' by omega, show b - (b - b') = b' by omega,
      show c - (c - c') = c' by omega, beq_iff_eq,
      show (a - a' = 1) ↔ (a' < a) by omega,
      show (b - b' = 1) ↔ (b' < b) by omega,
      show (c - c' = 1) ↔ (c' < c) by omega] using hi
  have hq :
      ((undirPackWeight3Int a b c : ℤ) : ℚ) +
        (if a' < a then (undirPackGainInt a b c : ℚ) else 0) +
        (if b' < b then (undirPackGainInt b a c : ℚ) else 0) +
        (if c' < c then (undirPackGainInt c a b : ℚ) else 0) ≤ ((undirPackWeight3Int a' b' c' : ℤ) : ℚ) := by
    have hq0 : (((undirPackWeight3Int a b c : ℤ) +
        (if a' < a then undirPackGainInt a b c else 0) +
        (if b' < b then undirPackGainInt b a c else 0) +
        (if c' < c then undirPackGainInt c a b else 0) : ℤ) : ℚ) ≤
        ((undirPackWeight3Int a' b' c' : ℤ) : ℚ) := by exact_mod_cast hi'
    simpa [apply_ite (Int.cast (R := ℚ))] using hq0
  rw [undirPackWeight3Sym_eq_div, undirPackWeight3Sym_eq_div,
    coordGain_undirPackWeight3Sym, coordGain_undirPackWeight3Sym, coordGain_undirPackWeight3Sym]
  have hden : (0 : ℚ) < (undirPackDenom : ℚ) := by norm_num [undirPackDenom]
  have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hden)
  have hrew :
      (((undirPackWeight3Int a b c : ℤ) : ℚ) +
        (if a' < a then (undirPackGainInt a b c : ℚ) else 0) +
        (if b' < b then (undirPackGainInt b a c : ℚ) else 0) +
        (if c' < c then (undirPackGainInt c a b : ℚ) else 0)) / (undirPackDenom : ℚ) =
      (undirPackWeight3Int a b c : ℚ) / (undirPackDenom : ℚ) +
        (if a' < a then (undirPackGainInt a b c : ℚ) / (undirPackDenom : ℚ) else 0) +
        (if b' < b then (undirPackGainInt b a c : ℚ) / (undirPackDenom : ℚ) else 0) +
        (if c' < c then (undirPackGainInt c a b : ℚ) / (undirPackDenom : ℚ) else 0) := by
    split_ifs <;> push_cast <;> ring
  rw [hrew] at hdiv
  simpa using hdiv

private lemma undirPackWeight3Sym_loss :
    ∀ a b c, 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 → 1 ≤ c → c ≤ 3 →
      netLoss undirPackWeight3Sym a b c ≤ 1 := by
  intro a b c ha1 ha3 hb1 hb3 hc1 hc3
  have hi := undirPackWeight3_loss_int ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩
  have hi' : undirPackNetLossInt a b c ≤ (undirPackDenom : ℤ) := by
    simpa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega,
      show c - 1 + 1 = c by omega] using hi
  have hq : (undirPackNetLossInt a b c : ℚ) ≤ (undirPackDenom : ℚ) := by exact_mod_cast hi'
  have hden : (0 : ℚ) < (undirPackDenom : ℚ) := by norm_num [undirPackDenom]
  have hnet : netLoss undirPackWeight3Sym a b c = (undirPackNetLossInt a b c : ℚ) / (undirPackDenom : ℚ) := by
    dsimp only [netLoss, undirPackNetLossInt]
    rw [undirPackWeight3Sym_eq_div, coordGain_undirPackWeight3Sym, coordGain_undirPackWeight3Sym,
      coordGain_undirPackWeight3Sym]
    push_cast; ring
  rw [hnet, div_le_one hden]
  exact hq

omit [Fintype V] in
/-- **Theorem 3.4(3a) — Cap-3 $K_4$-Free 10-Profile Packing Weight Lower Bound:**
For every finite `K₄`-free simple graph `G` and every triangle subfamily `H` with `UndirMultCap G H 3`,
instantiating `HypergraphNeighborhoodPacking.linearTriple_neighborhood_weight_bound` via
`k4Free_no_incidence_six_cycle` proves
`∑ t ∈ H, tripleWeight undirPackWeight3Sym (colMult triEdges H) (triEdges t) ≤ (nuUndir G H : ℚ)`. -/
theorem capThree_k4Free_tenProfile_packing_floor {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H : Finset (UndirTri G)} (hcap : UndirMultCap G H 3) :
    ∑ t ∈ H, tripleWeight undirPackWeight3Sym (colMult triEdges H) (triEdges t) ≤ (nuUndir G H : ℚ) := by
  have hmult_eq : colMult triEdges H = undirEdgeMult G H := by
    funext e; rfl
  obtain ⟨P, hPpack, hPbound⟩ := linearTriple_neighborhood_weight_bound
    triEdges H (fun t _ => triEdges_card t) (fun t₁ _ t₂ _ hne => card_inter_triEdges_le_one hne)
    (fun e => by rw [hmult_eq]; exact hcap e)
    (fun t₁ _ t₂ _ t₃ _ h12 h13 h23 e₁₂ e₁₃ e₂₃ he1 he2 he3 h1 h2 h3 h4 h5 h6 =>
      k4Free_no_incidence_six_cycle hk4 h12 h13 h23 he1 he2 he3 h1 h2 h3 h4 h5 h6)
    undirPackWeight3Sym undirPackWeight3Sym_sym12 undirPackWeight3Sym_sym23
    undirPackWeight3Sym_mono undirPackWeight3Sym_super undirPackWeight3Sym_loss
  have hP_le : (P.card : ℚ) ≤ (nuUndir G H : ℚ) := by
    exact_mod_cast card_le_nuUndir (G := G) (H := H) (P := P) hPpack
  exact hPbound.trans hP_le

/-- **Theorem 3.4(3b) — Cap-3 $K_4$-Free Uniform Packing Floor & Transversal Bound:**
From the 10-profile table's global minimum entry `w₃(3, 3, 3) = 617603 / 2770625 > 2 / 9`,
every finite `K₄`-free simple graph `G` and cap-3 triangle subfamily `H` satisfy
`617603 * H.card ≤ 2770625 * nuUndir G H`, `2 * H.card ≤ 9 * nuUndir G H`, and
`9 * tauUndir G H ≤ 50 * nuUndir G H`.
(Note: the stronger ratio `9 * H.card ≤ 25 * nuUndir G H` is false on the cap-3 `K₄`-free
3-triangle book `K_{1,1,3}`, where `H.card = 3` and `nuUndir = 1`.) -/
theorem capThree_k4Free_packing_floor {G : SimpleGraph V} (hk4 : G.CliqueFree 4)
    {H : Finset (UndirTri G)} (hcap : UndirMultCap G H 3) :
    617603 * H.card ≤ 2770625 * nuUndir G H ∧
    2 * H.card ≤ 9 * nuUndir G H ∧
    9 * tauUndir G H ≤ 50 * nuUndir G H := by
  have h10 := capThree_k4Free_tenProfile_packing_floor hk4 hcap
  have hterm : ∀ t ∈ H, (617603 : ℚ) / 2770625 ≤
      tripleWeight undirPackWeight3Sym (colMult triEdges H) (triEdges t) := by
    intro t htH
    obtain ⟨e₁, e₂, e₃, h12, h13, h23, hteq⟩ := Finset.card_eq_three.mp (triEdges_card t)
    rw [tripleWeight_eq undirPackWeight3Sym_sym12 undirPackWeight3Sym_sym23 _ h12 h13 h23 hteq]
    have hb : ∀ e ∈ triEdges t, 1 ≤ colMult triEdges H e ∧ colMult triEdges H e ≤ 3 := fun e he =>
      ⟨Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htH, he⟩⟩, hcap e⟩
    have hb1 := hb e₁ (by rw [hteq]; simp)
    have hb2 := hb e₂ (by rw [hteq]; simp)
    have hb3 := hb e₃ (by rw [hteq]; simp)
    set a := colMult triEdges H e₁; set b := colMult triEdges H e₂; set c := colMult triEdges H e₃
    have hmin := undirPackWeight3_min_int ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩
    have hmin' : 7411236 ≤ undirPackWeight3Int a b c := by
      simpa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega, show c - 1 + 1 = c by omega] using hmin
    rw [undirPackWeight3Sym_eq_div]
    have hq : (7411236 : ℚ) ≤ (undirPackWeight3Int a b c : ℚ) := by exact_mod_cast hmin'
    have hden : (0 : ℚ) < (undirPackDenom : ℚ) := by norm_num [undirPackDenom]
    have heq_f : (617603 : ℚ) / 2770625 = (7411236 : ℚ) / (undirPackDenom : ℚ) := by
      norm_num [undirPackDenom]
    rw [heq_f]
    exact div_le_div_of_nonneg_right hq (le_of_lt hden)
  have hsum_le : ((617603 : ℚ) / 2770625) * (H.card : ℚ) ≤ (nuUndir G H : ℚ) := by
    calc ((617603 : ℚ) / 2770625) * (H.card : ℚ)
        = ∑ _t ∈ H, ((617603 : ℚ) / 2770625) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ H, tripleWeight undirPackWeight3Sym (colMult triEdges H) (triEdges t) :=
          Finset.sum_le_sum hterm
      _ ≤ (nuUndir G H : ℚ) := h10
  have hq_mul : (617603 : ℚ) * (H.card : ℚ) ≤ (2770625 : ℚ) * (nuUndir G H : ℚ) := by linarith
  have hnat : 617603 * H.card ≤ 2770625 * nuUndir G H := by exact_mod_cast hq_mul
  have htau3 := tauUndir_le_three_mul_nuUndir G H
  exact ⟨hnat, by omega, by omega⟩

end TheoremThreeFour

end DATG.Targets.Tuza.UndirectedFrontier
