/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.MatroidIntersection
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-!
# DATG.Core.CoupledMatching — Complementary Block Covers, Paired Bipartite Matchings & Averaged Pair Descent

Maximum-generality sovereign combinatorial engine for Directed Arithmetic Tensor Geometry (DATG):

1. **Two-Color Complementary Block Covers & Forest Splitting (`Section 1`):**
   - `twoClassCover_bound`: given finite nonempty column blocks, forced columns inside their union,
     a finite nonempty row family supported on the union, and a two-coloring using both colors on
     every block, constructs two complementary covers containing the forced columns and bounds
     their cardinality sum (and hence twice the smaller cover size) by the block-size sum plus
     forced count plus unsplit-row count.
   - `forest_matching_twoColor_split`: on any finite acyclic graph whose vertices carry pairwise
     disjoint 3-element blocks with partial-matching cross-block constraints of size `≤ 2` per
     edge, constructs a two-coloring using both colors on every block and separating every
     prescribed pair.
2. **Paired Bipartite Matchings with Duplicable Edges & Subcubic Free-Edge Credit (`Section 2`):**
   - `pairedMatching_duality`: on any finite bipartite edge type with left/right maps and a
     designated duplicable subset, lexicographically maximizing `(p₁ + p₂, g₁ + g₂)` over pairs
     of matchings sharing only duplicable edges yields opposite-size covers `p₂` and `p₁` for the
     reduced edge links (via `DATG.Core.MatroidIntersection.konig_bipartite_matching_of_matroid_intersection`).
   - `degTwo_multiset_eq_union_two_matchings`: every bipartite edge multiset of maximum vertex
     degree `≤ 2` (with multiplicity `≤ 2` on duplicable edges and `≤ 1` elsewhere) decomposes
     exactly into a union of two matchings sharing only duplicable edges.
   - `subcubic_free_edge_credit`: when every vertex has total degree `≤ 3` and every duplicable
     edge has endpoints of degree in `{2, 3}`, proves the exact slot-charging bound
     `6 * n₂₂ + 4 * n₂₃ ≤ 9 * (g₁ + g₂)`.
3. **Well-Founded Averaged Pair-Descent Principle (`Section 3`):**
   - `averaged_pair_descent`: generic finite well-founded descent on any linearly ordered additive
     commutative group combining direct single-child drops and averaged pair-branch steps with
     additive gain and nonnegative summed potential change.
-/

namespace DATG.Core.CoupledMatching

open DATG.Core.MatroidIntersection
open scoped BigOperators Classical

/-! ## Section 1: Two-Color Complementary Block Cover & Forest Splitting -/

section TwoColorBlockCover

variable {ι Col : Type*} [DecidableEq ι] [DecidableEq Col]

omit [DecidableEq ι] in
/-- **Two-Color Complementary Block Cover Bound:**
Given finite blocks `block i` (`i ∈ I`), forced columns `L ⊆ ⋃ i ∈ I, block i`, a finite family
`rows` of nonempty subsets of `⋃ i ∈ I, block i`, and a two-coloring `col : Col → Bool` using both
colors on every block, there exist two complementary covers `C₀, C₁` each containing `L` and
hitting every block and every row, with
`C₀.card + C₁.card ≤ (∑ i ∈ I, (block i).card) + L.card + unsplit.card`
and hence `2 * min C₀.card C₁.card ≤ (∑ i ∈ I, (block i).card) + L.card + unsplit.card`. -/
theorem twoClassCover_bound
    (I : Finset ι) (block : ι → Finset Col)
    (L : Finset Col) (hL : L ⊆ I.biUnion block)
    (rows : Finset (Finset Col))
    (hrows_ne : ∀ r ∈ rows, r.Nonempty)
    (hrows_sub : ∀ r ∈ rows, r ⊆ I.biUnion block)
    (col : Col → Bool)
    (hboth : ∀ i ∈ I, (∃ e ∈ block i, col e = false) ∧ (∃ e ∈ block i, col e = true)) :
    let unsplit := rows.filter fun r =>
      Disjoint r L ∧ ((∀ e ∈ r, col e = false) ∨ (∀ e ∈ r, col e = true))
    ∃ C₀ C₁ : Finset Col,
      L ⊆ C₀ ∧ L ⊆ C₁ ∧
      (∀ i ∈ I, (∃ e ∈ C₀, e ∈ block i) ∧ (∃ e ∈ C₁, e ∈ block i)) ∧
      (∀ r ∈ rows, (∃ e ∈ C₀, e ∈ r) ∧ (∃ e ∈ C₁, e ∈ r)) ∧
      C₀.card + C₁.card ≤ (∑ i ∈ I, (block i).card) + L.card + unsplit.card ∧
      2 * min C₀.card C₁.card ≤ (∑ i ∈ I, (block i).card) + L.card + unsplit.card := by
  intro unsplit
  let U : Finset Col := I.biUnion block
  let U₀ : Finset Col := U.filter fun e => col e = false
  let U₁ : Finset Col := U.filter fun e => col e = true
  let R₀ : Finset (Finset Col) := rows.filter fun r => Disjoint r L ∧ ∀ e ∈ r, col e = false
  let R₁ : Finset (Finset Col) := rows.filter fun r => Disjoint r L ∧ ∀ e ∈ r, col e = true
  let Rep₀ : Finset Col := R₁.attach.image fun r =>
    Classical.choose (hrows_ne r.1 (Finset.mem_filter.mp r.2).1)
  let Rep₁ : Finset Col := R₀.attach.image fun r =>
    Classical.choose (hrows_ne r.1 (Finset.mem_filter.mp r.2).1)
  let C₀ : Finset Col := L ∪ (U₀ \ L) ∪ Rep₀
  let C₁ : Finset Col := L ∪ (U₁ \ L) ∪ Rep₁
  have hmem_C₀_of_U₀ : ∀ e ∈ U₀, e ∈ C₀ := fun e he => by
    by_cases h : e ∈ L
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, h⟩))
  have hmem_C₁_of_U₁ : ∀ e ∈ U₁, e ∈ C₁ := fun e he => by
    by_cases h : e ∈ L
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, h⟩))
  have hL0 : L ⊆ C₀ := Finset.subset_union_left.trans Finset.subset_union_left
  have hL1 : L ⊆ C₁ := Finset.subset_union_left.trans Finset.subset_union_left
  have hblk : ∀ i ∈ I, (∃ e ∈ C₀, e ∈ block i) ∧ (∃ e ∈ C₁, e ∈ block i) := by
    intro i hi
    obtain ⟨⟨e₀, he₀, hc₀⟩, ⟨e₁, he₁, hc₁⟩⟩ := hboth i hi
    refine ⟨⟨e₀, hmem_C₀_of_U₀ e₀ (Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i, hi, he₀⟩, hc₀⟩), he₀⟩,
      ⟨e₁, hmem_C₁_of_U₁ e₁ (Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i, hi, he₁⟩, hc₁⟩), he₁⟩⟩
  have hrow : ∀ r ∈ rows, (∃ e ∈ C₀, e ∈ r) ∧ (∃ e ∈ C₁, e ∈ r) := by
    intro r hr
    by_cases hdisj : Disjoint r L
    · constructor
      · by_cases hall : ∀ e ∈ r, col e = true
        · have hr1 : r ∈ R₁ := Finset.mem_filter.mpr ⟨hr, hdisj, hall⟩
          let e := Classical.choose (hrows_ne r hr)
          have her : e ∈ r := Classical.choose_spec (hrows_ne r hr)
          refine ⟨e, Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨⟨r, hr1⟩, Finset.mem_attach _ _, rfl⟩), her⟩
        · push Not at hall
          obtain ⟨e, her, hne⟩ := hall
          have hcf : col e = false := by cases h : col e <;> simp_all
          exact ⟨e, hmem_C₀_of_U₀ e (Finset.mem_filter.mpr ⟨hrows_sub r hr her, hcf⟩), her⟩
      · by_cases hall : ∀ e ∈ r, col e = false
        · have hr0 : r ∈ R₀ := Finset.mem_filter.mpr ⟨hr, hdisj, hall⟩
          let e := Classical.choose (hrows_ne r hr)
          have her : e ∈ r := Classical.choose_spec (hrows_ne r hr)
          refine ⟨e, Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨⟨r, hr0⟩, Finset.mem_attach _ _, rfl⟩), her⟩
        · push Not at hall
          obtain ⟨e, her, hne⟩ := hall
          have hct : col e = true := by cases h : col e <;> simp_all
          exact ⟨e, hmem_C₁_of_U₁ e (Finset.mem_filter.mpr ⟨hrows_sub r hr her, hct⟩), her⟩
    · obtain ⟨e, her, heL⟩ := Finset.not_disjoint_iff.mp hdisj
      exact ⟨⟨e, hL0 heL, her⟩, ⟨e, hL1 heL, her⟩⟩
  have hU_split : (U₀ \ L).card + (U₁ \ L).card = (U \ L).card := by
    have hdisjU : Disjoint (U₀ \ L) (U₁ \ L) := Finset.disjoint_left.mpr fun e h0 h1 => by
      have hf := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h0).1).2
      have ht := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
      rw [hf] at ht; exact Bool.noConfusion ht
    have hunionU : (U₀ \ L) ∪ (U₁ \ L) = U \ L := by
      ext e
      simp only [Finset.mem_union, Finset.mem_sdiff, U₀, U₁, Finset.mem_filter]
      cases col e <;> simp
    rw [← Finset.card_union_of_disjoint hdisjU, hunionU]
  have hR_split : R₀.card + R₁.card = unsplit.card := by
    have hdisjR : Disjoint R₀ R₁ := Finset.disjoint_left.mpr fun r h0 h1 => by
      obtain ⟨hr, _, hall0⟩ := Finset.mem_filter.mp h0
      obtain ⟨_, _, hall1⟩ := Finset.mem_filter.mp h1
      obtain ⟨e, her⟩ := hrows_ne r hr
      have hcf := hall0 e her
      have hct := hall1 e her
      rw [hcf] at hct; exact Bool.noConfusion hct
    have hunionR : R₀ ∪ R₁ = unsplit := by
      ext r
      simp only [Finset.mem_union, R₀, R₁, unsplit, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisjR, hunionR]
  have hRep0 : Rep₀.card ≤ R₁.card := by
    calc Rep₀.card ≤ R₁.attach.card := Finset.card_image_le
      _ = R₁.card := Finset.card_attach
  have hRep1 : Rep₁.card ≤ R₀.card := by
    calc Rep₁.card ≤ R₀.attach.card := Finset.card_image_le
      _ = R₀.card := Finset.card_attach
  have hC0_le : C₀.card ≤ L.card + (U₀ \ L).card + R₁.card := by
    calc C₀.card ≤ (L ∪ (U₀ \ L)).card + Rep₀.card := Finset.card_union_le _ _
      _ ≤ (L.card + (U₀ \ L).card) + R₁.card := add_le_add (Finset.card_union_le _ _) hRep0
  have hC1_le : C₁.card ≤ L.card + (U₁ \ L).card + R₀.card := by
    calc C₁.card ≤ (L ∪ (U₁ \ L)).card + Rep₁.card := Finset.card_union_le _ _
      _ ≤ (L.card + (U₁ \ L).card) + R₀.card := add_le_add (Finset.card_union_le _ _) hRep1
  have hUL : (U \ L).card + L.card = U.card := Finset.card_sdiff_add_card_eq_card hL
  have hU_le : U.card ≤ ∑ i ∈ I, (block i).card := Finset.card_biUnion_le
  have hsum_le : C₀.card + C₁.card ≤ (∑ i ∈ I, (block i).card) + L.card + unsplit.card := by
    omega
  exact ⟨C₀, C₁, hL0, hL1, hblk, hrow, hsum_le, by omega⟩

/-- Consecutive adjacency predicate on a list of vertices in a simple graph. -/
private def IsAdjList {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => G.Adj a b ∧ IsAdjList G (b :: rest)

/-- Extract a simple path from `a` to any `w ∈ xs` along a nodup adjacent list `a :: xs`. -/
private lemma walk_of_adjList {V : Type*} (G : SimpleGraph V) :
    ∀ (a : V) (xs : List V),
      IsAdjList G (a :: xs) → (a :: xs).Nodup → ∀ w ∈ xs,
      ∃ p : G.Walk a w,
        p.support.Nodup ∧
        (∀ x ∈ p.support, x ∈ a :: xs) ∧
        (∀ b rest, xs = b :: rest → w ≠ b → s(a, w) ∉ p.edges) := by
  intro a xs
  induction xs generalizing a with
  | nil => intro _ _ _ hw; simp at hw
  | cons b rest ih =>
    intro hadj hnod w hw
    obtain ⟨hab, hrest⟩ := hadj
    have hnod_tail : (b :: rest).Nodup := (List.nodup_cons.mp hnod).2
    have ha_not : a ∉ b :: rest := (List.nodup_cons.mp hnod).1
    rcases List.mem_cons.mp hw with rfl | hwr
    · refine ⟨SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil, ?_, ?_, ?_⟩
      · simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, G.ne_of_adj hab]
      · intro x hx
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp
      · intro b' rest' heq hne
        exact (hne (List.cons.inj heq).1).elim
    · obtain ⟨q, hq_nod, hq_mem, _⟩ := ih b hrest hnod_tail w hwr
      let p : G.Walk a w := SimpleGraph.Walk.cons hab q
      have ha_not_q : a ∉ q.support := fun hmem => ha_not (hq_mem a hmem)
      have hp_nod : p.support.Nodup := by
        rw [SimpleGraph.Walk.support_cons]
        exact List.nodup_cons.mpr ⟨ha_not_q, hq_nod⟩
      have hp_mem : ∀ x ∈ p.support, x ∈ a :: b :: rest := fun x hx => by
        rw [SimpleGraph.Walk.support_cons] at hx
        rcases List.mem_cons.mp hx with rfl | hxq
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (hq_mem x hxq)
      have hno_edge : ∀ b' rest', b :: rest = b' :: rest' → w ≠ b' → s(a, w) ∉ p.edges := by
        intro b' rest' heq hne hmem
        have hb_eq : b = b' := (List.cons.inj heq).1
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with hhead | htail
        · rw [Sym2.eq_iff] at hhead
          rcases hhead with ⟨_, hwb⟩ | ⟨haw, _⟩
          · exact hne (hwb.trans hb_eq)
          · exact G.ne_of_adj hab haw
        · have ha_in : a ∈ q.support :=
            SimpleGraph.Walk.fst_mem_support_of_mem_edges q htail
          exact ha_not_q ha_in
      exact ⟨p, hp_nod, hp_mem, hno_edge⟩

/-- A walk with nodup support has nodup edges. -/
private lemma edges_nodup_of_support_nodup {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.support.Nodup → p.edges.Nodup
  | _, _, SimpleGraph.Walk.nil, _ => List.nodup_nil
  | u, _, SimpleGraph.Walk.cons hab q, hnod => by
    rw [SimpleGraph.Walk.support_cons] at hnod
    obtain ⟨hu_not, hq_nod⟩ := List.nodup_cons.mp hnod
    rw [SimpleGraph.Walk.edges_cons]
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, edges_nodup_of_support_nodup q hq_nod⟩
    exact hu_not (SimpleGraph.Walk.fst_mem_support_of_mem_edges q hmem)

/-- Every nonempty finite subset of an acyclic graph contains a vertex with at most one neighbor
in the subset. -/
private lemma exists_deg_le_one_of_isAcyclic {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hacyc : G.IsAcyclic) (S : Finset V) (hSne : S.Nonempty) :
    ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 1 := by
  let Valid (l : List V) : Prop :=
    l ≠ [] ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧ IsAdjList G l
  have hlen_le : ∀ l : List V, Valid l → l.length ≤ S.card := fun l ⟨_, hnod, hsub, _⟩ => by
    have hto : l.toFinset ⊆ S := fun x hx => hsub x (List.mem_toFinset.mp hx)
    calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnod).symm
      _ ≤ S.card := Finset.card_le_card hto
  obtain ⟨x₀, hx₀⟩ := hSne
  have h1 : ∃ l : List V, Valid l ∧ l.length = 1 :=
    ⟨[x₀], ⟨List.cons_ne_nil _ _, List.nodup_singleton x₀,
      fun x hx => (List.mem_singleton.mp hx) ▸ hx₀, trivial⟩, rfl⟩
  let P : ℕ → Prop := fun k => ∃ l : List V, Valid l ∧ l.length = k
  let m : ℕ := Nat.findGreatest P S.card
  have hm_ge1 : 1 ≤ m := Nat.le_findGreatest (Finset.card_pos.mpr ⟨x₀, hx₀⟩) h1
  have hm_P : P m := Nat.findGreatest_spec (m := 1) (Finset.card_pos.mpr ⟨x₀, hx₀⟩) h1
  obtain ⟨l, hval, hlen⟩ := hm_P
  cases l with
  | nil => exact (hval.1 rfl).elim
  | cons v tail =>
    have hvS : v ∈ S := hval.2.2.1 v List.mem_cons_self
    refine ⟨v, hvS, ?_⟩
    by_contra hgt
    have hge2 : 2 ≤ (S.filter (G.Adj v)).card := by omega
    obtain ⟨w₁, hw1, w₂, hw2, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.filter (G.Adj v)).card)
    have hmem_l : ∀ w ∈ S, G.Adj v w → w ∈ v :: tail := by
      intro w hwS hvw
      by_contra hwn
      have hval' : Valid (w :: v :: tail) :=
        ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hwn, hval.2.1⟩,
         fun x hx => by rcases List.mem_cons.mp hx with rfl | hxt; exact hwS; exact hval.2.2.1 x hxt,
         ⟨hvw.symm, hval.2.2.2⟩⟩
      have hle' : (w :: v :: tail).length ≤ S.card := hlen_le _ hval'
      have hP' : P (m + 1) := ⟨w :: v :: tail, hval', by simp [← hlen]⟩
      have hle_m : m + 1 ≤ m := Nat.le_findGreatest (by simpa [← hlen] using hle') hP'
      omega
    obtain ⟨hw1S, hvw1⟩ := Finset.mem_filter.mp hw1
    obtain ⟨hw2S, hvw2⟩ := Finset.mem_filter.mp hw2
    have hw1_t : w₁ ∈ tail := (List.mem_cons.mp (hmem_l w₁ hw1S hvw1)).resolve_left (G.ne_of_adj hvw1).symm
    have hw2_t : w₂ ∈ tail := (List.mem_cons.mp (hmem_l w₂ hw2S hvw2)).resolve_left (G.ne_of_adj hvw2).symm
    cases tail with
    | nil => simp at hw1_t
    | cons u rest =>
      have hex_w : ∃ w ∈ u :: rest, G.Adj v w ∧ w ≠ u := by
        by_cases h1u : w₁ = u
        · exact ⟨w₂, hw2_t, hvw2, fun h2u => hw12 (h1u.trans h2u.symm)⟩
        · exact ⟨w₁, hw1_t, hvw1, h1u⟩
      obtain ⟨w, hw_mem, hvw, hwu⟩ := hex_w
      obtain ⟨p, hp_nod, _, hp_noedge⟩ :=
        walk_of_adjList G v (u :: rest) hval.2.2.2 hval.2.1 w hw_mem
      have hne_edge : s(v, w) ∉ p.edges := hp_noedge u rest rfl hwu
      let q : G.Walk w v := p.reverse
      have hq_nod : q.support.Nodup := by
        rw [SimpleGraph.Walk.support_reverse]
        exact List.nodup_reverse.mpr hp_nod
      have hne_q : s(v, w) ∉ q.edges := by
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
        exact hne_edge
      have hcyc : (SimpleGraph.Walk.cons hvw q).IsCycle :=
        ⟨⟨⟨List.nodup_cons.mpr ⟨hne_q, edges_nodup_of_support_nodup q hq_nod⟩⟩,
          fun h => by cases h⟩, hq_nod⟩
      exact hacyc (SimpleGraph.Walk.cons hvw q) hcyc

/-- **Forest Matching Two-Color Splitting Lemma:**
On any finite acyclic graph `T` on vertex type `ι` whose vertices carry pairwise disjoint
3-element blocks `block i`, if each edge `T.Adj i j` carries a symmetric partial-matching
constraint `Req i j` of size `≤ 2` between `block i` and `block j`, then there exists a
two-coloring `col : Col → Bool` using both colors on every block and assigning opposite colors
to every prescribed pair. -/
theorem forest_matching_twoColor_split
    [Fintype ι]
    (block : ι → Finset Col)
    (hcard : ∀ i : ι, (block i).card = 3)
    (hdisj : Pairwise fun i j : ι => Disjoint (block i) (block j))
    (T : SimpleGraph ι) (hacyc : T.IsAcyclic)
    (Req : ι → ι → Col → Col → Prop)
    (hmem : ∀ i j a b, T.Adj i j → Req i j a b → a ∈ block i ∧ b ∈ block j)
    (hsym : ∀ i j a b, T.Adj i j → Req i j a b → Req j i b a)
    (hright : ∀ i j a₁ a₂ b, T.Adj i j → Req i j a₁ b → Req i j a₂ b → a₁ = a₂)
    (hsize : ∀ i j, T.Adj i j →
      ((block i ×ˢ block j).filter fun p : Col × Col => Req i j p.1 p.2).card ≤ 2) :
    ∃ col : Col → Bool,
      (∀ i : ι, (∃ e ∈ block i, col e = false) ∧ (∃ e ∈ block i, col e = true)) ∧
      (∀ i j a b, T.Adj i j → Req i j a b → col a ≠ col b) := by
  have hsub : ∀ (n : ℕ) (S : Finset ι), S.card = n →
      ∃ col : Col → Bool,
        (∀ i ∈ S, (∃ e ∈ block i, col e = false) ∧ (∃ e ∈ block i, col e = true)) ∧
        (∀ i ∈ S, ∀ j ∈ S, ∀ a b, T.Adj i j → Req i j a b → col a ≠ col b) := by
    intro n
    induction n with
    | zero =>
      intro S hSc
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hSc
      subst hS0
      exact ⟨fun _ => false, by simp, by simp⟩
    | succ n ih =>
      intro S hSc
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvS, hdeg⟩ := exists_deg_le_one_of_isAcyclic T hacyc S hSne
      let S' : Finset ι := S.erase v
      have hS'_card : S'.card = n := by
        rw [Finset.card_erase_of_mem hvS, hSc]; rfl
      obtain ⟨col, hcol_both, hcol_sep⟩ := ih S' hS'_card
      let Nv : Finset ι := S'.filter (T.Adj v)
      have hNv_le : Nv.card ≤ 1 := by
        refine (Finset.card_le_card ?_).trans hdeg
        exact Finset.filter_subset_filter _ (Finset.erase_subset v S)
      by_cases hNv0 : Nv = ∅
      · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by rw [hcard v]; omega : 0 < (block v).card)
        obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem he₀, hcard v]; omega : 0 < ((block v).erase e₀).card)
        obtain ⟨he10, he1v⟩ := Finset.mem_erase.mp he₁
        let col' : Col → Bool := fun e =>
          if e = e₀ then false else if e ∈ block v then true else col e
        have hcol'_out : ∀ i ∈ S', ∀ e ∈ block i, col' e = col e := by
          intro i hi e hei
          have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
          have henotv : e ∉ block v := Finset.disjoint_left.mp (hdisj hiv) hei
          have hene0 : e ≠ e₀ := fun h => henotv (h ▸ he₀)
          simp [col', hene0, henotv]
        refine ⟨col', ?_, ?_⟩
        · intro i hi
          by_cases hiv : i = v
          · subst hiv
            exact ⟨⟨e₀, he₀, by simp [col']⟩, ⟨e₁, he1v, by simp [col', he10, he1v]⟩⟩
          · have hi' : i ∈ S' := Finset.mem_erase.mpr ⟨hiv, hi⟩
            obtain ⟨⟨a, ha, hca⟩, ⟨b, hb, hcb⟩⟩ := hcol_both i hi'
            exact ⟨⟨a, ha, (hcol'_out i hi' a ha).trans hca⟩,
              ⟨b, hb, (hcol'_out i hi' b hb).trans hcb⟩⟩
        · intro i hi j hj a b hadj hreq
          have hiv : i ≠ v := by
            intro h; subst h
            have hjv : j ≠ i := (T.ne_of_adj hadj).symm
            have hjNv : j ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjv, hj⟩, hadj⟩
            rw [hNv0] at hjNv; exact Finset.notMem_empty j hjNv
          have hjv : j ≠ v := by
            intro h; subst h
            have hiv' : i ≠ j := T.ne_of_adj hadj
            have hiNv : i ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hiv', hi⟩, hadj.symm⟩
            rw [hNv0] at hiNv; exact Finset.notMem_empty i hiNv
          have hi' : i ∈ S' := Finset.mem_erase.mpr ⟨hiv, hi⟩
          have hj' : j ∈ S' := Finset.mem_erase.mpr ⟨hjv, hj⟩
          obtain ⟨ha, hb⟩ := hmem i j a b hadj hreq
          rw [hcol'_out i hi' a ha, hcol'_out j hj' b hb]
          exact hcol_sep i hi' j hj' a b hadj hreq
      · have hNv1 : Nv.card = 1 := by
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hNv0); omega
        obtain ⟨u, hNv_eq⟩ := Finset.card_eq_one.mp hNv1
        have huNv : u ∈ Nv := hNv_eq ▸ Finset.mem_singleton_self u
        obtain ⟨huS', hvu⟩ := Finset.mem_filter.mp huNv
        have huv : T.Adj u v := hvu.symm
        have huv_ne : u ≠ v := T.ne_of_adj huv
        let P : Finset (Col × Col) := (block u ×ˢ block v).filter fun p => Req u v p.1 p.2
        have hP_le : P.card ≤ 2 := hsize u v huv
        let presc : Finset Col := P.image Prod.snd
        have hpresc_sub : presc ⊆ block v := fun b hb => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        have hpresc_le : presc.card ≤ 2 := Finset.card_image_le.trans hP_le
        have hrem_ne : (block v \ presc).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset hpresc_sub, hcard v]; omega)
        obtain ⟨b₀, hb₀⟩ := hrem_ne
        obtain ⟨hb₀v, hb₀n⟩ := Finset.mem_sdiff.mp hb₀
        let wantCol : Col → Bool := fun b =>
          if h : ∃ a ∈ block u, Req u v a b then !col (Classical.choose h) else false
        have hwant_eq : ∀ a b, Req u v a b → wantCol b = !col a := by
          intro a b hreq
          have ha : a ∈ block u := (hmem u v a b huv hreq).1
          have hex : ∃ a' ∈ block u, Req u v a' b := ⟨a, ha, hreq⟩
          have hspec := Classical.choose_spec hex
          have heq : Classical.choose hex = a := hright u v _ a b huv hspec.2 hreq
          simp only [wantCol, hex, ↓reduceDIte, heq]
        by_cases hpresc0 : presc = ∅
        · obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hb₀v, hcard v]; omega : 0 < ((block v).erase b₀).card)
          obtain ⟨he10, he1v⟩ := Finset.mem_erase.mp he₁
          let col' : Col → Bool := fun e =>
            if e = b₀ then false else if e ∈ block v then true else col e
          have hcol'_out : ∀ i ∈ S', ∀ e ∈ block i, col' e = col e := by
            intro i hi e hei
            have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
            have henotv : e ∉ block v := Finset.disjoint_left.mp (hdisj hiv) hei
            have hene0 : e ≠ b₀ := fun h => henotv (h ▸ hb₀v)
            simp [col', hene0, henotv]
          have hno_req_uv : ∀ a b, ¬ Req u v a b := by
            intro a b hreq
            obtain ⟨ha, hb⟩ := hmem u v a b huv hreq
            have hb_in : b ∈ presc := Finset.mem_image.mpr
              ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hreq⟩, rfl⟩
            rw [hpresc0] at hb_in; exact Finset.notMem_empty b hb_in
          refine ⟨col', ?_, ?_⟩
          · intro i hi
            by_cases hiv : i = v
            · subst hiv
              exact ⟨⟨b₀, hb₀v, by simp [col']⟩, ⟨e₁, he1v, by simp [col', he10, he1v]⟩⟩
            · have hi' : i ∈ S' := Finset.mem_erase.mpr ⟨hiv, hi⟩
              obtain ⟨⟨a, ha, hca⟩, ⟨b, hb, hcb⟩⟩ := hcol_both i hi'
              exact ⟨⟨a, ha, (hcol'_out i hi' a ha).trans hca⟩,
                ⟨b, hb, (hcol'_out i hi' b hb).trans hcb⟩⟩
          · intro i hi j hj a b hadj hreq
            by_cases hiv : i = v
            · subst hiv
              have hju : j = u := by
                have hjNv : j ∈ Nv := Finset.mem_filter.mpr
                  ⟨Finset.mem_erase.mpr ⟨(T.ne_of_adj hadj).symm, hj⟩, hadj⟩
                rw [hNv_eq, Finset.mem_singleton] at hjNv; exact hjNv
              subst hju
              exact (hno_req_uv b a (hsym i j a b hadj hreq)).elim
            · by_cases hjv : j = v
              · subst hjv
                have hiu : i = u := by
                  have hiNv : i ∈ Nv := Finset.mem_filter.mpr
                    ⟨Finset.mem_erase.mpr ⟨T.ne_of_adj hadj, hi⟩, hadj.symm⟩
                  rw [hNv_eq, Finset.mem_singleton] at hiNv; exact hiNv
                subst hiu
                exact (hno_req_uv a b hreq).elim
              · have hi' : i ∈ S' := Finset.mem_erase.mpr ⟨hiv, hi⟩
                have hj' : j ∈ S' := Finset.mem_erase.mpr ⟨hjv, hj⟩
                obtain ⟨ha, hb⟩ := hmem i j a b hadj hreq
                rw [hcol'_out i hi' a ha, hcol'_out j hj' b hb]
                exact hcol_sep i hi' j hj' a b hadj hreq
        · obtain ⟨b₁, hb₁⟩ := Finset.nonempty_iff_ne_empty.mpr hpresc0
          let fillCol : Bool := !wantCol b₁
          let col' : Col → Bool := fun e =>
            if e ∈ presc then wantCol e else if e ∈ block v then fillCol else col e
          have hcol'_out : ∀ i ∈ S', ∀ e ∈ block i, col' e = col e := by
            intro i hi e hei
            have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
            have henotv : e ∉ block v := Finset.disjoint_left.mp (hdisj hiv) hei
            have henotp : e ∉ presc := fun h => henotv (hpresc_sub h)
            simp [col', henotp, henotv]
          have hsep_uv : ∀ a b, Req u v a b → col' a ≠ col' b := by
            intro a b hreq
            obtain ⟨ha, hb⟩ := hmem u v a b huv hreq
            have hb_p : b ∈ presc := Finset.mem_image.mpr
              ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hreq⟩, rfl⟩
            rw [hcol'_out u huS' a ha]
            simp only [col', hb_p, ↓reduceIte, hwant_eq a b hreq]
            cases col a <;> decide
          refine ⟨col', ?_, ?_⟩
          · intro i hi
            by_cases hiv : i = v
            · subst hiv
              have hc1 : col' b₁ = wantCol b₁ := by simp [col', hb₁]
              have hc0 : col' b₀ = !wantCol b₁ := by simp [col', hb₀n, hb₀v, fillCol]
              cases hw : wantCol b₁
              · exact ⟨⟨b₁, hpresc_sub hb₁, hc1.trans hw⟩,
                  ⟨b₀, hb₀v, hc0.trans (by simp [hw])⟩⟩
              · exact ⟨⟨b₀, hb₀v, hc0.trans (by simp [hw])⟩,
                  ⟨b₁, hpresc_sub hb₁, hc1.trans hw⟩⟩
            · have hi' : i ∈ S' := Finset.mem_erase.mpr ⟨hiv, hi⟩
              obtain ⟨⟨a, ha, hca⟩, ⟨b, hb, hcb⟩⟩ := hcol_both i hi'
              exact ⟨⟨a, ha, (hcol'_out i hi' a ha).trans hca⟩,
                ⟨b, hb, (hcol'_out i hi' b hb).trans hcb⟩⟩
          · intro i hi j hj a b hadj hreq
            by_cases hiv : i = v
            · subst hiv
              have hju : j = u := by
                have hjNv : j ∈ Nv := Finset.mem_filter.mpr
                  ⟨Finset.mem_erase.mpr ⟨(T.ne_of_adj hadj).symm, hj⟩, hadj⟩
                rw [hNv_eq, Finset.mem_singleton] at hjNv; exact hjNv
              subst hju
              exact (hsep_uv b a (hsym i j a b hadj hreq)).symm
            · by_cases hjv : j = v
              · subst hjv
                have hiu : i = u := by
                  have hiNv : i ∈ Nv := Finset.mem_filter.mpr
                    ⟨Finset.mem_erase.mpr ⟨T.ne_of_adj hadj, hi⟩, hadj.symm⟩
                  rw [hNv_eq, Finset.mem_singleton] at hiNv; exact hiNv
                subst hiu
                exact hsep_uv a b hreq
              · have hi' : i ∈ S' := Finset.mem_erase.mpr ⟨hiv, hi⟩
                have hj' : j ∈ S' := Finset.mem_erase.mpr ⟨hjv, hj⟩
                obtain ⟨ha, hb⟩ := hmem i j a b hadj hreq
                rw [hcol'_out i hi' a ha, hcol'_out j hj' b hb]
                exact hcol_sep i hi' j hj' a b hadj hreq
  obtain ⟨col, hboth, hsep⟩ := hsub (Fintype.card ι) Finset.univ rfl
  exact ⟨col, fun i => hboth i (Finset.mem_univ i),
    fun i j a b hadj hreq => hsep i (Finset.mem_univ i) j (Finset.mem_univ j) a b hadj hreq⟩

end TwoColorBlockCover

/-! ## Section 2: Paired Bipartite Matchings with Duplicable Edges & Subcubic Free-Edge Credit -/

section PairedBipartiteMatchings

variable {E L R : Type*} [Fintype E] [DecidableEq E] [DecidableEq L] [DecidableEq R]

/-- A subset of bipartite edges `M` is a matching if both endpoint projections are injective on `M`. -/
def IsBipMatching (left : E → L) (right : E → R) (M : Finset E) : Prop :=
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, left e₁ = left e₂ → e₁ = e₂) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, right e₁ = right e₂ → e₁ = e₂)

/-- A pair of matchings `(M₁, M₂)` sharing only duplicable (`free`) edges. -/
def IsPairedMatching (left : E → L) (right : E → R) (free M₁ M₂ : Finset E) : Prop :=
  IsBipMatching left right M₁ ∧ IsBipMatching left right M₂ ∧ M₁ ∩ M₂ ⊆ free

/-- Lexicographic optimality for paired matchings: maximize `|M₁| + |M₂|`, breaking ties by
maximizing `|M₁ ∩ free| + |M₂ ∩ free|`. -/
def IsOptPairedMatching (left : E → L) (right : E → R) (free M₁ M₂ : Finset E) : Prop :=
  IsPairedMatching left right free M₁ M₂ ∧
  (∀ N₁ N₂ : Finset E, IsPairedMatching left right free N₁ N₂ →
    N₁.card + N₂.card ≤ M₁.card + M₂.card) ∧
  (∀ N₁ N₂ : Finset E, IsPairedMatching left right free N₁ N₂ →
    N₁.card + N₂.card = M₁.card + M₂.card →
    (N₁ ∩ free).card + (N₂ ∩ free).card ≤ (M₁ ∩ free).card + (M₂ ∩ free).card)

omit [Fintype E] [DecidableEq E] [DecidableEq L] [DecidableEq R] in
lemma isBipMatching_empty (left : E → L) (right : E → R) :
    IsBipMatching left right (∅ : Finset E) :=
  ⟨fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩

omit [Fintype E] [DecidableEq L] [DecidableEq R] in
lemma isPairedMatching_empty (left : E → L) (right : E → R) (free : Finset E) :
    IsPairedMatching left right free ∅ ∅ :=
  ⟨isBipMatching_empty left right, isBipMatching_empty left right, by simp⟩

omit [DecidableEq L] [DecidableEq R] in
/-- Existence of a lexicographically optimal paired matching on any finite bipartite edge type. -/
theorem exists_opt_pairedMatching (left : E → L) (right : E → R) (free : Finset E) :
    ∃ M₁ M₂ : Finset E, IsOptPairedMatching left right free M₁ M₂ := by
  let Valid : Finset (Finset E × Finset E) :=
    Finset.univ.filter fun p => IsPairedMatching left right free p.1 p.2
  have hne : Valid.Nonempty :=
    ⟨(∅, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPairedMatching_empty left right free⟩⟩
  let maxSum : ℕ := Valid.sup fun p => p.1.card + p.2.card
  obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.exists_mem_eq_sup Valid hne (fun p => p.1.card + p.2.card)
  let Top : Finset (Finset E × Finset E) :=
    Valid.filter fun p => p.1.card + p.2.card = maxSum
  have hTop_ne : Top.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, hp₀_eq.symm⟩⟩
  obtain ⟨p, hp, hmax2⟩ :=
    Finset.exists_max_image Top (fun q => (q.1 ∩ free).card + (q.2 ∩ free).card) hTop_ne
  obtain ⟨hpV, hp_sum⟩ := Finset.mem_filter.mp hp
  refine ⟨p.1, p.2, (Finset.mem_filter.mp hpV).2, ?_, ?_⟩
  · intro N₁ N₂ hN
    rw [hp_sum]
    exact Finset.le_sup (f := fun q : Finset E × Finset E => q.1.card + q.2.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (N₁, N₂), hN⟩)
  · intro N₁ N₂ hN hsum
    exact hmax2 (N₁, N₂) (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ (N₁, N₂), hN⟩, hsum.trans hp_sum⟩)

/-- Opposite-link vertex cover bound from König duality for any optimal paired matching:
deleting the non-duplicable edges of `M₁` leaves a reduced link covered by `M₂.card` vertices. -/
theorem pairedMatching_reduced_cover_of_opt (left : E → L) (right : E → R) (free : Finset E)
    {M₁ M₂ : Finset E} (hopt : IsOptPairedMatching left right free M₁ M₂) :
    ∃ (CL₁ : Finset L) (CR₁ : Finset R),
      CL₁.card + CR₁.card = M₂.card ∧
      (∀ e : E, e ∉ M₁ \ free → left e ∈ CL₁ ∨ right e ∈ CR₁) := by
  let B₁ := {e : E // e ∉ M₁ \ free}
  obtain ⟨N₂sub, CL₁, CR₁, hlinj, hrinj, hcov, hcard⟩ :=
    konig_bipartite_matching_of_matroid_intersection
      (left := fun e : B₁ => left e.1)
      (right := fun e : B₁ => right e.1)
  let N₂ : Finset E := N₂sub.image Subtype.val
  have hN₂_card : N₂.card = N₂sub.card :=
    Finset.card_image_of_injective N₂sub Subtype.val_injective
  have hN₂_match : IsBipMatching left right N₂ := by
    refine ⟨fun e₁ h1 e₂ h2 hl => ?_, fun e₁ h1 e₂ h2 hr => ?_⟩
    · obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨s₂, hs2, rfl⟩ := Finset.mem_image.mp h2
      exact congrArg Subtype.val (hlinj s₁ hs1 s₂ hs2 hl)
    · obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨s₂, hs2, rfl⟩ := Finset.mem_image.mp h2
      exact congrArg Subtype.val (hrinj s₁ hs1 s₂ hs2 hr)
  have hN₂_inter : M₁ ∩ N₂ ⊆ free := by
    intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_inter.mp he
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he2
    by_contra hnf
    exact s.2 (Finset.mem_sdiff.mpr ⟨he1, hnf⟩)
  have hle : N₂.card ≤ M₂.card := by
    have h1 := hopt.2.1 M₁ N₂ ⟨hopt.1.1, hN₂_match, hN₂_inter⟩
    omega
  -- Weak duality: `(CL₁, CR₁)` covers every edge of `M₂`, so `M₂.card ≤ CL₁.card + CR₁.card`.
  have hge : M₂.card ≤ CL₁.card + CR₁.card := by
    let M₂L := M₂.filter fun e => left e ∈ CL₁
    let M₂R := M₂.filter fun e => left e ∉ CL₁
    have hM₂_split : M₂L.card + M₂R.card = M₂.card :=
      Finset.card_filter_add_card_filter_not (s := M₂) (p := fun e => left e ∈ CL₁)
    have hL_le : M₂L.card ≤ CL₁.card := by
      have hinjL : Set.InjOn left M₂L := fun e₁ h1 e₂ h2 hl =>
        hopt.1.2.1.1 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hl
      calc M₂L.card = (M₂L.image left).card := (Finset.card_image_of_injOn hinjL).symm
        _ ≤ CL₁.card := Finset.card_le_card fun x hx => by
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp he).2
    have hR_le : M₂R.card ≤ CR₁.card := by
      have hinjR : Set.InjOn right M₂R := fun e₁ h1 e₂ h2 hr =>
        hopt.1.2.1.2 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hr
      calc M₂R.card = (M₂R.image right).card := (Finset.card_image_of_injOn hinjR).symm
        _ ≤ CR₁.card := Finset.card_le_card fun y hy => by
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
            obtain ⟨heM2, hnotL⟩ := Finset.mem_filter.mp he
            have heB1 : e ∉ M₁ \ free := fun hmem => by
              obtain ⟨heM1, hnf⟩ := Finset.mem_sdiff.mp hmem
              exact hnf (hopt.1.2.2 (Finset.mem_inter.mpr ⟨heM1, heM2⟩))
            exact (hcov ⟨e, heB1⟩).resolve_left hnotL
    omega
  refine ⟨CL₁, CR₁, by omega, fun e he => hcov ⟨e, he⟩⟩

/-- **Paired Bipartite Matching Duality:**
On any finite bipartite edge type `E` with endpoint maps `left, right` and duplicable edge subset
`free`, there exist lexicographically optimal matchings `(M₁, M₂)` sharing only edges in `free`,
together with reduced-link vertex covers `(CL₁, CR₁)` of size `|M₂|` covering `E \ (M₁ \ free)`
and `(CL₂, CR₂)` of size `|M₁|` covering `E \ (M₂ \ free)`. -/
theorem pairedMatching_duality (left : E → L) (right : E → R) (free : Finset E) :
    ∃ (M₁ M₂ : Finset E) (CL₁ CL₂ : Finset L) (CR₁ CR₂ : Finset R),
      IsOptPairedMatching left right free M₁ M₂ ∧
      CL₁.card + CR₁.card = M₂.card ∧
      (∀ e : E, e ∉ M₁ \ free → left e ∈ CL₁ ∨ right e ∈ CR₁) ∧
      CL₂.card + CR₂.card = M₁.card ∧
      (∀ e : E, e ∉ M₂ \ free → left e ∈ CL₂ ∨ right e ∈ CR₂) := by
  obtain ⟨M₁, M₂, hopt⟩ := exists_opt_pairedMatching left right free
  obtain ⟨CL₁, CR₁, hc1, hcov1⟩ := pairedMatching_reduced_cover_of_opt left right free hopt
  have hopt_sym : IsOptPairedMatching left right free M₂ M₁ := by
    refine ⟨⟨hopt.1.2.1, hopt.1.1, by rw [Finset.inter_comm]; exact hopt.1.2.2⟩,
      fun N₁ N₂ hN => by have := hopt.2.1 N₁ N₂ hN; omega,
      fun N₁ N₂ hN hsum => by
        have := hopt.2.2 N₁ N₂ hN (by omega)
        omega⟩
  obtain ⟨CL₂, CR₂, hc2, hcov2⟩ := pairedMatching_reduced_cover_of_opt left right free hopt_sym
  exact ⟨M₁, M₂, CL₁, CL₂, CR₁, CR₂, hopt, hc1, hcov1, hc2, hcov2⟩

/-- Partitioning a simple bipartite edge subset of maximum vertex degree `≤ 2` into two disjoint
matchings via directed alternating reachability (Kempe swap). -/
private lemma degTwo_finset_partition_two_matchings (left : E → L) (right : E → R)
    (S : Finset E)
    (hdegL : ∀ u : L, (S.filter fun e => left e = u).card ≤ 2)
    (hdegR : ∀ v : R, (S.filter fun e => right e = v).card ≤ 2) :
    ∃ M₁ M₂ : Finset E,
      IsBipMatching left right M₁ ∧ IsBipMatching left right M₂ ∧
      Disjoint M₁ M₂ ∧ M₁ ∪ M₂ = S := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅, ∅, isBipMatching_empty left right, isBipMatching_empty left right,
      Finset.disjoint_empty_left _, Finset.empty_union _⟩
  | @insert e₀ S' he₀ ih =>
    have hdegL' : ∀ u : L, (S'.filter fun e => left e = u).card ≤ 2 := fun u =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (hdegL u)
    have hdegR' : ∀ v : R, (S'.filter fun e => right e = v).card ≤ 2 := fun v =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (hdegR v)
    obtain ⟨M₁, M₂, hM₁, hM₂, hdisj, hunion⟩ := ih hdegL' hdegR'
    let u₀ : L := left e₀
    let v₀ : R := right e₀
    have hu₀_le1 : (S'.filter fun e => left e = u₀).card ≤ 1 := by
      have htot := hdegL u₀
      have hfilt : ((insert e₀ S').filter fun e => left e = u₀) =
          insert e₀ (S'.filter fun e => left e = u₀) := by
        rw [Finset.filter_insert]; simp [u₀]
      rw [hfilt, Finset.card_insert_of_notMem (by simp [he₀])] at htot
      omega
    have hv₀_le1 : (S'.filter fun e => right e = v₀).card ≤ 1 := by
      have htot := hdegR v₀
      have hfilt : ((insert e₀ S').filter fun e => right e = v₀) =
          insert e₀ (S'.filter fun e => right e = v₀) := by
        rw [Finset.filter_insert]; simp [v₀]
      rw [hfilt, Finset.card_insert_of_notMem (by simp [he₀])] at htot
      omega
    have hM1_sub : M₁ ⊆ S' := hunion ▸ Finset.subset_union_left
    have hM2_sub : M₂ ⊆ S' := hunion ▸ Finset.subset_union_right
    have he₀_not1 : e₀ ∉ M₁ := fun h => he₀ (hM1_sub h)
    have he₀_not2 : e₀ ∉ M₂ := fun h => he₀ (hM2_sub h)
    -- Helper: if a matching `M` has neither `u₀` nor `v₀` matched, insert `e₀` directly.
    have hins : ∀ (A B : Finset E),
        IsBipMatching left right A → IsBipMatching left right B →
        Disjoint A B → A ∪ B = S' →
        (∀ e ∈ A, left e ≠ u₀) → (∀ e ∈ A, right e ≠ v₀) →
        ∃ N₁ N₂ : Finset E,
          IsBipMatching left right N₁ ∧ IsBipMatching left right N₂ ∧
          Disjoint N₁ N₂ ∧ N₁ ∪ N₂ = insert e₀ S' := by
      intro A B hA hB hAB hU hfreeL hfreeR
      have heA : e₀ ∉ A := fun h => he₀ (hU ▸ Finset.mem_union_left _ h)
      have heB : e₀ ∉ B := fun h => he₀ (hU ▸ Finset.mem_union_right _ h)
      refine ⟨insert e₀ A, B, ⟨?_, ?_⟩, hB, ?_, ?_⟩
      · intro e₁ h1 e₂ h2 hl
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
          rcases Finset.mem_insert.mp h2 with rfl | h2'
        · rfl
        · exact (hfreeL e₂ h2' hl.symm).elim
        · exact (hfreeL e₁ h1' hl).elim
        · exact hA.1 e₁ h1' e₂ h2' hl
      · intro e₁ h1 e₂ h2 hr
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
          rcases Finset.mem_insert.mp h2 with rfl | h2'
        · rfl
        · exact (hfreeR e₂ h2' hr.symm).elim
        · exact (hfreeR e₁ h1' hr).elim
        · exact hA.2 e₁ h1' e₂ h2' hr
      · exact Finset.disjoint_insert_left.mpr ⟨heB, hAB⟩
      · rw [Finset.insert_union, hU]
    -- Helper: given `u₀` free in `B` and `v₀` free in `A`, swap the directed alternating chain from `inl u₀`!
    have hswap : ∀ (A B : Finset E),
        IsBipMatching left right A → IsBipMatching left right B →
        Disjoint A B → A ∪ B = S' →
        (∀ e ∈ B, left e ≠ u₀) → (∀ e ∈ A, right e ≠ v₀) →
        ∃ N₁ N₂ : Finset E,
          IsBipMatching left right N₁ ∧ IsBipMatching left right N₂ ∧
          Disjoint N₁ N₂ ∧ N₁ ∪ N₂ = insert e₀ S' := by
      intro A B hA hB hAB hU hu_freeB hv_freeA
      let Step : (L ⊕ R) → (L ⊕ R) → Prop := fun z₁ z₂ =>
        (∃ e ∈ A, z₁ = Sum.inl (left e) ∧ z₂ = Sum.inr (right e)) ∨
        (∃ e ∈ B, z₁ = Sum.inr (right e) ∧ z₂ = Sum.inl (left e))
      let Reach : (L ⊕ R) → Prop := Relation.ReflTransGen Step (Sum.inl u₀)
      have huniq_pred : ∀ {w₁ w₂ z : L ⊕ R}, Step w₁ z → Step w₂ z → w₁ = w₂ := by
        intro w₁ w₂ z h1 h2
        rcases h1 with ⟨e₁, he1, rfl, rfl⟩ | ⟨e₁, he1, rfl, rfl⟩ <;>
          rcases h2 with ⟨e₂, he2, rfl, hzr⟩ | ⟨e₂, he2, rfl, hzl⟩
        · have heq := hA.2 e₁ he1 e₂ he2 (Sum.inr.inj hzr)
          rw [heq]
        · exact absurd hzl (by simp)
        · exact absurd hzr (by simp)
        · have heq := hB.1 e₁ he1 e₂ he2 (Sum.inl.inj hzl)
          rw [heq]
      have hno_pred_u0 : ∀ w, ¬ Step w (Sum.inl u₀) := by
        rintro w (⟨_, _, _, h⟩ | ⟨e, heB, _, h⟩)
        · exact absurd h (by simp)
        · exact hu_freeB e heB (Sum.inl.inj h).symm
      have hno_pred_v0 : ∀ w, ¬ Step w (Sum.inr v₀) := by
        rintro w (⟨e, heA, _, h⟩ | ⟨_, _, _, h⟩)
        · exact hv_freeA e heA (Sum.inr.inj h).symm
        · exact absurd h (by simp)
      have hv0_not_reach : ¬ Reach (Sum.inr v₀) := by
        intro h
        cases h with
        | tail _ hstep => exact hno_pred_v0 _ hstep
      have hA_iff : ∀ e ∈ A, Reach (Sum.inl (left e)) ↔ Reach (Sum.inr (right e)) := by
        intro e heA
        constructor
        · intro h; exact h.tail (Or.inl ⟨e, heA, rfl, rfl⟩)
        · intro h
          cases h with
          | @tail w _ hw hstep =>
            have hweq : w = Sum.inl (left e) := huniq_pred hstep (Or.inl ⟨e, heA, rfl, rfl⟩)
            exact hweq ▸ hw
      have hB_iff : ∀ e ∈ B, Reach (Sum.inl (left e)) ↔ Reach (Sum.inr (right e)) := by
        intro e heB
        constructor
        · intro h
          generalize hz : Sum.inl (left e) = z at h
          cases h with
          | refl => exact (hu_freeB e heB (Sum.inl.inj hz)).elim
          | @tail w _ hw hstep =>
            subst hz
            have hweq : w = Sum.inr (right e) := huniq_pred hstep (Or.inr ⟨e, heB, rfl, rfl⟩)
            exact hweq ▸ hw
        · intro h; exact h.tail (Or.inr ⟨e, heB, rfl, rfl⟩)
      let A' : Finset E := (A.filter fun e => ¬ Reach (Sum.inl (left e))) ∪
        (B.filter fun e => Reach (Sum.inl (left e)))
      let B' : Finset E := (B.filter fun e => ¬ Reach (Sum.inl (left e))) ∪
        (A.filter fun e => Reach (Sum.inl (left e)))
      have hA'_match : IsBipMatching left right A' := by
        refine ⟨fun e₁ h1 e₂ h2 hl => ?_, fun e₁ h1 e₂ h2 hr => ?_⟩
        · rcases Finset.mem_union.mp h1 with h1A | h1B <;>
            rcases Finset.mem_union.mp h2 with h2A | h2B
          · exact hA.1 e₁ (Finset.mem_filter.mp h1A).1 e₂ (Finset.mem_filter.mp h2A).1 hl
          · exact ((Finset.mem_filter.mp h1A).2 (hl ▸ (Finset.mem_filter.mp h2B).2)).elim
          · exact ((Finset.mem_filter.mp h2A).2 (hl.symm ▸ (Finset.mem_filter.mp h1B).2)).elim
          · exact hB.1 e₁ (Finset.mem_filter.mp h1B).1 e₂ (Finset.mem_filter.mp h2B).1 hl
        · rcases Finset.mem_union.mp h1 with h1A | h1B <;>
            rcases Finset.mem_union.mp h2 with h2A | h2B
          · exact hA.2 e₁ (Finset.mem_filter.mp h1A).1 e₂ (Finset.mem_filter.mp h2A).1 hr
          · have hr1 := (Finset.mem_filter.mp h1A).2
            have hr2 := (hB_iff e₂ (Finset.mem_filter.mp h2B).1).mp (Finset.mem_filter.mp h2B).2
            exact (hr1 ((hA_iff e₁ (Finset.mem_filter.mp h1A).1).mpr (hr ▸ hr2))).elim
          · have hr1 := (hB_iff e₁ (Finset.mem_filter.mp h1B).1).mp (Finset.mem_filter.mp h1B).2
            have hr2 := (Finset.mem_filter.mp h2A).2
            exact (hr2 ((hA_iff e₂ (Finset.mem_filter.mp h2A).1).mpr (hr.symm ▸ hr1))).elim
          · exact hB.2 e₁ (Finset.mem_filter.mp h1B).1 e₂ (Finset.mem_filter.mp h2B).1 hr
      have hB'_match : IsBipMatching left right B' := by
        refine ⟨fun e₁ h1 e₂ h2 hl => ?_, fun e₁ h1 e₂ h2 hr => ?_⟩
        · rcases Finset.mem_union.mp h1 with h1B | h1A <;>
            rcases Finset.mem_union.mp h2 with h2B | h2A
          · exact hB.1 e₁ (Finset.mem_filter.mp h1B).1 e₂ (Finset.mem_filter.mp h2B).1 hl
          · exact ((Finset.mem_filter.mp h1B).2 (hl ▸ (Finset.mem_filter.mp h2A).2)).elim
          · exact ((Finset.mem_filter.mp h2B).2 (hl.symm ▸ (Finset.mem_filter.mp h1A).2)).elim
          · exact hA.1 e₁ (Finset.mem_filter.mp h1A).1 e₂ (Finset.mem_filter.mp h2A).1 hl
        · rcases Finset.mem_union.mp h1 with h1B | h1A <;>
            rcases Finset.mem_union.mp h2 with h2B | h2A
          · exact hB.2 e₁ (Finset.mem_filter.mp h1B).1 e₂ (Finset.mem_filter.mp h2B).1 hr
          · have hr1 := (Finset.mem_filter.mp h1B).2
            have hr2 := (hA_iff e₂ (Finset.mem_filter.mp h2A).1).mp (Finset.mem_filter.mp h2A).2
            exact (hr1 ((hB_iff e₁ (Finset.mem_filter.mp h1B).1).mpr (hr ▸ hr2))).elim
          · have hr1 := (hA_iff e₁ (Finset.mem_filter.mp h1A).1).mp (Finset.mem_filter.mp h1A).2
            have hr2 := (Finset.mem_filter.mp h2B).2
            exact (hr2 ((hB_iff e₂ (Finset.mem_filter.mp h2B).1).mpr (hr.symm ▸ hr1))).elim
          · exact hA.2 e₁ (Finset.mem_filter.mp h1A).1 e₂ (Finset.mem_filter.mp h2A).1 hr
      have hdisj' : Disjoint A' B' := Finset.disjoint_left.mpr fun e h1 h2 => by
        rcases Finset.mem_union.mp h1 with h1A | h1B <;>
          rcases Finset.mem_union.mp h2 with h2B | h2A
        · exact Finset.disjoint_left.mp hAB (Finset.mem_filter.mp h1A).1 (Finset.mem_filter.mp h2B).1
        · exact (Finset.mem_filter.mp h1A).2 (Finset.mem_filter.mp h2A).2
        · exact (Finset.mem_filter.mp h2B).2 (Finset.mem_filter.mp h1B).2
        · exact Finset.disjoint_left.mp hAB (Finset.mem_filter.mp h2A).1 (Finset.mem_filter.mp h1B).1
      have hunion' : A' ∪ B' = S' := by
        rw [← hU]; ext e
        simp only [A', B', Finset.mem_union, Finset.mem_filter]
        by_cases hr : Reach (Sum.inl (left e)) <;> tauto
      have hu_freeA' : ∀ e ∈ A', left e ≠ u₀ := by
        intro e he hlu
        rcases Finset.mem_union.mp he with hA' | hB'
        · exact (Finset.mem_filter.mp hA').2 (hlu ▸ Relation.ReflTransGen.refl)
        · exact hu_freeB e (Finset.mem_filter.mp hB').1 hlu
      have hv_freeA' : ∀ e ∈ A', right e ≠ v₀ := by
        intro e he hrv
        rcases Finset.mem_union.mp he with hA' | hB'
        · exact hv_freeA e (Finset.mem_filter.mp hA').1 hrv
        · exact hv0_not_reach (hrv ▸ (hB_iff e (Finset.mem_filter.mp hB').1).mp (Finset.mem_filter.mp hB').2)
      exact hins A' B' hA'_match hB'_match hdisj' hunion' hu_freeA' hv_freeA'
    -- Since `deg_{S'}(u₀) ≤ 1` and `deg_{S'}(v₀) ≤ 1`, each of `u₀, v₀` is free in at least one of `M₁, M₂`!
    have hu_free : (∀ e ∈ M₁, left e ≠ u₀) ∨ (∀ e ∈ M₂, left e ≠ u₀) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨e₁, he1, hl1⟩, ⟨e₂, he2, hl2⟩⟩ := hboth
      have hne : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hdisj he1 (h ▸ he2)
      have hsub : ({e₁, e₂} : Finset E) ⊆ S'.filter fun e => left e = u₀ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | h2
        · exact Finset.mem_filter.mpr ⟨hM1_sub he1, hl1⟩
        · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_filter.mpr ⟨hM2_sub he2, hl2⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at h2
      omega
    have hv_free : (∀ e ∈ M₁, right e ≠ v₀) ∨ (∀ e ∈ M₂, right e ≠ v₀) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨e₁, he1, hr1⟩, ⟨e₂, he2, hr2⟩⟩ := hboth
      have hne : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hdisj he1 (h ▸ he2)
      have hsub : ({e₁, e₂} : Finset E) ⊆ S'.filter fun e => right e = v₀ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | h2
        · exact Finset.mem_filter.mpr ⟨hM1_sub he1, hr1⟩
        · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_filter.mpr ⟨hM2_sub he2, hr2⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at h2
      omega
    rcases hu_free with hu1 | hu2 <;> rcases hv_free with hv1 | hv2
    · exact hins M₁ M₂ hM₁ hM₂ hdisj hunion hu1 hv1
    · exact hswap M₂ M₁ hM₂ hM₁ hdisj.symm (by rw [Finset.union_comm, hunion]) hu1 hv2
    · exact hswap M₁ M₂ hM₁ hM₂ hdisj hunion hu2 hv1
    · exact hins M₂ M₁ hM₂ hM₁ hdisj.symm (by rw [Finset.union_comm, hunion]) hu2 hv2

/-- **Bipartite Degree-2 Multiset Decomposition:**
Every edge multiplicity function `m : E → ℕ` with `m e ≤ 2` on `free`, `m e ≤ 1` outside `free`,
and left/right vertex degrees `≤ 2` decomposes exactly into a paired matching `(M₁, M₂)` sharing
only edges of `free`. -/
theorem degTwo_multiset_eq_union_two_matchings (left : E → L) (right : E → R)
    (free : Finset E) (m : E → ℕ)
    (hcap : ∀ e : E, m e ≤ if e ∈ free then 2 else 1)
    (hdegL : ∀ u : L, ∑ e ∈ Finset.univ.filter (fun e => left e = u), m e ≤ 2)
    (hdegR : ∀ v : R, ∑ e ∈ Finset.univ.filter (fun e => right e = v), m e ≤ 2) :
    ∃ M₁ M₂ : Finset E,
      IsPairedMatching left right free M₁ M₂ ∧
      ∀ e : E, (if e ∈ M₁ then 1 else 0) + (if e ∈ M₂ then 1 else 0) = m e := by
  let D2 : Finset E := Finset.univ.filter fun e => m e = 2
  let S1 : Finset E := Finset.univ.filter fun e => m e = 1
  have hdisj_DS : Disjoint D2 S1 := Finset.disjoint_left.mpr fun e h2 h1 => by
    have a := (Finset.mem_filter.mp h2).2
    have b := (Finset.mem_filter.mp h1).2
    omega
  have hD2_free : D2 ⊆ free := fun e he => by
    have hm2 := (Finset.mem_filter.mp he).2
    have hc := hcap e
    by_contra hnf
    simp [hnf] at hc; omega
  -- Every `e ∈ D2` saturates both endpoints uniquely (no other positive-multiplicity edge can touch `left e` or `right e`).
  have hD2_isolL : ∀ e₁ ∈ D2, ∀ e₂ : E, 1 ≤ m e₂ → left e₁ = left e₂ → e₁ = e₂ := by
    intro e₁ h1 e₂ hm2 hl
    by_contra hne
    have hsum := hdegL (left e₁)
    have hpair : ({e₁, e₂} : Finset E) ⊆ Finset.univ.filter fun e => left e = left e₁ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.symm⟩
    have hle := Finset.sum_le_sum_of_subset hpair (f := m)
    rw [Finset.sum_pair hne, (Finset.mem_filter.mp h1).2] at hle
    omega
  have hD2_isolR : ∀ e₁ ∈ D2, ∀ e₂ : E, 1 ≤ m e₂ → right e₁ = right e₂ → e₁ = e₂ := by
    intro e₁ h1 e₂ hm2 hr
    by_contra hne
    have hsum := hdegR (right e₁)
    have hpair : ({e₁, e₂} : Finset E) ⊆ Finset.univ.filter fun e => right e = right e₁ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.symm⟩
    have hle := Finset.sum_le_sum_of_subset hpair (f := m)
    rw [Finset.sum_pair hne, (Finset.mem_filter.mp h1).2] at hle
    omega
  have hS1_degL : ∀ u : L, (S1.filter fun e => left e = u).card ≤ 2 := fun u => by
    have hsub : S1.filter (fun e => left e = u) ⊆ Finset.univ.filter (fun e => left e = u) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    calc (S1.filter fun e => left e = u).card
        = ∑ _e ∈ S1.filter (fun e => left e = u), 1 := by simp
      _ = ∑ e ∈ S1.filter (fun e => left e = u), m e :=
            Finset.sum_congr rfl fun e he => ((Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2).symm
      _ ≤ ∑ e ∈ Finset.univ.filter (fun e => left e = u), m e := Finset.sum_le_sum_of_subset hsub
      _ ≤ 2 := hdegL u
  have hS1_degR : ∀ v : R, (S1.filter fun e => right e = v).card ≤ 2 := fun v => by
    have hsub : S1.filter (fun e => right e = v) ⊆ Finset.univ.filter (fun e => right e = v) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    calc (S1.filter fun e => right e = v).card
        = ∑ _e ∈ S1.filter (fun e => right e = v), 1 := by simp
      _ = ∑ e ∈ S1.filter (fun e => right e = v), m e :=
            Finset.sum_congr rfl fun e he => ((Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2).symm
      _ ≤ ∑ e ∈ Finset.univ.filter (fun e => right e = v), m e := Finset.sum_le_sum_of_subset hsub
      _ ≤ 2 := hdegR v
  obtain ⟨A₁, A₂, hA₁, hA₂, hdisjA, hunionA⟩ :=
    degTwo_finset_partition_two_matchings left right S1 hS1_degL hS1_degR
  have hA1_sub : A₁ ⊆ S1 := hunionA ▸ Finset.subset_union_left
  have hA2_sub : A₂ ⊆ S1 := hunionA ▸ Finset.subset_union_right
  refine ⟨D2 ∪ A₁, D2 ∪ A₂, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro e₁ h1 e₂ h2 hl
    rcases Finset.mem_union.mp h1 with h1D | h1A <;> rcases Finset.mem_union.mp h2 with h2D | h2A
    · exact hD2_isolL e₁ h1D e₂ (by have := (Finset.mem_filter.mp h2D).2; omega) hl
    · exact hD2_isolL e₁ h1D e₂ (by have := (Finset.mem_filter.mp (hA1_sub h2A)).2; omega) hl
    · exact (hD2_isolL e₂ h2D e₁ (by have := (Finset.mem_filter.mp (hA1_sub h1A)).2; omega) hl.symm).symm
    · exact hA₁.1 e₁ h1A e₂ h2A hl
  · intro e₁ h1 e₂ h2 hr
    rcases Finset.mem_union.mp h1 with h1D | h1A <;> rcases Finset.mem_union.mp h2 with h2D | h2A
    · exact hD2_isolR e₁ h1D e₂ (by have := (Finset.mem_filter.mp h2D).2; omega) hr
    · exact hD2_isolR e₁ h1D e₂ (by have := (Finset.mem_filter.mp (hA1_sub h2A)).2; omega) hr
    · exact (hD2_isolR e₂ h2D e₁ (by have := (Finset.mem_filter.mp (hA1_sub h1A)).2; omega) hr.symm).symm
    · exact hA₁.2 e₁ h1A e₂ h2A hr
  · intro e₁ h1 e₂ h2 hl
    rcases Finset.mem_union.mp h1 with h1D | h1A <;> rcases Finset.mem_union.mp h2 with h2D | h2A
    · exact hD2_isolL e₁ h1D e₂ (by have := (Finset.mem_filter.mp h2D).2; omega) hl
    · exact hD2_isolL e₁ h1D e₂ (by have := (Finset.mem_filter.mp (hA2_sub h2A)).2; omega) hl
    · exact (hD2_isolL e₂ h2D e₁ (by have := (Finset.mem_filter.mp (hA2_sub h1A)).2; omega) hl.symm).symm
    · exact hA₂.1 e₁ h1A e₂ h2A hl
  · intro e₁ h1 e₂ h2 hr
    rcases Finset.mem_union.mp h1 with h1D | h1A <;> rcases Finset.mem_union.mp h2 with h2D | h2A
    · exact hD2_isolR e₁ h1D e₂ (by have := (Finset.mem_filter.mp h2D).2; omega) hr
    · exact hD2_isolR e₁ h1D e₂ (by have := (Finset.mem_filter.mp (hA2_sub h2A)).2; omega) hr
    · exact (hD2_isolR e₂ h2D e₁ (by have := (Finset.mem_filter.mp (hA2_sub h1A)).2; omega) hr.symm).symm
    · exact hA₂.2 e₁ h1A e₂ h2A hr
  · intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp he
    rcases Finset.mem_union.mp h1 with h1D | h1A
    · exact hD2_free h1D
    · rcases Finset.mem_union.mp h2 with h2D | h2A
      · exact hD2_free h2D
      · exact (Finset.disjoint_left.mp hdisjA h1A h2A).elim
  · intro e
    have hm_le : m e ≤ 2 := (hcap e).trans (by split_ifs <;> omega)
    have hm_cases : m e = 0 ∨ m e = 1 ∨ m e = 2 := by omega
    rcases hm_cases with h0 | h1 | h2
    · have hnd : e ∉ D2 := by simp [D2, h0]
      have hns : e ∉ S1 := by simp [S1, h0]
      have hn1 : e ∉ A₁ := fun h => hns (hA1_sub h)
      have hn2 : e ∉ A₂ := fun h => hns (hA2_sub h)
      simp [hnd, hn1, hn2, h0]
    · have hnd : e ∉ D2 := by simp [D2, h1]
      have hs : e ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      rw [← hunionA, Finset.mem_union] at hs
      rcases hs with hA1 | hA2
      · have hn2 : e ∉ A₂ := Finset.disjoint_left.mp hdisjA hA1
        simp [hnd, hA1, hn2, h1]
      · have hn1 : e ∉ A₁ := Finset.disjoint_right.mp hdisjA hA2
        simp [hnd, hn1, hA2, h1]
    · have hd : e ∈ D2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      simp [hd, h2]

/-- **Subcubic Free-Edge Slot-Charging Bound:**
On a finite bipartite edge type where every vertex has degree `≤ 3` and every duplicable (`free`)
edge has both endpoints of degree in `{2, 3}`, any lexicographically optimal paired matching
`(M₁, M₂)` satisfies
`6 * n₂₂ + 4 * n₂₃ ≤ 9 * ((M₁ ∩ free).card + (M₂ ∩ free).card)`,
where `n₂₂` (resp. `n₂₃`) counts duplicable edges with endpoint degrees `(2, 2)` (resp. `{2, 3}`). -/
theorem subcubic_free_edge_credit (left : E → L) (right : E → R)
    (free M₁ M₂ : Finset E)
    (hopt : IsOptPairedMatching left right free M₁ M₂)
    (hsubL : ∀ u : L, (Finset.univ.filter fun e : E => left e = u).card ≤ 3)
    (hsubR : ∀ v : R, (Finset.univ.filter fun e : E => right e = v).card ≤ 3)
    (hfree_deg : ∀ e ∈ free,
      2 ≤ (Finset.univ.filter fun f : E => left f = left e).card ∧
      2 ≤ (Finset.univ.filter fun f : E => right f = right e).card) :
    let degL (u : L) := (Finset.univ.filter fun e : E => left e = u).card
    let degR (v : R) := (Finset.univ.filter fun e : E => right e = v).card
    let n22 := (free.filter fun e => degL (left e) = 2 ∧ degR (right e) = 2).card
    let n23 := (free.filter fun e =>
      (degL (left e) = 2 ∧ degR (right e) = 3) ∨ (degL (left e) = 3 ∧ degR (right e) = 2)).card
    6 * n22 + 4 * n23 ≤ 9 * ((M₁ ∩ free).card + (M₂ ∩ free).card) := by
  intro degL degR n22 n23
  let m : E → ℕ := fun e => (if e ∈ M₁ then 1 else 0) + (if e ∈ M₂ then 1 else 0)
  let mL : L → ℕ := fun u => ∑ e ∈ Finset.univ.filter (fun e => left e = u), m e
  let mR : R → ℕ := fun v => ∑ e ∈ Finset.univ.filter (fun e => right e = v), m e
  have hm_cap : ∀ e : E, m e ≤ if e ∈ free then 2 else 1 := fun e => by
    dsimp only [m]
    by_cases hf : e ∈ free
    · simp only [hf, ↓reduceIte]; split_ifs <;> omega
    · simp only [hf, ↓reduceIte]
      by_cases h1 : e ∈ M₁ <;> by_cases h2 : e ∈ M₂
      · exact (hf (hopt.1.2.2 (Finset.mem_inter.mpr ⟨h1, h2⟩))).elim
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  have hm_degL : ∀ u : L, mL u ≤ 2 := fun u => by
    have h1 : (M₁.filter fun e => left e = u).card ≤ 1 :=
      Finset.card_le_one.mpr fun e₁ h1 e₂ h2 =>
        hopt.1.1.1 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    have h2 : (M₂.filter fun e => left e = u).card ≤ 1 :=
      Finset.card_le_one.mpr fun e₁ h1 e₂ h2 =>
        hopt.1.2.1.1 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    have heq : mL u = (M₁.filter fun e => left e = u).card + (M₂.filter fun e => left e = u).card := by
      dsimp only [mL, m]
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.card_filter, Finset.filter_filter]
        congr 1; ext e; simp [and_comm]
      · rw [← Finset.card_filter, Finset.filter_filter]
        congr 1; ext e; simp [and_comm]
    omega
  have hm_degR : ∀ v : R, mR v ≤ 2 := fun v => by
    have h1 : (M₁.filter fun e => right e = v).card ≤ 1 :=
      Finset.card_le_one.mpr fun e₁ h1 e₂ h2 =>
        hopt.1.1.2 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    have h2 : (M₂.filter fun e => right e = v).card ≤ 1 :=
      Finset.card_le_one.mpr fun e₁ h1 e₂ h2 =>
        hopt.1.2.1.2 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    have heq : mR v = (M₁.filter fun e => right e = v).card + (M₂.filter fun e => right e = v).card := by
      dsimp only [mR, m]
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.card_filter, Finset.filter_filter]
        congr 1; ext e; simp [and_comm]
      · rw [← Finset.card_filter, Finset.filter_filter]
        congr 1; ext e; simp [and_comm]
    omega
  have hsum_all : ∑ e : E, m e = M₁.card + M₂.card := by
    simp only [m, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have hsum_free : ∑ e ∈ free, m e = (M₁ ∩ free).card + (M₂ ∩ free).card := by
    simp only [m, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.card_filter]; congr 1; ext e; simp [and_comm]
    · rw [← Finset.card_filter]; congr 1; ext e; simp [and_comm]
  -- Optimality translated to degree-`≤ 2` edge multisets via `degTwo_multiset_eq_union_two_matchings`.
  have hm_opt : ∀ m' : E → ℕ,
      (∀ e : E, m' e ≤ if e ∈ free then 2 else 1) →
      (∀ u : L, ∑ e ∈ Finset.univ.filter (fun e => left e = u), m' e ≤ 2) →
      (∀ v : R, ∑ e ∈ Finset.univ.filter (fun e => right e = v), m' e ≤ 2) →
      ∑ e : E, m' e ≤ ∑ e : E, m e ∧
      (∑ e : E, m' e = ∑ e : E, m e → ∑ e ∈ free, m' e ≤ ∑ e ∈ free, m e) := by
    intro m' hcap' hL' hR'
    obtain ⟨N₁, N₂, hN, hNm⟩ := degTwo_multiset_eq_union_two_matchings left right free m' hcap' hL' hR'
    have hs1 : ∑ e : E, m' e = N₁.card + N₂.card := by
      simp_rw [← hNm, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hs2 : ∑ e ∈ free, m' e = (N₁ ∩ free).card + (N₂ ∩ free).card := by
      simp_rw [← hNm, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.card_filter]; congr 1; ext e; simp [and_comm]
      · rw [← Finset.card_filter]; congr 1; ext e; simp [and_comm]
    rw [hs1, hsum_all, hs2, hsum_free]
    exact ⟨hopt.2.1 N₁ N₂ hN, hopt.2.2 N₁ N₂ hN⟩
  -- Scaled edge weight (already halved, since `6 = 2 * 3` and `4 = 2 * 2`):
  -- `halfWt e = 3` for `22`, `2` for `23`, `0` otherwise; `wt e = 2 * halfWt e`.
  let halfWt : E → ℕ := fun e =>
    if e ∈ free then
      if degL (left e) = 2 ∧ degR (right e) = 2 then 3
      else if (degL (left e) = 2 ∧ degR (right e) = 3) ∨
              (degL (left e) = 3 ∧ degR (right e) = 2) then 2
      else 0
    else 0
  have hsum_wt : ∑ e ∈ free, 2 * halfWt e = 6 * n22 + 4 * n23 := by
    let F22 := free.filter fun e => degL (left e) = 2 ∧ degR (right e) = 2
    let F23 := free.filter fun e =>
      (degL (left e) = 2 ∧ degR (right e) = 3) ∨ (degL (left e) = 3 ∧ degR (right e) = 2)
    have hdisj2223 : Disjoint F22 F23 := Finset.disjoint_left.mpr fun e h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      omega
    calc ∑ e ∈ free, 2 * halfWt e
        = ∑ e ∈ free, ((if e ∈ F22 then 6 else 0) + (if e ∈ F23 then 4 else 0)) := by
            refine Finset.sum_congr rfl fun e he => ?_
            dsimp only [halfWt, F22, F23]
            simp only [he, ↓reduceIte, Finset.mem_filter, true_and]
            by_cases h1 : degL (left e) = 2 ∧ degR (right e) = 2
            · have h2 : ¬ ((degL (left e) = 2 ∧ degR (right e) = 3) ∨
                  (degL (left e) = 3 ∧ degR (right e) = 2)) := by omega
              simp [h1]
            · by_cases h2 : (degL (left e) = 2 ∧ degR (right e) = 3) ∨
                  (degL (left e) = 3 ∧ degR (right e) = 2)
              · simp [h1, h2]
              · simp [h1, h2]
      _ = (∑ e ∈ free, if e ∈ F22 then 6 else 0) + (∑ e ∈ free, if e ∈ F23 then 4 else 0) :=
            Finset.sum_add_distrib
      _ = 6 * n22 + 4 * n23 := by
            rw [← Finset.sum_filter, ← Finset.sum_filter]
            have h1 : free.filter (fun e => e ∈ F22) = F22 := by
              rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
            have h2 : free.filter (fun e => e ∈ F23) = F23 := by
              rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
            rw [h1, h2, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
            dsimp only [n22, n23, F22, F23]; ring
  -- Key structural property: every omitted positive-weight free edge has a saturated endpoint
  -- whose occupied slots belong exclusively to `free`.
  have homit_sat : ∀ e ∈ free, m e = 0 → 0 < halfWt e →
      (mL (left e) = 2 ∧ ∀ f : E, left f = left e → 0 < m f → f ∈ free) ∨
      (mR (right e) = 2 ∧ ∀ f : E, right f = right e → 0 < m f → f ∈ free) := by
    intro e he hm0 hpos
    have hdeg_pos : degL (left e) = 2 ∨ degR (right e) = 2 := by
      dsimp only [halfWt] at hpos
      simp only [he, ↓reduceIte] at hpos
      split_ifs at hpos with h1 h2
      · exact Or.inl h1.1
      · rcases h2 with h | h; exact Or.inl h.1; exact Or.inr h.2
      · omega
    -- At least one endpoint must be saturated, else we increment `m e` by `1`.
    have hsat : mL (left e) = 2 ∨ mR (right e) = 2 := by
      by_contra hneither
      push Not at hneither
      have hL1 : mL (left e) ≤ 1 := by have := hm_degL (left e); omega
      have hR1 : mR (right e) ≤ 1 := by have := hm_degR (right e); omega
      let m' : E → ℕ := Function.update m e 1
      have hcap' : ∀ x : E, m' x ≤ if x ∈ free then 2 else 1 := fun x => by
        by_cases hxe : x = e
        · subst hxe; simp [m', he]
        · simp [m', hxe, hm_cap x]
      have hsum_updL : ∀ u : L, ∑ x ∈ Finset.univ.filter (fun x => left x = u), m' x =
          mL u + if left e = u then 1 else 0 := fun u => by
        dsimp only [mL, m']
        by_cases hu : left e = u
        · have he_in : e ∈ Finset.univ.filter (fun x => left x = u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
          rw [← Finset.add_sum_erase _ _ he_in, ← Finset.add_sum_erase _ m he_in,
            Function.update_self, hm0, zero_add, ite_eq_left hu]
          have hrest : ∑ x ∈ (Finset.univ.filter fun x => left x = u).erase e,
              Function.update m e 1 x =
              ∑ x ∈ (Finset.univ.filter fun x => left x = u).erase e, m x :=
            Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
          rw [hrest]; omega
        · rw [ite_eq_right hu, add_zero]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxe : x ≠ e := fun h => hu (h ▸ (Finset.mem_filter.mp hx).2)
          exact Function.update_of_ne hxe _ _
      have hsum_updR : ∀ v : R, ∑ x ∈ Finset.univ.filter (fun x => right x = v), m' x =
          mR v + if right e = v then 1 else 0 := fun v => by
        dsimp only [mR, m']
        by_cases hv : right e = v
        · have he_in : e ∈ Finset.univ.filter (fun x => right x = v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
          rw [← Finset.add_sum_erase _ _ he_in, ← Finset.add_sum_erase _ m he_in,
            Function.update_self, hm0, zero_add, ite_eq_left hv]
          have hrest : ∑ x ∈ (Finset.univ.filter fun x => right x = v).erase e,
              Function.update m e 1 x =
              ∑ x ∈ (Finset.univ.filter fun x => right x = v).erase e, m x :=
            Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
          rw [hrest]; omega
        · rw [ite_eq_right hv, add_zero]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxe : x ≠ e := fun h => hv (h ▸ (Finset.mem_filter.mp hx).2)
          exact Function.update_of_ne hxe _ _
      have htot' : ∑ x : E, m' x = (∑ x : E, m x) + 1 := by
        rw [← Finset.add_sum_erase _ m' (Finset.mem_univ e),
          ← Finset.add_sum_erase _ m (Finset.mem_univ e)]
        simp only [m', Function.update_self, hm0, zero_add]
        have hrest : ∑ x ∈ Finset.univ.erase e, Function.update m e 1 x =
            ∑ x ∈ Finset.univ.erase e, m x :=
          Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
        rw [hrest]; omega
      have hopt1 := (hm_opt m' hcap'
        (fun u => by rw [hsum_updL u]; split_ifs with h <;> [rw [← h]; skip] <;> [omega; exact hm_degL u])
        (fun v => by rw [hsum_updR v]; split_ifs with h <;> [rw [← h]; skip] <;> [omega; exact hm_degR v])).1
      omega
    -- Check whether both endpoints are saturated or only one.
    by_cases hboth : mL (left e) = 2 ∧ mR (right e) = 2
    · rcases hdeg_pos with hdL2 | hdR2
      · left
        refine ⟨hboth.1, fun f hlf hmf => ?_⟩
        have hfe : f ≠ e := fun h => by rw [h, hm0] at hmf; omega
        have he_in : e ∈ Finset.univ.filter (fun x : E => left x = left e) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hf_in : f ∈ (Finset.univ.filter (fun x : E => left x = left e)).erase e :=
          Finset.mem_erase.mpr ⟨hfe, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlf⟩⟩
        have hcard1 : ((Finset.univ.filter (fun x : E => left x = left e)).erase e).card = 1 := by
          rw [Finset.card_erase_of_mem he_in]; exact by dsimp only [degL] at hdL2; omega
        have hsing : (Finset.univ.filter (fun x : E => left x = left e)).erase e = {f} := by
          obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard1
          have hfg : f = g := Finset.mem_singleton.mp (hg ▸ hf_in)
          exact hfg ▸ hg
        have hmf2 : m f = 2 := by
          have hs := hboth.1
          dsimp only [mL] at hs
          rw [← Finset.add_sum_erase _ m he_in, hm0, zero_add, hsing, Finset.sum_singleton] at hs
          exact hs
        have hc := hm_cap f
        by_contra hnf; simp [hnf] at hc; omega
      · right
        refine ⟨hboth.2, fun f hrf hmf => ?_⟩
        have hfe : f ≠ e := fun h => by rw [h, hm0] at hmf; omega
        have he_in : e ∈ Finset.univ.filter (fun x : E => right x = right e) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hf_in : f ∈ (Finset.univ.filter (fun x : E => right x = right e)).erase e :=
          Finset.mem_erase.mpr ⟨hfe, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrf⟩⟩
        have hcard1 : ((Finset.univ.filter (fun x : E => right x = right e)).erase e).card = 1 := by
          rw [Finset.card_erase_of_mem he_in]; exact by dsimp only [degR] at hdR2; omega
        have hsing : (Finset.univ.filter (fun x : E => right x = right e)).erase e = {f} := by
          obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard1
          have hfg : f = g := Finset.mem_singleton.mp (hg ▸ hf_in)
          exact hfg ▸ hg
        have hmf2 : m f = 2 := by
          have hs := hboth.2
          dsimp only [mR] at hs
          rw [← Finset.add_sum_erase _ m he_in, hm0, zero_add, hsing, Finset.sum_singleton] at hs
          exact hs
        have hc := hm_cap f
        by_contra hnf; simp [hnf] at hc; omega
    · rcases hsat with hLs | hRs
      · have hR1 : mR (right e) ≤ 1 := by have := hm_degR (right e); omega
        left
        refine ⟨hLs, fun f hlf hmf => ?_⟩
        by_contra hfnf
        have hmf1 : m f = 1 := by have := hm_cap f; simp [hfnf] at this; omega
        have hfe : f ≠ e := fun h => hfnf (h ▸ he)
        let m' : E → ℕ := fun x => if x = e then 1 else if x = f then 0 else m x
        have hcap' : ∀ x : E, m' x ≤ if x ∈ free then 2 else 1 := fun x => by
          dsimp only [m']
          by_cases h1 : x = e
          · subst h1; simp [he]
          · by_cases h2 : x = f
            · subst h2; simp only [h1, ↓reduceIte]; exact Nat.zero_le _
            · simp only [h1, h2, ↓reduceIte]; exact hm_cap x
        have hsum_L : ∀ u : L, ∑ x ∈ Finset.univ.filter (fun x => left x = u), m' x = mL u := fun u => by
          dsimp only [mL, m']
          by_cases hu : left e = u
          · have he_in : e ∈ Finset.univ.filter (fun x => left x = u) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
            have hf_in : f ∈ (Finset.univ.filter (fun x => left x = u)).erase e :=
              Finset.mem_erase.mpr ⟨hfe, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlf.trans hu⟩⟩
            rw [← Finset.add_sum_erase _ _ he_in, ← Finset.add_sum_erase _ m he_in,
              ← Finset.add_sum_erase _ _ hf_in, ← Finset.add_sum_erase _ m hf_in]
            simp only [↓reduceIte, hfe, hm0, hmf1]
            have hrest : ∑ x ∈ ((Finset.univ.filter fun x => left x = u).erase e).erase f,
                (if x = e then 1 else if x = f then 0 else m x) =
                ∑ x ∈ ((Finset.univ.filter fun x => left x = u).erase e).erase f, m x :=
              Finset.sum_congr rfl fun x hx => by
                have hxf := Finset.ne_of_mem_erase hx
                have hxe := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
                simp [hxe, hxf]
            rw [hrest]; omega
          · refine Finset.sum_congr rfl fun x hx => ?_
            have hxe : x ≠ e := fun h => hu (h ▸ (Finset.mem_filter.mp hx).2)
            have hxf : x ≠ f := fun h => hu (hlf.symm.trans (h ▸ (Finset.mem_filter.mp hx).2))
            simp [hxe, hxf]
        have hsum_R : ∀ v : R, ∑ x ∈ Finset.univ.filter (fun x => right x = v), m' x ≤ 2 := fun v => by
          let S := Finset.univ.filter fun x : E => right x = v
          have hle_split : ∑ x ∈ S, m' x ≤
              (∑ x ∈ S, m x) + (if e ∈ S then 1 else 0) := by
            have hpt : ∀ x ∈ S, m' x ≤ m x + if x = e then 1 else 0 := fun x _ => by
              dsimp only [m']; split_ifs <;> omega
            calc ∑ x ∈ S, m' x ≤ ∑ x ∈ S, (m x + if x = e then 1 else 0) := Finset.sum_le_sum hpt
              _ = (∑ x ∈ S, m x) + ∑ x ∈ S, (if x = e then 1 else 0) := Finset.sum_add_distrib
              _ = (∑ x ∈ S, m x) + if e ∈ S then 1 else 0 := by simp
          by_cases heS : e ∈ S
          · have hv : right e = v := (Finset.mem_filter.mp heS).2
            rw [ite_eq_left heS] at hle_split
            change ∑ x ∈ S, m' x ≤ mR v + 1 at hle_split
            dsimp only [S] at hle_split
            subst hv; omega
          · rw [ite_eq_right heS, add_zero] at hle_split
            dsimp only [S] at hle_split
            exact hle_split.trans (hm_degR v)
        have htot : ∑ x : E, m' x = ∑ x : E, m x := by
          have hf_er : f ∈ Finset.univ.erase e := Finset.mem_erase.mpr ⟨hfe, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ m' (Finset.mem_univ e),
            ← Finset.add_sum_erase _ m (Finset.mem_univ e),
            ← Finset.add_sum_erase _ m' hf_er, ← Finset.add_sum_erase _ m hf_er]
          simp only [m', ↓reduceIte, hfe, hm0, hmf1]
          have hrest : ∑ x ∈ (Finset.univ.erase e).erase f,
              (if x = e then 1 else if x = f then 0 else m x) =
              ∑ x ∈ (Finset.univ.erase e).erase f, m x :=
            Finset.sum_congr rfl fun x hx => by
              have hxf := Finset.ne_of_mem_erase hx
              have hxe := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
              simp [hxe, hxf]
          rw [hrest]; omega
        have hfree_inc : ∑ x ∈ free, m' x = (∑ x ∈ free, m x) + 1 := by
          rw [← Finset.add_sum_erase _ m' he, ← Finset.add_sum_erase _ m he]
          simp only [m', ↓reduceIte, hm0, zero_add]
          have hrest : ∑ x ∈ free.erase e, (if x = e then 1 else if x = f then 0 else m x) =
              ∑ x ∈ free.erase e, m x :=
            Finset.sum_congr rfl fun x hx => by
              have hxe := Finset.ne_of_mem_erase hx
              have hxf : x ≠ f := fun h => hfnf (h ▸ Finset.mem_of_mem_erase hx)
              simp [hxe, hxf]
          rw [hrest]; omega
        have hopt2 := (hm_opt m' hcap' (fun u => by rw [hsum_L u]; exact hm_degL u) hsum_R).2 htot
        omega
      · have hL1 : mL (left e) ≤ 1 := by have := hm_degL (left e); omega
        right
        refine ⟨hRs, fun f hrf hmf => ?_⟩
        by_contra hfnf
        have hmf1 : m f = 1 := by have := hm_cap f; simp [hfnf] at this; omega
        have hfe : f ≠ e := fun h => hfnf (h ▸ he)
        let m' : E → ℕ := fun x => if x = e then 1 else if x = f then 0 else m x
        have hcap' : ∀ x : E, m' x ≤ if x ∈ free then 2 else 1 := fun x => by
          dsimp only [m']
          by_cases h1 : x = e
          · subst h1; simp [he]
          · by_cases h2 : x = f
            · subst h2; simp only [h1, ↓reduceIte]; exact Nat.zero_le _
            · simp only [h1, h2, ↓reduceIte]; exact hm_cap x
        have hsum_R : ∀ v : R, ∑ x ∈ Finset.univ.filter (fun x => right x = v), m' x = mR v := fun v => by
          dsimp only [mR, m']
          by_cases hv : right e = v
          · have he_in : e ∈ Finset.univ.filter (fun x => right x = v) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
            have hf_in : f ∈ (Finset.univ.filter (fun x => right x = v)).erase e :=
              Finset.mem_erase.mpr ⟨hfe, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrf.trans hv⟩⟩
            rw [← Finset.add_sum_erase _ _ he_in, ← Finset.add_sum_erase _ m he_in,
              ← Finset.add_sum_erase _ _ hf_in, ← Finset.add_sum_erase _ m hf_in]
            simp only [↓reduceIte, hfe, hm0, hmf1]
            have hrest : ∑ x ∈ ((Finset.univ.filter fun x => right x = v).erase e).erase f,
                (if x = e then 1 else if x = f then 0 else m x) =
                ∑ x ∈ ((Finset.univ.filter fun x => right x = v).erase e).erase f, m x :=
              Finset.sum_congr rfl fun x hx => by
                have hxf := Finset.ne_of_mem_erase hx
                have hxe := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
                simp [hxe, hxf]
            rw [hrest]; omega
          · refine Finset.sum_congr rfl fun x hx => ?_
            have hxe : x ≠ e := fun h => hv (h ▸ (Finset.mem_filter.mp hx).2)
            have hxf : x ≠ f := fun h => hv (hrf.symm.trans (h ▸ (Finset.mem_filter.mp hx).2))
            simp [hxe, hxf]
        have hsum_L : ∀ u : L, ∑ x ∈ Finset.univ.filter (fun x => left x = u), m' x ≤ 2 := fun u => by
          let S := Finset.univ.filter fun x : E => left x = u
          have hle_split : ∑ x ∈ S, m' x ≤
              (∑ x ∈ S, m x) + (if e ∈ S then 1 else 0) := by
            have hpt : ∀ x ∈ S, m' x ≤ m x + if x = e then 1 else 0 := fun x _ => by
              dsimp only [m']; split_ifs <;> omega
            calc ∑ x ∈ S, m' x ≤ ∑ x ∈ S, (m x + if x = e then 1 else 0) := Finset.sum_le_sum hpt
              _ = (∑ x ∈ S, m x) + ∑ x ∈ S, (if x = e then 1 else 0) := Finset.sum_add_distrib
              _ = (∑ x ∈ S, m x) + if e ∈ S then 1 else 0 := by simp
          by_cases heS : e ∈ S
          · have hu : left e = u := (Finset.mem_filter.mp heS).2
            rw [ite_eq_left heS] at hle_split
            change ∑ x ∈ S, m' x ≤ mL u + 1 at hle_split
            dsimp only [S] at hle_split
            subst hu; omega
          · rw [ite_eq_right heS, add_zero] at hle_split
            dsimp only [S] at hle_split
            exact hle_split.trans (hm_degL u)
        have htot : ∑ x : E, m' x = ∑ x : E, m x := by
          have hf_er : f ∈ Finset.univ.erase e := Finset.mem_erase.mpr ⟨hfe, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ m' (Finset.mem_univ e),
            ← Finset.add_sum_erase _ m (Finset.mem_univ e),
            ← Finset.add_sum_erase _ m' hf_er, ← Finset.add_sum_erase _ m hf_er]
          simp only [m', ↓reduceIte, hfe, hm0, hmf1]
          have hrest : ∑ x ∈ (Finset.univ.erase e).erase f,
              (if x = e then 1 else if x = f then 0 else m x) =
              ∑ x ∈ (Finset.univ.erase e).erase f, m x :=
            Finset.sum_congr rfl fun x hx => by
              have hxf := Finset.ne_of_mem_erase hx
              have hxe := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
              simp [hxe, hxf]
          rw [hrest]; omega
        have hfree_inc : ∑ x ∈ free, m' x = (∑ x ∈ free, m x) + 1 := by
          rw [← Finset.add_sum_erase _ m' he, ← Finset.add_sum_erase _ m he]
          simp only [m', ↓reduceIte, hm0, zero_add]
          have hrest : ∑ x ∈ free.erase e, (if x = e then 1 else if x = f then 0 else m x) =
              ∑ x ∈ free.erase e, m x :=
            Finset.sum_congr rfl fun x hx => by
              have hxe := Finset.ne_of_mem_erase hx
              have hxf : x ≠ f := fun h => hfnf (h ▸ Finset.mem_of_mem_erase hx)
              simp [hxe, hxf]
          rw [hrest]; omega
        have hopt2 := (hm_opt m' hcap' hsum_L (fun v => by rw [hsum_R v]; exact hm_degR v)).2 htot
        omega
  -- Slot-charging transfer from omitted positive-weight free edges to selected free edges.
  let Omit : Finset E := free.filter fun e => m e = 0 ∧ 0 < halfWt e
  let Sel : Finset E := free.filter fun e => 0 < m e
  let chooseLeft : E → Prop := fun e =>
    mL (left e) = 2 ∧ ∀ f : E, left f = left e → 0 < m f → f ∈ free
  let OmitL : Finset E := Omit.filter chooseLeft
  let OmitR : Finset E := Omit.filter fun e => ¬ chooseLeft e
  have hOmitR_sat : ∀ e ∈ OmitR,
      mR (right e) = 2 ∧ ∀ f : E, right f = right e → 0 < m f → f ∈ free := by
    intro e he
    obtain ⟨heO, hnotL⟩ := Finset.mem_filter.mp he
    obtain ⟨hef, hm0, hpos⟩ := Finset.mem_filter.mp heO
    exact (homit_sat e hef hm0 hpos).resolve_left hnotL
  -- Every omitted edge distributes `2 * halfWt e` across the two slots at its chosen saturated end.
  have hdistL : ∑ e ∈ OmitL, 2 * halfWt e =
      ∑ f ∈ Sel, m f * ∑ e ∈ OmitL.filter (fun e => left e = left f), halfWt e := by
    calc ∑ e ∈ OmitL, 2 * halfWt e
        = ∑ e ∈ OmitL, (∑ f ∈ Sel.filter (fun f => left f = left e), m f) * halfWt e := by
            refine Finset.sum_congr rfl fun e he => ?_
            have hsatL := (Finset.mem_filter.mp he).2
            have hsum2 : ∑ f ∈ Sel.filter (fun f => left f = left e), m f = 2 := by
              rw [← hsatL.1]
              dsimp only [mL]
              refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
                fun f hf hnot => ?_
              have hlf : left f = left e := (Finset.mem_filter.mp hf).2
              by_contra hmne
              have hmf : 0 < m f := by omega
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsatL.2 f hlf hmf, hmf⟩, hlf⟩)
            rw [hsum2]
      _ = ∑ e ∈ OmitL, ∑ f ∈ Sel, if left e = left f then m f * halfWt e else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_mul, Finset.sum_filter]
            refine Finset.sum_congr rfl fun f _ => by
              by_cases h : left f = left e
              · rw [ite_eq_left h, ite_eq_left h.symm]
              · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      _ = ∑ f ∈ Sel, ∑ e ∈ OmitL, if left e = left f then m f * halfWt e else 0 := Finset.sum_comm
      _ = ∑ f ∈ Sel, m f * ∑ e ∈ OmitL.filter (fun e => left e = left f), halfWt e := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.sum_filter (s := OmitL), Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  have hdistR : ∑ e ∈ OmitR, 2 * halfWt e =
      ∑ f ∈ Sel, m f * ∑ e ∈ OmitR.filter (fun e => right e = right f), halfWt e := by
    calc ∑ e ∈ OmitR, 2 * halfWt e
        = ∑ e ∈ OmitR, (∑ f ∈ Sel.filter (fun f => right f = right e), m f) * halfWt e := by
            refine Finset.sum_congr rfl fun e he => ?_
            have hsatR := hOmitR_sat e he
            have hsum2 : ∑ f ∈ Sel.filter (fun f => right f = right e), m f = 2 := by
              rw [← hsatR.1]
              dsimp only [mR]
              refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
                fun f hf hnot => ?_
              have hrf : right f = right e := (Finset.mem_filter.mp hf).2
              by_contra hmne
              have hmf : 0 < m f := by omega
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsatR.2 f hrf hmf, hmf⟩, hrf⟩)
            rw [hsum2]
      _ = ∑ e ∈ OmitR, ∑ f ∈ Sel, if right e = right f then m f * halfWt e else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_mul, Finset.sum_filter]
            refine Finset.sum_congr rfl fun f _ => by
              by_cases h : right f = right e
              · rw [ite_eq_left h, ite_eq_left h.symm]
              · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      _ = ∑ f ∈ Sel, ∑ e ∈ OmitR, if right e = right f then m f * halfWt e else 0 := Finset.sum_comm
      _ = ∑ f ∈ Sel, m f * ∑ e ∈ OmitR.filter (fun e => right e = right f), halfWt e := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.sum_filter (s := OmitR), Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  -- Bound the transfer received at each selected edge `f ∈ Sel` from left and right endpoints.
  have hrecvL_bound : ∀ f ∈ Sel,
      m f * ∑ e ∈ OmitL.filter (fun e => left e = left f), halfWt e ≤
        if m f = 1 then (if degL (left f) = 2 then 0 else 2)
        else (if degL (left f) = 2 then 6 else 8) := by
    intro f hf
    obtain ⟨hff, hmf_pos⟩ := Finset.mem_filter.mp hf
    have hmf_le2 : m f ≤ 2 := by have := hm_cap f; simp [hff] at this; exact this
    have hdegf_ge : 2 ≤ degL (left f) := (hfree_deg f hff).1
    have hdegf_le : degL (left f) ≤ 3 := hsubL (left f)
    let TL := OmitL.filter fun e => left e = left f
    by_cases hTL0 : TL = ∅
    · simp only [TL] at hTL0; rw [hTL0, Finset.sum_empty, mul_zero]; exact Nat.zero_le _
    · obtain ⟨e₁, he₁⟩ := Finset.nonempty_iff_ne_empty.mpr hTL0
      obtain ⟨he1OL, hle1⟩ := Finset.mem_filter.mp he₁
      have hmLf2 : mL (left f) = 2 := by rw [← hle1]; exact (Finset.mem_filter.mp he1OL).2.1
      have hTL_sub : TL ⊆ (Finset.univ.filter fun e : E => left e = left f).erase f := by
        intro e he
        obtain ⟨heOL, hle⟩ := Finset.mem_filter.mp he
        have hm0 : m e = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp heOL).1).2.1
        have hne : e ≠ f := fun h => by rw [h] at hm0; omega
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩
      have hf_in : f ∈ Finset.univ.filter (fun e : E => left e = left f) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hmf_cases : m f = 1 ∨ m f = 2 := by omega
      rcases hmf_cases with h1 | h2
      · rw [h1, one_mul, ite_eq_left rfl]
        -- Since `m f = 1` and `mL (left f) = 2`, there is another edge `g ≠ f` at `left f` with `m g > 0`!
        have hex_g : ∃ g ∈ (Finset.univ.filter fun e : E => left e = left f).erase f, 0 < m g := by
          by_contra hall
          push Not at hall
          have hz : ∑ g ∈ (Finset.univ.filter fun e : E => left e = left f).erase f, m g = 0 :=
            Finset.sum_eq_zero fun g hg => by have := hall g hg; omega
          have hsum := hmLf2
          dsimp only [mL] at hsum
          rw [← Finset.add_sum_erase _ m hf_in, h1, hz] at hsum
          omega
        obtain ⟨g, hg, hmg⟩ := hex_g
        have hTL_sub2 : TL ⊆ ((Finset.univ.filter fun e : E => left e = left f).erase f).erase g := by
          intro e he
          have he1 := hTL_sub he
          have hm0 : m e = 0 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2.1
          have hneg : e ≠ g := fun h => by rw [h] at hm0; omega
          exact Finset.mem_erase.mpr ⟨hneg, he1⟩
        have hTL_card : TL.card ≤ degL (left f) - 2 := by
          calc TL.card ≤ (((Finset.univ.filter fun e : E => left e = left f).erase f).erase g).card :=
                Finset.card_le_card hTL_sub2
            _ = degL (left f) - 2 := by
                rw [Finset.card_erase_of_mem hg, Finset.card_erase_of_mem hf_in]; rfl
        by_cases hd2 : degL (left f) = 2
        · have h0 : TL.card = 0 := by omega
          change ∑ e ∈ TL, halfWt e ≤ _
          rw [Finset.card_eq_zero.mp h0, Finset.sum_empty, ite_eq_left hd2]
        · have hd3 : degL (left f) = 3 := by omega
          rw [ite_eq_right hd2]
          have hle2 : ∀ e ∈ TL, halfWt e ≤ 2 := fun e he => by
            have hle := (Finset.mem_filter.mp he).2
            dsimp only [halfWt]
            split_ifs with h1' h2' h3'
            · exfalso; rw [hle] at h2'; omega
            · exact le_rfl
            · exact Nat.zero_le _
            · exact Nat.zero_le _
          calc ∑ e ∈ TL, halfWt e ≤ ∑ _e ∈ TL, 2 := Finset.sum_le_sum hle2
            _ = TL.card * 2 := by simp
            _ ≤ 2 := by omega
      · rw [h2, ite_eq_right (by omega)]
        have hTL_card : TL.card ≤ degL (left f) - 1 := by
          calc TL.card ≤ ((Finset.univ.filter fun e : E => left e = left f).erase f).card :=
                Finset.card_le_card hTL_sub
            _ = degL (left f) - 1 := Finset.card_erase_of_mem hf_in
        by_cases hd2 : degL (left f) = 2
        · rw [ite_eq_left hd2]
          have hle3 : ∀ e ∈ TL, halfWt e ≤ 3 := fun e _ => by
            dsimp only [halfWt]; split_ifs <;> omega
          calc 2 * ∑ e ∈ TL, halfWt e ≤ 2 * ∑ _e ∈ TL, 3 :=
                Nat.mul_le_mul_left 2 (Finset.sum_le_sum hle3)
            _ = 2 * (TL.card * 3) := by simp
            _ ≤ 6 := by omega
        · have hd3 : degL (left f) = 3 := by omega
          rw [ite_eq_right hd2]
          have hle2 : ∀ e ∈ TL, halfWt e ≤ 2 := fun e he => by
            have hle := (Finset.mem_filter.mp he).2
            dsimp only [halfWt]
            split_ifs with h1' h2' h3'
            · exfalso; rw [hle] at h2'; omega
            · exact le_rfl
            · exact Nat.zero_le _
            · exact Nat.zero_le _
          calc 2 * ∑ e ∈ TL, halfWt e ≤ 2 * ∑ _e ∈ TL, 2 :=
                Nat.mul_le_mul_left 2 (Finset.sum_le_sum hle2)
            _ = 2 * (TL.card * 2) := by simp
            _ ≤ 8 := by omega
  have hrecvR_bound : ∀ f ∈ Sel,
      m f * ∑ e ∈ OmitR.filter (fun e => right e = right f), halfWt e ≤
        if m f = 1 then (if degR (right f) = 2 then 0 else 2)
        else (if degR (right f) = 2 then 6 else 8) := by
    intro f hf
    obtain ⟨hff, hmf_pos⟩ := Finset.mem_filter.mp hf
    have hmf_le2 : m f ≤ 2 := by have := hm_cap f; simp [hff] at this; exact this
    have hdegf_ge : 2 ≤ degR (right f) := (hfree_deg f hff).2
    have hdegf_le : degR (right f) ≤ 3 := hsubR (right f)
    let TR := OmitR.filter fun e => right e = right f
    by_cases hTR0 : TR = ∅
    · simp only [TR] at hTR0; rw [hTR0, Finset.sum_empty, mul_zero]; exact Nat.zero_le _
    · obtain ⟨e₁, he₁⟩ := Finset.nonempty_iff_ne_empty.mpr hTR0
      obtain ⟨he1OR, hre1⟩ := Finset.mem_filter.mp he₁
      have hmRf2 : mR (right f) = 2 := by rw [← hre1]; exact (hOmitR_sat e₁ he1OR).1
      have hTR_sub : TR ⊆ (Finset.univ.filter fun e : E => right e = right f).erase f := by
        intro e he
        obtain ⟨heOR, hre⟩ := Finset.mem_filter.mp he
        have hm0 : m e = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp heOR).1).2.1
        have hne : e ≠ f := fun h => by rw [h] at hm0; omega
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hre⟩⟩
      have hf_in : f ∈ Finset.univ.filter (fun e : E => right e = right f) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hmf_cases : m f = 1 ∨ m f = 2 := by omega
      rcases hmf_cases with h1 | h2
      · rw [h1, one_mul, ite_eq_left rfl]
        have hex_g : ∃ g ∈ (Finset.univ.filter fun e : E => right e = right f).erase f, 0 < m g := by
          by_contra hall
          push Not at hall
          have hz : ∑ g ∈ (Finset.univ.filter fun e : E => right e = right f).erase f, m g = 0 :=
            Finset.sum_eq_zero fun g hg => by have := hall g hg; omega
          have hsum := hmRf2
          dsimp only [mR] at hsum
          rw [← Finset.add_sum_erase _ m hf_in, h1, hz] at hsum
          omega
        obtain ⟨g, hg, hmg⟩ := hex_g
        have hTR_sub2 : TR ⊆ ((Finset.univ.filter fun e : E => right e = right f).erase f).erase g := by
          intro e he
          have he1 := hTR_sub he
          have hm0 : m e = 0 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2.1
          have hneg : e ≠ g := fun h => by rw [h] at hm0; omega
          exact Finset.mem_erase.mpr ⟨hneg, he1⟩
        have hTR_card : TR.card ≤ degR (right f) - 2 := by
          calc TR.card ≤ (((Finset.univ.filter fun e : E => right e = right f).erase f).erase g).card :=
                Finset.card_le_card hTR_sub2
            _ = degR (right f) - 2 := by
                rw [Finset.card_erase_of_mem hg, Finset.card_erase_of_mem hf_in]; rfl
        by_cases hd2 : degR (right f) = 2
        · have h0 : TR.card = 0 := by omega
          change ∑ e ∈ TR, halfWt e ≤ _
          rw [Finset.card_eq_zero.mp h0, Finset.sum_empty, ite_eq_left hd2]
        · have hd3 : degR (right f) = 3 := by omega
          rw [ite_eq_right hd2]
          have hle2 : ∀ e ∈ TR, halfWt e ≤ 2 := fun e he => by
            have hre := (Finset.mem_filter.mp he).2
            dsimp only [halfWt]
            split_ifs with h1' h2' h3'
            · exfalso; rw [hre] at h2'; omega
            · exact le_rfl
            · exact Nat.zero_le _
            · exact Nat.zero_le _
          calc ∑ e ∈ TR, halfWt e ≤ ∑ _e ∈ TR, 2 := Finset.sum_le_sum hle2
            _ = TR.card * 2 := by simp
            _ ≤ 2 := by omega
      · rw [h2, ite_eq_right (by omega)]
        have hTR_card : TR.card ≤ degR (right f) - 1 := by
          calc TR.card ≤ ((Finset.univ.filter fun e : E => right e = right f).erase f).card :=
                Finset.card_le_card hTR_sub
            _ = degR (right f) - 1 := Finset.card_erase_of_mem hf_in
        by_cases hd2 : degR (right f) = 2
        · rw [ite_eq_left hd2]
          have hle3 : ∀ e ∈ TR, halfWt e ≤ 3 := fun e _ => by
            dsimp only [halfWt]; split_ifs <;> omega
          calc 2 * ∑ e ∈ TR, halfWt e ≤ 2 * ∑ _e ∈ TR, 3 :=
                Nat.mul_le_mul_left 2 (Finset.sum_le_sum hle3)
            _ = 2 * (TR.card * 3) := by simp
            _ ≤ 6 := by omega
        · have hd3 : degR (right f) = 3 := by omega
          rw [ite_eq_right hd2]
          have hle2 : ∀ e ∈ TR, halfWt e ≤ 2 := fun e he => by
            have hre := (Finset.mem_filter.mp he).2
            dsimp only [halfWt]
            split_ifs with h1' h2' h3'
            · exfalso; rw [hre] at h2'; omega
            · exact le_rfl
            · exact Nat.zero_le _
            · exact Nat.zero_le _
          calc 2 * ∑ e ∈ TR, halfWt e ≤ 2 * ∑ _e ∈ TR, 2 :=
                Nat.mul_le_mul_left 2 (Finset.sum_le_sum hle2)
            _ = 2 * (TR.card * 2) := by simp
            _ ≤ 8 := by omega
  -- Combine self weight + left transfer + right transfer ≤ `9 * m f` on every `f ∈ Sel`.
  have hper_sel : ∀ f ∈ Sel,
      2 * halfWt f +
      m f * (∑ e ∈ OmitL.filter (fun e => left e = left f), halfWt e) +
      m f * (∑ e ∈ OmitR.filter (fun e => right e = right f), halfWt e) ≤ 9 * m f := by
    intro f hf
    obtain ⟨hff, hmf_pos⟩ := Finset.mem_filter.mp hf
    have hmf_le2 : m f ≤ 2 := by have := hm_cap f; simp [hff] at this; exact this
    have hdL_ge : 2 ≤ degL (left f) := (hfree_deg f hff).1
    have hdR_ge : 2 ≤ degR (right f) := (hfree_deg f hff).2
    have hdL_le : degL (left f) ≤ 3 := hsubL (left f)
    have hdR_le : degR (right f) ≤ 3 := hsubR (right f)
    have hL := hrecvL_bound f hf
    have hR := hrecvR_bound f hf
    have hwf : 2 * halfWt f =
        if degL (left f) = 2 ∧ degR (right f) = 2 then 6
        else if (degL (left f) = 2 ∧ degR (right f) = 3) ∨
                (degL (left f) = 3 ∧ degR (right f) = 2) then 4
        else 0 := by
      dsimp only [halfWt]; simp only [hff, ↓reduceIte]; split_ifs <;> rfl
    rw [hwf]
    have hmf_cases : m f = 1 ∨ m f = 2 := by omega
    have hdL_cases : degL (left f) = 2 ∨ degL (left f) = 3 := by omega
    have hdR_cases : degR (right f) = 2 ∨ degR (right f) = 3 := by omega
    rcases hmf_cases with hmf | hmf <;> rcases hdL_cases with hdL | hdL <;>
      rcases hdR_cases with hdR | hdR <;>
      (rw [hmf, hdL] at hL; rw [hmf, hdR] at hR; rw [hmf, hdL, hdR]; split_ifs at hL hR ⊢ <;> omega)
  -- Assemble the full sum over `free = Sel ∪ Omit ∪ (zero-weight omitted)`.
  have hfree_split : ∑ e ∈ free, 2 * halfWt e =
      (∑ f ∈ Sel, 2 * halfWt f) + (∑ e ∈ OmitL, 2 * halfWt e) + (∑ e ∈ OmitR, 2 * halfWt e) := by
    have hOmit_eq : ∑ e ∈ Omit, 2 * halfWt e =
        (∑ e ∈ OmitL, 2 * halfWt e) + (∑ e ∈ OmitR, 2 * halfWt e) := by
      rw [← Finset.sum_filter_add_sum_filter_not Omit chooseLeft]
    have hSel_Omit : ∑ e ∈ free, 2 * halfWt e =
        (∑ f ∈ Sel, 2 * halfWt f) + (∑ e ∈ Omit, 2 * halfWt e) := by
      rw [← Finset.sum_filter_add_sum_filter_not free (fun e => 0 < m e)]
      congr 1
      have hsubO : Omit ⊆ free.filter (fun e => ¬ 0 < m e) := fun e he => by
        obtain ⟨hff, hm0, _⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨hff, by omega⟩
      symm
      refine Finset.sum_subset hsubO fun e he hnot => ?_
      obtain ⟨hff, hnp⟩ := Finset.mem_filter.mp he
      have hm0 : m e = 0 := by omega
      have hhw0 : halfWt e = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hff, hm0, by omega⟩)
      simp [hhw0]
    rw [hSel_Omit, hOmit_eq, add_assoc]
  have hsum_sel_m : ∑ f ∈ Sel, 9 * m f = 9 * ((M₁ ∩ free).card + (M₂ ∩ free).card) := by
    rw [← Finset.mul_sum, ← hsum_free]
    congr 1
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot => ?_
    have : ¬ 0 < m e := fun h => hnot (Finset.mem_filter.mpr ⟨he, h⟩)
    omega
  rw [← hsum_wt, hfree_split, hdistL, hdistR, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← hsum_sel_m]
  exact Finset.sum_le_sum hper_sel

end PairedBipartiteMatchings

/-! ## Section 3: Well-Founded Averaged Pair-Descent Principle -/

section AveragedPairDescent

/-- In any linearly ordered additive commutative group, `0 ≤ k • x` with `0 < k` implies `0 ≤ x`. -/
private lemma nonneg_of_nsmul_nonneg {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {k : ℕ} (hk : 0 < k) {x : α} (h : 0 ≤ k • x) : 0 ≤ x := by
  by_contra hlt
  have hx : x < 0 := not_le.mp hlt
  have hneg : ∀ n : ℕ, 0 < n → n • x < 0 := by
    intro n
    induction n with
    | zero => intro h0; omega
    | succ n ih =>
      intro _
      by_cases hn0 : n = 0
      · subst hn0; simpa using hx
      · rw [succ_nsmul]
        exact add_neg (ih (by omega)) hx
  exact not_lt_of_ge h (hneg k hk)

/-- **Well-Founded Averaged Pair-Descent Lemma:**
For any functions `D, Φ : Finset Elem → α` into a linearly ordered additive commutative group `α`,
if `Φ ∅ ≤ D ∅` and for every nonempty finite set `F` either:
- there is a strictly smaller child `F'` with `Φ F - Φ F' ≤ D F - D F'`, or
- there is a nonempty finite index set `I` assigning to each `i ∈ I` two strictly smaller
  children `(F₁ i, F₂ i)` and a gain `gain i` with `D (F₁ i) + D (F₂ i) + gain i ≤ D F + D F`
  and `0 ≤ ∑ i ∈ I, (gain i + Φ (F₁ i) + Φ (F₂ i) - (Φ F + Φ F))`,
then `Φ F ≤ D F` for every finite set `F`. -/
theorem averaged_pair_descent
    {Elem ι α : Type*} [DecidableEq Elem] [DecidableEq ι]
    [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    (D Φ : Finset Elem → α)
    (hEmpty : Φ ∅ ≤ D ∅)
    (hStep : ∀ F : Finset Elem, F.Nonempty →
      (∃ F' : Finset Elem, F'.card < F.card ∧ Φ F - Φ F' ≤ D F - D F') ∨
      (∃ (I : Finset ι) (F₁ F₂ : ι → Finset Elem) (gain : ι → α),
        I.Nonempty ∧
        (∀ i ∈ I, (F₁ i).card < F.card ∧ (F₂ i).card < F.card) ∧
        (∀ i ∈ I, D (F₁ i) + D (F₂ i) + gain i ≤ D F + D F) ∧
        0 ≤ ∑ i ∈ I, (gain i + Φ (F₁ i) + Φ (F₂ i) - (Φ F + Φ F)))) :
    ∀ F : Finset Elem, Φ F ≤ D F := by
  intro F
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    by_cases hne : F.Nonempty
    · rcases hStep F hne with ⟨F', hlt, hdrop⟩ | ⟨I, F₁, F₂, gain, hIne, hlt, hD, hsum⟩
      · have hIH : Φ F' ≤ D F' := ih F'.card (hcard ▸ hlt) F' rfl
        have hadd := add_le_add hdrop hIH
        simpa [sub_add_cancel] using hadd
      · have hterm : ∀ i ∈ I,
            gain i + Φ (F₁ i) + Φ (F₂ i) - (Φ F + Φ F) ≤ (D F - Φ F) + (D F - Φ F) := by
          intro i hi
          have h1 : Φ (F₁ i) ≤ D (F₁ i) := ih (F₁ i).card (hcard ▸ (hlt i hi).1) (F₁ i) rfl
          have h2 : Φ (F₂ i) ≤ D (F₂ i) := ih (F₂ i).card (hcard ▸ (hlt i hi).2) (F₂ i) rfl
          have h3 : gain i + Φ (F₁ i) + Φ (F₂ i) ≤ D F + D F := by
            calc gain i + Φ (F₁ i) + Φ (F₂ i)
                = Φ (F₁ i) + Φ (F₂ i) + gain i := by abel
              _ ≤ D (F₁ i) + D (F₂ i) + gain i := add_le_add (add_le_add h1 h2) le_rfl
              _ ≤ D F + D F := hD i hi
          have h4 := sub_le_sub_right h3 (Φ F + Φ F)
          have hEq : (D F + D F) - (Φ F + Φ F) = (D F - Φ F) + (D F - Φ F) := by abel
          exact hEq ▸ h4
        have hle_const : (0 : α) ≤ I.card • ((D F - Φ F) + (D F - Φ F)) := by
          calc (0 : α) ≤ ∑ i ∈ I, (gain i + Φ (F₁ i) + Φ (F₂ i) - (Φ F + Φ F)) := hsum
            _ ≤ ∑ _i ∈ I, ((D F - Φ F) + (D F - Φ F)) := Finset.sum_le_sum hterm
            _ = I.card • ((D F - Φ F) + (D F - Φ F)) := Finset.sum_const _
        have h2nn : (0 : α) ≤ 2 • (D F - Φ F) := by
          have h1 := nonneg_of_nsmul_nonneg (Finset.card_pos.mpr hIne) hle_const
          simpa [two_nsmul] using h1
        have hnn : (0 : α) ≤ D F - Φ F := nonneg_of_nsmul_nonneg (by omega : 0 < 2) h2nn
        exact sub_nonneg.mp hnn
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact hEmpty

end AveragedPairDescent

end DATG.Core.CoupledMatching
