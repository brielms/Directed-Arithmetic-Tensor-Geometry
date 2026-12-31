/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.ListColoring
import Mathlib.Tactic

/-!
# DATG.Core.HypergraphTransversals — Haxell's Hypergraph Matchability & Independent Transversals

Purely combinatorial formalization of Penny Haxell's augmenting-tree matching theory for finite
bipartite hypergraphs and vertex-partitioned graphs, with bridges to `DATG.Core.ListColoring`:

## Scholarly Attribution
- **P. E. Haxell (1995)**, *A condition for matchability in hypergraphs*, Graphs Combin.
  11(3):245–248.
- **P. E. Haxell (2001)**, *A note on vertex list colouring*, Combin. Probab. Comput.
  10(4):345–347.
- **P. Hall (1935)**, *On representatives of subsets*, J. London Math. Soc. 10:26–30 (recovered at
  `r = 2`).
- **R. Aharoni & P. E. Haxell (2000)**, *Hall's theorem for hypergraphs*, J. Graph Theory
  35(2):83–88 (context on hypergraph Hall conditions; the results here are completely
  combinatorial and require no algebraic topology).
- **B. Reed (1999)**, *The list colouring constants*, J. Graph Theory 31(2):149–153 (local
  color-degree list-coloring problem).
- **N. Alon (1988)**, *The linear arboricity of graphs*, Israel J. Math. 62:311–325;
  **R. Yuster (1997)**, *Independent transversals in r-partite graphs*, Discrete Math.
  176:255–261; **T. Szabó & G. Tardos (2006)**, *Extremal problems for transversals in graphs
  with bounded degree*, Combinatorica 26(3):333–351 (sharpness of the `2Δ - 1` threshold).

## Main Results
1. **Master Augmenting-Tree Engine (`Section 2`):** `haxell_matchable_of_avoiding_sets` proves
   existence of an `A`-saturating matching in any finite bipartite hypergraph satisfying the
   alternating-set avoidance condition via a base-`(m + 2)` potential on alternating lists.
2. **Haxell's (1995) Hypergraph Hall & Domination Theorems (`Section 3`):**
   - `haxell_matchable_of_edge_domination` & `haxell_matchable_of_domNum_ge`.
   - `haxell_matchable_of_edge_overlap` (weighted minimum-overlap generalization).
   - `haxell_bipartite_hypergraph_matchable` (`r`-bounded hypergraphs:
     `τ(H(A₀)) ≥ (2r - 3)(|A₀| - 1) + 1` for every nonempty `A₀ ⊆ A`).
   - `hall_marriage_of_haxell` (`r = 2` specialization recovering Hall's Marriage Theorem).
   - `haxell_matchable_of_conflict_degree` (conflict-degree specialization).
3. **Haxell's (1995/2001) `2Δ` Independent Transversal Theorems (`Section 4`):**
   - `haxell_indepTransversal_of_no_small_dominating` & `haxell_indepTransversal_of_deg_sum`.
   - `haxell_two_delta_independent_transversal` & `haxell_two_delta_with_one_small_block`.
4. **Core Corollaries & Sharpness Witnesses (`Section 5`):**
   - `strong_chromatic_le_two_delta` (independent transversal for any partition with parts of size
     `≥ 2Δ`; note that decomposing all vertices into `2Δ` disjoint transversals simultaneously is
     the open strong-chromatic-number conjecture, whereas Haxell (2004) proved `3Δ - 1` in general).
   - `exists_disjoint_indepTransversals` (`t` disjoint independent transversals when parts have
     size `≥ 2Δ + t - 1`).
   - `listColoring_of_local_color_degree` (Haxell 2001 bridge to `DATG.Core.ListColoring`).
   - `twoPowWitness_no_indepTransversal`, `haxell_2delta_sub_one_fails_delta_one`,
     `haxell_2delta_sub_one_fails` (`Δ = 2`, 4 parts of size 3), and
     `haxell_complete_bipartite_delta_fails`.
-/

namespace DATG.Core.HypergraphTransversals

open scoped BigOperators Classical
open DATG.Core.ListColoring

/-! ## Section 1: Bipartite Hypergraphs, Matchings, Transversals & Domination -/

section HypergraphAPI

/-- A finite bipartite hypergraph with left vertex type `A`, right vertex type `B`, and edge label
type `E`: each hyperedge `e ∈ edges` meets `A` in exactly one vertex `left e` and meets `B` in the
finite subset `right e`. Parallel hyperedges (distinct labels with the same incidence) are allowed.
-/
structure BipartiteHypergraph (A B E : Type*) where
  edges : Finset E
  left : E → A
  right : E → Finset B

variable {A B E : Type*}

/-- Every edge meets `B` in at most `r - 1` vertices (total edge size `≤ r`). -/
def IsBounded (H : BipartiteHypergraph A B E) (r : ℕ) : Prop :=
  ∀ e ∈ H.edges, (H.right e).card ≤ r - 1

/-- Every edge meets `B` in exactly `s` vertices (so the hypergraph is `(s + 1)`-uniform). -/
def IsUniformRight (H : BipartiteHypergraph A B E) (s : ℕ) : Prop :=
  ∀ e ∈ H.edges, (H.right e).card = s

/-- A subset `C ⊆ B` is a transversal (vertex cover) of a family `F` of subsets of `B` if it meets
every set in `F`. Note that if `∅ ∈ F`, then no transversal exists. -/
def IsTransversal (F : Finset (Finset B)) (C : Finset B) : Prop :=
  ∀ S ∈ F, (S ∩ C).Nonempty

/-- The transversal number `τ(F) ∈ ℕ∞`, equal to `⊤` when `∅ ∈ F` (no finite transversal exists). -/
noncomputable def transversalNumber (F : Finset (Finset B)) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ C : Finset B, IsTransversal F C ∧ (C.card : ℕ∞) = n}

theorem le_transversalNumber_iff {F : Finset (Finset B)} {k : ℕ} :
    ((k : ℕ) : ℕ∞) ≤ transversalNumber F ↔ ∀ C : Finset B, IsTransversal F C → k ≤ C.card := by
  unfold transversalNumber
  rw [le_sInf_iff]
  constructor
  · intro h C hC
    exact Nat.cast_le.mp (h (C.card : ℕ∞) ⟨C, hC, rfl⟩)
  · rintro h n ⟨C, hC, rfl⟩
    exact Nat.cast_le.mpr (h C hC)

/-- The projected hypergraph `H(A₀) = {right e | e ∈ H.edges, left e ∈ A₀}` on `B`. -/
def BipartiteHypergraph.proj [DecidableEq A] [DecidableEq B] (H : BipartiteHypergraph A B E)
    (A₀ : Finset A) : Finset (Finset B) :=
  (H.edges.filter fun e => H.left e ∈ A₀).image H.right

theorem mem_proj [DecidableEq A] [DecidableEq B] {H : BipartiteHypergraph A B E}
    {A₀ : Finset A} {S : Finset B} :
    S ∈ H.proj A₀ ↔ ∃ e ∈ H.edges, H.left e ∈ A₀ ∧ H.right e = S := by
  simp [BipartiteHypergraph.proj, and_assoc]

/-- A partial hypergraph matching: a subset `M ⊆ H.edges` whose elements cover distinct vertices
of `A` and have pairwise disjoint right-hand sides in `B`. -/
def IsHypergraphMatching (H : BipartiteHypergraph A B E) (M : Finset E) : Prop :=
  M ⊆ H.edges ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, H.left e₁ = H.left e₂ → e₁ = e₂) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint (H.right e₁) (H.right e₂))

/-- An `A`-saturating matching of `H`: a hypergraph matching covering every vertex of `A`. -/
def IsASaturatingMatching (H : BipartiteHypergraph A B E) (M : Finset E) : Prop :=
  IsHypergraphMatching H M ∧ ∀ a : A, ∃ e ∈ M, H.left e = a

/-- Existence of an `A`-saturating matching in `H`. -/
def HasASaturatingMatching (H : BipartiteHypergraph A B E) : Prop :=
  ∃ M : Finset E, IsASaturatingMatching H M

theorem IsHypergraphMatching.card_image_left [DecidableEq A] {H : BipartiteHypergraph A B E}
    {M : Finset E} (hM : IsHypergraphMatching H M) :
    (M.image H.left).card = M.card :=
  Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => hM.2.1 e₁ he₁ e₂ he₂ heq

theorem IsASaturatingMatching.card_eq [Fintype A] [DecidableEq A]
    {H : BipartiteHypergraph A B E} {M : Finset E} (hM : IsASaturatingMatching H M) :
    M.card = Fintype.card A := by
  rw [← hM.1.card_image_left]
  have himg : M.image H.left = Finset.univ := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact hM.2 a
  rw [himg, Finset.card_univ]

theorem hasASaturatingMatching_iff_rep [Fintype A] [DecidableEq E]
    (H : BipartiteHypergraph A B E) :
    HasASaturatingMatching H ↔
      ∃ f : A → E, (∀ a : A, f a ∈ H.edges ∧ H.left (f a) = a) ∧
        (∀ a₁ a₂ : A, a₁ ≠ a₂ → Disjoint (H.right (f a₁)) (H.right (f a₂))) := by
  constructor
  · rintro ⟨M, hM, hsat⟩
    refine ⟨fun a => (hsat a).choose, ?_, ?_⟩
    · intro a
      exact ⟨hM.1 (hsat a).choose_spec.1, (hsat a).choose_spec.2⟩
    · intro a₁ a₂ hne
      have h1 := (hsat a₁).choose_spec
      have h2 := (hsat a₂).choose_spec
      apply hM.2.2 _ h1.1 _ h2.1
      intro heq
      apply hne
      rw [← h1.2, ← h2.2, heq]
  · rintro ⟨f, hf, hdisj⟩
    refine ⟨Finset.univ.image f, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
      exact (hf a).1
    · intro e₁ he₁ e₂ he₂ heq
      rcases Finset.mem_image.mp he₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨a₂, _, rfl⟩
      rw [(hf a₁).2, (hf a₂).2] at heq
      rw [heq]
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_image.mp he₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨a₂, _, rfl⟩
      have ha : a₁ ≠ a₂ := fun heq => hne (congrArg f heq)
      exact hdisj a₁ a₂ ha
    · intro a
      exact ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, (hf a).2⟩

/-- An edge set `D` dominates an edge `e` if `right e` intersects `right f` for some `f ∈ D`. -/
def IsDominatingEdgeSet (H : BipartiteHypergraph A B E) (D : Finset E) (e : E) : Prop :=
  ∃ f ∈ D, ¬ Disjoint (H.right e) (H.right f)

/-- An edge set `D ⊆ H.edges` dominates a left vertex subset `A₀` if it dominates every edge of
`H` incident to `A₀`. -/
def DominatesLeftSet (H : BipartiteHypergraph A B E) (D : Finset E) (A₀ : Finset A) : Prop :=
  D ⊆ H.edges ∧ ∀ e ∈ H.edges, H.left e ∈ A₀ → IsDominatingEdgeSet H D e

/-- Minimum size of an edge set in `H` dominating `A₀` (`⊤` if none exists). -/
noncomputable def dominationNumber (H : BipartiteHypergraph A B E) (A₀ : Finset A) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ D : Finset E, DominatesLeftSet H D A₀ ∧ (D.card : ℕ∞) = n}

theorem le_dominationNumber_iff {H : BipartiteHypergraph A B E} {A₀ : Finset A} {k : ℕ} :
    ((k : ℕ) : ℕ∞) ≤ dominationNumber H A₀ ↔
      ∀ D : Finset E, DominatesLeftSet H D A₀ → k ≤ D.card := by
  unfold dominationNumber
  rw [le_sInf_iff]
  constructor
  · intro h D hD
    exact Nat.cast_le.mp (h (D.card : ℕ∞) ⟨D, hD, rfl⟩)
  · rintro h n ⟨D, hD, rfl⟩
    exact Nat.cast_le.mpr (h D hD)

theorem IsUniformRight.isBounded {H : BipartiteHypergraph A B E} {r : ℕ}
    (hunif : IsUniformRight H (r - 1)) : IsBounded H r :=
  fun e he => le_of_eq (hunif e he)

end HypergraphAPI

/-! ## Section 2: Haxell's (1995) Augmenting-Tree Engine & Master Matchability Theorem -/

section AugmentingTreeEngine

/-- Base-`(m + 2)` potential function padded on the right with `m + 1`. Extending a list by a digit
`d' ≤ m` strictly decreases `potAux`, and replacing a list entry by a strictly smaller digit and
truncating after that position also strictly decreases `potAux`. -/
private def potAux (m : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | s + 1, [] => (m + 1) * (m + 2) ^ s + potAux m s []
  | s + 1, d :: ds => d * (m + 2) ^ s + potAux m s ds

private lemma potAux_lt_pow (m : ℕ) :
    ∀ (s : ℕ) (ds : List ℕ), (∀ d ∈ ds, d ≤ m) → potAux m s ds < (m + 2) ^ s
  | 0, _, _ => by simp [potAux]
  | s + 1, [], _ => by
    have ih := potAux_lt_pow m s [] (by simp)
    simp only [potAux, pow_succ]
    have hsum : (m + 1) * (m + 2) ^ s + (m + 2) ^ s = (m + 2) ^ s * (m + 2) := by ring
    omega
  | s + 1, d :: ds, hds => by
    have hd : d ≤ m := hds d (List.mem_cons_self ..)
    have ih := potAux_lt_pow m s ds (fun x hx => hds x (List.mem_cons_of_mem d hx))
    have hmul : d * (m + 2) ^ s ≤ m * (m + 2) ^ s := Nat.mul_le_mul_right _ hd
    simp only [potAux, pow_succ]
    have hsum : (m + 1) * (m + 2) ^ s + (m + 2) ^ s = (m + 2) ^ s * (m + 2) := by ring
    have hmul' : d * (m + 2) ^ s ≤ (m + 1) * (m + 2) ^ s :=
      Nat.mul_le_mul_right _ (by omega)
    omega

private lemma potAux_append_lt (m : ℕ) :
    ∀ (s : ℕ) (ds : List ℕ) (d' : ℕ),
      ds.length < s → d' ≤ m → (∀ d ∈ ds, d ≤ m) →
      potAux m s (ds ++ [d']) < potAux m s ds
  | 0, _, _, hlen, _, _ => by omega
  | s + 1, [], d', _, hd', _ => by
    have h1 := potAux_lt_pow m s [d'] (by simp [hd'])
    simp only [List.nil_append, potAux]
    have hmul : (d' + 1) * (m + 2) ^ s ≤ (m + 1) * (m + 2) ^ s :=
      Nat.mul_le_mul_right _ (by omega)
    have hstep : d' * (m + 2) ^ s + (m + 2) ^ s = (d' + 1) * (m + 2) ^ s := by ring
    omega
  | s + 1, d :: ds, d', hlen, hd', hds => by
    simp only [List.cons_append, potAux]
    have hlen' : ds.length < s := by simp at hlen; omega
    have hds' : ∀ x ∈ ds, x ≤ m := fun x hx => hds x (List.mem_cons_of_mem d hx)
    have ih := potAux_append_lt m s ds d' hlen' hd' hds'
    omega

private lemma potAux_take_snoc_lt (m : ℕ) :
    ∀ (s : ℕ) (ds : List ℕ) (j d' : ℕ) (hj : j < ds.length),
      ds.length ≤ s → d' < ds[j] →
      potAux m s (ds.take j ++ [d']) < potAux m s ds
  | 0, _, _, _, hj, hlen, _ => by omega
  | s + 1, [], _, _, hj, _, _ => by simp at hj
  | s + 1, d :: ds, 0, d', _, _, hd' => by
    simp only [List.take_zero, List.nil_append, potAux, List.getElem_cons_zero] at hd' ⊢
    have h1 := potAux_lt_pow m s [] (by simp)
    have hmul : (d' + 1) * (m + 2) ^ s ≤ d * (m + 2) ^ s :=
      Nat.mul_le_mul_right _ (by omega)
    have hstep : d' * (m + 2) ^ s + (m + 2) ^ s = (d' + 1) * (m + 2) ^ s := by ring
    omega
  | s + 1, d :: ds, j + 1, d', hj, hlen, hd' => by
    simp only [List.take_succ_cons, List.cons_append, potAux]
    have hj' : j < ds.length := by simp at hj; omega
    have hlen' : ds.length ≤ s := by simp at hlen; omega
    have hd'' : d' < ds[j] := by simpa using hd'
    have ih := potAux_take_snoc_lt m s ds j d' hj' hlen' hd''
    omega

variable {A B E : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- Matching edges in `M` whose right-hand sides intersect `right e`. -/
private def blockOf (H : BipartiteHypergraph A B E) (M : Finset E) (e : E) : Finset E :=
  M.filter fun f => ¬ Disjoint (H.right f) (H.right e)

omit [DecidableEq A] [DecidableEq E] in
private lemma mem_blockOf {H : BipartiteHypergraph A B E} {M : Finset E} {e f : E} :
    f ∈ blockOf H M e ↔ f ∈ M ∧ ¬ Disjoint (H.right f) (H.right e) := by
  simp [blockOf]

/-- Sequence of blocking-set cardinalities along an alternating list `L`. -/
private def blockSizes (H : BipartiteHypergraph A B E) (M : Finset E) (L : List E) : List ℕ :=
  L.map fun e => (blockOf H M e).card

/-- Union of all blocking sets along an alternating list `L`. -/
private def blockUnion (H : BipartiteHypergraph A B E) (M : Finset E) (L : List E) : Finset E :=
  L.toFinset.biUnion (blockOf H M)

/-- Haxell's `M`-alternating edge list rooted at an unmatched vertex `a₀ ∈ A`. -/
private structure IsAltList (H : BipartiteHypergraph A B E) (M : Finset E) (a₀ : A)
    (L : List E) : Prop where
  mem_edges : ∀ i (hi : i < L.length), L[i] ∈ H.edges
  left_covered : ∀ i (hi : i < L.length),
    H.left L[i] = a₀ ∨ ∃ j : ℕ, ∃ hj : j < i,
      ∃ f ∈ blockOf H M (L[j]'(lt_trans hj hi)), H.left f = H.left L[i]
  pairwise_disj : ∀ i j (hi : i < L.length) (hj : j < L.length),
    i ≠ j → Disjoint (H.right L[i]) (H.right L[j])
  disj_prev_blocks : ∀ i j (hi : i < L.length) (hj : j < i),
    ∀ f ∈ blockOf H M (L[j]'(lt_trans hj hi)), Disjoint (H.right L[i]) (H.right f)
  blocks_nonempty : ∀ i (hi : i < L.length), (blockOf H M L[i]).Nonempty

omit [DecidableEq A] [DecidableEq E] in
private lemma IsAltList.blocks_disjoint {H : BipartiteHypergraph A B E} {M : Finset E} {a₀ : A}
    {L : List E} (hL : IsAltList H M a₀ L) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hne : i ≠ j) :
    Disjoint (blockOf H M L[i]) (blockOf H M L[j]) := by
  rw [Finset.disjoint_left]
  intro f hfi hfj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdisj := hL.disj_prev_blocks j i hj hlt f hfi
    exact (mem_blockOf.mp hfj).2 hdisj.symm
  · have hdisj := hL.disj_prev_blocks i j hi hgt f hfj
    exact (mem_blockOf.mp hfi).2 hdisj.symm

omit [DecidableEq A] [DecidableEq E] in
private lemma IsAltList.nodup {H : BipartiteHypergraph A B E} {M : Finset E} {a₀ : A}
    {L : List E} (hL : IsAltList H M a₀ L) : L.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  have hval : (L[i.1]'i.2) = (L[j.1]'j.2) := hij
  have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  have hdisj := hL.pairwise_disj i.1 j.1 i.2 j.2 hne'
  rw [hval] at hdisj
  have hright : H.right (L[j.1]'j.2) = ∅ := disjoint_self.mp hdisj
  obtain ⟨f, hf⟩ := hL.blocks_nonempty j.1 j.2
  have hnd := (mem_blockOf.mp hf).2
  rw [hright] at hnd
  exact hnd (Finset.disjoint_empty_right _)

omit [DecidableEq A] in
private lemma blockUnion_subset {H : BipartiteHypergraph A B E} {M : Finset E}
    {L : List E} : blockUnion H M L ⊆ M := by
  intro f hf
  rcases Finset.mem_biUnion.mp hf with ⟨e, _, hfe⟩
  exact (mem_blockOf.mp hfe).1

omit [DecidableEq A] in
private lemma IsAltList.blockUnion_card_eq_sum {H : BipartiteHypergraph A B E} {M : Finset E}
    {a₀ : A} {L : List E} (hL : IsAltList H M a₀ L) :
    (blockUnion H M L).card = (blockSizes H M L).sum := by
  have hpair : (L.toFinset : Set E).PairwiseDisjoint (blockOf H M) := by
    intro e₁ he₁ e₂ he₂ hne
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he₁)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he₂)
    have hij : i ≠ j := fun h => hne (by subst h; rfl)
    exact hL.blocks_disjoint hi hj hij
  have hsum_finset : (blockUnion H M L).card = ∑ e ∈ L.toFinset, (blockOf H M e).card := by
    exact Finset.card_biUnion hpair
  rw [hsum_finset, List.sum_toFinset _ hL.nodup]
  rfl

omit [DecidableEq A] in
private lemma IsAltList.length_le_blockUnion_card {H : BipartiteHypergraph A B E} {M : Finset E}
    {a₀ : A} {L : List E} (hL : IsAltList H M a₀ L) :
    L.length ≤ (blockUnion H M L).card := by
  rw [hL.blockUnion_card_eq_sum]
  have hge : ∀ i (hi : i < L.length), 1 ≤ (blockOf H M L[i]).card :=
    fun i hi => Finset.card_pos.mpr (hL.blocks_nonempty i hi)
  have haux : ∀ (xs : List E), (∀ e ∈ xs, 1 ≤ (blockOf H M e).card) →
      xs.length ≤ (xs.map fun e => (blockOf H M e).card).sum := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hx := hxs x (List.mem_cons_self ..)
      have hrest := ih (fun e he => hxs e (List.mem_cons_of_mem x he))
      omega
  apply haux
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  exact hge i hi

omit [DecidableEq A] in
private lemma IsAltList.length_le_card {H : BipartiteHypergraph A B E} {M : Finset E} {a₀ : A}
    {L : List E} (hL : IsAltList H M a₀ L) :
    L.length ≤ M.card :=
  hL.length_le_blockUnion_card.trans (Finset.card_le_card blockUnion_subset)

omit [DecidableEq A] [DecidableEq E] in
private lemma blockSizes_le_card {H : BipartiteHypergraph A B E} {M : Finset E}
    {L : List E} : ∀ d ∈ blockSizes H M L, d ≤ M.card := by
  intro d hd
  rcases List.mem_map.mp hd with ⟨e, _, rfl⟩
  exact Finset.card_le_card (Finset.filter_subset _ M)

omit [DecidableEq A] [DecidableEq E] in
private lemma blockSizes_length {H : BipartiteHypergraph A B E} {M : Finset E}
    {L : List E} : (blockSizes H M L).length = L.length := by
  simp [blockSizes]

omit [DecidableEq A] in
/-- Given a matching `M` missing `a₀`, a valid `M`-alternating list `L`, and a free edge `e`
whose left endpoint lies in `{a₀} ∪ left '' blockUnion(M, L)` and whose right side avoids all of
`M` and `L`, either `M` can be strictly enlarged by 1, or swapping in `e` produces a same-size
matching `M'` missing `a₀` and an alternating list `L'` strictly beating `blockSizes M L` at some
position `j < L.length`. -/
private theorem haxell_augment_step (H : BipartiteHypergraph A B E) (a₀ : A) (m : ℕ) :
    ∀ (k : ℕ) (M : Finset E) (L : List E) (e : E),
      L.length = k →
      IsHypergraphMatching H M →
      M.card = m →
      (∀ g ∈ M, H.left g ≠ a₀) →
      IsAltList H M a₀ L →
      e ∈ H.edges →
      (H.left e = a₀ ∨ ∃ g ∈ blockUnion H M L, H.left g = H.left e) →
      (∀ g ∈ M, Disjoint (H.right e) (H.right g)) →
      (∀ i (hi : i < L.length), Disjoint (H.right e) (H.right L[i])) →
      (∃ M₁ : Finset E, IsHypergraphMatching H M₁ ∧ M₁.card = m + 1) ∨
      (∃ (M₁ : Finset E) (L₁ : List E) (j d' : ℕ) (hj : j < (blockSizes H M L).length),
        IsHypergraphMatching H M₁ ∧ M₁.card = m ∧ (∀ g ∈ M₁, H.left g ≠ a₀) ∧
        IsAltList H M₁ a₀ L₁ ∧
        blockSizes H M₁ L₁ = (blockSizes H M L).take j ++ [d'] ∧
        d' < (blockSizes H M L)[j]) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro M L e hk hM hMcard ha₀ hL he hleft hdisjM hdisjL
    rcases hleft with hroot | ⟨f, hfC, hfeq⟩
    · -- Free edge hits the unmatched root `a₀`: enlarge `M` directly.
      left
      have he_notM : e ∉ M := fun hmem => ha₀ e hmem hroot
      refine ⟨insert e M, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hgM
        · exact he
        · exact hM.1 hgM
      · intro g₁ hg₁ g₂ hg₂ hgEq
        rcases Finset.mem_insert.mp hg₁ with rfl | hg₁M <;>
          rcases Finset.mem_insert.mp hg₂ with rfl | hg₂M
        · rfl
        · exfalso; exact ha₀ g₂ hg₂M (hgEq.symm.trans hroot)
        · exfalso; exact ha₀ g₁ hg₁M (hgEq.trans hroot)
        · exact hM.2.1 g₁ hg₁M g₂ hg₂M hgEq
      · intro g₁ hg₁ g₂ hg₂ hne
        rcases Finset.mem_insert.mp hg₁ with rfl | hg₁M <;>
          rcases Finset.mem_insert.mp hg₂ with rfl | hg₂M
        · exact (hne rfl).elim
        · exact hdisjM g₂ hg₂M
        · exact (hdisjM g₁ hg₁M).symm
        · exact hM.2.2 g₁ hg₁M g₂ hg₂M hne
      · rw [Finset.card_insert_of_notMem he_notM, hMcard]
    · -- Free edge shares its left vertex with `f ∈ blockOf H M L[j]` for some `j < L.length`.
      rcases Finset.mem_biUnion.mp hfC with ⟨ej, hej_mem, hfej⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hej_mem)
      have hfM : f ∈ M := (mem_blockOf.mp hfej).1
      have hne_ef : e ≠ f := fun heq => by
        have hd := hdisjL j hj
        rw [heq] at hd
        exact (mem_blockOf.mp hfej).2 hd
      have he_not_erase : e ∉ M.erase f := by
        intro hmem
        have heM : e ∈ M := Finset.mem_of_mem_erase hmem
        exact hne_ef (hM.2.1 e heM f hfM hfeq.symm)
      let M' : Finset E := insert e (M.erase f)
      have hM' : IsHypergraphMatching H M' := by
        refine ⟨?_, ?_, ?_⟩
        · intro g hg
          rcases Finset.mem_insert.mp hg with rfl | hg'
          · exact he
          · exact hM.1 (Finset.mem_of_mem_erase hg')
        · intro g₁ hg₁ g₂ hg₂ hgEq
          rcases Finset.mem_insert.mp hg₁ with rfl | hg₁' <;>
            rcases Finset.mem_insert.mp hg₂ with rfl | hg₂'
          · rfl
          · exfalso
            have hg₂M := Finset.mem_of_mem_erase hg₂'
            have hgf : g₂ = f := hM.2.1 g₂ hg₂M f hfM (hgEq.symm.trans hfeq.symm)
            exact (Finset.mem_erase.mp hg₂').1 hgf
          · exfalso
            have hg₁M := Finset.mem_of_mem_erase hg₁'
            have hgf : g₁ = f := hM.2.1 g₁ hg₁M f hfM (hgEq.trans hfeq.symm)
            exact (Finset.mem_erase.mp hg₁').1 hgf
          · exact hM.2.1 g₁ (Finset.mem_of_mem_erase hg₁') g₂ (Finset.mem_of_mem_erase hg₂') hgEq
        · intro g₁ hg₁ g₂ hg₂ hne
          rcases Finset.mem_insert.mp hg₁ with rfl | hg₁' <;>
            rcases Finset.mem_insert.mp hg₂ with rfl | hg₂'
          · exact (hne rfl).elim
          · exact hdisjM g₂ (Finset.mem_of_mem_erase hg₂')
          · exact (hdisjM g₁ (Finset.mem_of_mem_erase hg₁')).symm
          · exact hM.2.2 g₁ (Finset.mem_of_mem_erase hg₁') g₂ (Finset.mem_of_mem_erase hg₂') hne
      have hM'card : M'.card = m := by
        rw [Finset.card_insert_of_notMem he_not_erase, Finset.card_erase_of_mem hfM, hMcard]
        have hmpos : 1 ≤ m := by rw [← hMcard]; exact Finset.card_pos.mpr ⟨f, hfM⟩
        omega
      have ha₀' : ∀ g ∈ M', H.left g ≠ a₀ := by
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg'
        · rw [← hfeq]; exact ha₀ f hfM
        · exact ha₀ g (Finset.mem_of_mem_erase hg')
      have hblock_eq_lt : ∀ i (hi : i < j),
          blockOf H M' (L[i]'(lt_trans hi hj)) = blockOf H M (L[i]'(lt_trans hi hj)) := by
        intro i hi
        have hil : i < L.length := lt_trans hi hj
        ext g
        simp only [mem_blockOf, M', Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, hgM⟩, hnd⟩
          · exact (hnd (hdisjL i hil)).elim
          · exact ⟨hgM, hnd⟩
        · rintro ⟨hgM, hnd⟩
          have hgf : g ≠ f := fun heq => by
            subst heq
            have hdisj := hL.blocks_disjoint hil hj (ne_of_lt hi)
            exact Finset.disjoint_left.mp hdisj (mem_blockOf.mpr ⟨hgM, hnd⟩) hfej
          exact ⟨Or.inr ⟨hgf, hgM⟩, hnd⟩
      have hblock_eq_j : blockOf H M' L[j] = (blockOf H M L[j]).erase f := by
        ext g
        simp only [mem_blockOf, M', Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hgf, hgM⟩, hnd⟩
          · exact (hnd (hdisjL j hj)).elim
          · exact ⟨hgf, hgM, hnd⟩
        · rintro ⟨hgf, hgM, hnd⟩
          exact ⟨Or.inr ⟨hgf, hgM⟩, hnd⟩
      let Lpre : List E := L.take j
      have hLpre_len : Lpre.length = j := by
        simp [Lpre, List.length_take, Nat.min_eq_left (le_of_lt hj)]
      have hLpre_get : ∀ i (hi : i < Lpre.length),
          Lpre[i] = L[i]'(lt_trans (hLpre_len ▸ hi) hj) := by
        intro i hi
        simp [Lpre, List.getElem_take]
      have hLpre_alt : IsAltList H M' a₀ Lpre := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          rw [hLpre_get i hi]
          exact hL.mem_edges i (lt_trans (hLpre_len ▸ hi) hj)
        · intro i hi
          rw [hLpre_get i hi]
          rcases hL.left_covered i (lt_trans (hLpre_len ▸ hi) hj) with hr | ⟨i', hi', g, hg, hgEq⟩
          · exact Or.inl hr
          · refine Or.inr ⟨i', hi', g, ?_, hgEq⟩
            have hi'lt : i' < Lpre.length := lt_trans hi' hi
            rw [hLpre_get i' hi'lt, hblock_eq_lt i' (lt_trans hi' (hLpre_len ▸ hi))]
            exact hg
        · intro i₁ i₂ hi₁ hi₂ hne
          rw [hLpre_get i₁ hi₁, hLpre_get i₂ hi₂]
          exact hL.pairwise_disj i₁ i₂ (lt_trans (hLpre_len ▸ hi₁) hj)
            (lt_trans (hLpre_len ▸ hi₂) hj) hne
        · intro i₁ i₂ hi₁ hi₂ g hg
          rw [hLpre_get i₁ hi₁]
          rw [hLpre_get i₂ (lt_trans hi₂ hi₁),
            hblock_eq_lt i₂ (lt_trans hi₂ (hLpre_len ▸ hi₁))] at hg
          exact hL.disj_prev_blocks i₁ i₂ (lt_trans (hLpre_len ▸ hi₁) hj) hi₂ g hg
        · intro i hi
          rw [hLpre_get i hi, hblock_eq_lt i (hLpre_len ▸ hi)]
          exact hL.blocks_nonempty i (lt_trans (hLpre_len ▸ hi) hj)
      have hbs_pre : blockSizes H M' Lpre = (blockSizes H M L).take j := by
        apply List.ext_getElem
        · simp [blockSizes, hLpre_len, List.length_take, Nat.min_eq_left (le_of_lt hj)]
        · intro i hi₁ hi₂
          have hi : i < Lpre.length := by simpa [blockSizes] using hi₁
          have hget : (blockSizes H M' Lpre)[i] = (blockOf H M' Lpre[i]).card := by
            simp [blockSizes]
          have hget2 : ((blockSizes H M L).take j)[i] =
              (blockOf H M (L[i]'(lt_trans (hLpre_len ▸ hi) hj))).card := by
            simp [blockSizes, List.getElem_take]
          rw [hget, hget2, hLpre_get i hi, hblock_eq_lt i (hLpre_len ▸ hi)]
      by_cases hrem : ((blockOf H M L[j]).erase f).Nonempty
      · -- Subcase 2a: blocking set at `j` shrinks but remains nonempty.
        right
        let Lj : List E := Lpre ++ [L[j]]
        have hLj_len : Lj.length = j + 1 := by simp [Lj, hLpre_len]
        have hLj_get_lt : ∀ i (hi : i < j), Lj[i]'(by omega) = L[i]'(lt_trans hi hj) := by
          intro i hi
          simp only [Lj]
          rw [List.getElem_append_left (by omega)]
          exact hLpre_get i (by omega)
        have hLj_get_eq : Lj[j]'(by omega) = L[j] := by
          simp [Lj, List.getElem_append_right, hLpre_len]
        have hLj_alt : IsAltList H M' a₀ Lj := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro i hi
            by_cases hij : i < j
            · rw [hLj_get_lt i hij]; exact hL.mem_edges i (lt_trans hij hj)
            · have hi_eq : i = j := by omega
              subst hi_eq; rw [hLj_get_eq]; exact hL.mem_edges i hj
          · intro i hi
            by_cases hij : i < j
            · rw [hLj_get_lt i hij]
              rcases hL.left_covered i (lt_trans hij hj) with hr | ⟨i', hi', g, hg, hgEq⟩
              · exact Or.inl hr
              · refine Or.inr ⟨i', hi', g, ?_, hgEq⟩
                rw [hLj_get_lt i' (lt_trans hi' hij), hblock_eq_lt i' (lt_trans hi' hij)]
                exact hg
            · have hi_eq : i = j := by omega
              subst hi_eq; rw [hLj_get_eq]
              rcases hL.left_covered i hj with hr | ⟨i', hi', g, hg, hgEq⟩
              · exact Or.inl hr
              · refine Or.inr ⟨i', hi', g, ?_, hgEq⟩
                rw [hLj_get_lt i' hi', hblock_eq_lt i' hi']
                exact hg
          · intro i₁ i₂ hi₁ hi₂ hne
            have hget_any : ∀ t (ht : t < Lj.length), Lj[t] = L[t]'(by omega) := by
              intro t ht
              by_cases htj : t < j
              · exact hLj_get_lt t htj
              · have : t = j := by omega
                subst this; exact hLj_get_eq
            rw [hget_any i₁ hi₁, hget_any i₂ hi₂]
            exact hL.pairwise_disj i₁ i₂ (by omega) (by omega) hne
          · intro i₁ i₂ hi₁ hi₂ g hg
            have hi₂_lt : i₂ < j := by omega
            have hget_any : ∀ t (ht : t < Lj.length), Lj[t] = L[t]'(by omega) := by
              intro t ht
              by_cases htj : t < j
              · exact hLj_get_lt t htj
              · have : t = j := by omega
                subst this; exact hLj_get_eq
            rw [hget_any i₁ hi₁]
            rw [hLj_get_lt i₂ hi₂_lt, hblock_eq_lt i₂ hi₂_lt] at hg
            exact hL.disj_prev_blocks i₁ i₂ (by omega) hi₂ g hg
          · intro i hi
            by_cases hij : i < j
            · rw [hLj_get_lt i hij, hblock_eq_lt i hij]
              exact hL.blocks_nonempty i (lt_trans hij hj)
            · have hi_eq : i = j := by omega
              subst hi_eq; rw [hLj_get_eq, hblock_eq_j]
              exact hrem
        have hlt_card : ((blockOf H M L[j]).erase f).card < (blockOf H M L[j]).card :=
          Finset.card_erase_lt_of_mem hfej
        have hj_bs : j < (blockSizes H M L).length := by simpa [blockSizes] using hj
        refine ⟨M', Lj, j, ((blockOf H M L[j]).erase f).card, hj_bs, hM', hM'card, ha₀',
          hLj_alt, ?_, ?_⟩
        · change (Lpre ++ [L[j]]).map (fun x => (blockOf H M' x).card) = _
          rw [List.map_append]
          change blockSizes H M' Lpre ++ [(blockOf H M' L[j]).card] = _
          rw [hbs_pre, hblock_eq_j]
        · simpa [blockSizes] using hlt_card
      · -- Subcase 2b: blocking set at `j` becomes empty, so `L[j]` is free for `(M', Lpre)`.
        rw [Finset.not_nonempty_iff_eq_empty] at hrem
        have hdisjM' : ∀ g ∈ M', Disjoint (H.right L[j]) (H.right g) := by
          intro g hg
          rcases Finset.mem_insert.mp hg with rfl | hg'
          · exact (hdisjL j hj).symm
          · by_contra hnd
            have hgM : g ∈ M := Finset.mem_of_mem_erase hg'
            have hgf : g ≠ f := (Finset.mem_erase.mp hg').1
            have hg_blk : g ∈ (blockOf H M L[j]).erase f :=
              Finset.mem_erase.mpr ⟨hgf, mem_blockOf.mpr ⟨hgM, fun h => hnd h.symm⟩⟩
            rw [hrem] at hg_blk
            exact Finset.notMem_empty g hg_blk
        have hleft_Lj : H.left L[j] = a₀ ∨ ∃ g ∈ blockUnion H M' Lpre, H.left g = H.left L[j] := by
          rcases hL.left_covered j hj with hr | ⟨i', hi', g, hg, hgEq⟩
          · exact Or.inl hr
          · refine Or.inr ⟨g, ?_, hgEq⟩
            refine Finset.mem_biUnion.mpr ⟨Lpre[i']'(by omega), ?_, ?_⟩
            · exact List.mem_toFinset.mpr (List.getElem_mem _)
            · rw [hLpre_get i' (by omega), hblock_eq_lt i' hi']
              exact hg
        have hdisjLpre : ∀ i (hi : i < Lpre.length), Disjoint (H.right L[j]) (H.right Lpre[i]) := by
          intro i hi
          rw [hLpre_get i hi]
          exact hL.pairwise_disj j i hj (lt_trans (hLpre_len ▸ hi) hj) (ne_of_gt (hLpre_len ▸ hi))
        have hjk : j < k := hk ▸ hj
        rcases ih j hjk M' Lpre L[j] hLpre_len hM' hM'card ha₀' hLpre_alt (hL.mem_edges j hj)
          hleft_Lj hdisjM' hdisjLpre with hbig | ⟨M₁, L₁, j', d', hj', hM₁, hM₁card, ha₀₁,
            hL₁, hbs₁, hd'⟩
        · exact Or.inl hbig
        · right
          have hj'_lt_j : j' < j := by
            rw [hbs_pre, List.length_take] at hj'
            omega
          have hj'_bs : j' < (blockSizes H M L).length := by
            have : j < (blockSizes H M L).length := by simpa [blockSizes] using hj
            omega
          refine ⟨M₁, L₁, j', d', hj'_bs, hM₁, hM₁card, ha₀₁, hL₁, ?_, ?_⟩
          · rw [hbs₁, hbs_pre, List.take_take, Nat.min_eq_left (le_of_lt hj'_lt_j)]
          · have hd'' : d' < ((blockSizes H M L).take j)[j']'(by rw [← hbs_pre]; exact hj') := by
              simpa only [hbs_pre] using hd'
            simpa only [List.getElem_take] using hd''

omit [DecidableEq A] in
/-- **Master Combinatorial Matchability Theorem (Haxell 1995 Engine):**
If for every nonempty `A₀ ⊆ A` and every pair of disjoint edge sets `T, C ⊆ H.edges` with
`|T| ≤ |C| = |A₀| - 1` such that every edge of `T` meets `C` and every edge of `C` meets `T` on `B`,
there exists an edge `e ∈ H.edges` with `left e ∈ A₀` whose right-hand side is disjoint from
`(⋃_{t ∈ T} right t) ∪ (⋃_{f ∈ C} right f)`, then `H` admits an `A`-saturating matching. -/
theorem haxell_matchable_of_avoiding_sets [Fintype A] (H : BipartiteHypergraph A B E)
    (havoid : ∀ (A₀ : Finset A), A₀.Nonempty →
      ∀ (T C : Finset E), T ⊆ H.edges → C ⊆ H.edges → Disjoint T C →
        T.card ≤ C.card → C.card + 1 = A₀.card →
        (∀ f ∈ C, ∃ t ∈ T, ¬ Disjoint (H.right f) (H.right t)) →
        (∀ t ∈ T, ∃ f ∈ C, ¬ Disjoint (H.right t) (H.right f)) →
        ∃ e ∈ H.edges, H.left e ∈ A₀ ∧
          Disjoint (H.right e) (T.biUnion H.right ∪ C.biUnion H.right)) :
    HasASaturatingMatching H := by
  by_contra hno
  -- Choose a partial matching `M` of maximum cardinality `m`.
  let matchCards : Finset ℕ := (H.edges.powerset.filter (IsHypergraphMatching H)).image Finset.card
  have hmc_ne : matchCards.Nonempty := by
    refine ⟨0, Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩,
      Finset.card_empty⟩⟩
    refine ⟨Finset.empty_subset _, by simp, by simp⟩
  let m : ℕ := matchCards.max' hmc_ne
  have hm_mem : m ∈ matchCards := Finset.max'_mem matchCards hmc_ne
  have hm_max : ∀ M₁ : Finset E, IsHypergraphMatching H M₁ → M₁.card ≤ m := by
    intro M₁ hM₁
    exact Finset.le_max' matchCards M₁.card
      (Finset.mem_image.mpr ⟨M₁, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM₁.1, hM₁⟩, rfl⟩)
  rcases Finset.mem_image.mp hm_mem with ⟨M₀, hM₀f, hM₀card⟩
  have hM₀ : IsHypergraphMatching H M₀ := (Finset.mem_filter.mp hM₀f).2
  have hex_miss : ∀ (M : Finset E), IsHypergraphMatching H M → ∃ a₀ : A, ∀ g ∈ M, H.left g ≠ a₀ := by
    intro M hM
    by_contra h
    push Not at h
    exact hno ⟨M, hM, h⟩
  -- Prove by strong induction on `potAux m m (blockSizes H M L)` that no valid `(M, L)` exists.
  have hcontra : ∀ (p : ℕ) (M : Finset E) (a₀ : A) (L : List E),
      potAux m m (blockSizes H M L) = p →
      IsHypergraphMatching H M → M.card = m → (∀ g ∈ M, H.left g ≠ a₀) →
      IsAltList H M a₀ L → False := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro M a₀ L hp hM hMcard ha₀ hL
      let T : Finset E := L.toFinset
      let C : Finset E := blockUnion H M L
      let A₀ : Finset A := insert a₀ (C.image H.left)
      have hT_sub : T ⊆ H.edges := by
        intro e he
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he)
        exact hL.mem_edges i hi
      have hC_sub_M : C ⊆ M := blockUnion_subset
      have hC_sub : C ⊆ H.edges := hC_sub_M.trans hM.1
      have hT_le_C : T.card ≤ C.card := by
        rw [List.toFinset_card_of_nodup hL.nodup]
        exact hL.length_le_blockUnion_card
      have ha₀_not_img : a₀ ∉ C.image H.left := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨g, hgC, hgEq⟩
        exact ha₀ g (hC_sub_M hgC) hgEq
      have hA₀_card : C.card + 1 = A₀.card := by
        have himg : (C.image H.left).card = C.card :=
          Finset.card_image_of_injOn fun g₁ hg₁ g₂ hg₂ hEq =>
            hM.2.1 g₁ (hC_sub_M hg₁) g₂ (hC_sub_M hg₂) hEq
        rw [show A₀ = insert a₀ (C.image H.left) from rfl,
          Finset.card_insert_of_notMem ha₀_not_img, himg]
      have hC_hits_T : ∀ f ∈ C, ∃ t ∈ T, ¬ Disjoint (H.right f) (H.right t) := by
        intro f hf
        rcases Finset.mem_biUnion.mp hf with ⟨t, htT, hft⟩
        exact ⟨t, htT, (mem_blockOf.mp hft).2⟩
      have hT_disj_C : Disjoint T C := by
        rw [Finset.disjoint_left]
        intro x hxT hxC
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxT)
        have hxiM : L[i] ∈ M := hC_sub_M hxC
        rcases hL.left_covered i hi with hr | ⟨j, hj, f, hf, hfEq⟩
        · exact ha₀ L[i] hxiM hr
        · have hfM : f ∈ M := (mem_blockOf.mp hf).1
          have hfeq : f = L[i] := hM.2.1 f hfM L[i] hxiM hfEq
          subst hfeq
          have hdisj := hL.disj_prev_blocks i j hi hj L[i] hf
          have hright : H.right L[i] = ∅ := disjoint_self.mp hdisj
          obtain ⟨g, hg⟩ := hL.blocks_nonempty i hi
          have hnd := (mem_blockOf.mp hg).2
          rw [hright] at hnd
          exact hnd (Finset.disjoint_empty_right _)
      have hT_hits_C : ∀ t ∈ T, ∃ f ∈ C, ¬ Disjoint (H.right t) (H.right f) := by
        intro t ht
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ht)
        obtain ⟨f, hf⟩ := hL.blocks_nonempty i hi
        exact ⟨f, Finset.mem_biUnion.mpr ⟨L[i], ht, hf⟩, fun h => (mem_blockOf.mp hf).2 h.symm⟩
      obtain ⟨e, he, heA₀, heDisj⟩ := havoid A₀ ⟨a₀, Finset.mem_insert_self _ _⟩ T C
        hT_sub hC_sub hT_disj_C hT_le_C hA₀_card hC_hits_T hT_hits_C
      have heDisjT : ∀ t ∈ T, Disjoint (H.right e) (H.right t) := fun t ht =>
        heDisj.mono_right (Finset.subset_union_left.trans' (Finset.subset_biUnion_of_mem _ ht))
      have heDisjC : ∀ f ∈ C, Disjoint (H.right e) (H.right f) := fun f hf =>
        heDisj.mono_right (Finset.subset_union_right.trans' (Finset.subset_biUnion_of_mem _ hf))
      have hdisjL : ∀ i (hi : i < L.length), Disjoint (H.right e) (H.right L[i]) := fun i hi =>
        heDisjT L[i] (List.mem_toFinset.mpr (List.getElem_mem hi))
      by_cases hne : (blockOf H M e).Nonempty
      · -- Case A: extend `L` by `e`, strictly decreasing `potAux`.
        let L' : List E := L ++ [e]
        have hL'_alt : IsAltList H M a₀ L' := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro i hi
            by_cases hil : i < L.length
            · simp only [L']; rw [List.getElem_append_left hil]; exact hL.mem_edges i hil
            · have hi_eq : i = L.length := by simp [L'] at hi; omega
              subst hi_eq; simp [L', he]
          · intro i hi
            by_cases hil : i < L.length
            · simp only [L']; rw [List.getElem_append_left hil]
              rcases hL.left_covered i hil with hr | ⟨j, hj, f, hf, hfEq⟩
              · exact Or.inl hr
              · refine Or.inr ⟨j, hj, f, ?_, hfEq⟩
                rw [List.getElem_append_left (lt_trans hj hil)]; exact hf
            · have hi_eq : i = L.length := by simp [L'] at hi; omega
              subst hi_eq
              simp only [L', List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
              rcases Finset.mem_insert.mp heA₀ with hr | hmem
              · exact Or.inl hr
              · rcases Finset.mem_image.mp hmem with ⟨f, hfC, hfEq⟩
                rcases Finset.mem_biUnion.mp hfC with ⟨t, htT, hft⟩
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp htT)
                refine Or.inr ⟨j, hj, f, ?_, hfEq⟩
                rw [List.getElem_append_left hj]; exact hft
          · intro i j hi hj hne_ij
            by_cases hil : i < L.length <;> by_cases hjl : j < L.length
            · simp only [L']; rw [List.getElem_append_left hil, List.getElem_append_left hjl]
              exact hL.pairwise_disj i j hil hjl hne_ij
            · have hj_eq : j = L.length := by simp [L'] at hj; omega
              subst hj_eq
              simp only [L', List.getElem_append_left hil, List.getElem_append_right le_rfl,
                Nat.sub_self, List.getElem_cons_zero]
              exact (hdisjL i hil).symm
            · have hi_eq : i = L.length := by simp [L'] at hi; omega
              subst hi_eq
              simp only [L', List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_cons_zero, List.getElem_append_left hjl]
              exact hdisjL j hjl
            · exfalso; simp [L'] at hi hj; omega
          · intro i j hi hj f hf
            have hjl : j < L.length := by simp [L'] at hi; omega
            simp only [L'] at hf ⊢
            rw [List.getElem_append_left hjl] at hf
            by_cases hil : i < L.length
            · rw [List.getElem_append_left hil]; exact hL.disj_prev_blocks i j hil hj f hf
            · have hi_eq : i = L.length := by simp [L'] at hi; omega
              subst hi_eq
              simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
              exact heDisjC f (Finset.mem_biUnion.mpr
                ⟨L[j], List.mem_toFinset.mpr (List.getElem_mem hjl), hf⟩)
          · intro i hi
            by_cases hil : i < L.length
            · simp only [L']; rw [List.getElem_append_left hil]; exact hL.blocks_nonempty i hil
            · have hi_eq : i = L.length := by simp [L'] at hi; omega
              subst hi_eq; simp [L', hne]
        have hlen_lt : (blockSizes H M L).length < m := by
          have h1 : L'.length ≤ M.card := hL'_alt.length_le_card
          rw [hMcard] at h1
          simp only [L', List.length_append, List.length_singleton] at h1
          rw [blockSizes_length]
          omega
        have hbs_L' : blockSizes H M L' = blockSizes H M L ++ [(blockOf H M e).card] := by
          simp [blockSizes, L']
        have hpot_lt : potAux m m (blockSizes H M L') < p := by
          rw [← hp, hbs_L']
          exact potAux_append_lt m m (blockSizes H M L) (blockOf H M e).card hlen_lt
            (hMcard ▸ Finset.card_le_card (Finset.filter_subset _ M))
            (fun d hd => hMcard ▸ blockSizes_le_card d hd)
        exact ih _ hpot_lt M a₀ L' rfl hM hMcard ha₀ hL'_alt
      · -- Case B: `e` is disjoint from all of `M`, invoke the augmenting step.
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hdisjM : ∀ g ∈ M, Disjoint (H.right e) (H.right g) := by
          intro g hg
          by_contra hnd
          have hmem : g ∈ blockOf H M e := mem_blockOf.mpr ⟨hg, fun h => hnd h.symm⟩
          rw [hne] at hmem
          exact Finset.notMem_empty g hmem
        have hleft_e : H.left e = a₀ ∨ ∃ g ∈ C, H.left g = H.left e := by
          rcases Finset.mem_insert.mp heA₀ with hr | hmem
          · exact Or.inl hr
          · rcases Finset.mem_image.mp hmem with ⟨g, hgC, hgEq⟩
            exact Or.inr ⟨g, hgC, hgEq⟩
        rcases haxell_augment_step H a₀ m L.length M L e rfl hM hMcard ha₀ hL he hleft_e hdisjM
          hdisjL with ⟨M₁, hM₁, hM₁card⟩ | ⟨M₁, L₁, j, d', hj, hM₁, hM₁card, ha₀₁, hL₁, hbs₁,
            hd'⟩
        · have hle := hm_max M₁ hM₁; omega
        · have hlen_le : (blockSizes H M L).length ≤ m := by
            rw [blockSizes_length, ← hMcard]
            exact hL.length_le_card
          have hpot_lt : potAux m m (blockSizes H M₁ L₁) < p := by
            rw [← hp, hbs₁]
            exact potAux_take_snoc_lt m m (blockSizes H M L) j d' hj hlen_le hd'
          exact ih _ hpot_lt M₁ a₀ L₁ rfl hM₁ hM₁card ha₀₁ hL₁
  obtain ⟨a₀, ha₀⟩ := hex_miss M₀ hM₀
  have hnil : IsAltList H M₀ a₀ [] := ⟨by simp, by simp, by simp, by simp, by simp⟩
  exact hcontra _ M₀ a₀ [] rfl hM₀ hM₀card ha₀ hnil

end AugmentingTreeEngine

/-! ## Section 3: Haxell's (1995) Hypergraph Hall, Domination & Overlap Theorems -/

section HypergraphHall

variable {A B E : Type*} [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [DecidableEq A] in
/-- **Haxell's (1995) Edge-Domination Matchability Theorem (Theorem 3):**
A finite bipartite hypergraph `H` admits an `A`-saturating matching if for every nonempty `A₀ ⊆ A`,
no subset `D ⊆ H.edges` of size `|D| ≤ 2(|A₀| - 1)` dominates `A₀`. -/
theorem haxell_matchable_of_edge_domination (H : BipartiteHypergraph A B E)
    (hdom : ∀ A₀ : Finset A, A₀.Nonempty →
      ∀ D : Finset E, D ⊆ H.edges → D.card ≤ 2 * (A₀.card - 1) → ¬ DominatesLeftSet H D A₀) :
    HasASaturatingMatching H := by
  apply haxell_matchable_of_avoiding_sets H
  intro A₀ hA₀ T C hT hC _ hTC hA₀card _ _
  let D : Finset E := T ∪ C
  have hD_sub : D ⊆ H.edges := Finset.union_subset hT hC
  have hD_card : D.card ≤ 2 * (A₀.card - 1) := by
    have h1 : D.card ≤ T.card + C.card := Finset.card_union_le T C
    omega
  have hnotdom := hdom A₀ hA₀ D hD_sub hD_card
  unfold DominatesLeftSet IsDominatingEdgeSet at hnotdom
  push Not at hnotdom
  obtain ⟨e, he, heA₀, hdisj⟩ := hnotdom hD_sub
  refine ⟨e, he, heA₀, ?_⟩
  rw [Finset.disjoint_left]
  intro b hbe hbU
  rcases Finset.mem_union.mp hbU with hbT | hbC
  · rcases Finset.mem_biUnion.mp hbT with ⟨f, hfT, hbf⟩
    exact Finset.disjoint_left.mp (hdisj f (Finset.mem_union_left C hfT)) hbe hbf
  · rcases Finset.mem_biUnion.mp hbC with ⟨f, hfC, hbf⟩
    exact Finset.disjoint_left.mp (hdisj f (Finset.mem_union_right T hfC)) hbe hbf

omit [DecidableEq A] in
/-- `dominationNumber` formulation of Haxell's (1995) edge-domination theorem. -/
theorem haxell_matchable_of_domNum_ge (H : BipartiteHypergraph A B E)
    (hdom : ∀ A₀ : Finset A, A₀.Nonempty →
      ((2 * A₀.card - 1 : ℕ) : ℕ∞) ≤ dominationNumber H A₀) :
    HasASaturatingMatching H := by
  apply haxell_matchable_of_edge_domination H
  intro A₀ hA₀ D _ hcard hD
  have hge := (le_dominationNumber_iff.mp (hdom A₀ hA₀)) D hD
  have hpos : 1 ≤ A₀.card := Finset.card_pos.mpr hA₀
  omega

/-- **Weighted Minimum-Overlap Generalization of Haxell (1995):**
If every edge `e ∈ H.edges` has `|right e| ≤ r - 1` (`r ≥ 2`), every pair of intersecting edges
meets in at least `j` vertices of `B` (`1 ≤ j ≤ r - 1`), and every nonempty `A₀ ⊆ A` satisfies
`τ(H(A₀)) ≥ (2r - 2 - j)(|A₀| - 1) + 1`, then `H` admits an `A`-saturating matching.
Setting `j = 1` recovers Haxell's (1995) `(2r - 3)(|A₀| - 1) + 1` theorem verbatim. -/
theorem haxell_matchable_of_edge_overlap (H : BipartiteHypergraph A B E)
    {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) (hjr : j ≤ r - 1) (hbdd : IsBounded H r)
    (hov : ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges,
      ¬ Disjoint (H.right e₁) (H.right e₂) → j ≤ (H.right e₁ ∩ H.right e₂).card)
    (hτ : ∀ A₀ : Finset A, A₀.Nonempty →
      ∀ C : Finset B, IsTransversal (H.proj A₀) C →
        (2 * r - 2 - j) * (A₀.card - 1) + 1 ≤ C.card) :
    HasASaturatingMatching H := by
  apply haxell_matchable_of_avoiding_sets H
  intro A₀ hA₀ T C hT hC _ hTC hA₀card hC_hits _
  let rightT : Finset B := T.biUnion H.right
  let rightU : Finset B := rightT ∪ C.biUnion H.right
  have hrightT_le : rightT.card ≤ (r - 1) * T.card := by
    calc rightT.card ≤ ∑ t ∈ T, (H.right t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ T, (r - 1) := Finset.sum_le_sum fun t ht => hbdd t (hT ht)
      _ = (r - 1) * T.card := by simp [Nat.mul_comm]
  have hdiff_le : (C.biUnion H.right \ rightT).card ≤ (r - 1 - j) * C.card := by
    have hsub : C.biUnion H.right \ rightT ⊆ C.biUnion (fun f => H.right f \ rightT) := by
      intro b hb
      rcases Finset.mem_sdiff.mp hb with ⟨hbC, hbNotT⟩
      rcases Finset.mem_biUnion.mp hbC with ⟨f, hfC, hbf⟩
      exact Finset.mem_biUnion.mpr ⟨f, hfC, Finset.mem_sdiff.mpr ⟨hbf, hbNotT⟩⟩
    calc (C.biUnion H.right \ rightT).card
        ≤ (C.biUnion fun f => H.right f \ rightT).card := Finset.card_le_card hsub
      _ ≤ ∑ f ∈ C, (H.right f \ rightT).card := Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ C, (r - 1 - j) := by
          apply Finset.sum_le_sum
          intro f hfC
          obtain ⟨t, htT, hnd⟩ := hC_hits f hfC
          have hinter_sub : H.right f ∩ H.right t ⊆ H.right f ∩ rightT :=
            Finset.inter_subset_inter_left (Finset.subset_biUnion_of_mem H.right htT)
          have hj_le : j ≤ (H.right f ∩ rightT).card :=
            (hov f (hC hfC) t (hT htT) hnd).trans (Finset.card_le_card hinter_sub)
          have hsplit := Finset.card_sdiff_add_card_inter (H.right f) rightT
          have hfbdd : (H.right f).card ≤ r - 1 := hbdd f (hC hfC)
          omega
      _ = (r - 1 - j) * C.card := by simp [Nat.mul_comm]
  have hrightU_le : rightU.card ≤ (2 * r - 2 - j) * (A₀.card - 1) := by
    have hunion : rightU = rightT ∪ (C.biUnion H.right \ rightT) := by
      ext b; simp [rightU]
    have hcard_u : rightU.card ≤ rightT.card + (C.biUnion H.right \ rightT).card := by
      rw [hunion]; exact Finset.card_union_le _ _
    have h1 : (r - 1) * T.card ≤ (r - 1) * C.card := Nat.mul_le_mul_left _ hTC
    have h2 : (r - 1) * C.card + (r - 1 - j) * C.card = (r - 1 + (r - 1 - j)) * C.card := by ring
    have h3 : r - 1 + (r - 1 - j) ≤ 2 * r - 2 - j := by omega
    have h4 : (r - 1 + (r - 1 - j)) * C.card ≤ (2 * r - 2 - j) * C.card :=
      Nat.mul_le_mul_right _ h3
    have hCeq : C.card = A₀.card - 1 := by omega
    rw [hCeq] at h1 h2 h4 hdiff_le
    omega
  have hnot_tr : ¬ IsTransversal (H.proj A₀) rightU := by
    intro htr
    have hge := hτ A₀ hA₀ rightU htr
    omega
  unfold IsTransversal at hnot_tr
  push Not at hnot_tr
  obtain ⟨S, hS, hSempty⟩ := hnot_tr
  obtain ⟨e, he, heA₀, rfl⟩ := mem_proj.mp hS
  refine ⟨e, he, heA₀, ?_⟩
  exact Finset.disjoint_iff_inter_eq_empty.mpr (by convert hSempty)

/-- **Haxell's (1995) Bipartite `r`-Bounded Hypergraph Matchability Theorem:**
Let `H = (A ∪ B, E)` be a finite bipartite hypergraph with `|right e| ≤ r - 1` for every edge
(`r ≥ 2`). If for every nonempty `A₀ ⊆ A`, every transversal of `H(A₀)` has size at least
`(2r - 3)(|A₀| - 1) + 1`, then `H` admits an `A`-saturating matching. -/
theorem haxell_bipartite_hypergraph_matchable (H : BipartiteHypergraph A B E)
    {r : ℕ} (hr : 2 ≤ r) (hbdd : IsBounded H r)
    (hτ : ∀ A₀ : Finset A, A₀.Nonempty →
      ∀ C : Finset B, IsTransversal (H.proj A₀) C →
        (2 * r - 3) * (A₀.card - 1) + 1 ≤ C.card) :
    HasASaturatingMatching H := by
  have hcoeff : 2 * r - 2 - 1 = 2 * r - 3 := by omega
  apply haxell_matchable_of_edge_overlap H (r := r) (j := 1) hr le_rfl (by omega) hbdd
  · intro e₁ _ e₂ _ hnd
    exact Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd)
  · intro A₀ hA₀ C hC
    rw [hcoeff]
    exact hτ A₀ hA₀ C hC

/-- `ℕ∞` transversal-number statement of Haxell's (1995) hypergraph matchability theorem. -/
theorem haxell_bipartite_hypergraph_matchable_enat (H : BipartiteHypergraph A B E)
    {r : ℕ} (hr : 2 ≤ r) (hbdd : IsBounded H r)
    (hτ : ∀ A₀ : Finset A, A₀.Nonempty →
      (((2 * r - 3) * (A₀.card - 1) + 1 : ℕ) : ℕ∞) ≤ transversalNumber (H.proj A₀)) :
    HasASaturatingMatching H :=
  haxell_bipartite_hypergraph_matchable H hr hbdd fun A₀ hA₀ C hC =>
    (le_transversalNumber_iff.mp (hτ A₀ hA₀)) C hC

/-- `(r - 1)`-right-uniform specialization of Haxell's (1995) hypergraph matchability theorem. -/
theorem haxell_bipartite_hypergraph_matchable_uniform (H : BipartiteHypergraph A B E)
    {r : ℕ} (hr : 2 ≤ r) (hunif : IsUniformRight H (r - 1))
    (hτ : ∀ A₀ : Finset A, A₀.Nonempty →
      ∀ C : Finset B, IsTransversal (H.proj A₀) C →
        (2 * r - 3) * (A₀.card - 1) + 1 ≤ C.card) :
    HasASaturatingMatching H :=
  haxell_bipartite_hypergraph_matchable H hr hunif.isBounded hτ

omit [DecidableEq E] in
/-- **Hall's Marriage Theorem (1935) as the `r = 2` Specialization of Haxell (1995):**
At `r = 2`, `2r - 3 = 1`, so Haxell's condition reduces verbatim to `|A₀| ≤ |N(A₀)|`. -/
theorem hall_marriage_of_haxell [Fintype B] (N : A → Finset B)
    (hhall : ∀ A₀ : Finset A, A₀.card ≤ (A₀.biUnion N).card) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a : A, f a ∈ N a := by
  let H : BipartiteHypergraph A B (A × B) :=
    { edges := Finset.univ.filter fun p => p.2 ∈ N p.1
      left := Prod.fst
      right := fun p => {p.2} }
  have hbdd : IsBounded H 2 := fun _ _ => by simp [H]
  have hmatch : HasASaturatingMatching H := by
    apply haxell_bipartite_hypergraph_matchable H (r := 2) le_rfl hbdd
    intro A₀ hA₀ C hC
    have hsub : A₀.biUnion N ⊆ C := by
      intro b hb
      rcases Finset.mem_biUnion.mp hb with ⟨a, haA₀, hba⟩
      have hmem : ({b} : Finset B) ∈ H.proj A₀ :=
        mem_proj.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩, haA₀, rfl⟩
      rcases hC {b} hmem with ⟨x, hx⟩
      have hxb : x ∈ ({b} : Finset B) ∧ x ∈ C := by
        have hx' : x ∈ ({b} : Finset B) ∩ C := by convert hx
        exact Finset.mem_inter.mp hx'
      exact (Finset.mem_singleton.mp hxb.1) ▸ hxb.2
    have hpos : 1 ≤ A₀.card := Finset.card_pos.mpr hA₀
    have hle : A₀.card ≤ C.card := (hhall A₀).trans (Finset.card_le_card hsub)
    omega
  obtain ⟨g, hg, hdisj⟩ := (hasASaturatingMatching_iff_rep H).mp hmatch
  refine ⟨fun a => (g a).2, ?_, ?_⟩
  · intro a₁ a₂ hEq
    by_contra hne
    have hd := hdisj a₁ a₂ hne
    simp only [H, Finset.disjoint_singleton] at hd
    exact hd hEq
  · intro a
    have hmem := (hg a).1
    have hl := (hg a).2
    have hba : (g a).2 ∈ N (g a).1 := (Finset.mem_filter.mp hmem).2
    have hl' : (g a).1 = a := hl
    rwa [hl'] at hba

/-- **Conflict-Degree Matchability Corollary:**
If every edge of `H` intersects at most `t` other edges of `H` on `B` (`t ≥ 1`) and every vertex
`a ∈ A` has at least `2 * t` incident edges in `H`, then `H` admits an `A`-saturating matching. -/
theorem haxell_matchable_of_conflict_degree (H : BipartiteHypergraph A B E)
    {t : ℕ} (ht : 1 ≤ t)
    (hdeg : ∀ f ∈ H.edges,
      (H.edges.filter fun e => e ≠ f ∧ ¬ Disjoint (H.right e) (H.right f)).card ≤ t)
    (hsize : ∀ a : A, 2 * t ≤ (H.edges.filter fun e => H.left e = a).card) :
    HasASaturatingMatching H := by
  apply haxell_matchable_of_avoiding_sets H
  intro A₀ hA₀ T C hT hC hdisjTC hTC hA₀card hC_hits hT_hits
  let S : Finset E := T ∪ C
  let dom : Finset E := S.biUnion fun f =>
    H.edges.filter fun e => e ≠ f ∧ ¬ Disjoint (H.right e) (H.right f)
  have hdom_le : dom.card ≤ 2 * t * C.card := by
    calc dom.card
        ≤ ∑ f ∈ S, (H.edges.filter fun e => e ≠ f ∧ ¬ Disjoint (H.right e) (H.right f)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ S, t := Finset.sum_le_sum fun f hf => hdeg f (Finset.union_subset hT hC hf)
      _ = t * S.card := by simp [Nat.mul_comm]
      _ ≤ t * (T.card + C.card) := Nat.mul_le_mul_left t (Finset.card_union_le T C)
      _ ≤ t * (C.card + C.card) := Nat.mul_le_mul_left t (by omega)
      _ = 2 * t * C.card := by ring
  let cand : Finset E := H.edges.filter fun e => H.left e ∈ A₀
  have hcand_ge : 2 * t * A₀.card ≤ cand.card := by
    have hdisj_parts : (A₀ : Set A).PairwiseDisjoint (fun a => H.edges.filter fun e => H.left e = a) := by
      intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      exact hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
    have hcand_eq : cand = A₀.biUnion (fun a => H.edges.filter fun e => H.left e = a) := by
      ext e
      simp only [cand, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨he, hA⟩; exact ⟨H.left e, hA, he, rfl⟩
      · rintro ⟨a, ha, he, rfl⟩; exact ⟨he, ha⟩
    rw [hcand_eq, Finset.card_biUnion hdisj_parts]
    calc 2 * t * A₀.card = ∑ _a ∈ A₀, (2 * t) := by simp [Nat.mul_comm]
      _ ≤ ∑ a ∈ A₀, (H.edges.filter fun e => H.left e = a).card :=
          Finset.sum_le_sum fun a _ => hsize a
  have hlt : dom.card < cand.card := by
    have hstep : 2 * t * C.card + 2 * t = 2 * t * A₀.card := by
      rw [← hA₀card]; ring
    omega
  obtain ⟨e, he_cand, he_not_dom⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rcases Finset.mem_filter.mp he_cand with ⟨he, heA₀⟩
  refine ⟨e, he, heA₀, ?_⟩
  rw [Finset.disjoint_left]
  intro b hbe hbU
  have hexS : ∃ f ∈ S, ¬ Disjoint (H.right e) (H.right f) := by
    rcases Finset.mem_union.mp hbU with hbT | hbC
    · rcases Finset.mem_biUnion.mp hbT with ⟨f, hfT, hbf⟩
      exact ⟨f, Finset.mem_union_left C hfT,
        Finset.not_disjoint_iff_nonempty_inter.mpr ⟨b, Finset.mem_inter.mpr ⟨hbe, hbf⟩⟩⟩
    · rcases Finset.mem_biUnion.mp hbC with ⟨f, hfC, hbf⟩
      exact ⟨f, Finset.mem_union_right T hfC,
        Finset.not_disjoint_iff_nonempty_inter.mpr ⟨b, Finset.mem_inter.mpr ⟨hbe, hbf⟩⟩⟩
  obtain ⟨f, hfS, hnd⟩ := hexS
  by_cases hef : e = f
  · subst hef
    have hex_nbr : ∃ g ∈ S, g ≠ e ∧ ¬ Disjoint (H.right e) (H.right g) := by
      rcases Finset.mem_union.mp hfS with heT | heC
      · obtain ⟨g, hgC, hgnd⟩ := hT_hits e heT
        have hge : g ≠ e := fun hEq => Finset.disjoint_left.mp hdisjTC heT (hEq ▸ hgC)
        exact ⟨g, Finset.mem_union_right T hgC, hge, hgnd⟩
      · obtain ⟨g, hgT, hgnd⟩ := hC_hits e heC
        have hge : g ≠ e := fun hEq => Finset.disjoint_left.mp hdisjTC (hEq ▸ hgT) heC
        exact ⟨g, Finset.mem_union_left C hgT, hge, hgnd⟩
    obtain ⟨g, hgS, hge, hgnd⟩ := hex_nbr
    exact he_not_dom (Finset.mem_biUnion.mpr ⟨g, hgS, Finset.mem_filter.mpr ⟨he, hge.symm, hgnd⟩⟩)
  · exact he_not_dom (Finset.mem_biUnion.mpr ⟨f, hfS, Finset.mem_filter.mpr ⟨he, hef, hnd⟩⟩)

end HypergraphHall

/-! ## Section 4: Haxell's (1995/2001) Independent Transversal Theorems -/

section IndependentTransversals

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- The block (part) `V_i = {v ∈ V | part v = i}` of a vertex partition `part : V → I`. -/
def partBlock (part : V → I) (i : I) : Finset V :=
  Finset.univ.filter fun v => part v = i

omit [Fintype I] [DecidableEq V] in
theorem mem_partBlock {part : V → I} {i : I} {v : V} :
    v ∈ partBlock part i ↔ part v = i := by
  simp [partBlock]

/-- A vertex subset `T` is an independent transversal of `(G, part)` if `T` is an independent set
in `G` and intersects every block `V_i` in exactly one vertex. -/
def IsIndependentTransversal (G : SimpleGraph V) (part : V → I) (T : Finset V) : Prop :=
  (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) ∧ ∀ i : I, (T.filter fun v => part v = i).card = 1

/-- Existence of an independent transversal of `(G, part)`. -/
def HasIndependentTransversal (G : SimpleGraph V) (part : V → I) : Prop :=
  ∃ T : Finset V, IsIndependentTransversal G part T

/-- The vertex-edge incidence bipartite hypergraph of a partitioned simple graph `(G, part)`:
`left v = part v` and `right v = {e ∈ E(G) | v ∈ e}`. Two distinct vertices have disjoint
right-hand sides if and only if they are non-adjacent in `G`. -/
noncomputable def incidenceHypergraph (G : SimpleGraph V) (part : V → I) :
    BipartiteHypergraph I (Sym2 V) V where
  edges := Finset.univ
  left := part
  right := fun v => G.edgeFinset.filter fun e => v ∈ e

omit [Fintype I] [DecidableEq I] in
private lemma disjoint_incidence_iff (G : SimpleGraph V) (part : V → I) {u v : V} (hne : u ≠ v) :
    Disjoint ((incidenceHypergraph G part).right u) ((incidenceHypergraph G part).right v) ↔
      ¬ G.Adj u v := by
  simp only [incidenceHypergraph, Finset.disjoint_left, Finset.mem_filter]
  constructor
  · intro hd hadj
    exact hd ⟨SimpleGraph.mem_edgeFinset.mpr hadj, Sym2.mem_mk_left u v⟩
      ⟨SimpleGraph.mem_edgeFinset.mpr hadj, Sym2.mem_mk_right u v⟩
  · rintro hna e ⟨he, hu⟩ ⟨_, hv⟩
    apply hna
    induction e using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact (hne rfl).elim
      · exact SimpleGraph.mem_edgeFinset.mp he
      · exact (SimpleGraph.mem_edgeFinset.mp he).symm
      · exact (hne rfl).elim

omit [Fintype I] in
theorem isASaturatingMatching_incidence_iff (G : SimpleGraph V) (part : V → I) (T : Finset V) :
    IsASaturatingMatching (incidenceHypergraph G part) T ↔ IsIndependentTransversal G part T := by
  constructor
  · rintro ⟨⟨_, hinj, hdisj⟩, hsat⟩
    refine ⟨?_, ?_⟩
    · intro u hu v hv hadj
      have hne : u ≠ v := G.ne_of_adj hadj
      exact (disjoint_incidence_iff G part hne).mp (hdisj u hu v hv hne) hadj
    · intro i
      obtain ⟨v, hvT, hvp⟩ := hsat i
      have hfilt : T.filter (fun w => part w = i) = {v} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hwT, hwp⟩
          exact hinj w hwT v hvT (hwp.trans hvp.symm)
        · rintro rfl; exact ⟨hvT, hvp⟩
      rw [hfilt, Finset.card_singleton]
  · rintro ⟨hind, hcard⟩
    refine ⟨⟨Finset.subset_univ T, ?_, ?_⟩, ?_⟩
    · intro u hu v hv hpart
      by_contra hne
      have hsub : ({u, v} : Finset V) ⊆ T.filter (fun w => part w = part u) := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_filter.mpr ⟨hu, rfl⟩
        · have : w = v := Finset.mem_singleton.mp hw'
          subst this; exact Finset.mem_filter.mpr ⟨hv, hpart.symm⟩
      have hle : 2 ≤ (T.filter (fun w => part w = part u)).card := by
        calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card hsub
      have heq := hcard (part u)
      omega
    · intro u hu v hv hne
      exact (disjoint_incidence_iff G part hne).mpr (hind u hu v hv)
    · intro i
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hcard i]; omega)
      exact ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩

/-- **Haxell's (2001) Dominating-Set Independent Transversal Theorem:**
If for every nonempty block subset `A₀ ⊆ I` and every vertex subset `S ⊆ V` with
`|S| ≤ 2(|A₀| - 1)` having no isolated vertices in `G[S]`, there exists a vertex `v` in
`⋃_{i ∈ A₀} V_i` outside the closed neighborhood `N_G[S]`, then `(G, part)` has an independent
transversal. -/
theorem haxell_indepTransversal_of_no_small_dominating (G : SimpleGraph V) (part : V → I)
    (hdom : ∀ A₀ : Finset I, A₀.Nonempty →
      ∀ S : Finset V, S.card ≤ 2 * (A₀.card - 1) →
        (∀ x ∈ S, ∃ y ∈ S, G.Adj x y) →
        ∃ v : V, part v ∈ A₀ ∧ v ∉ S ∧ ∀ x ∈ S, ¬ G.Adj v x) :
    HasIndependentTransversal G part := by
  have hmatch : HasASaturatingMatching (incidenceHypergraph G part) := by
    apply haxell_matchable_of_avoiding_sets (incidenceHypergraph G part)
    intro A₀ hA₀ T C _ _ hdisjTC hTC hA₀card hC_hits hT_hits
    let S : Finset V := T ∪ C
    have hS_card : S.card ≤ 2 * (A₀.card - 1) := by
      have h1 : S.card ≤ T.card + C.card := Finset.card_union_le T C
      omega
    have hno_iso : ∀ x ∈ S, ∃ y ∈ S, G.Adj x y := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxT | hxC
      · obtain ⟨y, hyC, hnd⟩ := hT_hits x hxT
        have hne : x ≠ y := fun hEq => Finset.disjoint_left.mp hdisjTC hxT (hEq ▸ hyC)
        exact ⟨y, Finset.mem_union_right T hyC,
          by_contra fun hna => hnd ((disjoint_incidence_iff G part hne).mpr hna)⟩
      · obtain ⟨y, hyT, hnd⟩ := hC_hits x hxC
        have hne : x ≠ y := fun hEq => Finset.disjoint_left.mp hdisjTC (hEq ▸ hyT) hxC
        exact ⟨y, Finset.mem_union_left C hyT,
          by_contra fun hna => hnd ((disjoint_incidence_iff G part hne).mpr hna)⟩
    obtain ⟨v, hvA₀, hvNotS, hvNoAdj⟩ := hdom A₀ hA₀ S hS_card hno_iso
    refine ⟨v, Finset.mem_univ v, hvA₀, ?_⟩
    rw [Finset.disjoint_left]
    intro e hve heU
    rcases Finset.mem_union.mp heU with heT | heC
    · rcases Finset.mem_biUnion.mp heT with ⟨x, hxT, hxe⟩
      have hxS : x ∈ S := Finset.mem_union_left C hxT
      have hne : v ≠ x := fun h => hvNotS (h ▸ hxS)
      exact hvNoAdj x hxS (not_not.mp ((disjoint_incidence_iff G part hne).not.mp
        (Finset.not_disjoint_iff_nonempty_inter.mpr ⟨e, Finset.mem_inter.mpr ⟨hve, hxe⟩⟩)))
    · rcases Finset.mem_biUnion.mp heC with ⟨x, hxC, hxe⟩
      have hxS : x ∈ S := Finset.mem_union_right T hxC
      have hne : v ≠ x := fun h => hvNotS (h ▸ hxS)
      exact hvNoAdj x hxS (not_not.mp ((disjoint_incidence_iff G part hne).not.mp
        (Finset.not_disjoint_iff_nonempty_inter.mpr ⟨e, Finset.mem_inter.mpr ⟨hve, hxe⟩⟩)))
  obtain ⟨T, hT⟩ := hmatch
  exact ⟨T, (isASaturatingMatching_incidence_iff G part T).mp hT⟩

/-- **Degree-Sum Refinement of Haxell's Independent Transversal Theorem:**
If for every nonempty `A₀ ⊆ I` and every vertex subset `S ⊆ V` with `|S| ≤ 2(|A₀| - 1)` having no
isolated vertices in `G[S]`, we have `∑ x ∈ S, deg_G(x) < ∑ i ∈ A₀, |V_i|`, then `(G, part)` admits
an independent transversal. -/
theorem haxell_indepTransversal_of_deg_sum (G : SimpleGraph V) (part : V → I)
    (hsum : ∀ A₀ : Finset I, A₀.Nonempty →
      ∀ S : Finset V, S.card ≤ 2 * (A₀.card - 1) →
        (∀ x ∈ S, ∃ y ∈ S, G.Adj x y) →
        ∑ x ∈ S, G.degree x < ∑ i ∈ A₀, (partBlock part i).card) :
    HasIndependentTransversal G part := by
  apply haxell_indepTransversal_of_no_small_dominating G part
  intro A₀ hA₀ S hScard hno_iso
  let VA₀ : Finset V := Finset.univ.filter fun v => part v ∈ A₀
  let Nopen : Finset V := S.biUnion fun x => G.neighborFinset x
  have hVA₀_card : VA₀.card = ∑ i ∈ A₀, (partBlock part i).card := by
    have hdisj : (A₀ : Set I).PairwiseDisjoint (partBlock part) := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((mem_partBlock.mp hv₁).symm.trans (mem_partBlock.mp hv₂))
    have heq : VA₀ = A₀.biUnion (partBlock part) := by
      ext v; simp [VA₀, mem_partBlock]
    rw [heq, Finset.card_biUnion hdisj]
  have hNopen_le : Nopen.card ≤ ∑ x ∈ S, G.degree x := by
    calc Nopen.card ≤ ∑ x ∈ S, (G.neighborFinset x).card := Finset.card_biUnion_le
      _ = ∑ x ∈ S, G.degree x := by simp [SimpleGraph.card_neighborFinset_eq_degree]
  have hlt : Nopen.card < VA₀.card := by
    rw [hVA₀_card]
    exact lt_of_le_of_lt hNopen_le (hsum A₀ hA₀ S hScard hno_iso)
  obtain ⟨v, hvVA₀, hvNotN⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hvA₀ : part v ∈ A₀ := (Finset.mem_filter.mp hvVA₀).2
  have hvNotS : v ∉ S := by
    intro hvS
    obtain ⟨y, hyS, hxy⟩ := hno_iso v hvS
    exact hvNotN (Finset.mem_biUnion.mpr ⟨y, hyS, (SimpleGraph.mem_neighborFinset G y v).mpr hxy.symm⟩)
  have hvNoAdj : ∀ x ∈ S, ¬ G.Adj v x := fun x hxS hadj =>
    hvNotN (Finset.mem_biUnion.mpr ⟨x, hxS, (SimpleGraph.mem_neighborFinset G x v).mpr hadj.symm⟩)
  exact ⟨v, hvA₀, hvNotS, hvNoAdj⟩

/-- **Haxell's (1995/2001) `2Δ` Independent Transversal Theorem:**
Every finite simple graph `G` with maximum degree `≤ Δ` (`1 ≤ Δ`) and vertex partition into blocks
of size `≥ 2Δ` admits an independent transversal. (Sharp: see `haxell_2delta_sub_one_fails` and
`twoPowWitness_no_indepTransversal`.) -/
theorem haxell_two_delta_independent_transversal (G : SimpleGraph V) (part : V → I)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hsize : ∀ i : I, 2 * Δ ≤ (partBlock part i).card) :
    HasIndependentTransversal G part := by
  apply haxell_indepTransversal_of_deg_sum G part
  intro A₀ hA₀ S hScard _
  have h1 : ∑ x ∈ S, G.degree x ≤ 2 * Δ * (A₀.card - 1) := by
    calc ∑ x ∈ S, G.degree x ≤ ∑ _x ∈ S, Δ := Finset.sum_le_sum fun x _ => hdeg x
      _ = Δ * S.card := by simp [Nat.mul_comm]
      _ ≤ Δ * (2 * (A₀.card - 1)) := Nat.mul_le_mul_left Δ hScard
      _ = 2 * Δ * (A₀.card - 1) := by ring
  have h2 : 2 * Δ * A₀.card ≤ ∑ i ∈ A₀, (partBlock part i).card := by
    calc 2 * Δ * A₀.card = ∑ _i ∈ A₀, (2 * Δ) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ A₀, (partBlock part i).card := Finset.sum_le_sum fun i _ => hsize i
  have hpos : 1 ≤ A₀.card := Finset.card_pos.mpr hA₀
  have hstep : 2 * Δ * (A₀.card - 1) + 2 * Δ = 2 * Δ * A₀.card := by
    have : (A₀.card - 1) + 1 = A₀.card := by omega
    calc 2 * Δ * (A₀.card - 1) + 2 * Δ = 2 * Δ * ((A₀.card - 1) + 1) := by ring
      _ = 2 * Δ * A₀.card := by rw [this]
  omega

/-- Version of Haxell's `2Δ` theorem covering `Δ = 0` as well, assuming nonempty blocks. -/
theorem haxell_two_delta_independent_transversal_of_nonempty (G : SimpleGraph V) (part : V → I)
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hne : ∀ i : I, (partBlock part i).Nonempty)
    (hsize : ∀ i : I, 2 * Δ ≤ (partBlock part i).card) :
    HasIndependentTransversal G part := by
  by_cases hΔ : 1 ≤ Δ
  · exact haxell_two_delta_independent_transversal G part hΔ hdeg hsize
  · have hΔ0 : Δ = 0 := by omega
    subst hΔ0
    refine ⟨Finset.univ.image fun i => (hne i).choose, ?_, ?_⟩
    · intro u hu v hv hadj
      have hpos : 0 < G.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr hadj⟩
      have hle := hdeg u
      omega
    · intro i
      have hfilt : (Finset.univ.image fun j : I => (hne j).choose).filter (fun v => part v = i) =
          {(hne i).choose} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, rfl⟩, hp⟩
          have hj : j = i := (mem_partBlock.mp (hne j).choose_spec).symm.trans hp
          subst hj; rfl
        · rintro rfl
          exact ⟨⟨i, rfl⟩, mem_partBlock.mp (hne i).choose_spec⟩
      rw [hfilt, Finset.card_singleton]

/-- Bonus consequence of the degree-sum refinement: one exceptional block may have size `1` while
all remaining blocks have size `≥ 2Δ`. -/
theorem haxell_two_delta_with_one_small_block (G : SimpleGraph V) (part : V → I)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (i₀ : I) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hsmall : 1 ≤ (partBlock part i₀).card)
    (hsize : ∀ i : I, i ≠ i₀ → 2 * Δ ≤ (partBlock part i).card) :
    HasIndependentTransversal G part := by
  apply haxell_indepTransversal_of_deg_sum G part
  intro A₀ hA₀ S hScard _
  have h1 : ∑ x ∈ S, G.degree x ≤ 2 * Δ * (A₀.card - 1) := by
    calc ∑ x ∈ S, G.degree x ≤ ∑ _x ∈ S, Δ := Finset.sum_le_sum fun x _ => hdeg x
      _ = Δ * S.card := by simp [Nat.mul_comm]
      _ ≤ Δ * (2 * (A₀.card - 1)) := Nat.mul_le_mul_left Δ hScard
      _ = 2 * Δ * (A₀.card - 1) := by ring
  by_cases hmem : i₀ ∈ A₀
  · have hrest : 2 * Δ * (A₀.card - 1) ≤ ∑ i ∈ A₀.erase i₀, (partBlock part i).card := by
      have hcard_er : (A₀.erase i₀).card = A₀.card - 1 := Finset.card_erase_of_mem hmem
      calc 2 * Δ * (A₀.card - 1) = ∑ _i ∈ A₀.erase i₀, (2 * Δ) := by
            rw [← hcard_er]; simp [Nat.mul_comm]
        _ ≤ ∑ i ∈ A₀.erase i₀, (partBlock part i).card :=
            Finset.sum_le_sum fun i hi => hsize i (Finset.mem_erase.mp hi).1
    have hsplit : ∑ i ∈ A₀, (partBlock part i).card =
        (partBlock part i₀).card + ∑ i ∈ A₀.erase i₀, (partBlock part i).card :=
      (Finset.add_sum_erase A₀ (fun i => (partBlock part i).card) hmem).symm
    omega
  · have h2 : 2 * Δ * A₀.card ≤ ∑ i ∈ A₀, (partBlock part i).card := by
      calc 2 * Δ * A₀.card = ∑ _i ∈ A₀, (2 * Δ) := by simp [Nat.mul_comm]
        _ ≤ ∑ i ∈ A₀, (partBlock part i).card :=
            Finset.sum_le_sum fun i hi => hsize i (fun h => hmem (h ▸ hi))
    have hpos : 1 ≤ A₀.card := Finset.card_pos.mpr hA₀
    have hstep : 2 * Δ * (A₀.card - 1) + 2 * Δ = 2 * Δ * A₀.card := by
      have : (A₀.card - 1) + 1 = A₀.card := by omega
      calc 2 * Δ * (A₀.card - 1) + 2 * Δ = 2 * Δ * ((A₀.card - 1) + 1) := by ring
        _ = 2 * Δ * A₀.card := by rw [this]
    omega

end IndependentTransversals

/-! ## Section 5: Core Corollaries — Partial Strong Colorings, List Coloring & Sharpness -/

section CorollariesAndSharpness

variable {V I C : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- Every finite simple graph `G` with maximum degree `≤ Δ` (`1 ≤ Δ`) and vertex partition into
classes of size `≥ 2Δ` admits an independent transversal (the transversal building block of strong
coloring; note that decomposing all vertices into `2Δ` pairwise disjoint independent transversals
simultaneously is the open strong-chromatic-number conjecture, whereas Haxell (2004) proved
`χ_s(G) ≤ 3Δ - 1` in general). -/
theorem strong_chromatic_le_two_delta (G : SimpleGraph V) (part : V → I)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hsize : ∀ i : I, 2 * Δ ≤ (partBlock part i).card) :
    HasIndependentTransversal G part :=
  haxell_two_delta_independent_transversal G part hΔ hdeg hsize

/-- Extracting `t` pairwise disjoint independent transversals whenever every block has size at
least `2Δ + t - 1` (by iterative application of Haxell's `2Δ` theorem). -/
theorem exists_disjoint_indepTransversals (G : SimpleGraph V) (part : V → I)
    {Δ t : ℕ} (hΔ : 1 ≤ Δ) (ht : 1 ≤ t) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hsize : ∀ i : I, 2 * Δ + t - 1 ≤ (partBlock part i).card) :
    ∃ Ts : Fin t → Finset V,
      (∀ k : Fin t, IsIndependentTransversal G part (Ts k)) ∧
      (∀ k₁ k₂ : Fin t, k₁ ≠ k₂ → Disjoint (Ts k₁) (Ts k₂)) := by
  suffices hgen : ∀ (n : ℕ) (U : Finset V),
      (∀ i : I, 2 * Δ + n ≤ (U.filter fun v => part v = i).card) →
      ∃ Ts : Fin (n + 1) → Finset V,
        (∀ k : Fin (n + 1), Ts k ⊆ U ∧ IsIndependentTransversal G part (Ts k)) ∧
        (∀ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ → Disjoint (Ts k₁) (Ts k₂)) by
    obtain ⟨Ts, hTs, hdisj⟩ := hgen (t - 1) Finset.univ (fun i => by
      have hi := hsize i
      have heq : (Finset.univ.filter fun v => part v = i) = partBlock part i := rfl
      rw [heq]; omega)
    let e : Fin t ≃ Fin (t - 1 + 1) := finCongr (by omega)
    exact ⟨fun k => Ts (e k), fun k => (hTs (e k)).2,
      fun k₁ k₂ hne => hdisj (e k₁) (e k₂) (fun h => hne (e.injective h))⟩
  intro n
  induction n with
  | zero =>
    intro U hU
    let GU : SimpleGraph {v : V // v ∈ U} := G.induce (U : Set V)
    let partU : {v : V // v ∈ U} → I := fun x => part x.1
    have hdegU : ∀ x : {v : V // v ∈ U}, GU.degree x ≤ Δ := by
      intro x
      calc GU.degree x = (GU.neighborFinset x).card :=
            (SimpleGraph.card_neighborFinset_eq_degree GU x).symm
        _ ≤ (G.neighborFinset x.1).card :=
            Finset.card_le_card_of_injOn Subtype.val
              (fun y hy => (SimpleGraph.mem_neighborFinset G x.1 y.1).mpr
                ((SimpleGraph.mem_neighborFinset GU x y).mp hy))
              (fun _ _ _ _ h => Subtype.ext h)
        _ = G.degree x.1 := SimpleGraph.card_neighborFinset_eq_degree G x.1
        _ ≤ Δ := hdeg x.1
    have hsizeU : ∀ i : I, 2 * Δ ≤ (partBlock partU i).card := by
      intro i
      have hcard : (partBlock partU i).card = (U.filter fun v => part v = i).card := by
        refine Finset.card_bij (fun x _ => x.1)
          (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun v hv => ⟨⟨v, (Finset.mem_filter.mp hv).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩)
      rw [hcard]; have := hU i; omega
    obtain ⟨T₀, hind₀, hcard₀⟩ := haxell_two_delta_independent_transversal GU partU hΔ hdegU hsizeU
    let T : Finset V := T₀.image Subtype.val
    refine ⟨fun _ => T, fun _ => ⟨?_, ?_, ?_⟩, fun k₁ k₂ hne => (hne (Fin.ext (by omega))).elim⟩
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
    · intro u hu v hv hadj
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
      exact hind₀ x hx y hy hadj
    · intro i
      have hbij : (T.filter fun v => part v = i).card = (T₀.filter fun x => partU x = i).card := by
        refine Finset.card_bij
          (fun v hv => ⟨v, by
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hv).1 with ⟨x, _, rfl⟩
            exact x.2⟩)
          (fun v hv => by
            rcases Finset.mem_filter.mp hv with ⟨hvT, hvp⟩
            rcases Finset.mem_image.mp hvT with ⟨x, hx, rfl⟩
            exact Finset.mem_filter.mpr ⟨hx, hvp⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x hx => ⟨x.1, Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩,
              (Finset.mem_filter.mp hx).2⟩, rfl⟩)
      rw [hbij, hcard₀ i]
  | succ m ih =>
    intro U hU
    let GU : SimpleGraph {v : V // v ∈ U} := G.induce (U : Set V)
    let partU : {v : V // v ∈ U} → I := fun x => part x.1
    have hdegU : ∀ x : {v : V // v ∈ U}, GU.degree x ≤ Δ := by
      intro x
      calc GU.degree x = (GU.neighborFinset x).card :=
            (SimpleGraph.card_neighborFinset_eq_degree GU x).symm
        _ ≤ (G.neighborFinset x.1).card :=
            Finset.card_le_card_of_injOn Subtype.val
              (fun y hy => (SimpleGraph.mem_neighborFinset G x.1 y.1).mpr
                ((SimpleGraph.mem_neighborFinset GU x y).mp hy))
              (fun _ _ _ _ h => Subtype.ext h)
        _ = G.degree x.1 := SimpleGraph.card_neighborFinset_eq_degree G x.1
        _ ≤ Δ := hdeg x.1
    have hsizeU : ∀ i : I, 2 * Δ ≤ (partBlock partU i).card := by
      intro i
      have hcard : (partBlock partU i).card = (U.filter fun v => part v = i).card := by
        refine Finset.card_bij (fun x _ => x.1)
          (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun v hv => ⟨⟨v, (Finset.mem_filter.mp hv).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩)
      rw [hcard]; have := hU i; omega
    obtain ⟨T₀, hind₀, hcard₀⟩ := haxell_two_delta_independent_transversal GU partU hΔ hdegU hsizeU
    let T : Finset V := T₀.image Subtype.val
    have hT_sub : T ⊆ U := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
    have hT_it : IsIndependentTransversal G part T := by
      refine ⟨?_, ?_⟩
      · intro u hu v hv hadj
        rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
        exact hind₀ x hx y hy hadj
      · intro i
        have hbij : (T.filter fun v => part v = i).card = (T₀.filter fun x => partU x = i).card := by
          refine Finset.card_bij
            (fun v hv => ⟨v, hT_sub (Finset.mem_filter.mp hv).1⟩)
            (fun v hv => by
              rcases Finset.mem_filter.mp hv with ⟨hvT, hvp⟩
              rcases Finset.mem_image.mp hvT with ⟨x, hx, rfl⟩
              exact Finset.mem_filter.mpr ⟨hx, hvp⟩)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun x hx => ⟨x.1, Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩,
                (Finset.mem_filter.mp hx).2⟩, rfl⟩)
        rw [hbij, hcard₀ i]
    have hU'_size : ∀ i : I, 2 * Δ + m ≤ ((U \ T).filter fun v => part v = i).card := by
      intro i
      have hpart_eq : (U.filter fun v => part v = i) =
          ((U \ T).filter fun v => part v = i) ∪ (T.filter fun v => part v = i) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hvU, hvp⟩
          by_cases hvT : v ∈ T
          · exact Or.inr ⟨hvT, hvp⟩
          · exact Or.inl ⟨⟨hvU, hvT⟩, hvp⟩
        · rintro (⟨⟨hvU, _⟩, hvp⟩ | ⟨hvT, hvp⟩)
          · exact ⟨hvU, hvp⟩
          · exact ⟨hT_sub hvT, hvp⟩
      have hdisj_p : Disjoint ((U \ T).filter fun v => part v = i)
          (T.filter fun v => part v = i) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      have hsum_c : (U.filter fun v => part v = i).card =
          ((U \ T).filter fun v => part v = i).card + (T.filter fun v => part v = i).card := by
        rw [hpart_eq, Finset.card_union_of_disjoint hdisj_p]
      have hTi := hT_it.2 i
      have hUi := hU i
      omega
    obtain ⟨Ts', hTs', hdisj'⟩ := ih (U \ T) hU'_size
    let Ts : Fin (m + 2) → Finset V := Fin.cons T Ts'
    refine ⟨Ts, ?_, ?_⟩
    · intro k
      refine Fin.cases ⟨hT_sub, hT_it⟩ (fun k' => ⟨(hTs' k').1.trans Finset.sdiff_subset, (hTs' k').2⟩) k
    · intro k₁ k₂ hne
      refine Fin.cases (Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) k₂)
        (fun i => Fin.cases (fun _ => ?_) (fun j h => ?_) k₂) k₁ hne
      · rw [Finset.disjoint_left]
        intro v hvT hvj
        exact (Finset.mem_sdiff.mp ((hTs' j).1 hvj)).2 hvT
      · rw [Finset.disjoint_left]
        intro v hvi hvT
        exact (Finset.mem_sdiff.mp ((hTs' i).1 hvi)).2 hvT
      · exact hdisj' i j (fun hij => h (congrArg Fin.succ hij))

private def colorConflictGraph {V C : Type*} (G : SimpleGraph V) (L : V → Finset C) :
    SimpleGraph (Σ v : V, {c : C // c ∈ L v}) where
  Adj x y := G.Adj x.1 y.1 ∧ x.2.1 = y.2.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.1 h.1⟩

/-- **Locally-Bounded Color-Degree List Coloring (Haxell 2001; bridge to `DATG.Core.ListColoring`):**
If every vertex `v` has list size `|L v| ≥ 2 * d` (`1 ≤ d`) and every color `c ∈ L v` appears in at
most `d` neighbors' lists of `v`, then `G` admits a proper `L`-list-coloring. -/
theorem listColoring_of_local_color_degree [DecidableEq C] (G : SimpleGraph V) (L : V → Finset C)
    {d : ℕ} (hd : 1 ≤ d)
    (hlist : ∀ v : V, 2 * d ≤ (L v).card)
    (hcdeg : ∀ v : V, ∀ c ∈ L v, ((G.neighborFinset v).filter fun u => c ∈ L u).card ≤ d) :
    HasListColoring G L := by
  let H := colorConflictGraph G L
  have hdeg : ∀ x : Σ v : V, {c : C // c ∈ L v}, H.degree x ≤ d := by
    intro x
    calc H.degree x = (H.neighborFinset x).card :=
          (SimpleGraph.card_neighborFinset_eq_degree H x).symm
      _ ≤ ((G.neighborFinset x.1).filter fun u => x.2.1 ∈ L u).card := by
          refine Finset.card_le_card_of_injOn Sigma.fst ?_ ?_
          · intro y hy
            have hadj : G.Adj x.1 y.1 ∧ x.2.1 = y.2.1 :=
              (SimpleGraph.mem_neighborFinset H x y).mp hy
            exact Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G x.1 y.1).mpr hadj.1,
                by rw [hadj.2]; exact y.2.2⟩
          · intro y₁ hy₁ y₂ hy₂ hveq
            have h1 : x.2.1 = y₁.2.1 := ((SimpleGraph.mem_neighborFinset H x y₁).mp hy₁).2
            have h2 : x.2.1 = y₂.2.1 := ((SimpleGraph.mem_neighborFinset H x y₂).mp hy₂).2
            rcases y₁ with ⟨v₁, ⟨c₁, hc₁⟩⟩
            rcases y₂ with ⟨v₂, ⟨c₂, hc₂⟩⟩
            dsimp only at hveq h1 h2
            subst hveq
            have hceq : c₁ = c₂ := h1.symm.trans h2
            subst hceq
            rfl
      _ ≤ d := hcdeg x.1 x.2.1 x.2.2
  have hsize : ∀ v : V, 2 * d ≤ (partBlock (Sigma.fst : (Σ v : V, {c : C // c ∈ L v}) → V) v).card := by
    intro v
    have hcard : (partBlock (Sigma.fst : (Σ v : V, {c : C // c ∈ L v}) → V) v).card = (L v).card := by
      refine Finset.card_bij (fun x _ => x.2.1)
        (fun x hx => by
          have hp : x.1 = v := (Finset.mem_filter.mp hx).2
          rw [← hp]; exact x.2.2)
        (fun x₁ hx₁ x₂ hx₂ hceq => by
          have hp1 : x₁.1 = v := (Finset.mem_filter.mp hx₁).2
          have hp2 : x₂.1 = v := (Finset.mem_filter.mp hx₂).2
          rcases x₁ with ⟨v₁, ⟨c₁, hc₁⟩⟩
          rcases x₂ with ⟨v₂, ⟨c₂, hc₂⟩⟩
          dsimp only at hp1 hp2 hceq
          subst hp1; subst hp2; subst hceq; rfl)
        (fun c hc => ⟨⟨v, ⟨c, hc⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    rw [hcard]
    exact hlist v
  obtain ⟨T, hind, hcard⟩ :=
    @haxell_two_delta_independent_transversal (Σ v : V, {c : C // c ∈ L v}) V _ _ _ _
      H Sigma.fst d hd hdeg hsize
  have hpick : ∀ v : V, ∃ x ∈ T, x.1 = v := fun v => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcard v]; omega)
    exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  refine ⟨fun v => (hpick v).choose.2.1, ?_, ?_⟩
  · intro v
    have hp : (hpick v).choose.1 = v := (hpick v).choose_spec.2
    have hmem : (hpick v).choose.2.1 ∈ L (hpick v).choose.1 := (hpick v).choose.2.2
    simpa only [hp] using hmem
  · intro u v huv hceq
    have hu := (hpick u).choose_spec
    have hv := (hpick v).choose_spec
    apply hind (hpick u).choose hu.1 (hpick v).choose hv.1
    exact ⟨by rw [hu.2, hv.2]; exact huv, hceq⟩

/-- Version of `listColoring_of_local_color_degree` allowing `d = 0` when lists are nonempty. -/
theorem listColoring_of_local_color_degree_of_nonempty [DecidableEq C] (G : SimpleGraph V)
    (L : V → Finset C) {d : ℕ}
    (hne : ∀ v : V, (L v).Nonempty)
    (hlist : ∀ v : V, 2 * d ≤ (L v).card)
    (hcdeg : ∀ v : V, ∀ c ∈ L v, ((G.neighborFinset v).filter fun u => c ∈ L u).card ≤ d) :
    HasListColoring G L := by
  by_cases hd : 1 ≤ d
  · exact listColoring_of_local_color_degree G L hd hlist hcdeg
  · have hd0 : d = 0 := by omega
    subst hd0
    refine ⟨fun v => (hne v).choose, fun v => (hne v).choose_spec, fun u v huv hceq => ?_⟩
    have hle := hcdeg u (hne u).choose (hne u).choose_spec
    have hmem : v ∈ (G.neighborFinset u).filter fun w => (hne u).choose ∈ L w :=
      Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mpr huv,
        by dsimp only at hceq ⊢; rw [hceq]; exact (hne v).choose_spec⟩
    have hpos : 0 < ((G.neighborFinset u).filter fun w => (hne u).choose ∈ L w).card :=
      Finset.card_pos.mpr ⟨v, hmem⟩
    omega

/-! ### Sharpness Witnesses: `2Δ - 1` Fails (Alon 1988 / Yuster 1997 / Szabó–Tardos 2006) -/

/-- Level `ℓ(s) = ⌊log₂(s + 1)⌋ ∈ {0, ..., k}` of a slot `s : Fin (2^(k+1) - 1)`. -/
private def slotLevel {k : ℕ} (s : Fin (2 ^ (k + 1) - 1)) : ℕ :=
  Nat.log 2 (s.1 + 1)

private lemma slotLevel_le {k : ℕ} (s : Fin (2 ^ (k + 1) - 1)) : slotLevel s ≤ k := by
  unfold slotLevel
  have hlt : s.1 + 1 < 2 ^ (k + 1) := by have := s.2; omega
  have h := Nat.log_lt_of_lt_pow (by omega : s.1 + 1 ≠ 0) hlt
  omega

/-- Complete-bipartite binary-tree witness for `Δ = 2^k`: `2^(k+1)` blocks of size
`2^(k+1) - 1 = 2 * 2^k - 1`, `2^k`-regular, with no independent transversal.
- At `k = 0` (`Δ = 1`): `K_2` on 2 blocks of size `1`.
- At `k = 1` (`Δ = 2`): `3` disjoint copies of `K_{2,2}` on 4 blocks of size `3`.
- At `k = 2` (`Δ = 4`): `7` disjoint copies of `K_{4,4}` on 8 blocks of size `7`. -/
def twoPowWitness (k : ℕ) :
    SimpleGraph (Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1) - 1)) where
  Adj x y :=
    slotLevel x.2 = slotLevel y.2 ∧
      x.1.1 / 2 ^ (k + 1 - slotLevel x.2) = y.1.1 / 2 ^ (k + 1 - slotLevel x.2) ∧
      (x.1.1 / 2 ^ (k - slotLevel x.2)) % 2 ≠ (y.1.1 / 2 ^ (k - slotLevel x.2)) % 2
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hl, hq, hb⟩
    refine ⟨hl.symm, ?_, ?_⟩
    · rw [← hl]; exact hq.symm
    · rw [← hl]; exact hb.symm⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

/-- Every block of `twoPowWitness k` has exact size `2 * 2^k - 1`. -/
theorem twoPowWitness_block_card (k : ℕ) (i : Fin (2 ^ (k + 1))) :
    (partBlock (Prod.fst : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1) - 1) → Fin (2 ^ (k + 1))) i).card =
      2 * 2 ^ k - 1 := by
  have hcard :
      (partBlock (Prod.fst : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1) - 1) → Fin (2 ^ (k + 1))) i).card =
        Fintype.card (Fin (2 ^ (k + 1) - 1)) := by
    refine Finset.card_bij (fun x _ => x.2)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ hs => Prod.ext ((mem_partBlock.mp hx₁).trans (mem_partBlock.mp hx₂).symm) hs)
      (fun s _ => ⟨(i, s), mem_partBlock.mpr rfl, rfl⟩)
  rw [hcard, Fintype.card_fin, pow_succ']

/-- `twoPowWitness k` is `2^k`-regular. -/
theorem twoPowWitness_degree_eq (k : ℕ)
    (x : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1) - 1)) :
    (twoPowWitness k).degree x = 2 ^ k := by
  let ℓ : ℕ := slotLevel x.2
  have hℓ : ℓ ≤ k := slotLevel_le x.2
  let q : ℕ := x.1.1 / 2 ^ (k + 1 - ℓ)
  let b : ℕ := 1 - (x.1.1 / 2 ^ (k - ℓ)) % 2
  have hb_lt : b < 2 := by omega
  have hpow_split : 2 ^ (k + 1 - ℓ) = 2 * 2 ^ (k - ℓ) := by
    have : k + 1 - ℓ = (k - ℓ) + 1 := by omega
    rw [this, pow_succ']
  have hpow_prod : 2 ^ (k - ℓ) * 2 ^ ℓ = 2 ^ k := by
    rw [← pow_add, show k - ℓ + ℓ = k by omega]
  have hpow_pos : 0 < 2 ^ (k - ℓ) := pow_pos (by omega) _
  have hpowℓ_pos : 0 < 2 ^ ℓ := pow_pos (by omega) _
  have hq_lt : q < 2 ^ ℓ := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _)]
    have hmul : 2 ^ ℓ * 2 ^ (k + 1 - ℓ) = 2 ^ (k + 1) := by
      rw [← pow_add, show ℓ + (k + 1 - ℓ) = k + 1 by omega]
    rw [hmul]; exact x.1.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let idxToV : Fin (2 ^ (k - ℓ)) × Fin (2 ^ ℓ) → Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1) - 1) :=
    fun p =>
      (⟨q * 2 ^ (k + 1 - ℓ) + b * 2 ^ (k - ℓ) + p.1.1, by
          have hp1 : p.1.1 < 2 ^ (k - ℓ) := p.1.2
          have h1 : q * 2 ^ (k + 1 - ℓ) + b * 2 ^ (k - ℓ) + p.1.1 < (q + 1) * 2 ^ (k + 1 - ℓ) := by
            rw [hpow_split]; nlinarith
          have h2 : (q + 1) * 2 ^ (k + 1 - ℓ) ≤ 2 ^ ℓ * 2 ^ (k + 1 - ℓ) :=
            Nat.mul_le_mul_right _ (by omega)
          have h3 : 2 ^ ℓ * 2 ^ (k + 1 - ℓ) = 2 ^ (k + 1) := by
            rw [← pow_add, show ℓ + (k + 1 - ℓ) = k + 1 by omega]
          omega⟩,
       ⟨2 ^ ℓ + p.2.1 - 1, by
          have hp2 : p.2.1 < 2 ^ ℓ := p.2.2
          have hle : 2 ^ (ℓ + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [pow_succ'] at hle; omega⟩)
  have hmem_iff : ∀ y, y ∈ (twoPowWitness k).neighborFinset x ↔
      ∃ p : Fin (2 ^ (k - ℓ)) × Fin (2 ^ ℓ), idxToV p = y := by
    intro y
    rw [SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hl, hqeq, hbne⟩
      have hl' : slotLevel y.2 = ℓ := hl.symm
      have hylo : 2 ^ ℓ ≤ y.2.1 + 1 := by
        have h1 := Nat.pow_log_le_self 2 (by omega : y.2.1 + 1 ≠ 0)
        have h2 : Nat.log 2 (y.2.1 + 1) = ℓ := hl'
        rw [h2] at h1; exact h1
      have hyhi : y.2.1 + 1 < 2 ^ (ℓ + 1) := by
        have h1 := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (y.2.1 + 1)
        have h2 : Nat.log 2 (y.2.1 + 1) = ℓ := hl'
        rw [h2] at h1; exact h1
      have hyq : y.1.1 / 2 ^ (k + 1 - ℓ) = q := hqeq.symm
      have hbne' : (x.1.1 / 2 ^ (k - ℓ)) % 2 ≠ (y.1.1 / 2 ^ (k - ℓ)) % 2 := hbne
      have hxb_lt : (x.1.1 / 2 ^ (k - ℓ)) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hyb_lt : (y.1.1 / 2 ^ (k - ℓ)) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hyb : (y.1.1 / 2 ^ (k - ℓ)) % 2 = b := by
        change (y.1.1 / 2 ^ (k - ℓ)) % 2 = 1 - (x.1.1 / 2 ^ (k - ℓ)) % 2
        omega
      have hdm1 : y.1.1 = 2 ^ (k + 1 - ℓ) * (y.1.1 / 2 ^ (k + 1 - ℓ)) + y.1.1 % 2 ^ (k + 1 - ℓ) :=
        (Nat.div_add_mod y.1.1 (2 ^ (k + 1 - ℓ))).symm
      have hrem_lt : y.1.1 % 2 ^ (k + 1 - ℓ) < 2 ^ (k + 1 - ℓ) := Nat.mod_lt _ (pow_pos (by omega) _)
      have hy_div_lo : (y.1.1 % 2 ^ (k + 1 - ℓ)) / 2 ^ (k - ℓ) = b := by
        have hdm1' : y.1.1 = 2 ^ (k + 1 - ℓ) * q + y.1.1 % 2 ^ (k + 1 - ℓ) := by
          rw [← hyq]; exact hdm1
        have heq_d : y.1.1 / 2 ^ (k - ℓ) = 2 * q + (y.1.1 % 2 ^ (k + 1 - ℓ)) / 2 ^ (k - ℓ) := by
          have hdecomp : y.1.1 = y.1.1 % 2 ^ (k + 1 - ℓ) + 2 ^ (k - ℓ) * (2 * q) := by
            conv_lhs => rw [hdm1']
            rw [hpow_split]; ring
          conv_lhs => rw [hdecomp]
          rw [Nat.add_mul_div_left _ _ hpow_pos, add_comm]
        have hlt2 : (y.1.1 % 2 ^ (k + 1 - ℓ)) / 2 ^ (k - ℓ) < 2 := by
          rw [Nat.div_lt_iff_lt_mul hpow_pos]
          calc y.1.1 % 2 ^ (k + 1 - ℓ) < 2 ^ (k + 1 - ℓ) := hrem_lt
            _ = 2 * 2 ^ (k - ℓ) := hpow_split
        have hmod : (2 * q + (y.1.1 % 2 ^ (k + 1 - ℓ)) / 2 ^ (k - ℓ)) % 2 =
            (y.1.1 % 2 ^ (k + 1 - ℓ)) / 2 ^ (k - ℓ) := by
          rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt2]
        rw [heq_d, hmod] at hyb
        exact hyb
      let j : ℕ := (y.1.1 % 2 ^ (k + 1 - ℓ)) % 2 ^ (k - ℓ)
      let t : ℕ := y.2.1 + 1 - 2 ^ ℓ
      refine ⟨(⟨j, Nat.mod_lt _ hpow_pos⟩, ⟨t, by
          have h2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := pow_succ' 2 ℓ
          omega⟩), ?_⟩
      apply Prod.ext
      · apply Fin.ext
        have hdm2 := (Nat.div_add_mod (y.1.1 % 2 ^ (k + 1 - ℓ)) (2 ^ (k - ℓ))).symm
        rw [hy_div_lo] at hdm2
        change q * 2 ^ (k + 1 - ℓ) + b * 2 ^ (k - ℓ) + j = y.1.1
        have hdm1' : y.1.1 = 2 ^ (k + 1 - ℓ) * q + y.1.1 % 2 ^ (k + 1 - ℓ) := by
          rw [← hyq]; exact hdm1
        rw [hdm1', hdm2]; ring
      · apply Fin.ext
        change 2 ^ ℓ + t - 1 = y.2.1
        omega
    · rintro ⟨⟨⟨j, hj⟩, ⟨t, ht⟩⟩, rfl⟩
      have hlvl : slotLevel (idxToV (⟨j, hj⟩, ⟨t, ht⟩)).2 = ℓ := by
        unfold slotLevel
        have hval : (idxToV (⟨j, hj⟩, ⟨t, ht⟩)).2.1 + 1 = 2 ^ ℓ + t := by
          change 2 ^ ℓ + t - 1 + 1 = 2 ^ ℓ + t; omega
        rw [hval]
        apply le_antisymm
        · have hlt : 2 ^ ℓ + t < 2 ^ (ℓ + 1) := by rw [pow_succ']; omega
          have := Nat.log_lt_of_lt_pow (by omega : 2 ^ ℓ + t ≠ 0) hlt; omega
        · exact Nat.le_log_of_pow_le (by omega) (by omega)
      have hdiv_big : (idxToV (⟨j, hj⟩, ⟨t, ht⟩)).1.1 / 2 ^ (k + 1 - ℓ) = q := by
        change (q * 2 ^ (k + 1 - ℓ) + b * 2 ^ (k - ℓ) + j) / 2 ^ (k + 1 - ℓ) = q
        rw [show q * 2 ^ (k + 1 - ℓ) + b * 2 ^ (k - ℓ) + j =
            2 ^ (k + 1 - ℓ) * q + (b * 2 ^ (k - ℓ) + j) by ring,
          Nat.mul_add_div (pow_pos (by omega) _),
          Nat.div_eq_of_lt (by rw [hpow_split]; nlinarith), add_zero]
      have hdiv_sm : ((idxToV (⟨j, hj⟩, ⟨t, ht⟩)).1.1 / 2 ^ (k - ℓ)) % 2 = b := by
        change ((q * 2 ^ (k + 1 - ℓ) + b * 2 ^ (k - ℓ) + j) / 2 ^ (k - ℓ)) % 2 = b
        rw [show q * 2 ^ (k + 1 - ℓ) + b * 2 ^ (k - ℓ) + j =
            2 ^ (k - ℓ) * (2 * q + b) + j by rw [hpow_split]; ring,
          Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hj, add_zero]
        omega
      refine ⟨hlvl.symm, hdiv_big.symm, ?_⟩
      change (x.1.1 / 2 ^ (k - ℓ)) % 2 ≠
        ((idxToV (⟨j, hj⟩, ⟨t, ht⟩)).1.1 / 2 ^ (k - ℓ)) % 2
      rw [hdiv_sm]; omega
  have hinj : Function.Injective idxToV := by
    rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ hEq
    have h1 := congrArg (fun z => z.1.1) hEq
    have h2 := congrArg (fun z => z.2.1) hEq
    change q * 2 ^ (k + 1 - ℓ) + b * 2 ^ (k - ℓ) + j₁.1 =
      q * 2 ^ (k + 1 - ℓ) + b * 2 ^ (k - ℓ) + j₂.1 at h1
    change 2 ^ ℓ + t₁.1 - 1 = 2 ^ ℓ + t₂.1 - 1 at h2
    have h1' : j₁.1 = j₂.1 := by omega
    have h2' : t₁.1 = t₂.1 := by
      have hpos : 1 ≤ 2 ^ ℓ := hpowℓ_pos
      omega
    exact Prod.ext (Fin.ext h1') (Fin.ext h2')
  have hbij : ((twoPowWitness k).neighborFinset x).card =
      Fintype.card (Fin (2 ^ (k - ℓ)) × Fin (2 ^ ℓ)) := by
    symm
    exact Finset.card_bij (fun p _ => idxToV p)
      (fun p _ => (hmem_iff _).mpr ⟨p, rfl⟩)
      (fun _ _ _ _ h => hinj h)
      (fun y hy => by rcases (hmem_iff y).mp hy with ⟨p, rfl⟩; exact ⟨p, Finset.mem_univ p, rfl⟩)
  rw [hbij, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hpow_prod]

/-- `twoPowWitness k` admits NO independent transversal across its `2^(k+1)` blocks of size
`2 * 2^k - 1`. -/
theorem twoPowWitness_no_indepTransversal (k : ℕ) :
    ¬ HasIndependentTransversal (twoPowWitness k) Prod.fst := by
  rintro ⟨T, hind, hcard⟩
  have hpick : ∀ i : Fin (2 ^ (k + 1)), ∃ s : Fin (2 ^ (k + 1) - 1), (i, s) ∈ T := fun i => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcard i]; omega)
    rcases Finset.mem_filter.mp hx with ⟨hxT, rfl⟩
    exact ⟨x.2, hxT⟩
  let s : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1) - 1) := fun i => (hpick i).choose
  have hs_mem : ∀ i, (i, s i) ∈ T := fun i => (hpick i).choose_spec
  suffices hsub : ∀ (d : ℕ), d ≤ k + 1 → ∀ (q : ℕ), (q + 1) * 2 ^ d ≤ 2 ^ (k + 1) →
      (∀ i : Fin (2 ^ (k + 1)), q * 2 ^ d ≤ i.1 → i.1 < (q + 1) * 2 ^ d →
        k + 1 - d ≤ slotLevel (s i)) → False by
    exact hsub (k + 1) le_rfl 0 (by simp) (fun _ _ _ => by simp)
  intro d
  induction d with
  | zero =>
    intro _ q hq hall
    have hi_lt : q < 2 ^ (k + 1) := by simpa using hq
    have hge := hall ⟨q, hi_lt⟩ (by simp) (by simp)
    have hle := slotLevel_le (s ⟨q, hi_lt⟩)
    omega
  | succ d ih =>
    intro hd q hq hall
    let ℓ : ℕ := k - d
    have hℓ_eq : k + 1 - (d + 1) = ℓ := by omega
    have hq_split : (q + 1) * 2 ^ (d + 1) = (2 * q + 2) * 2 ^ d := by rw [pow_succ]; ring
    have hq_lo_eq : q * 2 ^ (d + 1) = (2 * q) * 2 ^ d := by rw [pow_succ]; ring
    have hpos_d : 0 < 2 ^ d := pow_pos (by omega) _
    have hqL : (2 * q + 1) * 2 ^ d ≤ 2 ^ (k + 1) := by nlinarith
    have hqR : (2 * q + 1 + 1) * 2 ^ d ≤ 2 ^ (k + 1) := by nlinarith
    by_cases hL : ∃ i₁ : Fin (2 ^ (k + 1)),
        (2 * q) * 2 ^ d ≤ i₁.1 ∧ i₁.1 < (2 * q + 1) * 2 ^ d ∧ slotLevel (s i₁) = ℓ
    · by_cases hR : ∃ i₂ : Fin (2 ^ (k + 1)),
          (2 * q + 1) * 2 ^ d ≤ i₂.1 ∧ i₂.1 < (2 * q + 2) * 2 ^ d ∧ slotLevel (s i₂) = ℓ
      · obtain ⟨i₁, h1lo, h1hi, h1lvl⟩ := hL
        obtain ⟨i₂, h2lo, h2hi, h2lvl⟩ := hR
        apply hind (i₁, s i₁) (hs_mem i₁) (i₂, s i₂) (hs_mem i₂)
        have hpos_d1 : 0 < 2 ^ (d + 1) := pow_pos (by omega) _
        have hsub1 : k + 1 - ℓ = d + 1 := by omega
        have hsub0 : k - ℓ = d := by omega
        have hq1 : i₁.1 / 2 ^ (d + 1) = q := by
          apply le_antisymm
          · have hlt : i₁.1 < (q + 1) * 2 ^ (d + 1) := by nlinarith
            have := (Nat.div_lt_iff_lt_mul hpos_d1).mpr hlt; omega
          · exact (Nat.le_div_iff_mul_le hpos_d1).mpr (by nlinarith)
        have hq2 : i₂.1 / 2 ^ (d + 1) = q := by
          apply le_antisymm
          · have hlt : i₂.1 < (q + 1) * 2 ^ (d + 1) := by nlinarith
            have := (Nat.div_lt_iff_lt_mul hpos_d1).mpr hlt; omega
          · exact (Nat.le_div_iff_mul_le hpos_d1).mpr (by nlinarith)
        have hb1 : i₁.1 / 2 ^ d = 2 * q := by
          apply le_antisymm
          · have := (Nat.div_lt_iff_lt_mul hpos_d).mpr h1hi; omega
          · exact (Nat.le_div_iff_mul_le hpos_d).mpr h1lo
        have hb2 : i₂.1 / 2 ^ d = 2 * q + 1 := by
          apply le_antisymm
          · have := (Nat.div_lt_iff_lt_mul hpos_d).mpr h2hi; omega
          · exact (Nat.le_div_iff_mul_le hpos_d).mpr h2lo
        refine ⟨h1lvl.trans h2lvl.symm, ?_, ?_⟩
        · rw [h1lvl, hsub1, hq1, hq2]
        · rw [h1lvl, hsub0, hb1, hb2]; omega
      · apply ih (by omega) (2 * q + 1) hqR
        intro i hlo hhi
        have hge : ℓ ≤ slotLevel (s i) := by
          rw [← hℓ_eq]; exact hall i (by nlinarith) (by nlinarith)
        have hne : slotLevel (s i) ≠ ℓ := fun h => hR ⟨i, hlo, by omega, h⟩
        omega
    · apply ih (by omega) (2 * q) hqL
      intro i hlo hhi
      have hge : ℓ ≤ slotLevel (s i) := by
        rw [← hℓ_eq]; exact hall i (by nlinarith) (by nlinarith)
      have hne : slotLevel (s i) ≠ ℓ := fun h => hL ⟨i, hlo, hhi, h⟩
      omega

/-- Sharpness witness at `Δ = 1`: `K_2` with `2` blocks of size `2 * 1 - 1 = 1` has no
independent transversal. -/
theorem haxell_2delta_sub_one_fails_delta_one :
    ∃ (G : SimpleGraph (Fin 2 × Fin 1)),
      (∀ v, G.degree v ≤ 1) ∧
      (∀ i : Fin 2, (partBlock (Prod.fst : Fin 2 × Fin 1 → Fin 2) i).card = 2 * 1 - 1) ∧
      ¬ HasIndependentTransversal G Prod.fst :=
  ⟨twoPowWitness 0,
    fun v => le_of_eq (by simpa using twoPowWitness_degree_eq 0 v),
    fun i => by simpa using twoPowWitness_block_card 0 i,
    twoPowWitness_no_indepTransversal 0⟩

/-- **Sharpness Witness at `Δ = 2` (`2Δ - 1 = 3` fails!):**
Three disjoint copies of `K_{2,2}` on `12` vertices partitioned into `4` blocks of size `3` form a
`2`-regular graph with no independent transversal, showing Haxell's `2Δ` bound is exact. -/
theorem haxell_2delta_sub_one_fails :
    ∃ (G : SimpleGraph (Fin 4 × Fin 3)),
      (∀ v, G.degree v ≤ 2) ∧
      (∀ i : Fin 4, (partBlock (Prod.fst : Fin 4 × Fin 3 → Fin 4) i).card = 2 * 2 - 1) ∧
      ¬ HasIndependentTransversal G Prod.fst :=
  ⟨twoPowWitness 1,
    fun v => le_of_eq (by simpa using twoPowWitness_degree_eq 1 v),
    fun i => by simpa using twoPowWitness_block_card 1 i,
    twoPowWitness_no_indepTransversal 1⟩

/-- Complete bipartite graph `K_{Δ, Δ}` on `2` blocks of size `Δ` (`Δ ≥ 1`) is `Δ`-regular and has
no independent transversal. -/
theorem haxell_complete_bipartite_delta_fails {Δ : ℕ} (_hΔ : 1 ≤ Δ) :
    ∃ (G : SimpleGraph (Fin 2 × Fin Δ)),
      (∀ v, G.degree v ≤ Δ) ∧
      (∀ i : Fin 2, (partBlock (Prod.fst : Fin 2 × Fin Δ → Fin 2) i).card = Δ) ∧
      ¬ HasIndependentTransversal G Prod.fst := by
  let G : SimpleGraph (Fin 2 × Fin Δ) :=
    { Adj := fun x y => x.1 ≠ y.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hcard : (G.neighborFinset x).card ≤ Fintype.card (Fin Δ) := by
      refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) ?_
      intro y₁ hy₁ y₂ hy₂ hs
      have h1 : x.1 ≠ y₁.1 := (SimpleGraph.mem_neighborFinset G x y₁).mp hy₁
      have h2 : x.1 ≠ y₂.1 := (SimpleGraph.mem_neighborFinset G x y₂).mp hy₂
      exact Prod.ext (by omega : y₁.1 = y₂.1) hs
    convert hcard
    exact (Fintype.card_fin Δ).symm
  · intro i
    have hcard : (partBlock (Prod.fst : Fin 2 × Fin Δ → Fin 2) i).card = Fintype.card (Fin Δ) :=
      Finset.card_bij (fun x _ => x.2) (fun _ _ => Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ hs =>
          Prod.ext ((mem_partBlock.mp hx₁).trans (mem_partBlock.mp hx₂).symm) hs)
        (fun s _ => ⟨(i, s), mem_partBlock.mpr rfl, rfl⟩)
    simpa using hcard
  · rintro ⟨T, hind, hcard⟩
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hcard 0]; omega)
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by rw [hcard 1]; omega)
    rcases Finset.mem_filter.mp hx₀ with ⟨hx₀T, hx₀p⟩
    rcases Finset.mem_filter.mp hx₁ with ⟨hx₁T, hx₁p⟩
    exact hind x₀ hx₀T x₁ hx₁T (show x₀.1 ≠ x₁.1 by rw [hx₀p, hx₁p]; decide)

end CorollariesAndSharpness

end DATG.Core.HypergraphTransversals
