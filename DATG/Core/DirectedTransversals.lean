/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.Bridges
import DATG.Core.ListColoring
import DATG.Core.HypergraphTransversals
import Mathlib.Tactic

/-!
# DATG.Core.DirectedTransversals — Directed Haxell Acyclic Transversals, Local-Color-Degree Dichoosability & Sharp Oriented Lower-Bound Tower

Purely combinatorial formalization of the directed alternating-tree theory for acyclic transversals
in vertex-partitioned finite loopless digraphs (arbitrary digons permitted), with bridges to
`DATG.Core.HoleRotation`, `DATG.Core.Coverage`, `DATG.Core.Bridges`, `DATG.Core.ListColoring`, and
`DATG.Core.HypergraphTransversals`:

## Main Results
1. **Acyclic Transversals & Canonical Bridges (`Section 1`):**
   - `IsAcyclicTransversal`, `HasAcyclicTransversal`, and `IsPartialAcyclicTransversal` on
     `HoleRotation.Digraph V`, with exact bridges to `Coverage.Digraph V` via `Bridges.covToHR` /
     `Bridges.hrToCov` and to undirected `SimpleGraph V` independent transversals via the
     pure-digon digraph `ofSimpleGraph`.
2. **Directed Haxell Degree-Sum Master Theorem (`Section 2`):**
   - `directed_haxell_degree_sum`: constructive directed alternating-tree proof with sink-insertion
     swaps and a finite base-`(m + 2)` lexicographic potential, valid for all finite loopless
     digraphs with arbitrary digons.
   - `directed_haxell_degree_sum_rev` and `directed_haxell_degree_sum_cov`.
3. **Half-Haxell with One Singleton Block, Disjoint Transversals & Undirected Recovery (`Section 3`):**
   - `directed_haxell_half_singleton`: if `|V_{i₀}| ≥ 1` and `|V_i| ≥ max 1 (d⁺ + d⁻)` for all
     `i ≠ i₀` under `Δ⁺ ≤ d⁺, Δ⁻ ≤ d⁻`, then `(D, part)` admits an acyclic transversal (cutting
     Haxell's `2Δ` threshold in half on balanced oriented graphs while recovering classical `2Δ`
     with a free singleton block on pure digons via `haxell_two_delta_with_one_singleton_recovery`).
   - `directed_haxell_disjoint_transversals` and `directed_haxell_disjoint_transversals_of_pos`:
     extracting `t` pairwise disjoint acyclic transversals when `|V_{i₀}| ≥ t` and
     `|V_i| ≥ max 1 (d⁺ + d⁻) + t - 1` for `i ≠ i₀`.
4. **Directed Local-Color-Degree Acyclic List Coloring (`Section 4`):**
   - `directed_reed_local_color_degree_dichoosable`, `directed_reed_precolored_one_dichoosable`,
     and `directed_reed_local_color_degree_dichoosable_uniform`: unbounded-`Δ`, arbitrary-digon
     acyclic list coloring at `|L(v)| ≥ max 1 (d⁺ + d⁻)` with one precolored vertex `|L(v₀)| ≥ 1`.
5. **Infinite `3^m`-Regular Oriented Lower-Bound Tower (`Section 5`):**
   - `towerDigraph m` on `3^(m + 1)` blocks of size `(3^(m + 1) - 1) / 2` and
     `oriented_acyclic_transversal_lower_bound_tower`: for every `m : ℕ`, a `3^m`-in/`3^m`-out
     regular oriented graph with zero acyclic transversals, pinning the universal oriented constant
     to `[3/4, 1]`.
-/

namespace DATG.Core.DirectedTransversals

open scoped BigOperators Classical
open DATG.Core.HoleRotation
open DATG.Core.HypergraphTransversals

/-! ## Section 1: Acyclic Transversals, Bridges & Pure-Digon Recovery -/

section TransversalAPI

variable {V I : Type*}

/-- A vertex subset `T` is an acyclic transversal of `(D, part)` if `D[T]` is acyclic and `T`
intersects every block `part⁻¹(i)` in exactly one vertex. -/
def IsAcyclicTransversal [DecidableEq I] (D : HoleRotation.Digraph V) (part : V → I)
    (T : Finset V) : Prop :=
  D.IsAcyclic T ∧ ∀ i : I, (T.filter fun v => part v = i).card = 1

/-- Existence of an acyclic transversal of `(D, part)`. -/
def HasAcyclicTransversal [DecidableEq I] (D : HoleRotation.Digraph V) (part : V → I) : Prop :=
  ∃ T : Finset V, IsAcyclicTransversal D part T

/-- A partial acyclic transversal: `D[T]` is acyclic and `T` contains at most one vertex from each
block of `part`. -/
def IsPartialAcyclicTransversal (D : HoleRotation.Digraph V) (part : V → I) (T : Finset V) :
    Prop :=
  D.IsAcyclic T ∧ ∀ u ∈ T, ∀ v ∈ T, part u = part v → u = v

theorem isAcyclicTransversal_iff_partial_and_hit [DecidableEq I] (D : HoleRotation.Digraph V)
    (part : V → I) (T : Finset V) :
    IsAcyclicTransversal D part T ↔
      IsPartialAcyclicTransversal D part T ∧ ∀ i : I, ∃ v ∈ T, part v = i := by
  constructor
  · rintro ⟨hA, hcard⟩
    refine ⟨⟨hA, fun u hu v hv hp => ?_⟩, fun i => ?_⟩
    · by_contra hne
      have hsub : ({u, v} : Finset V) ⊆ T.filter fun w => part w = part u := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_filter.mpr ⟨hu, rfl⟩
        · rw [Finset.mem_singleton.mp hw']
          exact Finset.mem_filter.mpr ⟨hv, hp.symm⟩
      have h2 : 2 ≤ (T.filter fun w => part w = part u).card := by
        calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card hsub
      have h1 := hcard (part u)
      omega
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hcard i]; omega)
      exact ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
  · rintro ⟨⟨hA, hinj⟩, hhit⟩
    refine ⟨hA, fun i => ?_⟩
    obtain ⟨v, hvT, hvp⟩ := hhit i
    have hfilt : (T.filter fun w => part w = i) = {v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hwT, hwp⟩
        exact hinj w hwT v hvT (hwp.trans hvp.symm)
      · rintro rfl
        exact ⟨hvT, hvp⟩
    rw [hfilt, Finset.card_singleton]

theorem isAcyclicTransversal_rev_iff [DecidableEq I] (D : HoleRotation.Digraph V) (part : V → I)
    (T : Finset V) :
    IsAcyclicTransversal D.rev part T ↔ IsAcyclicTransversal D part T :=
  and_congr (D.isAcyclic_rev_iff T) Iff.rfl

theorem hasAcyclicTransversal_rev_iff [DecidableEq I] (D : HoleRotation.Digraph V) (part : V → I) :
    HasAcyclicTransversal D.rev part ↔ HasAcyclicTransversal D part :=
  exists_congr fun T => isAcyclicTransversal_rev_iff D part T

/-- Acyclic transversal predicate for `Coverage.Digraph V` via the canonical bridge
`Bridges.covToHR`. -/
def IsAcyclicTransversalCov [DecidableEq I] (D : Coverage.Digraph V) (part : V → I)
    (T : Finset V) : Prop :=
  IsAcyclicTransversal (Bridges.covToHR D) part T

/-- Existence of an acyclic transversal for `Coverage.Digraph V`. -/
def HasAcyclicTransversalCov [DecidableEq I] (D : Coverage.Digraph V) (part : V → I) : Prop :=
  HasAcyclicTransversal (Bridges.covToHR D) part

@[simp]
theorem isAcyclicTransversalCov_hrToCov_iff [DecidableEq I] (D : HoleRotation.Digraph V)
    (part : V → I) (T : Finset V) :
    IsAcyclicTransversalCov (Bridges.hrToCov D) part T ↔ IsAcyclicTransversal D part T :=
  Iff.rfl

@[simp]
theorem hasAcyclicTransversalCov_hrToCov_iff [DecidableEq I] (D : HoleRotation.Digraph V)
    (part : V → I) :
    HasAcyclicTransversalCov (Bridges.hrToCov D) part ↔ HasAcyclicTransversal D part :=
  Iff.rfl

/-- Pure-digon (symmetric) loopless digraph obtained from an undirected `SimpleGraph V` by
replacing every undirected edge with a pair of opposite arcs. -/
def ofSimpleGraph (G : SimpleGraph V) : HoleRotation.Digraph V where
  adj u v := G.Adj u v
  loopless v := G.loopless.irrefl v

theorem ofSimpleGraph_outDeg_eq [Fintype V] (G : SimpleGraph V) (v : V) :
    (ofSimpleGraph G).outDeg v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold HoleRotation.Digraph.outDeg HoleRotation.Digraph.outDegOn
  congr 1
  ext u
  rw [HoleRotation.Digraph.mem_outNbrsOn, SimpleGraph.mem_neighborFinset]
  simp [ofSimpleGraph]

theorem ofSimpleGraph_inDeg_eq [Fintype V] (G : SimpleGraph V) (v : V) :
    (ofSimpleGraph G).inDeg v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold HoleRotation.Digraph.inDeg HoleRotation.Digraph.inDegOn
  congr 1
  ext u
  rw [HoleRotation.Digraph.mem_inNbrsOn, SimpleGraph.mem_neighborFinset]
  simp [ofSimpleGraph, SimpleGraph.adj_comm]

theorem ofSimpleGraph_isAcyclic_iff (G : SimpleGraph V) (S : Finset V) :
    (ofSimpleGraph G).IsAcyclic S ↔ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
  constructor
  · intro hA u hu v hv huv
    have h1 : (ofSimpleGraph G).stepIn S u v := ⟨hu, hv, huv⟩
    have h2 : (ofSimpleGraph G).stepIn S v u := ⟨hv, hu, huv.symm⟩
    exact hA u (Relation.TransGen.tail (Relation.TransGen.single h1) h2)
  · intro hind
    exact (ofSimpleGraph G).isAcyclic_of_isIndep hind

theorem ofSimpleGraph_isAcyclicTransversal_iff [DecidableEq I] (G : SimpleGraph V) (part : V → I)
    (T : Finset V) :
    IsAcyclicTransversal (ofSimpleGraph G) part T ↔ IsIndependentTransversal G part T :=
  and_congr (ofSimpleGraph_isAcyclic_iff G T) Iff.rfl

theorem ofSimpleGraph_hasAcyclicTransversal_iff [DecidableEq I] (G : SimpleGraph V) (part : V → I) :
    HasAcyclicTransversal (ofSimpleGraph G) part ↔ HasIndependentTransversal G part :=
  exists_congr fun T => ofSimpleGraph_isAcyclicTransversal_iff G part T

end TransversalAPI

/-! ## Section 2: Constructive Directed Alternating Tree & Degree-Sum Master Theorem -/

section DirectedAlternatingTree

/-- Base-`(m + 2)` potential function padded on the right with `m + 1`. Appending a digit `d' ≤ m`
strictly decreases `potAux`, and replacing entry `j` by a strictly smaller digit while truncating
after `j` also strictly decreases `potAux`. -/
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
    have ih := potAux_lt_pow m s ds fun x hx => hds x (List.mem_cons_of_mem d hx)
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
  | 0, _, _, _, hj, _, _ => by omega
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

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

/-- Out-neighbors of `x` inside a partial acyclic transversal `T`. -/
private noncomputable def dirBlockOf (D : HoleRotation.Digraph V) (T : Finset V) (x : V) :
    Finset V :=
  D.outNbrsOn T x

omit [DecidableEq V] [DecidableEq I] in
private lemma mem_dirBlockOf {D : HoleRotation.Digraph V} {T : Finset V} {x u : V} :
    u ∈ dirBlockOf D T x ↔ u ∈ T ∧ D.adj x u :=
  D.mem_outNbrsOn

/-- Cardinalities of blocking out-neighbor sets along a directed alternating list `L`. -/
private noncomputable def dirBlockSizes (D : HoleRotation.Digraph V) (T : Finset V) (L : List V) :
    List ℕ :=
  L.map fun x => (dirBlockOf D T x).card

/-- Union of all blocking out-neighbor sets along `L`. -/
private noncomputable def dirBlockUnion (D : HoleRotation.Digraph V) (T : Finset V) (L : List V) :
    Finset V :=
  L.toFinset.biUnion (dirBlockOf D T)

/-- A directed `T`-alternating list rooted at an uncovered block `i₀`:
- every `L[i]` lies in `i₀` or in a block already hit by `dirBlockOf D T L[j]` for some `j < i`;
- `L[i]` sends no out-arcs into `dirBlockOf D T L[j]` for `j < i`;
- no earlier `L[j]` (`j < i`) sends an arc to `L[i]`;
- every `L[i]` has at least one out-neighbor in `T`. -/
private structure IsDirAltList (D : HoleRotation.Digraph V) (part : V → I) (T : Finset V)
    (i₀ : I) (L : List V) : Prop where
  part_covered : ∀ i (hi : i < L.length),
    part L[i] = i₀ ∨ ∃ j : ℕ, ∃ hj : j < i,
      ∃ u ∈ dirBlockOf D T (L[j]'(lt_trans hj hi)), part u = part L[i]
  no_prev_out : ∀ i j (hi : i < L.length) (hj : j < i),
    ∀ u ∈ dirBlockOf D T (L[j]'(lt_trans hj hi)), ¬ D.adj L[i] u
  no_forward_arc : ∀ i j (hi : i < L.length) (hj : j < i),
    ¬ D.adj (L[j]'(lt_trans hj hi)) L[i]
  blocks_nonempty : ∀ i (hi : i < L.length), (dirBlockOf D T L[i]).Nonempty

omit [DecidableEq V] [DecidableEq I] in
private lemma IsDirAltList.blocks_disjoint {D : HoleRotation.Digraph V} {part : V → I}
    {T : Finset V} {i₀ : I} {L : List V} (hL : IsDirAltList D part T i₀ L) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hne : i ≠ j) :
    Disjoint (dirBlockOf D T L[i]) (dirBlockOf D T L[j]) := by
  rw [Finset.disjoint_left]
  intro u hui huj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hL.no_prev_out j i hj hlt u hui (mem_dirBlockOf.mp huj).2
  · exact hL.no_prev_out i j hi hgt u huj (mem_dirBlockOf.mp hui).2

omit [DecidableEq V] [DecidableEq I] in
private lemma IsDirAltList.nodup {D : HoleRotation.Digraph V} {part : V → I}
    {T : Finset V} {i₀ : I} {L : List V} (hL : IsDirAltList D part T i₀ L) : L.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  have hval : (L[i.1]'i.2) = (L[j.1]'j.2) := hij
  have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  have hdisj := hL.blocks_disjoint i.2 j.2 hne'
  rw [hval] at hdisj
  obtain ⟨u, hu⟩ := hL.blocks_nonempty j.1 j.2
  exact Finset.disjoint_left.mp hdisj hu hu

omit [DecidableEq I] in
private lemma dirBlockUnion_subset {D : HoleRotation.Digraph V} {T : Finset V} {L : List V} :
    dirBlockUnion D T L ⊆ T := by
  intro u hu
  rcases Finset.mem_biUnion.mp hu with ⟨x, _, hux⟩
  exact (mem_dirBlockOf.mp hux).1

omit [DecidableEq I] in
private lemma IsDirAltList.blockUnion_card_eq_sum {D : HoleRotation.Digraph V} {part : V → I}
    {T : Finset V} {i₀ : I} {L : List V} (hL : IsDirAltList D part T i₀ L) :
    (dirBlockUnion D T L).card = (dirBlockSizes D T L).sum := by
  have hpair : (L.toFinset : Set V).PairwiseDisjoint (dirBlockOf D T) := by
    intro x₁ hx₁ x₂ hx₂ hne
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx₁)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx₂)
    have hij : i ≠ j := fun h => hne (by subst h; rfl)
    exact hL.blocks_disjoint hi hj hij
  have hsum_finset : (dirBlockUnion D T L).card = ∑ x ∈ L.toFinset, (dirBlockOf D T x).card :=
    Finset.card_biUnion hpair
  rw [hsum_finset, List.sum_toFinset _ hL.nodup]
  rfl

omit [DecidableEq I] in
private lemma IsDirAltList.length_le_blockUnion_card {D : HoleRotation.Digraph V} {part : V → I}
    {T : Finset V} {i₀ : I} {L : List V} (hL : IsDirAltList D part T i₀ L) :
    L.length ≤ (dirBlockUnion D T L).card := by
  rw [hL.blockUnion_card_eq_sum]
  have haux : ∀ (xs : List V), (∀ x ∈ xs, 1 ≤ (dirBlockOf D T x).card) →
      xs.length ≤ (xs.map fun x => (dirBlockOf D T x).card).sum := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hx := hxs x (List.mem_cons_self ..)
      have hrest := ih fun y hy => hxs y (List.mem_cons_of_mem x hy)
      omega
  apply haux
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact Finset.card_pos.mpr (hL.blocks_nonempty i hi)

omit [DecidableEq I] in
private lemma IsDirAltList.length_le_card {D : HoleRotation.Digraph V} {part : V → I}
    {T : Finset V} {i₀ : I} {L : List V} (hL : IsDirAltList D part T i₀ L) :
    L.length ≤ T.card :=
  hL.length_le_blockUnion_card.trans (Finset.card_le_card dirBlockUnion_subset)

omit [DecidableEq V] [DecidableEq I] in
private lemma dirBlockSizes_le_card {D : HoleRotation.Digraph V} {T : Finset V} {L : List V} :
    ∀ d ∈ dirBlockSizes D T L, d ≤ T.card := by
  intro d hd
  rcases List.mem_map.mp hd with ⟨x, _, rfl⟩
  exact Finset.card_le_card (Finset.filter_subset _ T)

omit [DecidableEq V] [DecidableEq I] in
private lemma dirBlockSizes_length {D : HoleRotation.Digraph V} {T : Finset V} {L : List V} :
    (dirBlockSizes D T L).length = L.length := by
  simp [dirBlockSizes]

omit [DecidableEq I] in
/-- Downward sink-replacement cascade: given a partial acyclic transversal `T` of size `m`
missing block `i₀`, a directed alternating list `L`, and a sink-candidate `x` (having no out-arcs
into `T`, no in-arcs from `L`, and lying in `i₀` or a block of `dirBlockUnion D T L`), either `T`
enlarges to size `m + 1`, or a sink swap yields a same-size partial acyclic transversal `T₁`
missing `i₀` and a truncated alternating list `L₁` strictly decreasing `dirBlockSizes` at some
position `j < L.length`. -/
private theorem dir_haxell_augment_step (D : HoleRotation.Digraph V) (part : V → I) (i₀ : I)
    (m : ℕ) :
    ∀ (k : ℕ) (T : Finset V) (L : List V) (x : V),
      L.length = k →
      IsPartialAcyclicTransversal D part T →
      T.card = m →
      (∀ v ∈ T, part v ≠ i₀) →
      IsDirAltList D part T i₀ L →
      (part x = i₀ ∨ ∃ u ∈ dirBlockUnion D T L, part u = part x) →
      (∀ v ∈ T, ¬ D.adj x v) →
      (∀ i (hi : i < L.length), ¬ D.adj L[i] x) →
      (∃ T₁ : Finset V, IsPartialAcyclicTransversal D part T₁ ∧ T₁.card = m + 1) ∨
      (∃ (T₁ : Finset V) (L₁ : List V) (j d' : ℕ) (hj : j < (dirBlockSizes D T L).length),
        IsPartialAcyclicTransversal D part T₁ ∧ T₁.card = m ∧ (∀ v ∈ T₁, part v ≠ i₀) ∧
        IsDirAltList D part T₁ i₀ L₁ ∧
        dirBlockSizes D T₁ L₁ = (dirBlockSizes D T L).take j ++ [d'] ∧
        d' < (dirBlockSizes D T L)[j]) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T L x hk hT hTcard hi₀ hL hpart hno_out hno_from_L
    rcases hpart with hroot | ⟨u, huM, hueq⟩
    · -- Subcase 2a: `x` lies in the uncovered block `i₀` and is a sink relative to `T`.
      left
      have hx_notT : x ∉ T := fun hxT => hi₀ x hxT hroot
      refine ⟨insert x T, ⟨by convert D.isAcyclic_insert_of_no_out hT.1 hno_out, ?_⟩, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haT <;>
          rcases Finset.mem_insert.mp hb with rfl | hbT
        · rfl
        · exfalso; exact hi₀ b hbT (hab.symm.trans hroot)
        · exfalso; exact hi₀ a haT (hab.trans hroot)
        · exact hT.2 a haT b hbT hab
      · rw [Finset.card_insert_of_notMem hx_notT, hTcard]
    · -- Subcase 2b: `x` shares its block with `u ∈ dirBlockOf D T L[j]` for some `j < L.length`.
      rcases Finset.mem_biUnion.mp huM with ⟨xj, hxj_mem, huxj⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxj_mem)
      have huT : u ∈ T := (mem_dirBlockOf.mp huxj).1
      have hne_xu : x ≠ u := fun hEq => hno_from_L j hj (hEq ▸ (mem_dirBlockOf.mp huxj).2)
      have hx_not_erase : x ∉ T.erase u := by
        intro hxmem
        have hxT : x ∈ T := Finset.mem_of_mem_erase hxmem
        exact hne_xu (hT.2 x hxT u huT hueq.symm)
      let T' : Finset V := insert x (T.erase u)
      have hT'_acyc : D.IsAcyclic T' := by
        convert D.isAcyclic_insert_of_no_out (hT.1.mono (Finset.erase_subset u T))
          fun v hv => hno_out v (Finset.mem_of_mem_erase hv)
      have hT'_part : IsPartialAcyclicTransversal D part T' := by
        refine ⟨hT'_acyc, fun a ha b hb hab => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · rfl
        · exfalso
          have hbu : b = u := hT.2 b (Finset.mem_of_mem_erase hb') u huT (hab.symm.trans hueq.symm)
          exact (Finset.mem_erase.mp hb').1 hbu
        · exfalso
          have hau : a = u := hT.2 a (Finset.mem_of_mem_erase ha') u huT (hab.trans hueq.symm)
          exact (Finset.mem_erase.mp ha').1 hau
        · exact hT.2 a (Finset.mem_of_mem_erase ha') b (Finset.mem_of_mem_erase hb') hab
      have hT'card : T'.card = m := by
        rw [Finset.card_insert_of_notMem hx_not_erase, Finset.card_erase_of_mem huT, hTcard]
        have hmpos : 1 ≤ m := by rw [← hTcard]; exact Finset.card_pos.mpr ⟨u, huT⟩
        omega
      have hi₀' : ∀ v ∈ T', part v ≠ i₀ := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · rw [← hueq]; exact hi₀ u huT
        · exact hi₀ v (Finset.mem_of_mem_erase hv')
      have hblock_eq_lt : ∀ i (hi : i < j),
          dirBlockOf D T' (L[i]'(lt_trans hi hj)) = dirBlockOf D T (L[i]'(lt_trans hi hj)) := by
        intro i hi
        have hil : i < L.length := lt_trans hi hj
        ext v
        simp only [mem_dirBlockOf, T', Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, hvT⟩, hadj⟩
          · exact (hno_from_L i hil hadj).elim
          · exact ⟨hvT, hadj⟩
        · rintro ⟨hvT, hadj⟩
          have hvu : v ≠ u := fun hEq => by
            subst hEq
            exact hL.no_prev_out j i hj hi v (mem_dirBlockOf.mpr ⟨hvT, hadj⟩)
              (mem_dirBlockOf.mp huxj).2
          exact ⟨Or.inr ⟨hvu, hvT⟩, hadj⟩
      have hblock_eq_j : dirBlockOf D T' L[j] = (dirBlockOf D T L[j]).erase u := by
        ext v
        simp only [mem_dirBlockOf, T', Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hvu, hvT⟩, hadj⟩
          · exact (hno_from_L j hj hadj).elim
          · exact ⟨hvu, hvT, hadj⟩
        · rintro ⟨hvu, hvT, hadj⟩
          exact ⟨Or.inr ⟨hvu, hvT⟩, hadj⟩
      let Lpre : List V := L.take j
      have hLpre_len : Lpre.length = j := by
        simp [Lpre, List.length_take, Nat.min_eq_left (le_of_lt hj)]
      have hLpre_get : ∀ i (hi : i < Lpre.length),
          Lpre[i] = L[i]'(lt_trans (hLpre_len ▸ hi) hj) := by
        intro i hi
        simp [Lpre, List.getElem_take]
      have hLpre_alt : IsDirAltList D part T' i₀ Lpre := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i hi
          rw [hLpre_get i hi]
          rcases hL.part_covered i (lt_trans (hLpre_len ▸ hi) hj) with hr | ⟨i', hi', w, hw, hwEq⟩
          · exact Or.inl hr
          · refine Or.inr ⟨i', hi', w, ?_, hwEq⟩
            have hi'lt : i' < Lpre.length := lt_trans hi' hi
            rw [hLpre_get i' hi'lt, hblock_eq_lt i' (lt_trans hi' (hLpre_len ▸ hi))]
            exact hw
        · intro i₁ i₂ hi₁ hi₂ w hw
          rw [hLpre_get i₁ hi₁]
          rw [hLpre_get i₂ (lt_trans hi₂ hi₁),
            hblock_eq_lt i₂ (lt_trans hi₂ (hLpre_len ▸ hi₁))] at hw
          exact hL.no_prev_out i₁ i₂ (lt_trans (hLpre_len ▸ hi₁) hj) hi₂ w hw
        · intro i₁ i₂ hi₁ hi₂
          rw [hLpre_get i₁ hi₁, hLpre_get i₂ (lt_trans hi₂ hi₁)]
          exact hL.no_forward_arc i₁ i₂ (lt_trans (hLpre_len ▸ hi₁) hj) hi₂
        · intro i hi
          rw [hLpre_get i hi, hblock_eq_lt i (hLpre_len ▸ hi)]
          exact hL.blocks_nonempty i (lt_trans (hLpre_len ▸ hi) hj)
      have hbs_pre : dirBlockSizes D T' Lpre = (dirBlockSizes D T L).take j := by
        apply List.ext_getElem
        · simp [dirBlockSizes, hLpre_len, List.length_take, Nat.min_eq_left (le_of_lt hj)]
        · intro i hi₁ hi₂
          have hi : i < Lpre.length := by simpa [dirBlockSizes] using hi₁
          have hget1 : (dirBlockSizes D T' Lpre)[i] = (dirBlockOf D T' Lpre[i]).card := by
            simp [dirBlockSizes]
          have hget2 : ((dirBlockSizes D T L).take j)[i] =
              (dirBlockOf D T (L[i]'(lt_trans (hLpre_len ▸ hi) hj))).card := by
            simp [dirBlockSizes, List.getElem_take]
          rw [hget1, hget2, hLpre_get i hi, hblock_eq_lt i (hLpre_len ▸ hi)]
      by_cases hrem : ((dirBlockOf D T L[j]).erase u).Nonempty
      · -- Blocking set at `j` shrinks strictly while staying nonempty.
        right
        let Lj : List V := Lpre ++ [L[j]]
        have hLj_len : Lj.length = j + 1 := by simp [Lj, hLpre_len]
        have hLj_get_lt : ∀ i (hi : i < j), Lj[i]'(by omega) = L[i]'(lt_trans hi hj) := by
          intro i hi
          simp only [Lj]
          rw [List.getElem_append_left (by omega)]
          exact hLpre_get i (by omega)
        have hLj_get_eq : Lj[j]'(by omega) = L[j] := by
          simp [Lj, List.getElem_append_right, hLpre_len]
        have hLj_get_any : ∀ t (ht : t < Lj.length), Lj[t] = L[t]'(by omega) := by
          intro t ht
          by_cases htj : t < j
          · exact hLj_get_lt t htj
          · have htq : t = j := by omega
            subst htq; exact hLj_get_eq
        have hLj_alt : IsDirAltList D part T' i₀ Lj := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro i hi
            rw [hLj_get_any i hi]
            rcases hL.part_covered i (by omega) with hr | ⟨i', hi', w, hw, hwEq⟩
            · exact Or.inl hr
            · refine Or.inr ⟨i', hi', w, ?_, hwEq⟩
              have hi'j : i' < j := by omega
              rw [hLj_get_lt i' hi'j, hblock_eq_lt i' hi'j]
              exact hw
          · intro i₁ i₂ hi₁ hi₂ w hw
            have hi₂j : i₂ < j := by omega
            rw [hLj_get_any i₁ hi₁]
            rw [hLj_get_lt i₂ hi₂j, hblock_eq_lt i₂ hi₂j] at hw
            exact hL.no_prev_out i₁ i₂ (by omega) hi₂ w hw
          · intro i₁ i₂ hi₁ hi₂
            rw [hLj_get_any i₁ hi₁, hLj_get_any i₂ (lt_trans hi₂ hi₁)]
            exact hL.no_forward_arc i₁ i₂ (by omega) hi₂
          · intro i hi
            by_cases hij : i < j
            · rw [hLj_get_lt i hij, hblock_eq_lt i hij]
              exact hL.blocks_nonempty i (lt_trans hij hj)
            · have hieq : i = j := by omega
              subst hieq
              rw [hLj_get_eq, hblock_eq_j]
              exact hrem
        have hlt_card : ((dirBlockOf D T L[j]).erase u).card < (dirBlockOf D T L[j]).card :=
          Finset.card_erase_lt_of_mem huxj
        have hj_bs : j < (dirBlockSizes D T L).length := by simpa [dirBlockSizes] using hj
        refine ⟨T', Lj, j, ((dirBlockOf D T L[j]).erase u).card, hj_bs, hT'_part, hT'card, hi₀',
          hLj_alt, ?_, ?_⟩
        · change (Lpre ++ [L[j]]).map (fun y => (dirBlockOf D T' y).card) = _
          rw [List.map_append]
          change dirBlockSizes D T' Lpre ++ [(dirBlockOf D T' L[j]).card] = _
          rw [hbs_pre, hblock_eq_j]
        · simpa [dirBlockSizes] using hlt_card
      · -- Blocking set at `j` empties: `L[j]` is now a sink relative to `T'`, recurse on `Lpre`.
        rw [Finset.not_nonempty_iff_eq_empty] at hrem
        have hno_out_Lj : ∀ v ∈ T', ¬ D.adj L[j] v := by
          intro v hvT' hadj
          have hv_blk : v ∈ dirBlockOf D T' L[j] := mem_dirBlockOf.mpr ⟨hvT', hadj⟩
          rw [hblock_eq_j, hrem] at hv_blk
          exact Finset.notMem_empty v hv_blk
        have hpart_Lj : part L[j] = i₀ ∨ ∃ w ∈ dirBlockUnion D T' Lpre, part w = part L[j] := by
          rcases hL.part_covered j hj with hr | ⟨i', hi', w, hw, hwEq⟩
          · exact Or.inl hr
          · refine Or.inr ⟨w, ?_, hwEq⟩
            refine Finset.mem_biUnion.mpr ⟨Lpre[i']'(by omega), ?_, ?_⟩
            · exact List.mem_toFinset.mpr (List.getElem_mem _)
            · rw [hLpre_get i' (by omega), hblock_eq_lt i' hi']
              exact hw
        have hno_from_Lpre : ∀ i (hi : i < Lpre.length), ¬ D.adj Lpre[i] L[j] := by
          intro i hi
          rw [hLpre_get i hi]
          exact hL.no_forward_arc j i hj (hLpre_len ▸ hi)
        rcases ih j (hk ▸ hj) T' Lpre L[j] hLpre_len hT'_part hT'card hi₀' hLpre_alt hpart_Lj
          hno_out_Lj hno_from_Lpre with hbig | ⟨T₁, L₁, j', d', hj', hT₁, hT₁card, hi₀₁, hL₁,
            hbs₁, hd'⟩
        · exact Or.inl hbig
        · right
          have hj'_lt_j : j' < j := by
            rw [hbs_pre, List.length_take] at hj'
            omega
          have hj'_bs : j' < (dirBlockSizes D T L).length := by
            have : j < (dirBlockSizes D T L).length := by simpa [dirBlockSizes] using hj
            omega
          refine ⟨T₁, L₁, j', d', hj'_bs, hT₁, hT₁card, hi₀₁, hL₁, ?_, ?_⟩
          · rw [hbs₁, hbs_pre, List.take_take, Nat.min_eq_left (le_of_lt hj'_lt_j)]
          · have hd'' :
                d' < ((dirBlockSizes D T L).take j)[j']'(by rw [← hbs_pre]; exact hj') := by
              simpa only [hbs_pre] using hd'
            simpa only [List.getElem_take] using hd''

/-- **Directed Haxell Degree-Sum Master Theorem:**
Let `D` be a finite loopless digraph (arbitrary digons permitted) and `part : V → I` a vertex
partition. Suppose that for every nonempty block subset `A₀ ⊆ I`, every `M ⊆ V` with
`|M| + 1 = |A₀|`, and every `X ⊆ V` with `|X| + 1 ≤ |A₀|` such that every `x ∈ X` has an
out-neighbor in `M` and every `u ∈ M` has an in-neighbor in `X`, we have
`∑ u ∈ M, D.inDeg u + ∑ x ∈ X, D.outDeg x < ∑ i ∈ A₀, |V_i|`.
Then `(D, part)` admits an acyclic transversal `T`. -/
theorem directed_haxell_degree_sum [Fintype V] [Fintype I]
    (D : HoleRotation.Digraph V) (part : V → I)
    (hsum : ∀ (A₀ : Finset I), A₀.Nonempty →
      ∀ (M X : Finset V), M.card + 1 = A₀.card → X.card + 1 ≤ A₀.card →
        (∀ x ∈ X, ∃ u ∈ M, D.adj x u) → (∀ u ∈ M, ∃ x ∈ X, D.adj x u) →
        (∑ u ∈ M, D.inDeg u) + (∑ x ∈ X, D.outDeg x) < ∑ i ∈ A₀, (partBlock part i).card) :
    HasAcyclicTransversal D part := by
  by_contra hno
  let partialCards : Finset ℕ :=
    (Finset.univ.powerset.filter (IsPartialAcyclicTransversal D part)).image Finset.card
  have hpc_ne : partialCards.Nonempty := by
    refine ⟨0, Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset _, D.isAcyclic_empty, by simp⟩, Finset.card_empty⟩⟩
  let m : ℕ := partialCards.max' hpc_ne
  have hm_mem : m ∈ partialCards := Finset.max'_mem partialCards hpc_ne
  have hm_max : ∀ T₁ : Finset V, IsPartialAcyclicTransversal D part T₁ → T₁.card ≤ m := by
    intro T₁ hT₁
    exact Finset.le_max' partialCards T₁.card
      (Finset.mem_image.mpr ⟨T₁, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ T₁), hT₁⟩, rfl⟩)
  rcases Finset.mem_image.mp hm_mem with ⟨T₀, hT₀f, hT₀card⟩
  have hT₀ : IsPartialAcyclicTransversal D part T₀ := (Finset.mem_filter.mp hT₀f).2
  have hex_miss : ∀ T : Finset V, IsPartialAcyclicTransversal D part T →
      ∃ i₀ : I, ∀ v ∈ T, part v ≠ i₀ := by
    intro T hT
    by_contra h
    push Not at h
    exact hno ⟨T, (isAcyclicTransversal_iff_partial_and_hit D part T).mpr ⟨hT, h⟩⟩
  have hcontra : ∀ (p : ℕ) (T : Finset V) (i₀ : I) (L : List V),
      potAux m m (dirBlockSizes D T L) = p →
      IsPartialAcyclicTransversal D part T → T.card = m → (∀ v ∈ T, part v ≠ i₀) →
      IsDirAltList D part T i₀ L → False := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro T i₀ L hp hT hTcard hi₀ hL
      let X : Finset V := L.toFinset
      let M : Finset V := dirBlockUnion D T L
      let A₀ : Finset I := insert i₀ (M.image part)
      have hM_sub_T : M ⊆ T := dirBlockUnion_subset
      have hX_le_M : X.card ≤ M.card := by
        rw [List.toFinset_card_of_nodup hL.nodup]
        exact hL.length_le_blockUnion_card
      have hi₀_not_img : i₀ ∉ M.image part := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨u, huM, huEq⟩
        exact hi₀ u (hM_sub_T huM) huEq
      have hA₀_card : M.card + 1 = A₀.card := by
        have himg : (M.image part).card = M.card :=
          Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ hEq =>
            hT.2 u₁ (hM_sub_T hu₁) u₂ (hM_sub_T hu₂) hEq
        rw [show A₀ = insert i₀ (M.image part) from rfl,
          Finset.card_insert_of_notMem hi₀_not_img, himg]
      have hX_card_le : X.card + 1 ≤ A₀.card := by omega
      have hX_to_M : ∀ x ∈ X, ∃ u ∈ M, D.adj x u := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
        obtain ⟨u, hu⟩ := hL.blocks_nonempty i hi
        exact ⟨u, Finset.mem_biUnion.mpr ⟨L[i], hx, hu⟩, (mem_dirBlockOf.mp hu).2⟩
      have hM_from_X : ∀ u ∈ M, ∃ x ∈ X, D.adj x u := by
        intro u hu
        rcases Finset.mem_biUnion.mp hu with ⟨x, hxX, hux⟩
        exact ⟨x, hxX, (mem_dirBlockOf.mp hux).2⟩
      let VA₀ : Finset V := Finset.univ.filter fun v => part v ∈ A₀
      let F : Finset V := M.biUnion D.inNbrs ∪ X.biUnion D.outNbrs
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
      have hF_le : F.card ≤ (∑ u ∈ M, D.inDeg u) + (∑ x ∈ X, D.outDeg x) := by
        calc F.card
            ≤ (M.biUnion D.inNbrs).card + (X.biUnion D.outNbrs).card := Finset.card_union_le _ _
          _ ≤ (∑ u ∈ M, (D.inNbrs u).card) + (∑ x ∈ X, (D.outNbrs x).card) :=
              Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
          _ = (∑ u ∈ M, D.inDeg u) + (∑ x ∈ X, D.outDeg x) := rfl
      have hF_lt : F.card < VA₀.card := by
        rw [hVA₀_card]
        exact lt_of_le_of_lt hF_le
          (hsum A₀ ⟨i₀, Finset.mem_insert_self _ _⟩ M X hA₀_card hX_card_le hX_to_M hM_from_X)
      obtain ⟨x, hxVA₀, hxNotF⟩ := Finset.exists_mem_notMem_of_card_lt_card hF_lt
      have hxA₀ : part x ∈ A₀ := (Finset.mem_filter.mp hxVA₀).2
      have hxNoM : ∀ u ∈ M, ¬ D.adj x u := fun u huM hadj =>
        hxNotF (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨u, huM, D.mem_inNbrsOn.mpr ⟨Finset.mem_univ x, hadj⟩⟩))
      have hxNoFromX : ∀ y ∈ X, ¬ D.adj y x := fun y hyX hadj =>
        hxNotF (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨y, hyX, D.mem_outNbrsOn.mpr ⟨Finset.mem_univ x, hadj⟩⟩))
      have hno_from_L : ∀ i (hi : i < L.length), ¬ D.adj L[i] x := fun i hi =>
        hxNoFromX L[i] (List.mem_toFinset.mpr (List.getElem_mem hi))
      by_cases hne : (dirBlockOf D T x).Nonempty
      · -- Case 1: extend `L` by `x`, strictly decreasing `potAux`.
        let L' : List V := L ++ [x]
        have hL'_alt : IsDirAltList D part T i₀ L' := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro i hi
            by_cases hil : i < L.length
            · simp only [L']; rw [List.getElem_append_left hil]
              rcases hL.part_covered i hil with hr | ⟨j, hj, u, hu, huEq⟩
              · exact Or.inl hr
              · refine Or.inr ⟨j, hj, u, ?_, huEq⟩
                rw [List.getElem_append_left (lt_trans hj hil)]; exact hu
            · have hieq : i = L.length := by simp [L'] at hi; omega
              subst hieq
              simp only [L', List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
              rcases Finset.mem_insert.mp hxA₀ with hr | hmem
              · exact Or.inl hr
              · rcases Finset.mem_image.mp hmem with ⟨u, huM, huEq⟩
                rcases Finset.mem_biUnion.mp huM with ⟨y, hyX, huy⟩
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hyX)
                refine Or.inr ⟨j, hj, u, ?_, huEq⟩
                rw [List.getElem_append_left hj]; exact huy
          · intro i j hi hj u hu
            have hjl : j < L.length := by simp [L'] at hi; omega
            simp only [L'] at hu ⊢
            rw [List.getElem_append_left hjl] at hu
            by_cases hil : i < L.length
            · rw [List.getElem_append_left hil]
              exact hL.no_prev_out i j hil hj u hu
            · have hieq : i = L.length := by simp [L'] at hi; omega
              subst hieq
              simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
              exact hxNoM u (Finset.mem_biUnion.mpr
                ⟨L[j], List.mem_toFinset.mpr (List.getElem_mem hjl), hu⟩)
          · intro i j hi hj
            have hjl : j < L.length := by simp [L'] at hi; omega
            simp only [L']
            rw [List.getElem_append_left hjl]
            by_cases hil : i < L.length
            · rw [List.getElem_append_left hil]
              exact hL.no_forward_arc i j hil hj
            · have hieq : i = L.length := by simp [L'] at hi; omega
              subst hieq
              simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
              exact hno_from_L j hjl
          · intro i hi
            by_cases hil : i < L.length
            · simp only [L']; rw [List.getElem_append_left hil]
              exact hL.blocks_nonempty i hil
            · have hieq : i = L.length := by simp [L'] at hi; omega
              subst hieq; simp [L', hne]
        have hlen_lt : (dirBlockSizes D T L).length < m := by
          have h1 : L'.length ≤ T.card := hL'_alt.length_le_card
          rw [hTcard] at h1
          simp only [L', List.length_append, List.length_singleton] at h1
          rw [dirBlockSizes_length]
          omega
        have hbs_L' : dirBlockSizes D T L' = dirBlockSizes D T L ++ [(dirBlockOf D T x).card] := by
          simp [dirBlockSizes, L']
        have hpot_lt : potAux m m (dirBlockSizes D T L') < p := by
          rw [← hp, hbs_L']
          exact potAux_append_lt m m (dirBlockSizes D T L) (dirBlockOf D T x).card hlen_lt
            (hTcard ▸ Finset.card_le_card (Finset.filter_subset _ T))
            (fun d hd => hTcard ▸ dirBlockSizes_le_card d hd)
        exact ih _ hpot_lt T i₀ L' rfl hT hTcard hi₀ hL'_alt
      · -- Case 2: `x` has no out-neighbors in `T`, trigger downward sink-replacement cascade.
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hno_out : ∀ v ∈ T, ¬ D.adj x v := by
          intro v hvT hadj
          have hmem : v ∈ dirBlockOf D T x := mem_dirBlockOf.mpr ⟨hvT, hadj⟩
          rw [hne] at hmem
          exact Finset.notMem_empty v hmem
        have hpart_x : part x = i₀ ∨ ∃ u ∈ M, part u = part x := by
          rcases Finset.mem_insert.mp hxA₀ with hr | hmem
          · exact Or.inl hr
          · rcases Finset.mem_image.mp hmem with ⟨u, huM, huEq⟩
            exact Or.inr ⟨u, huM, huEq⟩
        rcases dir_haxell_augment_step D part i₀ m L.length T L x rfl hT hTcard hi₀ hL hpart_x
          hno_out hno_from_L with ⟨T₁, hT₁, hT₁card⟩ | ⟨T₁, L₁, j, d', hj, hT₁, hT₁card, hi₀₁,
            hL₁, hbs₁, hd'⟩
        · have hle := hm_max T₁ hT₁; omega
        · have hlen_le : (dirBlockSizes D T L).length ≤ m := by
            rw [dirBlockSizes_length, ← hTcard]
            exact hL.length_le_card
          have hpot_lt : potAux m m (dirBlockSizes D T₁ L₁) < p := by
            rw [← hp, hbs₁]
            exact potAux_take_snoc_lt m m (dirBlockSizes D T L) j d' hj hlen_le hd'
          exact ih _ hpot_lt T₁ i₀ L₁ rfl hT₁ hT₁card hi₀₁ hL₁
  obtain ⟨i₀, hi₀⟩ := hex_miss T₀ hT₀
  have hnil : IsDirAltList D part T₀ i₀ [] := ⟨by simp, by simp, by simp, by simp⟩
  exact hcontra _ T₀ i₀ [] rfl hT₀ hT₀card hi₀ hnil

/-- Arc-reversed dual of `directed_haxell_degree_sum` (swapping out- and in-degrees). -/
theorem directed_haxell_degree_sum_rev [Fintype V] [Fintype I]
    (D : HoleRotation.Digraph V) (part : V → I)
    (hsum : ∀ (A₀ : Finset I), A₀.Nonempty →
      ∀ (M X : Finset V), M.card + 1 = A₀.card → X.card + 1 ≤ A₀.card →
        (∀ x ∈ X, ∃ u ∈ M, D.adj u x) → (∀ u ∈ M, ∃ x ∈ X, D.adj u x) →
        (∑ u ∈ M, D.outDeg u) + (∑ x ∈ X, D.inDeg x) < ∑ i ∈ A₀, (partBlock part i).card) :
    HasAcyclicTransversal D part := by
  rw [← hasAcyclicTransversal_rev_iff]
  exact directed_haxell_degree_sum D.rev part hsum

/-- `Coverage.Digraph` bridge for `directed_haxell_degree_sum`. -/
theorem directed_haxell_degree_sum_cov [Fintype V] [Fintype I]
    (D : Coverage.Digraph V) (part : V → I)
    (hsum : ∀ (A₀ : Finset I), A₀.Nonempty →
      ∀ (M X : Finset V), M.card + 1 = A₀.card → X.card + 1 ≤ A₀.card →
        (∀ x ∈ X, ∃ u ∈ M, D.adj x u) → (∀ u ∈ M, ∃ x ∈ X, D.adj x u) →
        (∑ u ∈ M, (Bridges.covToHR D).inDeg u) + (∑ x ∈ X, (Bridges.covToHR D).outDeg x) <
          ∑ i ∈ A₀, (partBlock part i).card) :
    HasAcyclicTransversalCov D part :=
  directed_haxell_degree_sum (Bridges.covToHR D) part hsum

end DirectedAlternatingTree

/-! ## Section 3: Half-Haxell with One Singleton Block, Disjoint Transversals & Undirected Recovery -/

section HalfHaxellAndDisjoint

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- **Half-Haxell Acyclic Transversal Theorem with One Singleton Block (Arbitrary Digons):**
If `Δ⁺(D) ≤ dPlus`, `Δ⁻(D) ≤ dMinus`, block `i₀` has size `≥ 1`, and every other block `i ≠ i₀`
has size `≥ max 1 (dPlus + dMinus)`, then `(D, part)` admits an acyclic transversal.
On balanced oriented graphs (`d⁺ = d⁻ = d, Δ = 2d`), the block bound `2d = Δ` is half of
undirected Haxell's `2Δ = 4d`. -/
theorem directed_haxell_half_singleton
    (D : HoleRotation.Digraph V) (part : V → I) (dPlus dMinus : ℕ)
    (hOut : ∀ v : V, D.outDeg v ≤ dPlus) (hIn : ∀ v : V, D.inDeg v ≤ dMinus)
    (i₀ : I) (hi₀ : 1 ≤ (partBlock part i₀).card)
    (hblk : ∀ i : I, i ≠ i₀ → max 1 (dPlus + dMinus) ≤ (partBlock part i).card) :
    HasAcyclicTransversal D part := by
  apply directed_haxell_degree_sum D part
  intro A₀ hA₀ M X hMcard hXcard _ _
  have hpos : 1 ≤ A₀.card := Finset.card_pos.mpr hA₀
  have hM_le : ∑ u ∈ M, D.inDeg u ≤ (A₀.card - 1) * dMinus := by
    calc ∑ u ∈ M, D.inDeg u ≤ ∑ _u ∈ M, dMinus := Finset.sum_le_sum fun u _ => hIn u
      _ = M.card * dMinus := by simp
      _ = (A₀.card - 1) * dMinus := by rw [show M.card = A₀.card - 1 by omega]
  have hX_le : ∑ x ∈ X, D.outDeg x ≤ (A₀.card - 1) * dPlus := by
    calc ∑ x ∈ X, D.outDeg x ≤ ∑ _x ∈ X, dPlus := Finset.sum_le_sum fun x _ => hOut x
      _ = X.card * dPlus := by simp
      _ ≤ (A₀.card - 1) * dPlus := Nat.mul_le_mul_right dPlus (by omega)
  have hlhs : (∑ u ∈ M, D.inDeg u) + (∑ x ∈ X, D.outDeg x) ≤
      (A₀.card - 1) * (dPlus + dMinus) := by
    have hdist : (A₀.card - 1) * dMinus + (A₀.card - 1) * dPlus =
        (A₀.card - 1) * (dPlus + dMinus) := by ring
    omega
  by_cases hmem : i₀ ∈ A₀
  · have hrest : (A₀.card - 1) * max 1 (dPlus + dMinus) ≤
        ∑ i ∈ A₀.erase i₀, (partBlock part i).card := by
      have hcard_er : (A₀.erase i₀).card = A₀.card - 1 := Finset.card_erase_of_mem hmem
      calc (A₀.card - 1) * max 1 (dPlus + dMinus)
          = ∑ _i ∈ A₀.erase i₀, max 1 (dPlus + dMinus) := by rw [← hcard_er]; simp
        _ ≤ ∑ i ∈ A₀.erase i₀, (partBlock part i).card :=
            Finset.sum_le_sum fun i hi => hblk i (Finset.mem_erase.mp hi).1
    have hsplit : ∑ i ∈ A₀, (partBlock part i).card =
        (partBlock part i₀).card + ∑ i ∈ A₀.erase i₀, (partBlock part i).card :=
      (Finset.add_sum_erase A₀ (fun i => (partBlock part i).card) hmem).symm
    have hmono : (A₀.card - 1) * (dPlus + dMinus) ≤ (A₀.card - 1) * max 1 (dPlus + dMinus) :=
      Nat.mul_le_mul_left _ (le_max_right 1 (dPlus + dMinus))
    omega
  · have h2 : A₀.card * max 1 (dPlus + dMinus) ≤ ∑ i ∈ A₀, (partBlock part i).card := by
      calc A₀.card * max 1 (dPlus + dMinus)
          = ∑ _i ∈ A₀, max 1 (dPlus + dMinus) := by simp
        _ ≤ ∑ i ∈ A₀, (partBlock part i).card :=
            Finset.sum_le_sum fun i hi => hblk i fun h => hmem (h ▸ hi)
    have hstep : (A₀.card - 1) * max 1 (dPlus + dMinus) + max 1 (dPlus + dMinus) =
        A₀.card * max 1 (dPlus + dMinus) := by
      have hA : (A₀.card - 1) + 1 = A₀.card := by omega
      calc (A₀.card - 1) * max 1 (dPlus + dMinus) + max 1 (dPlus + dMinus)
          = ((A₀.card - 1) + 1) * max 1 (dPlus + dMinus) := by ring
        _ = A₀.card * max 1 (dPlus + dMinus) := by rw [hA]
    have hmono : (A₀.card - 1) * (dPlus + dMinus) ≤ (A₀.card - 1) * max 1 (dPlus + dMinus) :=
      Nat.mul_le_mul_left _ (le_max_right 1 (dPlus + dMinus))
    have hge1 : 1 ≤ max 1 (dPlus + dMinus) := le_max_left 1 (dPlus + dMinus)
    omega

/-- Uniform block-size version of `directed_haxell_half_singleton` (requiring no witness `i₀ : I`
and valid even when `I` is empty). -/
theorem directed_haxell_sum_deg
    (D : HoleRotation.Digraph V) (part : V → I) (dPlus dMinus : ℕ)
    (hOut : ∀ v : V, D.outDeg v ≤ dPlus) (hIn : ∀ v : V, D.inDeg v ≤ dMinus)
    (hblk : ∀ i : I, max 1 (dPlus + dMinus) ≤ (partBlock part i).card) :
    HasAcyclicTransversal D part := by
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI
    exact directed_haxell_half_singleton D part dPlus dMinus hOut hIn i₀
      ((le_max_left 1 (dPlus + dMinus)).trans (hblk i₀)) (fun i _ => hblk i)
  · refine ⟨∅, D.isAcyclic_empty, fun i => (hI ⟨i⟩).elim⟩

/-- `Coverage.Digraph` bridge for `directed_haxell_half_singleton`. -/
theorem directed_haxell_half_singleton_cov
    (D : Coverage.Digraph V) (part : V → I) (dPlus dMinus : ℕ)
    (hOut : ∀ v : V, (Bridges.covToHR D).outDeg v ≤ dPlus)
    (hIn : ∀ v : V, (Bridges.covToHR D).inDeg v ≤ dMinus)
    (i₀ : I) (hi₀ : 1 ≤ (partBlock part i₀).card)
    (hblk : ∀ i : I, i ≠ i₀ → max 1 (dPlus + dMinus) ≤ (partBlock part i).card) :
    HasAcyclicTransversalCov D part :=
  directed_haxell_half_singleton (Bridges.covToHR D) part dPlus dMinus hOut hIn i₀ hi₀ hblk

/-- **Undirected Haxell `2Δ` Recovery with One Free Singleton Block:**
Replacing every undirected edge by a digon (`d⁺ = d⁻ = Δ`) recovers Haxell's `2Δ` independent
transversal theorem (with one singleton block `|V_{i₀}| ≥ 1`) directly from
`directed_haxell_half_singleton`. -/
theorem haxell_two_delta_with_one_singleton_recovery
    (G : SimpleGraph V) (part : V → I) (Δ : ℕ)
    (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (i₀ : I) (hi₀ : 1 ≤ (partBlock part i₀).card)
    (hblk : ∀ i : I, i ≠ i₀ → max 1 (2 * Δ) ≤ (partBlock part i).card) :
    HasIndependentTransversal G part := by
  rw [← ofSimpleGraph_hasAcyclicTransversal_iff]
  apply directed_haxell_half_singleton (ofSimpleGraph G) part Δ Δ
    (fun v => (ofSimpleGraph_outDeg_eq G v).le.trans (hdeg v))
    (fun v => (ofSimpleGraph_inDeg_eq G v).le.trans (hdeg v))
    i₀ hi₀
  intro i hi
  rw [show Δ + Δ = 2 * Δ by omega]
  exact hblk i hi

omit [Fintype V] [Fintype I] [DecidableEq I] in
private lemma isAcyclic_image_subtype {D : HoleRotation.Digraph V} {U : Finset V}
    {T₀ : Finset {v : V // v ∈ U}} (hA : (D.induce (· ∈ U)).IsAcyclic T₀) :
    D.IsAcyclic (T₀.image Subtype.val) := by
  have hlift : ∀ {a b : V}, Relation.TransGen (D.stepIn (T₀.image Subtype.val)) a b →
      ∀ (ha : a ∈ U) (hb : b ∈ U),
        Relation.TransGen ((D.induce (· ∈ U)).stepIn T₀) ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b h
    induction h with
    | @single y hxy =>
      intro ha hy
      rcases Finset.mem_image.mp hxy.1 with ⟨x', hx', rfl⟩
      rcases Finset.mem_image.mp hxy.2.1 with ⟨y', hy', rfl⟩
      exact Relation.TransGen.single ⟨hx', hy', hxy.2.2⟩
    | @tail y z hxy hyz ih =>
      intro ha hz
      rcases Finset.mem_image.mp hyz.1 with ⟨y', hy', rfl⟩
      rcases Finset.mem_image.mp hyz.2.1 with ⟨z', hz', rfl⟩
      exact Relation.TransGen.tail (ih ha y'.2) ⟨hy', hz', hyz.2.2⟩
  intro v hv
  obtain ⟨_, hstep⟩ := HoleRotation.Digraph.transGen_first_step hv
  rcases Finset.mem_image.mp hstep.1 with ⟨v', _, rfl⟩
  exact hA v' (hlift hv v'.2 v'.2)

/-- **`t` Pairwise Disjoint Acyclic Transversals (Arbitrary Digons):**
If `Δ⁺(D) ≤ dPlus`, `Δ⁻(D) ≤ dMinus`, `|V_{i₀}| ≥ t`, and
`|V_i| ≥ max 1 (dPlus + dMinus) + t - 1` for all `i ≠ i₀`, then `(D, part)` contains `t` pairwise
disjoint acyclic transversals. -/
theorem directed_haxell_disjoint_transversals
    (D : HoleRotation.Digraph V) (part : V → I) (dPlus dMinus t : ℕ)
    (hOut : ∀ v : V, D.outDeg v ≤ dPlus) (hIn : ∀ v : V, D.inDeg v ≤ dMinus)
    (i₀ : I) (hi₀ : t ≤ (partBlock part i₀).card)
    (hblk : ∀ i : I, i ≠ i₀ → max 1 (dPlus + dMinus) + t - 1 ≤ (partBlock part i).card) :
    ∃ Ts : Fin t → Finset V,
      (∀ k : Fin t, IsAcyclicTransversal D part (Ts k)) ∧
      (∀ k₁ k₂ : Fin t, k₁ ≠ k₂ → Disjoint (Ts k₁) (Ts k₂)) := by
  cases t with
  | zero =>
    exact ⟨Fin.elim0, fun k => k.elim0, fun k₁ => k₁.elim0⟩
  | succ t' =>
    suffices hgen : ∀ (n : ℕ) (U : Finset V),
        n + 1 ≤ (U.filter fun v => part v = i₀).card →
        (∀ i : I, i ≠ i₀ → max 1 (dPlus + dMinus) + n ≤ (U.filter fun v => part v = i).card) →
        ∃ Ts : Fin (n + 1) → Finset V,
          (∀ k : Fin (n + 1), Ts k ⊆ U ∧ IsAcyclicTransversal D part (Ts k)) ∧
          (∀ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ → Disjoint (Ts k₁) (Ts k₂)) by
      obtain ⟨Ts, hTs, hdisj⟩ := hgen t' Finset.univ hi₀ fun i hi => by
        have h := hblk i hi
        have heq : (Finset.univ.filter fun v => part v = i) = partBlock part i := rfl
        rw [heq]; omega
      exact ⟨Ts, fun k => (hTs k).2, hdisj⟩
    intro n
    induction n with
    | zero =>
      intro U hU₀ hU
      let DU : HoleRotation.Digraph {v : V // v ∈ U} := D.induce (· ∈ U)
      let partU : {v : V // v ∈ U} → I := fun x => part x.1
      have hOutU : ∀ x : {v : V // v ∈ U}, DU.outDeg x ≤ dPlus := fun x => by
        calc DU.outDeg x
            ≤ D.outDeg x.1 := Finset.card_le_card_of_injOn Subtype.val
                (fun y hy => D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, (DU.mem_outNbrsOn.mp hy).2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
          _ ≤ dPlus := hOut x.1
      have hInU : ∀ x : {v : V // v ∈ U}, DU.inDeg x ≤ dMinus := fun x => by
        calc DU.inDeg x
            ≤ D.inDeg x.1 := Finset.card_le_card_of_injOn Subtype.val
                (fun y hy => D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (DU.mem_inNbrsOn.mp hy).2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
          _ ≤ dMinus := hIn x.1
      have hpartU_card : ∀ i : I,
          (partBlock partU i).card = (U.filter fun v => part v = i).card := fun i =>
        Finset.card_bij (fun x _ => x.1)
          (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun v hv => ⟨⟨v, (Finset.mem_filter.mp hv).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩)
      obtain ⟨T₀, hA₀, hcard₀⟩ := directed_haxell_half_singleton DU partU dPlus dMinus
        hOutU hInU i₀ (by rw [hpartU_card]; exact hU₀)
        (fun i hi => by rw [hpartU_card]; simpa using hU i hi)
      let T : Finset V := T₀.image Subtype.val
      have hT_sub : T ⊆ U := by
        intro v hv; rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
      have hT_tr : IsAcyclicTransversal D part T := by
        refine ⟨isAcyclic_image_subtype hA₀, fun i => ?_⟩
        have hbij : (T.filter fun v => part v = i).card =
            (T₀.filter fun x => partU x = i).card :=
          Finset.card_bij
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
      exact ⟨fun _ => T, fun _ => ⟨hT_sub, hT_tr⟩, fun k₁ k₂ hne => (hne (Fin.ext (by omega))).elim⟩
    | succ m ih =>
      intro U hU₀ hU
      let DU : HoleRotation.Digraph {v : V // v ∈ U} := D.induce (· ∈ U)
      let partU : {v : V // v ∈ U} → I := fun x => part x.1
      have hOutU : ∀ x : {v : V // v ∈ U}, DU.outDeg x ≤ dPlus := fun x => by
        calc DU.outDeg x
            ≤ D.outDeg x.1 := Finset.card_le_card_of_injOn Subtype.val
                (fun y hy => D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, (DU.mem_outNbrsOn.mp hy).2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
          _ ≤ dPlus := hOut x.1
      have hInU : ∀ x : {v : V // v ∈ U}, DU.inDeg x ≤ dMinus := fun x => by
        calc DU.inDeg x
            ≤ D.inDeg x.1 := Finset.card_le_card_of_injOn Subtype.val
                (fun y hy => D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (DU.mem_inNbrsOn.mp hy).2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
          _ ≤ dMinus := hIn x.1
      have hpartU_card : ∀ i : I,
          (partBlock partU i).card = (U.filter fun v => part v = i).card := fun i =>
        Finset.card_bij (fun x _ => x.1)
          (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun v hv => ⟨⟨v, (Finset.mem_filter.mp hv).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩)
      obtain ⟨T₀, hA₀, hcard₀⟩ := directed_haxell_half_singleton DU partU dPlus dMinus
        hOutU hInU i₀ (by rw [hpartU_card]; omega)
        (fun i hi => by rw [hpartU_card]; have := hU i hi; omega)
      let T : Finset V := T₀.image Subtype.val
      have hT_sub : T ⊆ U := by
        intro v hv; rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
      have hT_tr : IsAcyclicTransversal D part T := by
        refine ⟨isAcyclic_image_subtype hA₀, fun i => ?_⟩
        have hbij : (T.filter fun v => part v = i).card =
            (T₀.filter fun x => partU x = i).card :=
          Finset.card_bij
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
      have hdrop : ∀ i : I,
          ((U \ T).filter fun v => part v = i).card + 1 =
            (U.filter fun v => part v = i).card := by
        intro i
        have hpart_eq : (U.filter fun v => part v = i) =
            ((U \ T).filter fun v => part v = i) ∪ (T.filter fun v => part v = i) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨hvU, hvp⟩
            by_cases hvT : v ∈ T
            · exact Or.inr ⟨hvT, hvp⟩
            · exact Or.inl ⟨⟨hvU, hvT⟩, hvp⟩
          · rintro (⟨⟨hvU, _⟩, hvp⟩ | ⟨hvT, hvp⟩)
            · exact ⟨hvU, hvp⟩
            · exact ⟨hT_sub hvT, hvp⟩
        have hdisj : Disjoint ((U \ T).filter fun v => part v = i)
            (T.filter fun v => part v = i) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv1).1).2 (Finset.mem_filter.mp hv2).1
        rw [hpart_eq, Finset.card_union_of_disjoint hdisj, hT_tr.2 i]
      obtain ⟨Ts, hTs, hdisj⟩ := ih (U \ T)
        (by have := hdrop i₀; omega)
        (fun i hi => by have := hdrop i; have := hU i hi; omega)
      refine ⟨Fin.cons T Ts, fun k => ?_, fun k₁ k₂ hne => ?_⟩
      · refine Fin.cases ?_ ?_ k
        · exact ⟨hT_sub, hT_tr⟩
        · intro j; exact ⟨(hTs j).1.trans Finset.sdiff_subset, (hTs j).2⟩
      · revert hne
        refine Fin.cases ?_ ?_ k₁ <;> refine Fin.cases ?_ ?_ k₂
        · intro hne; exact (hne rfl).elim
        · intro j _
          exact Finset.disjoint_left.mpr fun v hvT hvj =>
            (Finset.mem_sdiff.mp ((hTs j).1 hvj)).2 hvT
        · intro j _
          exact Finset.disjoint_left.mpr fun v hvj hvT =>
            (Finset.mem_sdiff.mp ((hTs j).1 hvj)).2 hvT
        · intro j₂ j₁ hne
          exact hdisj j₁ j₂ fun hEq => hne (congrArg Fin.succ hEq)

/-- Exact `dPlus + dMinus + t - 1` phrasing of `directed_haxell_disjoint_transversals` whenever
`1 ≤ dPlus + dMinus`. -/
theorem directed_haxell_disjoint_transversals_of_pos
    (D : HoleRotation.Digraph V) (part : V → I) (dPlus dMinus t : ℕ)
    (hpos : 1 ≤ dPlus + dMinus)
    (hOut : ∀ v : V, D.outDeg v ≤ dPlus) (hIn : ∀ v : V, D.inDeg v ≤ dMinus)
    (i₀ : I) (hi₀ : t ≤ (partBlock part i₀).card)
    (hblk : ∀ i : I, i ≠ i₀ → dPlus + dMinus + t - 1 ≤ (partBlock part i).card) :
    ∃ Ts : Fin t → Finset V,
      (∀ k : Fin t, IsAcyclicTransversal D part (Ts k)) ∧
      (∀ k₁ k₂ : Fin t, k₁ ≠ k₂ → Disjoint (Ts k₁) (Ts k₂)) := by
  apply directed_haxell_disjoint_transversals D part dPlus dMinus t hOut hIn i₀ hi₀
  intro i hi
  rw [Nat.max_eq_right hpos]
  exact hblk i hi

end HalfHaxellAndDisjoint

/-! ## Section 4: Directed Local-Color-Degree Acyclic List Coloring (Unbounded `Δ`) -/

section DirectedReedDichoosability

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Color-conflict cover digraph on `Σ v : V, {c : C // c ∈ L v}`: `(u, c) → (v, c)` iff
`D.adj u v` and both vertices share color `c`. -/
def colorCoverDigraph (D : HoleRotation.Digraph V) (L : V → Finset C) :
    HoleRotation.Digraph (Σ v : V, {c : C // c ∈ L v}) where
  adj x y := D.adj x.1 y.1 ∧ x.2.1 = y.2.1
  loopless x h := D.loopless x.1 h.1

private lemma transGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ a b, r a b → s (f a) (f b)) {a b : α}
    (h : Relation.TransGen r a b) : Relation.TransGen s (f a) (f b) := by
  induction h with
  | single hab => exact Relation.TransGen.single (hf _ _ hab)
  | tail _ hbc ih => exact Relation.TransGen.tail ih (hf _ _ hbc)

/-- **Directed Reed Local-Color-Degree List Dicoloring Theorem (Unbounded `Δ`, Arbitrary Digons):**
Let `D` be any finite loopless digraph (arbitrary digons, unbounded global degrees) and
`L : V → Finset C` a color-list assignment with `|L(v₀)| ≥ 1` for a distinguished vertex `v₀` and
`|L(v)| ≥ max 1 (dPlus + dMinus)` for all `v ≠ v₀`. If every `(v, c)` with `c ∈ L(v)` has at most
`dPlus` out-neighbors and at most `dMinus` in-neighbors carrying color `c`, then `D` admits an
acyclic `L`-list-coloring. -/
theorem directed_reed_local_color_degree_dichoosable
    (D : HoleRotation.Digraph V) (L : V → Finset C) (dPlus dMinus : ℕ) (v₀ : V)
    (hv₀ : 1 ≤ (L v₀).card)
    (hL : ∀ v : V, v ≠ v₀ → max 1 (dPlus + dMinus) ≤ (L v).card)
    (hcolOut : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun w => D.adj v w ∧ c ∈ L w).card ≤ dPlus)
    (hcolIn : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun u => D.adj u v ∧ c ∈ L u).card ≤ dMinus) :
    ListColoring.HasAcyclicListColoring D L := by
  let H := colorCoverDigraph D L
  have hOut : ∀ x : Σ v : V, {c : C // c ∈ L v}, H.outDeg x ≤ dPlus := by
    intro x
    calc H.outDeg x
        ≤ (Finset.univ.filter fun w => D.adj x.1 w ∧ x.2.1 ∈ L w).card := by
          refine Finset.card_le_card_of_injOn Sigma.fst ?_ ?_
          · intro y hy
            have hadj : D.adj x.1 y.1 ∧ x.2.1 = y.2.1 := (H.mem_outNbrsOn.mp hy).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.1, hadj.2 ▸ y.2.2⟩
          · intro y₁ hy₁ y₂ hy₂ hveq
            have h1 : x.2.1 = y₁.2.1 := (H.mem_outNbrsOn.mp hy₁).2.2
            have h2 : x.2.1 = y₂.2.1 := (H.mem_outNbrsOn.mp hy₂).2.2
            rcases y₁ with ⟨v₁, ⟨c₁, hc₁⟩⟩
            rcases y₂ with ⟨v₂, ⟨c₂, hc₂⟩⟩
            dsimp only at hveq h1 h2
            subst hveq
            have hceq : c₁ = c₂ := h1.symm.trans h2
            subst hceq
            rfl
      _ ≤ dPlus := hcolOut x.1 x.2.1 x.2.2
  have hIn : ∀ x : Σ v : V, {c : C // c ∈ L v}, H.inDeg x ≤ dMinus := by
    intro x
    calc H.inDeg x
        ≤ (Finset.univ.filter fun u => D.adj u x.1 ∧ x.2.1 ∈ L u).card := by
          refine Finset.card_le_card_of_injOn Sigma.fst ?_ ?_
          · intro y hy
            have hadj : D.adj y.1 x.1 ∧ y.2.1 = x.2.1 := (H.mem_inNbrsOn.mp hy).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.1, hadj.2 ▸ y.2.2⟩
          · intro y₁ hy₁ y₂ hy₂ hveq
            have h1 : y₁.2.1 = x.2.1 := (H.mem_inNbrsOn.mp hy₁).2.2
            have h2 : y₂.2.1 = x.2.1 := (H.mem_inNbrsOn.mp hy₂).2.2
            rcases y₁ with ⟨v₁, ⟨c₁, hc₁⟩⟩
            rcases y₂ with ⟨v₂, ⟨c₂, hc₂⟩⟩
            dsimp only at hveq h1 h2
            subst hveq
            have hceq : c₁ = c₂ := h1.trans h2.symm
            subst hceq
            rfl
      _ ≤ dMinus := hcolIn x.1 x.2.1 x.2.2
  have hblock_card : ∀ v : V,
      (partBlock (Sigma.fst : (Σ v : V, {c : C // c ∈ L v}) → V) v).card = (L v).card := by
    intro v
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
  obtain ⟨T, hTA, hTcard⟩ := directed_haxell_half_singleton H Sigma.fst dPlus dMinus hOut hIn v₀
    (by rw [hblock_card]; exact hv₀) (fun v hv => by rw [hblock_card]; exact hL v hv)
  have hpick : ∀ v : V, ∃ x ∈ T, x.1 = v := fun v => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hTcard v]; omega)
    exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  let pick : V → Σ v : V, {c : C // c ∈ L v} := fun v => (hpick v).choose
  have hpick_mem : ∀ v : V, pick v ∈ T := fun v => (hpick v).choose_spec.1
  have hpick_fst : ∀ v : V, (pick v).1 = v := fun v => (hpick v).choose_spec.2
  refine ⟨fun v => (pick v).2.1, fun v => ?_, fun c u hu => ?_⟩
  · have hmem : (pick v).2.1 ∈ L (pick v).1 := (pick v).2.2
    simpa only [hpick_fst v] using hmem
  · have hstep : ∀ a b : V,
        D.stepIn (Finset.univ.filter fun v => (pick v).2.1 = c) a b →
        H.stepIn T (pick a) (pick b) := by
      intro a b hab
      have ha : (pick a).2.1 = c := (Finset.mem_filter.mp hab.1).2
      have hb : (pick b).2.1 = c := (Finset.mem_filter.mp hab.2.1).2
      refine ⟨hpick_mem a, hpick_mem b, ?_, ha.trans hb.symm⟩
      simpa only [hpick_fst a, hpick_fst b] using hab.2.2
    exact hTA (pick u) (transGen_map pick hstep (by convert hu))

/-- Explicit `1`-precolored form of `directed_reed_local_color_degree_dichoosable`: fixing any
preassigned color `c₀ ∈ L v₀`, there exists an acyclic `L`-list-coloring `φ` with `φ v₀ = c₀`. -/
theorem directed_reed_precolored_one_dichoosable
    (D : HoleRotation.Digraph V) (L : V → Finset C) (dPlus dMinus : ℕ) (v₀ : V) (c₀ : C)
    (hc₀ : c₀ ∈ L v₀)
    (hL : ∀ v : V, v ≠ v₀ → max 1 (dPlus + dMinus) ≤ (L v).card)
    (hcolOut : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun w => D.adj v w ∧ c ∈ L w).card ≤ dPlus)
    (hcolIn : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun u => D.adj u v ∧ c ∈ L u).card ≤ dMinus) :
    ∃ φ : V → C, ListColoring.IsAcyclicListColoring D L φ ∧ φ v₀ = c₀ := by
  let L' : V → Finset C := fun v => if v = v₀ then {c₀} else L v
  have hsub : ∀ v : V, L' v ⊆ L v := by
    intro v
    dsimp only [L']
    split_ifs with hv
    · subst hv; exact Finset.singleton_subset_iff.mpr hc₀
    · exact Finset.Subset.rfl
  obtain ⟨φ, hφL', hφA⟩ := directed_reed_local_color_degree_dichoosable D L' dPlus dMinus v₀
    (by simp [L'])
    (fun v hv => by simp [L', hv, hL v hv])
    (fun v c hc =>
      (Finset.card_le_card fun w hw => by
        rcases Finset.mem_filter.mp hw with ⟨hwu, hadj, hcw⟩
        exact Finset.mem_filter.mpr ⟨hwu, hadj, hsub w hcw⟩).trans (hcolOut v c (hsub v hc)))
    (fun v c hc =>
      (Finset.card_le_card fun u hu => by
        rcases Finset.mem_filter.mp hu with ⟨huu, hadj, hcu⟩
        exact Finset.mem_filter.mpr ⟨huu, hadj, hsub u hcu⟩).trans (hcolIn v c (hsub v hc)))
  have hφ₀ : φ v₀ = c₀ := by
    have hmem := hφL' v₀
    simp only [L', ↓reduceIte, Finset.mem_singleton] at hmem
    exact hmem
  exact ⟨φ, ⟨fun v => hsub v (hφL' v), hφA⟩, hφ₀⟩

/-- Uniform local-color-degree acyclic list-coloring theorem (no distinguished vertex required;
valid even on empty vertex types). -/
theorem directed_reed_local_color_degree_dichoosable_uniform
    (D : HoleRotation.Digraph V) (L : V → Finset C) (dPlus dMinus : ℕ)
    (hL : ∀ v : V, max 1 (dPlus + dMinus) ≤ (L v).card)
    (hcolOut : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun w => D.adj v w ∧ c ∈ L w).card ≤ dPlus)
    (hcolIn : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun u => D.adj u v ∧ c ∈ L u).card ≤ dMinus) :
    ListColoring.HasAcyclicListColoring D L := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    exact directed_reed_local_color_degree_dichoosable D L dPlus dMinus v₀
      ((le_max_left 1 (dPlus + dMinus)).trans (hL v₀)) (fun v _ => hL v) hcolOut hcolIn
  · refine ⟨fun v => (hV ⟨v⟩).elim, fun v => (hV ⟨v⟩).elim, fun _ => ?_⟩
    have hemp : (Finset.univ : Finset V) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun v _ => hV ⟨v⟩
    rw [hemp, Finset.filter_empty]
    exact D.isAcyclic_empty

end DirectedReedDichoosability

/-! ## Section 5: Infinite `3^m`-Regular Oriented Acyclic-Transversal Lower-Bound Tower -/

section OrientedLowerBoundTower

/-- Block index type `(\mathbb{Z}/3\mathbb{Z})^{m+1}` of cardinality `3^(m+1)` for level `m`. -/
abbrev TowerBlock (m : ℕ) : Type := Fin (m + 1) → Fin 3

/-- Slot index type within each block, partitioned into levels `r ∈ {0, ..., m}` of sizes
`|L_r| = 3^(m - r)`, for total block size `∑_{j=0}^m 3^j = (3^(m+1) - 1) / 2`. -/
abbrev TowerSlot (m : ℕ) : Type := Σ r : Fin (m + 1), Fin (3 ^ (m - r.1))

/-- Vertex type of the level-`m` oriented lower-bound tower graph. -/
abbrev TowerVertex (m : ℕ) : Type := TowerBlock m × TowerSlot m

private lemma fin3_add_one_ne : ∀ a : Fin 3, a + 1 ≠ a := by decide
private lemma fin3_add_one_add_one_ne : ∀ a : Fin 3, (a + 1) + 1 ≠ a := by decide
private lemma fin3_sub_one_add_one : ∀ a : Fin 3, (a - 1) + 1 = a := by decide
private lemma fin3_add_one_eq_iff : ∀ a b : Fin 3, a + 1 = b ↔ a = b - 1 := by decide

/-- Recursive `3^m`-in/`3^m`-out regular oriented graph on `3^(m+1)` blocks of size
`(3^(m+1) - 1) / 2`: at level `r`, every vertex in `L_r(g)` has an arc to every vertex in
`L_r(g')` whenever `g'` agrees with `g` on all coordinates `i > r` and advances coordinate `r` by
`+1 (mod 3)`. -/
def towerDigraph (m : ℕ) : HoleRotation.Digraph (TowerVertex m) where
  adj x y :=
    x.2.1 = y.2.1 ∧
      (∀ i : Fin (m + 1), x.2.1.1 < i.1 → y.1 i = x.1 i) ∧
      y.1 x.2.1 = x.1 x.2.1 + 1
  loopless x h := fin3_add_one_ne (x.1 x.2.1) h.2.2.symm

/-- `towerDigraph m` is oriented (contains zero digons) for every `m : ℕ`. -/
theorem towerDigraph_isOriented (m : ℕ) : (towerDigraph m).IsOriented := by
  intro x y hxy hyx
  have hr : x.2.1 = y.2.1 := hxy.1
  have h1 : y.1 x.2.1 = x.1 x.2.1 + 1 := hxy.2.2
  have h2 : x.1 x.2.1 = y.1 x.2.1 + 1 := by simpa [hr] using hyx.2.2
  rw [h1] at h2
  exact fin3_add_one_add_one_ne (x.1 x.2.1) h2.symm

/-- There are exactly `3^(m+1)` blocks in `towerDigraph m`. -/
theorem towerBlock_card (m : ℕ) : Fintype.card (TowerBlock m) = 3 ^ (m + 1) := by
  simp [TowerBlock]

private lemma two_mul_sum_pow_three : ∀ n : ℕ, 2 * (∑ j ∈ Finset.range n, 3 ^ j) + 1 = 3 ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := two_mul_sum_pow_three n
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    omega

/-- Each block of `towerDigraph m` has exact cardinality `(3^(m+1) - 1) / 2`. -/
theorem towerSlot_card (m : ℕ) : Fintype.card (TowerSlot m) = (3 ^ (m + 1) - 1) / 2 := by
  have hcard : Fintype.card (TowerSlot m) = ∑ r : Fin (m + 1), 3 ^ (m - r.1) := by
    simp [TowerSlot, Fintype.card_sigma]
  have hrev : ∑ r : Fin (m + 1), 3 ^ (m - r.1) = ∑ r : Fin (m + 1), 3 ^ r.1 := by
    have h1 := Equiv.sum_comp (Fin.revPerm (n := m + 1)) (fun r : Fin (m + 1) => 3 ^ r.1)
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Fin.val_rev]
  have hrange : ∑ r : Fin (m + 1), 3 ^ r.1 = ∑ j ∈ Finset.range (m + 1), 3 ^ j :=
    Fin.sum_univ_eq_sum_range (fun j => 3 ^ j) (m + 1)
  have h2 := two_mul_sum_pow_three (m + 1)
  rw [hcard, hrev, hrange]
  omega

/-- Every block `partBlock Prod.fst g` of `towerDigraph m` has size `(3^(m+1) - 1) / 2`. -/
theorem towerDigraph_block_card (m : ℕ) (g : TowerBlock m) :
    (partBlock (Prod.fst : TowerVertex m → TowerBlock m) g).card = (3 ^ (m + 1) - 1) / 2 := by
  have hcard : (partBlock (Prod.fst : TowerVertex m → TowerBlock m) g).card =
      Fintype.card (TowerSlot m) :=
    Finset.card_bij (fun x _ => x.2)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ hs =>
        Prod.ext ((mem_partBlock.mp hx₁).trans (mem_partBlock.mp hx₂).symm) hs)
      (fun s _ => ⟨(g, s), mem_partBlock.mpr rfl, rfl⟩)
  rw [hcard, towerSlot_card]

/-- Every vertex of `towerDigraph m` has exact out-degree `3^m`. -/
theorem towerDigraph_outDeg_eq (m : ℕ) (x : TowerVertex m) :
    (towerDigraph m).outDeg x = 3 ^ m := by
  rcases x with ⟨g, ⟨r, s⟩⟩
  let f : (Fin r.1 → Fin 3) × Fin (3 ^ (m - r.1)) → TowerVertex m := fun p =>
    (fun i : Fin (m + 1) =>
      if hi : i.1 < r.1 then p.1 ⟨i.1, hi⟩
      else if i = r then g r + 1
      else g i,
     ⟨r, p.2⟩)
  have hf_mem : ∀ p, f p ∈ (towerDigraph m).outNbrs (g, ⟨r, s⟩) := by
    intro p
    refine (towerDigraph m).mem_outNbrsOn.mpr ⟨Finset.mem_univ _, rfl, ?_, ?_⟩
    · intro i hi
      dsimp only at hi
      have h1 : ¬ i.1 < r.1 := by omega
      have h2 : i ≠ r := fun hEq => by subst hEq; omega
      simp [f, h1, h2]
    · simp [f]
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ hEq
    have hfst := congrArg Prod.fst hEq
    have hsnd := congrArg Prod.snd hEq
    have hp2 : p₁.2 = p₂.2 := eq_of_heq (Sigma.mk.inj hsnd).2
    have hp1 : p₁.1 = p₂.1 := by
      funext j
      have hval := congrFun hfst ⟨j.1, lt_trans j.2 r.2⟩
      simpa [f, j.2] using hval
    exact Prod.ext hp1 hp2
  have hf_surj : ∀ y ∈ (towerDigraph m).outNbrs (g, ⟨r, s⟩), ∃ p, f p = y := by
    rintro ⟨g', ⟨r', s'⟩⟩ hy
    rcases ((towerDigraph m).mem_outNbrsOn.mp hy).2 with ⟨hr, hhi, hstep⟩
    dsimp only at hr hhi hstep
    subst hr
    refine ⟨(fun j : Fin r.1 => g' ⟨j.1, lt_trans j.2 r.2⟩, s'), ?_⟩
    refine Prod.ext (funext fun i => ?_) rfl
    dsimp only [f]
    split_ifs with hlt heq
    · rfl
    · subst heq; exact hstep.symm
    · have hgt : r.1 < i.1 := by
        have hne : i.1 ≠ r.1 := fun h => heq (Fin.ext h)
        omega
      exact (hhi i hgt).symm
  have hbij : ((towerDigraph m).outNbrs (g, ⟨r, s⟩)).card =
      Fintype.card ((Fin r.1 → Fin 3) × Fin (3 ^ (m - r.1))) := by
    symm
    exact Finset.card_bij (fun p _ => f p) (fun p _ => hf_mem p)
      (fun _ _ _ _ h => hf_inj h)
      (fun y hy => by rcases hf_surj y hy with ⟨p, rfl⟩; exact ⟨p, Finset.mem_univ p, rfl⟩)
  change ((towerDigraph m).outNbrs (g, ⟨r, s⟩)).card = 3 ^ m
  rw [hbij, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_add,
    show r.1 + (m - r.1) = m by have := r.2; omega]

/-- Every vertex of `towerDigraph m` has exact in-degree `3^m`. -/
theorem towerDigraph_inDeg_eq (m : ℕ) (x : TowerVertex m) :
    (towerDigraph m).inDeg x = 3 ^ m := by
  rcases x with ⟨g, ⟨r, s⟩⟩
  let f : (Fin r.1 → Fin 3) × Fin (3 ^ (m - r.1)) → TowerVertex m := fun p =>
    (fun i : Fin (m + 1) =>
      if hi : i.1 < r.1 then p.1 ⟨i.1, hi⟩
      else if i = r then g r - 1
      else g i,
     ⟨r, p.2⟩)
  have hf_mem : ∀ p, f p ∈ (towerDigraph m).inNbrs (g, ⟨r, s⟩) := by
    intro p
    refine (towerDigraph m).mem_inNbrsOn.mpr ⟨Finset.mem_univ _, rfl, ?_, ?_⟩
    · intro i hi
      dsimp only [f] at hi
      have h1 : ¬ i.1 < r.1 := by omega
      have h2 : i ≠ r := fun hEq => by subst hEq; omega
      simp [f, h1, h2]
    · simp only [f, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      exact (fin3_sub_one_add_one (g r)).symm
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ hEq
    have hfst := congrArg Prod.fst hEq
    have hsnd := congrArg Prod.snd hEq
    have hp2 : p₁.2 = p₂.2 := eq_of_heq (Sigma.mk.inj hsnd).2
    have hp1 : p₁.1 = p₂.1 := by
      funext j
      have hval := congrFun hfst ⟨j.1, lt_trans j.2 r.2⟩
      simpa [f, j.2] using hval
    exact Prod.ext hp1 hp2
  have hf_surj : ∀ y ∈ (towerDigraph m).inNbrs (g, ⟨r, s⟩), ∃ p, f p = y := by
    rintro ⟨g', ⟨r', s'⟩⟩ hy
    rcases ((towerDigraph m).mem_inNbrsOn.mp hy).2 with ⟨hr, hhi, hstep⟩
    dsimp only at hr hhi hstep
    subst hr
    refine ⟨(fun j : Fin r'.1 => g' ⟨j.1, lt_trans j.2 r'.2⟩, s'), ?_⟩
    refine Prod.ext (funext fun i => ?_) rfl
    dsimp only [f]
    split_ifs with hlt heq
    · rfl
    · subst heq
      exact ((fin3_add_one_eq_iff (g' i) (g i)).mp hstep.symm).symm
    · have hgt : r'.1 < i.1 := by
        have hne : i.1 ≠ r'.1 := fun h => heq (Fin.ext h)
        omega
      exact hhi i hgt
  have hbij : ((towerDigraph m).inNbrs (g, ⟨r, s⟩)).card =
      Fintype.card ((Fin r.1 → Fin 3) × Fin (3 ^ (m - r.1))) := by
    symm
    exact Finset.card_bij (fun p _ => f p) (fun p _ => hf_mem p)
      (fun _ _ _ _ h => hf_inj h)
      (fun y hy => by rcases hf_surj y hy with ⟨p, rfl⟩; exact ⟨p, Finset.mem_univ p, rfl⟩)
  change ((towerDigraph m).inNbrs (g, ⟨r, s⟩)).card = 3 ^ m
  rw [hbij, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_add,
    show r.1 + (m - r.1) = m by have := r.2; omega]

/-- Every transversal of `(towerDigraph m, Prod.fst)` contains a directed 3-cycle, hence
`towerDigraph m` admits zero acyclic transversals. -/
theorem towerDigraph_no_acyclicTransversal (m : ℕ) :
    ¬ HasAcyclicTransversal (towerDigraph m) Prod.fst := by
  rintro ⟨T, hA, hcard⟩
  have hpick : ∀ g : TowerBlock m, ∃ s : TowerSlot m, (g, s) ∈ T := fun g => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcard g]; omega)
    rcases Finset.mem_filter.mp hx with ⟨hxT, rfl⟩
    exact ⟨x.2, hxT⟩
  let slot : TowerBlock m → TowerSlot m := fun g => (hpick g).choose
  have hslot_mem : ∀ g : TowerBlock m, (g, slot g) ∈ T := fun g => (hpick g).choose_spec
  suffices hsub : ∀ (k : ℕ), k ≤ m + 1 → ∀ (p : TowerBlock m),
      (∀ g : TowerBlock m, (∀ i : Fin (m + 1), k ≤ i.1 → g i = p i) → (slot g).1.1 < k) →
      False by
    exact hsub (m + 1) le_rfl (fun _ => 0) fun g _ => (slot g).1.2
  intro k
  induction k with
  | zero =>
    intro _ p hall
    exact Nat.not_lt_zero _ (hall p fun _ _ => rfl)
  | succ k ih =>
    intro hk p hall
    let r : Fin (m + 1) := ⟨k, hk⟩
    by_cases hhit : ∀ c : Fin 3, ∃ g : TowerBlock m,
        (∀ i : Fin (m + 1), k + 1 ≤ i.1 → g i = p i) ∧ g r = c ∧ (slot g).1 = r
    · choose g hg_hi hg_r hg_lvl using hhit
      have hadj : ∀ c : Fin 3,
          (towerDigraph m).stepIn T (g c, slot (g c)) (g (c + 1), slot (g (c + 1))) := by
        intro c
        refine ⟨hslot_mem (g c), hslot_mem (g (c + 1)), ?_, ?_, ?_⟩
        · exact (hg_lvl c).trans (hg_lvl (c + 1)).symm
        · intro i hi
          rw [hg_lvl c] at hi
          exact (hg_hi (c + 1) i hi).trans (hg_hi c i hi).symm
        · rw [hg_lvl c]
          dsimp only
          rw [hg_r (c + 1), hg_r c]
      have h01 := hadj 0
      have h12 := hadj 1
      have h20 : (towerDigraph m).stepIn T (g 2, slot (g 2)) (g 0, slot (g 0)) := by
        simpa using hadj 2
      have hcyc : Relation.TransGen ((towerDigraph m).stepIn T)
          (g 0, slot (g 0)) (g 0, slot (g 0)) :=
        Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single h01) h12) h20
      exact hA (g 0, slot (g 0)) hcyc
    · push Not at hhit
      obtain ⟨c, hc⟩ := hhit
      apply ih (by omega) (Function.update p r c)
      intro g hg
      have hg_hi : ∀ i : Fin (m + 1), k + 1 ≤ i.1 → g i = p i := fun i hi => by
        have hne : i ≠ r := fun hEq => by subst hEq; dsimp [r] at hi; omega
        simpa [Function.update, hne] using hg i (by omega)
      have hg_r : g r = c := by
        simpa [Function.update] using hg r le_rfl
      have hlt : (slot g).1.1 < k + 1 := hall g hg_hi
      have hne_r : (slot g).1 ≠ r := hc g hg_hi hg_r
      have hne_k : (slot g).1.1 ≠ k := fun h => hne_r (Fin.ext h)
      omega

/-- Exact arithmetic identity for the tower block size: `2 * b_m + 1 = 3 * 3^m` and
`b_m = (3 / 4) * (d_m + d_m) - 1 / 2`. -/
theorem tower_block_size_ratio_identity (m : ℕ) :
    2 * ((3 ^ (m + 1) - 1) / 2) + 1 = 3 * 3 ^ m ∧
    (((3 ^ (m + 1) - 1) / 2 : ℕ) : ℝ) =
      (3 / 4 : ℝ) * (((3 ^ m + 3 ^ m : ℕ) : ℝ)) - 1 / 2 := by
  have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
  have h2 := two_mul_sum_pow_three (m + 1)
  have hnat : 2 * ((3 ^ (m + 1) - 1) / 2) + 1 = 3 * 3 ^ m := by omega
  refine ⟨hnat, ?_⟩
  have hreal : (2 : ℝ) * (((3 ^ (m + 1) - 1) / 2 : ℕ) : ℝ) + 1 =
      3 * ((3 ^ m : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal ⊢
  linarith

/-- **Infinite `3^m`-Regular Oriented Lower-Bound Tower (`c_or ∈ [3/4, 1]`):**
For every `m : ℕ`, there exists a finite `3^m`-in/`3^m`-out regular oriented graph partitioned
into `3^(m+1)` blocks of equal size `(3^(m+1) - 1) / 2 = (3/4)(Δ⁺ + Δ⁻) - 1/2` admitting zero
acyclic transversals. -/
theorem oriented_acyclic_transversal_lower_bound_tower (m : ℕ) :
    ∃ (V I : Type) (_ : Fintype V) (_ : Fintype I) (_ : DecidableEq V) (_ : DecidableEq I)
      (D : HoleRotation.Digraph V) (part : V → I),
      Fintype.card I = 3 ^ (m + 1) ∧
      D.IsOriented ∧
      (∀ v : V, D.outDeg v = 3 ^ m ∧ D.inDeg v = 3 ^ m) ∧
      (∀ i : I, (partBlock part i).card = (3 ^ (m + 1) - 1) / 2) ∧
      ¬ HasAcyclicTransversal D part :=
  ⟨TowerVertex m, TowerBlock m, inferInstance, inferInstance, inferInstance, inferInstance,
    towerDigraph m, Prod.fst,
    towerBlock_card m,
    towerDigraph_isOriented m,
    fun v => ⟨towerDigraph_outDeg_eq m v, towerDigraph_inDeg_eq m v⟩,
    towerDigraph_block_card m,
    towerDigraph_no_acyclicTransversal m⟩

end OrientedLowerBoundTower

end DATG.Core.DirectedTransversals
