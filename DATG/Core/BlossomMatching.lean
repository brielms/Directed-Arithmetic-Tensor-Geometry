/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DPCG
import DATG.Core.TotalUnimodularity
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Sym.Sym2
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic

/-!
# DATG.Core.BlossomMatching — Matching Theory, Gallai–Edmonds, Blossom Polytope & `b`-Matchings

Maximum-generality sovereign matching theory, odd-set polyhedral duality, and capacitated
`b`-matching engine for Directed Arithmetic Tensor Geometry (DATG) — zero problem-specific
specializations:

1. **Matchings, Alternating/Augmenting Paths, & Berge's Theorem (1957):**
   - `IsMatching`, `IsMaxMatching`, `IsPerfectMatching`, `HasPerfectMatching`, `matchingNumber`.
   - Golden handshaking identity (`sum_incident_eq_two_inner_add_cut`).
   - Reusable greedy alternating-path engine (`greedyAltPath`) powering Berge, Lovász–Tutte,
     and Gallai–Edmonds stability.
   - Berge's Theorem (`isMaxMatching_iff_no_augmentingPath`).
2. **Tutte's 1-Factor Theorem (1947), Tutte–Berge Formula (1958), & Gallai–Edmonds (1964/65):**
   - `deleteVerts`, `oddComponents`, weak duality (`tutte_berge_weak`).
   - Lovász's (1975) proof of Tutte's 1-Factor Theorem (`hasPerfectMatching_iff_tutte`).
   - Full Tutte–Berge Min-Max Formula (`tutte_berge_formula`).
   - Factor-critical graphs (`IsFactorCritical`) and full Gallai–Edmonds Structure Theorem
     (`gallai_edmonds_structure`).
3. **Fractional Matchings, Bipartite TU Collapse, Balinski Half-Integrality & `3/2` Gap:**
   - Bipartite incidence TU bridge to `DATG.Core.TotalUnimodularity` and
     `bipartite_fracMatching_eq_integral`.
   - Bipartite double cover and Balinski's half-integrality with disjoint edges + odd cycles
     decomposition (`fracMatching_halfIntegral_opt`).
   - Exact `3/2` integrality gap (`fracMatchingNumberW_le_three_halves_matchingNumberW`,
     `fracMatchingNumber_le_three_halves_matchingNumber`) and `DATG.Core.DPCG` minimax bridge.
4. **Edmonds's Odd-Set (Blossom) Polytope & Weighted Blossom Strong Duality (1965):**
   - Weak duality (`blossom_weak_duality`), Perfect Matching Polytope Theorem via shrinking and
     pure-`ℝ` boundary pairing (`mem_conv_perfectMatchings_of_inPMPolytope`), Matching Polytope
     Theorem (`mem_conv_matchings_iff_inBlossomPolytope`).
   - Blossom LP strong duality via `DATG.Core.DPCG.tauStar_eq_nuStar` and Edmonds's Weighted
     Blossom Strong Duality for both nonnegative (`edmonds_weighted_blossom_duality`) and
     arbitrary signed real edge weights (`edmonds_weighted_blossom_duality_signed`).
5. **Capacitated `b`-Matchings, Odd-Cut Blossom Inequalities, Tutte's `b`-Factor & Cardinality `b`-Matching Duality:**
   - `IsBMatching`, `IsBFactor`, `bMatching_blossom_ineq`, `InBMatchingBlossomPolytope`,
     `bMatching_blossom_weak_duality`.
   - Tutte's vertex-splitting gadget (`tutteGraph`), exact weighted/unweighted bijection,
     Tutte's Capacitated `b`-Factor Theorem (`hasBFactor_iff_tutte`), and exact cardinality
     `b`-matching Tutte–Berge duality (`tutte_bMatching_barrier`, `tutte_exists_bMatching_ge`,
     `tutte_bMatching_cardinality_duality`).
6. **Petersen's Theorem (1891) & Regular Odd-Cut Perfect-Matching Weight Bounds:**
   - Cut characterization of bridgelessness (`isBridgeless_iff_cutEdges_card_ne_one`).
   - Every finite bridgeless 3-regular simple graph has a perfect matching
     (`bridgeless_cubic_hasPerfectMatching`).
   - General `d`-regular odd-cut (`≥ d`) uniform convex decomposition of perfect matchings and
     sharp signed-weight bounds (`regular_oddCut_exists_perfectMatching_weight_ge`,
     `regular_oddCut_exists_perfectMatching_weight_le`, and cubic specializations).
-/

namespace DATG.Core.BlossomMatching

open scoped BigOperators Classical
open Finset

/-! ## Section 0: Graph Edge, Cut, Deletion & Handshaking Primitives -/

section GraphPrimitives

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sym2_map_pair_eq {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

private lemma sym2_mem_map_of_mem {α β : Type*} (f : α → β) {a : α} {e : Sym2 α} (h : a ∈ e) :
    f a ∈ Sym2.map f e := Sym2.mem_map.mpr ⟨a, h, rfl⟩

/-- Vertex-deleted subgraph `G - U` on the subtype `{v : V // v ∉ U}`. -/
def deleteVerts (G : SimpleGraph V) (U : Finset V) : SimpleGraph {v : V // v ∉ U} :=
  G.induce {v : V | v ∉ U}

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem deleteVerts_adj (G : SimpleGraph V) (U : Finset V) (x y : {v : V // v ∉ U}) :
    (deleteVerts G U).Adj x y ↔ G.Adj x.1 y.1 :=
  Iff.rfl

theorem card_vertDel (U : Finset V) :
    Fintype.card {v : V // v ∉ U} = Fintype.card V - U.card := by
  have h1 : Fintype.card {v : V // v ∉ U} = (Finset.univ \ U).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp
  rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ]

/-- Edges of `G` incident to vertex `v`. -/
noncomputable def incidentEdges (G : SimpleGraph V) (v : V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => v ∈ e)

/-- Edges of `G` with both endpoints in `U`. -/
noncomputable def innerEdges (G : SimpleGraph V) (U : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U)

/-- Edges of `G` with one endpoint in `U` and one endpoint outside `U`. -/
noncomputable def cutEdges (G : SimpleGraph V) (U : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ u ∈ U, ∃ v ∉ U, e = s(u, v))

/-- Edges of `G` with one endpoint in `S` and one endpoint in `T`. -/
noncomputable def betweenEdges (G : SimpleGraph V) (S T : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ u ∈ S, ∃ v ∈ T, e = s(u, v))

lemma mem_incidentEdges {G : SimpleGraph V} {v : V} {e : Sym2 V} :
    e ∈ incidentEdges G v ↔ e ∈ G.edgeFinset ∧ v ∈ e := by
  simp [incidentEdges]

lemma mem_innerEdges {G : SimpleGraph V} {U : Finset V} {e : Sym2 V} :
    e ∈ innerEdges G U ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ U := by
  simp [innerEdges]

lemma mem_cutEdges {G : SimpleGraph V} {U : Finset V} {e : Sym2 V} :
    e ∈ cutEdges G U ↔ e ∈ G.edgeFinset ∧ ∃ u ∈ U, ∃ v ∉ U, e = s(u, v) := by
  simp [cutEdges]

lemma mem_betweenEdges {G : SimpleGraph V} {S T : Finset V} {e : Sym2 V} :
    e ∈ betweenEdges G S T ↔ e ∈ G.edgeFinset ∧ ∃ u ∈ S, ∃ v ∈ T, e = s(u, v) := by
  simp [betweenEdges]

omit [DecidableEq V] in
lemma sym2_mem_edgeFinset_ne {G : SimpleGraph V} {u v : V} (h : s(u, v) ∈ G.edgeFinset) :
    u ≠ v := by
  have hadj : G.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using h
  exact G.ne_of_adj hadj

lemma cutEdges_compl (G : SimpleGraph V) (U : Finset V) :
    cutEdges G Uᶜ = cutEdges G U := by
  ext e
  simp only [mem_cutEdges, Finset.mem_compl]
  constructor
  · rintro ⟨he, u, hu, v, hv, rfl⟩
    exact ⟨he, v, by simpa using hv, u, hu, Sym2.eq_swap⟩
  · rintro ⟨he, u, hu, v, hv, rfl⟩
    exact ⟨he, v, hv, u, by simpa using hu, Sym2.eq_swap⟩

lemma cutEdges_eq_betweenEdges_compl (G : SimpleGraph V) (U : Finset V) :
    cutEdges G U = betweenEdges G U Uᶜ := by
  ext e; simp [cutEdges, betweenEdges]

lemma innerEdges_univ (G : SimpleGraph V) :
    innerEdges G Finset.univ = G.edgeFinset := by
  ext e; simp [innerEdges]

lemma cutEdges_univ (G : SimpleGraph V) :
    cutEdges G Finset.univ = ∅ := by
  ext e; simp [cutEdges]

lemma cutEdges_empty (G : SimpleGraph V) :
    cutEdges G ∅ = ∅ := by
  ext e; simp [cutEdges]

lemma cutEdges_singleton (G : SimpleGraph V) (v : V) :
    cutEdges G {v} = incidentEdges G v := by
  ext e
  simp only [mem_cutEdges, Finset.mem_singleton, mem_incidentEdges]
  constructor
  · rintro ⟨he, u, rfl, w, _, rfl⟩
    exact ⟨he, Sym2.mem_mk_left u w⟩
  · rintro ⟨he, hv⟩
    induction e using Sym2.ind with
    | h x y =>
      have hne := sym2_mem_edgeFinset_ne he
      rcases Sym2.mem_iff.mp hv with hx | hy
      · subst hx; exact ⟨he, v, rfl, y, hne.symm, rfl⟩
      · subst hy; exact ⟨he, v, rfl, x, hne, Sym2.eq_swap⟩

lemma innerEdges_disjoint_cutEdges (G : SimpleGraph V) (U : Finset V) :
    Disjoint (innerEdges G U) (cutEdges G U) := by
  rw [Finset.disjoint_left]
  intro e hi hc
  rw [mem_innerEdges] at hi
  rw [mem_cutEdges] at hc
  obtain ⟨_, u, _, v, hv, rfl⟩ := hc
  exact hv (hi.2 v (Sym2.mem_mk_right u v))

lemma card_filter_mem_edge_eq_two {G : SimpleGraph V} {U : Finset V} {e : Sym2 V}
    (he : e ∈ innerEdges G U) : (U.filter (fun v => v ∈ e)).card = 2 := by
  rw [mem_innerEdges] at he
  induction e using Sym2.ind with
  | h u v =>
    have hne := sym2_mem_edgeFinset_ne he.1
    have hset : U.filter (fun w => w ∈ s(u, v)) = {u, v} := by
      ext w
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> exact he.2 _ (by simp), h⟩⟩
    rw [hset, Finset.card_pair hne]

lemma card_filter_mem_edge_eq_one {G : SimpleGraph V} {U : Finset V} {e : Sym2 V}
    (he : e ∈ cutEdges G U) : (U.filter (fun v => v ∈ e)).card = 1 := by
  rw [mem_cutEdges] at he
  obtain ⟨_, u, hu, v, hv, rfl⟩ := he
  have hset : U.filter (fun w => w ∈ s(u, v)) = {u} := by
    ext w
    simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, rfl | rfl⟩
      · rfl
      · exact False.elim (hv hw)
    · rintro rfl; exact ⟨hu, Or.inl rfl⟩
  rw [hset, Finset.card_singleton]

/-- **Golden Handshaking Identity:** for any additive commutative monoid `R`, any edge
weight `f : Sym2 V → R`, and any vertex subset `U ⊆ V`,
`∑_{v ∈ U} ∑_{e ∈ δ(v)} f(e) = 2 • ∑_{e ∈ E[U]} f(e) + ∑_{e ∈ δ(U)} f(e)`. -/
theorem sum_incident_eq_two_inner_add_cut {R : Type*} [AddCommMonoid R]
    (G : SimpleGraph V) (U : Finset V) (f : Sym2 V → R) :
    ∑ v ∈ U, ∑ e ∈ incidentEdges G v, f e =
      2 • ∑ e ∈ innerEdges G U, f e + ∑ e ∈ cutEdges G U, f e := by
  have hlhs : ∑ v ∈ U, ∑ e ∈ incidentEdges G v, f e =
      ∑ e ∈ G.edgeFinset, (U.filter (fun v => v ∈ e)).card • f e := by
    calc ∑ v ∈ U, ∑ e ∈ incidentEdges G v, f e
        = ∑ v ∈ U, ∑ e ∈ G.edgeFinset, if v ∈ e then f e else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [incidentEdges, Finset.sum_filter]
      _ = ∑ e ∈ G.edgeFinset, ∑ v ∈ U, if v ∈ e then f e else 0 := Finset.sum_comm
      _ = ∑ e ∈ G.edgeFinset, (U.filter (fun v => v ∈ e)).card • f e := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const]
  rw [hlhs]
  have hsub : innerEdges G U ∪ cutEdges G U ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact (mem_innerEdges.mp h).1
    · exact (mem_cutEdges.mp h).1
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_union (innerEdges_disjoint_cutEdges G U)]
    congr 1
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [card_filter_mem_edge_eq_two he]
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [card_filter_mem_edge_eq_one he, one_smul]
  · intro e he hnot
    simp only [Finset.mem_union, not_or] at hnot
    have hcard0 : (U.filter (fun v => v ∈ e)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hu_mem
      induction e using Sym2.ind with
      | h x y =>
        rcases Sym2.mem_iff.mp hu_mem with hx | hy
        · subst hx
          by_cases hyU : y ∈ U
          · apply hnot.1
            rw [mem_innerEdges]
            refine ⟨he, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
          · exact hnot.2 (mem_cutEdges.mpr ⟨he, u, hu, y, hyU, rfl⟩)
        · subst hy
          by_cases hxU : x ∈ U
          · apply hnot.1
            rw [mem_innerEdges]
            refine ⟨he, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
          · exact hnot.2 (mem_cutEdges.mpr ⟨he, u, hu, x, hxU, Sym2.eq_swap⟩)
    rw [hcard0, zero_smul]

/-- Handshaking specialized to `U = univ`: `∑_v ∑_{e ∋ v} f(e) = 2 • ∑_{e ∈ E} f(e)`. -/
theorem sum_incident_univ_eq_two_sum {R : Type*} [AddCommMonoid R]
    (G : SimpleGraph V) (f : Sym2 V → R) :
    ∑ v : V, ∑ e ∈ incidentEdges G v, f e = 2 • ∑ e ∈ G.edgeFinset, f e := by
  have h := sum_incident_eq_two_inner_add_cut G Finset.univ f
  simpa [innerEdges_univ, cutEdges_univ] using h

end GraphPrimitives

/-! ## Section 1: Matchings, Alternating/Augmenting Paths, & Berge's Theorem (1957) -/

section MatchingsAndBerge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A matching of a finite simple graph `G`: a subset of edges with pairwise disjoint endpoints. -/
def IsMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ v : V, (M.filter (fun e => v ∈ e)).card ≤ 1

/-- Vertex `v` is covered (saturated) by edge set `M`. -/
def IsCovered (M : Finset (Sym2 V)) (v : V) : Prop :=
  ∃ e ∈ M, v ∈ e

/-- Finset of vertices covered by `M`. -/
noncomputable def coveredVerts (M : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter (IsCovered M)

/-- The matching number `ν(G)`. -/
noncomputable def matchingNumber (G : SimpleGraph V) : ℕ :=
  (G.edgeFinset.powerset.filter (IsMatching G)).sup Finset.card

/-- `M` is a maximum-cardinality matching of `G`. -/
def IsMaxMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  IsMatching G M ∧ M.card = matchingNumber G

/-- `M` is a perfect matching of `G`. -/
def IsPerfectMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  IsMatching G M ∧ ∀ v : V, IsCovered M v

/-- `G` admits a perfect matching. -/
def HasPerfectMatching (G : SimpleGraph V) : Prop :=
  ∃ M : Finset (Sym2 V), IsPerfectMatching G M

lemma IsMatching.empty (G : SimpleGraph V) : IsMatching G ∅ :=
  ⟨Finset.empty_subset _, fun _ => by simp⟩

lemma IsMatching.subset {G : SimpleGraph V} {M₁ M₂ : Finset (Sym2 V)}
    (hM : IsMatching G M₂) (hsub : M₁ ⊆ M₂) : IsMatching G M₁ :=
  ⟨hsub.trans hM.1, fun v => (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hM.2 v)⟩

lemma IsMatching.edge_unique {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatching G M) {e₁ e₂ : Sym2 V} (h₁ : e₁ ∈ M) (h₂ : e₂ ∈ M) {v : V}
    (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ :=
  Finset.card_le_one.mp (hM.2 v) e₁ (Finset.mem_filter.mpr ⟨h₁, hv₁⟩)
    e₂ (Finset.mem_filter.mpr ⟨h₂, hv₂⟩)

lemma IsMatching.not_diag {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatching G M) {e : Sym2 V} (he : e ∈ M) : ¬e.IsDiag := by
  induction e using Sym2.ind with
  | h u v =>
    rw [Sym2.mk_isDiag_iff]
    exact sym2_mem_edgeFinset_ne (hM.1 he)

lemma IsMatching.exists_partner {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatching G M) {v : V} (hv : IsCovered M v) :
    ∃! w : V, s(v, w) ∈ M := by
  obtain ⟨e, heM, hve⟩ := hv
  induction e using Sym2.ind with
  | h x y =>
    rcases Sym2.mem_iff.mp hve with hx | hy
    · subst hx
      refine ⟨y, heM, fun w hw => ?_⟩
      have heq := hM.edge_unique hw heM (Sym2.mem_mk_left v w) (Sym2.mem_mk_left v y)
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact False.elim (sym2_mem_edgeFinset_ne (hM.1 heM) h)
    · subst hy
      refine ⟨x, show s(v, x) ∈ M by rwa [Sym2.eq_swap], fun w hw => ?_⟩
      have heq := hM.edge_unique hw heM (Sym2.mem_mk_left v w) (Sym2.mem_mk_right x v)
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact False.elim (sym2_mem_edgeFinset_ne (hM.1 hw) h.symm)
      · exact h

lemma IsMatching.card_filter_eq_one_of_covered {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatching G M) {v : V} (hv : IsCovered M v) :
    (M.filter (fun e => v ∈ e)).card = 1 := by
  obtain ⟨e, heM, hve⟩ := hv
  have hpos : 0 < (M.filter (fun e => v ∈ e)).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, hve⟩⟩
  have hle := hM.2 v
  omega

omit [Fintype V] in
lemma card_filter_eq_zero_of_not_covered {M : Finset (Sym2 V)} {v : V}
    (hv : ¬IsCovered M v) : (M.filter (fun e => v ∈ e)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hve
  exact hv ⟨e, he, hve⟩

lemma IsMatching.card_coveredVerts {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatching G M) : (coveredVerts M).card = 2 * M.card := by
  have h1 : ∑ v : V, (M.filter (fun e => v ∈ e)).card = (coveredVerts M).card := by
    calc ∑ v : V, (M.filter (fun e => v ∈ e)).card
        = ∑ v : V, if IsCovered M v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : IsCovered M v
          · simp only [hv, ↓reduceIte]; exact hM.card_filter_eq_one_of_covered hv
          · simp only [hv, ↓reduceIte]; exact card_filter_eq_zero_of_not_covered hv
      _ = (coveredVerts M).card := by simp [coveredVerts]
  have h2 : ∑ v : V, (M.filter (fun e => v ∈ e)).card = 2 * M.card := by
    calc ∑ v : V, (M.filter (fun e => v ∈ e)).card
        = ∑ v : V, ∑ e ∈ M, if v ∈ e then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => by simp
      _ = ∑ e ∈ M, ∑ v : V, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ M, 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [← Finset.card_filter]
          have hin : e ∈ innerEdges G Finset.univ := by
            rw [mem_innerEdges]; exact ⟨hM.1 he, fun _ _ => Finset.mem_univ _⟩
          exact card_filter_mem_edge_eq_two hin
      _ = 2 * M.card := by simp [mul_comm]
  omega

lemma IsMatching.two_mul_card_le {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatching G M) : 2 * M.card ≤ Fintype.card V := by
  rw [← hM.card_coveredVerts]
  exact Finset.card_le_univ _

lemma IsMatching.card_le_matchingNumber {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatching G M) : M.card ≤ matchingNumber G :=
  Finset.le_sup (f := Finset.card) (by simp [hM, hM.1])

lemma exists_isMaxMatching (G : SimpleGraph V) : ∃ M : Finset (Sym2 V), IsMaxMatching G M := by
  have hne : (G.edgeFinset.powerset.filter (IsMatching G)).Nonempty :=
    ⟨∅, by simp [IsMatching.empty]⟩
  obtain ⟨M, hM, hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨M, (Finset.mem_filter.mp hM).2, hsup.symm⟩

lemma isMaxMatching_iff_forall_le {G : SimpleGraph V} {M : Finset (Sym2 V)} :
    IsMaxMatching G M ↔ IsMatching G M ∧ ∀ M', IsMatching G M' → M'.card ≤ M.card := by
  constructor
  · rintro ⟨hM, hcard⟩
    exact ⟨hM, fun M' hM' => hcard.symm ▸ hM'.card_le_matchingNumber⟩
  · rintro ⟨hM, hmax⟩
    refine ⟨hM, le_antisymm hM.card_le_matchingNumber ?_⟩
    obtain ⟨M₀, hM₀, hM₀card⟩ := exists_isMaxMatching G
    rw [← hM₀card]
    exact hmax M₀ hM₀

lemma isPerfectMatching_iff_two_mul_card_eq {G : SimpleGraph V} {M : Finset (Sym2 V)} :
    IsPerfectMatching G M ↔ IsMatching G M ∧ 2 * M.card = Fintype.card V := by
  constructor
  · rintro ⟨hM, hcov⟩
    refine ⟨hM, ?_⟩
    rw [← hM.card_coveredVerts]
    have : coveredVerts M = Finset.univ := by ext v; simp [coveredVerts, hcov v]
    rw [this, Finset.card_univ]
  · rintro ⟨hM, hcard⟩
    refine ⟨hM, fun v => ?_⟩
    have hcov_univ : coveredVerts M = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hM.card_coveredVerts, hcard]
    have : v ∈ coveredVerts M := hcov_univ ▸ Finset.mem_univ v
    exact (Finset.mem_filter.mp this).2

lemma IsPerfectMatching.card_eq_div_two {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsPerfectMatching G M) : Even (Fintype.card V) ∧ M.card = Fintype.card V / 2 := by
  have h := (isPerfectMatching_iff_two_mul_card_eq.mp hM).2
  exact ⟨⟨M.card, by omega⟩, by omega⟩

lemma IsPerfectMatching.isMaxMatching {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsPerfectMatching G M) : IsMaxMatching G M := by
  rw [isMaxMatching_iff_forall_le]
  refine ⟨hM.1, fun M' hM' => ?_⟩
  have h1 := hM'.two_mul_card_le
  have h2 := (isPerfectMatching_iff_two_mul_card_eq.mp hM).2
  omega

lemma hasPerfectMatching_iff_two_mul_matchingNumber_eq (G : SimpleGraph V) :
    HasPerfectMatching G ↔ 2 * matchingNumber G = Fintype.card V := by
  constructor
  · rintro ⟨M, hM⟩
    rw [← hM.isMaxMatching.2]
    exact (isPerfectMatching_iff_two_mul_card_eq.mp hM).2
  · intro h
    obtain ⟨M, hM, hcard⟩ := exists_isMaxMatching G
    exact ⟨M, isPerfectMatching_iff_two_mul_card_eq.mpr ⟨hM, by omega⟩⟩

lemma IsMatching.insert_edge {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatching G M) {u v : V} (hadj : G.Adj u v)
    (hu : ¬IsCovered M u) (hv : ¬IsCovered M v) :
    IsMatching G (insert s(u, v) M) := by
  refine ⟨Finset.insert_subset (by simpa [SimpleGraph.mem_edgeFinset] using hadj) hM.1, fun w => ?_⟩
  by_cases hw : w ∈ s(u, v)
  · have hnot : ¬IsCovered M w := by
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
    have hfilt : (insert s(u, v) M).filter (fun e => w ∈ e) = {s(u, v)} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | heM, hwe⟩
        · rfl
        · exact False.elim (hnot ⟨e, heM, hwe⟩)
      · rintro rfl; exact ⟨Or.inl rfl, hw⟩
    rw [hfilt, Finset.card_singleton]
  · rw [Finset.filter_insert]; simp only [hw, ↓reduceIte]
    exact hM.2 w

lemma IsMatching.erase_edge {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatching G M) (e : Sym2 V) : IsMatching G (M.erase e) :=
  hM.subset (Finset.erase_subset e M)

lemma IsMatching.of_mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {M : Finset (Sym2 V)}
    (hM : IsMatching G₁ M) : IsMatching G₂ M := by
  refine ⟨fun e he => ?_, hM.2⟩
  have h1 := hM.1 he
  rw [SimpleGraph.mem_edgeFinset] at h1 ⊢
  exact SimpleGraph.edgeSet_mono hle h1

lemma HasPerfectMatching.of_mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (h : HasPerfectMatching G₁) : HasPerfectMatching G₂ :=
  let ⟨M, hM, hcov⟩ := h
  ⟨M, hM.of_mono hle, hcov⟩

/-- Convert a list of vertices `[v₀, v₁, ..., vₖ]` to its edge list `[s(v₀, v₁), ...]`. -/
def listEdges (p : List V) : List (Sym2 V) :=
  List.zipWith (fun u v => s(u, v)) p p.tail

omit [Fintype V] [DecidableEq V] in
@[simp] lemma listEdges_nil : listEdges ([] : List V) = [] := rfl
omit [Fintype V] [DecidableEq V] in
@[simp] lemma listEdges_singleton (u : V) : listEdges [u] = [] := rfl
omit [Fintype V] [DecidableEq V] in
@[simp] lemma listEdges_cons_cons (u v : V) (rest : List V) :
    listEdges (u :: v :: rest) = s(u, v) :: listEdges (v :: rest) := rfl

omit [Fintype V] [DecidableEq V] in
lemma listEdges_length (p : List V) : (listEdges p).length = p.length - 1 := by
  cases p with
  | nil => simp
  | cons u rest => simp [listEdges, List.length_zipWith]

omit [Fintype V] [DecidableEq V] in
lemma mem_vertices_of_mem_listEdges {p : List V} {e : Sym2 V} {w : V}
    (he : e ∈ listEdges p) (hw : w ∈ e) : w ∈ p := by
  induction p with
  | nil => simp at he
  | cons u rest ih =>
    cases rest with
    | nil => simp at he
    | cons v rest' =>
      rw [listEdges_cons_cons] at he
      rcases List.mem_cons.mp he with rfl | he'
      · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem u (ih he')

omit [DecidableEq V] in
lemma listEdges_subset_edgeFinset {G : SimpleGraph V} {p : List V} (hc : p.IsChain G.Adj) :
    ∀ e ∈ listEdges p, e ∈ G.edgeFinset := by
  induction p with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v rest' =>
      rw [listEdges_cons_cons]
      have ⟨huv, hrest⟩ := List.isChain_cons_cons.mp hc
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · simpa [SimpleGraph.mem_edgeFinset] using huv
      · exact ih hrest e he'

omit [Fintype V] [DecidableEq V] in
lemma listEdges_nodup_of_nodup {p : List V} (hnd : p.Nodup) : (listEdges p).Nodup := by
  induction p with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v rest' =>
      rw [listEdges_cons_cons, List.nodup_cons]
      rw [List.nodup_cons] at hnd
      refine ⟨fun hmem => hnd.1 (mem_vertices_of_mem_listEdges hmem (Sym2.mem_mk_left u v)),
              ih hnd.2⟩

omit [Fintype V] [DecidableEq V] in
lemma listEdges_append_singleton {p : List V} {u v : V} (hp : p.getLast? = some u) :
    listEdges (p ++ [v]) = listEdges p ++ [s(u, v)] := by
  induction p with
  | nil => simp at hp
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hp
      subst hp; simp
    | cons y rest' =>
      have hp' : (y :: rest').getLast? = some u := by simpa using hp
      have hrec := ih hp'
      simpa only [List.cons_append, listEdges_cons_cons] using congrArg (List.cons s(x, y)) hrec

omit [Fintype V] [DecidableEq V] in
lemma listEdges_reverse (p : List V) : listEdges p.reverse = (listEdges p).reverse := by
  induction p with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v rest' =>
      have hlast_eq : (v :: rest').reverse.getLast? = some v := by
        rw [List.getLast?_reverse]; simp
      calc listEdges (u :: v :: rest').reverse
          = listEdges ((v :: rest').reverse ++ [u]) := by simp
        _ = listEdges (v :: rest').reverse ++ [s(v, u)] := listEdges_append_singleton hlast_eq
        _ = (listEdges (v :: rest')).reverse ++ [s(u, v)] := by rw [ih, Sym2.eq_swap]
        _ = (listEdges (u :: v :: rest')).reverse := by simp

omit [Fintype V] [DecidableEq V] in
lemma mem_listEdges_iff_adj_idx {p : List V} {e : Sym2 V} :
    e ∈ listEdges p ↔ ∃ (i : ℕ) (h : i + 1 < p.length), e = s(p[i], p[i + 1]) := by
  induction p with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v rest' =>
      rw [listEdges_cons_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨i + 1, by simpa using hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => exact Or.inl rfl
        | succ k => exact Or.inr ⟨k, by simpa using hi, rfl⟩

omit [DecidableEq V] in
lemma isChain_of_listEdges_subset {G : SimpleGraph V} {p : List V}
    (h : ∀ e ∈ listEdges p, e ∈ G.edgeFinset) : p.IsChain G.Adj := by
  induction p with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v rest' =>
      rw [List.isChain_cons_cons]
      refine ⟨?_, ih fun e he => h e (by simp [he])⟩
      have := h s(u, v) (by simp)
      simpa [SimpleGraph.mem_edgeFinset] using this

/-- Edge-membership alternation along an edge list starting with boolean `b` (`true` = in `M`). -/
def IsAlternatingEdges (M : Finset (Sym2 V)) : Bool → List (Sym2 V) → Prop
  | _, [] => True
  | b, e :: es => (if b then e ∈ M else e ∉ M) ∧ IsAlternatingEdges M (!b) es

omit [Fintype V] [DecidableEq V] in
lemma isAlternatingEdges_iff_idx {M : Finset (Sym2 V)} {b : Bool} {es : List (Sym2 V)} :
    IsAlternatingEdges M b es ↔
      ∀ (i : ℕ) (h : i < es.length), if (xor b (decide (Odd i))) then es[i] ∈ M else es[i] ∉ M := by
  induction es generalizing b with
  | nil => simp [IsAlternatingEdges]
  | cons e rest ih =>
    simp only [IsAlternatingEdges, ih, List.length_cons]
    constructor
    · rintro ⟨h0, hrest⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ k =>
        have hk := hrest k (by omega)
        have hxor : xor b (decide (Odd (k + 1))) = xor (!b) (decide (Odd k)) := by
          cases b <;> by_cases hodd : Odd k <;> simp [hodd, Nat.odd_add_one]
        simpa [hxor] using hk
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun k hk => ?_⟩
      have h1 := h (k + 1) (by omega)
      have hxor : xor b (decide (Odd (k + 1))) = xor (!b) (decide (Odd k)) := by
        cases b <;> by_cases hodd : Odd k <;> simp [hodd, Nat.odd_add_one]
      simpa [hxor] using h1

omit [Fintype V] [DecidableEq V] in
lemma isAlternatingEdges_append_singleton {M : Finset (Sym2 V)} {b : Bool} {es : List (Sym2 V)}
    {e : Sym2 V} (h : IsAlternatingEdges M b es)
    (he : if (xor b (decide (Odd es.length))) then e ∈ M else e ∉ M) :
    IsAlternatingEdges M b (es ++ [e]) := by
  rw [isAlternatingEdges_iff_idx] at h ⊢
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < es.length
  · simpa [List.getElem_append_left hlt] using h i hlt
  · have hi_eq : i = es.length := by omega
    subst hi_eq
    simpa [List.getElem_append_right (le_refl _)] using he

omit [Fintype V] [DecidableEq V] in
lemma isAlternatingEdges_of_disjoint {M₁ M₂ : Finset (Sym2 V)} (hdisj : Disjoint M₁ M₂)
    {es : List (Sym2 V)} {b : Bool}
    (h : ∀ (i : ℕ) (hi : i < es.length),
      es[i] ∈ (if xor b (decide (Odd i)) then M₁ else M₂)) :
    IsAlternatingEdges M₁ b es := by
  rw [isAlternatingEdges_iff_idx]
  intro i hi
  have h1 := h i hi
  cases hx : xor b (decide (Odd i))
  · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    exact Finset.disjoint_right.mp hdisj h1
  · simp only [hx, ↓reduceIte] at h1 ⊢
    exact h1

/-- An `M`-alternating simple path in `G`. -/
def IsAlternatingPath (G : SimpleGraph V) (M : Finset (Sym2 V)) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧ ∃ b : Bool, IsAlternatingEdges M b (listEdges p)

/-- An `M`-augmenting simple path in `G`: odd number of edges, alternating outside/inside `M`,
with both endpoints unmatched by `M`. -/
def IsAugmentingPath (G : SimpleGraph V) (M : Finset (Sym2 V)) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧ 2 ≤ p.length ∧ Even p.length ∧
  IsAlternatingEdges M false (listEdges p) ∧
  (∀ u, p.head? = some u → ¬IsCovered M u) ∧
  (∀ v, p.getLast? = some v → ¬IsCovered M v)

omit [Fintype V] in
/-- Exact integer degree change at every vertex when flipping `M` along a simple alternating path. -/
private lemma symmDiff_listEdges_deg_int {M : Finset (Sym2 V)} {p : List V} {b : Bool}
    (hnd : p.Nodup) (hne : p ≠ []) (halt : IsAlternatingEdges M b (listEdges p))
    (hloop : ∀ e ∈ listEdges p, ¬e.IsDiag) (w : V) :
    (((symmDiff M (listEdges p).toFinset).filter (fun e => w ∈ e)).card : ℤ) =
      ((M.filter (fun e => w ∈ e)).card : ℤ) +
      (if p.length ≥ 2 ∧ p.head? = some w then (if b then -1 else 1) else 0) +
      (if p.length ≥ 2 ∧ p.getLast? = some w then
        (if xor b (decide (Odd (listEdges p).length)) then 1 else -1) else 0) := by
  induction p generalizing M b with
  | nil => exact False.elim (hne rfl)
  | cons u rest ih =>
    cases rest with
    | nil =>
      have : symmDiff M (listEdges [u]).toFinset = M := by
        ext e; simp [listEdges_singleton, Finset.mem_symmDiff]
      rw [this]; simp
    | cons v rest' =>
      rw [listEdges_cons_cons] at halt hloop ⊢
      obtain ⟨huv_alt, hrest_alt⟩ := halt
      have hnd_cons := List.nodup_cons.mp hnd
      have hu_not_rest : u ∉ v :: rest' := hnd_cons.1
      have hnd_rest : (v :: rest').Nodup := hnd_cons.2
      have hne_uv : u ≠ v := fun h => hu_not_rest (by simp [h])
      have huv_not_mem : s(u, v) ∉ listEdges (v :: rest') := fun hmem =>
        hu_not_rest (mem_vertices_of_mem_listEdges hmem (Sym2.mem_mk_left u v))
      let M₁ : Finset (Sym2 V) := symmDiff M {s(u, v)}
      have hsymm_eq : symmDiff M (s(u, v) :: listEdges (v :: rest')).toFinset =
          symmDiff M₁ (listEdges (v :: rest')).toFinset := by
        ext e
        simp only [M₁, Finset.mem_symmDiff, List.toFinset_cons, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases he : e = s(u, v)
        · subst he; simp [huv_not_mem]
        · simp [he]
      rw [hsymm_eq]
      have hih := ih (M := M₁) (b := !b) hnd_rest (by simp)
        (by
          rw [isAlternatingEdges_iff_idx] at hrest_alt ⊢
          intro i hi
          have hi_alt := hrest_alt i hi
          by_cases heq : (listEdges (v :: rest'))[i] = s(u, v)
          · exfalso; exact huv_not_mem (heq ▸ List.getElem_mem hi)
          · have hmem_M₁ : (listEdges (v :: rest'))[i] ∈ M₁ ↔ (listEdges (v :: rest'))[i] ∈ M := by
              simp [M₁, Finset.mem_symmDiff, heq]
            by_cases hc : xor (!b) (decide (Odd i)) = true <;> simp only [hc, ↓reduceIte] at hi_alt ⊢
            · exact hmem_M₁.mpr hi_alt
            · exact fun h => hi_alt (hmem_M₁.mp h))
        (fun e he => hloop e (List.mem_cons_of_mem _ he))
      rw [hih]
      have hM₁_deg : ((M₁.filter (fun e => w ∈ e)).card : ℤ) =
          ((M.filter (fun e => w ∈ e)).card : ℤ) +
          (if w = u ∨ w = v then (if b then -1 else 1) else 0) := by
        cases b with
        | true =>
          simp only [↓reduceIte] at huv_alt ⊢
          have hM₁ : M₁ = M.erase s(u, v) := by
            ext e; simp only [M₁, Finset.mem_symmDiff, Finset.mem_singleton]
            by_cases he : e = s(u, v)
            · subst he; simp [huv_alt]
            · simp [he]
          rw [hM₁, Finset.filter_erase]
          by_cases hw : w = u ∨ w = v
          · have hw_mem : s(u, v) ∈ M.filter (fun e => w ∈ e) := by
              simp [huv_alt, Sym2.mem_iff, hw]
            simp only [hw, ↓reduceIte]; rw [Finset.card_erase_of_mem hw_mem]
            have hpos : 0 < (M.filter (fun e => w ∈ e)).card := Finset.card_pos.mpr ⟨_, hw_mem⟩
            omega
          · have hw_nmem : s(u, v) ∉ M.filter (fun e => w ∈ e) := by
              simp [Sym2.mem_iff, hw]
            simp only [hw, ↓reduceIte]; rw [Finset.erase_eq_of_notMem hw_nmem]; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at huv_alt ⊢
          have hM₁ : M₁ = insert s(u, v) M := by
            ext e; simp only [M₁, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
            by_cases he : e = s(u, v)
            · subst he; simp [huv_alt]
            · simp [he]
          rw [hM₁, Finset.filter_insert]
          by_cases hw : w = u ∨ w = v
          · have hw_in : w ∈ s(u, v) := by rwa [Sym2.mem_iff]
            have hnot_in : s(u, v) ∉ M.filter (fun e => w ∈ e) := by simp [huv_alt]
            simp only [hw_in, hw, ↓reduceIte]; rw [Finset.card_insert_of_notMem hnot_in]; omega
          · have hw_nin : w ∉ s(u, v) := by rwa [Sym2.mem_iff]
            simp only [hw_nin, hw, ↓reduceIte]; omega
      rw [hM₁_deg]
      cases rest' with
      | nil =>
        have hlt2 : ¬(2 ≤ ([v] : List V).length) := by simp
        have hno0 : ¬Odd (0 : ℕ) := by decide
        have hsymm_nil : symmDiff M₁ (listEdges [v]).toFinset = M₁ := by
          ext e; simp [listEdges_singleton, Finset.mem_symmDiff]
        rw [hsymm_nil] at hih
        rw [hM₁_deg] at hih
        rw [hih]
        have hl_uv : (s(u, v) :: listEdges [v]).length = 1 := rfl
        have hodd1 : decide (Odd (1 : ℕ)) = true := by decide
        simp only [ge_iff_le, hl_uv, hodd1,
          Bool.xor_true, List.length_cons, List.length_nil, show (2 : ℕ) ≤ 2 from le_rfl,
          true_and, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
          Option.some.injEq]
        by_cases hwu : w = u
        · subst hwu
          have hvu : v ≠ w := hne_uv.symm
          simp only [true_or, ↓reduceIte, hvu]; cases b <;> simp
        · by_cases hwv : w = v
          · subst hwv
            have huv : u ≠ w := hne_uv
            simp only [or_true, ↓reduceIte, huv]; cases b <;> simp
          · have huv' : u ≠ w := Ne.symm hwu
            have hvv' : v ≠ w := Ne.symm hwv
            simp only [hwu, hwv, huv', hvv', or_self, ↓reduceIte]; cases b <;> simp
      | cons x xs =>
        have hlen_ge : (v :: x :: xs).length ≥ 2 := by simp
        have hlen_u : (u :: v :: x :: xs).length ≥ 2 := by simp
        have hxor_eq : xor (!b) (decide (Odd (listEdges (v :: x :: xs)).length)) =
            xor b (decide (Odd (s(u, v) :: listEdges (v :: x :: xs)).length)) := by
          rw [List.length_cons]
          have h1 : decide (Odd ((listEdges (v :: x :: xs)).length + 1)) =
              !decide (Odd (listEdges (v :: x :: xs)).length) := by
            by_cases ho : Odd (listEdges (v :: x :: xs)).length
            · have hno : ¬Odd ((listEdges (v :: x :: xs)).length + 1) := by
                rw [Nat.odd_add_one]; exact not_not.mpr ho
              rw [decide_eq_false hno, decide_eq_true ho]; rfl
            · have ho' : Odd ((listEdges (v :: x :: xs)).length + 1) := by
                rw [Nat.odd_add_one]; exact ho
              rw [decide_eq_true ho', decide_eq_false ho]; rfl
          rw [h1]; cases b <;> cases decide (Odd (listEdges (v :: x :: xs)).length) <;> rfl
        rw [hxor_eq]
        have hhead_u : (u :: v :: x :: xs).head? = some w ↔ w = u := by simp [eq_comm]
        have hhead_v : (v :: x :: xs).head? = some w ↔ w = v := by simp [eq_comm]
        have hlast_eq : (u :: v :: x :: xs).getLast? = (v :: x :: xs).getLast? := by simp
        simp only [hlen_ge, hlen_u, true_and, hhead_u, hhead_v, hlast_eq]
        by_cases hwu : w = u
        · subst hwu
          simp [hne_uv]
        · by_cases hwv : w = v
          · subst hwv
            simp [hwu]; cases b <;> norm_num
          · simp [hwu, hwv]

omit [Fintype V] in
/-- Exact integer cardinality change when flipping `M` along a simple alternating path. -/
private lemma symmDiff_listEdges_card_int {M : Finset (Sym2 V)} {p : List V} {b : Bool}
    (hnd : p.Nodup) (halt : IsAlternatingEdges M b (listEdges p)) :
    ((symmDiff M (listEdges p).toFinset).card : ℤ) =
      (M.card : ℤ) +
        if Odd (listEdges p).length then (if b then -1 else 1) else 0 := by
  induction p generalizing M b with
  | nil => simp [Finset.symmDiff_def]
  | cons u rest ih =>
    cases rest with
    | nil =>
      have : symmDiff M (listEdges [u]).toFinset = M := by
        ext e; simp [listEdges_singleton, Finset.mem_symmDiff]
      rw [this]; simp
    | cons v rest' =>
      rw [listEdges_cons_cons] at halt ⊢
      obtain ⟨huv_alt, hrest_alt⟩ := halt
      have hnd_cons := List.nodup_cons.mp hnd
      have huv_not_mem : s(u, v) ∉ listEdges (v :: rest') := fun hmem =>
        hnd_cons.1 (mem_vertices_of_mem_listEdges hmem (Sym2.mem_mk_left u v))
      let M₁ : Finset (Sym2 V) := symmDiff M {s(u, v)}
      have hsymm_eq : symmDiff M (s(u, v) :: listEdges (v :: rest')).toFinset =
          symmDiff M₁ (listEdges (v :: rest')).toFinset := by
        ext e
        simp only [M₁, Finset.mem_symmDiff, List.toFinset_cons, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases he : e = s(u, v)
        · subst he; simp [huv_not_mem]
        · simp [he]
      rw [hsymm_eq, ih (M := M₁) (b := !b) hnd_cons.2 (by
          rw [isAlternatingEdges_iff_idx] at hrest_alt ⊢
          intro i hi
          have hi_alt := hrest_alt i hi
          have heq : (listEdges (v :: rest'))[i] ≠ s(u, v) := fun h =>
            huv_not_mem (h ▸ List.getElem_mem hi)
          have hmem_M₁ : (listEdges (v :: rest'))[i] ∈ M₁ ↔ (listEdges (v :: rest'))[i] ∈ M := by
            simp [M₁, Finset.mem_symmDiff, heq]
          by_cases hc : xor (!b) (decide (Odd i)) = true <;> simp only [hc, ↓reduceIte] at hi_alt ⊢
          · exact hmem_M₁.mpr hi_alt
          · exact fun h => hi_alt (hmem_M₁.mp h))]
      have hM₁_card : (M₁.card : ℤ) = (M.card : ℤ) + if b then -1 else 1 := by
        cases b with
        | true =>
          simp only [↓reduceIte] at huv_alt ⊢
          have hM₁ : M₁ = M.erase s(u, v) := by
            ext e; simp only [M₁, Finset.mem_symmDiff, Finset.mem_singleton]
            by_cases he : e = s(u, v) <;> simp [he, huv_alt]
          rw [hM₁, Finset.card_erase_of_mem huv_alt]
          have := Finset.card_pos.mpr ⟨_, huv_alt⟩
          omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at huv_alt ⊢
          have hM₁ : M₁ = insert s(u, v) M := by
            ext e; simp only [M₁, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
            by_cases he : e = s(u, v) <;> simp [he, huv_alt]
          rw [hM₁, Finset.card_insert_of_notMem huv_alt]; omega
      rw [hM₁_card, List.length_cons]
      by_cases ho : Odd (listEdges (v :: rest')).length <;>
        cases b <;> simp [ho, Nat.odd_add_one]

/-- Flipping a matching along an alternating simple path whose exposed endpoints are unmatched
yields a matching of the exact expected cardinality. -/
private lemma altFlip_isMatching {G : SimpleGraph V} {M : Finset (Sym2 V)} {p : List V} {b : Bool}
    (hM : IsMatching G M) (hnd : p.Nodup) (hc : p.IsChain G.Adj) (hne : p ≠ [])
    (halt : IsAlternatingEdges M b (listEdges p))
    (hhead : ∀ u, p.head? = some u → b = true ∨ ¬IsCovered M u)
    (htail : ∀ v, p.getLast? = some v →
      xor b (decide (Odd (listEdges p).length)) = false ∨ ¬IsCovered M v) :
    IsMatching G (symmDiff M (listEdges p).toFinset) ∧
    ((symmDiff M (listEdges p).toFinset).card : ℤ) =
      (M.card : ℤ) + if Odd (listEdges p).length then (if b then -1 else 1) else 0 := by
  refine ⟨⟨fun e he => ?_, fun w => ?_⟩, symmDiff_listEdges_card_int hnd halt⟩
  · rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hM.1 h1
    · exact listEdges_subset_edgeFinset hc e (List.mem_toFinset.mp h2)
  · have hdeg := symmDiff_listEdges_deg_int hnd hne halt
      (fun e he => by
        induction e using Sym2.ind with
        | h x y =>
          rw [Sym2.mk_isDiag_iff]
          exact sym2_mem_edgeFinset_ne (listEdges_subset_edgeFinset hc _ he)) w
    have hM_le := hM.2 w
    by_cases hlen : p.length ≥ 2
    · by_cases hhw : p.head? = some w
      · have hnw : p.getLast? ≠ some w := by
          intro hlw
          have h0 : p[0]'(by omega) = w := by
            cases p with | nil => contradiction | cons a as => simpa using hhw
          have hl : p[p.length - 1]'(by omega) = w := by
            rw [List.getLast?_eq_some_iff] at hlw
            obtain ⟨l, rfl⟩ := hlw
            simp [List.getElem_append_right]
          have hidx := (List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := ⟨0, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩) (by dsimp only; rw [h0, hl])
          simp only [Fin.mk.injEq] at hidx
          omega
        simp only [hlen, hhw, hnw, true_and, and_false, ↓reduceIte] at hdeg
        rcases hhead w hhw with rfl | hunc
        · simp only [↓reduceIte] at hdeg; omega
        · have hz := card_filter_eq_zero_of_not_covered hunc
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdeg <;> omega
      · by_cases hlw : p.getLast? = some w
        · simp only [hlen, hhw, hlw, true_and, and_false, ↓reduceIte] at hdeg
          rcases htail w hlw with hx | hunc
          · rw [hx] at hdeg; simp only [Bool.false_eq_true, ↓reduceIte] at hdeg; omega
          · have hz := card_filter_eq_zero_of_not_covered hunc
            cases hx : xor b (decide (Odd (listEdges p).length)) <;>
              rw [hx] at hdeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdeg <;> omega
        · simp only [hlen, hhw, hlw, and_false, ↓reduceIte] at hdeg; omega
    · simp only [hlen, false_and, ↓reduceIte] at hdeg; omega

/-- Berge `(→)`: flipping along an `M`-augmenting path produces a strictly larger matching. -/
theorem IsAugmentingPath.exists_larger_matching {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {p : List V} (hM : IsMatching G M) (hp : IsAugmentingPath G M p) :
    ∃ M' : Finset (Sym2 V), IsMatching G M' ∧ M'.card = M.card + 1 := by
  obtain ⟨hnd, hc, hlen, heven, halt, hhead, htail⟩ := hp
  have hodd : Odd (listEdges p).length := by
    rw [listEdges_length]
    obtain ⟨k, hk⟩ := heven
    exact ⟨k - 1, by omega⟩
  have hne : p ≠ [] := by intro h; simp [h] at hlen
  have ⟨hM', hcard⟩ := altFlip_isMatching hM hnd hc hne halt
    (fun u hu => Or.inr (hhead u hu))
    (fun v hv => Or.inr (htail v hv))
  refine ⟨symmDiff M (listEdges p).toFinset, hM', ?_⟩
  simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hcard
  omega

/-- Auxiliary: step-alternating predicate for a vertex list with matchings `(M₁, M₂)`. -/
private def AltPair (M₁ M₂ : Finset (Sym2 V)) (b₀ : Bool) (p : List V) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < p.length),
    s(p[i], p[i + 1]) ∈ (if xor b₀ (decide (Odd i)) then M₁ else M₂)

/-- Reusable greedy alternating path builder: given disjoint matchings `(M₁, M₂)` (each degree ≤ 1,
loopless), start vertex `start` with `¬IsCovered M₂ start`, and stop set `T`, produces a simple
`Nodup` alternating path `p` starting at `start` (first edge in `M₁`) that stops either at a vertex
in `T` or at a vertex unmatched by the next matching. -/
private lemma exists_greedy_altPath {M₁ M₂ : Finset (Sym2 V)}
    (hdeg₁ : ∀ v : V, (M₁.filter (fun e => v ∈ e)).card ≤ 1)
    (hdeg₂ : ∀ v : V, (M₂.filter (fun e => v ∈ e)).card ≤ 1)
    (hloop₁ : ∀ e ∈ M₁, ¬e.IsDiag) (hloop₂ : ∀ e ∈ M₂, ¬e.IsDiag)
    (_hdisj : Disjoint M₁ M₂)
    (T : Finset V) (start : V) (hunc : ¬IsCovered M₂ start) :
    ∃ p : List V, p.Nodup ∧ p.head? = some start ∧ AltPair M₁ M₂ true p ∧
      (∀ w ∈ p.dropLast, w ∉ T) ∧
      ∃ endv : V, p.getLast? = some endv ∧
        (endv ∈ T ∨
          (Even (p.length - 1) ∧ ¬IsCovered M₁ endv) ∨
          (Odd (p.length - 1) ∧ ¬IsCovered M₂ endv)) := by
  have uniq₁ : ∀ {e₁ e₂ : Sym2 V} {v : V}, e₁ ∈ M₁ → e₂ ∈ M₁ → v ∈ e₁ → v ∈ e₂ → e₁ = e₂ :=
    fun {_ _ v} h₁ h₂ hv₁ hv₂ => Finset.card_le_one.mp (hdeg₁ v) _ (Finset.mem_filter.mpr ⟨h₁, hv₁⟩) _ (Finset.mem_filter.mpr ⟨h₂, hv₂⟩)
  have uniq₂ : ∀ {e₁ e₂ : Sym2 V} {v : V}, e₁ ∈ M₂ → e₂ ∈ M₂ → v ∈ e₁ → v ∈ e₂ → e₁ = e₂ :=
    fun {_ _ v} h₁ h₂ hv₁ hv₂ => Finset.card_le_one.mp (hdeg₂ v) _ (Finset.mem_filter.mpr ⟨h₁, hv₁⟩) _ (Finset.mem_filter.mpr ⟨h₂, hv₂⟩)
  have partner_of : ∀ {M : Finset (Sym2 V)}, (∀ e ∈ M, ¬e.IsDiag) → ∀ {v : V},
      IsCovered M v → ∃ w : V, s(v, w) ∈ M ∧ w ≠ v := by
    intro M hlp v ⟨e, heM, hve⟩
    induction e using Sym2.ind with
    | h x y =>
      have hne : x ≠ y := fun h => hlp _ heM (by simpa [Sym2.mk_isDiag_iff] using h)
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨y, heM, hne.symm⟩
      · exact ⟨x, by rwa [Sym2.eq_swap], hne⟩
  have haux : ∀ k : ℕ, ∀ p : List V,
      p.Nodup → p.head? = some start → AltPair M₁ M₂ true p →
      (∀ w ∈ p.dropLast, w ∉ T) →
      Fintype.card V - p.length = k →
      ∃ q : List V, q.Nodup ∧ q.head? = some start ∧ AltPair M₁ M₂ true q ∧
        (∀ w ∈ q.dropLast, w ∉ T) ∧
        ∃ endv : V, q.getLast? = some endv ∧
          (endv ∈ T ∨
            (Even (q.length - 1) ∧ ¬IsCovered M₁ endv) ∨
            (Odd (q.length - 1) ∧ ¬IsCovered M₂ endv)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro p hnd hhead halt hdl hrem
      have hne : p ≠ [] := by intro h; simp [h] at hhead
      obtain ⟨cur, hcur⟩ := Option.isSome_iff_exists.mp (by cases p with | nil => exact False.elim (hne rfl) | cons _ _ => simp : p.getLast?.isSome)
      by_cases hT : cur ∈ T
      · exact ⟨p, hnd, hhead, halt, hdl, cur, hcur, Or.inl hT⟩
      · have hlen_pos : 0 < p.length := List.length_pos_of_ne_nil hne
        have hcur_eq : p[p.length - 1]'(by omega) = cur := by
          have := List.getLast?_eq_some_iff.mp hcur
          obtain ⟨l, hl⟩ := this
          subst hl
          simp [List.getElem_append_right]
        have hdl_new : ∀ w ∈ p, w ∉ T := by
          intro w hw
          have hgl : p.getLast hne = cur :=
            Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hcur)
          have hsplit : p = p.dropLast ++ [cur] := by
            rw [← hgl]; exact (List.dropLast_append_getLast hne).symm
          rw [hsplit, List.mem_append, List.mem_singleton] at hw
          rcases hw with h1 | rfl
          · exact hdl w h1
          · exact hT
        have hno_revisit : ∀ (nxt : V),
            s(cur, nxt) ∈ (if Even (p.length - 1) then M₁ else M₂) → nxt ∉ p := by
          intro nxt hmem hmem_p
          obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp hmem_p
          have hne_cur : nxt ≠ cur := by
            intro heq; subst heq
            by_cases hev : Even (p.length - 1)
            · simp only [hev, ↓reduceIte] at hmem; exact hloop₁ _ hmem (by simp)
            · simp only [hev, ↓reduceIte] at hmem; exact hloop₂ _ hmem (by simp)
          have hj_lt : j < p.length - 1 := by
            by_contra hge
            have hj_eq : j = p.length - 1 := by omega
            subst hj_eq
            exact hne_cur (hjp.symm.trans hcur_eq)
          have hp0 : p[0]'(by omega) = start := by
            cases p with | nil => contradiction | cons a as => simpa using hhead
          by_cases hev : Even (p.length - 1)
          · simp only [hev, ↓reduceIte] at hmem
            by_cases hj0 : j = 0
            · subst hj0
              have hnxt_eq : nxt = start := hjp.symm.trans hp0
              have h1 := halt 0 (by omega)
              simp only [show xor true (decide (Odd 0)) = true by decide, ↓reduceIte] at h1
              rw [hp0] at h1
              have heq := uniq₁ hmem h1 (by simp [hnxt_eq]) (Sym2.mem_mk_left start _)
              rw [hnxt_eq] at heq
              rcases Sym2.eq_iff.mp heq with ⟨hc1, _⟩ | ⟨hc1, _⟩
              · exact hne_cur (hnxt_eq.trans hc1.symm)
              · have := (List.nodup_iff_injective_getElem.mp hnd)
                  (a₁ := ⟨p.length - 1, by omega⟩) (a₂ := ⟨1, by omega⟩) (by dsimp only; rw [hcur_eq, hc1])
                simp only [Fin.mk.injEq] at this
                obtain ⟨m, hm⟩ := hev; omega
            · by_cases hjo : Odd j
              · have h1 := halt (j - 1) (by omega)
                have hno_jm1 : ¬Odd (j - 1) := by obtain ⟨m, hm⟩ := hjo; intro ⟨r, hr⟩; omega
                simp only [hno_jm1, decide_false, Bool.xor_false, ↓reduceIte] at h1
                have hj_step : j - 1 + 1 = j := by omega
                have h2 : s(p[j - 1]'(by omega), nxt) ∈ M₁ := by
                  convert h1 using 2; simp [hj_step, hjp]
                have heq := uniq₁ hmem h2 (Sym2.mem_mk_right cur nxt) (Sym2.mem_mk_right _ nxt)
                rcases Sym2.eq_iff.mp heq with ⟨hc1, _⟩ | ⟨hc1, _⟩
                · have := (List.nodup_iff_injective_getElem.mp hnd)
                    (a₁ := ⟨p.length - 1, by omega⟩) (a₂ := ⟨j - 1, by omega⟩) (by dsimp only; rw [hcur_eq, hc1])
                  simp only [Fin.mk.injEq] at this; omega
                · exact hne_cur hc1.symm
              · have hje : Even j := Nat.not_odd_iff_even.mp hjo
                have h1 := halt j (by omega)
                simp only [hjo, decide_false, Bool.xor_false, ↓reduceIte] at h1
                have h2 : s(nxt, p[j + 1]'(by omega)) ∈ M₁ := by simpa [hjp] using h1
                have heq := uniq₁ hmem h2 (Sym2.mem_mk_right cur nxt) (Sym2.mem_mk_left nxt _)
                rcases Sym2.eq_iff.mp heq with ⟨hc1, _⟩ | ⟨hc1, _⟩
                · exact hne_cur hc1.symm
                · have := (List.nodup_iff_injective_getElem.mp hnd)
                    (a₁ := ⟨p.length - 1, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) (by dsimp only; rw [hcur_eq, hc1])
                  simp only [Fin.mk.injEq] at this
                  obtain ⟨m₁, hm₁⟩ := hev
                  obtain ⟨m₂, hm₂⟩ := hje
                  omega
          · simp only [hev, ↓reduceIte] at hmem
            have hlo : Odd (p.length - 1) := Nat.not_even_iff_odd.mp hev
            by_cases hj0 : j = 0
            · subst hj0
              have hnxt_eq : nxt = start := hjp.symm.trans hp0
              exact hunc ⟨s(cur, nxt), hmem, by simp [hnxt_eq]⟩
            · by_cases hjo : Odd j
              · have h1 := halt j (by omega)
                simp only [hjo, decide_true, Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
                have h2 : s(nxt, p[j + 1]'(by omega)) ∈ M₂ := by simpa [hjp] using h1
                have heq := uniq₂ hmem h2 (Sym2.mem_mk_right cur nxt) (Sym2.mem_mk_left nxt _)
                rcases Sym2.eq_iff.mp heq with ⟨hc1, _⟩ | ⟨hc1, _⟩
                · exact hne_cur hc1.symm
                · have := (List.nodup_iff_injective_getElem.mp hnd)
                    (a₁ := ⟨p.length - 1, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) (by dsimp only; rw [hcur_eq, hc1])
                  simp only [Fin.mk.injEq] at this
                  obtain ⟨m₁, hm₁⟩ := hlo
                  obtain ⟨m₂, hm₂⟩ := hjo
                  omega
              · have hje : Even j := Nat.not_odd_iff_even.mp hjo
                have h1 := halt (j - 1) (by omega)
                have ho_jm1 : Odd (j - 1) := by obtain ⟨m, hm⟩ := hje; exact ⟨m - 1, by omega⟩
                simp only [ho_jm1, decide_true, Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
                have hj_step : j - 1 + 1 = j := by omega
                have h2 : s(p[j - 1]'(by omega), nxt) ∈ M₂ := by
                  convert h1 using 2; simp [hj_step, hjp]
                have heq := uniq₂ hmem h2 (Sym2.mem_mk_right cur nxt) (Sym2.mem_mk_right _ nxt)
                rcases Sym2.eq_iff.mp heq with ⟨hc1, _⟩ | ⟨hc1, _⟩
                · have := (List.nodup_iff_injective_getElem.mp hnd)
                    (a₁ := ⟨p.length - 1, by omega⟩) (a₂ := ⟨j - 1, by omega⟩) (by dsimp only; rw [hcur_eq, hc1])
                  simp only [Fin.mk.injEq] at this; omega
                · exact hne_cur hc1.symm
        by_cases hev : Even (p.length - 1)
        · by_cases hcov : IsCovered M₁ cur
          · obtain ⟨nxt, hnxtM, _⟩ := partner_of hloop₁ hcov
            have hnxt_not : nxt ∉ p := hno_revisit nxt (by simp only [hev, ↓reduceIte]; exact hnxtM)
            have hnd' : (p ++ [nxt]).Nodup := by
              rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton _, fun x hx y hy => by
                simp only [List.mem_singleton] at hy; subst hy; exact fun h => hnxt_not (h ▸ hx)⟩
            have hhead' : (p ++ [nxt]).head? = some start := by
              rw [List.head?_append_of_ne_nil _ hne]; exact hhead
            have halt' : AltPair M₁ M₂ true (p ++ [nxt]) := by
              intro i hi
              rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i + 1 < p.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
                exact halt i hlt
              · have hi_eq : i = p.length - 1 := by omega
                have hnot_odd : ¬Odd (p.length - 1) := Nat.not_odd_iff_even.mpr hev
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                simp only [hi_eq, hnot_odd, decide_false, Bool.xor_false, ↓reduceIte,
                  Nat.sub_add_cancel hlen_pos, Nat.sub_self, List.getElem_singleton]
                rwa [hcur_eq]
            have hle_card' : (p ++ [nxt]).length ≤ Fintype.card V := by
              have h1 := Finset.card_le_univ (p ++ [nxt]).toFinset
              rwa [List.toFinset_card_of_nodup hnd'] at h1
            have hlt_k : Fintype.card V - (p ++ [nxt]).length < k := by
              simp only [List.length_append, List.length_singleton] at hle_card' ⊢; omega
            exact ih _ hlt_k (p ++ [nxt]) hnd' hhead' halt'
              (by simpa [List.dropLast_concat] using hdl_new) rfl
          · exact ⟨p, hnd, hhead, halt, hdl, cur, hcur, Or.inr (Or.inl ⟨hev, hcov⟩)⟩
        · have hlo : Odd (p.length - 1) := Nat.not_even_iff_odd.mp hev
          by_cases hcov : IsCovered M₂ cur
          · obtain ⟨nxt, hnxtM, _⟩ := partner_of hloop₂ hcov
            have hnxt_not : nxt ∉ p := hno_revisit nxt (by simp only [hev, ↓reduceIte]; exact hnxtM)
            have hnd' : (p ++ [nxt]).Nodup := by
              rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton _, fun x hx y hy => by
                simp only [List.mem_singleton] at hy; subst hy; exact fun h => hnxt_not (h ▸ hx)⟩
            have hhead' : (p ++ [nxt]).head? = some start := by
              rw [List.head?_append_of_ne_nil _ hne]; exact hhead
            have halt' : AltPair M₁ M₂ true (p ++ [nxt]) := by
              intro i hi
              rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i + 1 < p.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
                exact halt i hlt
              · have hi_eq : i = p.length - 1 := by omega
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                simp only [hi_eq, hlo, decide_true, Bool.xor_true, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte, Nat.sub_add_cancel hlen_pos, Nat.sub_self,
                  List.getElem_singleton]
                rwa [hcur_eq]
            have hle_card' : (p ++ [nxt]).length ≤ Fintype.card V := by
              have h1 := Finset.card_le_univ (p ++ [nxt]).toFinset
              rwa [List.toFinset_card_of_nodup hnd'] at h1
            have hlt_k : Fintype.card V - (p ++ [nxt]).length < k := by
              simp only [List.length_append, List.length_singleton] at hle_card' ⊢; omega
            exact ih _ hlt_k (p ++ [nxt]) hnd' hhead' halt'
              (by simpa [List.dropLast_concat] using hdl_new) rfl
          · exact ⟨p, hnd, hhead, halt, hdl, cur, hcur, Or.inr (Or.inr ⟨hlo, hcov⟩)⟩
  exact haux (Fintype.card V - 1) [start] (List.nodup_singleton _) rfl
    (fun i hi => by simp at hi) (fun w hw => by simp at hw) (by simp)

omit [Fintype V] [DecidableEq V] in
private lemma altPair_to_isAlternatingEdges {M₁ M₂ : Finset (Sym2 V)} (hdisj : Disjoint M₁ M₂)
    {p : List V} (h : AltPair M₁ M₂ true p) :
    IsAlternatingEdges M₁ true (listEdges p) := by
  refine isAlternatingEdges_of_disjoint hdisj fun i hi => ?_
  rw [listEdges_length] at hi
  have hi' : i + 1 < p.length := by omega
  have hget : (listEdges p)[i] = s(p[i], p[i + 1]) := by
    simp [listEdges]
  rw [hget]
  exact h i hi'

omit [Fintype V] in
private lemma altPair_listEdges_subset_union {M₁ M₂ : Finset (Sym2 V)} {b₀ : Bool} {p : List V}
    (h : AltPair M₁ M₂ b₀ p) : ∀ e ∈ listEdges p, e ∈ M₁ ∪ M₂ := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := mem_listEdges_iff_adj_idx.mp he
  have h1 := h i hi
  by_cases hc : xor b₀ (decide (Odd i)) = true
  · simp only [hc] at h1; exact Finset.mem_union_left _ h1
  · simp only [hc] at h1; exact Finset.mem_union_right _ h1

/-- Strong Berge `(←)`: whenever `M.card < M'.card`, there exists an `M`-augmenting path whose
edges all lie in `symmDiff M M'`. -/
theorem exists_augmentingPath_in_symmDiff {G : SimpleGraph V} {M M' : Finset (Sym2 V)}
    (hM : IsMatching G M) (hM' : IsMatching G M') (hlt : M.card < M'.card) :
    ∃ p : List V, IsAugmentingPath G M p ∧
      ∀ e ∈ listEdges p, e ∈ symmDiff M M' := by
  have haux : ∀ k : ℕ, ∀ N : Finset (Sym2 V),
      IsMatching G N → M.card < N.card → N ⊆ M' ∪ M → (N \ M).card = k →
      ∃ p : List V, IsAugmentingPath G M p ∧ ∀ e ∈ listEdges p, e ∈ symmDiff M N := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro N hN hMN hsub hk
      have hex_start : ∃ v : V, IsCovered N v ∧ ¬IsCovered M v := by
        by_contra hall
        push Not at hall
        have hcs : coveredVerts N ⊆ coveredVerts M := fun v hv => by
          rw [coveredVerts, Finset.mem_filter] at hv ⊢
          exact ⟨Finset.mem_univ _, hall v hv.2⟩
        have hle := Finset.card_le_card hcs
        rw [hN.card_coveredVerts, hM.card_coveredVerts] at hle
        omega
      obtain ⟨start, hcovN, huncM⟩ := hex_start
      have hdisj : Disjoint (N \ M) (M \ N) := disjoint_sdiff_sdiff
      have hN' : IsMatching G (N \ M) := hN.subset Finset.sdiff_subset
      have hM's : IsMatching G (M \ N) := hM.subset Finset.sdiff_subset
      have huncM' : ¬IsCovered (M \ N) start := fun ⟨e, he, hv⟩ =>
        huncM ⟨e, (Finset.mem_sdiff.mp he).1, hv⟩
      obtain ⟨p, hnd, hhead, halt, _, endv, hlast, hstop⟩ := exists_greedy_altPath
        hN'.2 hM's.2 (fun _ he => hN'.not_diag he) (fun _ he => hM's.not_diag he)
        hdisj ∅ start huncM'
      have hne : p ≠ [] := by intro h; simp [h] at hhead
      have hlen_ge : 2 ≤ p.length := by
        rcases hstop with hT | ⟨_, hunc1⟩ | ⟨hodd, _⟩
        · simp at hT
        · have hcov_s : IsCovered (N \ M) start := by
            obtain ⟨e, heN, hve⟩ := hcovN
            exact ⟨e, Finset.mem_sdiff.mpr ⟨heN, fun heM => huncM ⟨e, heM, hve⟩⟩, hve⟩
          by_contra hlt2
          have hlen1 : p.length = 1 := by
            have := List.length_pos_of_ne_nil hne; omega
          have heq : endv = start := by
            cases p with
            | nil => contradiction
            | cons a as =>
              cases as with
              | nil => simp at hhead hlast; exact hlast.symm.trans hhead
              | cons _ _ => simp at hlen1
          exact hunc1 (heq ▸ hcov_s)
        · obtain ⟨m, hm⟩ := hodd; omega
      have hEsub : ∀ e ∈ listEdges p, e ∈ symmDiff M N := fun e he => by
        have h1 := altPair_listEdges_subset_union halt e he
        rw [Finset.mem_symmDiff]
        rcases Finset.mem_union.mp h1 with h | h
        · exact Or.inr (Finset.mem_sdiff.mp h)
        · exact Or.inl (Finset.mem_sdiff.mp h)
      have hchain : p.IsChain G.Adj := isChain_of_listEdges_subset fun e he => by
        rcases Finset.mem_union.mp (altPair_listEdges_subset_union halt e he) with h | h
        · exact hN'.1 h
        · exact hM's.1 h
      have halt_N : IsAlternatingEdges (N \ M) true (listEdges p) :=
        altPair_to_isAlternatingEdges hdisj halt
      have halt_M : IsAlternatingEdges M false (listEdges p) := by
        rw [isAlternatingEdges_iff_idx] at halt_N ⊢
        intro i hi
        have h1 := halt_N i hi
        have h2 := altPair_listEdges_subset_union halt (listEdges p)[i] (List.getElem_mem hi)
        by_cases ho : Odd i
        · simp only [ho, decide_true, Bool.xor_true, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte] at h1 ⊢
          rcases Finset.mem_union.mp h2 with hNM | hMN'
          · exact False.elim (h1 hNM)
          · exact (Finset.mem_sdiff.mp hMN').1
        · simp only [ho, decide_false, Bool.xor_false, ↓reduceIte] at h1 ⊢
          exact (Finset.mem_sdiff.mp h1).2
      rcases hstop with hT | ⟨hev, hunc1⟩ | ⟨hodd, hunc2⟩
      · simp at hT
      · -- Even length path (`p.length` odd): flip `N` along `p` to preserve `|N|` and shrink `|N \ M|`!
        have hlen_e : Even (listEdges p).length := by rw [listEdges_length]; exact hev
        have hunc_N_end : ¬IsCovered N endv := by
          intro ⟨e, heN, hve⟩
          by_cases heM : e ∈ M
          · have hlast_in : s(p[p.length - 2]'(by omega), endv) ∈ M \ N := by
              have h1 := halt (p.length - 2) (by omega)
              have hodd_idx : Odd (p.length - 2) := by
                obtain ⟨m, hm⟩ := hev; exact ⟨m - 1, by omega⟩
              have hlast_eq : p[p.length - 1]'(by omega) = endv := by
                obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hlast
                subst hl; simp [List.getElem_append_right]
              simp only [hodd_idx, decide_true, Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
              convert h1 using 2
              simp [show p.length - 2 + 1 = p.length - 1 by omega, hlast_eq]
            have hlast_M := (Finset.mem_sdiff.mp hlast_in).1
            have heq := hM.edge_unique heM hlast_M hve (Sym2.mem_mk_right _ endv)
            exact (Finset.mem_sdiff.mp hlast_in).2 (heq ▸ heN)
          · exact hunc1 ⟨e, Finset.mem_sdiff.mpr ⟨heN, heM⟩, hve⟩
        have halt_Nfull : IsAlternatingEdges N true (listEdges p) := by
          rw [isAlternatingEdges_iff_idx] at halt_N ⊢
          intro i hi
          have h1 := halt_N i hi
          have h2 := altPair_listEdges_subset_union halt (listEdges p)[i] (List.getElem_mem hi)
          by_cases ho : Odd i
          · simp only [ho, decide_true, Bool.xor_true, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte] at h1 ⊢
            rcases Finset.mem_union.mp h2 with hNM | hMN'
            · exact False.elim (h1 hNM)
            · exact (Finset.mem_sdiff.mp hMN').2
          · simp only [ho, decide_false, Bool.xor_false, ↓reduceIte] at h1 ⊢
            exact (Finset.mem_sdiff.mp h1).1
        have ⟨hN2, hN2_card⟩ := altFlip_isMatching hN hnd hchain hne halt_Nfull
          (fun _ _ => Or.inl rfl)
          (fun v hv => Or.inr (by
            have hv_eq : v = endv := Option.some.inj (hv.symm.trans hlast)
            exact hv_eq ▸ hunc_N_end))
        let N₂ := symmDiff N (listEdges p).toFinset
        have hN2_card_eq : N₂.card = N.card := by
          have hno : ¬Odd (listEdges p).length := Nat.not_odd_iff_even.mpr hlen_e
          simp only [hno, ↓reduceIte] at hN2_card
          change (symmDiff N (listEdges p).toFinset).card = N.card
          omega
        have hN2_sub : N₂ ⊆ M' ∪ M := fun e he => by
          rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hsub h1
          · have h2' := altPair_listEdges_subset_union halt e (List.mem_toFinset.mp h2)
            rcases Finset.mem_union.mp h2' with h | h
            · exact hsub (Finset.mem_sdiff.mp h).1
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1
        have hfirst_in : s(p[0]'(by omega), p[1]'(by omega)) ∈ N \ M := by
          have := halt 0 (by omega)
          simpa [show xor true (decide (Odd 0)) = true by decide] using this
        have hfirst_p : s(p[0]'(by omega), p[1]'(by omega)) ∈ listEdges p :=
          mem_listEdges_iff_adj_idx.mpr ⟨0, by omega, rfl⟩
        have hss : N₂ \ M ⊂ N \ M := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he => ?_, fun heq => ?_⟩
          · obtain ⟨heN2, heM⟩ := Finset.mem_sdiff.mp he
            rcases Finset.mem_symmDiff.mp heN2 with ⟨heN, _⟩ | ⟨hep, _⟩
            · exact Finset.mem_sdiff.mpr ⟨heN, heM⟩
            · exfalso
              have h2 := altPair_listEdges_subset_union halt e (List.mem_toFinset.mp hep)
              rcases Finset.mem_union.mp h2 with hNM | hMN'
              · exact False.elim (by
                  -- If `e ∈ N \ M` and `e ∈ listEdges p`, then `e ∉ symmDiff N (listEdges p)`.
                  exact (Finset.mem_symmDiff.mp heN2).elim
                    (fun h => h.2 (List.mem_toFinset.mpr (List.mem_toFinset.mp hep)))
                    (fun h => h.2 (Finset.mem_sdiff.mp hNM).1))
              · exact heM (Finset.mem_sdiff.mp hMN').1
          · have hmem : s(p[0]'(by omega), p[1]'(by omega)) ∈ N₂ \ M := heq.symm ▸ hfirst_in
            have hmemN2 := (Finset.mem_sdiff.mp hmem).1
            rcases Finset.mem_symmDiff.mp hmemN2 with ⟨_, hnotp⟩ | ⟨_, hnotN⟩
            · exact hnotp (List.mem_toFinset.mpr hfirst_p)
            · exact hnotN (Finset.mem_sdiff.mp hfirst_in).1
        have hlt_k : (N₂ \ M).card < k := hk ▸ Finset.card_lt_card hss
        obtain ⟨q, hq_aug, hq_sub⟩ := ih _ hlt_k N₂ hN2 (hN2_card_eq ▸ hMN) hN2_sub rfl
        refine ⟨q, hq_aug, fun e he => ?_⟩
        have he1 := hq_sub e he
        rw [Finset.mem_symmDiff] at he1 ⊢
        rcases he1 with ⟨heM, heN2⟩ | ⟨heN2, heM⟩
        · exact Or.inl ⟨heM, fun heN => by
            -- `e ∈ M ∩ N` implies `e ∉ listEdges p`, hence `e ∈ N₂`.
            apply heN2
            refine Finset.mem_symmDiff.mpr (Or.inl ⟨heN, fun hep => ?_⟩)
            have h2 := altPair_listEdges_subset_union halt e (List.mem_toFinset.mp hep)
            rcases Finset.mem_union.mp h2 with h | h
            · exact (Finset.mem_sdiff.mp h).2 heM
            · exact (Finset.mem_sdiff.mp h).2 heN⟩
        · exact Or.inr ⟨(Finset.mem_sdiff.mp (hss.1 (Finset.mem_sdiff.mpr ⟨heN2, heM⟩))).1, heM⟩
      · -- Odd length path (`p.length` even): `p` is an `M`-augmenting path!
        have hlen_even : Even p.length := by obtain ⟨m, hm⟩ := hodd; exact ⟨m + 1, by omega⟩
        have hunc_M_end : ¬IsCovered M endv := by
          intro ⟨e, heM, hve⟩
          by_cases heN : e ∈ N
          · have hlast_in : s(p[p.length - 2]'(by omega), endv) ∈ N \ M := by
              have h1 := halt (p.length - 2) (by omega)
              have hnot_odd : ¬Odd (p.length - 2) := by
                obtain ⟨m, hm⟩ := hodd; intro ⟨r, hr⟩; omega
              have hlast_eq : p[p.length - 1]'(by omega) = endv := by
                obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hlast
                subst hl; simp [List.getElem_append_right]
              simp only [hnot_odd, decide_false, Bool.xor_false, ↓reduceIte] at h1
              convert h1 using 2
              simp [show p.length - 2 + 1 = p.length - 1 by omega, hlast_eq]
            have hlast_N := (Finset.mem_sdiff.mp hlast_in).1
            have heq := hN.edge_unique heN hlast_N hve (Sym2.mem_mk_right _ endv)
            exact (Finset.mem_sdiff.mp hlast_in).2 (heq ▸ heM)
          · exact hunc2 ⟨e, Finset.mem_sdiff.mpr ⟨heM, heN⟩, hve⟩
        exact ⟨p, ⟨hnd, hchain, hlen_ge, hlen_even, halt_M,
          fun u hu => (Option.some.inj (hu.symm.trans hhead)) ▸ huncM,
          fun v hv => (Option.some.inj (hv.symm.trans hlast)) ▸ hunc_M_end⟩, hEsub⟩
  obtain ⟨p, hp, hsub⟩ := haux (M' \ M).card M' hM' hlt Finset.subset_union_left rfl
  exact ⟨p, hp, hsub⟩

/-- **Berge's Theorem (1957):** A matching `M` of a finite graph `G` has maximum cardinality
if and only if `G` contains no `M`-augmenting path. -/
theorem isMaxMatching_iff_no_augmentingPath (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hM : IsMatching G M) :
    IsMaxMatching G M ↔ ∀ p : List V, ¬IsAugmentingPath G M p := by
  constructor
  · intro hmax p hp
    obtain ⟨M', hM', hcard⟩ := hp.exists_larger_matching hM
    have hle := (isMaxMatching_iff_forall_le.mp hmax).2 M' hM'
    omega
  · intro hno
    rw [isMaxMatching_iff_forall_le]
    refine ⟨hM, fun M' hM' => ?_⟩
    by_contra hgt
    have hlt : M.card < M'.card := Nat.lt_of_not_ge hgt
    obtain ⟨p, hp, _⟩ := exists_augmentingPath_in_symmDiff hM hM' hlt
    exact hno p hp

end MatchingsAndBerge

/-! ## Section 2: Tutte (1947), Tutte–Berge (1958), & Gallai–Edmonds Structure (1964/65) -/

section TutteBergeAndGallaiEdmonds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex set of a connected component `C` of `G`. -/
noncomputable def compVerts (G : SimpleGraph V) (C : G.ConnectedComponent) : Finset V :=
  Finset.univ.filter (fun v => G.connectedComponentMk v = C)

/-- Number of connected components of `G` with odd cardinality. -/
noncomputable def oddComponents (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun C : G.ConnectedComponent => Odd (compVerts G C).card)).card

omit [DecidableEq V] in
lemma mem_compVerts {G : SimpleGraph V} {C : G.ConnectedComponent} {v : V} :
    v ∈ compVerts G C ↔ G.connectedComponentMk v = C := by
  simp [compVerts]

omit [DecidableEq V] in
lemma compVerts_disjoint {G : SimpleGraph V} {C₁ C₂ : G.ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (compVerts G C₁) (compVerts G C₂) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  exact hne ((mem_compVerts.mp h1).symm.trans (mem_compVerts.mp h2))

omit [DecidableEq V] in
lemma compVerts_nonempty (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (compVerts G C).Nonempty := by
  obtain ⟨v, hv⟩ := C.exists_rep
  exact ⟨v, mem_compVerts.mpr hv⟩

lemma sum_compVerts_card (G : SimpleGraph V) :
    ∑ C : G.ConnectedComponent, (compVerts G C).card = Fintype.card V := by
  rw [← Finset.card_biUnion (fun C₁ _ C₂ _ hne => compVerts_disjoint hne)]
  have huniv : Finset.univ.biUnion (compVerts G) = Finset.univ := by
    ext v; simp [compVerts]
  rw [huniv, Finset.card_univ]

omit [Fintype V] [DecidableEq V] in
lemma adj_same_comp {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.connectedComponentMk u = G.connectedComponentMk v :=
  SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable h)

lemma oddComponents_eq_zero_of_even_card {G : SimpleGraph V} (h : oddComponents G = 0) :
    Even (Fintype.card V) := by
  rw [← sum_compVerts_card G]
  have hall : ∀ C : G.ConnectedComponent, Even (compVerts G C).card := by
    intro C
    rw [← Nat.not_odd_iff_even]
    intro hodd
    have hpos : 0 < oddComponents G :=
      Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩⟩
    omega
  exact Finset.sum_induction (fun C : G.ConnectedComponent => (compVerts G C).card) Even
    (fun _ _ => Even.add) Even.zero (fun C _ => hall C)

lemma oddComponents_pos_of_odd_card {G : SimpleGraph V} (h : Odd (Fintype.card V)) :
    1 ≤ oddComponents G := by
  by_contra h0
  have hz : oddComponents G = 0 := by omega
  exact (Nat.not_even_iff_odd.mpr h) (oddComponents_eq_zero_of_even_card hz)

lemma oddComponents_le_one_of_connected {G : SimpleGraph V} (hG : G.Connected) :
    oddComponents G ≤ 1 := by
  have : Subsingleton G.ConnectedComponent := by
    refine ⟨fun C₁ C₂ => ?_⟩
    obtain ⟨u, rfl⟩ := C₁.exists_rep
    obtain ⟨v, rfl⟩ := C₂.exists_rep
    exact SimpleGraph.ConnectedComponent.sound (hG u v)
  exact (Finset.card_le_univ _).trans (Fintype.card_le_one_iff_subsingleton.mpr this)

/-- Monotonicity: adding edges cannot increase the number of odd connected components. -/
theorem oddComponents_anti {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    oddComponents G₂ ≤ oddComponents G₁ := by
  have hcomp_map : ∀ D : G₂.ConnectedComponent, Odd (compVerts G₂ D).card →
      ∃ C : G₁.ConnectedComponent, Odd (compVerts G₁ C).card ∧
        compVerts G₁ C ⊆ compVerts G₂ D := by
    intro D hDodd
    let cs : Finset G₁.ConnectedComponent :=
      Finset.univ.filter (fun C => (compVerts G₁ C ∩ compVerts G₂ D).Nonempty)
    have hsub_of_mem : ∀ C ∈ cs, compVerts G₁ C ⊆ compVerts G₂ D := by
      intro C hC v hv
      obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hC).2
      have ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
      have hreach1 : G₁.Reachable v w :=
        SimpleGraph.ConnectedComponent.exact
          ((mem_compVerts.mp hv).trans (mem_compVerts.mp hw1).symm)
      have hreach2 : G₂.Reachable v w := hreach1.mono hle
      rw [mem_compVerts] at hw2 ⊢
      exact (SimpleGraph.ConnectedComponent.sound hreach2).trans hw2
    have hpart : compVerts G₂ D = cs.biUnion (compVerts G₁) := by
      ext v
      simp only [Finset.mem_biUnion, cs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv
        exact ⟨G₁.connectedComponentMk v, ⟨v, Finset.mem_inter.mpr ⟨mem_compVerts.mpr rfl, hv⟩⟩,
          mem_compVerts.mpr rfl⟩
      · rintro ⟨C, hne, hv⟩
        exact hsub_of_mem C (by simp [cs, hne]) hv
    have hsum : (compVerts G₂ D).card = ∑ C ∈ cs, (compVerts G₁ C).card := by
      rw [hpart, Finset.card_biUnion (fun C₁ _ C₂ _ hne => compVerts_disjoint hne)]
    by_contra hall
    push Not at hall
    have hev : Even (∑ C ∈ cs, (compVerts G₁ C).card) :=
      Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero
        (fun C hC => Nat.not_odd_iff_even.mp fun ho => hall C ho (hsub_of_mem C hC))
    exact (Nat.not_even_iff_odd.mpr hDodd) (hsum ▸ hev)
  refine Finset.card_le_card_of_injOn
    (fun D => if h : Odd (compVerts G₂ D).card then (hcomp_map D h).choose else
      G₁.connectedComponentMk (Classical.choice (by
        obtain ⟨v, _⟩ := D.exists_rep; exact ⟨v⟩)))
    (fun D hD => by
      have hodd := (Finset.mem_filter.mp hD).2
      simp only [Finset.mem_coe, hodd, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hcomp_map D hodd).choose_spec.1)
    (fun D₁ hD₁ D₂ hD₂ heq => by
      have ho₁ := (Finset.mem_filter.mp hD₁).2
      have ho₂ := (Finset.mem_filter.mp hD₂).2
      simp only [ho₁, ho₂, ↓reduceDIte] at heq
      obtain ⟨v, hv⟩ := compVerts_nonempty G₁ (hcomp_map D₁ ho₁).choose
      have hv1 : v ∈ compVerts G₂ D₁ := (hcomp_map D₁ ho₁).choose_spec.2 hv
      have hv2 : v ∈ compVerts G₂ D₂ := (hcomp_map D₂ ho₂).choose_spec.2 (heq ▸ hv)
      exact (mem_compVerts.mp hv1).symm.trans (mem_compVerts.mp hv2))

/-- Parity congruence: `oddComponents G ≡ Fintype.card V (mod 2)`. -/
lemma oddComponents_mod_two (G : SimpleGraph V) :
    oddComponents G % 2 = Fintype.card V % 2 := by
  have hsum := sum_compVerts_card G
  have hmod : (∑ C : G.ConnectedComponent, (compVerts G C).card) % 2 =
      (∑ C : G.ConnectedComponent, (compVerts G C).card % 2) % 2 :=
    Finset.sum_nat_mod Finset.univ 2 (fun C => (compVerts G C).card)
  have hrhs : ∑ C : G.ConnectedComponent, (compVerts G C).card % 2 = oddComponents G := by
    rw [oddComponents, Finset.card_filter]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases ho : Odd (compVerts G C).card
    · simp only [ho, ↓reduceIte]; exact Nat.odd_iff.mp ho
    · simp only [ho, ↓reduceIte]; exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
  rw [← hsum, hmod, hrhs]

lemma oddComponents_deleteVerts_mod_two (G : SimpleGraph V) (U : Finset V) :
    (oddComponents (deleteVerts G U) + U.card) % 2 = Fintype.card V % 2 := by
  have h1 := oddComponents_mod_two (deleteVerts G U)
  have h2 := card_vertDel U
  have hle : U.card ≤ Fintype.card V := Finset.card_le_univ U
  omega

/-- For any odd component `C` of `G - U` and any matching `M` of `G`, either `C` contains a
vertex unmatched by `M` or `M` contains an edge joining `C` to `U`. -/
lemma oddComp_has_unmatched_or_edge_to_U {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatching G M) {U : Finset V}
    {C : (deleteVerts G U).ConnectedComponent} (hC : Odd (compVerts (deleteVerts G U) C).card) :
    let S := (compVerts (deleteVerts G U) C).image Subtype.val
    (∃ v ∈ S, ¬IsCovered M v) ∨ (∃ e ∈ M, e ∈ betweenEdges G S U) := by
  intro S
  by_contra hnone
  push Not at hnone
  obtain ⟨hcov, hnobet⟩ := hnone
  have hS_sub : ∀ v ∈ S, v ∉ U := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact x.2
  have hS_card : S.card = (compVerts (deleteVerts G U) C).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hhand : ∑ v ∈ S, ∑ e ∈ incidentEdges G v, (if e ∈ M then 1 else 0) =
      2 * ∑ e ∈ innerEdges G S, (if e ∈ M then 1 else 0) +
      ∑ e ∈ cutEdges G S, (if e ∈ M then 1 else 0) := by
    simpa [smul_eq_mul] using
      sum_incident_eq_two_inner_add_cut G S (fun e => if e ∈ M then (1 : ℕ) else 0)
  have hlhs : ∑ v ∈ S, ∑ e ∈ incidentEdges G v, (if e ∈ M then 1 else 0) = S.card := by
    calc ∑ v ∈ S, ∑ e ∈ incidentEdges G v, (if e ∈ M then 1 else 0)
        = ∑ v ∈ S, (M.filter (fun e => v ∈ e)).card := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext e; simp [mem_incidentEdges]; exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨SimpleGraph.mem_edgeFinset.mp (hM.1 h1), h2⟩, h1⟩⟩
      _ = ∑ _v ∈ S, 1 := Finset.sum_congr rfl fun v hv => hM.card_filter_eq_one_of_covered (hcov v hv)
      _ = S.card := by simp
  have hcut0 : ∑ e ∈ cutEdges G S, (if e ∈ M then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    by_cases heM : e ∈ M
    · exfalso
      obtain ⟨heG, u, huS, w, hwS, rfl⟩ := mem_cutEdges.mp he
      by_cases hwU : w ∈ U
      · exact hnobet s(u, w) heM (mem_betweenEdges.mpr ⟨heG, u, huS, w, hwU, rfl⟩)
      · obtain ⟨ux, hux, rfl⟩ := Finset.mem_image.mp huS
        have hadj : (deleteVerts G U).Adj ux ⟨w, hwU⟩ := by
          simpa [SimpleGraph.mem_edgeFinset] using heG
        have hsame := adj_same_comp hadj
        have hw_in : (⟨w, hwU⟩ : {v : V // v ∉ U}) ∈ compVerts (deleteVerts G U) C := by
          rw [mem_compVerts] at hux ⊢; exact hsame.symm.trans hux
        exact hwS (Finset.mem_image.mpr ⟨⟨w, hwU⟩, hw_in, rfl⟩)
    · simp [heM]
  have hev : Even S.card := by
    rw [← hlhs, hhand, hcut0, add_zero]
    exact ⟨_, by ring⟩
  exact (Nat.not_even_iff_odd.mpr (hS_card.symm ▸ hC)) hev

/-- **Tutte–Berge Weak Duality (1958):** for every matching `M` and every `U ⊆ V`,
`2 * |M| + oddComponents (G - U) ≤ |V| + |U|`. -/
theorem tutte_berge_weak (G : SimpleGraph V) (M : Finset (Sym2 V)) (U : Finset V)
    (hM : IsMatching G M) :
    2 * M.card + oddComponents (deleteVerts G U) ≤ Fintype.card V + U.card := by
  let odds := Finset.univ.filter (fun C : (deleteVerts G U).ConnectedComponent =>
    Odd (compVerts (deleteVerts G U) C).card)
  let unm := Finset.univ \ coveredVerts M
  have hcomp_cnt : ∀ C ∈ odds,
      let S := (compVerts (deleteVerts G U) C).image Subtype.val
      1 ≤ (S ∩ unm).card + (M ∩ betweenEdges G S U).card := by
    intro C hC S
    rcases oddComp_has_unmatched_or_edge_to_U hM (Finset.mem_filter.mp hC).2 with
      ⟨v, hvS, hunc⟩ | ⟨e, heM, heB⟩
    · have : 0 < (S ∩ unm).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvS, by simp [unm, coveredVerts, hunc]⟩⟩
      omega
    · have : 0 < (M ∩ betweenEdges G S U).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨heM, heB⟩⟩
      omega
  have hsum_ge : odds.card ≤
      (∑ C ∈ odds, ((compVerts (deleteVerts G U) C).image Subtype.val ∩ unm).card) +
      (∑ C ∈ odds, (M ∩ betweenEdges G ((compVerts (deleteVerts G U) C).image Subtype.val) U).card) := by
    rw [← Finset.sum_add_distrib]
    calc odds.card = ∑ _C ∈ odds, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum hcomp_cnt
  have hdisj_S : ∀ C₁ ∈ odds, ∀ C₂ ∈ odds, C₁ ≠ C₂ →
      Disjoint ((compVerts (deleteVerts G U) C₁).image Subtype.val)
               ((compVerts (deleteVerts G U) C₂).image Subtype.val) := by
    intro C₁ _ C₂ _ hne
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp h2
    have hx : x₁ = x₂ := Subtype.ext heq.symm
    subst hx
    exact hne ((mem_compVerts.mp hx₁).symm.trans (mem_compVerts.mp hx₂))
  have hsum1 : ∑ C ∈ odds, ((compVerts (deleteVerts G U) C).image Subtype.val ∩ unm).card ≤
      unm.card := by
    rw [← Finset.card_biUnion (fun C₁ h1 C₂ h2 hne =>
      (hdisj_S C₁ h1 C₂ h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left)]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
  have hsum2 :
      ∑ C ∈ odds, (M ∩ betweenEdges G ((compVerts (deleteVerts G U) C).image Subtype.val) U).card ≤
      U.card := by
    have hdisj_E : ∀ C₁ ∈ odds, ∀ C₂ ∈ odds, C₁ ≠ C₂ →
        Disjoint (M ∩ betweenEdges G ((compVerts (deleteVerts G U) C₁).image Subtype.val) U)
                 (M ∩ betweenEdges G ((compVerts (deleteVerts G U) C₂).image Subtype.val) U) := by
      intro C₁ h1 C₂ h2 hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨_, u₁, hu₁, w₁, hw₁, rfl⟩ := mem_betweenEdges.mp (Finset.mem_inter.mp he1).2
      obtain ⟨_, u₂, hu₂, w₂, hw₂, heq⟩ := mem_betweenEdges.mp (Finset.mem_inter.mp he2).2
      have hu1_nU : u₁ ∉ U := by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu₁; exact x.2
      have hu2_nU : u₂ ∉ U := by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu₂; exact x.2
      rcases Sym2.eq_iff.mp heq with ⟨hu, _⟩ | ⟨hu, _⟩
      · exact Finset.disjoint_left.mp (hdisj_S C₁ h1 C₂ h2 hne) hu₁ (hu ▸ hu₂)
      · exact hu1_nU (hu ▸ hw₂)
    rw [← Finset.card_biUnion hdisj_E]
    let E := odds.biUnion fun C =>
      M ∩ betweenEdges G ((compVerts (deleteVerts G U) C).image Subtype.val) U
    have hE_sub : E ⊆ M := Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left
    have hE_le : E.card ≤ ∑ u ∈ U, (M.filter (fun e => u ∈ e)).card := by
      calc E.card
          = ∑ e ∈ E, 1 := by simp
        _ ≤ ∑ e ∈ E, (U.filter (fun u => u ∈ e)).card := Finset.sum_le_sum fun e he => by
            obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
            obtain ⟨_, _, _, w, hwU, rfl⟩ := mem_betweenEdges.mp (Finset.mem_inter.mp heC).2
            exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwU, Sym2.mem_mk_right _ w⟩⟩
        _ = ∑ e ∈ E, ∑ u ∈ U, if u ∈ e then 1 else 0 := Finset.sum_congr rfl fun e _ => by simp
        _ = ∑ u ∈ U, ∑ e ∈ E, if u ∈ e then 1 else 0 := Finset.sum_comm
        _ ≤ ∑ u ∈ U, ∑ e ∈ M, if u ∈ e then 1 else 0 :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset hE_sub
        _ = ∑ u ∈ U, (M.filter (fun e => u ∈ e)).card := Finset.sum_congr rfl fun u _ => by simp
    calc E.card ≤ ∑ u ∈ U, (M.filter (fun e => u ∈ e)).card := hE_le
      _ ≤ ∑ _u ∈ U, 1 := Finset.sum_le_sum fun u _ => hM.2 u
      _ = U.card := by simp
  have hunm_card : unm.card = Fintype.card V - 2 * M.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hM.card_coveredVerts]
  have hle_V := hM.two_mul_card_le
  change 2 * M.card + odds.card ≤ Fintype.card V + U.card
  omega

/-- Tutte–Berge weak duality in subtraction form. -/
theorem tutte_berge_weak_sub (G : SimpleGraph V) (M : Finset (Sym2 V)) (U : Finset V)
    (hM : IsMatching G M) :
    2 * M.card ≤ Fintype.card V + U.card - oddComponents (deleteVerts G U) := by
  have h := tutte_berge_weak G M U hM
  omega

/-- Helper: pair up all elements of a finite set of even cardinality inside a clique. -/
private lemma exists_clique_matching_even {G : SimpleGraph V} {S : Finset V}
    (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) (heven : Even S.card) :
    ∃ M : Finset (Sym2 V), IsMatching G M ∧
      (∀ e ∈ M, ∀ w ∈ e, w ∈ S) ∧ (∀ v ∈ S, IsCovered M v) ∧
      (∀ v, IsCovered M v → v ∈ S) := by
  induction hn : S.card / 2 generalizing S with
  | zero =>
    have hcard0 : S.card = 0 := by obtain ⟨k, hk⟩ := heven; omega
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard0
    subst hS0
    exact ⟨∅, IsMatching.empty G, by simp, by simp, fun _ ⟨e, he, _⟩ => by simp at he⟩
  | succ k ih =>
    have hcard_ge : 2 ≤ S.card := by obtain ⟨m, hm⟩ := heven; omega
    obtain ⟨u, huS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨v, hvS'⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem huS]; omega : 0 < (S.erase u).card)
    have hne : u ≠ v := (Finset.mem_erase.mp hvS').1.symm
    have hvS : v ∈ S := (Finset.mem_erase.mp hvS').2
    let S' := (S.erase u).erase v
    have hS'_card : S'.card = S.card - 2 := by
      rw [Finset.card_erase_of_mem hvS', Finset.card_erase_of_mem huS]; omega
    have hS'_even : Even S'.card := by obtain ⟨m, hm⟩ := heven; exact ⟨m - 1, by omega⟩
    have hS'_sub : S' ⊆ S := (Finset.erase_subset v _).trans (Finset.erase_subset u S)
    obtain ⟨M', hM', hM'in, hM'cov, hM'only⟩ :=
      ih (fun a ha b hb => hclique a (hS'_sub ha) b (hS'_sub hb)) hS'_even (by omega)
    have hu_unc : ¬IsCovered M' u := fun h => by
      have := hM'only u h; simp [S'] at this
    have hv_unc : ¬IsCovered M' v := fun h => by
      have := hM'only v h; simp [S'] at this
    refine ⟨insert s(u, v) M', hM'.insert_edge (hclique u huS v hvS hne) hu_unc hv_unc,
      ?_, ?_, ?_⟩
    · intro e he w hw
      rcases Finset.mem_insert.mp he with rfl | he'
      · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      · exact hS'_sub (hM'in e he' w hw)
    · intro w hw
      by_cases hwu : w = u
      · exact ⟨s(u, v), Finset.mem_insert_self _ _, by simp [hwu]⟩
      · by_cases hwv : w = v
        · exact ⟨s(u, v), Finset.mem_insert_self _ _, by simp [hwv]⟩
        · obtain ⟨e, he, hwe⟩ := hM'cov w (by simp [S', hw, hwu, hwv])
          exact ⟨e, Finset.mem_insert_of_mem he, hwe⟩
    · intro w ⟨e, he, hwe⟩
      rcases Finset.mem_insert.mp he with rfl | he'
      · rcases Sym2.mem_iff.mp hwe with rfl | rfl <;> assumption
      · exact hS'_sub (hM'only w ⟨e, he', hwe⟩)

/-- Helper: in a connected non-clique graph, there exist vertices `a, b, c` with `a ≠ c`,
`G.Adj a b`, `G.Adj b c`, and `¬G.Adj a c`. -/
private lemma exists_induced_P3_of_not_clique {G : SimpleGraph V} (hconn : G.Connected)
    (hnot : ∃ x y : V, x ≠ y ∧ ¬G.Adj x y) :
    ∃ a b c : V, a ≠ c ∧ G.Adj a b ∧ G.Adj b c ∧ ¬G.Adj a c := by
  have hex : ∃ n : ℕ, ∃ x y : V, x ≠ y ∧ ¬G.Adj x y ∧
      ∃ p : G.Walk x y, p.length = n := by
    obtain ⟨x, y, hne, hna⟩ := hnot
    obtain ⟨p⟩ := hconn x y
    exact ⟨p.length, x, y, hne, hna, p, rfl⟩
  let n := Nat.find hex
  obtain ⟨x, y, hne, hna, p, hplen⟩ := Nat.find_spec hex
  have hmin : ∀ m < n, ∀ u v : V, u ≠ v → ¬G.Adj u v → ∀ q : G.Walk u v, q.length ≠ m := by
    intro m hm u v huv hnuv q hq
    exact Nat.find_min hex hm ⟨u, v, huv, hnuv, q, hq⟩
  cases p with
  | nil => exact False.elim (hne rfl)
  | @cons _ b _ hab p1 =>
    cases p1 with
    | nil => exact False.elim (hna hab)
    | @cons _ c _ hbc p2 =>
      refine ⟨x, b, c, ?_, hab, hbc, ?_⟩
      · intro heq; subst heq
        have hlen_lt : p2.length < n := by simp only [SimpleGraph.Walk.length_cons] at hplen; omega
        exact hmin p2.length hlen_lt x y hne hna p2 rfl
      · intro hac
        have hlen_lt : (SimpleGraph.Walk.cons hac p2).length < n := by
          simp only [SimpleGraph.Walk.length_cons] at hplen ⊢; omega
        exact hmin _ hlen_lt x y hne hna (SimpleGraph.Walk.cons hac p2) rfl

/-- Helper: adding a single non-edge `s(u, v)` to `G`. -/
private def addEdgeGraph (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

omit [Fintype V] [DecidableEq V] in
private lemma le_addEdgeGraph (G : SimpleGraph V) (u v : V) : G ≤ addEdgeGraph G u v :=
  le_sup_left

omit [Fintype V] [DecidableEq V] in
private lemma addEdgeGraph_adj_iff (G : SimpleGraph V) {u v x y : V} (huv : u ≠ v) :
    (addEdgeGraph G u v).Adj x y ↔ G.Adj x y ∨ s(x, y) = s(u, v) := by
  simp only [addEdgeGraph, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
  constructor
  · rintro (h | ⟨he, _⟩)
    · exact Or.inl h
    · exact Or.inr he
  · rintro (h | he)
    · exact Or.inl h
    · refine Or.inr ⟨he, fun hxy => huv ?_⟩
      subst hxy
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- **Tutte's 1-Factor Theorem (1947)** via Lovász's (1975) proof:
A finite simple graph `G` has a perfect matching if and only if for every `U ⊆ V`,
`oddComponents (deleteVerts G U) ≤ U.card`. -/
theorem hasPerfectMatching_iff_tutte (G : SimpleGraph V) :
    HasPerfectMatching G ↔ ∀ U : Finset V, oddComponents (deleteVerts G U) ≤ U.card := by
  constructor
  · rintro ⟨M, hM⟩ U
    have hw := tutte_berge_weak G M U hM.1
    have heq := (isPerfectMatching_iff_two_mul_card_eq.mp hM).2
    omega
  · intro htutte
    -- Induct on the number of missing edges `Fintype.card (Sym2 V) - G.edgeFinset.card`.
    suffices hmain : ∀ k : ℕ, ∀ H : SimpleGraph V,
        (∀ U : Finset V, oddComponents (deleteVerts H U) ≤ U.card) →
        (⊤ : SimpleGraph V).edgeFinset.card - H.edgeFinset.card = k →
        HasPerfectMatching H from hmain _ G htutte rfl
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro H hH hk
      by_cases hPM : HasPerfectMatching H
      · exact hPM
      · exfalso
        have hadd_PM : ∀ u v : V, u ≠ v → ¬H.Adj u v →
            ∃ M : Finset (Sym2 V), IsPerfectMatching (addEdgeGraph H u v) M ∧ s(u, v) ∈ M := by
          intro u v huv hna
          let H' := addEdgeGraph H u v
          have hle : H ≤ H' := le_addEdgeGraph H u v
          have hH'_tutte : ∀ U : Finset V, oddComponents (deleteVerts H' U) ≤ U.card := fun U =>
            (oddComponents_anti (G₁ := deleteVerts H U) (G₂ := deleteVerts H' U)
              (fun _ _ h => hle h)).trans (hH U)
          have hsub : H.edgeFinset ⊂ H'.edgeFinset := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun e he => by
              rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hle he, fun heq => ?_⟩
            have hmem : s(u, v) ∈ H'.edgeFinset := by
              rw [SimpleGraph.mem_edgeFinset]
              exact (addEdgeGraph_adj_iff H huv).mpr (Or.inr rfl)
            have hmemH : s(u, v) ∈ H.edgeFinset := heq ▸ hmem
            exact hna (by simpa [SimpleGraph.mem_edgeFinset] using hmemH)
          have htop : H'.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := fun e he => by
            rw [SimpleGraph.mem_edgeFinset] at he ⊢
            exact SimpleGraph.edgeSet_mono (le_top : H' ≤ ⊤) he
          have hlt_k : (⊤ : SimpleGraph V).edgeFinset.card - H'.edgeFinset.card < k := by
            have := Finset.card_lt_card hsub
            have := Finset.card_le_card htop
            omega
          obtain ⟨M, hM⟩ := ih _ hlt_k H' hH'_tutte rfl
          refine ⟨M, hM, ?_⟩
          by_contra hnot
          apply hPM
          refine ⟨M, ⟨fun e he => ?_, hM.1.2⟩, hM.2⟩
          have he' := hM.1.1 he
          induction e using Sym2.ind with
          | h x y =>
            have hadj := (addEdgeGraph_adj_iff H huv).mp (by simpa [SimpleGraph.mem_edgeFinset] using he')
            rcases hadj with h1 | h2
            · simpa [SimpleGraph.mem_edgeFinset] using h1
            · exact False.elim (hnot (h2 ▸ he))
        -- Set of universal vertices `S`.
        let S : Finset V := Finset.univ.filter (fun v => ∀ w : V, w ≠ v → H.Adj v w)
        have heven_V : Even (Fintype.card V) := by
          have h0 := hH ∅
          have hcard0 : oddComponents (deleteVerts H ∅) = 0 := by simpa using h0
          have := oddComponents_eq_zero_of_even_card hcard0
          rwa [card_vertDel, Finset.card_empty, Nat.sub_zero] at this
        -- Check whether every component of `H - S` is a clique.
        by_cases hcliques : ∀ C : (deleteVerts H S).ConnectedComponent,
            ∀ x ∈ compVerts (deleteVerts H S) C,
            ∀ y ∈ compVerts (deleteVerts H S) C, x ≠ y → (deleteVerts H S).Adj x y
        · -- Case 1: every component of `H - S` is a clique → construct a perfect matching directly!
          let odds := Finset.univ.filter (fun C : (deleteVerts H S).ConnectedComponent =>
            Odd (compVerts (deleteVerts H S) C).card)
          have hodds_le : odds.card ≤ S.card := hH S
          -- Pick one representative vertex in each odd component.
          let rep : (deleteVerts H S).ConnectedComponent → V := fun C =>
            (compVerts_nonempty (deleteVerts H S) C).choose.1
          have hrep_in : ∀ C, (compVerts_nonempty (deleteVerts H S) C).choose ∈
              compVerts (deleteVerts H S) C :=
            fun C => (compVerts_nonempty (deleteVerts H S) C).choose_spec
          have hrep_notS : ∀ C, rep C ∉ S := fun C =>
            (compVerts_nonempty (deleteVerts H S) C).choose.2
          have hrep_inj : Set.InjOn rep (odds : Set _) := by
            intro C₁ _ C₂ _ heq
            have hx : (compVerts_nonempty (deleteVerts H S) C₁).choose =
                      (compVerts_nonempty (deleteVerts H S) C₂).choose := Subtype.ext heq
            exact (mem_compVerts.mp (hrep_in C₁)).symm.trans
              (hx ▸ mem_compVerts.mp (hrep_in C₂))
          let reps : Finset V := odds.image rep
          have hreps_card : reps.card = odds.card := Finset.card_image_of_injOn hrep_inj
          -- Pick `odds.card` vertices in `S` and pair them bijectively with `reps`.
          obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq hodds_le
          let eS := S₁.equivFin.trans (Fin.castOrderIso hS₁_card).toEquiv
          let eR := odds.equivFin.trans (Fin.castOrderIso rfl).toEquiv
          have hMc_eq : ∃ M_cross : Finset (Sym2 V), IsMatching H M_cross ∧
              (∀ v, IsCovered M_cross v ↔ v ∈ reps ∪ S₁) := by
            let fR : Fin odds.card → V := fun i => rep (eR.symm i).1
            let fS : Fin odds.card → V := fun i => (eS.symm i).1
            let Mc : Finset (Sym2 V) := Finset.univ.image (fun i => s(fR i, fS i))
            have hfR_inj : Function.Injective fR := fun i j hij =>
              eR.symm.injective (Subtype.ext (hrep_inj (eR.symm i).2 (eR.symm j).2 hij))
            have hfS_inj : Function.Injective fS := fun i j hij =>
              eS.symm.injective (Subtype.ext hij)
            have hdisj_RS : Disjoint reps S₁ := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hv1
              exact hrep_notS C (hS₁_sub hv2)
            refine ⟨Mc, ⟨fun e he => ?_, fun v => ?_⟩, fun v => ?_⟩
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
              have hvS : fS i ∈ S := hS₁_sub (eS.symm i).2
              have hne : fR i ≠ fS i := fun h => hrep_notS _ (h ▸ hvS)
              have hadj : H.Adj (fS i) (fR i) := (Finset.mem_filter.mp hvS).2 (fR i) hne
              simpa [SimpleGraph.mem_edgeFinset] using hadj.symm
            · refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
              obtain ⟨he₁Mc, hv₁⟩ := Finset.mem_filter.mp he₁
              obtain ⟨he₂Mc, hv₂⟩ := Finset.mem_filter.mp he₂
              obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp he₁Mc
              obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp he₂Mc
              rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hv₂ with h | h
              · have := hfR_inj h; subst this; rfl
              · exact False.elim (Finset.disjoint_left.mp hdisj_RS
                  (Finset.mem_image.mpr ⟨_, (eR.symm i₁).2, rfl⟩)
                  (show fR i₁ ∈ S₁ by rw [h]; exact (eS.symm i₂).2))
              · exact False.elim (Finset.disjoint_left.mp hdisj_RS
                  (Finset.mem_image.mpr ⟨_, (eR.symm i₂).2, h.symm⟩) (eS.symm i₁).2)
              · have := hfS_inj h; subst this; rfl
            · constructor
              · rintro ⟨e, he, hve⟩
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
                rcases Sym2.mem_iff.mp hve with rfl | rfl
                · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, (eR.symm i).2, rfl⟩)
                · exact Finset.mem_union_right _ (eS.symm i).2
              · intro hv
                rcases Finset.mem_union.mp hv with hvR | hvS
                · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hvR
                  refine ⟨s(fR (eR ⟨C, hC⟩), fS (eR ⟨C, hC⟩)),
                    Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
                  simp [fR]
                · refine ⟨s(fR (eS ⟨v, hvS⟩), fS (eS ⟨v, hvS⟩)),
                    Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
                  simp [fS]
          obtain ⟨Mc, hMc, hMc_cov⟩ := hMc_eq
          -- Match inside each component `C` (excluding `rep C` when `C` is odd).
          let remC : (deleteVerts H S).ConnectedComponent → Finset V := fun C =>
            let SC := (compVerts (deleteVerts H S) C).image Subtype.val
            if Odd (compVerts (deleteVerts H S) C).card then SC.erase (rep C) else SC
          have hremC_even : ∀ C, Even (remC C).card := fun C => by
            dsimp only [remC]
            have hcard : ((compVerts (deleteVerts H S) C).image Subtype.val).card =
                (compVerts (deleteVerts H S) C).card :=
              Finset.card_image_of_injective _ Subtype.val_injective
            by_cases ho : Odd (compVerts (deleteVerts H S) C).card
            · simp only [ho, ↓reduceIte]; rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨_, hrep_in C, rfl⟩), hcard]
              obtain ⟨m, hm⟩ := ho; exact ⟨m, by omega⟩
            · simp only [ho, ↓reduceIte, hcard]; exact Nat.not_odd_iff_even.mp ho
          have hremC_clique : ∀ C, ∀ u ∈ remC C, ∀ v ∈ remC C, u ≠ v → H.Adj u v := by
            intro C u hu v hv hne
            have hsub : remC C ⊆ (compVerts (deleteVerts H S) C).image Subtype.val := by
              dsimp only [remC]; split_ifs
              · exact Finset.erase_subset _ _
              · exact Finset.Subset.refl _
            obtain ⟨xu, hxu, rfl⟩ := Finset.mem_image.mp (hsub hu)
            obtain ⟨xv, hxv, rfl⟩ := Finset.mem_image.mp (hsub hv)
            exact hcliques C xu hxu xv hxv (fun h => hne (congrArg Subtype.val h))
          have hmatchC : ∀ C, ∃ MC : Finset (Sym2 V), IsMatching H MC ∧
              (∀ v, IsCovered MC v ↔ v ∈ remC C) := fun C => by
            obtain ⟨MC, hMC, _, hcov, honly⟩ := exists_clique_matching_even (hremC_clique C) (hremC_even C)
            exact ⟨MC, hMC, fun v => ⟨honly v, hcov v⟩⟩
          choose MC hMC hMC_cov using hmatchC
          -- Match remaining vertices `S \ S₁` inside the clique `S`.
          let S₂ := S \ S₁
          have hS₂_even : Even S₂.card := by
            have hS₂_card : S₂.card = S.card - odds.card := by
              rw [Finset.card_sdiff_of_subset hS₁_sub, hS₁_card]
            have hmod := oddComponents_deleteVerts_mod_two H S
            have hev_mod := Nat.even_iff.mp heven_V
            rw [Nat.even_iff]
            have hle_odds : odds.card ≤ S.card := hodds_le
            have hodds_def : odds.card = oddComponents (deleteVerts H S) := rfl
            omega
          obtain ⟨MS, hMS, _, hMS_cov, hMS_only⟩ := exists_clique_matching_even
            (S := S₂)
            (fun u hu v hv hne => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2 v hne.symm)
            hS₂_even
          -- Combine disjoint matchings `Mc`, `MS`, and all `MC C`!
          have hdisj_all : ∀ v : V,
              (IsCovered Mc v → ¬IsCovered MS v ∧ ∀ C, ¬IsCovered (MC C) v) ∧
              (IsCovered MS v → ∀ C, ¬IsCovered (MC C) v) ∧
              (∀ C₁ C₂, C₁ ≠ C₂ → IsCovered (MC C₁) v → ¬IsCovered (MC C₂) v) := by
            intro v
            have hrem_notS : ∀ C, v ∈ remC C → v ∉ S := by
              intro C hv
              have hsub : remC C ⊆ (compVerts (deleteVerts H S) C).image Subtype.val := by
                dsimp only [remC]; split_ifs
                · exact Finset.erase_subset _ _
                · exact Finset.Subset.refl _
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hsub hv); exact x.2
            have hrem_disj : ∀ C₁ C₂, C₁ ≠ C₂ → v ∈ remC C₁ → v ∉ remC C₂ := by
              intro C₁ C₂ hne h1 h2
              have hsub : ∀ C, remC C ⊆ (compVerts (deleteVerts H S) C).image Subtype.val := by
                intro C; dsimp only [remC]; split_ifs
                · exact Finset.erase_subset _ _
                · exact Finset.Subset.refl _
              obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (hsub C₁ h1)
              obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp (hsub C₂ h2)
              have hx : x₁ = x₂ := Subtype.ext heq.symm; subst hx
              exact hne ((mem_compVerts.mp hx₁).symm.trans (mem_compVerts.mp hx₂))
            refine ⟨fun h1 => ⟨fun h2 => ?_, fun C h2 => ?_⟩, fun h1 C h2 => ?_,
                    fun C₁ C₂ hne h1 h2 => hrem_disj C₁ C₂ hne ((hMC_cov C₁ v).mp h1) ((hMC_cov C₂ v).mp h2)⟩
            · rcases Finset.mem_union.mp ((hMc_cov v).mp h1) with hR | hS1
              · obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hR
                exact hrep_notS C (Finset.mem_sdiff.mp (hMS_only _ h2)).1
              · exact (Finset.mem_sdiff.mp (hMS_only v h2)).2 hS1
            · have hvrem := (hMC_cov C v).mp h2
              rcases Finset.mem_union.mp ((hMc_cov v).mp h1) with hR | hS1
              · obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hR
                by_cases hCC : C = C'
                · subst hCC
                  have hodd := (Finset.mem_filter.mp hC').2
                  simp [remC, hodd] at hvrem
                · exact hrem_disj C C' hCC hvrem (by
                    have : False := by
                      -- `rep C'` belongs to component `C'`, not `C`.
                      have hsub : remC C ⊆ (compVerts (deleteVerts H S) C).image Subtype.val := by
                        dsimp only [remC]; split_ifs
                        · exact Finset.erase_subset _ _
                        · exact Finset.Subset.refl _
                      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (hsub hvrem)
                      have hxe : x = (compVerts_nonempty (deleteVerts H S) C').choose := Subtype.ext heq
                      exact hCC ((mem_compVerts.mp hx).symm.trans (hxe ▸ mem_compVerts.mp (hrep_in C')))
                    exact this.elim)
              · exact hrem_notS C hvrem (hS₁_sub hS1)
            · exact hrem_notS C ((hMC_cov C v).mp h2) (Finset.mem_sdiff.mp (hMS_only v h1)).1
          let Mall : Finset (Sym2 V) := Mc ∪ MS ∪ Finset.univ.biUnion MC
          have hMall_sub : Mall ⊆ H.edgeFinset := by
            intro e he
            rcases Finset.mem_union.mp he with h1 | h3
            · rcases Finset.mem_union.mp h1 with hMc' | hMS'
              · exact hMc.1 hMc'
              · exact hMS.1 hMS'
            · obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp h3
              exact (hMC C).1 heC
          have hMall_deg : ∀ v : V, (Mall.filter (fun e => v ∈ e)).card ≤ 1 := by
            intro v
            refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
            obtain ⟨he₁M, hv₁⟩ := Finset.mem_filter.mp he₁
            obtain ⟨he₂M, hv₂⟩ := Finset.mem_filter.mp he₂
            have hdis := hdisj_all v
            have mem_cases : ∀ e ∈ Mall, v ∈ e →
                (e ∈ Mc) ∨ (e ∈ MS) ∨ (∃ C, e ∈ MC C) := fun e he hv => by
              rcases Finset.mem_union.mp he with h1 | h3
              · rcases Finset.mem_union.mp h1 with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
              · obtain ⟨C, _, h⟩ := Finset.mem_biUnion.mp h3; exact Or.inr (Or.inr ⟨C, h⟩)
            rcases mem_cases e₁ he₁M hv₁ with h1 | h1 | ⟨C₁, h1⟩ <;>
            rcases mem_cases e₂ he₂M hv₂ with h2 | h2 | ⟨C₂, h2⟩
            · exact hMc.edge_unique h1 h2 hv₁ hv₂
            · exact False.elim ((hdis.1 ⟨e₁, h1, hv₁⟩).1 ⟨e₂, h2, hv₂⟩)
            · exact False.elim ((hdis.1 ⟨e₁, h1, hv₁⟩).2 C₂ ⟨e₂, h2, hv₂⟩)
            · exact False.elim ((hdis.1 ⟨e₂, h2, hv₂⟩).1 ⟨e₁, h1, hv₁⟩)
            · exact hMS.edge_unique h1 h2 hv₁ hv₂
            · exact False.elim ((hdis.2.1 ⟨e₁, h1, hv₁⟩) C₂ ⟨e₂, h2, hv₂⟩)
            · exact False.elim ((hdis.1 ⟨e₂, h2, hv₂⟩).2 C₁ ⟨e₁, h1, hv₁⟩)
            · exact False.elim ((hdis.2.1 ⟨e₂, h2, hv₂⟩) C₁ ⟨e₁, h1, hv₁⟩)
            · by_cases hCC : C₁ = C₂
              · subst hCC; exact (hMC C₁).edge_unique h1 h2 hv₁ hv₂
              · exact False.elim (hdis.2.2 C₁ C₂ hCC ⟨e₁, h1, hv₁⟩ ⟨e₂, h2, hv₂⟩)
          have hMall_cov : ∀ v : V, IsCovered Mall v := by
            intro v
            by_cases hvS : v ∈ S
            · by_cases hvS1 : v ∈ S₁
              · obtain ⟨e, he, hve⟩ := (hMc_cov v).mpr (Finset.mem_union_right _ hvS1)
                exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ he), hve⟩
              · obtain ⟨e, he, hve⟩ := hMS_cov v (Finset.mem_sdiff.mpr ⟨hvS, hvS1⟩)
                exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_right _ he), hve⟩
            · let C := (deleteVerts H S).connectedComponentMk ⟨v, hvS⟩
              have hv_in : v ∈ (compVerts (deleteVerts H S) C).image Subtype.val :=
                Finset.mem_image.mpr ⟨⟨v, hvS⟩, by simp [C, compVerts], rfl⟩
              by_cases hrep : Odd (compVerts (deleteVerts H S) C).card ∧ v = rep C
              · obtain ⟨e, he, hve⟩ := (hMc_cov v).mpr (Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep.1⟩, hrep.2.symm⟩))
                exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ he), hve⟩
              · have hv_rem : v ∈ remC C := by
                  dsimp only [remC]
                  by_cases ho : Odd (compVerts (deleteVerts H S) C).card
                  · simp only [ho, ↓reduceIte]; exact Finset.mem_erase.mpr ⟨fun h => hrep ⟨ho, h⟩, hv_in⟩
                  · simp only [ho, ↓reduceIte]; exact hv_in
                obtain ⟨e, he, hve⟩ := (hMC_cov C v).mpr hv_rem
                exact ⟨e, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _, he⟩), hve⟩
          exact hPM ⟨Mall, ⟨hMall_sub, hMall_deg⟩, hMall_cov⟩
        · -- Case 2: some component `C` of `H - S` is not a clique → Lovász's (1975) P₃ trick!
          push Not at hcliques
          obtain ⟨C, x, hxC, y, hyC, hxy, hnxy⟩ := hcliques
          let HC := (deleteVerts H S).induce {z | z ∈ compVerts (deleteVerts H S) C}
          have hHC_conn : HC.Connected := by
            have hne_HC : Nonempty {z // z ∈ compVerts (deleteVerts H S) C} := ⟨⟨x, hxC⟩⟩
            have hpre : HC.Preconnected := fun u v => by
              have hr : (deleteVerts H S).Reachable u.1 v.1 :=
                SimpleGraph.ConnectedComponent.exact
                  ((mem_compVerts.mp u.2).trans (mem_compVerts.mp v.2).symm)
              obtain ⟨p⟩ := hr
              have hwalk_in : ∀ {a b : {v : V // v ∉ S}} (w : (deleteVerts H S).Walk a b)
                  (ha : a ∈ compVerts (deleteVerts H S) C),
                  ∃ w' : HC.Walk ⟨a, ha⟩ ⟨b, by
                    change b ∈ compVerts (deleteVerts H S) C
                    rw [mem_compVerts] at ha ⊢
                    exact (SimpleGraph.ConnectedComponent.sound w.reachable).symm.trans ha⟩,
                    True := by
                intro a b w ha
                induction w with
                | nil => exact ⟨SimpleGraph.Walk.nil, trivial⟩
                | @cons a b c hab w' ih =>
                  have hb : b ∈ compVerts (deleteVerts H S) C := by
                    rw [mem_compVerts] at ha ⊢; exact (adj_same_comp hab).symm.trans ha
                  have hstep : HC.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
                  exact ⟨SimpleGraph.Walk.cons hstep (ih hb).choose, trivial⟩
              exact ⟨(hwalk_in p u.2).choose⟩
            exact @SimpleGraph.Connected.mk _ _ hpre hne_HC
          obtain ⟨a₀, b₀, c₀, hac₀, hab₀, hbc₀, hnac₀⟩ := exists_induced_P3_of_not_clique hHC_conn
            ⟨⟨x, hxC⟩, ⟨y, hyC⟩, fun h => hxy (congrArg Subtype.val h), hnxy⟩
          let a := a₀.1.1; let b := b₀.1.1; let c := c₀.1.1
          have hac : a ≠ c := fun h => hac₀ (Subtype.ext (Subtype.ext h))
          have hab : H.Adj a b := hab₀
          have hbc : H.Adj b c := hbc₀
          have hnac : ¬H.Adj a c := hnac₀
          have hb_notS : b ∉ S := b₀.1.2
          have hex_d : ∃ d : V, d ≠ b ∧ ¬H.Adj b d := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hb_notS
            obtain ⟨d, hdb, hnbd⟩ := hb_notS
            exact ⟨d, hdb, hnbd⟩
          obtain ⟨d, hdb, hnbd⟩ := hex_d
          have hda : d ≠ a := fun h => hnbd (h ▸ hab.symm)
          have hdc : d ≠ c := fun h => hnbd (h ▸ hbc)
          have hba : b ≠ a := hab.ne.symm
          have hbc_ne : b ≠ c := hbc.ne
          obtain ⟨M₁, hM₁, hacM₁⟩ := hadd_PM a c hac hnac
          obtain ⟨M₂, hM₂, hbdM₂⟩ := hadd_PM b d hdb.symm hnbd
          have hM₁_sub_H : ∀ e ∈ M₁, e ≠ s(a, c) → e ∈ H.edgeFinset := fun e he hne => by
            induction e using Sym2.ind with
            | h u v =>
              have := (addEdgeGraph_adj_iff H hac).mp (by simpa [SimpleGraph.mem_edgeFinset] using hM₁.1.1 he)
              rcases this with h1 | h2
              · simpa [SimpleGraph.mem_edgeFinset] using h1
              · exact False.elim (hne h2)
          have hM₂_sub_H : ∀ e ∈ M₂, e ≠ s(b, d) → e ∈ H.edgeFinset := fun e he hne => by
            induction e using Sym2.ind with
            | h u v =>
              have := (addEdgeGraph_adj_iff H hdb.symm).mp (by simpa [SimpleGraph.mem_edgeFinset] using hM₂.1.1 he)
              rcases this with h1 | h2
              · simpa [SimpleGraph.mem_edgeFinset] using h1
              · exact False.elim (hne h2)
          -- Apply `greedyAltPath` on `M₁ \ M₂`, `M₂ \ M₁` starting at `d` with stop set `{a, b, c}`!
          have h1s := hM₁.1.subset (Finset.sdiff_subset (s := M₁) (t := M₂))
          let M₂' := (M₂.erase s(b, d)) \ M₁
          have h2s' := hM₂.1.subset (show M₂' ⊆ M₂ from Finset.sdiff_subset.trans (Finset.erase_subset _ _))
          have hdisj' : Disjoint (M₁ \ M₂) M₂' := by
            rw [Finset.disjoint_left]; intro e h1 h2
            exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
          have hunc_d' : ¬IsCovered M₂' d := fun ⟨e, he, hde⟩ => by
            have he' := Finset.mem_erase.mp (Finset.mem_sdiff.mp he).1
            exact he'.1 (hM₂.1.edge_unique he'.2 hbdM₂ hde (Sym2.mem_mk_right b d))
          obtain ⟨p, hnd, hhead, halt, hdl, endv, hlast, hstop⟩ := exists_greedy_altPath
            h1s.2 h2s'.2 (fun _ he => h1s.not_diag he) (fun _ he => h2s'.not_diag he)
            hdisj' {a, b, c} d hunc_d'
          have hne : p ≠ [] := by intro h; simp [h] at hhead
          have hlen_pos : 0 < p.length := List.length_pos_of_ne_nil hne
          have hbd_not_M₁ : s(b, d) ∉ M₁ := fun h => by
            have := hM₁_sub_H s(b, d) h (fun heq => by
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hba h1
              · exact hbc_ne h1)
            exact hnbd (by simpa [SimpleGraph.mem_edgeFinset] using this)
          have hcov_d_M1s : IsCovered (M₁ \ M₂) d := by
            obtain ⟨e, he1, hde⟩ := hM₁.2 d
            exact ⟨e, Finset.mem_sdiff.mpr ⟨he1, fun he2 => by
              have heq := hM₂.1.edge_unique he2 hbdM₂ hde (Sym2.mem_mk_right b d)
              exact hbd_not_M₁ (heq ▸ he1)⟩, hde⟩
          have hlen_ge2 : 2 ≤ p.length := by
            by_contra hlt2
            have hlen1 : p.length = 1 := by omega
            have heq : endv = d := by
              cases p with
              | nil => contradiction
              | cons u us =>
                cases us with
                | nil => simp at hhead hlast; exact hlast.symm.trans hhead
                | cons _ _ => simp at hlen1
            subst heq
            rcases hstop with hT | ⟨_, hunc1⟩ | ⟨hodd, _⟩
            · simp [hda, hdb, hdc] at hT
            · exact hunc1 hcov_d_M1s
            · obtain ⟨m, hm⟩ := hodd; omega
          have hE_not_bd : s(b, d) ∉ listEdges p := fun hmem => by
            have h1 := altPair_listEdges_subset_union halt s(b, d) hmem
            rcases Finset.mem_union.mp h1 with h | h
            · exact hbd_not_M₁ (Finset.mem_sdiff.mp h).1
            · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
          have hE_not_ac : s(a, c) ∉ listEdges p := fun hmem => by
            obtain ⟨i, hi, heq⟩ := mem_listEdges_iff_adj_idx.mp hmem
            have hdrop : ∀ j (hj : j < p.length - 1), p[j]'(by omega) ∉ ({a, b, c} : Finset V) :=
              fun j hj => hdl _ (by
                rw [List.mem_iff_getElem]
                exact ⟨j, by rw [List.length_dropLast]; omega, by simp⟩)
            have hi_mem := hdrop i (by omega)
            rcases Sym2.eq_iff.mp heq.symm with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hi_mem (by simp [h1])
            · exact hi_mem (by simp [h1])
          have hE_in_H : ∀ e ∈ listEdges p, e ∈ H.edgeFinset := fun e he => by
            have h1 := altPair_listEdges_subset_union halt e he
            rcases Finset.mem_union.mp h1 with h | h
            · exact hM₁_sub_H e (Finset.mem_sdiff.mp h).1 (fun eq => hE_not_ac (eq ▸ he))
            · exact hM₂_sub_H e (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2
                (fun eq => hE_not_bd (eq ▸ he))
          have hchain_H : p.IsChain H.Adj := isChain_of_listEdges_subset hE_in_H
          -- Show `p` cannot stop outside `{a, b, c}`!
          have hend_T : endv ∈ ({a, b, c} : Finset V) := by
            by_contra hnotT
            rcases hstop with hT | ⟨hev, hunc1⟩ | ⟨hodd, hunc2⟩
            · exact hnotT hT
            · obtain ⟨e, he1, hev'⟩ := hM₁.2 endv
              by_cases he2 : e ∈ M₂
              · have hprev := halt (p.length - 2) (by omega)
                have hodd_i : Odd (p.length - 2) := by obtain ⟨m, hm⟩ := hev; exact ⟨m - 1, by omega⟩
                have hlast_eq : p[p.length - 1]'(by omega) = endv := by
                  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hlast
                  subst hl; simp [List.getElem_append_right]
                have hprev' : s(p[p.length - 2]'(by omega), endv) ∈ M₂' := by
                  simp only [hodd_i, decide_true, Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hprev
                  rwa [show p[p.length - 2 + 1]'(by omega) = endv from by
                    simp only [show p.length - 2 + 1 = p.length - 1 by omega]; exact hlast_eq] at hprev
                have hprev_M2 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hprev').1).2
                have heq := hM₂.1.edge_unique he2 hprev_M2 hev' (Sym2.mem_mk_right _ endv)
                exact (Finset.mem_sdiff.mp hprev').2 (heq ▸ he1)
              · exact hunc1 ⟨e, Finset.mem_sdiff.mpr ⟨he1, he2⟩, hev'⟩
            · obtain ⟨e, he2, hev'⟩ := hM₂.2 endv
              have hne_bd : e ≠ s(b, d) := fun eq => by
                rw [eq, Sym2.mem_iff] at hev'
                rcases hev' with hb_eq | hd_eq
                · exact hnotT (by simp [hb_eq])
                · have h0 : p[0]'(by omega) = d := by
                    cases p with | nil => contradiction | cons u us => simpa using hhead
                  have hl : p[p.length - 1]'(by omega) = d := by
                    rw [← hd_eq]; obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hlast
                    subst hl; simp [List.getElem_append_right]
                  have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨0, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩) (by dsimp only; rw [h0, hl])
                  simp only [Fin.mk.injEq] at this; omega
              by_cases he1 : e ∈ M₁
              · have hprev := halt (p.length - 2) (by omega)
                have hnot_odd : ¬Odd (p.length - 2) := by
                  obtain ⟨m, hm⟩ := hodd; intro ⟨r, hr⟩; omega
                have hlast_eq : p[p.length - 1]'(by omega) = endv := by
                  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hlast
                  subst hl; simp [List.getElem_append_right]
                have hprev' : s(p[p.length - 2]'(by omega), endv) ∈ M₁ \ M₂ := by
                  simp only [hnot_odd, decide_false, Bool.xor_false, ↓reduceIte] at hprev
                  rwa [show p[p.length - 2 + 1]'(by omega) = endv from by
                    simp only [show p.length - 2 + 1 = p.length - 1 by omega]; exact hlast_eq] at hprev
                have hprev_M1 := (Finset.mem_sdiff.mp hprev').1
                have heq := hM₁.1.edge_unique he1 hprev_M1 hev' (Sym2.mem_mk_right _ endv)
                exact (Finset.mem_sdiff.mp hprev').2 (heq ▸ he2)
              · exact hunc2 ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne_bd, he2⟩, he1⟩, hev'⟩
          -- Build `M₀ := M₂.erase s(b, d)`, a matching of `H` missing only `{b, d}`!
          let M₀ : Finset (Sym2 V) := M₂.erase s(b, d)
          have hM₀ : IsMatching H M₀ :=
            ⟨fun e he => hM₂_sub_H e (Finset.mem_erase.mp he).2 (Finset.mem_erase.mp he).1,
             fun v => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans (hM₂.1.2 v)⟩
          have hM₀_card : 2 * M₀.card + 2 = Fintype.card V := by
            have := (isPerfectMatching_iff_two_mul_card_eq.mp hM₂).2
            rw [Finset.card_erase_of_mem hbdM₂]
            have := Finset.card_pos.mpr ⟨_, hbdM₂⟩; omega
          have hM₀_unc_d : ¬IsCovered M₀ d := fun ⟨e, he, hde⟩ =>
            (Finset.mem_erase.mp he).1 (hM₂.1.edge_unique (Finset.mem_erase.mp he).2 hbdM₂ hde (Sym2.mem_mk_right b d))
          have hM₀_unc_b : ¬IsCovered M₀ b := fun ⟨e, he, hbe⟩ =>
            (Finset.mem_erase.mp he).1 (hM₂.1.edge_unique (Finset.mem_erase.mp he).2 hbdM₂ hbe (Sym2.mem_mk_left b d))
          have halt_M₀ : IsAlternatingEdges M₀ false (listEdges p) := by
            rw [isAlternatingEdges_iff_idx]
            intro i hi
            rw [listEdges_length] at hi
            have hget : (listEdges p)[i] = s(p[i], p[i + 1]) := by simp [listEdges]
            rw [hget]
            have h1 := halt i (by omega)
            by_cases ho : Odd i
            · simp only [ho, decide_true, Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              exact (Finset.mem_sdiff.mp h1).1
            · simp only [ho, decide_false, Bool.xor_false, ↓reduceIte] at h1 ⊢
              intro hm0
              exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_erase.mp hm0).2
          have hlast_eq : p[p.length - 1]'(by omega) = endv := by
            obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hlast
            subst hl; simp [List.getElem_append_right]
          have hprev_edge := halt (p.length - 2) (by omega)
          have hstep : p.length - 2 + 1 = p.length - 1 := by omega
          simp only [Finset.mem_insert, Finset.mem_singleton] at hend_T
          rcases hend_T with rfl | rfl | rfl
          · -- `endv = a`: parity MUST be even (else last edge in `M₁` is `s(a, c)`, so `c` was earlier!).
            have hev : Even (p.length - 1) := by
              by_contra hno
              have hlo : Odd (p.length - 1) := Nat.not_even_iff_odd.mp hno
              have hnot_odd : ¬Odd (p.length - 2) := by obtain ⟨m, hm⟩ := hlo; intro ⟨r, hr⟩; omega
              have hM1s : s(p[p.length - 2]'(by omega), a) ∈ M₁ \ M₂ := by
                have h1 := hprev_edge
                simp only [hnot_odd, decide_false, Bool.xor_false, ↓reduceIte] at h1
                rwa [show p[p.length - 2 + 1]'(by omega) = a from by
                  simp only [hstep]; exact hlast_eq] at h1
              have heq := hM₁.1.edge_unique (Finset.mem_sdiff.mp hM1s).1 hacM₁
                (Sym2.mem_mk_right _ a) (Sym2.mem_mk_left a c)
              have hc_prev : p[p.length - 2]'(by omega) = c := by
                rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
                · exact False.elim (hac h)
                · exact h
              exact hdl c (List.mem_iff_getElem.mpr ⟨p.length - 2, by rw [List.length_dropLast]; omega, by simp [hc_prev]⟩) (by simp)
            -- Flip `M₀` along `p` (even path `d -> a`), then insert `s(a, b)`!
            have hE_even : Even (listEdges p).length := by rw [listEdges_length]; exact hev
            have ⟨hM₀', hM₀'_card⟩ := altFlip_isMatching hM₀ hnd hchain_H hne halt_M₀
              (fun u hu => Or.inr ((Option.some.inj (hu.symm.trans hhead)) ▸ hM₀_unc_d))
              (fun _ _ => Or.inl (by simp [Nat.not_odd_iff_even.mpr hE_even]))
            have hb_not_p : b ∉ p := fun hb_in => by
              obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.mp hb_in
              by_cases hj_last : j = p.length - 1
              · subst hj_last; exact hba (hjb.symm.trans hlast_eq)
              · exact hdl b (List.mem_iff_getElem.mpr ⟨j, by rw [List.length_dropLast]; omega, by simp [hjb]⟩) (by simp)
            have hdeg_a : (((symmDiff M₀ (listEdges p).toFinset).filter (fun e => a ∈ e)).card : ℤ) =
                ((M₀.filter (fun e => a ∈ e)).card : ℤ) - 1 := by
              have := symmDiff_listEdges_deg_int hnd hne halt_M₀
                (fun e he => by
                  induction e using Sym2.ind with | h u v =>
                  rw [Sym2.mk_isDiag_iff]; exact sym2_mem_edgeFinset_ne (hE_in_H _ he)) a
              have hha : p.head? ≠ some a := fun h => hda (Option.some.inj (hhead.symm.trans h))
              simp [hlen_ge2, hha, hlast, Nat.not_odd_iff_even.mpr hE_even] at this
              omega
            have hdeg_b : (((symmDiff M₀ (listEdges p).toFinset).filter (fun e => b ∈ e)).card : ℤ) = 0 := by
              have := symmDiff_listEdges_deg_int hnd hne halt_M₀
                (fun e he => by
                  induction e using Sym2.ind with | h u v =>
                  rw [Sym2.mk_isDiag_iff]; exact sym2_mem_edgeFinset_ne (hE_in_H _ he)) b
              have hhb : p.head? ≠ some b := fun h => hdb (Option.some.inj (hhead.symm.trans h))
              have hlb : p.getLast? ≠ some b := fun h => hba (Option.some.inj (h.symm.trans hlast))
              simp only [hhb, hlb, and_false, ↓reduceIte, add_zero, card_filter_eq_zero_of_not_covered hM₀_unc_b,
                Nat.cast_zero] at this
              exact this
            have hunc_a' : ¬IsCovered (symmDiff M₀ (listEdges p).toFinset) a := fun hc => by
              have h1 := hM₀'.card_filter_eq_one_of_covered hc
              have h2 := hM₀.2 a
              omega
            have hunc_b' : ¬IsCovered (symmDiff M₀ (listEdges p).toFinset) b := fun hc => by
              have h1 := hM₀'.card_filter_eq_one_of_covered hc
              omega
            let Mstar := insert s(a, b) (symmDiff M₀ (listEdges p).toFinset)
            have hMstar := hM₀'.insert_edge hab hunc_a' hunc_b'
            have hnot_mem : s(a, b) ∉ symmDiff M₀ (listEdges p).toFinset := fun h =>
              hunc_b' ⟨s(a, b), h, Sym2.mem_mk_right a b⟩
            have hno_o : ¬Odd (listEdges p).length := Nat.not_odd_iff_even.mpr hE_even
            simp only [hno_o, ↓reduceIte] at hM₀'_card
            exact hPM ⟨Mstar, isPerfectMatching_iff_two_mul_card_eq.mpr
              ⟨hMstar, by rw [Finset.card_insert_of_notMem hnot_mem]; omega⟩⟩
          · -- `endv = b`: parity MUST be odd (else last edge in `M₂'` is `s(b, d)`, impossible!).
            have hlo : Odd (p.length - 1) := by
              by_contra hno
              have hev : Even (p.length - 1) := Nat.not_odd_iff_even.mp hno
              have ho_i : Odd (p.length - 2) := by obtain ⟨m, hm⟩ := hev; exact ⟨m - 1, by omega⟩
              have hM2s : s(p[p.length - 2]'(by omega), b) ∈ M₂' := by
                have h1 := hprev_edge
                simp only [ho_i, decide_true, Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
                rwa [show p[p.length - 2 + 1]'(by omega) = b from by
                  simp only [hstep]; exact hlast_eq] at h1
              have he2 := Finset.mem_erase.mp (Finset.mem_sdiff.mp hM2s).1
              exact he2.1 (hM₂.1.edge_unique he2.2 hbdM₂ (Sym2.mem_mk_right _ b) (Sym2.mem_mk_left b d))
            have hE_odd : Odd (listEdges p).length := by rw [listEdges_length]; exact hlo
            have ⟨hM₀', hM₀'_card⟩ := altFlip_isMatching hM₀ hnd hchain_H hne halt_M₀
              (fun u hu => Or.inr ((Option.some.inj (hu.symm.trans hhead)) ▸ hM₀_unc_d))
              (fun v hv => Or.inr ((Option.some.inj (hv.symm.trans hlast)) ▸ hM₀_unc_b))
            simp only [hE_odd, Bool.false_eq_true, ↓reduceIte] at hM₀'_card
            exact hPM ⟨symmDiff M₀ (listEdges p).toFinset,
              isPerfectMatching_iff_two_mul_card_eq.mpr ⟨hM₀', by omega⟩⟩
          · -- `endv = c`: symmetric to `endv = a`, inserting `s(c, b)`!
            have hev : Even (p.length - 1) := by
              by_contra hno
              have hlo : Odd (p.length - 1) := Nat.not_even_iff_odd.mp hno
              have hnot_odd : ¬Odd (p.length - 2) := by obtain ⟨m, hm⟩ := hlo; intro ⟨r, hr⟩; omega
              have hM1s : s(p[p.length - 2]'(by omega), c) ∈ M₁ \ M₂ := by
                have h1 := hprev_edge
                simp only [hnot_odd, decide_false, Bool.xor_false, ↓reduceIte] at h1
                rwa [show p[p.length - 2 + 1]'(by omega) = c from by
                  simp only [hstep]; exact hlast_eq] at h1
              have heq := hM₁.1.edge_unique (Finset.mem_sdiff.mp hM1s).1 hacM₁
                (Sym2.mem_mk_right _ c) (Sym2.mem_mk_right a c)
              have ha_prev : p[p.length - 2]'(by omega) = a := by
                rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
                · exact h
                · exact False.elim (hac h.symm)
              exact hdl a (List.mem_iff_getElem.mpr ⟨p.length - 2, by rw [List.length_dropLast]; omega, by simp [ha_prev]⟩) (by simp)
            have hE_even : Even (listEdges p).length := by rw [listEdges_length]; exact hev
            have ⟨hM₀', hM₀'_card⟩ := altFlip_isMatching hM₀ hnd hchain_H hne halt_M₀
              (fun u hu => Or.inr ((Option.some.inj (hu.symm.trans hhead)) ▸ hM₀_unc_d))
              (fun _ _ => Or.inl (by simp [Nat.not_odd_iff_even.mpr hE_even]))
            have hdeg_c : (((symmDiff M₀ (listEdges p).toFinset).filter (fun e => c ∈ e)).card : ℤ) =
                ((M₀.filter (fun e => c ∈ e)).card : ℤ) - 1 := by
              have := symmDiff_listEdges_deg_int hnd hne halt_M₀
                (fun e he => by
                  induction e using Sym2.ind with | h u v =>
                  rw [Sym2.mk_isDiag_iff]; exact sym2_mem_edgeFinset_ne (hE_in_H _ he)) c
              have hhc : p.head? ≠ some c := fun h => hdc (Option.some.inj (hhead.symm.trans h))
              simp [hlen_ge2, hhc, hlast, Nat.not_odd_iff_even.mpr hE_even] at this
              omega
            have hdeg_b : (((symmDiff M₀ (listEdges p).toFinset).filter (fun e => b ∈ e)).card : ℤ) = 0 := by
              have := symmDiff_listEdges_deg_int hnd hne halt_M₀
                (fun e he => by
                  induction e using Sym2.ind with | h u v =>
                  rw [Sym2.mk_isDiag_iff]; exact sym2_mem_edgeFinset_ne (hE_in_H _ he)) b
              have hhb : p.head? ≠ some b := fun h => hdb (Option.some.inj (hhead.symm.trans h))
              have hlb : p.getLast? ≠ some b := fun h => hbc_ne (Option.some.inj (h.symm.trans hlast))
              simp only [hhb, hlb, and_false, ↓reduceIte, add_zero, card_filter_eq_zero_of_not_covered hM₀_unc_b,
                Nat.cast_zero] at this
              exact this
            have hunc_c' : ¬IsCovered (symmDiff M₀ (listEdges p).toFinset) c := fun hc => by
              have h1 := hM₀'.card_filter_eq_one_of_covered hc
              have h2 := hM₀.2 c; omega
            have hunc_b' : ¬IsCovered (symmDiff M₀ (listEdges p).toFinset) b := fun hc => by
              have h1 := hM₀'.card_filter_eq_one_of_covered hc; omega
            let Mstar := insert s(c, b) (symmDiff M₀ (listEdges p).toFinset)
            have hMstar := hM₀'.insert_edge hbc.symm hunc_c' hunc_b'
            have hnot_mem : s(c, b) ∉ symmDiff M₀ (listEdges p).toFinset := fun h =>
              hunc_b' ⟨s(c, b), h, Sym2.mem_mk_right c b⟩
            have hno_o : ¬Odd (listEdges p).length := Nat.not_odd_iff_even.mpr hE_even
            simp only [hno_o, ↓reduceIte] at hM₀'_card
            exact hPM ⟨Mstar, isPerfectMatching_iff_two_mul_card_eq.mpr
              ⟨hMstar, by rw [Finset.card_insert_of_notMem hnot_mem]; omega⟩⟩

/-- Join of `G` with a complete graph `K_d` on `Fin d` (every vertex of `Fin d` is universal). -/
def joinClique (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact G.symm.symm _ _ h
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    intro x h
    cases x
    · exact G.loopless.irrefl _ h
    · exact h rfl⟩

/-- **Tutte–Berge Formula (1958):** for every finite simple graph `G`, there exists `U ⊆ V` such
that `2 * matchingNumber G + oddComponents (deleteVerts G U) = Fintype.card V + U.card`. -/
theorem tutte_berge_formula (G : SimpleGraph V) :
    ∃ U : Finset V,
      2 * matchingNumber G + oddComponents (deleteVerts G U) = Fintype.card V + U.card := by
  let defic : Finset V → ℕ := fun U => oddComponents (deleteVerts G U) - U.card
  let d : ℕ := Finset.univ.sup defic
  obtain ⟨U₀, _, hU₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨∅, Finset.mem_univ _⟩ defic
  have hd_eq : d = oddComponents (deleteVerts G U₀) - U₀.card := hU₀
  have hle_d : ∀ U : Finset V, oddComponents (deleteVerts G U) ≤ U.card + d := fun U => by
    have : defic U ≤ d := Finset.le_sup (Finset.mem_univ U)
    dsimp only [defic] at this; omega
  -- Pick `U*` attaining `d`: if `d = 0`, pick `∅` (where `odd(G) = 0` when `|V|` even; if `|V|` odd, `d ≥ 1`!).
  have hex_att : ∃ U : Finset V, oddComponents (deleteVerts G U) = U.card + d := by
    by_cases hd0 : d = 0
    · refine ⟨∅, ?_⟩
      have h0 := hle_d ∅
      have hmod := oddComponents_deleteVerts_mod_two G ∅
      simp only [Finset.card_empty, hd0, add_zero] at h0 hmod ⊢
      omega
    · refine ⟨U₀, ?_⟩
      omega
  obtain ⟨U, hU⟩ := hex_att
  have hd_mod : (d + Fintype.card V) % 2 = 0 := by
    have hmod := oddComponents_deleteVerts_mod_two G U
    omega
  -- Check Tutte's condition on `joinClique G d`.
  have hJ_tutte : ∀ W : Finset (V ⊕ Fin d), oddComponents (deleteVerts (joinClique G d) W) ≤ W.card := by
    intro W
    by_cases hall : ∀ i : Fin d, Sum.inr i ∈ W
    · let UW : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ W)
      have hW_card : W.card = UW.card + d := by
        have hpart : W = UW.image Sum.inl ∪ Finset.univ.image Sum.inr := by
          ext x
          cases x with
          | inl v => simp [UW]
          | inr i => simp [hall i]
        rw [hpart, Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_left]; intro x h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h)]
        rw [Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
      -- Isomorphism between `deleteVerts (joinClique G d) W` and `deleteVerts G UW`.
      let e : deleteVerts (joinClique G d) W ≃g deleteVerts G UW :=
        { toFun := fun ⟨x, hx⟩ => match x with
            | Sum.inl v => ⟨v, by simp [UW, hx]⟩
            | Sum.inr i => False.elim (hx (hall i))
          invFun := fun ⟨v, hv⟩ => ⟨Sum.inl v, by simpa [UW] using hv⟩
          left_inv := fun ⟨x, hx⟩ => by
            cases x with
            | inl v => rfl
            | inr i => exact False.elim (hx (hall i))
          right_inv := fun ⟨v, hv⟩ => rfl
          map_rel_iff' := by
            intro ⟨x, hx⟩ ⟨y, hy⟩
            cases x with
            | inr i => exact False.elim (hx (hall i))
            | inl u =>
              cases y with
              | inr j => exact False.elim (hy (hall j))
              | inl v => rfl }
      have hodd_eq : oddComponents (deleteVerts (joinClique G d) W) = oddComponents (deleteVerts G UW) := by
        have hbij : ∀ C : (deleteVerts (joinClique G d) W).ConnectedComponent,
            (compVerts (deleteVerts (joinClique G d) W) C).card =
            (compVerts (deleteVerts G UW) (C.map e.toHom)).card := fun C => by
          refine Finset.card_bij (fun x _ => e x) (fun x hx => ?_)
            (fun x₁ _ x₂ _ h => e.injective h) (fun y hy => ?_)
          · rw [mem_compVerts] at hx ⊢
            rw [← hx]; rfl
          · refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
            rw [mem_compVerts] at hy ⊢
            have := congrArg (SimpleGraph.ConnectedComponent.map e.symm.toHom) hy
            have hcomp_id : (C.map e.toHom).map e.symm.toHom = C := by
              obtain ⟨x, hx⟩ := C.exists_rep
              rw [← hx]
              exact congrArg (deleteVerts (joinClique G d) W).connectedComponentMk (e.symm_apply_apply x)
            have hmap_y : ((deleteVerts G UW).connectedComponentMk y).map e.symm.toHom =
                (deleteVerts (joinClique G d) W).connectedComponentMk (e.symm y) := rfl
            rw [hmap_y, hcomp_id] at this
            exact this
        have heq_f : ∀ C₁ C₂ : (deleteVerts (joinClique G d) W).ConnectedComponent,
            C₁.map e.toHom = C₂.map e.toHom → C₁ = C₂ := fun C₁ C₂ h => by
          have := congrArg (SimpleGraph.ConnectedComponent.map e.symm.toHom) h
          have hid : ∀ C : (deleteVerts (joinClique G d) W).ConnectedComponent,
              (C.map e.toHom).map e.symm.toHom = C := fun C => by
            obtain ⟨x, hx⟩ := C.exists_rep; rw [← hx]
            exact congrArg (deleteVerts (joinClique G d) W).connectedComponentMk (e.symm_apply_apply x)
          rwa [hid C₁, hid C₂] at this
        refine Finset.card_bij (fun C _ => C.map e.toHom)
          (fun C hC => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbij C ▸ (Finset.mem_filter.mp hC).2⟩)
          (fun C₁ _ C₂ _ h => heq_f C₁ C₂ h)
          (fun D hD => ⟨D.map e.symm.toHom, ?_, ?_⟩)
        · have hmap_id : (D.map e.symm.toHom).map e.toHom = D := by
            obtain ⟨y, hy⟩ := D.exists_rep; rw [← hy]
            exact congrArg (deleteVerts G UW).connectedComponentMk (e.apply_symm_apply y)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hbij, hmap_id]; exact (Finset.mem_filter.mp hD).2⟩
        · obtain ⟨y, hy⟩ := D.exists_rep; rw [← hy]
          exact congrArg (deleteVerts G UW).connectedComponentMk (e.apply_symm_apply y)
      rw [hodd_eq, hW_card]
      exact hle_d UW
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      -- `deleteVerts (joinClique G d) W` is connected since `Sum.inr i₀` is adjacent to all other vertices!
      have hconn : (deleteVerts (joinClique G d) W).Connected := by
        have hne_W : Nonempty {x : V ⊕ Fin d // x ∉ W} := ⟨⟨Sum.inr i₀, hi₀⟩⟩
        have hpre : (deleteVerts (joinClique G d) W).Preconnected := fun u v => by
          have hto : ∀ z : {x : V ⊕ Fin d // x ∉ W},
              (deleteVerts (joinClique G d) W).Reachable z ⟨Sum.inr i₀, hi₀⟩ := fun ⟨z, hz⟩ => by
            by_cases hzeq : z = Sum.inr i₀
            · subst hzeq; exact SimpleGraph.Reachable.refl _
            · refine SimpleGraph.Adj.reachable ?_
              cases z with
              | inl _ => trivial
              | inr j => exact fun h => hzeq (congrArg Sum.inr h)
          exact (hto u).trans (hto v).symm
        exact ⟨hpre⟩
      by_cases hW_empty : W = ∅
      · subst hW_empty
        have hmod := oddComponents_deleteVerts_mod_two (joinClique G d) ∅
        have hle1 := oddComponents_le_one_of_connected hconn
        have hev_card : Fintype.card (V ⊕ Fin d) % 2 = 0 := by
          rw [Fintype.card_sum, Fintype.card_fin]; omega
        simp only [Finset.card_empty, add_zero, hev_card] at hmod ⊢
        omega
      · have hpos : 1 ≤ W.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hW_empty)
        exact (oddComponents_le_one_of_connected hconn).trans hpos
  obtain ⟨M', hM'⟩ := (hasPerfectMatching_iff_tutte (joinClique G d)).mpr hJ_tutte
  -- Restrict `M'` to edges with both endpoints in `Sum.inl`.
  let M : Finset (Sym2 V) := G.edgeFinset.filter (fun e => e.map Sum.inl ∈ M')
  have hM : IsMatching G M := by
    refine ⟨Finset.filter_subset _ _, fun v => ?_⟩
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
    obtain ⟨he₁M, hv₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₂M, hv₂⟩ := Finset.mem_filter.mp he₂
    have heq := hM'.1.edge_unique (Finset.mem_filter.mp he₁M).2 (Finset.mem_filter.mp he₂M).2
      (sym2_mem_map_of_mem Sum.inl hv₁) (sym2_mem_map_of_mem Sum.inl hv₂)
    exact Sym2.map.injective Sum.inl_injective heq
  -- At most `d` vertices of `V` are matched to `Fin d`, so `2 * M.card + d ≥ Fintype.card V`.
  let matchedToD : Finset V := Finset.univ.filter (fun v => ∃ i : Fin d, s(Sum.inl v, Sum.inr i) ∈ M')
  have hmatched_le : matchedToD.card ≤ d := by
    by_cases hd0 : d = 0
    · have hempty : matchedToD = ∅ := by
        ext v; simp [matchedToD, hd0]
      simp [hempty]
    · let g : V → Fin d := fun v =>
        if h : ∃ i : Fin d, s(Sum.inl v, Sum.inr i) ∈ M' then h.choose else ⟨0, Nat.pos_of_ne_zero hd0⟩
      calc matchedToD.card ≤ (Finset.univ : Finset (Fin d)).card :=
            Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _)
              (fun v₁ hv₁ v₂ hv₂ heq => by
                have h1 := (Finset.mem_filter.mp hv₁).2
                have h2 := (Finset.mem_filter.mp hv₂).2
                simp only [g, h1, h2, ↓reduceDIte] at heq
                have he := hM'.1.edge_unique h1.choose_spec (heq ▸ h2.choose_spec)
                  (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
                rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, _⟩
                · exact Sum.inl_injective h
                · cases h)
        _ = d := Fintype.card_fin d
  have hcov_M : ∀ v : V, v ∉ matchedToD → IsCovered M v := by
    intro v hv
    obtain ⟨e, heM', hve⟩ := hM'.2 (Sum.inl v)
    induction e using Sym2.ind with
    | h x y =>
      cases x with
      | inr i =>
        cases y with
        | inr j => simp at hve
        | inl w =>
          have : w = v := by simpa [eq_comm] using hve
          subst this
          exact False.elim (hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, by rwa [Sym2.eq_swap]⟩))
      | inl u =>
        cases y with
        | inr i =>
          have : u = v := by simpa [eq_comm] using hve
          subst this
          exact False.elim (hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, heM'⟩))
        | inl w =>
          have hadj : G.Adj u w := by
            have h1 := SimpleGraph.mem_edgeFinset.mp (hM'.1.1 heM')
            exact h1
          refine ⟨s(u, w), Finset.mem_filter.mpr ⟨by simpa [SimpleGraph.mem_edgeFinset] using hadj,
            by simpa [sym2_map_pair_eq] using heM'⟩, ?_⟩
          rcases Sym2.mem_iff.mp hve with h | h
          · simp [Sum.inl_injective h]
          · simp [Sum.inl_injective h]
  have hcard_ge : Fintype.card V ≤ 2 * M.card + d := by
    have h1 : Finset.univ \ matchedToD ⊆ coveredVerts M := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov_M v (Finset.mem_sdiff.mp hv).2⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hM.card_coveredVerts] at h2
    omega
  have hweak := tutte_berge_weak G M U hM
  have hM_le := hM.card_le_matchingNumber
  refine ⟨U, ?_⟩
  have hwb := tutte_berge_weak G (exists_isMaxMatching G).choose U (exists_isMaxMatching G).choose_spec.1
  rw [(exists_isMaxMatching G).choose_spec.2] at hwb
  omega

/-- Tutte–Berge Formula in subtraction form. -/
theorem tutte_berge_formula_sub (G : SimpleGraph V) :
    ∃ U : Finset V,
      2 * matchingNumber G = Fintype.card V + U.card - oddComponents (deleteVerts G U) := by
  obtain ⟨U, hU⟩ := tutte_berge_formula G
  exact ⟨U, by omega⟩

/-- A finite graph is factor-critical (hypomatchable) if it is nonempty and deleting any single
vertex leaves a graph with a perfect matching. -/
def IsFactorCritical (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ ∀ v : V, HasPerfectMatching (deleteVerts G {v})

lemma IsFactorCritical.odd_card {G : SimpleGraph V} (h : IsFactorCritical G) :
    Odd (Fintype.card V) := by
  obtain ⟨v⟩ := h.1
  obtain ⟨M, hM⟩ := h.2 v
  have hcard := (isPerfectMatching_iff_two_mul_card_eq.mp hM).2
  rw [card_vertDel, Finset.card_singleton] at hcard
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  exact ⟨M.card, by omega⟩

lemma IsFactorCritical.two_mul_matchingNumber {G : SimpleGraph V} (h : IsFactorCritical G) :
    2 * matchingNumber G + 1 = Fintype.card V := by
  obtain ⟨v⟩ := h.1
  obtain ⟨M, hM⟩ := h.2 v
  let M' : Finset (Sym2 V) := M.image (Sym2.map Subtype.val)
  have hM' : IsMatching G M' := by
    refine ⟨fun e he => ?_, fun w => Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_⟩
    · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
      induction e₀ using Sym2.ind with | h x y =>
      have hadj : G.Adj x.1 y.1 := by simpa [SimpleGraph.mem_edgeFinset] using hM.1.1 he₀
      simpa [sym2_map_pair_eq, SimpleGraph.mem_edgeFinset] using hadj
    · obtain ⟨e₁M, hw₁⟩ := Finset.mem_filter.mp he₁
      obtain ⟨e₂M, hw₂⟩ := Finset.mem_filter.mp he₂
      obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp e₁M
      obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp e₂M
      obtain ⟨x₁, hx₁, hxw₁⟩ := Sym2.mem_map.mp hw₁
      obtain ⟨x₂, hx₂, hxw₂⟩ := Sym2.mem_map.mp hw₂
      have hx : x₁ = x₂ := Subtype.ext (hxw₁.trans hxw₂.symm)
      subst hx
      rw [hM.1.edge_unique hf₁ hf₂ hx₁ hx₂]
  have hM'_card : M'.card = M.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hPM_card := (isPerfectMatching_iff_two_mul_card_eq.mp hM).2
  rw [card_vertDel, Finset.card_singleton] at hPM_card
  have hle := hM'.card_le_matchingNumber
  obtain ⟨Mopt, hMopt, hopt⟩ := exists_isMaxMatching G
  have hle_V := hMopt.two_mul_card_le
  have hodd := h.odd_card
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Gallai–Edmonds set `D(G)`: vertices missed by at least one maximum matching. -/
noncomputable def geD (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun v => ∃ M : Finset (Sym2 V), IsMaxMatching G M ∧ ¬IsCovered M v)

/-- Gallai–Edmonds set `A(G)`: vertices outside `D(G)` adjacent to some vertex in `D(G)`. -/
noncomputable def geA (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun v => v ∉ geD G ∧ ∃ u ∈ geD G, G.Adj u v)

/-- Gallai–Edmonds set `C(G)`: remaining vertices `V \ (D(G) ∪ A(G))`. -/
noncomputable def geC (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun v => v ∉ geD G ∧ v ∉ geA G)

lemma ge_partition (G : SimpleGraph V) :
    Disjoint (geD G) (geA G) ∧ Disjoint (geD G) (geC G) ∧ Disjoint (geA G) (geC G) ∧
    geD G ∪ geA G ∪ geC G = Finset.univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_filter.mp h2).2.1 h1
  · rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_filter.mp h2).2.1 h1
  · rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_filter.mp h2).2.2 h1
  · ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true, geC, Finset.mem_filter, true_and]
    tauto

lemma ge_no_edge_D_C (G : SimpleGraph V) {u v : V} (hu : u ∈ geD G) (hv : v ∈ geC G) :
    ¬G.Adj u v := by
  intro hadj
  have hnotA := (Finset.mem_filter.mp hv).2.2
  have hnotD := (Finset.mem_filter.mp hv).2.1
  exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotD, u, hu, hadj⟩)

/-- Helper: lift a matching of `deleteVerts G U` to a matching of `G` avoiding `U`. -/
private def liftDelMatching (U : Finset V) (M : Finset (Sym2 {v : V // v ∉ U})) : Finset (Sym2 V) :=
  M.image (Sym2.map Subtype.val)

private lemma liftDelMatching_isMatching {G : SimpleGraph V} {U : Finset V}
    {M : Finset (Sym2 {v : V // v ∉ U})} (hM : IsMatching (deleteVerts G U) M) :
    IsMatching G (liftDelMatching U M) := by
  refine ⟨fun e he => ?_, fun w => Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_⟩
  · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    induction e₀ using Sym2.ind with | h x y =>
    have hadj : G.Adj x.1 y.1 := by simpa [SimpleGraph.mem_edgeFinset] using hM.1 he₀
    simpa [sym2_map_pair_eq, SimpleGraph.mem_edgeFinset] using hadj
  · obtain ⟨he₁L, hw₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₂L, hw₂⟩ := Finset.mem_filter.mp he₂
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp he₁L
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp he₂L
    obtain ⟨x₁, hx₁, hxw₁⟩ := Sym2.mem_map.mp hw₁
    obtain ⟨x₂, hx₂, hxw₂⟩ := Sym2.mem_map.mp hw₂
    have hx : x₁ = x₂ := Subtype.ext (hxw₁.trans hxw₂.symm); subst hx
    rw [hM.edge_unique hf₁ hf₂ hx₁ hx₂]

omit [Fintype V] in
private lemma liftDelMatching_card (U : Finset V) (M : Finset (Sym2 {v : V // v ∉ U})) :
    (liftDelMatching U M).card = M.card :=
  Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)

omit [Fintype V] in
private lemma liftDelMatching_covered {U : Finset V} {M : Finset (Sym2 {v : V // v ∉ U})}
    {x : {v : V // v ∉ U}} : IsCovered (liftDelMatching U M) x.1 ↔ IsCovered M x := by
  constructor
  · rintro ⟨e, he, hxe⟩
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.mp hxe
    exact ⟨f, hf, (Subtype.ext hyx) ▸ hy⟩
  · rintro ⟨f, hf, hxf⟩
    exact ⟨Sym2.map Subtype.val f, Finset.mem_image.mpr ⟨f, hf, rfl⟩, sym2_mem_map_of_mem _ hxf⟩

omit [Fintype V] in
private lemma liftDelMatching_avoids {U : Finset V} {M : Finset (Sym2 {v : V // v ∉ U})}
    {u : V} (hu : u ∈ U) : ¬IsCovered (liftDelMatching U M) u := by
  rintro ⟨e, he, hue⟩
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨x, _, hxu⟩ := Sym2.mem_map.mp hue
  exact x.2 (hxu ▸ hu)

/-- Restrict a matching of `G` that covers no vertex of `U` to `deleteVerts G U`. -/
private def restrictDelMatching (U : Finset V) (M : Finset (Sym2 V)) :
    Finset (Sym2 {v : V // v ∉ U}) :=
  Finset.univ.filter (fun e => e.map Subtype.val ∈ M)

private lemma restrictDelMatching_lift {G : SimpleGraph V} {U : Finset V} {M : Finset (Sym2 V)}
    (hM : IsMatching G M) (hav : ∀ u ∈ U, ¬IsCovered M u) :
    liftDelMatching U (restrictDelMatching U M) = M ∧
    IsMatching (deleteVerts G U) (restrictDelMatching U M) := by
  have heq : liftDelMatching U (restrictDelMatching U M) = M := by
    ext e
    constructor
    · intro he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hf).2
    · intro he
      induction e using Sym2.ind with | h u v =>
      have hu : u ∉ U := fun h => hav u h ⟨s(u, v), he, Sym2.mem_mk_left u v⟩
      have hv : v ∉ U := fun h => hav v h ⟨s(u, v), he, Sym2.mem_mk_right u v⟩
      exact Finset.mem_image.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [sym2_map_pair_eq] using he⟩, rfl⟩
  refine ⟨heq, ⟨fun f hf => ?_, fun x => Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => ?_⟩⟩
  · have hmem := (Finset.mem_filter.mp hf).2
    induction f using Sym2.ind with | h x y =>
    have hadj : G.Adj x.1 y.1 := by simpa [sym2_map_pair_eq, SimpleGraph.mem_edgeFinset] using hM.1 hmem
    simpa [SimpleGraph.mem_edgeFinset] using hadj
  · obtain ⟨h1, hx1⟩ := Finset.mem_filter.mp hf₁
    obtain ⟨h2, hx2⟩ := Finset.mem_filter.mp hf₂
    have he := hM.edge_unique (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      (sym2_mem_map_of_mem Subtype.val hx1) (sym2_mem_map_of_mem Subtype.val hx2)
    exact Sym2.map.injective Subtype.val_injective he

omit [Fintype V] [DecidableEq V] in
private lemma altPair_mem_even {M₁ M₂ : Finset (Sym2 V)} {p : List V}
    (h : AltPair M₁ M₂ true p) {i : ℕ} (hi : i + 1 < p.length) (he : Even i) :
    s(p[i], p[i + 1]) ∈ M₁ := by
  have h1 := h i hi
  have hno : ¬Odd i := Nat.not_odd_iff_even.mpr he
  simpa [hno] using h1

omit [Fintype V] [DecidableEq V] in
private lemma altPair_mem_odd {M₁ M₂ : Finset (Sym2 V)} {p : List V}
    (h : AltPair M₁ M₂ true p) {i : ℕ} (hi : i + 1 < p.length) (ho : Odd i) :
    s(p[i], p[i + 1]) ∈ M₂ := by
  have h1 := h i hi
  simpa [ho] using h1

omit [Fintype V] [DecidableEq V] in
private lemma list_head_eq_getElem0 {p : List V} {u : V} (h : p.head? = some u) (hp : 0 < p.length) :
    p[0]'hp = u := by
  cases p with
  | nil => simp at h
  | cons a as => simpa using h

omit [Fintype V] [DecidableEq V] in
private lemma list_last_eq_getElem {p : List V} {u : V} (h : p.getLast? = some u) (hp : 0 < p.length) :
    p[p.length - 1]'(by omega) = u := by
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp h
  subst hl; simp [List.getElem_append_right]

omit [Fintype V] [DecidableEq V] in
private lemma list_head_ne_last_of_nodup {p : List V} {u : V} (hnd : p.Nodup) (hlen : 2 ≤ p.length)
    (hh : p.head? = some u) : p.getLast? ≠ some u := by
  intro hl
  have h0 := list_head_eq_getElem0 hh (by omega)
  have hlast := list_last_eq_getElem hl (by omega)
  have hidx := (List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨0, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩) (by dsimp only; rw [h0, hlast])
  simp only [Fin.mk.injEq] at hidx; omega

/-- **Gallai–Edmonds Stability Lemma:** deleting any vertex `a ∈ A(G)` reduces `ν(G)` by `1` and
preserves `D`, `A \ {a}`, and `C` identically. -/
private lemma ge_stability_step (G : SimpleGraph V) {a : V} (ha : a ∈ geA G) :
    let Ga := deleteVerts G {a}
    matchingNumber Ga + 1 = matchingNumber G ∧
    (∀ x : {v : V // v ∉ ({a} : Finset V)}, x ∈ geD Ga ↔ x.1 ∈ geD G) ∧
    (∀ x : {v : V // v ∉ ({a} : Finset V)}, x ∈ geA Ga ↔ x.1 ∈ geA G) ∧
    (∀ x : {v : V // v ∉ ({a} : Finset V)}, x ∈ geC Ga ↔ x.1 ∈ geC G) := by
  intro Ga
  obtain ⟨_, ha_notD, y, hyD, hay⟩ := Finset.mem_filter.mp ha
  have hya : y ≠ a := fun h => ha_notD (h ▸ hyD)
  -- Step 1: `matchingNumber Ga + 1 = matchingNumber G`.
  have hnu : matchingNumber Ga + 1 = matchingNumber G := by
    have hle : matchingNumber Ga + 1 ≤ matchingNumber G := by
      obtain ⟨Ma, hMa, hMa_card⟩ := exists_isMaxMatching Ga
      have hL := liftDelMatching_isMatching hMa
      by_contra hgt
      have heq_nu : matchingNumber Ga = matchingNumber G := by
        have h1 := hL.card_le_matchingNumber
        rw [liftDelMatching_card, hMa_card] at h1; omega
      have hmaxL : IsMaxMatching G (liftDelMatching {a} Ma) :=
        ⟨hL, by rw [liftDelMatching_card, hMa_card, heq_nu]⟩
      exact ha_notD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, liftDelMatching {a} Ma, hmaxL,
        liftDelMatching_avoids (Finset.mem_singleton_self a)⟩)
    obtain ⟨M', hM', hM'_card⟩ := (Finset.mem_filter.mp hyD).2
    have hM'_cov_a : IsCovered M' a := by
      by_contra h; exact ha_notD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, M', hM', h⟩)
    obtain ⟨e_a, heaM', hae⟩ := hM'_cov_a
    let M₁ := M'.erase e_a
    have hM₁_av : ∀ u ∈ ({a} : Finset V), ¬IsCovered M₁ u := fun u hu ⟨e, he, hue⟩ => by
      simp only [Finset.mem_singleton] at hu; subst hu
      exact (Finset.mem_erase.mp he).1 (hM'.1.edge_unique (Finset.mem_erase.mp he).2 heaM' hue hae)
    have ⟨hRl, hR⟩ := restrictDelMatching_lift (hM'.1.erase_edge e_a) hM₁_av
    have hge : (restrictDelMatching {a} M₁).card ≤ matchingNumber Ga := hR.card_le_matchingNumber
    have hRcard : (restrictDelMatching {a} M₁).card + 1 = M'.card := by
      rw [← liftDelMatching_card {a}, hRl, Finset.card_erase_of_mem heaM']
      have := Finset.card_pos.mpr ⟨_, heaM'⟩; omega
    have hM'_nu : M'.card = matchingNumber G := hM'.2
    omega
  -- Step 2: `x ∈ geD Ga ↔ x.1 ∈ geD G`!
  have hD_iff : ∀ x : {v : V // v ∉ ({a} : Finset V)}, x ∈ geD Ga ↔ x.1 ∈ geD G := by
    intro x
    constructor
    · intro hxD
      by_contra hx_notD
      obtain ⟨Ma, hMa, hMa_unc⟩ := (Finset.mem_filter.mp hxD).2
      let M := liftDelMatching {a} Ma
      have hM : IsMatching G M := liftDelMatching_isMatching hMa.1
      have hM_card : M.card + 1 = matchingNumber G := by
        rw [liftDelMatching_card, hMa.2, hnu]
      have hM_unc_a : ¬IsCovered M a := liftDelMatching_avoids (Finset.mem_singleton_self a)
      have hM_unc_x : ¬IsCovered M x.1 := fun h => hMa_unc (liftDelMatching_covered.mp h)
      have hxa : x.1 ≠ a := by simpa using x.2
      have hxy : x.1 ≠ y := fun h => hx_notD (h ▸ hyD)
      -- `y` must be covered by `M`, else `insert s(a, y) M` is a max matching missing `x`!
      have hM_cov_y : IsCovered M y := by
        by_contra hunc_y
        have hM2 := hM.insert_edge hay.symm hM_unc_a hunc_y
        have hnot : s(a, y) ∉ M := fun h => hM_unc_a ⟨s(a, y), h, Sym2.mem_mk_left a y⟩
        have hmax2 : IsMaxMatching G (insert s(a, y) M) :=
          ⟨hM2, by rw [Finset.card_insert_of_notMem hnot]; omega⟩
        have hunc_x2 : ¬IsCovered (insert s(a, y) M) x.1 := by
          rintro ⟨e, he, hxe⟩
          rcases Finset.mem_insert.mp he with rfl | heM
          · rcases Sym2.mem_iff.mp hxe with h | h
            · exact hxa h
            · exact hxy h
          · exact hM_unc_x ⟨e, heM, hxe⟩
        exact hx_notD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, insert s(a, y) M, hmax2, hunc_x2⟩)
      -- Take max matching `M'` missing `y`!
      obtain ⟨M', hM', hM'_unc_y⟩ := (Finset.mem_filter.mp hyD).2
      have hM'_cov_x : IsCovered M' x.1 := by
        by_contra h; exact hx_notD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, M', hM', h⟩)
      have hdisj : Disjoint (M' \ M) (M \ M') := disjoint_sdiff_sdiff
      have h1s := hM'.1.subset (Finset.sdiff_subset (s := M') (t := M))
      have h2s := hM.subset (Finset.sdiff_subset (s := M) (t := M'))
      -- Trace `P` from `x.1` in `(M' \ M, M \ M')`.
      obtain ⟨p, hpnd, hphead, hpalt, _, ep, hplast, hpstop⟩ := exists_greedy_altPath
        h1s.2 h2s.2 (fun _ he => h1s.not_diag he) (fun _ he => h2s.not_diag he)
        hdisj ∅ x.1 (fun ⟨e, he, hx⟩ => hM_unc_x ⟨e, (Finset.mem_sdiff.mp he).1, hx⟩)
      have hpne : p ≠ [] := by intro h; simp [h] at hphead
      have hp_in_symm : ∀ e ∈ listEdges p, e ∈ symmDiff M M' := fun e he => by
        rcases Finset.mem_union.mp (altPair_listEdges_subset_union hpalt e he) with h | h
        · exact Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp h))
        · exact Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp h))
      have hp_chain : p.IsChain G.Adj := isChain_of_listEdges_subset fun e he => by
        rcases Finset.mem_union.mp (altPair_listEdges_subset_union hpalt e he) with h | h
        · exact h1s.1 h
        · exact h2s.1 h
      have hM_nu : M.card = matchingNumber Ga := by omega
      have hp_chain : p.IsChain G.Adj := isChain_of_listEdges_subset fun e he => by
        rcases Finset.mem_union.mp (altPair_listEdges_subset_union hpalt e he) with h | h
        · exact h1s.1 h
        · exact h2s.1 h
      have hp_cov_x : IsCovered (M' \ M) x.1 := by
        obtain ⟨e, he, hx⟩ := hM'_cov_x
        exact ⟨e, Finset.mem_sdiff.mpr ⟨he, fun h => hM_unc_x ⟨e, h, hx⟩⟩, hx⟩
      have hp_len2 : 2 ≤ p.length := by
        rcases hpstop with hT | ⟨_, hunc1⟩ | ⟨hodd, _⟩
        · simp at hT
        · by_contra hlt2
          have hl1 : p.length = 1 := by have := List.length_pos_of_ne_nil hpne; omega
          have heq : ep = x.1 := (list_last_eq_getElem hplast (by omega)).symm.trans (by
            have h0 := list_head_eq_getElem0 hphead (by omega)
            have : p.length - 1 = 0 := by omega
            simpa [this] using h0)
          exact hunc1 (heq ▸ hp_cov_x)
        · obtain ⟨m, hm⟩ := hodd; omega
      have hpa_eq : ep = a ∧ Odd (p.length - 1) := by
        rcases hpstop with hT | ⟨hev, hunc1⟩ | ⟨hodd, hunc2⟩
        · simp at hT
        · exfalso
          have hE_even : Even (listEdges p).length := by rw [listEdges_length]; exact hev
          have hunc_M'_ep : ¬IsCovered M' ep := by
            intro ⟨e, heM', hepe⟩
            by_cases heM : e ∈ M
            · have ho_i : Odd (p.length - 2) := by obtain ⟨m, hm⟩ := hev; exact ⟨m - 1, by omega⟩
              have hstep : p.length - 2 + 1 = p.length - 1 := by omega
              have hp1' : s(p[p.length - 2]'(by omega), ep) ∈ M \ M' := by
                have := altPair_mem_odd hpalt (i := p.length - 2) (by omega) ho_i
                rwa [show p[p.length - 2 + 1]'(by omega) = ep from by
                  simp only [hstep]; exact list_last_eq_getElem hplast (by omega)] at this
              have heq := hM.edge_unique heM (Finset.mem_sdiff.mp hp1').1 hepe (Sym2.mem_mk_right _ ep)
              exact (Finset.mem_sdiff.mp hp1').2 (heq ▸ heM')
            · exact hunc1 ⟨e, Finset.mem_sdiff.mpr ⟨heM', heM⟩, hepe⟩
          have halt_M' : IsAlternatingEdges M' true (listEdges p) := by
            rw [isAlternatingEdges_iff_idx]; intro i hi; rw [listEdges_length] at hi
            rw [show (listEdges p)[i] = s(p[i], p[i + 1]) by simp [listEdges]]
            by_cases ho : Odd i
            · simp only [ho, decide_true, Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact (Finset.mem_sdiff.mp (altPair_mem_odd hpalt (by omega) ho)).2
            · simp only [ho, decide_false, Bool.xor_false, ↓reduceIte]
              exact (Finset.mem_sdiff.mp (altPair_mem_even hpalt (by omega) (Nat.not_odd_iff_even.mp ho))).1
          have ⟨hN, hNcard⟩ := altFlip_isMatching hM'.1 hpnd hp_chain hpne halt_M'
            (fun _ _ => Or.inl rfl) (fun v hv => Or.inr ((Option.some.inj (hv.symm.trans hplast)) ▸ hunc_M'_ep))
          simp only [Nat.not_odd_iff_even.mpr hE_even, ↓reduceIte] at hNcard
          have hdeg_x := symmDiff_listEdges_deg_int (M := M') (b := true) hpnd hpne halt_M'
            (fun e he => by induction e using Sym2.ind with | h u v =>
              rw [Sym2.mk_isDiag_iff]; exact sym2_mem_edgeFinset_ne (listEdges_subset_edgeFinset hp_chain _ he)) x.1
          have hlx := list_head_ne_last_of_nodup hpnd hp_len2 hphead
          simp only [hp_len2, hphead, hlx, true_and, and_false, ↓reduceIte,
            hM'.1.card_filter_eq_one_of_covered hM'_cov_x] at hdeg_x
          have hunc_x_new : ¬IsCovered (symmDiff M' (listEdges p).toFinset) x.1 := fun hc => by
            have := hN.card_filter_eq_one_of_covered hc; omega
          have hM'_nu : M'.card = matchingNumber G := hM'.2
          exact hx_notD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, symmDiff M' (listEdges p).toFinset,
            ⟨hN, by omega⟩, hunc_x_new⟩)
        · have hE_odd : Odd (listEdges p).length := by rw [listEdges_length]; exact hodd
          have hunc_M_ep : ¬IsCovered M ep := by
            intro ⟨e, heM, hepe⟩
            by_cases heM' : e ∈ M'
            · have he_i : Even (p.length - 2) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
              have hstep : p.length - 2 + 1 = p.length - 1 := by omega
              have hp1' : s(p[p.length - 2]'(by omega), ep) ∈ M' \ M := by
                have := altPair_mem_even hpalt (i := p.length - 2) (by omega) he_i
                rwa [show p[p.length - 2 + 1]'(by omega) = ep from by
                  simp only [hstep]; exact list_last_eq_getElem hplast (by omega)] at this
              have heq := hM'.1.edge_unique heM' (Finset.mem_sdiff.mp hp1').1 hepe (Sym2.mem_mk_right _ ep)
              exact (Finset.mem_sdiff.mp hp1').2 (heq ▸ heM)
            · exact hunc2 ⟨e, Finset.mem_sdiff.mpr ⟨heM, heM'⟩, hepe⟩
          have halt_M : IsAlternatingEdges M false (listEdges p) := by
            rw [isAlternatingEdges_iff_idx]; intro i hi; rw [listEdges_length] at hi
            rw [show (listEdges p)[i] = s(p[i], p[i + 1]) by simp [listEdges]]
            by_cases ho : Odd i
            · simp only [ho, decide_true, Bool.false_xor, ↓reduceIte]
              exact (Finset.mem_sdiff.mp (altPair_mem_odd hpalt (by omega) ho)).1
            · simp only [ho, decide_false, Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
              exact (Finset.mem_sdiff.mp (altPair_mem_even hpalt (by omega) (Nat.not_odd_iff_even.mp ho))).2
          have ⟨hN, hNcard⟩ := altFlip_isMatching hM hpnd hp_chain hpne halt_M
            (fun u hu => Or.inr ((Option.some.inj (hu.symm.trans hphead)) ▸ hM_unc_x))
            (fun v hv => Or.inr ((Option.some.inj (hv.symm.trans hplast)) ▸ hunc_M_ep))
          simp only [hE_odd, Bool.false_eq_true, ↓reduceIte] at hNcard
          by_cases hepa : ep = a
          · exact ⟨hepa, hodd⟩
          · exfalso
            have ha_not_p : a ∉ p := fun ha_in => by
              obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp ha_in
              by_cases hj0 : j = 0
              · subst hj0; exact hxa ((list_head_eq_getElem0 hphead (by omega)).symm.trans hja)
              · by_cases hjl : j = p.length - 1
                · subst hjl; exact hepa ((list_last_eq_getElem hplast (by omega)).symm.trans hja)
                · by_cases hjo : Odd j
                  · have hm := altPair_mem_odd hpalt (i := j) (by omega) hjo
                    exact hM_unc_a ⟨_, (Finset.mem_sdiff.mp hm).1, by simp [hja]⟩
                  · have ho' : Odd (j - 1) := by obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hjo; exact ⟨m - 1, by omega⟩
                    have hm := altPair_mem_odd hpalt (i := j - 1) (by omega) ho'
                    exact hM_unc_a ⟨_, (Finset.mem_sdiff.mp hm).1, by simp [show j - 1 + 1 = j by omega, hja]⟩
            have hunc_a_N : ¬IsCovered (symmDiff M (listEdges p).toFinset) a := fun ⟨e, he, hae⟩ => by
              rcases Finset.mem_symmDiff.mp he with ⟨heM, _⟩ | ⟨hep, _⟩
              · exact hM_unc_a ⟨e, heM, hae⟩
              · exact ha_not_p (mem_vertices_of_mem_listEdges (List.mem_toFinset.mp hep) hae)
            exact ha_notD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, symmDiff M (listEdges p).toFinset,
              ⟨hN, by omega⟩, hunc_a_N⟩)
      obtain ⟨hepa, hp_odd⟩ := hpa_eq
      subst ep
      -- Now trace `Q` from `y` in `(M \ M', M' \ M)`!
      have hdisjQ : Disjoint (M \ M') (M' \ M) := disjoint_sdiff_sdiff
      obtain ⟨q, hqnd, hqhead, hqalt, _, eqv, hqlast, hqstop⟩ := exists_greedy_altPath
        h2s.2 h1s.2 (fun _ he => h2s.not_diag he) (fun _ he => h1s.not_diag he)
        hdisjQ ∅ y (fun ⟨e, he, hy⟩ => hM'_unc_y ⟨e, (Finset.mem_sdiff.mp he).1, hy⟩)
      have hqne : q ≠ [] := by intro h; simp [h] at hqhead
      have hq_chain : q.IsChain G.Adj := isChain_of_listEdges_subset fun e he => by
        rcases Finset.mem_union.mp (altPair_listEdges_subset_union hqalt e he) with h | h
        · exact h2s.1 h
        · exact h1s.1 h
      have hq_cov_y : IsCovered (M \ M') y := by
        obtain ⟨e, he, hy⟩ := hM_cov_y
        exact ⟨e, Finset.mem_sdiff.mpr ⟨he, fun h => hM'_unc_y ⟨e, h, hy⟩⟩, hy⟩
      have hq_len2 : 2 ≤ q.length := by
        rcases hqstop with hT | ⟨_, hunc1⟩ | ⟨hodd, _⟩
        · simp at hT
        · by_contra hlt2
          have hl1 : q.length = 1 := by have := List.length_pos_of_ne_nil hqne; omega
          have heq : eqv = y := (list_last_eq_getElem hqlast (by omega)).symm.trans (by
            have h0 := list_head_eq_getElem0 hqhead (by omega)
            have : q.length - 1 = 0 := by omega
            simpa [this] using h0)
          exact hunc1 (heq ▸ hq_cov_y)
        · obtain ⟨m, hm⟩ := hodd; omega
      -- Every vertex of `p` covered by `M' \ M` or `M \ M'` has its unique edge in `listEdges p`!
      have hp_inc_M' : ∀ (r : ℕ) (hr : r < p.length) (e : Sym2 V), e ∈ M' \ M → p[r] ∈ e → e ∈ listEdges p := by
        intro r hr e hm hpe
        by_cases hro : Odd r
        · have he' : Even (r - 1) := by obtain ⟨m, hm'⟩ := hro; exact ⟨m, by omega⟩
          have hm1 := altPair_mem_even hpalt (i := r - 1) (by omega) he'
          have hpr : p[r] ∈ s(p[r - 1]'(by omega), p[r - 1 + 1]'(by omega)) := by
            have hr1 : 1 ≤ r := by obtain ⟨m, hm'⟩ := hro; omega
            have : r - 1 + 1 = r := by omega
            simp [this]
          have heq := h1s.edge_unique hm hm1 hpe hpr
          rw [heq]; exact mem_listEdges_iff_adj_idx.mpr ⟨r - 1, by omega, rfl⟩
        · have hre : Even r := Nat.not_odd_iff_even.mp hro
          have hlt : r + 1 < p.length := by
            by_contra hge; obtain ⟨m, hm'⟩ := hp_odd; obtain ⟨t, ht⟩ := hre; omega
          have hm1 := altPair_mem_even hpalt (i := r) hlt hre
          have heq := h1s.edge_unique hm hm1 hpe (Sym2.mem_mk_left _ _)
          rw [heq]; exact mem_listEdges_iff_adj_idx.mpr ⟨r, hlt, rfl⟩
      have hp_inc_M : ∀ (r : ℕ) (hr : r < p.length) (e : Sym2 V), e ∈ M \ M' → p[r] ∈ e → e ∈ listEdges p := by
        intro r hr e hm hpe
        by_cases hr0 : r = 0
        · subst hr0
          exact False.elim (hM_unc_x ⟨e, (Finset.mem_sdiff.mp hm).1, (list_head_eq_getElem0 hphead (by omega)) ▸ hpe⟩)
        · by_cases hrl : r = p.length - 1
          · subst hrl
            exact False.elim (hM_unc_a ⟨e, (Finset.mem_sdiff.mp hm).1, (list_last_eq_getElem hplast (by omega)) ▸ hpe⟩)
          · by_cases hro : Odd r
            · have hm1 := altPair_mem_odd hpalt (i := r) (by omega) hro
              have heq := h2s.edge_unique hm hm1 hpe (Sym2.mem_mk_left _ _)
              rw [heq]; exact mem_listEdges_iff_adj_idx.mpr ⟨r, by omega, rfl⟩
            · have ho' : Odd (r - 1) := by obtain ⟨m, hm'⟩ := Nat.not_odd_iff_even.mp hro; exact ⟨m - 1, by omega⟩
              have hm1 := altPair_mem_odd hpalt (i := r - 1) (by omega) ho'
              have hpr : p[r] ∈ s(p[r - 1]'(by omega), p[r - 1 + 1]'(by omega)) := by
                have : r - 1 + 1 = r := by omega
                simp [this]
              have heq := h2s.edge_unique hm hm1 hpe hpr
              rw [heq]; exact mem_listEdges_iff_adj_idx.mpr ⟨r - 1, by omega, rfl⟩
      -- Inductively prove `q[i] ∉ p` for all `i < q.length`!
      have hq_not_in_p : ∀ i (hi : i < q.length), q[i] ∉ p := by
        intro i
        induction i with
        | zero =>
          intro hi hy_in_p
          have hq0 : q[0] = y := list_head_eq_getElem0 hqhead (by omega)
          rw [hq0] at hy_in_p
          obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp hy_in_p
          by_cases hj0 : j = 0
          · subst hj0; exact hxy ((list_head_eq_getElem0 hphead (by omega)).symm.trans hjp)
          · by_cases hjl : j = p.length - 1
            · subst hjl; exact hya (hjp.symm.trans (list_last_eq_getElem hplast (by omega)))
            · by_cases hjo : Odd j
              · have he' : Even (j - 1) := by obtain ⟨m, hm⟩ := hjo; exact ⟨m, by omega⟩
                have hm := altPair_mem_even hpalt (i := j - 1) (by omega) he'
                exact hM'_unc_y ⟨_, (Finset.mem_sdiff.mp hm).1, by simp [show j - 1 + 1 = j by omega, hjp]⟩
              · have hm := altPair_mem_even hpalt (i := j) (by omega) (Nat.not_odd_iff_even.mp hjo)
                exact hM'_unc_y ⟨_, (Finset.mem_sdiff.mp hm).1, by simp [hjp]⟩
        | succ k ih =>
          intro hi hmem_p
          have hprev_not : q[k]'(by omega) ∉ p := ih (by omega)
          obtain ⟨r, hr, hpr⟩ := List.mem_iff_getElem.mp hmem_p
          have hedge_in_p : s(q[k]'(by omega), q[k + 1]) ∈ listEdges p := by
            by_cases hko : Odd k
            · exact hp_inc_M' r hr _ (altPair_mem_odd hqalt (by omega) hko) (by simp [hpr])
            · exact hp_inc_M r hr _ (altPair_mem_even hqalt (by omega) (Nat.not_odd_iff_even.mp hko)) (by simp [hpr])
          exact hprev_not (mem_vertices_of_mem_listEdges hedge_in_p (Sym2.mem_mk_left _ _))
      have hPQ_disj_V : ∀ w, w ∈ p → w ∉ q := fun w hwp hwq => by
        obtain ⟨i, hi, hiq⟩ := List.mem_iff_getElem.mp hwq
        exact hq_not_in_p i hi (hiq.symm ▸ hwp)
      have hPQ_disj_E : Disjoint (listEdges p).toFinset (listEdges q).toFinset := by
        rw [Finset.disjoint_left]; intro e hep heq
        obtain ⟨i, hi, rfl⟩ := mem_listEdges_iff_adj_idx.mp (List.mem_toFinset.mp heq)
        exact hq_not_in_p i (by omega) (mem_vertices_of_mem_listEdges (List.mem_toFinset.mp hep) (Sym2.mem_mk_left _ _))
      have hx_not_q : x.1 ∉ q := hPQ_disj_V x.1 (List.mem_iff_getElem.mpr ⟨0, by omega, list_head_eq_getElem0 hphead (by omega)⟩)
      have ha_not_q : a ∉ q := hPQ_disj_V a (List.mem_iff_getElem.mpr ⟨p.length - 1, by omega, list_last_eq_getElem hplast (by omega)⟩)
      have halt_Mq : IsAlternatingEdges M true (listEdges q) := by
        rw [isAlternatingEdges_iff_idx]; intro i hi; rw [listEdges_length] at hi
        rw [show (listEdges q)[i] = s(q[i], q[i + 1]) by simp [listEdges]]
        by_cases ho : Odd i
        · simp only [ho, decide_true, Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact (Finset.mem_sdiff.mp (altPair_mem_odd hqalt (by omega) ho)).2
        · simp only [ho, decide_false, Bool.xor_false, ↓reduceIte]
          exact (Finset.mem_sdiff.mp (altPair_mem_even hqalt (by omega) (Nat.not_odd_iff_even.mp ho))).1
      rcases hqstop with hT | ⟨hqev, hq_unc1⟩ | ⟨hqodd, hq_unc2⟩
      · simp at hT
      · -- Even `Q`: flip `M` along `Q` (still misses `x, a`, now misses `y`!), then insert `s(a, y)`!
        have hE_even : Even (listEdges q).length := by rw [listEdges_length]; exact hqev
        have hunc_M_eqv : ¬IsCovered M eqv := by
          intro ⟨e, heM, heqe⟩
          by_cases heM' : e ∈ M'
          · have ho_i : Odd (q.length - 2) := by obtain ⟨m, hm⟩ := hqev; exact ⟨m - 1, by omega⟩
            have hstep : q.length - 2 + 1 = q.length - 1 := by omega
            have hq1' : s(q[q.length - 2]'(by omega), eqv) ∈ M' \ M := by
              have := altPair_mem_odd hqalt (i := q.length - 2) (by omega) ho_i
              rwa [show q[q.length - 2 + 1]'(by omega) = eqv from by
                simp only [hstep]; exact list_last_eq_getElem hqlast (by omega)] at this
            have heq := hM'.1.edge_unique heM' (Finset.mem_sdiff.mp hq1').1 heqe (Sym2.mem_mk_right _ eqv)
            exact (Finset.mem_sdiff.mp hq1').2 (heq ▸ heM)
          · exact hq_unc1 ⟨e, Finset.mem_sdiff.mpr ⟨heM, heM'⟩, heqe⟩
        have ⟨hMQ, hMQ_card⟩ := altFlip_isMatching hM hqnd hq_chain hqne halt_Mq
          (fun _ _ => Or.inl rfl)
          (fun v hv => Or.inr ((Option.some.inj (hv.symm.trans hqlast)) ▸ hunc_M_eqv))
        simp only [Nat.not_odd_iff_even.mpr hE_even, ↓reduceIte] at hMQ_card
        have hunc_y_MQ : ¬IsCovered (symmDiff M (listEdges q).toFinset) y := fun hc => by
          have hdeg := symmDiff_listEdges_deg_int hqnd hqne halt_Mq
            (fun e he => by induction e using Sym2.ind with | h u v =>
              rw [Sym2.mk_isDiag_iff]; exact sym2_mem_edgeFinset_ne (listEdges_subset_edgeFinset hq_chain _ he)) y
          have hly := list_head_ne_last_of_nodup hqnd hq_len2 hqhead
          simp only [hq_len2, hqhead, hly, true_and, and_false, ↓reduceIte,
            hM.card_filter_eq_one_of_covered hM_cov_y] at hdeg
          have := hMQ.card_filter_eq_one_of_covered hc; omega
        have hunc_a_MQ : ¬IsCovered (symmDiff M (listEdges q).toFinset) a := fun ⟨e, he, hae⟩ => by
          rcases Finset.mem_symmDiff.mp he with ⟨heM, _⟩ | ⟨heq, _⟩
          · exact hM_unc_a ⟨e, heM, hae⟩
          · exact ha_not_q (mem_vertices_of_mem_listEdges (List.mem_toFinset.mp heq) hae)
        have hunc_x_MQ : ¬IsCovered (symmDiff M (listEdges q).toFinset) x.1 := fun ⟨e, he, hxe⟩ => by
          rcases Finset.mem_symmDiff.mp he with ⟨heM, _⟩ | ⟨heq, _⟩
          · exact hM_unc_x ⟨e, heM, hxe⟩
          · exact hx_not_q (mem_vertices_of_mem_listEdges (List.mem_toFinset.mp heq) hxe)
        let Mfinal := insert s(a, y) (symmDiff M (listEdges q).toFinset)
        have hMf := hMQ.insert_edge hay.symm hunc_a_MQ hunc_y_MQ
        have hnot_ay : s(a, y) ∉ symmDiff M (listEdges q).toFinset := fun h =>
          hunc_a_MQ ⟨s(a, y), h, Sym2.mem_mk_left a y⟩
        have hunc_x_f : ¬IsCovered Mfinal x.1 := by
          rintro ⟨e, he, hxe⟩
          rcases Finset.mem_insert.mp he with rfl | he'
          · rcases Sym2.mem_iff.mp hxe with h | h
            · exact hxa h
            · exact hxy h
          · exact hunc_x_MQ ⟨e, he', hxe⟩
        exact hx_notD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Mfinal,
          ⟨hMf, by change (insert s(a, y) (symmDiff M (listEdges q).toFinset)).card = matchingNumber G; rw [Finset.card_insert_of_notMem hnot_ay]; omega⟩, hunc_x_f⟩)
      · -- Odd `Q`: delete `E(P) ∪ E(Q)` from `M` and `M'`, apply Berge to find `R` disjoint from `P ∪ Q`!
        let M_res := M \ ((listEdges p).toFinset ∪ (listEdges q).toFinset)
        let M'_res := M' \ ((listEdges p).toFinset ∪ (listEdges q).toFinset)
        have hMres : IsMatching G M_res := hM.subset Finset.sdiff_subset
        have hM'res : IsMatching G M'_res := hM'.1.subset Finset.sdiff_subset
        have hcnt_alt : ∀ (M₁ M₂ : Finset (Sym2 V)) (s : List V),
            s.Nodup → AltPair (M₁ \ M₂) (M₂ \ M₁) true s → Odd (s.length - 1) →
            (M₂ ∩ (listEdges s).toFinset).card + 1 = (M₁ ∩ (listEdges s).toFinset).card := by
          intro M₁ M₂ s hsnd hsall hsodd
          have h1 : ∀ Mset, (Mset ∩ (listEdges s).toFinset).card =
              ((listEdges s).filter (fun e => e ∈ Mset)).length := fun Mset => by
            rw [← List.toFinset_card_of_nodup ((listEdges_nodup_of_nodup hsnd).filter _)]
            congr 1; ext e; simp [and_comm]
          rw [h1 M₁, h1 M₂]
          have hsum_idx : ∀ (k : ℕ), k ≤ (listEdges s).length →
              ((listEdges s).take k |>.filter (· ∈ M₁)).length =
              ((listEdges s).take k |>.filter (· ∈ M₂)).length + (if Odd k then 1 else 0) := by
            intro k; induction k with
            | zero => simp
            | succ k ihk =>
              intro hk
              rw [List.take_succ_eq_append_getElem (by omega), List.filter_append, List.filter_append,
                  List.length_append, List.length_append, ihk (by omega)]
              have hlen_s : k + 1 < s.length := by rw [listEdges_length] at hk; omega
              have hg : (listEdges s)[k]'(by omega) = s(s[k], s[k + 1]) := by simp [listEdges]
              by_cases ho : Odd k
              · have hm := altPair_mem_odd hsall hlen_s ho
                have hno : ¬Odd (k + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr ho
                simp [hg, (Finset.mem_sdiff.mp hm).1, (Finset.mem_sdiff.mp hm).2, ho, hno]
              · have hm := altPair_mem_even hsall hlen_s (Nat.not_odd_iff_even.mp ho)
                have ho' : Odd (k + 1) := by rw [Nat.odd_add_one]; exact ho
                simp [hg, (Finset.mem_sdiff.mp hm).1, (Finset.mem_sdiff.mp hm).2, ho, ho']
          have := hsum_idx (listEdges s).length le_rfl
          rw [List.take_length] at this
          simp only [show Odd (listEdges s).length by rw [listEdges_length]; exact hsodd, ↓reduceIte] at this
          omega
        have hcnt_P_M := hcnt_alt M' M p hpnd hpalt hp_odd
        have hcnt_Q_M := hcnt_alt M M' q hqnd hqalt hqodd
        have hres_lt : M_res.card < M'_res.card := by
          have hpart_card : ∀ Mset : Finset (Sym2 V),
              (Mset \ ((listEdges p).toFinset ∪ (listEdges q).toFinset)).card +
              (Mset ∩ (listEdges p).toFinset).card + (Mset ∩ (listEdges q).toFinset).card = Mset.card := by
            intro Mset
            have h1 := Finset.card_sdiff_add_card_inter Mset ((listEdges p).toFinset ∪ (listEdges q).toFinset)
            rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
              (hPQ_disj_E.mono Finset.inter_subset_right Finset.inter_subset_right)] at h1
            omega
          have hcp : M_res.card + (M ∩ (listEdges p).toFinset).card + (M ∩ (listEdges q).toFinset).card = M.card := hpart_card M
          have hcp' : M'_res.card + (M' ∩ (listEdges p).toFinset).card + (M' ∩ (listEdges q).toFinset).card = M'.card := hpart_card M'
          have hMM' : M.card + 1 = M'.card := by rw [hM_card, hM'.2]
          omega
        obtain ⟨r, hr_aug, hr_sub⟩ := exists_augmentingPath_in_symmDiff hMres hM'res hres_lt
        have hr_disj_PQ : ∀ e ∈ listEdges r, e ∉ (listEdges p).toFinset ∪ (listEdges q).toFinset := by
          intro e he hmem
          rcases Finset.mem_symmDiff.mp (hr_sub e he) with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact (Finset.mem_sdiff.mp h1).2 hmem
          · exact (Finset.mem_sdiff.mp h2).2 hmem
        have hr_end_in_M'res : ∀ v, (r.head? = some v ∨ r.getLast? = some v) → ∃ f ∈ M'_res, v ∈ f := by
          intro v hv; have hlr := hr_aug.2.2.1
          rcases hv with hh | hl
          · cases r with | nil => simp at hh | cons u us =>
            cases us with | nil => simp at hlr | cons w ws =>
            simp at hh; subst hh
            have h1 := (isAlternatingEdges_iff_idx.mp hr_aug.2.2.2.2.1) 0 (by simp)
            simp only [show ¬Odd (0 : ℕ) by decide, decide_false, Bool.xor_false, Bool.false_eq_true, ↓reduceIte] at h1
            rcases Finset.mem_symmDiff.mp (hr_sub s(u, w) (by simp)) with ⟨h_in, _⟩ | ⟨h_in, _⟩
            · exact False.elim (h1 h_in)
            · exact ⟨s(u, w), h_in, Sym2.mem_mk_left u w⟩
          · have hrl_eq := list_last_eq_getElem hl (by omega)
            have hno_l : ¬Odd (r.length - 2) := by obtain ⟨m, hm⟩ := hr_aug.2.2.2.1; intro ⟨t, ht⟩; omega
            have h1 := (isAlternatingEdges_iff_idx.mp hr_aug.2.2.2.2.1) (r.length - 2) (by rw [listEdges_length]; omega)
            simp only [hno_l, decide_false, Bool.xor_false, Bool.false_eq_true, ↓reduceIte] at h1
            have hmem_lr : (listEdges r)[r.length - 2]'(by rw [listEdges_length]; omega) =
                s(r[r.length - 2]'(by omega), r[r.length - 1]'(by omega)) := by
              simp [listEdges, show r.length - 2 + 1 = r.length - 1 by omega]
            rw [hmem_lr] at h1
            rcases Finset.mem_symmDiff.mp (hr_sub s(r[r.length - 2]'(by omega), r[r.length - 1]'(by omega))
              (by rw [← hmem_lr]; exact List.getElem_mem _)) with ⟨h_in, _⟩ | ⟨h_in, _⟩
            · exact False.elim (h1 h_in)
            · exact ⟨_, h_in, by rw [← hrl_eq]; exact Sym2.mem_mk_right _ _⟩
        have hr_disj_x : x.1 ∉ r := fun hxr => by
          obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.mp hxr
          have hlr := hr_aug.2.2.1
          have he_in : ∃ e ∈ listEdges r, x.1 ∈ e := by
            by_cases hlt : i + 1 < r.length
            · exact ⟨s(r[i], r[i + 1]), mem_listEdges_iff_adj_idx.mpr ⟨i, hlt, rfl⟩, by simp [hir]⟩
            · exact ⟨s(r[i - 1]'(by omega), r[i]), mem_listEdges_iff_adj_idx.mpr ⟨i - 1, by omega, by simp [show i - 1 + 1 = i by omega]⟩, by simp [hir]⟩
          obtain ⟨e, he, hxe⟩ := he_in
          have he_in_M'res : e ∈ M'_res := by
            rcases Finset.mem_symmDiff.mp (hr_sub e he) with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact False.elim (hM_unc_x ⟨e, (Finset.mem_sdiff.mp h1).1, hxe⟩)
            · exact h2
          have hxM' := altPair_mem_even hpalt (i := 0) (by omega) Even.zero
          have hp0 := list_head_eq_getElem0 hphead (by omega)
          have heq := hM'.1.edge_unique (Finset.mem_sdiff.mp he_in_M'res).1 (Finset.mem_sdiff.mp hxM').1
            hxe (by rw [hp0]; exact Sym2.mem_mk_left _ _)
          exact hr_disj_PQ e he (Finset.mem_union_left _ (List.mem_toFinset.mpr
            (heq ▸ mem_listEdges_iff_adj_idx.mpr ⟨0, by omega, rfl⟩)))
        have hr_alt_M : IsAlternatingEdges M false (listEdges r) := by
          rw [isAlternatingEdges_iff_idx]; intro i hi
          have h1 := (isAlternatingEdges_iff_idx.mp hr_aug.2.2.2.2.1) i hi
          by_cases ho : Odd i
          · simp only [ho, decide_true, Bool.false_xor, ↓reduceIte] at h1 ⊢
            exact (Finset.mem_sdiff.mp h1).1
          · simp only [ho, decide_false, Bool.false_xor, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            intro hM_e; exact h1 (Finset.mem_sdiff.mpr ⟨hM_e, hr_disj_PQ _ (List.getElem_mem hi)⟩)
        have hr_unc_M : ∀ v, (r.head? = some v ∨ r.getLast? = some v) → ¬IsCovered M v := by
          intro v hv ⟨e, heM, hve⟩
          have hv_unc_res : ¬IsCovered M_res v := hv.elim (hr_aug.2.2.2.2.2.1 v) (hr_aug.2.2.2.2.2.2 v)
          have he_in_PQ : e ∈ (listEdges p).toFinset ∪ (listEdges q).toFinset := by
            by_contra hnot; exact hv_unc_res ⟨e, Finset.mem_sdiff.mpr ⟨heM, hnot⟩, hve⟩
          obtain ⟨f, hf, hvf⟩ := hr_end_in_M'res v hv
          have hfM' := (Finset.mem_sdiff.mp hf).1
          have hv_cov_M'PQ : ∃ g' ∈ M' ∩ ((listEdges p).toFinset ∪ (listEdges q).toFinset), v ∈ g' := by
            rcases Finset.mem_union.mp he_in_PQ with hp_m | hq_m
            · obtain ⟨i, hi, heq⟩ := mem_listEdges_iff_adj_idx.mp (List.mem_toFinset.mp hp_m)
              have hio : Odd i := by
                by_contra hno
                exact (Finset.mem_sdiff.mp (altPair_mem_even hpalt hi (Nat.not_odd_iff_even.mp hno))).2 (heq ▸ heM)
              rw [heq, Sym2.mem_iff] at hve
              rcases hve with rfl | rfl
              · have he' : Even (i - 1) := by obtain ⟨m, hm⟩ := hio; exact ⟨m, by omega⟩
                have hm := altPair_mem_even hpalt (i := i - 1) (by omega) he'
                exact ⟨_, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hm).1, Finset.mem_union_left _
                  (List.mem_toFinset.mpr (mem_listEdges_iff_adj_idx.mpr ⟨i - 1, by omega, rfl⟩))⟩,
                  by have hi1 : 1 ≤ i := by obtain ⟨m, hm'⟩ := hio; omega
                     simp [show i - 1 + 1 = i by omega]⟩
              · have he' : Even (i + 1) := hio.add_odd odd_one
                have hlt_i : i + 1 + 1 < p.length := by
                  by_contra hge; obtain ⟨m, hm⟩ := hp_odd; obtain ⟨t, ht⟩ := hio; omega
                have hm := altPair_mem_even hpalt (i := i + 1) hlt_i he'
                exact ⟨_, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hm).1, Finset.mem_union_left _
                  (List.mem_toFinset.mpr (mem_listEdges_iff_adj_idx.mpr ⟨i + 1, hlt_i, rfl⟩))⟩,
                  Sym2.mem_mk_left _ _⟩
            · obtain ⟨i, hi, heq⟩ := mem_listEdges_iff_adj_idx.mp (List.mem_toFinset.mp hq_m)
              have hie : Even i := by
                by_contra hno
                exact (Finset.mem_sdiff.mp (altPair_mem_odd hqalt hi (Nat.not_even_iff_odd.mp hno))).2 (heq ▸ heM)
              rw [heq, Sym2.mem_iff] at hve
              rcases hve with rfl | rfl
              · rcases Nat.eq_zero_or_pos i with rfl | hpos
                · exact False.elim (hM'_unc_y ⟨f, hfM', (list_head_eq_getElem0 hqhead (by omega)) ▸ hvf⟩)
                · have ho' : Odd (i - 1) := by obtain ⟨m, hm⟩ := hie; exact ⟨m - 1, by omega⟩
                  have hm := altPair_mem_odd hqalt (i := i - 1) (by omega) ho'
                  exact ⟨_, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hm).1, Finset.mem_union_right _
                    (List.mem_toFinset.mpr (mem_listEdges_iff_adj_idx.mpr ⟨i - 1, by omega, rfl⟩))⟩,
                    by simp [show i - 1 + 1 = i by omega]⟩
              · by_cases hlast_i : i + 1 = q.length - 1
                · have heqv_eq : q[i + 1] = eqv := by
                    have := list_last_eq_getElem hqlast (by omega)
                    simp only [← hlast_i] at this; exact this
                  by_cases hfM : f ∈ M
                  · exact False.elim ((Finset.mem_sdiff.mp hf).2
                      ((hM.edge_unique hfM heM (heqv_eq ▸ hvf) (by rw [heq, ← heqv_eq]; exact Sym2.mem_mk_right _ _)) ▸ he_in_PQ))
                  · exact False.elim (hq_unc2 ⟨f, Finset.mem_sdiff.mpr ⟨hfM', hfM⟩, heqv_eq ▸ hvf⟩)
                · have ho' : Odd (i + 1) := by rw [Nat.odd_add_one]; exact Nat.not_odd_iff_even.mpr hie
                  have hm := altPair_mem_odd hqalt (i := i + 1) (by omega) ho'
                  exact ⟨_, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hm).1, Finset.mem_union_right _
                    (List.mem_toFinset.mpr (mem_listEdges_iff_adj_idx.mpr ⟨i + 1, by omega, rfl⟩))⟩,
                    Sym2.mem_mk_left _ _⟩
          obtain ⟨g', hg'int, hvg'⟩ := hv_cov_M'PQ
          have hfg := hM'.1.edge_unique hfM' (Finset.mem_inter.mp hg'int).1 hvf hvg'
          exact (Finset.mem_sdiff.mp hf).2 (hfg ▸ (Finset.mem_inter.mp hg'int).2)
        let Mfinal := symmDiff M (listEdges r).toFinset
        have ⟨hMf, hMf_card⟩ := altFlip_isMatching hM hr_aug.1 hr_aug.2.1
          (by intro h; have := hr_aug.2.2.1; simp [h] at this) hr_alt_M
          (fun u hu => Or.inr (hr_unc_M u (Or.inl hu)))
          (fun v hv => Or.inr (hr_unc_M v (Or.inr hv)))
        have hr_odd : Odd (listEdges r).length := by
          rw [listEdges_length]; have hlr2 := hr_aug.2.2.1; obtain ⟨m, hm⟩ := hr_aug.2.2.2.1; exact ⟨m - 1, by omega⟩
        simp only [hr_odd, Bool.false_eq_true, ↓reduceIte] at hMf_card
        have hunc_x_f : ¬IsCovered Mfinal x.1 := fun ⟨e, he, hxe⟩ => by
          rcases Finset.mem_symmDiff.mp he with ⟨heM, _⟩ | ⟨her, _⟩
          · exact hM_unc_x ⟨e, heM, hxe⟩
          · exact hr_disj_x (mem_vertices_of_mem_listEdges (List.mem_toFinset.mp her) hxe)
        exact hx_notD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Mfinal,
          ⟨hMf, by change (symmDiff M (listEdges r).toFinset).card = matchingNumber G; omega⟩, hunc_x_f⟩)
    · intro hxD
      obtain ⟨M, hM, hM_unc_x⟩ := (Finset.mem_filter.mp hxD).2
      have hM_cov_a : IsCovered M a := by
        by_contra h; exact ha_notD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, M, hM, h⟩)
      obtain ⟨e_a, heaM, hae⟩ := hM_cov_a
      let M₁ := M.erase e_a
      have hM₁_av : ∀ u ∈ ({a} : Finset V), ¬IsCovered M₁ u := fun u hu ⟨e, he, hue⟩ => by
        simp only [Finset.mem_singleton] at hu; subst hu
        exact (Finset.mem_erase.mp he).1 (hM.1.edge_unique (Finset.mem_erase.mp he).2 heaM hue hae)
      have ⟨hRl, hR⟩ := restrictDelMatching_lift (hM.1.erase_edge e_a) hM₁_av
      have hR_card : (restrictDelMatching {a} M₁).card = matchingNumber Ga := by
        have hM_eq : M.card = matchingNumber G := hM.2
        have : (restrictDelMatching {a} M₁).card + 1 = M.card := by
          rw [← liftDelMatching_card {a}, hRl, Finset.card_erase_of_mem heaM]
          have := Finset.card_pos.mpr ⟨_, heaM⟩; omega
        omega
      have hR_unc_x : ¬IsCovered (restrictDelMatching {a} M₁) x := fun hc => by
        obtain ⟨e, he, hxe⟩ := liftDelMatching_covered.mpr hc
        rw [hRl] at he
        exact hM_unc_x ⟨e, (Finset.mem_erase.mp he).2, hxe⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, restrictDelMatching {a} M₁, ⟨hR, hR_card⟩, hR_unc_x⟩
  have hA_iff : ∀ x : {v : V // v ∉ ({a} : Finset V)}, x ∈ geA Ga ↔ x.1 ∈ geA G := by
    intro x
    simp only [geA, Finset.mem_filter, Finset.mem_univ, true_and, hD_iff]
    constructor
    · rintro ⟨hnotD, u, huD, hadj⟩
      exact ⟨hnotD, u.1, huD, hadj⟩
    · rintro ⟨hnotD, u, huD, hadj⟩
      have hua : u ∉ ({a} : Finset V) := by
        simp only [Finset.mem_singleton]; intro h; subst h; exact ha_notD huD
      exact ⟨hnotD, ⟨u, hua⟩, huD, hadj⟩
  have hC_iff : ∀ x : {v : V // v ∉ ({a} : Finset V)}, x ∈ geC Ga ↔ x.1 ∈ geC G := by
    intro x
    simp only [geC, Finset.mem_filter, Finset.mem_univ, true_and, hD_iff, hA_iff]
  exact ⟨hnu, hD_iff, hA_iff, hC_iff⟩

/-- Iterated stability: deleting any subset `S ⊆ A(G)` lowers `ν` by `|S|` and preserves `D`,
`A \ S`, and `C`. -/
private lemma ge_stability_subset (G : SimpleGraph V) (S : Finset V) (hS : S ⊆ geA G) :
    let GS := deleteVerts G S
    matchingNumber GS + S.card = matchingNumber G ∧
    (∀ x : {v : V // v ∉ S}, x ∈ geD GS ↔ x.1 ∈ geD G) ∧
    (∀ x : {v : V // v ∉ S}, x ∈ geA GS ↔ x.1 ∈ geA G) ∧
    (∀ x : {v : V // v ∉ S}, x ∈ geC GS ↔ x.1 ∈ geC G) := by
  induction hn : S.card generalizing S with
  | zero =>
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hn
    subst hS0
    let e : deleteVerts G ∅ ≃g G :=
      { toFun := Subtype.val
        invFun := fun v => ⟨v, by simp⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have hnu : matchingNumber (deleteVerts G ∅) = matchingNumber G := by
      apply le_antisymm
      · obtain ⟨M, hM, hcard⟩ := exists_isMaxMatching (deleteVerts G ∅)
        have hL := liftDelMatching_isMatching hM
        rw [← hcard, ← liftDelMatching_card ∅ M]
        exact hL.card_le_matchingNumber
      · obtain ⟨M, hM, hcard⟩ := exists_isMaxMatching G
        have ⟨hRl, hR⟩ := restrictDelMatching_lift (U := ∅) hM (by simp)
        rw [← hcard, ← hRl, liftDelMatching_card ∅ (restrictDelMatching ∅ M)]
        exact hR.card_le_matchingNumber
    have hD : ∀ x : {v : V // v ∉ (∅ : Finset V)}, x ∈ geD (deleteVerts G ∅) ↔ x.1 ∈ geD G := by
      intro x; simp only [geD, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨M, hM, hunc⟩
        exact ⟨liftDelMatching ∅ M, ⟨liftDelMatching_isMatching hM.1, by rw [liftDelMatching_card, hM.2, hnu]⟩,
          fun hc => hunc (liftDelMatching_covered.mp hc)⟩
      · rintro ⟨M, hM, hunc⟩
        have ⟨hRl, hR⟩ := restrictDelMatching_lift (U := ∅) hM.1 (by simp)
        refine ⟨restrictDelMatching ∅ M, ⟨hR, by rw [← liftDelMatching_card ∅, hRl, hM.2, hnu]⟩,
          fun hc => hunc (by rw [← hRl]; exact liftDelMatching_covered.mpr hc)⟩
    have hA : ∀ x : {v : V // v ∉ (∅ : Finset V)}, x ∈ geA (deleteVerts G ∅) ↔ x.1 ∈ geA G := by
      intro x; simp only [geA, Finset.mem_filter, Finset.mem_univ, true_and, hD]
      exact ⟨fun ⟨h1, u, h2, h3⟩ => ⟨h1, u.1, h2, h3⟩,
             fun ⟨h1, u, h2, h3⟩ => ⟨h1, ⟨u, by simp⟩, h2, h3⟩⟩
    have hC : ∀ x : {v : V // v ∉ (∅ : Finset V)}, x ∈ geC (deleteVerts G ∅) ↔ x.1 ∈ geC G := by
      intro x; simp only [geC, Finset.mem_filter, Finset.mem_univ, true_and, hD, hA]
    exact ⟨by simpa using hnu, hD, hA, hC⟩
  | succ k ih =>
    obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let S' := S.erase a
    have hS'_sub : S' ⊆ geA G := (Finset.erase_subset a S).trans hS
    have hS'_card : S'.card = k := by rw [Finset.card_erase_of_mem haS]; omega
    obtain ⟨hnu1, hD1, hA1, hC1⟩ := ih S' hS'_sub hS'_card
    have ha_notS' : a ∉ S' := Finset.notMem_erase a S
    have ha_in_A' : (⟨a, ha_notS'⟩ : {v : V // v ∉ S'}) ∈ geA (deleteVerts G S') :=
      (hA1 ⟨a, ha_notS'⟩).mpr (hS haS)
    obtain ⟨hnu2, hD2, hA2, hC2⟩ := ge_stability_step (deleteVerts G S') ha_in_A'
    -- Isomorphism between `deleteVerts (deleteVerts G S') {⟨a, ha_notS'⟩}` and `deleteVerts G S`.
    let e : deleteVerts (deleteVerts G S') {⟨a, ha_notS'⟩} ≃g deleteVerts G S :=
      { toFun := fun ⟨⟨v, hvS'⟩, hva⟩ => ⟨v, fun hvS => by
          by_cases h : v = a
          · subst h; exact hva (Finset.mem_singleton_self _)
          · exact hvS' (Finset.mem_erase.mpr ⟨h, hvS⟩)⟩
        invFun := fun ⟨v, hvS⟩ => ⟨⟨v, fun h => hvS (Finset.erase_subset a S h)⟩,
          fun h => hvS (by
            simp only [Finset.mem_singleton] at h
            have hva : v = a := congrArg (fun t : {w : V // w ∉ S'} => t.1) h
            exact hva ▸ haS)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_rel_iff' := Iff.rfl }
    have hnu_iso : matchingNumber (deleteVerts G S) =
        matchingNumber (deleteVerts (deleteVerts G S') {⟨a, ha_notS'⟩}) := by
      apply le_antisymm
      · obtain ⟨M, hM, hc⟩ := exists_isMaxMatching (deleteVerts G S)
        let M' := M.image (Sym2.map e.symm)
        have hM' : IsMatching (deleteVerts (deleteVerts G S') {⟨a, ha_notS'⟩}) M' := by
          refine ⟨fun f hf => ?_, fun w => Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => ?_⟩
          · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
            induction g using Sym2.ind with | h x y =>
            have hadj : (deleteVerts G S).Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using hM.1 hg
            simpa [sym2_map_pair_eq, SimpleGraph.mem_edgeFinset] using e.symm.map_rel_iff.mpr hadj
          · obtain ⟨h1, hw1⟩ := Finset.mem_filter.mp hf₁
            obtain ⟨h2, hw2⟩ := Finset.mem_filter.mp hf₂
            obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp h2
            obtain ⟨x₁, hx₁, hxw₁⟩ := Sym2.mem_map.mp hw1
            obtain ⟨x₂, hx₂, hxw₂⟩ := Sym2.mem_map.mp hw2
            have hx : x₁ = x₂ := e.symm.injective (hxw₁.trans hxw₂.symm); subst hx
            rw [hM.edge_unique hg₁ hg₂ hx₁ hx₂]
        have hcard' : M'.card = M.card := Finset.card_image_of_injective _ (Sym2.map.injective e.symm.injective)
        rw [← hc, ← hcard']; exact hM'.card_le_matchingNumber
      · obtain ⟨M, hM, hc⟩ := exists_isMaxMatching (deleteVerts (deleteVerts G S') {⟨a, ha_notS'⟩})
        let M' := M.image (Sym2.map e)
        have hM' : IsMatching (deleteVerts G S) M' := by
          refine ⟨fun f hf => ?_, fun w => Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => ?_⟩
          · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
            induction g using Sym2.ind with | h x y =>
            have hadj := by simpa [SimpleGraph.mem_edgeFinset] using hM.1 hg
            simpa [sym2_map_pair_eq, SimpleGraph.mem_edgeFinset] using e.map_rel_iff.mpr hadj
          · obtain ⟨h1, hw1⟩ := Finset.mem_filter.mp hf₁
            obtain ⟨h2, hw2⟩ := Finset.mem_filter.mp hf₂
            obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp h2
            obtain ⟨x₁, hx₁, hxw₁⟩ := Sym2.mem_map.mp hw1
            obtain ⟨x₂, hx₂, hxw₂⟩ := Sym2.mem_map.mp hw2
            have hx : x₁ = x₂ := e.injective (hxw₁.trans hxw₂.symm); subst hx
            rw [hM.edge_unique hg₁ hg₂ hx₁ hx₂]
        have hcard' : M'.card = M.card := Finset.card_image_of_injective _ (Sym2.map.injective e.injective)
        rw [← hc, ← hcard']; exact hM'.card_le_matchingNumber
    have hD_iso : ∀ x : {v : V // v ∉ S}, x ∈ geD (deleteVerts G S) ↔
        e.symm x ∈ geD (deleteVerts (deleteVerts G S') {⟨a, ha_notS'⟩}) := by
      intro x; simp only [geD, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨M, hM, hunc⟩
        let M' := M.image (Sym2.map e.symm)
        refine ⟨M', ⟨⟨fun f hf => ?_, fun w => Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => ?_⟩, ?_⟩, ?_⟩
        · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
          induction g using Sym2.ind with | h u v =>
          simpa [sym2_map_pair_eq, SimpleGraph.mem_edgeFinset] using e.symm.map_rel_iff.mpr (by simpa [SimpleGraph.mem_edgeFinset] using hM.1.1 hg)
        · obtain ⟨h1, hw1⟩ := Finset.mem_filter.mp hf₁
          obtain ⟨h2, hw2⟩ := Finset.mem_filter.mp hf₂
          obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp h2
          obtain ⟨x₁, hx₁, hxw₁⟩ := Sym2.mem_map.mp hw1
          obtain ⟨x₂, hx₂, hxw₂⟩ := Sym2.mem_map.mp hw2
          have hx : x₁ = x₂ := e.symm.injective (hxw₁.trans hxw₂.symm); subst hx
          rw [hM.1.edge_unique hg₁ hg₂ hx₁ hx₂]
        · rw [Finset.card_image_of_injective _ (Sym2.map.injective e.symm.injective), hM.2, hnu_iso]
        · rintro ⟨f, hf, hxf⟩
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
          obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.mp hxf
          exact hunc ⟨g, hg, (e.symm.injective hyx) ▸ hy⟩
      · rintro ⟨M, hM, hunc⟩
        let M' := M.image (Sym2.map e)
        refine ⟨M', ⟨⟨fun f hf => ?_, fun w => Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => ?_⟩, ?_⟩, ?_⟩
        · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
          induction g using Sym2.ind with | h u v =>
          simpa [sym2_map_pair_eq, SimpleGraph.mem_edgeFinset] using e.map_rel_iff.mpr (by simpa [SimpleGraph.mem_edgeFinset] using hM.1.1 hg)
        · obtain ⟨h1, hw1⟩ := Finset.mem_filter.mp hf₁
          obtain ⟨h2, hw2⟩ := Finset.mem_filter.mp hf₂
          obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp h2
          obtain ⟨x₁, hx₁, hxw₁⟩ := Sym2.mem_map.mp hw1
          obtain ⟨x₂, hx₂, hxw₂⟩ := Sym2.mem_map.mp hw2
          have hx : x₁ = x₂ := e.injective (hxw₁.trans hxw₂.symm); subst hx
          rw [hM.1.edge_unique hg₁ hg₂ hx₁ hx₂]
        · rw [Finset.card_image_of_injective _ (Sym2.map.injective e.injective), hM.2, hnu_iso]
        · rintro ⟨f, hf, hxf⟩
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
          obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.mp hxf
          exact hunc ⟨g, hg, (show y = e.symm x by rw [← hyx]; exact (e.symm_apply_apply y).symm) ▸ hy⟩
    have hD_fin : ∀ x : {v : V // v ∉ S}, x ∈ geD (deleteVerts G S) ↔ x.1 ∈ geD G := fun x =>
      (hD_iso x).trans ((hD2 (e.symm x)).trans (hD1 (e.symm x).1))
    have hA_fin : ∀ x : {v : V // v ∉ S}, x ∈ geA (deleteVerts G S) ↔ x.1 ∈ geA G := fun x => by
      simp only [geA, Finset.mem_filter, Finset.mem_univ, true_and, hD_fin]
      constructor
      · rintro ⟨hnotD, u, huD, hadj⟩; exact ⟨hnotD, u.1, huD, hadj⟩
      · rintro ⟨hnotD, u, huD, hadj⟩
        have hu_notS : u ∉ S := fun huS =>
          Finset.disjoint_left.mp (ge_partition G).1 huD (hS huS)
        exact ⟨hnotD, ⟨u, hu_notS⟩, huD, hadj⟩
    have hC_fin : ∀ x : {v : V // v ∉ S}, x ∈ geC (deleteVerts G S) ↔ x.1 ∈ geC G := fun x => by
      simp only [geC, Finset.mem_filter, Finset.mem_univ, true_and, hD_fin, hA_fin]
    exact ⟨by omega, hD_fin, hA_fin, hC_fin⟩

/-- If every vertex of a connected graph `H` lies in `D(H)`, then `H` is factor-critical! -/
private lemma isFactorCritical_of_connected_geD_eq_univ {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hconn : H.Connected) (hD : ∀ w : W, w ∈ geD H) :
    IsFactorCritical H := by
  refine ⟨hconn.nonempty, ?_⟩
  -- First prove `2 * matchingNumber H + 1 = Fintype.card W` using Tutte–Berge!
  have hdef1 : 2 * matchingNumber H + 1 = Fintype.card W := by
    obtain ⟨U, hU⟩ := tutte_berge_formula H
    by_cases hU0 : U = ∅
    · subst hU0
      have hle1 : oddComponents (deleteVerts H ∅) ≤ 1 := by
        have hconn' : (deleteVerts H ∅).Connected :=
          @SimpleGraph.Connected.mk _ _
            (fun u v => by
              obtain ⟨p⟩ := hconn u.1 v.1
              let ι : H →g deleteVerts H ∅ := ⟨fun w => ⟨w, by simp⟩, fun h => h⟩
              exact ⟨p.map ι⟩)
            ⟨⟨hconn.nonempty.some, by simp⟩⟩
        exact oddComponents_le_one_of_connected hconn'
      simp only [Finset.card_empty, add_zero] at hU
      have hne0 : oddComponents (deleteVerts H ∅) ≠ 0 := by
        intro hz
        have hPM : HasPerfectMatching H :=
          (hasPerfectMatching_iff_two_mul_matchingNumber_eq H).mpr (by omega)
        obtain ⟨M, hM⟩ := hPM
        obtain ⟨v⟩ := hconn.nonempty
        obtain ⟨M', hM', hunc⟩ := (Finset.mem_filter.mp (hD v)).2
        have hPM' : IsPerfectMatching H M' :=
          isPerfectMatching_iff_two_mul_card_eq.mpr ⟨hM'.1, by rw [hM'.2, ← hM.isMaxMatching.2]; exact (isPerfectMatching_iff_two_mul_card_eq.mp hM).2⟩
        exact hunc (hPM'.2 v)
      omega
    · exfalso
      obtain ⟨u, huU⟩ := Finset.nonempty_iff_ne_empty.mpr hU0
      obtain ⟨M, hM, hM_unc_u⟩ := (Finset.mem_filter.mp (hD u)).2
      -- Refine `tutte_berge_weak`: since `u ∈ U` is unmatched, at most `|U| - 1` vertices of `U` match to odd comps,
      -- and `u` itself adds `+1` to unmatched vertices!
      let odds := Finset.univ.filter (fun C : (deleteVerts H U).ConnectedComponent =>
        Odd (compVerts (deleteVerts H U) C).card)
      let unm := Finset.univ \ coveredVerts M
      have hcomp_cnt : ∀ C ∈ odds,
          let SC := (compVerts (deleteVerts H U) C).image Subtype.val
          1 ≤ (SC ∩ unm).card + (M ∩ betweenEdges H SC U).card := by
        intro C hC SC
        rcases oddComp_has_unmatched_or_edge_to_U hM.1 (Finset.mem_filter.mp hC).2 with
          ⟨v, hvS, hunc⟩ | ⟨e, heM, heB⟩
        · have : 0 < (SC ∩ unm).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvS, by simp [unm, coveredVerts, hunc]⟩⟩
          omega
        · have : 0 < (M ∩ betweenEdges H SC U).card :=
            Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨heM, heB⟩⟩
          omega
      have hdisj_S : ∀ C₁ ∈ odds, ∀ C₂ ∈ odds, C₁ ≠ C₂ →
          Disjoint ((compVerts (deleteVerts H U) C₁).image Subtype.val)
                   ((compVerts (deleteVerts H U) C₂).image Subtype.val) := by
        intro C₁ _ C₂ _ hne
        rw [Finset.disjoint_left]; intro v h1 h2
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp h2
        have hx : x₁ = x₂ := Subtype.ext heq.symm; subst hx
        exact hne ((mem_compVerts.mp hx₁).symm.trans (mem_compVerts.mp hx₂))
      have hsum1 : ∑ C ∈ odds, ((compVerts (deleteVerts H U) C).image Subtype.val ∩ unm).card ≤
          (unm.erase u).card := by
        rw [← Finset.card_biUnion (fun C₁ h1 C₂ h2 hne =>
          (hdisj_S C₁ h1 C₂ h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left)]
        refine Finset.card_le_card (Finset.biUnion_subset.mpr fun C _ v hv => ?_)
        obtain ⟨hvS, hvU⟩ := Finset.mem_inter.mp hv
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hvS
        exact Finset.mem_erase.mpr ⟨fun h => x.2 (h ▸ huU), hvU⟩
      have hsum2 :
          ∑ C ∈ odds, (M ∩ betweenEdges H ((compVerts (deleteVerts H U) C).image Subtype.val) U).card ≤
          (U.erase u).card := by
        have hdisj_E : ∀ C₁ ∈ odds, ∀ C₂ ∈ odds, C₁ ≠ C₂ →
            Disjoint (M ∩ betweenEdges H ((compVerts (deleteVerts H U) C₁).image Subtype.val) U)
                     (M ∩ betweenEdges H ((compVerts (deleteVerts H U) C₂).image Subtype.val) U) := by
          intro C₁ h1 C₂ h2 hne
          rw [Finset.disjoint_left]; intro e he1 he2
          obtain ⟨_, u₁, hu₁, w₁, hw₁, rfl⟩ := mem_betweenEdges.mp (Finset.mem_inter.mp he1).2
          obtain ⟨_, u₂, hu₂, w₂, hw₂, heq⟩ := mem_betweenEdges.mp (Finset.mem_inter.mp he2).2
          have hu1_nU : u₁ ∉ U := by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu₁; exact x.2
          rcases Sym2.eq_iff.mp heq with ⟨hu, _⟩ | ⟨hu, _⟩
          · exact Finset.disjoint_left.mp (hdisj_S C₁ h1 C₂ h2 hne) hu₁ (hu ▸ hu₂)
          · exact hu1_nU (hu ▸ hw₂)
        rw [← Finset.card_biUnion hdisj_E]
        let E := odds.biUnion fun C =>
          M ∩ betweenEdges H ((compVerts (deleteVerts H U) C).image Subtype.val) U
        have hE_sub : E ⊆ M := Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left
        calc E.card
            = ∑ _e ∈ E, 1 := by simp
          _ ≤ ∑ e ∈ E, ((U.erase u).filter (fun w => w ∈ e)).card := Finset.sum_le_sum fun e he => by
              obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
              obtain ⟨heM, heB⟩ := Finset.mem_inter.mp heC
              obtain ⟨_, _, _, w, hwU, rfl⟩ := mem_betweenEdges.mp heB
              have hwu : w ≠ u := fun h => hM_unc_u ⟨s(_, w), heM, by simp [h]⟩
              exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwu, hwU⟩, Sym2.mem_mk_right _ w⟩⟩
          _ = ∑ e ∈ E, ∑ w ∈ U.erase u, if w ∈ e then 1 else 0 := Finset.sum_congr rfl fun _ _ => by simp
          _ = ∑ w ∈ U.erase u, ∑ e ∈ E, if w ∈ e then 1 else 0 := Finset.sum_comm
          _ ≤ ∑ w ∈ U.erase u, ∑ e ∈ M, if w ∈ e then 1 else 0 :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset hE_sub
          _ = ∑ w ∈ U.erase u, (M.filter (fun e => w ∈ e)).card := Finset.sum_congr rfl fun _ _ => by simp
          _ ≤ ∑ _w ∈ U.erase u, 1 := Finset.sum_le_sum fun w _ => hM.1.2 w
          _ = (U.erase u).card := by simp
      have hsum_ge : odds.card ≤ (unm.erase u).card + (U.erase u).card := by
        calc odds.card = ∑ _C ∈ odds, 1 := by simp
          _ ≤ ∑ C ∈ odds, (((compVerts (deleteVerts H U) C).image Subtype.val ∩ unm).card +
                (M ∩ betweenEdges H ((compVerts (deleteVerts H U) C).image Subtype.val) U).card) :=
              Finset.sum_le_sum hcomp_cnt
          _ = _ := Finset.sum_add_distrib
          _ ≤ _ := add_le_add hsum1 hsum2
      have hu_unm : u ∈ unm := by simp [unm, coveredVerts, hM_unc_u]
      have hunm_card : unm.card = Fintype.card W - 2 * M.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hM.1.card_coveredVerts]
      rw [Finset.card_erase_of_mem hu_unm, Finset.card_erase_of_mem huU] at hsum_ge
      have hpos_unm : 0 < unm.card := Finset.card_pos.mpr ⟨u, hu_unm⟩
      have hpos_U : 0 < U.card := Finset.card_pos.mpr ⟨u, huU⟩
      have hle_W := hM.1.two_mul_card_le
      have hodds_eq : odds.card = oddComponents (deleteVerts H U) := rfl
      rw [hM.2] at hunm_card hle_W
      omega
  intro v
  obtain ⟨M, hM, hM_unc_v⟩ := (Finset.mem_filter.mp (hD v)).2
  have ⟨hRl, hR⟩ := restrictDelMatching_lift (U := {v}) hM.1 (fun u hu => by
    simp only [Finset.mem_singleton] at hu; exact hu ▸ hM_unc_v)
  have hRcard : 2 * (restrictDelMatching {v} M).card = Fintype.card {w : W // w ∉ ({v} : Finset W)} := by
    rw [← liftDelMatching_card {v}, hRl, hM.2, card_vertDel, Finset.card_singleton]; omega
  exact ⟨restrictDelMatching {v} M, isPerfectMatching_iff_two_mul_card_eq.mpr ⟨hR, hRcard⟩⟩

/-- **Gallai–Edmonds Structure Theorem (1964/1965):**
For every finite simple graph `G`, with `D = geD G`, `A = geA G`, `C = geC G`:
1. `V = D ⊔ A ⊔ C` and no edge joins `D` to `C`.
2. Every connected component of `G[D]` is factor-critical (hence has odd cardinality).
3. `G[C]` has a perfect matching.
4. `A` attains the Tutte–Berge minimum:
   `2 * matchingNumber G + oddComponents (deleteVerts G A) = Fintype.card V + A.card`.
5. Every maximum matching `M` of `G` covers all of `A` and `C`, contains no edge inside `A` or
   between `A` and `C`, matches the vertices of `A` into distinct components of `G[D]`, and leaves
   exactly one vertex unmatched in each remaining component of `G[D]` (and zero in components
   matched to `A`). -/
theorem gallai_edmonds_structure (G : SimpleGraph V) :
    let D := geD G
    let A := geA G
    let C := geC G
    let GA := deleteVerts G A
    (Disjoint D A ∧ Disjoint D C ∧ Disjoint A C ∧ D ∪ A ∪ C = Finset.univ ∧
      ∀ u ∈ D, ∀ v ∈ C, ¬G.Adj u v) ∧
    (∀ K : (G.induce (D : Set V)).ConnectedComponent,
      IsFactorCritical ((G.induce (D : Set V)).induce {x | (G.induce (D : Set V)).connectedComponentMk x = K})) ∧
    HasPerfectMatching (G.induce (C : Set V)) ∧
    (2 * matchingNumber G + oddComponents GA = Fintype.card V + A.card) ∧
    (∀ M : Finset (Sym2 V), IsMaxMatching G M →
      (∀ v ∈ A ∪ C, IsCovered M v) ∧
      (∀ e ∈ M, e ∉ innerEdges G A ∧ e ∉ betweenEdges G A C) ∧
      (∀ K : (G.induce (D : Set V)).ConnectedComponent,
        let SK := (compVerts (G.induce (D : Set V)) K).image Subtype.val
        (SK.filter (fun v => ¬IsCovered M v)).card + (M ∩ betweenEdges G SK A).card = 1)) := by
  intro D A C GA
  obtain ⟨hDA, hDC, hAC, huniv⟩ := ge_partition G
  obtain ⟨hnuA, hDA_iff, _, hCA_iff⟩ := ge_stability_subset G A (Finset.Subset.refl A)
  -- Helper: any vertex `x` of `GA` lies in `D` or `C` (and there are no edges between `D` and `C`).
  have hGA_part : ∀ x : {v : V // v ∉ A}, x.1 ∈ D ∨ x.1 ∈ C := fun x => by
    have hx : x.1 ∈ D ∪ A ∪ C := huniv ▸ Finset.mem_univ x.1
    rcases Finset.mem_union.mp hx with h1 | hC
    · rcases Finset.mem_union.mp h1 with hD | hA
      · exact Or.inl hD
      · exact False.elim (x.2 hA)
    · exact Or.inr hC
  -- Property 3: `G[C]` has a perfect matching!
  have hC_PM : HasPerfectMatching (G.induce (C : Set V)) := by
    obtain ⟨MGA, hMGA, hMGA_card⟩ := exists_isMaxMatching GA
    have hcov_C : ∀ x : {v : V // v ∉ A}, x.1 ∈ C → IsCovered MGA x := by
      intro x hxC
      by_contra hunc
      have hxD : x ∈ geD GA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, MGA, ⟨hMGA, hMGA_card⟩, hunc⟩
      exact Finset.disjoint_left.mp hDC ((hDA_iff x).mp hxD) hxC
    -- Restrict `MGA` to edges inside `C`!
    let MC : Finset (Sym2 (C : Set V)) := Finset.univ.filter fun e =>
      e.map (fun y => (⟨y.1, Finset.disjoint_right.mp hAC y.2⟩ : {v : V // v ∉ A})) ∈ MGA
    refine ⟨MC, ⟨fun e he => ?_, fun y => Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_⟩, fun y => ?_⟩
    · have hm := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with | h u v =>
      have hadj : GA.Adj ⟨u.1, Finset.disjoint_right.mp hAC u.2⟩ ⟨v.1, Finset.disjoint_right.mp hAC v.2⟩ :=
        SimpleGraph.mem_edgeFinset.mp (hMGA.1 hm)
      exact SimpleGraph.mem_edgeFinset.mpr hadj
    · obtain ⟨h1, hy1⟩ := Finset.mem_filter.mp he₁
      obtain ⟨h2, hy2⟩ := Finset.mem_filter.mp he₂
      have hinj : Function.Injective (fun z : (C : Set V) => (⟨z.1, Finset.disjoint_right.mp hAC z.2⟩ : {v : V // v ∉ A})) :=
        fun z₁ z₂ h => Subtype.ext (congrArg (fun t : {v : V // v ∉ A} => t.1) h)
      have heq := hMGA.edge_unique (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        (sym2_mem_map_of_mem _ hy1) (sym2_mem_map_of_mem _ hy2)
      exact Sym2.map.injective hinj heq
    · let y' : {v : V // v ∉ A} := ⟨y.1, Finset.disjoint_right.mp hAC y.2⟩
      obtain ⟨e, he, hye⟩ := hcov_C y' y.2
      induction e using Sym2.ind with | h u v =>
      have hadj : G.Adj u.1 v.1 := SimpleGraph.mem_edgeFinset.mp (hMGA.1 he)
      have huC : u.1 ∈ C := by
        rcases Sym2.mem_iff.mp hye with h | h
        · rw [← show y.1 = u.1 from congrArg (fun t : {w : V // w ∉ A} => t.1) h]; exact y.2
        · rcases hGA_part u with huD | huC'
          · exact False.elim (ge_no_edge_D_C G huD (by rw [← show y.1 = v.1 from congrArg (fun t : {w : V // w ∉ A} => t.1) h]; exact y.2) hadj)
          · exact huC'
      have hvC : v.1 ∈ C := by
        rcases Sym2.mem_iff.mp hye with h | h
        · rcases hGA_part v with hvD | hvC'
          · exact False.elim (ge_no_edge_D_C G hvD (by rw [← show y.1 = u.1 from congrArg (fun t : {w : V // w ∉ A} => t.1) h]; exact y.2) hadj.symm)
          · exact hvC'
        · rw [← show y.1 = v.1 from congrArg (fun t : {w : V // w ∉ A} => t.1) h]; exact y.2
      refine ⟨s(⟨u.1, huC⟩, ⟨v.1, hvC⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [sym2_map_pair_eq] using he⟩, ?_⟩
      rcases Sym2.mem_iff.mp hye with h | h
      · have heq : (⟨u.1, huC⟩ : (C : Set V)) = y := Subtype.ext (congrArg (fun t : {w : V // w ∉ A} => t.1) h).symm
        exact heq ▸ Sym2.mem_mk_left _ _
      · have heq : (⟨v.1, hvC⟩ : (C : Set V)) = y := Subtype.ext (congrArg (fun t : {w : V // w ∉ A} => t.1) h).symm
        exact heq ▸ Sym2.mem_mk_right _ _
  -- Property 2: every connected component `K` of `G[D]` is factor-critical!
  have hK_fc : ∀ K : (G.induce (D : Set V)).ConnectedComponent,
      IsFactorCritical ((G.induce (D : Set V)).induce {x | (G.induce (D : Set V)).connectedComponentMk x = K}) := by
    intro K
    let GD := G.induce (D : Set V)
    let GK := GD.induce {x | GD.connectedComponentMk x = K}
    have hGK_conn : GK.Connected := by
      obtain ⟨r, hr⟩ := K.exists_rep
      have hne_GK : Nonempty {x : (D : Set V) // GD.connectedComponentMk x = K} := ⟨⟨r, hr⟩⟩
      have hpre : GK.Preconnected := fun u v => by
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (u.2.trans v.2.symm)
        have hwalk : ∀ {a b : (D : Set V)} (w : GD.Walk a b) (ha : GD.connectedComponentMk a = K),
            ∃ w' : GK.Walk ⟨a, ha⟩ ⟨b, (SimpleGraph.ConnectedComponent.sound w.reachable).symm.trans ha⟩, True := by
          intro a b w ha; induction w with
          | nil => exact ⟨SimpleGraph.Walk.nil, trivial⟩
          | @cons a b c hab w' ih =>
            have hb : GD.connectedComponentMk b = K := (adj_same_comp hab).symm.trans ha
            have hstep : GK.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
            exact ⟨SimpleGraph.Walk.cons hstep (ih hb).choose, trivial⟩
        exact ⟨(hwalk p u.2).choose⟩
      exact @SimpleGraph.Connected.mk _ _ hpre hne_GK
    -- Every vertex `w` of `GK` lies in `geD GK` (restrict a max matching of `GA` missing `w`!).
    have hGK_D : ∀ w : {x : (D : Set V) // GD.connectedComponentMk x = K}, w ∈ geD GK := by
      intro w
      let wA : {v : V // v ∉ A} := ⟨w.1.1, Finset.disjoint_left.mp hDA w.1.2⟩
      obtain ⟨MGA, hMGA, hMGA_unc⟩ := (Finset.mem_filter.mp ((hDA_iff wA).mpr w.1.2)).2
      let SK_set : Finset {v : V // v ∉ A} :=
        Finset.univ.filter fun u => ∃ huD : u.1 ∈ D, GD.connectedComponentMk ⟨u.1, huD⟩ = K
      -- No edge of `GA` joins `SK_set` to `SK_setᶜ`!
      have hno_cross : ∀ u v : {v : V // v ∉ A}, u ∈ SK_set → v ∉ SK_set → ¬GA.Adj u v := by
        intro u v hu hv hadj
        obtain ⟨huD, huK⟩ := (Finset.mem_filter.mp hu).2
        rcases hGA_part v with hvD | hvC
        · exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvD,
            (adj_same_comp (G := GD) (u := ⟨u.1, huD⟩) (v := ⟨v.1, hvD⟩) hadj).symm.trans huK⟩)
        · exact ge_no_edge_D_C G huD hvC hadj
      let emb : {x : (D : Set V) // GD.connectedComponentMk x = K} → {v : V // v ∉ A} :=
        fun z => ⟨z.1.1, Finset.disjoint_left.mp hDA z.1.2⟩
      have hemb_inj : Function.Injective emb := fun z₁ z₂ h => Subtype.ext (Subtype.ext (congrArg (fun t : {v : V // v ∉ A} => t.1) h))
      let MK : Finset (Sym2 {x : (D : Set V) // GD.connectedComponentMk x = K}) :=
        Finset.univ.filter fun e => e.map emb ∈ MGA
      have hMK : IsMatching GK MK := by
        refine ⟨fun e he => ?_, fun z => Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_⟩
        · induction e using Sym2.ind with | h x y =>
          have hadj : GA.Adj (emb x) (emb y) := SimpleGraph.mem_edgeFinset.mp (hMGA.1.1 (Finset.mem_filter.mp he).2)
          exact SimpleGraph.mem_edgeFinset.mpr hadj
        · obtain ⟨h1, hz1⟩ := Finset.mem_filter.mp he₁
          obtain ⟨h2, hz2⟩ := Finset.mem_filter.mp he₂
          have heq := hMGA.1.edge_unique (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            (sym2_mem_map_of_mem emb hz1) (sym2_mem_map_of_mem emb hz2)
          exact Sym2.map.injective hemb_inj heq
      have hMK_max : IsMaxMatching GK MK := by
        rw [isMaxMatching_iff_forall_le]
        refine ⟨hMK, fun N hN => ?_⟩
        -- Replace `MK` inside `MGA` by `N` (disjoint from `MGA \ MK.image (Sym2.map emb)`)!
        let M_out := MGA.filter (fun e => ∀ u ∈ e, u ∉ SK_set)
        let N_lift := N.image (Sym2.map emb)
        have hMGA_part : MGA = M_out ∪ MK.image (Sym2.map emb) := by
          ext e; simp only [Finset.mem_union, M_out, Finset.mem_filter, Finset.mem_image]
          constructor
          · intro he
            by_cases hall : ∀ u ∈ e, u ∉ SK_set
            · exact Or.inl ⟨he, hall⟩
            · push Not at hall
              obtain ⟨u, hue, huS⟩ := hall
              induction e using Sym2.ind with | h x y =>
              have hadj : GA.Adj x y := SimpleGraph.mem_edgeFinset.mp (hMGA.1.1 he)
              have hxS : x ∈ SK_set := by
                rcases Sym2.mem_iff.mp hue with hx | hy
                · exact hx ▸ huS
                · by_contra h; exact hno_cross y x (hy ▸ huS) h hadj.symm
              have hyS : y ∈ SK_set := by
                rcases Sym2.mem_iff.mp hue with hx | hy
                · by_contra h; exact hno_cross x y (hx ▸ huS) h hadj
                · exact hy ▸ huS
              obtain ⟨hxD, hxK⟩ := (Finset.mem_filter.mp hxS).2
              obtain ⟨hyD, hyK⟩ := (Finset.mem_filter.mp hyS).2
              exact Or.inr ⟨s(⟨⟨x.1, hxD⟩, hxK⟩, ⟨⟨y.1, hyD⟩, hyK⟩),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [emb] using he⟩,
                by simp [emb]⟩
          · rintro (⟨he, _⟩ | ⟨f, hf, rfl⟩)
            · exact he
            · exact (Finset.mem_filter.mp hf).2
        have hdisj_M : Disjoint M_out (MK.image (Sym2.map emb)) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h2
          induction f using Sym2.ind with | h x y =>
          exact (Finset.mem_filter.mp h1).2 (emb x) (by simp)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, x.2⟩)
        have hdisj_N : Disjoint M_out N_lift := by
          rw [Finset.disjoint_left]; intro e h1 h2
          obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h2
          induction f using Sym2.ind with | h x y =>
          exact (Finset.mem_filter.mp h1).2 (emb x) (by simp)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, x.2⟩)
        have hMnew : IsMatching GA (M_out ∪ N_lift) := by
          refine ⟨fun e he => ?_, fun u => Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_⟩
          · rcases Finset.mem_union.mp he with h1 | h2
            · exact hMGA.1.1 (Finset.mem_filter.mp h1).1
            · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h2
              induction f using Sym2.ind with | h x y =>
              have hadj : GK.Adj x y := SimpleGraph.mem_edgeFinset.mp (hN.1 hf)
              exact SimpleGraph.mem_edgeFinset.mpr hadj
          · obtain ⟨he₁U, hu₁⟩ := Finset.mem_filter.mp he₁
            obtain ⟨he₂U, hu₂⟩ := Finset.mem_filter.mp he₂
            rcases Finset.mem_union.mp he₁U with h1 | h1 <;> rcases Finset.mem_union.mp he₂U with h2 | h2
            · exact hMGA.1.edge_unique (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hu₁ hu₂
            · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h2
              obtain ⟨x, _, hxu⟩ := Sym2.mem_map.mp hu₂
              exact False.elim ((Finset.mem_filter.mp h1).2 u hu₁
                (hxu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, x.2⟩))
            · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨x, _, hxu⟩ := Sym2.mem_map.mp hu₁
              exact False.elim ((Finset.mem_filter.mp h2).2 u hu₂
                (hxu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, x.2⟩))
            · obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp h2
              obtain ⟨x₁, hx₁, hx1u⟩ := Sym2.mem_map.mp hu₁
              obtain ⟨x₂, hx₂, hx2u⟩ := Sym2.mem_map.mp hu₂
              have hx : x₁ = x₂ := hemb_inj (hx1u.trans hx2u.symm); subst hx
              rw [hN.edge_unique hf₁ hf₂ hx₁ hx₂]
        have hle := (isMaxMatching_iff_forall_le.mp hMGA).2 _ hMnew
        rw [Finset.card_union_of_disjoint hdisj_N, Finset.card_image_of_injective _ (Sym2.map.injective hemb_inj),
            hMGA_part, Finset.card_union_of_disjoint hdisj_M, Finset.card_image_of_injective _ (Sym2.map.injective hemb_inj)] at hle
        omega
      have hMK_unc : ¬IsCovered MK w := fun ⟨f, hf, hwf⟩ =>
        hMGA_unc ⟨f.map emb, (Finset.mem_filter.mp hf).2, sym2_mem_map_of_mem emb hwf⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, MK, hMK_max, hMK_unc⟩
    exact isFactorCritical_of_connected_geD_eq_univ hGK_conn hGK_D
  -- Property 4: `A` attains Tutte–Berge equality!
  have hcomp_card_eq_odd : oddComponents GA = Fintype.card (G.induce (D : Set V)).ConnectedComponent := by
    let GD := G.induce (D : Set V)
    let cD := Fintype.card GD.ConnectedComponent
    -- `oddComponents GA = cD` because `GA = G[D] ⊔ G[C]`, `G[C]` has a PM (so all components even),
    -- and every component of `G[D]` is factor-critical (so odd!).
    let mapK : GD.ConnectedComponent → GA.ConnectedComponent := fun K =>
      let r := K.exists_rep.choose
      GA.connectedComponentMk ⟨r.1, Finset.disjoint_left.mp hDA r.2⟩
    have hmapK_mem : ∀ K, ∀ x : (D : Set V), GD.connectedComponentMk x = K →
        GA.connectedComponentMk ⟨x.1, Finset.disjoint_left.mp hDA x.2⟩ = mapK K := by
      intro K x hx
      have hr := K.exists_rep.choose_spec
      have hreach : GD.Reachable x K.exists_rep.choose :=
        SimpleGraph.ConnectedComponent.exact (hx.trans hr.symm)
      let ι : GD →g GA := ⟨fun z => ⟨z.1, Finset.disjoint_left.mp hDA z.2⟩, fun h => h⟩
      exact SimpleGraph.ConnectedComponent.sound (hreach.map ι)
    have hcomp_eq : ∀ K, compVerts GA (mapK K) =
        (compVerts GD K).image (fun z : (D : Set V) => (⟨z.1, Finset.disjoint_left.mp hDA z.2⟩ : {v : V // v ∉ A})) := by
      intro K; ext u
      simp only [mem_compVerts, Finset.mem_image]
      constructor
      · intro hu
        let r := K.exists_rep.choose
        have hreach : GA.Reachable u ⟨r.1, Finset.disjoint_left.mp hDA r.2⟩ :=
          SimpleGraph.ConnectedComponent.exact hu
        have hstay : ∀ {a b : {v : V // v ∉ A}} (p : GA.Walk a b) (hbD : b.1 ∈ D),
            ∃ (haD : a.1 ∈ D), GD.connectedComponentMk ⟨a.1, haD⟩ = GD.connectedComponentMk ⟨b.1, hbD⟩ := by
          intro a b p hbD; induction p with
          | nil => exact ⟨hbD, rfl⟩
          | @cons a b' c hab p' ih =>
            obtain ⟨hb'D, hbc⟩ := ih hbD
            rcases hGA_part a with haD | haC
            · exact ⟨haD, (adj_same_comp (G := GD) (u := ⟨a.1, haD⟩) (v := ⟨b'.1, hb'D⟩) hab).trans hbc⟩
            · exact False.elim (ge_no_edge_D_C G hb'D haC hab.symm)
        obtain ⟨p⟩ := hreach
        obtain ⟨huD, huK⟩ := hstay p r.2
        exact ⟨⟨u.1, huD⟩, huK.trans K.exists_rep.choose_spec, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact hmapK_mem K z hz
    have hinj_DC : Function.Injective (fun z : (D : Set V) => (⟨z.1, Finset.disjoint_left.mp hDA z.2⟩ : {v : V // v ∉ A})) :=
      fun _ _ h => Subtype.ext (congrArg (fun t : {v : V // v ∉ A} => t.1) h)
    have hmapK_odd : ∀ K, Odd (compVerts GA (mapK K)).card := fun K => by
      rw [hcomp_eq K, Finset.card_image_of_injective _ hinj_DC]
      have hfc := (hK_fc K).odd_card
      have hcard : Fintype.card {x : (D : Set V) // GD.connectedComponentMk x = K} = (compVerts GD K).card := by
        rw [Fintype.card_subtype]; rfl
      exact hcard ▸ hfc
    have hmapK_inj : Function.Injective mapK := fun K₁ K₂ h => by
      let r₁ := K₁.exists_rep.choose
      have hm : (⟨r₁.1, Finset.disjoint_left.mp hDA r₁.2⟩ : {v : V // v ∉ A}) ∈ compVerts GA (mapK K₂) := by
        rw [mem_compVerts, ← h]
      rw [hcomp_eq K₂] at hm
      obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hm
      have hzr : z = r₁ := Subtype.ext (congrArg (fun t : {v : V // v ∉ A} => t.1) heq)
      subst hzr
      exact K₁.exists_rep.choose_spec.symm.trans (mem_compVerts.mp hz)
    have hno_C_odd : ∀ L : GA.ConnectedComponent, (∀ K, mapK K ≠ L) → Even (compVerts GA L).card := by
      intro L hnot
      have hsubC : ∀ u ∈ compVerts GA L, u.1 ∈ C := fun u hu => by
        rcases hGA_part u with huD | huC
        · exact False.elim (hnot (GD.connectedComponentMk ⟨u.1, huD⟩)
            ((hmapK_mem _ ⟨u.1, huD⟩ rfl).symm.trans (mem_compVerts.mp hu)))
        · exact huC
      obtain ⟨MC, hMC⟩ := hC_PM
      let SL : Finset (C : Set V) := Finset.univ.filter (fun z => (⟨z.1, Finset.disjoint_right.mp hAC z.2⟩ : {v : V // v ∉ A}) ∈ compVerts GA L)
      have hSL_card : SL.card = (compVerts GA L).card := by
        refine Finset.card_bij (fun z _ => (⟨z.1, Finset.disjoint_right.mp hAC z.2⟩ : {v : V // v ∉ A}))
          (fun z hz => (Finset.mem_filter.mp hz).2)
          (fun z₁ _ z₂ _ h => Subtype.ext (congrArg (fun t : {v : V // v ∉ A} => t.1) h))
          (fun u hu => ⟨⟨u.1, hsubC u hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
      have hhand := sum_incident_eq_two_inner_add_cut (G.induce (C : Set V)) SL
        (fun e => if e ∈ MC then (1 : ℕ) else 0)
      have hcut0 : ∑ e ∈ cutEdges (G.induce (C : Set V)) SL, (if e ∈ MC then (1 : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        obtain ⟨heG, u, hu, v, hv, rfl⟩ := mem_cutEdges.mp he
        exfalso; apply hv
        have hadj : GA.Adj ⟨u.1, Finset.disjoint_right.mp hAC u.2⟩ ⟨v.1, Finset.disjoint_right.mp hAC v.2⟩ :=
          SimpleGraph.mem_edgeFinset.mp heG
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          mem_compVerts.mpr ((adj_same_comp hadj).symm.trans (mem_compVerts.mp (Finset.mem_filter.mp hu).2))⟩
      have hlhs : ∑ z ∈ SL, ∑ e ∈ incidentEdges (G.induce (C : Set V)) z, (if e ∈ MC then (1 : ℕ) else 0) = SL.card := by
        calc _ = ∑ z ∈ SL, (MC.filter (fun e => z ∈ e)).card := Finset.sum_congr rfl fun z _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext e
              simp [mem_incidentEdges]; exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨SimpleGraph.mem_edgeFinset.mp (hMC.1.1 h1), h2⟩, h1⟩⟩
          _ = ∑ _z ∈ SL, 1 := Finset.sum_congr rfl fun z _ => hMC.1.card_filter_eq_one_of_covered (hMC.2 z)
          _ = SL.card := by simp
      rw [← hSL_card, ← hlhs, hhand, hcut0, add_zero]
      exact ⟨_, by rw [smul_eq_mul, two_mul]⟩
    change (Finset.univ.filter (fun L : GA.ConnectedComponent => Odd (compVerts GA L).card)).card = cD
    have hset_eq : Finset.univ.filter (fun L : GA.ConnectedComponent => Odd (compVerts GA L).card) =
        Finset.univ.image mapK := by
      ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hodd; by_contra hno; push Not at hno
        exact (Nat.not_even_iff_odd.mpr hodd) (hno_C_odd L hno)
      · rintro ⟨K, rfl⟩; exact hmapK_odd K
    rw [hset_eq, Finset.card_image_of_injective _ hmapK_inj, Finset.card_univ]
  have hTB_eq : 2 * matchingNumber G + oddComponents GA = Fintype.card V + A.card := by
    let GD := G.induce (D : Set V)
    let cD := Fintype.card GD.ConnectedComponent
    -- Build a matching of `GA` of size `|C|/2 + ∑_K (|K| - 1)/2`!
    obtain ⟨MC, hMC⟩ := hC_PM
    have hK_match : ∀ K : GD.ConnectedComponent,
        ∃ MK : Finset (Sym2 {v : V // v ∉ A}), IsMatching GA MK ∧
          2 * MK.card + 1 = (compVerts GD K).card ∧
          ∀ e ∈ MK, ∀ u ∈ e, ∃ huD : u.1 ∈ D, GD.connectedComponentMk ⟨u.1, huD⟩ = K := by
      intro K
      obtain ⟨r, hr⟩ := K.exists_rep
      obtain ⟨Mr, hMr⟩ := (hK_fc K).2 ⟨r, hr⟩
      let emb : {x : {y : (D : Set V) // GD.connectedComponentMk y = K} // x ∉ ({⟨r, hr⟩} : Finset _)} →
          {v : V // v ∉ A} := fun z => ⟨z.1.1.1, Finset.disjoint_left.mp hDA z.1.1.2⟩
      have hemb_inj : Function.Injective emb := fun z₁ z₂ h => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun t : {v : V // v ∉ A} => t.1) h)))
      refine ⟨Mr.image (Sym2.map emb), ⟨fun e he => ?_, fun u => Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_⟩, ?_, ?_⟩
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
        induction f using Sym2.ind with | h x y =>
        have hxy_adj : G.Adj x.1.1.1 y.1.1.1 := by
          have h1 := hMr.1.1 hf
          rw [SimpleGraph.mem_edgeFinset] at h1
          exact h1
        rw [sym2_map_pair_eq, SimpleGraph.mem_edgeFinset]
        exact hxy_adj
      · obtain ⟨h1, hu1⟩ := Finset.mem_filter.mp he₁
        obtain ⟨h2, hu2⟩ := Finset.mem_filter.mp he₂
        obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨x₁, hx₁, hx1u⟩ := Sym2.mem_map.mp hu1
        obtain ⟨x₂, hx₂, hx2u⟩ := Sym2.mem_map.mp hu2
        have hx : x₁ = x₂ := hemb_inj (hx1u.trans hx2u.symm); subst hx
        rw [hMr.1.edge_unique hf₁ hf₂ hx₁ hx₂]
      · have hcard_img : (Mr.image (Sym2.map emb)).card = Mr.card :=
          Finset.card_image_of_injective Mr (Sym2.map.injective hemb_inj)
        rw [hcard_img]
        have hpm := (isPerfectMatching_iff_two_mul_card_eq.mp hMr).2
        rw [card_vertDel, Finset.card_singleton] at hpm
        have hpm' : 2 * Mr.card = (compVerts GD K).card - 1 := by
          have hceq : Fintype.card ↥{x : (D : Set V) | (G.induce (D : Set V)).connectedComponentMk x = K} =
              (compVerts GD K).card := by
            rw [Fintype.card_subtype, compVerts]
            refine congrArg Finset.card ?_
            ext x; exact Iff.rfl
          rw [hceq] at hpm; exact hpm
        have hpos : 1 ≤ (compVerts GD K).card := Finset.card_pos.mpr ⟨r, mem_compVerts.mpr hr⟩
        omega
      · intro e he u hue
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨x, _, hxu⟩ := Sym2.mem_map.mp hue
        rw [← hxu]; exact ⟨x.1.1.2, x.1.2⟩
    choose MK hMK hMK_card hMK_in using hK_match
    let embC : {v : V // v ∈ C} → {v : V // v ∉ A} := fun z => ⟨z.1, Finset.disjoint_right.mp hAC z.2⟩
    have hembC_inj : Function.Injective embC := fun z₁ z₂ h => Subtype.ext (congrArg (fun t : {v : V // v ∉ A} => t.1) h)
    let MC' := MC.image (Sym2.map embC)
    let Mall := MC' ∪ Finset.univ.biUnion MK
    have hdisj_all : ∀ K₁ K₂, K₁ ≠ K₂ → Disjoint (MK K₁) (MK K₂) := fun K₁ K₂ hne => by
      rw [Finset.disjoint_left]; intro e h1 h2
      induction e using Sym2.ind with | h u v =>
      obtain ⟨hu1, hK1⟩ := hMK_in K₁ _ h1 u (Sym2.mem_mk_left u v)
      obtain ⟨_, hK2⟩ := hMK_in K₂ _ h2 u (Sym2.mem_mk_left u v)
      exact hne (hK1.symm.trans hK2)
    have hdisj_CM : Disjoint MC' (Finset.univ.biUnion MK) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨K, _, hK⟩ := Finset.mem_biUnion.mp h2
      induction f using Sym2.ind with | h x y =>
      obtain ⟨hxD, _⟩ := hMK_in K _ hK (embC x) (by simp)
      exact Finset.disjoint_left.mp hDC hxD x.2
    have hMall : IsMatching GA Mall := by
      refine ⟨fun e he => ?_, fun u => Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_⟩
      · rcases Finset.mem_union.mp he with h1 | h2
        · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h1
          induction f using Sym2.ind with | h x y =>
          have hadj : G.Adj x.1 y.1 := by
            have h1' := hMC.1.1 hf
            rw [SimpleGraph.mem_edgeFinset] at h1'
            exact h1'
          rw [sym2_map_pair_eq, SimpleGraph.mem_edgeFinset]
          exact hadj
        · obtain ⟨K, _, hK⟩ := Finset.mem_biUnion.mp h2; exact (hMK K).1 hK
      · obtain ⟨h1, hu1⟩ := Finset.mem_filter.mp he₁
        obtain ⟨h2, hu2⟩ := Finset.mem_filter.mp he₂
        rcases Finset.mem_union.mp h1 with h1C | h1K <;> rcases Finset.mem_union.mp h2 with h2C | h2K
        · obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp h1C
          obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp h2C
          obtain ⟨x₁, hx₁, hx1u⟩ := Sym2.mem_map.mp hu1
          obtain ⟨x₂, hx₂, hx2u⟩ := Sym2.mem_map.mp hu2
          have hx : x₁ = x₂ := hembC_inj (hx1u.trans hx2u.symm); subst hx
          rw [hMC.1.edge_unique hf₁ hf₂ hx₁ hx₂]
        · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h1C
          obtain ⟨x, _, hxu⟩ := Sym2.mem_map.mp hu1
          obtain ⟨K, _, hK⟩ := Finset.mem_biUnion.mp h2K
          obtain ⟨hD', _⟩ := hMK_in K _ hK u hu2
          exact False.elim (Finset.disjoint_left.mp hDC hD' (hxu ▸ x.2))
        · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h2C
          obtain ⟨x, _, hxu⟩ := Sym2.mem_map.mp hu2
          obtain ⟨K, _, hK⟩ := Finset.mem_biUnion.mp h1K
          obtain ⟨hD', _⟩ := hMK_in K _ hK u hu1
          exact False.elim (Finset.disjoint_left.mp hDC hD' (hxu ▸ x.2))
        · obtain ⟨K₁, _, hK1⟩ := Finset.mem_biUnion.mp h1K
          obtain ⟨K₂, _, hK2⟩ := Finset.mem_biUnion.mp h2K
          obtain ⟨huD, h1'⟩ := hMK_in K₁ _ hK1 u hu1
          obtain ⟨_, h2'⟩ := hMK_in K₂ _ hK2 u hu2
          have hKK : K₁ = K₂ := h1'.symm.trans h2'; subst hKK
          exact (hMK K₁).edge_unique hK1 hK2 hu1 hu2
    have hMall_card : 2 * Mall.card + cD = D.card + C.card := by
      rw [Finset.card_union_of_disjoint hdisj_CM, Finset.card_biUnion (fun K₁ _ K₂ _ hne => hdisj_all K₁ K₂ hne),
          Finset.card_image_of_injective _ (Sym2.map.injective hembC_inj)]
      have hC_pm := (isPerfectMatching_iff_two_mul_card_eq.mp hMC).2
      have hC_card : Fintype.card {v : V // v ∈ C} = C.card := Fintype.card_coe C
      rw [show Fintype.card ↥(C : Set V) = C.card from Fintype.card_coe C] at hC_pm
      have hD_sum : ∑ K : GD.ConnectedComponent, (2 * (MK K).card + 1) = D.card := by
        calc _ = ∑ K : GD.ConnectedComponent, (compVerts GD K).card := Finset.sum_congr rfl fun K _ => hMK_card K
          _ = Fintype.card (D : Set V) := sum_compVerts_card GD
          _ = D.card := Fintype.card_coe D
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hD_sum
      omega
    have hV_sum : D.card + A.card + C.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hDA,
          ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDC, hAC⟩),
          huniv, Finset.card_univ]
    have hge : Mall.card ≤ matchingNumber GA := hMall.card_le_matchingNumber
    have hweak : 2 * matchingNumber G + oddComponents GA ≤ Fintype.card V + A.card := by
      have hw := tutte_berge_weak G (exists_isMaxMatching G).choose A (exists_isMaxMatching G).choose_spec.1
      rwa [(exists_isMaxMatching G).choose_spec.2] at hw
    change oddComponents GA = cD at hcomp_card_eq_odd
    change matchingNumber GA + A.card = matchingNumber G at hnuA
    omega
  -- Property 5: structure of every maximum matching `M` of `G`!
  have hM_struct : ∀ M : Finset (Sym2 V), IsMaxMatching G M →
      (∀ v ∈ A ∪ C, IsCovered M v) ∧
      (∀ e ∈ M, e ∉ innerEdges G A ∧ e ∉ betweenEdges G A C) ∧
      (∀ K : (G.induce (D : Set V)).ConnectedComponent,
        let SK := (compVerts (G.induce (D : Set V)) K).image Subtype.val
        (SK.filter (fun v => ¬IsCovered M v)).card + (M ∩ betweenEdges G SK A).card = 1) := by
    intro M hM
    let GD := G.induce (D : Set V)
    let SK_of : GD.ConnectedComponent → Finset V := fun K => (compVerts GD K).image Subtype.val
    have hSK_disj : ∀ K₁ K₂, K₁ ≠ K₂ → Disjoint (SK_of K₁) (SK_of K₂) := fun K₁ K₂ hne => by
      rw [Finset.disjoint_left]; intro v h1 h2
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp h2
      have hx : x₁ = x₂ := Subtype.ext heq.symm; subst hx
      exact hne ((mem_compVerts.mp hx₁).symm.trans (mem_compVerts.mp hx₂))
    have hSK_subD : ∀ K, SK_of K ⊆ D := fun K v hv => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact x.2
    have hSK_odd : ∀ K, Odd (SK_of K).card := fun K => by
      rw [show (SK_of K).card = (compVerts GD K).card from Finset.card_image_of_injective _ Subtype.val_injective]
      have hcard : Fintype.card {x : (D : Set V) // GD.connectedComponentMk x = K} = (compVerts GD K).card := by
        rw [Fintype.card_subtype]; rfl
      exact hcard ▸ (hK_fc K).odd_card
    have hcov_AC : ∀ v ∈ A ∪ C, IsCovered M v := fun v hv => by
      by_contra hunc
      have hvD : v ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, M, hM, hunc⟩
      rcases Finset.mem_union.mp hv with hvA | hvC
      · exact Finset.disjoint_left.mp hDA hvD hvA
      · exact Finset.disjoint_left.mp hDC hvD hvC
    -- For each component `K`, `u_K + k_K ≥ 1` by parity!
    have hK_ge1 : ∀ K : GD.ConnectedComponent,
        1 ≤ ((SK_of K).filter (fun v => ¬IsCovered M v)).card + (M ∩ betweenEdges G (SK_of K) A).card := by
      intro K
      by_contra h0
      have hu0 : ((SK_of K).filter (fun v => ¬IsCovered M v)).card = 0 := by omega
      have hk0 : (M ∩ betweenEdges G (SK_of K) A).card = 0 := by omega
      have hcovK : ∀ v ∈ SK_of K, IsCovered M v := fun v hv => by
        by_contra hunc
        have hpos : 0 < ((SK_of K).filter (fun w => ¬IsCovered M w)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hunc⟩⟩
        omega
      have hhand := sum_incident_eq_two_inner_add_cut G (SK_of K) (fun e => if e ∈ M then (1 : ℕ) else 0)
      have hlhs : ∑ v ∈ SK_of K, ∑ e ∈ incidentEdges G v, (if e ∈ M then (1 : ℕ) else 0) = (SK_of K).card := by
        calc _ = ∑ v ∈ SK_of K, (M.filter (fun e => v ∈ e)).card := Finset.sum_congr rfl fun v _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext e
              simp [mem_incidentEdges]; exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨SimpleGraph.mem_edgeFinset.mp (hM.1.1 h1), h2⟩, h1⟩⟩
          _ = ∑ _v ∈ SK_of K, 1 := Finset.sum_congr rfl fun v hv => hM.1.card_filter_eq_one_of_covered (hcovK v hv)
          _ = (SK_of K).card := by simp
      have hcut0 : ∑ e ∈ cutEdges G (SK_of K), (if e ∈ M then (1 : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        by_cases heM : e ∈ M
        · exfalso
          obtain ⟨heG, u, hu, w, hw, rfl⟩ := mem_cutEdges.mp he
          have huD : u ∈ D := hSK_subD K hu
          have hw_mem : w ∈ D ∪ A ∪ C := huniv ▸ Finset.mem_univ w
          rcases Finset.mem_union.mp hw_mem with h1 | hwC
          · rcases Finset.mem_union.mp h1 with hwD | hwA
            · obtain ⟨ux, hux, rfl⟩ := Finset.mem_image.mp hu
              have hadj : GD.Adj ux ⟨w, hwD⟩ := SimpleGraph.mem_edgeFinset.mp heG
              exact hw (Finset.mem_image.mpr ⟨⟨w, hwD⟩, mem_compVerts.mpr ((adj_same_comp hadj).symm.trans (mem_compVerts.mp hux)), rfl⟩)
            · have hpos : 0 < (M ∩ betweenEdges G (SK_of K) A).card :=
                Finset.card_pos.mpr ⟨s(u, w), Finset.mem_inter.mpr ⟨heM, mem_betweenEdges.mpr ⟨heG, u, hu, w, hwA, rfl⟩⟩⟩
              omega
          · exact ge_no_edge_D_C G huD hwC (by simpa [SimpleGraph.mem_edgeFinset] using heG)
        · simp [heM]
      have hev : Even (SK_of K).card := by
        rw [← hlhs, hhand, hcut0, add_zero]; exact ⟨_, by rw [smul_eq_mul, two_mul]⟩
      exact (Nat.not_even_iff_odd.mpr (hSK_odd K)) hev
    -- Exact counting on `A` and unmatched vertices!
    let cD := Fintype.card GD.ConnectedComponent
    have hV_sum : D.card + A.card + C.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hDA,
          ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDC, hAC⟩),
          huniv, Finset.card_univ]
    have hodd_res : (∀ e ∈ M, e ∉ innerEdges G A ∧ e ∉ betweenEdges G A C) ∧
        (∀ K : GD.ConnectedComponent,
          ((SK_of K).filter (fun v => ¬IsCovered M v)).card + (M ∩ betweenEdges G (SK_of K) A).card = 1) := by
      -- Count unmatched vertices and edges incident to `A`.
      have hsub_u : ∑ K : GD.ConnectedComponent, ((SK_of K).filter (fun v => ¬IsCovered M v)).card =
          Fintype.card V - 2 * M.card := by
        rw [← Finset.card_biUnion (fun K₁ _ K₂ _ hne =>
          (hSK_disj K₁ K₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        have heq_set : Finset.univ.biUnion (fun K => (SK_of K).filter (fun v => ¬IsCovered M v)) =
            Finset.univ \ coveredVerts M := by
          ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
            Finset.mem_sdiff, coveredVerts]
          constructor
          · rintro ⟨_, _, hunc⟩; exact hunc
          · intro hunc
            have hvD : v ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, M, hM, hunc⟩
            exact ⟨GD.connectedComponentMk ⟨v, hvD⟩, Finset.mem_image.mpr ⟨⟨v, hvD⟩, by simp [compVerts], rfl⟩, hunc⟩
        rw [heq_set, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hM.1.card_coveredVerts]
      have hA_hand : ∑ v ∈ A, ∑ e ∈ incidentEdges G v, (if e ∈ M then (1 : ℕ) else 0) = A.card := by
        calc _ = ∑ v ∈ A, (M.filter (fun e => v ∈ e)).card := Finset.sum_congr rfl fun v _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext e
              simp [mem_incidentEdges]; exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨SimpleGraph.mem_edgeFinset.mp (hM.1.1 h1), h2⟩, h1⟩⟩
          _ = ∑ _v ∈ A, 1 := Finset.sum_congr rfl fun v hv =>
              hM.1.card_filter_eq_one_of_covered (hcov_AC v (Finset.mem_union_left _ hv))
          _ = A.card := by simp
      have hA_split : A.card = 2 * (M ∩ innerEdges G A).card + (M ∩ betweenEdges G A C).card +
          ∑ K : GD.ConnectedComponent, (M ∩ betweenEdges G (SK_of K) A).card := by
        have h1 := sum_incident_eq_two_inner_add_cut G A (fun e => if e ∈ M then (1 : ℕ) else 0)
        rw [hA_hand] at h1
        have hinner : ∑ e ∈ innerEdges G A, (if e ∈ M then (1 : ℕ) else 0) = (M ∩ innerEdges G A).card := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext e; simp [and_comm]
        have hcut_eq : cutEdges G A = betweenEdges G A C ∪ Finset.univ.biUnion (fun K => betweenEdges G (SK_of K) A) := by
          ext e; simp only [mem_cutEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_betweenEdges]
          constructor
          · rintro ⟨he, u, huA, w, hwA, rfl⟩
            rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with h1 | hwC
            · rcases Finset.mem_union.mp h1 with hwD | hwA'
              · exact Or.inr ⟨GD.connectedComponentMk ⟨w, hwD⟩, he, w,
                  Finset.mem_image.mpr ⟨⟨w, hwD⟩, by simp [compVerts], rfl⟩, u, huA, Sym2.eq_swap⟩
              · exact False.elim (hwA hwA')
            · exact Or.inl ⟨he, u, huA, w, hwC, rfl⟩
          · rintro (⟨he, u, huA, w, hwC, rfl⟩ | ⟨K, he, w, hwK, u, huA, rfl⟩)
            · exact ⟨he, u, huA, w, Finset.disjoint_right.mp hAC hwC, rfl⟩
            · exact ⟨he, u, huA, w, Finset.disjoint_left.mp hDA (hSK_subD K hwK), Sym2.eq_swap⟩
        have hdisj_AC_K : ∀ K, Disjoint (betweenEdges G A C) (betweenEdges G (SK_of K) A) := fun K => by
          rw [Finset.disjoint_left]; intro e h1 h2
          obtain ⟨_, u₁, hu₁, w₁, hw₁, rfl⟩ := mem_betweenEdges.mp h1
          obtain ⟨_, u₂, hu₂, w₂, hw₂, heq⟩ := mem_betweenEdges.mp h2
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
          · exact Finset.disjoint_left.mp hDA (hSK_subD K (h ▸ hu₂)) hu₁
          · exact Finset.disjoint_left.mp hDC (hSK_subD K (h ▸ hu₂)) hw₁
        have hdisj_KK : ∀ K₁ K₂, K₁ ≠ K₂ → Disjoint (betweenEdges G (SK_of K₁) A) (betweenEdges G (SK_of K₂) A) := fun K₁ K₂ hne => by
          rw [Finset.disjoint_left]; intro e h1 h2
          obtain ⟨_, u₁, hu₁, w₁, hw₁, rfl⟩ := mem_betweenEdges.mp h1
          obtain ⟨_, u₂, hu₂, w₂, hw₂, heq⟩ := mem_betweenEdges.mp h2
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact Finset.disjoint_left.mp (hSK_disj K₁ K₂ hne) hu₁ (h ▸ hu₂)
          · exact Finset.disjoint_left.mp hDA (hSK_subD K₁ hu₁) (h ▸ hw₂)
        have hdisj_bi : Disjoint (betweenEdges G A C) (Finset.univ.biUnion fun K => betweenEdges G (SK_of K) A) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          obtain ⟨K, _, hK⟩ := Finset.mem_biUnion.mp h2
          exact Finset.disjoint_left.mp (hdisj_AC_K K) h1 hK
        have hcut : ∑ e ∈ cutEdges G A, (if e ∈ M then (1 : ℕ) else 0) =
            (M ∩ betweenEdges G A C).card + ∑ K : GD.ConnectedComponent, (M ∩ betweenEdges G (SK_of K) A).card := by
          rw [hcut_eq, Finset.sum_union hdisj_bi,
              Finset.sum_biUnion (fun K₁ _ K₂ _ hne => hdisj_KK K₁ K₂ hne)]
          congr 1
          · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext e; simp [and_comm]
          · refine Finset.sum_congr rfl fun K _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext e; simp [and_comm]
        rw [hinner, hcut, smul_eq_mul] at h1; omega
      have hsum_le : cD ≤ ∑ K : GD.ConnectedComponent,
          (((SK_of K).filter (fun v => ¬IsCovered M v)).card + (M ∩ betweenEdges G (SK_of K) A).card) := by
        calc cD = ∑ _K : GD.ConnectedComponent, 1 := by simp [cD]
          _ ≤ _ := Finset.sum_le_sum fun K _ => hK_ge1 K
      rw [Finset.sum_add_distrib, hsub_u] at hsum_le
      have hle_V := hM.1.two_mul_card_le
      have hM_card : M.card = matchingNumber G := hM.2
      have hTB_M : 2 * M.card + oddComponents GA = Fintype.card V + A.card := by rw [hM_card]; exact hTB_eq
      have hodd_eq : oddComponents GA = cD := hcomp_card_eq_odd
      -- Equality forces `l_A = 0`, `l_C = 0`, and `∀ K, u_K + k_K = 1`!
      have hsum_eq : ∑ K : GD.ConnectedComponent,
          (((SK_of K).filter (fun v => ¬IsCovered M v)).card + (M ∩ betweenEdges G (SK_of K) A).card) = cD := by
        rw [Finset.sum_add_distrib, hsub_u]
        omega
      have hall_1 : ∀ K : GD.ConnectedComponent,
          ((SK_of K).filter (fun v => ¬IsCovered M v)).card + (M ∩ betweenEdges G (SK_of K) A).card = 1 := by
        have hzero : ∑ K : GD.ConnectedComponent,
            ((((SK_of K).filter (fun v => ¬IsCovered M v)).card + (M ∩ betweenEdges G (SK_of K) A).card) - 1) = 0 := by
          have : ∑ K : GD.ConnectedComponent,
              ((((SK_of K).filter (fun v => ¬IsCovered M v)).card + (M ∩ betweenEdges G (SK_of K) A).card) - 1) + cD =
              ∑ K : GD.ConnectedComponent,
                (((SK_of K).filter (fun v => ¬IsCovered M v)).card + (M ∩ betweenEdges G (SK_of K) A).card) := by
            calc _ = ∑ K : GD.ConnectedComponent,
                    ((((SK_of K).filter (fun v => ¬IsCovered M v)).card + (M ∩ betweenEdges G (SK_of K) A).card) - 1 + 1) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
              _ = _ := Finset.sum_congr rfl fun K _ => by have := hK_ge1 K; omega
          omega
        intro K
        have hK0 := (Finset.sum_eq_zero_iff.mp hzero) K (Finset.mem_univ K)
        have := hK_ge1 K; omega
      have hno_inner_A : (M ∩ innerEdges G A).card = 0 := by omega
      have hno_AC : (M ∩ betweenEdges G A C).card = 0 := by omega
      exact ⟨fun e he =>
        ⟨fun h => by have := Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨he, h⟩⟩; omega,
         fun h => by have := Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨he, h⟩⟩; omega⟩, hall_1⟩
    exact ⟨hcov_AC, hodd_res.1, hodd_res.2⟩
  exact ⟨⟨hDA, hDC, hAC, huniv, fun _ hu _ hv => ge_no_edge_D_C G hu hv⟩,
    hK_fc, hC_PM, hTB_eq, hM_struct⟩

end TutteBergeAndGallaiEdmonds

/-! ## Section 3: Fractional Matchings, Bipartite TU Collapse, Balinski Half-Integrality & `3/2` Gap -/

section FractionalMatchingsAndBalinski

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Indicator vector `1_M : Sym2 V → ℝ` of an edge set `M`. -/
noncomputable def matchingIndicator (M : Finset (Sym2 V)) (e : Sym2 V) : ℝ :=
  if e ∈ M then 1 else 0

/-- Weight `∑ e ∈ M, w e` of a finite edge set `M`. -/
def matchingWeight (w : Sym2 V → ℝ) (M : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ M, w e

/-- Fractional matching polytope: `x ≥ 0`, supported on `G.edgeFinset`, and `∑_{e ∋ v} x e ≤ 1`. -/
def InFracMatchingPolytope (G : SimpleGraph V) (x : Sym2 V → ℝ) : Prop :=
  (∀ e : Sym2 V, 0 ≤ x e) ∧
  (∀ e : Sym2 V, e ∉ G.edgeFinset → x e = 0) ∧
  (∀ v : V, ∑ e ∈ incidentEdges G v, x e ≤ 1)

/-- Linear objective `∑ e ∈ G.edgeFinset, w e * x e`. -/
noncomputable def fracMatchingWeight (G : SimpleGraph V) (w x : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, w e * x e

/-- Maximum weight of an integral matching of `G`. -/
noncomputable def matchingNumberW (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ :=
  ((G.edgeFinset.powerset.filter (IsMatching G)).image (matchingWeight w)).max'
    (by
      refine Finset.image_nonempty.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
      exact ⟨Finset.empty_subset _, fun _ => by simp⟩)

/-- Maximum weight of a fractional matching of `G`. -/
noncomputable def fracMatchingNumberW (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ x : Sym2 V → ℝ, InFracMatchingPolytope G x ∧ fracMatchingWeight G w x = val}

/-- Unweighted fractional matching number `ν*(G)`. -/
noncomputable def fracMatchingNumber (G : SimpleGraph V) : ℝ :=
  fracMatchingNumberW G (fun _ => 1)

omit [DecidableEq V] in
lemma mem_edgeFinset_adj {G : SimpleGraph V} {u v : V} :
    s(u, v) ∈ G.edgeFinset ↔ G.Adj u v := by
  simp [SimpleGraph.mem_edgeFinset]

lemma sum_incidentEdges_eq_sum_neighborFinset (G : SimpleGraph V) (u : V) (f : Sym2 V → ℝ) :
    ∑ e ∈ incidentEdges G u, f e = ∑ v ∈ G.neighborFinset u, f s(u, v) := by
  refine (Finset.sum_bij (fun v _ => s(u, v))
    (fun v hv => mem_incidentEdges.mpr
      ⟨mem_edgeFinset_adj.mpr ((SimpleGraph.mem_neighborFinset G u v).mp hv), Sym2.mem_mk_left u v⟩)
    (fun v₁ _ v₂ _ h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1)
    (fun e he => by
      induction e using Sym2.ind with | h a b =>
      obtain ⟨heG, hu⟩ := mem_incidentEdges.mp he
      have hadj : G.Adj a b := mem_edgeFinset_adj.mp heG
      rcases Sym2.mem_iff.mp hu with h | h
      · exact ⟨b, (SimpleGraph.mem_neighborFinset G u b).mpr (h ▸ hadj), by rw [h]⟩
      · exact ⟨a, (SimpleGraph.mem_neighborFinset G u a).mpr (h ▸ hadj.symm), by rw [h, Sym2.eq_swap]⟩)
    (fun _ _ => rfl)).symm

lemma card_filter_eq_degree_of_edgeSet {G : SimpleGraph V} {E : Finset (Sym2 V)}
    (hE : E = G.edgeFinset) (v : V) :
    (E.filter (fun e => v ∈ e)).card = G.degree v := by
  subst hE
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun w _ => s(v, w))
    (fun w hw => Finset.mem_filter.mpr
      ⟨mem_edgeFinset_adj.mpr ((SimpleGraph.mem_neighborFinset G v w).mp hw), Sym2.mem_mk_left v w⟩)
    (fun w₁ _ w₂ _ h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1)
    (fun e he => by
      induction e using Sym2.ind with | h a b =>
      obtain ⟨heG, hv⟩ := Finset.mem_filter.mp he
      have hadj : G.Adj a b := mem_edgeFinset_adj.mp heG
      rcases Sym2.mem_iff.mp hv with h | h
      · exact ⟨b, (SimpleGraph.mem_neighborFinset G v b).mpr (h ▸ hadj), by rw [h]⟩
      · exact ⟨a, (SimpleGraph.mem_neighborFinset G v a).mpr (h ▸ hadj.symm), by rw [h, Sym2.eq_swap]⟩)).symm

lemma isMatching_mem_fracMatchingPolytope {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatching G M) : InFracMatchingPolytope G (matchingIndicator M) := by
  refine ⟨fun e => by dsimp only [matchingIndicator]; split_ifs <;> norm_num,
    fun e he => by simp [matchingIndicator, show e ∉ M from fun h => he (hM.1 h)],
    fun v => ?_⟩
  have hsum : ∑ e ∈ incidentEdges G v, matchingIndicator M e =
      ((M.filter (fun e => v ∈ e)).card : ℝ) := by
    simp only [matchingIndicator, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    exact congrArg (fun s : Finset (Sym2 V) => (s.card : ℝ)) (by
      ext e; simp only [Finset.mem_filter, mem_incidentEdges]
      exact ⟨fun ⟨⟨_, hv⟩, hm⟩ => ⟨hm, hv⟩, fun ⟨hm, hv⟩ => ⟨⟨hM.1 hm, hv⟩, hm⟩⟩)
  rw [hsum]; exact_mod_cast hM.2 v

lemma fracMatchingWeight_indicator {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {M : Finset (Sym2 V)} (hsub : M ⊆ G.edgeFinset) :
    fracMatchingWeight G w (matchingIndicator M) = matchingWeight w M := by
  dsimp only [fracMatchingWeight, matchingIndicator, matchingWeight]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1; ext e; simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩

lemma exists_isMaxMatchingW (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    ∃ M : Finset (Sym2 V), IsMatching G M ∧ matchingWeight w M = matchingNumberW G w := by
  have hmem := Finset.max'_mem ((G.edgeFinset.powerset.filter (IsMatching G)).image (matchingWeight w))
    (by
      refine Finset.image_nonempty.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
      exact ⟨Finset.empty_subset _, fun _ => by simp⟩)
  obtain ⟨M, hM, heq⟩ := Finset.mem_image.mp hmem
  exact ⟨M, (Finset.mem_filter.mp hM).2, heq⟩

lemma matchingWeight_le_matchingNumberW {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    matchingWeight w M ≤ matchingNumberW G w :=
  Finset.le_max' _ _ (Finset.mem_image.mpr
    ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM.1, hM⟩, rfl⟩)

lemma matchingNumberW_one_eq (G : SimpleGraph V) :
    matchingNumberW G (fun _ => 1) = (matchingNumber G : ℝ) := by
  apply le_antisymm
  · obtain ⟨M, hM, heq⟩ := exists_isMaxMatchingW G (fun _ => 1)
    rw [← heq]; simp only [matchingWeight, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hM.card_le_matchingNumber
  · obtain ⟨M, hM, hcard⟩ := exists_isMaxMatching G
    have hle := matchingWeight_le_matchingNumberW (w := fun _ => 1) hM
    simp only [matchingWeight, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hle
    exact hle

lemma zero_mem_fracMatchingPolytope (G : SimpleGraph V) :
    InFracMatchingPolytope G (fun _ => 0) :=
  ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ => by simp⟩

lemma fracMatchingPolytope_bddAbove (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    BddAbove {val : ℝ | ∃ x : Sym2 V → ℝ, InFracMatchingPolytope G x ∧ fracMatchingWeight G w x = val} := by
  refine ⟨∑ e ∈ G.edgeFinset, |w e|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine Finset.sum_le_sum fun e he => ?_
  have hx1 : x e ≤ 1 := by
    induction e using Sym2.ind with | h u v =>
    have hmem : s(u, v) ∈ incidentEdges G u := mem_incidentEdges.mpr ⟨he, Sym2.mem_mk_left u v⟩
    calc x s(u, v) ≤ ∑ f ∈ incidentEdges G u, x f :=
          Finset.single_le_sum (fun f _ => hx.1 f) hmem
      _ ≤ 1 := hx.2.2 u
  calc w e * x e ≤ |w e| * x e := mul_le_mul_of_nonneg_right (le_abs_self _) (hx.1 e)
    _ ≤ |w e| * 1 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
    _ = |w e| := mul_one _

lemma fracMatchingWeight_le_fracMatchingNumberW {G : SimpleGraph V} {w x : Sym2 V → ℝ}
    (hx : InFracMatchingPolytope G x) :
    fracMatchingWeight G w x ≤ fracMatchingNumberW G w :=
  le_csSup (fracMatchingPolytope_bddAbove G w) ⟨x, hx, rfl⟩

lemma matchingNumberW_le_fracMatchingNumberW (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    matchingNumberW G w ≤ fracMatchingNumberW G w := by
  obtain ⟨M, hM, heq⟩ := exists_isMaxMatchingW G w
  rw [← heq, ← fracMatchingWeight_indicator hM.1]
  exact fracMatchingWeight_le_fracMatchingNumberW (isMatching_mem_fracMatchingPolytope hM)

lemma fracMatchingNumberW_eq_of_opt {G : SimpleGraph V} {w x : Sym2 V → ℝ}
    (hx : InFracMatchingPolytope G x)
    (hmax : ∀ y : Sym2 V → ℝ, InFracMatchingPolytope G y →
      fracMatchingWeight G w y ≤ fracMatchingWeight G w x) :
    fracMatchingNumberW G w = fracMatchingWeight G w x := by
  apply le_antisymm
  · refine csSup_le ⟨fracMatchingWeight G w x, x, hx, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩; exact hmax y hy
  · exact fracMatchingWeight_le_fracMatchingNumberW hx

/-- Vertex–edge incidence matrix `incMat G : Matrix V G.edgeSet ℤ`. -/
noncomputable def incMat (G : SimpleGraph V) : Matrix V G.edgeSet ℤ :=
  fun v e => if v ∈ e.1 then 1 else 0

lemma sum_incMat_eq_sum_incident {G : SimpleGraph V} (x : Sym2 V → ℝ) (v : V) :
    ∑ e : G.edgeSet, (incMat G v e : ℝ) * x e.1 = ∑ e ∈ incidentEdges G v, x e := by
  calc ∑ e : G.edgeSet, (incMat G v e : ℝ) * x e.1
      = ∑ e ∈ G.edgeFinset.attach, (if v ∈ e.1 then x e.1 else 0) := by
          refine Finset.sum_bij (fun e _ => ⟨e.1, SimpleGraph.mem_edgeFinset.mpr e.2⟩)
            (fun _ _ => Finset.mem_attach _ _)
            (fun _ _ _ _ h => Subtype.ext (congrArg (fun t : {e // e ∈ G.edgeFinset} => t.1) h))
            (fun e _ => ⟨⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩, Finset.mem_univ _, rfl⟩)
            (fun e _ => by dsimp only [incMat]; split_ifs <;> simp)
    _ = ∑ e ∈ G.edgeFinset, (if v ∈ e then x e else 0) :=
          Finset.sum_attach G.edgeFinset (fun e => if v ∈ e then x e else 0)
    _ = ∑ e ∈ incidentEdges G v, x e := by
          rw [← Finset.sum_filter]; rfl

omit [Fintype V] in
/-- A graph admitting a proper `2`-coloring has a totally unimodular incidence matrix
via `DATG.Core.TotalUnimodularity.isTotallyUnimodular_of_equitableRowSigning`. -/
theorem bipartite_incMat_isTotallyUnimodular {G : SimpleGraph V}
    (s : V → Bool) (hs : ∀ u v : V, G.Adj u v → s u ≠ s v) :
    TotalUnimodularity.IsTotallyUnimodular (incMat G) := by
  refine TotalUnimodularity.isTotallyUnimodular_of_equitableRowSigning fun S _ => ?_
  let ε : V → ℤ := fun v => if s v then 1 else -1
  refine ⟨ε, fun v _ => by dsimp only [ε]; cases s v <;> simp, fun e => ?_⟩
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with | h u v =>
  have hadj : G.Adj u v := he₀
  have hne : u ≠ v := G.ne_of_adj hadj
  have hcol : s u ≠ s v := hs u v hadj
  have hsum : ∑ w ∈ S, ε w * incMat G w ⟨s(u, v), he₀⟩ =
      (if u ∈ S then ε u else 0) + (if v ∈ S then ε v else 0) := by
    have h1 : ∀ w : V, ε w * incMat G w ⟨s(u, v), he₀⟩ =
        if w = u ∨ w = v then ε w else 0 := fun w => by
      simp [incMat, Sym2.mem_iff]
    simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : S.filter (fun w => w = u ∨ w = v) =
        (if u ∈ S then {u} else ∅) ∪ (if v ∈ S then {v} else ∅) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_union]
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [hu, hv, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty, or_false, false_or]
      · exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
      · exact ⟨fun ⟨hw, h⟩ => h.resolve_right (fun rfl' => hv (rfl' ▸ hw)), fun h => ⟨h ▸ hu, Or.inl h⟩⟩
      · exact ⟨fun ⟨hw, h⟩ => h.resolve_left (fun rfl' => hu (rfl' ▸ hw)), fun h => ⟨h ▸ hv, Or.inr h⟩⟩
      · exact ⟨fun ⟨hw, h⟩ => by rcases h with rfl | rfl; exact hu hw; exact hv hw, False.elim⟩
    rw [hfilt, Finset.sum_union (by split_ifs <;> simp [hne])]
    split_ifs <;> simp
  rw [hsum, TotalUnimodularity.mem_pm_one_zero_iff]
  cases hu : s u <;> cases hv : s v
  · exact False.elim (hcol (hu.trans hv.symm))
  · by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S <;> simp [ε, hu, hv, huS, hvS]
  · by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S <;> simp [ε, hu, hv, huS, hvS]
  · exact False.elim (hcol (hu.trans hv.symm))

omit [Fintype V] [DecidableEq V] in
/-- A bipartite graph admits a proper Boolean `2`-coloring. -/
lemma isBipartite_iff_exists_bool_coloring (G : SimpleGraph V) :
    (∃ f : V → Bool, ∀ u v : V, G.Adj u v → f u ≠ f v) ↔ G.IsBipartite := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨⟨fun v => if f v then 0 else 1, fun {u v} h => by
      have hne := hf u v h
      cases hu : f u <;> cases hv : f v <;> simp_all⟩⟩
  · rintro ⟨c⟩
    refine ⟨fun v => decide (c v = 0), fun u v h => ?_⟩
    have hne : c u ≠ c v := c.valid h
    have h1 : c u = 0 ∨ c u = 1 := by omega
    have h2 : c v = 0 ∨ c v = 1 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all

/-- **Bipartite TU Integrality Collapse:** on any bipartite graph `G` and arbitrary real weight
`w : Sym2 V → ℝ`, `fracMatchingNumberW G w = matchingNumberW G w`, bridged directly to
`DATG.Core.TotalUnimodularity.tu_box_polytope_exists_int_min`. -/
theorem bipartite_fracMatching_eq_integral {G : SimpleGraph V}
    (s : V → Bool) (hs : ∀ u v : V, G.Adj u v → s u ≠ s v) (w : Sym2 V → ℝ) :
    ∃ M : Finset (Sym2 V), IsMatching G M ∧
      ∀ x : Sym2 V → ℝ, InFracMatchingPolytope G x →
        fracMatchingWeight G w x ≤ matchingWeight w M := by
  have hTU := bipartite_incMat_isTotallyUnimodular s hs
  have hne : (TotalUnimodularity.BoxPoly (incMat G) (fun _ => 0) (fun _ => 1)
      (fun _ => 0) (fun _ => 1)).Nonempty :=
    ⟨fun _ => 0, fun _ => by norm_num, fun _ => by simp⟩
  obtain ⟨z, hzP, hzmin⟩ := TotalUnimodularity.tu_box_polytope_exists_int_min hTU
    (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun e => -w e.1) hne
  have hz01 : ∀ e : G.edgeSet, z e = 0 ∨ z e = 1 := fun e => by
    have h := hzP.1 e
    have h0r : ((0 : ℤ) : ℝ) ≤ (z e : ℝ) := by simpa using h.1
    have h1r : (z e : ℝ) ≤ ((1 : ℤ) : ℝ) := by simpa using h.2
    have h0 : (0 : ℤ) ≤ z e := Int.cast_le.mp h0r
    have h1 : z e ≤ (1 : ℤ) := Int.cast_le.mp h1r
    omega
  let M : Finset (Sym2 V) :=
    (Finset.univ.filter (fun e : G.edgeSet => z e = 1)).image Subtype.val
  have hM_sub : M ⊆ G.edgeFinset := fun e he => by
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr e'.2
  have hM_deg : ∀ v : V, (M.filter (fun e => v ∈ e)).card ≤ 1 := fun v => by
    have hrow := (hzP.2 v).2
    dsimp only at hrow
    have hcast : ∑ e : G.edgeSet, (incMat G v e : ℝ) * (z e : ℝ) =
        ((M.filter (fun e => v ∈ e)).card : ℝ) := by
      calc ∑ e : G.edgeSet, (incMat G v e : ℝ) * (z e : ℝ)
          = ∑ e : G.edgeSet, if v ∈ e.1 ∧ z e = 1 then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun e _ => by
                rcases hz01 e with h0 | h1
                · simp [incMat, h0]
                · simp [incMat, h1]
        _ = ((Finset.univ.filter (fun e : G.edgeSet => v ∈ e.1 ∧ z e = 1)).card : ℝ) := by
              simp
        _ = ((M.filter (fun e => v ∈ e)).card : ℝ) := by
              congr 1
              refine Finset.card_bij (fun e _ => e.1)
                (fun e he => Finset.mem_filter.mpr
                  ⟨Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩, rfl⟩,
                   (Finset.mem_filter.mp he).2.1⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun e he => by
                  obtain ⟨heM, hve⟩ := Finset.mem_filter.mp he
                  obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp heM
                  exact ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve, (Finset.mem_filter.mp he').2⟩, rfl⟩)
    rw [hcast] at hrow
    have hnat : ((M.filter (fun e => v ∈ e)).card : ℝ) ≤ (1 : ℝ) := by simpa using hrow
    exact_mod_cast hnat
  have hM : IsMatching G M := ⟨hM_sub, hM_deg⟩
  refine ⟨M, hM, fun x hx => ?_⟩
  let xBox : G.edgeSet → ℝ := fun e => x e.1
  have hxBox : xBox ∈ TotalUnimodularity.BoxPoly (incMat G) (fun _ => 0) (fun _ => 1)
      (fun _ => 0) (fun _ => 1) := by
    refine ⟨fun e => ⟨by simpa [xBox] using hx.1 e.1, ?_⟩, fun v => ⟨?_, ?_⟩⟩
    · rcases e with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with | h u v =>
      have hmem : s(u, v) ∈ incidentEdges G u :=
        mem_incidentEdges.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he₀, Sym2.mem_mk_left u v⟩
      have hle1 : x s(u, v) ≤ 1 :=
        (Finset.single_le_sum (fun f _ => hx.1 f) hmem).trans (hx.2.2 u)
      simpa [xBox] using hle1
    · have hnn : 0 ≤ ∑ e : G.edgeSet, (incMat G v e : ℝ) * xBox e :=
        Finset.sum_nonneg fun e _ =>
          mul_nonneg (by dsimp only [incMat]; split_ifs <;> norm_num) (hx.1 e.1)
      simpa using hnn
    · have hle1 : ∑ e : G.edgeSet, (incMat G v e : ℝ) * xBox e ≤ 1 := by
        dsimp only [xBox]; rw [sum_incMat_eq_sum_incident]; exact hx.2.2 v
      simpa using hle1
  have hmin := hzmin xBox hxBox
  have hsum_z : ∑ e : G.edgeSet, (-w e.1) * (z e : ℝ) = -matchingWeight w M := by
    have h1 : ∑ e : G.edgeSet, w e.1 * (z e : ℝ) = matchingWeight w M := by
      calc ∑ e : G.edgeSet, w e.1 * (z e : ℝ)
          = ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet => z e = 1), w e.1 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun e _ => by
                rcases hz01 e with h0 | h1
                · simp [h0]
                · simp [h1]
        _ = matchingWeight w M := by
              dsimp only [matchingWeight, M]
              rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    calc ∑ e : G.edgeSet, (-w e.1) * (z e : ℝ)
        = -(∑ e : G.edgeSet, w e.1 * (z e : ℝ)) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = -matchingWeight w M := by rw [h1]
  have hsum_x : ∑ e : G.edgeSet, (-w e.1) * xBox e = -fracMatchingWeight G w x := by
    have h1 : ∑ e : G.edgeSet, w e.1 * x e.1 = fracMatchingWeight G w x := by
      dsimp only [fracMatchingWeight]
      rw [← Finset.sum_attach G.edgeFinset]
      refine Finset.sum_bij (fun e _ => ⟨e.1, SimpleGraph.mem_edgeFinset.mpr e.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg (fun t : {e // e ∈ G.edgeFinset} => t.1) h))
        (fun e _ => ⟨⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    calc ∑ e : G.edgeSet, (-w e.1) * xBox e
        = -(∑ e : G.edgeSet, w e.1 * x e.1) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = -fracMatchingWeight G w x := by rw [h1]
  linarith

theorem bipartite_fracMatchingNumber_eq_matchingNumber {G : SimpleGraph V}
    (s : V → Bool) (hs : ∀ u v : V, G.Adj u v → s u ≠ s v) (w : Sym2 V → ℝ) :
    fracMatchingNumberW G w = matchingNumberW G w := by
  obtain ⟨M, hM, hmax⟩ := bipartite_fracMatching_eq_integral s hs w
  apply le_antisymm
  · refine csSup_le ⟨matchingWeight w M, matchingIndicator M, isMatching_mem_fracMatchingPolytope hM,
      fracMatchingWeight_indicator hM.1⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hmax x hx).trans (matchingWeight_le_matchingNumberW hM)
  · exact matchingNumberW_le_fracMatchingNumberW G w

/-- **Bipartite Kőnig–Egerváry Theorem** directly from `DATG.Core.TotalUnimodularity.tu_integral_packing_covering`! -/
theorem bipartite_konig_duality {G : SimpleGraph V}
    (s : V → Bool) (hs : ∀ u v : V, G.Adj u v → s u ≠ s v) :
    ∃ (C : Finset V) (M : Finset (Sym2 V)),
      (∀ e ∈ G.edgeFinset, ∃ v ∈ C, v ∈ e) ∧
      IsMatching G M ∧
      C.card = M.card := by
  let MT : Matrix G.edgeSet V ℤ := Matrix.transpose (incMat G)
  have hTU : TotalUnimodularity.IsTotallyUnimodular MT :=
    (bipartite_incMat_isTotallyUnimodular s hs).transpose
  have hnn : ∀ e v, 0 ≤ MT e v := fun e v => by dsimp only [MT, Matrix.transpose_apply, incMat]; split_ifs <;> omega
  have hfeas : ∀ e : G.edgeSet, 0 < (1 : ℕ) → ∃ v : V, MT e v = 1 := fun e _ => by
    rcases e with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with | h u v =>
    exact ⟨u, by simp [MT, incMat]⟩
  obtain ⟨⟨x, y, hcov, hpack, heq⟩, _, _, _⟩ :=
    TotalUnimodularity.tu_integral_packing_covering hTU hnn (fun _ => 1) (fun _ => 1) hfeas
  let C : Finset V := Finset.univ.filter (fun v => 1 ≤ x v)
  let M : Finset (Sym2 V) := (Finset.univ.filter (fun e : G.edgeSet => 1 ≤ y e)).image Subtype.val
  have hC_cov : ∀ e ∈ G.edgeFinset, ∃ v ∈ C, v ∈ e := fun e he => by
    have h1 : (1 : ℤ) ≤ ∑ v : V, MT ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩ v * (x v : ℤ) :=
      hcov ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
    by_contra hno; push Not at hno
    have h0 : ∑ v : V, MT ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩ v * (x v : ℤ) = 0 :=
      Finset.sum_eq_zero fun v _ => by
        by_cases hve : v ∈ e
        · have hx0 : x v = 0 := by have := hno v; by_contra hne; exact this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) hve
          simp [hx0]
        · simp [MT, incMat, hve]
    omega
  have hM_sub : M ⊆ G.edgeFinset := fun e he => by
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr e'.2
  have hM_deg : ∀ v : V, (M.filter (fun e => v ∈ e)).card ≤ 1 := fun v => by
    have h1 : ∑ e : G.edgeSet, MT e v * (y e : ℤ) ≤ (1 : ℤ) := hpack v
    have hle : ((M.filter (fun e => v ∈ e)).card : ℤ) ≤ ∑ e : G.edgeSet, MT e v * (y e : ℤ) := by
      have hcard_eq : (M.filter (fun e => v ∈ e)).card =
          (Finset.univ.filter (fun e : G.edgeSet => v ∈ e.1 ∧ 1 ≤ y e)).card :=
        Finset.card_bij (fun e he => ⟨e, SimpleGraph.mem_edgeFinset.mp (hM_sub (Finset.mem_filter.mp he).1)⟩)
          (fun e he => by
            obtain ⟨hm, hve⟩ := Finset.mem_filter.mp he
            obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hm
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve, (Finset.mem_filter.mp he').2⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun e he => ⟨e.1, Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩, rfl⟩,
             (Finset.mem_filter.mp he).2.1⟩, rfl⟩)
      rw [hcard_eq]
      calc ((Finset.univ.filter (fun e : G.edgeSet => v ∈ e.1 ∧ 1 ≤ y e)).card : ℤ)
          = ∑ e : G.edgeSet, if v ∈ e.1 ∧ 1 ≤ y e then (1 : ℤ) else 0 := by simp
        _ ≤ ∑ e : G.edgeSet, MT e v * (y e : ℤ) := Finset.sum_le_sum fun e _ => by
              dsimp only [MT, Matrix.transpose_apply, incMat]
              by_cases hve : v ∈ e.1 <;> by_cases hye : 1 ≤ y e <;> simp [hve, hye]
    omega
  have hC_le_sum : C.card ≤ ∑ v : V, 1 * x v := by
    calc C.card = ∑ v : V, if 1 ≤ x v then 1 else 0 := by simp [C]
      _ ≤ ∑ v : V, 1 * x v := Finset.sum_le_sum fun v _ => by split_ifs <;> omega
  have hM_le_sum : M.card ≤ ∑ e : G.edgeSet, 1 * y e := by
    have hmc : M.card = (Finset.univ.filter (fun e : G.edgeSet => 1 ≤ y e)).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    rw [hmc]
    calc (Finset.univ.filter (fun e : G.edgeSet => 1 ≤ y e)).card
        = ∑ e : G.edgeSet, if 1 ≤ y e then 1 else 0 := by simp
      _ ≤ ∑ e : G.edgeSet, 1 * y e := Finset.sum_le_sum fun e _ => by split_ifs <;> omega
  have hM_ge_C : C.card ≥ M.card := by
    have h1 : ∀ e ∈ M, ∃ v ∈ C, v ∈ e := fun e he => hC_cov e (hM_sub he)
    calc M.card = ∑ _e ∈ M, 1 := by simp
      _ ≤ ∑ e ∈ M, (C.filter (fun v => v ∈ e)).card :=
            Finset.sum_le_sum fun e he => Finset.card_pos.mpr (by
              obtain ⟨v, hvC, hve⟩ := h1 e he; exact ⟨v, Finset.mem_filter.mpr ⟨hvC, hve⟩⟩)
      _ = ∑ e ∈ M, ∑ v ∈ C, (if v ∈ e then 1 else 0) := Finset.sum_congr rfl fun _ _ => by simp
      _ = ∑ v ∈ C, ∑ e ∈ M, (if v ∈ e then 1 else 0) := Finset.sum_comm
      _ = ∑ v ∈ C, (M.filter (fun e => v ∈ e)).card := Finset.sum_congr rfl fun _ _ => by simp
      _ ≤ ∑ _v ∈ C, 1 := Finset.sum_le_sum fun v _ => hM_deg v
      _ = C.card := by simp
  have hsum_le_M : ∑ e : G.edgeSet, 1 * y e ≤ M.card := by
    have hle1 : ∀ e : G.edgeSet, y e ≤ 1 := fun e => by
      rcases e with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with | h u v =>
      have hp : ∑ e' : G.edgeSet, MT e' u * (y e' : ℤ) ≤ (1 : ℤ) := hpack u
      have hs := Finset.single_le_sum (f := fun e' : G.edgeSet => MT e' u * (y e' : ℤ))
        (fun e' _ => mul_nonneg (hnn e' u) (Int.natCast_nonneg _))
        (Finset.mem_univ (⟨s(u, v), he₀⟩ : G.edgeSet))
      have hval : MT ⟨s(u, v), he₀⟩ u = 1 := by simp [MT, incMat]
      rw [hval, one_mul] at hs; omega
    have hmc : M.card = (Finset.univ.filter (fun e : G.edgeSet => 1 ≤ y e)).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    rw [hmc]
    calc ∑ e : G.edgeSet, 1 * y e
        ≤ ∑ e : G.edgeSet, if 1 ≤ y e then 1 else 0 := Finset.sum_le_sum fun e _ => by
            have := hle1 e; split_ifs <;> omega
      _ = (Finset.univ.filter (fun e : G.edgeSet => 1 ≤ y e)).card := by simp
  exact ⟨C, M, hC_cov, ⟨hM_sub, hM_deg⟩, by omega⟩

/-- Bipartite double cover `G × K_2` on `V ⊕ V`. -/
def doubleCover (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inr v => G.Adj u v
    | Sum.inr u, Sum.inl v => G.Adj u v
    | _, _ => False
  symm := ⟨by intro x y h; cases x <;> cases y <;> first | exact False.elim h | exact G.symm.symm _ _ h⟩
  loopless := ⟨by intro x h; cases x <;> exact h⟩

omit [DecidableEq V] in
private lemma doubleCover_edge_inl_inr {G : SimpleGraph V} {u v : V} :
    s(Sum.inl u, Sum.inr v) ∈ (doubleCover G).edgeFinset ↔ s(u, v) ∈ G.edgeFinset := by
  rw [mem_edgeFinset_adj, mem_edgeFinset_adj]; rfl

omit [DecidableEq V] in
private lemma doubleCover_edge_inr_inl {G : SimpleGraph V} {u v : V} :
    s(Sum.inr u, Sum.inl v) ∈ (doubleCover G).edgeFinset ↔ s(u, v) ∈ G.edgeFinset := by
  rw [mem_edgeFinset_adj, mem_edgeFinset_adj]; rfl

/-- Half-integral average of a matching `M'` in `doubleCover G`. -/
private noncomputable def halfAvg (M' : Finset (Sym2 (V ⊕ V))) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v =>
    ((if s(Sum.inl u, Sum.inr v) ∈ M' then (1 : ℝ) else 0) +
     (if s(Sum.inl v, Sum.inr u) ∈ M' then (1 : ℝ) else 0)) / 2,
    fun u v => by ring⟩

private lemma exists_halfIntegral_opt_raw (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    ∃ x : Sym2 V → ℝ,
      InFracMatchingPolytope G x ∧
      (∀ e : Sym2 V, x e = 0 ∨ x e = 1 / 2 ∨ x e = 1) ∧
      ∀ y : Sym2 V → ℝ, InFracMatchingPolytope G y →
        fracMatchingWeight G w y ≤ fracMatchingWeight G w x := by
  let wDC : Sym2 (V ⊕ V) → ℝ := Sym2.lift ⟨fun x y => match x, y with
    | Sum.inl u, Sum.inr v => w s(u, v)
    | Sum.inr u, Sum.inl v => w s(v, u)
    | _, _ => 0, fun x y => by cases x <;> cases y <;> simp⟩
  have hsDC : ∀ x y : V ⊕ V, (doubleCover G).Adj x y → x.isLeft ≠ y.isLeft := by
    intro x y h; cases x <;> cases y <;> simp_all [doubleCover]
  obtain ⟨M', hM', hM'_max⟩ := bipartite_fracMatching_eq_integral Sum.isLeft hsDC wDC
  let x : Sym2 V → ℝ := halfAvg M'
  have hx_val : ∀ e : Sym2 V, x e = 0 ∨ x e = 1 / 2 ∨ x e = 1 := fun e => by
    induction e using Sym2.ind with | h u v =>
    dsimp only [x, halfAvg, Sym2.lift_mk]
    split_ifs <;> norm_num
  have hx_nn : ∀ e : Sym2 V, 0 ≤ x e := fun e => by
    rcases hx_val e with h | h | h <;> linarith
  have hx_supp : ∀ e : Sym2 V, e ∉ G.edgeFinset → x e = 0 := fun e he => by
    induction e using Sym2.ind with | h u v =>
    have h1 : s(Sum.inl u, Sum.inr v) ∉ M' := fun hm =>
      he (doubleCover_edge_inl_inr.mp (hM'.1 hm))
    have h2 : s(Sum.inl v, Sum.inr u) ∉ M' := fun hm =>
      he (by rw [Sym2.eq_swap]; exact doubleCover_edge_inl_inr.mp (hM'.1 hm))
    simp [x, halfAvg, h1, h2]
  have hsum_M'_side : ∀ (u : V),
      ∑ e ∈ incidentEdges G u, x e =
        (((M'.filter (fun e => Sum.inl u ∈ e)).card +
          (M'.filter (fun e => Sum.inr u ∈ e)).card : ℕ) : ℝ) / 2 := by
    intro u
    have hL : ∀ (s : Sym2 (V ⊕ V)), s ∈ M' → Sum.inl u ∈ s →
        ∃ v : V, G.Adj u v ∧ s = s(Sum.inl u, Sum.inr v) := fun s hs hu => by
      induction s using Sym2.ind with | h a b =>
      have hadj : (doubleCover G).Adj a b := SimpleGraph.mem_edgeFinset.mp (hM'.1 hs)
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · cases b with | inl _ => exact False.elim hadj | inr v => exact ⟨v, hadj, rfl⟩
      · cases a with | inl _ => exact False.elim hadj | inr v => exact ⟨v, hadj.symm, Sym2.eq_swap⟩
    have hR : ∀ (s : Sym2 (V ⊕ V)), s ∈ M' → Sum.inr u ∈ s →
        ∃ v : V, G.Adj u v ∧ s = s(Sum.inl v, Sum.inr u) := fun s hs hu => by
      induction s using Sym2.ind with | h a b =>
      have hadj : (doubleCover G).Adj a b := SimpleGraph.mem_edgeFinset.mp (hM'.1 hs)
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · cases b with | inl v => exact ⟨v, hadj, Sym2.eq_swap⟩ | inr _ => exact False.elim hadj
      · cases a with | inl v => exact ⟨v, hadj.symm, rfl⟩ | inr _ => exact False.elim hadj
    have hnb_bij : ∑ e ∈ incidentEdges G u, x e =
        ∑ v ∈ G.neighborFinset u,
          (((if s(Sum.inl u, Sum.inr v) ∈ M' then (1 : ℝ) else 0) +
            (if s(Sum.inl v, Sum.inr u) ∈ M' then (1 : ℝ) else 0)) / 2) := by
      rw [sum_incidentEdges_eq_sum_neighborFinset]
      rfl
    rw [hnb_bij, ← Finset.sum_div, Finset.sum_add_distrib]
    have hcL : ∑ v ∈ G.neighborFinset u, (if s(Sum.inl u, Sum.inr v) ∈ M' then (1 : ℝ) else 0) =
        ((M'.filter (fun e => Sum.inl u ∈ e)).card : ℝ) := by
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine Finset.card_bij (fun v _ => s(Sum.inl u, Sum.inr v))
        (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, Sym2.mem_mk_left _ _⟩)
        (fun v₁ _ v₂ _ h => by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Sum.inr.inj h2
          · exact False.elim (by cases h1))
        (fun s hs => by
          obtain ⟨v, hadj, rfl⟩ := hL s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2
          exact ⟨v, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mpr hadj, (Finset.mem_filter.mp hs).1⟩, rfl⟩)
    have hcR : ∑ v ∈ G.neighborFinset u, (if s(Sum.inl v, Sum.inr u) ∈ M' then (1 : ℝ) else 0) =
        ((M'.filter (fun e => Sum.inr u ∈ e)).card : ℝ) := by
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine Finset.card_bij (fun v _ => s(Sum.inl v, Sum.inr u))
        (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, Sym2.mem_mk_right _ _⟩)
        (fun v₁ _ v₂ _ h => by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Sum.inl.inj h1
          · exact False.elim (by cases h1))
        (fun s hs => by
          obtain ⟨v, hadj, rfl⟩ := hR s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2
          exact ⟨v, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mpr hadj, (Finset.mem_filter.mp hs).1⟩, rfl⟩)
    rw [hcL, hcR, Nat.cast_add]
  have hx_poly : InFracMatchingPolytope G x := by
    refine ⟨hx_nn, hx_supp, fun u => ?_⟩
    rw [hsum_M'_side u]
    have h1 : (M'.filter (fun e => Sum.inl u ∈ e)).card ≤ 1 := hM'.2 (Sum.inl u)
    have h2 : (M'.filter (fun e => Sum.inr u ∈ e)).card ≤ 1 := hM'.2 (Sum.inr u)
    have hsum2 : ((M'.filter (fun e => Sum.inl u ∈ e)).card : ℝ) +
        ((M'.filter (fun e => Sum.inr u ∈ e)).card : ℝ) ≤ 2 := by exact_mod_cast (by omega : _ ≤ 2)
    rw [Nat.cast_add]; linarith
  let f_pair : Sym2 V → Finset (Sym2 (V ⊕ V)) :=
    Sym2.lift ⟨fun u v => {s(Sum.inl u, Sum.inr v), s(Sum.inl v, Sum.inr u)},
      fun u v => by ext z; simp [or_comm]⟩
  have hpart_DC : (doubleCover G).edgeFinset = G.edgeFinset.biUnion f_pair := by
    ext z; induction z using Sym2.ind with | h a b =>
    simp only [Finset.mem_biUnion, f_pair]
    constructor
    · intro h
      have hadj : (doubleCover G).Adj a b := mem_edgeFinset_adj.mp h
      cases a with
      | inl u => cases b with
        | inl _ => exact False.elim hadj
        | inr v => exact ⟨s(u, v), mem_edgeFinset_adj.mpr hadj, by simp⟩
      | inr u => cases b with
        | inl v => exact ⟨s(u, v), mem_edgeFinset_adj.mpr hadj, by simp [Sym2.eq_swap]⟩
        | inr _ => exact False.elim hadj
    · rintro ⟨e, he, hz⟩
      induction e using Sym2.ind with | h u v =>
      simp only [Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton] at hz
      have hadj : G.Adj u v := mem_edgeFinset_adj.mp he
      rcases hz with h | h <;> rw [h, mem_edgeFinset_adj]
      · exact hadj
      · exact hadj.symm
  have hdisj_DC : (G.edgeFinset : Set (Sym2 V)).PairwiseDisjoint f_pair := by
    intro e₁ _ e₂ _ hne
    change Disjoint (f_pair e₁) (f_pair e₂)
    rw [Finset.disjoint_left]; intro z hz1 hz2
    induction e₁ using Sym2.ind with | h u₁ v₁ =>
    induction e₂ using Sym2.ind with | h u₂ v₂ =>
    simp only [f_pair, Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    apply hne
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · rw [Sum.inl.inj h1, Sum.inr.inj h2]
    · cases h1
    · rw [Sum.inl.inj h1, Sum.inr.inj h2, Sym2.eq_swap]
    · cases h1
    · rw [Sum.inl.inj h1, Sum.inr.inj h2, Sym2.eq_swap]
    · cases h1
    · rw [Sum.inl.inj h1, Sum.inr.inj h2]
    · cases h1
  have hdouble_sum : ∀ (f : Sym2 V → ℝ),
      ∑ e ∈ (doubleCover G).edgeFinset,
        (Sym2.lift ⟨fun a b => match a, b with
          | Sum.inl u, Sum.inr v => f s(u, v)
          | Sum.inr u, Sum.inl v => f s(v, u)
          | _, _ => 0, fun a b => by cases a <;> cases b <;> simp⟩) e =
        2 * ∑ e ∈ G.edgeFinset, f e := by
    intro f
    rw [hpart_DC, Finset.sum_biUnion hdisj_DC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with | h u v =>
    have hne : u ≠ v := G.ne_of_adj (mem_edgeFinset_adj.mp he)
    have hne_s : s(Sum.inl u, Sum.inr v) ≠ s(Sum.inl v, Sum.inr u) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne (Sum.inl.inj h1)
      · cases h1
    simp only [f_pair, Sym2.lift_mk, Finset.sum_pair hne_s]
    rw [Sym2.eq_swap (a := v) (b := u)]; ring
  have hx_wt : matchingWeight wDC M' = 2 * fracMatchingWeight G w x := by
    have hpair : matchingWeight wDC M' =
        ∑ e ∈ (doubleCover G).edgeFinset, wDC e * matchingIndicator M' e := by
      rw [← fracMatchingWeight_indicator hM'.1]; rfl
    rw [hpair, hpart_DC, Finset.sum_biUnion hdisj_DC]
    dsimp only [fracMatchingWeight]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with | h u v =>
    have hne : u ≠ v := G.ne_of_adj (mem_edgeFinset_adj.mp he)
    have hne_s : s(Sum.inl u, Sum.inr v) ≠ s(Sum.inl v, Sum.inr u) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne (Sum.inl.inj h1)
      · cases h1
    simp only [f_pair, Sym2.lift_mk, Finset.sum_pair hne_s, wDC, matchingIndicator, x, halfAvg]
    rw [Sym2.eq_swap (a := v) (b := u)]; ring
  refine ⟨x, hx_poly, hx_val, fun y hy => ?_⟩
  let yDC : Sym2 (V ⊕ V) → ℝ := Sym2.lift ⟨fun a b => match a, b with
    | Sum.inl u, Sum.inr v => y s(u, v)
    | Sum.inr u, Sum.inl v => y s(v, u)
    | _, _ => 0, fun a b => by cases a <;> cases b <;> simp⟩
  have hyDC_poly : InFracMatchingPolytope (doubleCover G) yDC := by
    refine ⟨fun e => by induction e using Sym2.ind with | h a b => cases a <;> cases b <;> simp [yDC, hy.1],
      fun e he => by
        induction e using Sym2.ind with | h a b =>
        cases a with
        | inl u => cases b with
          | inl _ => simp [yDC]
          | inr v =>
            simp only [yDC, Sym2.lift_mk]
            exact hy.2.1 s(u, v) (fun h => he (doubleCover_edge_inl_inr.mpr h))
        | inr u => cases b with
          | inl v =>
            simp only [yDC, Sym2.lift_mk]
            exact hy.2.1 s(v, u) (fun h => he (doubleCover_edge_inr_inl.mpr (by rwa [Sym2.eq_swap])))
          | inr _ => simp [yDC],
      fun z => by
        rw [sum_incidentEdges_eq_sum_neighborFinset]
        cases z with
        | inl u =>
          calc ∑ w ∈ (doubleCover G).neighborFinset (Sum.inl u), yDC s(Sum.inl u, w)
              = ∑ v ∈ G.neighborFinset u, y s(u, v) :=
                  Finset.sum_bij (fun w hw => by
                    cases w with
                    | inl _ => exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
                    | inr v => exact v)
                    (fun w hw => by
                      have ha := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
                      cases w with
                      | inl _ => exact False.elim ha
                      | inr v => exact (SimpleGraph.mem_neighborFinset G u v).mpr ha)
                    (fun w₁ hw₁ w₂ hw₂ h => by
                      cases w₁ with
                      | inl _ => exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hw₁)
                      | inr v₁ => cases w₂ with
                        | inl _ => exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hw₂)
                        | inr v₂ => exact congrArg Sum.inr h)
                    (fun v hv => ⟨Sum.inr v, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset G u v).mp hv), rfl⟩)
                    (fun w hw => by
                      cases w with
                      | inl _ => exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
                      | inr v => rfl)
            _ = ∑ e ∈ incidentEdges G u, y e := (sum_incidentEdges_eq_sum_neighborFinset G u y).symm
            _ ≤ 1 := hy.2.2 u
        | inr u =>
          calc ∑ w ∈ (doubleCover G).neighborFinset (Sum.inr u), yDC s(Sum.inr u, w)
              = ∑ v ∈ G.neighborFinset u, y s(u, v) :=
                  Finset.sum_bij (fun w hw => by
                    cases w with
                    | inl v => exact v
                    | inr _ => exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hw))
                    (fun w hw => by
                      have ha := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
                      cases w with
                      | inl v => exact (SimpleGraph.mem_neighborFinset G u v).mpr ha
                      | inr _ => exact False.elim ha)
                    (fun w₁ hw₁ w₂ hw₂ h => by
                      cases w₁ with
                      | inl v₁ => cases w₂ with
                        | inl v₂ => exact congrArg Sum.inl h
                        | inr _ => exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hw₂)
                      | inr _ => exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hw₁))
                    (fun v hv => ⟨Sum.inl v, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset G u v).mp hv), rfl⟩)
                    (fun w hw => by
                      cases w with
                      | inl v => dsimp only [yDC, Sym2.lift_mk]; rw [Sym2.eq_swap]
                      | inr _ => exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hw))
            _ = ∑ e ∈ incidentEdges G u, y e := (sum_incidentEdges_eq_sum_neighborFinset G u y).symm
            _ ≤ 1 := hy.2.2 u⟩
  have hy_wt : fracMatchingWeight (doubleCover G) wDC yDC = 2 * fracMatchingWeight G w y := by
    have h := hdouble_sum (fun e => w e * y e)
    calc fracMatchingWeight (doubleCover G) wDC yDC
        = ∑ e ∈ (doubleCover G).edgeFinset,
            Sym2.lift ⟨fun a b => match a, b with
              | Sum.inl u, Sum.inr v => (fun e => w e * y e) s(u, v)
              | Sum.inr u, Sum.inl v => (fun e => w e * y e) s(v, u)
              | _, _ => 0, fun a b => by cases a <;> cases b <;> simp⟩ e := by
            refine Finset.sum_congr rfl fun e _ => ?_
            induction e using Sym2.ind with | h a b => cases a <;> cases b <;> simp [wDC, yDC]
      _ = 2 * ∑ e ∈ G.edgeFinset, w e * y e := h
      _ = 2 * fracMatchingWeight G w y := rfl
  have hle := hM'_max yDC hyDC_poly
  linarith

/-- Predicate: `x` takes values only in `{0, 1/2, 1}`. -/
def IsHalfIntegral (x : Sym2 V → ℝ) : Prop :=
  ∀ e : Sym2 V, x e = 0 ∨ x e = 1 / 2 ∨ x e = 1

/-- Half-valued edges of `x`. -/
noncomputable def halfEdges (G : SimpleGraph V) (x : Sym2 V → ℝ) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => x e = 1 / 2)

/-- Integral (`= 1`) edges of `x`. -/
noncomputable def oneEdges (G : SimpleGraph V) (x : Sym2 V → ℝ) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => x e = 1)

/-- Subgraph spanned by the half-valued edges of `x`. -/
noncomputable def halfGraph (G : SimpleGraph V) (x : Sym2 V → ℝ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (halfEdges G x : Set (Sym2 V))

omit [DecidableEq V] in
lemma halfGraph_edgeFinset {G : SimpleGraph V} {x : Sym2 V → ℝ} :
    (halfGraph G x).edgeFinset = halfEdges G x := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, halfGraph, SimpleGraph.edgeSet_fromEdgeSet]
  constructor
  · exact fun h => h.1
  · intro he
    refine ⟨he, ?_⟩
    induction e using Sym2.ind with | h u v =>
    intro hd
    exact sym2_mem_edgeFinset_ne (Finset.mem_filter.mp he).1 (by simpa [Sym2.diagSet] using hd)

lemma halfEdges_deg_le_two {G : SimpleGraph V} {x : Sym2 V → ℝ}
    (hx : InFracMatchingPolytope G x) (v : V) :
    ((halfEdges G x).filter (fun e => v ∈ e)).card ≤ 2 := by
  have h1 : (((halfEdges G x).filter (fun e => v ∈ e)).card : ℝ) * (1 / 2) ≤
      ∑ e ∈ incidentEdges G v, x e := by
    calc (((halfEdges G x).filter (fun e => v ∈ e)).card : ℝ) * (1 / 2)
        = ∑ e ∈ (halfEdges G x).filter (fun e => v ∈ e), x e := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun e he => ?_
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.symm
      _ ≤ ∑ e ∈ incidentEdges G v, x e :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
              obtain ⟨hh, hv⟩ := Finset.mem_filter.mp he
              exact mem_incidentEdges.mpr ⟨(Finset.mem_filter.mp hh).1, hv⟩)
              (fun e _ _ => hx.1 e)
  have h2 := hx.2.2 v
  have h3 : (((halfEdges G x).filter (fun e => v ∈ e)).card : ℝ) ≤ 2 := by linarith
  exact_mod_cast h3

lemma oneEdges_disjoint_halfEdges_vert {G : SimpleGraph V} {x : Sym2 V → ℝ}
    (hx : InFracMatchingPolytope G x) {v : V}
    (hv1 : ∃ e ∈ oneEdges G x, v ∈ e) :
    ∀ e ∈ halfEdges G x, v ∉ e := by
  obtain ⟨e₁, he₁, hve₁⟩ := hv1
  intro e₂ he₂ hve₂
  have hne : e₁ ≠ e₂ := fun h => by
    have h1 := (Finset.mem_filter.mp he₁).2
    have h2 := (Finset.mem_filter.mp he₂).2
    rw [h] at h1; linarith
  have hm1 : e₁ ∈ incidentEdges G v := mem_incidentEdges.mpr ⟨(Finset.mem_filter.mp he₁).1, hve₁⟩
  have hm2 : e₂ ∈ incidentEdges G v := mem_incidentEdges.mpr ⟨(Finset.mem_filter.mp he₂).1, hve₂⟩
  have hsum : x e₁ + x e₂ ≤ ∑ e ∈ incidentEdges G v, x e := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
      rcases Finset.mem_insert.mp he with rfl | h
      · exact hm1
      · rw [Finset.mem_singleton.mp h]; exact hm2) (fun e _ _ => hx.1 e)
  have h1 := (Finset.mem_filter.mp he₁).2
  have h2 := (Finset.mem_filter.mp he₂).2
  linarith [hx.2.2 v]

lemma oneEdges_isMatching {G : SimpleGraph V} {x : Sym2 V → ℝ}
    (hx : InFracMatchingPolytope G x) : IsMatching G (oneEdges G x) := by
  refine ⟨fun e he => (Finset.mem_filter.mp he).1, fun v => Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_⟩
  by_contra hne
  obtain ⟨h1, hv1⟩ := Finset.mem_filter.mp he₁
  obtain ⟨h2, hv2⟩ := Finset.mem_filter.mp he₂
  have hm1 : e₁ ∈ incidentEdges G v := mem_incidentEdges.mpr ⟨(Finset.mem_filter.mp h1).1, hv1⟩
  have hm2 : e₂ ∈ incidentEdges G v := mem_incidentEdges.mpr ⟨(Finset.mem_filter.mp h2).1, hv2⟩
  have hsum : x e₁ + x e₂ ≤ ∑ e ∈ incidentEdges G v, x e := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
      rcases Finset.mem_insert.mp he with rfl | h
      · exact hm1
      · rw [Finset.mem_singleton.mp h]; exact hm2) (fun e _ _ => hx.1 e)
  linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2, hx.2.2 v]

/-- Shift a half-integral fractional matching along a list of edges `E`, adding `+1/2` on
even-indexed edges and `-1/2` on odd-indexed edges (scaled by sign `s ∈ {1, -1}`). -/
private noncomputable def shiftHalf (x : Sym2 V → ℝ) (E : List (Sym2 V)) (s : ℝ) (e : Sym2 V) : ℝ :=
  x e + match E.idxOf? e with
    | some i => s * (if Even i then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
    | none => 0

private lemma list_getLast?_ne_nil {α : Type*} {l : List α} (h : l ≠ []) :
    ∃ a : α, l.getLast? = some a := by
  cases l with
  | nil => contradiction
  | cons x xs => exact ⟨(x :: xs).getLast (by simp), List.getLast?_eq_some_getLast (by simp)⟩

private lemma mod_add_cancel {m a t₁ t₂ : ℕ} (h1 : t₁ < m) (h2 : t₂ < m)
    (heq : (a + t₁) % m = (a + t₂) % m) : t₁ = t₂ := by
  have hm : (a + t₁) ≡ (a + t₂) [MOD m] := heq
  have ht : t₁ ≡ t₂ [MOD m] := Nat.ModEq.add_left_cancel' a hm
  simpa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using ht

private lemma exists_max_simple_path {H : SimpleGraph V} (v₀ : V) :
    ∃ p : List V, p.Nodup ∧ p.IsChain H.Adj ∧ p.head? = some v₀ ∧
      ∀ w : V, (∃ u : V, p.getLast? = some u ∧ H.Adj u w) → w ∈ p := by
  have haux : ∀ k : ℕ, ∀ p : List V, p.Nodup → p.IsChain H.Adj → p.head? = some v₀ →
      Fintype.card V - p.length = k →
      ∃ q : List V, q.Nodup ∧ q.IsChain H.Adj ∧ q.head? = some v₀ ∧
        ∀ w : V, (∃ u : V, q.getLast? = some u ∧ H.Adj u w) → w ∈ q := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p hnd hch hh hk
      by_cases hex : ∃ w : V, w ∉ p ∧ ∃ u : V, p.getLast? = some u ∧ H.Adj u w
      · obtain ⟨w, hwn, u, hu, huw⟩ := hex
        have hne : p ≠ [] := by intro h; simp [h] at hh
        have hnd' : (p ++ [w]).Nodup := by
          rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton w, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; intro h; exact hwn (h ▸ ha)⟩
        have hch' : (p ++ [w]).IsChain H.Adj := by
          rw [List.isChain_append]; refine ⟨hch, List.isChain_singleton w, fun a ha b hb => ?_⟩
          have hbw : b = w := (by simpa using hb : w = b).symm
          have hau : a = u := by
            have : p.getLast? = some a := ha
            exact Option.some.inj (this.symm.trans hu)
          subst hbw; subst hau; exact huw
        have hh' : (p ++ [w]).head? = some v₀ := by
          rw [List.head?_append_of_ne_nil p hne]; exact hh
        have hlen_le : (p ++ [w]).length ≤ Fintype.card V := hnd'.length_le_card
        have hlen_p : p.length < (p ++ [w]).length := by simp
        exact ih (Fintype.card V - (p ++ [w]).length) (by omega) (p ++ [w]) hnd' hch' hh' rfl
      · push Not at hex
        refine ⟨p, hnd, hch, hh, fun w ⟨u, hu, huw⟩ => ?_⟩
        by_contra hwn; exact hex w hwn u hu huw
  exact haux (Fintype.card V - 1) [v₀] (List.nodup_singleton v₀) (List.isChain_singleton v₀) rfl rfl

/-- Helper: degree in `halfGraph G x` equals count of incident edges in `halfEdges G x`. -/
private lemma card_filter_halfEdges_eq_degree {G : SimpleGraph V} {x : Sym2 V → ℝ} (v : V) :
    ((halfEdges G x).filter (fun e => v ∈ e)).card = (halfGraph G x).degree v :=
  card_filter_eq_degree_of_edgeSet halfGraph_edgeFinset.symm v

/-- Sum of `shiftHalf x E s` along edges incident to `v`, when `E` is nodup and consists of
edges in `halfEdges G x`. -/
private lemma shiftHalf_inc_sum {G : SimpleGraph V} {x : Sym2 V → ℝ}
    {E : List (Sym2 V)} (hEnd : E.Nodup) (hEsub : ∀ e ∈ E, e ∈ halfEdges G x)
    (s : ℝ) (v : V) :
    ∑ e ∈ incidentEdges G v, shiftHalf x E s e =
      (∑ e ∈ incidentEdges G v, x e) +
      s * ∑ i : Fin E.length,
        if v ∈ E[i] then (if Even i.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0 := by
  dsimp only [shiftHalf]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  have hsub : E.toFinset.filter (fun e => v ∈ e) ⊆ incidentEdges G v := fun e he => by
    obtain ⟨hE, hv⟩ := Finset.mem_filter.mp he
    exact mem_incidentEdges.mpr ⟨(Finset.mem_filter.mp (hEsub e (List.mem_toFinset.mp hE))).1, hv⟩
  have hL : ∑ e ∈ incidentEdges G v,
      (match E.idxOf? e with | some i => s * (if Even i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) | none => 0) =
      ∑ e ∈ E.toFinset.filter (fun e => v ∈ e),
        (match E.idxOf? e with | some i => s * (if Even i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) | none => 0) :=
    (Finset.sum_subset hsub fun e he hnot => by
      have hne : e ∉ E := fun h => hnot (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h, (mem_incidentEdges.mp he).2⟩)
      simp [List.idxOf?_eq_none_iff.mpr hne]).symm
  rw [hL]
  calc ∑ e ∈ E.toFinset.filter (fun e => v ∈ e),
        (match E.idxOf? e with | some i => s * (if Even i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) | none => 0)
      = ∑ i ∈ Finset.univ.filter (fun i : Fin E.length => v ∈ E[i]),
          s * (if Even i.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
          refine (Finset.sum_bij (fun (i : Fin E.length) _ => E[i])
            (fun i hi => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem i.2), (Finset.mem_filter.mp hi).2⟩)
            (fun i₁ _ i₂ _ heq => (List.nodup_iff_injective_getElem.mp hEnd) heq)
            (fun e he => by
              obtain ⟨hE, hv⟩ := Finset.mem_filter.mp he
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hE)
              exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
            (fun i _ => by
              have hidx : E.idxOf? E[i] = some i.1 := by
                rw [List.idxOf?_eq_some_iff]
                exact ⟨i.2, rfl, fun j hj hEq =>
                  (Nat.ne_of_lt hj) (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hEnd) (a₁ := ⟨j, hj.trans i.2⟩) (a₂ := i) hEq))⟩
              rw [hidx])).symm
    _ = ∑ i : Fin E.length,
          s * if v ∈ E[i] then (if Even i.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

omit [Fintype V] in
/-- Helper: sum of `±1/2` over indices of `listEdges p` incident to `v`. -/
private lemma listEdges_alt_deg_eq {p : List V} (hnd : p.Nodup) (v : V) :
    ∑ i : Fin (listEdges p).length,
      (if v ∈ (listEdges p)[i] then (if Even i.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0) =
    (if 2 ≤ p.length ∧ p.head? = some v then (1 / 2 : ℝ) else 0) +
    (if 2 ≤ p.length ∧ p.getLast? = some v then
      (if Even (p.length - 2) then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0) := by
  have hlen : (listEdges p).length = p.length - 1 := listEdges_length p
  by_cases hp2 : 2 ≤ p.length
  · simp only [hp2, true_and]
    have hmem_iff : ∀ i : Fin (listEdges p).length,
        v ∈ (listEdges p)[i] ↔ p[i.1]'(by omega) = v ∨ p[i.1 + 1]'(by omega) = v := fun i => by
      have hg : (listEdges p)[i] = s(p[i.1]'(by omega), p[i.1 + 1]'(by omega)) := by
        rw [show (listEdges p)[i] = (listEdges p)[i.1] from rfl]
        simp [listEdges]
      rw [hg, Sym2.mem_iff, eq_comm (a := v), eq_comm (a := v)]
    by_cases hv : v ∈ p
    · obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hv
      have huniq : ∀ k (hk : k < p.length), p[k] = v → k = j := fun k hk hkv =>
        congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨k, hk⟩) (a₂ := ⟨j, hj⟩) (hkv.trans hjv.symm))
      have hhh : p.head? = some v ↔ j = 0 := by
        constructor
        · intro h; exact (huniq 0 (by omega) (list_head_eq_getElem0 h (by omega))).symm
        · intro h; subst h; rw [← hjv]; cases p with | nil => simp at hp2 | cons u us => simp
      have hll : p.getLast? = some v ↔ j = p.length - 1 := by
        constructor
        · intro h; exact (huniq (p.length - 1) (by omega) (list_last_eq_getElem h (by omega))).symm
        · intro h; subst h
          have hne : p ≠ [] := by intro hn; simp [hn] at hp2
          obtain ⟨w, hw⟩ := list_getLast?_ne_nil hne
          have hwe : w = v := (list_last_eq_getElem hw (by omega)).symm.trans hjv
          exact hwe ▸ hw
      by_cases hj0 : j = 0
      · subst hj0
        have hsum : ∑ i : Fin (listEdges p).length,
            (if v ∈ (listEdges p)[i] then (if Even i.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0) = (1 / 2 : ℝ) := by
          rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (listEdges p).length)]
          · have hm : v ∈ (listEdges p)[(⟨0, by omega⟩ : Fin (listEdges p).length)] := (hmem_iff ⟨0, by omega⟩).mpr (Or.inl hjv)
            change (if v ∈ (listEdges p)[(⟨0, by omega⟩ : Fin (listEdges p).length)] then _ else 0) = 1 / 2
            simp only [hm, ↓reduceIte, Even.zero]
          · intro i _ hne
            have hne0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
            have hn : v ∉ (listEdges p)[i] := by
              rw [hmem_iff i]; rintro (h | h)
              · exact hne0 (huniq i.1 (by omega) h)
              · have := huniq (i.1 + 1) (by omega) h; omega
            change (if v ∈ (listEdges p)[i] then _ else 0) = 0
            simp only [hn, ↓reduceIte]
          · intro h0; exact False.elim (h0 (Finset.mem_univ _))
        rw [hsum]; simp [hhh.mpr rfl, show ¬(0 = p.length - 1) by omega, hll]
      · by_cases hjl : j = p.length - 1
        · subst hjl
          have hsum : ∑ i : Fin (listEdges p).length,
              (if v ∈ (listEdges p)[i] then (if Even i.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0) =
              if Even (p.length - 2) then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
            rw [Finset.sum_eq_single (⟨p.length - 2, by omega⟩ : Fin (listEdges p).length)]
            · have hm : v ∈ (listEdges p)[(⟨p.length - 2, by omega⟩ : Fin (listEdges p).length)] :=
                (hmem_iff ⟨p.length - 2, by omega⟩).mpr
                  (Or.inr (by simpa [show p.length - 2 + 1 = p.length - 1 by omega] using hjv))
              change (if v ∈ (listEdges p)[(⟨p.length - 2, by omega⟩ : Fin (listEdges p).length)] then _ else 0) = _
              simp only [hm, ↓reduceIte]
            · intro i _ hne
              have hneL : i.1 ≠ p.length - 2 := fun h => hne (Fin.ext h)
              have hn : v ∉ (listEdges p)[i] := by
                rw [hmem_iff i]; rintro (h | h)
                · have := huniq i.1 (by omega) h; omega
                · have := huniq (i.1 + 1) (by omega) h; omega
              change (if v ∈ (listEdges p)[i] then _ else 0) = 0
              simp only [hn, ↓reduceIte]
            · intro h0; exact False.elim (h0 (Finset.mem_univ _))
          rw [hsum]; simp [hll.mpr rfl, show ¬(p.length - 1 = 0) by omega, hhh]
        · let i1 : Fin (listEdges p).length := ⟨j - 1, by omega⟩
          let i2 : Fin (listEdges p).length := ⟨j, by omega⟩
          have hne12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp only [i1, i2] at this; omega
          have hsum : ∑ i : Fin (listEdges p).length,
              (if v ∈ (listEdges p)[i] then (if Even i.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0) = 0 := by
            rw [← Finset.sum_subset (Finset.subset_univ ({i1, i2} : Finset (Fin (listEdges p).length)))]
            · rw [Finset.sum_pair hne12]
              have hm1 := (hmem_iff i1).mpr (Or.inr (by dsimp only [i1]; simpa [show j - 1 + 1 = j by omega] using hjv))
              have hm2 := (hmem_iff i2).mpr (Or.inl hjv)
              simp only [hm1, hm2, ↓reduceIte, i1, i2]
              by_cases he : Even j
              · have hno : ¬Even (j - 1) := by obtain ⟨m, hm⟩ := he; intro ⟨r, hr⟩; omega
                simp [he, hno]
              · have he1 : Even (j - 1) := by obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he; exact ⟨m, by omega⟩
                simp [he, he1]
            · intro i _ hni
              have hne1 : i.1 ≠ j - 1 := fun h => hni (by simp [show i = i1 from Fin.ext h])
              have hne2 : i.1 ≠ j := fun h => hni (by simp [show i = i2 from Fin.ext h])
              have hn : v ∉ (listEdges p)[i] := by
                rw [hmem_iff i]; rintro (h | h)
                · exact hne2 (huniq i.1 (by omega) h)
                · have := huniq (i.1 + 1) (by omega) h; omega
              change (if v ∈ (listEdges p)[i] then _ else 0) = 0
              simp only [hn, ↓reduceIte]
          rw [hsum]; simp [hhh, hll, hj0, hjl]
    · have hhh : p.head? ≠ some v := fun h => hv (List.mem_of_mem_head? h)
      have hll : p.getLast? ≠ some v := fun h => hv (List.mem_of_mem_getLast? h)
      have hsum : ∑ i : Fin (listEdges p).length,
          (if v ∈ (listEdges p)[i] then (if Even i.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hn : v ∉ (listEdges p)[i] := by
            rw [hmem_iff i]; rintro (h | h)
            · exact hv (h ▸ List.getElem_mem (by omega))
            · exact hv (h ▸ List.getElem_mem (by omega))
          change (if v ∈ (listEdges p)[i] then _ else 0) = 0
          simp only [hn, ↓reduceIte]
      rw [hsum]; simp [hhh, hll]
  · have h0 : (listEdges p).length = 0 := by omega
    have hemp : IsEmpty (Fin (listEdges p).length) := by rw [h0]; infer_instance
    simp [hp2]

/-- **Balinski's Half-Integrality & Odd-Cycle Decomposition Theorem (1965):**
For every finite simple graph `G` and real weights `w : Sym2 V → ℝ`, there exists an optimal
fractional matching `x*` achieving `fracMatchingNumberW G w` such that:
1. `x*` is half-integral (`x* e ∈ {0, 1/2, 1}`),
2. `oneEdges G x*` is a matching vertex-disjoint from `halfEdges G x*`,
3. every vertex incident to `halfEdges G x*` has degree exactly `2` in `halfGraph G x*`, and
4. every connected component of `halfGraph G x*` with at least one edge is a simple odd cycle
   (represented by a nodup vertex list `p` of odd length `≥ 3` with cyclic adjacency and exact
   vertex set equal to the component). -/
theorem fracMatching_halfIntegral_opt (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    ∃ x : Sym2 V → ℝ,
      InFracMatchingPolytope G x ∧
      IsHalfIntegral x ∧
      fracMatchingWeight G w x = fracMatchingNumberW G w ∧
      IsMatching G (oneEdges G x) ∧
      (∀ e₁ ∈ oneEdges G x, ∀ e₂ ∈ halfEdges G x, ∀ v : V, v ∈ e₁ → v ∉ e₂) ∧
      (∀ v : V, (∃ e ∈ halfEdges G x, v ∈ e) → (halfGraph G x).degree v = 2) ∧
      (∀ C : (halfGraph G x).ConnectedComponent,
        2 ≤ (compVerts (halfGraph G x) C).card →
        ∃ p : List V,
          p.Nodup ∧ 3 ≤ p.length ∧ Odd p.length ∧
          (∀ v : V, v ∈ p ↔ (halfGraph G x).connectedComponentMk v = C) ∧
          (∀ i : ℕ, (hi : i < p.length) →
            (halfGraph G x).Adj p[i] (p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega))))) := by
  have hex_k : ∃ k : ℕ, ∃ x : Sym2 V → ℝ,
      InFracMatchingPolytope G x ∧ IsHalfIntegral x ∧
      (∀ y : Sym2 V → ℝ, InFracMatchingPolytope G y →
        fracMatchingWeight G w y ≤ fracMatchingWeight G w x) ∧
      (halfEdges G x).card = k := by
    obtain ⟨x₀, hx₀P, hx₀H, hx₀M⟩ := exists_halfIntegral_opt_raw G w
    exact ⟨(halfEdges G x₀).card, x₀, hx₀P, hx₀H, hx₀M, rfl⟩
  let k₀ := Nat.find hex_k
  obtain ⟨x, hxP, hxH, hxMax, hxCard⟩ := Nat.find_spec hex_k
  have hxMin : ∀ x' : Sym2 V → ℝ, InFracMatchingPolytope G x' → IsHalfIntegral x' →
      fracMatchingWeight G w x' = fracMatchingWeight G w x →
      (halfEdges G x).card ≤ (halfEdges G x').card := fun x' hP' hH' hW' => by
    rw [hxCard]
    exact Nat.find_min' hex_k ⟨x', hP', hH', fun y hy => by rw [hW']; exact hxMax y hy, rfl⟩
  -- Helper: shifting along a valid `E` preserves half-integrality and strictly shrinks `halfEdges`!
  have hshift_half : ∀ {E : List (Sym2 V)} (hEnd : E.Nodup) (hEsub : ∀ e ∈ E, e ∈ halfEdges G x)
      (hEne : E ≠ []) (s : ℝ) (hs : s = 1 ∨ s = -1),
      (∀ e : Sym2 V, shiftHalf x E s e = 0 ∨ shiftHalf x E s e = 1 / 2 ∨ shiftHalf x E s e = 1) ∧
      (halfEdges G (shiftHalf x E s)).card < (halfEdges G x).card := by
    intro E hEnd hEsub hEne s hs
    have hval : ∀ e : Sym2 V, shiftHalf x E s e = 0 ∨ shiftHalf x E s e = 1 / 2 ∨ shiftHalf x E s e = 1 := fun e => by
      dsimp only [shiftHalf]
      cases hidx : E.idxOf? e with
      | none => simpa using hxH e
      | some i =>
        have hmem : e ∈ E := by
          have := (List.idxOf?_eq_some_iff.mp hidx)
          exact this.2.1 ▸ List.getElem_mem this.1
        have hxe : x e = 1 / 2 := (Finset.mem_filter.mp (hEsub e hmem)).2
        rw [hxe]; dsimp only; rcases hs with rfl | rfl <;> split_ifs <;> norm_num
    have hsub : halfEdges G (shiftHalf x E s) ⊂ halfEdges G x := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun e he => ?_, fun heq => ?_⟩
      · obtain ⟨heG, hse⟩ := Finset.mem_filter.mp he
        by_cases hmem : e ∈ E
        · exfalso
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
          have hidx : E.idxOf? E[i] = some i := by
            rw [List.idxOf?_eq_some_iff]; exact ⟨hi, rfl, fun j hj hEq =>
              (Nat.ne_of_lt hj) (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hEnd) (a₁ := ⟨j, hj.trans hi⟩) (a₂ := ⟨i, hi⟩) hEq))⟩
          have hxe : x E[i] = 1 / 2 := (Finset.mem_filter.mp (hEsub E[i] hmem)).2
          dsimp only [shiftHalf] at hse; rw [hidx, hxe] at hse; dsimp only at hse
          rcases hs with rfl | rfl <;> split_ifs at hse <;> norm_num at hse
        · refine Finset.mem_filter.mpr ⟨heG, ?_⟩
          dsimp only [shiftHalf] at hse; rw [List.idxOf?_eq_none_iff.mpr hmem, add_zero] at hse; exact hse
      · obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil E hEne
        have hmem_x : e₀ ∈ halfEdges G x := hEsub e₀ he₀
        rw [← heq] at hmem_x
        have hse := (Finset.mem_filter.mp hmem_x).2
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he₀
        have hidx : E.idxOf? E[i] = some i := by
          rw [List.idxOf?_eq_some_iff]; exact ⟨hi, rfl, fun j hj hEq =>
            (Nat.ne_of_lt hj) (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hEnd) (a₁ := ⟨j, hj.trans hi⟩) (a₂ := ⟨i, hi⟩) hEq))⟩
        have hxe : x E[i] = 1 / 2 := (Finset.mem_filter.mp (hEsub E[i] he₀)).2
        dsimp only [shiftHalf] at hse; rw [hidx, hxe] at hse; dsimp only at hse
        rcases hs with rfl | rfl <;> split_ifs at hse <;> norm_num at hse
    exact ⟨hval, Finset.card_lt_card hsub⟩
  have hshift_wt : ∀ {E : List (Sym2 V)} (hEnd : E.Nodup) (hEsub : ∀ e ∈ E, e ∈ halfEdges G x) (s : ℝ),
      fracMatchingWeight G w (shiftHalf x E s) =
        fracMatchingWeight G w x +
        s * ∑ i : Fin E.length, w E[i] * (if Even i.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
    intro E hEnd hEsub s
    dsimp only [fracMatchingWeight, shiftHalf]
    simp_rw [mul_add]; rw [Finset.sum_add_distrib, Finset.mul_sum]; congr 1
    rw [← Finset.sum_subset (fun e he => (Finset.mem_filter.mp (hEsub e (List.mem_toFinset.mp he))).1)]
    · refine (Finset.sum_bij (fun (i : Fin E.length) _ => E[i])
        (fun i _ => List.mem_toFinset.mpr (List.getElem_mem i.2))
        (fun _ _ _ _ heq => (List.nodup_iff_injective_getElem.mp hEnd) heq)
        (fun e he => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he)
          exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by
          have hidx : E.idxOf? E[i] = some i.1 := by
            rw [List.idxOf?_eq_some_iff]; exact ⟨i.2, rfl, fun j hj hEq =>
              (Nat.ne_of_lt hj) (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hEnd) (a₁ := ⟨j, hj.trans i.2⟩) (a₂ := i) hEq))⟩
          rw [hidx]; dsimp only; ring)).symm
    · intro e _ hnot
      simp [List.idxOf?_eq_none_iff.mpr (fun h => hnot (List.mem_toFinset.mpr h))]
  -- Helper: given a nodup cycle/path `E` whose shift preserves feasibility for both `s = 1` and `s = -1`, contradiction!
  have hno_alt_shift : ∀ {E : List (Sym2 V)} (hEnd : E.Nodup) (hEsub : ∀ e ∈ E, e ∈ halfEdges G x)
      (hEne : E ≠ [])
      (hfeas : ∀ s : ℝ, (s = 1 ∨ s = -1) → InFracMatchingPolytope G (shiftHalf x E s)), False := by
    intro E hEnd hEsub hEne hfeas
    have hP1 := hfeas 1 (Or.inl rfl)
    have hPm1 := hfeas (-1) (Or.inr rfl)
    have h1 := hxMax _ hP1
    have h2 := hxMax _ hPm1
    rw [hshift_wt hEnd hEsub 1] at h1
    rw [hshift_wt hEnd hEsub (-1)] at h2
    have hzero : ∑ i : Fin E.length, w E[i] * (if Even i.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) = 0 := by linarith
    have hw_eq : fracMatchingWeight G w (shiftHalf x E 1) = fracMatchingWeight G w x := by
      rw [hshift_wt hEnd hEsub 1, hzero]; ring
    obtain ⟨hH1, hlt⟩ := hshift_half hEnd hEsub hEne 1 (Or.inl rfl)
    exact (not_le_of_gt hlt) (hxMin _ hP1 hH1 hw_eq)
  -- Step 1: Every active vertex of `halfGraph G x` has degree EXACTLY `2` (no degree-1 vertices)!
  have hdeg2 : ∀ v : V, (∃ e ∈ halfEdges G x, v ∈ e) → (halfGraph G x).degree v = 2 := by
    intro v ⟨e₀, he₀, hve₀⟩
    have hle : (halfGraph G x).degree v ≤ 2 := by
      rw [← card_filter_halfEdges_eq_degree]; exact halfEdges_deg_le_two hxP v
    have hpos : 1 ≤ (halfGraph G x).degree v := by
      rw [← card_filter_halfEdges_eq_degree]
      exact Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hve₀⟩⟩
    by_contra hne2
    have hd1 : (halfGraph G x).degree v = 1 := by omega
    obtain ⟨p, hnd, hch, hh, hmaxp⟩ := exists_max_simple_path (H := halfGraph G x) v
    have hne_p : p ≠ [] := by intro h; simp [h] at hh
    obtain ⟨u, hu⟩ := list_getLast?_ne_nil hne_p
    have hp_ge2 : 2 ≤ p.length := by
      by_contra hlt2
      have hl1 : p.length = 1 := by have := List.length_pos_of_ne_nil hne_p; omega
      have hvu : u = v := (list_last_eq_getElem hu (by omega)).symm.trans (by
        simpa [show p.length - 1 = 0 by omega] using list_head_eq_getElem0 hh (by omega))
      induction e₀ using Sym2.ind with | h a b =>
      have heH : s(a, b) ∈ (halfGraph G x).edgeFinset := by rw [halfGraph_edgeFinset]; exact he₀
      have hadj : (halfGraph G x).Adj a b := SimpleGraph.mem_edgeFinset.mp heH
      have ⟨w₀, hw₀⟩ : ∃ w₀ : V, (halfGraph G x).Adj v w₀ := by
        rcases Sym2.mem_iff.mp hve₀ with h | h
        · exact ⟨b, h ▸ hadj⟩
        · exact ⟨a, h ▸ hadj.symm⟩
      have hwin := hmaxp w₀ ⟨u, hu, hvu ▸ hw₀⟩
      obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hwin
      have h0 : j = 0 := by omega
      subst h0
      exact (halfGraph G x).ne_of_adj hw₀ ((list_head_eq_getElem0 hh (by omega)).symm.trans hjw)
    have hEsub : ∀ e ∈ listEdges p, e ∈ halfEdges G x := fun e he => by
      rw [← halfGraph_edgeFinset]; exact listEdges_subset_edgeFinset hch e he
    have hEnd : (listEdges p).Nodup := listEdges_nodup_of_nodup hnd
    have hEne : listEdges p ≠ [] := by intro h; have := listEdges_length p; rw [h] at this; simp at this; omega
    -- Both `v` and `u` have `x`-degree `1/2`!
    have hdeg_half : ∀ z : V, (halfGraph G x).degree z = 1 → ∑ e ∈ incidentEdges G z, x e = 1 / 2 := by
      intro z hdz
      have hc1 : ((halfEdges G x).filter (fun e => z ∈ e)).card = 1 := by
        rw [card_filter_halfEdges_eq_degree]; exact hdz
      obtain ⟨ez, hez⟩ := Finset.card_eq_one.mp hc1
      have hmem_z : ez ∈ (halfEdges G x).filter (fun e => z ∈ e) := by rw [hez]; simp
      have hno1 : ∀ e ∈ oneEdges G x, z ∉ e := fun e1 he1 hze1 =>
        oneEdges_disjoint_halfEdges_vert hxP ⟨e1, he1, hze1⟩ ez (Finset.mem_filter.mp hmem_z).1 (Finset.mem_filter.mp hmem_z).2
      rw [← Finset.sum_subset (show ({ez} : Finset (Sym2 V)) ⊆ incidentEdges G z from by
        intro e he; rw [Finset.mem_singleton.mp he]
        exact mem_incidentEdges.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hmem_z).1).1, (Finset.mem_filter.mp hmem_z).2⟩)]
      · simp [(Finset.mem_filter.mp (Finset.mem_filter.mp hmem_z).1).2]
      · intro e he hne_e
        rcases hxH e with h0 | hhalf | h1
        · exact h0
        · exfalso
          have : e ∈ (halfEdges G x).filter (fun f => z ∈ f) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_incidentEdges.mp he).1, hhalf⟩, (mem_incidentEdges.mp he).2⟩
          rw [hez, Finset.mem_singleton] at this; exact hne_e (Finset.mem_singleton.mpr this)
        · exact False.elim (hno1 e (Finset.mem_filter.mpr ⟨(mem_incidentEdges.mp he).1, h1⟩) (mem_incidentEdges.mp he).2)
    have hdu1 : (halfGraph G x).degree u = 1 := by
      have hle_u : (halfGraph G x).degree u ≤ 2 := by
        rw [← card_filter_halfEdges_eq_degree]; exact halfEdges_deg_le_two hxP u
      have hprev_adj : (halfGraph G x).Adj (p[p.length - 2]'(by omega)) u := by
        have hstep : p.length - 2 + 1 = p.length - 1 := by omega
        have := List.isChain_iff_getElem.mp hch (p.length - 2) (by omega)
        simpa [hstep, list_last_eq_getElem hu (by omega)] using this
      have hpos_u : 1 ≤ (halfGraph G x).degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset _ u _).mpr hprev_adj.symm⟩
      by_contra hne1
      have hd2u : (halfGraph G x).degree u = 2 := by omega
      have hex_w : ∃ w : V, (halfGraph G x).Adj u w ∧ w ≠ p[p.length - 2]'(by omega) := by
        by_contra hno; push Not at hno
        have hsub : (halfGraph G x).neighborFinset u ⊆ {p[p.length - 2]'(by omega)} := fun w hw =>
          Finset.mem_singleton.mpr (hno w ((SimpleGraph.mem_neighborFinset _ u w).mp hw))
        have := (Finset.card_le_card hsub).trans (by simp : ({p[p.length - 2]'(by omega)} : Finset V).card ≤ 1)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at this; omega
      obtain ⟨w, huw, hwne⟩ := hex_w
      have hwin := hmaxp w ⟨u, hu, huw⟩
      obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hwin
      have hjl : j ≠ p.length - 1 := fun h => by
        subst h; exact (halfGraph G x).ne_of_adj huw ((list_last_eq_getElem hu (by omega)).symm.trans hjw)
      have hj_prev : j ≠ p.length - 2 := fun h => by subst h; exact hwne hjw.symm
      by_cases hj0 : j = 0
      · subst hj0
        have hvw : w = v := hjw.symm.trans (list_head_eq_getElem0 hh (by omega))
        have hnext_adj : (halfGraph G x).Adj v (p[1]'(by omega)) := by
          have := List.isChain_iff_getElem.mp hch 0 (by omega)
          simpa [list_head_eq_getElem0 hh (by omega)] using this
        have hne_u1 : u ≠ p[1]'(by omega) := fun h => by
          have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨p.length - 1, by omega⟩) (a₂ := ⟨1, by omega⟩)
            ((list_last_eq_getElem hu (by omega)).trans h)
          simp only [Fin.mk.injEq] at this; omega
        have hpair : ({u, p[1]'(by omega)} : Finset V) ⊆ (halfGraph G x).neighborFinset v := fun z hz => by
          rcases Finset.mem_insert.mp hz with hz_eq | h
          · rw [hz_eq]; exact (SimpleGraph.mem_neighborFinset _ v u).mpr (hvw ▸ huw.symm)
          · rw [Finset.mem_singleton.mp h]; exact (SimpleGraph.mem_neighborFinset _ v _).mpr hnext_adj
        have := Finset.card_le_card hpair
        rw [Finset.card_pair hne_u1, SimpleGraph.card_neighborFinset_eq_degree] at this; omega
      · -- Internal vertex `p[j]` already has 2 distinct neighbors `p[j-1], p[j+1]`, plus `u` — degree `≥ 3`!
        have hn1 : (halfGraph G x).Adj w (p[j - 1]'(by omega)) := by
          have := List.isChain_iff_getElem.mp hch (j - 1) (by omega)
          simpa [show j - 1 + 1 = j by omega, hjw] using this.symm
        have hn2 : (halfGraph G x).Adj w (p[j + 1]'(by omega)) := by
          have := List.isChain_iff_getElem.mp hch j (by omega)
          simpa [hjw] using this
        have h12 : p[j - 1]'(by omega) ≠ p[j + 1]'(by omega) := fun h => by
          have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) h
          simp only [Fin.mk.injEq] at this; omega
        have h1u : p[j - 1]'(by omega) ≠ u := fun h => by
          have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩)
            (h.trans (list_last_eq_getElem hu (by omega)).symm)
          simp only [Fin.mk.injEq] at this; omega
        have h2u : p[j + 1]'(by omega) ≠ u := fun h => by
          have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩)
            (h.trans (list_last_eq_getElem hu (by omega)).symm)
          simp only [Fin.mk.injEq] at this; omega
        have hsub3 : ({p[j - 1]'(by omega), p[j + 1]'(by omega), u} : Finset V) ⊆ (halfGraph G x).neighborFinset w := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset _ w _).mpr hn1
          · exact (SimpleGraph.mem_neighborFinset _ w _).mpr hn2
          · exact (SimpleGraph.mem_neighborFinset _ w _).mpr huw.symm
        have hc3 : ({p[j - 1]'(by omega), p[j + 1]'(by omega), u} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h1u]), Finset.card_pair h2u]
        have hle2 : (halfGraph G x).degree w ≤ 2 := by
          rw [← card_filter_halfEdges_eq_degree]; exact halfEdges_deg_le_two hxP w
        have := Finset.card_le_card hsub3; rw [hc3, SimpleGraph.card_neighborFinset_eq_degree] at this; omega
    have hvu : v ≠ u := fun h => by
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨0, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩)
        ((list_head_eq_getElem0 hh (by omega)).trans (h.trans (list_last_eq_getElem hu (by omega)).symm))
      simp only [Fin.mk.injEq] at this; omega
    refine hno_alt_shift hEnd hEsub hEne fun s hs => ?_
    obtain ⟨hH', _⟩ := hshift_half hEnd hEsub hEne s hs
    refine ⟨fun e => by rcases hH' e with h | h | h <;> linarith,
      fun e he => by
        dsimp only [shiftHalf]
        have hnm : e ∉ listEdges p := fun h => he (Finset.mem_filter.mp (hEsub e h)).1
        rw [List.idxOf?_eq_none_iff.mpr hnm, add_zero]; exact hxP.2.1 e he,
      fun z => ?_⟩
    rw [shiftHalf_inc_sum hEnd hEsub s z, listEdges_alt_deg_eq hnd z]
    by_cases hzv : z = v
    · subst hzv; rw [hdeg_half z hd1]
      have hne_l : p.getLast? ≠ some z := fun h => hvu (Option.some.inj (h.symm.trans hu))
      simp only [hp_ge2, hh, hne_l, true_and, ↓reduceIte]
      rcases hs with rfl | rfl <;> norm_num
    · by_cases hzu : z = u
      · subst hzu; rw [hdeg_half z hdu1]
        have hne_h : p.head? ≠ some z := fun h => hvu (Option.some.inj (hh.symm.trans h))
        simp only [hp_ge2, hu, hne_h, true_and, ↓reduceIte]
        rcases hs with rfl | rfl <;> split_ifs <;> norm_num
      · have hne_h : p.head? ≠ some z := fun h => hzv (Option.some.inj (h.symm.trans hh))
        have hne_l : p.getLast? ≠ some z := fun h => hzu (Option.some.inj (h.symm.trans hu))
        simp only [hne_h, hne_l, and_false, ↓reduceIte, add_zero, mul_zero]
        exact hxP.2.2 z
  -- Step 2: Every nontrivial component of `halfGraph G x` is a 2-regular simple cycle of ODD length ≥ 3!
  have hcomps : ∀ C : (halfGraph G x).ConnectedComponent,
      2 ≤ (compVerts (halfGraph G x) C).card →
      ∃ p : List V,
        p.Nodup ∧ 3 ≤ p.length ∧ Odd p.length ∧
        (∀ v : V, v ∈ p ↔ (halfGraph G x).connectedComponentMk v = C) ∧
        (∀ i : ℕ, (hi : i < p.length) →
          (halfGraph G x).Adj p[i] (p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega)))) := by
    intro C hC2
    obtain ⟨v₀, hv₀C⟩ := C.exists_rep
    have hv₀_act : ∃ e ∈ halfEdges G x, v₀ ∈ e := by
      have ⟨v₁, hv₁C, hv₁ne⟩ : ∃ v₁ ∈ compVerts (halfGraph G x) C, v₁ ≠ v₀ := by
        by_contra hno; push Not at hno
        have hsub : compVerts (halfGraph G x) C ⊆ {v₀} := fun z hz => Finset.mem_singleton.mpr (hno z hz)
        have := (Finset.card_le_card hsub).trans (by simp : ({v₀} : Finset V).card ≤ 1); omega
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hv₀C.trans (mem_compVerts.mp hv₁C).symm)
      cases w with
      | nil => exact False.elim (hv₁ne rfl)
      | @cons _ b _ hvb _ =>
        exact ⟨s(v₀, b), by rw [← halfGraph_edgeFinset]; exact SimpleGraph.mem_edgeFinset.mpr hvb, Sym2.mem_mk_left v₀ b⟩
    have hv₀_d2 : (halfGraph G x).degree v₀ = 2 := hdeg2 v₀ hv₀_act
    obtain ⟨p, hnd, hch, hh, hmaxp⟩ := exists_max_simple_path (H := halfGraph G x) v₀
    have hne_p : p ≠ [] := by intro h; simp [h] at hh
    have hp_in_C : ∀ z ∈ p, (halfGraph G x).connectedComponentMk z = C := fun z hz => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
      have hidx_in : ∀ k (hk : k < p.length), (halfGraph G x).connectedComponentMk p[k] = C := fun k => by
        induction k with
        | zero => intro hk; rwa [list_head_eq_getElem0 hh hk]
        | succ k ih =>
          intro hk
          have hadj := List.isChain_iff_getElem.mp hch k hk
          exact (adj_same_comp hadj).symm.trans (ih (by omega))
      exact hidx_in j hj
    have hall_d2 : ∀ z ∈ p, (halfGraph G x).degree z = 2 := fun z hz => by
      by_cases hlen1 : p.length = 1
      · obtain ⟨u, hu⟩ := list_getLast?_ne_nil hne_p
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < ((halfGraph G x).neighborFinset v₀).card)
        have hwin := hmaxp w ⟨v₀, by
          have : u = v₀ := (list_last_eq_getElem hu (by omega)).symm.trans (by
            simpa [show p.length - 1 = 0 by omega] using list_head_eq_getElem0 hh (by omega))
          rwa [← this], (SimpleGraph.mem_neighborFinset _ v₀ w).mp hw⟩
        obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hwin
        have h0 : j = 0 := by omega
        subst h0
        exact False.elim ((halfGraph G x).ne_of_adj ((SimpleGraph.mem_neighborFinset _ v₀ w).mp hw)
          ((list_head_eq_getElem0 hh (by omega)).symm.trans hjw))
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
        by_cases hlt : j + 1 < p.length
        · have hadj := List.isChain_iff_getElem.mp hch j hlt
          exact hdeg2 _ ⟨s(p[j], p[j + 1]), by rw [← halfGraph_edgeFinset]; exact SimpleGraph.mem_edgeFinset.mpr hadj, Sym2.mem_mk_left _ _⟩
        · have hadj := List.isChain_iff_getElem.mp hch (j - 1) (by omega)
          have hstep : j - 1 + 1 = j := by omega
          exact hdeg2 _ ⟨s(p[j - 1]'(by omega), p[j]), by
            rw [← halfGraph_edgeFinset]; exact SimpleGraph.mem_edgeFinset.mpr (by simpa [hstep] using hadj),
            Sym2.mem_mk_right _ _⟩
    have hp_ge3 : 3 ≤ p.length := by
      have hp_ge2 : 2 ≤ p.length := by
        by_contra hlt2
        have hlen1 : p.length = 1 := by have := List.length_pos_of_ne_nil hne_p; omega
        obtain ⟨u, hu⟩ := list_getLast?_ne_nil hne_p
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < ((halfGraph G x).neighborFinset v₀).card)
        have hvu : u = v₀ := (list_last_eq_getElem hu (by omega)).symm.trans (by
          simpa [show p.length - 1 = 0 by omega] using list_head_eq_getElem0 hh (by omega))
        have hwin := hmaxp w ⟨u, hu, hvu ▸ (SimpleGraph.mem_neighborFinset _ v₀ w).mp hw⟩
        obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hwin
        have h0 : j = 0 := by omega
        subst h0
        exact (halfGraph G x).ne_of_adj ((SimpleGraph.mem_neighborFinset _ v₀ w).mp hw)
          ((list_head_eq_getElem0 hh (by omega)).symm.trans hjw)
      by_contra hlt3
      have hl2 : p.length = 2 := by omega
      obtain ⟨u, hu⟩ := list_getLast?_ne_nil hne_p
      have hdu2 : (halfGraph G x).degree u = 2 := hall_d2 u (List.mem_of_mem_getLast? hu)
      have hvu : v₀ ≠ u := fun h => list_head_ne_last_of_nodup hnd hp_ge2 hh (h ▸ hu)
      have hex_w : ∃ w : V, (halfGraph G x).Adj u w ∧ w ≠ v₀ := by
        by_contra hno; push Not at hno
        have hcard1 : ((halfGraph G x).neighborFinset u).card ≤ 1 :=
          (Finset.card_le_card (show (halfGraph G x).neighborFinset u ⊆ {v₀} from fun w hw =>
            Finset.mem_singleton.mpr (hno w ((SimpleGraph.mem_neighborFinset _ u w).mp hw)))).trans (by simp)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard1; omega
      obtain ⟨w, huw, hwv⟩ := hex_w
      have hwin := hmaxp w ⟨u, hu, huw⟩
      obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hwin
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · exact hwv (hjw.symm.trans (list_head_eq_getElem0 hh (by omega)))
      · exact (halfGraph G x).ne_of_adj huw
          ((list_last_eq_getElem hu (by omega)).symm.trans (by simpa [hl2] using hjw))
    obtain ⟨u, hu⟩ := list_getLast?_ne_nil hne_p
    -- Closing edge: `u` MUST be adjacent to `v₀`!
    have hclose : (halfGraph G x).Adj u v₀ := by
      have hdu2 : (halfGraph G x).degree u = 2 := hall_d2 u (List.mem_of_mem_getLast? hu)
      have hex_w : ∃ w : V, (halfGraph G x).Adj u w ∧ w ≠ p[p.length - 2]'(by omega) := by
        by_contra hno; push Not at hno
        have hcard1 : ((halfGraph G x).neighborFinset u).card ≤ 1 :=
          (Finset.card_le_card (show (halfGraph G x).neighborFinset u ⊆ {p[p.length - 2]'(by omega)} from
            fun w hw => Finset.mem_singleton.mpr (hno w ((SimpleGraph.mem_neighborFinset _ u w).mp hw)))).trans (by simp)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard1; omega
      obtain ⟨w, huw, hwne⟩ := hex_w
      have hwin := hmaxp w ⟨u, hu, huw⟩
      obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hwin
      have hjl : j ≠ p.length - 1 := fun h => by
        subst h; exact (halfGraph G x).ne_of_adj huw ((list_last_eq_getElem hu (by omega)).symm.trans hjw)
      have hj_prev : j ≠ p.length - 2 := fun h => by subst h; exact hwne hjw.symm
      by_cases hj0 : j = 0
      · subst hj0; rwa [← list_head_eq_getElem0 hh (by omega), hjw]
      · exfalso
        have hn1 : (halfGraph G x).Adj w (p[j - 1]'(by omega)) := by
          have := List.isChain_iff_getElem.mp hch (j - 1) (by omega)
          simpa [show j - 1 + 1 = j by omega, hjw] using this.symm
        have hn2 : (halfGraph G x).Adj w (p[j + 1]'(by omega)) := by
          have := List.isChain_iff_getElem.mp hch j (by omega)
          simpa [hjw] using this
        have h12 : p[j - 1]'(by omega) ≠ p[j + 1]'(by omega) := fun h => by
          have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) h
          simp only [Fin.mk.injEq] at this; omega
        have h1u : p[j - 1]'(by omega) ≠ u := fun h => by
          have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩)
            (h.trans (list_last_eq_getElem hu (by omega)).symm)
          simp only [Fin.mk.injEq] at this; omega
        have h2u : p[j + 1]'(by omega) ≠ u := fun h => by
          have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩)
            (h.trans (list_last_eq_getElem hu (by omega)).symm)
          simp only [Fin.mk.injEq] at this; omega
        have hsub3 : ({p[j - 1]'(by omega), p[j + 1]'(by omega), u} : Finset V) ⊆ (halfGraph G x).neighborFinset w := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset _ w _).mpr hn1
          · exact (SimpleGraph.mem_neighborFinset _ w _).mpr hn2
          · exact (SimpleGraph.mem_neighborFinset _ w _).mpr huw.symm
        have hc3 : ({p[j - 1]'(by omega), p[j + 1]'(by omega), u} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h1u]), Finset.card_pair h2u]
        have hdw2 := hall_d2 w (List.mem_iff_getElem.mpr ⟨j, hj, hjw⟩)
        have := Finset.card_le_card hsub3; rw [hc3, SimpleGraph.card_neighborFinset_eq_degree] at this; omega
    -- Every vertex of `p` has ALL neighbors inside `p` (since `deg = 2` and both cycle neighbors lie in `p`)!
    have hcyc_adj : ∀ i : ℕ, (hi : i < p.length) →
        (halfGraph G x).Adj p[i] (p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega))) := fun i hi => by
      by_cases hlt : i + 1 < p.length
      · have hmod : (i + 1) % p.length = i + 1 := Nat.mod_eq_of_lt hlt
        simp only [hmod]; exact List.isChain_iff_getElem.mp hch i hlt
      · have hil : i = p.length - 1 := by omega
        have hmod : (i + 1) % p.length = 0 := by rw [show i + 1 = p.length by omega, Nat.mod_self]
        simp only [hmod]
        have hpi : p[i] = u := by subst hil; exact list_last_eq_getElem hu (by omega)
        rw [hpi, list_head_eq_getElem0 hh (by omega)]; exact hclose
    have hp_closed : ∀ z ∈ p, ∀ w : V, (halfGraph G x).Adj z w → w ∈ p := by
      intro z hz w hzw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
      let n1 := p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega))
      let n2 := p[(i + p.length - 1) % p.length]'(Nat.mod_lt _ (by omega))
      have ha1 : (halfGraph G x).Adj p[i] n1 := hcyc_adj i hi
      have ha2 : (halfGraph G x).Adj p[i] n2 := by
        have hm : ((i + p.length - 1) % p.length + 1) % p.length = i := by
          have : ((i + p.length - 1) % p.length + 1) % p.length = (i + p.length - 1 + 1) % p.length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [this, show i + p.length - 1 + 1 = i + p.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        have h := (hcyc_adj ((i + p.length - 1) % p.length) (Nat.mod_lt _ (by omega))).symm
        simpa [hm] using h
      have hne12 : n1 ≠ n2 := fun h => by
        have := (List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨(i + 1) % p.length, Nat.mod_lt _ (by omega)⟩)
          (a₂ := ⟨(i + p.length - 1) % p.length, Nat.mod_lt _ (by omega)⟩) h
        have hmod := congrArg Fin.val this
        dsimp only at hmod
        by_cases h1 : i + 1 < p.length <;> by_cases h2 : i = 0
        · subst h2
          rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < p.length),
              Nat.mod_eq_of_lt (by omega : 0 + p.length - 1 < p.length)] at hmod; omega
        · rw [Nat.mod_eq_of_lt h1, show (i + p.length - 1) % p.length = i - 1 by
            rw [show i + p.length - 1 = (i - 1) + p.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hmod; omega
        · omega
        · have hil : i = p.length - 1 := by omega
          subst hil
          rw [show (p.length - 1 + 1) % p.length = 0 by rw [show p.length - 1 + 1 = p.length by omega, Nat.mod_self],
              show (p.length - 1 + p.length - 1) % p.length = p.length - 2 by
                rw [show p.length - 1 + p.length - 1 = (p.length - 2) + p.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hmod
          omega
      have hsub2 : ({n1, n2} : Finset V) ⊆ (halfGraph G x).neighborFinset p[i] := fun y hy => by
        rcases Finset.mem_insert.mp hy with rfl | h
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha1
        · rw [Finset.mem_singleton.mp h]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha2
      have heq_nb : (halfGraph G x).neighborFinset p[i] = {n1, n2} :=
        (Finset.eq_of_subset_of_card_le hsub2 (by rw [SimpleGraph.card_neighborFinset_eq_degree, hall_d2 _ hz, Finset.card_pair hne12])).symm
      have hwm : w ∈ ({n1, n2} : Finset V) := by rw [← heq_nb]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hzw
      rcases Finset.mem_insert.mp hwm with rfl | h
      · exact List.getElem_mem _
      · rw [Finset.mem_singleton.mp h]; exact List.getElem_mem _
    have hp_iff_C : ∀ z : V, z ∈ p ↔ (halfGraph G x).connectedComponentMk z = C := fun z => by
      constructor
      · exact hp_in_C z
      · intro hzC
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hv₀C.trans hzC.symm)
        have hstay : ∀ {a b : V} (wk : (halfGraph G x).Walk a b), a ∈ p → b ∈ p := fun wk ha => by
          induction wk with
          | nil => exact ha
          | @cons a b _ hab _ ih => exact ih (hp_closed a ha b hab)
        exact hstay w (List.mem_of_mem_head? hh)
    -- `p.length` MUST be odd (else alternating shift along the even cycle strictly shrinks `halfEdges`!)
    have hp_odd : Odd p.length := by
      by_contra hno
      have hev : Even p.length := Nat.not_odd_iff_even.mp hno
      let E := listEdges (p ++ [v₀])
      have hE_len : E.length = p.length := by rw [listEdges_length]; simp
      have hch_c : (p ++ [v₀]).IsChain (halfGraph G x).Adj := by
        rw [List.isChain_append]; refine ⟨hch, List.isChain_singleton v₀, fun a ha b hb => ?_⟩
        have hbw : b = v₀ := (by simpa using hb : v₀ = b).symm
        subst hbw
        have : a = u := Option.some.inj (ha.symm.trans hu); subst this; exact hclose
      have hEsub : ∀ e ∈ E, e ∈ halfEdges G x := fun e he => by
        rw [← halfGraph_edgeFinset]; exact listEdges_subset_edgeFinset hch_c e he
      have hE_get : ∀ i (hi : i < p.length),
          E[i]'(by rw [hE_len]; exact hi) = s(p[i], p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega))) := fun i hi => by
        have hget : E[i]'(by rw [hE_len]; exact hi) =
            s((p ++ [v₀])[i]'(by simp; omega), (p ++ [v₀])[i + 1]'(by simp; omega)) := by
          simp [E, listEdges]
        rw [hget, List.getElem_append_left hi]
        by_cases hlt : i + 1 < p.length
        · rw [List.getElem_append_left hlt]; simp only [Nat.mod_eq_of_lt hlt]
        · have hil : i + 1 = p.length := by omega
          simp only [hil, Nat.mod_self, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
          rw [list_head_eq_getElem0 hh (by omega)]
      have hEnd : E.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
        have h1 : i₁ < p.length := by omega
        have h2 : i₂ < p.length := by omega
        simp only [Fin.mk.injEq]
        change E[i₁] = E[i₂] at heq
        rw [hE_get i₁ h1, hE_get i₂ h2] at heq
        rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, hb⟩
        · have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i₁, h1⟩) (a₂ := ⟨i₂, h2⟩) ha
          exact congrArg Fin.val this
        · have hA := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := ⟨i₁, h1⟩) (a₂ := ⟨(i₂ + 1) % p.length, Nat.mod_lt _ (by omega)⟩) ha)
          have hB := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := ⟨(i₁ + 1) % p.length, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨i₂, h2⟩) hb)
          dsimp only at hA hB
          by_cases c1 : i₁ + 1 < p.length <;> by_cases c2 : i₂ + 1 < p.length
          · rw [Nat.mod_eq_of_lt c1] at hB; rw [Nat.mod_eq_of_lt c2] at hA; omega
          · rw [Nat.mod_eq_of_lt c1] at hB; rw [show (i₂ + 1) % p.length = 0 by rw [show i₂ + 1 = p.length by omega, Nat.mod_self]] at hA; omega
          · rw [show (i₁ + 1) % p.length = 0 by rw [show i₁ + 1 = p.length by omega, Nat.mod_self]] at hB; rw [Nat.mod_eq_of_lt c2] at hA; omega
          · omega
      have hEne : E ≠ [] := by intro h; rw [h] at hE_len; simp at hE_len; omega
      refine hno_alt_shift hEnd hEsub hEne fun s hs => ?_
      obtain ⟨hH', _⟩ := hshift_half hEnd hEsub hEne s hs
      refine ⟨fun e => by rcases hH' e with h | h | h <;> linarith,
        fun e he => by
          dsimp only [shiftHalf]
          have hnm : e ∉ E := fun h => he (Finset.mem_filter.mp (hEsub e h)).1
          rw [List.idxOf?_eq_none_iff.mpr hnm, add_zero]; exact hxP.2.1 e he,
        fun z => ?_⟩
      rw [shiftHalf_inc_sum hEnd hEsub s z]
      have hsum0 : ∑ i : Fin E.length,
          (if z ∈ E[i] then (if Even i.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0) = 0 := by
        by_cases hzp : z ∈ p
        · obtain ⟨j, hj, hjz⟩ := List.mem_iff_getElem.mp hzp
          let jp : Fin E.length := ⟨(j + p.length - 1) % p.length, by rw [hE_len]; exact Nat.mod_lt _ (by omega)⟩
          let jf : Fin E.length := ⟨j, by rw [hE_len]; exact hj⟩
          have hne_jp : jp ≠ jf := fun h => by
            have hv := congrArg Fin.val h; dsimp only [jp, jf] at hv
            by_cases hj0 : j = 0
            · subst hj0; rw [show (0 + p.length - 1) % p.length = p.length - 1 by rw [zero_add, Nat.mod_eq_of_lt (by omega : p.length - 1 < p.length)]] at hv; omega
            · rw [show j + p.length - 1 = (j - 1) + p.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
          have hm_iff : ∀ i : Fin E.length, z ∈ E[i] ↔ i = jp ∨ i = jf := fun i => by
            have hi : i.1 < p.length := by omega
            rw [show E[i] = E[i.1]'(i.2) from rfl, hE_get i.1 hi, Sym2.mem_iff]
            constructor
            · rintro (h | h)
              · right; exact Fin.ext (congrArg (fun t : Fin p.length => t.1) ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i.1, hi⟩) (a₂ := ⟨j, hj⟩) (h.symm.trans hjz.symm)))
              · left; apply Fin.ext
                have hmod := congrArg (fun t : Fin p.length => t.1) ((List.nodup_iff_injective_getElem.mp hnd)
                  (a₁ := ⟨(i.1 + 1) % p.length, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨j, hj⟩) (h.symm.trans hjz.symm))
                dsimp only at hmod; dsimp only [jp]
                by_cases hj0 : j = 0
                · subst hj0; rw [show (0 + p.length - 1) % p.length = p.length - 1 by rw [zero_add, Nat.mod_eq_of_lt (by omega : p.length - 1 < p.length)]]
                  by_contra hne; have : i.1 + 1 < p.length := by omega
                  rw [Nat.mod_eq_of_lt this] at hmod; omega
                · rw [show j + p.length - 1 = (j - 1) + p.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  by_cases hlt : i.1 + 1 < p.length
                  · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
                  · rw [show (i.1 + 1) % p.length = 0 by rw [show i.1 + 1 = p.length by omega, Nat.mod_self]] at hmod; omega
            · rintro (rfl | rfl)
              · right
                have hmod : (jp.1 + 1) % p.length = j := by
                  dsimp only [jp]
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + p.length - 1 + 1 = j + p.length by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
                simpa [hmod] using hjz.symm
              · left; exact hjz.symm
          rw [← Finset.sum_subset (Finset.subset_univ ({jp, jf} : Finset (Fin E.length)))]
          · rw [Finset.sum_pair hne_jp]
            simp only [(hm_iff jp).mpr (Or.inl rfl), (hm_iff jf).mpr (Or.inr rfl), ↓reduceIte]
            have hpar : Even jp.1 ↔ ¬Even jf.1 := by
              dsimp only [jp, jf]; obtain ⟨m, hm⟩ := hev
              by_cases hj0 : j = 0
              · subst hj0; rw [show (0 + p.length - 1) % p.length = p.length - 1 by rw [zero_add, Nat.mod_eq_of_lt (by omega : p.length - 1 < p.length)]]
                simp [show ¬Even (p.length - 1) from fun ⟨r, hr⟩ => by omega]
              · rw [show j + p.length - 1 = (j - 1) + p.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                constructor
                · rintro ⟨r, hr⟩ ⟨t, ht⟩; omega
                · intro hnj; obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hnj; exact ⟨r, by omega⟩
            by_cases hej : Even jf.1
            · simp [hej, mt hpar.mp (not_not.mpr hej)]
            · simp [hej, hpar.mpr hej]
          · intro i _ hni
            have hn : z ∉ E[i] := by rw [hm_iff i]; rintro (rfl | rfl) <;> exact hni (by simp)
            change (if z ∈ E[i] then _ else 0) = 0
            simp only [hn, ↓reduceIte]
        · refine Finset.sum_eq_zero fun i _ => ?_
          have hi : i.1 < p.length := by omega
          have hn : z ∉ E[i] := by
            rw [show E[i] = E[i.1]'(i.2) from rfl, hE_get i.1 hi, Sym2.mem_iff]
            rintro (h | h) <;> exact hzp (h ▸ List.getElem_mem _)
          change (if z ∈ E[i] then _ else 0) = 0
          simp only [hn, ↓reduceIte]
      rw [hsum0, mul_zero, add_zero]; exact hxP.2.2 z
    exact ⟨p, hnd, hp_ge3, hp_odd, hp_iff_C, hcyc_adj⟩
  exact ⟨x, hxP, hxH, (fracMatchingNumberW_eq_of_opt hxP hxMax).symm,
    oneEdges_isMatching hxP,
    fun e₁ h1 e₂ h2 v hv1 => oneEdges_disjoint_halfEdges_vert hxP ⟨e₁, h1, hv1⟩ e₂ h2,
    hdeg2, hcomps⟩

/-- **Exact Fractional-to-Integral `3/2` Bound (Weighted, `w ≥ 0`):**
For every finite simple graph `G` and nonnegative weights `w : Sym2 V → ℝ`,
`fracMatchingNumberW G w ≤ (3 / 2) * matchingNumberW G w`. -/
theorem fracMatchingNumberW_le_three_halves_matchingNumberW (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e : Sym2 V, 0 ≤ w e) :
    fracMatchingNumberW G w ≤ (3 / 2 : ℝ) * matchingNumberW G w := by
  obtain ⟨x, hxP, hxH, hxOpt, hM1, hdisj1, hdeg2, hcomps⟩ := fracMatching_halfIntegral_opt G w
  let H := halfGraph G x
  -- For each nontrivial component `C` of `H`, extract a matching `M_C` of weight `≥ (1/3) w(E(C))`!
  have hcomp_M : ∀ C : H.ConnectedComponent,
      ∃ MC : Finset (Sym2 V),
        MC ⊆ (halfEdges G x).filter (fun e => ∀ v ∈ e, H.connectedComponentMk v = C) ∧
        IsMatching G MC ∧
        (1 / 3 : ℝ) * ∑ e ∈ (halfEdges G x).filter (fun e => ∀ v ∈ e, H.connectedComponentMk v = C), w e ≤
          matchingWeight w MC := by
    intro C
    by_cases hC2 : 2 ≤ (compVerts H C).card
    · obtain ⟨p, hnd, hp3, hp_odd, hp_iff, hcyc⟩ := hcomps C hC2
      let m := p.length
      let k := m / 2
      have hm_eq : m = 2 * k + 1 := by obtain ⟨r, hr⟩ := hp_odd; dsimp only [m, k]; omega
      let cycEdge : Fin m → Sym2 V := fun i => s(p[i.1]'i.2, p[(i.1 + 1) % m]'(Nat.mod_lt _ (by omega)))
      have hcyc_inj : Function.Injective cycEdge := fun i₁ i₂ h => by
        rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨ha, hb⟩
        · exact Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := i₁) (a₂ := i₂) ha))
        · have hA := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := i₁) (a₂ := ⟨(i₂.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) ha)
          have hB := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := ⟨(i₁.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) (a₂ := i₂) hb)
          dsimp only at hA hB
          have hi1 := i₁.2; have hi2 := i₂.2
          by_cases c1 : i₁.1 + 1 < m <;> by_cases c2 : i₂.1 + 1 < m
          · rw [Nat.mod_eq_of_lt c1] at hB; rw [Nat.mod_eq_of_lt c2] at hA; omega
          · rw [Nat.mod_eq_of_lt c1] at hB; rw [show (i₂.1 + 1) % m = 0 by rw [show i₂.1 + 1 = m by omega, Nat.mod_self]] at hA; omega
          · rw [show (i₁.1 + 1) % m = 0 by rw [show i₁.1 + 1 = m by omega, Nat.mod_self]] at hB; rw [Nat.mod_eq_of_lt c2] at hA; omega
          · exact Fin.ext (by omega)
      have hEC_eq : (halfEdges G x).filter (fun e => ∀ v ∈ e, H.connectedComponentMk v = C) =
          Finset.univ.image cycEdge := by
        ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨he, hall⟩
          have heH : e ∈ H.edgeFinset := by rw [halfGraph_edgeFinset]; exact he
          induction e using Sym2.ind with | h u v =>
          have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp heH
          have hu_p : u ∈ p := (hp_iff u).mpr (hall u (Sym2.mem_mk_left u v))
          obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp hu_p
          let n1 := p[(i + 1) % m]'(Nat.mod_lt _ (by omega))
          let n2 := p[(i + m - 1) % m]'(Nat.mod_lt _ (by omega))
          have ha1 : H.Adj p[i] n1 := hcyc i hi
          have ha2 : H.Adj p[i] n2 := by
            have hm' : ((i + m - 1) % m + 1) % m = i := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + m - 1 + 1 = i + m by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hi]
            have h := (hcyc ((i + m - 1) % m) (Nat.mod_lt _ (by omega))).symm
            exact (show p[((i + m - 1) % m + 1) % m]'(Nat.mod_lt _ (by omega)) = p[i] from by congr 1) ▸ h
          have hne12 : n1 ≠ n2 := fun h => by
            have hmod := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
              (a₁ := ⟨(i + 1) % m, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨(i + m - 1) % m, Nat.mod_lt _ (by omega)⟩) h)
            dsimp only at hmod
            by_cases h1 : i + 1 < m <;> by_cases h2 : i = 0
            · subst h2
              rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < m),
                  Nat.mod_eq_of_lt (by omega : 0 + m - 1 < m)] at hmod; omega
            · rw [Nat.mod_eq_of_lt h1, show (i + m - 1) % m = i - 1 by
                rw [show i + m - 1 = (i - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hmod; omega
            · omega
            · rw [show (i + 1) % m = 0 by rw [show i + 1 = m by omega, Nat.mod_self],
                  show (i + m - 1) % m = m - 2 by
                    rw [show i + m - 1 = (m - 2) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hmod; omega
          have hd2 : H.degree p[i] = 2 := hdeg2 p[i] ⟨s(p[i], n1), by rw [← halfGraph_edgeFinset]; exact SimpleGraph.mem_edgeFinset.mpr ha1, Sym2.mem_mk_left _ _⟩
          have hnb_eq : H.neighborFinset p[i] = {n1, n2} :=
            (Finset.eq_of_subset_of_card_le (fun y hy => by
              rcases Finset.mem_insert.mp hy with rfl | h
              · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha1
              · rw [Finset.mem_singleton.mp h]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha2)
              (by rw [SimpleGraph.card_neighborFinset_eq_degree, hd2, Finset.card_pair hne12])).symm
          have hv_nb : v ∈ ({n1, n2} : Finset V) := by rw [← hnb_eq]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hiu ▸ hadj)
          rcases Finset.mem_insert.mp hv_nb with hv1 | hv2
          · exact ⟨⟨i, hi⟩, by dsimp only [cycEdge]; rw [hiu, hv1]⟩
          · rw [Finset.mem_singleton.mp hv2]
            refine ⟨⟨(i + m - 1) % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
            dsimp only [cycEdge]
            have hm' : ((i + m - 1) % m + 1) % m = i := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + m - 1 + 1 = i + m by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hi]
            simp only [hm', hiu, Sym2.eq_swap]; rfl
        · rintro ⟨i, rfl⟩
          refine ⟨by rw [← halfGraph_edgeFinset]; exact SimpleGraph.mem_edgeFinset.mpr (hcyc i.1 i.2),
            fun v hv => by
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact (hp_iff _).mp (List.getElem_mem _)
              · exact (hp_iff _).mp (List.getElem_mem _)⟩
      obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m)) (fun i => w (cycEdge i))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      let idx0 : Fin k → Fin m := fun j => ⟨(imin.1 + 1 + 2 * j.1) % m, Nat.mod_lt _ (by omega)⟩
      let idx1 : Fin k → Fin m := fun j => ⟨(imin.1 + 2 + 2 * j.1) % m, Nat.mod_lt _ (by omega)⟩
      let M0 : Finset (Sym2 V) := Finset.univ.image (fun j => cycEdge (idx0 j))
      let M1 : Finset (Sym2 V) := Finset.univ.image (fun j => cycEdge (idx1 j))
      have hmk_match : ∀ (off : ℕ) (hoff : off = 1 ∨ off = 2),
          let idx : Fin k → Fin m := fun j => ⟨(imin.1 + off + 2 * j.1) % m, Nat.mod_lt _ (by omega)⟩
          IsMatching G (Finset.univ.image (fun j => cycEdge (idx j))) ∧
          (Finset.univ.image (fun j => cycEdge (idx j))) ⊆
            (halfEdges G x).filter (fun e => ∀ v ∈ e, H.connectedComponentMk v = C) := by
        intro off hoff idx
        have hsub : Finset.univ.image (fun j => cycEdge (idx j)) ⊆
            (halfEdges G x).filter (fun e => ∀ v ∈ e, H.connectedComponentMk v = C) := by
          rw [hEC_eq]; intro e he; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
          exact Finset.mem_image.mpr ⟨idx j, Finset.mem_univ _, rfl⟩
        refine ⟨⟨fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp (hsub he)).1).1,
          fun v => Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_⟩, hsub⟩
        obtain ⟨hm1, hv1⟩ := Finset.mem_filter.mp he₁
        obtain ⟨hm2, hv2⟩ := Finset.mem_filter.mp he₂
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hm1
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hm2
        have hstep : ∀ (j : Fin k) (v : V), v ∈ cycEdge (idx j) →
            ∃ t : ℕ, t < 2 * k ∧ p[(imin.1 + off + t) % m]'(Nat.mod_lt _ (by omega)) = v ∧ t / 2 = j.1 := fun j v hv => by
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact ⟨2 * j.1, by omega, by simp [idx], by omega⟩
          · refine ⟨2 * j.1 + 1, by omega, ?_, by omega⟩
            congr 1; dsimp only [idx]
            rw [Nat.mod_add_mod]
            exact congrArg (· % m) (by omega)
        obtain ⟨t₁, ht1, hp1, hj1⟩ := hstep j₁ v hv1
        obtain ⟨t₂, ht2, hp2, hj2⟩ := hstep j₂ v hv2
        have hmod := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨(imin.1 + off + t₁) % m, Nat.mod_lt _ (by omega)⟩)
          (a₂ := ⟨(imin.1 + off + t₂) % m, Nat.mod_lt _ (by omega)⟩) (hp1.trans hp2.symm))
        dsimp only at hmod
        have ht_eq : t₁ = t₂ := mod_add_cancel (by omega) (by omega) hmod
        have : j₁ = j₂ := Fin.ext (by omega)
        subst this; rfl
      have hdisj01 : Disjoint M0 M1 := by
        rw [Finset.disjoint_left]; intro e h0 h1
        obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp h0
        obtain ⟨j₁, _, heq⟩ := Finset.mem_image.mp h1
        have hfeq := congrArg Fin.val (hcyc_inj heq.symm)
        dsimp only [idx0, idx1] at hfeq
        have hj0 := j₀.2; have hj1 := j₁.2
        have ht : 1 + 2 * j₀.1 = 2 + 2 * j₁.1 :=
          mod_add_cancel (m := m) (a := imin.1) (t₁ := 1 + 2 * j₀.1) (t₂ := 2 + 2 * j₁.1) (by omega) (by omega)
            (by simpa [Nat.add_assoc] using hfeq)
        omega
      have hunion_eq : M0 ∪ M1 = (Finset.univ.erase imin).image cycEdge := by
        ext e
        simp only [Finset.mem_union, M0, M1, Finset.mem_image, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
        constructor
        · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
          · refine ⟨idx0 j, fun h => by
              have hv := congrArg Fin.val h; dsimp only [idx0] at hv; have := j.2
              have := mod_add_cancel (m := m) (a := imin.1) (t₁ := 1 + 2 * j.1) (t₂ := 0) (by omega) (by omega)
                (by rw [add_zero, Nat.mod_eq_of_lt imin.2]; simpa [Nat.add_assoc] using hv)
              omega, rfl⟩
          · refine ⟨idx1 j, fun h => by
              have hv := congrArg Fin.val h; dsimp only [idx1] at hv; have := j.2
              have := mod_add_cancel (m := m) (a := imin.1) (t₁ := 2 + 2 * j.1) (t₂ := 0) (by omega) (by omega)
                (by rw [add_zero, Nat.mod_eq_of_lt imin.2]; simpa [Nat.add_assoc] using hv)
              omega, rfl⟩
        · rintro ⟨i, hne, rfl⟩
          let d := (i.1 + m - imin.1) % m
          have hd_pos : 1 ≤ d := by
            by_contra h0; have hd0 : d = 0 := by omega
            have h1 : i.1 = imin.1 := by
              have := mod_add_cancel (a := imin.1) (t₁ := d) (t₂ := 0) (Nat.mod_lt _ (by omega)) (by omega)
                (by rw [add_zero, Nat.mod_eq_of_lt imin.2, hd0, add_zero, Nat.mod_eq_of_lt imin.2])
              have hm_eq' : (imin.1 + d) % m = i.1 := by
                dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show imin.1 + (i.1 + m - imin.1) = i.1 + m by have := imin.2; omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
              rw [hd0, add_zero, Nat.mod_eq_of_lt imin.2] at hm_eq'; exact hm_eq'.symm
            exact hne (Fin.ext h1)
          have hd_lt : d < m := Nat.mod_lt _ (by omega)
          by_cases ho : Odd d
          · left; refine ⟨⟨(d - 1) / 2, by omega⟩, congrArg cycEdge (Fin.ext ?_)⟩
            dsimp only [idx0]; obtain ⟨r, hr⟩ := ho
            have : (imin.1 + 1 + 2 * ((d - 1) / 2)) % m = (imin.1 + d) % m := by congr 1; omega
            rw [this]; dsimp only [d]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show imin.1 + (i.1 + m - imin.1) = i.1 + m by have := imin.2; omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          · right; refine ⟨⟨(d - 2) / 2, by omega⟩, congrArg cycEdge (Fin.ext ?_)⟩
            dsimp only [idx1]; obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp ho
            have : (imin.1 + 2 + 2 * ((d - 2) / 2)) % m = (imin.1 + d) % m := by congr 1; omega
            rw [this]; dsimp only [d]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show imin.1 + (i.1 + m - imin.1) = i.1 + m by have := imin.2; omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      have hsum_all : ∑ e ∈ (halfEdges G x).filter (fun e => ∀ v ∈ e, H.connectedComponentMk v = C), w e =
          w (cycEdge imin) + matchingWeight w M0 + matchingWeight w M1 := by
        rw [hEC_eq, Finset.sum_image (fun _ _ _ _ h => hcyc_inj h),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ imin),
            ← Finset.sum_image (fun _ _ _ _ h => hcyc_inj h), ← hunion_eq,
            Finset.sum_union hdisj01]; dsimp only [matchingWeight]; ring
      have hmin3 : 3 * w (cycEdge imin) ≤
          ∑ e ∈ (halfEdges G x).filter (fun e => ∀ v ∈ e, H.connectedComponentMk v = C), w e := by
        rw [hEC_eq, Finset.sum_image (fun _ _ _ _ h => hcyc_inj h)]
        calc 3 * w (cycEdge imin)
            ≤ (m : ℝ) * w (cycEdge imin) := mul_le_mul_of_nonneg_right (by exact_mod_cast hp3) (hw _)
          _ = ∑ _i : Fin m, w (cycEdge imin) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ i : Fin m, w (cycEdge i) := Finset.sum_le_sum fun i _ => hmin i (Finset.mem_univ i)
      by_cases h01 : matchingWeight w M1 ≤ matchingWeight w M0
      · exact ⟨M0, (hmk_match 1 (Or.inl rfl)).2, (hmk_match 1 (Or.inl rfl)).1, by linarith⟩
      · exact ⟨M1, (hmk_match 2 (Or.inr rfl)).2, (hmk_match 2 (Or.inr rfl)).1, by linarith⟩
    · have hempty : (halfEdges G x).filter (fun e => ∀ v ∈ e, H.connectedComponentMk v = C) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro e he
        obtain ⟨heH, hall⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with | h u v =>
        have hne : u ≠ v := sym2_mem_edgeFinset_ne (Finset.mem_filter.mp heH).1
        have hsub : ({u, v} : Finset V) ⊆ compVerts H C := fun z hz => by
          rw [mem_compVerts]; rcases Finset.mem_insert.mp hz with hu_eq | h
          · rw [hu_eq]; exact hall u (Sym2.mem_mk_left u v)
          · rw [Finset.mem_singleton.mp h]; exact hall v (Sym2.mem_mk_right u v)
        have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
      exact ⟨∅, by simp [hempty], ⟨Finset.empty_subset _, fun _ => by simp⟩, by simp [hempty, matchingWeight]⟩
  choose MC hMC_sub hMC_m hMC_wt using hcomp_M
  let Mall := oneEdges G x ∪ Finset.univ.biUnion MC
  have hdisj_CC : ∀ C₁ C₂ : H.ConnectedComponent, C₁ ≠ C₂ → Disjoint (MC C₁) (MC C₂) := fun C₁ C₂ hne => by
    rw [Finset.disjoint_left]; intro e h1 h2
    induction e using Sym2.ind with | h u v =>
    have hc1 := (Finset.mem_filter.mp (hMC_sub C₁ h1)).2 u (Sym2.mem_mk_left u v)
    have hc2 := (Finset.mem_filter.mp (hMC_sub C₂ h2)).2 u (Sym2.mem_mk_left u v)
    exact hne (hc1.symm.trans hc2)
  have hdisj_1C : Disjoint (oneEdges G x) (Finset.univ.biUnion MC) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨C, _, hC⟩ := Finset.mem_biUnion.mp h2
    induction e using Sym2.ind with | h u v =>
    exact hdisj1 _ h1 _ (Finset.mem_filter.mp (hMC_sub C hC)).1 u (Sym2.mem_mk_left u v) (Sym2.mem_mk_left u v)
  have hMall : IsMatching G Mall := by
    refine ⟨fun e he => ?_, fun v => Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_⟩
    · rcases Finset.mem_union.mp he with h1 | h2
      · exact hM1.1 h1
      · obtain ⟨C, _, hC⟩ := Finset.mem_biUnion.mp h2; exact (hMC_m C).1 hC
    · obtain ⟨h1, hv1⟩ := Finset.mem_filter.mp he₁
      obtain ⟨h2, hv2⟩ := Finset.mem_filter.mp he₂
      rcases Finset.mem_union.mp h1 with h11 | h1C <;> rcases Finset.mem_union.mp h2 with h21 | h2C
      · exact hM1.edge_unique h11 h21 hv1 hv2
      · obtain ⟨C, _, hC⟩ := Finset.mem_biUnion.mp h2C
        exact False.elim (hdisj1 e₁ h11 e₂ (Finset.mem_filter.mp (hMC_sub C hC)).1 v hv1 hv2)
      · obtain ⟨C, _, hC⟩ := Finset.mem_biUnion.mp h1C
        exact False.elim (hdisj1 e₂ h21 e₁ (Finset.mem_filter.mp (hMC_sub C hC)).1 v hv2 hv1)
      · obtain ⟨C₁, _, hC1⟩ := Finset.mem_biUnion.mp h1C
        obtain ⟨C₂, _, hC2⟩ := Finset.mem_biUnion.mp h2C
        have hce : C₁ = C₂ := ((Finset.mem_filter.mp (hMC_sub C₁ hC1)).2 v hv1).symm.trans
          ((Finset.mem_filter.mp (hMC_sub C₂ hC2)).2 v hv2)
        subst hce; exact (hMC_m C₁).edge_unique hC1 hC2 hv1 hv2
  have hhalf_part : halfEdges G x = Finset.univ.biUnion fun C : H.ConnectedComponent =>
      (halfEdges G x).filter (fun e => ∀ v ∈ e, H.connectedComponentMk v = C) := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · intro he
      induction e using Sym2.ind with | h u v =>
      have hadj : H.Adj u v := mem_edgeFinset_adj.mp (by rw [halfGraph_edgeFinset]; exact he)
      refine ⟨H.connectedComponentMk u, he, fun z hz => ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · rfl
      · exact (adj_same_comp hadj).symm
    · rintro ⟨_, he, _⟩; exact he
  have hhalf_disj : ∀ C₁ C₂ : H.ConnectedComponent, C₁ ≠ C₂ →
      Disjoint ((halfEdges G x).filter (fun e => ∀ v ∈ e, H.connectedComponentMk v = C₁))
               ((halfEdges G x).filter (fun e => ∀ v ∈ e, H.connectedComponentMk v = C₂)) := fun C₁ C₂ hne => by
    rw [Finset.disjoint_left]; intro e h1 h2
    induction e using Sym2.ind with | h u v =>
    exact hne (((Finset.mem_filter.mp h1).2 u (Sym2.mem_mk_left u v)).symm.trans
      ((Finset.mem_filter.mp h2).2 u (Sym2.mem_mk_left u v)))
  have hx_wt_split : fracMatchingWeight G w x =
      matchingWeight w (oneEdges G x) + (1 / 2 : ℝ) * ∑ e ∈ halfEdges G x, w e := by
    have hdisj_1H : Disjoint (oneEdges G x) (halfEdges G x) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    dsimp only [fracMatchingWeight, matchingWeight]
    rw [← Finset.sum_subset (show oneEdges G x ∪ halfEdges G x ⊆ G.edgeFinset from
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    · rw [Finset.sum_union hdisj_1H, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2, mul_one]
      · refine Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]; ring
    · intro e he hnot
      rcases hxH e with h0 | hh | h1
      · simp [h0]
      · exact False.elim (hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hh⟩)))
      · exact False.elim (hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h1⟩)))
  have hMall_wt : matchingWeight w Mall =
      matchingWeight w (oneEdges G x) + ∑ C : H.ConnectedComponent, matchingWeight w (MC C) := by
    dsimp only [matchingWeight, Mall]
    rw [Finset.sum_union hdisj_1C, Finset.sum_biUnion (fun C₁ _ C₂ _ hne => hdisj_CC C₁ C₂ hne)]
  have h1_nn : 0 ≤ matchingWeight w (oneEdges G x) := Finset.sum_nonneg fun e _ => hw e
  have hsum_half_le : (1 / 3 : ℝ) * ∑ e ∈ halfEdges G x, w e ≤
      ∑ C : H.ConnectedComponent, matchingWeight w (MC C) := by
    rw [hhalf_part, Finset.sum_biUnion (fun C₁ _ C₂ _ hne => hhalf_disj C₁ C₂ hne), Finset.mul_sum]
    exact Finset.sum_le_sum fun C _ => hMC_wt C
  have hle_nu := matchingWeight_le_matchingNumberW (w := w) hMall
  linarith

/-- **Unweighted Fractional-to-Integral `3/2` Bound:** `ν*(G) ≤ (3 / 2) * ν(G)`. -/
theorem fracMatchingNumber_le_three_halves_matchingNumber (G : SimpleGraph V) :
    fracMatchingNumber G ≤ (3 / 2 : ℝ) * (matchingNumber G : ℝ) := by
  have h := fracMatchingNumberW_le_three_halves_matchingNumberW G (w := fun _ => (1 : ℝ)) (fun _ => by norm_num)
  rwa [matchingNumberW_one_eq] at h

/-- **Bridge to `DATG.Core.DPCG`:** On any finite graph with no isolated vertices, fractional
vertex cover number equals fractional matching number via `DATG.Core.DPCG.tauStar_eq_nuStar`. -/
theorem matching_dpcg_tauStar_eq_nuStar (G : SimpleGraph V)
    [Nonempty V] [Nonempty G.edgeSet]
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w) :
    DPCG.tauStar (fun (v : V) (e : G.edgeSet) => if v ∈ e.1 then (1 : ℝ) else 0) =
    DPCG.nuStar (fun (v : V) (e : G.edgeSet) => if v ∈ e.1 then (1 : ℝ) else 0) :=
  DPCG.tauStar_eq_nuStar fun v => by
    obtain ⟨w, hvw⟩ := hno_iso v
    have hpos : (1 : ℝ) ≤ ∑ e : G.edgeSet, if v ∈ e.1 then (1 : ℝ) else 0 := by
      have hm := Finset.single_le_sum (f := fun e : G.edgeSet => if v ∈ e.1 then (1 : ℝ) else 0)
        (fun e _ => by split_ifs <;> norm_num) (Finset.mem_univ (⟨s(v, w), hvw⟩ : G.edgeSet))
      simpa using hm
    linarith

end FractionalMatchingsAndBalinski

/-! ## Section 4: Edmonds's Odd-Set (Blossom) Polytope & Weighted Blossom Strong Duality (1965) -/

section EdmondsBlossomPolytope

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All odd subsets of `V` of cardinality at least `3`. -/
def oddSets (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  Finset.univ.filter (fun U => Odd U.card ∧ 3 ≤ U.card)

lemma mem_oddSets {U : Finset V} : U ∈ oddSets V ↔ Odd U.card ∧ 3 ≤ U.card := by
  simp [oddSets]

/-- Edmonds's odd-set (blossom) matching polytope. -/
def InBlossomPolytope (G : SimpleGraph V) (x : Sym2 V → ℝ) : Prop :=
  InFracMatchingPolytope G x ∧
  ∀ U ∈ oddSets V, ∑ e ∈ innerEdges G U, x e ≤ ((U.card / 2 : ℕ) : ℝ)

/-- Dual odd-set cover `(y, z)` for edge weights `w`. -/
def IsOddSetCover (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (y : V → ℝ) (z : Finset V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ y v) ∧
  (∀ U ∈ oddSets V, 0 ≤ z U) ∧
  (∀ u v : V, G.Adj u v →
    w s(u, v) ≤ y u + y v + ∑ U ∈ oddSets V, if u ∈ U ∧ v ∈ U then z U else 0)

/-- Objective value of an odd-set dual cover `(y, z)`. -/
def oddSetCoverVal (y : V → ℝ) (z : Finset V → ℝ) : ℝ :=
  ∑ v : V, y v + ∑ U ∈ oddSets V, ((U.card / 2 : ℕ) : ℝ) * z U

/-- Every integral matching belongs to Edmonds's blossom polytope. -/
theorem isMatching_mem_blossomPolytope {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatching G M) : InBlossomPolytope G (matchingIndicator M) := by
  refine ⟨isMatching_mem_fracMatchingPolytope hM, fun U hU => ?_⟩
  have hhand := sum_incident_eq_two_inner_add_cut G U (fun e => if e ∈ M then (1 : ℕ) else 0)
  have hlhs : ∑ v ∈ U, ∑ e ∈ incidentEdges G v, (if e ∈ M then (1 : ℕ) else 0) ≤ U.card := by
    calc _ = ∑ v ∈ U, (M.filter (fun e => v ∈ e)).card := Finset.sum_congr rfl fun v _ => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext e; simp only [Finset.mem_filter, mem_incidentEdges]
          exact ⟨fun ⟨⟨_, hv⟩, hm⟩ => ⟨hm, hv⟩, fun ⟨hm, hv⟩ => ⟨⟨hM.1 hm, hv⟩, hm⟩⟩
      _ ≤ ∑ _v ∈ U, 1 := Finset.sum_le_sum fun v _ => hM.2 v
      _ = U.card := by simp
  have hinner_eq : ∑ e ∈ innerEdges G U, matchingIndicator M e =
      ((∑ e ∈ innerEdges G U, if e ∈ M then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    simp [matchingIndicator]
  have hnat : 2 * (∑ e ∈ innerEdges G U, if e ∈ M then (1 : ℕ) else 0) ≤ U.card := by
    rw [smul_eq_mul] at hhand; omega
  have hdiv : (∑ e ∈ innerEdges G U, if e ∈ M then (1 : ℕ) else 0) ≤ U.card / 2 := by omega
  rw [hinner_eq]; exact_mod_cast hdiv

/-- **Weighted Blossom Weak Duality:** for every `x ∈ InBlossomPolytope G` and every odd-set cover
`(y, z)` of `w`, `fracMatchingWeight G w x ≤ oddSetCoverVal y z`. -/
theorem blossom_weak_duality {G : SimpleGraph V} {w x : Sym2 V → ℝ}
    {y : V → ℝ} {z : Finset V → ℝ}
    (hx : InBlossomPolytope G x) (hcov : IsOddSetCover G w y z) :
    fracMatchingWeight G w x ≤ oddSetCoverVal y z := by
  have hy_sum : ∑ e ∈ G.edgeFinset,
      (Sym2.lift ⟨fun u v => y u + y v, fun u v => add_comm _ _⟩ e) * x e =
      ∑ v : V, y v * ∑ e ∈ incidentEdges G v, x e := by
    have h1 : ∀ e ∈ G.edgeFinset,
        (Sym2.lift ⟨fun u v => y u + y v, fun u v => add_comm _ _⟩ e) * x e =
        ∑ v : V, if v ∈ e then y v * x e else 0 := fun e he => by
      induction e using Sym2.ind with | h u v =>
      have hne : u ≠ v := sym2_mem_edgeFinset_ne he
      simp only [Sym2.lift_mk, Sym2.mem_iff]
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V))]
      · rw [Finset.sum_pair hne]; simp; ring
      · intro a _ hna
        have h1' : a ≠ u := fun h => hna (by simp [h])
        have h2' : a ≠ v := fun h => hna (by simp [h])
        simp [h1', h2']
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]; rfl
  have hz_sum : ∑ e ∈ G.edgeFinset,
      (∑ U ∈ oddSets V, if ∀ v ∈ e, v ∈ U then z U else 0) * x e =
      ∑ U ∈ oddSets V, z U * ∑ e ∈ innerEdges G U, x e := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    have hfilt : G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U) = innerEdges G U := rfl
    rw [Finset.mul_sum, ← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  calc fracMatchingWeight G w x
      ≤ ∑ e ∈ G.edgeFinset,
          ((Sym2.lift ⟨fun u v => y u + y v, fun u v => add_comm _ _⟩ e) +
           ∑ U ∈ oddSets V, if ∀ v ∈ e, v ∈ U then z U else 0) * x e := by
          refine Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right ?_ (hx.1.1 e)
          induction e using Sym2.ind with | h u v =>
          have h := hcov.2.2 u v (mem_edgeFinset_adj.mp he)
          simpa [Sym2.lift_mk, Sym2.mem_iff] using h
    _ = (∑ v : V, y v * ∑ e ∈ incidentEdges G v, x e) +
        (∑ U ∈ oddSets V, z U * ∑ e ∈ innerEdges G U, x e) := by
          simp_rw [add_mul]; rw [Finset.sum_add_distrib, hy_sum, hz_sum]
    _ ≤ (∑ v : V, y v * 1) + (∑ U ∈ oddSets V, z U * ((U.card / 2 : ℕ) : ℝ)) :=
          add_le_add
            (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hx.1.2.2 v) (hcov.1 v))
            (Finset.sum_le_sum fun U hU => mul_le_mul_of_nonneg_left (hx.2 U hU) (hcov.2.1 U hU))
    _ = oddSetCoverVal y z := by
          dsimp only [oddSetCoverVal]
          congr 1
          · simp
          · refine Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Edmonds's Perfect Matching Polytope (cut form): `x ≥ 0`, supported on `G.edgeFinset`,
degree `= 1` at every vertex, and every odd cut has weight `≥ 1`. -/
def InPMPolytope (G : SimpleGraph V) (x : Sym2 V → ℝ) : Prop :=
  (∀ e : Sym2 V, 0 ≤ x e) ∧
  (∀ e : Sym2 V, e ∉ G.edgeFinset → x e = 0) ∧
  (∀ v : V, ∑ e ∈ incidentEdges G v, x e = 1) ∧
  (∀ U : Finset V, Odd U.card → 1 ≤ ∑ e ∈ cutEdges G U, x e)

lemma cutEdges_sum_eq_card_sub_two_inner {G : SimpleGraph V} {x : Sym2 V → ℝ}
    (hdeg : ∀ v : V, ∑ e ∈ incidentEdges G v, x e = 1) (U : Finset V) :
    ∑ e ∈ cutEdges G U, x e = (U.card : ℝ) - 2 * ∑ e ∈ innerEdges G U, x e := by
  have h := sum_incident_eq_two_inner_add_cut G U x
  have hl : ∑ v ∈ U, ∑ e ∈ incidentEdges G v, x e = (U.card : ℝ) := by
    simp [hdeg]
  rw [hl, nsmul_eq_mul] at h; norm_num at h; linarith

lemma pmPolytope_even_card {G : SimpleGraph V} {x : Sym2 V → ℝ}
    (hx : InPMPolytope G x) : Even (Fintype.card V) := by
  by_contra hno
  have hodd : Odd (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]; exact Nat.not_even_iff_odd.mp hno
  have hcut := hx.2.2.2 Finset.univ hodd
  have hemp : cutEdges G Finset.univ = ∅ := by
    ext e; simp [mem_cutEdges]
  rw [hemp, Finset.sum_empty] at hcut; linarith

lemma pmPolytope_cut_eq_symm_compl {G : SimpleGraph V} (x : Sym2 V → ℝ) (U : Finset V) :
    ∑ e ∈ cutEdges G Uᶜ, x e = ∑ e ∈ cutEdges G U, x e := by
  congr 1; ext e; simp only [mem_cutEdges, Finset.mem_compl]
  constructor
  · rintro ⟨he, u, hu, v, hv, rfl⟩; exact ⟨he, v, not_not.mp hv, u, hu, Sym2.eq_swap⟩
  · rintro ⟨he, u, hu, v, hv, rfl⟩; exact ⟨he, v, hv, u, not_not.mpr hu, Sym2.eq_swap⟩

/-- Pure-`ℝ` convex combination of perfect matchings of `G`. -/
def IsConvCombOfPM (G : SimpleGraph V) (x : Sym2 V → ℝ) : Prop :=
  ∃ L : List (ℝ × Finset (Sym2 V)),
    (∀ p ∈ L, 0 ≤ p.1 ∧ IsPerfectMatching G p.2) ∧
    (L.map Prod.fst).sum = 1 ∧
    ∀ e : Sym2 V, (L.map (fun p => p.1 * matchingIndicator p.2 e)).sum = x e

/-- Pure-`ℝ` convex combination of arbitrary matchings of `G`. -/
def IsConvCombOfMatching (G : SimpleGraph V) (x : Sym2 V → ℝ) : Prop :=
  ∃ L : List (ℝ × Finset (Sym2 V)),
    (∀ p ∈ L, 0 ≤ p.1 ∧ IsMatching G p.2) ∧
    (L.map Prod.fst).sum = 1 ∧
    ∀ e : Sym2 V, (L.map (fun p => p.1 * matchingIndicator p.2 e)).sum = x e

lemma isConvCombOfMatching_mem_convexHull {G : SimpleGraph V} {x : Sym2 V → ℝ}
    (h : IsConvCombOfMatching G x) :
    x ∈ convexHull ℝ {y : Sym2 V → ℝ | ∃ M : Finset (Sym2 V), IsMatching G M ∧ y = matchingIndicator M} := by
  obtain ⟨L, hL, hsum, hval⟩ := h
  have hmem : ∀ i : Fin L.length, matchingIndicator (L[i]).2 ∈
      {y : Sym2 V → ℝ | ∃ M : Finset (Sym2 V), IsMatching G M ∧ y = matchingIndicator M} :=
    fun i => ⟨(L[i]).2, (hL _ (List.getElem_mem i.2)).2, rfl⟩
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin L.length)), 0 ≤ (L[i]).1 :=
    fun i _ => (hL _ (List.getElem_mem i.2)).1
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin L.length)), (L[i]).1 = 1 := by
    have : ∑ i : Fin L.length, (L[i]).1 = (L.map Prod.fst).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
    rw [this, hsum]
  have hx_eq : Finset.centerMass Finset.univ (fun i : Fin L.length => (L[i]).1)
      (fun i : Fin L.length => matchingIndicator (L[i]).2) = x := by
    rw [Finset.centerMass, hw_sum, inv_one, one_smul]
    ext e; rw [Finset.sum_apply]
    have : ∑ i : Fin L.length, (L[i]).1 * matchingIndicator (L[i]).2 e =
        (L.map (fun p => p.1 * matchingIndicator p.2 e)).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
    simp only [Pi.smul_apply, smul_eq_mul]
    exact this.trans (hval e)
  rw [← hx_eq]
  exact Finset.centerMass_mem_convexHull Finset.univ hw_nn (by linarith) (fun i _ => hmem i)

lemma isConvCombOfPM_mem_convexHull {G : SimpleGraph V} {x : Sym2 V → ℝ}
    (h : IsConvCombOfPM G x) :
    x ∈ convexHull ℝ {y : Sym2 V → ℝ | ∃ M : Finset (Sym2 V), IsPerfectMatching G M ∧ y = matchingIndicator M} := by
  obtain ⟨L, hL, hsum, hval⟩ := h
  have hmem : ∀ i : Fin L.length, matchingIndicator (L[i]).2 ∈
      {y : Sym2 V → ℝ | ∃ M : Finset (Sym2 V), IsPerfectMatching G M ∧ y = matchingIndicator M} :=
    fun i => ⟨(L[i]).2, (hL _ (List.getElem_mem i.2)).2, rfl⟩
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin L.length)), 0 ≤ (L[i]).1 :=
    fun i _ => (hL _ (List.getElem_mem i.2)).1
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin L.length)), (L[i]).1 = 1 := by
    have : ∑ i : Fin L.length, (L[i]).1 = (L.map Prod.fst).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
    rw [this, hsum]
  have hx_eq : Finset.centerMass Finset.univ (fun i : Fin L.length => (L[i]).1)
      (fun i : Fin L.length => matchingIndicator (L[i]).2) = x := by
    rw [Finset.centerMass, hw_sum, inv_one, one_smul]
    ext e; rw [Finset.sum_apply]
    have : ∑ i : Fin L.length, (L[i]).1 * matchingIndicator (L[i]).2 e =
        (L.map (fun p => p.1 * matchingIndicator p.2 e)).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
    simp only [Pi.smul_apply, smul_eq_mul]
    exact this.trans (hval e)
  rw [← hx_eq]
  exact Finset.centerMass_mem_convexHull Finset.univ hw_nn (by linarith) (fun i _ => hmem i)

private lemma list_eq_zero_of_sum_eq_zero_of_nonneg {L : List ℝ}
    (hnn : ∀ r ∈ L, 0 ≤ r) (hsum : L.sum = 0) : ∀ r ∈ L, r = 0 := by
  induction L with
  | nil => intro _ hr; cases hr
  | cons a as ih =>
    simp only [List.sum_cons] at hsum
    have ha := hnn a (by simp)
    have hrest : 0 ≤ as.sum := List.sum_nonneg fun r hr => hnn r (List.mem_cons_of_mem _ hr)
    have ha0 : a = 0 := by linarith
    have hs0 : as.sum = 0 := by linarith
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact ha0
    · exact ih (fun x hx => hnn x (List.mem_cons_of_mem _ hx)) hs0 r hr'

private lemma list_sum_le_sum_of_forall_le_map {α : Type*} {L : List α} {f g : α → ℝ}
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private lemma list_sum_map_mul_fst {α : Type*} (L : List (ℝ × α)) (c : ℝ) :
    (L.map (fun p => c * p.1)).sum = c * (L.map Prod.fst).sum := by
  induction L with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma isConvCombOfPM_mix {G : SimpleGraph V} {x₁ x₂ : Sym2 V → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h1 : IsConvCombOfPM G x₁) (h2 : IsConvCombOfPM G x₂) :
    IsConvCombOfPM G (fun e => α * x₁ e + (1 - α) * x₂ e) := by
  obtain ⟨L₁, hL₁, hs₁, hv₁⟩ := h1
  obtain ⟨L₂, hL₂, hs₂, hv₂⟩ := h2
  refine ⟨L₁.map (fun p => (α * p.1, p.2)) ++ L₂.map (fun p => ((1 - α) * p.1, p.2)), ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact ⟨mul_nonneg hα0 (hL₁ q hq).1, (hL₁ q hq).2⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact ⟨mul_nonneg (by linarith) (hL₂ q hq).1, (hL₂ q hq).2⟩
  · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    have hm1 : (L₁.map (Prod.fst ∘ fun p => (α * p.1, p.2))).sum = α * (L₁.map Prod.fst).sum :=
      list_sum_map_mul_fst L₁ α
    have hm2 : (L₂.map (Prod.fst ∘ fun p => ((1 - α) * p.1, p.2))).sum = (1 - α) * (L₂.map Prod.fst).sum :=
      list_sum_map_mul_fst L₂ (1 - α)
    rw [hm1, hm2, hs₁, hs₂]; ring
  · intro e
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    have hmul : ∀ (L : List (ℝ × Finset (Sym2 V))) (c : ℝ),
        (L.map ((fun p => p.1 * matchingIndicator p.2 e) ∘ fun p => (c * p.1, p.2))).sum =
        c * (L.map (fun p => p.1 * matchingIndicator p.2 e)).sum := fun L c => by
      induction L with
      | nil => simp
      | cons q qs ih => simp only [List.map_cons, List.sum_cons, Function.comp_apply, ih]; ring
    rw [hmul L₁ α, hmul L₂ (1 - α), hv₁ e, hv₂ e]

/-- **Pure-`ℝ` Greedy Boundary-Pairing Lemma:**
Given two nonnegative weighted lists with equal total mass, produces a single nonnegative
weighted list of pairs preserving both marginals exactly (no rationality or LCM needed). -/
private lemma greedy_pair_lists {α β : Type*} :
    ∀ (L₁ : List (ℝ × α)) (L₂ : List (ℝ × β)),
      (∀ p ∈ L₁, 0 ≤ p.1) → (∀ q ∈ L₂, 0 ≤ q.1) →
      (L₁.map Prod.fst).sum = (L₂.map Prod.fst).sum →
      ∃ L : List (ℝ × α × β),
        (∀ t ∈ L, 0 ≤ t.1 ∧ (∃ p ∈ L₁, p.2 = t.2.1) ∧ (∃ q ∈ L₂, q.2 = t.2.2)) ∧
        (∀ f : α → ℝ, (L.map (fun t => t.1 * f t.2.1)).sum = (L₁.map (fun p => p.1 * f p.2)).sum) ∧
        (∀ g : β → ℝ, (L.map (fun t => t.1 * g t.2.2)).sum = (L₂.map (fun q => q.1 * g q.2)).sum) := by
  have haux : ∀ n : ℕ, ∀ (L₁ : List (ℝ × α)) (L₂ : List (ℝ × β)),
      L₁.length + L₂.length ≤ n →
      (∀ p ∈ L₁, 0 ≤ p.1) → (∀ q ∈ L₂, 0 ≤ q.1) →
      (L₁.map Prod.fst).sum = (L₂.map Prod.fst).sum →
      ∃ L : List (ℝ × α × β),
        (∀ t ∈ L, 0 ≤ t.1 ∧ (∃ p ∈ L₁, p.2 = t.2.1) ∧ (∃ q ∈ L₂, q.2 = t.2.2)) ∧
        (∀ f : α → ℝ, (L.map (fun t => t.1 * f t.2.1)).sum = (L₁.map (fun p => p.1 * f p.2)).sum) ∧
        (∀ g : β → ℝ, (L.map (fun t => t.1 * g t.2.2)).sum = (L₂.map (fun q => q.1 * g q.2)).sum) := by
    intro n; induction n with
    | zero =>
      intro L₁ L₂ hlen _ _ _
      cases L₁ <;> cases L₂ <;> simp at hlen
      exact ⟨[], by simp, by simp, by simp⟩
    | succ n ih =>
      intro L₁ L₂ hlen h1 h2 hsum
      cases L₁ with
      | nil =>
        have hz : ∀ q ∈ L₂, q.1 = 0 := fun q hq => by
          simp only [List.map_nil, List.sum_nil] at hsum
          exact list_eq_zero_of_sum_eq_zero_of_nonneg (fun r hr => by
            obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hr; exact h2 q' hq') hsum.symm q.1
            (List.mem_map.mpr ⟨q, hq, rfl⟩)
        refine ⟨[], by simp, by simp, fun g => ?_⟩
        simp only [List.map_nil, List.sum_nil]
        exact (List.sum_eq_zero fun r hr => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr; simp [hz q hq]).symm
      | cons p₁ rs₁ =>
        cases L₂ with
        | nil =>
          have hz : ∀ p ∈ p₁ :: rs₁, p.1 = 0 := fun p hp => by
            simp only [List.map_nil, List.sum_nil] at hsum
            exact list_eq_zero_of_sum_eq_zero_of_nonneg (fun r hr => by
              obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hr; exact h1 p' hp') hsum p.1
              (List.mem_map.mpr ⟨p, hp, rfl⟩)
          refine ⟨[], by simp, fun f => ?_, by simp⟩
          simp only [List.map_nil, List.sum_nil]
          exact (List.sum_eq_zero fun r hr => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; simp [hz p hp]).symm
        | cons p₂ rs₂ =>
          have hp1 := h1 p₁ (by simp)
          have hp2 := h2 p₂ (by simp)
          simp only [List.map_cons, List.sum_cons] at hsum
          by_cases hle : p₁.1 ≤ p₂.1
          · obtain ⟨L', hL', hf', hg'⟩ := ih rs₁ ((p₂.1 - p₁.1, p₂.2) :: rs₂)
              (by simp at hlen ⊢; omega)
              (fun p hp => h1 p (List.mem_cons_of_mem _ hp))
              (fun q hq => by
                rcases List.mem_cons.mp hq with rfl | h
                · linarith
                · exact h2 q (List.mem_cons_of_mem _ h))
              (by simp only [List.map_cons, List.sum_cons]; linarith)
            refine ⟨(p₁.1, p₁.2, p₂.2) :: L', fun t ht => ?_, fun f => ?_, fun g => ?_⟩
            · rcases List.mem_cons.mp ht with rfl | ht'
              · exact ⟨hp1, ⟨p₁, by simp, rfl⟩, ⟨p₂, by simp, rfl⟩⟩
              · obtain ⟨hnn, ⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩ := hL' t ht'
                refine ⟨hnn, ⟨a, List.mem_cons_of_mem _ ha, hae⟩, ?_⟩
                rcases List.mem_cons.mp hb with rfl | hb'
                · exact ⟨p₂, by simp, hbe⟩
                · exact ⟨b, List.mem_cons_of_mem _ hb', hbe⟩
            · simp only [List.map_cons, List.sum_cons, hf' f]
            · simp only [List.map_cons, List.sum_cons, hg' g]; ring
          · have hlt : p₂.1 < p₁.1 := lt_of_not_ge hle
            obtain ⟨L', hL', hf', hg'⟩ := ih ((p₁.1 - p₂.1, p₁.2) :: rs₁) rs₂
              (by simp at hlen ⊢; omega)
              (fun p hp => by
                rcases List.mem_cons.mp hp with rfl | h
                · linarith
                · exact h1 p (List.mem_cons_of_mem _ h))
              (fun q hq => h2 q (List.mem_cons_of_mem _ hq))
              (by simp only [List.map_cons, List.sum_cons]; linarith)
            refine ⟨(p₂.1, p₁.2, p₂.2) :: L', fun t ht => ?_, fun f => ?_, fun g => ?_⟩
            · rcases List.mem_cons.mp ht with rfl | ht'
              · exact ⟨hp2, ⟨p₁, by simp, rfl⟩, ⟨p₂, by simp, rfl⟩⟩
              · obtain ⟨hnn, ⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩ := hL' t ht'
                refine ⟨hnn, ?_, ⟨b, List.mem_cons_of_mem _ hb, hbe⟩⟩
                rcases List.mem_cons.mp ha with rfl | ha'
                · exact ⟨p₁, by simp, hae⟩
                · exact ⟨a, List.mem_cons_of_mem _ ha', hae⟩
            · simp only [List.map_cons, List.sum_cons, hf' f]; ring
            · simp only [List.map_cons, List.sum_cons, hg' g]
  exact fun L₁ L₂ h1 h2 hs => haux (L₁.length + L₂.length) L₁ L₂ le_rfl h1 h2 hs

/-- Graph obtained by shrinking a vertex subset `U ⊆ V` into a single super-vertex `Sum.inr ()`. -/
def shrinkGraph (G : SimpleGraph V) (U : Finset V) :
    SimpleGraph ({v : V // v ∉ U} ⊕ Unit) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u.1 v.1
    | Sum.inl u, Sum.inr _ => ∃ w ∈ U, G.Adj u.1 w
    | Sum.inr _, Sum.inl v => ∃ w ∈ U, G.Adj v.1 w
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact G.symm.symm _ _ h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    intro x h
    cases x
    · exact G.loopless.irrefl _ h
    · exact h⟩

/-- Contracted edge vector corresponding to `shrinkGraph G U`. -/
noncomputable def shrinkVec (U : Finset V) (x : Sym2 V → ℝ) :
    Sym2 ({v : V // v ∉ U} ⊕ Unit) → ℝ :=
  Sym2.lift ⟨fun a b => match a, b with
    | Sum.inl u, Sum.inl v => x s(u.1, v.1)
    | Sum.inl u, Sum.inr _ => ∑ w ∈ U, x s(u.1, w)
    | Sum.inr _, Sum.inl v => ∑ w ∈ U, x s(v.1, w)
    | Sum.inr _, Sum.inr _ => 0,
    fun a b => by
      cases a <;> cases b <;> dsimp only
      · rw [Sym2.eq_swap]⟩

private lemma shrinkVec_inc_inl {G : SimpleGraph V} (U : Finset V) (x : Sym2 V → ℝ)
    (hx_supp : ∀ e : Sym2 V, e ∉ G.edgeFinset → x e = 0) (u : {v : V // v ∉ U}) :
    ∑ e ∈ incidentEdges (shrinkGraph G U) (Sum.inl u), shrinkVec U x e =
    ∑ e ∈ incidentEdges G u.1, x e := by
  rw [sum_incidentEdges_eq_sum_neighborFinset, sum_incidentEdges_eq_sum_neighborFinset]
  let nb_out := (G.neighborFinset u.1).filter (fun w => w ∉ U)
  let nb_in := (G.neighborFinset u.1).filter (fun w => w ∈ U)
  have hsplit : ∑ w ∈ G.neighborFinset u.1, x s(u.1, w) =
      (∑ w ∈ nb_out, x s(u.1, w)) + (∑ w ∈ nb_in, x s(u.1, w)) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
    congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hsum_U : ∑ w ∈ nb_in, x s(u.1, w) = ∑ w ∈ U, x s(u.1, w) := by
    rw [Finset.sum_subset (show nb_in ⊆ U from fun w hw => (Finset.mem_filter.mp hw).2)]
    intro w hwU hnot
    apply hx_supp
    rw [mem_edgeFinset_adj]
    intro hadj
    exact hnot (Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u.1 w).mpr hadj, hwU⟩)
  by_cases hU_adj : ∃ w ∈ U, G.Adj u.1 w
  · have hnb_eq : (shrinkGraph G U).neighborFinset (Sum.inl u) =
        insert (Sum.inr ()) ((nb_out.attach).image (fun w => Sum.inl ⟨w.1, (Finset.mem_filter.mp w.2).2⟩)) := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and]
      cases z with
      | inr _ => simp [shrinkGraph, hU_adj]
      | inl v =>
        simp only [reduceCtorEq, false_or, shrinkGraph]
        constructor
        · intro hadj
          exact ⟨⟨v.1, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u.1 v.1).mpr hadj, v.2⟩⟩, rfl⟩
        · rintro ⟨⟨w, hw⟩, heq⟩
          have hwv : w = v.1 := congrArg (fun t : {a : V // a ∉ U} => t.1) (Sum.inl.inj heq)
          exact hwv ▸ (SimpleGraph.mem_neighborFinset G u.1 w).mp (Finset.mem_filter.mp hw).1
    rw [hnb_eq, Finset.sum_insert (by simp)]
    have himg : ∑ v ∈ (nb_out.attach).image (fun w => Sum.inl ⟨w.1, (Finset.mem_filter.mp w.2).2⟩),
        shrinkVec U x s(Sum.inl u, v) = ∑ w ∈ nb_out, x s(u.1, w) := by
      refine (Finset.sum_bij (fun (w : {z : V // z ∈ nb_out}) _ => (Sum.inl ⟨w.1, (Finset.mem_filter.mp w.2).2⟩ : {z : V // z ∉ U} ⊕ Unit))
        (fun w _ => Finset.mem_image.mpr ⟨w, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ _ _ h => Subtype.ext (congrArg (fun t : {z : V // z ∉ U} => t.1) (Sum.inl.inj h)))
        (fun v hv => by obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv; exact ⟨w, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ => rfl)).symm.trans (Finset.sum_attach nb_out (fun w => x s(u.1, w)))
    rw [himg, hsplit, hsum_U]
    simp only [shrinkVec, Sym2.lift_mk, add_comm]
  · have hsum_0 : ∑ w ∈ U, x s(u.1, w) = 0 := Finset.sum_eq_zero fun w hwU =>
      hx_supp _ (by rw [mem_edgeFinset_adj]; exact fun h => hU_adj ⟨w, hwU, h⟩)
    have hnb_eq : (shrinkGraph G U).neighborFinset (Sum.inl u) =
        (nb_out.attach).image (fun w => Sum.inl ⟨w.1, (Finset.mem_filter.mp w.2).2⟩) := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_attach, true_and]
      cases z with
      | inr _ => simp [shrinkGraph, hU_adj]
      | inl v =>
        simp only [shrinkGraph]
        constructor
        · intro hadj
          exact ⟨⟨v.1, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u.1 v.1).mpr hadj, v.2⟩⟩, rfl⟩
        · rintro ⟨⟨w, hw⟩, heq⟩
          have hwv : w = v.1 := congrArg (fun t : {a : V // a ∉ U} => t.1) (Sum.inl.inj heq)
          exact hwv ▸ (SimpleGraph.mem_neighborFinset G u.1 w).mp (Finset.mem_filter.mp hw).1
    have himg : ∑ v ∈ (nb_out.attach).image (fun w => Sum.inl ⟨w.1, (Finset.mem_filter.mp w.2).2⟩),
        shrinkVec U x s(Sum.inl u, v) = ∑ w ∈ nb_out, x s(u.1, w) := by
      refine (Finset.sum_bij (fun (w : {z : V // z ∈ nb_out}) _ => (Sum.inl ⟨w.1, (Finset.mem_filter.mp w.2).2⟩ : {z : V // z ∉ U} ⊕ Unit))
        (fun w _ => Finset.mem_image.mpr ⟨w, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ _ _ h => Subtype.ext (congrArg (fun t : {z : V // z ∉ U} => t.1) (Sum.inl.inj h)))
        (fun v hv => by obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv; exact ⟨w, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ => rfl)).symm.trans (Finset.sum_attach nb_out (fun w => x s(u.1, w)))
    rw [hnb_eq, himg, hsplit, hsum_U, hsum_0, add_zero]

private lemma shrinkVec_cut_sum {G : SimpleGraph V} (U : Finset V) (x : Sym2 V → ℝ)
    (hx_supp : ∀ e : Sym2 V, e ∉ G.edgeFinset → x e = 0)
    (T : Finset ({v : V // v ∉ U} ⊕ Unit)) :
    let Tlift : Finset V :=
      (T.biUnion fun z => match z with | Sum.inl u => {u.1} | Sum.inr _ => U)
    ∑ e ∈ cutEdges (shrinkGraph G U) T, shrinkVec U x e =
    ∑ e ∈ cutEdges G Tlift, x e := by
  intro Tlift
  have hmem_lift : ∀ v : V, v ∈ Tlift ↔
      (∃ hv : v ∉ U, Sum.inl ⟨v, hv⟩ ∈ T) ∨ (v ∈ U ∧ Sum.inr () ∈ T) := fun v => by
    simp only [Tlift, Finset.mem_biUnion]
    constructor
    · rintro ⟨z, hzT, hzv⟩
      cases z with
      | inl u => simp only [Finset.mem_singleton] at hzv; subst hzv; exact Or.inl ⟨u.2, hzT⟩
      | inr _ => exact Or.inr ⟨hzv, hzT⟩
    · rintro (⟨hv, h⟩ | ⟨hv, h⟩)
      · exact ⟨Sum.inl ⟨v, hv⟩, h, Finset.mem_singleton_self v⟩
      · exact ⟨Sum.inr (), h, hv⟩
  let projV : V → ({v : V // v ∉ U} ⊕ Unit) :=
    fun v => if h : v ∈ U then Sum.inr () else Sum.inl ⟨v, h⟩
  have hproj_mem : ∀ v : V, projV v ∈ T ↔ v ∈ Tlift := fun v => by
    rw [hmem_lift]; dsimp only [projV]
    by_cases hv : v ∈ U <;> simp [hv]
  -- Split `cutEdges (shrinkGraph G U) T` into out-out edges and star edges.
  let cut_oo := (cutEdges (shrinkGraph G U) T).filter (fun e => Sum.inr () ∉ e)
  let cut_st := (cutEdges (shrinkGraph G U) T).filter (fun e => Sum.inr () ∈ e)
  have hsplit_s : ∑ e ∈ cutEdges (shrinkGraph G U) T, shrinkVec U x e =
      (∑ e ∈ cut_oo, shrinkVec U x e) + (∑ e ∈ cut_st, shrinkVec U x e) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
    congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h; by_cases hm : Sum.inr () ∈ e; exact Or.inr ⟨h, hm⟩; exact Or.inl ⟨h, hm⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  let cut_G_oo := (cutEdges G Tlift).filter (fun e => ∀ w ∈ U, w ∉ e)
  let cut_G_st := (cutEdges G Tlift).filter (fun e => ∃ w ∈ U, w ∈ e)
  have hsplit_G : ∑ e ∈ cutEdges G Tlift, x e =
      (∑ e ∈ cut_G_oo, x e) + (∑ e ∈ cut_G_st, x e) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 ⟨w, hwU, hwe⟩ => h1 w hwU hwe)]
    congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h; by_cases hx : ∃ w ∈ U, w ∈ e
      · exact Or.inr ⟨h, hx⟩
      · push Not at hx; exact Or.inl ⟨h, hx⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hoo_eq : ∑ e ∈ cut_G_oo, x e = ∑ e ∈ cut_oo, shrinkVec U x e := by
    refine Finset.sum_bij (fun e _ => Sym2.map projV e)
      (fun e he => by
        obtain ⟨hcut, hall⟩ := Finset.mem_filter.mp he
        obtain ⟨heG, a, haT, b, hbT, rfl⟩ := mem_cutEdges.mp hcut
        have haU : a ∉ U := fun h => hall a h (Sym2.mem_mk_left a b)
        have hbU : b ∉ U := fun h => hall b h (Sym2.mem_mk_right a b)
        have hadj : G.Adj a b := mem_edgeFinset_adj.mp heG
        refine Finset.mem_filter.mpr ⟨mem_cutEdges.mpr
          ⟨mem_edgeFinset_adj.mpr (by simpa [projV, haU, hbU, shrinkGraph] using hadj),
           Sum.inl ⟨a, haU⟩, by simpa [projV, haU] using (hproj_mem a).mpr haT,
           Sum.inl ⟨b, hbU⟩, fun hm => hbT ((hproj_mem b).mp (by simpa [projV, hbU] using hm)),
           by simp [projV, haU, hbU]⟩,
          by simp [projV, haU, hbU]⟩)
      (fun e₁ he₁ e₂ he₂ heq => by
        induction e₁ using Sym2.ind with | h a₁ b₁ =>
        induction e₂ using Sym2.ind with | h a₂ b₂ =>
        have h1 := (Finset.mem_filter.mp he₁).2
        have h2 := (Finset.mem_filter.mp he₂).2
        have ha1 : a₁ ∉ U := fun h => h1 a₁ h (Sym2.mem_mk_left _ _)
        have hb1 : b₁ ∉ U := fun h => h1 b₁ h (Sym2.mem_mk_right _ _)
        have ha2 : a₂ ∉ U := fun h => h2 a₂ h (Sym2.mem_mk_left _ _)
        have hb2 : b₂ ∉ U := fun h => h2 b₂ h (Sym2.mem_mk_right _ _)
        simp only [sym2_map_pair_eq, projV, ha1, hb1, ha2, hb2, ↓reduceDIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · have : a₁ = a₂ := congrArg (fun t : {v : V // v ∉ U} => t.1) (Sum.inl.inj hA)
          have : b₁ = b₂ := congrArg (fun t : {v : V // v ∉ U} => t.1) (Sum.inl.inj hB)
          simp_all
        · have : a₁ = b₂ := congrArg (fun t : {v : V // v ∉ U} => t.1) (Sum.inl.inj hA)
          have : b₁ = a₂ := congrArg (fun t : {v : V // v ∉ U} => t.1) (Sum.inl.inj hB)
          subst_vars; exact Sym2.eq_swap)
      (fun e he => by
        obtain ⟨hcut, hno⟩ := Finset.mem_filter.mp he
        obtain ⟨heS, a, haT, b, hbT, rfl⟩ := mem_cutEdges.mp hcut
        cases a with
        | inr _ => exact False.elim (hno (Sym2.mem_mk_left _ _))
        | inl u => cases b with
          | inr _ => exact False.elim (hno (Sym2.mem_mk_right _ _))
          | inl v =>
            have hadj : G.Adj u.1 v.1 := (mem_edgeFinset_adj (G := shrinkGraph G U)).mp heS
            refine ⟨s(u.1, v.1), Finset.mem_filter.mpr
              ⟨mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr hadj,
                u.1, (hproj_mem u.1).mp (by simpa [projV, u.2] using haT),
                v.1, fun hm => hbT (by simpa [projV, v.2] using (hproj_mem v.1).mpr hm), rfl⟩,
               fun w hwU hwm => by
                 rcases Sym2.mem_iff.mp hwm with rfl | rfl
                 · exact u.2 hwU
                 · exact v.2 hwU⟩,
              by simp [projV, u.2, v.2]⟩)
      (fun e he => by
        induction e using Sym2.ind with | h a b =>
        have h1 := (Finset.mem_filter.mp he).2
        have ha : a ∉ U := fun h => h1 a h (Sym2.mem_mk_left _ _)
        have hb : b ∉ U := fun h => h1 b h (Sym2.mem_mk_right _ _)
        simp [projV, ha, hb, shrinkVec])
  -- Star edges: `u ∈ V \ U` with `projV u ∈ T ↔ ¬(inr () ∈ T)` and `∃ w ∈ U, G.Adj u w`.
  let starVerts : Finset {v : V // v ∉ U} :=
    Finset.univ.filter (fun u => ((Sum.inl u ∈ T) ≠ (Sum.inr () ∈ T)) ∧ ∃ w ∈ U, G.Adj u.1 w)
  have hst_L : ∑ e ∈ cut_st, shrinkVec U x e = ∑ u ∈ starVerts, ∑ w ∈ U, x s(u.1, w) := by
    refine (Finset.sum_bij (fun (u : {v : V // v ∉ U}) _ => s(Sum.inl u, Sum.inr ()))
      (fun u hu => by
        obtain ⟨hdiff, hUadj⟩ := (Finset.mem_filter.mp hu).2
        have heS : s(Sum.inl u, Sum.inr ()) ∈ (shrinkGraph G U).edgeFinset :=
          mem_edgeFinset_adj.mpr hUadj
        refine Finset.mem_filter.mpr ⟨mem_cutEdges.mpr ?_, Sym2.mem_mk_right _ _⟩
        by_cases h1 : Sum.inl u ∈ T
        · have h2 : Sum.inr () ∉ T := fun h => hdiff (by simp [h1, h])
          exact ⟨heS, Sum.inl u, h1, Sum.inr (), h2, rfl⟩
        · have h2 : Sum.inr () ∈ T := by by_contra h; exact hdiff (by simp [h1, h])
          exact ⟨heS, Sum.inr (), h2, Sum.inl u, h1, Sym2.eq_swap⟩)
      (fun u₁ _ u₂ _ h => by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Sum.inl.inj h1
        · cases h1)
      (fun e he => by
        obtain ⟨hcut, hrin⟩ := Finset.mem_filter.mp he
        obtain ⟨heS, a, haT, b, hbT, rfl⟩ := mem_cutEdges.mp hcut
        rcases Sym2.mem_iff.mp hrin with h | h
        · subst h; cases b with
          | inr _ => exact False.elim (mem_edgeFinset_adj.mp heS)
          | inl u =>
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [haT, hbT], mem_edgeFinset_adj.mp heS⟩, Sym2.eq_swap⟩
        · subst h; cases a with
          | inr _ => exact False.elim (mem_edgeFinset_adj.mp heS)
          | inl u =>
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [haT, hbT], mem_edgeFinset_adj.mp heS⟩, rfl⟩)
      (fun _ _ => rfl)).symm
  have hst_R : ∑ e ∈ cut_G_st, x e = ∑ u ∈ starVerts, ∑ w ∈ U, x s(u.1, w) := by
    let G_st_full := starVerts.biUnion fun u => U.filter (fun w => G.Adj u.1 w) |>.image (fun w => s(u.1, w))
    have hset_eq : cut_G_st = G_st_full := by
      ext e; simp only [cut_G_st, Finset.mem_filter, mem_cutEdges, G_st_full, Finset.mem_biUnion, Finset.mem_image, starVerts, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨heG, a, haT, b, hbT, rfl⟩, w, hwU, hwe⟩
        have hadj : G.Adj a b := mem_edgeFinset_adj.mp heG
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · have hbU : b ∉ U := fun h => hbT ((hmem_lift b).mpr (Or.inr ⟨h, ((hmem_lift w).mp haT).resolve_left (fun ⟨h', _⟩ => h' hwU) |>.2⟩))
          have h1 : Sum.inr () ∈ T := (((hmem_lift w).mp haT).resolve_left (fun ⟨h', _⟩ => h' hwU)).2
          have h2 : Sum.inl ⟨b, hbU⟩ ∉ T := fun h => hbT ((hmem_lift b).mpr (Or.inl ⟨hbU, h⟩))
          exact ⟨⟨b, hbU⟩, ⟨by simp [h1, h2], w, hwU, hadj.symm⟩, w, ⟨hwU, hadj.symm⟩, Sym2.eq_swap⟩
        · have haU : a ∉ U := fun h => hbT ((hmem_lift w).mpr (Or.inr ⟨hwU, ((hmem_lift a).mp haT).resolve_left (fun ⟨h', _⟩ => h' h) |>.2⟩))
          have h1 : Sum.inl ⟨a, haU⟩ ∈ T := (((hmem_lift a).mp haT).resolve_right (fun ⟨h', _⟩ => haU h')).2
          have h2 : Sum.inr () ∉ T := fun h => hbT ((hmem_lift w).mpr (Or.inr ⟨hwU, h⟩))
          exact ⟨⟨a, haU⟩, ⟨by simp [h1, h2], w, hwU, hadj⟩, w, ⟨hwU, hadj⟩, rfl⟩
      · rintro ⟨u, ⟨hdiff, _⟩, w, ⟨hwU, hadj⟩, rfl⟩
        refine ⟨⟨mem_edgeFinset_adj.mpr hadj, ?_⟩, w, hwU, Sym2.mem_mk_right _ _⟩
        by_cases h1 : Sum.inl u ∈ T
        · have h2 : Sum.inr () ∉ T := fun h => hdiff (by simp [h1, h])
          exact ⟨u.1, (hmem_lift u.1).mpr (Or.inl ⟨u.2, h1⟩), w,
            fun hm => h2 (((hmem_lift w).mp hm).resolve_left (fun ⟨h', _⟩ => h' hwU)).2, rfl⟩
        · have h2 : Sum.inr () ∈ T := by by_contra h; exact hdiff (by simp [h1, h])
          exact ⟨w, (hmem_lift w).mpr (Or.inr ⟨hwU, h2⟩), u.1,
            fun hm => h1 (((hmem_lift u.1).mp hm).resolve_right (fun ⟨h', _⟩ => u.2 h')).2, Sym2.eq_swap⟩
    have hdisj : (starVerts : Set {v : V // v ∉ U}).PairwiseDisjoint
        (fun u => (U.filter (fun w => G.Adj u.1 w)).image (fun w => s(u.1, w))) := by
      intro u₁ _ u₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨w₂, hw₂, heq⟩ := Finset.mem_image.mp h2
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hne (Subtype.ext ha.symm)
      · exact u₂.2 (ha ▸ (Finset.mem_filter.mp hw₁).1)
    rw [hset_eq, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_image (fun w₁ _ w₂ _ h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1)]
    rw [Finset.sum_subset (Finset.filter_subset _ _)]
    intro w hwU hnot
    exact hx_supp _ (by rw [mem_edgeFinset_adj]; exact fun h => hnot (Finset.mem_filter.mpr ⟨hwU, h⟩))
  rw [hsplit_s, hsplit_G, hoo_eq, hst_L, hst_R]

private lemma shrinkVec_inPMPolytope {G : SimpleGraph V} {U : Finset V} {x : Sym2 V → ℝ}
    (hx : InPMPolytope G x) (hU_odd : Odd U.card) (hU_tight : ∑ e ∈ cutEdges G U, x e = 1) :
    InPMPolytope (shrinkGraph G U) (shrinkVec U x) := by
  refine ⟨fun e => by
      induction e using Sym2.ind with | h a b =>
      cases a <;> cases b <;> dsimp only [shrinkVec, Sym2.lift_mk]
      · exact hx.1 _
      · exact Finset.sum_nonneg fun w _ => hx.1 _
      · exact Finset.sum_nonneg fun w _ => hx.1 _
      · exact le_rfl,
    fun e he => by
      induction e using Sym2.ind with | h a b =>
      cases a with
      | inl u => cases b with
        | inl v =>
          exact hx.2.1 _ (fun h => he ((mem_edgeFinset_adj (G := shrinkGraph G U)).mpr ((mem_edgeFinset_adj (G := G)).mp h)))
        | inr _ =>
          refine Finset.sum_eq_zero fun w hwU => hx.2.1 _ (by
            rw [mem_edgeFinset_adj]; exact fun hadj => he (mem_edgeFinset_adj.mpr ⟨w, hwU, hadj⟩))
      | inr _ => cases b with
        | inl v =>
          refine Finset.sum_eq_zero fun w hwU => hx.2.1 _ (by
            rw [mem_edgeFinset_adj]; exact fun hadj => he (mem_edgeFinset_adj.mpr ⟨w, hwU, hadj⟩))
        | inr _ => rfl,
    fun z => by
      cases z with
      | inl u => rw [shrinkVec_inc_inl U x hx.2.1 u]; exact hx.2.2.1 u.1
      | inr _ =>
        have hcut_s : ∑ e ∈ incidentEdges (shrinkGraph G U) (Sum.inr ()), shrinkVec U x e =
            ∑ e ∈ cutEdges (shrinkGraph G U) {Sum.inr ()}, shrinkVec U x e := by
          congr 1; ext e; simp only [mem_incidentEdges, mem_cutEdges, Finset.mem_singleton]
          constructor
          · rintro ⟨he, hm⟩
            induction e using Sym2.ind with | h a b =>
            have hadj := mem_edgeFinset_adj.mp he
            rcases Sym2.mem_iff.mp hm with rfl | rfl
            · exact ⟨he, Sum.inr (), rfl, b, fun h => by subst h; exact hadj, rfl⟩
            · exact ⟨he, Sum.inr (), rfl, a, fun h => by subst h; exact hadj, Sym2.eq_swap⟩
          · rintro ⟨he, a, rfl, b, _, rfl⟩; exact ⟨he, Sym2.mem_mk_left _ _⟩
        rw [hcut_s, shrinkVec_cut_sum U x hx.2.1 {Sum.inr ()}]
        have heq_U : (({Sum.inr ()} : Finset ({v : V // v ∉ U} ⊕ Unit)).biUnion
            fun z => match z with | Sum.inl u => {u.1} | Sum.inr _ => U) = U := by simp
        rw [heq_U, hU_tight],
    fun T hTodd => by
      rw [shrinkVec_cut_sum U x hx.2.1 T]
      let Tlift : Finset V :=
        (T.biUnion fun z => match z with | Sum.inl u => {u.1} | Sum.inr _ => U)
      have hcard_lift : Odd Tlift.card := by
        let Tout : Finset {v : V // v ∉ U} := Finset.univ.filter (fun u => Sum.inl u ∈ T)
        have hTout_img : (Tout.image Subtype.val) ⊆ Uᶜ := fun v hv => by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv; exact Finset.mem_compl.mpr u.2
        by_cases hstar : Sum.inr () ∈ T
        · have hT_eq : T = insert (Sum.inr ()) (Tout.image Sum.inl) := by
            ext z; cases z with
            | inr _ => simp [hstar]
            | inl u => simp [Tout]
          have hTl_eq : Tlift = U ∪ Tout.image Subtype.val := by
            ext v; simp only [Tlift, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Tout, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨z, hzT, hzv⟩
              cases z with
              | inl u => simp only [Finset.mem_singleton] at hzv; exact Or.inr ⟨u, hzT, hzv.symm⟩
              | inr _ => exact Or.inl hzv
            · rintro (hvU | ⟨u, huT, rfl⟩)
              · exact ⟨Sum.inr (), hstar, hvU⟩
              · exact ⟨Sum.inl u, huT, Finset.mem_singleton_self _⟩
          have hc1 : T.card = Tout.card + 1 := by
            rw [hT_eq, Finset.card_insert_of_notMem (by simp),
                Finset.card_image_of_injective _ Sum.inl_injective]
          have hc2 : Tlift.card = U.card + Tout.card := by
            rw [hTl_eq, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v hv1 hv2 =>
                  Finset.mem_compl.mp (hTout_img hv2) hv1),
                Finset.card_image_of_injective _ Subtype.val_injective]
          obtain ⟨a, ha⟩ := hTodd; obtain ⟨b, hb⟩ := hU_odd
          exact ⟨a + b, by omega⟩
        · have hT_eq : T = Tout.image Sum.inl := by
            ext z; cases z with
            | inr _ => simp [hstar]
            | inl u => simp [Tout]
          have hTl_eq : Tlift = Tout.image Subtype.val := by
            ext v; simp only [Tlift, Finset.mem_biUnion, Finset.mem_image, Tout, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨z, hzT, hzv⟩
              cases z with
              | inl u => simp only [Finset.mem_singleton] at hzv; exact ⟨u, hzT, hzv.symm⟩
              | inr _ => exact False.elim (hstar hzT)
            · rintro ⟨u, huT, rfl⟩
              exact ⟨Sum.inl u, huT, Finset.mem_singleton_self _⟩
          have hc1 : T.card = Tout.card := by
            rw [hT_eq, Finset.card_image_of_injective _ Sum.inl_injective]
          have hc2 : Tlift.card = Tout.card := by
            rw [hTl_eq, Finset.card_image_of_injective _ Subtype.val_injective]
          rw [hc2, ← hc1]; exact hTodd
      exact hx.2.2.2 Tlift hcard_lift⟩

private lemma list_sum_filterMap {α : Type*} (L : List (ℝ × α)) (P : α → Prop) [DecidablePred P] (c : ℝ) (g : α → ℝ) :
    ((L.filterMap fun p => if P p.2 then some (p.1 * c, p.2) else none).map (fun p => p.1 * g p.2)).sum =
    c * (L.map (fun p => p.1 * (if P p.2 then 1 else 0) * g p.2)).sum := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    by_cases hP : P p.2
    · simp only [hP, ↓reduceIte, List.map_cons, List.sum_cons, ih]; ring
    · simp only [hP, ↓reduceIte, ih]; ring

/-- **Boundary-Edge Gluing Lemma:** combine convex combinations of perfect matchings on
`shrinkGraph G U` and `shrinkGraph G Uᶜ` along a tight odd cut `U` into a convex combination
of perfect matchings of `G`! -/
private lemma combine_shrunk_PM_conv {G : SimpleGraph V} {U : Finset V} {x : Sym2 V → ℝ}
    (hx_nn : ∀ e : Sym2 V, 0 ≤ x e)
    (hx_supp : ∀ e : Sym2 V, e ∉ G.edgeFinset → x e = 0)
    (h1 : IsConvCombOfPM (shrinkGraph G U) (shrinkVec U x))
    (h2 : IsConvCombOfPM (shrinkGraph G Uᶜ) (shrinkVec Uᶜ x)) :
    IsConvCombOfPM G x := by
  obtain ⟨L₁, hL₁, hsum₁, hval₁⟩ := h1
  obtain ⟨L₂, hL₂, hsum₂, hval₂⟩ := h2
  -- For any `M₁` PM of `shrinkGraph G U`, extract the unique neighbor `u : {v // v ∉ U}` matched to `inr ()`.
  have hex_u₁ : ∀ M₁, IsPerfectMatching (shrinkGraph G U) M₁ →
      ∃ u : {v : V // v ∉ U}, s(Sum.inl u, Sum.inr ()) ∈ M₁ ∧
        ∀ f ∈ M₁, Sum.inr () ∈ f → f = s(Sum.inl u, Sum.inr ()) := fun M₁ hM₁ => by
    obtain ⟨f, hfM, hrin⟩ := hM₁.2 (Sum.inr ())
    induction f using Sym2.ind with | h a b =>
    have hadj := mem_edgeFinset_adj.mp (hM₁.1.1 hfM)
    rcases Sym2.mem_iff.mp hrin with rfl | rfl
    · cases b with
      | inr _ => exact False.elim hadj
      | inl u =>
        exact ⟨u, by rwa [Sym2.eq_swap], fun g hg hgr => by
          rw [hM₁.1.edge_unique hg hfM hgr (Sym2.mem_mk_left _ _), Sym2.eq_swap]⟩
    · cases a with
      | inr _ => exact False.elim hadj
      | inl u =>
        exact ⟨u, hfM, fun g hg hgr => hM₁.1.edge_unique hg hfM hgr (Sym2.mem_mk_right _ _)⟩
  have hex_w₂ : ∀ M₂, IsPerfectMatching (shrinkGraph G Uᶜ) M₂ →
      ∃ w : {v : V // v ∉ Uᶜ}, s(Sum.inl w, Sum.inr ()) ∈ M₂ ∧
        ∀ f ∈ M₂, Sum.inr () ∈ f → f = s(Sum.inl w, Sum.inr ()) := fun M₂ hM₂ => by
    obtain ⟨f, hfM, hrin⟩ := hM₂.2 (Sum.inr ())
    induction f using Sym2.ind with | h a b =>
    have hadj := mem_edgeFinset_adj.mp (hM₂.1.1 hfM)
    rcases Sym2.mem_iff.mp hrin with rfl | rfl
    · cases b with
      | inr _ => exact False.elim hadj
      | inl w =>
        exact ⟨w, by rwa [Sym2.eq_swap], fun g hg hgr => by
          rw [hM₂.1.edge_unique hg hfM hgr (Sym2.mem_mk_left _ _), Sym2.eq_swap]⟩
    · cases a with
      | inr _ => exact False.elim hadj
      | inl w =>
        exact ⟨w, hfM, fun g hg hgr => hM₂.1.edge_unique hg hfM hgr (Sym2.mem_mk_right _ _)⟩
  -- For each edge `e = s(u, w)` in `cutEdges G U`, build proportional buckets from `L₁` and `L₂`!
  let lift₁ : Finset (Sym2 ({v : V // v ∉ U} ⊕ Unit)) → Finset (Sym2 V) :=
    fun M₁ => G.edgeFinset.filter (fun f =>
      ∃ (u v : {a : V // a ∉ U}), f = s(u.1, v.1) ∧ s(Sum.inl u, Sum.inl v) ∈ M₁)
  let lift₂ : Finset (Sym2 ({v : V // v ∉ Uᶜ} ⊕ Unit)) → Finset (Sym2 V) :=
    fun M₂ => G.edgeFinset.filter (fun f =>
      ∃ (w₁ w₂ : {a : V // a ∉ Uᶜ}), f = s(w₁.1, w₂.1) ∧ s(Sum.inl w₁, Sum.inl w₂) ∈ M₂)
  -- For each cut edge `e ∈ cutEdges G U`, extract canonical `(u_e ∈ Uᶜ, w_e ∈ U)`.
  let uOf : Sym2 V → V := fun e =>
    if h : ∃ u ∈ Uᶜ, ∃ w ∈ U, e = s(u, w) then Classical.choose h else e.out.1
  let wOf : Sym2 V → V := fun e =>
    if h : ∃ u ∈ Uᶜ, ∃ w ∈ U, e = s(u, w) then Classical.choose (Classical.choose_spec h).2 else e.out.2
  have huw_spec : ∀ e ∈ cutEdges G U,
      uOf e ∉ U ∧ wOf e ∈ U ∧ e = s(uOf e, wOf e) := fun e he => by
    obtain ⟨_, a, haU, b, hbU, rfl⟩ := mem_cutEdges.mp he
    have hex : ∃ u ∈ Uᶜ, ∃ w ∈ U, s(a, b) = s(u, w) :=
      ⟨b, Finset.mem_compl.mpr hbU, a, haU, Sym2.eq_swap⟩
    simp only [uOf, wOf, hex, ↓reduceDIte]
    have h1 := Classical.choose_spec hex
    have h2 := Classical.choose_spec h1.2
    exact ⟨Finset.mem_compl.mp h1.1, h2.1, h2.2⟩
  let bucket₁ : Sym2 V → List (ℝ × Finset (Sym2 ({v : V // v ∉ U} ⊕ Unit))) := fun e =>
    if h : e ∈ cutEdges G U then
      let hu := (huw_spec e h).1
      let denom := shrinkVec U x s(Sum.inl ⟨uOf e, hu⟩, Sum.inr ())
      if denom = 0 then []
      else L₁.filterMap fun p =>
        if s(Sum.inl ⟨uOf e, hu⟩, Sum.inr ()) ∈ p.2 then some (p.1 * (x e / denom), p.2) else none
    else []
  let bucket₂ : Sym2 V → List (ℝ × Finset (Sym2 ({v : V // v ∉ Uᶜ} ⊕ Unit))) := fun e =>
    if h : e ∈ cutEdges G U then
      let hw : wOf e ∉ Uᶜ := by simp [(huw_spec e h).2.1]
      let denom := shrinkVec Uᶜ x s(Sum.inl ⟨wOf e, hw⟩, Sum.inr ())
      if denom = 0 then []
      else L₂.filterMap fun q =>
        if s(Sum.inl ⟨wOf e, hw⟩, Sum.inr ()) ∈ q.2 then some (q.1 * (x e / denom), q.2) else none
    else []
  have hbuck₁_nn : ∀ e, ∀ p ∈ bucket₁ e, ∃ h : e ∈ cutEdges G U,
      0 ≤ p.1 ∧ IsPerfectMatching (shrinkGraph G U) p.2 ∧
      s(Sum.inl ⟨uOf e, (huw_spec e h).1⟩, Sum.inr ()) ∈ p.2 := by
    intro e p hp
    by_cases h : e ∈ cutEdges G U
    · dsimp only [bucket₁] at hp; simp only [h, ↓reduceDIte] at hp
      by_cases hd : shrinkVec U x s(Sum.inl ⟨uOf e, (huw_spec e h).1⟩, Sum.inr ()) = 0
      · simp [hd] at hp
      · simp only [hd, ↓reduceIte, List.mem_filterMap] at hp
        obtain ⟨q, hq, hsome⟩ := hp
        split_ifs at hsome with hm
        · injection hsome with heq; subst heq
          have hd_nn : 0 ≤ shrinkVec U x s(Sum.inl ⟨uOf e, (huw_spec e h).1⟩, Sum.inr ()) :=
            Finset.sum_nonneg fun w _ => hx_nn _
          exact ⟨h, mul_nonneg (hL₁ q hq).1 (div_nonneg (hx_nn e) hd_nn), (hL₁ q hq).2, hm⟩
    · simp [bucket₁, h] at hp
  have hbuck₂_nn : ∀ e, ∀ q ∈ bucket₂ e, ∃ h : e ∈ cutEdges G U,
      0 ≤ q.1 ∧ IsPerfectMatching (shrinkGraph G Uᶜ) q.2 ∧
      s(Sum.inl ⟨wOf e, by simp [(huw_spec e h).2.1]⟩, Sum.inr ()) ∈ q.2 := by
    intro e q hq
    by_cases h : e ∈ cutEdges G U
    · dsimp only [bucket₂] at hq; simp only [h, ↓reduceDIte] at hq
      have hw : wOf e ∉ Uᶜ := by simp [(huw_spec e h).2.1]
      by_cases hd : shrinkVec Uᶜ x s(Sum.inl ⟨wOf e, hw⟩, Sum.inr ()) = 0
      · simp [hd] at hq
      · simp only [hd, ↓reduceIte, List.mem_filterMap] at hq
        obtain ⟨p, hp, hsome⟩ := hq
        split_ifs at hsome with hm
        · injection hsome with heq; subst heq
          have hd_nn : 0 ≤ shrinkVec Uᶜ x s(Sum.inl ⟨wOf e, hw⟩, Sum.inr ()) :=
            Finset.sum_nonneg fun w _ => hx_nn _
          exact ⟨h, mul_nonneg (hL₂ p hp).1 (div_nonneg (hx_nn e) hd_nn), (hL₂ p hp).2, hm⟩
    · simp [bucket₂, h] at hq
  have hbuck₁_mass : ∀ e ∈ cutEdges G U, ((bucket₁ e).map Prod.fst).sum = x e := fun e h => by
    have hu := (huw_spec e h).1
    have hwU := (huw_spec e h).2.1
    have he_eq := (huw_spec e h).2.2
    dsimp only [bucket₁]; simp only [h, ↓reduceDIte]
    by_cases hd : shrinkVec U x s(Sum.inl ⟨uOf e, hu⟩, Sum.inr ()) = 0
    · simp only [hd, ↓reduceIte, List.map_nil, List.sum_nil]
      have hsum0 : ∑ w ∈ U, x s(uOf e, w) = 0 := hd
      have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hx_nn _).mp hsum0 (wOf e) hwU
      rw [he_eq]; exact this.symm
    · simp only [hd, ↓reduceIte]
      set denom := shrinkVec U x s(Sum.inl ⟨uOf e, hu⟩, Sum.inr ())
      have := list_sum_filterMap L₁ (fun M => s(Sum.inl ⟨uOf e, hu⟩, Sum.inr ()) ∈ M) (x e / denom) (fun _ => 1)
      have hv := hval₁ s(Sum.inl ⟨uOf e, hu⟩, Sum.inr ())
      have hsimp : ((L₁.filterMap fun p => if s(Sum.inl ⟨uOf e, hu⟩, Sum.inr ()) ∈ p.2
          then some (p.1 * (x e / denom), p.2) else none).map Prod.fst).sum =
          (x e / denom) * denom := by
        have h1 : ((L₁.filterMap fun p => if s(Sum.inl ⟨uOf e, hu⟩, Sum.inr ()) ∈ p.2
            then some (p.1 * (x e / denom), p.2) else none).map Prod.fst).sum =
            (x e / denom) * (L₁.map (fun p => p.1 * matchingIndicator p.2 s(Sum.inl ⟨uOf e, hu⟩, Sum.inr ()))).sum := by
          simpa [matchingIndicator, mul_one] using this
        rw [h1, hv]
      rw [hsimp, div_mul_cancel₀ _ hd]
  have hbuck₂_mass : ∀ e ∈ cutEdges G U, ((bucket₂ e).map Prod.fst).sum = x e := fun e h => by
    have hu := (huw_spec e h).1
    have hwU := (huw_spec e h).2.1
    have hw : wOf e ∉ Uᶜ := by simp [hwU]
    have he_eq := (huw_spec e h).2.2
    dsimp only [bucket₂]; simp only [h, ↓reduceDIte]
    by_cases hd : shrinkVec Uᶜ x s(Sum.inl ⟨wOf e, hw⟩, Sum.inr ()) = 0
    · simp only [hd, ↓reduceIte, List.map_nil, List.sum_nil]
      have hsum0 : ∑ w ∈ Uᶜ, x s(wOf e, w) = 0 := hd
      have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hx_nn _).mp hsum0 (uOf e) (Finset.mem_compl.mpr hu)
      rw [he_eq, Sym2.eq_swap]; exact this.symm
    · simp only [hd, ↓reduceIte]
      set denom := shrinkVec Uᶜ x s(Sum.inl ⟨wOf e, hw⟩, Sum.inr ())
      have := list_sum_filterMap L₂ (fun M => s(Sum.inl ⟨wOf e, hw⟩, Sum.inr ()) ∈ M) (x e / denom) (fun _ => 1)
      have hv := hval₂ s(Sum.inl ⟨wOf e, hw⟩, Sum.inr ())
      have hsimp : ((L₂.filterMap fun q => if s(Sum.inl ⟨wOf e, hw⟩, Sum.inr ()) ∈ q.2
          then some (q.1 * (x e / denom), q.2) else none).map Prod.fst).sum =
          (x e / denom) * denom := by
        have h1 : ((L₂.filterMap fun q => if s(Sum.inl ⟨wOf e, hw⟩, Sum.inr ()) ∈ q.2
            then some (q.1 * (x e / denom), q.2) else none).map Prod.fst).sum =
            (x e / denom) * (L₂.map (fun p => p.1 * matchingIndicator p.2 s(Sum.inl ⟨wOf e, hw⟩, Sum.inr ()))).sum := by
          simpa [matchingIndicator, mul_one] using this
        rw [h1, hv]
      rw [hsimp, div_mul_cancel₀ _ hd]
  -- Pair each cut edge's buckets greedily!
  have hpair_e : ∀ e ∈ cutEdges G U,
      ∃ Le : List (ℝ × Finset (Sym2 V)),
        (∀ p ∈ Le, 0 ≤ p.1 ∧ IsPerfectMatching G p.2) ∧
        (Le.map Prod.fst).sum = x e ∧
        (∀ f : Sym2 V,
          (Le.map (fun p => p.1 * matchingIndicator p.2 f)).sum =
            (if f = e then x e else 0) +
            ((bucket₁ e).map (fun p => p.1 * matchingIndicator (lift₁ p.2) f)).sum +
            ((bucket₂ e).map (fun q => q.1 * matchingIndicator (lift₂ q.2) f)).sum) := by
    intro e he
    obtain ⟨LP, hLP, hm1, hm2⟩ := greedy_pair_lists (bucket₁ e) (bucket₂ e)
      (fun p hp => (hbuck₁_nn e p hp).choose_spec.1) (fun q hq => (hbuck₂_nn e q hq).choose_spec.1)
      ((hbuck₁_mass e he).trans (hbuck₂_mass e he).symm)
    let combine : Finset (Sym2 ({v : V // v ∉ U} ⊕ Unit)) × Finset (Sym2 ({v : V // v ∉ Uᶜ} ⊕ Unit)) → Finset (Sym2 V) :=
      fun ⟨M₁, M₂⟩ => insert e (lift₁ M₁ ∪ lift₂ M₂)
    have hPM_of : ∀ M₁ M₂, IsPerfectMatching (shrinkGraph G U) M₁ → IsPerfectMatching (shrinkGraph G Uᶜ) M₂ →
        s(Sum.inl ⟨uOf e, (huw_spec e he).1⟩, Sum.inr ()) ∈ M₁ →
        s(Sum.inl ⟨wOf e, by simp [(huw_spec e he).2.1]⟩, Sum.inr ()) ∈ M₂ →
        IsPerfectMatching G (combine (M₁, M₂)) := by
      intro M₁ M₂ hM₁ hM₂ hmem1 hmem2
      have ⟨hu, hw, he_eq⟩ := huw_spec e he
      have hw' : wOf e ∉ Uᶜ := by simp [hw]
      have ⟨_, _, huniq1⟩ := hex_u₁ M₁ hM₁
      have ⟨_, _, huniq2⟩ := hex_w₂ M₂ hM₂
      have hdisj_e1 : ∀ f ∈ lift₁ M₁, uOf e ∉ f := fun f hf huf => by
        obtain ⟨_, a, b, rfl, hab⟩ := Finset.mem_filter.mp hf
        rcases Sym2.mem_iff.mp huf with h1 | h2
        · have heq := hM₁.1.edge_unique hab hmem1
            (by rw [show a = ⟨uOf e, hu⟩ from Subtype.ext h1.symm]; exact Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
          rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨hb, _⟩ <;> cases hb
        · have heq := hM₁.1.edge_unique hab hmem1
            (by rw [show b = ⟨uOf e, hu⟩ from Subtype.ext h2.symm]; exact Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
          rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨hb, _⟩ <;> cases hb
      have hdisj_e2 : ∀ f ∈ lift₂ M₂, wOf e ∉ f := fun f hf hwf => by
        obtain ⟨_, a, b, rfl, hab⟩ := Finset.mem_filter.mp hf
        rcases Sym2.mem_iff.mp hwf with h1 | h2
        · have heq := hM₂.1.edge_unique hab hmem2
            (by rw [show a = ⟨wOf e, hw'⟩ from Subtype.ext h1.symm]; exact Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
          rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨hb, _⟩ <;> cases hb
        · have heq := hM₂.1.edge_unique hab hmem2
            (by rw [show b = ⟨wOf e, hw'⟩ from Subtype.ext h2.symm]; exact Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
          rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨hb, _⟩ <;> cases hb
      have hdisj_12 : ∀ f₁ ∈ lift₁ M₁, ∀ f₂ ∈ lift₂ M₂, ∀ v : V, v ∈ f₁ → v ∉ f₂ := by
        intro f₁ hf1 f₂ hf2 v hv1 hv2
        obtain ⟨_, a₁, b₁, rfl, _⟩ := Finset.mem_filter.mp hf1
        obtain ⟨_, a₂, b₂, rfl, _⟩ := Finset.mem_filter.mp hf2
        have hv_nU : v ∉ U := by rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> [exact a₁.2; exact b₁.2]
        have hv_U : v ∈ U := by rcases Sym2.mem_iff.mp hv2 with rfl | rfl <;> [exact not_not.mp (by simpa using a₂.2); exact not_not.mp (by simpa using b₂.2)]
        exact hv_nU hv_U
      have hl1_m : IsMatching G (lift₁ M₁) := by
        refine ⟨fun _ hf => (Finset.mem_filter.mp hf).1, fun v => Finset.card_le_one.mpr fun f₁ hf1 f₂ hf2 => ?_⟩
        obtain ⟨h1, hv1⟩ := Finset.mem_filter.mp hf1
        obtain ⟨h2, hv2⟩ := Finset.mem_filter.mp hf2
        obtain ⟨_, a₁, b₁, rfl, hab1⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, a₂, b₂, rfl, hab2⟩ := Finset.mem_filter.mp h2
        have hv_nU : v ∉ U := by rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> [exact a₁.2; exact b₁.2]
        have heq := hM₁.1.edge_unique hab1 hab2
          (by rcases Sym2.mem_iff.mp hv1 with h | h
              · rw [show a₁ = ⟨v, hv_nU⟩ from Subtype.ext h.symm]; exact Sym2.mem_mk_left _ _
              · rw [show b₁ = ⟨v, hv_nU⟩ from Subtype.ext h.symm]; exact Sym2.mem_mk_right _ _)
          (by rcases Sym2.mem_iff.mp hv2 with h | h
              · rw [show a₂ = ⟨v, hv_nU⟩ from Subtype.ext h.symm]; exact Sym2.mem_mk_left _ _
              · rw [show b₂ = ⟨v, hv_nU⟩ from Subtype.ext h.symm]; exact Sym2.mem_mk_right _ _)
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [congrArg (fun t : {z : V // z ∉ U} => t.1) (Sum.inl.inj ha), congrArg (fun t : {z : V // z ∉ U} => t.1) (Sum.inl.inj hb)]
        · rw [congrArg (fun t : {z : V // z ∉ U} => t.1) (Sum.inl.inj ha), congrArg (fun t : {z : V // z ∉ U} => t.1) (Sum.inl.inj hb), Sym2.eq_swap]
      have hl2_m : IsMatching G (lift₂ M₂) := by
        refine ⟨fun _ hf => (Finset.mem_filter.mp hf).1, fun v => Finset.card_le_one.mpr fun f₁ hf1 f₂ hf2 => ?_⟩
        obtain ⟨h1, hv1⟩ := Finset.mem_filter.mp hf1
        obtain ⟨h2, hv2⟩ := Finset.mem_filter.mp hf2
        obtain ⟨_, a₁, b₁, rfl, hab1⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, a₂, b₂, rfl, hab2⟩ := Finset.mem_filter.mp h2
        have hv_nU : v ∉ Uᶜ := by rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> [exact a₁.2; exact b₁.2]
        have heq := hM₂.1.edge_unique hab1 hab2
          (by rcases Sym2.mem_iff.mp hv1 with h | h
              · rw [show a₁ = ⟨v, hv_nU⟩ from Subtype.ext h.symm]; exact Sym2.mem_mk_left _ _
              · rw [show b₁ = ⟨v, hv_nU⟩ from Subtype.ext h.symm]; exact Sym2.mem_mk_right _ _)
          (by rcases Sym2.mem_iff.mp hv2 with h | h
              · rw [show a₂ = ⟨v, hv_nU⟩ from Subtype.ext h.symm]; exact Sym2.mem_mk_left _ _
              · rw [show b₂ = ⟨v, hv_nU⟩ from Subtype.ext h.symm]; exact Sym2.mem_mk_right _ _)
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [congrArg (fun t : {z : V // z ∉ Uᶜ} => t.1) (Sum.inl.inj ha), congrArg (fun t : {z : V // z ∉ Uᶜ} => t.1) (Sum.inl.inj hb)]
        · rw [congrArg (fun t : {z : V // z ∉ Uᶜ} => t.1) (Sum.inl.inj ha), congrArg (fun t : {z : V // z ∉ Uᶜ} => t.1) (Sum.inl.inj hb), Sym2.eq_swap]
      have hl12_m : IsMatching G (lift₁ M₁ ∪ lift₂ M₂) := by
        refine ⟨Finset.union_subset hl1_m.1 hl2_m.1, fun v => Finset.card_le_one.mpr fun f₁ hf1 f₂ hf2 => ?_⟩
        obtain ⟨h1, hv1⟩ := Finset.mem_filter.mp hf1
        obtain ⟨h2, hv2⟩ := Finset.mem_filter.mp hf2
        rcases Finset.mem_union.mp h1 with h11 | h12 <;> rcases Finset.mem_union.mp h2 with h21 | h22
        · exact hl1_m.edge_unique h11 h21 hv1 hv2
        · exact False.elim (hdisj_12 f₁ h11 f₂ h22 v hv1 hv2)
        · exact False.elim (hdisj_12 f₂ h21 f₁ h12 v hv2 hv1)
        · exact hl2_m.edge_unique h12 h22 hv1 hv2
      have hunc_u : ¬IsCovered (lift₁ M₁ ∪ lift₂ M₂) (uOf e) := fun ⟨f, hf, huf⟩ => by
        rcases Finset.mem_union.mp hf with h1 | h2
        · exact hdisj_e1 f h1 huf
        · obtain ⟨_, a, b, rfl, _⟩ := Finset.mem_filter.mp h2
          rcases Sym2.mem_iff.mp huf with h | h
          · exact a.2 (Finset.mem_compl.mpr (h ▸ hu))
          · exact b.2 (Finset.mem_compl.mpr (h ▸ hu))
      have hunc_w : ¬IsCovered (lift₁ M₁ ∪ lift₂ M₂) (wOf e) := fun ⟨f, hf, hwf⟩ => by
        rcases Finset.mem_union.mp hf with h1 | h2
        · obtain ⟨_, a, b, rfl, _⟩ := Finset.mem_filter.mp h1
          rcases Sym2.mem_iff.mp hwf with h | h <;> [exact a.2 (h ▸ hw); exact b.2 (h ▸ hw)]
        · exact hdisj_e2 f h2 hwf
      have hm_all : IsMatching G (combine (M₁, M₂)) := by
        dsimp only [combine]; rw [he_eq]
        exact hl12_m.insert_edge (mem_edgeFinset_adj.mp (he_eq ▸ (mem_cutEdges.mp he).1)) hunc_u hunc_w
      refine ⟨hm_all, fun v => ?_⟩
      by_cases hve : v = uOf e ∨ v = wOf e
      · exact ⟨e, Finset.mem_insert_self _ _, by rw [he_eq, Sym2.mem_iff]; exact hve⟩
      · push Not at hve
        by_cases hvU : v ∈ U
        · have hv' : v ∉ Uᶜ := by simp [hvU]
          obtain ⟨f, hf, hvf⟩ := hM₂.2 (Sum.inl ⟨v, hv'⟩)
          induction f using Sym2.ind with | h a b =>
          have hadj := mem_edgeFinset_adj.mp (hM₂.1.1 hf)
          have hno_r : Sum.inr () ∉ s(a, b) := fun hr => by
            have := (huniq2 s(a, b) hf hr).trans (huniq2 _ hmem2 (Sym2.mem_mk_right _ _)).symm
            have heq_v : (Sum.inl ⟨v, hv'⟩ : {z : V // z ∉ Uᶜ} ⊕ Unit) = Sum.inl ⟨wOf e, hw'⟩ := by
              rw [this] at hvf; rcases Sym2.mem_iff.mp hvf with h | h
              · exact h
              · cases h
            exact hve.2 (congrArg (fun t : {z : V // z ∉ Uᶜ} => t.1) (Sum.inl.inj heq_v))
          cases a with
          | inr _ => exact False.elim (hno_r (Sym2.mem_mk_left _ _))
          | inl a' => cases b with
            | inr _ => exact False.elim (hno_r (Sym2.mem_mk_right _ _))
            | inl b' =>
              have hfl : s(a'.1, b'.1) ∈ lift₂ M₂ := Finset.mem_filter.mpr
                ⟨mem_edgeFinset_adj.mpr hadj, a', b', rfl, hf⟩
              exact ⟨s(a'.1, b'.1), Finset.mem_insert_of_mem (Finset.mem_union_right _ hfl), by
                rcases Sym2.mem_iff.mp hvf with h | h
                · have hv_eq : v = a'.1 := congrArg (fun t : {z : V // z ∉ Uᶜ} => t.1) (Sum.inl.inj h)
                  rw [hv_eq]; exact Sym2.mem_mk_left _ _
                · have hv_eq : v = b'.1 := congrArg (fun t : {z : V // z ∉ Uᶜ} => t.1) (Sum.inl.inj h)
                  rw [hv_eq]; exact Sym2.mem_mk_right _ _⟩
        · obtain ⟨f, hf, hvf⟩ := hM₁.2 (Sum.inl ⟨v, hvU⟩)
          induction f using Sym2.ind with | h a b =>
          have hadj := mem_edgeFinset_adj.mp (hM₁.1.1 hf)
          have hno_r : Sum.inr () ∉ s(a, b) := fun hr => by
            have := (huniq1 s(a, b) hf hr).trans (huniq1 _ hmem1 (Sym2.mem_mk_right _ _)).symm
            have heq_v : (Sum.inl ⟨v, hvU⟩ : {z : V // z ∉ U} ⊕ Unit) = Sum.inl ⟨uOf e, hu⟩ := by
              rw [this] at hvf; rcases Sym2.mem_iff.mp hvf with h | h
              · exact h
              · cases h
            exact hve.1 (congrArg (fun t : {z : V // z ∉ U} => t.1) (Sum.inl.inj heq_v))
          cases a with
          | inr _ => exact False.elim (hno_r (Sym2.mem_mk_left _ _))
          | inl a' => cases b with
            | inr _ => exact False.elim (hno_r (Sym2.mem_mk_right _ _))
            | inl b' =>
              have hfl : s(a'.1, b'.1) ∈ lift₁ M₁ := Finset.mem_filter.mpr
                ⟨mem_edgeFinset_adj.mpr hadj, a', b', rfl, hf⟩
              exact ⟨s(a'.1, b'.1), Finset.mem_insert_of_mem (Finset.mem_union_left _ hfl), by
                rcases Sym2.mem_iff.mp hvf with h | h
                · have hv_eq : v = a'.1 := congrArg (fun t : {z : V // z ∉ U} => t.1) (Sum.inl.inj h)
                  rw [hv_eq]; exact Sym2.mem_mk_left _ _
                · have hv_eq : v = b'.1 := congrArg (fun t : {z : V // z ∉ U} => t.1) (Sum.inl.inj h)
                  rw [hv_eq]; exact Sym2.mem_mk_right _ _⟩
    refine ⟨LP.map (fun t => (t.1, combine t.2)), ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hnn, ⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩ := hLP t ht
      have h1' := (hbuck₁_nn e a ha).choose_spec; have h2' := (hbuck₂_nn e b hb).choose_spec
      exact ⟨hnn, hPM_of t.2.1 t.2.2 (hae ▸ h1'.2.1) (hbe ▸ h2'.2.1) (hae ▸ h1'.2.2) (hbe ▸ h2'.2.2)⟩
    · rw [List.map_map]
      have h1' := hm1 (fun _ => 1)
      have h1'' : (LP.map (Prod.fst ∘ fun t => (t.1, combine t.2))).sum = ((bucket₁ e).map Prod.fst).sum := by
        simpa [Function.comp_def] using h1'
      rw [h1'', hbuck₁_mass e he]
    · intro f
      rw [List.map_map]
      have hsplit_ind : ∀ t ∈ LP,
          matchingIndicator (combine t.2) f =
            (if f = e then (1 : ℝ) else 0) +
            matchingIndicator (lift₁ t.2.1) f +
            matchingIndicator (lift₂ t.2.2) f := fun t ht => by
        obtain ⟨_, ⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩ := hLP t ht
        have ⟨hu, hw, he_eq⟩ := huw_spec e he
        dsimp only [combine, matchingIndicator]
        by_cases hfe : f = e
        · subst hfe
          have hn1 : f ∉ lift₁ t.2.1 := fun hf => by
            obtain ⟨_, a', b', heq', _⟩ := Finset.mem_filter.mp hf
            rw [he_eq] at heq'; rcases Sym2.eq_iff.mp heq' with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact b'.2 (h2 ▸ hw)
            · exact a'.2 (h2 ▸ hw)
          have hn2 : f ∉ lift₂ t.2.2 := fun hf => by
            obtain ⟨_, a', b', heq', _⟩ := Finset.mem_filter.mp hf
            rw [he_eq] at heq'; rcases Sym2.eq_iff.mp heq' with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact a'.2 (Finset.mem_compl.mpr (h1 ▸ hu))
            · exact b'.2 (Finset.mem_compl.mpr (h1 ▸ hu))
          simp [hn1, hn2]
        · have hdisj : ¬(f ∈ lift₁ t.2.1 ∧ f ∈ lift₂ t.2.2) := fun ⟨hf1, hf2⟩ => by
            obtain ⟨_, a₁, _, rfl, _⟩ := Finset.mem_filter.mp hf1
            obtain ⟨_, a₂, b₂, heq', _⟩ := Finset.mem_filter.mp hf2
            rcases Sym2.eq_iff.mp heq' with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact a₁.2 (not_not.mp (by simpa [h1] using a₂.2))
            · exact a₁.2 (not_not.mp (by simpa [h1] using b₂.2))
          by_cases h1 : f ∈ lift₁ t.2.1 <;> by_cases h2 : f ∈ lift₂ t.2.2
          · exact False.elim (hdisj ⟨h1, h2⟩)
          · simp [hfe, h1, h2]
          · simp [hfe, h1, h2]
          · simp [hfe, h1, h2]
      have hmap_eq : (LP.map (((fun p => p.1 * matchingIndicator p.2 f) ∘ fun t => (t.1, combine t.2)))).sum =
          (LP.map (fun t => t.1 * (if f = e then (1 : ℝ) else 0))).sum +
          (LP.map (fun t => t.1 * matchingIndicator (lift₁ t.2.1) f)).sum +
          (LP.map (fun t => t.1 * matchingIndicator (lift₂ t.2.2) f)).sum := by
        have hlin : ∀ (L : List (ℝ × Finset (Sym2 ({v : V // v ∉ U} ⊕ Unit)) × Finset (Sym2 ({v : V // v ∉ Uᶜ} ⊕ Unit)))),
            (∀ t ∈ L, matchingIndicator (combine t.2) f =
              (if f = e then (1 : ℝ) else 0) + matchingIndicator (lift₁ t.2.1) f + matchingIndicator (lift₂ t.2.2) f) →
            (L.map ((fun p => p.1 * matchingIndicator p.2 f) ∘ fun t => (t.1, combine t.2))).sum =
              (L.map (fun t => t.1 * (if f = e then (1 : ℝ) else 0))).sum +
              (L.map (fun t => t.1 * matchingIndicator (lift₁ t.2.1) f)).sum +
              (L.map (fun t => t.1 * matchingIndicator (lift₂ t.2.2) f)).sum := by
          intro L; induction L with
          | nil => intro _; simp
          | cons t ts ih =>
            intro hall; simp only [List.map_cons, List.sum_cons, Function.comp_apply,
              hall t (by simp), ih (fun t' h => hall t' (List.mem_cons_of_mem _ h))]; ring
        exact hlin LP hsplit_ind
      rw [hmap_eq, hm1 (fun _ => if f = e then 1 else 0), hm1 (fun M₁ => matchingIndicator (lift₁ M₁) f),
          hm2 (fun M₂ => matchingIndicator (lift₂ M₂) f)]
      have hconst : ((bucket₁ e).map (fun p => p.1 * if f = e then (1 : ℝ) else 0)).sum =
          if f = e then x e else 0 := by
        by_cases hfe : f = e
        · simp [hfe, hbuck₁_mass e he]
        · simp [hfe]
      rw [hconst]
  choose Le hLe_pm hLe_mass hLe_val using hpair_e
  let Lall : List (ℝ × Finset (Sym2 V)) := (cutEdges G U).toList.flatMap (fun e => if h : e ∈ cutEdges G U then Le e h else [])
  have hsum_flat_eq : ∀ (s : Finset (Sym2 V)) (F : Sym2 V → List (ℝ × Finset (Sym2 V))) (g : ℝ × Finset (Sym2 V) → ℝ),
      ((s.toList.flatMap F).map g).sum = ∑ a ∈ s, ((F a).map g).sum := by
    intro s F g
    have haux : ∀ (l : List (Sym2 V)), ((l.flatMap F).map g).sum = (l.map (fun a => ((F a).map g).sum)).sum := fun l => by
      induction l with | nil => simp | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    rw [haux]
    have hnd_eq : ∀ (l : List (Sym2 V)), l.Nodup →
        (l.map (fun a => ((F a).map g).sum)).sum = ∑ a ∈ l.toFinset, ((F a).map g).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        have hna : a ∉ as.toFinset := by simpa using hnd.1
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hna, ih hnd.2]
    simp [hnd_eq s.toList s.nodup_toList]
  refine ⟨Lall, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨e, heL, hpe⟩ := List.mem_flatMap.mp hp
    have he : e ∈ cutEdges G U := Finset.mem_toList.mp heL
    simp only [he, ↓reduceDIte] at hpe
    exact hLe_pm e he p hpe
  · rw [hsum_flat_eq]
    calc ∑ e ∈ cutEdges G U, ((if h : e ∈ cutEdges G U then Le e h else []).map Prod.fst).sum
        = ∑ e ∈ cutEdges G U, x e := Finset.sum_congr rfl fun e he => by simp only [he, ↓reduceDIte]; exact hLe_mass e he
      _ = 1 := by
        -- Equal to `∑_e ∈ cutEdges (shrinkGraph G U) {inr ()}, shrinkVec U x e = 1`!
        have h1' := shrinkVec_cut_sum U x hx_supp {Sum.inr ()}
        have heq_U : (({Sum.inr ()} : Finset ({v : V // v ∉ U} ⊕ Unit)).biUnion
            fun z => match z with | Sum.inl u => {u.1} | Sum.inr _ => U) = U := by simp
        rw [heq_U] at h1'; rw [← h1']
        have hstar : ∑ e ∈ cutEdges (shrinkGraph G U) {Sum.inr ()}, shrinkVec U x e =
            ∑ e ∈ incidentEdges (shrinkGraph G U) (Sum.inr ()), shrinkVec U x e := by
          congr 1; ext e; simp only [mem_cutEdges, Finset.mem_singleton, mem_incidentEdges]
          constructor
          · rintro ⟨he, a, rfl, _, _, rfl⟩; exact ⟨he, Sym2.mem_mk_left _ _⟩
          · rintro ⟨he, hm⟩; induction e using Sym2.ind with | h a b =>
            have hadj := mem_edgeFinset_adj.mp he
            rcases Sym2.mem_iff.mp hm with rfl | rfl
            · exact ⟨he, Sum.inr (), rfl, b, fun h => by subst h; exact hadj, rfl⟩
            · exact ⟨he, Sum.inr (), rfl, a, fun h => by subst h; exact hadj, Sym2.eq_swap⟩
        rw [hstar]
        calc ∑ e ∈ incidentEdges (shrinkGraph G U) (Sum.inr ()), shrinkVec U x e
            = ∑ e ∈ incidentEdges (shrinkGraph G U) (Sum.inr ()),
                (L₁.map (fun p => p.1 * matchingIndicator p.2 e)).sum :=
                Finset.sum_congr rfl fun e _ => (hval₁ e).symm
          _ = (L₁.map (fun p => p.1 * ∑ e ∈ incidentEdges (shrinkGraph G U) (Sum.inr ()), matchingIndicator p.2 e)).sum := by
                have hgen : ∀ L : List (ℝ × Finset (Sym2 ({v : V // v ∉ U} ⊕ Unit))),
                    ∑ e ∈ incidentEdges (shrinkGraph G U) (Sum.inr ()),
                      (L.map (fun p => p.1 * matchingIndicator p.2 e)).sum =
                    (L.map (fun p => p.1 * ∑ e ∈ incidentEdges (shrinkGraph G U) (Sum.inr ()), matchingIndicator p.2 e)).sum := fun L => by
                  induction L with
                  | nil => simp
                  | cons p ps ih =>
                    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
                exact hgen L₁
          _ = (L₁.map Prod.fst).sum := by
                congr 1; refine List.map_congr_left fun p hp => ?_
                have hPM := (hL₁ p hp).2
                have hsum1 : ∑ e ∈ incidentEdges (shrinkGraph G U) (Sum.inr ()), matchingIndicator p.2 e = 1 := by
                  simp only [matchingIndicator, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
                  have hc : (incidentEdges (shrinkGraph G U) (Sum.inr ()) |>.filter (fun e => e ∈ p.2)).card =
                      (p.2.filter (fun e => Sum.inr () ∈ e)).card := by
                    congr 1; ext e; simp only [Finset.mem_filter, mem_incidentEdges]
                    exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hPM.1.1 h1, h2⟩, h1⟩⟩
                  rw [hc, hPM.1.card_filter_eq_one_of_covered (hPM.2 (Sum.inr ()))]; norm_num
                rw [hsum1, mul_one]
          _ = 1 := hsum₁
  · intro f
    rw [hsum_flat_eq]
    have hsum_step : ∑ e ∈ cutEdges G U, ((if h : e ∈ cutEdges G U then Le e h else []).map (fun p => p.1 * matchingIndicator p.2 f)).sum =
        (∑ e ∈ cutEdges G U, if f = e then x e else 0) +
        (∑ e ∈ cutEdges G U, ((bucket₁ e).map (fun p => p.1 * matchingIndicator (lift₁ p.2) f)).sum) +
        (∑ e ∈ cutEdges G U, ((bucket₂ e).map (fun q => q.1 * matchingIndicator (lift₂ q.2) f)).sum) := by
      have hc : ∑ e ∈ cutEdges G U, ((if h : e ∈ cutEdges G U then Le e h else []).map (fun p => p.1 * matchingIndicator p.2 f)).sum =
          ∑ e ∈ cutEdges G U, ((if f = e then x e else 0) +
            ((bucket₁ e).map (fun p => p.1 * matchingIndicator (lift₁ p.2) f)).sum +
            ((bucket₂ e).map (fun q => q.1 * matchingIndicator (lift₂ q.2) f)).sum) :=
        Finset.sum_congr rfl fun e he => by simp only [he, ↓reduceDIte]; exact hLe_val e he f
      rw [hc, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsum_step]
    by_cases hfG : f ∈ G.edgeFinset
    · by_cases hf_cut : f ∈ cutEdges G U
      · have h1_0 : ∑ e ∈ cutEdges G U, ((bucket₁ e).map (fun p => p.1 * matchingIndicator (lift₁ p.2) f)).sum = 0 :=
          Finset.sum_eq_zero fun e _ => List.sum_eq_zero fun r hr => by
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
            have hnf : f ∉ lift₁ p.2 := fun hmem => by
              obtain ⟨_, a, b, rfl, _⟩ := Finset.mem_filter.mp hmem
              obtain ⟨_, u, hu, w, hw, heq⟩ := mem_cutEdges.mp hf_cut
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact a.2 (h1 ▸ hu)
              · exact b.2 (h2 ▸ hu)
            simp [matchingIndicator, hnf]
        have h2_0 : ∑ e ∈ cutEdges G U, ((bucket₂ e).map (fun q => q.1 * matchingIndicator (lift₂ q.2) f)).sum = 0 :=
          Finset.sum_eq_zero fun e _ => List.sum_eq_zero fun r hr => by
            obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
            have hnf : f ∉ lift₂ q.2 := fun hmem => by
              obtain ⟨_, a, b, rfl, _⟩ := Finset.mem_filter.mp hmem
              obtain ⟨_, u, hu, w, hw, heq⟩ := mem_cutEdges.mp hf_cut
              rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact b.2 (by simp [h2, hw])
              · exact a.2 (by simp [h1, hw])
            simp [matchingIndicator, hnf]
        rw [h1_0, h2_0, add_zero, add_zero, Finset.sum_ite_eq]; simp [hf_cut]
      · induction f using Sym2.ind with | h a b =>
        have h0_cut : ∑ e ∈ cutEdges G U, (if s(a, b) = e then x e else 0) = 0 :=
          Finset.sum_eq_zero fun e he => by simp [show s(a, b) ≠ e from fun h => hf_cut (h ▸ he)]
        rw [h0_cut, zero_add]
        have hsame : (a ∈ U ∧ b ∈ U) ∨ (a ∉ U ∧ b ∉ U) := by
          by_contra hno; push Not at hno
          by_cases haU : a ∈ U
          · exact hf_cut (mem_cutEdges.mpr ⟨hfG, a, haU, b, hno.1 haU, rfl⟩)
          · exact hf_cut (mem_cutEdges.mpr ⟨hfG, b, hno.2 haU, a, haU, Sym2.eq_swap⟩)
        rcases hsame with ⟨haU, hbU⟩ | ⟨haU, hbU⟩
        · have h1_0 : ∑ e ∈ cutEdges G U, ((bucket₁ e).map (fun p => p.1 * matchingIndicator (lift₁ p.2) s(a, b))).sum = 0 :=
            Finset.sum_eq_zero fun e _ => List.sum_eq_zero fun r hr => by
              obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
              have hnf : s(a, b) ∉ lift₁ p.2 := fun hm => by
                obtain ⟨_, a', b', heq, _⟩ := Finset.mem_filter.mp hm
                rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact a'.2 (h1 ▸ haU); exact b'.2 (h1 ▸ haU)]
              simp [matchingIndicator, hnf]
          rw [h1_0, zero_add]
          have ha' : a ∉ Uᶜ := by simp [haU]
          have hb' : b ∉ Uᶜ := by simp [hbU]
          have hlift_iff : ∀ M₂, s(a, b) ∈ lift₂ M₂ ↔ s(Sum.inl ⟨a, ha'⟩, Sum.inl ⟨b, hb'⟩) ∈ M₂ := fun M₂ => by
            simp only [lift₂, Finset.mem_filter, hfG, true_and]
            constructor
            · rintro ⟨w₁, w₂, heq, hm⟩
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rwa [show (⟨a, ha'⟩ : {v // v ∉ Uᶜ}) = w₁ from Subtype.ext h1,
                     show (⟨b, hb'⟩ : {v // v ∉ Uᶜ}) = w₂ from Subtype.ext h2]
              · rw [Sym2.eq_swap] at hm
                rwa [show (⟨a, ha'⟩ : {v // v ∉ Uᶜ}) = w₂ from Subtype.ext h1,
                     show (⟨b, hb'⟩ : {v // v ∉ Uᶜ}) = w₁ from Subtype.ext h2]
            · intro hm; exact ⟨⟨a, ha'⟩, ⟨b, hb'⟩, rfl, hm⟩
          let F_ind : Finset (Sym2 ({v : V // v ∉ Uᶜ} ⊕ Unit)) → ℝ :=
            fun M₂ => matchingIndicator M₂ s(Sum.inl ⟨a, ha'⟩, Sum.inl ⟨b, hb'⟩)
          have hL2_eq : ∑ e ∈ cutEdges G U, ((bucket₂ e).map (fun q => q.1 * matchingIndicator (lift₂ q.2) s(a, b))).sum =
              (L₂.map (fun q => q.1 * F_ind q.2)).sum := by
            let term : {v : V // v ∉ Uᶜ} → ℝ := fun w =>
              (L₂.map (fun q => q.1 * (if s(Sum.inl w, Sum.inr ()) ∈ q.2 then (1 : ℝ) else 0) * F_ind q.2)).sum
            have hpart_e : cutEdges G U = Finset.univ.biUnion fun w : {v : V // v ∉ Uᶜ} =>
                (cutEdges G U).filter (fun e => wOf e = w.1) := by
              ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
              exact ⟨fun he => ⟨⟨wOf e, by simp [(huw_spec e he).2.1]⟩, he, rfl⟩, fun ⟨_, he, _⟩ => he⟩
            have hdisj_e : ((Finset.univ : Finset {v : V // v ∉ Uᶜ}) : Set _).PairwiseDisjoint
                (fun w : {v : V // v ∉ Uᶜ} => (cutEdges G U).filter (fun e => wOf e = w.1)) := by
              intro w₁ _ w₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
              exact hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
            rw [hpart_e, Finset.sum_biUnion hdisj_e]
            have hgrp : ∀ w : {v : V // v ∉ Uᶜ},
                ∑ e ∈ (cutEdges G U).filter (fun e => wOf e = w.1),
                  ((bucket₂ e).map (fun q => q.1 * matchingIndicator (lift₂ q.2) s(a, b))).sum = term w := fun w => by
              by_cases hd : shrinkVec Uᶜ x s(Sum.inl w, Sum.inr ()) = 0
              · have h0_lhs : ∑ e ∈ (cutEdges G U).filter (fun e => wOf e = w.1),
                    ((bucket₂ e).map (fun q => q.1 * matchingIndicator (lift₂ q.2) s(a, b))).sum = 0 :=
                  Finset.sum_eq_zero fun e he => by
                    obtain ⟨hce, hw_eq⟩ := Finset.mem_filter.mp he
                    have hwe : (⟨wOf e, by simp [(huw_spec e hce).2.1]⟩ : {v : V // v ∉ Uᶜ}) = w := Subtype.ext hw_eq
                    dsimp only [bucket₂]; simp only [hce, ↓reduceDIte, hwe, hd, ↓reduceIte, List.map_nil, List.sum_nil]
                have h0_rhs : term w = 0 := by
                  have hprob0 : (L₂.map (fun q => q.1 * (if s(Sum.inl w, Sum.inr ()) ∈ q.2 then (1 : ℝ) else 0))).sum = 0 := by
                    have := hval₂ s(Sum.inl w, Sum.inr ()); simpa [matchingIndicator, hd] using this
                  have hq0 : ∀ q ∈ L₂, q.1 * (if s(Sum.inl w, Sum.inr ()) ∈ q.2 then (1 : ℝ) else 0) = 0 := fun q hq =>
                    list_eq_zero_of_sum_eq_zero_of_nonneg (fun r hr => by
                      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hr
                      exact mul_nonneg (hL₂ q' hq').1 (by split_ifs <;> norm_num)) hprob0 _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
                  exact List.sum_eq_zero fun r hr => by
                    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr; rw [hq0 q hq, zero_mul]
                rw [h0_lhs, h0_rhs]
              · set denom := shrinkVec Uᶜ x s(Sum.inl w, Sum.inr ())
                have hsum_w : ∑ e ∈ (cutEdges G U).filter (fun e => wOf e = w.1), x e = denom := by
                  dsimp only [denom, shrinkVec, Sym2.lift_mk]
                  have hsub : ((cutEdges G U).filter (fun e => wOf e = w.1)).image uOf ⊆ Uᶜ := fun u hu => by
                    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
                    exact Finset.mem_compl.mpr (huw_spec e (Finset.mem_filter.mp he).1).1
                  have hinj_u : Set.InjOn uOf ((cutEdges G U).filter (fun e => wOf e = w.1) : Set (Sym2 V)) := by
                    intro e₁ he₁ e₂ he₂ heq
                    have h1' := huw_spec e₁ (Finset.mem_filter.mp he₁).1
                    have h2' := huw_spec e₂ (Finset.mem_filter.mp he₂).1
                    rw [h1'.2.2, h2'.2.2, heq, (Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2]
                  rw [← Finset.sum_subset hsub]
                  · refine Finset.sum_bij (fun e _ => uOf e)
                      (fun e he => Finset.mem_image.mpr ⟨e, he, rfl⟩)
                      (fun e₁ he₁ e₂ he₂ heq => hinj_u he₁ he₂ heq)
                      (fun u hu => by
                        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu; exact ⟨e, he, rfl⟩)
                      (fun e he => by
                        have h1' := huw_spec e (Finset.mem_filter.mp he).1
                        congr 1; conv_lhs => rw [h1'.2.2, (Finset.mem_filter.mp he).2, Sym2.eq_swap])
                  · intro u hu hnot
                    by_contra hne0
                    have heG : s(w.1, u) ∈ G.edgeFinset := by
                      by_contra hn; exact hne0 (hx_supp _ hn)
                    have hce : s(w.1, u) ∈ cutEdges G U := mem_cutEdges.mpr
                      ⟨heG, w.1, not_not.mp (by simpa using w.2), u, Finset.mem_compl.mp hu, rfl⟩
                    have hspec := huw_spec s(w.1, u) hce
                    have hw_eq : wOf s(w.1, u) = w.1 := by
                      rcases Sym2.eq_iff.mp hspec.2.2 with ⟨_, h2⟩ | ⟨h1, _⟩
                      · exact False.elim (Finset.mem_compl.mp hu (h2 ▸ hspec.2.1))
                      · exact h1.symm
                    have hu_eq : uOf s(w.1, u) = u := by
                      rcases Sym2.eq_iff.mp hspec.2.2 with ⟨_, h2⟩ | ⟨_, h2⟩
                      · exact False.elim (Finset.mem_compl.mp hu (h2 ▸ hspec.2.1))
                      · exact h2.symm
                    exact hnot (Finset.mem_image.mpr ⟨s(w.1, u), Finset.mem_filter.mpr ⟨hce, hw_eq⟩, hu_eq⟩)
                calc ∑ e ∈ (cutEdges G U).filter (fun e => wOf e = w.1),
                      ((bucket₂ e).map (fun q => q.1 * matchingIndicator (lift₂ q.2) s(a, b))).sum
                    = ∑ e ∈ (cutEdges G U).filter (fun e => wOf e = w.1), (x e / denom) * term w :=
                        Finset.sum_congr rfl fun e he => by
                          obtain ⟨hce, hw_eq⟩ := Finset.mem_filter.mp he
                          have hwe : (⟨wOf e, by simp [(huw_spec e hce).2.1]⟩ : {v : V // v ∉ Uᶜ}) = w := Subtype.ext hw_eq
                          have hbeq : bucket₂ e = L₂.filterMap (fun q =>
                              if s(Sum.inl w, Sum.inr ()) ∈ q.2 then some (q.1 * (x e / denom), q.2) else none) := by
                            dsimp only [bucket₂]; simp only [hce, ↓reduceDIte]
                            rw [hwe]; simp only [denom, hd, ↓reduceIte]
                          rw [hbeq]
                          have hm := list_sum_filterMap L₂ (fun (M : Finset (Sym2 ({v : V // v ∉ Uᶜ} ⊕ Unit))) => s(Sum.inl w, Sum.inr ()) ∈ M)
                            (x e / denom) (fun M => matchingIndicator (lift₂ M) s(a, b))
                          rw [hm]; congr 1; congr 1
                          refine List.map_congr_left fun q _ => ?_
                          simp only [F_ind, matchingIndicator, hlift_iff]
                  _ = ((∑ e ∈ (cutEdges G U).filter (fun e => wOf e = w.1), x e) / denom) * term w := by
                        rw [← Finset.sum_mul, Finset.sum_div]
                  _ = term w := by rw [hsum_w, div_self hd, one_mul]
            rw [Finset.sum_congr rfl fun w _ => hgrp w]
            have hswap_gen : ∀ L : List (ℝ × Finset (Sym2 ({v : V // v ∉ Uᶜ} ⊕ Unit))),
                ∑ w : {v : V // v ∉ Uᶜ},
                  (L.map (fun q => q.1 * (if s(Sum.inl w, Sum.inr ()) ∈ q.2 then (1 : ℝ) else 0) * F_ind q.2)).sum =
                (L.map (fun q => q.1 * (∑ w : {v : V // v ∉ Uᶜ},
                  if s(Sum.inl w, Sum.inr ()) ∈ q.2 then (1 : ℝ) else 0) * F_ind q.2)).sum := fun L => by
              induction L with
              | nil => simp
              | cons q qs ih =>
                simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
                congr 1; rw [Finset.mul_sum, Finset.sum_mul]
            rw [show ∑ w : {v : V // v ∉ Uᶜ}, term w = _ from hswap_gen L₂]
            congr 1; refine List.map_congr_left fun q hq => ?_
            obtain ⟨w₀, hw₀, huniq⟩ := hex_w₂ q.2 (hL₂ q hq).2
            have hs1 : ∑ w : {v : V // v ∉ Uᶜ}, (if s(Sum.inl w, Sum.inr ()) ∈ q.2 then (1 : ℝ) else 0) = 1 := by
              rw [Finset.sum_eq_single w₀]
              · simp [hw₀]
              · intro w _ hne; simp only [show s(Sum.inl w, Sum.inr ()) ∉ q.2 from fun hm => hne (by
                  have := huniq _ hm (Sym2.mem_mk_right _ _)
                  rcases Sym2.eq_iff.mp this with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact Sum.inl.inj h1
                  · cases h1), ↓reduceIte]
              · intro h0; exact False.elim (h0 (Finset.mem_univ w₀))
            rw [hs1, mul_one]
          rw [hL2_eq]; exact hval₂ s(Sum.inl ⟨a, ha'⟩, Sum.inl ⟨b, hb'⟩)
        · have h2_0 : ∑ e ∈ cutEdges G U, ((bucket₂ e).map (fun q => q.1 * matchingIndicator (lift₂ q.2) s(a, b))).sum = 0 :=
            Finset.sum_eq_zero fun e _ => List.sum_eq_zero fun r hr => by
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
              have hnf : s(a, b) ∉ lift₂ q.2 := fun hm => by
                obtain ⟨_, a', b', heq, _⟩ := Finset.mem_filter.mp hm
                rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact a'.2 (Finset.mem_compl.mpr (h1 ▸ haU))
                · exact b'.2 (Finset.mem_compl.mpr (h1 ▸ haU))
              simp [matchingIndicator, hnf]
          rw [h2_0, add_zero]
          have hlift_iff : ∀ M₁, s(a, b) ∈ lift₁ M₁ ↔ s(Sum.inl ⟨a, haU⟩, Sum.inl ⟨b, hbU⟩) ∈ M₁ := fun M₁ => by
            simp only [lift₁, Finset.mem_filter, hfG, true_and]
            constructor
            · rintro ⟨w₁, w₂, heq, hm⟩
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rwa [show (⟨a, haU⟩ : {v // v ∉ U}) = w₁ from Subtype.ext h1,
                     show (⟨b, hbU⟩ : {v // v ∉ U}) = w₂ from Subtype.ext h2]
              · rw [Sym2.eq_swap] at hm
                rwa [show (⟨a, haU⟩ : {v // v ∉ U}) = w₂ from Subtype.ext h1,
                     show (⟨b, hbU⟩ : {v // v ∉ U}) = w₁ from Subtype.ext h2]
            · intro hm; exact ⟨⟨a, haU⟩, ⟨b, hbU⟩, rfl, hm⟩
          let F_ind : Finset (Sym2 ({v : V // v ∉ U} ⊕ Unit)) → ℝ :=
            fun M₁ => matchingIndicator M₁ s(Sum.inl ⟨a, haU⟩, Sum.inl ⟨b, hbU⟩)
          have hL1_eq : ∑ e ∈ cutEdges G U, ((bucket₁ e).map (fun p => p.1 * matchingIndicator (lift₁ p.2) s(a, b))).sum =
              (L₁.map (fun p => p.1 * F_ind p.2)).sum := by
            let term : {v : V // v ∉ U} → ℝ := fun u =>
              (L₁.map (fun p => p.1 * (if s(Sum.inl u, Sum.inr ()) ∈ p.2 then (1 : ℝ) else 0) * F_ind p.2)).sum
            have hpart_e : cutEdges G U = Finset.univ.biUnion fun u : {v : V // v ∉ U} =>
                (cutEdges G U).filter (fun e => uOf e = u.1) := by
              ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
              exact ⟨fun he => ⟨⟨uOf e, (huw_spec e he).1⟩, he, rfl⟩, fun ⟨_, he, _⟩ => he⟩
            have hdisj_e : ((Finset.univ : Finset {v : V // v ∉ U}) : Set _).PairwiseDisjoint
                (fun u : {v : V // v ∉ U} => (cutEdges G U).filter (fun e => uOf e = u.1)) := by
              intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
              exact hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
            rw [hpart_e, Finset.sum_biUnion hdisj_e]
            have hgrp : ∀ u : {v : V // v ∉ U},
                ∑ e ∈ (cutEdges G U).filter (fun e => uOf e = u.1),
                  ((bucket₁ e).map (fun p => p.1 * matchingIndicator (lift₁ p.2) s(a, b))).sum = term u := fun u => by
              by_cases hd : shrinkVec U x s(Sum.inl u, Sum.inr ()) = 0
              · have h0_lhs : ∑ e ∈ (cutEdges G U).filter (fun e => uOf e = u.1),
                    ((bucket₁ e).map (fun p => p.1 * matchingIndicator (lift₁ p.2) s(a, b))).sum = 0 :=
                  Finset.sum_eq_zero fun e he => by
                    obtain ⟨hce, hu_eq⟩ := Finset.mem_filter.mp he
                    have hue : (⟨uOf e, (huw_spec e hce).1⟩ : {v : V // v ∉ U}) = u := Subtype.ext hu_eq
                    dsimp only [bucket₁]; simp only [hce, ↓reduceDIte, hue, hd, ↓reduceIte, List.map_nil, List.sum_nil]
                have h0_rhs : term u = 0 := by
                  have hprob0 : (L₁.map (fun p => p.1 * (if s(Sum.inl u, Sum.inr ()) ∈ p.2 then (1 : ℝ) else 0))).sum = 0 := by
                    have := hval₁ s(Sum.inl u, Sum.inr ()); simpa [matchingIndicator, hd] using this
                  have hp0 : ∀ p ∈ L₁, p.1 * (if s(Sum.inl u, Sum.inr ()) ∈ p.2 then (1 : ℝ) else 0) = 0 := fun p hp =>
                    list_eq_zero_of_sum_eq_zero_of_nonneg (fun r hr => by
                      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hr
                      exact mul_nonneg (hL₁ p' hp').1 (by split_ifs <;> norm_num)) hprob0 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
                  exact List.sum_eq_zero fun r hr => by
                    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; rw [hp0 p hp, zero_mul]
                rw [h0_lhs, h0_rhs]
              · set denom := shrinkVec U x s(Sum.inl u, Sum.inr ())
                have hsum_u : ∑ e ∈ (cutEdges G U).filter (fun e => uOf e = u.1), x e = denom := by
                  dsimp only [denom, shrinkVec, Sym2.lift_mk]
                  have hsub : ((cutEdges G U).filter (fun e => uOf e = u.1)).image wOf ⊆ U := fun w hw => by
                    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
                    exact (huw_spec e (Finset.mem_filter.mp he).1).2.1
                  have hinj_w : Set.InjOn wOf ((cutEdges G U).filter (fun e => uOf e = u.1) : Set (Sym2 V)) := by
                    intro e₁ he₁ e₂ he₂ heq
                    have h1' := huw_spec e₁ (Finset.mem_filter.mp he₁).1
                    have h2' := huw_spec e₂ (Finset.mem_filter.mp he₂).1
                    rw [h1'.2.2, h2'.2.2, heq, (Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2]
                  rw [← Finset.sum_subset hsub]
                  · refine Finset.sum_bij (fun e _ => wOf e)
                      (fun e he => Finset.mem_image.mpr ⟨e, he, rfl⟩)
                      (fun e₁ he₁ e₂ he₂ heq => hinj_w he₁ he₂ heq)
                      (fun w hw => by
                        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw; exact ⟨e, he, rfl⟩)
                      (fun e he => by
                        have h1' := huw_spec e (Finset.mem_filter.mp he).1
                        congr 1; conv_lhs => rw [h1'.2.2, (Finset.mem_filter.mp he).2])
                  · intro w hwU hnot
                    by_contra hne0
                    have heG : s(u.1, w) ∈ G.edgeFinset := by
                      by_contra hn; exact hne0 (hx_supp _ hn)
                    have hce : s(u.1, w) ∈ cutEdges G U := mem_cutEdges.mpr
                      ⟨heG, w, hwU, u.1, u.2, Sym2.eq_swap⟩
                    have hspec := huw_spec s(u.1, w) hce
                    have hu_eq : uOf s(u.1, w) = u.1 := by
                      rcases Sym2.eq_iff.mp hspec.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩
                      · exact h1.symm
                      · exact False.elim (u.2 (h1.symm ▸ hspec.2.1))
                    have hw_eq : wOf s(u.1, w) = w := by
                      rcases Sym2.eq_iff.mp hspec.2.2 with ⟨_, h2⟩ | ⟨h1, _⟩
                      · exact h2.symm
                      · exact False.elim (u.2 (h1.symm ▸ hspec.2.1))
                    exact hnot (Finset.mem_image.mpr ⟨s(u.1, w), Finset.mem_filter.mpr ⟨hce, hu_eq⟩, hw_eq⟩)
                calc ∑ e ∈ (cutEdges G U).filter (fun e => uOf e = u.1),
                      ((bucket₁ e).map (fun p => p.1 * matchingIndicator (lift₁ p.2) s(a, b))).sum
                    = ∑ e ∈ (cutEdges G U).filter (fun e => uOf e = u.1), (x e / denom) * term u :=
                        Finset.sum_congr rfl fun e he => by
                          obtain ⟨hce, hu_eq⟩ := Finset.mem_filter.mp he
                          have hue : (⟨uOf e, (huw_spec e hce).1⟩ : {v : V // v ∉ U}) = u := Subtype.ext hu_eq
                          have hbeq : bucket₁ e = L₁.filterMap (fun p =>
                              if s(Sum.inl u, Sum.inr ()) ∈ p.2 then some (p.1 * (x e / denom), p.2) else none) := by
                            dsimp only [bucket₁]; simp only [hce, ↓reduceDIte]
                            rw [hue]; simp only [denom, hd, ↓reduceIte]
                          rw [hbeq]
                          have hm := list_sum_filterMap L₁ (fun (M : Finset (Sym2 ({v : V // v ∉ U} ⊕ Unit))) => s(Sum.inl u, Sum.inr ()) ∈ M)
                            (x e / denom) (fun M => matchingIndicator (lift₁ M) s(a, b))
                          rw [hm]; congr 1; congr 1
                          refine List.map_congr_left fun p _ => ?_
                          simp only [F_ind, matchingIndicator, hlift_iff]
                  _ = ((∑ e ∈ (cutEdges G U).filter (fun e => uOf e = u.1), x e) / denom) * term u := by
                        rw [← Finset.sum_mul, Finset.sum_div]
                  _ = term u := by rw [hsum_u, div_self hd, one_mul]
            rw [Finset.sum_congr rfl fun u _ => hgrp u]
            have hswap_gen : ∀ L : List (ℝ × Finset (Sym2 ({v : V // v ∉ U} ⊕ Unit))),
                ∑ u : {v : V // v ∉ U},
                  (L.map (fun p => p.1 * (if s(Sum.inl u, Sum.inr ()) ∈ p.2 then (1 : ℝ) else 0) * F_ind p.2)).sum =
                (L.map (fun p => p.1 * (∑ u : {v : V // v ∉ U},
                  if s(Sum.inl u, Sum.inr ()) ∈ p.2 then (1 : ℝ) else 0) * F_ind p.2)).sum := fun L => by
              induction L with
              | nil => simp
              | cons p ps ih =>
                simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
                congr 1; rw [Finset.mul_sum, Finset.sum_mul]
            rw [show ∑ u : {v : V // v ∉ U}, term u = _ from hswap_gen L₁]
            congr 1; refine List.map_congr_left fun p hp => ?_
            obtain ⟨u₀, hu₀, huniq⟩ := hex_u₁ p.2 (hL₁ p hp).2
            have hs1 : ∑ u : {v : V // v ∉ U}, (if s(Sum.inl u, Sum.inr ()) ∈ p.2 then (1 : ℝ) else 0) = 1 := by
              rw [Finset.sum_eq_single u₀]
              · simp [hu₀]
              · intro u _ hne; simp only [show s(Sum.inl u, Sum.inr ()) ∉ p.2 from fun hm => hne (by
                  have := huniq _ hm (Sym2.mem_mk_right _ _)
                  rcases Sym2.eq_iff.mp this with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact Sum.inl.inj h1
                  · cases h1), ↓reduceIte]
              · intro h0; exact False.elim (h0 (Finset.mem_univ u₀))
            rw [hs1, mul_one]
          rw [hL1_eq]; exact hval₁ s(Sum.inl ⟨a, haU⟩, Sum.inl ⟨b, hbU⟩)
    · have h0_cut : ∑ e ∈ cutEdges G U, (if f = e then x e else 0) = 0 :=
        Finset.sum_eq_zero fun e he => by simp [show f ≠ e from fun h => hfG (h ▸ (mem_cutEdges.mp he).1)]
      have h1_0 : ∑ e ∈ cutEdges G U, ((bucket₁ e).map (fun p => p.1 * matchingIndicator (lift₁ p.2) f)).sum = 0 :=
        Finset.sum_eq_zero fun e _ => List.sum_eq_zero fun r hr => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
          simp [matchingIndicator, show f ∉ lift₁ p.2 from fun hm => hfG (Finset.mem_filter.mp hm).1]
      have h2_0 : ∑ e ∈ cutEdges G U, ((bucket₂ e).map (fun q => q.1 * matchingIndicator (lift₂ q.2) f)).sum = 0 :=
        Finset.sum_eq_zero fun e _ => List.sum_eq_zero fun r hr => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
          simp [matchingIndicator, show f ∉ lift₂ q.2 from fun hm => hfG (Finset.mem_filter.mp hm).1]
      rw [h0_cut, h1_0, h2_0, add_zero, add_zero, hx_supp f hfG]

/-- Helper: when `|E| > |V|`, rank-nullity produces a nonzero circulation `d` in the kernel of
the vertex–edge incidence operator. -/
private lemma exists_nonzero_ker_deg {G : SimpleGraph V} (hgt : Fintype.card V < G.edgeFinset.card) :
    ∃ d : Sym2 V → ℝ,
      (∃ e ∈ G.edgeFinset, d e ≠ 0) ∧
      (∀ e : Sym2 V, e ∉ G.edgeFinset → d e = 0) ∧
      (∀ v : V, ∑ e ∈ incidentEdges G v, d e = 0) := by
  let T : (G.edgeSet → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun d v => ∑ e : G.edgeSet, if v ∈ e.1 then d e else 0
      map_add' := fun d₁ d₂ => by ext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      map_smul' := fun c d => by ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring }
  have hdom : Module.finrank ℝ (G.edgeSet → ℝ) = G.edgeFinset.card := by
    rw [Module.finrank_pi ℝ]; simp [SimpleGraph.edgeFinset]
  have hcod : Module.finrank ℝ (V → ℝ) = Fintype.card V := Module.finrank_pi ℝ
  have hrange_le : Module.finrank ℝ (LinearMap.range T) ≤ Module.finrank ℝ (V → ℝ) :=
    Submodule.finrank_le _
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨d₀, hd₀_mem, hd₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let d : Sym2 V → ℝ := fun e => if h : e ∈ G.edgeSet then d₀ ⟨e, h⟩ else 0
  refine ⟨d, ?_, fun e he => by simp [d, show e ∉ G.edgeSet from fun h => he (SimpleGraph.mem_edgeFinset.mpr h)],
    fun v => ?_⟩
  · have hex : ∃ e : G.edgeSet, d₀ e ≠ 0 := by
      by_contra hno; push Not at hno; exact hd₀_ne (funext hno)
    obtain ⟨e, he⟩ := hex
    exact ⟨e.1, SimpleGraph.mem_edgeFinset.mpr e.2, by simp [d, e.2, he]⟩
  · have hv0 : T d₀ v = 0 := congrFun (LinearMap.mem_ker.mp hd₀_mem) v
    have heq : ∑ e ∈ incidentEdges G v, d e = T d₀ v := by
      dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← sum_incMat_eq_sum_incident d v]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [incMat, d]; simp only [e.2, ↓reduceDIte]; split_ifs <;> ring
    rw [heq, hv0]

/-- Helper: when a finite simple graph is `2`-regular and every odd cut is nonempty, it contains
an even simple cycle, yielding a nonzero alternating `±1` circulation in the kernel of incidence. -/
private lemma exists_even_cycle_ker_deg {G : SimpleGraph V}
    (hdeg2 : ∀ v : V, G.degree v = 2)
    (hodd_cut : ∀ U : Finset V, Odd U.card → (cutEdges G U).Nonempty)
    (hv₀ : V) :
    ∃ d : Sym2 V → ℝ,
      (∃ e ∈ G.edgeFinset, d e ≠ 0) ∧
      (∀ e : Sym2 V, e ∉ G.edgeFinset → d e = 0) ∧
      (∀ v : V, ∑ e ∈ incidentEdges G v, d e = 0) := by
  obtain ⟨p, hnd, hch, hh, hmaxp⟩ := exists_max_simple_path (H := G) hv₀
  have hne_p : p ≠ [] := by intro h; simp [h] at hh
  obtain ⟨u, hu⟩ := list_getLast?_ne_nil hne_p
  have hp_ge3 : 3 ≤ p.length := by
    have hp_ge2 : 2 ≤ p.length := by
      by_contra hlt2
      have hlen1 : p.length = 1 := by have := List.length_pos_of_ne_nil hne_p; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2]; omega : 0 < (G.neighborFinset hv₀).card)
      have hvu : u = hv₀ := (list_last_eq_getElem hu (by omega)).symm.trans (by
        simpa [show p.length - 1 = 0 by omega] using list_head_eq_getElem0 hh (by omega))
      obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp (hmaxp w ⟨u, hu, hvu ▸ (SimpleGraph.mem_neighborFinset _ _ _).mp hw⟩)
      have h0 : j = 0 := by omega
      subst h0
      exact G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hw) ((list_head_eq_getElem0 hh (by omega)).symm.trans hjw)
    by_contra hlt3
    have hl2 : p.length = 2 := by omega
    have hvu : hv₀ ≠ u := fun h => list_head_ne_last_of_nodup hnd hp_ge2 hh (h ▸ hu)
    have hex_w : ∃ w : V, G.Adj u w ∧ w ≠ hv₀ := by
      by_contra hno; push Not at hno
      have hc1 : (G.neighborFinset u).card ≤ 1 :=
        (Finset.card_le_card (show G.neighborFinset u ⊆ {hv₀} from fun w hw =>
          Finset.mem_singleton.mpr (hno w ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)))).trans (by simp)
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2] at hc1; omega
    obtain ⟨w, huw, hwv⟩ := hex_w
    obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp (hmaxp w ⟨u, hu, huw⟩)
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · exact hwv (hjw.symm.trans (list_head_eq_getElem0 hh (by omega)))
    · exact G.ne_of_adj huw ((list_last_eq_getElem hu (by omega)).symm.trans (by simpa [hl2] using hjw))
  have hclose : G.Adj u hv₀ := by
    have hex_w : ∃ w : V, G.Adj u w ∧ w ≠ p[p.length - 2]'(by omega) := by
      by_contra hno; push Not at hno
      have hc1 : (G.neighborFinset u).card ≤ 1 :=
        (Finset.card_le_card (show G.neighborFinset u ⊆ {p[p.length - 2]'(by omega)} from fun w hw =>
          Finset.mem_singleton.mpr (hno w ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)))).trans (by simp)
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2] at hc1; omega
    obtain ⟨w, huw, hwne⟩ := hex_w
    obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp (hmaxp w ⟨u, hu, huw⟩)
    have hjl : j ≠ p.length - 1 := fun h => by
      subst h; exact G.ne_of_adj huw ((list_last_eq_getElem hu (by omega)).symm.trans hjw)
    have hj_prev : j ≠ p.length - 2 := fun h => by subst h; exact hwne hjw.symm
    by_cases hj0 : j = 0
    · subst hj0; rwa [← list_head_eq_getElem0 hh (by omega), hjw]
    · exfalso
      have hn1 : G.Adj w (p[j - 1]'(by omega)) := by
        simpa [show j - 1 + 1 = j by omega, hjw] using (List.isChain_iff_getElem.mp hch (j - 1) (by omega)).symm
      have hn2 : G.Adj w (p[j + 1]'(by omega)) := by
        simpa [hjw] using List.isChain_iff_getElem.mp hch j (by omega)
      have h12 : p[j - 1]'(by omega) ≠ p[j + 1]'(by omega) := fun h => by
        have := congrArg (fun t : Fin p.length => t.1) ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) h); dsimp only at this; omega
      have h1u : p[j - 1]'(by omega) ≠ u := fun h => by
        have := congrArg (fun t : Fin p.length => t.1) ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩)
          (h.trans (list_last_eq_getElem hu (by omega)).symm)); dsimp only at this; omega
      have h2u : p[j + 1]'(by omega) ≠ u := fun h => by
        have := congrArg (fun t : Fin p.length => t.1) ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩)
          (h.trans (list_last_eq_getElem hu (by omega)).symm)); dsimp only at this; omega
      have hsub3 : ({p[j - 1]'(by omega), p[j + 1]'(by omega), u} : Finset V) ⊆ G.neighborFinset w := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hn1
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hn2
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr huw.symm
      have hc3 : ({p[j - 1]'(by omega), p[j + 1]'(by omega), u} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h1u]), Finset.card_pair h2u]
      have := Finset.card_le_card hsub3; rw [hc3, SimpleGraph.card_neighborFinset_eq_degree, hdeg2] at this; omega
  have hcyc : ∀ i : ℕ, (hi : i < p.length) → G.Adj p[i] (p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega))) := fun i hi => by
    by_cases hlt : i + 1 < p.length
    · simp only [Nat.mod_eq_of_lt hlt]; exact List.isChain_iff_getElem.mp hch i hlt
    · have hil : i = p.length - 1 := by omega
      simp only [show (i + 1) % p.length = 0 by rw [show i + 1 = p.length by omega, Nat.mod_self]]
      rw [show p[i] = u by subst hil; exact list_last_eq_getElem hu (by omega), list_head_eq_getElem0 hh (by omega)]
      exact hclose
  have hp_closed : ∀ z ∈ p, ∀ w : V, G.Adj z w → w ∈ p := fun z hz w hzw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    let n1 := p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega))
    let n2 := p[(i + p.length - 1) % p.length]'(Nat.mod_lt _ (by omega))
    have ha1 := hcyc i hi
    have ha2 : G.Adj p[i] n2 := by
      have hm' : ((i + p.length - 1) % p.length + 1) % p.length = i := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + p.length - 1 + 1 = i + p.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      exact (show p[((i + p.length - 1) % p.length + 1) % p.length]'(Nat.mod_lt _ (by omega)) = p[i] by congr 1) ▸
        (hcyc ((i + p.length - 1) % p.length) (Nat.mod_lt _ (by omega))).symm
    have hne12 : n1 ≠ n2 := fun h => by
      have hmod := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨(i + 1) % p.length, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨(i + p.length - 1) % p.length, Nat.mod_lt _ (by omega)⟩) h)
      dsimp only at hmod
      by_cases h1 : i + 1 < p.length <;> by_cases h2 : i = 0
      · subst h2; rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < p.length), Nat.mod_eq_of_lt (by omega : 0 + p.length - 1 < p.length)] at hmod; omega
      · rw [Nat.mod_eq_of_lt h1, show (i + p.length - 1) % p.length = i - 1 by
          rw [show i + p.length - 1 = (i - 1) + p.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hmod; omega
      · omega
      · rw [show (i + 1) % p.length = 0 by rw [show i + 1 = p.length by omega, Nat.mod_self],
            show (i + p.length - 1) % p.length = p.length - 2 by
              rw [show i + p.length - 1 = (p.length - 2) + p.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hmod; omega
    have hnb_eq : G.neighborFinset p[i] = {n1, n2} :=
      (Finset.eq_of_subset_of_card_le (fun y hy => by
        rcases Finset.mem_insert.mp hy with rfl | h
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha1
        · rw [Finset.mem_singleton.mp h]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha2)
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2, Finset.card_pair hne12])).symm
    have hwm : w ∈ ({n1, n2} : Finset V) := by rw [← hnb_eq]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hzw
    rcases Finset.mem_insert.mp hwm with rfl | h
    · exact List.getElem_mem _
    · rw [Finset.mem_singleton.mp h]; exact List.getElem_mem _
  have hp_even : Even p.length := by
    by_contra hno
    have hodd : Odd p.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd]; exact Nat.not_even_iff_odd.mp hno
    obtain ⟨e, he⟩ := hodd_cut p.toFinset hodd
    obtain ⟨heG, a, ha, b, hb, rfl⟩ := mem_cutEdges.mp he
    exact hb (List.mem_toFinset.mpr (hp_closed a (List.mem_toFinset.mp ha) b (mem_edgeFinset_adj.mp heG)))
  let E : List (Sym2 V) := listEdges (p ++ [hv₀])
  have hE_len : E.length = p.length := by rw [listEdges_length]; simp
  have hE_get : ∀ i (hi : i < p.length),
      E[i]'(by rw [hE_len]; exact hi) = s(p[i], p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega))) := fun i hi => by
    have hget : E[i]'(by rw [hE_len]; exact hi) =
        s((p ++ [hv₀])[i]'(by simp; omega), (p ++ [hv₀])[i + 1]'(by simp; omega)) := by simp [E, listEdges]
    rw [hget, List.getElem_append_left hi]
    by_cases hlt : i + 1 < p.length
    · rw [List.getElem_append_left hlt]; simp only [Nat.mod_eq_of_lt hlt]
    · have hil : i + 1 = p.length := by omega
      simp only [hil, Nat.mod_self, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
      rw [list_head_eq_getElem0 hh (by omega)]
  have hE_in_G : ∀ e ∈ E, e ∈ G.edgeFinset := fun e he => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    rw [hE_get i (by omega), mem_edgeFinset_adj]; exact hcyc i (by omega)
  have hEnd : E.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
    have h1 : i₁ < p.length := by omega
    have h2 : i₂ < p.length := by omega
    simp only [Fin.mk.injEq]; change E[i₁] = E[i₂] at heq
    rw [hE_get i₁ h1, hE_get i₂ h2] at heq
    rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, hb⟩
    · exact congrArg (fun t : Fin p.length => t.1) ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i₁, h1⟩) (a₂ := ⟨i₂, h2⟩) ha)
    · have hA := congrArg (fun t : Fin p.length => t.1) ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨i₁, h1⟩) (a₂ := ⟨(i₂ + 1) % p.length, Nat.mod_lt _ (by omega)⟩) ha)
      have hB := congrArg (fun t : Fin p.length => t.1) ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨(i₁ + 1) % p.length, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨i₂, h2⟩) hb)
      dsimp only at hA hB
      by_cases c1 : i₁ + 1 < p.length <;> by_cases c2 : i₂ + 1 < p.length
      · rw [Nat.mod_eq_of_lt c1] at hB; rw [Nat.mod_eq_of_lt c2] at hA; omega
      · rw [Nat.mod_eq_of_lt c1] at hB; rw [show (i₂ + 1) % p.length = 0 by rw [show i₂ + 1 = p.length by omega, Nat.mod_self]] at hA; omega
      · rw [show (i₁ + 1) % p.length = 0 by rw [show i₁ + 1 = p.length by omega, Nat.mod_self]] at hB; rw [Nat.mod_eq_of_lt c2] at hA; omega
      · omega
  let d : Sym2 V → ℝ := fun e => match E.idxOf? e with | some i => if Even i then 1 else -1 | none => 0
  refine ⟨d, ?_, fun e he => by
      dsimp only [d]; rw [List.idxOf?_eq_none_iff.mpr (fun h => he (hE_in_G e h))], fun z => ?_⟩
  · have hidx0 : E.idxOf? (E[0]'(by omega)) = some 0 := by
      rw [List.idxOf?_eq_some_iff]
      exact ⟨by omega, rfl, fun j hj hEq => by
        have := congrArg (fun t : Fin E.length => t.1)
          ((List.nodup_iff_injective_getElem.mp hEnd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨0, by omega⟩) hEq)
        omega⟩
    exact ⟨E[0]'(by omega), hE_in_G _ (List.getElem_mem _), by simp [d, hidx0]⟩
  · rw [← Finset.sum_subset (show E.toFinset.filter (fun e => z ∈ e) ⊆ incidentEdges G z from fun e he =>
        mem_incidentEdges.mpr ⟨hE_in_G e (List.mem_toFinset.mp (Finset.mem_filter.mp he).1), (Finset.mem_filter.mp he).2⟩)]
    · calc ∑ e ∈ E.toFinset.filter (fun e => z ∈ e), d e
          = ∑ i ∈ Finset.univ.filter (fun i : Fin E.length => z ∈ E[i]), (if Even i.1 then (1 : ℝ) else -1) :=
              (Finset.sum_bij (fun (i : Fin E.length) _ => E[i])
                (fun i hi => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem i.2), (Finset.mem_filter.mp hi).2⟩)
                (fun _ _ _ _ heq => (List.nodup_iff_injective_getElem.mp hEnd) heq)
                (fun e he => by
                  obtain ⟨hE, hz⟩ := Finset.mem_filter.mp he
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hE)
                  exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩)
                (fun i _ => by
                  have hidx : E.idxOf? E[i] = some i.1 := by
                    rw [List.idxOf?_eq_some_iff]
                    refine ⟨i.2, rfl, fun j hj hEq => (Nat.ne_of_lt hj)
                      (congrArg (fun t : Fin E.length => t.1) ((List.nodup_iff_injective_getElem.mp hEnd) (a₁ := ⟨j, hj.trans i.2⟩) (a₂ := i) hEq))⟩
                  simp only [d, hidx])).symm
        _ = 0 := by
            by_cases hzp : z ∈ p
            · obtain ⟨j, hj, hjz⟩ := List.mem_iff_getElem.mp hzp
              let jp : Fin E.length := ⟨(j + p.length - 1) % p.length, by rw [hE_len]; exact Nat.mod_lt _ (by omega)⟩
              let jf : Fin E.length := ⟨j, by rw [hE_len]; exact hj⟩
              have hne_jp : jp ≠ jf := fun h => by
                have hv := congrArg Fin.val h; dsimp only [jp, jf] at hv
                by_cases hj0 : j = 0
                · subst hj0; rw [show (0 + p.length - 1) % p.length = p.length - 1 by rw [zero_add, Nat.mod_eq_of_lt (by omega : p.length - 1 < p.length)]] at hv; omega
                · rw [show j + p.length - 1 = (j - 1) + p.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
              have hfilt_eq : Finset.univ.filter (fun i : Fin E.length => z ∈ E[i]) = {jp, jf} := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
                have hi : i.1 < p.length := by omega
                rw [show E[i] = E[i.1]'(i.2) from rfl, hE_get i.1 hi, Sym2.mem_iff]
                constructor
                · rintro (h | h)
                  · right; exact Fin.ext (congrArg (fun t : Fin p.length => t.1) ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i.1, hi⟩) (a₂ := ⟨j, hj⟩) (h.symm.trans hjz.symm)))
                  · left; apply Fin.ext
                    have hmod := congrArg (fun t : Fin p.length => t.1) ((List.nodup_iff_injective_getElem.mp hnd)
                      (a₁ := ⟨(i.1 + 1) % p.length, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨j, hj⟩) (h.symm.trans hjz.symm))
                    dsimp only at hmod; dsimp only [jp]
                    by_cases hj0 : j = 0
                    · subst hj0; rw [show (0 + p.length - 1) % p.length = p.length - 1 by rw [zero_add, Nat.mod_eq_of_lt (by omega : p.length - 1 < p.length)]]
                      by_contra hne; have : i.1 + 1 < p.length := by omega
                      rw [Nat.mod_eq_of_lt this] at hmod; omega
                    · rw [show j + p.length - 1 = (j - 1) + p.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                      by_cases hlt : i.1 + 1 < p.length
                      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
                      · rw [show (i.1 + 1) % p.length = 0 by rw [show i.1 + 1 = p.length by omega, Nat.mod_self]] at hmod; omega
                · rintro (rfl | rfl)
                  · right; have hmod : (jp.1 + 1) % p.length = j := by
                      dsimp only [jp]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                        show j + p.length - 1 + 1 = j + p.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
                    simpa [hmod] using hjz.symm
                  · left; exact hjz.symm
              rw [hfilt_eq, Finset.sum_pair hne_jp]
              have hpar : Even jp.1 ↔ ¬Even jf.1 := by
                dsimp only [jp, jf]; obtain ⟨m, hm⟩ := hp_even
                by_cases hj0 : j = 0
                · subst hj0; rw [show (0 + p.length - 1) % p.length = p.length - 1 by rw [zero_add, Nat.mod_eq_of_lt (by omega : p.length - 1 < p.length)]]
                  simp [show ¬Even (p.length - 1) from fun ⟨r, hr⟩ => by omega]
                · rw [show j + p.length - 1 = (j - 1) + p.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  constructor
                  · rintro ⟨r, hr⟩ ⟨t, ht⟩; omega
                  · intro hnj; obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hnj; exact ⟨r, by omega⟩
              by_cases hej : Even jf.1
              · simp [hej, mt hpar.mp (not_not.mpr hej)]
              · simp [hej, hpar.mpr hej]
            · have hemp : Finset.univ.filter (fun i : Fin E.length => z ∈ E[i]) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
                have hm := (Finset.mem_filter.mp hi).2
                have hi' : i.1 < p.length := by omega
                rw [show E[i] = E[i.1]'(i.2) from rfl, hE_get i.1 hi', Sym2.mem_iff] at hm
                rcases hm with h | h <;> exact hzp (h ▸ List.getElem_mem _)
              rw [hemp, Finset.sum_empty]
    · intro e he hnot
      have hnm : e ∉ E := fun h => hnot (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h, (mem_incidentEdges.mp he).2⟩)
      dsimp only [d]; rw [List.idxOf?_eq_none_iff.mpr hnm]

private def deleteOneEdge (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ s(a, b) ≠ e
  symm := ⟨fun _ _ ⟨h, hne⟩ => ⟨G.symm.symm _ _ h, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩

omit [DecidableEq V] in
private lemma mem_deleteOneEdge_edgeFinset_iff {G : SimpleGraph V} {e f : Sym2 V} :
    f ∈ (deleteOneEdge G e).edgeFinset ↔ f ∈ G.edgeFinset ∧ f ≠ e := by
  induction f using Sym2.ind with | h a b =>
  rw [mem_edgeFinset_adj, mem_edgeFinset_adj]; rfl

/-- **Edmonds's Perfect Matching Polytope Theorem (1965):**
Every point in `InPMPolytope G` is a convex combination of perfect matchings of `G`.
Proved by lexicographic induction on `(Fintype.card V, G.edgeFinset.card)` via shrinking
tight nontrivial odd cuts and pure-`ℝ` greedy boundary pairing. -/
theorem mem_conv_perfectMatchings_of_inPMPolytope.{u} :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : Sym2 V → ℝ),
      InPMPolytope G x → IsConvCombOfPM G x := by
  have hlex : ∀ (n m : ℕ) (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : Sym2 V → ℝ),
      Fintype.card V ≤ n → G.edgeFinset.card ≤ m → InPMPolytope G x → IsConvCombOfPM G x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      intro m
      induction m using Nat.strong_induction_on with
      | h m ihm =>
        intro V _ _ G x hn hm hx
        by_cases hV0 : Fintype.card V = 0
        · have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
          refine ⟨[(1, ∅)], by simp [IsPerfectMatching, IsMatching, IsCovered], by simp, fun e => ?_⟩
          have : e ∉ G.edgeFinset := fun he => by
            induction e using Sym2.ind with | h u _ => exact hemp.false u
          simp [matchingIndicator, hx.2.1 e this]
        have hV_even : Even (Fintype.card V) := pmPolytope_even_card hx
        have hV_ge2 : 2 ≤ Fintype.card V := by obtain ⟨k, hk⟩ := hV_even; omega
        -- Helper: shrinking a tight nontrivial odd cut `U` (`3 ≤ |U| ≤ |V| - 3`).
        have hcase_tight : ∀ U : Finset V, Odd U.card → 3 ≤ U.card → 3 ≤ Uᶜ.card →
            ∑ e ∈ cutEdges G U, x e = 1 → IsConvCombOfPM G x := fun U hUo hU3 hUc3 hUt => by
          have hc1 : Fintype.card ({v : V // v ∉ U} ⊕ Unit) < n := by
            rw [Fintype.card_sum, card_vertDel, Fintype.card_unit]; omega
          have hc2 : Fintype.card ({v : V // v ∉ Uᶜ} ⊕ Unit) < n := by
            rw [Fintype.card_sum, card_vertDel, Fintype.card_unit]
            have := Finset.card_compl U; omega
          have hUc_odd : Odd Uᶜ.card := by
            have := Finset.card_compl U; obtain ⟨a, ha⟩ := hV_even; obtain ⟨b, hb⟩ := hUo
            exact ⟨a - b - 1, by omega⟩
          have hUc_tight : ∑ e ∈ cutEdges G Uᶜ, x e = 1 := by
            rw [pmPolytope_cut_eq_symm_compl]; exact hUt
          exact combine_shrunk_PM_conv hx.1 hx.2.1
            (ihn _ hc1 _ _ (shrinkGraph G U) (shrinkVec U x) le_rfl le_rfl (shrinkVec_inPMPolytope hx hUo hUt))
            (ihn _ hc2 _ _ (shrinkGraph G Uᶜ) (shrinkVec Uᶜ x) le_rfl le_rfl (shrinkVec_inPMPolytope hx hUc_odd hUc_tight))
        -- Reduction 1: some edge has `x e = 0` → delete `e` and apply inner IH!
        by_cases hzero : ∃ e ∈ G.edgeFinset, x e = 0
        · obtain ⟨e₀, he₀, hx0⟩ := hzero
          let G' := deleteOneEdge G e₀
          have hE_lt : G'.edgeFinset.card < m := by
            have hsub : G'.edgeFinset ⊂ G.edgeFinset :=
              Finset.ssubset_iff_subset_ne.mpr
                ⟨fun e he => (mem_deleteOneEdge_edgeFinset_iff.mp he).1,
                 fun heq => (mem_deleteOneEdge_edgeFinset_iff.mp (heq ▸ he₀)).2 rfl⟩
            exact lt_of_lt_of_le (Finset.card_lt_card hsub) hm
          have hinc_eq : ∀ v : V, ∑ e ∈ incidentEdges G' v, x e = ∑ e ∈ incidentEdges G v, x e := fun v => by
            refine Finset.sum_subset (fun e he => by
              obtain ⟨he', hv⟩ := mem_incidentEdges.mp he
              exact mem_incidentEdges.mpr ⟨(mem_deleteOneEdge_edgeFinset_iff.mp he').1, hv⟩) fun e he hnot => by
              obtain ⟨heG, hv⟩ := mem_incidentEdges.mp he
              have he_eq : e = e₀ := by
                by_contra hne
                exact hnot (mem_incidentEdges.mpr ⟨mem_deleteOneEdge_edgeFinset_iff.mpr ⟨heG, hne⟩, hv⟩)
              rw [he_eq, hx0]
          have hcut_eq : ∀ U : Finset V, ∑ e ∈ cutEdges G' U, x e = ∑ e ∈ cutEdges G U, x e := fun U => by
            refine Finset.sum_subset (fun e he => by
              obtain ⟨he', u, hu, v, hv, rfl⟩ := mem_cutEdges.mp he
              exact mem_cutEdges.mpr ⟨(mem_deleteOneEdge_edgeFinset_iff.mp he').1, u, hu, v, hv, rfl⟩) fun e he hnot => by
              obtain ⟨heG, u, hu, v, hv, rfl⟩ := mem_cutEdges.mp he
              have he_eq : s(u, v) = e₀ := by
                by_contra hne
                exact hnot (mem_cutEdges.mpr ⟨mem_deleteOneEdge_edgeFinset_iff.mpr ⟨heG, hne⟩, u, hu, v, hv, rfl⟩)
              rw [he_eq, hx0]
          have hx' : InPMPolytope G' x :=
            ⟨hx.1, fun e he => by
              by_cases heG : e ∈ G.edgeFinset
              · have : e = e₀ := by
                  by_contra hne; exact he (mem_deleteOneEdge_edgeFinset_iff.mpr ⟨heG, hne⟩)
                rw [this, hx0]
              · exact hx.2.1 e heG,
             fun v => by rw [hinc_eq v]; exact hx.2.2.1 v,
             fun U hUo => by rw [hcut_eq U]; exact hx.2.2.2 U hUo⟩
          obtain ⟨L, hL, hs, hv⟩ := ihm G'.edgeFinset.card hE_lt V G' x hn le_rfl hx'
          exact ⟨L, fun p hp => ⟨(hL p hp).1,
            ⟨fun e he => (mem_deleteOneEdge_edgeFinset_iff.mp ((hL p hp).2.1.1 he)).1, (hL p hp).2.1.2⟩,
            (hL p hp).2.2⟩, hs, hv⟩
        push Not at hzero
        have hpos_e : ∀ e ∈ G.edgeFinset, 0 < x e := fun e he => lt_of_le_of_ne (hx.1 e) (Ne.symm (hzero e he))
        -- Reduction 2: some edge has `x e = 1` → delete its endpoints and apply outer IH!
        by_cases hone : ∃ e ∈ G.edgeFinset, x e = 1
        · obtain ⟨e₀, he₀, hx1⟩ := hone
          induction e₀ using Sym2.ind with | h u v =>
          have hne_uv : u ≠ v := sym2_mem_edgeFinset_ne he₀
          have hzero_inc : ∀ f ∈ G.edgeFinset, (u ∈ f ∨ v ∈ f) → f ≠ s(u, v) → False := fun f hf huv hne => by
            rcases huv with hu | hv
            · have hm1 : s(u, v) ∈ incidentEdges G u := mem_incidentEdges.mpr ⟨he₀, Sym2.mem_mk_left u v⟩
              have hm2 : f ∈ incidentEdges G u := mem_incidentEdges.mpr ⟨hf, hu⟩
              have hle : x s(u, v) + x f ≤ ∑ e ∈ incidentEdges G u, x e := by
                rw [← Finset.sum_pair hne.symm]
                exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
                  rcases Finset.mem_insert.mp he with rfl | h; exact hm1; rw [Finset.mem_singleton.mp h]; exact hm2)
                  (fun e _ _ => hx.1 e)
              linarith [hpos_e f hf, hx.2.2.1 u]
            · have hm1 : s(u, v) ∈ incidentEdges G v := mem_incidentEdges.mpr ⟨he₀, Sym2.mem_mk_right u v⟩
              have hm2 : f ∈ incidentEdges G v := mem_incidentEdges.mpr ⟨hf, hv⟩
              have hle : x s(u, v) + x f ≤ ∑ e ∈ incidentEdges G v, x e := by
                rw [← Finset.sum_pair hne.symm]
                exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
                  rcases Finset.mem_insert.mp he with rfl | h; exact hm1; rw [Finset.mem_singleton.mp h]; exact hm2)
                  (fun e _ _ => hx.1 e)
              linarith [hpos_e f hf, hx.2.2.1 v]
          let S : Finset V := {u, v}
          let GS := deleteVerts G S
          let xS : Sym2 {w : V // w ∉ S} → ℝ := fun e => x (Sym2.map Subtype.val e)
          have hcard_lt : Fintype.card {w : V // w ∉ S} < n := by
            rw [card_vertDel, Finset.card_pair hne_uv]; omega
          have hxS : InPMPolytope GS xS :=
            ⟨fun e => hx.1 _,
             fun e he => hx.2.1 _ (by
               induction e using Sym2.ind with | h a b =>
               rw [sym2_map_pair_eq, mem_edgeFinset_adj]
               exact fun h => he (mem_edgeFinset_adj.mpr h)),
             fun w => by
               rw [← hx.2.2.1 w.1, sum_incidentEdges_eq_sum_neighborFinset, sum_incidentEdges_eq_sum_neighborFinset]
               refine Finset.sum_bij (fun y _ => y.1)
                 (fun y hy => (SimpleGraph.mem_neighborFinset G w.1 y.1).mpr ((SimpleGraph.mem_neighborFinset GS w y).mp hy))
                 (fun _ _ _ _ h => Subtype.ext h)
                 (fun y hy => by
                   have hadj := (SimpleGraph.mem_neighborFinset G w.1 y).mp hy
                   have hyS : y ∉ S := fun h => by
                     rcases Finset.mem_insert.mp h with rfl | h'
                     · exact hzero_inc s(w.1, y) (mem_edgeFinset_adj.mpr hadj) (Or.inl (Sym2.mem_mk_right _ _))
                         (fun eq => by rcases Sym2.eq_iff.mp eq with ⟨ha, _⟩ | ⟨ha, _⟩; exact w.2 (by simp [S, ha]); exact w.2 (by simp [S, ha]))
                     · rw [Finset.mem_singleton.mp h'] at hadj
                       exact hzero_inc s(w.1, v) (mem_edgeFinset_adj.mpr hadj) (Or.inr (Sym2.mem_mk_right _ _))
                         (fun eq => by rcases Sym2.eq_iff.mp eq with ⟨ha, _⟩ | ⟨ha, _⟩; exact w.2 (by simp [S, ha]); exact w.2 (by simp [S, ha]))
                   exact ⟨⟨y, hyS⟩, (SimpleGraph.mem_neighborFinset GS w ⟨y, hyS⟩).mpr hadj, rfl⟩)
                 (fun _ _ => rfl),
             fun T hTo => by
               have hsum_eq : ∑ e ∈ cutEdges GS T, xS e = ∑ e ∈ cutEdges G (T.image Subtype.val), x e :=
                 Finset.sum_bij (fun e _ => Sym2.map Subtype.val e)
                   (fun e he => by
                     obtain ⟨heS, a, haT, b, hbT, rfl⟩ := mem_cutEdges.mp he
                     exact mem_cutEdges.mpr ⟨(mem_edgeFinset_adj (G := G)).mpr ((mem_edgeFinset_adj (G := GS)).mp heS),
                       a.1, Finset.mem_image.mpr ⟨a, haT, rfl⟩,
                       b.1, fun hm => by
                         obtain ⟨b', hb', hbb⟩ := Finset.mem_image.mp hm
                         exact hbT ((Subtype.ext hbb) ▸ hb'), sym2_map_pair_eq _ _ _⟩)
                   (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h)
                   (fun e he => by
                     obtain ⟨heG, a, ha, b, hb, rfl⟩ := mem_cutEdges.mp he
                     obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
                     have hbS : b ∉ S := fun h => by
                       rcases Finset.mem_insert.mp h with rfl | h'
                       · exact hzero_inc s(a'.1, b) heG (Or.inl (Sym2.mem_mk_right _ _))
                           (fun eq => by rcases Sym2.eq_iff.mp eq with ⟨ha, _⟩ | ⟨ha, _⟩; exact a'.2 (by simp [S, ha]); exact a'.2 (by simp [S, ha]))
                       · rw [Finset.mem_singleton.mp h'] at heG
                         exact hzero_inc s(a'.1, v) heG (Or.inr (Sym2.mem_mk_right _ _))
                           (fun eq => by rcases Sym2.eq_iff.mp eq with ⟨ha, _⟩ | ⟨ha, _⟩; exact a'.2 (by simp [S, ha]); exact a'.2 (by simp [S, ha]))
                     exact ⟨s(a', ⟨b, hbS⟩), mem_cutEdges.mpr ⟨(mem_edgeFinset_adj (G := GS)).mpr ((mem_edgeFinset_adj (G := G)).mp heG),
                       a', ha', ⟨b, hbS⟩, fun hm => hb (Finset.mem_image.mpr ⟨⟨b, hbS⟩, hm, rfl⟩), rfl⟩, rfl⟩)
                   (fun _ _ => rfl)
               rw [hsum_eq]
               exact hx.2.2.2 _ (by rwa [Finset.card_image_of_injective _ Subtype.val_injective])⟩
          obtain ⟨L, hL, hs, hv⟩ := ihn _ hcard_lt _ _ GS xS le_rfl le_rfl hxS
          refine ⟨L.map (fun p => (p.1, insert s(u, v) (liftDelMatching S p.2))), ?_, ?_, ?_⟩
          · intro p hp
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            obtain ⟨hq_nn, hq_pm⟩ := hL q hq
            have hl := liftDelMatching_isMatching (U := S) hq_pm.1
            have hm := hl.insert_edge (mem_edgeFinset_adj.mp he₀)
              (liftDelMatching_avoids (by simp [S])) (liftDelMatching_avoids (by simp [S]))
            refine ⟨hq_nn, hm, fun w => ?_⟩
            by_cases hwS : w ∈ S
            · exact ⟨s(u, v), Finset.mem_insert_self _ _, by simpa [S, Sym2.mem_iff] using hwS⟩
            · obtain ⟨f, hf, hwf⟩ := liftDelMatching_covered (U := S) (x := ⟨w, hwS⟩).mpr (hq_pm.2 ⟨w, hwS⟩)
              exact ⟨f, Finset.mem_insert_of_mem hf, hwf⟩
          · rw [List.map_map]; exact hs
          · intro f
            rw [List.map_map]
            by_cases hf : f = s(u, v)
            · subst hf
              have : (L.map (((fun p => p.1 * matchingIndicator p.2 s(u, v)) ∘
                  fun p => (p.1, insert s(u, v) (liftDelMatching S p.2))))).sum = (L.map Prod.fst).sum := by
                congr 1; refine List.map_congr_left fun q _ => by simp [matchingIndicator]
              rw [this, hs, hx1]
            · by_cases hfS : ∀ w ∈ f, w ∉ S
              · induction f using Sym2.ind with | h a b =>
                have haS : a ∉ S := hfS a (Sym2.mem_mk_left _ _)
                have hbS : b ∉ S := hfS b (Sym2.mem_mk_right _ _)
                have hmap_eq : (L.map (((fun p => p.1 * matchingIndicator p.2 s(a, b)) ∘
                    fun p => (p.1, insert s(u, v) (liftDelMatching S p.2))))).sum =
                    (L.map (fun q => q.1 * matchingIndicator q.2 s(⟨a, haS⟩, ⟨b, hbS⟩))).sum := by
                  congr 1; refine List.map_congr_left fun q _ => ?_
                  simp only [Function.comp_apply, matchingIndicator, Finset.mem_insert, hf, false_or]
                  have hiff : s(a, b) ∈ liftDelMatching S q.2 ↔ s(⟨a, haS⟩, ⟨b, hbS⟩) ∈ q.2 := by
                    simp only [liftDelMatching, Finset.mem_image]
                    constructor
                    · rintro ⟨g, hg, heq⟩
                      have : Sym2.map Subtype.val (s(⟨a, haS⟩, ⟨b, hbS⟩) : Sym2 {w : V // w ∉ S}) = Sym2.map Subtype.val g := by
                        simpa [sym2_map_pair_eq] using heq.symm
                      rwa [← Sym2.map.injective Subtype.val_injective this] at hg
                    · intro hm; exact ⟨s(⟨a, haS⟩, ⟨b, hbS⟩), hm, rfl⟩
                  simp only [hiff]
                rw [hmap_eq, hv]; rfl
              · push Not at hfS; obtain ⟨w, hwf, hwS⟩ := hfS
                have h0_l : (L.map (((fun p => p.1 * matchingIndicator p.2 f) ∘
                    fun p => (p.1, insert s(u, v) (liftDelMatching S p.2))))).sum = 0 :=
                  List.sum_eq_zero fun r hr => by
                    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
                    have hnf : f ∉ liftDelMatching S q.2 := fun hm =>
                      liftDelMatching_avoids hwS ⟨f, hm, hwf⟩
                    simp [matchingIndicator, hf, hnf]
                rw [h0_l]
                by_cases hfG : f ∈ G.edgeFinset
                · exfalso; exact hzero_inc f hfG (by
                    rcases Finset.mem_insert.mp hwS with rfl | h'
                    · exact Or.inl hwf
                    · exact Or.inr (Finset.mem_singleton.mp h' ▸ hwf)) hf
                · exact (hx.2.1 f hfG).symm
        push Not at hone
        have hlt1_e : ∀ e ∈ G.edgeFinset, x e < 1 := fun e he => by
          induction e using Sym2.ind with | h a b =>
          have hle1 : x s(a, b) ≤ 1 :=
            (Finset.single_le_sum (fun f _ => hx.1 f) (mem_incidentEdges.mpr ⟨he, Sym2.mem_mk_left _ _⟩)).trans (le_of_eq (hx.2.2.1 a))
          exact lt_of_le_of_ne hle1 (hone s(a, b) he)
        -- Check for a tight nontrivial odd cut `U` (`3 ≤ |U|`, `3 ≤ |Uᶜ|`).
        by_cases htight : ∃ U : Finset V, Odd U.card ∧ 3 ≤ U.card ∧ 3 ≤ Uᶜ.card ∧ ∑ e ∈ cutEdges G U, x e = 1
        · obtain ⟨U, hUo, hU3, hUc3, hUt⟩ := htight
          exact hcase_tight U hUo hU3 hUc3 hUt
        push Not at htight
        have hstrict_odd : ∀ U : Finset V, Odd U.card → 3 ≤ U.card → 3 ≤ Uᶜ.card →
            1 < ∑ e ∈ cutEdges G U, x e := fun U hUo hU3 hUc3 =>
          lt_of_le_of_ne (hx.2.2.2 U hUo) (Ne.symm (htight U hUo hU3 hUc3))
        -- Every vertex has degree `≥ 2`, so `|E| ≥ |V|`!
        have hdeg_ge2 : ∀ v : V, 2 ≤ G.degree v := fun v => by
          rw [← card_filter_eq_degree_of_edgeSet rfl v]
          by_contra hlt2
          have hle1 : (G.edgeFinset.filter (fun e => v ∈ e)).card ≤ 1 := by omega
          rcases Nat.eq_zero_or_pos (G.edgeFinset.filter (fun e => v ∈ e)).card with h0 | hpos
          · have hemp : incidentEdges G v = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro e he
              have := (Finset.card_pos (s := G.edgeFinset.filter (fun e => v ∈ e))).mpr
                ⟨e, Finset.mem_filter.mpr ⟨(mem_incidentEdges.mp he).1, (mem_incidentEdges.mp he).2⟩⟩
              omega
            have := hx.2.2.1 v; rw [hemp, Finset.sum_empty] at this; linarith
          · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp (show (G.edgeFinset.filter (fun e => v ∈ e)).card = 1 by omega)
            have hmem : e₀ ∈ G.edgeFinset.filter (fun e => v ∈ e) := by rw [he₀]; simp
            have h1 := hx.2.2.1 v
            have hinc : incidentEdges G v = {e₀} := he₀
            rw [hinc, Finset.sum_singleton] at h1
            linarith [hlt1_e e₀ (Finset.mem_filter.mp hmem).1]
        have hE_ge_V : Fintype.card V ≤ G.edgeFinset.card := by
          have hhs := G.sum_degrees_eq_twice_card_edges
          have hlb : 2 * Fintype.card V ≤ ∑ v : V, G.degree v := by
            calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
              _ ≤ _ := Finset.sum_le_sum fun v _ => hdeg_ge2 v
          omega
        have hne_V : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        -- Obtain nonzero circulation `d` in the kernel of vertex–edge incidence!
        have hex_d : ∃ d : Sym2 V → ℝ,
            (∃ e ∈ G.edgeFinset, d e ≠ 0) ∧
            (∀ e : Sym2 V, e ∉ G.edgeFinset → d e = 0) ∧
            (∀ v : V, ∑ e ∈ incidentEdges G v, d e = 0) := by
          by_cases hgt : Fintype.card V < G.edgeFinset.card
          · exact exists_nonzero_ker_deg hgt
          · have heq_EV : G.edgeFinset.card = Fintype.card V := by omega
            have hdeg2 : ∀ v : V, G.degree v = 2 := fun v => by
              by_contra hne2
              have hgt2 : 3 ≤ G.degree v := by have := hdeg_ge2 v; omega
              have hhs := G.sum_degrees_eq_twice_card_edges
              have hlb : 2 * Fintype.card V + 1 ≤ ∑ w : V, G.degree w := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
                have hrest : 2 * (Fintype.card V - 1) ≤ ∑ w ∈ Finset.univ.erase v, G.degree w := by
                  calc _ = ∑ _w ∈ Finset.univ.erase v, 2 := by simp [Finset.card_erase_of_mem, mul_comm]
                    _ ≤ _ := Finset.sum_le_sum fun w _ => hdeg_ge2 w
                have := Fintype.card_pos_iff.mpr hne_V; omega
              omega
            exact exists_even_cycle_ker_deg hdeg2 (fun U hUo => by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have := hx.2.2.2 U hUo; rw [hemp, Finset.sum_empty] at this; linarith) hne_V.some
        obtain ⟨d, ⟨e₀, he₀, hd₀⟩, hd_supp, hd_ker⟩ := hex_d
        -- Walk in direction `+s * d` (`s ∈ {1, -1}`) to first boundary hit (`x e = 0` or tight odd cut)!
        let oddNontriv : Finset (Finset V) := Finset.univ.filter (fun U => Odd U.card ∧ 3 ≤ U.card ∧ 3 ≤ Uᶜ.card)
        have hstep_dir : ∀ (d' : Sym2 V → ℝ),
            (∃ e ∈ G.edgeFinset, d' e ≠ 0) →
            (∀ e : Sym2 V, e ∉ G.edgeFinset → d' e = 0) →
            (∀ v : V, ∑ e ∈ incidentEdges G v, d' e = 0) →
            ∃ t : ℝ, 0 < t ∧
              InPMPolytope G (fun e => x e + t * d' e) ∧
              ((∃ e ∈ G.edgeFinset, x e + t * d' e = 0) ∨
               (∃ U ∈ oddNontriv, ∑ e ∈ cutEdges G U, (x e + t * d' e) = 1)) := by
          intro d' ⟨e₁, he₁, hd₁⟩ hds hdk
          -- Some edge in `G.edgeFinset` has `d' e < 0` (since `∑_{e ∋ v} d' e = 0`).
          have hex_neg : ∃ e ∈ G.edgeFinset, d' e < 0 := by
            by_cases hneg : d' e₁ < 0
            · exact ⟨e₁, he₁, hneg⟩
            · have hpos1 : 0 < d' e₁ := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hd₁)
              induction e₁ using Sym2.ind with | h u v =>
              by_contra hno; push Not at hno
              have hsum0 := hdk u
              have hpos_sum : 0 < ∑ e ∈ incidentEdges G u, d' e := by
                have hm : s(u, v) ∈ incidentEdges G u := mem_incidentEdges.mpr ⟨he₁, Sym2.mem_mk_left u v⟩
                rw [← Finset.add_sum_erase _ _ hm]
                have hnn : 0 ≤ ∑ e ∈ (incidentEdges G u).erase s(u, v), d' e :=
                  Finset.sum_nonneg fun e he => hno e (mem_incidentEdges.mp (Finset.mem_of_mem_erase he)).1
                linarith
              linarith
          let badE := G.edgeFinset.filter (fun e => d' e < 0)
          let badU := oddNontriv.filter (fun U => ∑ e ∈ cutEdges G U, d' e < 0)
          let cand : Finset ℝ :=
            badE.image (fun e => x e / (-d' e)) ∪ badU.image (fun U => (∑ e ∈ cutEdges G U, x e - 1) / (-(∑ e ∈ cutEdges G U, d' e)))
          have hcand_ne : cand.Nonempty := by
            obtain ⟨en, hen⟩ := hex_neg
            exact ⟨x en / (-d' en), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨en, Finset.mem_filter.mpr ⟨hen.1, hen.2⟩, rfl⟩)⟩
          let t := cand.min' hcand_ne
          have ht_mem : t ∈ cand := Finset.min'_mem cand hcand_ne
          have ht_pos : 0 < t := by
            rcases Finset.mem_union.mp ht_mem with hE | hU
            · obtain ⟨e, he, ht_eq⟩ := Finset.mem_image.mp hE
              obtain ⟨heG, hdn⟩ := Finset.mem_filter.mp he
              rw [← ht_eq]; exact div_pos (hpos_e e heG) (by linarith)
            · obtain ⟨U, hU', ht_eq⟩ := Finset.mem_image.mp hU
              obtain ⟨hUn, hdn⟩ := Finset.mem_filter.mp hU'
              obtain ⟨_, hUo, hU3, hUc3⟩ := Finset.mem_filter.mp hUn
              rw [← ht_eq]; exact div_pos (by linarith [hstrict_odd U hUo hU3 hUc3]) (by linarith)
          have hP_new : InPMPolytope G (fun e => x e + t * d' e) := by
            refine ⟨fun e => ?_, fun e he => by simp [hx.2.1 e he, hds e he],
              fun v => by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hx.2.2.1 v, hdk v]; ring,
              fun U hUo => ?_⟩
            · by_cases heG : e ∈ G.edgeFinset
              · by_cases hdn : d' e < 0
                · have hle : t ≤ x e / (-d' e) :=
                    Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heG, hdn⟩, rfl⟩))
                  have := (le_div_iff₀ (show 0 < -d' e by linarith)).mp hle; linarith
                · nlinarith [hx.1 e]
              · simp [hx.2.1 e heG, hds e heG]
            · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              by_cases hU3 : 3 ≤ U.card
              · by_cases hUc3 : 3 ≤ Uᶜ.card
                · by_cases hdn : ∑ e ∈ cutEdges G U, d' e < 0
                  · have hle : t ≤ (∑ e ∈ cutEdges G U, x e - 1) / (-(∑ e ∈ cutEdges G U, d' e)) :=
                      Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.mem_image.mpr
                        ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUo, hU3, hUc3⟩, hdn⟩, rfl⟩))
                    have := (le_div_iff₀ (show 0 < -(∑ e ∈ cutEdges G U, d' e) by linarith)).mp hle; linarith
                  · nlinarith [hx.2.2.2 U hUo]
                · -- `Uᶜ.card = 1` (since `Uᶜ` is odd and `< 3`).
                  have hUc1 : Uᶜ.card = 1 := by
                    have hcc := Finset.card_compl U; obtain ⟨a, ha⟩ := hV_even; obtain ⟨b, hb⟩ := hUo
                    have hle : U.card ≤ Fintype.card V := Finset.card_le_univ U
                    omega
                  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hUc1
                  have hcut_w : ∀ f : Sym2 V → ℝ, ∑ e ∈ cutEdges G U, f e = ∑ e ∈ incidentEdges G w, f e := fun f => by
                    rw [← pmPolytope_cut_eq_symm_compl f U, hw]; congr 1; ext e
                    simp only [mem_cutEdges, Finset.mem_singleton, mem_incidentEdges]
                    constructor
                    · rintro ⟨he, a, rfl, _, _, rfl⟩; exact ⟨he, Sym2.mem_mk_left _ _⟩
                    · rintro ⟨he, hm⟩; induction e using Sym2.ind with | h a b =>
                      have hne := sym2_mem_edgeFinset_ne he
                      rcases Sym2.mem_iff.mp hm with rfl | rfl
                      · exact ⟨he, w, rfl, b, hne.symm, rfl⟩
                      · exact ⟨he, w, rfl, a, hne, Sym2.eq_swap⟩
                  rw [hcut_w x, hcut_w d', hx.2.2.1 w, hdk w]; linarith
              · have hU1 : U.card = 1 := by obtain ⟨b, hb⟩ := hUo; omega
                obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hU1
                have hcut_w : ∀ f : Sym2 V → ℝ, ∑ e ∈ cutEdges G U, f e = ∑ e ∈ incidentEdges G w, f e := fun f => by
                  rw [hw]; congr 1; ext e
                  simp only [mem_cutEdges, Finset.mem_singleton, mem_incidentEdges]
                  constructor
                  · rintro ⟨he, a, rfl, _, _, rfl⟩; exact ⟨he, Sym2.mem_mk_left _ _⟩
                  · rintro ⟨he, hm⟩; induction e using Sym2.ind with | h a b =>
                    have hne := sym2_mem_edgeFinset_ne he
                    rcases Sym2.mem_iff.mp hm with rfl | rfl
                    · exact ⟨he, w, rfl, b, hne.symm, rfl⟩
                    · exact ⟨he, w, rfl, a, hne, Sym2.eq_swap⟩
                rw [hcut_w x, hcut_w d', hx.2.2.1 w, hdk w]; linarith
          refine ⟨t, ht_pos, hP_new, ?_⟩
          rcases Finset.mem_union.mp ht_mem with hE | hU
          · obtain ⟨e, he, ht_eq⟩ := Finset.mem_image.mp hE
            obtain ⟨heG, hdn⟩ := Finset.mem_filter.mp he
            left; refine ⟨e, heG, ?_⟩
            have hne0 : -d' e ≠ 0 := by linarith
            calc x e + t * d' e = x e - (x e / (-d' e)) * (-d' e) := by rw [ht_eq.symm]; ring
              _ = x e - x e := by rw [div_mul_cancel₀ _ hne0]
              _ = 0 := sub_self _
          · obtain ⟨U, hU', ht_eq⟩ := Finset.mem_image.mp hU
            obtain ⟨hUn, hdn⟩ := Finset.mem_filter.mp hU'
            right; refine ⟨U, hUn, ?_⟩
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            have hne0 : -(∑ e ∈ cutEdges G U, d' e) ≠ 0 := by linarith
            calc ∑ e ∈ cutEdges G U, x e + t * ∑ e ∈ cutEdges G U, d' e
                = ∑ e ∈ cutEdges G U, x e - ((∑ e ∈ cutEdges G U, x e - 1) / (-(∑ e ∈ cutEdges G U, d' e))) * (-(∑ e ∈ cutEdges G U, d' e)) := by
                    rw [ht_eq.symm]; ring
              _ = ∑ e ∈ cutEdges G U, x e - (∑ e ∈ cutEdges G U, x e - 1) := by rw [div_mul_cancel₀ _ hne0]
              _ = 1 := by ring
        obtain ⟨t₁, ht₁, hx₁P, hx₁B⟩ := hstep_dir d ⟨e₀, he₀, hd₀⟩ hd_supp hd_ker
        obtain ⟨t₂, ht₂, hx₂P, hx₂B⟩ := hstep_dir (fun e => -d e)
          ⟨e₀, he₀, by simp [hd₀]⟩ (fun e he => by simp [hd_supp e he])
          (fun v => by simp [Finset.sum_neg_distrib, hd_ker v])
        have hsolve_bdry : ∀ y : Sym2 V → ℝ, InPMPolytope G y →
            ((∃ e ∈ G.edgeFinset, y e = 0) ∨ (∃ U ∈ oddNontriv, ∑ e ∈ cutEdges G U, y e = 1)) →
            IsConvCombOfPM G y := fun y hyP hyB => by
          rcases hyB with ⟨e, he, hy0⟩ | ⟨U, hUn, hyt⟩
          · -- Reuse inner IH by deleting `e`!
            let G' := deleteOneEdge G e
            have hE_lt : G'.edgeFinset.card < m :=
              lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨fun f hf => (mem_deleteOneEdge_edgeFinset_iff.mp hf).1,
                 fun heq => (mem_deleteOneEdge_edgeFinset_iff.mp (heq ▸ he)).2 rfl⟩)) hm
            have hy' : InPMPolytope G' y :=
              ⟨hyP.1, fun f hf => by
                by_cases hfG : f ∈ G.edgeFinset
                · have : f = e := by by_contra hne; exact hf (mem_deleteOneEdge_edgeFinset_iff.mpr ⟨hfG, hne⟩)
                  rw [this, hy0]
                · exact hyP.2.1 f hfG,
               fun v => by
                 rw [← hyP.2.2.1 v]
                 refine Finset.sum_subset (fun f hf => by
                   obtain ⟨hf', hv⟩ := mem_incidentEdges.mp hf
                   exact mem_incidentEdges.mpr ⟨(mem_deleteOneEdge_edgeFinset_iff.mp hf').1, hv⟩) fun f hf hnot => by
                   obtain ⟨hfG, hv⟩ := mem_incidentEdges.mp hf
                   have : f = e := by by_contra hne; exact hnot (mem_incidentEdges.mpr ⟨mem_deleteOneEdge_edgeFinset_iff.mpr ⟨hfG, hne⟩, hv⟩)
                   rw [this, hy0],
               fun U hUo => by
                 have heq : ∑ f ∈ cutEdges G' U, y f = ∑ f ∈ cutEdges G U, y f :=
                   Finset.sum_subset (fun f hf => by
                     obtain ⟨hf', a, ha, b, hb, rfl⟩ := mem_cutEdges.mp hf
                     exact mem_cutEdges.mpr ⟨(mem_deleteOneEdge_edgeFinset_iff.mp hf').1, a, ha, b, hb, rfl⟩) fun f hf hnot => by
                     obtain ⟨hfG, a, ha, b, hb, rfl⟩ := mem_cutEdges.mp hf
                     have : s(a, b) = e := by by_contra hne; exact hnot (mem_cutEdges.mpr ⟨mem_deleteOneEdge_edgeFinset_iff.mpr ⟨hfG, hne⟩, a, ha, b, hb, rfl⟩)
                     rw [this, hy0]
                 rw [heq]; exact hyP.2.2.2 U hUo⟩
            obtain ⟨L, hL, hs, hv⟩ := ihm G'.edgeFinset.card hE_lt V G' y hn le_rfl hy'
            exact ⟨L, fun p hp => ⟨(hL p hp).1,
              ⟨fun f hf => (mem_deleteOneEdge_edgeFinset_iff.mp ((hL p hp).2.1.1 hf)).1, (hL p hp).2.1.2⟩,
              (hL p hp).2.2⟩, hs, hv⟩
          · obtain ⟨_, hUo, hU3, hUc3⟩ := Finset.mem_filter.mp hUn
            have hc1 : Fintype.card ({v : V // v ∉ U} ⊕ Unit) < n := by
              rw [Fintype.card_sum, card_vertDel, Fintype.card_unit]; omega
            have hc2 : Fintype.card ({v : V // v ∉ Uᶜ} ⊕ Unit) < n := by
              rw [Fintype.card_sum, card_vertDel, Fintype.card_unit]; have := Finset.card_compl U; omega
            have hUc_odd : Odd Uᶜ.card := by
              have := Finset.card_compl U; obtain ⟨a, ha⟩ := hV_even; obtain ⟨b, hb⟩ := hUo; exact ⟨a - b - 1, by omega⟩
            exact combine_shrunk_PM_conv hyP.1 hyP.2.1
              (ihn _ hc1 _ _ (shrinkGraph G U) (shrinkVec U y) le_rfl le_rfl (shrinkVec_inPMPolytope hyP hUo hyt))
              (ihn _ hc2 _ _ (shrinkGraph G Uᶜ) (shrinkVec Uᶜ y) le_rfl le_rfl
                (shrinkVec_inPMPolytope hyP hUc_odd (by rw [pmPolytope_cut_eq_symm_compl]; exact hyt)))
        have hconv1 := hsolve_bdry _ hx₁P hx₁B
        have hconv2 := hsolve_bdry _ hx₂P hx₂B
        let α := t₂ / (t₁ + t₂)
        have hsum_pos : 0 < t₁ + t₂ := by linarith
        have hα0 : 0 ≤ α := div_nonneg (le_of_lt ht₂) (le_of_lt hsum_pos)
        have hα1 : α ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
        have hmix := isConvCombOfPM_mix hα0 hα1 hconv1 hconv2
        have hEq : (fun e => α * (x e + t₁ * d e) + (1 - α) * (x e + t₂ * (-d e))) = x := by
          funext e; dsimp only [α]; field_simp [ne_of_gt hsum_pos]; ring
        exact Eq.mp (congrArg (IsConvCombOfPM G) hEq) hmix
  exact fun V _ _ G x hx => hlex (Fintype.card V) G.edgeFinset.card V G x le_rfl le_rfl hx

/-- Doubled graph for reducing the general matching polytope to the perfect matching polytope:
two disjoint copies of `G` joined by cross edges `s(inl v, inr v)`. -/
def doubleMatchGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr u, Sum.inr v => G.Adj u v
    | Sum.inl u, Sum.inr v => u = v
    | Sum.inr u, Sum.inl v => u = v
  symm := ⟨by intro x y h; cases x <;> cases y <;> first | exact G.symm.symm _ _ h | exact h.symm⟩
  loopless := ⟨by intro x h; cases x <;> exact G.loopless.irrefl _ h⟩

/-- **Edmonds's Matching Polytope Theorem (1965):**
Every point `x` in `InBlossomPolytope G` is a convex combination of integral matchings of `G`
(and hence lies in `convexHull ℝ` of the matching indicator vectors). -/
theorem mem_conv_matchings_iff_inBlossomPolytope (G : SimpleGraph V) (x : Sym2 V → ℝ) :
    IsConvCombOfMatching G x ↔ InBlossomPolytope G x := by
  constructor
  · rintro ⟨L, hL, hsum, hval⟩
    refine ⟨⟨fun e => (by
              rw [← hval e]
              exact List.sum_nonneg fun r hr => by
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
                exact mul_nonneg (hL p hp).1 ((isMatching_mem_blossomPolytope (hL p hp).2).1.1 e)),
            fun e he => (by
              rw [← hval e]
              exact List.sum_eq_zero fun r hr => by
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
                rw [(isMatching_mem_blossomPolytope (hL p hp).2).1.2.1 e he, mul_zero]),
            fun v => ?_⟩, fun U hU => ?_⟩
    · calc ∑ e ∈ incidentEdges G v, x e
          = ∑ e ∈ incidentEdges G v, (L.map (fun p => p.1 * matchingIndicator p.2 e)).sum :=
              Finset.sum_congr rfl fun e _ => (hval e).symm
        _ = (L.map (fun p => p.1 * ∑ e ∈ incidentEdges G v, matchingIndicator p.2 e)).sum := by
              clear hL hsum hval
              induction L with | nil => simp | cons p ps ih =>
                simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [ih]
        _ ≤ (L.map (fun p => p.1 * 1)).sum :=
              list_sum_le_sum_of_forall_le_map fun p hp =>
                mul_le_mul_of_nonneg_left ((isMatching_mem_blossomPolytope (hL p hp).2).1.2.2 v) (hL p hp).1
        _ = 1 := by simpa using hsum
    · calc ∑ e ∈ innerEdges G U, x e
          = ∑ e ∈ innerEdges G U, (L.map (fun p => p.1 * matchingIndicator p.2 e)).sum :=
              Finset.sum_congr rfl fun e _ => (hval e).symm
        _ = (L.map (fun p => p.1 * ∑ e ∈ innerEdges G U, matchingIndicator p.2 e)).sum := by
              clear hL hsum hval
              induction L with | nil => simp | cons p ps ih =>
                simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [ih]
        _ ≤ (L.map (fun p => p.1 * ((U.card / 2 : ℕ) : ℝ))).sum :=
              list_sum_le_sum_of_forall_le_map fun p hp =>
                mul_le_mul_of_nonneg_left ((isMatching_mem_blossomPolytope (hL p hp).2).2 U hU) (hL p hp).1
        _ = ((U.card / 2 : ℕ) : ℝ) := by
              have : (L.map (fun p => p.1 * ((U.card / 2 : ℕ) : ℝ))).sum =
                  (L.map Prod.fst).sum * ((U.card / 2 : ℕ) : ℝ) := by
                clear hL hsum hval
                induction L with | nil => simp | cons p ps ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
              rw [this, hsum, one_mul]
  · intro hx
    -- Lift `x` into `InPMPolytope (doubleMatchGraph G)`!
    let xD : Sym2 (V ⊕ V) → ℝ := Sym2.lift ⟨fun a b => match a, b with
      | Sum.inl u, Sum.inl v => x s(u, v)
      | Sum.inr u, Sum.inr v => x s(u, v)
      | Sum.inl u, Sum.inr v => if u = v then 1 - ∑ e ∈ incidentEdges G u, x e else 0
      | Sum.inr u, Sum.inl v => if u = v then 1 - ∑ e ∈ incidentEdges G u, x e else 0,
      fun a b => by
        cases a with
        | inl u => cases b with
          | inl v => dsimp only; rw [Sym2.eq_swap]
          | inr v => dsimp only; by_cases h : u = v <;> simp [h, eq_comm]
        | inr u => cases b with
          | inl v => dsimp only; by_cases h : u = v <;> simp [h, eq_comm]
          | inr v => dsimp only; rw [Sym2.eq_swap]⟩
    have hxD_deg : ∀ z : V ⊕ V, ∑ e ∈ incidentEdges (doubleMatchGraph G) z, xD e = 1 := by
      intro z; rw [sum_incidentEdges_eq_sum_neighborFinset]
      cases z with
      | inl u =>
        have hnb : (doubleMatchGraph G).neighborFinset (Sum.inl u) =
            insert (Sum.inr u) ((G.neighborFinset u).image Sum.inl) := by
          ext w; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
          cases w with
          | inl a => simp [doubleMatchGraph, SimpleGraph.mem_neighborFinset]
          | inr a => simp [doubleMatchGraph, eq_comm]
        rw [hnb, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
        simp only [xD, Sym2.lift_mk, ↓reduceIte]
        rw [← sum_incidentEdges_eq_sum_neighborFinset]; ring
      | inr u =>
        have hnb : (doubleMatchGraph G).neighborFinset (Sum.inr u) =
            insert (Sum.inl u) ((G.neighborFinset u).image Sum.inr) := by
          ext w; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
          cases w with
          | inl a => simp [doubleMatchGraph, eq_comm]
          | inr a => simp [doubleMatchGraph, SimpleGraph.mem_neighborFinset]
        rw [hnb, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
        simp only [xD, Sym2.lift_mk, ↓reduceIte]
        rw [← sum_incidentEdges_eq_sum_neighborFinset]; ring
    have hxD_P : InPMPolytope (doubleMatchGraph G) xD := by
      refine ⟨fun e => by
          induction e using Sym2.ind with | h a b =>
          cases a with
          | inl u => cases b with
            | inl v => exact hx.1.1 s(u, v)
            | inr v => dsimp only [xD, Sym2.lift_mk]; split_ifs <;> linarith [hx.1.2.2 u]
          | inr u => cases b with
            | inl v => dsimp only [xD, Sym2.lift_mk]; split_ifs <;> linarith [hx.1.2.2 u]
            | inr v => exact hx.1.1 s(u, v),
        fun e he => by
          induction e using Sym2.ind with | h a b =>
          cases a with
          | inl u => cases b with
            | inl v => exact hx.1.2.1 _ (fun h => he ((mem_edgeFinset_adj (G := doubleMatchGraph G)).mpr ((mem_edgeFinset_adj (G := G)).mp h)))
            | inr v => simp only [xD, Sym2.lift_mk]; exact ite_eq_right_iff.mpr fun h => False.elim (he (mem_edgeFinset_adj.mpr h))
          | inr u => cases b with
            | inl v => simp only [xD, Sym2.lift_mk]; exact ite_eq_right_iff.mpr fun h => False.elim (he (mem_edgeFinset_adj.mpr h))
            | inr v => exact hx.1.2.1 _ (fun h => he ((mem_edgeFinset_adj (G := doubleMatchGraph G)).mpr ((mem_edgeFinset_adj (G := G)).mp h))),
        hxD_deg, fun T hTo => ?_⟩
      -- The magic 5-line cancellation identity:
      -- `cut(T) = (|A'| - 2 x(E[A'])) + (|B'| - 2 x(E[B'])) + 2 x(E[I, V \ (A ∪ B)]) ≥ 1`!
      let A : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ T)
      let B : Finset V := Finset.univ.filter (fun v => Sum.inr v ∈ T)
      let I : Finset V := A ∩ B
      let A' : Finset V := A \ B
      let B' : Finset V := B \ A
      have hT_card : T.card = A.card + B.card := by
        have hTeq : T = A.image Sum.inl ∪ B.image Sum.inr := by
          ext z; cases z <;> simp [A, B]
        rw [hTeq, Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; intro z h1 h2; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h),
            Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_image_of_injective _ Sum.inr_injective]
      have hcut_eq : ∑ e ∈ cutEdges (doubleMatchGraph G) T, xD e =
          ∑ e ∈ cutEdges G A, x e + ∑ e ∈ cutEdges G B, x e +
          ∑ v ∈ A' ∪ B', (1 - ∑ e ∈ incidentEdges G v, x e) := by
        have hcut_part : cutEdges (doubleMatchGraph G) T =
            (cutEdges G A).image (Sym2.map Sum.inl) ∪
            (cutEdges G B).image (Sym2.map Sum.inr) ∪
            (A' ∪ B').image (fun v => s(Sum.inl v, Sum.inr v)) := by
          ext e; induction e using Sym2.ind with | h a b =>
          simp only [mem_cutEdges, Finset.mem_union, Finset.mem_image, A, B, A', B', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨he, p, hpT, q, hqT, heq⟩
            have hadj := mem_edgeFinset_adj.mp he
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            cases a <;> cases b
            · left; left; exact ⟨s(_, _), ⟨mem_edgeFinset_adj.mpr hadj, _, hpT, _, hqT, rfl⟩, rfl⟩
            · right; have : _ = _ := hadj; subst this; exact ⟨_, Or.inl ⟨hpT, hqT⟩, rfl⟩
            · right; have : _ = _ := hadj; subst this; exact ⟨_, Or.inr ⟨hpT, hqT⟩, Sym2.eq_swap⟩
            · left; right; exact ⟨s(_, _), ⟨mem_edgeFinset_adj.mpr hadj, _, hpT, _, hqT, rfl⟩, rfl⟩
            · left; left; exact ⟨s(_, _), ⟨mem_edgeFinset_adj.mpr hadj, _, hpT, _, hqT, Sym2.eq_swap⟩, rfl⟩
            · right; have : _ = _ := hadj; subst this; exact ⟨_, Or.inr ⟨hpT, hqT⟩, rfl⟩
            · right; have : _ = _ := hadj; subst this; exact ⟨_, Or.inl ⟨hpT, hqT⟩, Sym2.eq_swap⟩
            · left; right; exact ⟨s(_, _), ⟨mem_edgeFinset_adj.mpr hadj, _, hpT, _, hqT, Sym2.eq_swap⟩, rfl⟩
          · rintro ((⟨f, ⟨hf, u, hu, v, hv, rfl⟩, heq⟩ | ⟨f, ⟨hf, u, hu, v, hv, rfl⟩, heq⟩) | ⟨v, hv, heq⟩)
            · exact ⟨by rw [← heq, sym2_map_pair_eq, mem_edgeFinset_adj (G := doubleMatchGraph G)]; exact (mem_edgeFinset_adj (G := G)).mp hf,
                Sum.inl u, hu, Sum.inl v, hv, heq.symm⟩
            · exact ⟨by rw [← heq, sym2_map_pair_eq, mem_edgeFinset_adj (G := doubleMatchGraph G)]; exact (mem_edgeFinset_adj (G := G)).mp hf,
                Sum.inr u, hu, Sum.inr v, hv, heq.symm⟩
            · rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨by rw [← heq, mem_edgeFinset_adj]; rfl, Sum.inl v, h1, Sum.inr v, h2, heq.symm⟩
              · exact ⟨by rw [← heq, mem_edgeFinset_adj]; rfl, Sum.inr v, h1, Sum.inl v, h2, by rw [← heq, Sym2.eq_swap]⟩
        have hd1 : Disjoint ((cutEdges G A).image (Sym2.map Sum.inl)) ((cutEdges G B).image (Sym2.map Sum.inr)) := by
          rw [Finset.disjoint_left]; intro e h1 h2; obtain ⟨f₁, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨f₂, _, heq⟩ := Finset.mem_image.mp h2; induction f₁ using Sym2.ind with | h u₁ v₁ =>
          induction f₂ using Sym2.ind with | h u₂ v₂ =>
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        have hd2 : Disjoint ((cutEdges G A).image (Sym2.map Sum.inl) ∪ (cutEdges G B).image (Sym2.map Sum.inr))
            ((A' ∪ B').image (fun v => s(Sum.inl v, Sum.inr v))) := by
          rw [Finset.disjoint_left]; intro e h1 h2; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h2
          rcases Finset.mem_union.mp h1 with hL | hR
          · obtain ⟨f, _, heq⟩ := Finset.mem_image.mp hL
            induction f using Sym2.ind with | h x y =>
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
          · obtain ⟨f, _, heq⟩ := Finset.mem_image.mp hR
            induction f using Sym2.ind with | h x y =>
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
        rw [hcut_part, Finset.sum_union hd2, Finset.sum_union hd1,
            Finset.sum_image (fun _ _ _ _ h => Sym2.map.injective Sum.inl_injective h),
            Finset.sum_image (fun _ _ _ _ h => Sym2.map.injective Sum.inr_injective h),
            Finset.sum_image (fun v₁ _ v₂ _ h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact Sum.inl.inj h1; cases h1)]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun e _ => by induction e using Sym2.ind with | h u v => rfl
          · refine Finset.sum_congr rfl fun e _ => by induction e using Sym2.ind with | h u v => rfl
        · refine Finset.sum_congr rfl fun v _ => by simp [xD]
      -- Expand `cut(A) = deg(A) - 2 x(E[A])`, `cut(B) = deg(B) - 2 x(E[B])`, and cancel `A', B'` degrees!
      have hcut_expand : ∀ S : Finset V,
          ∑ e ∈ cutEdges G S, x e = (∑ v ∈ S, ∑ e ∈ incidentEdges G v, x e) - 2 * ∑ e ∈ innerEdges G S, x e := fun S => by
        have h := sum_incident_eq_two_inner_add_cut G S x; rw [nsmul_eq_mul] at h; norm_num at h; linarith
      have hA_part : A = A' ∪ I := by ext v; simp [A', I]; tauto
      have hB_part : B = B' ∪ I := by ext v; simp [B', I]; tauto
      have hAB_disj : Disjoint A' B' := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have hAI_disj : Disjoint A' I := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      have hBI_disj : Disjoint B' I := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
      have hsum_deg_cancel :
          ∑ e ∈ cutEdges G A, x e + ∑ e ∈ cutEdges G B, x e + ∑ v ∈ A' ∪ B', (1 - ∑ e ∈ incidentEdges G v, x e) =
          ((A'.card : ℝ) - 2 * ∑ e ∈ innerEdges G A', x e) +
          ((B'.card : ℝ) - 2 * ∑ e ∈ innerEdges G B', x e) +
          2 * ∑ e ∈ betweenEdges G I (A ∪ B)ᶜ, x e := by
        rw [hcut_expand A, hcut_expand B, Finset.sum_union hAB_disj, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        have hdegA : ∑ v ∈ A, ∑ e ∈ incidentEdges G v, x e =
            (∑ v ∈ A', ∑ e ∈ incidentEdges G v, x e) + ∑ v ∈ I, ∑ e ∈ incidentEdges G v, x e := by
          rw [hA_part, Finset.sum_union hAI_disj]
        have hdegB : ∑ v ∈ B, ∑ e ∈ incidentEdges G v, x e =
            (∑ v ∈ B', ∑ e ∈ incidentEdges G v, x e) + ∑ v ∈ I, ∑ e ∈ incidentEdges G v, x e := by
          rw [hB_part, Finset.sum_union hBI_disj]
        have hdegI : ∑ v ∈ I, ∑ e ∈ incidentEdges G v, x e =
            2 * ∑ e ∈ innerEdges G I, x e + ∑ e ∈ betweenEdges G I A', x e +
            ∑ e ∈ betweenEdges G I B', x e + ∑ e ∈ betweenEdges G I (A ∪ B)ᶜ, x e := by
          have h := sum_incident_eq_two_inner_add_cut G I x; rw [nsmul_eq_mul] at h; norm_num at h
          have hcutI : cutEdges G I = betweenEdges G I A' ∪ betweenEdges G I B' ∪ betweenEdges G I (A ∪ B)ᶜ := by
            ext e; simp only [mem_cutEdges, Finset.mem_union, mem_betweenEdges, A', B', I, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl]
            constructor
            · rintro ⟨he, u, ⟨huA, huB⟩, v, hvI, rfl⟩
              by_cases hvA : v ∈ A
              · exact Or.inl (Or.inl ⟨he, u, ⟨huA, huB⟩, v, ⟨hvA, fun hvB => hvI ⟨hvA, hvB⟩⟩, rfl⟩)
              · by_cases hvB : v ∈ B
                · exact Or.inl (Or.inr ⟨he, u, ⟨huA, huB⟩, v, ⟨hvB, hvA⟩, rfl⟩)
                · exact Or.inr ⟨he, u, ⟨huA, huB⟩, v, fun h' => h'.elim hvA hvB, rfl⟩
            · rintro ((⟨he, u, hu, v, hv, rfl⟩ | ⟨he, u, hu, v, hv, rfl⟩) | ⟨he, u, hu, v, hv, rfl⟩)
              · exact ⟨he, u, hu, v, fun h' => hv.2 h'.2, rfl⟩
              · exact ⟨he, u, hu, v, fun h' => hv.2 h'.1, rfl⟩
              · exact ⟨he, u, hu, v, fun h' => hv (Or.inl h'.1), rfl⟩
          have hd_b : ∀ S₁ S₂ : Finset V, Disjoint I S₁ → Disjoint I S₂ → Disjoint S₁ S₂ →
              Disjoint (betweenEdges G I S₁) (betweenEdges G I S₂) := fun S₁ S₂ d1 d2 d12 => by
            rw [Finset.disjoint_left]; intro e h1 h2
            obtain ⟨_, u₁, hu1, v₁, hv1, rfl⟩ := mem_betweenEdges.mp h1
            obtain ⟨_, u₂, hu2, v₂, hv2, heq⟩ := mem_betweenEdges.mp h2
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact Finset.disjoint_left.mp d12 hv1 (h ▸ hv2)
            · exact Finset.disjoint_left.mp d2 hu1 (h ▸ hv2)
          have hdisj_I_ABc : Disjoint I (A ∪ B)ᶜ := Finset.disjoint_left.mpr fun _ h1 h2 =>
            (Finset.mem_compl.mp h2) (Finset.mem_union_left _ (Finset.mem_inter.mp h1).1)
          rw [hcutI, Finset.sum_union (Finset.disjoint_union_left.mpr
                ⟨hd_b A' (A ∪ B)ᶜ hAI_disj.symm hdisj_I_ABc (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_compl.mp h2) (Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1)),
                 hd_b B' (A ∪ B)ᶜ hBI_disj.symm hdisj_I_ABc (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_compl.mp h2) (Finset.mem_union_right _ (Finset.mem_sdiff.mp h1).1))⟩),
              Finset.sum_union (hd_b A' B' hAI_disj.symm hBI_disj.symm hAB_disj)] at h
          linarith
        have hinner_split : ∀ S : Finset V, Disjoint S I →
            ∑ e ∈ innerEdges G (S ∪ I), x e =
            ∑ e ∈ innerEdges G S, x e + ∑ e ∈ innerEdges G I, x e + ∑ e ∈ betweenEdges G I S, x e := fun S hSI => by
          have hpart : innerEdges G (S ∪ I) = innerEdges G S ∪ innerEdges G I ∪ betweenEdges G I S := by
            ext e; induction e using Sym2.ind with | h u v =>
            simp only [mem_innerEdges, Finset.mem_union, mem_betweenEdges, Sym2.mem_iff]
            constructor
            · rintro ⟨he, hall⟩
              have hu := hall u (Or.inl rfl); have hv := hall v (Or.inr rfl)
              rcases hu with huS | huI <;> rcases hv with hvS | hvI
              · exact Or.inl (Or.inl ⟨he, fun _ hz => hz.elim (fun h => h ▸ huS) (fun h => h ▸ hvS)⟩)
              · exact Or.inr ⟨he, v, hvI, u, huS, Sym2.eq_swap⟩
              · exact Or.inr ⟨he, u, huI, v, hvS, rfl⟩
              · exact Or.inl (Or.inr ⟨he, fun _ hz => hz.elim (fun h => h ▸ huI) (fun h => h ▸ hvI)⟩)
            · rintro ((⟨he, hall⟩ | ⟨he, hall⟩) | ⟨he, a, ha, b, hb, heq⟩)
              · exact ⟨he, fun z hz => Or.inl (hall z hz)⟩
              · exact ⟨he, fun z hz => Or.inr (hall z hz)⟩
              · exact ⟨he, fun z hz => by
                  have hz' : z ∈ s(a, b) := heq ▸ Sym2.mem_iff.mpr hz
                  rcases Sym2.mem_iff.mp hz' with rfl | rfl; exact Or.inr ha; exact Or.inl hb⟩
          have hd1 : Disjoint (innerEdges G S) (innerEdges G I) := Finset.disjoint_left.mpr fun e h1 h2 => by
            induction e using Sym2.ind with | h u _ =>
            exact Finset.disjoint_left.mp hSI ((mem_innerEdges.mp h1).2 u (Sym2.mem_mk_left _ _))
              ((mem_innerEdges.mp h2).2 u (Sym2.mem_mk_left _ _))
          have hd2 : Disjoint (innerEdges G S ∪ innerEdges G I) (betweenEdges G I S) := Finset.disjoint_left.mpr fun e h1 h2 => by
            obtain ⟨_, u, huI, v, hvS, rfl⟩ := mem_betweenEdges.mp h2
            rcases Finset.mem_union.mp h1 with hS | hI
            · exact Finset.disjoint_left.mp hSI ((mem_innerEdges.mp hS).2 u (Sym2.mem_mk_left _ _)) huI
            · exact Finset.disjoint_left.mp hSI hvS ((mem_innerEdges.mp hI).2 v (Sym2.mem_mk_right _ _))
          rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
        rw [hdegA, hdegB, hdegI, hA_part, hB_part, hinner_split A' hAI_disj, hinner_split B' hBI_disj]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; ring
      -- Parity: `|A'| + |B'|` is odd, so one is odd (`|S| - 2 x(E[S]) ≥ 1`) and the other is even (`≥ 0`)!
      have hslack : ∀ S : Finset V, (if Odd S.card then (1 : ℝ) else 0) ≤ (S.card : ℝ) - 2 * ∑ e ∈ innerEdges G S, x e := fun S => by
        by_cases hSo : Odd S.card
        · simp only [hSo, ↓reduceIte]
          by_cases hS3 : 3 ≤ S.card
          · have h1 := hx.2 S (mem_oddSets.mpr ⟨hSo, hS3⟩)
            have h2 : (S.card : ℝ) = 2 * ((S.card / 2 : ℕ) : ℝ) + 1 := by
              obtain ⟨k, hk⟩ := hSo; exact_mod_cast (by omega : S.card = 2 * (S.card / 2) + 1)
            linarith
          · have hS1 : S.card = 1 := by obtain ⟨k, hk⟩ := hSo; omega
            have hemp : innerEdges G S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
              induction e using Sym2.ind with | h u v =>
              have hne := sym2_mem_edgeFinset_ne (mem_innerEdges.mp he).1
              have hsub : ({u, v} : Finset V) ⊆ S := fun z hz => by
                rcases Finset.mem_insert.mp hz with rfl | h
                · exact (mem_innerEdges.mp he).2 z (Sym2.mem_mk_left _ _)
                · exact (mem_innerEdges.mp he).2 z (Finset.mem_singleton.mp h ▸ Sym2.mem_mk_right _ _)
              have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
            rw [hemp, Finset.sum_empty, hS1]; norm_num
        · simp only [hSo, ↓reduceIte]
          have h := sum_incident_eq_two_inner_add_cut G S x
          rw [nsmul_eq_mul] at h; norm_num at h
          have hleS : ∑ v ∈ S, ∑ e ∈ incidentEdges G v, x e ≤ (S.card : ℝ) := by
            calc _ ≤ ∑ _v ∈ S, (1 : ℝ) := Finset.sum_le_sum fun v _ => hx.1.2.2 v
              _ = (S.card : ℝ) := by simp
          have hcut_nn : 0 ≤ ∑ e ∈ cutEdges G S, x e := Finset.sum_nonneg fun e _ => hx.1.1 e
          linarith
      have hAB_odd : Odd (A'.card + B'.card) := by
        have h1 : A.card = A'.card + I.card := by rw [hA_part, Finset.card_union_of_disjoint hAI_disj]
        have h2 : B.card = B'.card + I.card := by rw [hB_part, Finset.card_union_of_disjoint hBI_disj]
        obtain ⟨k, hk⟩ := hTo; exact ⟨k - I.card, by omega⟩
      have hpar_ge1 : (1 : ℝ) ≤ (if Odd A'.card then 1 else 0) + (if Odd B'.card then 1 else 0) := by
        by_cases hA : Odd A'.card
        · simp only [hA, ↓reduceIte]; split_ifs <;> norm_num
        · have hB : Odd B'.card := by
            obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp hA; obtain ⟨k, hk⟩ := hAB_odd
            exact ⟨k - a, by omega⟩
          simp only [hA, hB, ↓reduceIte]; norm_num
      have hnn_cross : 0 ≤ 2 * ∑ e ∈ betweenEdges G I (A ∪ B)ᶜ, x e :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ => hx.1.1 e)
      rw [hcut_eq, hsum_deg_cancel]
      linarith [hslack A', hslack B']
    -- Apply Edmonds's Perfect Matching Polytope Theorem to `doubleMatchGraph G` and project!
    obtain ⟨L, hL, hsum, hval⟩ := mem_conv_perfectMatchings_of_inPMPolytope (V ⊕ V) (doubleMatchGraph G) xD hxD_P
    let projM : Finset (Sym2 (V ⊕ V)) → Finset (Sym2 V) :=
      fun M => G.edgeFinset.filter (fun e => Sym2.map Sum.inl e ∈ M)
    refine ⟨L.map (fun p => (p.1, projM p.2)), ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      refine ⟨(hL q hq).1, Finset.filter_subset _ _, fun v => Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_⟩
      obtain ⟨h1, hv1⟩ := Finset.mem_filter.mp he₁
      obtain ⟨h2, hv2⟩ := Finset.mem_filter.mp he₂
      have heq := (hL q hq).2.1.edge_unique (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        (sym2_mem_map_of_mem Sum.inl hv1) (sym2_mem_map_of_mem Sum.inl hv2)
      exact Sym2.map.injective Sum.inl_injective heq
    · rw [List.map_map]; exact hsum
    · intro e
      rw [List.map_map]
      by_cases heG : e ∈ G.edgeFinset
      · induction e using Sym2.ind with | h u v =>
        have hmap_eq : (L.map (((fun p => p.1 * matchingIndicator p.2 s(u, v)) ∘
            fun p => (p.1, projM p.2)))).sum =
            (L.map (fun q => q.1 * matchingIndicator q.2 s(Sum.inl u, Sum.inl v))).sum := by
          congr 1; refine List.map_congr_left fun q _ => ?_
          simp only [Function.comp_apply, matchingIndicator, projM, Finset.mem_filter, heG, true_and, sym2_map_pair_eq]
        rw [hmap_eq, hval s(Sum.inl u, Sum.inl v)]; rfl
      · have h0 : (L.map (((fun p => p.1 * matchingIndicator p.2 e) ∘
            fun p => (p.1, projM p.2)))).sum = 0 :=
          List.sum_eq_zero fun r hr => by
            obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
            simp [matchingIndicator, projM, heG]
        rw [h0, hx.1.2.1 e heG]

/-- **Edmonds's Weighted Blossom Strong Duality Theorem (1965):**
For every finite simple graph `G` and nonnegative edge weights `w : Sym2 V → ℝ`,
there exist an integral matching `M` and a nonnegative odd-set cover `(y, z)` such that
`matchingWeight w M = oddSetCoverVal y z` — and consequently the maximum integral matching weight,
the maximum blossom-polytope LP weight, and the minimum odd-set cover value all coincide! -/
theorem edmonds_weighted_blossom_duality (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e : Sym2 V, 0 ≤ w e) :
    (∃ (M : Finset (Sym2 V)) (y : V → ℝ) (z : Finset V → ℝ),
      IsMatching G M ∧ IsOddSetCover G w y z ∧
      matchingWeight w M = oddSetCoverVal y z) ∧
    (∀ x : Sym2 V → ℝ, InBlossomPolytope G x →
      fracMatchingWeight G w x ≤ matchingNumberW G w) := by
  let Epos : Finset (Sym2 V) := G.edgeFinset.filter (fun e => 0 < w e)
  by_cases hE_empty : Epos = ∅
  · have hw0 : ∀ e ∈ G.edgeFinset, w e = 0 := fun e he => by
      by_contra hne
      have : e ∈ Epos := Finset.mem_filter.mpr ⟨he, lt_of_le_of_ne (hw e) (Ne.symm hne)⟩
      rw [hE_empty] at this; exact Finset.notMem_empty e this
    have hM0 : IsMatching G ∅ := ⟨Finset.empty_subset _, fun _ => by simp⟩
    have hcov0 : IsOddSetCover G w (fun _ => 0) (fun _ => 0) :=
      ⟨fun _ => le_rfl, fun _ _ => le_rfl, fun u v hadj => by
        rw [hw0 s(u, v) (mem_edgeFinset_adj.mpr hadj)]; simp⟩
    refine ⟨⟨∅, fun _ => 0, fun _ => 0, hM0, hcov0, by simp [matchingWeight, oddSetCoverVal]⟩,
      fun x _ => ?_⟩
    have h0 : fracMatchingWeight G w x = 0 :=
      Finset.sum_eq_zero fun e he => by simp [hw0 e he]
    rw [h0]
    exact (by simpa [matchingWeight] using matchingWeight_le_matchingNumberW (w := w) hM0)
  · have hE_ne : Epos.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE_empty
    let : Nonempty {e : Sym2 V // e ∈ Epos} := ⟨⟨hE_ne.choose, hE_ne.choose_spec⟩⟩
    let : Nonempty V := by
      have heG := (Finset.mem_filter.mp hE_ne.choose_spec).1
      induction hE_ne.choose using Sym2.ind with | h u _ => exact ⟨u⟩
    let Col := V ⊕ {U : Finset V // U ∈ oddSets V}
    let : Nonempty Col := ⟨Sum.inl (Classical.arbitrary V)⟩
    let cap : Col → ℝ
      | Sum.inl _ => 1
      | Sum.inr U => ((U.1.card / 2 : ℕ) : ℝ)
    have hcap_pos : ∀ c : Col, 0 < cap c := fun c => by
      cases c with
      | inl _ => norm_num [cap]
      | inr U =>
        have h3 := (mem_oddSets.mp U.2).2
        dsimp only [cap]; exact_mod_cast (by omega : 0 < U.1.card / 2)
    let Mmat : {e : Sym2 V // e ∈ Epos} → Col → ℝ := fun e c =>
      match c with
      | Sum.inl v => if v ∈ e.1 then 1 / w e.1 else 0
      | Sum.inr U => if (∀ v ∈ e.1, v ∈ U.1) then 1 / (w e.1 * cap (Sum.inr U)) else 0
    have hMmat_nn : ∀ e c, 0 ≤ Mmat e c := fun e c => by
      have hwpos := (Finset.mem_filter.mp e.2).2
      cases c with
      | inl v => dsimp only [Mmat]; split_ifs <;> positivity
      | inr U => dsimp only [Mmat]; have := hcap_pos (Sum.inr U); split_ifs <;> positivity
    have hrow_pos : ∀ e : {e : Sym2 V // e ∈ Epos}, 0 < ∑ c : Col, Mmat e c := fun e => by
      have hwpos := (Finset.mem_filter.mp e.2).2
      have heG := (Finset.mem_filter.mp e.2).1
      rcases e with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with | h u v =>
      have hterm : (1 / w s(u, v) : ℝ) ≤ ∑ c : Col, Mmat ⟨s(u, v), he₀⟩ c := by
        have hle := Finset.single_le_sum (f := fun c : Col => Mmat ⟨s(u, v), he₀⟩ c)
          (fun c _ => hMmat_nn ⟨s(u, v), he₀⟩ c) (Finset.mem_univ (Sum.inl u))
        simpa [Mmat] using hle
      linarith [div_pos (by norm_num : (0 : ℝ) < 1) hwpos]
    -- Apply `DATG.Core.DPCG` minimax duality (`vPrimal = vDual`)!
    obtain ⟨p, hp⟩ := DPCG.exists_rowMin_eq_vPrimal Mmat
    obtain ⟨q, hq⟩ := DPCG.exists_colMax_eq_vDual Mmat
    have hminimax : DPCG.vPrimal Mmat = DPCG.vDual Mmat := DPCG.vonNeumann_minimax Mmat
    have hv_pos : 0 < DPCG.vPrimal Mmat := DPCG.vPrimal_pos_of_row_pos hrow_pos
    let s := (DPCG.vPrimal Mmat)⁻¹
    have hs_pos : 0 < s := inv_pos.mpr hv_pos
    let y : V → ℝ := fun v => s * p (Sum.inl v)
    let z : Finset V → ℝ := fun U => if h : U ∈ oddSets V then s * p (Sum.inr ⟨U, h⟩) / ((U.card / 2 : ℕ) : ℝ) else 0
    have hcov : IsOddSetCover G w y z := by
      refine ⟨fun v => mul_nonneg (le_of_lt hs_pos) (p.nonneg (Sum.inl v)),
        fun U hU => by
          simp only [z, hU, ↓reduceDIte]
          exact div_nonneg (mul_nonneg (le_of_lt hs_pos) (p.nonneg (Sum.inr ⟨U, hU⟩))) (le_of_lt (hcap_pos (Sum.inr ⟨U, hU⟩))),
        fun u v hadj => ?_⟩
      by_cases hwp : 0 < w s(u, v)
      · have heE : s(u, v) ∈ Epos := Finset.mem_filter.mpr ⟨mem_edgeFinset_adj.mpr hadj, hwp⟩
        have hrow := (DPCG.rowMin_le Mmat p ⟨s(u, v), heE⟩)
        rw [hp] at hrow
        have h1 : 1 ≤ s * DPCG.matVec Mmat p ⟨s(u, v), heE⟩ := by
          have := mul_le_mul_of_nonneg_left hrow (le_of_lt hs_pos)
          rwa [inv_mul_cancel₀ (ne_of_gt hv_pos)] at this
        have hmv : s * DPCG.matVec Mmat p ⟨s(u, v), heE⟩ =
            (y u + y v + ∑ U ∈ oddSets V, if u ∈ U ∧ v ∈ U then z U else 0) / w s(u, v) := by
          dsimp only [DPCG.matVec]
          rw [Fintype.sum_sum_type, mul_add, add_div]
          congr 1
          · have hne_uv : u ≠ v := G.ne_of_adj hadj
            have hL : ∑ a : V, Mmat ⟨s(u, v), heE⟩ (Sum.inl a) * p (Sum.inl a) =
                (p (Sum.inl u) + p (Sum.inl v)) / w s(u, v) := by
              rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V))]
              · rw [Finset.sum_pair hne_uv]; simp [Mmat]; ring
              · intro a _ hna
                have h1' : a ≠ u := fun h => hna (by simp [h])
                have h2' : a ≠ v := fun h => hna (by simp [h])
                simp [Mmat, h1', h2']
            rw [hL]; dsimp only [y]; ring
          · rw [Finset.mul_sum, Finset.sum_div]
            have hbij : ∑ U : {U : Finset V // U ∈ oddSets V}, s * (Mmat ⟨s(u, v), heE⟩ (Sum.inr U) * p (Sum.inr U)) =
                ∑ U ∈ oddSets V, (if u ∈ U ∧ v ∈ U then z U else 0) / w s(u, v) := by
              rw [← Finset.sum_attach (oddSets V)]
              refine Finset.sum_bij (fun U _ => U) (fun _ _ => Finset.mem_attach _ _)
                (fun _ _ _ _ h => h) (fun U _ => ⟨U, Finset.mem_univ _, rfl⟩) fun U _ => ?_
              dsimp only [Mmat, z, cap]; simp only [U.2, ↓reduceDIte, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
              split_ifs <;> ring
            exact hbij
        rw [hmv, le_div_iff₀ hwp] at h1; linarith
      · have hw0 : w s(u, v) = 0 := le_antisymm (not_lt.mp hwp) (hw _)
        rw [hw0]
        refine add_nonneg (add_nonneg (mul_nonneg (le_of_lt hs_pos) (p.nonneg _)) (mul_nonneg (le_of_lt hs_pos) (p.nonneg _)))
          (Finset.sum_nonneg fun U _ => by
            split_ifs
            · by_cases hU : U ∈ oddSets V
              · simp only [z, hU, ↓reduceDIte]; exact div_nonneg (mul_nonneg (le_of_lt hs_pos) (p.nonneg _)) (le_of_lt (hcap_pos (Sum.inr ⟨U, hU⟩)))
              · simp [z, hU]
            · exact le_rfl)
    have hcov_val : oddSetCoverVal y z = s := by
      dsimp only [oddSetCoverVal, y, z]
      have h1 : ∑ U ∈ oddSets V, ((U.card / 2 : ℕ) : ℝ) *
          (if h : U ∈ oddSets V then s * p (Sum.inr ⟨U, h⟩) / ((U.card / 2 : ℕ) : ℝ) else 0) =
          ∑ U : {U : Finset V // U ∈ oddSets V}, s * p (Sum.inr U) := by
        rw [← Finset.sum_attach (oddSets V)]
        refine Finset.sum_congr rfl fun U _ => by
          simp only [U.2, ↓reduceDIte]
          have hne0 : ((U.1.card / 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt (hcap_pos (Sum.inr U))
          field_simp [hne0]
      rw [h1, ← Fintype.sum_sum_type (fun c : Col => s * p c), ← Finset.mul_sum, p.sum_eq_one, mul_one]
    -- Dual optimal `q` yields `xOpt ∈ InBlossomPolytope G` with weight `= s`!
    let xOpt : Sym2 V → ℝ := fun e => if h : e ∈ Epos then s * q ⟨e, h⟩ / w e else 0
    have hxOpt_P : InBlossomPolytope G xOpt := by
      refine ⟨⟨fun e => by
          dsimp only [xOpt]; split_ifs with h
          · exact div_nonneg (mul_nonneg (le_of_lt hs_pos) (q.nonneg _)) (le_of_lt (Finset.mem_filter.mp h).2)
          · exact le_rfl,
        fun e he => by
          dsimp only [xOpt]; split_ifs with h
          · exact False.elim (he (Finset.mem_filter.mp h).1)
          · rfl,
        fun v => ?_⟩, fun U hU => ?_⟩
      · have hcol := DPCG.le_colMax Mmat q (Sum.inl v)
        rw [hq, ← hminimax] at hcol
        have h1 : s * DPCG.matTVec Mmat q (Sum.inl v) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hcol (le_of_lt hs_pos)
          rwa [inv_mul_cancel₀ (ne_of_gt hv_pos)] at this
        have hmv : s * DPCG.matTVec Mmat q (Sum.inl v) = ∑ e ∈ incidentEdges G v, xOpt e := by
          dsimp only [DPCG.matTVec]; rw [Finset.mul_sum]
          rw [← Finset.sum_subset (show Epos.filter (fun e => v ∈ e) ⊆ incidentEdges G v from fun e he =>
            mem_incidentEdges.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩)]
          · calc ∑ e : {e : Sym2 V // e ∈ Epos}, s * (Mmat e (Sum.inl v) * q e)
                = ∑ e ∈ Epos.attach, if v ∈ e.1 then s * q e / w e.1 else 0 := by
                    refine Finset.sum_bij (fun e _ => e) (fun _ _ => Finset.mem_attach _ _)
                      (fun _ _ _ _ h => h) (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) fun e _ => by
                        dsimp only [Mmat]; split_ifs <;> ring
              _ = ∑ e ∈ Epos, if v ∈ e then (if h : e ∈ Epos then s * q ⟨e, h⟩ / w e else 0) else 0 := by
                    rw [← Finset.sum_attach Epos (fun e => if v ∈ e then (if h : e ∈ Epos then s * q ⟨e, h⟩ / w e else 0) else 0)]
                    refine Finset.sum_congr rfl fun e _ => by simp only [e.2, ↓reduceDIte]
              _ = ∑ e ∈ Epos.filter (fun e => v ∈ e), xOpt e := by rw [← Finset.sum_filter]
          · intro e _ hnot
            dsimp only [xOpt]; split_ifs with h
            · exfalso; exact hnot (Finset.mem_filter.mpr ⟨h, (mem_incidentEdges.mp ‹_›).2⟩)
            · rfl
        linarith
      · have hcol := DPCG.le_colMax Mmat q (Sum.inr ⟨U, hU⟩)
        rw [hq, ← hminimax] at hcol
        have h1 : s * DPCG.matTVec Mmat q (Sum.inr ⟨U, hU⟩) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hcol (le_of_lt hs_pos)
          rwa [inv_mul_cancel₀ (ne_of_gt hv_pos)] at this
        have hcpos := hcap_pos (Sum.inr ⟨U, hU⟩)
        have hmv : s * DPCG.matTVec Mmat q (Sum.inr ⟨U, hU⟩) =
            (∑ e ∈ innerEdges G U, xOpt e) / ((U.card / 2 : ℕ) : ℝ) := by
          dsimp only [DPCG.matTVec]; rw [Finset.mul_sum, Finset.sum_div]
          rw [← Finset.sum_subset (show Epos.filter (fun e => ∀ v ∈ e, v ∈ U) ⊆ innerEdges G U from fun e he =>
            mem_innerEdges.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩)]
          · calc ∑ e : {e : Sym2 V // e ∈ Epos}, s * (Mmat e (Sum.inr ⟨U, hU⟩) * q e)
                = ∑ e ∈ Epos.attach, if ∀ v ∈ e.1, v ∈ U then (s * q e / w e.1) / ((U.card / 2 : ℕ) : ℝ) else 0 := by
                    refine Finset.sum_bij (fun e _ => e) (fun _ _ => Finset.mem_attach _ _)
                      (fun _ _ _ _ h => h) (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) fun e _ => by
                        dsimp only [Mmat, cap]; split_ifs <;> ring
              _ = ∑ e ∈ Epos, if ∀ v ∈ e, v ∈ U then xOpt e / ((U.card / 2 : ℕ) : ℝ) else 0 := by
                    rw [← Finset.sum_attach Epos (fun e => if ∀ v ∈ e, v ∈ U then xOpt e / ((U.card / 2 : ℕ) : ℝ) else 0)]
                    refine Finset.sum_congr rfl fun e _ => by dsimp only [xOpt]; simp only [e.2, ↓reduceDIte]
              _ = ∑ e ∈ Epos.filter (fun e => ∀ v ∈ e, v ∈ U), xOpt e / ((U.card / 2 : ℕ) : ℝ) := by rw [← Finset.sum_filter]
          · intro e he hnot
            dsimp only [xOpt]; split_ifs with h
            · exfalso; exact hnot (Finset.mem_filter.mpr ⟨h, (mem_innerEdges.mp he).2⟩)
            · simp
        rw [hmv, div_le_one hcpos] at h1; exact h1
    have hxOpt_wt : fracMatchingWeight G w xOpt = s := by
      dsimp only [fracMatchingWeight]
      rw [← Finset.sum_subset (Finset.filter_subset (fun e => 0 < w e) G.edgeFinset)]
      · calc ∑ e ∈ Epos, w e * xOpt e
            = ∑ e ∈ Epos.attach, w e.1 * (s * q e / w e.1) := by
                rw [← Finset.sum_attach Epos (fun e => w e * xOpt e)]
                refine Finset.sum_congr rfl fun e _ => by dsimp only [xOpt]; simp only [e.2, ↓reduceDIte]
          _ = ∑ e : {e : Sym2 V // e ∈ Epos}, s * q e := by
                refine Finset.sum_bij (fun e _ => e) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => h) (fun e _ => ⟨e, Finset.mem_attach _ _, rfl⟩) fun e _ => by
                    have hne0 := ne_of_gt (Finset.mem_filter.mp e.2).2
                    field_simp [hne0]
          _ = s := by rw [← Finset.mul_sum, q.sum_eq_one, mul_one]
      · intro e _ hnot; dsimp only [xOpt]; split_ifs with h; exact absurd h hnot; simp
    -- Since `xOpt ∈ conv(matchings(G))`, some matching `M` achieves `matchingWeight w M ≥ s`!
    obtain ⟨L, hL, hLsum, hLval⟩ := (mem_conv_matchings_iff_inBlossomPolytope G xOpt).mpr hxOpt_P
    obtain ⟨M₀, hM₀, hM₀_eq⟩ := exists_isMaxMatchingW G w
    have hM₀_ge_s : s ≤ matchingWeight w M₀ := by
      rw [← hxOpt_wt]
      calc fracMatchingWeight G w xOpt
          = ∑ e ∈ G.edgeFinset, w e * (L.map (fun p => p.1 * matchingIndicator p.2 e)).sum :=
              Finset.sum_congr rfl fun e _ => by rw [hLval e]
        _ = (L.map (fun p => p.1 * matchingWeight w p.2)).sum := by
              clear hLsum hLval
              induction L with
              | nil => simp
              | cons p ps ih =>
                simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib,
                  ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
                congr 1
                rw [← fracMatchingWeight_indicator (hL p (by simp)).2.1]
                dsimp only [fracMatchingWeight]; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (L.map (fun p => p.1 * matchingWeight w M₀)).sum := by
              clear hLsum hLval
              induction L with
              | nil => simp
              | cons p ps ih =>
                simp only [List.map_cons, List.sum_cons]
                refine add_le_add ?_ (ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)))
                exact mul_le_mul_of_nonneg_left
                  (by rw [hM₀_eq]; exact matchingWeight_le_matchingNumberW (hL p (by simp)).2) (hL p (by simp)).1
        _ = matchingWeight w M₀ := by
              have : (L.map (fun p => p.1 * matchingWeight w M₀)).sum =
                  (L.map Prod.fst).sum * matchingWeight w M₀ := by
                clear hL hLsum hLval
                induction L with | nil => simp | cons p ps ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
              rw [this, hLsum, one_mul]
    have hM₀_le_s : matchingWeight w M₀ ≤ s := by
      rw [← hcov_val, ← fracMatchingWeight_indicator hM₀.1]
      exact blossom_weak_duality (isMatching_mem_blossomPolytope hM₀) hcov
    refine ⟨⟨M₀, y, z, hM₀, hcov, by linarith⟩, fun x hx => ?_⟩
    rw [← hM₀_eq]
    exact (blossom_weak_duality hx hcov).trans (by linarith)

/-- **Edmonds's Signed-Weight Blossom Strong Duality Theorem (1965):**
For every finite simple graph `G` and ARBITRARY real-valued (possibly negative) edge weights
`w : Sym2 V → ℝ`, there exist an integral matching `M` and a nonnegative odd-set cover `(y, z)`
such that `matchingWeight w M = oddSetCoverVal y z`, and every `x ∈ InBlossomPolytope G` satisfies
`fracMatchingWeight G w x ≤ matchingNumberW G w`. -/
theorem edmonds_weighted_blossom_duality_signed (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    (∃ (M : Finset (Sym2 V)) (y : V → ℝ) (z : Finset V → ℝ),
      IsMatching G M ∧ IsOddSetCover G w y z ∧
      matchingWeight w M = oddSetCoverVal y z) ∧
    (∀ x : Sym2 V → ℝ, InBlossomPolytope G x →
      fracMatchingWeight G w x ≤ matchingNumberW G w) := by
  let wPos : Sym2 V → ℝ := fun e => max (w e) 0
  have hwPos_nn : ∀ e : Sym2 V, 0 ≤ wPos e := fun e => le_max_right (w e) 0
  obtain ⟨⟨M₀, y, z, hM₀, hcovPos, heqPos⟩, _⟩ :=
    edmonds_weighted_blossom_duality G hwPos_nn
  let M : Finset (Sym2 V) := M₀.filter (fun e => 0 < w e)
  have hM : IsMatching G M := hM₀.subset (Finset.filter_subset _ _)
  have hcov : IsOddSetCover G w y z :=
    ⟨hcovPos.1, hcovPos.2.1, fun u v hadj =>
      le_trans (le_max_left (w s(u, v)) 0) (hcovPos.2.2 u v hadj)⟩
  have hwt_eq : matchingWeight w M = matchingWeight wPos M₀ := by
    dsimp only [matchingWeight, M]
    rw [← Finset.sum_filter_add_sum_filter_not M₀ (fun e => 0 < w e) wPos]
    have hpos_part : ∑ e ∈ M₀.filter (fun e => 0 < w e), wPos e =
        ∑ e ∈ M₀.filter (fun e => 0 < w e), w e :=
      Finset.sum_congr rfl fun e he => max_eq_left (le_of_lt (Finset.mem_filter.mp he).2)
    have hneg_part : ∑ e ∈ M₀.filter (fun e => ¬ 0 < w e), wPos e = 0 :=
      Finset.sum_eq_zero fun e he => max_eq_right (le_of_not_gt (Finset.mem_filter.mp he).2)
    rw [hpos_part, hneg_part, add_zero]
  have hMeq : matchingWeight w M = oddSetCoverVal y z := hwt_eq.trans heqPos
  refine ⟨⟨M, y, z, hM, hcov, hMeq⟩, fun x hx => ?_⟩
  exact (blossom_weak_duality hx hcov).trans
    (hMeq.symm ▸ matchingWeight_le_matchingNumberW (w := w) hM)

end EdmondsBlossomPolytope

/-! ## Section 5: Capacitated `b`-Matchings, Odd-Cut Blossom Inequalities, & Tutte's `b`-Factor Theorem (1952) -/

section CapacitatedBMatchings

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A capacitated `b`-matching on `G` with vertex capacities `b : V → ℕ` and edge capacities
`u : Sym2 V → ℕ`: nonnegative integer edge multiplicities supported on `G.edgeFinset`, bounded by
`u e` on every edge, with incident sum at most `b v` at every vertex. -/
def IsBMatching (G : SimpleGraph V) (b : V → ℕ) (u : Sym2 V → ℕ) (f : Sym2 V → ℕ) : Prop :=
  (∀ e : Sym2 V, e ∉ G.edgeFinset → f e = 0) ∧
  (∀ e ∈ G.edgeFinset, f e ≤ u e) ∧
  (∀ v : V, ∑ e ∈ incidentEdges G v, f e ≤ b v)

/-- A capacitated `b`-factor on `G`: a `b`-matching meeting every vertex capacity with equality. -/
def IsBFactor (G : SimpleGraph V) (b : V → ℕ) (u : Sym2 V → ℕ) (f : Sym2 V → ℕ) : Prop :=
  (∀ e : Sym2 V, e ∉ G.edgeFinset → f e = 0) ∧
  (∀ e ∈ G.edgeFinset, f e ≤ u e) ∧
  (∀ v : V, ∑ e ∈ incidentEdges G v, f e = b v)

lemma IsBFactor.to_isBMatching {G : SimpleGraph V} {b : V → ℕ} {u f : Sym2 V → ℕ}
    (hf : IsBFactor G b u f) : IsBMatching G b u f :=
  ⟨hf.1, hf.2.1, fun v => le_of_eq (hf.2.2 v)⟩

/-- **Capacitated `b`-Matching Odd-Set (Odd-Cut Blossom) Inequality (Edmonds–Johnson 1973):**
For any `b`-matching `f`, any vertex subset `U ⊆ V`, and any edge subset `F ⊆ δ(U)` such that
`b(U) + u(F)` is odd, `f(E[U]) + f(F) ≤ ⌊(b(U) + u(F)) / 2⌋`. -/
theorem bMatching_blossom_ineq {G : SimpleGraph V} {b : V → ℕ} {u f : Sym2 V → ℕ}
    (hf : IsBMatching G b u f) {U : Finset V} {F : Finset (Sym2 V)}
    (hF : F ⊆ cutEdges G U)
    (hodd : Odd (∑ v ∈ U, b v + ∑ e ∈ F, u e)) :
    ∑ e ∈ innerEdges G U, f e + ∑ e ∈ F, f e ≤ (∑ v ∈ U, b v + ∑ e ∈ F, u e) / 2 := by
  have hhand := sum_incident_eq_two_inner_add_cut G U f
  rw [smul_eq_mul] at hhand
  have hdeg : ∑ v ∈ U, ∑ e ∈ incidentEdges G v, f e ≤ ∑ v ∈ U, b v :=
    Finset.sum_le_sum fun v _ => hf.2.2 v
  have hF_le_cut : ∑ e ∈ F, f e ≤ ∑ e ∈ cutEdges G U, f e :=
    Finset.sum_le_sum_of_subset hF
  have hF_le_u : ∑ e ∈ F, f e ≤ ∑ e ∈ F, u e :=
    Finset.sum_le_sum fun e he => hf.2.1 e (mem_cutEdges.mp (hF he)).1
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Finite set of all odd-cut pairs `(U, F)` with `F ⊆ cutEdges G U` and `Odd (b(U) + u(F))`. -/
noncomputable def oddCutPairs (G : SimpleGraph V) (b : V → ℕ) (u : Sym2 V → ℕ) :
    Finset (Finset V × Finset (Sym2 V)) :=
  (Finset.univ ×ˢ G.edgeFinset.powerset).filter
    (fun p => p.2 ⊆ cutEdges G p.1 ∧ Odd (∑ v ∈ p.1, b v + ∑ e ∈ p.2, u e))

lemma mem_oddCutPairs {G : SimpleGraph V} {b : V → ℕ} {u : Sym2 V → ℕ}
    {p : Finset V × Finset (Sym2 V)} :
    p ∈ oddCutPairs G b u ↔
      p.2 ⊆ cutEdges G p.1 ∧ Odd (∑ v ∈ p.1, b v + ∑ e ∈ p.2, u e) := by
  simp only [oddCutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_powerset]
  constructor
  · exact And.right
  · rintro ⟨hsub, hodd⟩
    exact ⟨fun e he => (mem_cutEdges.mp (hsub he)).1, hsub, hodd⟩

/-- Fractional capacitated `b`-matching blossom polytope. -/
def InBMatchingBlossomPolytope (G : SimpleGraph V) (b : V → ℕ) (u : Sym2 V → ℕ)
    (x : Sym2 V → ℝ) : Prop :=
  (∀ e : Sym2 V, 0 ≤ x e) ∧
  (∀ e : Sym2 V, e ∉ G.edgeFinset → x e = 0) ∧
  (∀ e ∈ G.edgeFinset, x e ≤ (u e : ℝ)) ∧
  (∀ v : V, ∑ e ∈ incidentEdges G v, x e ≤ (b v : ℝ)) ∧
  (∀ p ∈ oddCutPairs G b u,
    ∑ e ∈ innerEdges G p.1, x e + ∑ e ∈ p.2, x e ≤
      (((∑ v ∈ p.1, b v + ∑ e ∈ p.2, u e) / 2 : ℕ) : ℝ))

/-- Every integral capacitated `b`-matching lies in `InBMatchingBlossomPolytope`. -/
theorem isBMatching_mem_blossomPolytope {G : SimpleGraph V} {b : V → ℕ} {u f : Sym2 V → ℕ}
    (hf : IsBMatching G b u f) :
    InBMatchingBlossomPolytope G b u (fun e => (f e : ℝ)) := by
  refine ⟨fun e => Nat.cast_nonneg _, fun e he => by simp [hf.1 e he],
    fun e he => Nat.cast_le.mpr (hf.2.1 e he),
    fun v => by dsimp only; exact_mod_cast hf.2.2 v,
    fun p hp => ?_⟩
  obtain ⟨hsub, hodd⟩ := mem_oddCutPairs.mp hp
  have hb := bMatching_blossom_ineq hf hsub hodd
  dsimp only; exact_mod_cast hb

/-- Dual odd-cut cover `(y, α, z)` for the weighted capacitated `b`-matching LP. -/
def IsBMatchingBlossomCover (G : SimpleGraph V) (b : V → ℕ) (u : Sym2 V → ℕ)
    (w : Sym2 V → ℝ) (y : V → ℝ) (α : Sym2 V → ℝ)
    (z : Finset V × Finset (Sym2 V) → ℝ) : Prop :=
  (∀ v : V, 0 ≤ y v) ∧
  (∀ e ∈ G.edgeFinset, 0 ≤ α e) ∧
  (∀ p ∈ oddCutPairs G b u, 0 ≤ z p) ∧
  (∀ a c : V, G.Adj a c →
    w s(a, c) ≤ y a + y c + α s(a, c) +
      ∑ p ∈ oddCutPairs G b u, if s(a, c) ∈ innerEdges G p.1 ∪ p.2 then z p else 0)

/-- Objective value of a capacitated `b`-matching blossom dual cover `(y, α, z)`. -/
noncomputable def bMatchingCoverVal (G : SimpleGraph V) (b : V → ℕ) (u : Sym2 V → ℕ)
    (y : V → ℝ) (α : Sym2 V → ℝ) (z : Finset V × Finset (Sym2 V) → ℝ) : ℝ :=
  ∑ v : V, (b v : ℝ) * y v +
  ∑ e ∈ G.edgeFinset, (u e : ℝ) * α e +
  ∑ p ∈ oddCutPairs G b u, (((∑ v ∈ p.1, b v + ∑ e ∈ p.2, u e) / 2 : ℕ) : ℝ) * z p

/-- **Weighted Capacitated `b`-Matching Weak Duality:**
Every `x ∈ InBMatchingBlossomPolytope G b u` has weight at most every dual cover `(y, α, z)`. -/
theorem bMatching_blossom_weak_duality {G : SimpleGraph V} {b : V → ℕ} {u : Sym2 V → ℕ}
    {w x : Sym2 V → ℝ} {y : V → ℝ} {α : Sym2 V → ℝ} {z : Finset V × Finset (Sym2 V) → ℝ}
    (hx : InBMatchingBlossomPolytope G b u x)
    (hcov : IsBMatchingBlossomCover G b u w y α z) :
    fracMatchingWeight G w x ≤ bMatchingCoverVal G b u y α z := by
  have hy_sum : ∑ e ∈ G.edgeFinset,
      (Sym2.lift ⟨fun a c => y a + y c, fun a c => add_comm _ _⟩ e) * x e =
      ∑ v : V, y v * ∑ e ∈ incidentEdges G v, x e := by
    have h1 : ∀ e ∈ G.edgeFinset,
        (Sym2.lift ⟨fun a c => y a + y c, fun a c => add_comm _ _⟩ e) * x e =
        ∑ v : V, if v ∈ e then y v * x e else 0 := fun e he => by
      induction e using Sym2.ind with | h a c =>
      have hne : a ≠ c := sym2_mem_edgeFinset_ne he
      simp only [Sym2.lift_mk, Sym2.mem_iff]
      rw [← Finset.sum_subset (Finset.subset_univ ({a, c} : Finset V))]
      · rw [Finset.sum_pair hne]; simp; ring
      · intro v _ hnv
        have h1' : v ≠ a := fun h => hnv (by simp [h])
        have h2' : v ≠ c := fun h => hnv (by simp [h])
        simp [h1', h2']
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]; rfl
  have hz_sum : ∑ e ∈ G.edgeFinset,
      (∑ p ∈ oddCutPairs G b u, if e ∈ innerEdges G p.1 ∪ p.2 then z p else 0) * x e =
      ∑ p ∈ oddCutPairs G b u, z p * (∑ e ∈ innerEdges G p.1, x e + ∑ e ∈ p.2, x e) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsub := (mem_oddCutPairs.mp hp).1
    have hU_sub : innerEdges G p.1 ∪ p.2 ⊆ G.edgeFinset :=
      Finset.union_subset (fun e he => (mem_innerEdges.mp he).1)
        (fun e he => (mem_cutEdges.mp (hsub he)).1)
    have hdisj : Disjoint (innerEdges G p.1) p.2 :=
      (innerEdges_disjoint_cutEdges G p.1).mono_right hsub
    rw [← Finset.sum_union hdisj, Finset.mul_sum, ← Finset.sum_subset hU_sub]
    · refine Finset.sum_congr rfl fun e he => by simp [he]
    · intro e _ hnot; simp [hnot]
  calc fracMatchingWeight G w x
      ≤ ∑ e ∈ G.edgeFinset,
          ((Sym2.lift ⟨fun a c => y a + y c, fun a c => add_comm _ _⟩ e) + α e +
           ∑ p ∈ oddCutPairs G b u, if e ∈ innerEdges G p.1 ∪ p.2 then z p else 0) * x e := by
          refine Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right ?_ (hx.1 e)
          induction e using Sym2.ind with | h a c =>
          simpa [Sym2.lift_mk] using hcov.2.2.2 a c (mem_edgeFinset_adj.mp he)
    _ = (∑ v : V, y v * ∑ e ∈ incidentEdges G v, x e) +
        (∑ e ∈ G.edgeFinset, α e * x e) +
        (∑ p ∈ oddCutPairs G b u, z p * (∑ e ∈ innerEdges G p.1, x e + ∑ e ∈ p.2, x e)) := by
          simp_rw [add_mul]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hy_sum, hz_sum]
    _ ≤ (∑ v : V, y v * (b v : ℝ)) +
        (∑ e ∈ G.edgeFinset, α e * (u e : ℝ)) +
        (∑ p ∈ oddCutPairs G b u, z p * (((∑ v ∈ p.1, b v + ∑ e ∈ p.2, u e) / 2 : ℕ) : ℝ)) :=
          add_le_add (add_le_add
            (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hx.2.2.2.1 v) (hcov.1 v))
            (Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hx.2.2.1 e he) (hcov.2.1 e he)))
            (Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hx.2.2.2.2 p hp) (hcov.2.2.1 p hp))
    _ = bMatchingCoverVal G b u y α z := by
          dsimp only [bMatchingCoverVal]
          congr 1; congr 1
          · refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
          · refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
          · refine Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-! ### Tutte's Vertex-Splitting Gadget & Capacitated `b`-Factor Theorem (1952) -/

/-- Vertex type of Tutte's `b`-factor reduction graph: `b v` copies of each vertex `v` and
`2 * u e` gadget vertices (`Bool × Fin (u e)`) for each edge `e ∈ G.edgeFinset`. -/
abbrev TutteVert (G : SimpleGraph V) (b : V → ℕ) (u : Sym2 V → ℕ) : Type _ :=
  (Σ v : V, Fin (b v)) ⊕ (Σ e : {e : Sym2 V // e ∈ G.edgeFinset}, Bool × Fin (u e.1))

omit [DecidableEq V] in
private lemma sym2_mem_edgeFinset_exists_ordered {G : SimpleGraph V}
    (e : {e : Sym2 V // e ∈ G.edgeFinset}) :
    ∃ a b : V, e.1 = s(a, b) ∧ (Fintype.equivFin V a).1 < (Fintype.equivFin V b).1 := by
  have he := e.2
  induction he_val : e.1 using Sym2.ind with | h a b =>
  rw [he_val] at he
  have hne : a ≠ b := sym2_mem_edgeFinset_ne he
  have hne_i : (Fintype.equivFin V a).1 ≠ (Fintype.equivFin V b).1 :=
    fun h => hne ((Fintype.equivFin V).injective (Fin.ext h))
  rcases Nat.lt_or_gt_of_ne hne_i with hlt | hgt
  · exact ⟨a, b, rfl, hlt⟩
  · exact ⟨b, a, Sym2.eq_swap, hgt⟩

/-- Canonical smaller endpoint of an edge under `Fintype.equivFin V`. -/
noncomputable def edgeLo {G : SimpleGraph V} (e : {e : Sym2 V // e ∈ G.edgeFinset}) : V :=
  Classical.choose (sym2_mem_edgeFinset_exists_ordered e)

/-- Canonical larger endpoint of an edge under `Fintype.equivFin V`. -/
noncomputable def edgeHi {G : SimpleGraph V} (e : {e : Sym2 V // e ∈ G.edgeFinset}) : V :=
  Classical.choose (Classical.choose_spec (sym2_mem_edgeFinset_exists_ordered e))

omit [DecidableEq V] in
lemma edgeLo_hi_spec {G : SimpleGraph V} (e : {e : Sym2 V // e ∈ G.edgeFinset}) :
    e.1 = s(edgeLo e, edgeHi e) ∧ G.Adj (edgeLo e) (edgeHi e) ∧
      (Fintype.equivFin V (edgeLo e)).1 < (Fintype.equivFin V (edgeHi e)).1 := by
  have h := Classical.choose_spec (Classical.choose_spec (sym2_mem_edgeFinset_exists_ordered e))
  refine ⟨h.1, ?_, h.2⟩
  exact mem_edgeFinset_adj.mp (h.1 ▸ e.2)

/-- Endpoint of `e` indexed by `side : Bool` (`false ↦ edgeLo e`, `true ↦ edgeHi e`). -/
noncomputable def edgeEnd {G : SimpleGraph V} (e : {e : Sym2 V // e ∈ G.edgeFinset})
    (side : Bool) : V :=
  if side then edgeHi e else edgeLo e

omit [DecidableEq V] in
lemma edgeEnd_ne_flip {G : SimpleGraph V} (e : {e : Sym2 V // e ∈ G.edgeFinset}) (side : Bool) :
    edgeEnd e side ≠ edgeEnd e (!side) := by
  have hlt := (edgeLo_hi_spec e).2.2
  cases side
  · intro h; simp only [edgeEnd, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h; rw [h] at hlt; omega
  · intro h; simp only [edgeEnd, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h; rw [h] at hlt; omega

omit [DecidableEq V] in
lemma mem_edge_iff_exists_side {G : SimpleGraph V} (e : {e : Sym2 V // e ∈ G.edgeFinset}) (v : V) :
    v ∈ e.1 ↔ ∃ side : Bool, edgeEnd e side = v := by
  rw [(edgeLo_hi_spec e).1, Sym2.mem_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨side, rfl⟩
    cases side <;> simp [edgeEnd]

private lemma bool_eq_not_of_ne {s₁ s₂ : Bool} (h : s₁ ≠ s₂) : s₂ = !s₁ := by
  cases s₁ <;> cases s₂ <;> first | rfl | exact absurd rfl h

omit [DecidableEq V] in
lemma edgeEnd_unique_side {G : SimpleGraph V} (e : {e : Sym2 V // e ∈ G.edgeFinset})
    {s₁ s₂ : Bool} (h : edgeEnd e s₁ = edgeEnd e s₂) : s₁ = s₂ := by
  by_contra hne
  have hs : s₂ = !s₁ := bool_eq_not_of_ne hne
  subst hs; exact edgeEnd_ne_flip e s₁ h

/-- **Tutte's `b`-Factor Reduction Graph:**
Replaces each vertex `v` by `b v` copies and each edge `e` by `u e` parallel copies of a `2`-vertex
gadget joined to the two endpoints of `e`. -/
noncomputable def tutteGraph (G : SimpleGraph V) (b : V → ℕ) (u : Sym2 V → ℕ) :
    SimpleGraph (TutteVert G b u) where
  Adj x y := match x, y with
    | Sum.inl ⟨v, _⟩, Sum.inr ⟨e, side, _⟩ => edgeEnd e side = v
    | Sum.inr ⟨e, side, _⟩, Sum.inl ⟨v, _⟩ => edgeEnd e side = v
    | Sum.inr ⟨e₁, s₁, k₁⟩, Sum.inr ⟨e₂, s₂, k₂⟩ => e₁ = e₂ ∧ k₁.1 = k₂.1 ∧ s₁ ≠ s₂
    | Sum.inl _, Sum.inl _ => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    cases x
    · exact h
    · exact h.2.2 rfl⟩

/-- Helper: any fixed-point-free adjacent involution on a finite graph defines a perfect matching. -/
private lemma isPerfectMatching_of_adj_involution {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (pair : W → W)
    (hadj : ∀ x : W, H.Adj x (pair x))
    (hinv : ∀ x : W, pair (pair x) = x) :
    IsPerfectMatching H (Finset.univ.image (fun x : W => s(x, pair x))) := by
  let M : Finset (Sym2 W) := Finset.univ.image (fun x : W => s(x, pair x))
  have hM_edge : M ⊆ H.edgeFinset := fun e he => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact mem_edgeFinset_adj.mpr (hadj x)
  have hmem_pair : ∀ x y : W, x ∈ s(y, pair y) → s(y, pair y) = s(x, pair x) := fun x y hx => by
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · rfl
    · rw [hinv y, Sym2.eq_swap]
  have hM_match : IsMatching H M := ⟨hM_edge, fun x => Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => by
    obtain ⟨h1, hx1⟩ := Finset.mem_filter.mp he₁
    obtain ⟨h2, hx2⟩ := Finset.mem_filter.mp he₂
    obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp h2
    rw [hmem_pair x y₁ hx1, hmem_pair x y₂ hx2]⟩
  exact ⟨hM_match, fun x => ⟨s(x, pair x), Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩,
    Sym2.mem_mk_left x (pair x)⟩⟩

/-- Canonical characterization of the `(b, u)`-factor extracted from a perfect matching of
`tutteGraph G b u`. -/
noncomputable def bFactorOfTuttePM {G : SimpleGraph V} {b : V → ℕ} {u : Sym2 V → ℕ}
    (M : Finset (Sym2 (TutteVert G b u))) : Sym2 V → ℕ :=
  fun e => if h : e ∈ G.edgeFinset then
    (Finset.univ.filter (fun k : Fin (u e) =>
      s(Sum.inr ⟨⟨e, h⟩, false, k⟩, Sum.inr ⟨⟨e, h⟩, true, k⟩) ∉ M)).card
  else 0

private lemma bFactorOfTuttePM_isBFactor {G : SimpleGraph V} {b : V → ℕ} {u : Sym2 V → ℕ}
    {M : Finset (Sym2 (TutteVert G b u))} (hM : IsPerfectMatching (tutteGraph G b u) M) :
    IsBFactor G b u (bFactorOfTuttePM M) := by
  have hside_iff : ∀ (e : {e : Sym2 V // e ∈ G.edgeFinset}) (side : Bool) (k : Fin (u e.1)),
      (∃ i : Fin (b (edgeEnd e side)), s(Sum.inl ⟨edgeEnd e side, i⟩, Sum.inr ⟨e, side, k⟩) ∈ M) ↔
      s(Sum.inr ⟨e, false, k⟩, Sum.inr ⟨e, true, k⟩) ∉ M := fun e side k => by
    constructor
    · rintro ⟨i, hi⟩ hnot
      have heq := hM.1.edge_unique hi hnot (Sym2.mem_mk_right _ _)
        (by cases side <;> simp)
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · intro hnot
      obtain ⟨f, hf, hmem⟩ := hM.2 (Sum.inr ⟨e, side, k⟩)
      induction f using Sym2.ind with | h x y =>
      have hadj := mem_edgeFinset_adj.mp (hM.1.1 hf)
      rcases Sym2.mem_iff.mp hmem with h | h
      · subst h; cases y with
        | inl p =>
          have hp : edgeEnd e side = p.1 := hadj
          exact ⟨hp ▸ p.2, by
            rw [Sym2.eq_swap] at hf
            cases p with | mk v i => dsimp only at hp; subst hp; exact hf⟩
        | inr q =>
          rcases q with ⟨e', s', k'⟩
          obtain ⟨heq, hkeq, hsne⟩ := hadj
          subst heq
          have hk' : k' = k := Fin.ext hkeq.symm
          subst hk'
          have hs' : s' = !side := bool_eq_not_of_ne hsne
          subst hs'
          exact False.elim (hnot (by cases side <;> simpa [Sym2.eq_swap] using hf))
      · subst h; cases x with
        | inl p =>
          have hp : edgeEnd e side = p.1 := hadj
          exact ⟨hp ▸ p.2, by
            cases p with | mk v i => dsimp only at hp; subst hp; exact hf⟩
        | inr q =>
          rcases q with ⟨e', s', k'⟩
          obtain ⟨heq, hkeq, hsne⟩ := hadj
          subst heq
          have hk' : k' = k := Fin.ext hkeq
          subst hk'
          have hs' : s' = !side := bool_eq_not_of_ne hsne.symm
          subst hs'
          exact False.elim (hnot (by cases side <;> simpa [Sym2.eq_swap] using hf))
  refine ⟨fun e he => by simp [bFactorOfTuttePM, he],
    fun e he => by
      dsimp only [bFactorOfTuttePM]; simp only [he, ↓reduceDIte]
      exact (Finset.card_le_univ _).trans (by simp),
    fun v => ?_⟩
  let Active := {t : Σ e : {e : Sym2 V // e ∈ G.edgeFinset}, Bool × Fin (u e.1) //
    edgeEnd t.1 t.2.1 = v ∧
      s(Sum.inr ⟨t.1, false, t.2.2⟩, Sum.inr ⟨t.1, true, t.2.2⟩) ∉ M}
  have hbij_card : Fintype.card Active = b v := by
    let φ : Active → Fin (b v) := fun t =>
      Classical.choose ((hside_iff t.1.1 t.1.2.1 t.1.2.2).mpr t.2.2) |> fun i => t.2.1 ▸ i
    have hφ_mem : ∀ t : Active,
        s(Sum.inl ⟨v, φ t⟩, Sum.inr t.1) ∈ M := fun t => by
      have hspec := Classical.choose_spec ((hside_iff t.1.1 t.1.2.1 t.1.2.2).mpr t.2.2)
      rcases t with ⟨⟨e, s, k⟩, hv, hact⟩
      dsimp only [φ] at *
      subst hv; exact hspec
    have hbij : Function.Bijective φ := by
      constructor
      · intro t₁ t₂ heq
        have h1 := hφ_mem t₁; have h2 := hφ_mem t₂
        rw [heq] at h1
        have := hM.1.edge_unique h1 h2 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        rcases Sym2.eq_iff.mp this with ⟨_, hr⟩ | ⟨hr, _⟩
        · exact Subtype.ext (Sum.inr.inj hr)
        · cases hr
      · intro i
        obtain ⟨f, hf, hmem⟩ := hM.2 (Sum.inl ⟨v, i⟩)
        induction f using Sym2.ind with | h x y =>
        have hadj := mem_edgeFinset_adj.mp (hM.1.1 hf)
        rcases Sym2.mem_iff.mp hmem with h | h
        · subst h; cases y with
          | inl _ => exact False.elim hadj
          | inr q =>
            have hv : edgeEnd q.1 q.2.1 = v := hadj
            have hact : s(Sum.inr ⟨q.1, false, q.2.2⟩, Sum.inr ⟨q.1, true, q.2.2⟩) ∉ M :=
              (hside_iff q.1 q.2.1 q.2.2).mp ⟨hv.symm ▸ i, by
                rcases q with ⟨e, s, k⟩; dsimp only at hv; subst hv; exact hf⟩
            refine ⟨⟨q, hv, hact⟩, ?_⟩
            have h1 := hφ_mem ⟨q, hv, hact⟩
            have heq := hM.1.edge_unique h1 hf (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
            rcases Sym2.eq_iff.mp heq with ⟨hl, _⟩ | ⟨hl, _⟩
            · exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj hl)).2
            · cases hl
        · subst h; cases x with
          | inl _ => exact False.elim hadj
          | inr q =>
            have hv : edgeEnd q.1 q.2.1 = v := hadj
            have hact : s(Sum.inr ⟨q.1, false, q.2.2⟩, Sum.inr ⟨q.1, true, q.2.2⟩) ∉ M :=
              (hside_iff q.1 q.2.1 q.2.2).mp ⟨hv.symm ▸ i, by
                rw [Sym2.eq_swap] at hf
                rcases q with ⟨e, s, k⟩; dsimp only at hv; subst hv; exact hf⟩
            refine ⟨⟨q, hv, hact⟩, ?_⟩
            have h1 := hφ_mem ⟨q, hv, hact⟩
            rw [Sym2.eq_swap] at hf
            have heq := hM.1.edge_unique h1 hf (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
            rcases Sym2.eq_iff.mp heq with ⟨hl, _⟩ | ⟨hl, _⟩
            · exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj hl)).2
            · cases hl
    rw [Fintype.card_of_bijective hbij, Fintype.card_fin]
  have hsum_eq : ∑ e ∈ incidentEdges G v, bFactorOfTuttePM M e = Fintype.card Active := by
    rw [← Finset.card_univ]
    have hpart : (Finset.univ : Finset Active) =
        (incidentEdges G v).biUnion fun e =>
          Finset.univ.filter (fun t : Active => t.1.1.1 = e) := by
      ext t; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => ⟨t.1.1.1, mem_incidentEdges.mpr ⟨t.1.1.2, (mem_edge_iff_exists_side t.1.1 v).mpr ⟨t.1.2.1, t.2.1⟩⟩, rfl⟩,
        fun _ => trivial⟩
    have hdisj : (incidentEdges G v : Set (Sym2 V)).PairwiseDisjoint
        (fun e => Finset.univ.filter (fun t : Active => t.1.1.1 = e)) := by
      intro e₁ _ e₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro t h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨heG, hv⟩ := mem_incidentEdges.mp he
    obtain ⟨side₀, hside₀⟩ := (mem_edge_iff_exists_side ⟨e, heG⟩ v).mp hv
    dsimp only [bFactorOfTuttePM]; simp only [heG, ↓reduceDIte]
    refine Finset.card_bij
      (fun (k : Fin (u e)) hk => (⟨⟨⟨e, heG⟩, side₀, k⟩, hside₀, (Finset.mem_filter.mp hk).2⟩ : Active))
      (fun _ _ => by simp)
      (fun _ _ _ _ h => Fin.ext (congrArg (fun t : Active => t.1.2.2.1) h))
      (fun t ht => by
        have hte : t.1.1.1 = e := (Finset.mem_filter.mp ht).2
        have hsub : t.1.1 = ⟨e, heG⟩ := Subtype.ext hte
        rcases t with ⟨⟨e', s', k'⟩, hv', hact'⟩
        dsimp only at hsub; subst hsub
        have hs : s' = side₀ := edgeEnd_unique_side ⟨e, heG⟩ (hv'.trans hside₀.symm)
        subst hs
        exact ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact'⟩, rfl⟩)
  omega

/-- **Tutte's `b`-Factor Reduction Equivalence:**
`G` has a capacitated `(b, u)`-factor if and only if `tutteGraph G b u` has a perfect matching. -/
theorem hasBFactor_iff_tutteGraph_hasPerfectMatching (G : SimpleGraph V) (b : V → ℕ)
    (u : Sym2 V → ℕ) :
    (∃ f : Sym2 V → ℕ, IsBFactor G b u f) ↔ HasPerfectMatching (tutteGraph G b u) := by
  constructor
  · rintro ⟨f, hf⟩
    let Used (v : V) := Σ e : {e : Sym2 V // e ∈ G.edgeFinset},
      {s : Bool // edgeEnd e s = v} × Fin (f e.1)
    have hcard_used : ∀ v : V, Fintype.card (Used v) = b v := fun v => by
      rw [Fintype.card_sigma, ← hf.2.2 v]
      calc ∑ e : {e : Sym2 V // e ∈ G.edgeFinset},
              Fintype.card ({s : Bool // edgeEnd e s = v} × Fin (f e.1))
            = ∑ e ∈ G.edgeFinset.attach, (if v ∈ e.1 then f e.1 else 0) := by
                refine Finset.sum_bij (fun e _ => e) (fun _ _ => Finset.mem_attach _ _)
                  (fun _ _ _ _ h => h) (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) fun e _ => ?_
                rw [Fintype.card_prod, Fintype.card_fin]
                by_cases hve : v ∈ e.1
                · obtain ⟨s₀, hs₀⟩ := (mem_edge_iff_exists_side e v).mp hve
                  have hc1 : Fintype.card {s : Bool // edgeEnd e s = v} = 1 :=
                    Fintype.card_eq_one_iff.mpr ⟨⟨s₀, hs₀⟩, fun s => Subtype.ext (edgeEnd_unique_side e (s.2.trans hs₀.symm))⟩
                  simp [hve, hc1]
                · have hc0 : Fintype.card {s : Bool // edgeEnd e s = v} = 0 :=
                    Fintype.card_eq_zero_iff.mpr ⟨fun s => hve ((mem_edge_iff_exists_side e v).mpr ⟨s.1, s.2⟩)⟩
                  simp [hve, hc0]
          _ = ∑ e ∈ G.edgeFinset, if v ∈ e then f e else 0 :=
                Finset.sum_attach G.edgeFinset (fun e => if v ∈ e then f e else 0)
          _ = ∑ e ∈ G.edgeFinset.filter (fun e => v ∈ e), f e := by rw [← Finset.sum_filter]
    let eqv : ∀ v : V, Used v ≃ Fin (b v) := fun v =>
      Fintype.equivOfCardEq (by rw [hcard_used v, Fintype.card_fin])
    let pair : TutteVert G b u → TutteVert G b u := fun x =>
      match x with
      | Sum.inl ⟨v, i⟩ =>
        let t := (eqv v).symm i
        Sum.inr ⟨t.1, t.2.1.1, ⟨t.2.2.1, lt_of_lt_of_le t.2.2.2 (hf.2.1 t.1.1 t.1.2)⟩⟩
      | Sum.inr ⟨e, side, k⟩ =>
        if hk : k.1 < f e.1 then
          Sum.inl ⟨edgeEnd e side, eqv (edgeEnd e side) ⟨e, ⟨side, rfl⟩, ⟨k.1, hk⟩⟩⟩
        else
          Sum.inr ⟨e, !side, k⟩
    refine ⟨_, isPerfectMatching_of_adj_involution (tutteGraph G b u) pair ?_ ?_⟩
    · intro x; cases x with
      | inl p => exact ((eqv p.1).symm p.2).2.1.2
      | inr q =>
        rcases q with ⟨e, side, k⟩
        dsimp only [pair]; split_ifs with hk
        · rfl
        · exact ⟨rfl, rfl, by cases side <;> decide⟩
    · intro x; cases x with
      | inl p =>
        rcases p with ⟨v, i⟩
        dsimp only [pair]
        have happ : eqv v ((eqv v).symm i) = i := (eqv v).apply_symm_apply i
        generalize (eqv v).symm i = t at happ ⊢
        rcases t with ⟨e, ⟨s, hs⟩, k⟩
        have hlt : k.1 < f e.1 := k.2
        simp only [hlt, ↓reduceDIte]
        subst hs
        exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq happ))
      | inr q =>
        rcases q with ⟨e, side, k⟩
        dsimp only [pair]; split_ifs with hk
        · dsimp only
          rw [(eqv (edgeEnd e side)).symm_apply_apply]
        · simp only [hk, ↓reduceDIte, Bool.not_not]
  · rintro ⟨M, hM⟩
    exact ⟨bFactorOfTuttePM M, bFactorOfTuttePM_isBFactor hM⟩

/-- Edge weight lift to `tutteGraph G b u`: puts `w e` on every `false`-side copy
`s(inl ⟨edgeLo e, i⟩, inr ⟨e, false, k⟩)` and `0` on all other edges. -/
noncomputable def tutteWeight {G : SimpleGraph V} {b : V → ℕ} {u : Sym2 V → ℕ}
    (w : Sym2 V → ℝ) : Sym2 (TutteVert G b u) → ℝ :=
  Sym2.lift ⟨fun x y => match x, y with
    | Sum.inl _, Sum.inr ⟨e, false, _⟩ => w e.1
    | Sum.inr ⟨e, false, _⟩, Sum.inl _ => w e.1
    | _, _ => 0,
    fun x y => by
      cases x with
      | inl _ => cases y with | inl _ => rfl | inr q => rcases q with ⟨_, s, _⟩; cases s <;> rfl
      | inr p => rcases p with ⟨_, s, _⟩; cases y with
        | inl _ => cases s <;> rfl
        | inr q => rcases q with ⟨_, s', _⟩; cases s <;> cases s' <;> rfl⟩

/-- **Weighted `b`-Factor Reduction:** the `tutteWeight w` weight of any perfect matching `M` of
`tutteGraph G b u` equals the exact `w`-weight of the induced `(b, u)`-factor `bFactorOfTuttePM M`. -/
theorem weighted_bFactor_eq_tutteGraph_pm {G : SimpleGraph V} {b : V → ℕ} {u : Sym2 V → ℕ}
    (w : Sym2 V → ℝ) {M : Finset (Sym2 (TutteVert G b u))}
    (hM : IsPerfectMatching (tutteGraph G b u) M) :
    matchingWeight (tutteWeight w) M = ∑ e ∈ G.edgeFinset, w e * (bFactorOfTuttePM M e : ℝ) := by
  let Mfalse := M.filter (fun g => tutteWeight w g ≠ 0)
  have hlhs : matchingWeight (tutteWeight w) M = ∑ g ∈ Mfalse, tutteWeight w g := by
    dsimp only [matchingWeight]
    rw [Finset.sum_subset (Finset.filter_subset _ _)]
    intro g hg hnot
    exact by_contra fun hne => hnot (Finset.mem_filter.mpr ⟨hg, hne⟩)
  rw [hlhs]
  have hpart : Mfalse = G.edgeFinset.attach.biUnion fun e =>
      Mfalse.filter (fun g => ∃ (i : Fin (b (edgeLo e))) (k : Fin (u e.1)),
        g = s(Sum.inl ⟨edgeLo e, i⟩, Sum.inr ⟨e, false, k⟩)) := by
    ext g; simp only [Mfalse, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨hgM, hne⟩
      induction g using Sym2.ind with | h x y =>
      have hadj := mem_edgeFinset_adj.mp (hM.1.1 hgM)
      cases x with
      | inl p => cases y with
        | inl _ => exact False.elim hadj
        | inr q =>
          rcases q with ⟨e, s, k⟩
          cases s with
          | true => exact False.elim (hne rfl)
          | false =>
            have hp : edgeLo e = p.1 := hadj
            refine ⟨e, ⟨hgM, hne⟩, hp ▸ p.2, k, ?_⟩
            rcases p with ⟨v, i⟩; dsimp only at hp; subst hp; rfl
      | inr q => cases y with
        | inl p =>
          rcases q with ⟨e, s, k⟩
          cases s with
          | true => exact False.elim (hne rfl)
          | false =>
            have hp : edgeLo e = p.1 := hadj
            refine ⟨e, ⟨hgM, hne⟩, hp ▸ p.2, k, ?_⟩
            rcases p with ⟨v, i⟩; dsimp only at hp; subst hp; exact Sym2.eq_swap
        | inr q' => rcases q' with ⟨_, s', _⟩; cases s' <;> exact False.elim (hne (by simp [tutteWeight]))
    · rintro ⟨_, h, _⟩; exact h
  have hdisj : (G.edgeFinset.attach : Set _).PairwiseDisjoint (fun e =>
      Mfalse.filter (fun g => ∃ (i : Fin (b (edgeLo e))) (k : Fin (u e.1)),
        g = s(Sum.inl ⟨edgeLo e, i⟩, Sum.inr ⟨e, false, k⟩))) := by
    intro e₁ _ e₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro g h1 h2
    obtain ⟨_, i₁, k₁, rfl⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, i₂, k₂, heq⟩ := Finset.mem_filter.mp h2
    rcases Sym2.eq_iff.mp heq with ⟨_, hr⟩ | ⟨hr, _⟩
    · exact hne (congrArg Sigma.fst (Sum.inr.inj hr))
    · cases hr
  rw [hpart, Finset.sum_biUnion hdisj, ← Finset.sum_attach G.edgeFinset (fun e => w e * (bFactorOfTuttePM M e : ℝ))]
  refine Finset.sum_congr rfl fun e _ => ?_
  let Ke := Finset.univ.filter (fun k : Fin (u e.1) =>
    s(Sum.inr ⟨e, false, k⟩, Sum.inr ⟨e, true, k⟩) ∉ M)
  have hbf : bFactorOfTuttePM M e.1 = Ke.card := by simp [bFactorOfTuttePM, e.2, Ke]
  rw [hbf]
  have hsum_e : ∑ g ∈ Mfalse.filter (fun g => ∃ (i : Fin (b (edgeLo e))) (k : Fin (u e.1)),
      g = s(Sum.inl ⟨edgeLo e, i⟩, Sum.inr ⟨e, false, k⟩)), tutteWeight w g =
      ∑ _k ∈ Ke, w e.1 := by
    by_cases hw0 : w e.1 = 0
    · simp only [hw0, Finset.sum_const_zero]
      exact Finset.sum_eq_zero fun g hg => by
        obtain ⟨_, i, k, rfl⟩ := Finset.mem_filter.mp hg; simp [tutteWeight, hw0]
    · have hex_i : ∀ k ∈ Ke, ∃ i : Fin (b (edgeLo e)),
          s(Sum.inl ⟨edgeLo e, i⟩, Sum.inr ⟨e, false, k⟩) ∈ M := fun k hk => by
        obtain ⟨f, hf, hfm⟩ := hM.2 (Sum.inr ⟨e, false, k⟩)
        induction f using Sym2.ind with | h x y =>
        have hadj := mem_edgeFinset_adj.mp (hM.1.1 hf)
        rcases Sym2.mem_iff.mp hfm with h | h
        · subst h; cases y with
          | inl p =>
            have hp : edgeLo e = p.1 := hadj
            exact ⟨hp ▸ p.2, by rw [Sym2.eq_swap] at hf; rcases p with ⟨v, i⟩; dsimp only at hp; subst hp; exact hf⟩
          | inr q =>
            rcases q with ⟨e', s', k'⟩; obtain ⟨heq, hkeq, hsne⟩ := hadj; subst heq
            have hk' : k' = k := Fin.ext hkeq.symm; subst hk'
            cases s'
            · exact absurd rfl hsne
            · exact False.elim ((Finset.mem_filter.mp hk).2 hf)
        · subst h; cases x with
          | inl p =>
            have hp : edgeLo e = p.1 := hadj
            exact ⟨hp ▸ p.2, by rcases p with ⟨v, i⟩; dsimp only at hp; subst hp; exact hf⟩
          | inr q =>
            rcases q with ⟨e', s', k'⟩; obtain ⟨heq, hkeq, hsne⟩ := hadj; subst heq
            have hk' : k' = k := Fin.ext hkeq; subst hk'
            cases s'
            · exact absurd rfl hsne
            · exact False.elim ((Finset.mem_filter.mp hk).2 (by rwa [Sym2.eq_swap]))
      refine (Finset.sum_bij
        (fun (k : Fin (u e.1)) hk => s(Sum.inl ⟨edgeLo e, Classical.choose (hex_i k hk)⟩, Sum.inr ⟨e, false, k⟩))
        (fun k hk => Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Classical.choose_spec (hex_i k hk), by simpa [tutteWeight] using hw0⟩,
           Classical.choose (hex_i k hk), k, rfl⟩)
        (fun k₁ _ k₂ _ heq => by
          rcases Sym2.eq_iff.mp heq with ⟨_, hr⟩ | ⟨hr, _⟩
          · exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hr)).2)
          · cases hr)
        (fun g hg => by
          simp only [Finset.mem_filter] at hg
          obtain ⟨⟨hgM, _⟩, i, k, rfl⟩ := hg
          have hk : k ∈ Ke := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hnot => by
            have := hM.1.edge_unique hgM hnot (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
            rcases Sym2.eq_iff.mp this with ⟨hl, _⟩ | ⟨hl, _⟩ <;> cases hl⟩
          refine ⟨k, hk, hM.1.edge_unique (Classical.choose_spec (hex_i k hk)) hgM (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)⟩)
        (fun _ _ => rfl)).symm
  rw [hsum_e, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The positive-capacity spanning subgraph of `G` retaining only edges with `0 < u e`. -/
def posCapGraph (G : SimpleGraph V) (u : Sym2 V → ℕ) : SimpleGraph V where
  Adj a c := G.Adj a c ∧ 0 < u s(a, c)
  symm := ⟨fun _ _ ⟨h, hp⟩ => ⟨G.symm.symm _ _ h, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩

/-- Number of connected components `K` of `posCapGraph G u - (S ∪ T)` such that
`b(K) + u(E(K, T))` is odd. (When all edges have positive capacity, `posCapGraph G u = G`.) -/
noncomputable def bFactorOddComps (G : SimpleGraph V) (b : V → ℕ) (u : Sym2 V → ℕ)
    (S T : Finset V) : ℕ :=
  (Finset.univ.filter (fun C : (deleteVerts (posCapGraph G u) (S ∪ T)).ConnectedComponent =>
    Odd (∑ v ∈ compVerts (deleteVerts (posCapGraph G u) (S ∪ T)) C, b v.1 +
         ∑ e ∈ betweenEdges G ((compVerts (deleteVerts (posCapGraph G u) (S ∪ T)) C).image Subtype.val) T, u e))).card

/-- General 1-vertex-deletion lemma: if `x ∈ U` has neighbors in at most 2 distinct connected
components of `deleteVerts H U`, then restoring `x` decreases `oddComponents` by at most `1`. -/
private lemma oddComponents_erase_ge_sub_one {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {U : Finset W} {x : W} (hx : x ∈ U)
    (hcomp2 : ∃ S : Finset (deleteVerts H U).ConnectedComponent, S.card ≤ 2 ∧
      ∀ y : {w : W // w ∉ U}, H.Adj x y.1 → (deleteVerts H U).connectedComponentMk y ∈ S) :
    oddComponents (deleteVerts H U) ≤ oddComponents (deleteVerts H (U.erase x)) + 1 := by
  obtain ⟨S, hScard, hSnb⟩ := hcomp2
  let H₀ := deleteVerts H U
  let H₁ := deleteVerts H (U.erase x)
  let ι : H₀ →g H₁ :=
    { toFun := fun v => ⟨v.1, fun hm => v.2 (Finset.mem_of_mem_erase hm)⟩
      map_rel' := fun h => h }
  let hmap_comp : H₀.ConnectedComponent → H₁.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map ι
  let x₁ : {w : W // w ∉ U.erase x} := ⟨x, Finset.notMem_erase x U⟩
  have hno_reach : ∀ y : {w : W // w ∉ U}, H₀.connectedComponentMk y ∉ S →
      ¬H₁.Reachable x₁ (ι y) := fun y hy hreach => by
    obtain ⟨p⟩ := hreach
    have hrev : ∀ {u v : {w : W // w ∉ U.erase x}} (r : H₁.Walk u v),
        v = x₁ → (hu : u ≠ x₁) →
        ∃ z : {w : W // w ∉ U}, H.Adj x z.1 ∧
          H₀.Reachable z ⟨u.1, fun h => u.2 (Finset.mem_erase.mpr ⟨fun hx => hu (Subtype.ext hx), h⟩)⟩ := by
      intro u v r; induction r with
      | nil => intro hv hu; exact absurd hv hu
      | @cons u m v hum r ihr =>
        intro hv hu
        by_cases hm : m = x₁
        · subst hm
          exact ⟨⟨u.1, fun h => u.2 (Finset.mem_erase.mpr ⟨fun hx => hu (Subtype.ext hx), h⟩)⟩,
            hum.symm, SimpleGraph.Reachable.refl _⟩
        · obtain ⟨z, hxz, hz⟩ := ihr hv hm
          exact ⟨z, hxz, hz.trans (SimpleGraph.Adj.reachable hum.symm)⟩
    have hy_ne : ι y ≠ x₁ := fun h => y.2 (by have : y.1 = x := congrArg Subtype.val h; exact this ▸ hx)
    obtain ⟨z, hxz, hz⟩ := hrev p.reverse rfl hy_ne
    have hcomp_eq : H₀.connectedComponentMk z = H₀.connectedComponentMk y :=
      SimpleGraph.ConnectedComponent.sound hz
    exact hy (hcomp_eq ▸ hSnb z hxz)
  have hcomp_inj : ∀ C₁ C₂ : H₀.ConnectedComponent, C₁ ∉ S → hmap_comp C₁ = hmap_comp C₂ → C₁ = C₂ := by
    intro C₁ C₂ hC₁ heq
    obtain ⟨y₁, rfl⟩ := C₁.exists_rep; obtain ⟨y₂, rfl⟩ := C₂.exists_rep
    change H₁.connectedComponentMk (ι y₁) = H₁.connectedComponentMk (ι y₂) at heq
    have hreach : H₁.Reachable (ι y₁) (ι y₂) := SimpleGraph.ConnectedComponent.exact heq
    have hwalk : ∀ {a b : {w : W // w ∉ U.erase x}} (r : H₁.Walk a b),
        (∀ w ∈ r.support, w ≠ x₁) →
        (ha : a.1 ∉ U) → (hb : b.1 ∉ U) →
        H₀.Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b r; induction r with
      | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
      | @cons a m b ham r ihr =>
        intro hall ha hb
        have hm_ne : m ≠ x₁ := hall m (by simp)
        have hmU : m.1 ∉ U := fun hm => m.2 (Finset.mem_erase.mpr ⟨fun h => hm_ne (Subtype.ext h), hm⟩)
        exact SimpleGraph.Reachable.trans
          (SimpleGraph.Adj.reachable (show H₀.Adj ⟨a.1, ha⟩ ⟨m.1, hmU⟩ from ham))
          (ihr (fun w hw => hall w (List.mem_cons_of_mem _ hw)) hmU hb)
    obtain ⟨p⟩ := hreach
    have hno_x : ∀ w ∈ p.support, w ≠ x₁ := fun w hw heq => by
      subst heq; exact hno_reach y₁ hC₁ ⟨(p.takeUntil x₁ hw).reverse⟩
    exact SimpleGraph.ConnectedComponent.sound (hwalk p hno_x y₁.2 y₂.2)
  have hcard_eq : ∀ C : H₀.ConnectedComponent, C ∉ S →
      (compVerts H₁ (hmap_comp C)).card = (compVerts H₀ C).card := fun C hC => by
    refine (Finset.card_bij (fun (y : {w : W // w ∉ U}) _ => ι y)
      (fun y hy => mem_compVerts.mpr (by rw [← mem_compVerts.mp hy]; exact SimpleGraph.ConnectedComponent.map_mk ι y))
      (fun _ _ _ _ h => Subtype.ext (congrArg (fun t : {w : W // w ∉ U.erase x} => t.1) h))
      (fun z hz => by
        have hzne : z ≠ x₁ := fun h => by
          subst h; obtain ⟨y, rfl⟩ := C.exists_rep
          have hz' : H₁.connectedComponentMk x₁ = H₁.connectedComponentMk (ι y) := mem_compVerts.mp hz
          exact hno_reach y hC (SimpleGraph.ConnectedComponent.exact hz')
        have hzU : z.1 ∉ U := fun h => z.2 (Finset.mem_erase.mpr ⟨fun h' => hzne (Subtype.ext h'), h⟩)
        have hsame : hmap_comp (H₀.connectedComponentMk ⟨z.1, hzU⟩) = hmap_comp C := by
          dsimp only [hmap_comp]; rw [SimpleGraph.ConnectedComponent.map_mk]; exact mem_compVerts.mp hz
        exact ⟨⟨z.1, hzU⟩, mem_compVerts.mpr (hcomp_inj _ _ hC hsame.symm).symm, rfl⟩)).symm
  let Odd₀ := Finset.univ.filter (fun C : H₀.ConnectedComponent => Odd (compVerts H₀ C).card)
  let Odd₁ := Finset.univ.filter (fun C : H₁.ConnectedComponent => Odd (compVerts H₁ C).card)
  have hsub_out : (Odd₀ \ S).image hmap_comp ⊆ Odd₁ := fun C₁ hC₁ => by
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨hCo, hCS⟩ := Finset.mem_sdiff.mp hC
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcard_eq C hCS]; exact (Finset.mem_filter.mp hCo).2⟩
  have hcard_out : (Odd₀ \ S).card ≤ Odd₁.card := by
    rw [← Finset.card_image_of_injOn (fun C₁ h1 C₂ h2 heq => hcomp_inj C₁ C₂ (Finset.mem_sdiff.mp h1).2 heq)]
    exact Finset.card_le_card hsub_out
  -- Parity! `|H₁| = |H₀| + 1`, so `Odd₁.card ≡ Odd₀.card + 1 (mod 2)`!
  have hpar : (Odd₁.card + Odd₀.card) % 2 = 1 := by
    have hp0 := oddComponents_mod_two H₀
    have hp1 := oddComponents_mod_two H₁
    have hc0 := card_vertDel U
    have hc1 := card_vertDel (U.erase x)
    have hce := Finset.card_erase_of_mem hx
    have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨x, hx⟩
    have hle : U.card ≤ Fintype.card W := Finset.card_le_univ U
    change Odd₀.card % 2 = _ at hp0; change Odd₁.card % 2 = _ at hp1
    omega
  have hdiff : Odd₀.card ≤ Odd₁.card + 2 := by
    have h1 : Odd₀.card ≤ (Odd₀ \ S).card + S.card := by
      have := Finset.card_le_card (show Odd₀ ⊆ (Odd₀ \ S) ∪ S from fun C hC => by
        by_cases hCS : C ∈ S; exact Finset.mem_union_right _ hCS; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hC, hCS⟩))
      exact this.trans (Finset.card_union_le _ _)
    omega
  change Odd₀.card ≤ Odd₁.card + 1
  omega

private lemma hasBFactor_implies_tutte (G : SimpleGraph V) (b : V → ℕ) (u : Sym2 V → ℕ)
    (h : ∃ f : Sym2 V → ℕ, IsBFactor G b u f) :
    ∀ S T : Finset V, Disjoint S T →
      (∑ v ∈ T, b v) + bFactorOddComps G b u S T ≤
        (∑ v ∈ S, b v) + ∑ v ∈ T, ∑ e ∈ incidentEdges G v \ betweenEdges G S {v}, u e := by
    obtain ⟨f, hf⟩ := h
    intro S T hST
    let H := deleteVerts (posCapGraph G u) (S ∪ T)
    let OddC := Finset.univ.filter (fun C : H.ConnectedComponent =>
      Odd (∑ v ∈ compVerts H C, b v.1 +
           ∑ e ∈ betweenEdges G ((compVerts H C).image Subtype.val) T, u e))
    have hcomp_ge1 : ∀ C ∈ OddC,
        1 ≤ ∑ e ∈ betweenEdges G ((compVerts H C).image Subtype.val) S, f e +
            (∑ e ∈ betweenEdges G ((compVerts H C).image Subtype.val) T, u e -
             ∑ e ∈ betweenEdges G ((compVerts H C).image Subtype.val) T, f e) := by
      intro C hC
      let K := (compVerts H C).image Subtype.val
      have hK_disj_ST : Disjoint K (S ∪ T) := Finset.disjoint_left.mpr fun v hv hst => by
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv; exact w.2 hst
      have hK_disj_S : Disjoint K S := hK_disj_ST.mono_right Finset.subset_union_left
      have hK_disj_T : Disjoint K T := hK_disj_ST.mono_right Finset.subset_union_right
      have hhand := sum_incident_eq_two_inner_add_cut G K f
      rw [smul_eq_mul] at hhand
      have hdegK : ∑ v ∈ K, ∑ e ∈ incidentEdges G v, f e = ∑ v ∈ compVerts H C, b v.1 := by
        rw [Finset.sum_congr rfl fun v _ => hf.2.2 v, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      have hcutK_sum : ∑ e ∈ cutEdges G K, f e =
          ∑ e ∈ betweenEdges G K S, f e + ∑ e ∈ betweenEdges G K T, f e := by
        have hsub : betweenEdges G K S ∪ betweenEdges G K T ⊆ cutEdges G K := fun e he => by
          rcases Finset.mem_union.mp he with h1 | h2
          · obtain ⟨heG, a, ha, c, hcS, rfl⟩ := mem_betweenEdges.mp h1
            exact mem_cutEdges.mpr ⟨heG, a, ha, c, Finset.disjoint_right.mp hK_disj_S hcS, rfl⟩
          · obtain ⟨heG, a, ha, c, hcT, rfl⟩ := mem_betweenEdges.mp h2
            exact mem_cutEdges.mpr ⟨heG, a, ha, c, Finset.disjoint_right.mp hK_disj_T hcT, rfl⟩
        have hdisj_KS_KT : Disjoint (betweenEdges G K S) (betweenEdges G K T) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          obtain ⟨_, a₁, ha1, c₁, hc1, rfl⟩ := mem_betweenEdges.mp h1
          obtain ⟨_, a₂, ha2, c₂, hc2, heq⟩ := mem_betweenEdges.mp h2
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact Finset.disjoint_left.mp hST hc1 (h ▸ hc2)
          · exact Finset.disjoint_left.mp hK_disj_T ha1 (h ▸ hc2)
        rw [← Finset.sum_union hdisj_KS_KT]
        refine (Finset.sum_subset hsub fun e he hnot => ?_).symm
        obtain ⟨heG, a, ha, c, hc, rfl⟩ := mem_cutEdges.mp he
        by_cases hu0 : u s(a, c) = 0
        · have := hf.2.1 s(a, c) heG; omega
        · exfalso
          have hcS : c ∉ S := fun h => hnot (Finset.mem_union_left _ (mem_betweenEdges.mpr ⟨heG, a, ha, c, h, rfl⟩))
          have hcT : c ∉ T := fun h => hnot (Finset.mem_union_right _ (mem_betweenEdges.mpr ⟨heG, a, ha, c, h, rfl⟩))
          have hcST : c ∉ S ∪ T := by simp [hcS, hcT]
          obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
          have hadj : H.Adj a' ⟨c, hcST⟩ := ⟨mem_edgeFinset_adj.mp heG, Nat.pos_of_ne_zero hu0⟩
          have hcK : c ∈ K := Finset.mem_image.mpr
            ⟨⟨c, hcST⟩, mem_compVerts.mpr ((adj_same_comp hadj).symm.trans (mem_compVerts.mp ha')), rfl⟩
          exact hc hcK
      rw [hdegK, hcutK_sum] at hhand
      have hKT_le : ∑ e ∈ betweenEdges G K T, f e ≤ ∑ e ∈ betweenEdges G K T, u e :=
        Finset.sum_le_sum fun e he => hf.2.1 e (mem_betweenEdges.mp he).1
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hC).2
      change ∑ v ∈ compVerts H C, b v.1 + ∑ e ∈ betweenEdges G K T, u e = 2 * k + 1 at hk
      change 1 ≤ ∑ e ∈ betweenEdges G K S, f e + (∑ e ∈ betweenEdges G K T, u e - ∑ e ∈ betweenEdges G K T, f e)
      omega
    -- Sum `hcomp_ge1` over `C ∈ OddC`, noting all `betweenEdges` are pairwise disjoint!
    have hsum_KS : ∑ C ∈ OddC, ∑ e ∈ betweenEdges G ((compVerts H C).image Subtype.val) S, f e ≤
        ∑ v ∈ S, b v := by
      have hdisj : (OddC : Set H.ConnectedComponent).PairwiseDisjoint
          (fun C => betweenEdges G ((compVerts H C).image Subtype.val) S) := by
        intro C₁ _ C₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨_, a₁, ha1, c₁, hc1, rfl⟩ := mem_betweenEdges.mp h1
        obtain ⟨_, a₂, ha2, c₂, hc2, heq⟩ := mem_betweenEdges.mp h2
        obtain ⟨w₁, hw1, rfl⟩ := Finset.mem_image.mp ha1
        obtain ⟨w₂, hw2, rfl⟩ := Finset.mem_image.mp ha2
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact Finset.disjoint_left.mp (compVerts_disjoint hne) hw1 (Subtype.ext h ▸ hw2)
        · exact w₁.2 (Finset.mem_union_left _ (h ▸ hc2))
      rw [← Finset.sum_biUnion hdisj]
      calc ∑ e ∈ OddC.biUnion (fun C => betweenEdges G ((compVerts H C).image Subtype.val) S), f e
          ≤ ∑ e ∈ cutEdges G S, f e := Finset.sum_le_sum_of_subset fun e he => by
              obtain ⟨C, _, hce⟩ := Finset.mem_biUnion.mp he
              obtain ⟨heG, a, ha, c, hcS, rfl⟩ := mem_betweenEdges.mp hce
              obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ha
              exact mem_cutEdges.mpr ⟨heG, c, hcS, w.1, fun hm => w.2 (Finset.mem_union_left _ hm), Sym2.eq_swap⟩
        _ ≤ ∑ v ∈ S, ∑ e ∈ incidentEdges G v, f e := by
              have h := sum_incident_eq_two_inner_add_cut G S f; rw [smul_eq_mul] at h; omega
        _ = ∑ v ∈ S, b v := Finset.sum_congr rfl fun v _ => hf.2.2 v
    have hsum_T_slack :
        ∑ C ∈ OddC, (∑ e ∈ betweenEdges G ((compVerts H C).image Subtype.val) T, u e -
                     ∑ e ∈ betweenEdges G ((compVerts H C).image Subtype.val) T, f e) ≤
        ∑ e ∈ betweenEdges G (Finset.univ.filter (fun v => v ∉ S ∪ T)) T, u e -
        ∑ e ∈ betweenEdges G (Finset.univ.filter (fun v => v ∉ S ∪ T)) T, f e := by
      let R := Finset.univ.filter (fun v => v ∉ S ∪ T)
      have hdisj : (OddC : Set H.ConnectedComponent).PairwiseDisjoint
          (fun C => betweenEdges G ((compVerts H C).image Subtype.val) T) := by
        intro C₁ _ C₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨_, a₁, ha1, c₁, hc1, rfl⟩ := mem_betweenEdges.mp h1
        obtain ⟨_, a₂, ha2, c₂, hc2, heq⟩ := mem_betweenEdges.mp h2
        obtain ⟨w₁, hw1, rfl⟩ := Finset.mem_image.mp ha1
        obtain ⟨w₂, hw2, rfl⟩ := Finset.mem_image.mp ha2
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact Finset.disjoint_left.mp (compVerts_disjoint hne) hw1 (Subtype.ext h ▸ hw2)
        · exact w₁.2 (Finset.mem_union_right _ (h ▸ hc2))
      have hsub : OddC.biUnion (fun C => betweenEdges G ((compVerts H C).image Subtype.val) T) ⊆
          betweenEdges G R T := fun e he => by
        obtain ⟨C, _, hce⟩ := Finset.mem_biUnion.mp he
        obtain ⟨heG, a, ha, c, hcT, rfl⟩ := mem_betweenEdges.mp hce
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ha
        exact mem_betweenEdges.mpr ⟨heG, w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, c, hcT, rfl⟩
      have hsum_eq : ∑ C ∈ OddC, (∑ e ∈ betweenEdges G ((compVerts H C).image Subtype.val) T, u e -
                       ∑ e ∈ betweenEdges G ((compVerts H C).image Subtype.val) T, f e) =
          ∑ C ∈ OddC, ∑ e ∈ betweenEdges G ((compVerts H C).image Subtype.val) T, (u e - f e) :=
        Finset.sum_congr rfl fun C _ => by
          have hle : ∀ e ∈ betweenEdges G ((compVerts H C).image Subtype.val) T, f e ≤ u e :=
            fun e he => hf.2.1 e (mem_betweenEdges.mp he).1
          exact (Finset.sum_tsub_distrib _ hle).symm
      have hrhs_eq : ∑ e ∈ betweenEdges G R T, u e - ∑ e ∈ betweenEdges G R T, f e =
          ∑ e ∈ betweenEdges G R T, (u e - f e) := by
        have : ∀ e ∈ betweenEdges G R T, f e ≤ u e := fun e he => hf.2.1 e (mem_betweenEdges.mp he).1
        rw [Finset.sum_tsub_distrib _ this]
      rw [hsum_eq, ← Finset.sum_biUnion hdisj, hrhs_eq]
      exact Finset.sum_le_sum_of_subset hsub
    have hT_deg_expand : ∑ v ∈ T, ∑ e ∈ incidentEdges G v \ betweenEdges G S {v}, u e =
        2 * ∑ e ∈ innerEdges G T, u e +
        ∑ e ∈ betweenEdges G (Finset.univ.filter (fun v => v ∉ S ∪ T)) T, u e := by
      let R := Finset.univ.filter (fun v => v ∉ S ∪ T)
      have h := sum_incident_eq_two_inner_add_cut G T u; rw [smul_eq_mul] at h
      have hsplit_v : ∀ v ∈ T, ∑ e ∈ incidentEdges G v, u e =
          ∑ e ∈ incidentEdges G v \ betweenEdges G S {v}, u e +
          ∑ e ∈ betweenEdges G S {v}, u e := fun v hv => by
        have hsub : betweenEdges G S {v} ⊆ incidentEdges G v := fun e he => by
          obtain ⟨heG, a, _, c, hc, rfl⟩ := mem_betweenEdges.mp he
          rw [Finset.mem_singleton.mp hc] at *
          exact mem_incidentEdges.mpr ⟨heG, Sym2.mem_mk_right _ _⟩
        rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
      have hsum_Sv : ∑ v ∈ T, ∑ e ∈ betweenEdges G S {v}, u e = ∑ e ∈ betweenEdges G S T, u e := by
        have hdisj : (T : Set V).PairwiseDisjoint (fun v => betweenEdges G S {v}) := by
          intro v₁ _ v₂ hv2' hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
          obtain ⟨_, a₁, ha1, c₁, hc1, rfl⟩ := mem_betweenEdges.mp h1
          obtain ⟨_, a₂, ha2, c₂, hc2, heq⟩ := mem_betweenEdges.mp h2
          rw [Finset.mem_singleton.mp hc1] at heq; rw [Finset.mem_singleton.mp hc2] at heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hne h
          · exact Finset.disjoint_left.mp hST ha1 (h ▸ hv2')
        have heq_set : T.biUnion (fun v => betweenEdges G S {v}) = betweenEdges G S T := by
          ext e; simp only [Finset.mem_biUnion, mem_betweenEdges, Finset.mem_singleton]
          exact ⟨fun ⟨v, hv, heG, a, ha, c, hc, he⟩ => ⟨heG, a, ha, v, hv, hc ▸ he⟩,
            fun ⟨heG, a, ha, c, hc, he⟩ => ⟨c, hc, heG, a, ha, c, rfl, he⟩⟩
        rw [← Finset.sum_biUnion hdisj, heq_set]
      have hcutT : cutEdges G T = betweenEdges G S T ∪ betweenEdges G R T := by
        ext e; simp only [mem_cutEdges, Finset.mem_union, mem_betweenEdges, R, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨heG, a, haT, c, hcT, rfl⟩
          by_cases hcS : c ∈ S
          · exact Or.inl ⟨heG, c, hcS, a, haT, Sym2.eq_swap⟩
          · exact Or.inr ⟨heG, c, by simp [hcS, hcT], a, haT, Sym2.eq_swap⟩
        · rintro (⟨heG, a, haS, c, hcT, rfl⟩ | ⟨heG, a, haR, c, hcT, rfl⟩)
          · exact ⟨heG, c, hcT, a, Finset.disjoint_left.mp hST haS, Sym2.eq_swap⟩
          · exact ⟨heG, c, hcT, a, fun hm => haR (Or.inr hm), Sym2.eq_swap⟩
      have hdisj_ST_RT : Disjoint (betweenEdges G S T) (betweenEdges G R T) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨_, a₁, ha1, c₁, hc1, rfl⟩ := mem_betweenEdges.mp h1
        obtain ⟨_, a₂, ha2, c₂, hc2, heq⟩ := mem_betweenEdges.mp h2
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact (Finset.mem_filter.mp ha2).2 (Finset.mem_union_left _ (h ▸ ha1))
        · exact Finset.disjoint_left.mp hST ha1 (h ▸ hc2)
      rw [Finset.sum_congr rfl hsplit_v, Finset.sum_add_distrib, hsum_Sv, hcutT, Finset.sum_union hdisj_ST_RT] at h
      linarith
    have hT_f_eq : ∑ v ∈ T, b v ≤
        2 * ∑ e ∈ innerEdges G T, f e +
        ∑ e ∈ betweenEdges G (Finset.univ.filter (fun v => v ∉ S ∪ T)) T, f e +
        ∑ e ∈ betweenEdges G S T, f e := by
      let R := Finset.univ.filter (fun v => v ∉ S ∪ T)
      have h := sum_incident_eq_two_inner_add_cut G T f; rw [smul_eq_mul] at h
      have hdegT : ∑ v ∈ T, ∑ e ∈ incidentEdges G v, f e = ∑ v ∈ T, b v :=
        Finset.sum_congr rfl fun v _ => hf.2.2 v
      have hcutT : cutEdges G T = betweenEdges G S T ∪ betweenEdges G R T := by
        ext e; simp only [mem_cutEdges, Finset.mem_union, mem_betweenEdges, R, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨heG, a, haT, c, hcT, rfl⟩
          by_cases hcS : c ∈ S
          · exact Or.inl ⟨heG, c, hcS, a, haT, Sym2.eq_swap⟩
          · exact Or.inr ⟨heG, c, by simp [hcS, hcT], a, haT, Sym2.eq_swap⟩
        · rintro (⟨heG, a, haS, c, hcT, rfl⟩ | ⟨heG, a, haR, c, hcT, rfl⟩)
          · exact ⟨heG, c, hcT, a, Finset.disjoint_left.mp hST haS, Sym2.eq_swap⟩
          · exact ⟨heG, c, hcT, a, fun hm => haR (Or.inr hm), Sym2.eq_swap⟩
      have hdisj_ST_RT : Disjoint (betweenEdges G S T) (betweenEdges G R T) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨_, a₁, ha1, c₁, hc1, rfl⟩ := mem_betweenEdges.mp h1
        obtain ⟨_, a₂, ha2, c₂, hc2, heq⟩ := mem_betweenEdges.mp h2
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact (Finset.mem_filter.mp ha2).2 (Finset.mem_union_left _ (h ▸ ha1))
        · exact Finset.disjoint_left.mp hST ha1 (h ▸ hc2)
      rw [hdegT, hcutT, Finset.sum_union hdisj_ST_RT] at h
      change ∑ v ∈ T, b v ≤ 2 * ∑ e ∈ innerEdges G T, f e + ∑ e ∈ betweenEdges G R T, f e + ∑ e ∈ betweenEdges G S T, f e
      omega
    -- Also note `f(E(S, T)) + ∑_{C ∈ OddC} f(E(K_C, S)) ≤ b(S)`!
    have hsum_S_all : ∑ e ∈ betweenEdges G S T, f e +
        ∑ C ∈ OddC, ∑ e ∈ betweenEdges G ((compVerts H C).image Subtype.val) S, f e ≤
        ∑ v ∈ S, b v := by
      have hdisj : (OddC : Set H.ConnectedComponent).PairwiseDisjoint
          (fun C => betweenEdges G ((compVerts H C).image Subtype.val) S) := by
        intro C₁ _ C₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨_, a₁, ha1, c₁, hc1, rfl⟩ := mem_betweenEdges.mp h1
        obtain ⟨_, a₂, ha2, c₂, hc2, heq⟩ := mem_betweenEdges.mp h2
        obtain ⟨w₁, hw1, rfl⟩ := Finset.mem_image.mp ha1
        obtain ⟨w₂, hw2, rfl⟩ := Finset.mem_image.mp ha2
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact Finset.disjoint_left.mp (compVerts_disjoint hne) hw1 (Subtype.ext h ▸ hw2)
        · exact w₁.2 (Finset.mem_union_left _ (h ▸ hc2))
      have hdisj_ST : Disjoint (betweenEdges G S T)
          (OddC.biUnion (fun C => betweenEdges G ((compVerts H C).image Subtype.val) S)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨_, a₁, ha1, c₁, hc1, rfl⟩ := mem_betweenEdges.mp h1
        obtain ⟨C, _, hce⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨_, a₂, ha2, c₂, hc2, heq⟩ := mem_betweenEdges.mp hce
        obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp ha2
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
        · exact w₂.2 (Finset.mem_union_left _ (h ▸ ha1))
        · exact w₂.2 (Finset.mem_union_right _ (h ▸ hc1))
      rw [← Finset.sum_biUnion hdisj, ← Finset.sum_union hdisj_ST]
      calc _ ≤ ∑ e ∈ cutEdges G S, f e := Finset.sum_le_sum_of_subset fun e he => by
            rcases Finset.mem_union.mp he with h1 | h2
            · obtain ⟨heG, a, haS, c, hcT, rfl⟩ := mem_betweenEdges.mp h1
              exact mem_cutEdges.mpr ⟨heG, a, haS, c, Finset.disjoint_left.mp hST haS |> fun _ => by
                exact Finset.disjoint_right.mp hST hcT, rfl⟩
            · obtain ⟨C, _, hce⟩ := Finset.mem_biUnion.mp h2
              obtain ⟨heG, a, ha, c, hcS, rfl⟩ := mem_betweenEdges.mp hce
              obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ha
              exact mem_cutEdges.mpr ⟨heG, c, hcS, w.1, fun hm => w.2 (Finset.mem_union_left _ hm), Sym2.eq_swap⟩
        _ ≤ ∑ v ∈ S, ∑ e ∈ incidentEdges G v, f e := by
              have h := sum_incident_eq_two_inner_add_cut G S f; rw [smul_eq_mul] at h; omega
        _ = ∑ v ∈ S, b v := Finset.sum_congr rfl fun v _ => hf.2.2 v
    have hinnerT_le : ∑ e ∈ innerEdges G T, f e ≤ ∑ e ∈ innerEdges G T, u e :=
      Finset.sum_le_sum fun e he => hf.2.1 e (mem_innerEdges.mp he).1
    have hOdd_le : OddC.card ≤
        ∑ C ∈ OddC, (∑ e ∈ betweenEdges G ((compVerts H C).image Subtype.val) S, f e +
          (∑ e ∈ betweenEdges G ((compVerts H C).image Subtype.val) T, u e -
           ∑ e ∈ betweenEdges G ((compVerts H C).image Subtype.val) T, f e)) := by
      calc OddC.card = ∑ _C ∈ OddC, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum hcomp_ge1
    rw [Finset.sum_add_distrib] at hOdd_le
    have hRT_le : ∑ e ∈ betweenEdges G (Finset.univ.filter (fun v => v ∉ S ∪ T)) T, f e ≤
        ∑ e ∈ betweenEdges G (Finset.univ.filter (fun v => v ∉ S ∪ T)) T, u e :=
      Finset.sum_le_sum fun e he => hf.2.1 e (mem_betweenEdges.mp he).1
    change ∑ v ∈ T, b v + OddC.card ≤ _
    omega
private lemma tutte_implies_hasBFactor (G : SimpleGraph V) (b : V → ℕ) (u : Sym2 V → ℕ)
    (htutte : ∀ S T : Finset V, Disjoint S T →
      (∑ v ∈ T, b v) + bFactorOddComps G b u S T ≤
        (∑ v ∈ S, b v) + ∑ v ∈ T, ∑ e ∈ incidentEdges G v \ betweenEdges G S {v}, u e) :
    ∃ f : Sym2 V → ℕ, IsBFactor G b u f := by
    -- Contrapositive via `hasPerfectMatching_iff_tutte` on `tutteGraph G b u`.
    rw [hasBFactor_iff_tutteGraph_hasPerfectMatching, hasPerfectMatching_iff_tutte]
    by_contra hbad
    push Not at hbad
    let TG := tutteGraph G b u
    let defic : Finset (TutteVert G b u) → ℤ :=
      fun U => (oddComponents (deleteVerts TG U) : ℤ) - (U.card : ℤ)
    obtain ⟨U₀, hU₀⟩ := hbad
    have hne_all : (Finset.univ : Finset (Finset (TutteVert G b u))).Nonempty := ⟨U₀, Finset.mem_univ _⟩
    obtain ⟨dmax, hdmax_mem, hdmax_ge⟩ :=
      Finset.exists_max_image Finset.univ defic hne_all
    let MaxSets := (Finset.univ : Finset (Finset (TutteVert G b u))).filter (fun U => defic U = defic dmax)
    have hne_max : MaxSets.Nonempty := ⟨dmax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    obtain ⟨U, hU_max, hU_min⟩ := Finset.exists_min_image MaxSets Finset.card hne_max
    have hdef_pos : 0 < defic U := by
      have h1 : defic U = defic dmax := (Finset.mem_filter.mp hU_max).2
      have h2 : defic U₀ ≤ defic dmax := hdmax_ge U₀ (Finset.mem_univ _)
      have h3 : (0 : ℤ) < defic U₀ := by
        dsimp only [defic]; exact Int.sub_pos_of_lt (Int.ofNat_lt.mpr hU₀)
      omega
    -- Helper: no `x ∈ U` can have neighbors in at most 2 components of `deleteVerts TG U`.
    have hno_drop : ∀ x ∈ U,
        ¬(∃ S : Finset (deleteVerts TG U).ConnectedComponent, S.card ≤ 2 ∧
          ∀ y : {w : TutteVert G b u // w ∉ U}, TG.Adj x y.1 →
            (deleteVerts TG U).connectedComponentMk y ∈ S) := fun x hx hcomp2 => by
      have hle := oddComponents_erase_ge_sub_one TG hx hcomp2
      have hce := Finset.card_erase_of_mem hx
      have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨x, hx⟩
      have hge_def : defic U ≤ defic (U.erase x) := by dsimp only [defic]; omega
      have hle_def : defic (U.erase x) ≤ defic U := by
        rw [(Finset.mem_filter.mp hU_max).2]; exact hdmax_ge (U.erase x) (Finset.mem_univ _)
      have hmem_er : U.erase x ∈ MaxSets :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [(Finset.mem_filter.mp hU_max).2]⟩
      have := hU_min (U.erase x) hmem_er; omega
    -- Define `S` and `T` from `U` with clean membership lemmas!
    let S : Finset V :=
      @Finset.filter V (fun v => ∀ i : Fin (b v), Sum.inl ⟨v, i⟩ ∈ U) (Classical.decPred _) Finset.univ
    have hmemS : ∀ v : V, v ∈ S ↔ ∀ i : Fin (b v), Sum.inl ⟨v, i⟩ ∈ U := fun v => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    let T : Finset V :=
      @Finset.filter V (fun v =>
        v ∉ S ∧ ∀ (e : {e : Sym2 V // e ∈ G.edgeFinset}) (s : Bool) (k : Fin (u e.1)),
          edgeEnd e s = v → Sum.inr ⟨e, s, k⟩ ∈ U) (Classical.decPred _) Finset.univ
    have hmemT : ∀ v : V, v ∈ T ↔
        v ∉ S ∧ ∀ (e : {e : Sym2 V // e ∈ G.edgeFinset}) (s : Bool) (k : Fin (u e.1)),
          edgeEnd e s = v → Sum.inr ⟨e, s, k⟩ ∈ U := fun v => by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    have hST_disj : Disjoint S T :=
      Finset.disjoint_left.mpr fun v hvS hvT => ((hmemT v).mp hvT).1 hvS
    -- Fact 1: for `v ∉ S`, NO copy `inl ⟨v, i⟩` lies in `U`!
    have hno_inl_out : ∀ v ∉ S, ∀ i : Fin (b v), Sum.inl ⟨v, i⟩ ∉ U := by
      intro v hv i hi
      have hex0 : ∃ i₀ : Fin (b v), Sum.inl ⟨v, i₀⟩ ∉ U := by
        by_contra hno
        apply hv; refine (hmemS v).mpr fun i₀ => ?_
        by_contra hni; exact hno ⟨i₀, hni⟩
      obtain ⟨i₀, hi₀⟩ := hex0
      apply hno_drop (Sum.inl ⟨v, i⟩) hi
      refine ⟨{(deleteVerts TG U).connectedComponentMk ⟨Sum.inl ⟨v, i₀⟩, hi₀⟩}, by simp, fun y hy => ?_⟩
      simp only [Finset.mem_singleton]
      have hadj0 : TG.Adj (Sum.inl ⟨v, i₀⟩) y.1 := by
        cases hy1 : y.1 with
        | inl _ => rw [hy1] at hy; exact False.elim hy
        | inr q => rw [hy1] at hy; exact hy
      exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (show (deleteVerts TG U).Adj y ⟨Sum.inl ⟨v, i₀⟩, hi₀⟩ from hadj0.symm))
    -- Fact 2: for `v ∉ S`, `0 < b v` (so `inl ⟨v, ⟨0, _⟩⟩ ∉ U` exists!).
    have hb_pos : ∀ v ∉ S, 0 < b v := fun v hv => by
      by_contra h0
      have hb0 : b v = 0 := Nat.eq_zero_of_not_pos h0
      exact hv ((hmemS v).mpr fun i => False.elim (by have := i.2; omega))
    -- Fact 3: for `v ∉ S ∪ T`, all `inl ⟨v, i⟩` lie in a single component of `deleteVerts TG U`!
    have hsingle_inl : ∀ (v : V) (hv : v ∉ S ∪ T),
        ∃ C : (deleteVerts TG U).ConnectedComponent,
          ∀ (i : Fin (b v)),
            (deleteVerts TG U).connectedComponentMk
              ⟨Sum.inl ⟨v, i⟩, hno_inl_out v (fun h => hv (Finset.mem_union_left T h)) i⟩ = C := by
      intro v hv
      have hvS : v ∉ S := fun h => hv (Finset.mem_union_left _ h)
      have hvT : v ∉ T := fun h => hv (Finset.mem_union_right _ h)
      have hex_g : ∃ (e : {e : Sym2 V // e ∈ G.edgeFinset}) (s : Bool) (k : Fin (u e.1)),
          edgeEnd e s = v ∧ Sum.inr ⟨e, s, k⟩ ∉ U := by
        by_contra hno
        apply hvT; refine (hmemT v).mpr ⟨hvS, fun e s k hend => ?_⟩
        by_contra hnu; exact hno ⟨e, s, k, hend, hnu⟩
      obtain ⟨e, s, k, hend, hgU⟩ := hex_g
      refine ⟨(deleteVerts TG U).connectedComponentMk ⟨Sum.inr ⟨e, s, k⟩, hgU⟩, fun i => ?_⟩
      exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (show (deleteVerts TG U).Adj ⟨Sum.inl ⟨v, i⟩, _⟩ ⟨Sum.inr ⟨e, s, k⟩, hgU⟩ from hend))
    -- Fact 4: NO gadget vertex `inr ⟨e, s, k⟩` with `edgeEnd e s ∉ T` lies in `U`!
    have hno_inr_out : ∀ (e : {e : Sym2 V // e ∈ G.edgeFinset}) (s : Bool) (k : Fin (u e.1)),
        edgeEnd e s ∉ T → Sum.inr ⟨e, s, k⟩ ∉ U := fun e s k hnt hin => by
      let v := edgeEnd e s
      let opp : TutteVert G b u := Sum.inr ⟨e, !s, k⟩
      apply hno_drop (Sum.inr ⟨e, s, k⟩) hin
      by_cases hvS : v ∈ S
      · by_cases hopp : opp ∈ U
        · refine ⟨∅, by simp, fun y hy => ?_⟩
          cases hy1 : y.1 with
          | inl p =>
            rw [hy1] at hy
            have hp : v = p.1 := hy
            exact False.elim (y.2 (by rw [hy1]; rcases p with ⟨w, i⟩; dsimp only at hp; subst hp; exact (hmemS v).mp hvS i))
          | inr q =>
            rw [hy1] at hy; rcases q with ⟨e', s', k'⟩
            obtain ⟨heq, hkeq, hsne⟩ := hy; subst heq
            have : k' = k := Fin.ext hkeq.symm; subst this
            have : s' = !s := bool_eq_not_of_ne hsne; subst this
            exact False.elim (y.2 (by rw [hy1]; exact hopp))
        · refine ⟨{(deleteVerts TG U).connectedComponentMk ⟨opp, hopp⟩}, by simp, fun y hy => ?_⟩
          simp only [Finset.mem_singleton]
          cases hy1 : y.1 with
          | inl p =>
            rw [hy1] at hy; have hp : v = p.1 := hy
            exact False.elim (y.2 (by rw [hy1]; rcases p with ⟨w, i⟩; dsimp only at hp; subst hp; exact (hmemS v).mp hvS i))
          | inr q =>
            rw [hy1] at hy; rcases q with ⟨e', s', k'⟩
            obtain ⟨heq, hkeq, hsne⟩ := hy; subst heq
            have : k' = k := Fin.ext hkeq.symm; subst this
            have : s' = !s := bool_eq_not_of_ne hsne; subst this
            congr 1; exact Subtype.ext hy1
      · have hvST : v ∉ S ∪ T := Finset.mem_union.not.mpr (not_or.mpr ⟨hvS, hnt⟩)
        obtain ⟨Cv, hCv⟩ := hsingle_inl v hvST
        by_cases hopp : opp ∈ U
        · refine ⟨{Cv}, by simp, fun y hy => ?_⟩
          simp only [Finset.mem_singleton]
          cases hy1 : y.1 with
          | inl p =>
            rw [hy1] at hy; have hp : v = p.1 := hy
            have hy_eq : y = ⟨Sum.inl ⟨v, hp.symm ▸ p.2⟩, hno_inl_out v hvS _⟩ := by
              apply Subtype.ext; rw [hy1]; rcases p with ⟨w, i⟩; dsimp only at hp; subst hp; rfl
            rw [hy_eq]; exact hCv _
          | inr q =>
            rw [hy1] at hy; rcases q with ⟨e', s', k'⟩
            obtain ⟨heq, hkeq, hsne⟩ := hy; subst heq
            have : k' = k := Fin.ext hkeq.symm; subst this
            have : s' = !s := bool_eq_not_of_ne hsne; subst this
            exact False.elim (y.2 (by rw [hy1]; exact hopp))
        · refine ⟨{Cv, (deleteVerts TG U).connectedComponentMk ⟨opp, hopp⟩}, Finset.card_le_two, fun y hy => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          cases hy1 : y.1 with
          | inl p =>
            left; rw [hy1] at hy; have hp : v = p.1 := hy
            have hy_eq : y = ⟨Sum.inl ⟨v, hp.symm ▸ p.2⟩, hno_inl_out v hvS _⟩ := by
              apply Subtype.ext; rw [hy1]; rcases p with ⟨w, i⟩; dsimp only at hp; subst hp; rfl
            rw [hy_eq]; exact hCv _
          | inr q =>
            right; rw [hy1] at hy; rcases q with ⟨e', s', k'⟩
            obtain ⟨heq, hkeq, hsne⟩ := hy; subst heq
            have : k' = k := Fin.ext hkeq.symm; subst this
            have : s' = !s := bool_eq_not_of_ne hsne; subst this
            congr 1; exact Subtype.ext hy1
    -- Exact characterization of `U`!
    have hmem_U_inl : ∀ (p : Σ v : V, Fin (b v)), Sum.inl p ∈ U ↔ p.1 ∈ S := fun p =>
      ⟨fun h => by_contra fun hn => hno_inl_out p.1 hn p.2 h, fun h => (hmemS p.1).mp h p.2⟩
    have hmem_U_inr : ∀ (q : Σ e : {e : Sym2 V // e ∈ G.edgeFinset}, Bool × Fin (u e.1)),
        Sum.inr q ∈ U ↔ edgeEnd q.1 q.2.1 ∈ T := fun q =>
      ⟨fun h => by_contra fun hn => hno_inr_out q.1 q.2.1 q.2.2 hn h,
       fun h => ((hmemT _).mp h).2 q.1 q.2.1 q.2.2 rfl⟩
    -- Compute `|U| = b(S) + u(E(T, S)) + ∑_{v ∈ T} u(δ(v) \ E(S, {v}))`!
    have hU_card : U.card = ∑ v ∈ S, b v +
        ∑ e ∈ betweenEdges G S T, u e +
        ∑ v ∈ T, ∑ e ∈ incidentEdges G v \ betweenEdges G S {v}, u e := by
      let U_inl := U.filter (fun w => w.isLeft)
      let U_inr := U.filter (fun w => w.isRight)
      have hU_part : U.card = U_inl.card + U_inr.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun w _ h1 h2 => by cases w <;> simp at h1 h2)]
        congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter]
        cases w <;> simp
      have hc_inl : U_inl.card = ∑ v ∈ S, b v := by
        have hpart : U_inl = S.biUnion fun v => (Finset.univ : Finset (Fin (b v))).image (fun i => (Sum.inl ⟨v, i⟩ : TutteVert G b u)) := by
          ext w; cases w with
          | inr _ => simp [U_inl]
          | inl p =>
            simp only [U_inl, Finset.mem_filter, Sum.isLeft_inl, and_true, hmem_U_inl,
              Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, Sum.inl.injEq]
            exact ⟨fun h => ⟨p.1, h, p.2, rfl⟩, fun ⟨_, ha, _, heq⟩ => heq ▸ ha⟩
        have hdisj : (S : Set V).PairwiseDisjoint
            (fun v => (Finset.univ : Finset (Fin (b v))).image (fun i => (Sum.inl ⟨v, i⟩ : TutteVert G b u))) := by
          intro v₁ _ v₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro w h1 h2
          obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp h2
          exact hne (congrArg Sigma.fst (Sum.inl.inj heq)).symm
        rw [hpart, Finset.card_biUnion hdisj]
        refine Finset.sum_congr rfl fun v _ => by
          rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2),
              Finset.card_univ, Fintype.card_fin]
      have hc_inr : U_inr.card = ∑ v ∈ T, ∑ e ∈ incidentEdges G v, u e := by
        have hpart : U_inr = T.biUnion fun v =>
            (G.edgeFinset.attach.filter (fun e => v ∈ e.1)).biUnion fun e =>
              (Finset.univ : Finset (Fin (u e.1))).image (fun k =>
                Sum.inr ⟨e, if edgeLo e = v then false else true, k⟩) := by
          ext w; cases w with
          | inl _ => simp [U_inr]
          | inr q =>
            rcases q with ⟨e, s, k⟩
            simp only [U_inr, Finset.mem_filter, Sum.isRight_inr, and_true, hmem_U_inr,
              Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image, Finset.mem_univ]
            constructor
            · intro hvT
              refine ⟨edgeEnd e s, hvT, e, (mem_edge_iff_exists_side e _).mpr ⟨s, rfl⟩, k, ?_⟩
              have hside_eq : (if edgeLo e = edgeEnd e s then false else true) = s := by
                cases s with
                | false => simp [edgeEnd]
                | true =>
                  exact ite_eq_right_iff.mpr fun h => absurd h.symm (edgeEnd_ne_flip e true)
              simp [hside_eq]
            · rintro ⟨v, hvT, e', hv', k', heq⟩
              injection heq with hs_eq
              rcases Sigma.mk.inj hs_eq with ⟨he_eq, hrest⟩
              subst e'
              obtain ⟨hside_eq, _⟩ := Prod.mk.inj (eq_of_heq hrest)
              subst hside_eq
              obtain ⟨s₀, hs₀⟩ := (mem_edge_iff_exists_side e v).mp hv'
              have : edgeEnd e (if edgeLo e = v then false else true) = v := by
                cases s₀ with
                | false => dsimp only [edgeEnd] at hs₀; subst hs₀; simp [edgeEnd]
                | true =>
                  have hne := edgeEnd_ne_flip e true
                  dsimp only [edgeEnd, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hs₀ hne
                  subst hs₀; simp [edgeEnd]
              rwa [this]
        have hdisjT : (T : Set V).PairwiseDisjoint (fun v =>
            (G.edgeFinset.attach.filter (fun e => v ∈ e.1)).biUnion fun e =>
              (Finset.univ : Finset (Fin (u e.1))).image (fun k =>
                (Sum.inr ⟨e, if edgeLo e = v then false else true, k⟩ : TutteVert G b u))) := by
          intro v₁ _ v₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro w h1 h2
          obtain ⟨e₁, hv1, h1'⟩ := Finset.mem_biUnion.mp h1; obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1'
          obtain ⟨e₂, hv2, h2'⟩ := Finset.mem_biUnion.mp h2; obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp h2'
          injection heq with hs_eq
          rcases Sigma.mk.inj hs_eq with ⟨rfl, hrest⟩
          have hside := (Prod.mk.inj (eq_of_heq hrest)).1
          have hval1 : edgeEnd e₂ (if edgeLo e₂ = v₁ then false else true) = v₁ := by
            obtain ⟨s₀, hs₀⟩ := (mem_edge_iff_exists_side e₂ v₁).mp (Finset.mem_filter.mp hv1).2
            cases s₀ with
            | false => dsimp only [edgeEnd] at hs₀; subst hs₀; simp [edgeEnd]
            | true =>
              have hne' := edgeEnd_ne_flip e₂ true; dsimp only [edgeEnd] at hs₀ hne'
              subst hs₀; simp [edgeEnd]
          have hval2 : edgeEnd e₂ (if edgeLo e₂ = v₂ then false else true) = v₂ := by
            obtain ⟨s₀, hs₀⟩ := (mem_edge_iff_exists_side e₂ v₂).mp (Finset.mem_filter.mp hv2).2
            cases s₀ with
            | false => dsimp only [edgeEnd] at hs₀; subst hs₀; simp [edgeEnd]
            | true =>
              have hne' := edgeEnd_ne_flip e₂ true; dsimp only [edgeEnd] at hs₀ hne'
              subst hs₀; simp [edgeEnd]
          rw [hside] at hval2; exact hne (hval1.symm.trans hval2)
        rw [hpart, Finset.card_biUnion hdisjT]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hdisjE : ((G.edgeFinset.attach.filter (fun e => v ∈ e.1)) : Set {e : Sym2 V // e ∈ G.edgeFinset}).PairwiseDisjoint (fun e =>
            (Finset.univ : Finset (Fin (u e.1))).image (fun k =>
              (Sum.inr ⟨e, if edgeLo e = v then false else true, k⟩ : TutteVert G b u))) := by
          intro e₁ _ e₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro w h1 h2
          obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp h2
          exact hne (congrArg Sigma.fst (Sum.inr.inj heq)).symm
        rw [Finset.card_biUnion hdisjE]
        calc ∑ e ∈ G.edgeFinset.attach.filter (fun e => v ∈ e.1),
                ((Finset.univ : Finset (Fin (u e.1))).image (fun k =>
                  (Sum.inr ⟨e, if edgeLo e = v then false else true, k⟩ : TutteVert G b u))).card
            = ∑ e ∈ G.edgeFinset.attach.filter (fun e => v ∈ e.1), u e.1 :=
                Finset.sum_congr rfl fun e _ =>
                  (Finset.card_image_of_injective (Finset.univ : Finset (Fin (u e.1)))
                    (f := fun k => (Sum.inr ⟨e, if edgeLo e = v then false else true, k⟩ : TutteVert G b u))
                    (fun k₁ k₂ h => (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)).2)).trans
                    (by rw [Finset.card_univ, Fintype.card_fin])
          _ = ∑ e ∈ G.edgeFinset.filter (fun e => v ∈ e), u e := by
                rw [← Finset.sum_attach (G.edgeFinset.filter (fun e => v ∈ e)) u]
                refine Finset.sum_bij (fun e he => ⟨e.1, Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩⟩)
                  (fun _ _ => Finset.mem_attach _ _)
                  (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : {e // e ∈ G.edgeFinset.filter (fun e => v ∈ e)} => x.1) h))
                  (fun e _ => ⟨⟨e.1, (Finset.mem_filter.mp e.2).1⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp e.2).2⟩, rfl⟩)
                  (fun _ _ => rfl)
      have hsplit_T : ∑ v ∈ T, ∑ e ∈ incidentEdges G v, u e =
          ∑ e ∈ betweenEdges G S T, u e + ∑ v ∈ T, ∑ e ∈ incidentEdges G v \ betweenEdges G S {v}, u e := by
        have h1 : ∀ v ∈ T, ∑ e ∈ incidentEdges G v, u e =
            ∑ e ∈ betweenEdges G S {v}, u e + ∑ e ∈ incidentEdges G v \ betweenEdges G S {v}, u e := fun v _ => by
          have hsub : betweenEdges G S {v} ⊆ incidentEdges G v := fun e he => by
            obtain ⟨heG, a, _, c, hc, rfl⟩ := mem_betweenEdges.mp he
            rw [Finset.mem_singleton.mp hc] at heG ⊢
            exact mem_incidentEdges.mpr ⟨heG, Sym2.mem_mk_right _ _⟩
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
        have hdisj : (T : Set V).PairwiseDisjoint (fun v => betweenEdges G S {v}) := by
          intro v₁ _ v₂ hv2' hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
          obtain ⟨_, a₁, ha1, c₁, hc1, rfl⟩ := mem_betweenEdges.mp h1
          obtain ⟨_, a₂, ha2, c₂, hc2, heq⟩ := mem_betweenEdges.mp h2
          rw [Finset.mem_singleton.mp hc1] at heq; rw [Finset.mem_singleton.mp hc2] at heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hne h
          · exact Finset.disjoint_left.mp hST_disj ha1 (h ▸ hv2')
        have heq_set : T.biUnion (fun v => betweenEdges G S {v}) = betweenEdges G S T := by
          ext e; simp only [Finset.mem_biUnion, mem_betweenEdges, Finset.mem_singleton]
          exact ⟨fun ⟨v, hv, heG, a, ha, c, hc, he⟩ => ⟨heG, a, ha, v, hv, hc ▸ he⟩,
            fun ⟨heG, a, ha, c, hc, he⟩ => ⟨c, hc, heG, a, ha, c, rfl, he⟩⟩
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_biUnion hdisj, heq_set]
      rw [hU_part, hc_inl, hc_inr, hsplit_T]; omega
    -- Compute `oddComponents (deleteVerts TG U) = b(T) + u(E(S, T)) + bFactorOddComps G b u S T`!
    let H := deleteVerts TG U
    let GR := deleteVerts (posCapGraph G u) (S ∪ T)
    -- Classify the connected components of `H`!
    -- (a) Isolated `inl ⟨v, i⟩` with `v ∈ T`: `b(T)` odd components of size 1.
    -- (b) Isolated `inr ⟨e, s, k⟩` with `edgeEnd e s ∈ S` and `edgeEnd e (!s) ∈ T`: `u(E(S, T))` odd components of size 1.
    -- (c) Isolated `K_2` `{inr ⟨e, false, k⟩, inr ⟨e, true, k⟩}` with `edgeEnd e false, edgeEnd e true ∈ S`: even (size 2).
    -- (d) Component `Φ C` for each component `C` of `GR`: size `= b(K_C) + u(E(K_C, T)) + 2 * (u(E[K_C]) + u(E(K_C, S)))`!
    let OddT := Finset.univ.filter (fun p : Σ v : V, Fin (b v) => p.1 ∈ T)
    let OddST := Finset.univ.filter (fun q : Σ e : {e : Sym2 V // e ∈ G.edgeFinset}, Bool × Fin (u e.1) =>
      edgeEnd q.1 q.2.1 ∈ S ∧ edgeEnd q.1 (!q.2.1) ∈ T)
    let OddGR := Finset.univ.filter (fun C : GR.ConnectedComponent =>
      Odd (∑ v ∈ compVerts GR C, b v.1 +
           ∑ e ∈ betweenEdges G ((compVerts GR C).image Subtype.val) T, u e))
    have hcomp_inlT : ∀ (p : Σ v : V, Fin (b v)) (hp : p.1 ∈ T),
        compVerts H (H.connectedComponentMk ⟨Sum.inl p, fun h => ((hmemT p.1).mp hp).1 ((hmem_U_inl p).mp h)⟩) =
        {⟨Sum.inl p, fun h => ((hmemT p.1).mp hp).1 ((hmem_U_inl p).mp h)⟩} := fun p hp => by
      ext z; simp only [mem_compVerts, Finset.mem_singleton]
      constructor
      · intro h; by_contra hne
        obtain ⟨w⟩ := (SimpleGraph.ConnectedComponent.exact h).symm
        cases w with
        | nil => exact hne rfl
        | @cons _ m _ hadj _ =>
          change TG.Adj _ m.1 at hadj
          cases hm : m.1 with
          | inl _ => rw [hm] at hadj; exact False.elim hadj
          | inr q =>
            rw [hm] at hadj; have hq : edgeEnd q.1 q.2.1 = p.1 := hadj
            exact m.2 (by rw [hm]; exact (hmem_U_inr q).mpr (hq ▸ hp))
      · rintro rfl; rfl
    have hcomp_ST : ∀ (q : Σ e : {e : Sym2 V // e ∈ G.edgeFinset}, Bool × Fin (u e.1))
        (hq : edgeEnd q.1 q.2.1 ∈ S ∧ edgeEnd q.1 (!q.2.1) ∈ T),
        compVerts H (H.connectedComponentMk ⟨Sum.inr q, fun h => Finset.disjoint_left.mp hST_disj hq.1 ((hmem_U_inr q).mp h)⟩) =
        {⟨Sum.inr q, fun h => Finset.disjoint_left.mp hST_disj hq.1 ((hmem_U_inr q).mp h)⟩} := fun q hq => by
      ext z; simp only [mem_compVerts, Finset.mem_singleton]
      constructor
      · intro h; by_contra hne
        obtain ⟨w⟩ := (SimpleGraph.ConnectedComponent.exact h).symm
        cases w with
        | nil => exact hne rfl
        | @cons _ m _ hadj _ =>
          change TG.Adj _ m.1 at hadj
          cases hm : m.1 with
          | inl p =>
            rw [hm] at hadj; have hp : edgeEnd q.1 q.2.1 = p.1 := hadj
            exact m.2 (by rw [hm]; exact (hmem_U_inl p).mpr (hp ▸ hq.1))
          | inr q' =>
            rw [hm] at hadj; rcases q with ⟨e, s, k⟩; rcases q' with ⟨e', s', k'⟩
            obtain ⟨heq, hkeq, hsne⟩ := hadj; subst heq
            have : k' = k := Fin.ext hkeq.symm; subst this
            have : s' = !s := bool_eq_not_of_ne hsne; subst this
            exact m.2 (by rw [hm]; exact (hmem_U_inr ⟨e, !s, k'⟩).mpr hq.2)
      · rintro rfl; rfl
    -- Map each vertex of `H` that touches `GR` to its component in `GR`.
    let toGR : ∀ z : {w : TutteVert G b u // w ∉ U}, Option GR.ConnectedComponent := fun z =>
      match z.1 with
      | Sum.inl p =>
        if h : p.1 ∈ S ∪ T then none else some (GR.connectedComponentMk ⟨p.1, h⟩)
      | Sum.inr q =>
        if h1 : edgeEnd q.1 q.2.1 ∈ S ∪ T then
          if h2 : edgeEnd q.1 (!q.2.1) ∈ S ∪ T then none
          else some (GR.connectedComponentMk ⟨edgeEnd q.1 (!q.2.1), h2⟩)
        else some (GR.connectedComponentMk ⟨edgeEnd q.1 q.2.1, h1⟩)
    have htoGR_adj : ∀ {a b : {w : TutteVert G b u // w ∉ U}}, H.Adj a b → toGR a = toGR b := by
      intro a b hab
      change TG.Adj a.1 b.1 at hab
      cases ha : a.1 with
      | inl p => cases hb : b.1 with
        | inl _ => rw [ha, hb] at hab; exact False.elim hab
        | inr q =>
          rw [ha, hb] at hab; have hp : edgeEnd q.1 q.2.1 = p.1 := hab
          have hp_nS : p.1 ∉ S := fun h => a.2 (by rw [ha]; exact (hmem_U_inl p).mpr h)
          have hp_nT : p.1 ∉ T := fun h => b.2 (by rw [hb]; exact (hmem_U_inr q).mpr (hp ▸ h))
          have hp_nST : p.1 ∉ S ∪ T := by simp [hp_nS, hp_nT]
          have hq_nST : edgeEnd q.1 q.2.1 ∉ S ∪ T := hp ▸ hp_nST
          simp only [toGR, ha, hb, hp_nST, hq_nST, ↓reduceDIte]
          congr 2; exact Subtype.ext hp.symm
      | inr q => cases hb : b.1 with
        | inl p =>
          rw [ha, hb] at hab; have hp : edgeEnd q.1 q.2.1 = p.1 := hab
          have hp_nS : p.1 ∉ S := fun h => b.2 (by rw [hb]; exact (hmem_U_inl p).mpr h)
          have hp_nT : p.1 ∉ T := fun h => a.2 (by rw [ha]; exact (hmem_U_inr q).mpr (hp ▸ h))
          have hp_nST : p.1 ∉ S ∪ T := by simp [hp_nS, hp_nT]
          have hq_nST : edgeEnd q.1 q.2.1 ∉ S ∪ T := hp ▸ hp_nST
          simp only [toGR, ha, hb, hp_nST, hq_nST, ↓reduceDIte]
          congr 2; exact Subtype.ext hp
        | inr q' =>
          rw [ha, hb] at hab; rcases q with ⟨e, s, k⟩; rcases q' with ⟨e', s', k'⟩
          obtain ⟨heq, hkeq, hsne⟩ := hab; subst heq
          have : k' = k := Fin.ext hkeq.symm; subst this
          have : s' = !s := bool_eq_not_of_ne hsne; subst this
          dsimp only [toGR]
          rw [ha, hb]; dsimp only
          by_cases h1 : edgeEnd e s ∈ S ∪ T <;> by_cases h2 : edgeEnd e (!s) ∈ S ∪ T
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceDIte]
            congr 1; apply SimpleGraph.ConnectedComponent.sound
            apply SimpleGraph.Adj.reachable
            change (posCapGraph G u).Adj (edgeEnd e s) (edgeEnd e (!s))
            have hspec := (edgeLo_hi_spec e).2.1
            have hupos : 0 < u e.1 := Nat.pos_of_ne_zero fun h0 => by have := k'.2; omega
            have he_eq := (edgeLo_hi_spec e).1
            cases s with
            | false =>
              exact ⟨hspec, by simp only [edgeEnd, Bool.false_eq_true, Bool.not_false, ↓reduceIte]; rwa [← he_eq]⟩
            | true =>
              exact ⟨hspec.symm, by simp only [edgeEnd, Bool.not_true, ↓reduceIte, Bool.false_eq_true]; rwa [Sym2.eq_swap, ← he_eq]⟩
    have htoGR_reach : ∀ {a b : {w : TutteVert G b u // w ∉ U}}, H.Reachable a b → toGR a = toGR b := by
      intro a b ⟨p⟩; induction p with
      | nil => rfl
      | cons h _ ih => exact (htoGR_adj h).trans ih
    -- Conversely, any two vertices with `toGR a = toGR b = some C` are reachable in `H`!
    have htoGR_conn : ∀ {a b : {w : TutteVert G b u // w ∉ U}} {C : GR.ConnectedComponent},
        toGR a = some C → toGR b = some C → H.Reachable a b := by
      have hstep_to_inl : ∀ (a : {w : TutteVert G b u // w ∉ U}) (C : GR.ConnectedComponent),
          toGR a = some C → ∃ (v : {v : V // v ∉ S ∪ T}) (i : Fin (b v.1)),
            GR.connectedComponentMk v = C ∧
            H.Reachable a ⟨Sum.inl ⟨v.1, i⟩, hno_inl_out v.1 (fun h => v.2 (Finset.mem_union_left _ h)) i⟩ := by
        intro a C hC
        cases ha : a.1 with
        | inl p =>
          dsimp only [toGR] at hC; rw [ha] at hC
          by_cases h : p.1 ∈ S ∪ T
          · simp [h] at hC
          · simp only [h, ↓reduceDIte, Option.some.injEq] at hC
            refine ⟨⟨p.1, h⟩, p.2, hC, ?_⟩
            have : a = ⟨Sum.inl p, hno_inl_out p.1 (fun hm => h (Finset.mem_union_left _ hm)) p.2⟩ := Subtype.ext ha
            rw [this]
        | inr q =>
          dsimp only [toGR] at hC; rw [ha] at hC
          by_cases h1 : edgeEnd q.1 q.2.1 ∈ S ∪ T
          · simp only [h1, ↓reduceDIte] at hC
            by_cases h2 : edgeEnd q.1 (!q.2.1) ∈ S ∪ T
            · simp [h2] at hC
            · simp only [h2, ↓reduceDIte, Option.some.injEq] at hC
              have hbp := hb_pos (edgeEnd q.1 (!q.2.1)) (fun hm => h2 (Finset.mem_union_left _ hm))
              let q_opp : {w : TutteVert G b u // w ∉ U} :=
                ⟨Sum.inr ⟨q.1, !q.2.1, q.2.2⟩,
                 hno_inr_out q.1 (!q.2.1) q.2.2 (fun hm => h2 (Finset.mem_union_right _ hm))⟩
              have hadj1 : H.Adj a q_opp := by
                change TG.Adj a.1 q_opp.1; rw [ha]
                exact ⟨rfl, rfl, by cases q.2.1 <;> decide⟩
              have hadj2 : H.Adj q_opp ⟨Sum.inl ⟨edgeEnd q.1 (!q.2.1), ⟨0, hbp⟩⟩,
                  hno_inl_out _ (fun hm => h2 (Finset.mem_union_left _ hm)) _⟩ := rfl
              exact ⟨⟨edgeEnd q.1 (!q.2.1), h2⟩, ⟨0, hbp⟩, hC,
                (SimpleGraph.Adj.reachable hadj1).trans (SimpleGraph.Adj.reachable hadj2)⟩
          · simp only [h1, ↓reduceDIte, Option.some.injEq] at hC
            have hbp := hb_pos (edgeEnd q.1 q.2.1) (fun hm => h1 (Finset.mem_union_left _ hm))
            have hadj : H.Adj a ⟨Sum.inl ⟨edgeEnd q.1 q.2.1, ⟨0, hbp⟩⟩,
                hno_inl_out _ (fun hm => h1 (Finset.mem_union_left _ hm)) _⟩ := by
              change TG.Adj a.1 _; rw [ha]; rfl
            exact ⟨⟨edgeEnd q.1 q.2.1, h1⟩, ⟨0, hbp⟩, hC, SimpleGraph.Adj.reachable hadj⟩
      have hinl_conn : ∀ {v₁ v₂ : {v : V // v ∉ S ∪ T}} (i₁ : Fin (b v₁.1)) (i₂ : Fin (b v₂.1)),
          GR.Reachable v₁ v₂ →
          H.Reachable ⟨Sum.inl ⟨v₁.1, i₁⟩, hno_inl_out v₁.1 (fun h => v₁.2 (Finset.mem_union_left _ h)) i₁⟩
                      ⟨Sum.inl ⟨v₂.1, i₂⟩, hno_inl_out v₂.1 (fun h => v₂.2 (Finset.mem_union_left _ h)) i₂⟩ := by
        intro v₁ v₂ i₁ i₂ ⟨p⟩
        induction p with
        | nil =>
          obtain ⟨C, hC⟩ := hsingle_inl _ (by exact ‹{v : V // v ∉ S ∪ T}›.2)
          exact SimpleGraph.ConnectedComponent.exact ((hC i₁).trans (hC i₂).symm)
        | @cons v₁ v_m v₂ hadj p ih =>
          have heG : s(v₁.1, v_m.1) ∈ G.edgeFinset := mem_edgeFinset_adj.mpr hadj.1
          have hu : 0 < u s(v₁.1, v_m.1) := hadj.2
          let e : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨s(v₁.1, v_m.1), heG⟩
          obtain ⟨s₁, hs₁⟩ := (mem_edge_iff_exists_side e v₁.1).mp (Sym2.mem_mk_left _ _)
          obtain ⟨s₂, hs₂⟩ := (mem_edge_iff_exists_side e v_m.1).mp (Sym2.mem_mk_right _ _)
          have hne_s : s₁ ≠ s₂ := fun h => G.ne_of_adj hadj.1 (hs₁.symm.trans (h ▸ hs₂))
          have hbm := hb_pos v_m.1 (fun hm => v_m.2 (Finset.mem_union_left _ hm))
          let q₁ : {w : TutteVert G b u // w ∉ U} :=
            ⟨Sum.inr ⟨e, s₁, ⟨0, hu⟩⟩, hno_inr_out e s₁ _ (fun hm => v₁.2 (hs₁ ▸ Finset.mem_union_right _ hm))⟩
          let q₂ : {w : TutteVert G b u // w ∉ U} :=
            ⟨Sum.inr ⟨e, s₂, ⟨0, hu⟩⟩, hno_inr_out e s₂ _ (fun hm => v_m.2 (hs₂ ▸ Finset.mem_union_right _ hm))⟩
          have r1 : H.Reachable ⟨Sum.inl ⟨v₁.1, i₁⟩, hno_inl_out v₁.1 (fun h => v₁.2 (Finset.mem_union_left _ h)) i₁⟩ q₁ :=
            SimpleGraph.Adj.reachable hs₁
          have r2 : H.Reachable q₁ q₂ := SimpleGraph.Adj.reachable ⟨rfl, rfl, hne_s⟩
          have r3 : H.Reachable q₂ ⟨Sum.inl ⟨v_m.1, ⟨0, hbm⟩⟩, hno_inl_out v_m.1 (fun h => v_m.2 (Finset.mem_union_left _ h)) ⟨0, hbm⟩⟩ :=
            SimpleGraph.Adj.reachable hs₂
          exact ((r1.trans r2).trans r3).trans (ih ⟨0, hbm⟩ i₂)
      intro a b C ha hb
      obtain ⟨v₁, i₁, hv1, r1⟩ := hstep_to_inl a C ha
      obtain ⟨v₂, i₂, hv2, r2⟩ := hstep_to_inl b C hb
      exact (r1.trans (hinl_conn i₁ i₂ (SimpleGraph.ConnectedComponent.exact (hv1.trans hv2.symm)))).trans r2.symm
    -- Count odd components of `H`!
    have hodd_eq : oddComponents H = OddT.card + OddST.card + OddGR.card := by
      have hmem_OddT : ∀ p : Σ v : V, Fin (b v), p ∈ OddT ↔ p.1 ∈ T := fun p => by
        simp only [OddT, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmem_OddST : ∀ q : Σ e : {e : Sym2 V // e ∈ G.edgeFinset}, Bool × Fin (u e.1),
          q ∈ OddST ↔ edgeEnd q.1 q.2.1 ∈ S ∧ edgeEnd q.1 (!q.2.1) ∈ T := fun q => by
        simp only [OddST, Finset.mem_filter, Finset.mem_univ, true_and]
      let OddH := Finset.univ.filter (fun C : H.ConnectedComponent => Odd (compVerts H C).card)
      let A1 := OddT.attach.image fun p =>
        H.connectedComponentMk ⟨Sum.inl p.1, fun hm => ((hmemT p.1.1).mp ((hmem_OddT p.1).mp p.2)).1 ((hmem_U_inl p.1).mp hm)⟩
      let A2 := OddST.attach.image fun q =>
        H.connectedComponentMk ⟨Sum.inr q.1, fun hm => Finset.disjoint_left.mp hST_disj ((hmem_OddST q.1).mp q.2).1 ((hmem_U_inr q.1).mp hm)⟩
      let A3 := OddGR.attach.image fun C =>
        let r := C.1.exists_rep.choose
        H.connectedComponentMk ⟨Sum.inl ⟨r.1, ⟨0, hb_pos r.1 (fun hm => r.2 (Finset.mem_union_left _ hm))⟩⟩,
          hno_inl_out r.1 (fun hm => r.2 (Finset.mem_union_left _ hm)) _⟩
      -- Every vertex in `compVerts H C` for `C ∈ A3` maps via `toGR` to `some C_GR`!
      have hA3_size : ∀ C : GR.ConnectedComponent,
          let r := C.exists_rep.choose
          let cH := H.connectedComponentMk ⟨Sum.inl ⟨r.1, ⟨0, hb_pos r.1 (fun hm => r.2 (Finset.mem_union_left _ hm))⟩⟩,
            hno_inl_out r.1 (fun hm => r.2 (Finset.mem_union_left _ hm)) _⟩
          (compVerts H cH).card % 2 =
            (∑ v ∈ compVerts GR C, b v.1 +
             ∑ e ∈ betweenEdges G ((compVerts GR C).image Subtype.val) T, u e) % 2 := by
        intro C r cH
        have hr_spec : GR.connectedComponentMk r = C := C.exists_rep.choose_spec
        have hto_eq : toGR ⟨Sum.inl ⟨r.1, ⟨0, hb_pos r.1 (fun hm => r.2 (Finset.mem_union_left _ hm))⟩⟩,
            hno_inl_out r.1 (fun hm => r.2 (Finset.mem_union_left _ hm)) _⟩ = some C := by
          dsimp only [toGR]; simp only [r.2, ↓reduceDIte, Option.some.injEq]; exact hr_spec
        have hset : compVerts H cH = Finset.univ.filter (fun z => toGR z = some C) := by
          ext z; simp only [mem_compVerts, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; rw [← hto_eq]; exact htoGR_reach (SimpleGraph.ConnectedComponent.exact h)
          · intro h; exact SimpleGraph.ConnectedComponent.sound (htoGR_conn h hto_eq)
        rw [hset]
        let K := (compVerts GR C).image Subtype.val
        let Z_inl := (Finset.univ.filter (fun z : {w : TutteVert G b u // w ∉ U} => toGR z = some C ∧ z.1.isLeft))
        let Z_KT := (Finset.univ.filter (fun z : {w : TutteVert G b u // w ∉ U} => toGR z = some C ∧
          match z.1 with | Sum.inr q => edgeEnd q.1 q.2.1 ∈ T ∨ edgeEnd q.1 (!q.2.1) ∈ T | Sum.inl _ => False))
        let Z_even := (Finset.univ.filter (fun z : {w : TutteVert G b u // w ∉ U} => toGR z = some C ∧
          match z.1 with | Sum.inr q => edgeEnd q.1 q.2.1 ∉ T ∧ edgeEnd q.1 (!q.2.1) ∉ T | Sum.inl _ => False))
        have hc_part : (Finset.univ.filter (fun z => toGR z = some C)).card =
            Z_inl.card + Z_KT.card + Z_even.card := by
          have hd1 : Disjoint Z_inl Z_KT := Finset.disjoint_left.mpr fun z h1 h2 => by
            cases hz : z.1 <;> simp [Z_inl, Z_KT, hz] at h1 h2
          have hd2 : Disjoint (Z_inl ∪ Z_KT) Z_even := Finset.disjoint_left.mpr fun z h1 h2 => by
            rcases Finset.mem_union.mp h1 with hL | hM
            · cases hz : z.1 <;> simp [Z_inl, Z_even, hz] at hL h2
            · cases hz : z.1 <;> simp [Z_KT, Z_even, hz] at hM h2; tauto
          rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
          congr 1; ext z; simp only [Z_inl, Z_KT, Z_even, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases hz : z.1 with
          | inl _ => simp
          | inr q => simp; tauto
        have hc_inl : Z_inl.card = ∑ v ∈ compVerts GR C, b v.1 := by
          have hbij : Z_inl = (compVerts GR C).biUnion fun v =>
              (Finset.univ : Finset (Fin (b v.1))).image (fun i =>
                ⟨Sum.inl ⟨v.1, i⟩, hno_inl_out v.1 (fun h => v.2 (Finset.mem_union_left _ h)) i⟩) := by
            ext z; simp only [Z_inl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
            cases hz : z.1 with
            | inr _ =>
              simp only [Sum.isLeft_inr, Bool.false_eq_true, and_false, false_iff, not_exists, not_and]
              intro v _ i heq; have hval := congrArg Subtype.val heq; dsimp only at hval; rw [hz] at hval; cases hval
            | inl p =>
              simp only [Sum.isLeft_inl, and_true, toGR, hz]
              by_cases h : p.1 ∈ S ∪ T
              · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff, not_exists, not_and]
                intro v _ i heq
                have hv : v.1 = p.1 := by
                  have hval := congrArg (fun w : {w : TutteVert G b u // w ∉ U} =>
                    match w.1 with | Sum.inl r => r.1 | Sum.inr _ => p.1) heq
                  dsimp only at hval; rwa [hz] at hval
                exact v.2 (hv ▸ h)
              · simp only [h, ↓reduceDIte, Option.some.injEq]
                constructor
                · intro hc; exact ⟨⟨p.1, h⟩, mem_compVerts.mpr hc, p.2, Subtype.ext hz.symm⟩
                · rintro ⟨v, hv, i, heq⟩
                  have : p.1 = v.1 := by
                    have hval := congrArg Subtype.val heq; rw [hz] at hval; exact (congrArg Sigma.fst (Sum.inl.inj hval)).symm
                  rw [← mem_compVerts.mp hv]; congr 1; exact Subtype.ext this
          have hdisj : (compVerts GR C : Set {v : V // v ∉ S ∪ T}).PairwiseDisjoint (fun v =>
              (Finset.univ : Finset (Fin (b v.1))).image (fun i =>
                (⟨Sum.inl ⟨v.1, i⟩, hno_inl_out v.1 (fun h => v.2 (Finset.mem_union_left _ h)) i⟩ : {w : TutteVert G b u // w ∉ U}))) := by
            intro v₁ _ v₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z h1 h2
            obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp h2
            exact hne (Subtype.ext (congrArg Sigma.fst (Sum.inl.inj (congrArg Subtype.val heq))).symm)
          rw [hbij, Finset.card_biUnion hdisj]
          exact Finset.sum_congr rfl fun v _ =>
            (Finset.card_image_of_injective Finset.univ (fun i₁ i₂ h => by
              have hv := congrArg Subtype.val h; dsimp only at hv
              exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj hv)).2)).trans
              (by rw [Finset.card_univ, Fintype.card_fin])
        have hZe_even : Even Z_even.card := by
          -- `Z_even` is paired by `inr ⟨e, s, k⟩ ↦ inr ⟨e, !s, k⟩`, so its cardinality is even!
          let half := Z_even.filter (fun z => match z.1 with | Sum.inr q => q.2.1 = false | Sum.inl _ => False)
          let flip : {w : TutteVert G b u // w ∉ U} → {w : TutteVert G b u // w ∉ U} := fun z =>
            match hz : z.1 with
            | Sum.inl _ => z
            | Sum.inr q =>
              if h : edgeEnd q.1 (!q.2.1) ∉ T then ⟨Sum.inr ⟨q.1, !q.2.1, q.2.2⟩, hno_inr_out _ _ _ h⟩ else z
          have hZE_eq : Z_even = half ∪ half.image flip := by
            ext z; simp only [Finset.mem_union, Finset.mem_image, half, Finset.mem_filter]
            constructor
            · intro hz
              obtain ⟨_, hto, hprop⟩ := Finset.mem_filter.mp hz
              cases hz1 : z.1 with
              | inl _ => simp [hz1] at hprop
              | inr q =>
                rw [hz1] at hprop
                cases hs : q.2.1 with
                | false => exact Or.inl ⟨hz, by simp [hs]⟩
                | true =>
                  right
                  let z' : {w : TutteVert G b u // w ∉ U} :=
                    ⟨Sum.inr ⟨q.1, false, q.2.2⟩, hno_inr_out q.1 false q.2.2 (by simpa [hs] using hprop.2)⟩
                  have hadj : H.Adj z z' := by change TG.Adj z.1 z'.1; rw [hz1]; exact ⟨rfl, rfl, by simp [hs]⟩
                  refine ⟨z', ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htoGR_adj hadj).symm.trans hto,
                    by dsimp only [z']; simpa [hs] using And.intro hprop.2 hprop.1⟩, by simp [z']⟩, ?_⟩
                  have hnt : edgeEnd q.1 true ∉ T := by simpa [hs] using hprop.1
                  have hz1' : z.1 = Sum.inr ⟨q.1, true, q.2.2⟩ := by
                    rw [hz1]; congr 1; rcases q with ⟨e, s, k⟩; dsimp only at hs; subst hs; rfl
                  apply Subtype.ext; dsimp only [flip, z']
                  split_ifs with h
                  · exact absurd hnt (by simpa using h)
                  · exact hz1'.symm
            · rintro (⟨hz, _⟩ | ⟨z', ⟨hz', hs'⟩, rfl⟩)
              · exact hz
              · obtain ⟨_, hto, hprop⟩ := Finset.mem_filter.mp hz'
                cases hz1 : z'.1 with
                | inl _ => simp [hz1] at hs'
                | inr q =>
                  rw [hz1] at hprop hs'
                  have hfl : flip z' = ⟨Sum.inr ⟨q.1, !q.2.1, q.2.2⟩, hno_inr_out _ _ _ hprop.2⟩ := by
                    dsimp only [flip]; split
                    · rename_i p hp; rw [hz1] at hp; cases hp
                    · rename_i q' hq'; rw [hz1] at hq'; cases hq'
                      split_ifs with h
                      · exact absurd h hprop.2
                      · rfl
                  rw [hfl]
                  have hadj : H.Adj z' ⟨Sum.inr ⟨q.1, !q.2.1, q.2.2⟩, hno_inr_out _ _ _ hprop.2⟩ := by
                    change TG.Adj z'.1 _; rw [hz1]; exact ⟨rfl, rfl, by cases q.2.1 <;> decide⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htoGR_adj hadj).symm.trans hto,
                    by simp [Bool.not_not, hprop.1, hprop.2]⟩
          have hd_half : Disjoint half (half.image flip) := Finset.disjoint_left.mpr fun z h1 h2 => by
            obtain ⟨_, hs1⟩ := Finset.mem_filter.mp h1
            obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp h2
            obtain ⟨hz'E, hs'⟩ := Finset.mem_filter.mp hz'
            cases hz1 : z'.1 with
            | inl _ => simp [hz1] at hs'
            | inr q =>
              have hprop := (Finset.mem_filter.mp hz'E).2.2; rw [hz1] at hprop hs'
              have hfl : flip z' = ⟨Sum.inr ⟨q.1, !q.2.1, q.2.2⟩, hno_inr_out _ _ _ hprop.2⟩ := by
                dsimp only [flip]; split
                · rename_i p hp; rw [hz1] at hp; cases hp
                · rename_i q' hq'; rw [hz1] at hq'; cases hq'
                  split_ifs with h
                  · exact absurd h hprop.2
                  · rfl
              rw [hfl] at hs1; simp [hs'] at hs1
          have hinj_flip : Set.InjOn flip (half : Set {w : TutteVert G b u // w ∉ U}) := by
            intro z₁ h1 z₂ h2 heq
            obtain ⟨h1E, hs1⟩ := Finset.mem_filter.mp h1; obtain ⟨h2E, hs2⟩ := Finset.mem_filter.mp h2
            cases hz1 : z₁.1 with
            | inl _ => simp [hz1] at hs1
            | inr q₁ => cases hz2 : z₂.1 with
              | inl _ => simp [hz2] at hs2
              | inr q₂ =>
                have hp1 := (Finset.mem_filter.mp h1E).2.2; rw [hz1] at hp1
                have hp2 := (Finset.mem_filter.mp h2E).2.2; rw [hz2] at hp2
                have hfl1 : flip z₁ = ⟨Sum.inr ⟨q₁.1, !q₁.2.1, q₁.2.2⟩, hno_inr_out _ _ _ hp1.2⟩ := by
                  dsimp only [flip]; split
                  · rename_i p hp; rw [hz1] at hp; cases hp
                  · rename_i q' hq'; rw [hz1] at hq'; cases hq'
                    split_ifs with h
                    · exact absurd h hp1.2
                    · rfl
                have hfl2 : flip z₂ = ⟨Sum.inr ⟨q₂.1, !q₂.2.1, q₂.2.2⟩, hno_inr_out _ _ _ hp2.2⟩ := by
                  dsimp only [flip]; split
                  · rename_i p hp; rw [hz2] at hp; cases hp
                  · rename_i q' hq'; rw [hz2] at hq'; cases hq'
                    split_ifs with h
                    · exact absurd h hp2.2
                    · rfl
                rw [hfl1, hfl2] at heq
                rcases q₁ with ⟨e₁, s₁, k₁⟩; rcases q₂ with ⟨e₂, s₂, k₂⟩
                have hv := congrArg Subtype.val heq
                injection hv with hsig
                rcases Sigma.mk.inj hsig with ⟨rfl, hrest⟩
                have hk := (Prod.mk.inj (eq_of_heq hrest)).2
                have hs := (Prod.mk.inj (eq_of_heq hrest)).1
                have hsq : s₁ = s₂ := by
                  cases s₁ <;> cases s₂ <;> first | rfl | (dsimp only at hs; simp at hs)
                apply Subtype.ext; rw [hz1, hz2]
                congr 1; exact Sigma.ext rfl (heq_of_eq (Prod.ext hsq hk))
          rw [hZE_eq, Finset.card_union_of_disjoint hd_half, Finset.card_image_of_injOn hinj_flip]
          exact ⟨half.card, by ring⟩
        have hc_KT : Z_KT.card = ∑ e ∈ betweenEdges G K T, u e := by
          let EKT := (betweenEdges G K T).attach
          have hbij : Z_KT = EKT.biUnion fun e =>
              (Finset.univ : Finset (Fin (u e.1))).image fun k =>
                let e' : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨e.1, (mem_betweenEdges.mp e.2).1⟩
                let s := if edgeLo e' ∈ T then true else false
                ⟨Sum.inr ⟨e', s, k⟩, hno_inr_out e' s k (by
                  obtain ⟨_, a, haK, c, hcT, heq⟩ := mem_betweenEdges.mp e.2
                  have hspec : e.1 = s(edgeLo e', edgeHi e') := (edgeLo_hi_spec e').1
                  rw [heq] at hspec
                  rcases Sym2.eq_iff.mp hspec with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
                  · have ha_nT : a ∉ T := by obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp haK; exact fun h => w.2 (Finset.mem_union_right _ h)
                    have hlo_nT : edgeLo e' ∉ T := hlo ▸ ha_nT
                    simp [s, hlo_nT, edgeEnd]
                  · have ha_nT : a ∉ T := by obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp haK; exact fun h => w.2 (Finset.mem_union_right _ h)
                    have hlo_T : edgeLo e' ∈ T := hhi ▸ hcT
                    simp [s, hlo_T, edgeEnd]; exact hlo ▸ ha_nT)⟩ := by
            ext z; simp only [EKT, Z_KT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_attach, Finset.mem_image]
            cases hz : z.1 with
            | inl _ =>
              exact ⟨fun h => False.elim (by simpa [hz] using h.2),
                fun ⟨_, k, heq⟩ => by have hval := congrArg Subtype.val heq; dsimp only at hval; rw [hz] at hval; cases hval⟩
            | inr q =>
              simp only [toGR, hz]
              constructor
              · rintro ⟨hto, hT⟩
                rcases hT with hT1 | hT2
                · have h1ST : edgeEnd q.1 q.2.1 ∈ S ∪ T := Finset.mem_union_right _ hT1
                  simp only [h1ST, ↓reduceDIte] at hto
                  by_cases h2ST : edgeEnd q.1 (!q.2.1) ∈ S ∪ T
                  · simp [h2ST] at hto
                  · simp only [h2ST, ↓reduceDIte, Option.some.injEq] at hto
                    exact absurd hT1 (by exact fun h => z.2 (by rw [hz]; exact (hmem_U_inr q).mpr h))
                · have h2ST : edgeEnd q.1 (!q.2.1) ∈ S ∪ T := Finset.mem_union_right _ hT2
                  by_cases h1ST : edgeEnd q.1 q.2.1 ∈ S ∪ T
                  · exfalso
                    have hnT : edgeEnd q.1 q.2.1 ∉ T := fun h => z.2 (by rw [hz]; exact (hmem_U_inr q).mpr h)
                    have hS : edgeEnd q.1 q.2.1 ∈ S := (Finset.mem_union.mp h1ST).resolve_right hnT
                    simp [h1ST, h2ST] at hto
                  · simp only [h1ST, ↓reduceDIte, Option.some.injEq] at hto
                    have heKT : q.1.1 ∈ betweenEdges G K T := mem_betweenEdges.mpr
                      ⟨q.1.2, edgeEnd q.1 q.2.1, Finset.mem_image.mpr ⟨⟨edgeEnd q.1 q.2.1, h1ST⟩, mem_compVerts.mpr hto, rfl⟩,
                       edgeEnd q.1 (!q.2.1), hT2, by cases hs : q.2.1 <;> simp [edgeEnd, (edgeLo_hi_spec q.1).1, Sym2.eq_swap]⟩
                    have hs_eq : (if edgeLo q.1 ∈ T then true else false) = q.2.1 := by
                      cases hs : q.2.1 with
                      | false =>
                        have : edgeLo q.1 ∉ T := fun h => h1ST (Finset.mem_union_right _ (by simpa [edgeEnd, hs] using h))
                        simp [this]
                      | true =>
                        have : edgeLo q.1 ∈ T := by simpa [edgeEnd, hs] using hT2
                        simp [this]
                    exact ⟨⟨q.1.1, heKT⟩, q.2.2, Subtype.ext (by
                      dsimp only; rw [hz]; congr 1
                      rcases q with ⟨e, s, k⟩; dsimp only at hs_eq
                      exact congrArg (fun b : Bool => (⟨e, b, k⟩ : Σ e : {e : Sym2 V // e ∈ G.edgeFinset}, Bool × Fin (u e.1))) hs_eq)⟩
              · rintro ⟨⟨e, he⟩, k, heq⟩
                have hval := congrArg Subtype.val heq; rw [hz] at hval
                injection hval with hsig
                rcases Sigma.mk.inj hsig with ⟨he_eq, _⟩
                have hside_eq : (if edgeLo ⟨e, (mem_betweenEdges.mp he).1⟩ ∈ T then true else false) = q.2.1 :=
                  congrArg (fun x : Σ e : {e : Sym2 V // e ∈ G.edgeFinset}, Bool × Fin (u e.1) => x.2.1) hsig
                obtain ⟨_, a, haK, c, hcT, hpair⟩ := mem_betweenEdges.mp he
                obtain ⟨w, hwC, rfl⟩ := Finset.mem_image.mp haK
                have he_val : q.1.1 = e := by rw [← he_eq]
                have hspec : s(edgeLo q.1, edgeHi q.1) = s(w.1, c) :=
                  (edgeLo_hi_spec q.1).1.symm.trans (he_val.trans hpair)
                have hside_q : (if edgeLo q.1 ∈ T then true else false) = q.2.1 := by
                  rwa [he_eq] at hside_eq
                have hw_nT : w.1 ∉ T := fun h => w.2 (Finset.mem_union_right _ h)
                have hpair_res : edgeEnd q.1 q.2.1 = w.1 ∧ edgeEnd q.1 (!q.2.1) ∈ T := by
                  rcases Sym2.eq_iff.mp hspec with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
                  · have hlo' : edgeLo q.1 ∉ T := hlo ▸ hw_nT
                    simp only [hlo', ↓reduceIte] at hside_q
                    exact ⟨by rw [← hside_q]; simpa [edgeEnd] using hlo,
                           by rw [← hside_q]; simpa [edgeEnd] using hhi ▸ hcT⟩
                  · have hlo' : edgeLo q.1 ∈ T := hlo ▸ hcT
                    simp only [hlo', ↓reduceIte] at hside_q
                    exact ⟨by rw [← hside_q]; simpa [edgeEnd] using hhi,
                           by rw [← hside_q]; simpa [edgeEnd] using hlo ▸ hcT⟩
                have hnotST : edgeEnd q.1 q.2.1 ∉ S ∪ T := hpair_res.1 ▸ w.2
                refine ⟨by simp only [hnotST, ↓reduceDIte, Option.some.injEq]; rw [← mem_compVerts.mp hwC]; congr 1; exact Subtype.ext hpair_res.1, Or.inr hpair_res.2⟩
          have hdisj : (EKT : Set {e // e ∈ betweenEdges G K T}).PairwiseDisjoint (fun e =>
              (Finset.univ : Finset (Fin (u e.1))).image fun k =>
                let e' : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨e.1, (mem_betweenEdges.mp e.2).1⟩
                let s := if edgeLo e' ∈ T then true else false
                (⟨Sum.inr ⟨e', s, k⟩, hno_inr_out e' s k (by
                  obtain ⟨_, a, haK, c, hcT, heq⟩ := mem_betweenEdges.mp e.2
                  have hspec : e.1 = s(edgeLo e', edgeHi e') := (edgeLo_hi_spec e').1
                  rw [heq] at hspec
                  rcases Sym2.eq_iff.mp hspec with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
                  · have ha_nT : a ∉ T := by obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp haK; exact fun h => w.2 (Finset.mem_union_right _ h)
                    have hlo_nT : edgeLo e' ∉ T := hlo ▸ ha_nT
                    simp [s, hlo_nT, edgeEnd]
                  · have ha_nT : a ∉ T := by obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp haK; exact fun h => w.2 (Finset.mem_union_right _ h)
                    have hlo_T : edgeLo e' ∈ T := hhi ▸ hcT
                    simp [s, hlo_T, edgeEnd]; exact hlo ▸ ha_nT)⟩ : {w : TutteVert G b u // w ∉ U})) := by
            intro e₁ _ e₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z h1 h2
            obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp h2
            exact hne (Subtype.ext (congrArg (fun p => p.1.1) (Sum.inr.inj (congrArg Subtype.val heq))).symm)
          rw [hbij, Finset.card_biUnion hdisj, ← Finset.sum_attach (betweenEdges G K T) u]
          exact Finset.sum_congr rfl fun e _ =>
            (Finset.card_image_of_injective (Finset.univ : Finset (Fin (u e.1)))
              (f := fun k =>
                let e' : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨e.1, (mem_betweenEdges.mp e.2).1⟩
                let s := if edgeLo e' ∈ T then true else false
                (⟨Sum.inr ⟨e', s, k⟩, hno_inr_out e' s k (by
                  obtain ⟨_, a, haK, c, hcT, heq⟩ := mem_betweenEdges.mp e.2
                  have hspec : e.1 = s(edgeLo e', edgeHi e') := (edgeLo_hi_spec e').1
                  rw [heq] at hspec
                  rcases Sym2.eq_iff.mp hspec with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
                  · have ha_nT : a ∉ T := by obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp haK; exact fun h => w.2 (Finset.mem_union_right _ h)
                    have hlo_nT : edgeLo e' ∉ T := hlo ▸ ha_nT
                    simp [s, hlo_nT, edgeEnd]
                  · have ha_nT : a ∉ T := by obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp haK; exact fun h => w.2 (Finset.mem_union_right _ h)
                    have hlo_T : edgeLo e' ∈ T := hhi ▸ hcT
                    simp [s, hlo_T, edgeEnd]; exact hlo ▸ ha_nT)⟩ : {w : TutteVert G b u // w ∉ U}))
              (fun k₁ k₂ h =>
                (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (congrArg Subtype.val h))).2)).2)).trans
              (by rw [Finset.card_univ, Fintype.card_fin])
        obtain ⟨m, hm⟩ := hZe_even
        dsimp only [K] at hc_KT
        rw [hc_part, hc_inl, hc_KT, hm]; omega
      -- Show `OddH = A1 ∪ A2 ∪ A3`, pairwise disjoint, with exact cardinalities!
      have hd12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun C h1 h2 => by
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨q, _, heq⟩ := Finset.mem_image.mp h2
        have hmem := mem_compVerts.mpr heq
        rw [hcomp_inlT p.1 ((hmem_OddT p.1).mp p.2), Finset.mem_singleton] at hmem
        have := congrArg Subtype.val hmem; cases this
      have hd13 : Disjoint A1 A3 := Finset.disjoint_left.mpr fun C h1 h3 => by
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨K, _, heq⟩ := Finset.mem_image.mp h3
        have hto := htoGR_reach (SimpleGraph.ConnectedComponent.exact heq)
        have hT : p.1.1 ∈ S ∪ T := Finset.mem_union_right _ ((hmem_OddT p.1).mp p.2)
        dsimp only [toGR] at hto
        simp only [hT, K.1.exists_rep.choose.2, ↓reduceDIte] at hto
        cases hto
      have hd23 : Disjoint A2 A3 := Finset.disjoint_left.mpr fun C h2 h3 => by
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h2; obtain ⟨K, _, heq⟩ := Finset.mem_image.mp h3
        have hto := htoGR_reach (SimpleGraph.ConnectedComponent.exact heq)
        have h1 : edgeEnd q.1.1 q.1.2.1 ∈ S ∪ T := Finset.mem_union_left _ ((hmem_OddST q.1).mp q.2).1
        have h2' : edgeEnd q.1.1 (!q.1.2.1) ∈ S ∪ T := Finset.mem_union_right _ ((hmem_OddST q.1).mp q.2).2
        dsimp only [toGR] at hto
        simp only [h1, h2', K.1.exists_rep.choose.2, ↓reduceDIte] at hto
        cases hto
      have hOddH_eq : OddH = A1 ∪ A2 ∪ A3 := by
        ext C; simp only [OddH, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hodd
          obtain ⟨z, hz⟩ := C.exists_rep
          subst hz
          have hmem_A3 : ∀ K : GR.ConnectedComponent, toGR z = some K → H.connectedComponentMk z ∈ A3 := fun K hto_z => by
            let r := K.exists_rep.choose
            let rv : {w : TutteVert G b u // w ∉ U} :=
              ⟨Sum.inl ⟨r.1, ⟨0, hb_pos r.1 (fun hm => r.2 (Finset.mem_union_left _ hm))⟩⟩,
               hno_inl_out r.1 (fun hm => r.2 (Finset.mem_union_left _ hm)) _⟩
            have hto_r : toGR rv = some K := by
              dsimp only [toGR, rv]; simp only [r.2, ↓reduceDIte, Option.some.injEq]
              exact K.exists_rep.choose_spec
            have hC_eq : H.connectedComponentMk rv = H.connectedComponentMk z :=
              SimpleGraph.ConnectedComponent.sound (htoGR_conn hto_r hto_z)
            have hK_odd : Odd (∑ v ∈ compVerts GR K, b v.1 + ∑ e ∈ betweenEdges G ((compVerts GR K).image Subtype.val) T, u e) := by
              have hp := hA3_size K; dsimp only at hp
              change (compVerts H (H.connectedComponentMk rv)).card % 2 = _ at hp
              rw [hC_eq] at hp
              rw [Nat.odd_iff, ← hp, ← Nat.odd_iff]; exact hodd
            exact Finset.mem_image.mpr ⟨⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK_odd⟩⟩, Finset.mem_attach _ _, hC_eq⟩
          cases hz1 : z.1 with
          | inl p =>
            by_cases hpT : p.1 ∈ T
            · left; left
              refine Finset.mem_image.mpr ⟨⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpT⟩⟩, Finset.mem_attach _ _, ?_⟩
              congr 1; exact Subtype.ext hz1.symm
            · right
              have hpS : p.1 ∉ S := fun h => z.2 (by rw [hz1]; exact (hmem_U_inl p).mpr h)
              have hpST : p.1 ∉ S ∪ T := by simp [hpS, hpT]
              exact hmem_A3 (GR.connectedComponentMk ⟨p.1, hpST⟩) (by
                dsimp only [toGR]; rw [hz1]; simp only [hpST, ↓reduceDIte])
          | inr q =>
            by_cases h1 : edgeEnd q.1 q.2.1 ∈ S ∪ T
            · have hnT : edgeEnd q.1 q.2.1 ∉ T := fun h => z.2 (by rw [hz1]; exact (hmem_U_inr q).mpr h)
              have hS1 : edgeEnd q.1 q.2.1 ∈ S := (Finset.mem_union.mp h1).resolve_right hnT
              by_cases h2 : edgeEnd q.1 (!q.2.1) ∈ S ∪ T
              · by_cases hT2 : edgeEnd q.1 (!q.2.1) ∈ T
                · left; right
                  refine Finset.mem_image.mpr ⟨⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS1, hT2⟩⟩, Finset.mem_attach _ _, ?_⟩
                  congr 1; exact Subtype.ext hz1.symm
                · -- Both endpoints in `S`: isolated even `K_2`!
                  exfalso
                  have hS2 : edgeEnd q.1 (!q.2.1) ∈ S := (Finset.mem_union.mp h2).resolve_right hT2
                  let z' : {w : TutteVert G b u // w ∉ U} :=
                    ⟨Sum.inr ⟨q.1, !q.2.1, q.2.2⟩, hno_inr_out _ _ _ hT2⟩
                  have hK2 : compVerts H (H.connectedComponentMk z) = {z, z'} := by
                    ext w; simp only [mem_compVerts, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · intro hw; by_contra hne; push Not at hne
                      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hw
                      have haux : ∀ {a b : {w : TutteVert G b u // w ∉ U}} (r : H.Walk a b),
                          (a = z ∨ a = z') → (b = z ∨ b = z') := by
                        intro a b r; induction r with
                        | nil => exact id
                        | @cons a m b ham _ ih =>
                          change TG.Adj a.1 m.1 at ham
                          intro ha; apply ih
                          rcases ha with rfl | rfl
                          · cases hm : m.1 with
                            | inl p =>
                              rw [hz1, hm] at ham; have : edgeEnd q.1 q.2.1 = p.1 := ham
                              exact False.elim (m.2 (by rw [hm]; exact (hmem_U_inl p).mpr (this ▸ hS1)))
                            | inr q' =>
                              rw [hz1, hm] at ham; rcases q with ⟨e, s, k⟩; rcases q' with ⟨e', s', k'⟩
                              obtain ⟨heq, hkeq, hsne⟩ := ham; subst heq
                              have : k' = k := Fin.ext hkeq.symm; subst this
                              have : s' = !s := bool_eq_not_of_ne hsne; subst this
                              exact Or.inr (Subtype.ext hm)
                          · cases hm : m.1 with
                            | inl p =>
                              rw [hm] at ham; have : edgeEnd q.1 (!q.2.1) = p.1 := ham
                              exact False.elim (m.2 (by rw [hm]; exact (hmem_U_inl p).mpr (this ▸ hS2)))
                            | inr q' =>
                              rw [hm] at ham; rcases q with ⟨e, s, k⟩; rcases q' with ⟨e', s', k'⟩
                              obtain ⟨heq, hkeq, hsne⟩ := ham; subst heq
                              have hk_eq : k' = k := Fin.ext hkeq.symm
                              have hs_eq : s' = s := by
                                have := bool_eq_not_of_ne hsne; rwa [Bool.not_not] at this
                              exact Or.inl (Subtype.ext (by
                                rw [hm, hz1]; congr 1; exact Sigma.ext rfl (heq_of_eq (Prod.ext hs_eq hk_eq))))
                      exact (haux p.reverse (Or.inl rfl)).elim hne.1 hne.2
                    · rintro (rfl | rfl)
                      · rfl
                      · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (by
                          change TG.Adj z'.1 z.1; rw [hz1]; exact ⟨rfl, rfl, by cases q.2.1 <;> decide⟩))
                  have hne_zz : z ≠ z' := fun h => by
                    have hv := congrArg Subtype.val h; rw [hz1] at hv
                    have := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hv)).2)).1
                    cases hq : q.2.1 <;> rw [hq] at this <;> cases this
                  change Odd (compVerts H (H.connectedComponentMk z)).card at hodd
                  rw [hK2, Finset.card_pair hne_zz] at hodd
                  obtain ⟨m, hm⟩ := hodd; omega
              · right
                exact hmem_A3 (GR.connectedComponentMk ⟨edgeEnd q.1 (!q.2.1), h2⟩) (by
                  dsimp only [toGR]; rw [hz1]; simp only [h1, h2, ↓reduceDIte])
            · right
              exact hmem_A3 (GR.connectedComponentMk ⟨edgeEnd q.1 q.2.1, h1⟩) (by
                dsimp only [toGR]; rw [hz1]; simp only [h1, ↓reduceDIte])
        · rintro ((h1 | h2) | h3)
          · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h1
            rw [hcomp_inlT p.1 (Finset.mem_filter.mp p.2).2, Finset.card_singleton]; exact ⟨0, by omega⟩
          · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h2
            rw [hcomp_ST q.1 (Finset.mem_filter.mp q.2).2, Finset.card_singleton]; exact ⟨0, by omega⟩
          · obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp h3
            have hp := hA3_size K.1; dsimp only at hp
            have hKo := (Finset.mem_filter.mp K.2).2
            rw [Nat.odd_iff, hp, ← Nat.odd_iff]; exact hKo
      have hA1_c : A1.card = OddT.card := by
        rw [Finset.card_image_of_injective _ fun p₁ p₂ heq => by
          have hmem := mem_compVerts.mpr heq.symm
          rw [hcomp_inlT p₁.1 ((hmem_OddT p₁.1).mp p₁.2), Finset.mem_singleton] at hmem
          exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val hmem)).symm, Finset.card_attach]
      have hA2_c : A2.card = OddST.card := by
        rw [Finset.card_image_of_injective _ fun q₁ q₂ heq => by
          have hmem := mem_compVerts.mpr heq.symm
          rw [hcomp_ST q₁.1 ((hmem_OddST q₁.1).mp q₁.2), Finset.mem_singleton] at hmem
          exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val hmem)).symm, Finset.card_attach]
      have hA3_c : A3.card = OddGR.card := by
        rw [Finset.card_image_of_injective _ fun K₁ K₂ heq => Subtype.ext (by
          have hto := htoGR_reach (SimpleGraph.ConnectedComponent.exact heq)
          simp only [toGR, K₁.1.exists_rep.choose.2, K₂.1.exists_rep.choose.2, ↓reduceDIte,
            Option.some.injEq] at hto
          exact K₁.1.exists_rep.choose_spec.symm.trans (hto.trans K₂.1.exists_rep.choose_spec)), Finset.card_attach]
      have hcard_OddH : oddComponents H = OddH.card := by
        unfold oddComponents; congr 1; ext C
        simp only [OddH, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hcard_OddH, hOddH_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
          Finset.card_union_of_disjoint hd12, hA1_c, hA2_c, hA3_c]
    have hc_OddT : OddT.card = ∑ v ∈ T, b v := by
      have hpart : OddT = T.biUnion fun v => (Finset.univ : Finset (Fin (b v))).image (fun i => (⟨v, i⟩ : Σ v : V, Fin (b v))) := by
        ext p; simp only [OddT, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_image]
        exact ⟨fun h => ⟨p.1, h, p.2, rfl⟩, fun ⟨_, hv, _, heq⟩ => heq ▸ hv⟩
      have hdisj : (T : Set V).PairwiseDisjoint (fun v => (Finset.univ : Finset (Fin (b v))).image (fun i => (⟨v, i⟩ : Σ v : V, Fin (b v)))) := by
        intro v₁ _ v₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Sigma.fst heq).symm
      rw [hpart, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun v _ => by
        rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => eq_of_heq (Sigma.mk.inj h).2),
            Finset.card_univ, Fintype.card_fin]
    have hc_OddST : OddST.card = ∑ e ∈ betweenEdges G S T, u e := by
      have hpart : OddST = (betweenEdges G S T).attach.biUnion fun e =>
          (Finset.univ : Finset (Fin (u e.1))).image fun k =>
            let e' : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨e.1, (mem_betweenEdges.mp e.2).1⟩
            ⟨e', if edgeLo e' ∈ S then false else true, k⟩ := by
        ext q; simp only [OddST, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_attach, Finset.mem_image]
        constructor
        · rintro ⟨hS, hT⟩
          have heST : q.1.1 ∈ betweenEdges G S T := mem_betweenEdges.mpr
            ⟨q.1.2, edgeEnd q.1 q.2.1, hS, edgeEnd q.1 (!q.2.1), hT,
             by cases hs : q.2.1 <;> simp [edgeEnd, (edgeLo_hi_spec q.1).1, Sym2.eq_swap]⟩
          have hs_eq : (if edgeLo q.1 ∈ S then false else true) = q.2.1 := by
            cases hs : q.2.1 with
            | false =>
              have hloS : edgeLo q.1 ∈ S := by simpa [edgeEnd, hs] using hS
              simp [hloS]
            | true =>
              have hloNS : edgeLo q.1 ∉ S := fun h => Finset.disjoint_left.mp hST_disj h (by simpa [edgeEnd, hs] using hT)
              simp [hloNS]
          exact ⟨⟨q.1.1, heST⟩, q.2.2, by rcases q with ⟨e, s, k⟩; simp [hs_eq]⟩
        · rintro ⟨⟨e, he⟩, k, heq⟩
          rcases q with ⟨eq1, s1, k1⟩
          dsimp only at heq
          rcases Sigma.mk.inj heq with ⟨he_eq, hrest⟩
          subst eq1
          have hside := (Prod.mk.inj (eq_of_heq hrest)).1
          obtain ⟨_, a, haS, c, hcT, hpair⟩ := mem_betweenEdges.mp he
          let e' : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨e, (mem_betweenEdges.mp he).1⟩
          have hspec : s(a, c) = s(edgeLo e', edgeHi e') := hpair ▸ (edgeLo_hi_spec e').1
          rcases Sym2.eq_iff.mp hspec with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · have hloS : edgeLo e' ∈ S := hlo ▸ haS
            simp only [show edgeLo ⟨e, (mem_betweenEdges.mp he).1⟩ ∈ S from hloS, ↓reduceIte] at hside
            exact ⟨by dsimp only; rw [← hside]; exact hloS, by dsimp only; rw [← hside]; exact hhi ▸ hcT⟩
          · have hloNS : edgeLo e' ∉ S := fun h => Finset.disjoint_left.mp hST_disj h (hhi ▸ hcT)
            simp only [show edgeLo ⟨e, (mem_betweenEdges.mp he).1⟩ ∉ S from hloNS, ↓reduceIte] at hside
            exact ⟨by dsimp only; rw [← hside]; exact hlo ▸ haS, by dsimp only; rw [← hside]; exact hhi ▸ hcT⟩
      have hdisj : ((betweenEdges G S T).attach : Set {e // e ∈ betweenEdges G S T}).PairwiseDisjoint (fun e =>
          (Finset.univ : Finset (Fin (u e.1))).image fun k =>
            let e' : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨e.1, (mem_betweenEdges.mp e.2).1⟩
            (⟨e', if edgeLo e' ∈ S then false else true, k⟩ : Σ e : {e : Sym2 V // e ∈ G.edgeFinset}, Bool × Fin (u e.1))) := by
        intro e₁ _ e₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro q h1 h2
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (Subtype.ext (congrArg (fun p => p.1.1) heq).symm)
      rw [hpart, Finset.card_biUnion hdisj, ← Finset.sum_attach (betweenEdges G S T) u]
      exact Finset.sum_congr rfl fun e _ =>
        (Finset.card_image_of_injective (Finset.univ : Finset (Fin (u e.1)))
          (f := fun k =>
            let e' : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨e.1, (mem_betweenEdges.mp e.2).1⟩
            (⟨e', if edgeLo e' ∈ S then false else true, k⟩ : Σ e : {e : Sym2 V // e ∈ G.edgeFinset}, Bool × Fin (u e.1)))
          (fun k₁ k₂ h => (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)).trans
          (Finset.card_fin (u e.1))
    have hcontra := htutte S T hST_disj
    have hpos_int : (0 : ℤ) < (oddComponents H : ℤ) - (U.card : ℤ) := hdef_pos
    rw [hodd_eq, hc_OddT, hc_OddST, hU_card] at hpos_int
    have hoddGR_eq : bFactorOddComps G b u S T = OddGR.card := by
      unfold bFactorOddComps; congr 1
    rw [hoddGR_eq] at hcontra
    omega

/-- **Tutte's Capacitated `b`-Factor Theorem (1952):**
A finite simple graph `G` has a `(b, u)`-factor if and only if for all disjoint `S, T ⊆ V`,
`b(T) + bFactorOddComps G b u S T ≤ b(S) + ∑ v ∈ T, u(δ(v) \ E(S, {v}))`. -/
theorem hasBFactor_iff_tutte (G : SimpleGraph V) (b : V → ℕ) (u : Sym2 V → ℕ) :
    (∃ f : Sym2 V → ℕ, IsBFactor G b u f) ↔
      ∀ S T : Finset V, Disjoint S T →
        (∑ v ∈ T, b v) + bFactorOddComps G b u S T ≤
          (∑ v ∈ S, b v) + ∑ v ∈ T, ∑ e ∈ incidentEdges G v \ betweenEdges G S {v}, u e :=
  ⟨hasBFactor_implies_tutte G b u, tutte_implies_hasBFactor G b u⟩

/-- **Tutte–Berge Characterization for `tutteGraph G b u`:**
For any finite simple graph `G` and positive capacities `b : W → ℕ`, `u : Sym2 W → ℕ`,
there exist disjoint vertex subsets `S, T ⊆ W` such that
`2 * maxBMatching(G, b, u) = 2 * b(S) + 2 * u(E[T]) + ∑_{K ∈ comps(G - (S ∪ T))} (b(K) + u(E(K, T)) - [Odd])`. -/
theorem tutte_bMatching_barrier {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (b : W → ℕ) (u : Sym2 W → ℕ)
    (hb_pos : ∀ v : W, 0 < b v) (hu_pos : ∀ e ∈ G.edgeFinset, 0 < u e) :
    ∃ (S T : Finset W) (fmax : ℕ),
      Disjoint S T ∧
      fmax = matchingNumber (tutteGraph G b u) - ∑ e ∈ G.edgeFinset, u e ∧
      (∀ f : Sym2 W → ℕ, IsBMatching G b u f → ∑ e ∈ G.edgeFinset, f e ≤ fmax) ∧
      2 * fmax =
        2 * (∑ v ∈ S, b v) + 2 * (∑ e ∈ innerEdges G T, u e) +
        ∑ K : (deleteVerts G (S ∪ T)).ConnectedComponent,
          let UK := (compVerts (deleteVerts G (S ∪ T)) K).image Subtype.val
          let valK := ∑ v ∈ UK, b v + ∑ e ∈ betweenEdges G UK T, u e
          if Odd valK then valK - 1 else valK := by
  let H := tutteGraph G b u
  -- Exact relation `matchingNumber H = (∑ e ∈ G.edgeFinset, u e) + fmax`.
  let fmax : ℕ := matchingNumber H - ∑ e ∈ G.edgeFinset, u e
  have hsum_u_le : ∑ e ∈ G.edgeFinset, u e ≤ matchingNumber H := by
    let Mg : Finset (Sym2 (TutteVert G b u)) :=
      G.edgeFinset.attach.biUnion fun e =>
        (Finset.univ : Finset (Fin (u e.1))).image fun k =>
          s(Sum.inr ⟨e, false, k⟩, Sum.inr ⟨e, true, k⟩)
    have hMg : IsMatching H Mg := by
      refine ⟨fun g hg => ?_, fun z => ?_⟩
      · obtain ⟨e, _, hg'⟩ := Finset.mem_biUnion.mp hg
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hg'
        rw [SimpleGraph.mem_edgeFinset]
        exact ⟨rfl, rfl, by decide⟩
      · refine Finset.card_le_one.mpr fun g₁ hg₁ g₂ hg₂ => ?_
        obtain ⟨hg₁M, hz₁⟩ := Finset.mem_filter.mp hg₁
        obtain ⟨hg₂M, hz₂⟩ := Finset.mem_filter.mp hg₂
        obtain ⟨e₁, _, h1⟩ := Finset.mem_biUnion.mp hg₁M
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨e₂, _, h2⟩ := Finset.mem_biUnion.mp hg₂M
        obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp h2
        rcases Sym2.mem_iff.mp hz₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hz₂ with h | h
        · have heq := Sum.inr.inj h
          have he : e₁ = e₂ := congrArg Sigma.fst heq
          subst he
          have hk : k₁ = k₂ := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
          subst hk; rfl
        · have heq := Sum.inr.inj h; have he : e₁ = e₂ := congrArg Sigma.fst heq; subst he
          exact absurd (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).1 (by decide)
        · have heq := Sum.inr.inj h; have he : e₁ = e₂ := congrArg Sigma.fst heq; subst he
          exact absurd (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).1 (by decide)
        · have heq := Sum.inr.inj h
          have he : e₁ = e₂ := congrArg Sigma.fst heq
          subst he
          have hk : k₁ = k₂ := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
          subst hk; rfl
    have hcard_Mg : Mg.card = ∑ e ∈ G.edgeFinset, u e := by
      have hdisj : ((G.edgeFinset.attach : Finset {e : Sym2 W // e ∈ G.edgeFinset}) :
          Set {e : Sym2 W // e ∈ G.edgeFinset}).PairwiseDisjoint (fun e =>
          (Finset.univ : Finset (Fin (u e.1))).image fun k =>
            s((Sum.inr ⟨e, false, k⟩ : TutteVert G b u), Sum.inr ⟨e, true, k⟩)) := by
        intro e₁ _ e₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro g h1 h2
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp h2
        rcases Sym2.eq_iff.mp heq with ⟨hl, _⟩ | ⟨hl, _⟩
        · exact hne (congrArg Sigma.fst (Sum.inr.inj hl)).symm
        · exact hne (congrArg Sigma.fst (Sum.inr.inj hl)).symm
      rw [Finset.card_biUnion hdisj, ← Finset.sum_attach G.edgeFinset u]
      exact Finset.sum_congr rfl fun e _ =>
        (Finset.card_image_of_injective _ fun k₁ k₂ heq => by
          rcases Sym2.eq_iff.mp heq with ⟨hl, _⟩ | ⟨hl, _⟩
          · exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hl)).2)).2
          · exact absurd (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hl)).2)).1 (by decide)).trans
          (Finset.card_fin _)
    exact hcard_Mg ▸ hMg.card_le_matchingNumber
  have hbmatch_le : ∀ f : Sym2 W → ℕ, IsBMatching G b u f → ∑ e ∈ G.edgeFinset, f e ≤ fmax := by
    intro f hf
    let Used (v : W) := Σ e : {e : Sym2 W // e ∈ G.edgeFinset}, {s : Bool // edgeEnd e s = v} × Fin (f e.1)
    have hcard_used : ∀ v : W, Fintype.card (Used v) ≤ b v := fun v => by
      rw [Fintype.card_sigma]
      calc ∑ e : {e : Sym2 W // e ∈ G.edgeFinset},
              Fintype.card ({s : Bool // edgeEnd e s = v} × Fin (f e.1))
          = ∑ e ∈ G.edgeFinset.attach, if v ∈ e.1 then f e.1 else 0 := by
              refine Finset.sum_bij (fun e _ => e) (fun _ _ => Finset.mem_attach _ _)
                (fun _ _ _ _ h => h) (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) fun e _ => ?_
              rw [Fintype.card_prod, Fintype.card_fin]
              by_cases hve : v ∈ e.1
              · obtain ⟨s₀, hs₀⟩ := (mem_edge_iff_exists_side e v).mp hve
                have hc1 : Fintype.card {s : Bool // edgeEnd e s = v} = 1 :=
                  Fintype.card_eq_one_iff.mpr ⟨⟨s₀, hs₀⟩, fun s =>
                    Subtype.ext (edgeEnd_unique_side e (s.2.trans hs₀.symm))⟩
                simp [hve, hc1]
              · have hc0 : Fintype.card {s : Bool // edgeEnd e s = v} = 0 :=
                  Fintype.card_eq_zero_iff.mpr ⟨fun s => hve ((mem_edge_iff_exists_side e v).mpr ⟨s.1, s.2⟩)⟩
                simp [hve, hc0]
        _ = ∑ e ∈ incidentEdges G v, f e := by
              rw [Finset.sum_attach G.edgeFinset (fun e => if v ∈ e then f e else 0),
                ← Finset.sum_filter]; rfl
        _ ≤ b v := hf.2.2 v
    have hinj_ex : ∀ v : W, ∃ ι : Used v → Fin (b v), Function.Injective ι := fun v => by
      obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Used v) (β := Fin (b v))
        (by simpa [Fintype.card_fin] using hcard_used v)
      exact ⟨ι, ι.injective⟩
    let ι (v : W) : Used v → Fin (b v) := (hinj_ex v).choose
    have hι_inj : ∀ v : W, Function.Injective (ι v) := fun v => (hinj_ex v).choose_spec
    let Mcell (e : {e : Sym2 W // e ∈ G.edgeFinset}) (k : Fin (u e.1)) :
        Finset (Sym2 (TutteVert G b u)) :=
      if hk : k.1 < f e.1 then
        {s(Sum.inl ⟨edgeEnd e false, ι (edgeEnd e false) ⟨e, ⟨false, rfl⟩, ⟨k.1, hk⟩⟩⟩,
           Sum.inr ⟨e, false, k⟩),
         s(Sum.inl ⟨edgeEnd e true, ι (edgeEnd e true) ⟨e, ⟨true, rfl⟩, ⟨k.1, hk⟩⟩⟩,
           Sum.inr ⟨e, true, k⟩)}
      else {s(Sum.inr ⟨e, false, k⟩, Sum.inr ⟨e, true, k⟩)}
    let M : Finset (Sym2 (TutteVert G b u)) :=
      G.edgeFinset.attach.biUnion fun e => (Finset.univ : Finset (Fin (u e.1))).biUnion (Mcell e)
    have hM_sub : M ⊆ H.edgeFinset := fun g hg => by
      obtain ⟨e, _, hg'⟩ := Finset.mem_biUnion.mp hg
      obtain ⟨k, _, hg''⟩ := Finset.mem_biUnion.mp hg'
      rw [SimpleGraph.mem_edgeFinset]
      dsimp only [Mcell] at hg''
      split_ifs at hg'' with hk
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hg''
        rcases hg'' with rfl | rfl <;> exact rfl
      · simp only [Finset.mem_singleton] at hg''; subst hg''; exact ⟨rfl, rfl, by decide⟩
    have hM_deg : ∀ z : TutteVert G b u, (M.filter fun g => z ∈ g).card ≤ 1 := by
      intro z
      refine Finset.card_le_one.mpr fun g₁ hg₁ g₂ hg₂ => ?_
      obtain ⟨h1M, hz1⟩ := Finset.mem_filter.mp hg₁
      obtain ⟨h2M, hz2⟩ := Finset.mem_filter.mp hg₂
      obtain ⟨e₁, _, h1'⟩ := Finset.mem_biUnion.mp h1M
      obtain ⟨k₁, _, h1''⟩ := Finset.mem_biUnion.mp h1'
      obtain ⟨e₂, _, h2'⟩ := Finset.mem_biUnion.mp h2M
      obtain ⟨k₂, _, h2''⟩ := Finset.mem_biUnion.mp h2'
      cases z with
      | inl p =>
        rcases p with ⟨v, i⟩
        dsimp only [Mcell] at h1'' h2''
        split_ifs at h1'' with hk1 <;> split_ifs at h2'' with hk2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1'' h2''
          have hex1 : ∃ s₁ : Bool, ∃ hs₁ : edgeEnd e₁ s₁ = v,
              ι v ⟨e₁, ⟨s₁, hs₁⟩, ⟨k₁.1, hk1⟩⟩ = i ∧
              g₁ = s(Sum.inl ⟨v, i⟩, Sum.inr ⟨e₁, s₁, k₁⟩) := by
            rcases h1'' with rfl | rfl
            · rcases Sym2.mem_iff.mp hz1 with h | h
              · have hs := Sigma.mk.inj (Sum.inl.inj h)
                have hv : edgeEnd e₁ false = v := hs.1.symm; subst hv
                exact ⟨false, rfl, (eq_of_heq hs.2).symm, by rw [(eq_of_heq hs.2).symm]⟩
              · cases h
            · rcases Sym2.mem_iff.mp hz1 with h | h
              · have hs := Sigma.mk.inj (Sum.inl.inj h)
                have hv : edgeEnd e₁ true = v := hs.1.symm; subst hv
                exact ⟨true, rfl, (eq_of_heq hs.2).symm, by rw [(eq_of_heq hs.2).symm]⟩
              · cases h
          have hex2 : ∃ s₂ : Bool, ∃ hs₂ : edgeEnd e₂ s₂ = v,
              ι v ⟨e₂, ⟨s₂, hs₂⟩, ⟨k₂.1, hk2⟩⟩ = i ∧
              g₂ = s(Sum.inl ⟨v, i⟩, Sum.inr ⟨e₂, s₂, k₂⟩) := by
            rcases h2'' with rfl | rfl
            · rcases Sym2.mem_iff.mp hz2 with h | h
              · have hs := Sigma.mk.inj (Sum.inl.inj h)
                have hv : edgeEnd e₂ false = v := hs.1.symm; subst hv
                exact ⟨false, rfl, (eq_of_heq hs.2).symm, by rw [(eq_of_heq hs.2).symm]⟩
              · cases h
            · rcases Sym2.mem_iff.mp hz2 with h | h
              · have hs := Sigma.mk.inj (Sum.inl.inj h)
                have hv : edgeEnd e₂ true = v := hs.1.symm; subst hv
                exact ⟨true, rfl, (eq_of_heq hs.2).symm, by rw [(eq_of_heq hs.2).symm]⟩
              · cases h
          obtain ⟨s₁, hs₁, hi1, rfl⟩ := hex1
          obtain ⟨s₂, hs₂, hi2, rfl⟩ := hex2
          have hu_eq := hι_inj v (hi1.trans hi2.symm)
          have he_eq : e₁ = e₂ := congrArg Sigma.fst hu_eq
          subst he_eq
          have hpair_eq := eq_of_heq (Sigma.mk.inj hu_eq).2
          have hs_eq : s₁ = s₂ := congrArg (fun p => p.1.1) hpair_eq
          have hk_eq : k₁ = k₂ := Fin.ext (congrArg (fun p => p.2.1) hpair_eq)
          subst hs_eq hk_eq; rfl
        · simp only [Finset.mem_singleton] at h2''; subst h2''; simp at hz2
        · simp only [Finset.mem_singleton] at h1''; subst h1''; simp at hz1
        · simp only [Finset.mem_singleton] at h1''; subst h1''; simp at hz1
      | inr q =>
        rcases q with ⟨e, s, k⟩
        have hmem_cell : ∀ (e' : {e : Sym2 W // e ∈ G.edgeFinset}) (k' : Fin (u e'.1))
            {g : Sym2 (TutteVert G b u)}, g ∈ Mcell e' k' →
            Sum.inr ⟨e, s, k⟩ ∈ g → e' = e ∧ k'.1 = k.1 := by
          intro e' k' g hg hzg
          dsimp only [Mcell] at hg
          split_ifs at hg with hk
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hg
            rcases hg with rfl | rfl
            · rcases Sym2.mem_iff.mp hzg with h | h
              · cases h
              · have heq := Sum.inr.inj h
                have he : e = e' := congrArg Sigma.fst heq; subst he
                exact ⟨rfl, (congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2).symm⟩
            · rcases Sym2.mem_iff.mp hzg with h | h
              · cases h
              · have heq := Sum.inr.inj h
                have he : e = e' := congrArg Sigma.fst heq; subst he
                exact ⟨rfl, (congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2).symm⟩
          · simp only [Finset.mem_singleton] at hg; subst hg
            rcases Sym2.mem_iff.mp hzg with h | h <;>
              (have heq := Sum.inr.inj h
               have he : e = e' := congrArg Sigma.fst heq; subst he
               exact ⟨rfl, (congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2).symm⟩)
        obtain ⟨he1, hk1e⟩ := hmem_cell e₁ k₁ h1'' hz1
        obtain ⟨he2, hk2e⟩ := hmem_cell e₂ k₂ h2'' hz2
        subst he1 he2
        have hke : k₁ = k₂ := Fin.ext (hk1e.trans hk2e.symm)
        subst hke
        dsimp only [Mcell] at h1'' h2''
        split_ifs at h1'' h2'' with hk
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1'' h2''
          rcases h1'' with rfl | rfl <;> rcases h2'' with rfl | rfl
          · rfl
          · exfalso; rcases Sym2.mem_iff.mp hz1 with h | h; cases h
            rcases Sym2.mem_iff.mp hz2 with h' | h'; cases h'
            have hs1 := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)).1
            have hs2 := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h')).2)).1
            rw [hs1] at hs2; cases hs2
          · exfalso; rcases Sym2.mem_iff.mp hz1 with h | h; cases h
            rcases Sym2.mem_iff.mp hz2 with h' | h'; cases h'
            have hs1 := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)).1
            have hs2 := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h')).2)).1
            rw [hs1] at hs2; cases hs2
          · rfl
        · simp only [Finset.mem_singleton] at h1'' h2''; rw [h1'', h2'']
    have hM_card : M.card = ∑ e ∈ G.edgeFinset, (u e + f e) := by
      have htag : ∀ (e : {e : Sym2 W // e ∈ G.edgeFinset}) (k : Fin (u e.1))
          (g : Sym2 (TutteVert G b u)), g ∈ Mcell e k →
          (∃ q, Sum.inr q ∈ g) ∧ (∀ q, Sum.inr q ∈ g → q.1 = e ∧ q.2.2.1 = k.1) := by
        intro e k g hg
        dsimp only [Mcell] at hg
        split_ifs at hg with hk
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl
          · refine ⟨⟨⟨e, false, k⟩, Sym2.mem_mk_right _ _⟩, fun q hq => ?_⟩
            rcases Sym2.mem_iff.mp hq with h | h
            · cases h
            · have heq := Sum.inr.inj h
              rcases q with ⟨qe, qs, qk⟩
              have he : qe = e := congrArg Sigma.fst heq; subst qe
              exact ⟨rfl, congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2⟩
          · refine ⟨⟨⟨e, true, k⟩, Sym2.mem_mk_right _ _⟩, fun q hq => ?_⟩
            rcases Sym2.mem_iff.mp hq with h | h
            · cases h
            · have heq := Sum.inr.inj h
              rcases q with ⟨qe, qs, qk⟩
              have he : qe = e := congrArg Sigma.fst heq; subst qe
              exact ⟨rfl, congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2⟩
        · simp only [Finset.mem_singleton] at hg; subst hg
          refine ⟨⟨⟨e, false, k⟩, Sym2.mem_mk_left _ _⟩, fun q hq => ?_⟩
          rcases Sym2.mem_iff.mp hq with h | h <;>
            (have heq := Sum.inr.inj h
             rcases q with ⟨qe, qs, qk⟩
             have he : qe = e := congrArg Sigma.fst heq; subst qe
             exact ⟨rfl, congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2⟩)
      have hdisj_e : ((G.edgeFinset.attach : Finset {e : Sym2 W // e ∈ G.edgeFinset}) :
          Set {e : Sym2 W // e ∈ G.edgeFinset}).PairwiseDisjoint
          (fun e => (Finset.univ : Finset (Fin (u e.1))).biUnion (Mcell e)) := by
        intro e₁ _ e₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro g h1 h2
        obtain ⟨k₁, _, h1'⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨k₂, _, h2'⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨⟨q, hq⟩, hall1⟩ := htag e₁ k₁ g h1'
        have hall2 := (htag e₂ k₂ g h2').2 q hq
        exact hne ((hall1 q hq).1.symm.trans hall2.1)
      rw [Finset.card_biUnion hdisj_e, ← Finset.sum_attach G.edgeFinset (fun e => u e + f e)]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hdisj_k : ((Finset.univ : Finset (Fin (u e.1))) : Set (Fin (u e.1))).PairwiseDisjoint (Mcell e) := by
        intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro g h1 h2
        obtain ⟨⟨q, hq⟩, hall1⟩ := htag e k₁ g h1
        have hall2 := (htag e k₂ g h2).2 q hq
        exact hne (Fin.ext ((hall1 q hq).2.symm.trans hall2.2))
      rw [Finset.card_biUnion hdisj_k]
      calc ∑ k : Fin (u e.1), (Mcell e k).card
          = ∑ k : Fin (u e.1), (1 + if k.1 < f e.1 then 1 else 0) :=
            Finset.sum_congr rfl fun k _ => by
              dsimp only [Mcell]
              split_ifs with hk
              · rw [Finset.card_pair (by
                  intro heq
                  rcases Sym2.eq_iff.mp heq with ⟨_, hr⟩ | ⟨hr, _⟩
                  · exact absurd (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hr)).2)).1 (by decide)
                  · cases hr)]
              · simp
        _ = u e.1 + f e.1 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one, ← Finset.card_filter]
            have hle := hf.2.1 e.1 e.2
            have hc : (Finset.univ.filter fun k : Fin (u e.1) => k.1 < f e.1).card = f e.1 := by
              calc _ = (Finset.range (f e.1)).card := Finset.card_bij (fun k _ => k.1)
                    (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
                    (fun k₁ _ k₂ _ h => Fin.ext h)
                    (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hle⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
                _ = f e.1 := Finset.card_range _
            omega
    have hle := IsMatching.card_le_matchingNumber (⟨hM_sub, hM_deg⟩ : IsMatching H M)
    rw [hM_card, Finset.sum_add_distrib] at hle
    omega
  -- Choose a Tutte–Berge barrier `U₀` maximizing `oddComponents (H - U) - |U|` and minimizing `|U|`.
  obtain ⟨Uinit, hTB⟩ := tutte_berge_formula H
  have hdef_max : ∀ U : Finset (TutteVert G b u),
      (oddComponents (deleteVerts H U) : ℤ) - (U.card : ℤ) ≤
      (Fintype.card (TutteVert G b u) : ℤ) - 2 * (matchingNumber H : ℤ) := by
    intro U
    obtain ⟨M₀, hM₀, hM₀c⟩ := exists_isMaxMatching H
    have hw := tutte_berge_weak H M₀ U hM₀
    rw [hM₀c] at hw; omega
  let OPT : Finset (Finset (TutteVert G b u)) := Finset.univ.filter fun U =>
    (oddComponents (deleteVerts H U) : ℤ) - (U.card : ℤ) =
    (Fintype.card (TutteVert G b u) : ℤ) - 2 * (matchingNumber H : ℤ)
  have hOPT_ne : OPT.Nonempty := ⟨Uinit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  obtain ⟨U, hU_opt, hU_min⟩ := Finset.exists_min_image OPT Finset.card hOPT_ne
  have hU_eq : (oddComponents (deleteVerts H U) : ℤ) - (U.card : ℤ) =
      (Fintype.card (TutteVert G b u) : ℤ) - 2 * (matchingNumber H : ℤ) :=
    (Finset.mem_filter.mp hU_opt).2
  -- General 1-vertex removal lemma: if `x ∈ U` has neighbors in `deleteVerts H U` belonging to
  -- at most 2 connected components, then `x ∉ U` (contradicts minimality of `U.card`!).
  have herase_contra : ∀ x ∈ U,
      (∃ Cset : Finset (deleteVerts H U).ConnectedComponent, Cset.card ≤ 2 ∧
        ∀ y : {z : TutteVert G b u // z ∉ U}, H.Adj x y.1 →
          (deleteVerts H U).connectedComponentMk y ∈ Cset) → False := by
    intro x hx ⟨Cset, hCcard, hCnb⟩
    let H₀ := deleteVerts H U
    let H₁ := deleteVerts H (U.erase x)
    let x₁ : {z : TutteVert G b u // z ∉ U.erase x} := ⟨x, Finset.notMem_erase x U⟩
    let ι : H₀ →g H₁ := ⟨fun y => ⟨y.1, fun hm => y.2 (Finset.mem_of_mem_erase hm)⟩, fun h => h⟩
    let fC : H₀.ConnectedComponent → H₁.ConnectedComponent := SimpleGraph.ConnectedComponent.map ι
    have hwalk_in : ∀ {a c : {z : TutteVert G b u // z ∉ U.erase x}}, H₁.Walk a c →
        (∀ w, H₁.Reachable a w → w ≠ x₁) →
        (ha : a.1 ∉ U) → (hc : c.1 ∉ U) → H₀.Reachable ⟨a.1, ha⟩ ⟨c.1, hc⟩ := by
      intro a c p; induction p with
      | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
      | @cons a m c ham p' ihp =>
        intro hno ha hc
        have hmne : m ≠ x₁ := hno m (SimpleGraph.Adj.reachable ham)
        have hmU : m.1 ∉ U := fun hm' => m.2 (Finset.mem_erase.mpr ⟨fun heq => hmne (Subtype.ext heq), hm'⟩)
        exact SimpleGraph.Reachable.trans
          (SimpleGraph.Adj.reachable (G := H₀) (u := ⟨a.1, ha⟩) (v := ⟨m.1, hmU⟩) ham)
          (ihp (fun w hw => hno w ((SimpleGraph.Adj.reachable ham).trans hw)) hmU hc)
    -- Components outside `Cset` map bijectively to components of `H₁` not equal to `comp(x₁)`.
    have hno_x : ∀ y : {z // z ∉ U}, H₀.connectedComponentMk y ∉ Cset → ¬ H₁.Reachable x₁ (ι y) := by
      intro y hy ⟨w⟩
      have hrev : ∀ {a c : {z // z ∉ U.erase x}}, H₁.Walk a c →
          c = x₁ → (ha_ne : a ≠ x₁) →
          ∃ z : {z // z ∉ U}, H.Adj x z.1 ∧ H₀.Reachable z
            ⟨a.1, fun hm => a.2 (Finset.mem_erase.mpr ⟨fun heq => ha_ne (Subtype.ext heq), hm⟩)⟩ := by
        intro a c p; induction p with
        | nil => intro hc ha; exact absurd hc ha
        | @cons a m c ham p' ihp =>
          intro hc ha
          by_cases hm : m = x₁
          · subst hm
            exact ⟨⟨a.1, fun hm' => a.2 (Finset.mem_erase.mpr ⟨fun heq => ha (Subtype.ext heq), hm'⟩)⟩,
              ham.symm, SimpleGraph.Reachable.refl _⟩
          · obtain ⟨z, hxz, hz⟩ := ihp hc hm
            exact ⟨z, hxz, hz.trans (SimpleGraph.Adj.reachable ham.symm)⟩
      have hyne : ι y ≠ x₁ := fun heq => y.2 ((congrArg Subtype.val heq) ▸ hx)
      obtain ⟨z, hxz, hz⟩ := hrev w.reverse rfl hyne
      exact hy ((SimpleGraph.ConnectedComponent.sound hz) ▸ hCnb z hxz)
    have hpres_size : ∀ K : H₀.ConnectedComponent, (∀ y : {z // z ∉ U}, H₀.connectedComponentMk y = K → ¬ H₁.Reachable x₁ (ι y)) →
        (compVerts H₁ (fC K)).card = (compVerts H₀ K).card := fun K hnoK => by
      exact (Finset.card_bij (s := compVerts H₀ K) (t := compVerts H₁ (fC K)) (fun y _ => ι y)
        (fun y hy => mem_compVerts.mpr (by
          change fC (H₀.connectedComponentMk y) = fC K
          rw [mem_compVerts.mp hy]))
        (fun y₁ _ y₂ _ heq => Subtype.ext (show y₁.1 = y₂.1 from congrArg (fun z : {v : TutteVert G b u // v ∉ U.erase x} => z.1) heq))
        (fun z hz => by
          obtain ⟨y₀, rfl⟩ := K.exists_rep
          have hreach : H₁.Reachable (ι y₀) z :=
            SimpleGraph.ConnectedComponent.exact (mem_compVerts.mp hz).symm
          have hzne : z ≠ x₁ := fun heq => hnoK y₀ rfl (by rw [← heq]; exact hreach.symm)
          have hzU : z.1 ∉ U := fun hm => z.2 (Finset.mem_erase.mpr ⟨fun heq => hzne (Subtype.ext heq), hm⟩)
          have hreach0 : H₀.Reachable y₀ ⟨z.1, hzU⟩ :=
            hwalk_in hreach.some (fun w hw heq => hnoK y₀ rfl (by rw [← heq]; exact hw.symm)) y₀.2 hzU
          exact ⟨⟨z.1, hzU⟩, mem_compVerts.mpr (SimpleGraph.ConnectedComponent.sound hreach0).symm, rfl⟩)).symm
    -- Let `Kx := H₁.connectedComponentMk x₁`. Every vertex of `Kx` is `x₁` or lies in some `K ∈ Cset`.
    let Kx : H₁.ConnectedComponent := H₁.connectedComponentMk x₁
    have hKx_card : (compVerts H₁ Kx).card =
        1 + ∑ K ∈ Cset.filter (fun K => fC K = Kx), (compVerts H₀ K).card := by
      have hpart : compVerts H₁ Kx = {x₁} ∪
          (Cset.filter (fun K => fC K = Kx)).biUnion fun K => (compVerts H₀ K).image ι := by
        ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
          Finset.mem_filter, Finset.mem_image, mem_compVerts]
        constructor
        · intro hz
          by_cases hzx : z = x₁
          · exact Or.inl hzx
          · right
            have hzU : z.1 ∉ U := fun hm => z.2 (Finset.mem_erase.mpr ⟨fun heq => hzx (Subtype.ext heq), hm⟩)
            let K := H₀.connectedComponentMk ⟨z.1, hzU⟩
            have hKeq : fC K = Kx := hz
            have hKC : K ∈ Cset := by
              by_contra hnot
              exact hno_x ⟨z.1, hzU⟩ hnot (SimpleGraph.ConnectedComponent.exact hKeq.symm)
            exact ⟨K, ⟨hKC, hKeq⟩, ⟨z.1, hzU⟩, rfl, rfl⟩
        · rintro (rfl | ⟨K, ⟨_, hKeq⟩, y, hy, rfl⟩)
          · rfl
          · change fC (H₀.connectedComponentMk y) = Kx; rw [hy, hKeq]
      have hdisj1 : Disjoint ({x₁} : Finset _)
          ((Cset.filter (fun K => fC K = Kx)).biUnion fun K => (compVerts H₀ K).image ι) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        rw [Finset.mem_singleton] at hz1; subst hz1
        obtain ⟨K, _, hK2⟩ := Finset.mem_biUnion.mp hz2
        obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hK2
        exact y.2 ((congrArg Subtype.val heq) ▸ hx)
      have hdisj2 : ((Cset.filter (fun K => fC K = Kx)) : Set H₀.ConnectedComponent).PairwiseDisjoint
          (fun K => (compVerts H₀ K).image ι) := fun K₁ _ K₂ _ hne => by
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro z h1 h2
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp h2
        have hyeq : y₁ = y₂ := Subtype.ext (show y₁.1 = y₂.1 from congrArg (fun z : {v : TutteVert G b u // v ∉ U.erase x} => z.1) heq.symm)
        subst hyeq
        exact hne ((mem_compVerts.mp hy₁).symm.trans (mem_compVerts.mp hy₂))
      rw [hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_singleton, Finset.card_biUnion hdisj2]
      congr 1; refine Finset.sum_congr rfl fun K _ =>
        Finset.card_image_of_injective _ (fun y₁ y₂ h => Subtype.ext (show y₁.1 = y₂.1 from congrArg (fun z : {v : TutteVert G b u // v ∉ U.erase x} => z.1) h))
    -- Every component in `Cset` has `fC K = Kx` (since `x` is adjacent to a vertex of `K` if non-empty; WLOG prune `Cset`).
    let Cact : Finset H₀.ConnectedComponent := Cset.filter fun K => fC K = Kx
    let Codd := Finset.univ.filter fun K : H₀.ConnectedComponent => Odd (compVerts H₀ K).card
    have hodd_ge : oddComponents H₀ ≤ oddComponents H₁ + 1 := by
      -- Map `Codd \ Cact` injectively into `oddComponents H₁` (avoiding `Kx`).
      let Cout := Codd \ Cact
      have hmap_in : ∀ K ∈ Cout, fC K ∈ Finset.univ.filter (fun K' : H₁.ConnectedComponent =>
          Odd (compVerts H₁ K').card) ∧ fC K ≠ Kx := by
        intro K hK
        obtain ⟨hKo, hKna⟩ := Finset.mem_sdiff.mp hK
        have hneKx : fC K ≠ Kx := by
          by_cases hKC : K ∈ Cset
          · intro heq; exact hKna (Finset.mem_filter.mpr ⟨hKC, heq⟩)
          · intro heq; obtain ⟨y₀, rfl⟩ := K.exists_rep
            exact hno_x y₀ hKC (SimpleGraph.ConnectedComponent.exact heq.symm)
        have hnoK : ∀ y : {z // z ∉ U}, H₀.connectedComponentMk y = K → ¬ H₁.Reachable x₁ (ι y) :=
          fun y hy hr => hneKx (by
            rw [← hy]
            exact (SimpleGraph.ConnectedComponent.sound hr).symm)
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hpres_size K hnoK) ▸ (Finset.mem_filter.mp hKo).2⟩, hneKx⟩
      have hmap_inj : Set.InjOn fC (Cout : Set H₀.ConnectedComponent) := by
        intro K₁ h1 K₂ h2 heq
        have hne1 : fC K₁ ≠ Kx := (hmap_in K₁ h1).2
        obtain ⟨y₁, rfl⟩ := K₁.exists_rep
        obtain ⟨y₂, rfl⟩ := K₂.exists_rep
        have hreach : H₁.Reachable (ι y₁) (ι y₂) := SimpleGraph.ConnectedComponent.exact heq
        have hreach0 : H₀.Reachable y₁ y₂ := hwalk_in hreach.some
          (fun w hw heq' => hne1 (SimpleGraph.ConnectedComponent.sound (heq' ▸ hw))) y₁.2 y₂.2
        exact SimpleGraph.ConnectedComponent.sound hreach0
      let O1 := Finset.univ.filter fun K' : H₁.ConnectedComponent => Odd (compVerts H₁ K').card
      have hCout_le : Cout.card ≤ (O1.erase Kx).card :=
        Finset.card_le_card_of_injOn fC
          (fun K hK => Finset.mem_erase.mpr ⟨(hmap_in K hK).2, (hmap_in K hK).1⟩) hmap_inj
      have hCact_card : (Codd ∩ Cact).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans
          ((Finset.card_le_card (Finset.filter_subset _ _)).trans hCcard)
      have hsplit : Cout.card + (Codd ∩ Cact).card = oddComponents H₀ := by
        dsimp only [Cout, Codd]
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
        unfold oddComponents; convert rfl
      have hKx_odd : (Codd ∩ Cact).card = 0 ∨ (Codd ∩ Cact).card = 2 →
          Odd (compVerts H₁ Kx).card := by
        intro hpar
        rw [hKx_card]
        have hcap_eq : (Codd ∩ Cact).card = (Cact.filter fun K => Odd (compVerts H₀ K).card).card := by
          congr 1; ext K
          simp only [Finset.mem_inter, Codd, Finset.mem_filter, Finset.mem_univ, true_and]
          exact and_comm
        have hsum_mod : (∑ K ∈ Cact, (compVerts H₀ K).card) % 2 =
            (Cact.filter fun K => Odd (compVerts H₀ K).card).card % 2 := by
          have : ∑ K ∈ Cact, (compVerts H₀ K).card % 2 =
              ∑ K ∈ Cact, if Odd (compVerts H₀ K).card then 1 else 0 :=
            Finset.sum_congr rfl fun K _ => by
              by_cases ho : Odd (compVerts H₀ K).card
              · rw [ite_eq_left ho, Nat.odd_iff.mp ho]
              · rw [ite_eq_right ho, Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)]
          rw [Finset.sum_nat_mod, this, ← Finset.card_filter]
        rw [Nat.odd_iff, Nat.add_mod, hsum_mod, ← hcap_eq]
        rcases hpar with h0 | h2
        · rw [h0]
        · rw [h2]
      have hO1_card : O1.card = oddComponents H₁ := by unfold oddComponents; convert rfl
      have hodd_le' : oddComponents H₀ ≤ oddComponents H₁ + 1 := by
        by_cases h2 : (Codd ∩ Cact).card = 2
        · have hKxO : Kx ∈ O1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKx_odd (Or.inr h2)⟩
          have hO1_eq : (O1.erase Kx).card + 1 = oddComponents H₁ := by
            rw [Finset.card_erase_of_mem hKxO, hO1_card]; have := Finset.card_pos.mpr ⟨Kx, hKxO⟩; omega
          omega
        · by_cases h0 : (Codd ∩ Cact).card = 0
          · have hKxO : Kx ∈ O1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKx_odd (Or.inl h0)⟩
            have hO1_eq : (O1.erase Kx).card + 1 = oddComponents H₁ := by
              rw [Finset.card_erase_of_mem hKxO, hO1_card]; have := Finset.card_pos.mpr ⟨Kx, hKxO⟩; omega
            omega
          · have h1 : (Codd ∩ Cact).card = 1 := by omega
            have hle : (O1.erase Kx).card ≤ oddComponents H₁ :=
              hO1_card ▸ Finset.card_le_card (Finset.erase_subset _ _)
            omega
      exact hodd_le'
    have hcard_er : (U.erase x).card + 1 = U.card := by
      rw [Finset.card_erase_of_mem hx]; have := Finset.card_pos.mpr ⟨x, hx⟩; omega
    have hdef_er := hdef_max (U.erase x)
    have hodd_ge' : oddComponents (deleteVerts H U) ≤ oddComponents (deleteVerts H (U.erase x)) + 1 := hodd_ge
    have hopt_er : U.erase x ∈ OPT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hmin_le := hU_min (U.erase x) hopt_er
    omega
  -- Property 1: For every `v : W`, either ALL copies of `v` lie in `U`, or NONE lie in `U`.
  have hS_all_or_none : ∀ v : W, (∀ i : Fin (b v), Sum.inl ⟨v, i⟩ ∈ U) ∨ (∀ i : Fin (b v), Sum.inl ⟨v, i⟩ ∉ U) := by
    intro v
    by_contra hmix
    push Not at hmix
    obtain ⟨⟨i₂, hi₂⟩, ⟨i₁, hi₁⟩⟩ := hmix
    -- `v_i1 ∈ U` and `v_i2 ∉ U` have identical neighborhoods!
    let K := (deleteVerts H U).connectedComponentMk ⟨Sum.inl ⟨v, i₂⟩, hi₂⟩
    refine herase_contra (Sum.inl ⟨v, i₁⟩) hi₁ ⟨{K}, by simp, fun ⟨yv, hy⟩ hadj => ?_⟩
    have hadj2 : (deleteVerts H U).Adj ⟨Sum.inl ⟨v, i₂⟩, hi₂⟩ ⟨yv, hy⟩ := by
      cases yv with
      | inl _ => exact False.elim hadj
      | inr _ => exact hadj
    simp only [Finset.mem_singleton]
    exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj2)).symm
  let S : Finset W := Finset.univ.filter fun v => ∀ i : Fin (b v), Sum.inl ⟨v, i⟩ ∈ U
  let Tpred (v : W) : Prop := v ∉ S ∧
    ∀ (e : {e : Sym2 W // e ∈ G.edgeFinset}) (s : Bool) (k : Fin (u e.1)),
      edgeEnd e s = v → Sum.inr ⟨e, s, k⟩ ∈ U
  let T : Finset W := Finset.univ.filter Tpred
  have hmemT : ∀ v : W, v ∈ T ↔ Tpred v := fun v => by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have hST_disj : Disjoint S T := Finset.disjoint_left.mpr fun v hvS hvT => ((hmemT v).mp hvT).1 hvS
  have hinl_iff : ∀ (v : W) (i : Fin (b v)), Sum.inl ⟨v, i⟩ ∈ U ↔ v ∈ S := fun v i => by
    constructor
    · intro h; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (hS_all_or_none v).resolve_right (fun hall => hall i h)
    · intro h; exact (Finset.mem_filter.mp h).2 i
  -- Property 2: `Sum.inr ⟨e, s, k⟩ ∈ U ↔ edgeEnd e s ∈ T`!
  have hinr_iff : ∀ (e : {e : Sym2 W // e ∈ G.edgeFinset}) (s : Bool) (k : Fin (u e.1)),
      Sum.inr ⟨e, s, k⟩ ∈ U ↔ edgeEnd e s ∈ T := by
    intro e s k
    constructor
    · intro h
      let v := edgeEnd e s
      have hvnS : v ∉ S := by
        intro hvS
        -- `g = inr ⟨e, s, k⟩` has at most 1 neighbor outside `U` (`inr ⟨e, !s, k⟩`).
        let g' : TutteVert G b u := Sum.inr ⟨e, !s, k⟩
        by_cases hg' : g' ∈ U
        · refine herase_contra _ h ⟨∅, by simp, fun ⟨yv, hy⟩ hadj => ?_⟩
          cases yv with
          | inl p =>
            have hpv : v = p.1 := hadj
            exact False.elim (hy ((hinl_iff p.1 p.2).mpr (hpv ▸ hvS)))
          | inr q =>
            rcases q with ⟨e', s', k'⟩; obtain ⟨he, hk, hs⟩ := hadj
            subst he
            have hk' : k' = k := Fin.ext hk.symm
            have hs' : s' = !s := by cases s <;> cases s' <;> first | rfl | exact absurd rfl hs
            subst hk' hs'; exact False.elim (hy hg')
        · refine herase_contra _ h ⟨{(deleteVerts H U).connectedComponentMk ⟨g', hg'⟩}, by simp, fun ⟨yv, hy⟩ hadj => ?_⟩
          simp only [Finset.mem_singleton]
          cases yv with
          | inl p =>
            have hpv : v = p.1 := hadj
            exact False.elim (hy ((hinl_iff p.1 p.2).mpr (hpv ▸ hvS)))
          | inr q =>
            rcases q with ⟨e', s', k'⟩; obtain ⟨he, hk, hs⟩ := hadj
            subst he
            have hk' : k' = k := Fin.ext hk.symm
            have hs' : s' = !s := by cases s <;> cases s' <;> first | rfl | exact absurd rfl hs
            subst hk' hs'; rfl
      refine (hmemT v).mpr ⟨hvnS, ?_⟩
      -- If `v` had ANY surviving gadget neighbor `h0 ∉ U`, all copies of `v` would share a single
      -- component `K₁`, so `inr ⟨e, s, k⟩` would touch at most 2 components (`K₁` and `comp(g')`), contradiction!
      by_contra hnot_all
      push Not at hnot_all
      obtain ⟨e₀, s₀, k₀, h0end, h0surv⟩ := hnot_all
      let h0 : {z : TutteVert G b u // z ∉ U} := ⟨Sum.inr ⟨e₀, s₀, k₀⟩, h0surv⟩
      let K₁ := (deleteVerts H U).connectedComponentMk h0
      have hall_v_K1 : ∀ (i : Fin (b v)) (hi : Sum.inl ⟨v, i⟩ ∉ U),
          (deleteVerts H U).connectedComponentMk ⟨Sum.inl ⟨v, i⟩, hi⟩ = K₁ := fun i hi =>
        SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (G := deleteVerts H U)
          (show H.Adj (Sum.inl ⟨v, i⟩) (Sum.inr ⟨e₀, s₀, k₀⟩) from h0end))
      let g' : TutteVert G b u := Sum.inr ⟨e, !s, k⟩
      by_cases hg' : g' ∈ U
      · refine herase_contra _ h ⟨{K₁}, by simp, fun ⟨yv, hy⟩ hadj => ?_⟩
        simp only [Finset.mem_singleton]
        cases yv with
        | inl p =>
          have hpv : p.1 = v := (show edgeEnd e s = p.1 from hadj).symm
          rcases p with ⟨pv, pi⟩; dsimp only at hpv; subst hpv
          exact hall_v_K1 pi hy
        | inr q =>
          rcases q with ⟨e', s', k'⟩; obtain ⟨he, hk, hs⟩ := hadj
          subst he; have hk' : k' = k := Fin.ext hk.symm
          have hs' : s' = !s := by cases s <;> cases s' <;> first | rfl | exact absurd rfl hs
          subst hk' hs'; exact False.elim (hy hg')
      · let K₂ := (deleteVerts H U).connectedComponentMk ⟨g', hg'⟩
        refine herase_contra _ h ⟨{K₁, K₂}, Finset.card_le_two, fun ⟨yv, hy⟩ hadj => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases yv with
        | inl p =>
          left; have hpv : p.1 = v := (show edgeEnd e s = p.1 from hadj).symm
          rcases p with ⟨pv, pi⟩; dsimp only at hpv; subst hpv
          exact hall_v_K1 pi hy
        | inr q =>
          right; rcases q with ⟨e', s', k'⟩; obtain ⟨he, hk, hs⟩ := hadj
          subst he; have hk' : k' = k := Fin.ext hk.symm
          have hs' : s' = !s := by cases s <;> cases s' <;> first | rfl | exact absurd rfl hs
          subst hk' hs'; rfl
    · intro hT; exact ((hmemT (edgeEnd e s)).mp hT).2 e s k rfl
  -- Exact count of `U.card`.
  have hU_card : U.card = (∑ v ∈ S, b v) + (∑ v ∈ T, ∑ e ∈ incidentEdges G v, u e) := by
    let US : Finset (TutteVert G b u) := U.filter fun z => match z with | Sum.inl _ => True | Sum.inr _ => False
    let UT : Finset (TutteVert G b u) := U.filter fun z => match z with | Sum.inl _ => False | Sum.inr _ => True
    have hUS_disj : Disjoint US UT := Finset.disjoint_left.mpr fun z h1 h2 => by
      cases z <;> simp [US, UT] at h1 h2
    have hU_eq_u : US ∪ UT = U := by
      ext z; cases z <;> simp [US, UT]
    have hUS_card : US.card = ∑ v ∈ S, b v := by
      have hsig : (S.sigma fun v => (Finset.univ : Finset (Fin (b v)))).card = ∑ v ∈ S, b v := by simp [Finset.card_sigma]
      rw [← hsig]
      refine Finset.card_bij
        (fun z hz => match z with
          | Sum.inl p => p
          | Sum.inr _ => ⟨Classical.choice (by
              have := (Finset.mem_filter.mp hz).2; simp at this),
              ⟨0, hb_pos _⟩⟩)
        (fun z hz => by
          cases z with
          | inl p => exact Finset.mem_sigma.mpr ⟨(hinl_iff p.1 p.2).mp (Finset.mem_filter.mp hz).1, Finset.mem_univ _⟩
          | inr _ => simp [US] at hz)
        (fun z₁ hz₁ z₂ hz₂ heq => by
          cases z₁ <;> cases z₂ <;> simp only [US, Finset.mem_filter, and_false] at hz₁ hz₂
          exact congrArg Sum.inl heq)
        (fun p hp => ⟨Sum.inl p,
          Finset.mem_filter.mpr ⟨(hinl_iff p.1 p.2).mpr (Finset.mem_sigma.mp hp).1, trivial⟩, rfl⟩)
    have hUT_card : UT.card = ∑ v ∈ T, ∑ e ∈ incidentEdges G v, u e := by
      let Tot := T.sigma fun v => (incidentEdges G v).sigma fun e => (Finset.univ : Finset (Fin (u e)))
      have hTot_card : Tot.card = ∑ v ∈ T, ∑ e ∈ incidentEdges G v, u e := by
        simp [Tot, Finset.card_sigma]
      rw [← hTot_card]
      symm
      refine Finset.card_bij
        (fun p hp =>
          let hpI := (Finset.mem_sigma.mp (Finset.mem_sigma.mp hp).2).1
          let e' : {e : Sym2 W // e ∈ G.edgeFinset} := ⟨p.2.1, (mem_incidentEdges.mp hpI).1⟩
          let s : Bool := (mem_edge_iff_exists_side e' p.1).mp (mem_incidentEdges.mp hpI).2 |>.choose
          (Sum.inr ⟨e', s, p.2.2⟩ : TutteVert G b u))
        (fun p hp => by
          obtain ⟨hpT, hp2⟩ := Finset.mem_sigma.mp hp
          obtain ⟨hpI, _⟩ := Finset.mem_sigma.mp hp2
          let e' : {e : Sym2 W // e ∈ G.edgeFinset} := ⟨p.2.1, (mem_incidentEdges.mp hpI).1⟩
          have hs_spec : edgeEnd e' _ = p.1 :=
            ((mem_edge_iff_exists_side e' p.1).mp (mem_incidentEdges.mp hpI).2).choose_spec
          exact Finset.mem_filter.mpr ⟨(hinr_iff _ _ _).mpr (hs_spec.symm ▸ hpT), trivial⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          obtain ⟨_, h12⟩ := Finset.mem_sigma.mp hp₁; obtain ⟨h1I, _⟩ := Finset.mem_sigma.mp h12
          obtain ⟨_, h22⟩ := Finset.mem_sigma.mp hp₂; obtain ⟨h2I, _⟩ := Finset.mem_sigma.mp h22
          have hq := Sum.inr.inj heq
          have he : p₁.2.1 = p₂.2.1 := congrArg (fun x => x.1.1) hq
          have hs1 := ((mem_edge_iff_exists_side ⟨p₁.2.1, (mem_incidentEdges.mp h1I).1⟩ p₁.1).mp (mem_incidentEdges.mp h1I).2).choose_spec
          have hs2 := ((mem_edge_iff_exists_side ⟨p₂.2.1, (mem_incidentEdges.mp h2I).1⟩ p₂.1).mp (mem_incidentEdges.mp h2I).2).choose_spec
          rcases p₁ with ⟨v₁, e₁, k₁⟩; rcases p₂ with ⟨v₂, e₂, k₂⟩
          dsimp only at he hq hs1 hs2; subst he
          have hpair := Prod.mk.inj (eq_of_heq (Sigma.mk.inj hq).2)
          have hv : v₁ = v₂ := by rw [← hs1, ← hs2, hpair.1]
          subst hv
          have hk : k₁ = k₂ := hpair.2
          subst hk; rfl)
        (fun z hz => by
          cases z with
          | inl _ => simp only [UT, Finset.mem_filter, and_false] at hz
          | inr q =>
            rcases q with ⟨e', s, k⟩
            have hvT : edgeEnd e' s ∈ T := (hinr_iff e' s k).mp (Finset.mem_filter.mp hz).1
            have hinc : e'.1 ∈ incidentEdges G (edgeEnd e' s) :=
              mem_incidentEdges.mpr ⟨e'.2, (mem_edge_iff_exists_side e' _).mpr ⟨s, rfl⟩⟩
            refine ⟨⟨edgeEnd e' s, e'.1, k⟩,
              Finset.mem_sigma.mpr ⟨hvT, Finset.mem_sigma.mpr ⟨hinc, Finset.mem_univ _⟩⟩, ?_⟩
            have hs_eq : ((mem_edge_iff_exists_side e' (edgeEnd e' s)).mp
                ((mem_edge_iff_exists_side e' _).mpr ⟨s, rfl⟩)).choose = s :=
              edgeEnd_unique_side e' (((mem_edge_iff_exists_side e' (edgeEnd e' s)).mp
                ((mem_edge_iff_exists_side e' _).mpr ⟨s, rfl⟩)).choose_spec)
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext hs_eq rfl))))
    rw [← hU_eq_u, Finset.card_union_of_disjoint hUS_disj, hUS_card, hUT_card]
  -- Exact count of `oddComponents (deleteVerts H U)`.
  let H₀ := deleteVerts H U
  let G₀ := deleteVerts G (S ∪ T)
  have hodd_count : oddComponents H₀ =
      (∑ v ∈ T, b v) + (∑ e ∈ betweenEdges G S T, u e) +
      (Finset.univ.filter fun K : G₀.ConnectedComponent =>
        let UK := (compVerts G₀ K).image Subtype.val
        Odd (∑ v ∈ UK, b v + ∑ e ∈ betweenEdges G UK T, u e)).card := by
    let O_T := Finset.univ.filter fun K : H₀.ConnectedComponent =>
      ∃ (v : W) (_ : v ∈ T) (i : Fin (b v)) (hi : Sum.inl ⟨v, i⟩ ∉ U), K = H₀.connectedComponentMk ⟨Sum.inl ⟨v, i⟩, hi⟩
    let O_ST := Finset.univ.filter fun K : H₀.ConnectedComponent =>
      ∃ (e : {e : Sym2 W // e ∈ G.edgeFinset}) (s : Bool) (k : Fin (u e.1))
        (_ : edgeEnd e s ∈ S) (_ : edgeEnd e (!s) ∈ T) (hi : Sum.inr ⟨e, s, k⟩ ∉ U),
        K = H₀.connectedComponentMk ⟨Sum.inr ⟨e, s, k⟩, hi⟩
    let O_G := Finset.univ.filter fun K : H₀.ConnectedComponent =>
      ∃ (v : W) (hv : v ∉ S ∪ T) (i : Fin (b v)) (hi : Sum.inl ⟨v, i⟩ ∉ U),
        K = H₀.connectedComponentMk ⟨Sum.inl ⟨v, i⟩, hi⟩ ∧ Odd (compVerts H₀ K).card
    have hOT_iso : ∀ (v : W) (hvT : v ∈ T) (i : Fin (b v)) (hi : Sum.inl ⟨v, i⟩ ∉ U) (w : {x // x ∉ U}),
        H₀.Reachable ⟨Sum.inl ⟨v, i⟩, hi⟩ w → w = ⟨Sum.inl ⟨v, i⟩, hi⟩ := by
      intro v hvT i hi w hr
      obtain ⟨pw⟩ := hr
      cases pw with
      | nil => rfl
      | @cons _ m _ ham _ =>
        cases hm : m.1 with
        | inl _ => change H.Adj (Sum.inl ⟨v, i⟩) m.1 at ham; rw [hm] at ham; exact False.elim ham
        | inr q =>
          rcases q with ⟨e, s, k⟩
          have hadj_eq : edgeEnd e s = v := by change H.Adj (Sum.inl ⟨v, i⟩) m.1 at ham; rw [hm] at ham; exact ham
          exact False.elim (m.2 (hm ▸ (hinr_iff e s k).mpr (hadj_eq ▸ hvT)))
    have hOST_iso : ∀ (e : {e : Sym2 W // e ∈ G.edgeFinset}) (s : Bool) (k : Fin (u e.1))
        (hS : edgeEnd e s ∈ S) (hT : edgeEnd e (!s) ∈ T) (hi : Sum.inr ⟨e, s, k⟩ ∉ U) (w : {x // x ∉ U}),
        H₀.Reachable ⟨Sum.inr ⟨e, s, k⟩, hi⟩ w → w = ⟨Sum.inr ⟨e, s, k⟩, hi⟩ := by
      intro e s k hS hT hi w hr
      obtain ⟨pw⟩ := hr
      cases pw with
      | nil => rfl
      | @cons _ m _ ham _ =>
        cases hm : m.1 with
        | inl p =>
          have hadj_eq : edgeEnd e s = p.1 := by change H.Adj (Sum.inr ⟨e, s, k⟩) m.1 at ham; rw [hm] at ham; exact ham
          exact False.elim (m.2 (hm ▸ (hinl_iff p.1 p.2).mpr (hadj_eq ▸ hS)))
        | inr q =>
          rcases q with ⟨e', s', k'⟩
          have hrel : e = e' ∧ k.1 = k'.1 ∧ s ≠ s' := by
            change H.Adj (Sum.inr ⟨e, s, k⟩) m.1 at ham; rw [hm] at ham; exact ham
          obtain ⟨he, hk, hs⟩ := hrel; subst he
          have hk' : k' = k := Fin.ext hk.symm
          have hs' : s' = !s := by cases s <;> cases s' <;> first | rfl | exact absurd rfl hs
          rw [hk', hs'] at hm
          exact False.elim (m.2 (hm ▸ (hinr_iff e (!s) k).mpr hT))
    -- Singleton size of `O_T` and `O_ST` components, and exact parity of `O_G` components.
    have hOT_odd : ∀ K ∈ O_T, Odd (compVerts H₀ K).card := by
      intro K hK
      obtain ⟨v, hvT, i, hi, rfl⟩ := (Finset.mem_filter.mp hK).2
      have hset : compVerts H₀ (H₀.connectedComponentMk ⟨Sum.inl ⟨v, i⟩, hi⟩) = {⟨Sum.inl ⟨v, i⟩, hi⟩} := by
        ext z; rw [mem_compVerts, Finset.mem_singleton]
        exact ⟨fun hz => hOT_iso v hvT i hi z (SimpleGraph.ConnectedComponent.exact hz).symm, fun h => h ▸ rfl⟩
      rw [hset, Finset.card_singleton]; exact odd_one
    have hOST_odd : ∀ K ∈ O_ST, Odd (compVerts H₀ K).card := by
      intro K hK
      obtain ⟨e, s, k, hS, hT, hi, rfl⟩ := (Finset.mem_filter.mp hK).2
      have hset : compVerts H₀ (H₀.connectedComponentMk ⟨Sum.inr ⟨e, s, k⟩, hi⟩) = {⟨Sum.inr ⟨e, s, k⟩, hi⟩} := by
        ext z; rw [mem_compVerts, Finset.mem_singleton]
        exact ⟨fun hz => hOST_iso e s k hS hT hi z (SimpleGraph.ConnectedComponent.exact hz).symm, fun h => h ▸ rfl⟩
      rw [hset, Finset.card_singleton]; exact odd_one
    -- Every odd component of `H₀` lies in `O_T`, `O_ST`, or `O_G` (mutually disjoint).
    have hcover : (Finset.univ.filter fun K : H₀.ConnectedComponent => Odd (compVerts H₀ K).card) =
        O_T ∪ O_ST ∪ O_G := by
      ext K; simp only [O_T, O_ST, O_G, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hoddK
        obtain ⟨z, rfl⟩ := K.exists_rep
        cases hz : z.1 with
        | inl p =>
          have hpnS : p.1 ∉ S := fun h => z.2 (hz ▸ (hinl_iff p.1 p.2).mpr h)
          by_cases hpT : p.1 ∈ T
          · left; left; exact ⟨p.1, hpT, p.2, hz ▸ z.2, by congr 1; exact Subtype.ext hz⟩
          · right; exact ⟨p.1, by simp [hpnS, hpT], p.2, hz ▸ z.2, by congr 1; exact Subtype.ext hz, hoddK⟩
        | inr q =>
          rcases q with ⟨e, s, k⟩
          have h1nT : edgeEnd e s ∉ T := fun h => z.2 (hz ▸ (hinr_iff e s k).mpr h)
          by_cases h1S : edgeEnd e s ∈ S
          · by_cases h2S : edgeEnd e (!s) ∈ S
            · exfalso
              have hnotU2 : Sum.inr ⟨e, !s, k⟩ ∉ U := fun hm =>
                ((hmemT _).mp ((hinr_iff e (!s) k).mp hm)).1 h2S
              have hset : compVerts H₀ (H₀.connectedComponentMk z) =
                  {z, ⟨Sum.inr ⟨e, !s, k⟩, hnotU2⟩} := by
                ext w; rw [mem_compVerts]; simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro hw
                  have hinv : ∀ {a c : {x // x ∉ U}}, H₀.Walk a c →
                      (a.1 = Sum.inr ⟨e, s, k⟩ ∨ a.1 = Sum.inr ⟨e, !s, k⟩) →
                      (c.1 = Sum.inr ⟨e, s, k⟩ ∨ c.1 = Sum.inr ⟨e, !s, k⟩) := by
                    intro a c r; induction r with
                    | nil => exact id
                    | @cons a m c ham _ ihr =>
                      intro ha; apply ihr
                      change H.Adj a.1 m.1 at ham
                      rcases ha with ha | ha <;> cases hm : m.1 with
                      | inl p =>
                        rw [ha, hm] at ham
                        exact False.elim (m.2 (hm ▸ (hinl_iff p.1 p.2).mpr (ham ▸ (by first | exact h1S | exact h2S))))
                      | inr q' =>
                        rw [ha, hm] at ham; rcases q' with ⟨e', s', k'⟩; obtain ⟨he, hk, hs⟩ := ham; subst he
                        have hk' : k' = k := Fin.ext hk.symm; subst hk'
                        cases s <;> cases s' <;> first | (exact Or.inl rfl) | (exact Or.inr rfl)
                  rcases hinv (SimpleGraph.ConnectedComponent.exact hw).symm.some (Or.inl hz) with h | h
                  · left; exact Subtype.ext (h.trans hz.symm)
                  · right; exact Subtype.ext h
                · rintro (rfl | rfl)
                  · rfl
                  · apply SimpleGraph.ConnectedComponent.sound; refine SimpleGraph.Adj.reachable ?_
                    change H.Adj _ z.1; rw [hz]; exact ⟨rfl, rfl, by cases s <;> decide⟩
              have hne2 : z ≠ ⟨Sum.inr ⟨e, !s, k⟩, hnotU2⟩ := by
                intro heq; have hval : z.1 = Sum.inr ⟨e, !s, k⟩ := congrArg Subtype.val heq
                rw [hz] at hval
                have hs_eq := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hval)).2)).1
                cases s <;> cases hs_eq
              change Odd (compVerts H₀ (H₀.connectedComponentMk z)).card at hoddK
              rw [hset, Finset.card_pair hne2] at hoddK
              obtain ⟨m, hm⟩ := hoddK; omega
            · by_cases h2T : edgeEnd e (!s) ∈ T
              · left; right; exact ⟨e, s, k, h1S, h2T, hz ▸ z.2, by congr 1; exact Subtype.ext hz⟩
              · right
                have h2in : Sum.inl ⟨edgeEnd e (!s), ⟨0, hb_pos _⟩⟩ ∉ U := fun hm => h2S ((hinl_iff _ _).mp hm)
                have h2'in : Sum.inr ⟨e, !s, k⟩ ∉ U := fun hm => h2T ((hinr_iff e (!s) k).mp hm)
                refine ⟨edgeEnd e (!s), by simp [h2S, h2T], ⟨0, hb_pos _⟩, h2in, ?_, hoddK⟩
                apply SimpleGraph.ConnectedComponent.sound
                have h12 : H₀.Adj z ⟨Sum.inr ⟨e, !s, k⟩, h2'in⟩ := by
                  change H.Adj z.1 _; rw [hz]; exact ⟨rfl, rfl, by cases s <;> decide⟩
                have h23 : H₀.Adj ⟨Sum.inr ⟨e, !s, k⟩, h2'in⟩ ⟨Sum.inl ⟨edgeEnd e (!s), ⟨0, hb_pos _⟩⟩, h2in⟩ := rfl
                exact (SimpleGraph.Adj.reachable h12).trans (SimpleGraph.Adj.reachable h23)
          · right
            have h1in : Sum.inl ⟨edgeEnd e s, ⟨0, hb_pos _⟩⟩ ∉ U := fun hm => h1S ((hinl_iff _ _).mp hm)
            refine ⟨edgeEnd e s, by simp [h1S, h1nT], ⟨0, hb_pos _⟩, h1in, ?_, hoddK⟩
            apply SimpleGraph.ConnectedComponent.sound
            exact SimpleGraph.Adj.reachable (by change H.Adj z.1 _; rw [hz]; rfl)
      · rintro ((h | h) | h)
        · exact hOT_odd K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · exact hOST_odd K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · obtain ⟨_, _, _, _, _, hoddK⟩ := h; exact hoddK
    -- Disjointness & cardinality identities for `O_T`, `O_ST`, `O_G`.
    have hdisj_TST : Disjoint O_T O_ST := Finset.disjoint_left.mpr fun K h1 h2 => by
      obtain ⟨v, hvT, i, hi, rfl⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨e, s, k, _, _, hi', heq⟩ := (Finset.mem_filter.mp h2).2
      have := hOT_iso v hvT i hi ⟨Sum.inr ⟨e, s, k⟩, hi'⟩ (SimpleGraph.ConnectedComponent.exact heq)
      cases congrArg Subtype.val this
    have hdisj_TG : Disjoint O_T O_G := Finset.disjoint_left.mpr fun K h1 h2 => by
      obtain ⟨v, hvT, i, hi, rfl⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨v', hv', i', hi', heq, _⟩ := (Finset.mem_filter.mp h2).2
      have := hOT_iso v hvT i hi ⟨Sum.inl ⟨v', i'⟩, hi'⟩ (SimpleGraph.ConnectedComponent.exact heq)
      have hv_eq : v' = v := congrArg (fun x => match x.1 with | Sum.inl p => p.1 | Sum.inr _ => v) this
      exact hv' (hv_eq ▸ Finset.mem_union_right S hvT)
    have hdisj_STG : Disjoint O_ST O_G := Finset.disjoint_left.mpr fun K h1 h2 => by
      obtain ⟨e, s, k, hS, hT, hi, rfl⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨v', _, i', hi', heq, _⟩ := (Finset.mem_filter.mp h2).2
      have := hOST_iso e s k hS hT hi ⟨Sum.inl ⟨v', i'⟩, hi'⟩ (SimpleGraph.ConnectedComponent.exact heq)
      cases congrArg Subtype.val this
    have hOT_card : O_T.card = ∑ v ∈ T, b v := by
      have : (T.sigma fun v => (Finset.univ : Finset (Fin (b v)))).card = ∑ v ∈ T, b v := by simp [Finset.card_sigma]
      rw [← this]
      refine (Finset.card_bij
        (fun p hp => H₀.connectedComponentMk ⟨Sum.inl p, fun hm =>
          ((hmemT p.1).mp (Finset.mem_sigma.mp hp).1).1 ((hinl_iff p.1 p.2).mp hm)⟩)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, (Finset.mem_sigma.mp hp).1, p.2, _, rfl⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have := hOT_iso p₁.1 (Finset.mem_sigma.mp hp₁).1 p₁.2 _ _ (SimpleGraph.ConnectedComponent.exact heq)
          exact (Sum.inl.inj (congrArg Subtype.val this)).symm)
        (fun K hK => by
          obtain ⟨v, hvT, i, hi, rfl⟩ := (Finset.mem_filter.mp hK).2
          exact ⟨⟨v, i⟩, Finset.mem_sigma.mpr ⟨hvT, Finset.mem_univ _⟩, rfl⟩)).symm
    have hOST_card : O_ST.card = ∑ e ∈ betweenEdges G S T, u e := by
      let B := (betweenEdges G S T).sigma fun e => (Finset.univ : Finset (Fin (u e)))
      have hBcard : B.card = ∑ e ∈ betweenEdges G S T, u e := by simp [B, Finset.card_sigma]
      rw [← hBcard]
      have hside_spec : ∀ (e' : {e : Sym2 W // e ∈ G.edgeFinset}), e'.1 ∈ betweenEdges G S T →
          let s := if edgeEnd e' false ∈ S then false else true
          edgeEnd e' s ∈ S ∧ edgeEnd e' (!s) ∈ T := by
        intro e' heB
        obtain ⟨_, a, haS, c, hcT, heq⟩ := mem_betweenEdges.mp heB
        have hspec : s(a, c) = s(edgeLo e', edgeHi e') := heq ▸ (edgeLo_hi_spec e').1
        rcases Sym2.eq_iff.mp hspec with ⟨hlo, hhi⟩ | ⟨hhi, hlo⟩
        · have hloS : edgeEnd e' false ∈ S := by dsimp only [edgeEnd]; rwa [← hlo]
          have hhiT : edgeEnd e' true ∈ T := by dsimp only [edgeEnd]; rwa [← hhi]
          exact ⟨by rwa [ite_eq_left hloS], by rwa [ite_eq_left hloS]⟩
        · have hloT : edgeEnd e' false ∈ T := by dsimp only [edgeEnd]; rwa [← hlo]
          have hhiS : edgeEnd e' true ∈ S := by dsimp only [edgeEnd]; rwa [← hhi]
          have hloNS : edgeEnd e' false ∉ S := fun h => Finset.disjoint_left.mp hST_disj h hloT
          exact ⟨by rwa [ite_eq_right hloNS], by rwa [ite_eq_right hloNS]⟩
      refine (Finset.card_bij
        (fun p hp =>
          let e' : {e : Sym2 W // e ∈ G.edgeFinset} := ⟨p.1, (mem_betweenEdges.mp (Finset.mem_sigma.mp hp).1).1⟩
          let s : Bool := if edgeEnd e' false ∈ S then false else true
          H₀.connectedComponentMk ⟨Sum.inr ⟨e', s, p.2⟩, fun hm =>
            Finset.disjoint_left.mp hST_disj (hside_spec e' (Finset.mem_sigma.mp hp).1).1 ((hinr_iff e' s p.2).mp hm)⟩)
        (fun p hp => by
          obtain ⟨hpB, _⟩ := Finset.mem_sigma.mp hp
          let e' : {e : Sym2 W // e ∈ G.edgeFinset} := ⟨p.1, (mem_betweenEdges.mp hpB).1⟩
          have hs := hside_spec e' hpB
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', _, p.2, hs.1, hs.2, _, rfl⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          let e1' : {e : Sym2 W // e ∈ G.edgeFinset} := ⟨p₁.1, (mem_betweenEdges.mp (Finset.mem_sigma.mp hp₁).1).1⟩
          have hs1 := hside_spec e1' (Finset.mem_sigma.mp hp₁).1
          have hval := congrArg Subtype.val (hOST_iso e1' _ p₁.2 hs1.1 hs1.2 _ _ (SimpleGraph.ConnectedComponent.exact heq))
          have hq := Sum.inr.inj hval
          have he : p₂.1 = p₁.1 := congrArg (fun x => x.1.1) hq
          rcases p₁ with ⟨e₁, k₁⟩; rcases p₂ with ⟨e₂, k₂⟩
          dsimp only at he hq; subst he
          exact Sigma.ext rfl (heq_of_eq (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hq).2)).2.symm))
        (fun K hK => by
          obtain ⟨e', s, k, hS, hT, hi, rfl⟩ := (Finset.mem_filter.mp hK).2
          have heB : e'.1 ∈ betweenEdges G S T := mem_betweenEdges.mpr
            ⟨e'.2, edgeEnd e' s, hS, edgeEnd e' (!s), hT, by
              rw [(edgeLo_hi_spec e').1]; cases s <;> simp [edgeEnd, Sym2.eq_swap]⟩
          have hs_eq : (if edgeEnd e' false ∈ S then false else true) = s := by
            cases s
            · exact ite_eq_left hS
            · exact ite_eq_right (fun h => Finset.disjoint_left.mp hST_disj h hT)
          refine ⟨⟨e'.1, k⟩, Finset.mem_sigma.mpr ⟨heB, Finset.mem_univ _⟩, ?_⟩
          exact congrArg H₀.connectedComponentMk (Subtype.ext
            (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext hs_eq rfl))))))).symm
    -- Exact bijection between `O_G` and odd components of `G₀` (`b(UK) + u(betweenEdges UK T)` odd).
    have hOG_card : O_G.card =
        (Finset.univ.filter fun K : G₀.ConnectedComponent =>
          Odd (∑ v ∈ (compVerts G₀ K).image Subtype.val, b v +
               ∑ e ∈ betweenEdges G ((compVerts G₀ K).image Subtype.val) T, u e)).card := by
      -- Map each component `KG` of `G₀` to the component `KH` of `H₀` containing its vertex copies.
      let liftG (KG : G₀.ConnectedComponent) : H₀.ConnectedComponent :=
        let v := KG.exists_rep.choose
        H₀.connectedComponentMk ⟨Sum.inl ⟨v.1, ⟨0, hb_pos _⟩⟩, fun hm => v.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩
      have hsame_copies : ∀ (x : W) (hx : x ∉ S ∪ T) (i j : Fin (b x)),
          H₀.Reachable
            ⟨Sum.inl ⟨x, i⟩, fun hm => hx (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩
            ⟨Sum.inl ⟨x, j⟩, fun hm => hx (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩ := by
        intro x hx i j
        have hxT : x ∉ T := fun h => hx (Finset.mem_union_right S h)
        have hxnS : x ∉ S := fun h => hx (Finset.mem_union_left T h)
        have hex : ∃ (e : {e : Sym2 W // e ∈ G.edgeFinset}) (s : Bool) (k : Fin (u e.1)),
            edgeEnd e s = x ∧ Sum.inr ⟨e, s, k⟩ ∉ U := by
          by_contra hno; push Not at hno
          exact hxT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxnS, hno⟩)
        obtain ⟨e, s, k, hend, hsurv⟩ := hex
        have h1 : H₀.Adj
            ⟨Sum.inl ⟨x, i⟩, fun hm => hx (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩
            ⟨Sum.inr ⟨e, s, k⟩, hsurv⟩ := hend
        have h2 : H₀.Adj
            ⟨Sum.inr ⟨e, s, k⟩, hsurv⟩
            ⟨Sum.inl ⟨x, j⟩, fun hm => hx (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩ := hend
        exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)
      have hreach_G_to_H : ∀ {x y : {v : W // v ∉ S ∪ T}} (i : Fin (b x.1)) (j : Fin (b y.1)),
          G₀.Reachable x y →
          H₀.Reachable
            ⟨Sum.inl ⟨x.1, i⟩, fun hm => x.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩
            ⟨Sum.inl ⟨y.1, j⟩, fun hm => y.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩ := by
        intro x y i j ⟨w⟩
        induction w with
        | nil => exact hsame_copies _ _ i j
        | @cons a m c ham _ ih =>
          let e' : {e : Sym2 W // e ∈ G.edgeFinset} := ⟨s(a.1, m.1), mem_edgeFinset_adj.mpr ham⟩
          have ha_mem : a.1 ∈ e'.1 := Sym2.mem_mk_left _ _
          have hm_mem : m.1 ∈ e'.1 := Sym2.mem_mk_right _ _
          obtain ⟨sa, hsa⟩ := (mem_edge_iff_exists_side e' a.1).mp ha_mem
          obtain ⟨sm, hsm⟩ := (mem_edge_iff_exists_side e' m.1).mp hm_mem
          have hne_s : sa ≠ sm := fun heq => G.ne_of_adj ham (hsa.symm.trans (heq ▸ hsm))
          let k0 : Fin (u e'.1) := ⟨0, hu_pos e'.1 e'.2⟩
          have hga : Sum.inr ⟨e', sa, k0⟩ ∉ U := fun hm =>
            a.2 (Finset.mem_union_right S (hsa ▸ (hinr_iff e' sa k0).mp hm))
          have hgm : Sum.inr ⟨e', sm, k0⟩ ∉ U := fun hm =>
            m.2 (Finset.mem_union_right S (hsm ▸ (hinr_iff e' sm k0).mp hm))
          have h1 : H₀.Adj ⟨Sum.inl ⟨a.1, i⟩, fun hm => a.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩
              ⟨Sum.inr ⟨e', sa, k0⟩, hga⟩ := hsa
          have h2 : H₀.Adj ⟨Sum.inr ⟨e', sa, k0⟩, hga⟩ ⟨Sum.inr ⟨e', sm, k0⟩, hgm⟩ := ⟨rfl, rfl, hne_s⟩
          have h3 : H₀.Adj ⟨Sum.inr ⟨e', sm, k0⟩, hgm⟩
              ⟨Sum.inl ⟨m.1, ⟨0, hb_pos _⟩⟩, fun hm => m.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩ := hsm
          exact ((SimpleGraph.Adj.reachable h1).trans
            ((SimpleGraph.Adj.reachable h2).trans (SimpleGraph.Adj.reachable h3))).trans
            (ih ⟨0, hb_pos _⟩ j)
      have hreach_H_to_G : ∀ {x y : {v : W // v ∉ S ∪ T}} (i : Fin (b x.1)) (j : Fin (b y.1)),
          H₀.Reachable
            ⟨Sum.inl ⟨x.1, i⟩, fun hm => x.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩
            ⟨Sum.inl ⟨y.1, j⟩, fun hm => y.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩ →
          G₀.Reachable x y := by
        intro x y i j ⟨w⟩
        let KG := G₀.connectedComponentMk x
        -- Clean invariant: any vertex reachable from `x` in `H₀` satisfies `P z`.
        let P (z : TutteVert G b u) : Prop := match z with
          | Sum.inl p => ∃ hp : p.1 ∉ S ∪ T, G₀.connectedComponentMk ⟨p.1, hp⟩ = KG
          | Sum.inr ⟨e, s, _⟩ =>
              (∃ hp : edgeEnd e s ∉ S ∪ T, G₀.connectedComponentMk ⟨edgeEnd e s, hp⟩ = KG) ∨
              (edgeEnd e s ∈ S ∧ ∃ hp : edgeEnd e (!s) ∉ S ∪ T, G₀.connectedComponentMk ⟨edgeEnd e (!s), hp⟩ = KG)
        have hinv' : ∀ {a c : {z : TutteVert G b u // z ∉ U}}, H₀.Walk a c → P a.1 → P c.1 := by
          intro a c p; induction p with
          | nil => exact id
          | @cons a m c ham _ ih =>
            intro ha; apply ih
            change H.Adj a.1 m.1 at ham
            cases h1 : a.1 with
            | inl p1 =>
              rw [h1] at ha
              cases h2 : m.1 with
              | inl p2 => rw [h1, h2] at ham; exact False.elim ham
              | inr q2 =>
                rw [h1, h2] at ham; rcases q2 with ⟨e2, s2, k2⟩
                change edgeEnd e2 s2 = p1.1 at ham
                left; rw [ham]; exact ha
            | inr q1 =>
              rw [h1] at ha; rcases q1 with ⟨e1, s1, k1⟩
              cases h2 : m.1 with
              | inl p2 =>
                rw [h1, h2] at ham
                change edgeEnd e1 s1 = p2.1 at ham
                rcases ha with ha | ⟨hS, _⟩
                · rw [ham] at ha; exact ha
                · exact False.elim (m.2 (h2 ▸ (hinl_iff p2.1 p2.2).mpr (ham ▸ hS)))
              | inr q2 =>
                rw [h1, h2] at ham; rcases q2 with ⟨e2, s2, k2⟩
                obtain ⟨he, _, hs⟩ := ham; subst he
                have hs2 : s2 = !s1 := by cases s1 <;> cases s2 <;> first | rfl | exact absurd rfl hs
                subst hs2
                rcases ha with ⟨hp1, hc1⟩ | ⟨hS1, hp2, hc2⟩
                · by_cases hS2 : edgeEnd e1 (!s1) ∈ S
                  · right; exact ⟨hS2, by rw [Bool.not_not]; exact ⟨hp1, hc1⟩⟩
                  · have hT2 : edgeEnd e1 (!s1) ∉ T := fun hm => m.2 (h2 ▸ (hinr_iff e1 (!s1) k2).mpr hm)
                    have hp2 : edgeEnd e1 (!s1) ∉ S ∪ T := by simp [hS2, hT2]
                    have hadj : G₀.Adj ⟨edgeEnd e1 s1, hp1⟩ ⟨edgeEnd e1 (!s1), hp2⟩ := by
                      change G.Adj (edgeEnd e1 s1) (edgeEnd e1 (!s1))
                      have h := (edgeLo_hi_spec e1).2.1
                      cases s1 <;> [exact h; exact h.symm]
                    left; refine ⟨hp2, ?_⟩
                    exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)).symm.trans hc1
                · left; exact ⟨hp2, hc2⟩
        have hyP := hinv' w ⟨x.2, rfl⟩
        obtain ⟨hy', hceq⟩ := hyP
        exact SimpleGraph.ConnectedComponent.exact hceq.symm
      -- Exact parity of `compVerts H₀ (liftG KG)`.
      have hlift_parity : ∀ KG : G₀.ConnectedComponent,
          let UK := (compVerts G₀ KG).image Subtype.val
          (compVerts H₀ (liftG KG)).card % 2 =
            (∑ v ∈ UK, b v + ∑ e ∈ betweenEdges G UK T, u e) % 2 := by
        intro KG
        let UK := (compVerts G₀ KG).image Subtype.val
        let x₀ := KG.exists_rep.choose
        have hx₀ : G₀.connectedComponentMk x₀ = KG := KG.exists_rep.choose_spec
        let P (z : TutteVert G b u) : Prop := match z with
          | Sum.inl p => p.1 ∈ UK
          | Sum.inr ⟨e, s, _⟩ =>
              edgeEnd e s ∈ UK ∨ (edgeEnd e s ∈ S ∧ edgeEnd e (!s) ∈ UK)
        have hmem_iff : ∀ z : {w // w ∉ U}, H₀.connectedComponentMk z = liftG KG ↔ P z.1 := by
          intro z
          constructor
          · intro hz
            have hreach : H₀.Reachable
                ⟨Sum.inl ⟨x₀.1, ⟨0, hb_pos _⟩⟩, fun hm => x₀.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩ z :=
              SimpleGraph.ConnectedComponent.exact hz.symm
            have hinv : ∀ {a c : {w // w ∉ U}}, H₀.Walk a c → P a.1 → P c.1 := by
              intro a c p; induction p with
              | nil => exact id
              | @cons a m c ham _ ih =>
                intro ha; apply ih
                change H.Adj a.1 m.1 at ham
                cases h1 : a.1 with
                | inl p1 =>
                  rw [h1] at ha
                  cases h2 : m.1 with
                  | inl p2 => rw [h1, h2] at ham; exact False.elim ham
                  | inr q2 =>
                    rw [h1, h2] at ham; rcases q2 with ⟨e2, s2, k2⟩
                    change edgeEnd e2 s2 = p1.1 at ham; left; rw [ham]; exact ha
                | inr q1 =>
                  rw [h1] at ha; rcases q1 with ⟨e1, s1, k1⟩
                  cases h2 : m.1 with
                  | inl p2 =>
                    rw [h1, h2] at ham; change edgeEnd e1 s1 = p2.1 at ham
                    rcases ha with ha | ⟨hS, _⟩
                    · rw [ham] at ha; exact ha
                    · exact False.elim (m.2 (h2 ▸ (hinl_iff p2.1 p2.2).mpr (ham ▸ hS)))
                  | inr q2 =>
                    rw [h1, h2] at ham; rcases q2 with ⟨e2, s2, k2⟩
                    obtain ⟨he, _, hs⟩ := ham; subst he
                    have hs2 : s2 = !s1 := by cases s1 <;> cases s2 <;> first | rfl | exact absurd rfl hs
                    subst hs2
                    rcases ha with hUK1 | ⟨hS1, hUK2⟩
                    · by_cases hS2 : edgeEnd e1 (!s1) ∈ S
                      · right; exact ⟨hS2, by simpa [Bool.not_not] using hUK1⟩
                      · have hT2 : edgeEnd e1 (!s1) ∉ T := fun hm => m.2 (h2 ▸ (hinr_iff e1 (!s1) k2).mpr hm)
                        have hp2 : edgeEnd e1 (!s1) ∉ S ∪ T := by simp [hS2, hT2]
                        obtain ⟨v1, hv1, hv1eq⟩ := Finset.mem_image.mp hUK1
                        have hadj : G₀.Adj v1 ⟨edgeEnd e1 (!s1), hp2⟩ := by
                          have h := (edgeLo_hi_spec e1).2.1
                          change G.Adj v1.1 (edgeEnd e1 (!s1))
                          rw [hv1eq]; cases s1 <;> [exact h; exact h.symm]
                        left
                        refine Finset.mem_image.mpr ⟨⟨edgeEnd e1 (!s1), hp2⟩, mem_compVerts.mpr ?_, rfl⟩
                        exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)).symm.trans
                          (mem_compVerts.mp hv1)
                    · left; exact hUK2
            exact hinv hreach.some (Finset.mem_image.mpr ⟨x₀, mem_compVerts.mpr hx₀, rfl⟩)
          · intro hP
            cases hz : z.1 with
            | inl p =>
              rw [hz] at hP
              obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hP
              have hxy : G₀.Reachable x₀ y :=
                SimpleGraph.ConnectedComponent.exact (hx₀.trans (mem_compVerts.mp hy).symm)
              have hr := hreach_G_to_H ⟨0, hb_pos _⟩ (hyeq.symm ▸ p.2) hxy
              have hzeq : z = ⟨Sum.inl ⟨y.1, hyeq.symm ▸ p.2⟩, fun hm => y.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩ := by
                rcases p with ⟨pv, pi⟩; dsimp only at hyeq; subst hyeq
                exact Subtype.ext hz
              rw [hzeq]; exact (SimpleGraph.ConnectedComponent.sound hr).symm
            | inr q =>
              rcases q with ⟨e, s, k⟩
              rw [hz] at hP
              rcases hP with hUK | ⟨hS, hUK'⟩
              · obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hUK
                have hxy : G₀.Reachable x₀ y :=
                  SimpleGraph.ConnectedComponent.exact (hx₀.trans (mem_compVerts.mp hy).symm)
                have hy_in : Sum.inl ⟨y.1, ⟨0, hb_pos _⟩⟩ ∉ U := fun hm =>
                  y.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))
                have hr1 := hreach_G_to_H ⟨0, hb_pos _⟩ ⟨0, hb_pos _⟩ hxy
                have hstep : H₀.Adj ⟨Sum.inl ⟨y.1, ⟨0, hb_pos _⟩⟩, hy_in⟩ z := by
                  change H.Adj _ z.1; rw [hz]; exact hyeq.symm
                exact (SimpleGraph.ConnectedComponent.sound (hr1.trans (SimpleGraph.Adj.reachable hstep))).symm
              · obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hUK'
                have hxy : G₀.Reachable x₀ y :=
                  SimpleGraph.ConnectedComponent.exact (hx₀.trans (mem_compVerts.mp hy).symm)
                have hy_in : Sum.inl ⟨y.1, ⟨0, hb_pos _⟩⟩ ∉ U := fun hm =>
                  y.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))
                have hg_in : Sum.inr ⟨e, !s, k⟩ ∉ U := fun hm =>
                  y.2 (Finset.mem_union_right S (hyeq ▸ (hinr_iff e (!s) k).mp hm))
                have hr1 := hreach_G_to_H ⟨0, hb_pos _⟩ ⟨0, hb_pos _⟩ hxy
                have hstep1 : H₀.Adj ⟨Sum.inl ⟨y.1, ⟨0, hb_pos _⟩⟩, hy_in⟩ ⟨Sum.inr ⟨e, !s, k⟩, hg_in⟩ := hyeq.symm
                have hstep2 : H₀.Adj ⟨Sum.inr ⟨e, !s, k⟩, hg_in⟩ z := by
                  change H.Adj _ z.1; rw [hz]; exact ⟨rfl, rfl, by cases s <;> decide⟩
                exact (SimpleGraph.ConnectedComponent.sound
                  (hr1.trans ((SimpleGraph.Adj.reachable hstep1).trans (SimpleGraph.Adj.reachable hstep2)))).symm
        -- Partition `compVerts H₀ (liftG KG)` into 3 disjoint parts: `PV`, `Pcut`, `Ppair`.
        let PV := (compVerts H₀ (liftG KG)).filter fun z => match z.1 with | Sum.inl _ => True | Sum.inr _ => False
        let Pcut := (compVerts H₀ (liftG KG)).filter fun z => match z.1 with
          | Sum.inl _ => False | Sum.inr ⟨e, s, _⟩ => edgeEnd e s ∈ UK ∧ edgeEnd e (!s) ∈ T
        let Ppair := (compVerts H₀ (liftG KG)).filter fun z => match z.1 with
          | Sum.inl _ => False | Sum.inr ⟨e, s, _⟩ => ¬ (edgeEnd e s ∈ UK ∧ edgeEnd e (!s) ∈ T)
        have hPV_card : PV.card = ∑ v ∈ UK, b v := by
          have hsig : (UK.sigma fun v => (Finset.univ : Finset (Fin (b v)))).card = ∑ v ∈ UK, b v := by simp [Finset.card_sigma]
          rw [← hsig]
          refine Finset.card_bij
            (fun z hz => match z.1 with
              | Sum.inl p => p
              | Sum.inr _ => ⟨x₀.1, ⟨0, hb_pos _⟩⟩)
            (fun z hz => by
              obtain ⟨hzK, hzL⟩ := Finset.mem_filter.mp hz
              have hP := (hmem_iff z).mp (mem_compVerts.mp hzK)
              cases hz1 : z.1 with
              | inl p =>
                rw [hz1] at hP
                exact Finset.mem_sigma.mpr ⟨hP, Finset.mem_univ _⟩
              | inr _ => simp [hz1] at hzL)
            (fun z₁ h1 z₂ h2 heq => by
              have hl1 := (Finset.mem_filter.mp h1).2; have hl2 := (Finset.mem_filter.mp h2).2
              cases hz1 : z₁.1 <;> cases hz2 : z₂.1 <;> simp [hz1] at hl1 <;> simp [hz2] at hl2
              apply Subtype.ext; rw [hz1, hz2]
              rw [hz1, hz2] at heq; exact congrArg Sum.inl heq)
            (fun p hp => by
              obtain ⟨hpUK, _⟩ := Finset.mem_sigma.mp hp
              obtain ⟨y, _, hyeq⟩ := Finset.mem_image.mp hpUK
              have hin : Sum.inl p ∉ U := fun hm =>
                y.2 (Finset.mem_union_left T (hyeq ▸ (hinl_iff p.1 p.2).mp hm))
              exact ⟨⟨Sum.inl p, hin⟩, Finset.mem_filter.mpr
                ⟨mem_compVerts.mpr ((hmem_iff _).mpr hpUK), trivial⟩, rfl⟩)
        have hPcut_card : Pcut.card = ∑ e ∈ betweenEdges G UK T, u e := by
          let B := (betweenEdges G UK T).sigma fun e => (Finset.univ : Finset (Fin (u e)))
          have hBcard : B.card = ∑ e ∈ betweenEdges G UK T, u e := by simp [B, Finset.card_sigma]
          rw [← hBcard]
          have hsideUK : ∀ (e' : {e : Sym2 W // e ∈ G.edgeFinset}), e'.1 ∈ betweenEdges G UK T →
              let s := if edgeEnd e' false ∈ UK then false else true
              edgeEnd e' s ∈ UK ∧ edgeEnd e' (!s) ∈ T := by
            intro e' heB
            obtain ⟨_, a, haUK, c, hcT, heq⟩ := mem_betweenEdges.mp heB
            rcases Sym2.eq_iff.mp (heq ▸ (edgeLo_hi_spec e').1) with ⟨hlo, hhi⟩ | ⟨hhi, hlo⟩
            · have hloU : edgeEnd e' false ∈ UK := by dsimp only [edgeEnd]; rwa [← hlo]
              have hhiT : edgeEnd e' true ∈ T := by dsimp only [edgeEnd]; rwa [← hhi]
              exact ⟨by rwa [ite_eq_left hloU], by rwa [ite_eq_left hloU]⟩
            · have hloT : edgeEnd e' false ∈ T := by dsimp only [edgeEnd]; rwa [← hlo]
              have hhiU : edgeEnd e' true ∈ UK := by dsimp only [edgeEnd]; rwa [← hhi]
              have hloN : edgeEnd e' false ∉ UK := fun h => by
                obtain ⟨y', _, hy'⟩ := Finset.mem_image.mp h
                exact y'.2 (Finset.mem_union_right S (hy'.symm ▸ hloT))
              exact ⟨by rwa [ite_eq_right hloN], by rwa [ite_eq_right hloN]⟩
          refine (Finset.card_bij
            (fun p hp =>
              let e' : {e : Sym2 W // e ∈ G.edgeFinset} := ⟨p.1, (mem_betweenEdges.mp (Finset.mem_sigma.mp hp).1).1⟩
              let s : Bool := if edgeEnd e' false ∈ UK then false else true
              (⟨Sum.inr ⟨e', s, p.2⟩, fun hm => by
                have hT := (hinr_iff e' s p.2).mp hm
                obtain ⟨ya, _, hya⟩ := Finset.mem_image.mp (hsideUK e' (Finset.mem_sigma.mp hp).1).1
                exact ya.2 (Finset.mem_union_right S (hya ▸ hT))⟩ : {w // w ∉ U}))
            (fun p hp => by
              obtain ⟨hpB, _⟩ := Finset.mem_sigma.mp hp
              let e' : {e : Sym2 W // e ∈ G.edgeFinset} := ⟨p.1, (mem_betweenEdges.mp hpB).1⟩
              have hside := hsideUK e' hpB
              exact Finset.mem_filter.mpr ⟨mem_compVerts.mpr ((hmem_iff _).mpr (Or.inl hside.1)), hside⟩)
            (fun p₁ _ p₂ _ heq => by
              have hq := Sum.inr.inj (congrArg Subtype.val heq)
              have he : p₁.1 = p₂.1 := congrArg (fun x => x.1.1) hq
              rcases p₁ with ⟨e₁, k₁⟩; rcases p₂ with ⟨e₂, k₂⟩
              dsimp only at he hq; subst he
              exact Sigma.ext rfl (heq_of_eq (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hq).2)).2))
            (fun z hz => by
              obtain ⟨hzK, hzC⟩ := Finset.mem_filter.mp hz
              cases hz1 : z.1 with
              | inl _ => simp [hz1] at hzC
              | inr q =>
                rcases q with ⟨e', s, k⟩; rw [hz1] at hzC
                have heB : e'.1 ∈ betweenEdges G UK T := mem_betweenEdges.mpr
                  ⟨e'.2, edgeEnd e' s, hzC.1, edgeEnd e' (!s), hzC.2, by
                    rw [(edgeLo_hi_spec e').1]; cases s <;> simp [edgeEnd, Sym2.eq_swap]⟩
                have hs_eq : (if edgeEnd e' false ∈ UK then false else true) = s := by
                  cases s
                  · simp [hzC.1]
                  · have hloN : edgeEnd e' false ∉ UK := fun h => by
                      obtain ⟨y', _, hy'⟩ := Finset.mem_image.mp h
                      exact y'.2 (Finset.mem_union_right S (hy'.symm ▸ hzC.2))
                    simp [hloN]
                refine ⟨⟨e'.1, k⟩, Finset.mem_sigma.mpr ⟨heB, Finset.mem_univ _⟩, ?_⟩
                apply Subtype.ext; rw [hz1]
                exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext hs_eq rfl))))).symm
        -- `Ppair` is closed under the fixed-point-free involution `inr ⟨e, s, k⟩ ↦ inr ⟨e, !s, k⟩`, so `Even Ppair.card`!
        have hPpair_even : Even Ppair.card := by
          have hflip_in : ∀ z ∈ Ppair, ∃ z' ∈ Ppair, z' ≠ z ∧
              (match z.1, z'.1 with
                | Sum.inr ⟨e₁, s₁, k₁⟩, Sum.inr ⟨e₂, s₂, k₂⟩ => e₁ = e₂ ∧ s₂ = !s₁ ∧ k₁.1 = k₂.1
                | _, _ => False) := by
            intro z hz
            obtain ⟨hzK, hzP⟩ := Finset.mem_filter.mp hz
            have hP := (hmem_iff z).mp (mem_compVerts.mp hzK)
            cases hz1 : z.1 with
            | inl _ => simp [hz1] at hzP
            | inr q =>
              rcases q with ⟨e, s, k⟩; rw [hz1] at hP hzP
              have hnot_T : edgeEnd e (!s) ∉ T := by
                intro hT
                rcases hP with hUK | ⟨_, hUK'⟩
                · exact hzP ⟨hUK, hT⟩
                · obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hUK'
                  exact y.2 (Finset.mem_union_right S (hy ▸ hT))
              have hin' : Sum.inr ⟨e, !s, k⟩ ∉ U := fun hm => hnot_T ((hinr_iff e (!s) k).mp hm)
              let z' : {w // w ∉ U} := ⟨Sum.inr ⟨e, !s, k⟩, hin'⟩
              have hz'K : z' ∈ compVerts H₀ (liftG KG) := by
                rw [mem_compVerts]
                have hadj : H₀.Adj z z' := by change H.Adj z.1 _; rw [hz1]; exact ⟨rfl, rfl, by cases s <;> decide⟩
                exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)).symm.trans (mem_compVerts.mp hzK)
              have hz'P : ¬ (edgeEnd e (!s) ∈ UK ∧ edgeEnd e (!(!s)) ∈ T) := by
                intro ⟨h1, h2⟩
                obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h1
                rw [Bool.not_not] at h2
                rcases hP with hUK | ⟨hS, _⟩
                · obtain ⟨y', _, hy'⟩ := Finset.mem_image.mp hUK
                  exact y'.2 (Finset.mem_union_right S (hy' ▸ h2))
                · exact (Finset.mem_filter.mp h2).2.1 hS
              have hne : z' ≠ z := fun heq => by
                have := congrArg Subtype.val heq; rw [hz1] at this
                have := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj this)).2)).1
                cases s <;> cases this
              exact ⟨z', Finset.mem_filter.mpr ⟨hz'K, hz'P⟩, hne, rfl, rfl, rfl⟩
          let Pf := Ppair.filter fun z => match z.1 with | Sum.inr ⟨_, false, _⟩ => True | _ => False
          let Pt := Ppair.filter fun z => match z.1 with | Sum.inr ⟨_, true, _⟩ => True | _ => False
          have hdisj : Disjoint Pf Pt := Finset.disjoint_left.mpr fun z h1 h2 => by
            cases hz : z.1 with
            | inl _ => simp [Pf, hz] at h1
            | inr q => rcases q with ⟨_, s, _⟩; cases s <;> simp [Pf, Pt, hz] at h1 h2
          have hu : Pf ∪ Pt = Ppair := by
            ext z; simp only [Finset.mem_union, Pf, Pt, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; cases hz : z.1 with
              | inl _ => have := (Finset.mem_filter.mp h).2; simp [hz] at this
              | inr q => rcases q with ⟨_, s, _⟩; cases s <;> simp [h]
          have hbij : Pf.card = Pt.card := by
            refine Finset.card_bij
              (fun z hz => (hflip_in z (Finset.mem_filter.mp hz).1).choose)
              (fun z hz => by
                obtain ⟨hzP, hzF⟩ := Finset.mem_filter.mp hz
                obtain ⟨hz'P, _, hrel⟩ := (hflip_in z hzP).choose_spec
                refine Finset.mem_filter.mpr ⟨hz'P, ?_⟩
                generalize hw_eq : (hflip_in z hzP).choose = w at hrel ⊢
                cases hz1 : z.1 with
                | inl _ => simp [hz1] at hzF
                | inr q =>
                  rcases q with ⟨e, s, k⟩; rw [hz1] at hzF hrel
                  cases s
                  · cases hz'1 : w.1 with
                    | inl _ => simp [hz'1] at hrel
                    | inr q' =>
                      rcases q' with ⟨e', s', k'⟩; rw [hz'1] at hrel
                      obtain ⟨_, hs', _⟩ := hrel; subst hs'; trivial
                  · simp at hzF)
              (fun z₁ h1 z₂ h2 heq => by
                have hz1P := (Finset.mem_filter.mp h1).1; have hz1F := (Finset.mem_filter.mp h1).2
                have hz2P := (Finset.mem_filter.mp h2).1; have hz2F := (Finset.mem_filter.mp h2).2
                obtain ⟨_, _, hr1⟩ := (hflip_in z₁ hz1P).choose_spec
                obtain ⟨_, _, hr2⟩ := (hflip_in z₂ hz2P).choose_spec
                rw [heq] at hr1
                generalize hw_eq : (hflip_in z₂ hz2P).choose = w at hr1 hr2
                cases h1v : z₁.1 with
                | inl _ => simp [h1v] at hz1F
                | inr q1 =>
                  cases h2v : z₂.1 with
                  | inl _ => simp [h2v] at hz2F
                  | inr q2 =>
                    cases hwv : w.1 with
                    | inl _ => rw [h1v, hwv] at hr1; exact False.elim hr1
                    | inr qw =>
                      rcases q1 with ⟨e₁, s₁, k₁⟩; rcases q2 with ⟨e₂, s₂, k₂⟩; rcases qw with ⟨ew, sw, kw⟩
                      rw [h1v] at hz1F; rw [h2v] at hz2F; rw [h1v, hwv] at hr1; rw [h2v, hwv] at hr2
                      cases s₁ <;> simp at hz1F; cases s₂ <;> simp at hz2F
                      obtain ⟨he1, _, hk1⟩ := hr1; obtain ⟨he2, _, hk2⟩ := hr2
                      subst he1 he2
                      have hke : k₁ = k₂ := Fin.ext (hk1.trans hk2.symm)
                      subst hke; exact Subtype.ext (h1v.trans h2v.symm))
              (fun z' hz' => by
                obtain ⟨hz'P, hz'T⟩ := Finset.mem_filter.mp hz'
                obtain ⟨z, hzP, _, hrel⟩ := hflip_in z' hz'P
                cases hz'1 : z'.1 with
                | inl _ => simp [hz'1] at hz'T
                | inr q' =>
                  rcases q' with ⟨e', s', k'⟩; rw [hz'1] at hz'T hrel
                  cases s'
                  · simp at hz'T
                  · cases hz1 : z.1 with
                    | inl _ => rw [hz1] at hrel; exact False.elim hrel
                    | inr q =>
                      rcases q with ⟨e, s, k⟩; rw [hz1] at hrel
                      obtain ⟨he, hs, hk⟩ := hrel; subst he
                      have hs0 : s = false := by simpa using hs
                      subst hs0
                      refine ⟨z, Finset.mem_filter.mpr ⟨hzP, by simp [hz1]⟩, ?_⟩
                      obtain ⟨_, _, hrel2⟩ := (hflip_in z hzP).choose_spec
                      generalize hw_eq : (hflip_in z hzP).choose = w at hrel2 ⊢
                      cases hwv : w.1 with
                      | inl _ => rw [hz1, hwv] at hrel2; exact False.elim hrel2
                      | inr qw =>
                        rcases qw with ⟨ew, sw, kw⟩; rw [hz1, hwv] at hrel2
                        obtain ⟨hew, hsw, hkw⟩ := hrel2; subst hew
                        have hsw' : sw = true := by simpa using hsw
                        have hkw' : kw = k' := Fin.ext (hkw.symm.trans hk.symm)
                        subst hsw' hkw'; exact Subtype.ext (hwv.trans hz'1.symm))
          rw [← hu, Finset.card_union_of_disjoint hdisj, hbij]; exact ⟨Pt.card, by ring⟩
        have hpart : PV ∪ Pcut ∪ Ppair = compVerts H₀ (liftG KG) := by
          ext z; simp only [Finset.mem_union, PV, Pcut, Ppair, Finset.mem_filter]
          constructor
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          · intro h; cases hz : z.1 with
            | inl _ => left; left; exact ⟨h, trivial⟩
            | inr q =>
              rcases q with ⟨e, s, k⟩
              by_cases hc : edgeEnd e s ∈ UK ∧ edgeEnd e (!s) ∈ T
              · left; right; exact ⟨h, hc⟩
              · right; exact ⟨h, hc⟩
        have hd1 : Disjoint PV Pcut := Finset.disjoint_left.mpr fun z h1 h2 => by
          cases hz : z.1 <;> simp [PV, Pcut, hz] at h1 h2
        have hd2 : Disjoint (PV ∪ Pcut) Ppair := Finset.disjoint_left.mpr fun z h1 h2 => by
          simp only [Finset.mem_union, PV, Pcut, Ppair, Finset.mem_filter] at h1 h2
          cases hz : z.1 with
          | inl _ => simp [hz] at h2
          | inr q =>
            rcases q with ⟨e, s, k⟩
            rcases h1 with h1 | h1
            · simp [hz] at h1
            · rw [hz] at h1 h2
              exact h2.2 h1.2
        rw [← hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hPV_card, hPcut_card]
        obtain ⟨m, hm⟩ := hPpair_even
        change (∑ v ∈ UK, b v + ∑ e ∈ betweenEdges G UK T, u e + Ppair.card) % 2 =
          (∑ v ∈ UK, b v + ∑ e ∈ betweenEdges G UK T, u e) % 2
        rw [hm]; omega
      refine (Finset.card_bij (fun KG _ => liftG KG)
        (fun KG hKG => by
          let x₀ := KG.exists_rep.choose
          have hodd := (Finset.mem_filter.mp hKG).2
          have hoddH : Odd (compVerts H₀ (liftG KG)).card := by
            rw [Nat.odd_iff, hlift_parity KG, ← Nat.odd_iff]; exact hodd
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀.1, x₀.2, ⟨0, hb_pos _⟩,
            fun hm => x₀.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm)), rfl, hoddH⟩)
        (fun K₁ _ K₂ _ heq => by
          have hr := SimpleGraph.ConnectedComponent.exact heq
          have hgr := hreach_H_to_G ⟨0, hb_pos _⟩ ⟨0, hb_pos _⟩ hr
          rw [← K₁.exists_rep.choose_spec, ← K₂.exists_rep.choose_spec]
          exact SimpleGraph.ConnectedComponent.sound hgr)
        (fun KH hKH => by
          obtain ⟨v, hv, i, hi, rfl, hoddH⟩ := (Finset.mem_filter.mp hKH).2
          let KG := G₀.connectedComponentMk ⟨v, hv⟩
          have heq_KH : liftG KG = H₀.connectedComponentMk ⟨Sum.inl ⟨v, i⟩, hi⟩ := by
            let x₀ := KG.exists_rep.choose
            have hgr : G₀.Reachable x₀ ⟨v, hv⟩ :=
              SimpleGraph.ConnectedComponent.exact KG.exists_rep.choose_spec
            exact SimpleGraph.ConnectedComponent.sound (hreach_G_to_H ⟨0, hb_pos _⟩ i hgr)
          refine ⟨KG, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq_KH⟩
          rw [Nat.odd_iff, ← hlift_parity KG, heq_KH, ← Nat.odd_iff]; exact hoddH)).symm
    rw [show oddComponents H₀ = (Finset.univ.filter fun K : H₀.ConnectedComponent => Odd (compVerts H₀ K).card).card from by
          unfold oddComponents; convert rfl,
      hcover, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_TG, hdisj_STG⟩),
      Finset.card_union_of_disjoint hdisj_TST, hOT_card, hOST_card, hOG_card]
  -- Assemble the exact Tutte–Berge identity for `(S, T)`.
  have hcard_H : Fintype.card (TutteVert G b u) = (∑ v : W, b v) + 2 * (∑ e ∈ G.edgeFinset, u e) := by
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    congr 1
    rw [← Finset.sum_attach G.edgeFinset u, Finset.mul_sum]
    exact Finset.sum_bij (fun e _ => e) (fun _ _ => Finset.mem_attach _ _) (fun _ _ _ _ h => h)
      (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  -- Partition `V(G) = S ⊔ T ⊔ ⨆_K UK`.
  let UK (K : G₀.ConnectedComponent) := (compVerts G₀ K).image Subtype.val
  have hUK_disj : Set.PairwiseDisjoint (Finset.univ : Finset G₀.ConnectedComponent) UK :=
    fun K₁ _ K₂ _ hne => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v h1 h2
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp h2
      have : x₁ = x₂ := Subtype.ext heq.symm; subst this
      exact hne ((mem_compVerts.mp hx₁).symm.trans (mem_compVerts.mp hx₂))
  have hV_part : (Finset.univ : Finset G₀.ConnectedComponent).biUnion UK = Finset.univ \ (S ∪ T) := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, UK, Finset.mem_image,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨K, x, _, rfl⟩; exact x.2
    · intro hv; exact ⟨G₀.connectedComponentMk ⟨v, hv⟩, ⟨v, hv⟩, mem_compVerts.mpr rfl, rfl⟩
  have hb_part : ∑ v : W, b v = (∑ v ∈ S, b v) + (∑ v ∈ T, b v) + ∑ K : G₀.ConnectedComponent, ∑ v ∈ UK K, b v := by
    have h1 : ∑ v ∈ S ∪ T, b v + ∑ v ∈ Finset.univ \ (S ∪ T), b v = ∑ v : W, b v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    rw [← h1, Finset.sum_union hST_disj, ← hV_part, Finset.sum_biUnion hUK_disj]
  have hcut_T : cutEdges G T = betweenEdges G S T ∪ (Finset.univ : Finset G₀.ConnectedComponent).biUnion
      (fun K => betweenEdges G (UK K) T) := by
    ext e; simp only [mem_cutEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_betweenEdges]
    constructor
    · rintro ⟨he, a, haT, c, hcT, rfl⟩
      by_cases hcS : c ∈ S
      · exact Or.inl ⟨he, c, hcS, a, haT, Sym2.eq_swap⟩
      · right
        have hcn : c ∉ S ∪ T := by simp [hcS, hcT]
        exact ⟨G₀.connectedComponentMk ⟨c, hcn⟩, he, c,
          Finset.mem_image.mpr ⟨⟨c, hcn⟩, mem_compVerts.mpr rfl, rfl⟩, a, haT, Sym2.eq_swap⟩
    · rintro (⟨he, a, haS, c, hcT, rfl⟩ | ⟨K, he, a, haUK, c, hcT, rfl⟩)
      · exact ⟨he, c, hcT, a, fun hm => Finset.disjoint_left.mp hST_disj haS hm, Sym2.eq_swap⟩
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp haUK
        exact ⟨he, c, hcT, y.1, fun hm => y.2 (Finset.mem_union_right S hm), Sym2.eq_swap⟩
  have hcut_disj1 : Disjoint (betweenEdges G S T)
      ((Finset.univ : Finset G₀.ConnectedComponent).biUnion fun K => betweenEdges G (UK K) T) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨_, a1, ha1, c1, hc1, rfl⟩ := mem_betweenEdges.mp h1
    obtain ⟨K, _, h2'⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨_, a2, ha2, c2, hc2, heq⟩ := mem_betweenEdges.mp h2'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ha2
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact y.2 (Finset.mem_union_left T (h ▸ ha1))
    · exact Finset.disjoint_left.mp hST_disj ha1 (h ▸ hc2)
  have hcut_disj2 : Set.PairwiseDisjoint (Finset.univ : Finset G₀.ConnectedComponent)
      (fun K => betweenEdges G (UK K) T) := fun K₁ _ K₂ _ hne => by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨_, a1, ha1, c1, hc1, rfl⟩ := mem_betweenEdges.mp h1
    obtain ⟨_, a2, ha2, c2, hc2, heq⟩ := mem_betweenEdges.mp h2
    obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.mp ha1
    obtain ⟨y2, hy2, rfl⟩ := Finset.mem_image.mp ha2
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · have : y1 = y2 := Subtype.ext h; subst this
      exact hne ((mem_compVerts.mp hy1).symm.trans (mem_compVerts.mp hy2))
    · exact y1.2 (Finset.mem_union_right S (h ▸ hc2))
  have hU_expand : U.card = (∑ v ∈ S, b v) + 2 * (∑ e ∈ innerEdges G T, u e) +
      (∑ e ∈ betweenEdges G S T, u e) + ∑ K : G₀.ConnectedComponent, ∑ e ∈ betweenEdges G (UK K) T, u e := by
    rw [hU_card, sum_incident_eq_two_inner_add_cut G T u, smul_eq_mul,
      hcut_T, Finset.sum_union hcut_disj1, Finset.sum_biUnion hcut_disj2]
    ring
  have hsum_K : ∑ K : G₀.ConnectedComponent,
        (if Odd (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e)
         then (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e) - 1
         else ∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e) +
      (Finset.univ.filter fun K : G₀.ConnectedComponent =>
        Odd (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e)).card =
      (∑ K : G₀.ConnectedComponent, ∑ v ∈ UK K, b v) +
      (∑ K : G₀.ConnectedComponent, ∑ e ∈ betweenEdges G (UK K) T, u e) := by
    rw [← Finset.sum_add_distrib, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ => ?_
    split_ifs with ho
    · have hpos : 1 ≤ ∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e := by
        obtain ⟨m, hm⟩ := ho; omega
      omega
    · omega
  refine ⟨S, T, fmax, hST_disj, rfl, hbmatch_le, ?_⟩
  have hfm : 2 * fmax + oddComponents H₀ = Fintype.card (TutteVert G b u) + U.card - 2 * ∑ e ∈ G.edgeFinset, u e := by
    have hTB' : 2 * matchingNumber H + oddComponents (deleteVerts H U) = Fintype.card (TutteVert G b u) + U.card := by
      have h1 : (oddComponents (deleteVerts H U) : ℤ) - (U.card : ℤ) =
          (Fintype.card (TutteVert G b u) : ℤ) - 2 * (matchingNumber H : ℤ) := hU_eq
      omega
    have hsu := hsum_u_le
    dsimp only [fmax, H₀]; omega
  have hsum_KZ : (∑ K : G₀.ConnectedComponent,
        (if Odd (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e)
         then (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e) - 1
         else ∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e)) +
      (Finset.univ.filter fun K : G₀.ConnectedComponent =>
        Odd (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e)).card =
      (∑ K : G₀.ConnectedComponent, ∑ v ∈ UK K, b v) +
      (∑ K : G₀.ConnectedComponent, ∑ e ∈ betweenEdges G (UK K) T, u e) := hsum_K
  have hodd_eq_card : (Finset.univ.filter fun K : G₀.ConnectedComponent =>
        let UK := (compVerts G₀ K).image Subtype.val
        Odd (∑ v ∈ UK, b v + ∑ e ∈ betweenEdges G UK T, u e)).card =
      (Finset.univ.filter fun K : G₀.ConnectedComponent =>
        Odd (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e)).card := by
    congr 1
  rw [hcard_H, hU_expand, hodd_count, hb_part, hodd_eq_card] at hfm
  have hgoal_eq : (∑ K : G₀.ConnectedComponent,
      let UK := (compVerts (deleteVerts G (S ∪ T)) K).image Subtype.val
      let valK := (∑ v ∈ UK, b v) + (∑ e ∈ betweenEdges G UK T, u e)
      if Odd valK then valK - 1 else valK) =
      ∑ K : G₀.ConnectedComponent,
        (if Odd (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e)
         then (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e) - 1
         else ∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e) := rfl
  rw [hgoal_eq]
  omega

/-- **Extraction of a `(b, u)`-Matching from a Maximum Matching in `tutteGraph`:**
For any finite simple graph `J`, positive vertex capacities `b : W → ℕ`, and edge capacities
`lam : Sym2 W → ℕ`, there exists a `(b, lam)`-matching `f` whose total edge multiplicity is at
least `matchingNumber (tutteGraph J b lam) - ∑ e ∈ J.edgeFinset, lam e`. -/
theorem tutte_exists_bMatching_ge {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) (b : W → ℕ) (lam : Sym2 W → ℕ)
    (hb_pos : ∀ v : W, 0 < b v) :
    ∃ f : Sym2 W → ℕ, IsBMatching J b lam f ∧
      matchingNumber (tutteGraph J b lam) - ∑ e ∈ J.edgeFinset, lam e ≤ ∑ e ∈ J.edgeFinset, f e := by
  let H := tutteGraph J b lam
  obtain ⟨M, hM, hMcard⟩ := exists_isMaxMatching H
  let isUsed (e : {e : Sym2 W // e ∈ J.edgeFinset}) (k : Fin (lam e.1)) : Prop :=
    IsCovered M (Sum.inr ⟨e, false, k⟩) ∧ IsCovered M (Sum.inr ⟨e, true, k⟩) ∧
    s(Sum.inr ⟨e, false, k⟩, Sum.inr ⟨e, true, k⟩) ∉ M
  let usedSet (e : Sym2 W) : Finset (Fin (lam e)) :=
    if he : e ∈ J.edgeFinset then (Finset.univ : Finset (Fin (lam e))).filter (isUsed ⟨e, he⟩) else ∅
  let f : Sym2 W → ℕ := fun e => (usedSet e).card
  have hf_bm : IsBMatching J b lam f := by
    refine ⟨fun e he => by dsimp only [f, usedSet]; rw [dite_eq_right he]; rfl,
      fun e he => by
        dsimp only [f, usedSet]; rw [dite_eq_left he]
        exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]),
      fun v => ?_⟩
    let S_v := (incidentEdges J v).sigma usedSet
    have hSv_card : S_v.card = ∑ e ∈ incidentEdges J v, f e := Finset.card_sigma _ _
    rw [← hSv_card, ← Finset.card_fin (b v)]
    have hpartner : ∀ p ∈ S_v, ∃ i : Fin (b v),
        ∃ (he : p.1 ∈ J.edgeFinset) (s : Bool),
          s(Sum.inl ⟨v, i⟩, Sum.inr ⟨⟨p.1, he⟩, s, p.2⟩) ∈ M := by
      intro p hp
      obtain ⟨hpI, hp2⟩ := Finset.mem_sigma.mp hp
      let e' : {e : Sym2 W // e ∈ J.edgeFinset} := ⟨p.1, (mem_incidentEdges.mp hpI).1⟩
      have hs_spec : edgeEnd e' _ = v :=
        ((mem_edge_iff_exists_side e' v).mp (mem_incidentEdges.mp hpI).2).choose_spec
      let s : Bool := ((mem_edge_iff_exists_side e' v).mp (mem_incidentEdges.mp hpI).2).choose
      dsimp only [usedSet] at hp2
      rw [dite_eq_left e'.2] at hp2
      obtain ⟨hcovF, hcovT, hno_mid⟩ := (Finset.mem_filter.mp hp2).2
      have hcov : IsCovered M (Sum.inr ⟨e', s, p.2⟩) := by cases s <;> [exact hcovF; exact hcovT]
      obtain ⟨w, hwM, _⟩ := hM.exists_partner hcov
      have hadj := mem_edgeFinset_adj.mp (hM.1 hwM)
      cases w with
      | inr q =>
        rcases q with ⟨e'', s'', k''⟩
        generalize hs_val : s = sb at hadj hwM hno_mid ⊢
        obtain ⟨he, hk, hs⟩ := hadj; subst he
        have hk' : k'' = p.2 := Fin.ext hk.symm
        have hs' : s'' = !sb := by cases sb <;> cases s'' <;> first | rfl | exact absurd rfl hs
        rw [hk', hs'] at hwM
        have hnm : s(Sum.inr ⟨e', false, p.2⟩, Sum.inr ⟨e', true, p.2⟩) ∉ M := hno_mid
        cases sb
        · rw [Bool.not_false] at hwM; exact absurd hwM hnm
        · rw [Bool.not_true, Sym2.eq_swap] at hwM; exact absurd hwM hnm
      | inl q =>
        rcases q with ⟨qv, qi⟩
        have heq_v : edgeEnd e' s = qv := hadj
        have hqv : qv = v := heq_v.symm.trans hs_spec
        subst hqv
        exact ⟨qi, e'.2, s, by rwa [Sym2.eq_swap]⟩
    refine Finset.card_le_card_of_injOn
      (fun p => if hp : p ∈ S_v then (hpartner p hp).choose else ⟨0, hb_pos v⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        dsimp only at heq
        rw [dite_eq_left (Finset.mem_coe.mp hp₁), dite_eq_left (Finset.mem_coe.mp hp₂)] at heq
        obtain ⟨he1, s1, hm1⟩ := (hpartner p₁ hp₁).choose_spec
        obtain ⟨he2, s2, hm2⟩ := (hpartner p₂ hp₂).choose_spec
        rw [heq] at hm1
        have hedge := hM.edge_unique hm1 hm2 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        rcases Sym2.eq_iff.mp hedge with ⟨_, hr⟩ | ⟨hl, _⟩
        · have hq := Sum.inr.inj hr
          have he : p₁.1 = p₂.1 := congrArg (fun x => x.1.1) hq
          rcases p₁ with ⟨e₁, k₁⟩; rcases p₂ with ⟨e₂, k₂⟩
          dsimp only at he hq; subst he
          exact Sigma.ext rfl (heq_of_eq (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hq).2)).2)
        · cases hl)
  have hM_le : M.card ≤ ∑ e ∈ J.edgeFinset, (lam e + f e) := by
    let part (e : {e : Sym2 W // e ∈ J.edgeFinset}) (k : Fin (lam e.1)) : Finset (Sym2 (TutteVert J b lam)) :=
      M.filter fun g => Sum.inr ⟨e, false, k⟩ ∈ g ∨ Sum.inr ⟨e, true, k⟩ ∈ g
    have hcov_M : M = J.edgeFinset.attach.biUnion fun e =>
        (Finset.univ : Finset (Fin (lam e.1))).biUnion (part e) := by
      ext g; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_univ, part, Finset.mem_filter]
      constructor
      · intro hg
        induction g using Sym2.ind with | h a c =>
        have hadj := mem_edgeFinset_adj.mp (hM.1 hg)
        cases a with
        | inl _ => cases c with
          | inl _ => exact False.elim hadj
          | inr q => rcases q with ⟨e, s, k⟩; exact ⟨e, k, hg, by cases s <;> simp⟩
        | inr q => rcases q with ⟨e, s, k⟩; exact ⟨e, k, hg, by cases s <;> simp⟩
      · rintro ⟨_, _, hg, _⟩; exact hg
    have hpart_le : ∀ (e : {e : Sym2 W // e ∈ J.edgeFinset}) (k : Fin (lam e.1)),
        (part e k).card ≤ if isUsed e k then 2 else 1 := by
      intro e k
      by_cases hu : isUsed e k
      · rw [ite_eq_left hu]
        have hsub : part e k ⊆ M.filter (fun g => Sum.inr ⟨e, false, k⟩ ∈ g) ∪
            M.filter (fun g => Sum.inr ⟨e, true, k⟩ ∈ g) := fun g hg => by
          simp only [part, Finset.mem_filter] at hg
          rcases hg with ⟨hgM, h | h⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hgM, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hgM, h⟩)
        calc (part e k).card ≤ (M.filter (fun g => Sum.inr ⟨e, false, k⟩ ∈ g)).card +
              (M.filter (fun g => Sum.inr ⟨e, true, k⟩ ∈ g)).card :=
              (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          _ ≤ 1 + 1 := Nat.add_le_add (hM.2 _) (hM.2 _)
      · rw [ite_eq_right hu]
        dsimp only [isUsed] at hu
        by_cases hmid : s(Sum.inr ⟨e, false, k⟩, Sum.inr ⟨e, true, k⟩) ∈ M
        · have heq : part e k = {s(Sum.inr ⟨e, false, k⟩, Sum.inr ⟨e, true, k⟩)} := by
            ext g; simp only [part, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hgM, hF | hT⟩
              · exact hM.edge_unique hgM hmid hF (Sym2.mem_mk_left _ _)
              · exact hM.edge_unique hgM hmid hT (Sym2.mem_mk_right _ _)
            · rintro rfl; exact ⟨hmid, Or.inl (Sym2.mem_mk_left _ _)⟩
          rw [heq, Finset.card_singleton]
        · by_cases hF : IsCovered M (Sum.inr ⟨e, false, k⟩)
          · have hT : ¬ IsCovered M (Sum.inr ⟨e, true, k⟩) := fun hT => hu ⟨hF, hT, hmid⟩
            have hsub : part e k ⊆ M.filter (fun g => Sum.inr ⟨e, false, k⟩ ∈ g) := fun g hg => by
              simp only [part, Finset.mem_filter] at hg
              rcases hg with ⟨hgM, h1 | h2⟩
              · exact Finset.mem_filter.mpr ⟨hgM, h1⟩
              · exact absurd ⟨g, hgM, h2⟩ hT
            exact (Finset.card_le_card hsub).trans (hM.2 _)
          · have hsub : part e k ⊆ M.filter (fun g => Sum.inr ⟨e, true, k⟩ ∈ g) := fun g hg => by
              simp only [part, Finset.mem_filter] at hg
              rcases hg with ⟨hgM, h1 | h2⟩
              · exact absurd ⟨g, hgM, h1⟩ hF
              · exact Finset.mem_filter.mpr ⟨hgM, h2⟩
            exact (Finset.card_le_card hsub).trans (hM.2 _)
    calc M.card = (J.edgeFinset.attach.biUnion fun e =>
          (Finset.univ : Finset (Fin (lam e.1))).biUnion (part e)).card := by rw [← hcov_M]
      _ ≤ ∑ e ∈ J.edgeFinset.attach, ((Finset.univ : Finset (Fin (lam e.1))).biUnion (part e)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ e ∈ J.edgeFinset.attach, ∑ k : Fin (lam e.1), (part e k).card :=
          Finset.sum_le_sum fun e _ => Finset.card_biUnion_le
      _ ≤ ∑ e ∈ J.edgeFinset.attach, ∑ k : Fin (lam e.1), (if isUsed e k then 2 else 1) :=
          Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun k _ => hpart_le e k
      _ = ∑ e ∈ J.edgeFinset.attach, (lam e.1 + f e.1) :=
          Finset.sum_congr rfl fun e _ => by
            have : ∑ k : Fin (lam e.1), (if isUsed e k then 2 else 1) =
                ∑ k : Fin (lam e.1), (1 + if isUsed e k then 1 else 0) :=
              Finset.sum_congr rfl fun k _ => by split_ifs <;> omega
            rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
            congr 1
            dsimp only [f, usedSet]; rw [dite_eq_left e.2]
            convert (Finset.card_filter (isUsed e) (Finset.univ : Finset (Fin (lam e.1)))).symm
      _ = ∑ e ∈ J.edgeFinset, (lam e + f e) := Finset.sum_attach J.edgeFinset (fun e => lam e + f e)
  rw [Finset.sum_add_distrib] at hM_le
  exact ⟨f, hf_bm, by have h : M.card = matchingNumber (tutteGraph J b lam) := hMcard; omega⟩


/-- **Cardinality Capacitated `b`-Matching Tutte–Berge Min-Max Duality:**
For every finite simple graph `G`, positive vertex capacities `b : W → ℕ`, and edge-positive
capacities `u : Sym2 W → ℕ`, there simultaneously exist an optimal `(b, u)`-matching `f` and
disjoint vertex sets `S, T ⊆ W` attaining the exact Tutte–Berge cardinality barrier
`2 * ∑ e ∈ G.edgeFinset, f e = 2 * b(S) + 2 * u(E[T]) + ∑ K, (valK - [Odd valK])`,
where `valK = b(K) + u(E(K, T))` for each connected component `K` of `G - (S ∪ T)`. -/
theorem tutte_bMatching_cardinality_duality {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (b : W → ℕ) (u : Sym2 W → ℕ)
    (hb_pos : ∀ v : W, 0 < b v) (hu_pos : ∀ e ∈ G.edgeFinset, 0 < u e) :
    ∃ (f : Sym2 W → ℕ) (S T : Finset W),
      IsBMatching G b u f ∧
      Disjoint S T ∧
      (∀ f' : Sym2 W → ℕ, IsBMatching G b u f' →
        ∑ e ∈ G.edgeFinset, f' e ≤ ∑ e ∈ G.edgeFinset, f e) ∧
      ∑ e ∈ G.edgeFinset, f e = matchingNumber (tutteGraph G b u) - ∑ e ∈ G.edgeFinset, u e ∧
      2 * (∑ e ∈ G.edgeFinset, f e) =
        2 * (∑ v ∈ S, b v) + 2 * (∑ e ∈ innerEdges G T, u e) +
        ∑ K : (deleteVerts G (S ∪ T)).ConnectedComponent,
          let UK := (compVerts (deleteVerts G (S ∪ T)) K).image Subtype.val
          let valK := ∑ v ∈ UK, b v + ∑ e ∈ betweenEdges G UK T, u e
          if Odd valK then valK - 1 else valK := by
  obtain ⟨S, T, fmax, hST, hfmax_eq, hupper, hbarrier⟩ :=
    tutte_bMatching_barrier G b u hb_pos hu_pos
  obtain ⟨f, hf_bm, hlower⟩ := tutte_exists_bMatching_ge G b u hb_pos
  have hf_eq : ∑ e ∈ G.edgeFinset, f e = fmax := le_antisymm (hupper f hf_bm) (hfmax_eq ▸ hlower)
  exact ⟨f, S, T, hf_bm, hST, fun f' hf' => hf_eq ▸ hupper f' hf', hf_eq.trans hfmax_eq,
    hf_eq ▸ hbarrier⟩

end CapacitatedBMatchings

/-! ## Section 6: Petersen's Theorem (1891) -/

section PetersenTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cut characterization of bridgelessness: a finite simple graph has no bridge edge if and only
if no vertex subset has a cut of size exactly `1`. -/
theorem isBridgeless_iff_cutEdges_card_ne_one (G : SimpleGraph V) :
    (∀ e ∈ G.edgeSet, ¬G.IsBridge e) ↔ ∀ S : Finset V, (cutEdges G S).card ≠ 1 := by
  constructor
  · intro hnob S hcard
    obtain ⟨e, heq⟩ := Finset.card_eq_one.mp hcard
    have he_mem : e ∈ cutEdges G S := by rw [heq]; exact Finset.mem_singleton_self e
    obtain ⟨heG, u, huS, v, hvS, rfl⟩ := mem_cutEdges.mp he_mem
    have heSet : s(u, v) ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp heG
    apply hnob s(u, v) heSet
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    obtain ⟨w⟩ := hreach
    have hstay : ∀ {x y : V} (p : (G.deleteEdges {s(u, v)}).Walk x y), x ∈ S → y ∈ S := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro haS
        apply ih
        by_contra hbS
        have hdel : G.Adj a b ∧ s(a, b) ≠ s(u, v) := by
          simpa [SimpleGraph.deleteEdges_adj] using hab
        have hcut : s(a, b) ∈ cutEdges G S :=
          mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr hdel.1, a, haS, b, hbS, rfl⟩
        rw [heq, Finset.mem_singleton] at hcut
        exact hdel.2 hcut
    exact hvS (hstay w huS)
  · intro hne e heSet hbr
    induction e using Sym2.ind with | h u v =>
    have hadj : G.Adj u v := heSet
    let H : SimpleGraph V := G.deleteEdges {s(u, v)}
    let S : Finset V := compVerts H (H.connectedComponentMk u)
    have huS : u ∈ S := mem_compVerts.mpr rfl
    have hvS : v ∉ S := by
      intro hv
      have hreach : H.Reachable u v :=
        (SimpleGraph.ConnectedComponent.exact (mem_compVerts.mp hv)).symm
      exact (SimpleGraph.isBridge_iff.mp hbr) hreach
    have hcut_eq : cutEdges G S = {s(u, v)} := by
      ext f
      simp only [Finset.mem_singleton]
      constructor
      · intro hf
        obtain ⟨hfG, a, haS, b, hbS, rfl⟩ := mem_cutEdges.mp hf
        by_contra hneq
        have hadjH : H.Adj a b := by
          simp only [H, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨mem_edgeFinset_adj.mp hfG, hneq⟩
        have hsame : H.connectedComponentMk a = H.connectedComponentMk b := adj_same_comp hadjH
        exact hbS (mem_compVerts.mpr (hsame.symm.trans (mem_compVerts.mp haS)))
      · rintro rfl
        exact mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr hadj, u, huS, v, hvS, rfl⟩
    exact hne S (by rw [hcut_eq, Finset.card_singleton])

/-- **Petersen's Theorem (1891):** Every finite bridgeless 3-regular simple graph has a perfect
matching. -/
theorem bridgeless_cubic_hasPerfectMatching (G : SimpleGraph V)
    (hreg : ∀ v : V, G.degree v = 3)
    (hnob : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) :
    HasPerfectMatching G := by
  have hcut_ne_one := (isBridgeless_iff_cutEdges_card_ne_one G).mp hnob
  rw [hasPerfectMatching_iff_tutte]
  intro U
  let H := deleteVerts G U
  let OddC : Finset H.ConnectedComponent :=
    Finset.univ.filter (fun C : H.ConnectedComponent => Odd (compVerts H C).card)
  let lift : H.ConnectedComponent → Finset V :=
    fun C => (compVerts H C).map ⟨Subtype.val, Subtype.val_injective⟩
  have hlift_card : ∀ C, (lift C).card = (compVerts H C).card := fun C =>
    Finset.card_map _
  have hlift_disj_U : ∀ C, Disjoint (lift C) U := by
    intro C
    rw [Finset.disjoint_left]
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
    exact x.2
  have hlift_disj : ∀ {C₁ C₂}, C₁ ≠ C₂ → Disjoint (lift C₁) (lift C₂) := by
    intro C₁ C₂ hne
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_map.mp h2
    have hx : x₁ = x₂ := Subtype.ext heq.symm
    subst hx
    exact Finset.disjoint_left.mp (compVerts_disjoint hne) hx₁ hx₂
  have hcut_to_U : ∀ C, ∀ e ∈ cutEdges G (lift C),
      ∃ a ∈ lift C, ∃ u ∈ U, e = s(a, u) := by
    intro C e he
    obtain ⟨heG, a, haC, b, hbC, rfl⟩ := mem_cutEdges.mp he
    refine ⟨a, haC, b, ?_, rfl⟩
    by_contra hbU
    obtain ⟨xa, hxa, rfl⟩ := Finset.mem_map.mp haC
    have hadjH : H.Adj xa ⟨b, hbU⟩ := (deleteVerts_adj G U xa ⟨b, hbU⟩).mpr (mem_edgeFinset_adj.mp heG)
    have hxb : (⟨b, hbU⟩ : {v : V // v ∉ U}) ∈ compVerts H C :=
      mem_compVerts.mpr ((adj_same_comp hadjH).symm.trans (mem_compVerts.mp hxa))
    exact hbC (Finset.mem_map.mpr ⟨⟨b, hbU⟩, hxb, rfl⟩)
  have hcut_sub : ∀ C, cutEdges G (lift C) ⊆ cutEdges G U := by
    intro C e he
    obtain ⟨a, haC, u, huU, rfl⟩ := hcut_to_U C e he
    have haU : a ∉ U := Finset.disjoint_left.mp (hlift_disj_U C) haC
    exact mem_cutEdges.mpr ⟨(mem_cutEdges.mp he).1, u, huU, a, haU, Sym2.eq_swap⟩
  have hcut_disj : (OddC : Set H.ConnectedComponent).PairwiseDisjoint
      (fun C => cutEdges G (lift C)) := by
    intro C₁ _ C₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨a₁, ha₁, u₁, hu₁, he₁⟩ := hcut_to_U C₁ e h1
    obtain ⟨a₂, ha₂, u₂, hu₂, he₂⟩ := hcut_to_U C₂ e h2
    rcases Sym2.eq_iff.mp (he₁.symm.trans he₂) with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Finset.disjoint_left.mp (hlift_disj hne) ha₁ ha₂
    · exact Finset.disjoint_left.mp (hlift_disj_U C₁) ha₁ hu₂
  have hge3 : ∀ C ∈ OddC, 3 ≤ (cutEdges G (lift C)).card := by
    intro C hC
    have hodd : Odd (lift C).card := by
      rw [hlift_card]; exact (Finset.mem_filter.mp hC).2
    have hhand := sum_incident_eq_two_inner_add_cut G (lift C) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hhand
    have hlhs : ∑ v ∈ lift C, (incidentEdges G v).card = 3 * (lift C).card := by
      calc ∑ v ∈ lift C, (incidentEdges G v).card
          = ∑ _v ∈ lift C, 3 := Finset.sum_congr rfl fun v _ => by
              rw [incidentEdges, card_filter_eq_degree_of_edgeSet rfl v, hreg v]
        _ = 3 * (lift C).card := by simp [mul_comm]
    rw [hlhs] at hhand
    have hne1 := hcut_ne_one (lift C)
    obtain ⟨k, hk⟩ := hodd
    omega
  have hsum_le : 3 * oddComponents H ≤ (cutEdges G U).card := by
    calc 3 * oddComponents H
        = ∑ _C ∈ OddC, 3 := by simp [oddComponents, OddC, mul_comm]
      _ ≤ ∑ C ∈ OddC, (cutEdges G (lift C)).card := Finset.sum_le_sum hge3
      _ = (OddC.biUnion (fun C => cutEdges G (lift C))).card :=
          (Finset.card_biUnion hcut_disj).symm
      _ ≤ (cutEdges G U).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun C _ => hcut_sub C)
  have hcutU_le : (cutEdges G U).card ≤ 3 * U.card := by
    have hhand := sum_incident_eq_two_inner_add_cut G U (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hhand
    have hlhs : ∑ v ∈ U, (incidentEdges G v).card = 3 * U.card := by
      calc ∑ v ∈ U, (incidentEdges G v).card
          = ∑ _v ∈ U, 3 := Finset.sum_congr rfl fun v _ => by
              rw [incidentEdges, card_filter_eq_degree_of_edgeSet rfl v, hreg v]
        _ = 3 * U.card := by simp [mul_comm]
    omega
  change oddComponents H ≤ U.card
  omega

/-- **Regular Odd-Cut Fractional Perfect Matching:**
in any finite `d`-regular simple graph (`d > 0`) where every odd vertex cut has size at least `d`,
the uniform edge vector `x ≡ 1 / d` on `G.edgeFinset` lies in Edmonds's perfect matching polytope. -/
theorem regular_oddCut_uniform_inPMPolytope (G : SimpleGraph V) {d : ℕ} (hd : 0 < d)
    (hreg : ∀ v : V, G.degree v = d)
    (hodd : ∀ U : Finset V, Odd U.card → d ≤ (cutEdges G U).card) :
    InPMPolytope G (fun e => if e ∈ G.edgeFinset then (d : ℝ)⁻¹ else 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨fun e => by dsimp only; split_ifs <;> positivity,
    fun e he => by simp [he],
    fun v => ?_, fun U hUo => ?_⟩
  · have hsum : ∑ e ∈ incidentEdges G v, (if e ∈ G.edgeFinset then (d : ℝ)⁻¹ else 0) =
        ((incidentEdges G v).card : ℝ) * (d : ℝ)⁻¹ := by
      calc ∑ e ∈ incidentEdges G v, (if e ∈ G.edgeFinset then (d : ℝ)⁻¹ else 0)
          = ∑ _e ∈ incidentEdges G v, (d : ℝ)⁻¹ :=
              Finset.sum_congr rfl fun e he => by simp [(mem_incidentEdges.mp he).1]
        _ = ((incidentEdges G v).card : ℝ) * (d : ℝ)⁻¹ := by simp [nsmul_eq_mul]
    rw [hsum, incidentEdges, card_filter_eq_degree_of_edgeSet rfl v, hreg v]
    exact mul_inv_cancel₀ (ne_of_gt hd_pos)
  · have hsum : ∑ e ∈ cutEdges G U, (if e ∈ G.edgeFinset then (d : ℝ)⁻¹ else 0) =
        ((cutEdges G U).card : ℝ) * (d : ℝ)⁻¹ := by
      calc ∑ e ∈ cutEdges G U, (if e ∈ G.edgeFinset then (d : ℝ)⁻¹ else 0)
          = ∑ _e ∈ cutEdges G U, (d : ℝ)⁻¹ :=
              Finset.sum_congr rfl fun e he => by simp [(mem_cutEdges.mp he).1]
        _ = ((cutEdges G U).card : ℝ) * (d : ℝ)⁻¹ := by simp [nsmul_eq_mul]
    rw [hsum]
    have hle : (d : ℝ) ≤ ((cutEdges G U).card : ℝ) := Nat.cast_le.mpr (hodd U hUo)
    calc (1 : ℝ) = (d : ℝ) * (d : ℝ)⁻¹ := (mul_inv_cancel₀ (ne_of_gt hd_pos)).symm
      _ ≤ ((cutEdges G U).card : ℝ) * (d : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (le_of_lt hd_pos))

/-- **Regular Odd-Cut Perfect-Matching Convex Decomposition:**
every finite `d`-regular simple graph (`d > 0`) whose odd cuts all have size `≥ d` supports a
convex combination of perfect matchings with uniform edge marginals `1 / d`. -/
theorem regular_oddCut_isConvCombOfPM (G : SimpleGraph V) {d : ℕ} (hd : 0 < d)
    (hreg : ∀ v : V, G.degree v = d)
    (hodd : ∀ U : Finset V, Odd U.card → d ≤ (cutEdges G U).card) :
    IsConvCombOfPM G (fun e => if e ∈ G.edgeFinset then (d : ℝ)⁻¹ else 0) :=
  mem_conv_perfectMatchings_of_inPMPolytope V G _
    (regular_oddCut_uniform_inPMPolytope G hd hreg hodd)

/-- **Regular Odd-Cut Perfect-Matching Upper-Weight Bound:**
in every finite `d`-regular simple graph (`d > 0`) where every odd cut has size `≥ d`, for EVERY
real edge-weight function `w : Sym2 V → ℝ` (arbitrary sign!), there exists a perfect matching `M`
with `matchingWeight w M ≥ (∑ e ∈ G.edgeFinset, w e) / d`. -/
theorem regular_oddCut_exists_perfectMatching_weight_ge (G : SimpleGraph V) {d : ℕ} (hd : 0 < d)
    (hreg : ∀ v : V, G.degree v = d)
    (hodd : ∀ U : Finset V, Odd U.card → d ≤ (cutEdges G U).card)
    (w : Sym2 V → ℝ) :
    ∃ M : Finset (Sym2 V), IsPerfectMatching G M ∧
      (∑ e ∈ G.edgeFinset, w e) / (d : ℝ) ≤ matchingWeight w M := by
  obtain ⟨L, hL, hsum, hval⟩ := regular_oddCut_isConvCombOfPM G hd hreg hodd
  have hL_ne : L ≠ [] := by
    intro hnil; rw [hnil] at hsum; norm_num at hsum
  have hlin : (L.map (fun p => p.1 * matchingWeight w p.2)).sum =
      (∑ e ∈ G.edgeFinset, w e) / (d : ℝ) := by
    have h1 : (L.map (fun p => p.1 * matchingWeight w p.2)).sum =
        ∑ e ∈ G.edgeFinset, w e * (L.map (fun p => p.1 * matchingIndicator p.2 e)).sum := by
      clear hsum hval hL_ne
      induction L with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib,
          ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
        congr 1
        rw [← fracMatchingWeight_indicator (hL p (by simp)).2.1.1]
        dsimp only [fracMatchingWeight]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring
    rw [h1]
    calc ∑ e ∈ G.edgeFinset, w e * (L.map (fun p => p.1 * matchingIndicator p.2 e)).sum
        = ∑ e ∈ G.edgeFinset, w e * (d : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun e he => by rw [hval e]; simp [he]
      _ = (∑ e ∈ G.edgeFinset, w e) / (d : ℝ) := by
            rw [← Finset.sum_mul, div_eq_mul_inv]
  -- Pick a term in `L` attaining at least the convex-combination average.
  have hex : ∃ p ∈ L, (∑ e ∈ G.edgeFinset, w e) / (d : ℝ) ≤ matchingWeight w p.2 := by
    by_contra hlt
    push Not at hlt
    have hstrict : ∀ (Mlist : List (ℝ × Finset (Sym2 V))),
        (∀ p ∈ Mlist, 0 ≤ p.1 ∧ matchingWeight w p.2 < (∑ e ∈ G.edgeFinset, w e) / (d : ℝ)) →
        0 < (Mlist.map Prod.fst).sum →
        (Mlist.map (fun p => p.1 * matchingWeight w p.2)).sum <
          (Mlist.map Prod.fst).sum * ((∑ e ∈ G.edgeFinset, w e) / (d : ℝ)) := by
      intro Mlist
      induction Mlist with
      | nil => intro _ hpos; simp at hpos
      | cons p ps ih =>
        intro hp hpos
        simp only [List.map_cons, List.sum_cons] at hpos ⊢
        have hp0 := (hp p (by simp)).1
        have hplt := (hp p (by simp)).2
        have hps := fun q hq => hp q (List.mem_cons_of_mem _ hq)
        have hps_nn : 0 ≤ (ps.map Prod.fst).sum :=
          List.sum_nonneg fun r hr => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
            exact (hps q hq).1
        have hps_le : ∀ (L' : List (ℝ × Finset (Sym2 V))),
            (∀ q ∈ L', 0 ≤ q.1 ∧ matchingWeight w q.2 < (∑ e ∈ G.edgeFinset, w e) / (d : ℝ)) →
            (L'.map (fun q => q.1 * matchingWeight w q.2)).sum ≤
              (L'.map Prod.fst).sum * ((∑ e ∈ G.edgeFinset, w e) / (d : ℝ)) := by
          intro L'
          induction L' with
          | nil => intro _; simp
          | cons q qs ih2 =>
            intro hq
            simp only [List.map_cons, List.sum_cons, add_mul]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (le_of_lt (hq q (by simp)).2) (hq q (by simp)).1)
              (ih2 fun r hr => hq r (List.mem_cons_of_mem _ hr))
        have hps_le' := hps_le ps hps
        by_cases hp_pos : 0 < p.1
        · have h1 : p.1 * matchingWeight w p.2 < p.1 * ((∑ e ∈ G.edgeFinset, w e) / (d : ℝ)) :=
            mul_lt_mul_of_pos_left hplt hp_pos
          linarith
        · have hp_zero : p.1 = 0 := le_antisymm (le_of_not_gt hp_pos) hp0
          have hps_pos : 0 < (ps.map Prod.fst).sum := by linarith
          have h2 := ih hps hps_pos
          rw [hp_zero]; linarith
    have hlt' := hstrict L (fun p hp => ⟨(hL p hp).1, hlt p hp⟩) (by rw [hsum]; norm_num)
    rw [hlin, hsum, one_mul] at hlt'
    exact lt_irrefl _ hlt'
  obtain ⟨p, hpL, hpw⟩ := hex
  exact ⟨p.2, (hL p hpL).2, hpw⟩

/-- **Regular Odd-Cut Perfect-Matching Lower-Weight Bound:**
in every finite `d`-regular simple graph (`d > 0`) where every odd cut has size `≥ d`, for EVERY
real edge-weight function `w : Sym2 V → ℝ`, there exists a perfect matching `M` with
`matchingWeight w M ≤ (∑ e ∈ G.edgeFinset, w e) / d`. -/
theorem regular_oddCut_exists_perfectMatching_weight_le (G : SimpleGraph V) {d : ℕ} (hd : 0 < d)
    (hreg : ∀ v : V, G.degree v = d)
    (hodd : ∀ U : Finset V, Odd U.card → d ≤ (cutEdges G U).card)
    (w : Sym2 V → ℝ) :
    ∃ M : Finset (Sym2 V), IsPerfectMatching G M ∧
      matchingWeight w M ≤ (∑ e ∈ G.edgeFinset, w e) / (d : ℝ) := by
  obtain ⟨M, hM, hge⟩ :=
    regular_oddCut_exists_perfectMatching_weight_ge G hd hreg hodd (fun e => -w e)
  refine ⟨M, hM, ?_⟩
  simp only [matchingWeight, Finset.sum_neg_distrib, neg_div] at hge ⊢
  linarith

/-- Corollary: every finite `d`-regular simple graph (`d > 0`) whose odd cuts all have size `≥ d`
admits a perfect matching. -/
theorem regular_oddCut_hasPerfectMatching (G : SimpleGraph V) {d : ℕ} (hd : 0 < d)
    (hreg : ∀ v : V, G.degree v = d)
    (hodd : ∀ U : Finset V, Odd U.card → d ≤ (cutEdges G U).card) :
    HasPerfectMatching G := by
  obtain ⟨M, hM, _⟩ := regular_oddCut_exists_perfectMatching_weight_ge G hd hreg hodd (fun _ => 0)
  exact ⟨M, hM⟩

/-- **Weighted Petersen's Theorem:**
every finite bridgeless 3-regular simple graph admits a perfect matching of weight at least
`(∑ e ∈ G.edgeFinset, w e) / 3` (and another of weight at most `(∑ e ∈ G.edgeFinset, w e) / 3`)
for every real edge-weight function `w : Sym2 V → ℝ`. -/
theorem bridgeless_cubic_exists_perfectMatching_weight_ge (G : SimpleGraph V)
    (hreg : ∀ v : V, G.degree v = 3)
    (hnob : ∀ e ∈ G.edgeSet, ¬G.IsBridge e)
    (w : Sym2 V → ℝ) :
    ∃ M : Finset (Sym2 V), IsPerfectMatching G M ∧
      (∑ e ∈ G.edgeFinset, w e) / 3 ≤ matchingWeight w M := by
  have hne1 := (isBridgeless_iff_cutEdges_card_ne_one G).mp hnob
  have hodd : ∀ U : Finset V, Odd U.card → 3 ≤ (cutEdges G U).card := by
    intro U hUo
    have hhand := sum_incident_eq_two_inner_add_cut G U (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hhand
    have hlhs : ∑ v ∈ U, (incidentEdges G v).card = 3 * U.card := by
      calc ∑ v ∈ U, (incidentEdges G v).card
          = ∑ _v ∈ U, 3 := Finset.sum_congr rfl fun v _ => by
              rw [incidentEdges, card_filter_eq_degree_of_edgeSet rfl v, hreg v]
        _ = 3 * U.card := by simp [mul_comm]
    rw [hlhs] at hhand
    have h1 := hne1 U
    obtain ⟨k, hk⟩ := hUo
    omega
  simpa using regular_oddCut_exists_perfectMatching_weight_ge G (by decide : 0 < 3) hreg hodd w

theorem bridgeless_cubic_exists_perfectMatching_weight_le (G : SimpleGraph V)
    (hreg : ∀ v : V, G.degree v = 3)
    (hnob : ∀ e ∈ G.edgeSet, ¬G.IsBridge e)
    (w : Sym2 V → ℝ) :
    ∃ M : Finset (Sym2 V), IsPerfectMatching G M ∧
      matchingWeight w M ≤ (∑ e ∈ G.edgeFinset, w e) / 3 := by
  obtain ⟨M, hM, hge⟩ := bridgeless_cubic_exists_perfectMatching_weight_ge G hreg hnob (fun e => -w e)
  refine ⟨M, hM, ?_⟩
  simp only [matchingWeight, Finset.sum_neg_distrib, neg_div] at hge ⊢
  linarith

end PetersenTheorem

end DATG.Core.BlossomMatching
