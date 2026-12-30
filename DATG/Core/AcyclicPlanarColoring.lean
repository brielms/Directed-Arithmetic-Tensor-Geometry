/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.PlanarDuality
import DATG.Core.MapContraction
import DATG.Core.Discharging
import DATG.Core.HoleRotation
import DATG.Core.DirectedTreewidth
import Mathlib.Tactic

/-!
# DATG.Core.AcyclicPlanarColoring — Undirected Acyclic Colorings, Orientation Bridges, Sparse Discharging & Planar Map Reductions

Pure, maximum-generality undirected acyclic graph coloring engine on `SimpleGraph` and
`PlanarDuality.CombMap`, built directly on `PlanarDuality`, `MapContraction`, `Discharging`,
`HoleRotation`, and `DirectedTreewidth`:

1. **Core Undirected Acyclic Coloring API, Structural Toolkit & Universal Orientation Bridges:**
   - `IsProperColoring`, `twoColorSubgraph`, `IsAcyclicColoring`, `HasAcyclicColoring`.
   - Exact equivalence between `IsAcyclicColoring`, Mathlib's `SimpleGraph.IsAcyclic` on every
     2-color induced subgraph (`isAcyclicColoring_iff_twoColor_isAcyclic`), and absence of
     bichromatic simple undirected cycles of length `≥ 3` (`isAcyclicColoring_iff_no_bichrom_cycle`).
   - Subgraph monotonicity (`HasAcyclicColoring.mono`), embedding/isomorphism invariance,
     color-palette monotonicity, universal clique-separator gluing (`of_clique_separator`),
     exact two-vertex identification pullback (`of_twoVertex_identification`), and single-vertex
     extension / safe recoloring lemmas.
   - Universal orientation bridges for every oriented graph `D` (`D.IsOriented`) underlying `G`:
     every 2-color forest is a DAG (`acyclicColoring_twoColor_forest_acyclic_orient`),
     directed acyclic `⌈k / 2⌉`-coloring (`hasAcyclicColoring_implies_directed_acyclicColoring`),
     random induced DAG of marginal `2 / k` (`hasAcyclicColoring_implies_randomDAG`), and
     fractional acyclic cover of weight `k / 2` (`hasAcyclicColoring_implies_fracAcyclicCover`).
2. **Forests, Partial `k`-Trees, `K₄`-Minor-Free & Bounded-Degree Graphs:**
   - `forest_hasAcyclicTwoColoring`: every finite forest is acyclically `2`-colorable.
   - `isPartialKTree_hasAcyclicColoring`: every finite partial `k`-tree is acyclically
     `(k + 1)`-colorable (`partialTwoTree_hasAcyclicThreeColoring`,
     `k4MinorFree_hasAcyclicThreeColoring`, `partialThreeTree_hasAcyclicFourColoring`).
   - `subcubic_hasAcyclicFourColoring`: every finite graph of maximum degree `≤ 3` is acyclically
     `4`-colorable (Grünbaum 1973), and `maxDeg_hasAcyclicColoring` (`χ_a ≤ (Δ - 1)² + 2`).
3. **Sparse & High-Girth Planar Acyclic Colorings via `Discharging`:**
   - `extend_acyclicColoring_deg3_all_le4_k5`: local `3`-vertex `5`-coloring extension lemma.
   - `mad_lt_eight_thirds_hasAcyclicThreeColoring` & `planar_girth8_hasAcyclicThreeColoring`.
   - `mad_lt_three_hasAcyclicFourColoring` & `planar_girth6_hasAcyclicFourColoring`.
4. **Planar `CombMap` Triangulation Completion, All-`k` Reducibility & Unconditional Planar
   Acyclic Coloring:**
   - Algebraic face-chord insertion (`addFaceChord`) and triangulation supergraph completion
     (`exists_triangulation_supergraph`).
   - All-`k` planar triangulation reducibility toolkit (minimum degree `≥ 4` for `k ≥ 4`,
     `4`-vertex neighbor degree `≥ k` for `k ≥ 5`, `5`-vertex `contractEdge` + algebraic
     Jordan-separation ring theorem for `k ≥ 6`, and no three consecutive `5`-neighbors for
     `k ≥ 7`).
   - Pure-kernel `RingWordAutomaton` (`decide +kernel`) degree-`7` certificate + `Discharging`
     cyclic slot-shift amortization yielding the unconditional general planar theorem
     `planar_combMap_hasAcyclicEightColoring` (Mitchem 1974), plus universal orientation
     corollaries into `HoleRotation` and `DirectedTreewidth`.
-/

namespace DATG.Core.AcyclicPlanarColoring

open scoped BigOperators Classical
open DATG.Core.PlanarDuality
open DATG.Core.MapContraction
open DATG.Core.Discharging
open DATG.Core.HoleRotation
open DATG.Core.DirectedTreewidth

/-! ## Section 1: Core Undirected Acyclic Coloring API, Structural Toolkit & Orientation Bridges -/

section CoreAPI

variable {V W : Type*}

/-- A proper `k`-coloring of a simple graph `G`: adjacent vertices receive distinct colors. -/
def IsProperColoring (G : SimpleGraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  ∀ u v : V, G.Adj u v → c u ≠ c v

/-- The subgraph of `G` induced by the union of color classes `a` and `b` under `c`. -/
def twoColorSubgraph (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) (a b : Fin k) :
    SimpleGraph {v : V // c v = a ∨ c v = b} :=
  inducedSubgraph G {v : V | c v = a ∨ c v = b}

/-- An undirected acyclic `k`-coloring of `G`: a proper `k`-coloring in which every 2-color
induced subgraph is a forest (`SimpleGraph.IsAcyclic`). -/
def IsAcyclicColoring (G : SimpleGraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  IsProperColoring G k c ∧ ∀ a b : Fin k, (twoColorSubgraph G c a b).IsAcyclic

/-- Existence of an undirected acyclic `k`-coloring of `G`. -/
def HasAcyclicColoring (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, IsAcyclicColoring G k c

/-- Direct characterization of `IsAcyclicColoring` via Mathlib's `SimpleGraph.IsAcyclic`. -/
theorem isAcyclicColoring_iff_twoColor_isAcyclic (G : SimpleGraph V) (k : ℕ) (c : V → Fin k) :
    IsAcyclicColoring G k c ↔
      IsProperColoring G k c ∧ ∀ a b : Fin k, (twoColorSubgraph G c a b).IsAcyclic :=
  Iff.rfl

/-! ### Equivalence Between `SimpleGraph.IsAcyclic` and Absence of `HasUndirCycleOfLen` -/

/-- Build a walk in `G` from a sequence of adjacent vertices `φ : Fin m → V` (`0 ≤ s ≤ m`). -/
private def walkOfSeq {G : SimpleGraph V} {m : ℕ} (φ : Fin m → V)
    (hadj : ∀ i : ℕ, (hi : i + 1 < m) → G.Adj (φ ⟨i, by omega⟩) (φ ⟨i + 1, hi⟩)) :
    ∀ (r : ℕ) (hr : r < m), G.Walk (φ ⟨0, by omega⟩) (φ ⟨r, hr⟩)
  | 0, _ => .nil
  | r + 1, hr =>
    (walkOfSeq φ hadj r (by omega)).concat (hadj r hr)

private lemma walkOfSeq_length {G : SimpleGraph V} {m : ℕ} (φ : Fin m → V)
    (hadj : ∀ i : ℕ, (hi : i + 1 < m) → G.Adj (φ ⟨i, by omega⟩) (φ ⟨i + 1, hi⟩)) :
    ∀ (r : ℕ) (hr : r < m), (walkOfSeq φ hadj r hr).length = r
  | 0, _ => rfl
  | r + 1, hr => by
    simp [walkOfSeq, SimpleGraph.Walk.length_concat, walkOfSeq_length φ hadj r (by omega)]

private lemma walkOfSeq_support {G : SimpleGraph V} {m : ℕ} (φ : Fin m → V)
    (hadj : ∀ i : ℕ, (hi : i + 1 < m) → G.Adj (φ ⟨i, by omega⟩) (φ ⟨i + 1, hi⟩)) :
    ∀ (r : ℕ) (hr : r < m),
      (walkOfSeq φ hadj r hr).support =
        List.ofFn (fun j : Fin (r + 1) => φ ⟨j.1, by omega⟩)
  | 0, _ => rfl
  | r + 1, hr => by
    rw [walkOfSeq, SimpleGraph.Walk.support_concat, walkOfSeq_support φ hadj r (by omega)]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_append, List.length_ofFn, List.length_singleton] at hi1
      simp only [List.length_ofFn] at hi2
      by_cases hlt : i < r + 1
      · rw [List.getElem_append_left (by simp only [List.length_ofFn]; omega)]
        simp only [List.getElem_ofFn]
      · have hieq : i = r + 1 := by omega
        rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn, List.getElem_singleton]
        congr 1
        exact Fin.ext hieq.symm

/-- Any simple undirected cycle `HasUndirCycleOfLen G m` (`m ≥ 3`) yields a Mathlib
`SimpleGraph.Walk.IsCycle` in `G`. -/
theorem not_isAcyclic_of_hasUndirCycleOfLen {G : SimpleGraph V} {m : ℕ}
    (hcyc : HasUndirCycleOfLen G m) : ¬ G.IsAcyclic := by
  rcases hcyc with ⟨hm3, φ, hstep⟩
  intro hacyc
  have hm0 : 0 < m := by omega
  have hadj_seq : ∀ i : ℕ, (hi : i + 1 < m) → G.Adj (φ ⟨i, by omega⟩) (φ ⟨i + 1, hi⟩) := by
    intro i hi
    have h := hstep ⟨i, by omega⟩
    simpa [Nat.mod_eq_of_lt hi] using h
  have hclose : G.Adj (φ ⟨m - 1, by omega⟩) (φ ⟨0, hm0⟩) := by
    have h := hstep ⟨m - 1, by omega⟩
    have hmod : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
    simpa [hmod] using h
  let p : G.Walk (φ ⟨0, hm0⟩) (φ ⟨0, hm0⟩) :=
    (walkOfSeq φ hadj_seq (m - 1) (by omega)).concat hclose
  have hlen : p.length = m := by
    simp only [p, SimpleGraph.Walk.length_concat, walkOfSeq_length]
    omega
  have hsup : p.support = (List.ofFn fun j : Fin m => φ j) ++ [φ ⟨0, hm0⟩] := by
    simp only [p, SimpleGraph.Walk.support_concat]
    rw [walkOfSeq_support φ hadj_seq (m - 1) (by omega)]
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
  have htail_eq : p.support.tail =
      (List.ofFn fun j : Fin (m - 1) => φ ⟨j.1 + 1, by omega⟩) ++ [φ ⟨0, hm0⟩] := by
    rw [hsup]
    have hof : (List.ofFn fun j : Fin m => φ j) =
        φ ⟨0, hm0⟩ :: (List.ofFn fun j : Fin (m - 1) => φ ⟨j.1 + 1, by omega⟩) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        cases i with
        | zero => simp
        | succ k => simp [List.getElem_ofFn]
    rw [hof, List.cons_append, List.tail_cons]
  have htail_nodup : p.support.tail.Nodup := by
    rw [htail_eq, List.nodup_append]
    refine ⟨?_, List.nodup_singleton _, ?_⟩
    · rw [List.nodup_ofFn]
      intro a b hab
      have hval : a.1 + 1 = b.1 + 1 := congrArg Fin.val (φ.injective hab)
      exact Fin.ext (by omega)
    · intro x hx y hy
      rw [List.mem_singleton.mp hy]
      rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
      intro heq
      have hval : j.1 + 1 = 0 := congrArg Fin.val (φ.injective heq)
      omega
  have hp_cyc : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, htail_nodup⟩
    · rw [SimpleGraph.Walk.isTrail_def]
      have hdart_edge : p.edges.length = m := by rw [SimpleGraph.Walk.length_edges, hlen]
      have hget_sup : ∀ i : ℕ, (hi : i < m) → p.support[i]'(by rw [SimpleGraph.Walk.length_support, hlen]; omega) =
          φ ⟨i, hi⟩ := by
        intro i hi
        have hlen1 : (List.ofFn fun j : Fin m => φ j).length = m := List.length_ofFn
        have h1 : ((List.ofFn fun j : Fin m => φ j) ++ [φ ⟨0, hm0⟩])[i]'(by simp; omega) = φ ⟨i, hi⟩ := by
          rw [List.getElem_append_left (by omega : i < (List.ofFn fun j : Fin m => φ j).length)]
          simp [List.getElem_ofFn]
        simpa [hsup] using h1
      have hget_sup_m : p.support[m]'(by rw [SimpleGraph.Walk.length_support, hlen]; omega) = φ ⟨0, hm0⟩ := by
        simp [hsup]
      have hedge_get : ∀ i : ℕ, (hi : i < m) →
          p.edges[i]'(by rw [hdart_edge]; exact hi) =
            s(φ ⟨i, hi⟩, φ ⟨(i + 1) % m, Nat.mod_lt _ hm0⟩) := by
        intro i hi
        have hzi := SimpleGraph.Walk.edges_eq_zipWith_support (p := p)
        have hget : p.edges[i]'(by rw [hdart_edge]; exact hi) =
            s(p.support[i]'(by rw [SimpleGraph.Walk.length_support, hlen]; omega),
              p.support[i + 1]'(by rw [SimpleGraph.Walk.length_support, hlen]; omega)) := by
          have hlen_s : p.support.length = m + 1 := by rw [SimpleGraph.Walk.length_support, hlen]
          have h1 := congrArg (fun l => l[i]?) hzi
          simp only [List.getElem?_eq_getElem (by rw [hdart_edge]; exact hi)] at h1
          have h2 : (List.zipWith (fun x y => s(x, y)) p.support p.support.tail)[i]? =
              some s(p.support[i]'(by omega), p.support[i + 1]'(by omega)) := by
            rw [List.getElem?_zipWith]
            have ha : p.support[i]? = some (p.support[i]'(by omega)) :=
              List.getElem?_eq_getElem (by omega)
            have hb : p.support.tail[i]? = some (p.support[i + 1]'(by omega)) := by
              rw [List.getElem?_tail]
              exact List.getElem?_eq_getElem (by omega)
            rw [ha, hb]
          exact Option.some.inj (h1.trans h2)
        rw [hget, hget_sup i hi]
        by_cases hlast : i + 1 = m
        · have hmod : (i + 1) % m = 0 := by rw [hlast, Nat.mod_self]
          have hs : p.support[i + 1]'(by rw [SimpleGraph.Walk.length_support, hlen]; omega) = φ ⟨0, hm0⟩ := by
            simpa [hlast] using hget_sup_m
          rw [hs]
          congr 1; exact congrArg φ (Fin.ext hmod.symm)
        · have hlt : i + 1 < m := by omega
          rw [hget_sup (i + 1) hlt]
          congr 1; exact congrArg φ (Fin.ext (Nat.mod_eq_of_lt hlt).symm)
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      have ha : a.1 < m := lt_of_lt_of_eq a.2 hdart_edge
      have hb : b.1 < m := lt_of_lt_of_eq b.2 hdart_edge
      dsimp only at hab
      rw [hedge_get a.1 ha, hedge_get b.1 hb, Sym2.eq_iff] at hab
      rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hval : (⟨a.1, ha⟩ : Fin m).1 = (⟨b.1, hb⟩ : Fin m).1 := congrArg Fin.val (φ.injective h1)
        exact Fin.ext hval
      · have hv1 : a.1 = (b.1 + 1) % m := congrArg Fin.val (φ.injective h1)
        have hv2 : (a.1 + 1) % m = b.1 := congrArg Fin.val (φ.injective h2)
        have hsum : (b.1 + 2) % m = b.1 := by
          have : (a.1 + 1) % m = ((b.1 + 1) % m + 1) % m := by rw [hv1]
          rw [Nat.mod_add_mod, add_assoc] at this
          exact this.symm.trans hv2
        by_cases hlt2 : b.1 + 2 < m
        · rw [Nat.mod_eq_of_lt hlt2] at hsum; omega
        · have hsub : (b.1 + 2) % m = b.1 + 2 - m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hsum; omega
    · intro hnil
      rw [hnil] at hlen
      simp at hlen
      omega
  exact hacyc p hp_cyc

/-- Any Mathlib `SimpleGraph.Walk.IsCycle` yields a `HasUndirCycleOfLen G p.length`. -/
theorem hasUndirCycleOfLen_of_isCycle {G : SimpleGraph V} {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) : HasUndirCycleOfLen G p.length := by
  have hm3 : 3 ≤ p.length := hp.three_le_length
  have hm0 : 0 < p.length := by omega
  have hsup_len : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  let φFun : Fin p.length → V := fun i => p.support[i.1]'(by omega)
  have hsup_head : p.support[0]'(by omega) = v := by
    have hhead : p.support.head (SimpleGraph.Walk.support_ne_nil p) = v :=
      SimpleGraph.Walk.head_support p
    rw [← List.head_eq_getElem_zero (SimpleGraph.Walk.support_ne_nil p)]
    exact hhead
  have hsup_last : p.support[p.length]'(by omega) = v := by
    have hlast : p.support.getLast (SimpleGraph.Walk.support_ne_nil p) = v :=
      SimpleGraph.Walk.getLast_support p
    have hge := List.getLast_eq_getElem (l := p.support) (SimpleGraph.Walk.support_ne_nil p)
    have hidx : p.support.length - 1 = p.length := by omega
    calc p.support[p.length]'(by omega)
        = p.support[p.support.length - 1]'(by omega) := by congr 1; omega
      _ = p.support.getLast (SimpleGraph.Walk.support_ne_nil p) := hge.symm
      _ = v := hlast
  have htail_nodup : p.support.tail.Nodup := hp.support_nodup
  have hφ_inj : Function.Injective φFun := by
    intro a b hab
    by_cases ha0 : a.1 = 0
    · by_cases hb0 : b.1 = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · exfalso
        have hb_eq : p.support.tail[b.1 - 1]'(by simp [hsup_len]; omega) =
            p.support.tail[p.length - 1]'(by simp [hsup_len]; omega) := by
          simp only [List.getElem_tail]
          have h1 : b.1 - 1 + 1 = b.1 := by omega
          have h2 : p.length - 1 + 1 = p.length := by omega
          have heq1 : p.support[b.1 - 1 + 1]'(by omega) = φFun b := by
            dsimp only [φFun]; congr 1
          have heq2 : p.support[p.length - 1 + 1]'(by omega) = v := by
            simpa only [h2] using hsup_last
          rw [heq1, heq2, ← hab]
          dsimp only [φFun]
          simpa only [ha0] using hsup_head
        have hidx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp htail_nodup)
          (a₁ := ⟨b.1 - 1, by simp [hsup_len]; omega⟩)
          (a₂ := ⟨p.length - 1, by simp [hsup_len]; omega⟩) hb_eq)
        dsimp only at hidx
        have := b.2; omega
    · by_cases hb0 : b.1 = 0
      · exfalso
        have ha_eq : p.support.tail[a.1 - 1]'(by simp [hsup_len]; omega) =
            p.support.tail[p.length - 1]'(by simp [hsup_len]; omega) := by
          simp only [List.getElem_tail]
          have h1 : a.1 - 1 + 1 = a.1 := by omega
          have h2 : p.length - 1 + 1 = p.length := by omega
          have heq1 : p.support[a.1 - 1 + 1]'(by omega) = φFun a := by
            dsimp only [φFun]; congr 1
          have heq2 : p.support[p.length - 1 + 1]'(by omega) = v := by
            simpa only [h2] using hsup_last
          rw [heq1, heq2, hab]
          dsimp only [φFun]
          simpa only [hb0] using hsup_head
        have hidx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp htail_nodup)
          (a₁ := ⟨a.1 - 1, by simp [hsup_len]; omega⟩)
          (a₂ := ⟨p.length - 1, by simp [hsup_len]; omega⟩) ha_eq)
        dsimp only at hidx
        have := a.2; omega
      · have hab' : p.support.tail[a.1 - 1]'(by simp [hsup_len]; omega) =
            p.support.tail[b.1 - 1]'(by simp [hsup_len]; omega) := by
          simp only [List.getElem_tail]
          have h1 : a.1 - 1 + 1 = a.1 := by omega
          have h2 : b.1 - 1 + 1 = b.1 := by omega
          simpa [φFun, h1, h2] using hab
        have hidx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp htail_nodup)
          (a₁ := ⟨a.1 - 1, by simp [hsup_len]; omega⟩)
          (a₂ := ⟨b.1 - 1, by simp [hsup_len]; omega⟩) hab')
        dsimp only at hidx
        exact Fin.ext (by omega)
  refine ⟨hm3, ⟨φFun, hφ_inj⟩, fun i => ?_⟩
  have hadj_step : G.Adj (p.support[i.1]'(by omega)) (p.support[i.1 + 1]'(by omega)) := by
    have hmem : s(p.support[i.1]'(by omega), p.support[i.1 + 1]'(by omega)) ∈ p.edges := by
      have hzi := SimpleGraph.Walk.edges_eq_zipWith_support (p := p)
      rw [hzi]
      have hlen_z : (List.zipWith (fun x y => s(x, y)) p.support p.support.tail).length = p.length := by
        rw [← hzi, SimpleGraph.Walk.length_edges]
      have hget := List.getElem_mem (l := List.zipWith (fun x y => s(x, y)) p.support p.support.tail)
        (n := i.1) (by rw [hlen_z]; exact i.2)
      simpa [List.getElem_zipWith, List.getElem_tail] using hget
    exact p.adj_of_mem_edges hmem
  change G.Adj (φFun i) (φFun ⟨(i.1 + 1) % p.length, Nat.mod_lt _ hm0⟩)
  by_cases hlast : i.1 + 1 = p.length
  · have hmod : (i.1 + 1) % p.length = 0 := by rw [hlast, Nat.mod_self]
    have h1 : p.support[i.1 + 1]'(by omega) = p.support[0]'(by omega) := by
      calc p.support[i.1 + 1]'(by omega)
          = p.support[p.length]'(by omega) := by congr 1
        _ = v := hsup_last
        _ = p.support[0]'(by omega) := hsup_head.symm
    have h2 : φFun ⟨(i.1 + 1) % p.length, Nat.mod_lt _ hm0⟩ = p.support[0]'(by omega) := by
      dsimp only [φFun]; congr 1
    rw [h2, ← h1]
    exact hadj_step
  · have hlt : i.1 + 1 < p.length := by omega
    have hmod : (i.1 + 1) % p.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
    have h2 : φFun ⟨(i.1 + 1) % p.length, Nat.mod_lt _ hm0⟩ = p.support[i.1 + 1]'(by omega) := by
      dsimp only [φFun]; congr 1
    rw [h2]
    exact hadj_step

/-- Exact equivalence between Mathlib's `G.IsAcyclic` and absence of `HasUndirCycleOfLen G m`. -/
theorem isAcyclic_iff_no_hasUndirCycleOfLen (G : SimpleGraph V) :
    G.IsAcyclic ↔ ∀ m : ℕ, ¬ HasUndirCycleOfLen G m := by
  constructor
  · intro hacyc m hcyc
    exact not_isAcyclic_of_hasUndirCycleOfLen hcyc hacyc
  · intro hno v p hp
    exact hno p.length (hasUndirCycleOfLen_of_isCycle hp)

/-- Exact equivalence between `IsAcyclicColoring` and absence of bichromatic simple undirected
cycles of length `≥ 3` directly in `G`. -/
theorem isAcyclicColoring_iff_no_bichrom_cycle (G : SimpleGraph V) (k : ℕ) (c : V → Fin k) :
    IsAcyclicColoring G k c ↔
      IsProperColoring G k c ∧
      ∀ (a b : Fin k) (m : ℕ), (hm : 3 ≤ m) →
        ∀ φ : Fin m ↪ V,
          (∀ i : Fin m, G.Adj (φ i) (φ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)) →
          ¬ (∀ i : Fin m, c (φ i) = a ∨ c (φ i) = b) := by
  unfold IsAcyclicColoring
  constructor
  · rintro ⟨hprop, hacyc⟩
    refine ⟨hprop, fun a b m hm φ hstep hcol => ?_⟩
    have hno := (isAcyclic_iff_no_hasUndirCycleOfLen (twoColorSubgraph G c a b)).mp (hacyc a b) m
    apply hno
    refine ⟨hm, ⟨fun i => ⟨φ i, hcol i⟩, fun i j h => φ.injective (congrArg Subtype.val h)⟩,
      fun i => hstep i⟩
  · rintro ⟨hprop, hno⟩
    refine ⟨hprop, fun a b => (isAcyclic_iff_no_hasUndirCycleOfLen _).mpr fun m ⟨hm, ψ, hstep⟩ => ?_⟩
    let φ : Fin m ↪ V := ⟨fun i => (ψ i).1, fun i j h => ψ.injective (Subtype.ext h)⟩
    exact hno a b m hm φ hstep (fun i => (ψ i).2)

/-! ### Monotonicity, Embeddings, Isomorphisms & Cardinality Bounds -/

/-- Pullback of an acyclic `k`-coloring along an injective graph homomorphism (embedding). -/
theorem isAcyclicColoring_of_inj_hom {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (f : GraphHom G H) (hf : Function.Injective f) {c : W → Fin k}
    (hc : IsAcyclicColoring H k c) :
    IsAcyclicColoring G k (c ∘ f) := by
  rw [isAcyclicColoring_iff_no_bichrom_cycle] at hc ⊢
  refine ⟨fun u v huv => hc.1 (f u) (f v) (f.map_rel huv), fun a b m hm φ hstep hcol => ?_⟩
  let φ' : Fin m ↪ W := ⟨fun i => f (φ i), fun i j h => φ.injective (hf h)⟩
  exact hc.2 a b m hm φ' (fun i => f.map_rel (hstep i)) hcol

/-- `HasAcyclicColoring` pulls back along any injective graph homomorphism. -/
theorem HasAcyclicColoring.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (f : GraphHom G H) (hf : Function.Injective f) (hH : HasAcyclicColoring H k) :
    HasAcyclicColoring G k :=
  let ⟨c, hc⟩ := hH
  ⟨c ∘ f, isAcyclicColoring_of_inj_hom f hf hc⟩

/-- Subgraph monotonicity for `IsAcyclicColoring`. -/
theorem IsAcyclicColoring.mono {G₁ G₂ : SimpleGraph V} {k : ℕ} {c : V → Fin k}
    (hle : G₁ ≤ G₂) (hc : IsAcyclicColoring G₂ k c) : IsAcyclicColoring G₁ k c :=
  isAcyclicColoring_of_inj_hom ⟨id, fun h => hle h⟩ Function.injective_id hc

/-- Subgraph monotonicity for `HasAcyclicColoring`. -/
theorem HasAcyclicColoring.mono {G₁ G₂ : SimpleGraph V} {k : ℕ}
    (hle : G₁ ≤ G₂) (h : HasAcyclicColoring G₂ k) : HasAcyclicColoring G₁ k :=
  let ⟨c, hc⟩ := h; ⟨c, hc.mono hle⟩

/-- Isomorphism invariance for `HasAcyclicColoring`. -/
theorem HasAcyclicColoring.of_iso {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (e : GraphIso G H) : HasAcyclicColoring G k ↔ HasAcyclicColoring H k :=
  ⟨fun h => h.of_embedding ⟨e.symm, fun rel => e.symm.map_rel_iff.mpr rel⟩ e.symm.injective,
   fun h => h.of_embedding ⟨e, fun rel => e.map_rel_iff.mpr rel⟩ e.injective⟩

/-- Induced subgraphs inherit acyclic `k`-colorings. -/
theorem IsAcyclicColoring.induce {G : SimpleGraph V} {k : ℕ} {c : V → Fin k}
    (s : Set V) (hc : IsAcyclicColoring G k c) :
    IsAcyclicColoring (inducedSubgraph G s) k (fun v => c v.1) :=
  isAcyclicColoring_of_inj_hom ⟨Subtype.val, fun h => h⟩ Subtype.val_injective hc

/-- Induced subgraphs inherit `HasAcyclicColoring`. -/
theorem HasAcyclicColoring.induce {G : SimpleGraph V} {k : ℕ}
    (s : Set V) (h : HasAcyclicColoring G k) :
    HasAcyclicColoring (inducedSubgraph G s) k :=
  let ⟨c, hc⟩ := h; ⟨fun v => c v.1, hc.induce s⟩

/-- Permuting colors preserves `IsAcyclicColoring`. -/
theorem IsAcyclicColoring.comp_equiv {G : SimpleGraph V} {k : ℕ} {c : V → Fin k}
    (hc : IsAcyclicColoring G k c) (π : Equiv.Perm (Fin k)) :
    IsAcyclicColoring G k (π ∘ c) := by
  rw [isAcyclicColoring_iff_no_bichrom_cycle] at hc ⊢
  refine ⟨fun u v huv heq => hc.1 u v huv (π.injective heq), fun a b m hm φ hstep hcol => ?_⟩
  refine hc.2 (π.symm a) (π.symm b) m hm φ hstep fun i => ?_
  rcases hcol i with h | h
  · left; exact (π.symm_apply_apply (c (φ i))).symm.trans (congrArg π.symm h)
  · right; exact (π.symm_apply_apply (c (φ i))).symm.trans (congrArg π.symm h)

/-- Enlarging the color palette preserves `HasAcyclicColoring`. -/
theorem HasAcyclicColoring.mono_colors {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : HasAcyclicColoring G k₁) : HasAcyclicColoring G k₂ := by
  rcases h with ⟨c, hc⟩
  rw [isAcyclicColoring_iff_no_bichrom_cycle] at hc
  let emb : Fin k₁ ↪ Fin k₂ := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  refine ⟨fun v => emb (c v), (isAcyclicColoring_iff_no_bichrom_cycle G k₂ _).mpr ⟨?_, ?_⟩⟩
  · intro u v huv heq
    exact hc.1 u v huv (emb.injective heq)
  · intro a b m hm φ hstep hcol
    by_cases ha : a.1 < k₁
    · by_cases hb : b.1 < k₁
      · refine hc.2 ⟨a.1, ha⟩ ⟨b.1, hb⟩ m hm φ hstep fun i => ?_
        rcases hcol i with h | h
        · left; exact Fin.ext (show (c (φ i)).1 = a.1 from congrArg Fin.val h)
        · right; exact Fin.ext (show (c (φ i)).1 = b.1 from congrArg Fin.val h)
      · have hconst : ∀ i : Fin m, c (φ i) = ⟨a.1, ha⟩ := fun i => by
          rcases hcol i with h | h
          · exact Fin.ext (show (c (φ i)).1 = a.1 from congrArg Fin.val h)
          · have hlt := (c (φ i)).2
            have hv : (c (φ i)).1 = b.1 := congrArg Fin.val h
            omega
        have h01 := hstep ⟨0, by omega⟩
        exact hc.1 _ _ h01 ((hconst _).trans (hconst _).symm)
    · by_cases hb : b.1 < k₁
      · have hconst : ∀ i : Fin m, c (φ i) = ⟨b.1, hb⟩ := fun i => by
          rcases hcol i with h | h
          · have hlt := (c (φ i)).2
            have hv : (c (φ i)).1 = a.1 := congrArg Fin.val h
            omega
          · exact Fin.ext (show (c (φ i)).1 = b.1 from congrArg Fin.val h)
        have h01 := hstep ⟨0, by omega⟩
        exact hc.1 _ _ h01 ((hconst _).trans (hconst _).symm)
      · rcases hcol ⟨0, by omega⟩ with h | h
        · have hlt := (c (φ ⟨0, by omega⟩)).2
          have hv : (c (φ ⟨0, by omega⟩)).1 = a.1 := congrArg Fin.val h
          omega
        · have hlt := (c (φ ⟨0, by omega⟩)).2
          have hv : (c (φ ⟨0, by omega⟩)).1 = b.1 := congrArg Fin.val h
          omega

/-- Any edgeless graph is acyclically `k`-colorable for every `k ≥ 1`. -/
theorem HasAcyclicColoring.of_bot {k : ℕ} (hk : 1 ≤ k) :
    HasAcyclicColoring (⊥ : SimpleGraph V) k := by
  refine ⟨fun _ => ⟨0, by omega⟩, (isAcyclicColoring_iff_no_bichrom_cycle _ _ _).mpr ⟨?_, ?_⟩⟩
  · intro _ _ h; exact False.elim h
  · intro _ _ m hm φ hstep _; exact False.elim (hstep ⟨0, by omega⟩)

/-- Any finite graph on `≤ k` vertices is acyclically `k`-colorable (assign distinct colors). -/
theorem HasAcyclicColoring.of_card_le [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hcard : Fintype.card V ≤ k) : HasAcyclicColoring G k := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let c : V → Fin k := fun v => Fin.castLE hcard (e v)
  have hc_inj : Function.Injective c := (Fin.castLE_injective hcard).comp e.injective
  refine ⟨c, (isAcyclicColoring_iff_no_bichrom_cycle G k c).mpr ⟨?_, ?_⟩⟩
  · intro u v huv heq
    exact G.ne_of_adj huv (hc_inj heq)
  · intro a b m hm φ hstep hcol
    -- 3 distinct vertices `φ 0, φ 1, φ 2` have 3 distinct colors, cannot all lie in `{a, b}`!
    have h0 := hcol ⟨0, by omega⟩
    have h1 := hcol ⟨1, by omega⟩
    have h2 := hcol ⟨2, by omega⟩
    have hne01 : c (φ ⟨0, by omega⟩) ≠ c (φ ⟨1, by omega⟩) :=
      fun h => by have := congrArg Fin.val (φ.injective (hc_inj h)); dsimp only at this; omega
    have hne02 : c (φ ⟨0, by omega⟩) ≠ c (φ ⟨2, by omega⟩) :=
      fun h => by have := congrArg Fin.val (φ.injective (hc_inj h)); dsimp only at this; omega
    have hne12 : c (φ ⟨1, by omega⟩) ≠ c (φ ⟨2, by omega⟩) :=
      fun h => by have := congrArg Fin.val (φ.injective (hc_inj h)); dsimp only at this; omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hne01 (h0.trans h1.symm)
    · exact hne01 (h0.trans h1.symm)
    · exact hne02 (h0.trans h2.symm)
    · exact hne12 (h1.trans h2.symm)
    · exact hne12 (h1.trans h2.symm)
    · exact hne02 (h0.trans h2.symm)
    · exact hne01 (h0.trans h1.symm)
    · exact hne01 (h0.trans h1.symm)

/-! ### Universal Clique-Separator Gluing & Two-Vertex Identification Pullback -/

/-- Helper: extending any bijection between two subsets of `Fin k` to a permutation of `Fin k`. -/
private lemma exists_perm_agree_on_finset {k : ℕ} [DecidableEq V] (K : Finset V)
    (f g : V → Fin k)
    (hf : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → f x ≠ f y)
    (hg : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → g x ≠ g y) :
    ∃ π : Equiv.Perm (Fin k), ∀ x ∈ K, π (g x) = f x := by
  let S : Finset (Fin k) := K.image g
  let T : Finset (Fin k) := K.image f
  have hS_card : S.card = K.card := Finset.card_image_of_injOn fun x hx y hy h => by
    by_contra hne; exact hg x hx y hy hne h
  have hT_card : T.card = K.card := Finset.card_image_of_injOn fun x hx y hy h => by
    by_contra hne; exact hf x hx y hy hne h
  have hSc_card : (Finset.univ \ S).card = (Finset.univ \ T).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_sdiff_of_subset (Finset.subset_univ T), hS_card, hT_card]
  have heq_compl : Nonempty ({a : Fin k // a ∉ S} ≃ {b : Fin k // b ∉ T}) := by
    apply Fintype.card_eq.mp
    have h1 : Fintype.card {a : Fin k // a ∉ S} = (Finset.univ \ S).card := by
      rw [Fintype.card_subtype]; congr 1; ext a; simp
    have h2 : Fintype.card {b : Fin k // b ∉ T} = (Finset.univ \ T).card := by
      rw [Fintype.card_subtype]; congr 1; ext b; simp
    omega
  obtain ⟨eC⟩ := heq_compl
  let toFun : Fin k → Fin k := fun a =>
    if h : ∃ x ∈ K, g x = a then f h.choose
    else (eC ⟨a, fun hm => by
      rcases Finset.mem_image.mp hm with ⟨x, hx, hgx⟩
      exact h ⟨x, hx, hgx⟩⟩).1
  have hto_on : ∀ x ∈ K, toFun (g x) = f x := fun x hx => by
    have hex : ∃ y ∈ K, g y = g x := ⟨x, hx, rfl⟩
    simp only [toFun, hex, ↓reduceDIte]
    have hyK : hex.choose ∈ K := hex.choose_spec.1
    have hgy : g hex.choose = g x := hex.choose_spec.2
    have hEq : hex.choose = x := by
      by_contra hne; exact hg hex.choose hyK x hx hne hgy
    rw [hEq]
  have hto_inj : Function.Injective toFun := by
    intro a₁ a₂ hEq
    by_cases h1 : ∃ x ∈ K, g x = a₁ <;> by_cases h2 : ∃ y ∈ K, g y = a₂
    · rcases h1 with ⟨x, hx, rfl⟩
      rcases h2 with ⟨y, hy, rfl⟩
      rw [hto_on x hx, hto_on y hy] at hEq
      have hxy : x = y := by by_contra hne; exact hf x hx y hy hne hEq
      rw [hxy]
    · exfalso
      rcases h1 with ⟨x, hx, rfl⟩
      rw [hto_on x hx] at hEq
      simp only [toFun, h2, ↓reduceDIte] at hEq
      exact (eC ⟨a₂, _⟩).2 (hEq ▸ Finset.mem_image_of_mem f hx)
    · exfalso
      rcases h2 with ⟨y, hy, rfl⟩
      rw [hto_on y hy] at hEq
      simp only [toFun, h1, ↓reduceDIte] at hEq
      exact (eC ⟨a₁, _⟩).2 (hEq.symm ▸ Finset.mem_image_of_mem f hy)
    · simp only [toFun, h1, h2, ↓reduceDIte] at hEq
      have hsub := eC.injective (Subtype.ext hEq)
      exact congrArg Subtype.val hsub
  exact ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hto_inj), hto_on⟩

/-- **Universal Clique-Separator Gluing Theorem:**
If `V = A ∪ B` with no edges between `A \ B` and `B \ A` and `K = A ∩ B` is a clique in `G`,
then acyclic `k`-colorability of `G[A]` and `G[B]` implies acyclic `k`-colorability of `G`.
Eliminates cut-vertices (`K₁`), separating edges (`K₂`), separating triangles (`K₃`), and
arbitrary clique separators in one stroke for all `k`. -/
theorem HasAcyclicColoring.of_clique_separator [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (A B : Finset V) (hcover : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hsep : ∀ u ∈ A, ∀ v ∈ B, u ∉ B → v ∉ A → ¬ G.Adj u v)
    (hclique : ∀ u ∈ A ∩ B, ∀ v ∈ A ∩ B, u ≠ v → G.Adj u v)
    (hA : HasAcyclicColoring (inducedSubgraph G {v : V | v ∈ A}) k)
    (hB : HasAcyclicColoring (inducedSubgraph G {v : V | v ∈ B}) k) :
    HasAcyclicColoring G k := by
  rcases hA with ⟨cA, hcA⟩
  rcases hB with ⟨cB, hcB⟩
  let K : Finset V := A ∩ B
  by_cases hkn : k = 0
  · subst hkn
    let c0 : V → Fin 0 := fun v => if hv : v ∈ A then cA ⟨v, hv⟩ else cB ⟨v, (hcover v).resolve_left hv⟩
    refine ⟨c0, (isAcyclicColoring_iff_no_bichrom_cycle G 0 c0).mpr
      ⟨fun u _ _ => Fin.elim0 (c0 u), fun a => Fin.elim0 a⟩⟩
  have hkpos : 0 < k := Nat.pos_of_ne_zero hkn
  let d0 : Fin k := ⟨0, hkpos⟩
  let fA : V → Fin k := fun v => if h : v ∈ A then cA ⟨v, h⟩ else d0
  let fB : V → Fin k := fun v => if h : v ∈ B then cB ⟨v, h⟩ else d0
  have hfA_inj : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → fA x ≠ fA y := fun x hx y hy hne => by
    have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
    have hyA : y ∈ A := (Finset.mem_inter.mp hy).1
    simp only [fA, hxA, hyA, ↓reduceDIte]
    exact hcA.1 ⟨x, hxA⟩ ⟨y, hyA⟩ (hclique x hx y hy hne)
  have hfB_inj : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → fB x ≠ fB y := fun x hx y hy hne => by
    have hxB : x ∈ B := (Finset.mem_inter.mp hx).2
    have hyB : y ∈ B := (Finset.mem_inter.mp hy).2
    simp only [fB, hxB, hyB, ↓reduceDIte]
    exact hcB.1 ⟨x, hxB⟩ ⟨y, hyB⟩ (hclique x hx y hy hne)
  obtain ⟨π, hπ⟩ := exists_perm_agree_on_finset K fA fB hfA_inj hfB_inj
  have hcB' : IsAcyclicColoring (inducedSubgraph G {v : V | v ∈ B}) k (π ∘ cB) :=
    hcB.comp_equiv π
  let c : V → Fin k := fun v => if h : v ∈ A then cA ⟨v, h⟩ else π (fB v)
  have hc_on_A : ∀ (v : V) (hv : v ∈ A), c v = cA ⟨v, hv⟩ := fun v hv => by
    simp only [c, hv, ↓reduceDIte]
  have hc_on_B : ∀ (v : V) (hv : v ∈ B), c v = π (cB ⟨v, hv⟩) := fun v hv => by
    by_cases hvA : v ∈ A
    · have hvK : v ∈ K := Finset.mem_inter.mpr ⟨hvA, hv⟩
      have hagree := hπ v hvK
      simp only [fA, fB, hvA, hv, ↓reduceDIte] at hagree
      rw [hc_on_A v hvA, ← hagree]
    · simp only [c, fB, hvA, hv, ↓reduceDIte]
  refine ⟨c, (isAcyclicColoring_iff_no_bichrom_cycle G k c).mpr ⟨?_, ?_⟩⟩
  · intro u v huv
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · rw [hc_on_A u huA, hc_on_A v hvA]
      exact hcA.1 ⟨u, huA⟩ ⟨v, hvA⟩ huv
    · have hvB : v ∈ B := (hcover v).resolve_left hvA
      have huB : u ∈ B := by
        by_contra huB
        exact hsep u huA v hvB huB hvA huv
      rw [hc_on_B u huB, hc_on_B v hvB]
      exact hcB'.1 ⟨u, huB⟩ ⟨v, hvB⟩ huv
    · have huB : u ∈ B := (hcover u).resolve_left huA
      have hvB : v ∈ B := by
        by_contra hvB
        exact hsep v hvA u huB hvB huA huv.symm
      rw [hc_on_B u huB, hc_on_B v hvB]
      exact hcB'.1 ⟨u, huB⟩ ⟨v, hvB⟩ huv
    · have huB : u ∈ B := (hcover u).resolve_left huA
      have hvB : v ∈ B := (hcover v).resolve_left hvA
      rw [hc_on_B u huB, hc_on_B v hvB]
      exact hcB'.1 ⟨u, huB⟩ ⟨v, hvB⟩ huv
  · intro a b m hm φ hstep hcol
    by_cases hallA : ∀ i : Fin m, φ i ∈ A
    · let φA : Fin m ↪ {v : V // v ∈ A} :=
        ⟨fun i => ⟨φ i, hallA i⟩, fun i j h => φ.injective (congrArg Subtype.val h)⟩
      exact ((isAcyclicColoring_iff_no_bichrom_cycle _ _ _).mp hcA).2 a b m hm φA hstep
        (fun i => by change cA ⟨φ i, hallA i⟩ = a ∨ cA ⟨φ i, hallA i⟩ = b; rw [← hc_on_A (φ i) (hallA i)]; exact hcol i)
    · by_cases hallB : ∀ i : Fin m, φ i ∈ B
      · let φB : Fin m ↪ {v : V // v ∈ B} :=
          ⟨fun i => ⟨φ i, hallB i⟩, fun i j h => φ.injective (congrArg Subtype.val h)⟩
        exact ((isAcyclicColoring_iff_no_bichrom_cycle _ _ _).mp hcB').2 a b m hm φB hstep
          (fun i => by change π (cB ⟨φ i, hallB i⟩) = a ∨ π (cB ⟨φ i, hallB i⟩) = b; rw [← hc_on_B (φ i) (hallB i)]; exact hcol i)
      · -- The cycle visits both `A \ B` and `B \ A`.
        push Not at hallA hallB
        obtain ⟨iB, hiB_notA⟩ := hallA
        obtain ⟨iA, hiA_notB⟩ := hallB
        have hiA_inA : φ iA ∈ A := (hcover (φ iA)).resolve_right hiA_notB
        have hiB_inB : φ iB ∈ B := (hcover (φ iB)).resolve_left hiB_notA
        -- Starting from `iA ∈ A \ B`, walk forward and backward to the first exit into `K = A ∩ B`.
        have hstep_mod : ∀ t : ℕ, G.Adj (φ ⟨(iA.1 + t) % m, Nat.mod_lt _ (by omega)⟩)
            (φ ⟨(iA.1 + (t + 1)) % m, Nat.mod_lt _ (by omega)⟩) := fun t => by
          have h := hstep ⟨(iA.1 + t) % m, Nat.mod_lt _ (by omega)⟩
          have hidx : (((iA.1 + t) % m) + 1) % m = (iA.1 + (t + 1)) % m := by
            rw [Nat.mod_add_mod, add_assoc]
          simpa [hidx] using h
        have hstep_back : ∀ t : ℕ, G.Adj (φ ⟨(iA.1 + m - t % m) % m, Nat.mod_lt _ (by omega)⟩)
            (φ ⟨(iA.1 + m - (t + 1) % m) % m, Nat.mod_lt _ (by omega)⟩) := fun t => by
          let j : Fin m := ⟨(iA.1 + m - (t + 1) % m) % m, Nat.mod_lt _ (by omega)⟩
          have h := (hstep j).symm
          have hidx : (j.1 + 1) % m = (iA.1 + m - t % m) % m := by
            dsimp only [j]
            rw [Nat.mod_add_mod]
            have hm1 : 1 ≤ m := by omega
            have htm : t % m < m := Nat.mod_lt t (by omega)
            by_cases hwrap : t % m + 1 = m
            · have htm1 : (t + 1) % m = 0 := by
                rw [← Nat.mod_add_mod, hwrap, Nat.mod_self]
              rw [htm1, Nat.sub_zero]
              have hL : (iA.1 + m + 1) % m = (iA.1 + 1) % m := by
                rw [show iA.1 + m + 1 = (iA.1 + 1) + m by omega, Nat.add_mod_right]
              have hR : iA.1 + m - t % m = iA.1 + 1 := by omega
              rw [hL, hR]
            · have htm1 : (t + 1) % m = t % m + 1 := by
                rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
              rw [htm1]
              have hsub : iA.1 + m - (t % m + 1) + 1 = iA.1 + m - t % m := by omega
              rw [hsub]
          simpa [hidx] using h
        -- Forward exit `r ≥ 1` where `φ (iA + r) ∈ B` (first such `r ≤ m`).
        have hex_fwd : ∃ r : ℕ, r < m ∧ φ ⟨(iA.1 + r) % m, Nat.mod_lt _ (by omega)⟩ ∈ B := by
          refine ⟨(iB.1 + m - iA.1) % m, Nat.mod_lt _ (by omega), ?_⟩
          have hidx : (⟨(iA.1 + (iB.1 + m - iA.1) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = iB := by
            apply Fin.ext; dsimp only
            rw [Nat.add_mod_mod, show iA.1 + (iB.1 + m - iA.1) = iB.1 + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt iB.2]
          rwa [hidx]
        let r := Nat.find hex_fwd
        have hr_lt : r < m := (Nat.find_spec hex_fwd).1
        have hr_B : φ ⟨(iA.1 + r) % m, Nat.mod_lt _ (by omega)⟩ ∈ B := (Nat.find_spec hex_fwd).2
        have hr_pos : 1 ≤ r := by
          by_contra h0
          have hr0 : r = 0 := by omega
          have hidx0 : (⟨(iA.1 + r) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = iA :=
            Fin.ext (by simp [hr0, Nat.mod_eq_of_lt iA.2])
          exact hiA_notB (hidx0 ▸ hr_B)
        have hr_min : ∀ t < r, φ ⟨(iA.1 + t) % m, Nat.mod_lt _ (by omega)⟩ ∉ B := fun t ht =>
          fun htB => Nat.find_min hex_fwd ht ⟨by omega, htB⟩
        have hr_prevA : φ ⟨(iA.1 + (r - 1)) % m, Nat.mod_lt _ (by omega)⟩ ∈ A :=
          (hcover _).resolve_right (hr_min (r - 1) (by omega))
        have hr_A : φ ⟨(iA.1 + r) % m, Nat.mod_lt _ (by omega)⟩ ∈ A := by
          by_contra hnotA
          have hadj := hstep_mod (r - 1)
          rw [Nat.sub_add_cancel hr_pos] at hadj
          exact hsep _ hr_prevA _ hr_B (hr_min (r - 1) (by omega)) hnotA hadj
        -- Backward exit `s ≥ 1` where `φ (iA - s) ∈ B` (first such `s < m`).
        have hex_bwd : ∃ s : ℕ, s < m ∧ φ ⟨(iA.1 + m - s % m) % m, Nat.mod_lt _ (by omega)⟩ ∈ B := by
          refine ⟨(iA.1 + m - iB.1) % m, Nat.mod_lt _ (by omega), ?_⟩
          have hidx : (⟨(iA.1 + m - ((iA.1 + m - iB.1) % m) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = iB := by
            apply Fin.ext; dsimp only
            rw [Nat.mod_mod]
            by_cases hle : iB.1 ≤ iA.1
            · have hm_eq : (iA.1 + m - iB.1) % m = iA.1 - iB.1 := by
                rw [show iA.1 + m - iB.1 = (iA.1 - iB.1) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [hm_eq, show iA.1 + m - (iA.1 - iB.1) = iB.1 + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt iB.2]
            · have hm_eq : (iA.1 + m - iB.1) % m = iA.1 + m - iB.1 :=
                Nat.mod_eq_of_lt (by omega)
              rw [hm_eq, show iA.1 + m - (iA.1 + m - iB.1) = iB.1 by omega,
                Nat.mod_eq_of_lt iB.2]
          rwa [hidx]
        let s := Nat.find hex_bwd
        have hs_lt : s < m := (Nat.find_spec hex_bwd).1
        have hs_B : φ ⟨(iA.1 + m - s % m) % m, Nat.mod_lt _ (by omega)⟩ ∈ B := (Nat.find_spec hex_bwd).2
        have hs_pos : 1 ≤ s := by
          by_contra h0
          have hs0 : s = 0 := by omega
          have hidx0 : (⟨(iA.1 + m - s % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = iA :=
            Fin.ext (by simp [hs0, Nat.mod_eq_of_lt iA.2])
          exact hiA_notB (hidx0 ▸ hs_B)
        have hs_min : ∀ t < s, φ ⟨(iA.1 + m - t % m) % m, Nat.mod_lt _ (by omega)⟩ ∉ B := fun t ht =>
          fun htB => Nat.find_min hex_bwd ht ⟨by omega, htB⟩
        have hs_prevA : φ ⟨(iA.1 + m - (s - 1) % m) % m, Nat.mod_lt _ (by omega)⟩ ∈ A :=
          (hcover _).resolve_right (hs_min (s - 1) (by omega))
        have hs_A : φ ⟨(iA.1 + m - s % m) % m, Nat.mod_lt _ (by omega)⟩ ∈ A := by
          by_contra hnotA
          have hadj := hstep_back (s - 1)
          rw [Nat.sub_add_cancel hs_pos] at hadj
          exact hsep _ hs_prevA _ hs_B (hs_min (s - 1) (by omega)) hnotA hadj
        -- Check `r + s < m` (actually `r + s ≤ m`, and `r + s = m` would mean the two exits coincide,
        -- impossible because `iB` lies strictly between them since `iB ∉ A` while both exits lie in `A`!).
        have hrs_lt : r + s < m := by
          by_contra hge
          push Not at hge
          -- Express `iB` as `iA + d` with `0 < d < m`.
          let d := (iB.1 + m - iA.1) % m
          have hd_lt : d < m := Nat.mod_lt _ (by omega)
          have hd_B : φ ⟨(iA.1 + d) % m, Nat.mod_lt _ (by omega)⟩ ∈ B := by
            have hidx : (⟨(iA.1 + d) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = iB := by
              apply Fin.ext; dsimp only [d]
              rw [Nat.add_mod_mod, show iA.1 + (iB.1 + m - iA.1) = iB.1 + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt iB.2]
            rwa [hidx]
          have hd_notA : φ ⟨(iA.1 + d) % m, Nat.mod_lt _ (by omega)⟩ ∉ A := by
            have hidx : (⟨(iA.1 + d) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = iB := by
              apply Fin.ext; dsimp only [d]
              rw [Nat.add_mod_mod, show iA.1 + (iB.1 + m - iA.1) = iB.1 + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt iB.2]
            rwa [hidx]
          have hr_le_d : r ≤ d := Nat.find_min' hex_fwd ⟨hd_lt, hd_B⟩
          have hr_lt_d : r < d := lt_of_le_of_ne hr_le_d fun h => by
            have hidx : (⟨(iA.1 + r) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                ⟨(iA.1 + d) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp [h])
            exact hd_notA (hidx ▸ hr_A)
          -- Also `m - d < m` hits `iB` walking backward!
          have hd_pos : 0 < d := by omega
          have hmd_lt : m - d < m := by omega
          have hmd_eq : (iA.1 + m - (m - d) % m) % m = (iA.1 + d) % m := by
            rw [Nat.mod_eq_of_lt hmd_lt, show iA.1 + m - (m - d) = iA.1 + d by omega]
          have hmd_B : φ ⟨(iA.1 + m - (m - d) % m) % m, Nat.mod_lt _ (by omega)⟩ ∈ B := by
            simpa [hmd_eq] using hd_B
          have hs_le_md : s ≤ m - d := Nat.find_min' hex_bwd ⟨hmd_lt, hmd_B⟩
          have hs_lt_md : s < m - d := lt_of_le_of_ne hs_le_md fun h => by
            have hidx : (⟨(iA.1 + m - s % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                ⟨(iA.1 + d) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp [h, hmd_eq])
            exact hd_notA (hidx ▸ hs_A)
          omega
        -- Build the closed bichromatic cycle in `G[A]` of length `L = r + s + 1 ≥ 3`:
        -- `φ(iA - s), ..., φ(iA), ..., φ(iA + r)`, closed by the clique edge `φ(iA + r) ~ φ(iA - s)`!
        let L := r + s + 1
        have hL3 : 3 ≤ L := by omega
        have hL_le : L ≤ m := by omega
        let idxA : Fin L → Fin m := fun t =>
          ⟨(iA.1 + m - s + t.1) % m, Nat.mod_lt _ (by omega)⟩
        have hidxA_inj : Function.Injective idxA := by
          intro t₁ t₂ h
          have hv : (iA.1 + m - s + t₁.1) % m = (iA.1 + m - s + t₂.1) % m := congrArg Fin.val h
          have h1 : t₁.1 < m := by omega
          have h2 : t₂.1 < m := by omega
          have hmod_cancel : ∀ a b c : ℕ, b < m → c < m → (a + b) % m = (a + c) % m → b = c := by
            intro a b c hb hc heq
            by_cases hbc : b ≤ c
            · have hdiff : (c - b) % m = 0 := by
                have h1' : ((a + b) + (c - b)) % m = (a + c) % m := by
                  congr 1; omega
                rw [Nat.add_mod, heq, ← Nat.add_mod] at h1'
                have h2' : ((a + c) % m + (c - b) % m) % m = (a + c) % m := by
                  simpa [Nat.add_mod] using h1'
                have hr1 : (a + c) % m < m := Nat.mod_lt _ (by omega)
                have hr2 : (c - b) % m < m := Nat.mod_lt _ (by omega)
                by_cases hlt : (a + c) % m + (c - b) % m < m
                · rw [Nat.mod_eq_of_lt hlt] at h2'; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2'; omega
              rw [Nat.mod_eq_of_lt (by omega)] at hdiff; omega
            · have hdiff : (b - c) % m = 0 := by
                have h1' : ((a + c) + (b - c)) % m = (a + b) % m := by
                  congr 1; omega
                rw [Nat.add_mod, ← heq, ← Nat.add_mod] at h1'
                have h2' : ((a + b) % m + (b - c) % m) % m = (a + b) % m := by
                  simpa [Nat.add_mod] using h1'
                have hr1 : (a + b) % m < m := Nat.mod_lt _ (by omega)
                have hr2 : (b - c) % m < m := Nat.mod_lt _ (by omega)
                by_cases hlt : (a + b) % m + (b - c) % m < m
                · rw [Nat.mod_eq_of_lt hlt] at h2'; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2'; omega
              rw [Nat.mod_eq_of_lt (by omega)] at hdiff; omega
          exact Fin.ext (hmod_cancel (iA.1 + m - s) t₁.1 t₂.1 h1 h2 hv)
        have hmemA : ∀ t : Fin L, φ (idxA t) ∈ A := fun t => by
          by_cases ht0 : t.1 = 0
          · have hEq : idxA t = ⟨(iA.1 + m - s % m) % m, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp only [idxA]; rw [ht0, Nat.add_zero, Nat.mod_eq_of_lt hs_lt]
            rw [hEq]; exact hs_A
          · by_cases hts : t.1 < s
            · have hEq : idxA t = ⟨(iA.1 + m - (s - t.1) % m) % m, Nat.mod_lt _ (by omega)⟩ := by
                apply Fin.ext; dsimp only [idxA]
                rw [Nat.mod_eq_of_lt (by omega : s - t.1 < m)]
                congr 1; omega
              rw [hEq]
              exact (hcover _).resolve_right (hs_min (s - t.1) (by omega))
            · by_cases htr : t.1 < r + s
              · have hEq : idxA t = ⟨(iA.1 + (t.1 - s)) % m, Nat.mod_lt _ (by omega)⟩ := by
                  apply Fin.ext; dsimp only [idxA]
                  rw [show iA.1 + m - s + t.1 = (iA.1 + (t.1 - s)) + m by omega, Nat.add_mod_right]
                rw [hEq]
                exact (hcover _).resolve_right (hr_min (t.1 - s) (by omega))
              · have htlast : t.1 = r + s := by omega
                have hEq : idxA t = ⟨(iA.1 + r) % m, Nat.mod_lt _ (by omega)⟩ := by
                  apply Fin.ext; dsimp only [idxA]
                  rw [htlast, show iA.1 + m - s + (r + s) = (iA.1 + r) + m by omega, Nat.add_mod_right]
                rw [hEq]; exact hr_A
        let φA : Fin L ↪ {v : V // v ∈ A} :=
          ⟨fun t => ⟨φ (idxA t), hmemA t⟩, fun t₁ t₂ h =>
            hidxA_inj (φ.injective (congrArg Subtype.val h))⟩
        refine ((isAcyclicColoring_iff_no_bichrom_cycle _ _ _).mp hcA).2 a b L hL3 φA ?_ ?_
        · intro t
          by_cases hlast : t.1 + 1 = L
          · have hmod : (t.1 + 1) % L = 0 := by rw [hlast, Nat.mod_self]
            have ht_eq : idxA t = ⟨(iA.1 + r) % m, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp only [idxA]
              have : t.1 = r + s := by omega
              rw [this, show iA.1 + m - s + (r + s) = (iA.1 + r) + m by omega, Nat.add_mod_right]
            have h0_eq : idxA ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ =
                ⟨(iA.1 + m - s % m) % m, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp only [idxA]
              rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt hs_lt]
            change G.Adj (φ (idxA t)) (φ (idxA ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
            rw [ht_eq, h0_eq]
            refine hclique _ (Finset.mem_inter.mpr ⟨hr_A, hr_B⟩)
              _ (Finset.mem_inter.mpr ⟨hs_A, hs_B⟩) ?_
            intro heq
            have hfin := φ.injective heq
            have hidx_eq : idxA t = idxA ⟨0, by omega⟩ := by
              rw [ht_eq]
              refine hfin.trans ?_
              apply Fin.ext; dsimp only [idxA]; rw [Nat.add_zero, Nat.mod_eq_of_lt hs_lt]
            have := congrArg Fin.val (hidxA_inj hidx_eq)
            dsimp only at this; omega
          · have hlt : t.1 + 1 < L := by omega
            have hmod : (t.1 + 1) % L = t.1 + 1 := Nat.mod_eq_of_lt hlt
            have hnext : idxA ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ =
                ⟨((idxA t).1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp only [idxA]
              rw [hmod, Nat.mod_add_mod, add_assoc]
            change G.Adj (φ (idxA t)) (φ (idxA ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
            rw [hnext]
            exact hstep (idxA t)
        · intro t
          have h := hcol (idxA t)
          rwa [hc_on_A (φ (idxA t)) (hmemA t)] at h

/-- **Exact Two-Vertex Identification Pullback Lemma:**
If `u ≠ v` are nonadjacent vertices of `G` whose common neighborhood `N(u) ∩ N(v)` is a clique
in `G`, and `π : V → W` identifies `u` and `v` (`π u = π v`), is injective outside `{u, v}`
with `π x ≠ π u` for `x ∉ {u, v}`, and preserves all edges of `G` into `H`, then ANY acyclic
`k`-coloring `c` of `H` pulls back to an acyclic `k`-coloring `c ∘ π` of `G`. -/
theorem isAcyclicColoring_twoVertex_identification {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    {u v : V} (huv : u ≠ v) (hno_adj : ¬ G.Adj u v)
    (hcommon_clique : ∀ x y : V, x ≠ y → G.Adj u x → G.Adj v x → G.Adj u y → G.Adj v y → G.Adj x y)
    (π : GraphHom G H)
    (hπ_uv : π u = π v)
    (hπ_inj : ∀ x y : V, π x = π y → x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    {c : W → Fin k} (hc : IsAcyclicColoring H k c) :
    IsAcyclicColoring G k (c ∘ π) := by
  rw [isAcyclicColoring_iff_no_bichrom_cycle] at hc ⊢
  refine ⟨fun x y hxy => hc.1 (π x) (π y) (π.map_rel hxy), fun a b m hm φ hstep hcol => ?_⟩
  by_cases hboth : (∃ i : Fin m, φ i = u) ∧ (∃ j : Fin m, φ j = v)
  · rcases hboth with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hij : i ≠ j := fun h => huv (hi.symm.trans ((congrArg φ h).trans hj))
    -- Distance forward from `i` to `j` is `d₁ ∈ [1, m - 1]`, and from `j` to `i` is `d₂ = m - d₁`.
    let d₁ := (j.1 + m - i.1) % m
    have hd1_lt : d₁ < m := Nat.mod_lt _ (by omega)
    have hd1_pos : 0 < d₁ := by
      by_contra h0
      have hd0 : d₁ = 0 := by omega
      have hjeq : j.1 = i.1 := by
        dsimp only [d₁] at hd0
        by_cases hle : i.1 ≤ j.1
        · rw [show j.1 + m - i.1 = (j.1 - i.1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hd0; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hd0; omega
      exact hij (Fin.ext hjeq.symm)
    let d₂ := m - d₁
    have hd2_pos : 0 < d₂ := by omega
    have hidx_j : (⟨(i.1 + d₁) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
      apply Fin.ext; dsimp only [d₁]
      rw [Nat.add_mod_mod, show i.1 + (j.1 + m - i.1) = j.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    have hidx_i : (⟨(j.1 + d₂) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
      apply Fin.ext; dsimp only [d₂]
      have hjv : j.1 = (i.1 + d₁) % m := (congrArg Fin.val hidx_j).symm
      rw [hjv, Nat.mod_add_mod, show i.1 + d₁ + (m - d₁) = i.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    -- Neither arc can have length 1 because `¬ G.Adj u v`.
    have hd1_ge2 : 2 ≤ d₁ := by
      by_contra hlt
      have hd1_1 : d₁ = 1 := by omega
      have hadj := hstep i
      have hnext : (⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
        simpa [hd1_1] using hidx_j
      rw [hnext, hi, hj] at hadj
      exact hno_adj hadj
    have hd2_ge2 : 2 ≤ d₂ := by
      by_contra hlt
      have hd2_1 : d₂ = 1 := by omega
      have hadj := hstep j
      have hnext : (⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
        simpa [hd2_1] using hidx_i
      rw [hnext, hi, hj] at hadj
      exact hno_adj hadj.symm
    -- Helper: if an arc from `i` to `j` of length `L` has `3 ≤ L < m`, its image under `π` is a
    -- simple bichromatic cycle of length `L` in `H`!
    have harc_cycle : ∀ (s : Fin m) (L : ℕ), 3 ≤ L → L < m →
        (φ s = u ∧ φ ⟨(s.1 + L) % m, Nat.mod_lt _ (by omega)⟩ = v ∨
         φ s = v ∧ φ ⟨(s.1 + L) % m, Nat.mod_lt _ (by omega)⟩ = u) → False := by
      intro s L hL3 hLm huv_end
      let ψFun : Fin L → W := fun t => π (φ ⟨(s.1 + t.1) % m, Nat.mod_lt _ (by omega)⟩)
      have hψ_inj : Function.Injective ψFun := by
        intro t₁ t₂ hEq
        have hstep_eq : ∀ t : Fin L, (⟨(s.1 + t.1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠
            ⟨(s.1 + L) % m, Nat.mod_lt _ (by omega)⟩ := fun t heq => by
          have hv : (s.1 + t.1) % m = (s.1 + L) % m := congrArg Fin.val heq
          have h1 : (L - t.1) % m = 0 := by
            have hadd : ((s.1 + t.1) + (L - t.1)) % m = (s.1 + L) % m := by congr 1; omega
            rw [Nat.add_mod, hv, ← Nat.add_mod] at hadd
            have hadd2 : ((s.1 + L) % m + (L - t.1) % m) % m = (s.1 + L) % m := by
              simpa [Nat.add_mod] using hadd
            have hr1 : (s.1 + L) % m < m := Nat.mod_lt _ (by omega)
            have hr2 : (L - t.1) % m < m := Nat.mod_lt _ (by omega)
            by_cases hlt : (s.1 + L) % m + (L - t.1) % m < m
            · rw [Nat.mod_eq_of_lt hlt] at hadd2; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd2; omega
          rw [Nat.mod_eq_of_lt (by omega : L - t.1 < m)] at h1; omega
        rcases hπ_inj _ _ hEq with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hidx := congrArg Fin.val (φ.injective h1)
          dsimp only at hidx
          by_cases hle : t₁.1 ≤ t₂.1
          · have h0 : (t₂.1 - t₁.1) % m = 0 := by
              have ha : ((s.1 + t₁.1) + (t₂.1 - t₁.1)) % m = (s.1 + t₂.1) % m := by congr 1; omega
              rw [Nat.add_mod, hidx, ← Nat.add_mod] at ha
              have ha2 : ((s.1 + t₂.1) % m + (t₂.1 - t₁.1) % m) % m = (s.1 + t₂.1) % m := by
                simpa [Nat.add_mod] using ha
              have hr1 : (s.1 + t₂.1) % m < m := Nat.mod_lt _ (by omega)
              have hr2 : (t₂.1 - t₁.1) % m < m := Nat.mod_lt _ (by omega)
              by_cases hlt : (s.1 + t₂.1) % m + (t₂.1 - t₁.1) % m < m
              · rw [Nat.mod_eq_of_lt hlt] at ha2; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at ha2; omega
            rw [Nat.mod_eq_of_lt (by omega : t₂.1 - t₁.1 < m)] at h0; exact Fin.ext (by omega)
          · have h0 : (t₁.1 - t₂.1) % m = 0 := by
              have ha : ((s.1 + t₂.1) + (t₁.1 - t₂.1)) % m = (s.1 + t₁.1) % m := by congr 1; omega
              rw [Nat.add_mod, ← hidx, ← Nat.add_mod] at ha
              have ha2 : ((s.1 + t₁.1) % m + (t₁.1 - t₂.1) % m) % m = (s.1 + t₁.1) % m := by
                simpa [Nat.add_mod] using ha
              have hr1 : (s.1 + t₁.1) % m < m := Nat.mod_lt _ (by omega)
              have hr2 : (t₁.1 - t₂.1) % m < m := Nat.mod_lt _ (by omega)
              by_cases hlt : (s.1 + t₁.1) % m + (t₁.1 - t₂.1) % m < m
              · rw [Nat.mod_eq_of_lt hlt] at ha2; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at ha2; omega
            rw [Nat.mod_eq_of_lt (by omega : t₁.1 - t₂.1 < m)] at h0; exact Fin.ext (by omega)
        · rcases huv_end with ⟨_, hv_end⟩ | ⟨_, hu_end⟩
          · exact False.elim (hstep_eq t₂ (φ.injective (h2.trans hv_end.symm)))
          · exact False.elim (hstep_eq t₁ (φ.injective (h1.trans hu_end.symm)))
        · rcases huv_end with ⟨_, hv_end⟩ | ⟨_, hu_end⟩
          · exact False.elim (hstep_eq t₁ (φ.injective (h1.trans hv_end.symm)))
          · exact False.elim (hstep_eq t₂ (φ.injective (h2.trans hu_end.symm)))
      refine hc.2 a b L hL3 ⟨ψFun, hψ_inj⟩ ?_ fun t => hcol ⟨(s.1 + t.1) % m, Nat.mod_lt _ (by omega)⟩
      intro t
      by_cases hlast : t.1 + 1 = L
      · have hmod : (t.1 + 1) % L = 0 := by rw [hlast, Nat.mod_self]
        have hstep_t := hstep ⟨(s.1 + t.1) % m, Nat.mod_lt _ (by omega)⟩
        have hidx_next : (((s.1 + t.1) % m) + 1) % m = (s.1 + L) % m := by
          rw [Nat.mod_add_mod, add_assoc, hlast]
        have hadj_end : G.Adj (φ ⟨(s.1 + t.1) % m, Nat.mod_lt _ (by omega)⟩)
            (φ ⟨(s.1 + L) % m, Nat.mod_lt _ (by omega)⟩) := by
          simpa [hidx_next] using hstep_t
        have hπ_end : π (φ ⟨(s.1 + L) % m, Nat.mod_lt _ (by omega)⟩) =
            π (φ ⟨(s.1 + (t.1 + 1) % L) % m, Nat.mod_lt _ (by omega)⟩) := by
          rw [hmod, Nat.add_zero]
          have hs_eq : (⟨s.1 % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = s :=
            Fin.ext (Nat.mod_eq_of_lt s.2)
          rw [hs_eq]
          rcases huv_end with ⟨hs_u, hL_v⟩ | ⟨hs_v, hL_u⟩
          · rw [hs_u, hL_v, hπ_uv]
          · rw [hs_v, hL_u, hπ_uv]
        change H.Adj (π (φ ⟨(s.1 + t.1) % m, Nat.mod_lt _ (by omega)⟩))
          (π (φ ⟨(s.1 + (t.1 + 1) % L) % m, Nat.mod_lt _ (by omega)⟩))
        rw [← hπ_end]
        exact π.map_rel hadj_end
      · have hlt : t.1 + 1 < L := by omega
        have hmod : (t.1 + 1) % L = t.1 + 1 := Nat.mod_eq_of_lt hlt
        have hstep_t := hstep ⟨(s.1 + t.1) % m, Nat.mod_lt _ (by omega)⟩
        have hidx_next : (((s.1 + t.1) % m) + 1) % m = (s.1 + (t.1 + 1) % L) % m := by
          rw [hmod, Nat.mod_add_mod, add_assoc]
        exact π.map_rel (by simpa [hidx_next] using hstep_t)
    by_cases hd1_3 : 3 ≤ d₁
    · exact harc_cycle i d₁ hd1_3 hd1_lt (Or.inl ⟨hi, hidx_j ▸ hj⟩)
    · by_cases hd2_3 : 3 ≤ d₂
      · exact harc_cycle j d₂ hd2_3 (by omega) (Or.inr ⟨hj, hidx_i ▸ hi⟩)
      · -- Both arcs have length 2: `d₁ = 2` and `d₂ = 2`, so `m = 4` and the midpoints are
        -- distinct common neighbors `x, y` of `u` and `v` receiving the same color!
        have hd1_eq : d₁ = 2 := by omega
        have hd2_eq : d₂ = 2 := by omega
        let ix : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
        let iy : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
        have hux : G.Adj u (φ ix) := by rw [← hi]; exact hstep i
        have hxv : G.Adj (φ ix) v := by
          have h := hstep ix
          have hnext : (⟨(ix.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
            simpa [ix, hd1_eq, Nat.mod_add_mod, add_assoc] using hidx_j
          rwa [hnext, hj] at h
        have hvy : G.Adj v (φ iy) := by rw [← hj]; exact hstep j
        have hyu : G.Adj (φ iy) u := by
          have h := hstep iy
          have hnext : (⟨(iy.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
            simpa [iy, hd2_eq, Nat.mod_add_mod, add_assoc] using hidx_i
          rwa [hnext, hi] at h
        have hix_ne_iy : ix ≠ iy := by
          intro heq
          have hv : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val heq
          have hj_eq : j.1 = (i.1 + 2) % m := by
            have := congrArg Fin.val hidx_j; dsimp only at this; rw [hd1_eq] at this; exact this.symm
          rw [hj_eq, Nat.mod_add_mod, add_assoc] at hv
          have hm4 : m = 4 := by omega
          have h4 : (i.1 + 1) % 4 = (i.1 + (2 + 1)) % 4 := by
            have := hv
            generalize i.1 = n at this ⊢
            rw [hm4] at this
            exact this
          omega
        have hxy_adj : G.Adj (φ ix) (φ iy) :=
          hcommon_clique (φ ix) (φ iy) (fun h => hix_ne_iy (φ.injective h))
            hux hxv.symm hyu.symm hvy
        have hc_xy : c (π (φ ix)) ≠ c (π (φ iy)) := hc.1 _ _ (π.map_rel hxy_adj)
        have hc_u_ne_x : c (π u) ≠ c (π (φ ix)) := hc.1 _ _ (π.map_rel hux)
        have hc_u_ne_y : c (π u) ≠ c (π (φ iy)) := hc.1 _ _ (π.map_rel hyu.symm)
        have hcu : c (π u) = a ∨ c (π u) = b := hi ▸ hcol i
        have hcx : c (π (φ ix)) = a ∨ c (π (φ ix)) = b := hcol ix
        have hcy : c (π (φ iy)) = a ∨ c (π (φ iy)) = b := hcol iy
        rcases hcu with hcu | hcu <;> rcases hcx with hcx | hcx <;> rcases hcy with hcy | hcy
        · exact hc_u_ne_x (hcu.trans hcx.symm)
        · exact hc_u_ne_x (hcu.trans hcx.symm)
        · exact hc_u_ne_y (hcu.trans hcy.symm)
        · exact hc_xy (hcx.trans hcy.symm)
        · exact hc_xy (hcx.trans hcy.symm)
        · exact hc_u_ne_y (hcu.trans hcy.symm)
        · exact hc_u_ne_x (hcu.trans hcx.symm)
        · exact hc_u_ne_x (hcu.trans hcx.symm)
  · -- At least one of `{u, v}` is omitted from `φ`, so `π ∘ φ` is injective!
    have hπφ_inj : Function.Injective (fun i : Fin m => π (φ i)) := by
      intro i₁ i₂ hEq
      rcases hπ_inj _ _ hEq with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact φ.injective h
      · exact False.elim (hboth ⟨⟨i₁, h1⟩, ⟨i₂, h2⟩⟩)
      · exact False.elim (hboth ⟨⟨i₂, h2⟩, ⟨i₁, h1⟩⟩)
    exact hc.2 a b m hm ⟨fun i => π (φ i), hπφ_inj⟩ (fun i => π.map_rel (hstep i)) hcol

/-! ### Single-Vertex Extension & Safe Recoloring Lemmas -/

/-- A `(a, b)`-colored undirected path inside `G` avoiding a vertex `v`. -/
def BichromReachAvoid (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) (v : V)
    (a b : Fin k) (x y : V) : Prop :=
  Relation.ReflTransGen
    (fun p q : V => p ≠ v ∧ q ≠ v ∧ G.Adj p q ∧ (c p = a ∨ c p = b) ∧ (c q = a ∨ c q = b))
    x y

lemma BichromReachAvoid.symm {G : SimpleGraph V} {k : ℕ} {c : V → Fin k} {v : V}
    {a b : Fin k} {x y : V} (h : BichromReachAvoid G c v a b x y) :
    BichromReachAvoid G c v a b y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head
      ⟨hstep.2.1, hstep.1, hstep.2.2.1.symm, hstep.2.2.2.2, hstep.2.2.2.1⟩ ih

/-- If `c` is an acyclic `k`-coloring on `V \ {v}`, then setting `c(v) = α` yields an acyclic
`k`-coloring of `G` whenever `α` differs from all neighbor colors of `v` and no two distinct
same-colored neighbors `u₁ ≠ u₂` of `v` (say of color `β`) are joined by an `(α, β)`-path
in `G - v`. -/
theorem extend_acyclicColoring_vertex [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (v : V) (c : V → Fin k) (α : Fin k)
    (hc_rest : IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v}) k (fun x => c x.1))
    (hprop_v : ∀ u : V, G.Adj v u → c u ≠ α)
    (hno_path : ∀ u₁ u₂ : V, u₁ ≠ u₂ → G.Adj v u₁ → G.Adj v u₂ → c u₁ = c u₂ →
      ¬ BichromReachAvoid G c v α (c u₁) u₁ u₂) :
    IsAcyclicColoring G k (Function.update c v α) := by
  let c' := Function.update c v α
  rw [isAcyclicColoring_iff_no_bichrom_cycle] at hc_rest ⊢
  refine ⟨?_, ?_⟩
  · intro x y hxy
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := (G.ne_of_adj hxy).symm
      simp only [Function.update_self, Function.update_of_ne hyv]
      exact (hprop_v y hxy).symm
    · by_cases hyv : y = v
      · subst hyv
        simp only [Function.update_self, Function.update_of_ne hxv]
        exact hprop_v x hxy.symm
      · simp only [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hc_rest.1 ⟨x, hxv⟩ ⟨y, hyv⟩ hxy
  · intro a b m hm φ hstep hcol
    by_cases hv_on : ∃ i₀ : Fin m, φ i₀ = v
    · rcases hv_on with ⟨i₀, hi₀⟩
      have hne_v : ∀ i : Fin m, i ≠ i₀ → φ i ≠ v := fun i hi heq => hi (φ.injective (heq.trans hi₀.symm))
      let iNext : Fin m := ⟨(i₀.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
      let iPrev : Fin m := ⟨(i₀.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have hiN_ne : iNext ≠ i₀ := fun h => by
        have hv : (i₀.1 + 1) % m = i₀.1 := congrArg Fin.val h
        by_cases hlast : i₀.1 + 1 = m
        · rw [hlast, Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hiP_ne : iPrev ≠ i₀ := fun h => by
        have hv : (i₀.1 + m - 1) % m = i₀.1 := congrArg Fin.val h
        by_cases h0 : i₀.1 = 0
        · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [show i₀.1 + m - 1 = (i₀.1 - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hiN_ne_iP : iNext ≠ iPrev := fun h => by
        have hv : (i₀.1 + 1) % m = (i₀.1 + m - 1) % m := congrArg Fin.val h
        have hsum : (i₀.1 + 2) % m = i₀.1 := by
          have h1 := congrArg (fun x => (x + 1) % m) hv
          rw [Nat.mod_add_mod, Nat.mod_add_mod, add_assoc] at h1
          have h2 : (i₀.1 + m - 1 + 1) % m = i₀.1 := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ i₀.1 + m), Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
          exact h1.trans h2
        by_cases hlt2 : i₀.1 + 2 < m
        · rw [Nat.mod_eq_of_lt hlt2] at hsum; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum; omega
      have hadjN : G.Adj v (φ iNext) := hi₀ ▸ hstep i₀
      have hadjP : G.Adj v (φ iPrev) := by
        have h := (hstep iPrev).symm
        have hnext : (⟨(iPrev.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i₀ :=
          (cyclicPrevEquiv (by omega : 1 ≤ m)).left_inv i₀
        rwa [hnext, hi₀] at h
      have hc0 : c' (φ i₀) = α := by simp [c', hi₀]
      have hα_ab : α = a ∨ α = b := hc0 ▸ hcol i₀
      have hcN_eq : c' (φ iNext) = c (φ iNext) := by
        simp [c', Function.update_of_ne (hne_v iNext hiN_ne)]
      have hcP_eq : c' (φ iPrev) = c (φ iPrev) := by
        simp [c', Function.update_of_ne (hne_v iPrev hiP_ne)]
      have hcN_ne : c (φ iNext) ≠ α := hprop_v (φ iNext) hadjN
      have hcP_ne : c (φ iPrev) ≠ α := hprop_v (φ iPrev) hadjP
      have hcolN : c (φ iNext) = a ∨ c (φ iNext) = b := hcN_eq ▸ hcol iNext
      have hcolP : c (φ iPrev) = a ∨ c (φ iPrev) = b := hcP_eq ▸ hcol iPrev
      have hsame : c (φ iNext) = c (φ iPrev) := by
        rcases hα_ab with rfl | rfl <;> rcases hcolN with hN | hN <;> rcases hcolP with hP | hP
        · exact absurd hN hcN_ne
        · exact absurd hN hcN_ne
        · exact absurd hP hcP_ne
        · exact hN.trans hP.symm
        · exact hN.trans hP.symm
        · exact absurd hP hcP_ne
        · exact absurd hN hcN_ne
        · exact absurd hN hcN_ne
      -- The other color in `{a, b}` is `β = c (φ iNext)`.
      have hab_set : ∀ i : Fin m, i ≠ i₀ → c (φ i) = α ∨ c (φ i) = c (φ iNext) := fun i hi => by
        have hci : c (φ i) = a ∨ c (φ i) = b := by
          simpa [c', Function.update_of_ne (hne_v i hi)] using hcol i
        rcases hα_ab with rfl | rfl <;> rcases hcolN with hN | hN <;> rcases hci with h | h
        · exact Or.inl h
        · exact absurd hN hcN_ne
        · exact Or.inl h
        · exact Or.inr (h.trans hN.symm)
        · exact Or.inr (h.trans hN.symm)
        · exact Or.inl h
        · exact absurd hN hcN_ne
        · exact Or.inl h
      -- Walk along `φ` from `iNext` to `iPrev` (steps `t = 0, ..., m - 2`), avoiding `v`!
      have hreach : ∀ t : ℕ, t ≤ m - 2 →
          BichromReachAvoid G c v α (c (φ iNext)) (φ iNext)
            (φ ⟨(iNext.1 + t) % m, Nat.mod_lt _ (by omega)⟩) := fun t => by
        induction t with
        | zero =>
          intro _
          have h0 : (⟨(iNext.1 + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = iNext :=
            Fin.ext (by simp [Nat.mod_eq_of_lt iNext.2])
          rw [h0]; exact Relation.ReflTransGen.refl
        | succ t ih =>
          intro ht
          let idx1 : Fin m := ⟨(iNext.1 + t) % m, Nat.mod_lt _ (by omega)⟩
          let idx2 : Fin m := ⟨(iNext.1 + (t + 1)) % m, Nat.mod_lt _ (by omega)⟩
          have hne_i0 : ∀ r : ℕ, r ≤ m - 2 →
              (⟨(iNext.1 + r) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠ i₀ := fun r hr heq => by
            have hv : (iNext.1 + r) % m = i₀.1 := congrArg Fin.val heq
            dsimp only [iNext] at hv
            rw [Nat.mod_add_mod, add_assoc] at hv
            have h1 : (1 + r) % m = 0 := by
              have hr1 : (1 + r) % m < m := Nat.mod_lt _ (by omega)
              have hi0lt : i₀.1 < m := i₀.2
              by_cases hlt : i₀.1 + (1 + r) < m
              · rw [Nat.mod_eq_of_lt hlt] at hv; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
            rw [Nat.mod_eq_of_lt (by omega : 1 + r < m)] at h1; omega
          have h1ne : idx1 ≠ i₀ := hne_i0 t (by omega)
          have h2ne : idx2 ≠ i₀ := hne_i0 (t + 1) ht
          have hstep_12 : G.Adj (φ idx1) (φ idx2) := by
            have h := hstep idx1
            have hidx : (⟨(idx1.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = idx2 := by
              apply Fin.ext; dsimp only [idx1, idx2]; rw [Nat.mod_add_mod, add_assoc]
            rwa [hidx] at h
          exact Relation.ReflTransGen.tail (ih (by omega))
            ⟨hne_v idx1 h1ne, hne_v idx2 h2ne, hstep_12, hab_set idx1 h1ne, hab_set idx2 h2ne⟩
      have hreach_end := hreach (m - 2) le_rfl
      have hend_eq : (⟨(iNext.1 + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = iPrev := by
        apply Fin.ext; dsimp only [iNext, iPrev]
        rw [Nat.mod_add_mod, show i₀.1 + 1 + (m - 2) = i₀.1 + m - 1 by omega]
      rw [hend_eq] at hreach_end
      exact hno_path (φ iNext) (φ iPrev) (fun h => hiN_ne_iP (φ.injective h)) hadjN hadjP hsame hreach_end
    · push Not at hv_on
      let φ' : Fin m ↪ {x : V // x ≠ v} :=
        ⟨fun i => ⟨φ i, hv_on i⟩, fun i j h => φ.injective (congrArg Subtype.val h)⟩
      exact hc_rest.2 a b m hm φ' hstep (fun i => by
        change c (φ i) = a ∨ c (φ i) = b
        simpa [c', Function.update_of_ne (hv_on i)] using hcol i)

/-- If `u₁ ≠ u₂` have `c u₁ = c u₂ = β ≠ α` and `u₁` has NO neighbor of color `α` in `G - v`,
then `u₁` and `u₂` cannot be joined by an `(α, β)`-path in `G - v`. -/
lemma not_bichromReachAvoid_of_no_nbr_color {G : SimpleGraph V} {k : ℕ} {c : V → Fin k}
    {v u₁ u₂ : V} {α : Fin k}
    (hprop_rest : ∀ x y : V, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y)
    (hne : u₁ ≠ u₂) (_hα : c u₁ ≠ α)
    (hno : ∀ w : V, w ≠ v → G.Adj u₁ w → c w ≠ α) :
    ¬ BichromReachAvoid G c v α (c u₁) u₁ u₂ := by
  intro hreach
  cases hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact hne rfl
  | @head _ z hstep _ _ =>
    rcases hstep with ⟨huv, hyv, huy, _, hcy⟩
    rcases hcy with hcyα | hcyβ
    · exact hno z hyv huy hcyα
    · exact hprop_rest u₁ z huv hyv huy hcyβ.symm

/-- Corollary (Unique-Color Neighbors Extension): if all neighbors of `v` have pairwise distinct
colors under `c` on `G - v`, then ANY color `α` not appearing on `N(v)` extends `c` to an
acyclic `k`-coloring of `G`. -/
theorem extend_acyclicColoring_of_inj_nbrs [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (v : V) (c : V → Fin k) (α : Fin k)
    (hc_rest : IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v}) k (fun x => c x.1))
    (hprop_v : ∀ u : V, G.Adj v u → c u ≠ α)
    (hinj : ∀ u₁ u₂ : V, G.Adj v u₁ → G.Adj v u₂ → c u₁ = c u₂ → u₁ = u₂) :
    IsAcyclicColoring G k (Function.update c v α) :=
  extend_acyclicColoring_vertex v c α hc_rest hprop_v
    (fun u₁ u₂ hne h1 h2 hEq => absurd (hinj u₁ u₂ h1 h2 hEq) hne)

/-- Safe Single-Vertex Recoloring: if `c` is an acyclic `k`-coloring of `G`, `u` has pairwise
distinct colors on `N(u)`, and `α` does not appear on `N(u)`, then `Function.update c u α` is
still an acyclic `k`-coloring of `G`. -/
theorem recolor_vertex_acyclic_of_inj_nbrs [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (u : V) (c : V → Fin k) (α : Fin k)
    (hc : IsAcyclicColoring G k c)
    (hprop_u : ∀ w : V, G.Adj u w → c w ≠ α)
    (hinj : ∀ w₁ w₂ : V, G.Adj u w₁ → G.Adj u w₂ → c w₁ = c w₂ → w₁ = w₂) :
    IsAcyclicColoring G k (Function.update c u α) :=
  extend_acyclicColoring_of_inj_nbrs u c α (hc.induce {x : V | x ≠ u}) hprop_u hinj

/-! ### Universal Orientation Bridges (`HoleRotation` & `DirectedTreewidth`) -/

/-- Helper: in any oriented digraph `D` (`D.IsOriented`), any non-acyclic vertex subset `S`
contains a simple undirected cycle of length `m ≥ 3` in the underlying simple graph `G`
(`∀ u v, D.adj u v → G.Adj u v`). -/
theorem exists_undirCycle_of_not_digraph_isAcyclic [DecidableEq V]
    {G : SimpleGraph V} {D : Digraph V} (hOr : D.IsOriented)
    (hsub : ∀ u v : V, D.adj u v → G.Adj u v)
    {S : Finset V} (hnot : ¬ D.IsAcyclic S) :
    ∃ m : ℕ, ∃ (hm : 3 ≤ m), ∃ φ : Fin m ↪ V,
      (∀ i : Fin m, φ i ∈ S) ∧
      (∀ i : Fin m, G.Adj (φ i) (φ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)) := by
  unfold Digraph.IsAcyclic at hnot
  push Not at hnot
  obtain ⟨v₀, hv₀⟩ := hnot
  -- Convert `TransGen (D.stepIn S) v₀ v₀` into a nonempty directed closed walk list in `S`.
  have hex_list : ∀ {x y : V}, Relation.TransGen (D.stepIn S) x y →
      ∃ l : List V, ∃ (hl1 : 1 ≤ l.length),
        (∀ w ∈ l, w ∈ S) ∧
        (l.head? = some x) ∧
        (∀ i : ℕ, (hi : i + 1 < l.length) → D.adj (l[i]'(by omega)) (l[i + 1]'hi)) ∧
        D.adj (l[l.length - 1]'(by omega)) y := by
    intro x y hr
    induction hr with
    | single h =>
      exact ⟨[x], by simp, fun w hw => by rw [List.mem_singleton.mp hw]; exact h.1,
        rfl, fun i hi => by simp at hi, by simpa using h.2.2⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨l, hl1, hlS, hhead, hsteps, hlast⟩
      refine ⟨l ++ [b], by simp, fun w hw => ?_, ?_, ?_, ?_⟩
      · rcases List.mem_append.mp hw with h1 | h2
        · exact hlS w h1
        · rw [List.mem_singleton.mp h2]; exact hbc.1
      · cases l with
        | nil => simp at hl1
        | cons a r => simpa using hhead
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < l.length
        · rw [List.getElem_append_left (by omega : i < l.length),
              List.getElem_append_left hlt]
          exact hsteps i hlt
        · have hi_eq : i = l.length - 1 := by omega
          rw [List.getElem_append_left (by omega : i < l.length),
              List.getElem_append_right (by omega : l.length ≤ i + 1)]
          have hidx0 : i + 1 - l.length = 0 := by omega
          simp only [hidx0, List.getElem_singleton]
          simpa [hi_eq] using hlast
      · rw [List.getElem_append_right (by simp)]
        simp [hbc.2.2]
  -- Pick a shortest directed closed walk `l` in `S` (length `m ≥ 1`).
  have hex_len : ∃ m : ℕ, ∃ (hm1 : 1 ≤ m), ∃ l : List V, ∃ (hlen : l.length = m),
      (∀ w ∈ l, w ∈ S) ∧
      (∀ i : ℕ, (hi : i + 1 < m) → D.adj (l[i]'(by omega)) (l[i + 1]'(by omega))) ∧
      D.adj (l[m - 1]'(by omega)) (l[0]'(by omega)) := by
    obtain ⟨l, hl1, hlS, hhead, hsteps, hlast⟩ := hex_list hv₀
    refine ⟨l.length, hl1, l, rfl, hlS, hsteps, ?_⟩
    have h0 : l[0]'(by omega) = v₀ := by
      have hq := List.head?_eq_getElem? (l := l)
      rw [hhead, List.getElem?_eq_getElem (by omega)] at hq
      exact (Option.some.inj hq).symm
    rwa [h0]
  let m := Nat.find hex_len
  have hm_spec := Nat.find_spec hex_len
  rcases hm_spec with ⟨hm1, l, hlen, hlS, hsteps, hclose⟩
  -- Minimality forces `l.Nodup`!
  have hnodup : l.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    by_contra hne
    have hval : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
    have hlt_case : ∀ (x y : Fin l.length), l[x.1]'x.2 = l[y.1]'y.2 → x.1 < y.1 → False := by
      intro x y hxy hlt
      let k := y.1 - x.1
      have hk_pos : 1 ≤ k := by omega
      have hk_lt : k < m := by have := y.2; omega
      let l' : List V := List.ofFn fun j : Fin k => l[x.1 + j.1]'(by have := y.2; omega)
      have hl'_len : l'.length = k := List.length_ofFn
      refine Nat.find_min hex_len hk_lt ⟨hk_pos, l', hl'_len, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_ofFn.mp hw with ⟨j, rfl⟩
        exact hlS _ (List.getElem_mem _)
      · intro i hi
        simp only [l', List.getElem_ofFn]
        have h := hsteps (x.1 + i) (by have := y.2; omega)
        simpa [add_assoc] using h
      · simp only [l', List.getElem_ofFn, Nat.add_zero]
        have h := hsteps (x.1 + (k - 1)) (by have := y.2; omega)
        have h2 : l[x.1 + (k - 1) + 1]'(by have := y.2; omega) = l[x.1]'x.2 := by
          calc l[x.1 + (k - 1) + 1]'(by have := y.2; omega)
              = l[y.1]'y.2 := by congr 1; omega
            _ = l[x.1]'x.2 := hxy.symm
        rwa [h2] at h
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact hlt_case a b hab hlt
    · exact hlt_case b a hab.symm hgt
  -- Since `D` is loopless and oriented (no digons!), `m ≥ 3`!
  have hm3 : 3 ≤ m := by
    by_contra hlt3
    have h12 : m = 1 ∨ m = 2 := by omega
    rcases h12 with hm1' | hm2'
    · have hidx : l[m - 1]'(by omega) = l[0]'(by omega) := by congr 1; omega
      rw [hidx] at hclose
      exact D.loopless _ hclose
    · have h01 : D.adj (l[0]'(by omega)) (l[1]'(by omega)) := hsteps 0 (by omega)
      have hidx : l[m - 1]'(by omega) = l[1]'(by omega) := by congr 1; omega
      rw [hidx] at hclose
      exact hOr _ _ h01 hclose
  let φ : Fin m ↪ V :=
    ⟨fun i => l[i.1]'(by omega), fun i j hij => by
      have h := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
      have hval : (⟨i.1, by omega⟩ : Fin l.length).1 = (⟨j.1, by omega⟩ : Fin l.length).1 :=
        congrArg Fin.val h
      exact Fin.ext hval⟩
  refine ⟨m, hm3, φ, fun i => hlS _ (List.getElem_mem _), fun i => ?_⟩
  change G.Adj (l[i.1]'(by omega)) (l[(i.1 + 1) % m]'(by have := Nat.mod_lt (i.1 + 1) (by omega : 0 < m); omega))
  by_cases hlast : i.1 + 1 = m
  · have hmod : (i.1 + 1) % m = 0 := by rw [hlast, Nat.mod_self]
    have h1 : l[i.1]'(by omega) = l[m - 1]'(by omega) := by congr 1; omega
    have h2 : l[(i.1 + 1) % m]'(by have := Nat.mod_lt (i.1 + 1) (by omega : 0 < m); omega) = l[0]'(by omega) := by
      congr 1
    rw [h1, h2]
    exact hsub _ _ hclose
  · have hlt : i.1 + 1 < m := by omega
    have hmod : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt hlt
    have h2 : l[(i.1 + 1) % m]'(by have := Nat.mod_lt (i.1 + 1) (by omega : 0 < m); omega) = l[i.1 + 1]'(by omega) := by
      congr 1
    rw [h2]
    exact hsub _ _ (hsteps i.1 hlt)

/-- **Universal Orientation Bridge 1 (2-Color Forests Are DAGs in Every Orientation):**
For EVERY undirected acyclic `k`-coloring `c` of `G`, EVERY oriented digraph `D` (`D.IsOriented`)
whose arcs lie in `G`, and EVERY pair of colors `a b : Fin k`, the induced subdigraph of `D` on
`{v | c v = a ∨ c v = b}` is acyclic (`D.IsAcyclic`). -/
theorem acyclicColoring_twoColor_forest_acyclic_orient [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {c : V → Fin k}
    (hc : IsAcyclicColoring G k c)
    (D : Digraph V) (hOr : D.IsOriented)
    (hsub : ∀ u v : V, D.adj u v → G.Adj u v) (a b : Fin k) :
    D.IsAcyclic (Finset.univ.filter fun v : V => c v = a ∨ c v = b) := by
  by_contra hnot
  obtain ⟨m, hm3, φ, hmem, hstep⟩ := exists_undirCycle_of_not_digraph_isAcyclic hOr hsub hnot
  exact ((isAcyclicColoring_iff_no_bichrom_cycle G k c).mp hc).2 a b m hm3 φ hstep
    (fun i => (Finset.mem_filter.mp (hmem i)).2)

/-- **Universal Orientation Bridge 2 (Directed Acyclic `⌈k / 2⌉`-Coloring):**
Any undirected acyclic `k`-coloring of `G` yields an integral directed acyclic `((k + 1) / 2)`-
coloring of EVERY orientation `D` of `G` (pairing colors `(0, 1), (2, 3), ...`).
At `k = 4`, this gives an integral directed acyclic `2`-coloring; at `k = 5, 6`, a directed
acyclic `3`-coloring; at `k = 7, 8`, a directed acyclic `4`-coloring. -/
theorem hasAcyclicColoring_implies_directed_acyclicColoring [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hG : HasAcyclicColoring G k)
    (D : Digraph V) (hOr : D.IsOriented)
    (hsub : ∀ u v : V, D.adj u v → G.Adj u v) :
    ∃ c' : V → Fin ((k + 1) / 2), D.IsAcyclicColoring ((k + 1) / 2) c' := by
  rcases hG with ⟨c, hc⟩
  let c' : V → Fin ((k + 1) / 2) := fun v => ⟨(c v).1 / 2, by have := (c v).2; omega⟩
  refine ⟨c', fun j => ?_⟩
  have h2j : 2 * j.1 < k := by have := j.2; omega
  let a : Fin k := ⟨2 * j.1, h2j⟩
  let b : Fin k := if h : 2 * j.1 + 1 < k then ⟨2 * j.1 + 1, h⟩ else a
  have hsub_cls : (Finset.univ.filter fun v : V => c' v = j) ⊆
      (Finset.univ.filter fun v : V => c v = a ∨ c v = b) := by
    intro v hv
    have hdiv : (c v).1 / 2 = j.1 := congrArg Fin.val (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    by_cases heven : (c v).1 = 2 * j.1
    · left; exact Fin.ext heven
    · have hodd : (c v).1 = 2 * j.1 + 1 := by omega
      have hlt : 2 * j.1 + 1 < k := hodd ▸ (c v).2
      right; simp only [b, hlt, ↓reduceDIte]; exact Fin.ext hodd
  exact (acyclicColoring_twoColor_forest_acyclic_orient hc D hOr hsub a b).mono hsub_cls

/-- **Universal Orientation Bridge 3 (`HasRandomDAG D (2 / k)`):**
For `2 ≤ k`, any undirected acyclic `k`-coloring of `G` yields a random induced DAG with vertex
marginal `2 / k` in EVERY orientation `D` of `G` (by choosing an ordered pair of distinct colors
`(a, b)` uniformly at random). -/
theorem hasAcyclicColoring_implies_randomDAG [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) (hG : HasAcyclicColoring G k)
    (D : Digraph V) (hOr : D.IsOriented)
    (hsub : ∀ u v : V, D.adj u v → G.Adj u v) :
    HasRandomDAG D (2 / (k : ℝ)) := by
  rcases hG with ⟨c, hc⟩
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hpairs_card : pairs.card = k * (k - 1) := by
    have hdiag : (Finset.univ.filter fun p : Fin k × Fin k => p.1 = p.2).card = k := by
      have hbij : (Finset.univ.filter fun p : Fin k × Fin k => p.1 = p.2) =
          (Finset.univ : Finset (Fin k)).image (fun a => (a, a)) := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have htot : pairs.card + (Finset.univ.filter fun p : Fin k × Fin k => p.1 = p.2).card = k * k := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k × Fin k))) (p := fun p : Fin k × Fin k => p.1 = p.2)
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsum
      have hne_eq : (Finset.univ.filter fun p : Fin k × Fin k => ¬ p.1 = p.2) = pairs := rfl
      rw [hne_eq] at hsum
      omega
    have hmul : k * (k - 1) + k = k * k := by
      cases k with
      | zero => omega
      | succ n => simp [Nat.mul_succ]
    omega
  have hN_pos : (0 : ℝ) < (pairs.card : ℝ) := by
    rw [hpairs_card]
    have hpos_nat : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast hpos_nat
  let setOfPair (p : Fin k × Fin k) : Finset V :=
    Finset.univ.filter fun v : V => c v = p.1 ∨ c v = p.2
  let μ : Finset V → ℝ := fun S =>
    ((pairs.filter fun p => setOfPair p = S).card : ℝ) / (pairs.card : ℝ)
  refine ⟨μ, fun S => div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos), ?_, ?_, ?_⟩
  · intro S hpos
    refine ⟨Finset.subset_univ S, ?_⟩
    have hnum_pos : (0 : ℝ) < ((pairs.filter fun p => setOfPair p = S).card : ℝ) :=
      (div_pos_iff_of_pos_right hN_pos).mp hpos
    have hcard_pos : 0 < (pairs.filter fun p => setOfPair p = S).card := by exact_mod_cast hnum_pos
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
    rw [← (Finset.mem_filter.mp hp).2]
    exact acyclicColoring_twoColor_forest_acyclic_orient hc D hOr hsub p.1 p.2
  · dsimp only [μ]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hpart : ∑ S : Finset V, (pairs.filter fun p => setOfPair p = S).card = pairs.card := by
      have := Finset.card_eq_sum_card_fiberwise (s := pairs) (t := (Finset.univ : Finset (Finset V)))
        (f := setOfPair) (fun _ _ => Finset.mem_univ _)
      exact this.symm
    rw [hpart, div_self (ne_of_gt hN_pos)]
  · intro v _
    let goodPairs : Finset (Fin k × Fin k) := pairs.filter fun p => v ∈ setOfPair p
    have hgood_eq : goodPairs = pairs.filter fun p => p.1 = c v ∨ p.2 = c v := by
      ext p; simp [goodPairs, setOfPair, eq_comm]
    have hgood_card : goodPairs.card = 2 * (k - 1) := by
      rw [hgood_eq]
      let A1 : Finset (Fin k × Fin k) := pairs.filter fun p => p.1 = c v
      let A2 : Finset (Fin k × Fin k) := pairs.filter fun p => p.2 = c v
      have hunion : (pairs.filter fun p => p.1 = c v ∨ p.2 = c v) = A1 ∪ A2 := by
        ext p; simp [A1, A2, and_or_left]
      have hdisj : Disjoint A1 A2 := Finset.disjoint_left.mpr fun p h1 h2 => by
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        exact hne ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
      have hA1 : A1.card = k - 1 := by
        have hbij : A1 = ((Finset.univ : Finset (Fin k)).erase (c v)).image (fun b => (c v, b)) := by
          ext ⟨x, y⟩
          simp only [A1, pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_erase]
          constructor
          · rintro ⟨hxy, rfl⟩; exact ⟨y, ⟨hxy.symm, trivial⟩, rfl⟩
          · rintro ⟨b, ⟨hne, _⟩, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨hne.symm, rfl⟩
        rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hA2 : A2.card = k - 1 := by
        have hbij : A2 = ((Finset.univ : Finset (Fin k)).erase (c v)).image (fun a => (a, c v)) := by
          ext ⟨x, y⟩
          simp only [A2, pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_erase]
          constructor
          · rintro ⟨hxy, rfl⟩; exact ⟨x, ⟨hxy, trivial⟩, rfl⟩
          · rintro ⟨a, ⟨hne, _⟩, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨hne, rfl⟩
        rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [hunion, Finset.card_union_of_disjoint hdisj, hA1, hA2]; omega
    have hsum_v : (∑ S : Finset V, if v ∈ S then μ S else 0) = (goodPairs.card : ℝ) / (pairs.card : ℝ) := by
      have hfilt : (∑ S : Finset V, if v ∈ S then μ S else 0) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), μ S :=
        (Finset.sum_filter _ _).symm
      rw [hfilt]
      dsimp only [μ]
      rw [← Finset.sum_div, ← Nat.cast_sum]
      congr 2
      have hfib := Finset.card_eq_sum_card_fiberwise (s := goodPairs)
        (t := Finset.univ.filter fun S : Finset V => v ∈ S) (f := setOfPair)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      rw [hfib]
      refine Finset.sum_congr rfl fun S hS => ?_
      congr 1
      ext p
      simp only [goodPairs, Finset.mem_filter]
      constructor
      · rintro ⟨hp, rfl⟩; exact ⟨⟨hp, (Finset.mem_filter.mp hS).2⟩, rfl⟩
      · rintro ⟨⟨hp, _⟩, hEq⟩; exact ⟨hp, hEq⟩
    have hval_eq : 2 / (k : ℝ) ≤ (goodPairs.card : ℝ) / (pairs.card : ℝ) := by
      rw [hgood_card, hpairs_card]
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := by
        have : 0 < k - 1 := by omega
        positivity
      push_cast
      field_simp [hk_ne, hk1_ne]
      exact le_of_eq (by ring)
    refine le_trans hval_eq (le_of_eq ?_)
    rw [← hsum_v]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hvS : v ∈ S <;> simp [hvS]

/-- **Universal Orientation Bridge 4 (`HasFracAcyclicCover D (k / 2)`):**
For `2 ≤ k`, any undirected acyclic `k`-coloring of `G` yields a fractional acyclic cover of
weight `k / 2` in EVERY orientation `D` of `G`. -/
theorem hasAcyclicColoring_implies_fracAcyclicCover [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) (hG : HasAcyclicColoring G k)
    (D : Digraph V) (hOr : D.IsOriented)
    (hsub : ∀ u v : V, D.adj u v → G.Adj u v) :
    D.HasFracAcyclicCover ((k : ℝ) / 2) := by
  have hrand := hasAcyclicColoring_implies_randomDAG hk hG D hOr hsub
  have hp : (0 : ℝ) < 2 / (k : ℝ) := by positivity
  have hcov := hasFracAcyclicCover_of_hasRandomDAG hp hrand
  have heq : 1 / (2 / (k : ℝ)) = (k : ℝ) / 2 := by
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    field_simp [hk_ne]
  rwa [heq] at hcov

end CoreAPI

/-! ## Section 2: Forests, Partial `k`-Trees, `K₄`-Minor-Free & Bounded-Degree Graphs -/

section SparseAndTreewidth

variable {V : Type*}

/-- Every finite forest (`G.IsAcyclic`) is acyclically `2`-colorable. -/
theorem forest_hasAcyclicTwoColoring.{u} {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hF : G.IsAcyclic) : HasAcyclicColoring G 2 := by
  suffices h : ∀ (n : ℕ) {U : Type u} [Fintype U] [DecidableEq U] (H : SimpleGraph U),
      Fintype.card U = n → H.IsAcyclic → HasAcyclicColoring H 2 from
    h (Fintype.card V) G rfl hF
  intro n
  induction n with
  | zero =>
    intro U _ _ H hcard _
    exact HasAcyclicColoring.of_card_le H (by omega)
  | succ m ih =>
    intro U _ _ H hcard hH
    have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    -- Since `H` is acyclic, some vertex `v` has degree `≤ 1`!
    have hex_deg1 : ∃ v : U, undirDeg H v ≤ 1 := by
      by_contra hall
      push Not at hall
      obtain ⟨k, hcyc⟩ := exists_undirCycle_of_minDeg_ge_two (G := H) (fun v => by have := hall v; omega)
      exact not_isAcyclic_of_hasUndirCycleOfLen hcyc hH
    obtain ⟨v, hvdeg⟩ := hex_deg1
    let H' := inducedSubgraph H {x : U | x ≠ v}
    have hcard' : Fintype.card {x : U // x ≠ v} = m := by
      have h1 : Fintype.card {x : U // x ≠ v} = Fintype.card U - 1 := by
        rw [show Fintype.card {x : U // x ≠ v} = Fintype.card {x : U // ¬ x = v} from
            Fintype.card_congr (Equiv.refl _),
          Fintype.card_subtype_compl, Fintype.card_unique (α := {x : U // x = v})]
      omega
    have hH' : H'.IsAcyclic := by
      rw [isAcyclic_iff_no_hasUndirCycleOfLen] at hH ⊢
      intro k ⟨hk, φ, hstep⟩
      exact hH k ⟨hk, ⟨fun i => (φ i).1, fun i j h => φ.injective (Subtype.ext h)⟩, hstep⟩
    obtain ⟨c', hc'⟩ := ih H' hcard' hH'
    let cFull : U → Fin 2 := fun x => if h : x ≠ v then c' ⟨x, h⟩ else 0
    have hc_rest : IsAcyclicColoring (inducedSubgraph H {x : U | x ≠ v}) 2 (fun x => cFull x.1) := by
      convert hc' using 1
      ext ⟨x, hx⟩
      have hxv : x ≠ v := hx
      simp [cFull, hxv]
    -- Since `deg(v) ≤ 1`, pick `α : Fin 2` avoiding the (at most one) neighbor color of `v`.
    have hex_α : ∃ α : Fin 2, ∀ u : U, H.Adj v u → cFull u ≠ α := by
      by_cases hnbr : ∃ u : U, H.Adj v u
      · rcases hnbr with ⟨u₀, hu₀⟩
        refine ⟨1 - cFull u₀, fun u hu => ?_⟩
        have hueq : u = u₀ := by
          have hmem1 : u ∈ Finset.univ.filter (fun w => H.Adj v w) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
          have hmem2 : u₀ ∈ Finset.univ.filter (fun w => H.Adj v w) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩
          exact Finset.card_le_one.mp hvdeg u hmem1 u₀ hmem2
        rw [hueq]
        have h2 : cFull u₀ = 0 ∨ cFull u₀ = 1 := by
          have hlt := (cFull u₀).2
          by_cases h0 : (cFull u₀).1 = 0
          · left; exact Fin.ext h0
          · right; exact Fin.ext (by omega)
        rcases h2 with h0 | h0 <;> rw [h0] <;> decide
      · push Not at hnbr
        exact ⟨0, fun u hu => absurd hu (hnbr u)⟩
    obtain ⟨α, hα⟩ := hex_α
    refine ⟨Function.update cFull v α, extend_acyclicColoring_of_inj_nbrs v cFull α hc_rest hα ?_⟩
    intro u₁ u₂ h1 h2 _
    have hm1 : u₁ ∈ Finset.univ.filter (fun w => H.Adj v w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    have hm2 : u₂ ∈ Finset.univ.filter (fun w => H.Adj v w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    exact Finset.card_le_one.mp hvdeg u₁ hm1 u₂ hm2

/-- **Every finite partial `k`-tree is acyclically `(k + 1)`-colorable!**
In a `k`-tree ordered by its simplicial elimination ordering, each vertex has at most `k`
earlier neighbors forming a clique, so in any proper `(k + 1)`-coloring of the prefix all
earlier neighbors have pairwise distinct colors, and the greedy extension never creates a
bichromatic cycle. -/
theorem isPartialKTree_hasAcyclicColoring [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hG : IsPartialKTree G k) :
    HasAcyclicColoring G (k + 1) := by
  rcases hG with ⟨H, ⟨ord, hord⟩, hGH⟩
  suffices hH : HasAcyclicColoring H (k + 1) from hH.mono hGH
  let H' : SimpleGraph (Fin (Fintype.card V)) :=
    { Adj := fun i j => H.Adj (ord i) (ord j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => H.loopless.irrefl (ord i) h⟩ }
  have hiso : GraphIso H' H := ⟨ord, fun {i j} => Iff.rfl⟩
  rw [← HasAcyclicColoring.of_iso hiso]
  -- Induct on prefix size `m ≤ Fintype.card V`.
  suffices hpref : ∀ (m : ℕ), m ≤ Fintype.card V →
      HasAcyclicColoring (inducedSubgraph H' {i : Fin (Fintype.card V) | i.1 < m}) (k + 1) by
    obtain ⟨c, hc⟩ := hpref (Fintype.card V) le_rfl
    let e : GraphIso H' (inducedSubgraph H' {i : Fin (Fintype.card V) | i.1 < Fintype.card V}) :=
      ⟨⟨fun i => ⟨i, i.2⟩, fun x => x.1, fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩
    exact (HasAcyclicColoring.of_iso e).mpr ⟨c, hc⟩
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun x => absurd x.2 (Nat.not_lt_zero _),
      (isAcyclicColoring_iff_no_bichrom_cycle _ _ _).mpr
        ⟨fun x => absurd x.2 (Nat.not_lt_zero _),
         fun _ _ len hlen φ _ _ => absurd (φ ⟨0, by omega⟩).2 (Nat.not_lt_zero _)⟩⟩
  | succ r ih =>
    intro hrm
    obtain ⟨cPrev, hcPrev⟩ := ih (by omega)
    let cur : {i : Fin (Fintype.card V) // i.1 < r + 1} := ⟨⟨r, by omega⟩, Nat.lt_succ_self r⟩
    let Hsub := inducedSubgraph H' {i : Fin (Fintype.card V) | i.1 < r + 1}
    let cFull : {i : Fin (Fintype.card V) // i.1 < r + 1} → Fin (k + 1) := fun x =>
      if h : x.1.1 < r then cPrev ⟨x.1, h⟩ else 0
    let hrest_iso : GraphIso (inducedSubgraph Hsub {x | x ≠ cur})
        (inducedSubgraph H' {i : Fin (Fintype.card V) | i.1 < r}) :=
      ⟨⟨fun x => ⟨x.1.1, by
          change x.1.1.1 < r
          have h1 : x.1.1.1 < r + 1 := x.1.2
          have h2 : x.1.1.1 ≠ r := fun h => x.2 (Subtype.ext (Fin.ext h))
          omega⟩,
        fun y => ⟨⟨y.1, Nat.lt_succ_of_lt y.2⟩, fun h => by
          have hv : y.1.1 = r := congrArg (fun z : {i : Fin (Fintype.card V) // i.1 < r + 1} => z.1.1) h
          have hy : y.1.1 < r := y.2
          omega⟩,
        fun x => Subtype.ext (Subtype.ext (Fin.ext rfl)),
        fun y => Subtype.ext (Fin.ext rfl)⟩, fun {_ _} => Iff.rfl⟩
    have hc_rest : IsAcyclicColoring (inducedSubgraph Hsub {x | x ≠ cur}) (k + 1)
        (fun x => cFull x.1) := by
      have hpull := isAcyclicColoring_of_inj_hom
        ⟨hrest_iso, fun h => hrest_iso.map_rel_iff.mpr h⟩ hrest_iso.injective hcPrev
      convert hpull using 1
      ext x
      have hlt : x.1.1.1 < r := by
        have h1 : x.1.1.1 < r + 1 := x.1.2
        have h2 : x.1.1.1 ≠ r := fun h => x.2 (Subtype.ext (Fin.ext h))
        omega
      simp only [cFull, hlt, ↓reduceDIte, Function.comp_apply, hrest_iso]
      rfl
    -- Neighbors of `cur` in `Hsub` are earlier neighbors of `⟨r, _⟩`, forming a clique of size `≤ k`.
    let nbrs : Finset (Fin (Fintype.card V)) :=
      Finset.univ.filter fun j : Fin (Fintype.card V) => j < cur.1 ∧ H.Adj (ord j) (ord cur.1)
    have hnbrs_card : nbrs.card ≤ k := by
      have h2 := (hord cur.1).2
      exact (le_of_eq h2).trans (min_le_right _ _)
    let used : Finset (Fin (k + 1)) :=
      (Finset.univ.filter fun x : {i : Fin (Fintype.card V) // i.1 < r + 1} => Hsub.Adj cur x).image cFull
    have hused_le : used.card ≤ k := by
      have hsub_img :
          (Finset.univ.filter fun x : {i : Fin (Fintype.card V) // i.1 < r + 1} => Hsub.Adj cur x).image
            Subtype.val ⊆ nbrs := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩
        have hadj : H.Adj (ord cur.1) (ord x.1) := (Finset.mem_filter.mp hx).2
        have hne : x.1 ≠ cur.1 := fun h => H.loopless.irrefl (ord cur.1) (h ▸ hadj)
        have hlt : x.1 < cur.1 := by
          have h1 := x.2
          have h2 : x.1.1 ≠ r := fun h => hne (Fin.ext h)
          change x.1.1 < r; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj.symm⟩
      calc used.card
          ≤ (Finset.univ.filter fun x : {i : Fin (Fintype.card V) // i.1 < r + 1} => Hsub.Adj cur x).card :=
            Finset.card_image_le
        _ = ((Finset.univ.filter fun x : {i : Fin (Fintype.card V) // i.1 < r + 1} => Hsub.Adj cur x).image
              Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ nbrs.card := Finset.card_le_card hsub_img
        _ ≤ k := hnbrs_card
    have hex_α : ∃ α : Fin (k + 1), α ∉ used := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset (Fin (k + 1))) ⊆ used := fun a _ => hall a
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨α, hα⟩ := hex_α
    refine ⟨Function.update cFull cur α,
      extend_acyclicColoring_of_inj_nbrs cur cFull α hc_rest ?_ ?_⟩
    · intro u hu hEq
      exact hα (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, hEq⟩)
    · intro u₁ u₂ h1 h2 hEq
      by_contra hne
      have hne1 : u₁ ≠ cur := (Hsub.ne_of_adj h1).symm
      have hne2 : u₂ ≠ cur := (Hsub.ne_of_adj h2).symm
      have hlt1 : u₁.1 < cur.1 := by
        have := u₁.2; have hv : u₁.1.1 ≠ r := fun h => hne1 (Subtype.ext (Fin.ext h))
        change u₁.1.1 < r; omega
      have hlt2 : u₂.1 < cur.1 := by
        have := u₂.2; have hv : u₂.1.1 ≠ r := fun h => hne2 (Subtype.ext (Fin.ext h))
        change u₂.1.1 < r; omega
      have hne_fin : u₁.1 ≠ u₂.1 := fun h => hne (Subtype.ext h)
      have hadj12 : Hsub.Adj u₁ u₂ := (hord cur.1).1 u₁.1 u₂.1 hlt1 hlt2 hne_fin h1.symm h2.symm
      exact hc_rest.1 ⟨u₁, hne1⟩ ⟨u₂, hne2⟩ hadj12 hEq

/-- Every finite partial `2`-tree (outerplanar / series-parallel graph) is acyclically `3`-colorable. -/
theorem partialTwoTree_hasAcyclicThreeColoring [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsPartialKTree G 2) : HasAcyclicColoring G 3 :=
  isPartialKTree_hasAcyclicColoring hG

/-- Every finite `K₄`-minor-free graph is acyclically `3`-colorable. -/
theorem k4MinorFree_hasAcyclicThreeColoring [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : K4MinorFree G) : HasAcyclicColoring G 3 :=
  partialTwoTree_hasAcyclicThreeColoring ((k4MinorFree_iff_isPartialTwoTree G).mp hG)

/-- Every finite partial `3`-tree is acyclically `4`-colorable (hence every orientation admits an
integral directed acyclic `2`-coloring!). -/
theorem partialThreeTree_hasAcyclicFourColoring [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsPartialKTree G 3) : HasAcyclicColoring G 4 :=
  isPartialKTree_hasAcyclicColoring hG

/-! ### Bounded Maximum Degree Acyclic Colorings (`Δ ≤ 3 → 4`, `Δ ≤ 4 → 6`) -/

/-- Helper: if `deg(v) ≤ 1`, extending an acyclic `k`-coloring (`k ≥ 2`) to `v` always succeeds. -/
theorem extend_acyclicColoring_deg_le_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) (v : V) (hv : undirDeg G v ≤ 1)
    (c : V → Fin k)
    (hc_rest : IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v}) k (fun x => c x.1)) :
    HasAcyclicColoring G k := by
  let used : Finset (Fin k) := (Finset.univ.filter fun u => G.Adj v u).image c
  have hcard : used.card < k := lt_of_le_of_lt Finset.card_image_le (lt_of_le_of_lt hv (by omega))
  have hex : ∃ α : Fin k, α ∉ used := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin k)) ⊆ used from fun a _ => hall a)
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨α, hα⟩ := hex
  refine ⟨Function.update c v α, extend_acyclicColoring_of_inj_nbrs v c α hc_rest ?_ ?_⟩
  · intro u hu hEq
    exact hα (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, hEq⟩)
  · intro u₁ u₂ h1 h2 _
    exact Finset.card_le_one.mp hv u₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      u₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)

/-- Helper: if `deg(v) = 2` and one neighbor `u₁` has `deg_G(u₁) ≤ k - 1`, then any acyclic
`k`-coloring (`k ≥ 3`) of `G - v` extends directly to `G`. -/
theorem extend_acyclicColoring_deg2_small_nbr [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) (v u₁ u₂ : V)
    (hne : u₁ ≠ u₂) (hN : ∀ u : V, G.Adj v u ↔ u = u₁ ∨ u = u₂)
    (hu₁_deg : undirDeg G u₁ ≤ k - 1)
    (c : V → Fin k)
    (hc_rest : IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v}) k (fun x => c x.1)) :
    HasAcyclicColoring G k := by
  by_cases hsame : c u₁ = c u₂
  · let forbid : Finset (Fin k) :=
      insert (c u₁) ((Finset.univ.filter fun w : V => w ≠ v ∧ G.Adj u₁ w).image c)
    have hsub_nbr : (Finset.univ.filter fun w : V => w ≠ v ∧ G.Adj u₁ w) =
        (Finset.univ.filter fun w : V => G.Adj u₁ w).erase v := by
      ext w; simp
    have hv_mem : v ∈ Finset.univ.filter fun w : V => G.Adj u₁ w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hN u₁).mpr (Or.inl rfl)).symm⟩
    have hdeg_rest : (Finset.univ.filter fun w : V => w ≠ v ∧ G.Adj u₁ w).card ≤ k - 2 := by
      rw [hsub_nbr, Finset.card_erase_of_mem hv_mem]
      unfold undirDeg at hu₁_deg; omega
    have hforbid_lt : forbid.card < k := by
      calc forbid.card ≤ ((Finset.univ.filter fun w : V => w ≠ v ∧ G.Adj u₁ w).image c).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.univ.filter fun w : V => w ≠ v ∧ G.Adj u₁ w).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ (k - 2) + 1 := Nat.add_le_add_right hdeg_rest 1
        _ < k := by omega
    have hex : ∃ α : Fin k, α ∉ forbid := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin k)) ⊆ forbid from fun a _ => hall a)
      rw [Finset.card_univ, Fintype.card_fin] at hle; omega
    obtain ⟨α, hα⟩ := hex
    have hα_ne : c u₁ ≠ α := fun h => hα (h ▸ Finset.mem_insert_self _ _)
    have hno_α : ∀ w : V, w ≠ v → G.Adj u₁ w → c w ≠ α := fun w hw hadj heq =>
      hα (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, heq⟩))
    refine ⟨Function.update c v α, extend_acyclicColoring_vertex v c α hc_rest ?_ ?_⟩
    · intro u hu
      rcases (hN u).mp hu with rfl | rfl
      · exact hα_ne
      · exact hsame ▸ hα_ne
    · intro x y hxy hx hy _
      have hprop_rest : ∀ a b : V, a ≠ v → b ≠ v → G.Adj a b → c a ≠ c b :=
        fun a b ha hb hab => hc_rest.1 ⟨a, ha⟩ ⟨b, hb⟩ hab
      rcases (hN x).mp hx with hx1 | hx2 <;> rcases (hN y).mp hy with hy1 | hy2
      · subst hx1; subst hy1; exact absurd rfl hxy
      · subst hx1; subst hy2
        exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hne hα_ne hno_α
      · subst hx2; subst hy1
        intro hreach
        rw [← hsame] at hreach
        exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hne hα_ne hno_α hreach.symm
      · subst hx2; subst hy2; exact absurd rfl hxy
  · let forbid : Finset (Fin k) := {c u₁, c u₂}
    have hlt : forbid.card < k := lt_of_le_of_lt (Finset.card_le_two) (by omega)
    have hex : ∃ α : Fin k, α ∉ forbid := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin k)) ⊆ forbid from fun a _ => hall a)
      rw [Finset.card_univ, Fintype.card_fin] at hle; omega
    obtain ⟨α, hα⟩ := hex
    refine ⟨Function.update c v α, extend_acyclicColoring_of_inj_nbrs v c α hc_rest ?_ ?_⟩
    · intro u hu heq
      rcases (hN u).mp hu with rfl | rfl
      · exact hα (by simp [forbid, heq])
      · exact hα (by simp [forbid, heq])
    · intro x y hx hy heq
      rcases (hN x).mp hx with rfl | rfl <;> rcases (hN y).mp hy with rfl | rfl
      · rfl
      · exact absurd heq hsame
      · exact absurd heq.symm hsame
      · rfl

/-- Helper: in any finite graph `G`, a `3`-vertex `v` all of whose neighbors have degree `≤ 3`
extends any acyclic `4`-coloring of `G - v` to `G` (by direct placement or a single safe
recoloring of one neighbor). -/
theorem extend_acyclicColoring_deg3_all_le3_k4 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v u₁ u₂ u₃ : V)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hN : ∀ u : V, G.Adj v u ↔ u = u₁ ∨ u = u₂ ∨ u = u₃)
    (hd1 : undirDeg G u₁ ≤ 3) (hd2 : undirDeg G u₂ ≤ 3) (hd3 : undirDeg G u₃ ≤ 3)
    (c : V → Fin 4)
    (hc_rest : IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v}) 4 (fun x => c x.1)) :
    HasAcyclicColoring G 4 := by
  have hprop_rest : ∀ a b : V, a ≠ v → b ≠ v → G.Adj a b → c a ≠ c b :=
    fun a b ha hb hab => hc_rest.1 ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hv1 : G.Adj v u₁ := (hN u₁).mpr (Or.inl rfl)
  have hv2 : G.Adj v u₂ := (hN u₂).mpr (Or.inr (Or.inl rfl))
  have hv3 : G.Adj v u₃ := (hN u₃).mpr (Or.inr (Or.inr rfl))
  have hne1 : u₁ ≠ v := (G.ne_of_adj hv1).symm
  have hne2 : u₂ ≠ v := (G.ne_of_adj hv2).symm
  have hne3 : u₃ ≠ v := (G.ne_of_adj hv3).symm
  let Nrest (u : V) : Finset V := Finset.univ.filter fun w : V => w ≠ v ∧ G.Adj u w
  have hNrest_card : ∀ u : V, G.Adj v u → undirDeg G u ≤ 3 → (Nrest u).card ≤ 2 := by
    intro u huv hdu
    have hsub : Nrest u = (Finset.univ.filter fun w : V => G.Adj u w).erase v := by
      ext w; simp [Nrest]
    have hvm : v ∈ Finset.univ.filter fun w : V => G.Adj u w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩
    rw [hsub, Finset.card_erase_of_mem hvm]; unfold undirDeg at hdu; omega
  have hc1 : (Nrest u₁).card ≤ 2 := hNrest_card u₁ hv1 hd1
  have hc2 : (Nrest u₂).card ≤ 2 := hNrest_card u₂ hv2 hd2
  have hc3 : (Nrest u₃).card ≤ 2 := hNrest_card u₃ hv3 hd3
  -- Symmetry helper for a 2-equal + 1-distinct neighbor configuration `(a, b, d)` with `c a = c b ≠ c d`.
  have htwo_one : ∀ (a b d : V), a ≠ b → a ≠ d → b ≠ d →
      (∀ u : V, G.Adj v u ↔ u = a ∨ u = b ∨ u = d) →
      (Nrest a).card ≤ 2 → (Nrest b).card ≤ 2 → (Nrest d).card ≤ 2 →
      c a = c b → c a ≠ c d → HasAcyclicColoring G 4 := by
    intro a b d hab had hbd hN' hca hcb hcd hcab hcad
    have hva : G.Adj v a := (hN' a).mpr (Or.inl rfl)
    have hvb : G.Adj v b := (hN' b).mpr (Or.inr (Or.inl rfl))
    have hvd : G.Adj v d := (hN' d).mpr (Or.inr (Or.inr rfl))
    have hnea : a ≠ v := (G.ne_of_adj hva).symm
    have hneb : b ≠ v := (G.ne_of_adj hvb).symm
    have hned : d ≠ v := (G.ne_of_adj hvd).symm
    -- Helper: if some `α ∉ {c a, c d}` is missing from `Nrest a` or `Nrest b`, color `v` with `α`!
    have htry_direct : ∀ (α : Fin 4), α ≠ c a → α ≠ c d →
        ((∀ w ∈ Nrest a, c w ≠ α) ∨ (∀ w ∈ Nrest b, c w ≠ α)) → HasAcyclicColoring G 4 := by
      intro α hαa hαd hmiss
      refine ⟨Function.update c v α, extend_acyclicColoring_vertex v c α hc_rest ?_ ?_⟩
      · intro u hu
        rcases (hN' u).mp hu with rfl | rfl | rfl
        · exact hαa.symm
        · exact hcab ▸ hαa.symm
        · exact hαd.symm
      · intro x y hxy hx hy hsame
        have hpair : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
          rcases (hN' x).mp hx with hxa | hxb | hxd <;> rcases (hN' y).mp hy with hya | hyb | hyd
          · exact absurd (hxa.trans hya.symm) hxy
          · exact Or.inl ⟨hxa, hyb⟩
          · rw [hxa, hyd] at hsame; exact absurd hsame hcad
          · exact Or.inr ⟨hxb, hya⟩
          · exact absurd (hxb.trans hyb.symm) hxy
          · rw [hxb, hyd] at hsame; exact absurd (hcab.trans hsame) hcad
          · rw [hxd, hya] at hsame; exact absurd hsame.symm hcad
          · rw [hxd, hyb] at hsame; exact absurd (hcab.trans hsame.symm) hcad
          · exact absurd (hxd.trans hyd.symm) hxy
        rcases hmiss with hmA | hmB
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hab hαa.symm
              (fun w hw hadj => hmA w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩))
          · intro hr
            rw [← hcab] at hr
            exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hab hαa.symm
              (fun w hw hadj => hmA w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩)) hr.symm
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · intro hr
            rw [hcab] at hr
            exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hab.symm (hcab ▸ hαa.symm)
              (fun w hw hadj => hmB w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩)) hr.symm
          · exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hab.symm (hcab ▸ hαa.symm)
              (fun w hw hadj => hmB w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩))
    -- Pick the two colors `{γ₁, γ₂} = Fin 4 \ {c a, c d}`!
    have hex_γ : ∃ γ₁ γ₂ : Fin 4, γ₁ ≠ γ₂ ∧ γ₁ ≠ c a ∧ γ₁ ≠ c d ∧ γ₂ ≠ c a ∧ γ₂ ≠ c d := by
      have hcard : ((Finset.univ : Finset (Fin 4)) \ {c a, c d}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hcad,
          Finset.card_univ, Fintype.card_fin]
      obtain ⟨γ₁, γ₂, hne, heq⟩ := Finset.card_eq_two.mp hcard
      have hm1 : γ₁ ∈ (Finset.univ : Finset (Fin 4)) \ {c a, c d} := by rw [heq]; simp
      have hm2 : γ₂ ∈ (Finset.univ : Finset (Fin 4)) \ {c a, c d} := by rw [heq]; simp
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hm1 hm2
      exact ⟨γ₁, γ₂, hne, hm1.1, hm1.2, hm2.1, hm2.2⟩
    obtain ⟨γ₁, γ₂, hγ12, hγ1a, hγ1d, hγ2a, hγ2d⟩ := hex_γ
    by_cases hm1 : (∀ w ∈ Nrest a, c w ≠ γ₁) ∨ (∀ w ∈ Nrest b, c w ≠ γ₁)
    · exact htry_direct γ₁ hγ1a hγ1d hm1
    by_cases hm2 : (∀ w ∈ Nrest a, c w ≠ γ₂) ∨ (∀ w ∈ Nrest b, c w ≠ γ₂)
    · exact htry_direct γ₂ hγ2a hγ2d hm2
    push Not at hm1 hm2
    -- Both `Nrest a` and `Nrest b` contain `γ₁` and `γ₂`, so since both have card `≤ 2`,
    -- their image under `c` is EXACTLY `{γ₁, γ₂}`, injective on each, and neither contains `c d`!
    have hexact : ∀ u : V, (Nrest u).card ≤ 2 →
        (∃ w ∈ Nrest u, c w = γ₁) → (∃ w ∈ Nrest u, c w = γ₂) →
        (∀ w ∈ Nrest u, c w = γ₁ ∨ c w = γ₂) ∧
        (∀ w₁ ∈ Nrest u, ∀ w₂ ∈ Nrest u, c w₁ = c w₂ → w₁ = w₂) := by
      intro u hcu ⟨w₁, hw1, hcw1⟩ ⟨w₂, hw2, hcw2⟩
      have hw12 : w₁ ≠ w₂ := fun h => hγ12 (hcw1.symm.trans ((congrArg c h).trans hcw2))
      have hsub : ({w₁, w₂} : Finset V) ⊆ Nrest u := Finset.insert_subset_iff.mpr ⟨hw1, Finset.singleton_subset_iff.mpr hw2⟩
      have heq : ({w₁, w₂} : Finset V) = Nrest u :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hw12]; exact hcu)
      refine ⟨fun w hw => ?_, fun x hx y hy hxy => ?_⟩
      · rw [← heq] at hw; rcases Finset.mem_insert.mp hw with rfl | h
        · exact Or.inl hcw1
        · rw [Finset.mem_singleton.mp h]; exact Or.inr hcw2
      · rw [← heq] at hx hy
        rcases Finset.mem_insert.mp hx with hx1 | hx2 <;> rcases Finset.mem_insert.mp hy with hy1 | hy2
        · exact hx1.trans hy1.symm
        · rw [hx1, Finset.mem_singleton.mp hy2] at hxy; exact absurd (hcw1.symm.trans (hxy.trans hcw2)) hγ12
        · rw [Finset.mem_singleton.mp hx2, hy1] at hxy; exact absurd (hcw2.symm.trans (hxy.trans hcw1)) hγ12.symm
        · exact (Finset.mem_singleton.mp hx2).trans (Finset.mem_singleton.mp hy2).symm
    obtain ⟨ha_cols, ha_inj⟩ := hexact a hca hm1.1 hm2.1
    obtain ⟨hb_cols, _⟩ := hexact b hcb hm1.2 hm2.2
    -- Subcase A: `Nrest d` misses `γ₁` or `γ₂` -> recolor `a` to `c d`, then color `v` with the missing `γ`!
    by_cases hd_miss : (∀ w ∈ Nrest d, c w ≠ γ₁) ∨ (∀ w ∈ Nrest d, c w ≠ γ₂)
    · -- Recolor `a` to `c d` in `G - v`!
      let c1 : V → Fin 4 := Function.update c a (c d)
      have hc1_rest : IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v}) 4 (fun x => c1 x.1) := by
        have hrec := recolor_vertex_acyclic_of_inj_nbrs
          (G := inducedSubgraph G {x : V | x ≠ v}) ⟨a, hnea⟩ (fun x => c x.1) (c d) hc_rest
          (fun w hw => by
            rcases ha_cols w.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw⟩) with h | h
            · exact h.symm ▸ hγ1d
            · exact h.symm ▸ hγ2d)
          (fun w₁ w₂ h1 h2 hEq => Subtype.ext (ha_inj w₁.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁.2, h1⟩)
            w₂.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₂.2, h2⟩) hEq))
        convert hrec using 1
        ext ⟨x, hx⟩
        by_cases hxa : x = a
        · subst hxa; simp [c1]
        · have hne' : (⟨x, hx⟩ : {x : V | x ≠ v}) ≠ ⟨a, hnea⟩ := fun h => hxa (congrArg Subtype.val h)
          simp [c1, Function.update_of_ne hxa, Function.update_of_ne hne']
      have hprop_c1 : ∀ x y : V, x ≠ v → y ≠ v → G.Adj x y → c1 x ≠ c1 y :=
        fun x y hx hy hxy => hc1_rest.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
      -- Choose `γ ∈ {γ₁, γ₂}` missing from `Nrest d` under `c` (and still under `c1` since `c1 a = c d ≠ γ`!).
      obtain ⟨γ, hγa, hγd, hγ_miss⟩ : ∃ γ : Fin 4, γ ≠ c a ∧ γ ≠ c d ∧ ∀ w ∈ Nrest d, c1 w ≠ γ := by
        rcases hd_miss with h1 | h2
        · refine ⟨γ₁, hγ1a, hγ1d, fun w hw => ?_⟩
          by_cases hwa : w = a
          · subst hwa; simp [c1, hγ1d.symm]
          · simp only [c1, Function.update_of_ne hwa]; exact h1 w hw
        · refine ⟨γ₂, hγ2a, hγ2d, fun w hw => ?_⟩
          by_cases hwa : w = a
          · subst hwa; simp [c1, hγ2d.symm]
          · simp only [c1, Function.update_of_ne hwa]; exact h2 w hw
      refine ⟨Function.update c1 v γ, extend_acyclicColoring_vertex v c1 γ hc1_rest ?_ ?_⟩
      · intro u hu
        rcases (hN' u).mp hu with rfl | rfl | rfl
        · simp [c1, hγd.symm]
        · simp [c1, Function.update_of_ne hab.symm, ← hcab, hγa.symm]
        · simp [c1, Function.update_of_ne had.symm, hγd.symm]
      · intro x y hxy hx hy hsame
        have hpair : (x = a ∧ y = d) ∨ (x = d ∧ y = a) := by
          rcases (hN' x).mp hx with hxa | hxb | hxd <;> rcases (hN' y).mp hy with hya | hyb | hyd
          · exact absurd (hxa.trans hya.symm) hxy
          · rw [hxa, hyb] at hsame; simp [c1, Function.update_of_ne hab.symm, ← hcab] at hsame; exact absurd hsame.symm hcad
          · exact Or.inl ⟨hxa, hyd⟩
          · rw [hxb, hya] at hsame; simp [c1, Function.update_of_ne hab.symm, ← hcab] at hsame; exact absurd hsame hcad
          · exact absurd (hxb.trans hyb.symm) hxy
          · rw [hxb, hyd] at hsame; simp [c1, Function.update_of_ne hab.symm, Function.update_of_ne had.symm, ← hcab] at hsame
            exact absurd hsame hcad
          · exact Or.inr ⟨hxd, hya⟩
          · rw [hxd, hyb] at hsame; simp [c1, Function.update_of_ne hab.symm, Function.update_of_ne had.symm, ← hcab] at hsame
            exact absurd hsame.symm hcad
          · exact absurd (hxd.trans hyd.symm) hxy
        have hc1_d : c1 d = c d := by simp [c1, Function.update_of_ne had.symm]
        have hc1_a : c1 a = c d := by simp [c1]
        have hno_d : ¬ BichromReachAvoid G c1 v γ (c1 d) d a :=
          not_bichromReachAvoid_of_no_nbr_color hprop_c1 had.symm (hc1_d ▸ hγd.symm)
            (fun w hw hadj => hγ_miss w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩))
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · intro hr
          rw [hc1_a, ← hc1_d] at hr
          exact hno_d hr.symm
        · exact hno_d
    · -- Subcase B: `Nrest d` ALSO contains BOTH `γ₁` and `γ₂`, so `c(Nrest d) = {γ₁, γ₂}` (injective, no `c a`)!
      -- Recolor `d` to `c a`, then color `v` with `c d` (none of `a, b, d` has a neighbor of color `c d` in `G - v`!)!
      push Not at hd_miss
      obtain ⟨hd_cols, hd_inj⟩ := hexact d hcd hd_miss.1 hd_miss.2
      let c2 : V → Fin 4 := Function.update c d (c a)
      have hc2_rest : IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v}) 4 (fun x => c2 x.1) := by
        have hrec := recolor_vertex_acyclic_of_inj_nbrs
          (G := inducedSubgraph G {x : V | x ≠ v}) ⟨d, hned⟩ (fun x => c x.1) (c a) hc_rest
          (fun w hw => by
            rcases hd_cols w.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw⟩) with h | h
            · exact h.symm ▸ hγ1a
            · exact h.symm ▸ hγ2a)
          (fun w₁ w₂ h1 h2 hEq => Subtype.ext (hd_inj w₁.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁.2, h1⟩)
            w₂.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₂.2, h2⟩) hEq))
        convert hrec using 1
        ext ⟨x, hx⟩
        by_cases hxd : x = d
        · subst hxd; simp [c2]
        · have hne' : (⟨x, hx⟩ : {x : V | x ≠ v}) ≠ ⟨d, hned⟩ := fun h => hxd (congrArg Subtype.val h)
          simp [c2, Function.update_of_ne hxd, Function.update_of_ne hne']
      have hprop_c2 : ∀ x y : V, x ≠ v → y ≠ v → G.Adj x y → c2 x ≠ c2 y :=
        fun x y hx hy hxy => hc2_rest.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hc2_all : ∀ u : V, G.Adj v u → c2 u = c a := fun u hu => by
        rcases (hN' u).mp hu with rfl | rfl | rfl
        · simp [c2, Function.update_of_ne had]
        · simp [c2, Function.update_of_ne hbd, hcab]
        · simp [c2]
      have hno_cd : ∀ u : V, G.Adj v u → ∀ w : V, w ≠ v → G.Adj u w → c2 w ≠ c d := by
        intro u hu w hw hadj
        by_cases hwd : w = d
        · subst hwd; simp [c2, hcad]
        · simp only [c2, Function.update_of_ne hwd]
          rcases (hN' u).mp hu with rfl | rfl | rfl
          · rcases ha_cols w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩) with h | h
            · exact h.symm ▸ hγ1d
            · exact h.symm ▸ hγ2d
          · rcases hb_cols w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩) with h | h
            · exact h.symm ▸ hγ1d
            · exact h.symm ▸ hγ2d
          · rcases hd_cols w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩) with h | h
            · exact h.symm ▸ hγ1d
            · exact h.symm ▸ hγ2d
      refine ⟨Function.update c2 v (c d), extend_acyclicColoring_vertex v c2 (c d) hc2_rest ?_ ?_⟩
      · intro u hu; rw [hc2_all u hu]; exact hcad
      · intro x y hxy hx _ _
        exact not_bichromReachAvoid_of_no_nbr_color hprop_c2 hxy (by rw [hc2_all x hx]; exact hcad)
          (hno_cd x hx)
  -- Dispatch on the color pattern of `(c u₁, c u₂, c u₃)`!
  by_cases h12c : c u₁ = c u₂
  · by_cases h13c : c u₁ = c u₃
    · -- All 3 equal: `c u₁ = c u₂ = c u₃ = c0`.
      -- If any `α ≠ c0` appears on `≤ 1` of `{Nrest u₁, Nrest u₂, Nrest u₃}`, color `v` with `α`!
      by_cases hex_good : ∃ α : Fin 4, α ≠ c u₁ ∧
          ((∀ w ∈ Nrest u₁, c w ≠ α) ∧ (∀ w ∈ Nrest u₂, c w ≠ α) ∨
           (∀ w ∈ Nrest u₁, c w ≠ α) ∧ (∀ w ∈ Nrest u₃, c w ≠ α) ∨
           (∀ w ∈ Nrest u₂, c w ≠ α) ∧ (∀ w ∈ Nrest u₃, c w ≠ α))
      · rcases hex_good with ⟨α, hα, hcond⟩
        refine ⟨Function.update c v α, extend_acyclicColoring_vertex v c α hc_rest ?_ ?_⟩
        · intro u hu
          rcases (hN u).mp hu with rfl | rfl | rfl
          · exact hα.symm
          · exact h12c ▸ hα.symm
          · exact h13c ▸ hα.symm
        · intro x y hxy hx hy hsame
          have hno_u : ∀ (p q : V), p ≠ q → c p = c u₁ → c q = c u₁ →
              ((∀ w ∈ Nrest p, c w ≠ α) ∨ (∀ w ∈ Nrest q, c w ≠ α)) →
              ¬ BichromReachAvoid G c v α (c p) p q := by
            intro p q hpq hcp hcq hor
            rcases hor with hmp | hmq
            · exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hpq (hcp ▸ hα.symm)
                (fun w hw hadj => hmp w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩))
            · intro hr
              rw [hcp, ← hcq] at hr
              exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hpq.symm (hcq ▸ hα.symm)
                (fun w hw hadj => hmq w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩)) hr.symm
          rcases (hN x).mp hx with hx1 | hx2 | hx3 <;> rcases (hN y).mp hy with hy1 | hy2 | hy3
          · exact absurd (hx1.trans hy1.symm) hxy
          · rw [hx1, hy2]
            exact hno_u u₁ u₂ h12 rfl h12c.symm (by rcases hcond with ⟨h1,_⟩ | ⟨h1,_⟩ | ⟨h2,_⟩; exact Or.inl h1; exact Or.inl h1; exact Or.inr h2)
          · rw [hx1, hy3]
            exact hno_u u₁ u₃ h13 rfl h13c.symm (by rcases hcond with ⟨h1,_⟩ | ⟨h1,_⟩ | ⟨_,h3⟩; exact Or.inl h1; exact Or.inl h1; exact Or.inr h3)
          · rw [hx2, hy1]
            exact hno_u u₂ u₁ h12.symm h12c.symm rfl (by rcases hcond with ⟨h1,_⟩ | ⟨h1,_⟩ | ⟨h2,_⟩; exact Or.inr h1; exact Or.inr h1; exact Or.inl h2)
          · exact absurd (hx2.trans hy2.symm) hxy
          · rw [hx2, hy3]
            exact hno_u u₂ u₃ h23 h12c.symm h13c.symm (by rcases hcond with ⟨_,h2⟩ | ⟨_,h3⟩ | ⟨h2,_⟩; exact Or.inl h2; exact Or.inr h3; exact Or.inl h2)
          · rw [hx3, hy1]
            exact hno_u u₃ u₁ h13.symm h13c.symm rfl (by rcases hcond with ⟨h1,_⟩ | ⟨h1,_⟩ | ⟨_,h3⟩; exact Or.inr h1; exact Or.inr h1; exact Or.inl h3)
          · rw [hx3, hy2]
            exact hno_u u₃ u₂ h23.symm h13c.symm h12c.symm (by rcases hcond with ⟨_,h2⟩ | ⟨_,h3⟩ | ⟨h2,_⟩; exact Or.inr h2; exact Or.inl h3; exact Or.inr h2)
          · exact absurd (hx3.trans hy3.symm) hxy
      · -- Every `α ≠ c u₁` appears on at least 2 of `{Nrest u₁, Nrest u₂, Nrest u₃}`!
        -- Since each `Nrest u_i` has card `≤ 2`, sum of image sizes `≤ 6` and must be `≥ 6`,
        -- so EVERY `Nrest u_i` has 2 distinct colors in `Fin 4 \ {c u₁}`!
        let C1 : Finset (Fin 4) := (Nrest u₁).image c
        let C2 : Finset (Fin 4) := (Nrest u₂).image c
        let C3 : Finset (Fin 4) := (Nrest u₃).image c
        have hC1_le : C1.card ≤ 2 := Finset.card_image_le.trans hc1
        have hC2_le : C2.card ≤ 2 := Finset.card_image_le.trans hc2
        have hC3_le : C3.card ≤ 2 := Finset.card_image_le.trans hc3
        have hC_no0 : c u₁ ∉ C1 ∧ c u₁ ∉ C2 ∧ c u₁ ∉ C3 := by
          refine ⟨?_, ?_, ?_⟩
          · intro h; rcases Finset.mem_image.mp h with ⟨w, hw, hcw⟩
            have hf := Finset.mem_filter.mp hw
            exact hprop_rest u₁ w hne1 hf.2.1 hf.2.2 hcw.symm
          · intro h; rcases Finset.mem_image.mp h with ⟨w, hw, hcw⟩
            have hf := Finset.mem_filter.mp hw
            exact hprop_rest u₂ w hne2 hf.2.1 hf.2.2 (h12c.symm.trans hcw.symm)
          · intro h; rcases Finset.mem_image.mp h with ⟨w, hw, hcw⟩
            have hf := Finset.mem_filter.mp hw
            exact hprop_rest u₃ w hne3 hf.2.1 hf.2.2 (h13c.symm.trans hcw.symm)
        have hcount_ge2 : ∀ α : Fin 4, α ≠ c u₁ →
            (if α ∈ C1 then 1 else 0) + (if α ∈ C2 then 1 else 0) + (if α ∈ C3 then 1 else 0) ≥ 2 := by
          intro α hα
          by_contra hlt
          apply hex_good
          refine ⟨α, hα, ?_⟩
          by_cases h1 : α ∈ C1 <;> by_cases h2 : α ∈ C2 <;> by_cases h3 : α ∈ C3
          · simp [h1, h2, h3] at hlt
          · simp [h1, h2, h3] at hlt
          · simp [h1, h2, h3] at hlt
          · right; right; exact ⟨fun w hw heq => h2 (Finset.mem_image.mpr ⟨w, hw, heq⟩),
              fun w hw heq => h3 (Finset.mem_image.mpr ⟨w, hw, heq⟩)⟩
          · simp [h1, h2, h3] at hlt
          · right; left; exact ⟨fun w hw heq => h1 (Finset.mem_image.mpr ⟨w, hw, heq⟩),
              fun w hw heq => h3 (Finset.mem_image.mpr ⟨w, hw, heq⟩)⟩
          · left; exact ⟨fun w hw heq => h1 (Finset.mem_image.mpr ⟨w, hw, heq⟩),
              fun w hw heq => h2 (Finset.mem_image.mpr ⟨w, hw, heq⟩)⟩
          · left; exact ⟨fun w hw heq => h1 (Finset.mem_image.mpr ⟨w, hw, heq⟩),
              fun w hw heq => h2 (Finset.mem_image.mpr ⟨w, hw, heq⟩)⟩
        have hsum_ge6 : C1.card + C2.card + C3.card ≥ 6 := by
          have hsub : ∀ C : Finset (Fin 4), c u₁ ∉ C →
              C.card = ∑ α ∈ (Finset.univ : Finset (Fin 4)).erase (c u₁), if α ∈ C then 1 else 0 := by
            intro C hnot
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext α; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h => ⟨fun heq => hnot (heq ▸ h), h⟩, fun h => h.2⟩
          rw [hsub C1 hC_no0.1, hsub C2 hC_no0.2.1, hsub C3 hC_no0.2.2,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          calc 6 = ∑ _α ∈ (Finset.univ : Finset (Fin 4)).erase (c u₁), 2 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin]; rfl
            _ ≤ _ := Finset.sum_le_sum fun α hα => hcount_ge2 α (Finset.mem_erase.mp hα).1
        have hC1_eq2 : C1.card = 2 := by omega
        have hC3_eq2 : C3.card = 2 := by omega
        have hC1_inj : ∀ w₁ ∈ Nrest u₁, ∀ w₂ ∈ Nrest u₁, c w₁ = c w₂ → w₁ = w₂ := by
          have hC1_le_N : C1.card ≤ (Nrest u₁).card := Finset.card_image_le
          have hcard_eq : (Nrest u₁).card = C1.card := by omega
          exact fun w₁ hw₁ w₂ hw₂ heq => Finset.injOn_of_card_image_eq hcard_eq.symm hw₁ hw₂ heq
        -- Find `α₁ ∈ Fin 4 \ {c u₁}` missing from `C1`, and `α₃ ∈ Fin 4 \ {c u₁}` missing from `C3`!
        have hex_miss : ∀ C : Finset (Fin 4), c u₁ ∉ C → C.card = 2 →
            ∃ α : Fin 4, α ≠ c u₁ ∧ α ∉ C := by
          intro C hno hcard
          have hdiff : (((Finset.univ : Finset (Fin 4)).erase (c u₁)) \ C).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
            omega
          obtain ⟨α, hα⟩ := hdiff
          exact ⟨α, (Finset.mem_erase.mp (Finset.mem_sdiff.mp hα).1).1, (Finset.mem_sdiff.mp hα).2⟩
        obtain ⟨α₁, hα1_ne, hα1_notC1⟩ := hex_miss C1 hC_no0.1 hC1_eq2
        obtain ⟨α₃, hα3_ne, hα3_notC3⟩ := hex_miss C3 hC_no0.2.2 hC3_eq2
        -- Wait: `α₁` and `α₃` could be distinct; if `α₁ = α₃`, that's impossible because `α₁` must appear on ≥ 2 of `{C1, C2, C3}`!
        have hα1_ne_α3 : α₁ ≠ α₃ := by
          intro hEq
          have hcnt := hcount_ge2 α₁ hα1_ne
          rw [hEq] at hα1_notC1
          have h1 : (if α₁ ∈ C1 then 1 else 0) = 0 := ite_eq_right (hEq ▸ hα1_notC1)
          have h3 : (if α₁ ∈ C3 then 1 else 0) = 0 := ite_eq_right (hEq ▸ hα3_notC3)
          rw [h1, h3] at hcnt
          split_ifs at hcnt <;> omega
        -- Recolor `u₁` to `α₁` (safe: `C1` has 2 distinct colors, none is `α₁`), then color `v` with `α₃`!
        let c1 : V → Fin 4 := Function.update c u₁ α₁
        have hc1_rest : IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v}) 4 (fun x => c1 x.1) := by
          have hrec := recolor_vertex_acyclic_of_inj_nbrs
            (G := inducedSubgraph G {x : V | x ≠ v}) ⟨u₁, hne1⟩ (fun x => c x.1) α₁ hc_rest
            (fun w hw heq => hα1_notC1 (Finset.mem_image.mpr ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw⟩, heq⟩))
            (fun w₁ w₂ h1 h2 hEq => Subtype.ext (hC1_inj w₁.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁.2, h1⟩)
              w₂.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₂.2, h2⟩) hEq))
          convert hrec using 1
          ext ⟨x, hx⟩
          by_cases hxu : x = u₁
          · subst hxu; simp [c1]
          · have hne' : (⟨x, hx⟩ : {x : V | x ≠ v}) ≠ ⟨u₁, hne1⟩ := fun h => hxu (congrArg Subtype.val h)
            simp [c1, Function.update_of_ne hxu, Function.update_of_ne hne']
        have hprop_c1 : ∀ x y : V, x ≠ v → y ≠ v → G.Adj x y → c1 x ≠ c1 y :=
          fun x y hx hy hxy => hc1_rest.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
        refine ⟨Function.update c1 v α₃, extend_acyclicColoring_vertex v c1 α₃ hc1_rest ?_ ?_⟩
        · intro u hu
          rcases (hN u).mp hu with rfl | rfl | rfl
          · simp [c1, hα1_ne_α3]
          · simp [c1, Function.update_of_ne h12.symm, ← h12c, hα3_ne.symm]
          · simp [c1, Function.update_of_ne h13.symm, ← h13c, hα3_ne.symm]
        · intro x y hxy hx hy hsame
          have hpair : (x = u₂ ∧ y = u₃) ∨ (x = u₃ ∧ y = u₂) := by
            rcases (hN x).mp hx with hx1 | hx2 | hx3 <;> rcases (hN y).mp hy with hy1 | hy2 | hy3
            · exact absurd (hx1.trans hy1.symm) hxy
            · rw [hx1, hy2] at hsame; simp [c1, Function.update_of_ne h12.symm, ← h12c] at hsame; exact absurd hsame hα1_ne
            · rw [hx1, hy3] at hsame; simp [c1, Function.update_of_ne h13.symm, ← h13c] at hsame; exact absurd hsame hα1_ne
            · rw [hx2, hy1] at hsame; simp [c1, Function.update_of_ne h12.symm, ← h12c] at hsame; exact absurd hsame.symm hα1_ne
            · exact absurd (hx2.trans hy2.symm) hxy
            · exact Or.inl ⟨hx2, hy3⟩
            · rw [hx3, hy1] at hsame; simp [c1, Function.update_of_ne h13.symm, ← h13c] at hsame; exact absurd hsame.symm hα1_ne
            · exact Or.inr ⟨hx3, hy2⟩
            · exact absurd (hx3.trans hy3.symm) hxy
          have hc1_3 : c1 u₃ = c u₁ := by simp [c1, Function.update_of_ne h13.symm, ← h13c]
          have hc1_2 : c1 u₂ = c u₁ := by simp [c1, Function.update_of_ne h12.symm, ← h12c]
          have hno3 : ∀ w : V, w ≠ v → G.Adj u₃ w → c1 w ≠ α₃ := fun w hw hadj => by
            by_cases hwu : w = u₁
            · subst hwu; simp [c1, hα1_ne_α3]
            · simp only [c1, Function.update_of_ne hwu]
              intro heq
              exact hα3_notC3 (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, heq⟩)
          have hno_path3 : ¬ BichromReachAvoid G c1 v α₃ (c1 u₃) u₃ u₂ :=
            not_bichromReachAvoid_of_no_nbr_color hprop_c1 h23.symm (hc1_3 ▸ hα3_ne.symm) hno3
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · intro hr
            rw [hc1_2, ← hc1_3] at hr
            exact hno_path3 hr.symm
          · exact hno_path3
    · exact htwo_one u₁ u₂ u₃ h12 h13 h23 hN hc1 hc2 hc3 h12c h13c
  · by_cases h13c : c u₁ = c u₃
    · exact htwo_one u₁ u₃ u₂ h13 h12 h23.symm (fun u => by rw [hN u]; tauto) hc1 hc3 hc2 h13c h12c
    · by_cases h23c : c u₂ = c u₃
      · exact htwo_one u₂ u₃ u₁ h23 h12.symm h13.symm (fun u => by rw [hN u]; tauto) hc2 hc3 hc1 h23c (Ne.symm h12c)
      · -- All 3 colors pairwise distinct: 4th color works immediately!
        let used : Finset (Fin 4) := {c u₁, c u₂, c u₃}
        have hlt : used.card < 4 := lt_of_le_of_lt (Finset.card_le_three) (by omega)
        have hex : ∃ α : Fin 4, α ∉ used := by
          by_contra hall; push Not at hall
          have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 4)) ⊆ used from fun a _ => hall a)
          rw [Finset.card_univ, Fintype.card_fin] at hle; omega
        obtain ⟨α, hα⟩ := hex
        refine ⟨Function.update c v α, extend_acyclicColoring_of_inj_nbrs v c α hc_rest ?_ ?_⟩
        · intro u hu heq
          rcases (hN u).mp hu with rfl | rfl | rfl
          · exact hα (by simp [used, heq])
          · exact hα (by simp [used, heq])
          · exact hα (by simp [used, heq])
        · intro x y hx hy heq
          rcases (hN x).mp hx with rfl | rfl | rfl <;> rcases (hN y).mp hy with rfl | rfl | rfl
          · rfl
          · exact absurd heq h12c
          · exact absurd heq h13c
          · exact absurd heq.symm h12c
          · rfl
          · exact absurd heq h23c
          · exact absurd heq.symm h13c
          · exact absurd heq.symm h23c
          · rfl

/-- **Grünbaum's Subcubic Acyclic `4`-Coloring Theorem (1973):**
Every finite simple graph of maximum degree `≤ 3` is acyclically `4`-colorable (hence every
orientation admits an integral directed acyclic `2`-coloring). -/
theorem subcubic_hasAcyclicFourColoring.{u} {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hΔ : ∀ v : V, undirDeg G v ≤ 3) : HasAcyclicColoring G 4 := by
  suffices h : ∀ (n : ℕ) {U : Type u} [Fintype U] [DecidableEq U] (H : SimpleGraph U),
      Fintype.card U = n → (∀ v : U, undirDeg H v ≤ 3) → HasAcyclicColoring H 4 from
    h (Fintype.card V) G rfl hΔ
  intro n
  induction n with
  | zero =>
    intro U _ _ H hcard _
    exact HasAcyclicColoring.of_card_le H (by omega)
  | succ m ih =>
    intro U _ _ H hcard hΔ'
    have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    let v : U := Classical.arbitrary U
    let H' := inducedSubgraph H {x : U | x ≠ v}
    have hcard' : Fintype.card {x : U // x ≠ v} = m := by
      have h1 : Fintype.card {x : U // x ≠ v} = Fintype.card U - 1 := by
        rw [show Fintype.card {x : U // x ≠ v} = Fintype.card {x : U // ¬ x = v} from
            Fintype.card_congr (Equiv.refl _),
          Fintype.card_subtype_compl, Fintype.card_unique (α := {x : U // x = v})]
      omega
    have hΔ_sub : ∀ x : {x : U // x ≠ v}, undirDeg H' x ≤ 3 := fun x => by
      have hle : (Finset.univ.filter fun y : {x : U // x ≠ v} => H'.Adj x y).card ≤
          (Finset.univ.filter fun u : U => H.Adj x.1 u).card := by
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        exact Finset.card_le_card fun u hu => by
          rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
      exact hle.trans (hΔ' x.1)
    obtain ⟨c', hc'⟩ := ih H' hcard' hΔ_sub
    let cFull : U → Fin 4 := fun x => if h : x ≠ v then c' ⟨x, h⟩ else 0
    have hc_rest : IsAcyclicColoring (inducedSubgraph H {x : U | x ≠ v}) 4 (fun x => cFull x.1) := by
      convert hc' using 1
      ext ⟨x, hx⟩
      have hxv : x ≠ v := hx
      simp [cFull, hxv]
    have hdv := hΔ' v
    let Nv : Finset U := Finset.univ.filter fun u => H.Adj v u
    have hNv_card : Nv.card = undirDeg H v := by
      unfold Nv undirDeg
      congr 1
    by_cases h1 : Nv.card ≤ 1
    · exact extend_acyclicColoring_deg_le_one (by omega) v h1 cFull hc_rest
    · by_cases h2 : Nv.card = 2
      · obtain ⟨u₁, u₂, hne, hEq⟩ := Finset.card_eq_two.mp h2
        exact extend_acyclicColoring_deg2_small_nbr (by omega) v u₁ u₂ hne
          (fun u => by
            have := Finset.ext_iff.mp hEq u
            simpa [Nv] using this)
          (hΔ' u₁) cFull hc_rest
      · have h3 : Nv.card = 3 := by omega
        obtain ⟨u₁, u₂, u₃, h12, h13, h23, hEq⟩ := Finset.card_eq_three.mp h3
        exact extend_acyclicColoring_deg3_all_le3_k4 v u₁ u₂ u₃ h12 h13 h23
          (fun u => by
            have := Finset.ext_iff.mp hEq u
            simpa [Nv] using this)
          (hΔ' u₁) (hΔ' u₂) (hΔ' u₃) cFull hc_rest

end SparseAndTreewidth

/-! ## Section 3: General Bounded-Degree, Sparse MAD Discharging & High-Girth Planar Colorings -/

section SparseAndHighGirth

variable {V : Type*}

/-- **General Bounded-Degree Acyclic Coloring Theorem:**
Every finite simple graph of maximum degree `≤ Δ` (`2 ≤ Δ`) is acyclically `((Δ - 1)² + 2)`-colorable
(in particular `Δ ≤ 2 → χ_a ≤ 3`, `Δ ≤ 3 → χ_a ≤ 6`, `Δ ≤ 4 → χ_a ≤ 11`). -/
theorem maxDeg_hasAcyclicColoring.{u} {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Δ : ℕ} (hΔ2 : 2 ≤ Δ) (hΔ : ∀ v : V, undirDeg G v ≤ Δ) :
    HasAcyclicColoring G ((Δ - 1) ^ 2 + 2) := by
  let k := (Δ - 1) ^ 2 + 2
  suffices h : ∀ (n : ℕ) {U : Type u} [Fintype U] [DecidableEq U] (H : SimpleGraph U),
      Fintype.card U = n → (∀ v : U, undirDeg H v ≤ Δ) → HasAcyclicColoring H k from
    h (Fintype.card V) G rfl hΔ
  intro n
  induction n with
  | zero =>
    intro U _ _ H hcard _
    exact HasAcyclicColoring.of_card_le H (by omega)
  | succ m ih =>
    intro U _ _ H hcard hΔ'
    have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    let v : U := Classical.arbitrary U
    let H' := inducedSubgraph H {x : U | x ≠ v}
    have hcard' : Fintype.card {x : U // x ≠ v} = m := by
      have h1 : Fintype.card {x : U // x ≠ v} = Fintype.card U - 1 := by
        rw [show Fintype.card {x : U // x ≠ v} = Fintype.card {x : U // ¬ x = v} from
            Fintype.card_congr (Equiv.refl _),
          Fintype.card_subtype_compl, Fintype.card_unique (α := {x : U // x = v})]
      omega
    have hΔ_sub : ∀ x : {x : U // x ≠ v}, undirDeg H' x ≤ Δ := fun x => by
      have hle : (Finset.univ.filter fun y : {x : U // x ≠ v} => H'.Adj x y).card ≤
          (Finset.univ.filter fun u : U => H.Adj x.1 u).card := by
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        exact Finset.card_le_card fun u hu => by
          rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
      exact hle.trans (hΔ' x.1)
    obtain ⟨c', hc'⟩ := ih H' hcard' hΔ_sub
    let c : U → Fin k := fun x => if h : x ≠ v then c' ⟨x, h⟩ else 0
    have hc_rest : IsAcyclicColoring (inducedSubgraph H {x : U | x ≠ v}) k (fun x => c x.1) := by
      convert hc' using 1
      ext ⟨x, hx⟩
      have hxv : x ≠ v := hx
      simp [c, hxv]
    have hprop_rest : ∀ x y : U, x ≠ v → y ≠ v → H.Adj x y → c x ≠ c y :=
      fun x y hx hy hxy => hc_rest.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
    let Nv : Finset U := Finset.univ.filter fun u => H.Adj v u
    have hNv_card : Nv.card ≤ Δ := by
      have heq : Nv.card = undirDeg H v := by unfold Nv undirDeg; congr 1
      rw [heq]; exact hΔ' v
    by_cases hNv_emp : Nv = ∅
    · refine ⟨Function.update c v ⟨0, by omega⟩, extend_acyclicColoring_of_inj_nbrs v c ⟨0, by omega⟩ hc_rest ?_ ?_⟩
      · intro u hu
        have : u ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        rw [hNv_emp] at this; exact absurd this (Finset.notMem_empty u)
      · intro u₁ _ hu₁
        have : u₁ ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁⟩
        rw [hNv_emp] at this; exact absurd this (Finset.notMem_empty u₁)
    · have hNv_ne : Nv.Nonempty := Finset.nonempty_iff_ne_empty.mpr hNv_emp
      -- Pick one representative `rep a ∈ Nv` for each color `a ∈ Nv.image c`.
      let C0 : Finset (Fin k) := Nv.image c
      have hC0_pos : 1 ≤ C0.card := Finset.card_pos.mpr (hNv_ne.image c)
      let rep : Fin k → U := fun a =>
        if h : ∃ u ∈ Nv, c u = a then h.choose else hNv_ne.choose
      have hrep_spec : ∀ a ∈ C0, rep a ∈ Nv ∧ c (rep a) = a := fun a ha => by
        rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
        have hex : ∃ w ∈ Nv, c w = c u := ⟨u, hu, rfl⟩
        simp only [rep, hex, ↓reduceDIte]
        exact hex.choose_spec
      let reps : Finset U := C0.image rep
      have hreps_sub : reps ⊆ Nv := fun u hu => by
        rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
        exact (hrep_spec a ha).1
      have hreps_card : reps.card = C0.card := by
        refine Finset.card_image_of_injOn fun a₁ ha₁ a₂ ha₂ heq => ?_
        have h1 := (hrep_spec a₁ ha₁).2
        have h2 := (hrep_spec a₂ ha₂).2
        exact h1.symm.trans ((congrArg c heq).trans h2)
      let nonReps : Finset U := Nv \ reps
      have hnonReps_card : nonReps.card = Nv.card - C0.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hreps_sub, hreps_card]
      let Nrest : U → Finset U := fun u => Finset.univ.filter fun w => w ≠ v ∧ H.Adj u w
      have hNrest_card : ∀ u ∈ Nv, (Nrest u).card ≤ Δ - 1 := by
        intro u hu
        have hadj : H.Adj u v := (Finset.mem_filter.mp hu).2.symm
        have hsub : Nrest u ⊆ (Finset.univ.filter fun w => H.Adj u w).erase v := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨_, hwv, huw⟩
          exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)] at hle
        have hdu : (Finset.univ.filter fun w => H.Adj u w).card = undirDeg H u := by
          unfold undirDeg; congr 1
        rw [hdu] at hle
        have := hΔ' u; omega
      let bad : Finset (Fin k) := C0 ∪ nonReps.biUnion fun u => (Nrest u).image c
      have hbad_card : bad.card < k := by
        have h1 : bad.card ≤ C0.card + (nonReps.biUnion fun u => (Nrest u).image c).card :=
          Finset.card_union_le _ _
        have h2 : (nonReps.biUnion fun u => (Nrest u).image c).card ≤
            ∑ u ∈ nonReps, ((Nrest u).image c).card := Finset.card_biUnion_le
        have h3 : ∑ u ∈ nonReps, ((Nrest u).image c).card ≤ (Nv.card - C0.card) * (Δ - 1) := by
          rw [← hnonReps_card]
          calc ∑ u ∈ nonReps, ((Nrest u).image c).card
              ≤ ∑ u ∈ nonReps, (Nrest u).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
            _ ≤ ∑ _u ∈ nonReps, (Δ - 1) := Finset.sum_le_sum fun u hu =>
                hNrest_card u (Finset.mem_sdiff.mp hu).1
            _ = nonReps.card * (Δ - 1) := by simp
        have hC0_le : C0.card ≤ Nv.card := Finset.card_image_le
        have hkey : C0.card + (Nv.card - C0.card) * (Δ - 1) ≤ (Δ - 1) ^ 2 + 1 := by
          have hsq : (Δ - 1) ^ 2 = (Δ - 1) * (Δ - 1) := sq (Δ - 1)
          rw [hsq]
          have hA : (Nv.card - C0.card) * (Δ - 1) ≤ (Δ - C0.card) * (Δ - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          have hB : C0.card + (Δ - C0.card) * (Δ - 1) ≤ 1 + (Δ - 1) * (Δ - 1) := by
            have hC0_leΔ : C0.card ≤ Δ := hC0_le.trans hNv_card
            have h1' : (Δ - C0.card) + (C0.card - 1) = Δ - 1 := by omega
            have hmul : (Δ - C0.card) * (Δ - 1) + (C0.card - 1) * (Δ - 1) = (Δ - 1) * (Δ - 1) := by
              rw [← Nat.add_mul, h1']
            have hge : C0.card - 1 ≤ (C0.card - 1) * (Δ - 1) :=
              Nat.le_mul_of_pos_right _ (by omega)
            omega
          omega
        omega
      have hex_α : ∃ α : Fin k, α ∉ bad := by
        by_contra hall; push Not at hall
        have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin k)) ⊆ bad from fun a _ => hall a)
        rw [Finset.card_univ, Fintype.card_fin] at hle; omega
      obtain ⟨α, hα⟩ := hex_α
      refine ⟨Function.update c v α, extend_acyclicColoring_vertex v c α hc_rest ?_ ?_⟩
      · intro u hu heq
        exact hα (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, heq⟩))
      · intro u₁ u₂ hne h1 h2 hsame
        have h1N : u₁ ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        have h2N : u₂ ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        have hnot_both_rep : u₁ ∉ reps ∨ u₂ ∉ reps := by
          by_contra hboth; push Not at hboth
          rcases Finset.mem_image.mp hboth.1 with ⟨a₁, ha₁, hr1⟩
          rcases Finset.mem_image.mp hboth.2 with ⟨a₂, ha₂, hr2⟩
          have hc1 : a₁ = c u₁ := (hrep_spec a₁ ha₁).2.symm.trans (congrArg c hr1)
          have hc2 : a₂ = c u₂ := (hrep_spec a₂ ha₂).2.symm.trans (congrArg c hr2)
          have haeq : a₁ = a₂ := hc1.trans (hsame.trans hc2.symm)
          exact hne (hr1.symm.trans ((congrArg rep haeq).trans hr2))
        have hα_ne : c u₁ ≠ α := fun heq =>
          hα (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u₁, h1N, heq⟩))
        rcases hnot_both_rep with hnr1 | hnr2
        · have hu1_nr : u₁ ∈ nonReps := Finset.mem_sdiff.mpr ⟨h1N, hnr1⟩
          exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hne hα_ne fun w hw hadj hcw =>
            hα (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨u₁, hu1_nr, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw⟩⟩))
        · have hu2_nr : u₂ ∈ nonReps := Finset.mem_sdiff.mpr ⟨h2N, hnr2⟩
          intro hr
          rw [hsame] at hr
          exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hne.symm (hsame ▸ hα_ne)
            (fun w hw hadj hcw =>
              hα (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨u₂, hu2_nr, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw⟩⟩)))
            hr.symm

/-- **Degree-`3` Reducibility at `k = 5` (All Neighbors of Degree `≤ 4`):**
In ANY finite graph `G`, if `v` has degree `3` and all three of its neighbors `u₁, u₂, u₃` have
degree `≤ 4`, then EVERY acyclic `5`-coloring of `G - v` extends (possibly after recoloring at
most two of `u₁, u₂, u₃`) to an acyclic `5`-coloring of `G`. -/
theorem extend_acyclicColoring_deg3_all_le4_k5 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v u₁ u₂ u₃ : V) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hN : ∀ u : V, G.Adj v u ↔ u = u₁ ∨ u = u₂ ∨ u = u₃)
    (hd1 : undirDeg G u₁ ≤ 4) (hd2 : undirDeg G u₂ ≤ 4) (hd3 : undirDeg G u₃ ≤ 4)
    (c : V → Fin 5)
    (hc_rest : IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v}) 5 (fun x => c x.1)) :
    HasAcyclicColoring G 5 := by
  have hprop_rest : ∀ x y : V, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y :=
    fun x y hx hy hxy => hc_rest.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have hv1 : G.Adj v u₁ := (hN u₁).mpr (Or.inl rfl)
  have hv2 : G.Adj v u₂ := (hN u₂).mpr (Or.inr (Or.inl rfl))
  have hv3 : G.Adj v u₃ := (hN u₃).mpr (Or.inr (Or.inr rfl))
  have hne1 : u₁ ≠ v := fun h => G.loopless.irrefl v (h ▸ hv1)
  have hne2 : u₂ ≠ v := fun h => G.loopless.irrefl v (h ▸ hv2)
  have hne3 : u₃ ≠ v := fun h => G.loopless.irrefl v (h ▸ hv3)
  let Nrest : V → Finset V := fun u => Finset.univ.filter fun w => w ≠ v ∧ G.Adj u w
  have hNrest_le : ∀ u : V, G.Adj v u → undirDeg G u ≤ 4 → (Nrest u).card ≤ 3 := by
    intro u hvu hdu
    have hsub : Nrest u ⊆ (Finset.univ.filter fun w => G.Adj u w).erase v := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨_, hwv, huw⟩
      exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu.symm⟩)] at hle
    have hdu' : (Finset.univ.filter fun w => G.Adj u w).card = undirDeg G u := by
      unfold undirDeg; congr 1
    rw [hdu'] at hle
    omega
  have hc1 : (Nrest u₁).card ≤ 3 := hNrest_le u₁ hv1 hd1
  have hc2 : (Nrest u₂).card ≤ 3 := hNrest_le u₂ hv2 hd2
  have hc3 : (Nrest u₃).card ≤ 3 := hNrest_le u₃ hv3 hd3
  -- Helper for the 2+1 color pattern `c a = c b ≠ c d`.
  have htwo_one : ∀ (a b d : V), a ≠ b → a ≠ d → b ≠ d →
      (∀ u : V, G.Adj v u ↔ u = a ∨ u = b ∨ u = d) →
      (Nrest a).card ≤ 3 → (Nrest b).card ≤ 3 → (Nrest d).card ≤ 3 →
      c a = c b → c a ≠ c d → HasAcyclicColoring G 5 := by
    intro a b d hab had hbd hN' hca hcb hcd hcab hcad
    have hnea : a ≠ v := fun h => G.loopless.irrefl v (h ▸ (hN' a).mpr (Or.inl rfl))
    have hneb : b ≠ v := fun h => G.loopless.irrefl v (h ▸ (hN' b).mpr (Or.inr (Or.inl rfl)))
    have hned : d ≠ v := fun h => G.loopless.irrefl v (h ▸ (hN' d).mpr (Or.inr (Or.inr rfl)))
    let A : Finset (Fin 5) := ((Finset.univ : Finset (Fin 5)).erase (c a)).erase (c d)
    have hA_card : A.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcad.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    let Ca : Finset (Fin 5) := (Nrest a).image c
    let Cb : Finset (Fin 5) := (Nrest b).image c
    let Cd : Finset (Fin 5) := (Nrest d).image c
    have htry : ∀ x y : V, (x = a ∧ y = b) ∨ (x = b ∧ y = a) →
        ∀ α ∈ A, α ∉ (Nrest x).image c → HasAcyclicColoring G 5 := by
      intro x y hxy α hα hnot
      have hα_ne_d : α ≠ c d := (Finset.mem_erase.mp hα).1
      have hα_ne_a : α ≠ c a := (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).1
      have hno : ∀ w : V, w ≠ v → G.Adj x w → c w ≠ α := fun w hw hadj hcw =>
        hnot (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw⟩)
      refine ⟨Function.update c v α, extend_acyclicColoring_vertex v c α hc_rest ?_ ?_⟩
      · intro u hu heq
        rcases (hN' u).mp hu with rfl | rfl | rfl
        · exact hα_ne_a heq.symm
        · exact hα_ne_a (hcab.trans heq).symm
        · exact hα_ne_d heq.symm
      · intro p q hpq hp hq hsame
        have hpair : (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
          rcases (hN' p).mp hp with rfl | rfl | rfl <;> rcases (hN' q).mp hq with rfl | rfl | rfl
          · exact absurd rfl hpq
          · exact Or.inl ⟨rfl, rfl⟩
          · exact absurd hsame hcad
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hpq
          · exact absurd (hcab.trans hsame) hcad
          · exact absurd hsame.symm hcad
          · exact absurd (hcab.trans hsame.symm) hcad
          · exact absurd rfl hpq
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hab hα_ne_a.symm hno
          · intro hr; rw [← hcab] at hr
            exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hab hα_ne_a.symm hno hr.symm
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · intro hr; rw [hcab] at hr
            exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hab.symm (hcab ▸ hα_ne_a.symm) hno hr.symm
          · exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hab.symm (hcab ▸ hα_ne_a.symm) hno
    by_cases hA_a : ¬ A ⊆ Ca
    · rw [Finset.not_subset] at hA_a
      obtain ⟨α, hαA, hαnot⟩ := hA_a
      exact htry a b (Or.inl ⟨rfl, rfl⟩) α hαA hαnot
    · push Not at hA_a
      by_cases hA_b : ¬ A ⊆ Cb
      · rw [Finset.not_subset] at hA_b
        obtain ⟨α, hαA, hαnot⟩ := hA_b
        exact htry b a (Or.inr ⟨rfl, rfl⟩) α hαA hαnot
      · push Not at hA_b
        -- Both `Ca = A` and `Cb = A`, so `c` is injective on `Nrest a` and `Nrest b`, and `c d ∉ Ca, Cb`!
        have hCa_le : Ca.card ≤ 3 := Finset.card_image_le.trans hca
        have hCb_le : Cb.card ≤ 3 := Finset.card_image_le.trans hcb
        have hCa_eq : Ca = A := Finset.eq_of_subset_of_card_le hA_a (by omega) |>.symm
        have hCb_eq : Cb = A := Finset.eq_of_subset_of_card_le hA_b (by omega) |>.symm
        have hCa_inj : ∀ w₁ ∈ Nrest a, ∀ w₂ ∈ Nrest a, c w₁ = c w₂ → w₁ = w₂ := by
          have hle : Ca.card ≤ (Nrest a).card := Finset.card_image_le
          have hce : (Nrest a).card = Ca.card := by rw [hCa_eq, hA_card] at hle ⊢; omega
          exact fun w₁ hw₁ w₂ hw₂ heq => Finset.injOn_of_card_image_eq hce.symm hw₁ hw₂ heq
        have hCb_inj : ∀ w₁ ∈ Nrest b, ∀ w₂ ∈ Nrest b, c w₁ = c w₂ → w₁ = w₂ := by
          have hle : Cb.card ≤ (Nrest b).card := Finset.card_image_le
          have hce : (Nrest b).card = Cb.card := by rw [hCb_eq, hA_card] at hle ⊢; omega
          exact fun w₁ hw₁ w₂ hw₂ heq => Finset.injOn_of_card_image_eq hce.symm hw₁ hw₂ heq
        have hcd_not_Ca : c d ∉ Ca := by rw [hCa_eq]; exact Finset.notMem_erase _ _
        have hcd_not_Cb : c d ∉ Cb := by rw [hCb_eq]; exact Finset.notMem_erase _ _
        have hca_not_Ca : c a ∉ Ca := by
          rw [hCa_eq]; exact fun h => (Finset.notMem_erase (c a) _) (Finset.mem_of_mem_erase h)
        have hca_not_Cb : c a ∉ Cb := by
          rw [hCb_eq]; exact fun h => (Finset.notMem_erase (c a) _) (Finset.mem_of_mem_erase h)
        have hnot_adj_ad : ¬ G.Adj a d := fun hadj =>
          hcd_not_Ca (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hned, hadj⟩, rfl⟩)
        have hnot_adj_bd : ¬ G.Adj b d := fun hadj =>
          hcd_not_Cb (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hned, hadj⟩, rfl⟩)
        have hnot_adj_ab : ¬ G.Adj a b := fun hadj =>
          hprop_rest a b hnea hneb hadj hcab
        -- Recolor `a` to `c d` (preserving acyclicity on `G - v`).
        let c1 : V → Fin 5 := Function.update c a (c d)
        have hc1_rest : IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v}) 5 (fun x => c1 x.1) := by
          have hrec := recolor_vertex_acyclic_of_inj_nbrs
            (G := inducedSubgraph G {x : V | x ≠ v}) ⟨a, hnea⟩ (fun x => c x.1) (c d) hc_rest
            (fun w hw heq => hcd_not_Ca (Finset.mem_image.mpr ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw⟩, heq⟩))
            (fun w₁ w₂ h1 h2 heq => Subtype.ext (hCa_inj w₁.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁.2, h1⟩)
              w₂.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₂.2, h2⟩) heq))
          convert hrec using 1
          ext ⟨x, hx⟩
          by_cases hxa : x = a
          · subst hxa; simp [c1]
          · have hne' : (⟨x, hx⟩ : {x : V | x ≠ v}) ≠ ⟨a, hnea⟩ := fun h => hxa (congrArg Subtype.val h)
            simp [c1, Function.update_of_ne hxa, Function.update_of_ne hne']
        have hprop_c1 : ∀ x y : V, x ≠ v → y ≠ v → G.Adj x y → c1 x ≠ c1 y :=
          fun x y hx hy hxy => hc1_rest.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
        by_cases hA_d : ¬ A ⊆ Cd
        · rw [Finset.not_subset] at hA_d
          obtain ⟨α, hαA, hαnot⟩ := hA_d
          have hα_ne_d : α ≠ c d := (Finset.mem_erase.mp hαA).1
          have hα_ne_a : α ≠ c a := (Finset.mem_erase.mp (Finset.mem_erase.mp hαA).2).1
          refine ⟨Function.update c1 v α, extend_acyclicColoring_vertex v c1 α hc1_rest ?_ ?_⟩
          · intro u hu
            rcases (hN' u).mp hu with rfl | rfl | rfl
            · simp [c1, hα_ne_d.symm]
            · simp [c1, Function.update_of_ne hab.symm, ← hcab, hα_ne_a.symm]
            · simp [c1, Function.update_of_ne had.symm, hα_ne_d.symm]
          · intro p q hpq hp hq hsame
            have hc1a : c1 a = c d := by simp [c1]
            have hc1b : c1 b = c a := by simp [c1, Function.update_of_ne hab.symm, ← hcab]
            have hc1d : c1 d = c d := by simp [c1, Function.update_of_ne had.symm]
            have hpair : (p = a ∧ q = d) ∨ (p = d ∧ q = a) := by
              rcases (hN' p).mp hp with rfl | rfl | rfl <;> rcases (hN' q).mp hq with rfl | rfl | rfl
              · exact absurd rfl hpq
              · rw [hc1a, hc1b] at hsame; exact absurd hsame.symm hcad
              · exact Or.inl ⟨rfl, rfl⟩
              · rw [hc1b, hc1a] at hsame; exact absurd hsame hcad
              · exact absurd rfl hpq
              · rw [hc1b, hc1d] at hsame; exact absurd hsame hcad
              · exact Or.inr ⟨rfl, rfl⟩
              · rw [hc1d, hc1b] at hsame; exact absurd hsame.symm hcad
              · exact absurd rfl hpq
            have hnod : ∀ w : V, w ≠ v → G.Adj d w → c1 w ≠ α := fun w hw hadj => by
              have hwa : w ≠ a := fun h => hnot_adj_ad (h ▸ hadj.symm)
              simp only [c1, Function.update_of_ne hwa]
              intro heq
              exact hαnot (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, heq⟩)
            have hno_path : ¬ BichromReachAvoid G c1 v α (c1 d) d a :=
              not_bichromReachAvoid_of_no_nbr_color hprop_c1 had.symm (hc1d ▸ hα_ne_d.symm) hnod
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · intro hr; rw [hc1a, ← hc1d] at hr; exact hno_path hr.symm
            · exact hno_path
        · push Not at hA_d
          -- Also `Cd = A`, so `c a ∉ Cd`! Now recolor `b` to `c d` too, then color `v` with `c a`!
          have hCd_le : Cd.card ≤ 3 := Finset.card_image_le.trans hcd
          have hCd_eq : Cd = A := Finset.eq_of_subset_of_card_le hA_d (by omega) |>.symm
          have hca_not_Cd : c a ∉ Cd := by
            rw [hCd_eq]; exact fun h => (Finset.notMem_erase (c a) _) (Finset.mem_of_mem_erase h)
          let c2 : V → Fin 5 := Function.update c1 b (c d)
          have hc2_rest : IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v}) 5 (fun x => c2 x.1) := by
            have hrec := recolor_vertex_acyclic_of_inj_nbrs
              (G := inducedSubgraph G {x : V | x ≠ v}) ⟨b, hneb⟩ (fun x => c1 x.1) (c d) hc1_rest
              (fun w hw heq => by
                have hwa : w.1 ≠ a := fun h => hnot_adj_ab (h ▸ hw.symm)
                simp only [c1, Function.update_of_ne hwa] at heq
                exact hcd_not_Cb (Finset.mem_image.mpr ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw⟩, heq⟩))
              (fun w₁ w₂ h1 h2 heq => by
                have hwa1 : w₁.1 ≠ a := fun h => hnot_adj_ab (h ▸ h1.symm)
                have hwa2 : w₂.1 ≠ a := fun h => hnot_adj_ab (h ▸ h2.symm)
                simp only [c1, Function.update_of_ne hwa1, Function.update_of_ne hwa2] at heq
                exact Subtype.ext (hCb_inj w₁.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁.2, h1⟩)
                  w₂.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₂.2, h2⟩) heq))
            convert hrec using 1
            ext ⟨x, hx⟩
            by_cases hxb : x = b
            · subst hxb; simp [c2]
            · have hne' : (⟨x, hx⟩ : {x : V | x ≠ v}) ≠ ⟨b, hneb⟩ := fun h => hxb (congrArg Subtype.val h)
              simp [c2, Function.update_of_ne hxb, Function.update_of_ne hne']
          have hprop_c2 : ∀ x y : V, x ≠ v → y ≠ v → G.Adj x y → c2 x ≠ c2 y :=
            fun x y hx hy hxy => hc2_rest.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
          have hc2a : c2 a = c d := by simp [c2, c1, Function.update_of_ne hab]
          have hc2b : c2 b = c d := by simp [c2]
          have hc2d : c2 d = c d := by simp [c2, c1, Function.update_of_ne hbd.symm, Function.update_of_ne had.symm]
          refine ⟨Function.update c2 v (c a), extend_acyclicColoring_vertex v c2 (c a) hc2_rest ?_ ?_⟩
          · intro u hu
            rcases (hN' u).mp hu with rfl | rfl | rfl
            · rw [hc2a]; exact hcad.symm
            · rw [hc2b]; exact hcad.symm
            · rw [hc2d]; exact hcad.symm
          · intro p q hpq hp _ _
            -- Every neighbor of `p ∈ {a, b, d}` in `G - v` avoids color `c a` under `c2`!
            have hno_ca : ∀ x : V, (x = a ∨ x = b ∨ x = d) →
                ∀ w : V, w ≠ v → G.Adj x w → c2 w ≠ c a := by
              intro x hx w hw hadj
              have hwa : w ≠ a := by
                rcases hx with rfl | rfl | rfl
                · exact fun h => G.loopless.irrefl x (h ▸ hadj)
                · exact fun h => hnot_adj_ab (h ▸ hadj.symm)
                · exact fun h => hnot_adj_ad (h ▸ hadj.symm)
              have hwb : w ≠ b := by
                rcases hx with rfl | rfl | rfl
                · exact fun h => hnot_adj_ab (h ▸ hadj)
                · exact fun h => G.loopless.irrefl x (h ▸ hadj)
                · exact fun h => hnot_adj_bd (h ▸ hadj.symm)
              simp only [c2, c1, Function.update_of_ne hwb, Function.update_of_ne hwa]
              intro heq
              rcases hx with rfl | rfl | rfl
              · exact hca_not_Ca (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, heq⟩)
              · exact hca_not_Cb (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, heq⟩)
              · exact hca_not_Cd (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, heq⟩)
            have hc2p : c2 p = c d := by
              rcases (hN' p).mp hp with rfl | rfl | rfl
              · exact hc2a
              · exact hc2b
              · exact hc2d
            exact not_bichromReachAvoid_of_no_nbr_color hprop_c2 hpq (hc2p ▸ hcad.symm)
              (hno_ca p ((hN' p).mp hp))
  -- Split on the color partition of `{u₁, u₂, u₃}`.
  by_cases h12c : c u₁ = c u₂
  · by_cases h13c : c u₁ = c u₃
    · -- All 3 equal: `c u₁ = c u₂ = c u₃`.
      let C1 : Finset (Fin 5) := (Nrest u₁).image c
      let C2 : Finset (Fin 5) := (Nrest u₂).image c
      let C3 : Finset (Fin 5) := (Nrest u₃).image c
      have hC1_le : C1.card ≤ 3 := Finset.card_image_le.trans hc1
      have hC2_le : C2.card ≤ 3 := Finset.card_image_le.trans hc2
      have hC3_le : C3.card ≤ 3 := Finset.card_image_le.trans hc3
      have hC_no0 : c u₁ ∉ C1 ∧ c u₁ ∉ C2 ∧ c u₁ ∉ C3 := by
        refine ⟨?_, ?_, ?_⟩
        · intro h; rcases Finset.mem_image.mp h with ⟨w, hw, hcw⟩
          have hf := Finset.mem_filter.mp hw
          exact hprop_rest u₁ w hne1 hf.2.1 hf.2.2 hcw.symm
        · intro h; rcases Finset.mem_image.mp h with ⟨w, hw, hcw⟩
          have hf := Finset.mem_filter.mp hw
          exact hprop_rest u₂ w hne2 hf.2.1 hf.2.2 (h12c.symm.trans hcw.symm)
        · intro h; rcases Finset.mem_image.mp h with ⟨w, hw, hcw⟩
          have hf := Finset.mem_filter.mp hw
          exact hprop_rest u₃ w hne3 hf.2.1 hf.2.2 (h13c.symm.trans hcw.symm)
      by_cases hex_good : ∃ α : Fin 5, α ≠ c u₁ ∧
          ((α ∉ C1 ∧ α ∉ C2) ∨ (α ∉ C1 ∧ α ∉ C3) ∨ (α ∉ C2 ∧ α ∉ C3))
      · obtain ⟨α, hα, hcond⟩ := hex_good
        refine ⟨Function.update c v α, extend_acyclicColoring_vertex v c α hc_rest ?_ ?_⟩
        · intro u hu heq
          rcases (hN u).mp hu with rfl | rfl | rfl
          · exact hα heq.symm
          · exact hα (h12c.trans heq).symm
          · exact hα (h13c.trans heq).symm
        · intro x y hxy hx hy _
          have hno_u : ∀ p q : V, p ≠ q → c p = c u₁ → c q = c u₁ →
              (α ∉ (Nrest p).image c ∨ α ∉ (Nrest q).image c) →
              ¬ BichromReachAvoid G c v α (c p) p q := by
            intro p q hpq hcp hcq hmiss
            rcases hmiss with hmp | hmq
            · exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hpq (hcp ▸ hα.symm)
                (fun w hw hadj hcw => hmp (Finset.mem_image.mpr
                  ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw⟩))
            · intro hr; rw [hcp, ← hcq] at hr
              exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hpq.symm (hcq ▸ hα.symm)
                (fun w hw hadj hcw => hmq (Finset.mem_image.mpr
                  ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw⟩)) hr.symm
          rcases (hN x).mp hx with hx1 | hx2 | hx3 <;> rcases (hN y).mp hy with hy1 | hy2 | hy3
          · exact absurd (hx1.trans hy1.symm) hxy
          · rw [hx1, hy2]
            exact hno_u u₁ u₂ h12 rfl h12c.symm (by rcases hcond with ⟨h1,_⟩ | ⟨h1,_⟩ | ⟨h2,_⟩; exact Or.inl h1; exact Or.inl h1; exact Or.inr h2)
          · rw [hx1, hy3]
            exact hno_u u₁ u₃ h13 rfl h13c.symm (by rcases hcond with ⟨h1,_⟩ | ⟨h1,_⟩ | ⟨_,h3⟩; exact Or.inl h1; exact Or.inl h1; exact Or.inr h3)
          · rw [hx2, hy1]
            exact hno_u u₂ u₁ h12.symm h12c.symm rfl (by rcases hcond with ⟨h1,_⟩ | ⟨h1,_⟩ | ⟨h2,_⟩; exact Or.inr h1; exact Or.inr h1; exact Or.inl h2)
          · exact absurd (hx2.trans hy2.symm) hxy
          · rw [hx2, hy3]
            exact hno_u u₂ u₃ h23 h12c.symm h13c.symm (by rcases hcond with ⟨_,h2⟩ | ⟨_,h3⟩ | ⟨h2,_⟩; exact Or.inl h2; exact Or.inr h3; exact Or.inl h2)
          · rw [hx3, hy1]
            exact hno_u u₃ u₁ h13.symm h13c.symm rfl (by rcases hcond with ⟨h1,_⟩ | ⟨h1,_⟩ | ⟨_,h3⟩; exact Or.inr h1; exact Or.inr h1; exact Or.inl h3)
          · rw [hx3, hy2]
            exact hno_u u₃ u₂ h23.symm h13c.symm h12c.symm (by rcases hcond with ⟨_,h2⟩ | ⟨_,h3⟩ | ⟨h2,_⟩; exact Or.inr h2; exact Or.inl h3; exact Or.inr h2)
          · exact absurd (hx3.trans hy3.symm) hxy
      · -- Every `α ≠ c u₁` appears in at least 2 of `{C1, C2, C3}`, so `|C1| + |C2| + |C3| ≥ 8`,
        -- hence at least two of `C1, C2, C3` have card `3`!
        have hcount_ge2 : ∀ α : Fin 5, α ≠ c u₁ →
            (if α ∈ C1 then 1 else 0) + (if α ∈ C2 then 1 else 0) + (if α ∈ C3 then 1 else 0) ≥ 2 := by
          intro α hα
          by_contra hlt
          apply hex_good
          refine ⟨α, hα, ?_⟩
          by_cases h1 : α ∈ C1 <;> by_cases h2 : α ∈ C2 <;> by_cases h3 : α ∈ C3 <;>
            simp [h1, h2, h3] at hlt ⊢
        have hsum_ge8 : C1.card + C2.card + C3.card ≥ 8 := by
          have hsub : ∀ C : Finset (Fin 5), c u₁ ∉ C →
              C.card = ∑ α ∈ (Finset.univ : Finset (Fin 5)).erase (c u₁), if α ∈ C then 1 else 0 := by
            intro C hnot
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext α; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h => ⟨fun heq => hnot (heq ▸ h), h⟩, fun h => h.2⟩
          rw [hsub C1 hC_no0.1, hsub C2 hC_no0.2.1, hsub C3 hC_no0.2.2,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          calc 8 = ∑ _α ∈ (Finset.univ : Finset (Fin 5)).erase (c u₁), 2 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin]; rfl
            _ ≤ _ := Finset.sum_le_sum fun α hα => hcount_ge2 α (Finset.mem_erase.mp hα).1
        -- Pick an index `p` with `|Cp| = 3` and a distinct index `r` (so `p ≠ r` and `|Cr| ≤ 3`).
        -- Recolor `p` to the unique `β₁ ∈ (Fin 5 \ {c u₁}) \ Cp`, then color `v` with any `β₂ ∈ (Fin 5 \ {c u₁}) \ Cr`!
        have hsolve : ∀ (p q r : V), p ≠ q → p ≠ r → q ≠ r →
            (∀ u : V, G.Adj v u ↔ u = p ∨ u = q ∨ u = r) →
            c p = c u₁ → c q = c u₁ → c r = c u₁ →
            (Nrest p).card ≤ 3 → ((Nrest p).image c).card = 3 → ((Nrest r).image c).card ≤ 3 →
            c u₁ ∉ (Nrest p).image c → c u₁ ∉ (Nrest r).image c →
            (∀ α : Fin 5, α ≠ c u₁ → α ∉ (Nrest p).image c → α ∈ (Nrest r).image c) →
            HasAcyclicColoring G 5 := by
          intro p q r hpq hpr hqr hN' hcp hcq hcr hnp hCp3 hCr3 hno0p hno0r hmiss_in_r
          have hnep : p ≠ v := fun h => G.loopless.irrefl v (h ▸ (hN' p).mpr (Or.inl rfl))
          have hner : r ≠ v := fun h => G.loopless.irrefl v (h ▸ (hN' r).mpr (Or.inr (Or.inr rfl)))
          have hex_miss : ∀ C : Finset (Fin 5), c u₁ ∉ C → C.card ≤ 3 →
              ∃ β : Fin 5, β ≠ c u₁ ∧ β ∉ C := by
            intro C hno hcd
            have hdiff : (((Finset.univ : Finset (Fin 5)).erase (c u₁)) \ C).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
              omega
            obtain ⟨β, hβ⟩ := hdiff
            exact ⟨β, (Finset.mem_erase.mp (Finset.mem_sdiff.mp hβ).1).1, (Finset.mem_sdiff.mp hβ).2⟩
          obtain ⟨β₁, hβ1_ne, hβ1_not⟩ := hex_miss ((Nrest p).image c) hno0p (le_of_eq hCp3)
          obtain ⟨β₂, hβ2_ne, hβ2_not⟩ := hex_miss ((Nrest r).image c) hno0r hCr3
          have hβ1_ne_β2 : β₁ ≠ β₂ := fun h => hβ2_not (h ▸ hmiss_in_r β₁ hβ1_ne hβ1_not)
          have hp_inj : ∀ w₁ ∈ Nrest p, ∀ w₂ ∈ Nrest p, c w₁ = c w₂ → w₁ = w₂ := by
            have hle : ((Nrest p).image c).card ≤ (Nrest p).card := Finset.card_image_le
            have hce : (Nrest p).card = ((Nrest p).image c).card := by omega
            exact fun w₁ hw₁ w₂ hw₂ heq => Finset.injOn_of_card_image_eq hce.symm hw₁ hw₂ heq
          let c1 : V → Fin 5 := Function.update c p β₁
          have hc1_rest : IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v}) 5 (fun x => c1 x.1) := by
            have hrec := recolor_vertex_acyclic_of_inj_nbrs
              (G := inducedSubgraph G {x : V | x ≠ v}) ⟨p, hnep⟩ (fun x => c x.1) β₁ hc_rest
              (fun w hw heq => hβ1_not (Finset.mem_image.mpr ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw⟩, heq⟩))
              (fun w₁ w₂ h1 h2 heq => Subtype.ext (hp_inj w₁.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁.2, h1⟩)
                w₂.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₂.2, h2⟩) heq))
            convert hrec using 1
            ext ⟨x, hx⟩
            by_cases hxp : x = p
            · subst hxp; simp [c1]
            · have hne' : (⟨x, hx⟩ : {x : V | x ≠ v}) ≠ ⟨p, hnep⟩ := fun h => hxp (congrArg Subtype.val h)
              simp [c1, Function.update_of_ne hxp, Function.update_of_ne hne']
          have hprop_c1 : ∀ x y : V, x ≠ v → y ≠ v → G.Adj x y → c1 x ≠ c1 y :=
            fun x y hx hy hxy => hc1_rest.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
          have hc1p : c1 p = β₁ := by simp [c1]
          have hc1q : c1 q = c u₁ := by simp [c1, Function.update_of_ne hpq.symm, hcq]
          have hc1r : c1 r = c u₁ := by simp [c1, Function.update_of_ne hpr.symm, hcr]
          refine ⟨Function.update c1 v β₂, extend_acyclicColoring_vertex v c1 β₂ hc1_rest ?_ ?_⟩
          · intro u hu
            rcases (hN' u).mp hu with rfl | rfl | rfl
            · rw [hc1p]; exact hβ1_ne_β2
            · rw [hc1q]; exact hβ2_ne.symm
            · rw [hc1r]; exact hβ2_ne.symm
          · intro x y hxy hx hy hsame
            have hpair : (x = q ∧ y = r) ∨ (x = r ∧ y = q) := by
              rcases (hN' x).mp hx with rfl | rfl | rfl <;> rcases (hN' y).mp hy with rfl | rfl | rfl
              · exact absurd rfl hxy
              · rw [hc1p, hc1q] at hsame; exact absurd hsame hβ1_ne
              · rw [hc1p, hc1r] at hsame; exact absurd hsame hβ1_ne
              · rw [hc1q, hc1p] at hsame; exact absurd hsame.symm hβ1_ne
              · exact absurd rfl hxy
              · exact Or.inl ⟨rfl, rfl⟩
              · rw [hc1r, hc1p] at hsame; exact absurd hsame.symm hβ1_ne
              · exact Or.inr ⟨rfl, rfl⟩
              · exact absurd rfl hxy
            have hnor : ∀ w : V, w ≠ v → G.Adj r w → c1 w ≠ β₂ := fun w hw hadj => by
              have hwp : w ≠ p := fun h => hprop_rest r p hner hnep (h ▸ hadj) (hcr.trans hcp.symm)
              simp only [c1, Function.update_of_ne hwp]
              intro heq
              exact hβ2_not (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, heq⟩)
            have hno_path : ¬ BichromReachAvoid G c1 v β₂ (c1 r) r q :=
              not_bichromReachAvoid_of_no_nbr_color hprop_c1 hqr.symm (hc1r ▸ hβ2_ne.symm) hnor
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · intro hr; rw [hc1q, ← hc1r] at hr; exact hno_path hr.symm
            · exact hno_path
        by_cases hC1_eq3 : C1.card = 3
        · refine hsolve u₁ u₂ u₃ h12 h13 h23 hN rfl h12c.symm h13c.symm hc1 hC1_eq3 hC3_le
            hC_no0.1 hC_no0.2.2 fun α hα hnot => ?_
          have hcnt := hcount_ge2 α hα
          have h1 : (if α ∈ C1 then 1 else 0) = 0 := ite_eq_right hnot
          rw [h1] at hcnt
          by_contra hnot3
          have h3 : (if α ∈ C3 then 1 else 0) = 0 := ite_eq_right hnot3
          rw [h3] at hcnt
          split_ifs at hcnt <;> omega
        · have hC2_eq3 : C2.card = 3 := by omega
          refine hsolve u₂ u₁ u₃ h12.symm h23 h13 (fun u => by rw [hN u]; tauto)
            h12c.symm rfl h13c.symm hc2 hC2_eq3 hC3_le hC_no0.2.1 hC_no0.2.2 fun α hα hnot => ?_
          have hcnt := hcount_ge2 α hα
          have h2 : (if α ∈ C2 then 1 else 0) = 0 := ite_eq_right hnot
          rw [h2] at hcnt
          by_contra hnot3
          have h3 : (if α ∈ C3 then 1 else 0) = 0 := ite_eq_right hnot3
          rw [h3] at hcnt
          split_ifs at hcnt <;> omega
    · exact htwo_one u₁ u₂ u₃ h12 h13 h23 hN hc1 hc2 hc3 h12c h13c
  · by_cases h13c : c u₁ = c u₃
    · exact htwo_one u₁ u₃ u₂ h13 h12 h23.symm (fun u => by rw [hN u]; tauto) hc1 hc3 hc2 h13c h12c
    · by_cases h23c : c u₂ = c u₃
      · exact htwo_one u₂ u₃ u₁ h23 h12.symm h13.symm (fun u => by rw [hN u]; tauto) hc2 hc3 hc1 h23c (Ne.symm h12c)
      · -- All 3 colors pairwise distinct: at least 2 free colors in `Fin 5`!
        let used : Finset (Fin 5) := {c u₁, c u₂, c u₃}
        have hlt : used.card < 5 := lt_of_le_of_lt Finset.card_le_three (by omega)
        have hex : ∃ α : Fin 5, α ∉ used := by
          by_contra hall; push Not at hall
          have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 5)) ⊆ used from fun a _ => hall a)
          rw [Finset.card_univ, Fintype.card_fin] at hle; omega
        obtain ⟨α, hα⟩ := hex
        refine ⟨Function.update c v α, extend_acyclicColoring_of_inj_nbrs v c α hc_rest ?_ ?_⟩
        · intro u hu heq
          rcases (hN u).mp hu with rfl | rfl | rfl <;> exact hα (by simp [used, heq])
        · intro x y hx hy heq
          rcases (hN x).mp hx with rfl | rfl | rfl <;> rcases (hN y).mp hy with rfl | rfl | rfl
          · rfl
          · exact absurd heq h12c
          · exact absurd heq h13c
          · exact absurd heq.symm h12c
          · rfl
          · exact absurd heq h23c
          · exact absurd heq.symm h13c
          · exact absurd heq.symm h23c
          · rfl

/-! ### Sparse Maximum-Average-Degree (MAD) Discharging (`mad < 8/3 → χ_a ≤ 3`, `mad < 3 → χ_a ≤ 4`) -/

/-- **Reducibility of `2 - 3 - 2` at `k = 3`:**
If `u` has degree `3` with neighbors `v₁, v₂, w` where `v₁, v₂` are nonadjacent degree-`2` vertices,
then every acyclic `3`-coloring of `G - {u, v₁, v₂}` extends to an acyclic `3`-coloring of `G`. -/
theorem extend_acyclicColoring_deg3_two_deg2_k3 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (u v₁ v₂ w x₁ x₂ : V)
    (hv12 : v₁ ≠ v₂) (huv1 : u ≠ v₁) (huv2 : u ≠ v₂) (huw : u ≠ w)
    (hv1w : v₁ ≠ w) (hv2w : v₂ ≠ w) (hx1_out : x₁ ≠ u ∧ x₁ ≠ v₁ ∧ x₁ ≠ v₂)
    (hx2_out : x₂ ≠ u ∧ x₂ ≠ v₁ ∧ x₂ ≠ v₂)
    (hNu : ∀ z : V, G.Adj u z ↔ z = v₁ ∨ z = v₂ ∨ z = w)
    (hNv1 : ∀ z : V, G.Adj v₁ z ↔ z = u ∨ z = x₁)
    (hNv2 : ∀ z : V, G.Adj v₂ z ↔ z = u ∨ z = x₂)
    (c : V → Fin 3)
    (hc_rest : IsAcyclicColoring (inducedSubgraph G {z : V | z ≠ u ∧ z ≠ v₁ ∧ z ≠ v₂}) 3 (fun z => c z.1)) :
    HasAcyclicColoring G 3 := by
  -- Helper: extend `c` from `G - {u, v₁, v₂}` to `G - {v₁, v₂}` by giving `u` any color `γ ≠ c w`.
  have hstep_u : ∀ γ : Fin 3, γ ≠ c w →
      IsAcyclicColoring (inducedSubgraph G {z : V | z ≠ v₁ ∧ z ≠ v₂}) 3
        (fun z => Function.update c u γ z.1) := by
    intro γ hγw
    let Gu := inducedSubgraph G {z : V | z ≠ v₁ ∧ z ≠ v₂}
    let uS : {z : V | z ≠ v₁ ∧ z ≠ v₂} := ⟨u, huv1, huv2⟩
    have hrest_u : IsAcyclicColoring (inducedSubgraph Gu {z | z ≠ uS}) 3 (fun z => c z.1.1) := by
      let iso : GraphIso (inducedSubgraph Gu {z | z ≠ uS})
          (inducedSubgraph G {z : V | z ≠ u ∧ z ≠ v₁ ∧ z ≠ v₂}) :=
        ⟨⟨fun z => ⟨z.1.1, fun h => z.2 (Subtype.ext h), z.1.2.1, z.1.2.2⟩,
          fun z => ⟨⟨z.1, z.2.2.1, z.2.2.2⟩, fun h => z.2.1 (congrArg Subtype.val h)⟩,
          fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩
      exact isAcyclicColoring_of_inj_hom ⟨iso, fun h => iso.map_rel_iff.mpr h⟩ iso.injective hc_rest
    have hext := extend_acyclicColoring_of_inj_nbrs (G := Gu) uS (fun z => c z.1) γ hrest_u
      (fun z hz => by
        rcases (hNu z.1).mp hz with h1 | h2 | h3
        · exact absurd h1 z.2.1
        · exact absurd h2 z.2.2
        · rw [h3]; exact hγw.symm)
      (fun z₁ z₂ h1 h2 _ => by
        have hz1 : z₁.1 = w := by
          rcases (hNu z₁.1).mp h1 with h | h | h
          · exact absurd h z₁.2.1
          · exact absurd h z₁.2.2
          · exact h
        have hz2 : z₂.1 = w := by
          rcases (hNu z₂.1).mp h2 with h | h | h
          · exact absurd h z₂.2.1
          · exact absurd h z₂.2.2
          · exact h
        exact Subtype.ext (hz1.trans hz2.symm))
    convert hext using 1
    ext ⟨z, hz⟩
    by_cases hzu : z = u
    · subst hzu; simp [uS]
    · have hne' : (⟨z, hz⟩ : {z : V | z ≠ v₁ ∧ z ≠ v₂}) ≠ uS := fun h => hzu (congrArg Subtype.val h)
      simp [Function.update_of_ne hzu, Function.update_of_ne hne']
  -- Helper: extend from `G - {v₁, v₂}` to `G - {v₁}` when `v₂`'s neighbors `u, x₂` have distinct colors.
  have hstep_v2 : ∀ (c1 : V → Fin 3) (β₂ : Fin 3),
      IsAcyclicColoring (inducedSubgraph G {z : V | z ≠ v₁ ∧ z ≠ v₂}) 3 (fun z => c1 z.1) →
      c1 u ≠ c1 x₂ → β₂ ≠ c1 u → β₂ ≠ c1 x₂ →
      IsAcyclicColoring (inducedSubgraph G {z : V | z ≠ v₁}) 3
        (fun z => Function.update c1 v₂ β₂ z.1) := by
    intro c1 β₂ hc1 hux2 hβu hβx
    let G2 := inducedSubgraph G {z : V | z ≠ v₁}
    let v2S : {z : V | z ≠ v₁} := ⟨v₂, hv12.symm⟩
    have hrest_2 : IsAcyclicColoring (inducedSubgraph G2 {z | z ≠ v2S}) 3 (fun z => c1 z.1.1) := by
      let iso : GraphIso (inducedSubgraph G2 {z | z ≠ v2S})
          (inducedSubgraph G {z : V | z ≠ v₁ ∧ z ≠ v₂}) :=
        ⟨⟨fun z => ⟨z.1.1, z.1.2, fun h => z.2 (Subtype.ext h)⟩,
          fun z => ⟨⟨z.1, z.2.1⟩, fun h => z.2.2 (congrArg Subtype.val h)⟩,
          fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩
      exact isAcyclicColoring_of_inj_hom ⟨iso, fun h => iso.map_rel_iff.mpr h⟩ iso.injective hc1
    have hext := extend_acyclicColoring_of_inj_nbrs (G := G2) v2S (fun z => c1 z.1) β₂ hrest_2
      (fun z hz => by
        rcases (hNv2 z.1).mp hz with h | h
        · rw [h]; exact hβu.symm
        · rw [h]; exact hβx.symm)
      (fun z₁ z₂ h1 h2 heq => by
        rcases (hNv2 z₁.1).mp h1 with h1a | h1b <;> rcases (hNv2 z₂.1).mp h2 with h2a | h2b
        · exact Subtype.ext (h1a.trans h2a.symm)
        · rw [h1a, h2b] at heq; exact absurd heq hux2
        · rw [h1b, h2a] at heq; exact absurd heq.symm hux2
        · exact Subtype.ext (h1b.trans h2b.symm))
    convert hext using 1
    ext ⟨z, hz⟩
    by_cases hzv : z = v₂
    · subst hzv; simp [v2S]
    · have hne' : (⟨z, hz⟩ : {z : V | z ≠ v₁}) ≠ v2S := fun h => hzv (congrArg Subtype.val h)
      simp [Function.update_of_ne hzv, Function.update_of_ne hne']
  -- Helper: pick a third color in `Fin 3` avoiding two given colors.
  have hpick3 : ∀ a b : Fin 3, ∃ γ : Fin 3, γ ≠ a ∧ γ ≠ b := by
    intro a b
    have hlt : ({a, b} : Finset (Fin 3)).card < 3 := lt_of_le_of_lt Finset.card_le_two (by omega)
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 3)) ⊆ {a, b} from fun x _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxa : x = a
      · exact Or.inl hxa
      · exact Or.inr (hall x hxa))
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega
  -- Case split: either some `γ ≠ c w` avoids both `c x₁` and `c x₂`, or `{c x₁, c x₂} = Fin 3 \ {c w}`!
  by_cases hex_γ : ∃ γ : Fin 3, γ ≠ c w ∧ γ ≠ c x₁ ∧ γ ≠ c x₂
  · obtain ⟨γ, hγw, hγx1, hγx2⟩ := hex_γ
    let c1 : V → Fin 3 := Function.update c u γ
    have hc1 := hstep_u γ hγw
    have hc1u : c1 u = γ := by simp [c1]
    have hc1x1 : c1 x₁ = c x₁ := by simp [c1, Function.update_of_ne hx1_out.1]
    have hc1x2 : c1 x₂ = c x₂ := by simp [c1, Function.update_of_ne hx2_out.1]
    obtain ⟨β₂, hβ2u, hβ2x2⟩ := hpick3 γ (c x₂)
    let c2 : V → Fin 3 := Function.update c1 v₂ β₂
    have hc2 := hstep_v2 c1 β₂ hc1 (by rw [hc1u, hc1x2]; exact hγx2) (by rw [hc1u]; exact hβ2u)
      (by rw [hc1x2]; exact hβ2x2)
    have hc2u : c2 u = γ := by simp [c2, Function.update_of_ne huv2, hc1u]
    have hc2x1 : c2 x₁ = c x₁ := by simp [c2, Function.update_of_ne hx1_out.2.2, hc1x1]
    obtain ⟨β₁, hβ1u, hβ1x1⟩ := hpick3 γ (c x₁)
    refine ⟨Function.update c2 v₁ β₁, extend_acyclicColoring_of_inj_nbrs v₁ c2 β₁ hc2 ?_ ?_⟩
    · intro z hz
      rcases (hNv1 z).mp hz with rfl | rfl
      · rw [hc2u]; exact hβ1u.symm
      · rw [hc2x1]; exact hβ1x1.symm
    · intro z₁ z₂ h1 h2 heq
      rcases (hNv1 z₁).mp h1 with rfl | rfl <;> rcases (hNv1 z₂).mp h2 with rfl | rfl
      · rfl
      · rw [hc2u, hc2x1] at heq; exact absurd heq hγx1
      · rw [hc2x1, hc2u] at heq; exact absurd heq.symm hγx1
      · rfl
  · -- `{c x₁, c x₂} = Fin 3 \ {c w}`: set `c(u) = c(x₁)`, `c(v₂) = c(w)`, `c(v₁) = c(x₂)`!
    have hcx1_ne_w : c x₁ ≠ c w := by
      intro hEq
      obtain ⟨γ, hγ1, hγ2⟩ := hpick3 (c w) (c x₂)
      exact hex_γ ⟨γ, hγ1, hEq ▸ hγ1, hγ2⟩
    have hcx2_ne_w : c x₂ ≠ c w := by
      intro hEq
      obtain ⟨γ, hγ1, hγ2⟩ := hpick3 (c w) (c x₁)
      exact hex_γ ⟨γ, hγ1, hγ2, hEq ▸ hγ1⟩
    have hcx1_ne_x2 : c x₁ ≠ c x₂ := by
      intro hEq
      obtain ⟨γ, hγ1, hγ2⟩ := hpick3 (c w) (c x₁)
      exact hex_γ ⟨γ, hγ1, hγ2, hEq ▸ hγ2⟩
    let c1 : V → Fin 3 := Function.update c u (c x₁)
    have hc1 := hstep_u (c x₁) hcx1_ne_w
    have hc1u : c1 u = c x₁ := by simp [c1]
    have hc1w : c1 w = c w := by simp [c1, Function.update_of_ne huw.symm]
    have hc1x1 : c1 x₁ = c x₁ := by simp [c1, Function.update_of_ne hx1_out.1]
    have hc1x2 : c1 x₂ = c x₂ := by simp [c1, Function.update_of_ne hx2_out.1]
    let c2 : V → Fin 3 := Function.update c1 v₂ (c w)
    have hc2 := hstep_v2 c1 (c w) hc1 (by rw [hc1u, hc1x2]; exact hcx1_ne_x2)
      (by rw [hc1u]; exact hcx1_ne_w.symm) (by rw [hc1x2]; exact hcx2_ne_w.symm)
    have hprop_c2 : ∀ a b : V, a ≠ v₁ → b ≠ v₁ → G.Adj a b → c2 a ≠ c2 b :=
      fun a b ha hb hab => hc2.1 ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hc2u : c2 u = c x₁ := by simp [c2, Function.update_of_ne huv2, hc1u]
    have hc2w : c2 w = c w := by simp [c2, Function.update_of_ne hv2w.symm, hc1w]
    have hc2v2 : c2 v₂ = c w := by simp [c2]
    have hc2x1 : c2 x₁ = c x₁ := by simp [c2, Function.update_of_ne hx1_out.2.2, hc1x1]
    refine ⟨Function.update c2 v₁ (c x₂), extend_acyclicColoring_vertex v₁ c2 (c x₂) hc2 ?_ ?_⟩
    · intro z hz
      rcases (hNv1 z).mp hz with rfl | rfl
      · rw [hc2u]; exact hcx1_ne_x2
      · rw [hc2x1]; exact hcx1_ne_x2
    · intro a b hab ha hb _
      have hpair : (a = u ∧ b = x₁) ∨ (a = x₁ ∧ b = u) := by
        rcases (hNv1 a).mp ha with rfl | rfl <;> rcases (hNv1 b).mp hb with rfl | rfl
        · exact absurd rfl hab
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hab
      have hno_u : ∀ z : V, z ≠ v₁ → G.Adj u z → c2 z ≠ c x₂ := fun z hz hadj => by
        rcases (hNu z).mp hadj with rfl | rfl | rfl
        · exact absurd rfl hz
        · rw [hc2v2]; exact hcx2_ne_w.symm
        · rw [hc2w]; exact hcx2_ne_w.symm
      have hno_path : ¬ BichromReachAvoid G c2 v₁ (c x₂) (c2 u) u x₁ :=
        not_bichromReachAvoid_of_no_nbr_color hprop_c2 hx1_out.1.symm (hc2u ▸ hcx1_ne_x2) hno_u
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hno_path
      · intro hr; rw [hc2x1, ← hc2u] at hr; exact hno_path hr.symm

/-- **Sparse Acyclic `3`-Coloring Theorem (`mad < 8/3`):**
Every finite simple graph whose nonempty induced subgraphs all satisfy
`3 * ∑ v, deg(v) < 8 * |S|` (maximum average degree `< 8/3`) is acyclically `3`-colorable. -/
theorem mad_lt_eight_thirds_hasAcyclicThreeColoring.{u} {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hmad : ∀ S : Finset V, S.Nonempty →
      3 * ∑ v : S, undirDeg (inducedSubgraph G S) v < 8 * S.card) :
    HasAcyclicColoring G 3 := by
  suffices h : ∀ (n : ℕ) {U : Type u} [Fintype U] [DecidableEq U] (H : SimpleGraph U),
      Fintype.card U = n →
      (∀ S : Finset U, S.Nonempty → 3 * ∑ v : S, undirDeg (inducedSubgraph H S) v < 8 * S.card) →
      HasAcyclicColoring H 3 from
    h (Fintype.card V) G rfl hmad
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ H hcard hmad'
    by_cases hn0 : n = 0
    · exact HasAcyclicColoring.of_card_le H (by omega)
    · have hU_ne : (Finset.univ : Finset U).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
      -- Helper: any proper nonempty subset `K ⊂ U` gives a strictly smaller graph inheriting `hmad'`.
      have hih_sub : ∀ (P : U → Prop) [DecidablePred P],
          (∃ v : U, ¬ P v) → HasAcyclicColoring (inducedSubgraph H {x : U | P x}) 3 := by
        intro P _ ⟨v₀, hv₀⟩
        have hlt : Fintype.card {x : U // P x} < n := by
          rw [← hcard]
          exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective
            (b := v₀) fun ⟨x, hx⟩ => hv₀ (hx ▸ x.2)
        refine ih _ hlt (inducedSubgraph H {x : U | P x}) rfl fun S hSne => ?_
        let S' : Finset U := S.image Subtype.val
        have hS'_ne : S'.Nonempty := hSne.image _
        have hS'_card : S'.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
        have hsum_eq : ∑ v : S, undirDeg (inducedSubgraph (inducedSubgraph H {x : U | P x}) S) v =
            ∑ v : S', undirDeg (inducedSubgraph H S') v := by
          let e : S ≃ S' :=
            { toFun := fun x => ⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩
              invFun := fun y =>
                let hx := Finset.mem_image.mp y.2
                ⟨hx.choose, hx.choose_spec.1⟩
              left_inv := fun x => by
                apply Subtype.ext
                exact Subtype.val_injective (Finset.mem_image.mp (Finset.mem_image_of_mem Subtype.val x.2)).choose_spec.2
              right_inv := fun y => Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2 }
          refine Fintype.sum_equiv e _ _ fun x => ?_
          unfold undirDeg
          refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
          · intro y hy
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
          · intro _ _ _ _ h; exact e.injective h
          · intro z hz
            refine ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply z⟩
            have hadj := (Finset.mem_filter.mp hz).2
            change H.Adj x.1.1 (e.symm z).1.1
            have hval : (e.symm z).1.1 = z.1 := congrArg Subtype.val (e.apply_symm_apply z)
            rw [hval]; exact hadj
        rw [hsum_eq, ← hS'_card]
        exact hmad' S' hS'_ne
      -- Check if any vertex has degree `≤ 1`.
      by_cases hdeg1 : ∃ v : U, undirDeg H v ≤ 1
      · obtain ⟨v, hv⟩ := hdeg1
        obtain ⟨c', hc'⟩ := hih_sub (fun x => x ≠ v) ⟨v, fun h => h rfl⟩
        let cFull : U → Fin 3 := fun x => if h : x ≠ v then c' ⟨x, h⟩ else 0
        have hc_rest : IsAcyclicColoring (inducedSubgraph H {x : U | x ≠ v}) 3 (fun x => cFull x.1) := by
          convert hc' using 1; ext ⟨x, hx⟩; have hxv : x ≠ v := hx; simp [cFull, hxv]
        have hNv : (Finset.univ.filter fun u => H.Adj v u).card ≤ 1 := by
          have : (Finset.univ.filter fun u => H.Adj v u).card = undirDeg H v := by unfold undirDeg; congr 1
          omega
        exact extend_acyclicColoring_deg_le_one (by omega) v hNv cFull hc_rest
      · push Not at hdeg1
        -- Check if any `2`-vertex has a `2`-neighbor.
        by_cases h22 : ∃ v u₁ : U, undirDeg H v = 2 ∧ H.Adj v u₁ ∧ undirDeg H u₁ ≤ 2
        · obtain ⟨v, u₁, hv2, hvu1, hu1_le⟩ := h22
          let Nv : Finset U := Finset.univ.filter fun u => H.Adj v u
          have hNv2 : Nv.card = 2 := by
            have : Nv.card = undirDeg H v := by unfold Nv undirDeg; congr 1
            omega
          obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp hNv2
          have hN : ∀ u : U, H.Adj v u ↔ u = a ∨ u = b := fun u => by
            have := Finset.ext_iff.mp hEq u; simpa [Nv] using this
          obtain ⟨c', hc'⟩ := hih_sub (fun x => x ≠ v) ⟨v, fun h => h rfl⟩
          let cFull : U → Fin 3 := fun x => if h : x ≠ v then c' ⟨x, h⟩ else 0
          have hc_rest : IsAcyclicColoring (inducedSubgraph H {x : U | x ≠ v}) 3 (fun x => cFull x.1) := by
            convert hc' using 1; ext ⟨x, hx⟩; have hxv : x ≠ v := hx; simp [cFull, hxv]
          rcases (hN u₁).mp hvu1 with rfl | rfl
          · exact extend_acyclicColoring_deg2_small_nbr (by omega) v u₁ b hab hN hu1_le cFull hc_rest
          · exact extend_acyclicColoring_deg2_small_nbr (by omega) v u₁ a hab.symm
              (fun u => by rw [hN u]; exact or_comm) hu1_le cFull hc_rest
        · push Not at h22
          -- Check if any `3`-vertex has two `2`-neighbors.
          by_cases h232 : ∃ u v₁ v₂ : U, undirDeg H u = 3 ∧ v₁ ≠ v₂ ∧
              H.Adj u v₁ ∧ H.Adj u v₂ ∧ undirDeg H v₁ = 2 ∧ undirDeg H v₂ = 2
          · obtain ⟨u, v₁, v₂, hu3, hv12, huv1, huv2, hv1_2, hv2_2⟩ := h232
            let Nu : Finset U := Finset.univ.filter fun z => H.Adj u z
            have hNu3 : Nu.card = 3 := by
              have : Nu.card = undirDeg H u := by unfold Nu undirDeg; congr 1
              omega
            have hv1_in : v₁ ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv1⟩
            have hv2_in : v₂ ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv2⟩
            have hrest_card : ((Nu.erase v₁).erase v₂).card = 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv12.symm, hv2_in⟩),
                  Finset.card_erase_of_mem hv1_in, hNu3]
            obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrest_card
            have hw_in : w ∈ (Nu.erase v₁).erase v₂ := by rw [hw_eq]; exact Finset.mem_singleton_self w
            have hv2w : v₂ ≠ w := (Finset.mem_erase.mp hw_in).1.symm
            have hv1w : v₁ ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_in).2).1.symm
            have huw_adj : H.Adj u w := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw_in).2).2).2
            have hNu : ∀ z : U, H.Adj u z ↔ z = v₁ ∨ z = v₂ ∨ z = w := fun z => by
              constructor
              · intro hz
                by_cases h1 : z = v₁
                · exact Or.inl h1
                · by_cases h2 : z = v₂
                  · exact Or.inr (Or.inl h2)
                  · right; right
                    have hmem : z ∈ (Nu.erase v₁).erase v₂ :=
                      Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩⟩
                    rw [hw_eq, Finset.mem_singleton] at hmem; exact hmem
              · rintro (rfl | rfl | rfl); exact huv1; exact huv2; exact huw_adj
            -- Find the second neighbor `x₁` of `v₁` and `x₂` of `v₂`.
            let N1 : Finset U := Finset.univ.filter fun z => H.Adj v₁ z
            have hN1_2 : N1.card = 2 := by
              have : N1.card = undirDeg H v₁ := by unfold N1 undirDeg; congr 1
              omega
            have hu_in1 : u ∈ N1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv1.symm⟩
            obtain ⟨x₁, hx1_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hu_in1, hN1_2])
            have hx1_in : x₁ ∈ N1.erase u := by rw [hx1_eq]; exact Finset.mem_singleton_self x₁
            have hx1_ne_u : x₁ ≠ u := (Finset.mem_erase.mp hx1_in).1
            have hv1x1 : H.Adj v₁ x₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp hx1_in).2).2
            have hNv1 : ∀ z : U, H.Adj v₁ z ↔ z = u ∨ z = x₁ := fun z => by
              constructor
              · intro hz
                by_cases hzu : z = u
                · exact Or.inl hzu
                · right
                  have hmem : z ∈ N1.erase u :=
                    Finset.mem_erase.mpr ⟨hzu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
                  rw [hx1_eq, Finset.mem_singleton] at hmem; exact hmem
              · rintro (rfl | rfl); exact huv1.symm; exact hv1x1
            let N2 : Finset U := Finset.univ.filter fun z => H.Adj v₂ z
            have hN2_2 : N2.card = 2 := by
              have : N2.card = undirDeg H v₂ := by unfold N2 undirDeg; congr 1
              omega
            have hu_in2 : u ∈ N2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv2.symm⟩
            obtain ⟨x₂, hx2_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hu_in2, hN2_2])
            have hx2_in : x₂ ∈ N2.erase u := by rw [hx2_eq]; exact Finset.mem_singleton_self x₂
            have hx2_ne_u : x₂ ≠ u := (Finset.mem_erase.mp hx2_in).1
            have hv2x2 : H.Adj v₂ x₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hx2_in).2).2
            have hNv2 : ∀ z : U, H.Adj v₂ z ↔ z = u ∨ z = x₂ := fun z => by
              constructor
              · intro hz
                by_cases hzu : z = u
                · exact Or.inl hzu
                · right
                  have hmem : z ∈ N2.erase u :=
                    Finset.mem_erase.mpr ⟨hzu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
                  rw [hx2_eq, Finset.mem_singleton] at hmem; exact hmem
              · rintro (rfl | rfl); exact huv2.symm; exact hv2x2
            have hnot_v12 : ¬ H.Adj v₁ v₂ := fun hadj => by
              have := h22 v₁ v₂ hv1_2 hadj; omega
            have hx1_out : x₁ ≠ u ∧ x₁ ≠ v₁ ∧ x₁ ≠ v₂ :=
              ⟨hx1_ne_u, fun h => H.loopless.irrefl v₁ (h ▸ hv1x1), fun h => hnot_v12 (h ▸ hv1x1)⟩
            have hx2_out : x₂ ≠ u ∧ x₂ ≠ v₁ ∧ x₂ ≠ v₂ :=
              ⟨hx2_ne_u, fun h => hnot_v12 (h ▸ hv2x2).symm, fun h => H.loopless.irrefl v₂ (h ▸ hv2x2)⟩
            obtain ⟨c', hc'⟩ := hih_sub (fun z => z ≠ u ∧ z ≠ v₁ ∧ z ≠ v₂) ⟨u, fun h => h.1 rfl⟩
            let cFull : U → Fin 3 := fun z => if h : z ≠ u ∧ z ≠ v₁ ∧ z ≠ v₂ then c' ⟨z, h⟩ else 0
            have hc_rest : IsAcyclicColoring (inducedSubgraph H {z : U | z ≠ u ∧ z ≠ v₁ ∧ z ≠ v₂}) 3
                (fun z => cFull z.1) := by
              convert hc' using 1; ext ⟨z, hz⟩; have hzp : z ≠ u ∧ z ≠ v₁ ∧ z ≠ v₂ := hz; simp [cFull, hzp]
            exact extend_acyclicColoring_deg3_two_deg2_k3 u v₁ v₂ w x₁ x₂ hv12
              (fun h => H.loopless.irrefl u (h ▸ huv1)) (fun h => H.loopless.irrefl u (h ▸ huv2))
              (fun h => H.loopless.irrefl u (h ▸ huw_adj)) hv1w hv2w hx1_out hx2_out
              hNu hNv1 hNv2 cFull hc_rest
          · push Not at h232
            -- Discharging contradiction on `init(v) = 3 * deg(v) - 8`!
            exfalso
            let init : U → ℤ := fun v => 3 * (undirDeg H v : ℤ) - 8
            let send : U → U → ℤ := fun x y =>
              if 3 ≤ undirDeg H x ∧ undirDeg H y = 2 ∧ H.Adj x y then 1 else 0
            have hsum_neg : ∑ v : U, init v < 0 := by
              have hm := hmad' Finset.univ hU_ne
              have hdeg_eq : ∑ v : (Finset.univ : Finset U),
                  undirDeg (inducedSubgraph H (Finset.univ : Finset U)) v = ∑ v : U, undirDeg H v := by
                let e : {x : U // x ∈ (Finset.univ : Finset U)} ≃ U :=
                  ⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩
                refine Fintype.sum_equiv e _ _ fun x => ?_
                unfold undirDeg
                refine Finset.card_bij (fun y _ => y.1)
                  (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun z hz => ⟨⟨z, Finset.mem_univ z⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩)
              rw [hdeg_eq, Finset.card_univ] at hm
              have hsum_eq : ∑ v : U, init v = 3 * (∑ v : U, (undirDeg H v : ℤ)) - 8 * (Fintype.card U : ℤ) := by
                simp only [init, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
                  Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card U : ℤ) 8]
              rw [hsum_eq]
              have hmZ : 3 * (∑ v : U, (undirDeg H v : ℤ)) < 8 * (Fintype.card U : ℤ) := by
                exact_mod_cast hm
              omega
            refine discharging_false_of_sum_neg init send hsum_neg fun v => ?_
            unfold finalChargeOfSend
            have hdv2 : 2 ≤ undirDeg H v := hdeg1 v
            by_cases h2 : undirDeg H v = 2
            · have hout0 : ∑ x : U, send v x = 0 := Finset.sum_eq_zero fun x _ => by
                dsimp only [send]; rw [h2]; simp
              have hin2 : ∑ x : U, send x v = 2 := by
                have hfl : (Finset.univ.filter fun x : U => H.Adj x v).card = 2 := by
                  have : (Finset.univ.filter fun x : U => H.Adj x v) = Finset.univ.filter fun x : U => H.Adj v x := by
                    ext x; simp [SimpleGraph.adj_comm]
                  rw [this]
                  have heq : (Finset.univ.filter fun x : U => H.Adj v x).card = undirDeg H v := by
                    unfold undirDeg; congr 1
                  omega
                have hsum_ind : ∑ x : U, send x v = ∑ x : U, if H.Adj x v then (1 : ℤ) else 0 := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  dsimp only [send]
                  by_cases hadj : H.Adj x v
                  · have hx3 : 3 ≤ undirDeg H x := by
                      have := h22 v x h2 hadj.symm; omega
                    simp [hx3, h2, hadj]
                  · simp [hadj]
                rw [hsum_ind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hfl]
                norm_num
              rw [hout0, hin2]; dsimp only [init]; rw [h2]; norm_num
            · have hv3 : 3 ≤ undirDeg H v := by omega
              have hin_nn : 0 ≤ ∑ x : U, send x v := Finset.sum_nonneg fun x _ => by
                dsimp only [send]; split_ifs <;> norm_num
              by_cases h3 : undirDeg H v = 3
              · have hout_le1 : ∑ x : U, send v x ≤ 1 := by
                  let S2 : Finset U := Finset.univ.filter fun x => undirDeg H x = 2 ∧ H.Adj v x
                  have hS2_le : S2.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
                    by_contra hne
                    have ha' := (Finset.mem_filter.mp ha).2
                    have hb' := (Finset.mem_filter.mp hb).2
                    exact h232 v a b h3 hne ha'.2 hb'.2 ha'.1 hb'.1
                  have hsum_eq : ∑ x : U, send v x = (S2.card : ℤ) := by
                    have : ∑ x : U, send v x = ∑ x : U, if undirDeg H x = 2 ∧ H.Adj v x then (1 : ℤ) else 0 := by
                      refine Finset.sum_congr rfl fun x _ => ?_
                      dsimp only [send]; simp [hv3]
                    rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  rw [hsum_eq]; exact_mod_cast hS2_le
                dsimp only [init]; rw [h3]; omega
              · have hv4 : 4 ≤ undirDeg H v := by omega
                have hout_le : ∑ x : U, send v x ≤ (undirDeg H v : ℤ) := by
                  calc ∑ x : U, send v x
                      ≤ ∑ x : U, if H.Adj v x then (1 : ℤ) else 0 :=
                        Finset.sum_le_sum fun x _ => by
                          dsimp only [send]
                          split_ifs with hs ha
                          · norm_num
                          · exact False.elim (ha hs.2.2)
                          · norm_num
                          · norm_num
                    _ = ((Finset.univ.filter fun x : U => H.Adj v x).card : ℤ) := by
                        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                    _ = (undirDeg H v : ℤ) := by unfold undirDeg; congr 2
                dsimp only [init]; omega

/-- **Degree-`2` Star Reducibility at `k = 4`:**
If `u` has at most one neighbor outside a nonempty independent set `T` of at most `5` degree-`2`
neighbors (covering both `4`-vertices with `≥ 3` degree-`2` neighbors and `5`-vertices with `≥ 4`
degree-`2` neighbors!), then every acyclic `4`-coloring of `G - ({u} ∪ T)` extends to an acyclic
`4`-coloring of `G`. -/
theorem extend_acyclicColoring_star_deg2_k4 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (u : V) (T : Finset V)
    (huT : u ∉ T) (hT_card : T.card ≤ 5)
    (hT_adj : ∀ v ∈ T, G.Adj u v)
    (hT_indep : ∀ v₁ ∈ T, ∀ v₂ ∈ T, ¬ G.Adj v₁ v₂)
    (hT_deg2 : ∀ v ∈ T, undirDeg G v = 2)
    (hOut_le1 : (Finset.univ.filter fun w : V => w ∉ T ∧ G.Adj u w).card ≤ 1)
    (c : V → Fin 4)
    (hc_rest : IsAcyclicColoring (inducedSubgraph G {z : V | z ≠ u ∧ z ∉ T}) 4 (fun z => c z.1)) :
    HasAcyclicColoring G 4 := by
  -- For each `v ∈ T`, extract its unique other neighbor `other v ∉ {u} ∪ T`.
  have hex_other : ∀ v ∈ T, ∃ x : V, x ≠ u ∧ x ∉ T ∧ ∀ z : V, G.Adj v z ↔ z = u ∨ z = x := by
    intro v hv
    let Nv : Finset V := Finset.univ.filter fun z => G.Adj v z
    have hNv2 : Nv.card = 2 := by
      have : Nv.card = undirDeg G v := by unfold Nv undirDeg; congr 1
      rw [this]; exact hT_deg2 v hv
    have hu_in : u ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hT_adj v hv).symm⟩
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hu_in, hNv2])
    have hx_in : x ∈ Nv.erase u := by rw [hx_eq]; exact Finset.mem_singleton_self x
    have hxu : x ≠ u := (Finset.mem_erase.mp hx_in).1
    have hvx : G.Adj v x := (Finset.mem_filter.mp (Finset.mem_erase.mp hx_in).2).2
    have hxT : x ∉ T := fun hxmem => hT_indep v hv x hxmem hvx
    refine ⟨x, hxu, hxT, fun z => ?_⟩
    constructor
    · intro hz
      by_cases hzu : z = u
      · exact Or.inl hzu
      · right
        have hmem : z ∈ Nv.erase u :=
          Finset.mem_erase.mpr ⟨hzu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
        rw [hx_eq, Finset.mem_singleton] at hmem; exact hmem
    · rintro (rfl | rfl); exact (hT_adj v hv).symm; exact hvx
  let other : V → V := fun v => if h : v ∈ T then (hex_other v h).choose else u
  have hother_spec : ∀ v (hv : v ∈ T), other v ≠ u ∧ other v ∉ T ∧
      ∀ z : V, G.Adj v z ↔ z = u ∨ z = other v := fun v hv => by
    simp only [other, hv, ↓reduceDIte]; exact (hex_other v hv).choose_spec
  -- Pick a color `forb : Fin 4` that covers the (at most one) outside neighbor `w` of `u`.
  let Out : Finset V := Finset.univ.filter fun w : V => w ∉ T ∧ G.Adj u w
  let forb : Fin 4 := if h : Out.Nonempty then c h.choose else 0
  have hOut_col : ∀ w : V, w ∉ T → G.Adj u w → c w = forb := by
    intro w hwT huw
    have hw_in : w ∈ Out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwT, huw⟩
    have hne : Out.Nonempty := ⟨w, hw_in⟩
    simp only [forb, hne, ↓reduceDIte]
    exact congrArg c (Finset.card_le_one.mp hOut_le1 w hw_in hne.choose hne.choose_spec)
  -- By pigeonhole over the 3 colors in `Fin 4 \ {forb}`, some `α ≠ forb` appears at most once on `other '' T`!
  let avail : Finset (Fin 4) := (Finset.univ : Finset (Fin 4)).erase forb
  have havail_card : avail.card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hex_α : ∃ α ∈ avail, (T.filter fun v => c (other v) = α).card ≤ 1 := by
    by_contra hall; push Not at hall
    have hge6 : 6 ≤ ∑ α ∈ avail, (T.filter fun v => c (other v) = α).card := by
      calc 6 = ∑ _α ∈ avail, 2 := by rw [Finset.sum_const, havail_card]; rfl
        _ ≤ _ := Finset.sum_le_sum fun α hα => hall α hα
    have hle_T : ∑ α ∈ avail, (T.filter fun v => c (other v) = α).card ≤ T.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := T) (t := Finset.univ)
        (f := fun v => c (other v)) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ avail)
    omega
  obtain ⟨α, hα_av, hhit_le1⟩ := hex_α
  have hα_ne_forb : α ≠ forb := (Finset.mem_erase.mp hα_av).1
  -- Pick `γ ∈ avail.erase α` (2 choices, so nonempty!).
  have hγ_ne : (avail.erase α).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hα_av, havail_card]; omega)
  obtain ⟨γ, hγ_in⟩ := hγ_ne
  have hγ_ne_α : γ ≠ α := (Finset.mem_erase.mp hγ_in).1
  have hγ_ne_forb : γ ≠ forb := (Finset.mem_erase.mp (Finset.mem_erase.mp hγ_in).2).1
  -- Split `T` into `Tgood` (`c (other v) ≠ α`) and `Tbad` (`c (other v) = α`, card ≤ 1).
  let Tbad : Finset V := T.filter fun v => c (other v) = α
  let Tgood : Finset V := T \ Tbad
  -- Step 1: Extend `c` to `G - T` by setting `c1 u = α`.
  let c1 : V → Fin 4 := Function.update c u α
  have hc1 : IsAcyclicColoring (inducedSubgraph G {z : V | z ∉ T}) 4 (fun z => c1 z.1) := by
    let G1 := inducedSubgraph G {z : V | z ∉ T}
    let uS : {z : V | z ∉ T} := ⟨u, huT⟩
    have hrest1 : IsAcyclicColoring (inducedSubgraph G1 {z | z ≠ uS}) 4 (fun z => c z.1.1) := by
      let iso : GraphIso (inducedSubgraph G1 {z | z ≠ uS})
          (inducedSubgraph G {z : V | z ≠ u ∧ z ∉ T}) :=
        ⟨⟨fun z => ⟨z.1.1, fun h => z.2 (Subtype.ext h), z.1.2⟩,
          fun z => ⟨⟨z.1, z.2.2⟩, fun h => z.2.1 (congrArg Subtype.val h)⟩,
          fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩
      exact isAcyclicColoring_of_inj_hom ⟨iso, fun h => iso.map_rel_iff.mpr h⟩ iso.injective hc_rest
    have hext := extend_acyclicColoring_of_inj_nbrs (G := G1) uS (fun z => c z.1) α hrest1
      (fun z hz => by rw [hOut_col z.1 z.2 hz]; exact hα_ne_forb.symm)
      (fun z₁ z₂ h1 h2 _ => Subtype.ext (Finset.card_le_one.mp hOut_le1
        z₁.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₁.2, h1⟩)
        z₂.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₂.2, h2⟩)))
    convert hext using 1
    ext ⟨z, hz⟩
    by_cases hzu : z = u
    · subst hzu; simp [c1, uS]
    · have hne' : (⟨z, hz⟩ : {z : V | z ∉ T}) ≠ uS := fun h => hzu (congrArg Subtype.val h)
      simp [c1, Function.update_of_ne hzu, Function.update_of_ne hne']
  -- Step 2: Color every `v ∈ Tgood` with a color in `Fin 4 \ {α, γ, c (other v)}`, inductively on `S ⊆ Tgood`!
  have hpick_good : ∀ a : Fin 4, ∃ β : Fin 4, β ≠ α ∧ β ≠ γ ∧ β ≠ a := by
    intro a
    let used : Finset (Fin 4) := {α, γ, a}
    have hlt : used.card < 4 := lt_of_le_of_lt Finset.card_le_three (by omega)
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 4)) ⊆ used from fun x _ => by
      simp only [used, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : x = α
      · exact Or.inl h1
      · by_cases h2 : x = γ
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (hall x h1 h2)))
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega
  have hadd_good : ∀ S : Finset V, S ⊆ Tgood →
      ∃ cS : V → Fin 4,
        (∀ z : V, z ∉ T → cS z = c1 z) ∧
        (∀ v ∈ S, cS v ≠ γ) ∧
        IsAcyclicColoring (inducedSubgraph G {z : V | z ∉ T ∨ z ∈ S}) 4 (fun z => cS z.1) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨c1, fun _ _ => rfl, fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
      let iso : GraphIso (inducedSubgraph G {z : V | z ∉ T ∨ z ∈ (∅ : Finset V)})
          (inducedSubgraph G {z : V | z ∉ T}) :=
        ⟨⟨fun z => ⟨z.1, z.2.elim id (fun h => absurd h (Finset.notMem_empty _))⟩,
          fun z => ⟨z.1, Or.inl z.2⟩, fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩
      exact isAcyclicColoring_of_inj_hom ⟨iso, fun h => iso.map_rel_iff.mpr h⟩ iso.injective hc1
    | @insert v S' hvS' ih =>
      intro hsub
      have hvTgood : v ∈ Tgood := hsub (Finset.mem_insert_self v S')
      have hvT : v ∈ T := (Finset.mem_sdiff.mp hvTgood).1
      have hv_ne_α : c (other v) ≠ α := fun h =>
        (Finset.mem_sdiff.mp hvTgood).2 (Finset.mem_filter.mpr ⟨hvT, h⟩)
      obtain ⟨cS, hcS_out, hcS_neγ, hcS_acyc⟩ := ih (Finset.Subset.trans (Finset.subset_insert v S') hsub)
      obtain ⟨β, hβα, hβγ, hβx⟩ := hpick_good (c (other v))
      let cNew : V → Fin 4 := Function.update cS v β
      refine ⟨cNew, fun z hz => ?_, fun w hw => ?_, ?_⟩
      · have hzv : z ≠ v := fun h => hz (h ▸ hvT)
        simp [cNew, Function.update_of_ne hzv, hcS_out z hz]
      · rcases Finset.mem_insert.mp hw with rfl | hwS'
        · simp [cNew, hβγ]
        · have hwv : w ≠ v := fun h => hvS' (h ▸ hwS')
          simp [cNew, Function.update_of_ne hwv, hcS_neγ w hwS']
      · let Gnew := inducedSubgraph G {z : V | z ∉ T ∨ z ∈ insert v S'}
        let vS : {z : V | z ∉ T ∨ z ∈ insert v S'} := ⟨v, Or.inr (Finset.mem_insert_self v S')⟩
        have hrest_new : IsAcyclicColoring (inducedSubgraph Gnew {z | z ≠ vS}) 4 (fun z => cS z.1.1) := by
          let iso : GraphIso (inducedSubgraph Gnew {z | z ≠ vS})
              (inducedSubgraph G {z : V | z ∉ T ∨ z ∈ S'}) :=
            ⟨⟨fun z => ⟨z.1.1, by
                rcases z.1.2 with h1 | h2
                · exact Or.inl h1
                · rcases Finset.mem_insert.mp h2 with heq | hmem
                  · exact absurd (Subtype.ext heq) z.2
                  · exact Or.inr hmem⟩,
              fun z => ⟨⟨z.1, z.2.imp id (Finset.mem_insert_of_mem ·)⟩, fun h => by
                have hzv : z.1 = v := congrArg Subtype.val h
                rcases z.2 with h1 | h2
                · exact h1 (hzv ▸ hvT)
                · exact hvS' (hzv ▸ h2)⟩,
              fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩
          exact isAcyclicColoring_of_inj_hom ⟨iso, fun h => iso.map_rel_iff.mpr h⟩ iso.injective hcS_acyc
        have hspec := hother_spec v hvT
        have hcSu : cS u = α := (hcS_out u huT).trans (by simp [c1])
        have hcSx : cS (other v) = c (other v) :=
          (hcS_out (other v) hspec.2.1).trans (by simp [c1, Function.update_of_ne hspec.1])
        have hext := extend_acyclicColoring_of_inj_nbrs (G := Gnew) vS (fun z => cS z.1) β hrest_new
          (fun z hz => by
            rcases (hspec.2.2 z.1).mp hz with h | h
            · rw [h, hcSu]; exact hβα.symm
            · rw [h, hcSx]; exact hβx.symm)
          (fun z₁ z₂ h1 h2 heq => by
            rcases (hspec.2.2 z₁.1).mp h1 with h1a | h1b <;> rcases (hspec.2.2 z₂.1).mp h2 with h2a | h2b
            · exact Subtype.ext (h1a.trans h2a.symm)
            · rw [h1a, h2b, hcSu, hcSx] at heq; exact absurd heq.symm hv_ne_α
            · rw [h1b, h2a, hcSu, hcSx] at heq; exact absurd heq hv_ne_α
            · exact Subtype.ext (h1b.trans h2b.symm))
        convert hext using 1
        ext ⟨z, hz⟩
        by_cases hzv : z = v
        · subst hzv; simp [cNew, vS]
        · have hne' : (⟨z, hz⟩ : {z : V | z ∉ T ∨ z ∈ insert v S'}) ≠ vS :=
            fun h => hzv (congrArg Subtype.val h)
          simp [cNew, Function.update_of_ne hzv, Function.update_of_ne hne']
  obtain ⟨cG, hcG_out, hcG_neγ, hcG_acyc⟩ := hadd_good Tgood (Finset.Subset.refl _)
  -- Step 3: Either `Tbad = ∅` (already all of `V`!) or `Tbad = {v*}` (color `v*` with `γ`!).
  by_cases hbad_emp : Tbad = ∅
  · have hall : ∀ z : V, z ∉ T ∨ z ∈ Tgood := fun z => by
      by_cases hzT : z ∈ T
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hzT, by rw [hbad_emp]; exact Finset.notMem_empty z⟩)
      · exact Or.inl hzT
    let iso : GraphIso G (inducedSubgraph G {z : V | z ∉ T ∨ z ∈ Tgood}) :=
      ⟨⟨fun z => ⟨z, hall z⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩
    exact (HasAcyclicColoring.of_iso iso).mpr ⟨fun z => cG z.1, hcG_acyc⟩
  · have hbad_card1 : Tbad.card = 1 := by
      have hpos : 1 ≤ Tbad.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hbad_emp)
      have hle1 : Tbad.card ≤ 1 := hhit_le1
      omega
    obtain ⟨vstar, hvstar_eq⟩ := Finset.card_eq_one.mp hbad_card1
    have hvstar_in : vstar ∈ Tbad := by rw [hvstar_eq]; exact Finset.mem_singleton_self vstar
    have hvstar_T : vstar ∈ T := (Finset.mem_filter.mp hvstar_in).1
    have hvstar_col : c (other vstar) = α := (Finset.mem_filter.mp hvstar_in).2
    have hspec := hother_spec vstar hvstar_T
    have hset_eq : ({z : V | z ≠ vstar} : Set V) = {z : V | z ∉ T ∨ z ∈ Tgood} := by
      ext z
      simp only [Set.mem_ofPred_eq, Tgood, Finset.mem_sdiff, hvstar_eq, Finset.mem_singleton]
      constructor
      · intro hne
        by_cases hzT : z ∈ T
        · exact Or.inr ⟨hzT, hne⟩
        · exact Or.inl hzT
      · rintro (hzT | ⟨_, hne⟩)
        · exact fun h => hzT (h ▸ hvstar_T)
        · exact hne
    have hcG_rest : IsAcyclicColoring (inducedSubgraph G {z : V | z ≠ vstar}) 4 (fun z => cG z.1) := by
      let iso : GraphIso (inducedSubgraph G {z : V | z ≠ vstar})
          (inducedSubgraph G {z : V | z ∉ T ∨ z ∈ Tgood}) :=
        ⟨⟨fun z => ⟨z.1, hset_eq ▸ z.2⟩, fun z => ⟨z.1, hset_eq.symm ▸ z.2⟩,
          fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩
      exact isAcyclicColoring_of_inj_hom ⟨iso, fun h => iso.map_rel_iff.mpr h⟩ iso.injective hcG_acyc
    have hprop_cG : ∀ a b : V, a ≠ vstar → b ≠ vstar → G.Adj a b → cG a ≠ cG b :=
      fun a b ha hb hab => hcG_rest.1 ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hcGu : cG u = α := (hcG_out u huT).trans (by simp [c1])
    have hcGx : cG (other vstar) = α :=
      (hcG_out (other vstar) hspec.2.1).trans (by simp [c1, Function.update_of_ne hspec.1, hvstar_col])
    refine ⟨Function.update cG vstar γ, extend_acyclicColoring_vertex vstar cG γ hcG_rest ?_ ?_⟩
    · intro z hz
      rcases (hspec.2.2 z).mp hz with rfl | rfl
      · rw [hcGu]; exact hγ_ne_α.symm
      · rw [hcGx]; exact hγ_ne_α.symm
    · intro a b hab ha hb _
      have hpair : (a = u ∧ b = other vstar) ∨ (a = other vstar ∧ b = u) := by
        rcases (hspec.2.2 a).mp ha with rfl | rfl <;> rcases (hspec.2.2 b).mp hb with rfl | rfl
        · exact absurd rfl hab
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hab
      have hno_u : ∀ z : V, z ≠ vstar → G.Adj u z → cG z ≠ γ := fun z hz hadj => by
        by_cases hzT : z ∈ T
        · have hz_good : z ∈ Tgood := Finset.mem_sdiff.mpr ⟨hzT, by rw [hvstar_eq, Finset.mem_singleton]; exact hz⟩
          exact hcG_neγ z hz_good
        · have hzu : z ≠ u := fun h => G.loopless.irrefl u (h ▸ hadj)
          rw [hcG_out z hzT]
          simp only [c1, Function.update_of_ne hzu]
          rw [hOut_col z hzT hadj]
          exact hγ_ne_forb.symm
      have hno_path : ¬ BichromReachAvoid G cG vstar γ (cG u) u (other vstar) :=
        not_bichromReachAvoid_of_no_nbr_color hprop_cG hspec.1.symm (hcGu ▸ hγ_ne_α.symm) hno_u
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hno_path
      · intro hr; rw [hcGx, ← hcGu] at hr; exact hno_path hr.symm

/-- **Sparse Acyclic `4`-Coloring Theorem (`mad < 3`):**
Every finite simple graph whose nonempty induced subgraphs all satisfy
`∑ v, deg(v) < 3 * |S|` (maximum average degree `< 3`) is acyclically `4`-colorable (hence every
orientation admits an integral directed acyclic `2`-coloring!). -/
theorem mad_lt_three_hasAcyclicFourColoring.{u} {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hmad : ∀ S : Finset V, S.Nonempty →
      ∑ v : S, undirDeg (inducedSubgraph G S) v < 3 * S.card) :
    HasAcyclicColoring G 4 := by
  suffices h : ∀ (n : ℕ) {U : Type u} [Fintype U] [DecidableEq U] (H : SimpleGraph U),
      Fintype.card U = n →
      (∀ S : Finset U, S.Nonempty → ∑ v : S, undirDeg (inducedSubgraph H S) v < 3 * S.card) →
      HasAcyclicColoring H 4 from
    h (Fintype.card V) G rfl hmad
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ H hcard hmad'
    by_cases hn0 : n = 0
    · exact HasAcyclicColoring.of_card_le H (by omega)
    · have hU_ne : (Finset.univ : Finset U).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
      have hih_sub : ∀ (P : U → Prop) [DecidablePred P],
          (∃ v : U, ¬ P v) → HasAcyclicColoring (inducedSubgraph H {x : U | P x}) 4 := by
        intro P _ ⟨v₀, hv₀⟩
        have hlt : Fintype.card {x : U // P x} < n := by
          rw [← hcard]
          exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective
            (b := v₀) fun ⟨x, hx⟩ => hv₀ (hx ▸ x.2)
        refine ih _ hlt (inducedSubgraph H {x : U | P x}) rfl fun S hSne => ?_
        let S' : Finset U := S.image Subtype.val
        have hS'_ne : S'.Nonempty := hSne.image _
        have hS'_card : S'.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
        have hsum_eq : ∑ v : S, undirDeg (inducedSubgraph (inducedSubgraph H {x : U | P x}) S) v =
            ∑ v : S', undirDeg (inducedSubgraph H S') v := by
          let e : S ≃ S' :=
            { toFun := fun x => ⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩
              invFun := fun y =>
                let hx := Finset.mem_image.mp y.2
                ⟨hx.choose, hx.choose_spec.1⟩
              left_inv := fun x => by
                apply Subtype.ext
                exact Subtype.val_injective (Finset.mem_image.mp (Finset.mem_image_of_mem Subtype.val x.2)).choose_spec.2
              right_inv := fun y => Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2 }
          refine Fintype.sum_equiv e _ _ fun x => ?_
          unfold undirDeg
          refine Finset.card_bij (fun y _ => e y)
            (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
            (fun _ _ _ _ h => e.injective h)
            (fun z hz => ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hadj := (Finset.mem_filter.mp hz).2
              change H.Adj x.1.1 (e.symm z).1.1
              have hval : (e.symm z).1.1 = z.1 := congrArg Subtype.val (e.apply_symm_apply z)
              rw [hval]; exact hadj⟩, e.apply_symm_apply z⟩)
        rw [hsum_eq, ← hS'_card]
        exact hmad' S' hS'_ne
      by_cases hdeg1 : ∃ v : U, undirDeg H v ≤ 1
      · obtain ⟨v, hv⟩ := hdeg1
        obtain ⟨c', hc'⟩ := hih_sub (fun x => x ≠ v) ⟨v, fun h => h rfl⟩
        let cFull : U → Fin 4 := fun x => if h : x ≠ v then c' ⟨x, h⟩ else 0
        have hc_rest : IsAcyclicColoring (inducedSubgraph H {x : U | x ≠ v}) 4 (fun x => cFull x.1) := by
          convert hc' using 1; ext ⟨x, hx⟩; have hxv : x ≠ v := hx; simp [cFull, hxv]
        have hNv : (Finset.univ.filter fun u => H.Adj v u).card ≤ 1 := by
          have : (Finset.univ.filter fun u => H.Adj v u).card = undirDeg H v := by unfold undirDeg; congr 1
          omega
        exact extend_acyclicColoring_deg_le_one (by omega) v hNv cFull hc_rest
      · push Not at hdeg1
        by_cases h2small : ∃ v u₁ : U, undirDeg H v = 2 ∧ H.Adj v u₁ ∧ undirDeg H u₁ ≤ 3
        · obtain ⟨v, u₁, hv2, hvu1, hu1_le⟩ := h2small
          let Nv : Finset U := Finset.univ.filter fun u => H.Adj v u
          have hNv2 : Nv.card = 2 := by
            have : Nv.card = undirDeg H v := by unfold Nv undirDeg; congr 1
            omega
          obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp hNv2
          have hN : ∀ u : U, H.Adj v u ↔ u = a ∨ u = b := fun u => by
            have := Finset.ext_iff.mp hEq u; simpa [Nv] using this
          obtain ⟨c', hc'⟩ := hih_sub (fun x => x ≠ v) ⟨v, fun h => h rfl⟩
          let cFull : U → Fin 4 := fun x => if h : x ≠ v then c' ⟨x, h⟩ else 0
          have hc_rest : IsAcyclicColoring (inducedSubgraph H {x : U | x ≠ v}) 4 (fun x => cFull x.1) := by
            convert hc' using 1; ext ⟨x, hx⟩; have hxv : x ≠ v := hx; simp [cFull, hxv]
          rcases (hN u₁).mp hvu1 with rfl | rfl
          · exact extend_acyclicColoring_deg2_small_nbr (by omega) v u₁ b hab hN hu1_le cFull hc_rest
          · exact extend_acyclicColoring_deg2_small_nbr (by omega) v u₁ a hab.symm
              (fun u => by rw [hN u]; exact or_comm) hu1_le cFull hc_rest
        · push Not at h2small
          -- Check if any vertex `u` with `deg(u) ∈ {4, 5}` has `≥ deg(u) - 1` degree-`2` neighbors.
          by_cases hstar : ∃ u : U, undirDeg H u ≤ 5 ∧
              undirDeg H u - 1 ≤ (Finset.univ.filter fun v : U => undirDeg H v = 2 ∧ H.Adj u v).card
          · obtain ⟨u, hu5, hTge⟩ := hstar
            let T : Finset U := Finset.univ.filter fun v : U => undirDeg H v = 2 ∧ H.Adj u v
            have huT : u ∉ T := fun h => H.loopless.irrefl u (Finset.mem_filter.mp h).2.2
            have hT_sub : T ⊆ Finset.univ.filter fun v : U => H.Adj u v := fun v hv =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩
            have hNu_card : (Finset.univ.filter fun v : U => H.Adj u v).card = undirDeg H u := by
              unfold undirDeg; congr 1
            have hT_le5 : T.card ≤ 5 := (Finset.card_le_card hT_sub).trans (by omega)
            have hTge' : undirDeg H u - 1 ≤ T.card := by convert hTge using 2
            have hOut_le1 : (Finset.univ.filter fun w : U => w ∉ T ∧ H.Adj u w).card ≤ 1 := by
              have heq : (Finset.univ.filter fun w : U => w ∉ T ∧ H.Adj u w) =
                  (Finset.univ.filter fun w : U => H.Adj u w) \ T := by
                ext w; simp [and_comm]
              rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, hNu_card]
              omega
            obtain ⟨c', hc'⟩ := hih_sub (fun z => z ≠ u ∧ z ∉ T) ⟨u, fun h => h.1 rfl⟩
            let cFull : U → Fin 4 := fun z => if h : z ≠ u ∧ z ∉ T then c' ⟨z, h⟩ else 0
            have hc_rest : IsAcyclicColoring (inducedSubgraph H {z : U | z ≠ u ∧ z ∉ T}) 4 (fun z => cFull z.1) := by
              convert hc' using 1; ext ⟨z, hz⟩; have hzp : z ≠ u ∧ z ∉ T := hz; simp [cFull, hzp]
            exact extend_acyclicColoring_star_deg2_k4 u T huT hT_le5
              (fun v hv => (Finset.mem_filter.mp hv).2.2)
              (fun v₁ hv₁ v₂ hv₂ hadj => by
                have := h2small v₁ v₂ (Finset.mem_filter.mp hv₁).2.1 hadj
                have := (Finset.mem_filter.mp hv₂).2.1; omega)
              (fun v hv => (Finset.mem_filter.mp hv).2.1) hOut_le1 cFull hc_rest
          · push Not at hstar
            -- Discharging contradiction on `init(v) = 2 * deg(v) - 6`!
            exfalso
            let init : U → ℤ := fun v => 2 * (undirDeg H v : ℤ) - 6
            let send : U → U → ℤ := fun x y =>
              if 4 ≤ undirDeg H x ∧ undirDeg H y = 2 ∧ H.Adj x y then 1 else 0
            have hsum_neg : ∑ v : U, init v < 0 := by
              have hm := hmad' Finset.univ hU_ne
              have hdeg_eq : ∑ v : (Finset.univ : Finset U),
                  undirDeg (inducedSubgraph H (Finset.univ : Finset U)) v = ∑ v : U, undirDeg H v := by
                let e : {x : U // x ∈ (Finset.univ : Finset U)} ≃ U :=
                  ⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩
                refine Fintype.sum_equiv e _ _ fun x => ?_
                unfold undirDeg
                refine Finset.card_bij (fun y _ => y.1)
                  (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun z hz => ⟨⟨z, Finset.mem_univ z⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩)
              rw [hdeg_eq, Finset.card_univ] at hm
              have hsum_eq : ∑ v : U, init v = 2 * (∑ v : U, (undirDeg H v : ℤ)) - 6 * (Fintype.card U : ℤ) := by
                simp only [init, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
                  Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card U : ℤ) 6]
              rw [hsum_eq]
              have hmZ : (∑ v : U, (undirDeg H v : ℤ)) < 3 * (Fintype.card U : ℤ) := by exact_mod_cast hm
              omega
            refine discharging_false_of_sum_neg init send hsum_neg fun v => ?_
            unfold finalChargeOfSend
            have hdv2 : 2 ≤ undirDeg H v := hdeg1 v
            by_cases h2 : undirDeg H v = 2
            · have hout0 : ∑ x : U, send v x = 0 := Finset.sum_eq_zero fun x _ => by
                dsimp only [send]; rw [h2]; simp
              have hin2 : ∑ x : U, send x v = 2 := by
                have hfl : (Finset.univ.filter fun x : U => H.Adj x v).card = 2 := by
                  have : (Finset.univ.filter fun x : U => H.Adj x v) = Finset.univ.filter fun x : U => H.Adj v x := by
                    ext x; simp [SimpleGraph.adj_comm]
                  rw [this]
                  have heq : (Finset.univ.filter fun x : U => H.Adj v x).card = undirDeg H v := by
                    unfold undirDeg; congr 1
                  omega
                have hsum_ind : ∑ x : U, send x v = ∑ x : U, if H.Adj x v then (1 : ℤ) else 0 := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  dsimp only [send]
                  by_cases hadj : H.Adj x v
                  · have hx4 : 4 ≤ undirDeg H x := by
                      have := h2small v x h2 hadj.symm; omega
                    simp [hx4, h2, hadj]
                  · simp [hadj]
                rw [hsum_ind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hfl]
                norm_num
              rw [hout0, hin2]; dsimp only [init]; rw [h2]; norm_num
            · by_cases h3 : undirDeg H v = 3
              · have hout0 : ∑ x : U, send v x = 0 := Finset.sum_eq_zero fun x _ => by
                  dsimp only [send]; rw [h3]; simp
                have hin_nn : 0 ≤ ∑ x : U, send x v := Finset.sum_nonneg fun x _ => by
                  dsimp only [send]; split_ifs <;> norm_num
                rw [hout0]; dsimp only [init]; rw [h3]; omega
              · have hv4 : 4 ≤ undirDeg H v := by omega
                have hin_nn : 0 ≤ ∑ x : U, send x v := Finset.sum_nonneg fun x _ => by
                  dsimp only [send]; split_ifs <;> norm_num
                by_cases h5 : undirDeg H v ≤ 5
                · have hTlt := hstar v h5
                  have hout_eq : ∑ x : U, send v x =
                      ((Finset.univ.filter fun x : U => undirDeg H x = 2 ∧ H.Adj v x).card : ℤ) := by
                    have : ∑ x : U, send v x = ∑ x : U, if undirDeg H x = 2 ∧ H.Adj v x then (1 : ℤ) else 0 := by
                      refine Finset.sum_congr rfl fun x _ => ?_
                      dsimp only [send]; simp [hv4]
                    rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  rw [hout_eq]; dsimp only [init]; omega
                · have hv6 : 6 ≤ undirDeg H v := by omega
                  have hout_le : ∑ x : U, send v x ≤ (undirDeg H v : ℤ) := by
                    calc ∑ x : U, send v x
                        ≤ ∑ x : U, if H.Adj v x then (1 : ℤ) else 0 :=
                          Finset.sum_le_sum fun x _ => by
                            dsimp only [send]
                            split_ifs with hs ha
                            · norm_num
                            · exact False.elim (ha hs.2.2)
                            · norm_num
                            · norm_num
                      _ = ((Finset.univ.filter fun x : U => H.Adj v x).card : ℤ) := by
                          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                      _ = (undirDeg H v : ℤ) := by unfold undirDeg; congr 2
                  dsimp only [init]; omega

/-! ### Girth-to-MAD Bridge on Planar `CombMap` & High-Girth Planar Acyclic Coloring Theorems -/

/-- In any simple combinatorial map `M`, the combinatorial vertex degree equals the simple-graph
degree `undirDeg M.toSimpleGraph v`. -/
theorem vertexDeg_eq_undirDeg {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) (v : M.Vertex) :
    M.vertexDeg v = undirDeg M.toSimpleGraph v := by
  unfold CombMap.vertexDeg orbitSize undirDeg
  refine Finset.card_bij (fun d _ => M.vertOf (M.α d)) ?_ ?_ ?_
  · intro d hd
    have hdv : M.vertOf d = v := (Finset.mem_filter.mp hd).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d, hdv, rfl⟩⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    exact hS.2 d₁ d₂ ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm) heq
  · intro w hw
    obtain ⟨d, hdv, hdw⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp (Finset.mem_filter.mp hw).2
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv⟩, hdw⟩

/-- **Girth-to-Face-Degree Theorem on Simple Combinatorial Maps:**
In any simple combinatorial map `M` with minimum vertex degree `≥ 2` and no simple undirected cycle
of length `< g`, every face has degree `≥ g`. -/
theorem girth_ge_implies_faceDeg_ge {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v)
    {g : ℕ} (hgirth : ∀ m : ℕ, 3 ≤ m → m < g → ¬ HasUndirCycleOfLen M.toSimpleGraph m)
    (f : M.Face) : g ≤ M.faceDeg f := by
  by_contra hlt
  push Not at hlt
  have hge3 : 3 ≤ M.faceDeg f := M.simple_faceDeg_ge_three hS hmin f
  obtain ⟨d₀, rfl⟩ := orbitOf_surjective M.φ f
  let L := M.faceDeg (M.faceOf d₀)
  have hL3 : 3 ≤ L := hge3
  have hLg : L < g := hlt
  have horb := orbit_pow_bijection M.φ d₀
  have hfix : (M.φ ^ L) d₀ = d₀ := horb.2.1
  let dart : Fin L → D := fun i => (M.φ ^ i.1) d₀
  let vert : Fin L → M.Vertex := fun i => M.vertOf (dart i)
  have hdart_next : ∀ i : Fin L,
      dart ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ = M.φ (dart i) := fun i => by
    dsimp only [dart]
    by_cases hlast : i.1 + 1 = L
    · rw [hlast, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id_eq]
      have : M.φ ((M.φ ^ i.1) d₀) = (M.φ ^ (i.1 + 1)) d₀ := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [this, hlast, hfix]
    · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < L), pow_succ', Equiv.Perm.mul_apply]
  have hvert_φ : ∀ x : D, M.vertOf (M.φ x) = M.vertOf (M.α x) := fun x => by
    rw [CombMap.φ_apply]
    have := M.vertOf_σ (M.σ⁻¹ (M.α x))
    rw [show M.σ (M.σ⁻¹ (M.α x)) = M.α x from M.σ.apply_symm_apply _] at this
    exact this.symm
  have hstep : ∀ i : Fin L,
      M.toSimpleGraph.Adj (vert i) (vert ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := fun i => by
    dsimp only [vert]
    rw [hdart_next i, hvert_φ]
    exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨dart i, rfl, rfl⟩
  -- No 2-step backtracking: `vert i ≠ vert (i + 2 mod L)` because `deg ≥ 2` and `M` is simple!
  have hno_back : ∀ i : Fin L,
      vert i ≠ vert ⟨(i.1 + 2) % L, Nat.mod_lt _ (by omega)⟩ := fun i heq => by
    let x := dart i
    let y := M.φ x
    have hy_eq : dart ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ = y := hdart_next i
    have hz_eq : dart ⟨(i.1 + 2) % L, Nat.mod_lt _ (by omega)⟩ = M.φ y := by
      have hidx : (⟨(i.1 + 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(((⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L).1 + 1) % L), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, add_assoc]
      rw [hidx, hdart_next, hy_eq]
    dsimp only [vert] at heq
    rw [hz_eq, hvert_φ] at heq
    have h1 : M.vertOf y = M.vertOf (M.α x) := hvert_φ x
    have h2 : M.vertOf (M.α y) = M.vertOf (M.α (M.α x)) := by rw [M.α_invol]; exact heq.symm
    have hy_ax : y = M.α x := hS.2 y (M.α x) h1 h2
    have hfix_σ : M.σ (M.α x) = M.α x := by
      have h := congrArg M.σ hy_ax
      have hsy : M.σ y = M.α x := by simp [y, CombMap.φ_apply]
      rw [hsy] at h; exact h.symm
    have hset : (Finset.univ.filter fun z => orbitOf M.σ z = M.vertOf (M.α x)) = {M.α x} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, CombMap.vertOf,
        orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
      constructor
      · rintro ⟨n, hn⟩
        have hpow : ∀ k : ℕ, (M.σ ^ k) (M.α x) = M.α x := fun k => by
          induction k with
          | zero => simp
          | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, ihk, hfix_σ]
        obtain ⟨r, hr⟩ := (sameCycle_iff_exists_nat_pow M.σ (M.α x) z).mp
          ((sameCycle_iff_exists_nat_pow M.σ z (M.α x)).mpr ⟨n, hn⟩).symm
        exact hr.symm.trans (hpow r)
      · rintro rfl; exact ⟨0, by simp⟩
    have hd1 : M.vertexDeg (M.vertOf (M.α x)) = 1 := by
      unfold CombMap.vertexDeg orbitSize; rw [hset]; simp
    have := hmin (M.vertOf (M.α x)); omega
  -- Pick the smallest positive `m ≥ 1` with `∃ a : Fin L, vert a = vert ((a + m) % L)`.
  have hex_m : ∃ m : ℕ, 1 ≤ m ∧ ∃ a : Fin L,
      vert a = vert ⟨(a.1 + m) % L, Nat.mod_lt _ (by omega)⟩ :=
    ⟨L, by omega, ⟨0, by omega⟩, by congr 1; exact Fin.ext (by simp)⟩
  let m := Nat.find hex_m
  have hm_spec := Nat.find_spec hex_m
  rcases hm_spec with ⟨hm1, a, ha_eq⟩
  have hm_le : m ≤ L := Nat.find_min' hex_m ⟨by omega, ⟨0, by omega⟩, by congr 1; exact Fin.ext (by simp)⟩
  have hm3 : 3 ≤ m := by
    by_contra hlt3
    have h12 : m = 1 ∨ m = 2 := by omega
    have ha_eq' : vert a = vert ⟨(a.1 + m) % L, Nat.mod_lt _ (by omega)⟩ := ha_eq
    rcases h12 with hm1' | hm2'
    · rw [hm1'] at ha_eq'
      exact (hstep a).ne ha_eq'
    · rw [hm2'] at ha_eq'
      exact hno_back a ha_eq'
  let ψ : Fin m ↪ M.Vertex :=
    ⟨fun t => vert ⟨(a.1 + t.1) % L, Nat.mod_lt _ (by omega)⟩, fun t₁ t₂ hEq => by
      by_contra hne
      have hval : t₁.1 ≠ t₂.1 := fun h => hne (Fin.ext h)
      have hlt_case : ∀ (p q : Fin m), p.1 < q.1 →
          vert ⟨(a.1 + p.1) % L, Nat.mod_lt _ (by omega)⟩ =
          vert ⟨(a.1 + q.1) % L, Nat.mod_lt _ (by omega)⟩ → False := by
        intro p q hpq hpq_eq
        refine Nat.find_min hex_m (by have := q.2; omega : q.1 - p.1 < m)
          ⟨by omega, ⟨(a.1 + p.1) % L, Nat.mod_lt _ (by omega)⟩, ?_⟩
        refine hpq_eq.trans (congrArg vert (Fin.ext ?_))
        dsimp only
        rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le (le_of_lt hpq)]
      rcases lt_or_gt_of_ne hval with hlt' | hgt'
      · exact hlt_case t₁ t₂ hlt' hEq
      · exact hlt_case t₂ t₁ hgt' hEq.symm⟩
  refine hgirth m hm3 (by omega) ⟨hm3, ψ, fun t => ?_⟩
  let idx : Fin L := ⟨(a.1 + t.1) % L, Nat.mod_lt _ (by omega)⟩
  have hst := hstep idx
  by_cases hlast : t.1 + 1 = m
  · have hmod : (t.1 + 1) % m = 0 := by rw [hlast, Nat.mod_self]
    have hnext_eq : vert ⟨(idx.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ = ψ ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
      change vert ⟨((a.1 + t.1) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ =
        vert ⟨(a.1 + (t.1 + 1) % m) % L, Nat.mod_lt _ (by omega)⟩
      rw [hmod]
      have h1 : (⟨((a.1 + t.1) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(a.1 + m) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, add_assoc, hlast]
      rw [h1]
      have ha_eq' : vert a = vert ⟨(a.1 + m) % L, Nat.mod_lt _ (by omega)⟩ := ha_eq
      rw [← ha_eq']
      congr 1; apply Fin.ext; dsimp only; rw [add_zero, Nat.mod_eq_of_lt a.2]
    rwa [hnext_eq] at hst
  · have hlt' : t.1 + 1 < m := by omega
    have hmod : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt hlt'
    have hnext_eq : vert ⟨(idx.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ = ψ ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
      change vert ⟨((a.1 + t.1) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ =
        vert ⟨(a.1 + (t.1 + 1) % m) % L, Nat.mod_lt _ (by omega)⟩
      rw [hmod]
      congr 1; apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, add_assoc]
    rwa [hnext_eq] at hst

/-- **Universal Girth-`g` Simple Planar Degree-Sum Bound (All Components & Arbitrary `g ≥ 3`):**
In any nonempty simple planar combinatorial map `M` with no simple undirected cycle of length `< g`,
`((g : ℤ) - 2) * (2 * E) < 2 * g * V` (equivalently `(g - 2) * ∑ v, deg(v) < 2 * g * V`). -/
theorem simple_planar_girth_sum_deg_lt :
    ∀ {D : Type} [Fintype D] [DecidableEq D] (M : CombMap D),
      Nonempty D → M.IsPlanarMap → M.IsSimpleMap →
      ∀ {g : ℕ}, 3 ≤ g →
      (∀ m : ℕ, 3 ≤ m → m < g → ¬ HasUndirCycleOfLen M.toSimpleGraph m) →
      (g - 2) * ∑ v : M.Vertex, M.vertexDeg v < 2 * g * M.numVertices := by
  suffices h : ∀ (n : ℕ) {D : Type} [Fintype D] [DecidableEq D] (M : CombMap D),
      Fintype.card D = n → Nonempty D → M.IsPlanarMap → M.IsSimpleMap →
      ∀ {g : ℕ}, 3 ≤ g →
      (∀ m : ℕ, 3 ≤ m → m < g → ¬ HasUndirCycleOfLen M.toSimpleGraph m) →
      (g - 2) * ∑ v : M.Vertex, M.vertexDeg v < 2 * g * M.numVertices from
    fun {D} _ _ M => h (Fintype.card D) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ M hn hne hP hS g hg hgirth
    by_cases hconn : M.numComps = 1
    · by_cases hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v
      · have hface : ∀ f : M.Face, g ≤ M.faceDeg f :=
          girth_ge_implies_faceDeg_ge M hS hmin hgirth
        have hch := girth_planar_vertex_charge_le M hconn hP hface
        have hsum_eq : ∑ v : M.Vertex, (((g : ℤ) - 2) * (M.vertexDeg v : ℤ) - 2 * (g : ℤ)) =
            ((g : ℤ) - 2) * (∑ v : M.Vertex, (M.vertexDeg v : ℤ)) - 2 * (g : ℤ) * (M.numVertices : ℤ) := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          unfold CombMap.numVertices numOrbits
          ring
        rw [hsum_eq] at hch
        have hltZ : ((g : ℤ) - 2) * (∑ v : M.Vertex, (M.vertexDeg v : ℤ)) < 2 * (g : ℤ) * (M.numVertices : ℤ) := by
          linarith
        have hcast : (((g - 2) * ∑ v : M.Vertex, M.vertexDeg v : ℕ) : ℤ) =
            ((g : ℤ) - 2) * (∑ v : M.Vertex, (M.vertexDeg v : ℤ)) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ g), Nat.cast_sum]; simp
        have hcast2 : ((2 * g * M.numVertices : ℕ) : ℤ) = 2 * (g : ℤ) * (M.numVertices : ℤ) := by push_cast; ring
        exact_mod_cast (hcast ▸ hcast2 ▸ hltZ)
      · push Not at hmin
        obtain ⟨v, hv⟩ := hmin
        obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
        have hσ0 : M.σ d₀ = d₀ := by
          have hmem1 : d₀ ∈ Finset.univ.filter fun x => orbitOf M.σ x = v :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ d₀, hd₀⟩
          have hmem2 : M.σ d₀ ∈ Finset.univ.filter fun x => orbitOf M.σ x = v :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (orbitOf_apply M.σ d₀).trans hd₀⟩
          exact Finset.card_le_one.mp (by omega : M.vertexDeg v ≤ 1) _ hmem2 _ hmem1
        let M' := M.deleteEdge d₀
        have hE' : M'.numEdges + 1 = M.numEdges := M.deleteEdge_numEdges d₀
        have hdrop := numOrbits_spliceOutPair M.σ (M.α_ne d₀).symm
        have hVdrop : M'.numVertices + 1 ≤ M.numVertices := by
          have hdrop' : (M.numVertices : ℤ) - (M'.numVertices : ℤ) =
              if M.σ d₀ = d₀ ∧ M.σ (M.α d₀) = M.α d₀ then 2
              else if (M.σ d₀ = d₀ ∧ M.σ (M.α d₀) ≠ M.α d₀) ∨
                      (M.σ d₀ ≠ d₀ ∧ M.σ (M.α d₀) = M.α d₀) ∨
                      (M.σ d₀ = M.α d₀ ∧ M.σ (M.α d₀) = d₀) then 1
              else 0 := hdrop
          by_cases hfix1 : M.σ (M.α d₀) = M.α d₀
          · rw [ite_eq_left ⟨hσ0, hfix1⟩] at hdrop'; omega
          · rw [ite_eq_right (fun h => hfix1 h.2), ite_eq_left (Or.inl ⟨hσ0, hfix1⟩)] at hdrop'; omega
        rw [M.sum_vertex_deg_eq_two_edges]
        by_cases hne' : Nonempty {d : D // d ≠ d₀ ∧ d ≠ M.α d₀}
        · have hcard_lt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} < n := by
            have := M.deleteEdge_card d₀; omega
          have hgirth' : ∀ m : ℕ, 3 ≤ m → m < g → ¬ HasUndirCycleOfLen M'.toSimpleGraph m := by
            intro m hm3 hmg ⟨_, φ, hst⟩
            let liftV : M'.Vertex → M.Vertex :=
              Quotient.lift (fun x => M.vertOf x.1) fun x y hxy =>
                (M.deleteEdge_vertOf_eq_iff d₀ x y).mp (orbitOf_eq_iff.mpr hxy)
            have hlift_inj : Function.Injective liftV := fun a b hab => by
              obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ a
              obtain ⟨y, rfl⟩ := orbitOf_surjective M'.σ b
              exact (M.deleteEdge_vertOf_eq_iff d₀ x y).mpr hab
            refine hgirth m hm3 hmg ⟨hm3, ⟨fun i => liftV (φ i), hlift_inj.comp φ.injective⟩, fun i => ?_⟩
            rcases hst i with ⟨hne_v, x, hx1, hx2⟩
            refine ⟨fun h => hne_v (hlift_inj h), x.1, ?_, ?_⟩
            · change M.vertOf x.1 = liftV (φ i); rw [← hx1]; rfl
            · change M.vertOf (M.α x.1) = liftV (φ ⟨(i.1 + 1) % m, _⟩); rw [← hx2]; rfl
          have hih := ih _ hcard_lt M' rfl hne' (M.isPlanarMap_deleteEdge hP d₀)
            (M.isSimpleMap_deleteEdge hS d₀) hg hgirth'
          rw [M'.sum_vertex_deg_eq_two_edges] at hih
          have hmul_le : 2 * g * (M'.numVertices + 1) ≤ 2 * g * M.numVertices :=
            Nat.mul_le_mul_left _ hVdrop
          have hstep_eq : (g - 2) * (2 * M.numEdges) = (g - 2) * (2 * M'.numEdges) + 2 * (g - 2) := by
            rw [← hE']; ring
          have hstep_v : 2 * g * (M'.numVertices + 1) = 2 * g * M'.numVertices + 2 * g := by ring
          omega
        · rw [not_nonempty_iff] at hne'
          have hcard2 : Fintype.card D = 2 := by
            have h0 : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} = 0 := Fintype.card_eq_zero
            have := M.deleteEdge_card d₀; omega
          have hE1 : M.numEdges = 1 := by have := M.two_mul_numEdges_eq_card; omega
          have hV2 : 2 ≤ M.numVertices := by
            have : M.vertOf d₀ ≠ M.vertOf (M.α d₀) := hS.1 d₀
            have hsub : ({M.vertOf d₀, M.vertOf (M.α d₀)} : Finset M.Vertex).card ≤ M.numVertices :=
              Finset.card_le_univ _
            rw [Finset.card_pair this] at hsub; exact hsub
          rw [hE1]
          have hmul : 2 * g * 2 ≤ 2 * g * M.numVertices := Nat.mul_le_mul_left _ hV2
          omega
    · -- Disconnected: sum strictly over nonempty connected components `M.compSub c`.
      obtain ⟨d₀⟩ := hne
      have hpos_c : 1 ≤ M.numComps := Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
      have hVsum : ∑ c : M.Comp, (M.compSub c).numVertices = M.numVertices :=
        M.sum_compSub_numOrbits M.σ (fun c => (M.compSub c).σ) (fun _ _ => rfl) M.compOf_σ
      have hEsum : ∑ c : M.Comp, (M.compSub c).numEdges = M.numEdges :=
        M.sum_compSub_numOrbits M.α (fun c => (M.compSub c).α) (fun _ _ => rfl) M.compOf_α
      rw [M.sum_vertex_deg_eq_two_edges, ← hEsum, ← hVsum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_lt_sum_of_nonempty ⟨M.compOf d₀, Finset.mem_univ _⟩ fun c _ => ?_
      have hother : ∃ c' : M.Comp, c' ≠ c := by
        by_contra hall; push Not at hall
        have hsub : Subsingleton M.Comp := ⟨fun a b => (hall a).trans (hall b).symm⟩
        have : M.numComps ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
        omega
      obtain ⟨c', hc'ne⟩ := hother
      obtain ⟨d', hd'⟩ := M.compOf_surjective c'
      obtain ⟨dc, hdc⟩ := M.compOf_surjective c
      have hlt : Fintype.card {d : D // M.compOf d = c} < n := by
        rw [← hn]
        exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective (b := d')
          fun ⟨x, hx⟩ => hc'ne (hd'.symm.trans ((congrArg M.compOf hx).symm.trans x.2))
      have hgirth_c : ∀ m : ℕ, 3 ≤ m → m < g → ¬ HasUndirCycleOfLen (M.compSub c).toSimpleGraph m := by
        intro m hm3 hmg ⟨_, φ, hst⟩
        let liftV : (M.compSub c).Vertex → M.Vertex :=
          Quotient.lift (fun x => M.vertOf x.1) fun x y hxy =>
            (M.compSub_vertOf_eq_iff c x y).mp (orbitOf_eq_iff.mpr hxy)
        have hlift_inj : Function.Injective liftV := fun a b hab => by
          obtain ⟨x, rfl⟩ := orbitOf_surjective (M.compSub c).σ a
          obtain ⟨y, rfl⟩ := orbitOf_surjective (M.compSub c).σ b
          exact (M.compSub_vertOf_eq_iff c x y).mpr hab
        refine hgirth m hm3 hmg ⟨hm3, ⟨fun i => liftV (φ i), hlift_inj.comp φ.injective⟩, fun i => ?_⟩
        rcases hst i with ⟨hne_v, x, hx1, hx2⟩
        refine ⟨fun h => hne_v (hlift_inj h), x.1, ?_, ?_⟩
        · change M.vertOf x.1 = liftV (φ i); rw [← hx1]; rfl
        · change M.vertOf (M.α x.1) = liftV (φ ⟨(i.1 + 1) % m, _⟩); rw [← hx2]; rfl
      have hih := ih _ hlt (M.compSub c) rfl ⟨⟨dc, hdc⟩⟩ (M.isPlanarMap_compSub hP c)
        (M.isSimpleMap_compSub hS c) hg hgirth_c
      rw [(M.compSub c).sum_vertex_deg_eq_two_edges] at hih
      simpa [mul_assoc] using hih

/-- **Girth-`g` Planar Maximum-Average-Degree (MAD) Bound:**
In any simple planar combinatorial map `M` with no simple undirected cycle of length `< g` (`3 ≤ g`),
EVERY nonempty vertex subset `S : Finset M.Vertex` satisfies
`(g - 2) * ∑ v : S, deg_{M[S]}(v) < 2 * g * S.card`. -/
theorem simple_planar_girth_mad_bound {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {g : ℕ} (hg : 3 ≤ g)
    (hgirth : ∀ m : ℕ, 3 ≤ m → m < g → ¬ HasUndirCycleOfLen M.toSimpleGraph m)
    (S : Finset M.Vertex) (hSne : S.Nonempty) :
    (g - 2) * ∑ v : S, undirDeg (inducedSubgraph M.toSimpleGraph S) v < 2 * g * S.card := by
  let Del : Finset D := Finset.univ.filter fun d => ¬ (M.vertOf d ∈ S ∧ M.vertOf (M.α d) ∈ S)
  have hDel_α : ∀ d ∈ Del, M.α d ∈ Del := fun d hd => by
    simp only [Del, Finset.mem_filter, Finset.mem_univ, true_and, M.α_invol] at hd ⊢
    tauto
  obtain ⟨M', hP', hV', hα'⟩ := CombMap.deleteEdgeSet_planar_submap Del.card M Del rfl hDel_α hP
  have hS' : M'.IsSimpleMap := by
    refine ⟨fun x h => hS.1 x.1 (by rw [← hα' x]; exact (hV' x (M'.α x)).mp h), fun x y h1 h2 => Subtype.ext ?_⟩
    have hαx : (M'.α x).1 = M.α x.1 := hα' x
    have hαy : (M'.α y).1 = M.α y.1 := hα' y
    exact hS.2 x.1 y.1 ((hV' x y).mp h1) (by rw [← hαx, ← hαy]; exact (hV' (M'.α x) (M'.α y)).mp h2)
  let emb : M'.Vertex → S := fun w =>
    let x := (orbitOf_surjective M'.σ w).choose
    ⟨M.vertOf x.1, by
      by_contra hnot
      exact x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hnot h.1⟩)⟩
  have hemb_mk : ∀ x : {d : D // d ∉ Del}, (emb (M'.vertOf x)).1 = M.vertOf x.1 := fun x => by
    dsimp only [emb]
    exact (hV' _ x).mp (orbitOf_surjective M'.σ (M'.vertOf x)).choose_spec
  have hemb_inj : Function.Injective emb := fun w₁ w₂ hEq => by
    obtain ⟨x₁, rfl⟩ := orbitOf_surjective M'.σ w₁
    obtain ⟨x₂, rfl⟩ := orbitOf_surjective M'.σ w₂
    have hv : M.vertOf x₁.1 = M.vertOf x₂.1 := by
      have hsub : (emb (M'.vertOf x₁)).1 = (emb (M'.vertOf x₂)).1 := congrArg Subtype.val hEq
      rwa [hemb_mk x₁, hemb_mk x₂] at hsub
    exact (hV' x₁ x₂).mpr hv
  have hemb_adj : ∀ w₁ w₂ : M'.Vertex,
      M'.toSimpleGraph.Adj w₁ w₂ ↔ (inducedSubgraph M.toSimpleGraph S).Adj (emb w₁) (emb w₂) := by
    intro w₁ w₂
    rw [M'.toSimpleGraph_adj_iff_of_simple hS']
    change (∃ x, M'.vertOf x = w₁ ∧ M'.vertOf (M'.α x) = w₂) ↔ M.toSimpleGraph.Adj (emb w₁).1 (emb w₂).1
    rw [M.toSimpleGraph_adj_iff_of_simple hS]
    constructor
    · rintro ⟨x, rfl, rfl⟩
      exact ⟨x.1, (hemb_mk x).symm, (by rw [← hα' x]; exact (hemb_mk (M'.α x)).symm)⟩
    · rintro ⟨d, h1, h2⟩
      have hd_not : d ∉ Del := fun hmem => by
        exact (Finset.mem_filter.mp hmem).2 ⟨h1 ▸ (emb w₁).2, h2 ▸ (emb w₂).2⟩
      refine ⟨⟨d, hd_not⟩, hemb_inj (Subtype.ext ((hemb_mk ⟨d, hd_not⟩).trans h1)),
        hemb_inj (Subtype.ext ((hemb_mk (M'.α ⟨d, hd_not⟩)).trans (by rw [hα' ⟨d, hd_not⟩]; exact h2)))⟩
  have hsum_eq : ∑ v : S, undirDeg (inducedSubgraph M.toSimpleGraph S) v = ∑ w : M'.Vertex, M'.vertexDeg w := by
    have hsplit : ∑ v : S, undirDeg (inducedSubgraph M.toSimpleGraph S) v =
        ∑ v ∈ (Finset.univ : Finset M'.Vertex).image emb, undirDeg (inducedSubgraph M.toSimpleGraph S) v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv_not => ?_
      unfold undirDeg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hadj
      obtain ⟨d, hdv, hdu⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hadj
      have hd_not : d ∉ Del := fun hmem => (Finset.mem_filter.mp hmem).2 ⟨hdv ▸ v.2, hdu ▸ u.2⟩
      exact hv_not (Finset.mem_image.mpr ⟨M'.vertOf ⟨d, hd_not⟩, Finset.mem_univ _,
        Subtype.ext ((hemb_mk ⟨d, hd_not⟩).trans hdv)⟩)
    rw [hsplit, Finset.sum_image (fun a _ b _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [vertexDeg_eq_undirDeg M' hS' w]
    unfold undirDeg
    symm
    refine Finset.card_bij (fun y _ => emb y)
      (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hemb_adj w y).mp (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ _ _ h => hemb_inj h)
      (fun u hu => ?_)
    have hadj : M.toSimpleGraph.Adj (emb w).1 u.1 := (Finset.mem_filter.mp hu).2
    obtain ⟨d, hdw, hdu⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hadj
    have hd_not : d ∉ Del := fun hmem => (Finset.mem_filter.mp hmem).2 ⟨hdw ▸ (emb w).2, hdu ▸ u.2⟩
    let y : M'.Vertex := M'.vertOf (M'.α ⟨d, hd_not⟩)
    have hy_emb : emb y = u := Subtype.ext ((hemb_mk (M'.α ⟨d, hd_not⟩)).trans (by rw [hα' ⟨d, hd_not⟩]; exact hdu))
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hemb_adj w y).mpr (hy_emb ▸ hadj)⟩, hy_emb⟩
  rw [hsum_eq]
  by_cases hne' : Nonempty {d : D // d ∉ Del}
  · have hgirth' : ∀ m : ℕ, 3 ≤ m → m < g → ¬ HasUndirCycleOfLen M'.toSimpleGraph m := by
      intro m hm3 hmg ⟨_, φ, hst⟩
      exact hgirth m hm3 hmg ⟨hm3, ⟨fun i => (emb (φ i)).1, Subtype.val_injective.comp (hemb_inj.comp φ.injective)⟩,
        fun i => (hemb_adj _ _).mp (hst i)⟩
    have hlt := simple_planar_girth_sum_deg_lt M' hne' hP' hS' hg hgirth'
    have hV_le : M'.numVertices ≤ S.card := by
      have h1 : Fintype.card M'.Vertex ≤ Fintype.card S := Fintype.card_le_of_injective emb hemb_inj
      rwa [Fintype.card_coe] at h1
    have hmul : 2 * g * M'.numVertices ≤ 2 * g * S.card := Nat.mul_le_mul_left _ hV_le
    omega
  · rw [not_nonempty_iff] at hne'
    have hsum0 : ∑ w : M'.Vertex, M'.vertexDeg w = 0 := by
      rw [M'.sum_vertex_deg_eq_two_edges]
      have h0 : Fintype.card {d : D // d ∉ Del} = 0 := Fintype.card_eq_zero
      have := M'.two_mul_numEdges_eq_card; omega
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    rw [hsum0, mul_zero]
    positivity

/-- **Planar Girth-`8` Acyclic `3`-Coloring Theorem:**
Every finite simple planar combinatorial map `M` with girth `≥ 8` (no simple cycle of length `< 8`)
is acyclically `3`-colorable! -/
theorem planar_girth8_hasAcyclicThreeColoring {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hgirth8 : ∀ m : ℕ, 3 ≤ m → m < 8 → ¬ HasUndirCycleOfLen M.toSimpleGraph m) :
    HasAcyclicColoring M.toSimpleGraph 3 := by
  refine mad_lt_eight_thirds_hasAcyclicThreeColoring fun S hSne => ?_
  have hb := simple_planar_girth_mad_bound M hP hS (g := 8) (by omega) hgirth8 S hSne
  omega

/-- **Planar Girth-`6` Acyclic `4`-Coloring Theorem:**
Every finite simple planar combinatorial map `M` with girth `≥ 6` (no simple cycle of length `< 6`)
is acyclically `4`-colorable (hence every orientation admits an integral directed acyclic
`2`-coloring)! -/
theorem planar_girth6_hasAcyclicFourColoring {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hgirth6 : ∀ m : ℕ, 3 ≤ m → m < 6 → ¬ HasUndirCycleOfLen M.toSimpleGraph m) :
    HasAcyclicColoring M.toSimpleGraph 4 := by
  refine mad_lt_three_hasAcyclicFourColoring fun S hSne => ?_
  have hb := simple_planar_girth_mad_bound M hP hS (g := 6) (by omega) hgirth6 S hSne
  omega

end SparseAndHighGirth

/-! ## Section 4: Planar Triangulation Completion (`addFaceChord`) & All-`k` Reducibility Engine -/

section PlanarTriangulation

/-- A graph `G` has no `K₁`-separator (no cut-vertex) if no single vertex `v` separates `V` into
two nonempty sides `A \ {v}` and `B \ {v}` with no crossing edges. -/
def NoCutVertex {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ (v : V) (A B : Finset V),
    A ∪ B = Finset.univ → A ∩ B = {v} →
    (A \ {v}).Nonempty → (B \ {v}).Nonempty →
    ∃ a ∈ A \ {v}, ∃ b ∈ B \ {v}, G.Adj a b

/-- Adding edges preserves `NoCutVertex`. -/
lemma NoCutVertex.of_inj_hom {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (hmap : ∀ u v : V, G.Adj u v → H.Adj (e u) (e v)) (hG : NoCutVertex G) : NoCutVertex H := by
  intro w A B hunion hinter hAne hBne
  let v := e.symm w
  let A' : Finset V := A.image e.symm
  let B' : Finset V := B.image e.symm
  have hun' : A' ∪ B' = Finset.univ := by
    ext x; simp only [A', B', Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    have hx : e x ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hx with h | h
    · exact Or.inl ⟨e x, h, e.symm_apply_apply x⟩
    · exact Or.inr ⟨e x, h, e.symm_apply_apply x⟩
  have hint' : A' ∩ B' = {v} := by
    ext x
    simp only [A', B', Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩
      have hab : a = b := e.symm.injective (hax.trans hbx.symm)
      have ha_int : a ∈ A ∩ B := Finset.mem_inter.mpr ⟨ha, hab ▸ hb⟩
      rw [hinter, Finset.mem_singleton] at ha_int
      rw [← hax, ha_int]
    · rintro rfl
      have hw : w ∈ A ∩ B := by rw [hinter]; exact Finset.mem_singleton_self w
      exact ⟨⟨w, (Finset.mem_inter.mp hw).1, rfl⟩, ⟨w, (Finset.mem_inter.mp hw).2, rfl⟩⟩
  have hAne' : (A' \ {v}).Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    rcases Finset.mem_sdiff.mp ha with ⟨haA, haw⟩
    rw [Finset.mem_singleton] at haw
    exact ⟨e.symm a, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ haA, by
      rw [Finset.mem_singleton]; exact fun h => haw (e.symm.injective h)⟩⟩
  have hBne' : (B' \ {v}).Nonempty := by
    obtain ⟨b, hb⟩ := hBne
    rcases Finset.mem_sdiff.mp hb with ⟨hbB, hbw⟩
    rw [Finset.mem_singleton] at hbw
    exact ⟨e.symm b, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hbB, by
      rw [Finset.mem_singleton]; exact fun h => hbw (e.symm.injective h)⟩⟩
  obtain ⟨a', ha', b', hb', hadj⟩ := hG v A' B' hun' hint' hAne' hBne'
  rcases Finset.mem_sdiff.mp ha' with ⟨ha'A, ha'v⟩
  rcases Finset.mem_image.mp ha'A with ⟨a, haA, rfl⟩
  rcases Finset.mem_sdiff.mp hb' with ⟨hb'B, hb'v⟩
  rcases Finset.mem_image.mp hb'B with ⟨b, hbB, rfl⟩
  rw [Finset.mem_singleton] at ha'v hb'v
  refine ⟨a, Finset.mem_sdiff.mpr ⟨haA, by rw [Finset.mem_singleton]; exact fun h => ha'v (congrArg e.symm h)⟩,
    b, Finset.mem_sdiff.mpr ⟨hbB, by rw [Finset.mem_singleton]; exact fun h => hb'v (congrArg e.symm h)⟩, ?_⟩
  simpa using hmap (e.symm a) (e.symm b) hadj

/-- **Combinatorial-Map Facial Chord Insertion (`addFaceChord`):**
Inserts a new edge `{Sum.inr false, Sum.inr true}` inside the shared face of two distinct darts
`d₁ ≠ d₂`, placing `Sum.inr false` immediately after `d₁` and `Sum.inr true` immediately after `d₂`
in the vertex rotation `σ`. -/
def addFaceChord {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₁ d₂ : D) (hne : d₁ ≠ d₂) : CombMap (D ⊕ Bool) where
  α :=
    { toFun := fun x => match x with | Sum.inl d => Sum.inl (M.α d) | Sum.inr b => Sum.inr (!b)
      invFun := fun x => match x with | Sum.inl d => Sum.inl (M.α d) | Sum.inr b => Sum.inr (!b)
      left_inv := fun x => by cases x with | inl d => simp [M.α_invol] | inr b => cases b <;> rfl
      right_inv := fun x => by cases x with | inl d => simp [M.α_invol] | inr b => cases b <;> rfl }
  σ :=
    { toFun := fun x => match x with
        | Sum.inl d => if d = d₁ then Sum.inr false else if d = d₂ then Sum.inr true else Sum.inl (M.σ d)
        | Sum.inr false => Sum.inl (M.σ d₁)
        | Sum.inr true => Sum.inl (M.σ d₂)
      invFun := fun x => match x with
        | Sum.inl d => if d = M.σ d₁ then Sum.inr false else if d = M.σ d₂ then Sum.inr true else Sum.inl (M.σ⁻¹ d)
        | Sum.inr false => Sum.inl d₁
        | Sum.inr true => Sum.inl d₂
      left_inv := fun x => by
        cases x with
        | inl d =>
          dsimp only
          by_cases h1 : d = d₁
          · subst h1; simp
          · by_cases h2 : d = d₂
            · subst h2; simp [h1]
            · simp only [h1, h2, ↓reduceIte]
              have hs1 : M.σ d ≠ M.σ d₁ := fun h => h1 (M.σ.injective h)
              have hs2 : M.σ d ≠ M.σ d₂ := fun h => h2 (M.σ.injective h)
              simp [hs1, hs2]
        | inr b =>
          cases b with
          | false => simp
          | true =>
            have hs : M.σ d₂ ≠ M.σ d₁ := fun h => hne (M.σ.injective h).symm
            simp [hs]
      right_inv := fun x => by
        cases x with
        | inl d =>
          dsimp only
          by_cases h1 : d = M.σ d₁
          · subst h1; simp
          · by_cases h2 : d = M.σ d₂
            · subst h2; simp [h1]
            · simp only [h1, h2, ↓reduceIte]
              have hs1 : M.σ⁻¹ d ≠ d₁ := fun h => h1 ((M.σ.apply_symm_apply d).symm.trans (congrArg M.σ h))
              have hs2 : M.σ⁻¹ d ≠ d₂ := fun h => h2 ((M.σ.apply_symm_apply d).symm.trans (congrArg M.σ h))
              change (if M.σ⁻¹ d = d₁ then Sum.inr false else if M.σ⁻¹ d = d₂ then Sum.inr true else Sum.inl (M.σ (M.σ⁻¹ d))) = Sum.inl d
              rw [ite_eq_right hs1, ite_eq_right hs2]
              exact congrArg Sum.inl (M.σ.apply_symm_apply d)
        | inr b =>
          cases b with
          | false => simp
          | true => simp [hne.symm] }
  α_invol x := by cases x with | inl d => simp [M.α_invol] | inr b => cases b <;> rfl
  α_ne x := by
    cases x with
    | inl d => intro h; exact M.α_ne d (Sum.inl.inj h)
    | inr b => cases b <;> simp

private lemma addFaceChord_σ_inl {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₁ d₂ : D) (hne : d₁ ≠ d₂) (d : D) :
    (addFaceChord M d₁ d₂ hne).σ (Sum.inl d) =
      if d = d₁ then Sum.inr false else if d = d₂ then Sum.inr true else Sum.inl (M.σ d) := rfl

private lemma addFaceChord_σ_inv_inl {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₁ d₂ : D) (hne : d₁ ≠ d₂) (d : D) :
    (addFaceChord M d₁ d₂ hne).σ⁻¹ (Sum.inl d) =
      if d = M.σ d₁ then Sum.inr false else if d = M.σ d₂ then Sum.inr true else Sum.inl (M.σ⁻¹ d) := rfl

private lemma addFaceChord_φ_inr_false {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₁ d₂ : D) (hne : d₁ ≠ d₂) :
    (addFaceChord M d₁ d₂ hne).φ (Sum.inr false) = Sum.inl d₂ := rfl

private lemma addFaceChord_φ_inr_true {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₁ d₂ : D) (hne : d₁ ≠ d₂) :
    (addFaceChord M d₁ d₂ hne).φ (Sum.inr true) = Sum.inl d₁ := rfl

private lemma addFaceChord_φ_inl {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₁ d₂ : D) (hne : d₁ ≠ d₂) (d : D) :
    (addFaceChord M d₁ d₂ hne).φ (Sum.inl d) =
      if M.α d = M.σ d₁ then Sum.inr false
      else if M.α d = M.σ d₂ then Sum.inr true
      else Sum.inl (M.φ d) := rfl

/-- Deleting the inserted chord `{Sum.inr false, Sum.inr true}` from `addFaceChord M d₁ d₂ hne`
recovers `combMapTransport M` literally! -/
theorem addFaceChord_deleteEdge_eq_transport {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₁ d₂ : D) (hne : d₁ ≠ d₂) :
    let M' := addFaceChord M d₁ d₂ hne
    let e : D ≃ {x : D ⊕ Bool // x ≠ Sum.inr false ∧ x ≠ M'.α (Sum.inr false)} :=
      { toFun := fun d => ⟨Sum.inl d, by simp, by simp [M', addFaceChord]⟩
        invFun := fun x => match hx : x.1 with
          | Sum.inl d => d
          | Sum.inr false => absurd hx x.2.1
          | Sum.inr true => absurd hx x.2.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨x, h1, h2⟩ => by
          cases x with
          | inl d => rfl
          | inr b => cases b; exact absurd rfl h1; exact absurd rfl h2 }
    M'.deleteEdge (Sum.inr false) = combMapTransport M e := by
  intro M' e
  have hα_eq : (M'.deleteEdge (Sum.inr false)).α = (combMapTransport M e).α := by
    ext x
    rcases x with ⟨x, h1, h2⟩
    cases x with
    | inl d => rfl
    | inr b => cases b; exact absurd rfl h1; exact absurd rfl h2
  have hσ_eq : (M'.deleteEdge (Sum.inr false)).σ = (combMapTransport M e).σ := by
    ext x
    rcases x with ⟨x, h1, h2⟩
    cases x with
    | inl d =>
      change (spliceOutPair M'.σ (M'.α_ne (Sum.inr false)).symm ⟨Sum.inl d, h1, h2⟩).1 = Sum.inl (M.σ d)
      rw [spliceOutPair_apply_val]
      change (if M'.σ (Sum.inl d) = Sum.inr false then
          if M'.σ (Sum.inr false) = Sum.inr true then M'.σ (Sum.inr true) else M'.σ (Sum.inr false)
        else if M'.σ (Sum.inl d) = Sum.inr true then
          if M'.σ (Sum.inr true) = Sum.inr false then M'.σ (Sum.inr false) else M'.σ (Sum.inr true)
        else M'.σ (Sum.inl d)) = Sum.inl (M.σ d)
      rw [addFaceChord_σ_inl]
      by_cases hd1 : d = d₁
      · subst hd1; simp [M', addFaceChord]
      · by_cases hd2 : d = d₂
        · subst hd2; simp [hd1, M', addFaceChord]
        · simp [hd1, hd2]
    | inr b => cases b; exact absurd rfl h1; exact absurd rfl h2
  cases hdel : M'.deleteEdge (Sum.inr false)
  cases htr : combMapTransport M e
  rw [hdel, htr] at hα_eq hσ_eq
  dsimp only at hα_eq hσ_eq
  subst hα_eq hσ_eq
  rfl

/-- **Complete Invariant & Planarity Package for `addFaceChord`:**
Inserting a chord between two distinct darts `d₁ ≠ d₂` on the same face (`M.faceOf d₁ = M.faceOf d₂`)
preserves `V`, `C`, and `IsPlanarMap`, increases `E` and `F` by `1` each, induces a canonical
vertex bijection `ι : M.Vertex ≃ M'.Vertex` preserving all edges of `M` plus `{vertOf d₁, vertOf d₂}`,
and preserves `IsSimpleMap` whenever `vertOf d₁` and `vertOf d₂` are distinct and nonadjacent. -/
theorem addFaceChord_props {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₁ d₂ : D) (hne : d₁ ≠ d₂) (hface : M.faceOf d₁ = M.faceOf d₂) :
    let M' := addFaceChord M d₁ d₂ hne
    M'.numVertices = M.numVertices ∧
    M'.numEdges = M.numEdges + 1 ∧
    M'.numFaces = M.numFaces + 1 ∧
    M'.numComps = M.numComps ∧
    (M.IsPlanarMap → M'.IsPlanarMap) ∧
    (∀ x y : D, M'.vertOf (Sum.inl x) = M'.vertOf (Sum.inl y) ↔ M.vertOf x = M.vertOf y) ∧
    M'.vertOf (Sum.inr false) = M'.vertOf (Sum.inl d₁) ∧
    M'.vertOf (Sum.inr true) = M'.vertOf (Sum.inl d₂) ∧
    (M.IsSimpleMap → M.vertOf d₁ ≠ M.vertOf d₂ →
      ¬ M.toSimpleGraph.Adj (M.vertOf d₁) (M.vertOf d₂) → M'.IsSimpleMap) := by
  intro M'
  let e : D ≃ {x : D ⊕ Bool // x ≠ Sum.inr false ∧ x ≠ M'.α (Sum.inr false)} :=
    { toFun := fun d => ⟨Sum.inl d, by simp, by simp [M', addFaceChord]⟩
      invFun := fun x => match hx : x.1 with
        | Sum.inl d => d
        | Sum.inr false => absurd hx x.2.1
        | Sum.inr true => absurd hx x.2.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨x, h1, h2⟩ => by
        cases x with
        | inl d => rfl
        | inr b => cases b; exact absurd rfl h1; exact absurd rfl h2 }
  have hdel_eq : M'.deleteEdge (Sum.inr false) = combMapTransport M e :=
    addFaceChord_deleteEdge_eq_transport M d₁ d₂ hne
  have htr := combMapTransport_props M e
  -- 1. `V' = V`.
  have hV : M'.numVertices = M.numVertices := by
    have hdrop := numOrbits_spliceOutPair M'.σ (M'.α_ne (Sum.inr false)).symm
    change (M'.numVertices : ℤ) - ((M'.deleteEdge (Sum.inr false)).numVertices : ℤ) =
      if M'.σ (Sum.inr false) = Sum.inr false ∧ M'.σ (Sum.inr true) = Sum.inr true then 2
      else if (M'.σ (Sum.inr false) = Sum.inr false ∧ M'.σ (Sum.inr true) ≠ Sum.inr true) ∨
              (M'.σ (Sum.inr false) ≠ Sum.inr false ∧ M'.σ (Sum.inr true) = Sum.inr true) ∨
              (M'.σ (Sum.inr false) = Sum.inr true ∧ M'.σ (Sum.inr true) = Sum.inr false) then 1
      else 0 at hdrop
    have h1 : M'.σ (Sum.inr false) = Sum.inl (M.σ d₁) := rfl
    have h2 : M'.σ (Sum.inr true) = Sum.inl (M.σ d₂) := rfl
    rw [h1, h2, hdel_eq, htr.1] at hdrop
    simp at hdrop
    omega
  -- 2. `E' = E + 1`.
  have hE : M'.numEdges = M.numEdges + 1 := by
    have h := M'.deleteEdge_numEdges (Sum.inr false)
    rw [hdel_eq, htr.2.1] at h
    omega
  -- 3. `¬ M'.φ.SameCycle (Sum.inr false) (Sum.inr true)`, hence `F' = F + 1`.
  have hnot_sc : ¬ M'.φ.SameCycle (Sum.inr false) (Sum.inr true) := by
    have horb := orbit_pow_bijection M.φ d₁
    let L := orbitSize M.φ (orbitOf M.φ d₁)
    obtain ⟨k, hk⟩ := (horb.2.2 d₂).mp hface.symm
    have hk_pos : 0 < k.1 := by
      by_contra h0
      have hk0 : k.1 = 0 := by omega
      rw [hk0] at hk
      exact hne (by simpa using hk)
    let S : Set (D ⊕ Bool) := {z | z = Sum.inr true ∨ ∃ j : ℕ, j < k.1 ∧ z = Sum.inl ((M.φ ^ j) d₁)}
    have hS_closed : ∀ z ∈ S, M'.φ z ∈ S := by
      intro z hz
      rcases hz with rfl | ⟨j, hjk, rfl⟩
      · right; exact ⟨0, hk_pos, by rw [addFaceChord_φ_inr_true]; simp⟩
      · rw [addFaceChord_φ_inl]
        have hnot1 : M.α ((M.φ ^ j) d₁) ≠ M.σ d₁ := by
          intro hEq
          have hφ1 : M.φ ((M.φ ^ j) d₁) = d₁ := by
            rw [CombMap.φ_apply, hEq]; simp
          have hpow : (M.φ ^ (j + 1)) d₁ = (M.φ ^ 0) d₁ := by
            rw [pow_succ', Equiv.Perm.mul_apply, hφ1]; simp
          have hltL : j + 1 < L := lt_of_le_of_lt (Nat.succ_le_of_lt hjk) k.2
          have h0 : (⟨j + 1, hltL⟩ : Fin L) = ⟨0, by omega⟩ := horb.1 hpow
          exact absurd (congrArg Fin.val h0) (by simp)
        by_cases hj1 : j + 1 = k.1
        · have h2 : M.α ((M.φ ^ j) d₁) = M.σ d₂ := by
            have hφ2 : M.φ ((M.φ ^ j) d₁) = d₂ := by
              rw [← Equiv.Perm.mul_apply, ← pow_succ', hj1, hk]
            have := congrArg M.σ hφ2
            simpa [CombMap.φ_apply] using this
          rw [ite_eq_right hnot1, ite_eq_left h2]
          exact Or.inl rfl
        · have hnot2 : M.α ((M.φ ^ j) d₁) ≠ M.σ d₂ := by
            intro hEq
            have hφ2 : M.φ ((M.φ ^ j) d₁) = d₂ := by rw [CombMap.φ_apply, hEq]; simp
            have hpow : (M.φ ^ (j + 1)) d₁ = (M.φ ^ k.1) d₁ := by
              rw [pow_succ', Equiv.Perm.mul_apply, hφ2, hk]
            have hltL : j + 1 < L := lt_of_le_of_lt (Nat.succ_le_of_lt hjk) k.2
            have heq := horb.1 (a₁ := ⟨j + 1, hltL⟩) (a₂ := k) hpow
            exact hj1 (congrArg Fin.val heq)
          simp only [hnot1, hnot2, ↓reduceIte]
          right
          refine ⟨j + 1, by omega, ?_⟩
          rw [pow_succ', Equiv.Perm.mul_apply]
    intro hsc
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M'.φ (Sum.inr true) (Sum.inr false)).mp hsc.symm
    have hpowS : ∀ t : ℕ, (M'.φ ^ t) (Sum.inr true) ∈ S := fun t => by
      induction t with
      | zero => exact Or.inl rfl
      | succ t iht => rw [pow_succ', Equiv.Perm.mul_apply]; exact hS_closed _ iht
    have hmem := hpowS n
    rw [hn] at hmem
    rcases hmem with h | ⟨_, _, h⟩ <;> simp at h
  have hF : M'.numFaces = M.numFaces + 1 := by
    let ψ := M'.φ * Equiv.swap (Sum.inr false) (M'.α (Sum.inr false))
    have hψ0 : ψ (Sum.inr false) = Sum.inl d₁ := by
      change M'.φ (Equiv.swap (Sum.inr false) (Sum.inr true) (Sum.inr false)) = Sum.inl d₁
      rw [Equiv.swap_apply_left]; rfl
    have hψ1 : ψ (M'.α (Sum.inr false)) = Sum.inl d₂ := by
      change M'.φ (Equiv.swap (Sum.inr false) (Sum.inr true) (Sum.inr true)) = Sum.inl d₂
      rw [Equiv.swap_apply_right]; rfl
    have hswap := numOrbits_mul_swap M'.φ (M'.α_ne (Sum.inr false)).symm
    have hsplice := numOrbits_spliceOutPair ψ (M'.α_ne (Sum.inr false)).symm
    have hFdel : (M'.deleteEdge (Sum.inr false)).numFaces = numOrbits (spliceOutPair ψ (M'.α_ne (Sum.inr false)).symm) := by
      unfold CombMap.numFaces; rw [M'.deleteEdge_φ (Sum.inr false)]
    rw [hdel_eq, htr.2.2.1] at hFdel
    have hnot_sc' : ¬ M'.φ.SameCycle (Sum.inr false) (M'.α (Sum.inr false)) := hnot_sc
    simp only [hnot_sc', ite_false] at hswap
    rw [← hFdel] at hsplice
    have hα_false : M'.α (Sum.inr false) = Sum.inr true := rfl
    rw [hψ0, hψ1, hα_false] at hsplice
    simp at hsplice
    change (numOrbits ψ : ℤ) = (M'.numFaces : ℤ) + -1 at hswap
    omega
  -- 4. `C' = C`.
  have hcomp_d12 : M.compOf d₁ = M.compOf d₂ :=
    M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_φ (orbitOf_eq_iff.mp hface))
  have hC : M'.numComps = M.numComps := by
    have hrel_inl : ∀ x y : D, M.compRel x y → M'.compRel (Sum.inl x) (Sum.inl y) := by
      intro x y hxy
      induction hxy with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · by_cases h1 : u = d₁
          · subst h1
            have h1s : M'.σ (Sum.inl u) = Sum.inr false := by rw [addFaceChord_σ_inl]; simp
            have h2s : M'.σ (Sum.inr false) = Sum.inl (M.σ u) := rfl
            exact Relation.EqvGen.trans _ _ _ (h1s ▸ M'.compRel_σ (Sum.inl u))
              (h2s ▸ M'.compRel_σ (Sum.inr false))
          · by_cases h2 : u = d₂
            · subst h2
              have h1s : M'.σ (Sum.inl u) = Sum.inr true := by rw [addFaceChord_σ_inl]; simp [h1]
              have h2s : M'.σ (Sum.inr true) = Sum.inl (M.σ u) := rfl
              exact Relation.EqvGen.trans _ _ _ (h1s ▸ M'.compRel_σ (Sum.inl u))
                (h2s ▸ M'.compRel_σ (Sum.inr true))
            · have hstep : M'.σ (Sum.inl u) = Sum.inl (M.σ u) := by
                rw [addFaceChord_σ_inl]; simp [h1, h2]
              rw [← hstep]; exact M'.compRel_σ (Sum.inl u)
        · exact M'.compRel_α (Sum.inl u)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    let proj : D ⊕ Bool → M.Comp := fun z => match z with
      | Sum.inl d => M.compOf d
      | Sum.inr false => M.compOf d₁
      | Sum.inr true => M.compOf d₂
    have hproj_rel : ∀ x y : D ⊕ Bool, M'.compRel x y → proj x = proj y := by
      intro x y hxy
      induction hxy with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · cases u with
          | inl d =>
            rw [addFaceChord_σ_inl]
            by_cases h1 : d = d₁
            · subst h1; simp [proj]
            · by_cases h2 : d = d₂
              · subst h2; simp [h1, proj]
              · simp [h1, h2, proj, M.compOf_σ]
          | inr b =>
            cases b <;> simp [proj, M', addFaceChord, M.compOf_σ]
        · cases u with
          | inl d => simp [proj, M', addFaceChord, M.compOf_α]
          | inr b => cases b; exact hcomp_d12; exact hcomp_d12.symm
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    refine Fintype.card_congr
      { toFun := Quotient.lift proj hproj_rel
        invFun := Quotient.lift (fun d => M'.compOf (Sum.inl d)) fun x y h =>
          M'.compOf_eq_iff.mpr (hrel_inl x y h)
        left_inv := fun c => by
          obtain ⟨z, rfl⟩ := M'.compOf_surjective c
          cases z with
          | inl d => rfl
          | inr b =>
            cases b with
            | false =>
              change M'.compOf (Sum.inl d₁) = M'.compOf (Sum.inr false)
              exact M'.compOf_eq_iff.mpr (by simpa [M', addFaceChord] using M'.compRel_σ (Sum.inl d₁))
            | true =>
              change M'.compOf (Sum.inl d₂) = M'.compOf (Sum.inr true)
              exact M'.compOf_eq_iff.mpr (by
                have hstep : M'.σ (Sum.inl d₂) = Sum.inr true := by
                  rw [addFaceChord_σ_inl]; simp [hne.symm]
                rw [← hstep]; exact M'.compRel_σ (Sum.inl d₂))
        right_inv := fun c => by obtain ⟨d, rfl⟩ := M.compOf_surjective c; rfl }
  -- 5. Planarity preservation.
  have hP_imp : M.IsPlanarMap → M'.IsPlanarMap := fun hP => by
    unfold CombMap.IsPlanarMap CombMap.eulerChar at hP ⊢
    omega
  -- 6. Exact `vertOf` correspondence on `Sum.inl`.
  have hV_inl : ∀ x y : D, M'.vertOf (Sum.inl x) = M'.vertOf (Sum.inl y) ↔ M.vertOf x = M.vertOf y := by
    intro x y
    have hdelV : (M'.deleteEdge (Sum.inr false)).vertOf (e x) = (M'.deleteEdge (Sum.inr false)).vertOf (e y) ↔
        M'.vertOf (Sum.inl x) = M'.vertOf (Sum.inl y) := M'.deleteEdge_vertOf_eq_iff (Sum.inr false) (e x) (e y)
    rw [← hdelV]
    have h1 : (M'.deleteEdge (Sum.inr false)).vertOf (e x) = (M'.deleteEdge (Sum.inr false)).vertOf (e y) ↔
        (combMapTransport M e).vertOf (e x) = (combMapTransport M e).vertOf (e y) := by
      rw [hdel_eq]
    rw [h1]
    simp only [CombMap.vertOf, orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
    have hpow : ∀ (n : ℕ) (z : D), ((combMapTransport M e).σ ^ n) (e z) = e ((M.σ ^ n) z) := fun n z => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; simp [combMapTransport]
    constructor <;> rintro ⟨n, hn⟩
    · exact ⟨n, e.injective ((hpow n x).symm.trans hn)⟩
    · exact ⟨n, (hpow n x).trans (congrArg e hn)⟩
  -- 7. Endpoints of the new chord.
  have hV_false : M'.vertOf (Sum.inr false) = M'.vertOf (Sum.inl d₁) := by
    have hstep : M'.σ (Sum.inl d₁) = Sum.inr false := by rw [addFaceChord_σ_inl]; simp
    rw [← hstep]; exact M'.vertOf_σ (Sum.inl d₁)
  have hV_true : M'.vertOf (Sum.inr true) = M'.vertOf (Sum.inl d₂) := by
    have hstep : M'.σ (Sum.inl d₂) = Sum.inr true := by rw [addFaceChord_σ_inl]; simp [hne.symm]
    rw [← hstep]; exact M'.vertOf_σ (Sum.inl d₂)
  -- 8. Simplicity preservation when `vertOf d₁ ≠ vertOf d₂` and nonadjacent.
  have hS_imp : M.IsSimpleMap → M.vertOf d₁ ≠ M.vertOf d₂ →
      ¬ M.toSimpleGraph.Adj (M.vertOf d₁) (M.vertOf d₂) → M'.IsSimpleMap := by
    intro hS hneV hnoAdj
    refine ⟨?_, ?_⟩
    · intro z hz
      cases z with
      | inl d => exact hS.1 d ((hV_inl d (M.α d)).mp hz)
      | inr b =>
        cases b with
        | false =>
          change M'.vertOf (Sum.inr false) = M'.vertOf (Sum.inr true) at hz
          rw [hV_false, hV_true, hV_inl] at hz
          exact hneV hz
        | true =>
          change M'.vertOf (Sum.inr true) = M'.vertOf (Sum.inr false) at hz
          rw [hV_false, hV_true, hV_inl] at hz
          exact hneV hz.symm
    · intro z₁ z₂ h1 h2
      cases z₁ with
      | inl a =>
        cases z₂ with
        | inl b => exact congrArg Sum.inl (hS.2 a b ((hV_inl a b).mp h1) ((hV_inl (M.α a) (M.α b)).mp h2))
        | inr b =>
          cases b with
          | false =>
            rw [hV_false, hV_inl] at h1
            change M'.vertOf (Sum.inl (M.α a)) = M'.vertOf (Sum.inr true) at h2
            rw [hV_true, hV_inl] at h2
            exact False.elim (hnoAdj ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨a, h1, h2⟩))
          | true =>
            rw [hV_true, hV_inl] at h1
            change M'.vertOf (Sum.inl (M.α a)) = M'.vertOf (Sum.inr false) at h2
            rw [hV_false, hV_inl] at h2
            exact False.elim (hnoAdj ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨M.α a, h2, by rwa [M.α_invol]⟩))
      | inr b₁ =>
        cases z₂ with
        | inl b =>
          cases b₁ with
          | false =>
            rw [hV_false, hV_inl] at h1
            change M'.vertOf (Sum.inr true) = M'.vertOf (Sum.inl (M.α b)) at h2
            rw [hV_true, hV_inl] at h2
            exact False.elim (hnoAdj ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨b, h1.symm, h2.symm⟩))
          | true =>
            rw [hV_true, hV_inl] at h1
            change M'.vertOf (Sum.inr false) = M'.vertOf (Sum.inl (M.α b)) at h2
            rw [hV_false, hV_inl] at h2
            exact False.elim (hnoAdj ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨M.α b, h2.symm, by rw [M.α_invol]; exact h1.symm⟩))
        | inr b₂ =>
          cases b₁ <;> cases b₂
          · rfl
          · rw [hV_false, hV_true, hV_inl] at h1; exact False.elim (hneV h1)
          · rw [hV_false, hV_true, hV_inl] at h1; exact False.elim (hneV h1.symm)
          · rfl
  exact ⟨hV, hE, hF, hC, hP_imp, hV_inl, hV_false, hV_true, hS_imp⟩

/-- Canonical vertex bijection `M.Vertex ≃ (addFaceChord M d₁ d₂ hne).Vertex` preserving all edges
of `M.toSimpleGraph`. -/
noncomputable def addFaceChordVertEquiv {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₁ d₂ : D) (hne : d₁ ≠ d₂) (hface : M.faceOf d₁ = M.faceOf d₂) :
    M.Vertex ≃ (addFaceChord M d₁ d₂ hne).Vertex := by
  have hp := addFaceChord_props M d₁ d₂ hne hface
  have hV_inl := hp.2.2.2.2.2.1
  have hV_false := hp.2.2.2.2.2.2.1
  have hV_true := hp.2.2.2.2.2.2.2.1
  let f : M.Vertex → (addFaceChord M d₁ d₂ hne).Vertex :=
    Quotient.lift (fun d => (addFaceChord M d₁ d₂ hne).vertOf (Sum.inl d))
      fun x y h => (hV_inl x y).mpr (orbitOf_eq_iff.mpr h)
  have hbij : Function.Bijective f := by
    constructor
    · intro u v h
      obtain ⟨x, rfl⟩ := orbitOf_surjective M.σ u
      obtain ⟨y, rfl⟩ := orbitOf_surjective M.σ v
      exact (hV_inl x y).mp h
    · intro w
      obtain ⟨z, rfl⟩ := orbitOf_surjective (addFaceChord M d₁ d₂ hne).σ w
      cases z with
      | inl d => exact ⟨M.vertOf d, rfl⟩
      | inr b =>
        cases b
        · exact ⟨M.vertOf d₁, hV_false.symm⟩
        · exact ⟨M.vertOf d₂, hV_true.symm⟩
  exact Equiv.ofBijective f hbij

lemma addFaceChordVertEquiv_apply {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₁ d₂ : D) (hne : d₁ ≠ d₂) (hface : M.faceOf d₁ = M.faceOf d₂) (d : D) :
    addFaceChordVertEquiv M d₁ d₂ hne hface (M.vertOf d) =
      (addFaceChord M d₁ d₂ hne).vertOf (Sum.inl d) := rfl

lemma addFaceChordVertEquiv_map_adj {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₁ d₂ : D) (hne : d₁ ≠ d₂) (hface : M.faceOf d₁ = M.faceOf d₂)
    {u v : M.Vertex} (hadj : M.toSimpleGraph.Adj u v) :
    (addFaceChord M d₁ d₂ hne).toSimpleGraph.Adj
      (addFaceChordVertEquiv M d₁ d₂ hne hface u)
      (addFaceChordVertEquiv M d₁ d₂ hne hface v) := by
  rcases hadj with ⟨huv, d, rfl, rfl⟩
  exact ⟨fun h => huv ((addFaceChordVertEquiv M d₁ d₂ hne hface).injective h), Sum.inl d, rfl, rfl⟩

/-- **2-Connected Planar Face Boundaries Are Vertex-Simple:**
In any connected, simple, planar combinatorial map `M` with no cut-vertex (`NoCutVertex`), no
facial walk ever repeats a vertex: distinct darts on the same face belong to distinct vertices. -/
theorem faceBoundary_vertex_simple_of_noCutVertex {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (h2c : NoCutVertex M.toSimpleGraph)
    {d₁ d₂ : D} (hface : M.faceOf d₁ = M.faceOf d₂) (hne : d₁ ≠ d₂) :
    M.vertOf d₁ ≠ M.vertOf d₂ := by
  intro heqV
  let M' := addFaceChord M d₁ d₂ hne
  have hp := addFaceChord_props M d₁ d₂ hne hface
  have hP' : M'.IsPlanarMap := hp.2.2.2.2.1 hP
  have hconn' : M'.numComps = 1 := hp.2.2.2.1.trans hconn
  have hV_inl := hp.2.2.2.2.2.1
  have hV_false := hp.2.2.2.2.2.2.1
  have hV_true := hp.2.2.2.2.2.2.2.1
  let ι := addFaceChordVertEquiv M d₁ d₂ hne hface
  have hloop : M'.vertOf (Sum.inr true) = M'.vertOf (Sum.inr false) := by
    rw [hV_true, hV_false, hV_inl]; exact heqV.symm
  -- Apply algebraic Jordan separation (`m = 1`) to the inserted loop `Sum.inr false`!
  let cyc : Fin 1 → D ⊕ Bool := fun _ => Sum.inr false
  obtain ⟨U, hU_cyc, _, hU_vert, hU_sep⟩ :=
    simple_dicycle_dual_dicut_separation M' hconn' hP' (m := 1) le_rfl cyc
      (fun _ => hloop) (fun i j _ => Fin.ext (by omega))
      (fun _ _ h => by simp [cyc, M', addFaceChord] at h)
  let v : M.Vertex := M.vertOf d₁
  -- Exhibit two vertices `w₁, w₂ ≠ v` on strictly opposite sides of `U`!
  have hφ_d2 : M'.φ (Sum.inl d₂) = Sum.inl (M.φ d₂) := by
    rw [addFaceChord_φ_inl]
    have h1 : M.α d₂ ≠ M.σ d₁ := fun h => hS.1 d₂ (heqV.symm.trans (by rw [← M.vertOf_σ d₁, ← h]))
    have h2 : M.α d₂ ≠ M.σ d₂ := fun h => hS.1 d₂ (by rw [← M.vertOf_σ d₂, ← h])
    simp [h1, h2]
  have hφ_d1 : M'.φ (Sum.inl d₁) = Sum.inl (M.φ d₁) := by
    rw [addFaceChord_φ_inl]
    have h1 : M.α d₁ ≠ M.σ d₁ := fun h => hS.1 d₁ (by rw [← M.vertOf_σ d₁, ← h])
    have h2 : M.α d₁ ≠ M.σ d₂ := fun h => hS.1 d₁ (heqV.trans (by rw [← M.vertOf_σ d₂, ← h]))
    simp [h1, h2]
  have hvert_φ : ∀ x : D, M.vertOf (M.φ x) = M.vertOf (M.α x) := fun x => by
    rw [CombMap.φ_apply]
    have := M.vertOf_σ (M.σ⁻¹ (M.α x))
    rw [show M.σ (M.σ⁻¹ (M.α x)) = M.α x from M.σ.apply_symm_apply _] at this
    exact this.symm
  let w₁ : M.Vertex := M.vertOf (M.φ d₂)
  let w₂ : M.Vertex := M.vertOf (M.φ d₁)
  have hw1_ne : w₁ ≠ v := by
    dsimp only [w₁, v]; rw [hvert_φ, heqV]; exact (hS.1 d₂).symm
  have hw2_ne : w₂ ≠ v := by
    dsimp only [w₂, v]; rw [hvert_φ]; exact (hS.1 d₁).symm
  have hf_w1 : M'.faceOf (Sum.inl (M.φ d₂)) ∈ U := by
    rw [← hφ_d2, M'.faceOf_φ, ← addFaceChord_φ_inr_false M d₁ d₂ hne, M'.faceOf_φ]
    exact (hU_cyc 0).1
  have hf_w2 : M'.faceOf (Sum.inl (M.φ d₁)) ∉ U := by
    rw [← hφ_d1, M'.faceOf_φ, ← addFaceChord_φ_inr_true M d₁ d₂ hne, M'.faceOf_φ]
    exact (hU_cyc 0).2
  -- Partition `M.Vertex` around cut-vertex `v`: `A = {v} ∪ inU`, `B = {v} ∪ outU`.
  let inU : Finset M.Vertex := Finset.univ.filter fun u =>
    u ≠ v ∧ ∃ d : D, M.vertOf d = u ∧ M'.faceOf (Sum.inl d) ∈ U
  let A : Finset M.Vertex := insert v inU
  let B : Finset M.Vertex := Finset.univ \ inU
  have hv_not_inU : v ∉ inU := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hAB_un : A ∪ B = Finset.univ := by
    ext u; simp only [A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hAB_int : A ∩ B = {v} := by
    ext u; simp only [A, B, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | h1, h2⟩; rfl; exact absurd h1 h2
    · rintro rfl; exact ⟨Or.inl rfl, hv_not_inU⟩
  have hAne : (A \ {v}).Nonempty := ⟨w₁, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1_ne, M.φ d₂, rfl, hf_w1⟩), by simp [hw1_ne]⟩⟩
  have hw2_not_inU : w₂ ∉ inU := by
    intro hmem
    rcases (Finset.mem_filter.mp hmem).2.2 with ⟨d, hd, hfd⟩
    have hsameV : M'.vertOf (Sum.inl d) = M'.vertOf (Sum.inl (M.φ d₁)) := (hV_inl d (M.φ d₁)).mpr hd
    have hne_cyc : ∀ k : Fin 1, M'.vertOf (Sum.inl d) ≠ M'.vertOf (cyc k) := fun _ h => by
      dsimp only [cyc] at h
      rw [hV_false, hV_inl] at h
      exact hw2_ne (hd.symm.trans h)
    exact hf_w2 ((hU_vert _ _ hsameV hne_cyc).mp hfd)
  have hBne : (B \ {v}).Nonempty := ⟨w₂, Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw2_not_inU⟩, by simp [hw2_ne]⟩⟩
  obtain ⟨a, ha, b, hb, hadj⟩ := h2c v A B hAB_un hAB_int hAne hBne
  have ha_inU : a ∈ inU := by
    rcases Finset.mem_sdiff.mp ha with ⟨haA, hav⟩
    rw [Finset.mem_singleton] at hav
    rcases Finset.mem_insert.mp haA with rfl | h
    · exact absurd rfl hav
    · exact h
  have hb_ne_v : b ≠ v := by
    have := (Finset.mem_sdiff.mp hb).2; rwa [Finset.mem_singleton] at this
  have hb_not_inU : b ∉ inU := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
  rcases (Finset.mem_filter.mp ha_inU).2 with ⟨ha_ne_v, da, hda, hfa⟩
  obtain ⟨db, hdb⟩ := orbitOf_surjective M.σ b
  have hfb : M'.faceOf (Sum.inl db) ∉ U := fun hf =>
    hb_not_inU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_ne_v, db, hdb, hf⟩)
  have hna : ∀ k : Fin 1, M'.vertOf (Sum.inl da) ≠ M'.vertOf (cyc k) := fun _ h => by
    dsimp only [cyc] at h; rw [hV_false, hV_inl] at h; exact ha_ne_v (hda.symm.trans h)
  have hnb : ∀ k : Fin 1, M'.vertOf (Sum.inl db) ≠ M'.vertOf (cyc k) := fun _ h => by
    dsimp only [cyc] at h; rw [hV_false, hV_inl] at h; exact hb_ne_v (hdb.symm.trans h)
  have hno := (hU_sep (Sum.inl da) (Sum.inl db) hna hnb hfa hfb).2
  have hadj' := addFaceChordVertEquiv_map_adj M d₁ d₂ hne hface hadj
  rw [← hda, ← hdb] at hadj'
  exact hno hadj'

/-- **2-Connected Planar Triangulation Completion (`exists_triangulation_supergraph`):**
Every connected, simple, planar combinatorial map `M` with `3 ≤ M.numVertices` and no cut-vertex
(`NoCutVertex`) embeds as a spanning subgraph of a connected, simple, planar triangulation `M_T`
(`∀ f, M_T.faceDeg f = 3`) on the exact same vertex count. -/
theorem exists_triangulation_supergraph :
    ∀ {D : Type} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.numComps = 1 → M.IsPlanarMap → M.IsSimpleMap →
      3 ≤ M.numVertices → NoCutVertex M.toSimpleGraph →
      ∃ (D_T : Type) (_ : Fintype D_T) (_ : DecidableEq D_T) (M_T : CombMap D_T)
        (e : M.Vertex ≃ M_T.Vertex),
        M_T.numComps = 1 ∧ M_T.IsPlanarMap ∧ M_T.IsSimpleMap ∧
        (∀ f : M_T.Face, M_T.faceDeg f = 3) ∧
        M_T.numVertices = M.numVertices ∧
        (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → M_T.toSimpleGraph.Adj (e u) (e v)) := by
  suffices h : ∀ (gap : ℕ) {D : Type} [Fintype D] [DecidableEq D] (M : CombMap D),
      3 * M.numVertices - M.numEdges = gap →
      M.numComps = 1 → M.IsPlanarMap → M.IsSimpleMap →
      3 ≤ M.numVertices → NoCutVertex M.toSimpleGraph →
      ∃ (D_T : Type) (_ : Fintype D_T) (_ : DecidableEq D_T) (M_T : CombMap D_T)
        (e : M.Vertex ≃ M_T.Vertex),
        M_T.numComps = 1 ∧ M_T.IsPlanarMap ∧ M_T.IsSimpleMap ∧
        (∀ f : M_T.Face, M_T.faceDeg f = 3) ∧
        M_T.numVertices = M.numVertices ∧
        (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → M_T.toSimpleGraph.Adj (e u) (e v)) from
    fun {D} _ _ M => h (3 * M.numVertices - M.numEdges) M rfl
  intro gap
  induction gap using Nat.strong_induction_on with
  | h gap ih =>
    intro D _ _ M hgap hconn hP hS hV3 h2c
    -- Every vertex of a connected simple map with `V ≥ 3` and no cut-vertex has degree `≥ 2`!
    have hmin2 : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v := by
      intro v
      by_contra hlt2
      obtain ⟨d, hd⟩ := orbitOf_surjective M.σ v
      have hv_pos : 1 ≤ M.vertexDeg v :=
        Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
      have hv1 : M.vertexDeg v = 1 := by omega
      let u := M.vertOf (M.α d)
      have huv : v ≠ u := hd ▸ hS.1 d
      let A : Finset M.Vertex := {v, u}
      let B : Finset M.Vertex := Finset.univ.erase v
      have hAB_un : A ∪ B = Finset.univ := by
        ext x; simp only [A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      have hAB_int : A ∩ B = {u} := by
        ext x; simp only [A, B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨rfl | rfl, hxv⟩; exact absurd rfl hxv; rfl
        · rintro rfl; exact ⟨Or.inr rfl, huv.symm⟩
      have hAne : (A \ {u}).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨by simp [A], by simp [huv]⟩⟩
      have hBne : (B \ {u}).Nonempty := by
        have hcard : (B \ {u}).card ≥ 1 := by
          have huB : u ∈ B := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
          have h1 : (B \ {u}).card = B.card - 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr huB),
              Finset.card_singleton]
          have h2 : B.card = M.numVertices - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; rfl
          omega
        exact Finset.card_pos.mp hcard
      obtain ⟨a, ha, b, hb, hadj⟩ := h2c u A B hAB_un hAB_int hAne hBne
      have ha_eq : a = v := by
        rcases Finset.mem_sdiff.mp ha with ⟨haA, hau⟩
        rw [Finset.mem_singleton] at hau
        rcases Finset.mem_insert.mp haA with h | h
        · exact h
        · rw [Finset.mem_singleton] at h; exact absurd h hau
      have hb_ne_u : b ≠ u := by
        have := (Finset.mem_sdiff.mp hb).2; rwa [Finset.mem_singleton] at this
      rw [ha_eq] at hadj
      obtain ⟨d', hd'v, hd'b⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hadj
      have hd'_eq : d' = d := Finset.card_le_one.mp (by omega : M.vertexDeg v ≤ 1)
        d' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd'v⟩)
        d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
      exact hb_ne_u (hd'b.symm.trans (congrArg (fun x => M.vertOf (M.α x)) hd'_eq))
    by_cases hall3 : ∀ f : M.Face, M.faceDeg f = 3
    · exact ⟨D, inferInstance, inferInstance, M, Equiv.refl _, hconn, hP, hS, hall3, rfl, fun _ _ h => h⟩
    · push Not at hall3
      obtain ⟨f, hf_ne3⟩ := hall3
      have hf_ge3 : 3 ≤ M.faceDeg f := M.simple_faceDeg_ge_three hS hmin2 f
      have hf_ge4 : 4 ≤ M.faceDeg f := by omega
      obtain ⟨d₀, rfl⟩ := orbitOf_surjective M.φ f
      let d₁ := M.φ d₀
      let d₂ := M.φ d₁
      let d₃ := M.φ d₂
      have horb := orbit_pow_bijection M.φ d₀
      have hne_pow : ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → (M.φ ^ i) d₀ ≠ (M.φ ^ j) d₀ := by
        intro i j hi hj hij heq
        have hltL : ∀ t, t < 4 → t < orbitSize M.φ (orbitOf M.φ d₀) := fun t ht => lt_of_lt_of_le ht hf_ge4
        have := horb.1 (a₁ := ⟨i, hltL i hi⟩) (a₂ := ⟨j, hltL j hj⟩) heq
        exact hij (congrArg Fin.val this)
      have hd02 : d₀ ≠ d₂ := by
        simpa [d₁, d₂, pow_succ', Equiv.Perm.mul_apply] using hne_pow 0 2 (by omega) (by omega) (by omega)
      have hd13 : d₁ ≠ d₃ := by
        simpa [d₁, d₂, d₃, pow_succ', Equiv.Perm.mul_apply] using hne_pow 1 3 (by omega) (by omega) (by omega)
      have hf01 : M.faceOf d₁ = M.faceOf d₀ := M.faceOf_φ d₀
      have hf02 : M.faceOf d₂ = M.faceOf d₀ := (M.faceOf_φ d₁).trans hf01
      have hf03 : M.faceOf d₃ = M.faceOf d₀ := (M.faceOf_φ d₂).trans hf02
      have hv02 : M.vertOf d₀ ≠ M.vertOf d₂ :=
        faceBoundary_vertex_simple_of_noCutVertex M hconn hP hS h2c hf02.symm hd02
      have hv13 : M.vertOf d₁ ≠ M.vertOf d₃ :=
        faceBoundary_vertex_simple_of_noCutVertex M hconn hP hS h2c (hf01.trans hf03.symm) hd13
      -- Helper: once we find a nonadjacent pair `(a, b)` on `f`, insert chord and recurse!
      have hrecurse : ∀ (a b : D) (hab : a ≠ b), M.faceOf a = M.faceOf b →
          M.vertOf a ≠ M.vertOf b → ¬ M.toSimpleGraph.Adj (M.vertOf a) (M.vertOf b) →
          ∃ (D_T : Type) (_ : Fintype D_T) (_ : DecidableEq D_T) (M_T : CombMap D_T)
            (e : M.Vertex ≃ M_T.Vertex),
            M_T.numComps = 1 ∧ M_T.IsPlanarMap ∧ M_T.IsSimpleMap ∧
            (∀ f : M_T.Face, M_T.faceDeg f = 3) ∧
            M_T.numVertices = M.numVertices ∧
            (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → M_T.toSimpleGraph.Adj (e u) (e v)) := by
        intro a b hab hfab hvab hnoAdj
        let M' := addFaceChord M a b hab
        have hp := addFaceChord_props M a b hab hfab
        let ι := addFaceChordVertEquiv M a b hab hfab
        have hP' : M'.IsPlanarMap := hp.2.2.2.2.1 hP
        have hS' : M'.IsSimpleMap := hp.2.2.2.2.2.2.2.2 hS hvab hnoAdj
        have hconn' : M'.numComps = 1 := hp.2.2.2.1.trans hconn
        have h2c' : NoCutVertex M'.toSimpleGraph :=
          h2c.of_inj_hom ι (fun _ _ h => addFaceChordVertEquiv_map_adj M a b hab hfab h)
        have hE_le : M'.numEdges ≤ 3 * M'.numVertices := M'.simple_planar_numEdges_le_three_mul hP' hS'
        have hlt_gap : 3 * M'.numVertices - M'.numEdges < gap := by
          have hV' : M'.numVertices = M.numVertices := hp.1
          have hE' : M'.numEdges = M.numEdges + 1 := hp.2.1
          omega
        obtain ⟨D_T, hFT, hDecT, M_T, eT, hconnT, hPT, hST, hfaceT, hVT, hmapT⟩ :=
          ih _ hlt_gap M' rfl hconn' hP' hS' (by rw [hp.1]; exact hV3) h2c'
        exact ⟨D_T, hFT, hDecT, M_T, ι.trans eT, hconnT, hPT, hST, hfaceT, hVT.trans hp.1,
          fun u v hadj => hmapT _ _ (addFaceChordVertEquiv_map_adj M a b hab hfab hadj)⟩
      by_cases hadj02 : M.toSimpleGraph.Adj (M.vertOf d₀) (M.vertOf d₂)
      · -- Since `v₀ ~ v₂`, inserting the parallel chord `(d₀, d₂)` creates a 2-cycle separating `v₁` from `v₃`!
        have hnoAdj13 : ¬ M.toSimpleGraph.Adj (M.vertOf d₁) (M.vertOf d₃) := by
          obtain ⟨d_out, hd_out2, hd_out0⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hadj02.symm
          let M' := addFaceChord M d₀ d₂ hd02
          have hp := addFaceChord_props M d₀ d₂ hd02 hf02.symm
          have hP' : M'.IsPlanarMap := hp.2.2.2.2.1 hP
          have hconn' : M'.numComps = 1 := hp.2.2.2.1.trans hconn
          have hV_inl := hp.2.2.2.2.2.1
          have hV_false := hp.2.2.2.2.2.2.1
          have hV_true := hp.2.2.2.2.2.2.2.1
          let cyc : Fin 2 → D ⊕ Bool := fun i => if i.1 = 0 then Sum.inr false else Sum.inl d_out
          have hstep_c : ∀ k : Fin 2,
              M'.vertOf (M'.α (cyc k)) = M'.vertOf (cyc ⟨(k.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩) := by
            intro k; fin_cases k
            · change M'.vertOf (Sum.inr true) = M'.vertOf (Sum.inl d_out)
              rw [hV_true, hV_inl]; exact hd_out2.symm
            · change M'.vertOf (Sum.inl (M.α d_out)) = M'.vertOf (Sum.inr false)
              rw [hV_false, hV_inl]; exact hd_out0
          have hinj_c : Function.Injective fun k : Fin 2 => M'.vertOf (cyc k) := by
            intro i j h; fin_cases i <;> fin_cases j
            · rfl
            · change M'.vertOf (Sum.inr false) = M'.vertOf (Sum.inl d_out) at h
              rw [hV_false, hV_inl] at h; exact absurd (h.trans hd_out2) hv02
            · change M'.vertOf (Sum.inl d_out) = M'.vertOf (Sum.inr false) at h
              rw [hV_false, hV_inl] at h; exact absurd (hd_out2.symm.trans h) hv02.symm
            · rfl
          have hno_opp : ∀ i j : Fin 2, cyc i ≠ M'.α (cyc j) := by
            intro i j; fin_cases i <;> fin_cases j
            · simp [cyc, M', addFaceChord]
            · simp [cyc, M', addFaceChord]
            · simp [cyc, M', addFaceChord]
            · intro h; exact M.α_ne d_out (Sum.inl.inj h).symm
          obtain ⟨U, hU_cyc, _, _, hU_sep⟩ :=
            simple_dicycle_dual_dicut_separation M' hconn' hP' (m := 2) (by omega) cyc hstep_c hinj_c hno_opp
          -- Check `M'.φ (Sum.inl d₀) = Sum.inl d₁` and `M'.φ (Sum.inl d₂) = Sum.inl d₃`.
          have hφ_d0 : M'.φ (Sum.inl d₀) = Sum.inl d₁ := by
            rw [addFaceChord_φ_inl]
            have h1 : M.α d₀ ≠ M.σ d₀ := fun h => by
              have hφ : M.φ d₀ = d₀ := by rw [CombMap.φ_apply, h]; simp
              exact hne_pow 1 0 (by omega) (by omega) (by omega) (by simpa [pow_one] using hφ)
            have h2 : M.α d₀ ≠ M.σ d₂ := fun h => by
              have hφ : M.φ d₀ = d₂ := by rw [CombMap.φ_apply, h]; simp
              exact hne_pow 1 2 (by omega) (by omega) (by omega) (by simpa [d₁, d₂, pow_succ', Equiv.Perm.mul_apply] using hφ)
            simp [h1, h2, d₁]
          have hφ_d2 : M'.φ (Sum.inl d₂) = Sum.inl d₃ := by
            rw [addFaceChord_φ_inl]
            have h1 : M.α d₂ ≠ M.σ d₀ := fun h => by
              have hφ : M.φ d₂ = d₀ := by rw [CombMap.φ_apply, h]; simp
              exact hne_pow 3 0 (by omega) (by omega) (by omega) (by simpa [d₁, d₂, pow_succ', Equiv.Perm.mul_apply] using hφ)
            have h2 : M.α d₂ ≠ M.σ d₂ := fun h => by
              have hφ : M.φ d₂ = d₂ := by rw [CombMap.φ_apply, h]; simp
              exact hne_pow 3 2 (by omega) (by omega) (by omega) (by simpa [d₁, d₂, pow_succ', Equiv.Perm.mul_apply] using hφ)
            simp [h1, h2, d₃]
          have hf_d3 : M'.faceOf (Sum.inl d₃) ∈ U := by
            rw [← hφ_d2, M'.faceOf_φ, ← addFaceChord_φ_inr_false M d₀ d₂ hd02, M'.faceOf_φ]
            exact (hU_cyc 0).1
          have hf_d1 : M'.faceOf (Sum.inl d₁) ∉ U := by
            rw [← hφ_d0, M'.faceOf_φ, ← addFaceChord_φ_inr_true M d₀ d₂ hd02, M'.faceOf_φ]
            exact (hU_cyc 0).2
          have hd01 : d₀ ≠ d₁ := by simpa [d₁, pow_one] using hne_pow 0 1 (by omega) (by omega) (by omega)
          have hd12 : d₁ ≠ d₂ := by simpa [d₁, d₂, pow_succ', Equiv.Perm.mul_apply] using hne_pow 1 2 (by omega) (by omega) (by omega)
          have hd03 : d₀ ≠ d₃ := by simpa [d₁, d₂, d₃, pow_succ', Equiv.Perm.mul_apply] using hne_pow 0 3 (by omega) (by omega) (by omega)
          have hd23 : d₂ ≠ d₃ := by simpa [d₁, d₂, d₃, pow_succ', Equiv.Perm.mul_apply] using hne_pow 2 3 (by omega) (by omega) (by omega)
          have hv10 : M.vertOf d₁ ≠ M.vertOf d₀ :=
            (faceBoundary_vertex_simple_of_noCutVertex M hconn hP hS h2c hf01.symm hd01).symm
          have hv12 : M.vertOf d₁ ≠ M.vertOf d₂ :=
            faceBoundary_vertex_simple_of_noCutVertex M hconn hP hS h2c (hf01.trans hf02.symm) hd12
          have hv30 : M.vertOf d₃ ≠ M.vertOf d₀ :=
            (faceBoundary_vertex_simple_of_noCutVertex M hconn hP hS h2c hf03.symm hd03).symm
          have hv32 : M.vertOf d₃ ≠ M.vertOf d₂ :=
            (faceBoundary_vertex_simple_of_noCutVertex M hconn hP hS h2c (hf02.trans hf03.symm) hd23).symm
          have hn3 : ∀ k : Fin 2, M'.vertOf (Sum.inl d₃) ≠ M'.vertOf (cyc k) := fun k h => by
            fin_cases k
            · change M'.vertOf (Sum.inl d₃) = M'.vertOf (Sum.inr false) at h
              rw [hV_false, hV_inl] at h; exact hv30 h
            · change M'.vertOf (Sum.inl d₃) = M'.vertOf (Sum.inl d_out) at h
              rw [hV_inl] at h; exact hv32 (h.trans hd_out2)
          have hn1 : ∀ k : Fin 2, M'.vertOf (Sum.inl d₁) ≠ M'.vertOf (cyc k) := fun k h => by
            fin_cases k
            · change M'.vertOf (Sum.inl d₁) = M'.vertOf (Sum.inr false) at h
              rw [hV_false, hV_inl] at h; exact hv10 h
            · change M'.vertOf (Sum.inl d₁) = M'.vertOf (Sum.inl d_out) at h
              rw [hV_inl] at h; exact hv12 (h.trans hd_out2)
          intro hadj13
          have hno := (hU_sep (Sum.inl d₃) (Sum.inl d₁) hn3 hn1 hf_d3 hf_d1).2
          exact hno (addFaceChordVertEquiv_map_adj M d₀ d₂ hd02 hf02.symm hadj13.symm)
        exact hrecurse d₁ d₃ hd13 (hf01.trans hf03.symm) hv13 hnoAdj13
      · exact hrecurse d₀ d₂ hd02 hf02.symm hv02 hadj02

end PlanarTriangulation

/-! ### All-`k` Planar Triangulation Reducibility Engine (`contractEdge` + Jordan Separation) -/

section PlanarReducibilityEngine

/-- **Proper Induced Subgraph Acyclic Coloring from Planar Minimality:**
If every planar map on strictly fewer vertices than `M` is acyclically `k`-colorable (`1 ≤ k`),
then deleting any nonempty vertex set `Del` from `M` yields an acyclically `k`-colorable
induced subgraph. -/
theorem planar_proper_induced_hasAcyclicColoring {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) {k : ℕ} (hk : 1 ≤ k)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasAcyclicColoring M'.toSimpleGraph k)
    (Del : Finset M.Vertex) (hDel_ne : Del.Nonempty) :
    HasAcyclicColoring (inducedSubgraph M.toSimpleGraph {v : M.Vertex | v ∉ Del}) k := by
  let DelDarts : Finset D := Finset.univ.filter fun d => M.vertOf d ∈ Del ∨ M.vertOf (M.α d) ∈ Del
  have hDel_α : ∀ d ∈ DelDarts, M.α d ∈ DelDarts := fun d hd => by
    simp only [DelDarts, Finset.mem_filter, Finset.mem_univ, true_and, M.α_invol] at hd ⊢
    exact hd.symm
  obtain ⟨M', hP', hV', hα'⟩ := CombMap.deleteEdgeSet_planar_submap DelDarts.card M DelDarts rfl hDel_α hP
  have hsurv_out : ∀ x : {d : D // d ∉ DelDarts}, M.vertOf x.1 ∉ Del := fun x hmem =>
    x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hmem⟩)
  let g : M'.Vertex → {v : M.Vertex // v ∉ Del} := fun w =>
    let x := (orbitOf_surjective M'.σ w).choose
    ⟨M.vertOf x.1, hsurv_out x⟩
  have hg_inj : Function.Injective g := fun w₁ w₂ hEq => by
    have h1 := (orbitOf_surjective M'.σ w₁).choose_spec
    have h2 := (orbitOf_surjective M'.σ w₂).choose_spec
    have hv : M.vertOf (orbitOf_surjective M'.σ w₁).choose.1 =
        M.vertOf (orbitOf_surjective M'.σ w₂).choose.1 := congrArg Subtype.val hEq
    exact h1.symm.trans (((hV' _ _).mpr hv).trans h2)
  have hV_lt : M'.numVertices < M.numVertices := by
    have hle1 : M'.numVertices ≤ Fintype.card {v : M.Vertex // v ∉ Del} :=
      Fintype.card_le_of_injective g hg_inj
    have hcompl : Fintype.card {v : M.Vertex // v ∉ Del} = M.numVertices - Del.card := by
      have h1 := Fintype.card_subtype_compl (p := fun v : M.Vertex => v ∈ Del)
      have h2 : Fintype.card {v : M.Vertex // v ∈ Del} = Del.card := Fintype.card_coe Del
      change Fintype.card {v : M.Vertex // ¬ v ∈ Del} = Fintype.card M.Vertex - Del.card
      omega
    have hDel_pos : 1 ≤ Del.card := Finset.card_pos.mpr hDel_ne
    have hDel_le : Del.card ≤ M.numVertices := Finset.card_le_univ Del
    omega
  obtain ⟨c', hc'⟩ := ihV M' hP' hV_lt
  let c : {v : M.Vertex // v ∉ Del} → Fin k := fun v =>
    if h : ∃ x : {d : D // d ∉ DelDarts}, M.vertOf x.1 = v.1 then c' (M'.vertOf h.choose)
    else ⟨0, by omega⟩
  have hc_eq : ∀ (v : {v : M.Vertex // v ∉ Del}) (x : {d : D // d ∉ DelDarts}),
      M.vertOf x.1 = v.1 → c v = c' (M'.vertOf x) := by
    intro v x hx
    have hex : ∃ y : {d : D // d ∉ DelDarts}, M.vertOf y.1 = v.1 := ⟨x, hx⟩
    simp only [c, hex, ↓reduceDIte]
    exact congrArg c' ((hV' hex.choose x).mpr (hex.choose_spec.trans hx.symm))
  refine ⟨c, (isAcyclicColoring_iff_no_bichrom_cycle _ _ _).mpr ⟨?_, ?_⟩⟩
  · intro u v hadj
    rcases hadj with ⟨hne, d, hdu, hdv⟩
    have hd_not : d ∉ DelDarts := fun hmem =>
      (Finset.mem_filter.mp hmem).2.elim (fun h => u.2 (hdu ▸ h)) (fun h => v.2 (hdv ▸ h))
    let x : {d : D // d ∉ DelDarts} := ⟨d, hd_not⟩
    rw [hc_eq u x hdu, hc_eq v (M'.α x) (by rw [hα' x]; exact hdv)]
    have hne' : M'.vertOf x ≠ M'.vertOf (M'.α x) := fun h =>
      hne (hdu.symm.trans (((hV' x (M'.α x)).mp h).trans (by rw [hα' x]; exact hdv)))
    exact hc'.1 _ _ ⟨hne', x, rfl, rfl⟩
  · intro a b m hm3 φ hstep hcol
    have hex_dart : ∀ i : Fin m, ∃ x : {d : D // d ∉ DelDarts}, M.vertOf x.1 = (φ i).1 := by
      intro i
      rcases hstep i with ⟨_, d, hd1, hd2⟩
      have hd_not : d ∉ DelDarts := fun hmem =>
        (Finset.mem_filter.mp hmem).2.elim
          (fun h => (φ i).2 (hd1 ▸ h))
          (fun h => (φ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).2 (hd2 ▸ h))
      exact ⟨⟨d, hd_not⟩, hd1⟩
    let ψ : Fin m ↪ M'.Vertex :=
      ⟨fun i => M'.vertOf (hex_dart i).choose, fun i j hEq =>
        φ.injective (Subtype.ext ((hex_dart i).choose_spec.symm.trans
          (((hV' _ _).mp hEq).trans (hex_dart j).choose_spec)))⟩
    have hψ_step : ∀ i : Fin m,
        M'.toSimpleGraph.Adj (ψ i) (ψ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      rcases hstep i with ⟨hne, d, hd1, hd2⟩
      have hd_not : d ∉ DelDarts := fun hmem =>
        (Finset.mem_filter.mp hmem).2.elim
          (fun h => (φ i).2 (hd1 ▸ h))
          (fun h => (φ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).2 (hd2 ▸ h))
      let x : {d : D // d ∉ DelDarts} := ⟨d, hd_not⟩
      have h1 : M'.vertOf x = ψ i := (hV' x _).mpr (hd1.trans (hex_dart i).choose_spec.symm)
      have h2 : M'.vertOf (M'.α x) = ψ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
        (hV' (M'.α x) _).mpr (by rw [hα' x]; exact hd2.trans (hex_dart _).choose_spec.symm)
      refine ⟨fun h => hne ((hex_dart i).choose_spec.symm.trans
        (((hV' _ _).mp h).trans (hex_dart _).choose_spec)), x, h1, h2⟩
    have hψ_col : ∀ i : Fin m, c' (ψ i) = a ∨ c' (ψ i) = b := fun i => by
      have hci := hc_eq (φ i) (hex_dart i).choose (hex_dart i).choose_spec
      change c' (M'.vertOf (hex_dart i).choose) = a ∨ c' (M'.vertOf (hex_dart i).choose) = b
      rw [← hci]; exact hcol i
    exact ((isAcyclicColoring_iff_no_bichrom_cycle _ _ _).mp hc').2 a b m hm3 ψ hψ_step hψ_col

/-- **Single-Edge Contraction Coloring Pullback (`planar_contractEdge_acyclic_coloring_of_min`):**
Contracting a non-isolated edge `d₀` (`v → u₀`, `deg v ≥ 2`) in a simple planar map `M` produces
a strictly smaller planar map `M' = contractEdge M d₀`. Pulling back an acyclic `k`-coloring of
`M'` along the canonical injective homomorphism `G - v ↪ M'` yields an acyclic `k`-coloring `c` of
`G - v` in which `c u₀ ≠ c w` for EVERY other neighbor `w ≠ u₀` of `v`! -/
theorem planar_contractEdge_acyclic_coloring_of_min {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap) {k : ℕ}
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasAcyclicColoring M'.toSimpleGraph k)
    (d₀ : D) (hdeg2 : 2 ≤ M.vertexDeg (M.vertOf d₀)) :
    let v := M.vertOf d₀
    let u₀ := M.vertOf (M.α d₀)
    ∃ c : M.Vertex → Fin k,
      IsAcyclicColoring (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) k (fun x => c x.1) ∧
      ∀ w : M.Vertex, M.toSimpleGraph.Adj v w → w ≠ u₀ → c u₀ ≠ c w := by
  intro v u₀
  have hdeg2' : 2 ≤ M.vertexDeg v := hdeg2
  have hnl : IsNonLoop M d₀ := hS.1 d₀
  have hniso : ¬ IsIsolatedEdge M d₀ := by
    intro hiso
    have hset : (Finset.univ.filter fun x => orbitOf M.σ x = v) = {d₀} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, v,
        CombMap.vertOf, orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
      constructor
      · rintro ⟨n, hn⟩
        have hpow : ∀ t : ℕ, (M.σ ^ t) d₀ = d₀ := fun t => by
          induction t with
          | zero => simp
          | succ t iht => rw [pow_succ', Equiv.Perm.mul_apply, iht, hiso.1]
        obtain ⟨r, hr⟩ := (sameCycle_iff_exists_nat_pow M.σ d₀ x).mp
          ((sameCycle_iff_exists_nat_pow M.σ x d₀).mpr ⟨n, hn⟩).symm
        exact hr.symm.trans (hpow r)
      · rintro rfl; exact ⟨0, by simp⟩
    have hd1 : M.vertexDeg v = 1 := by unfold CombMap.vertexDeg orbitSize; rw [hset]; simp
    omega
  let M' := contractEdge M d₀
  have hP' : M'.IsPlanarMap := planar_contractEdge_isPlanar hP d₀
  have hV_lt : M'.numVertices < M.numVertices := by
    have hVeq : M'.numVertices + 1 = M.numVertices := contractEdge_numVertices hnl hniso
    omega
  obtain ⟨c', hc'⟩ := ihV M' hP' hV_lt
  -- Pick a surviving dart `d_v` incident to `v` (`d_v ≠ d₀` since `deg v ≥ 2`).
  have hex_dv : ∃ d_v : D, M.vertOf d_v = v ∧ d_v ≠ d₀ := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ.filter fun x => orbitOf M.σ x = v) ⊆ {d₀} := fun x hx =>
      Finset.mem_singleton.mpr (hall x (Finset.mem_filter.mp hx).2)
    have hle : M.vertexDeg v ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨d_v, hdv_v, hdv_ne0⟩ := hex_dv
  have hdv_ne1 : d_v ≠ M.α d₀ := fun h => hnl (hdv_v.symm.trans (congrArg M.vertOf h))
  let xv : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} := ⟨d_v, hdv_ne0, hdv_ne1⟩
  let zstar : M'.Vertex := M'.vertOf xv
  -- Injective map `ι : {x : M.Vertex // x ≠ v} → M'.Vertex` sending `u₀ ↦ zstar`.
  have hex_surv : ∀ x : M.Vertex, x ≠ v → x ≠ u₀ →
      ∃ y : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀}, M.vertOf y.1 = x := by
    intro x hxv hxu
    obtain ⟨d, hd⟩ := orbitOf_surjective M.σ x
    have h1 : d ≠ d₀ := fun h => hxv (hd.symm.trans (congrArg M.vertOf h))
    have h2 : d ≠ M.α d₀ := fun h => hxu (hd.symm.trans (congrArg M.vertOf h))
    exact ⟨⟨d, h1, h2⟩, hd⟩
  let ι : {x : M.Vertex // x ≠ v} → M'.Vertex := fun x =>
    if h : x.1 = u₀ then zstar else M'.vertOf (hex_surv x.1 x.2 h).choose
  have hι_mk : ∀ (x : {x : M.Vertex // x ≠ v}) (y : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀}),
      M.vertOf y.1 = x.1 → ι x = M'.vertOf y := by
    intro x y hy
    by_cases hxu : x.1 = u₀
    · simp only [ι, hxu, ↓reduceDIte, zstar]
      exact (contractEdge_vertOf_eq_iff hnl xv y).mpr (Or.inr ⟨Or.inl hdv_v, Or.inr (hy.trans hxu)⟩)
    · simp only [ι, hxu, ↓reduceDIte]
      exact (contractEdge_vertOf_eq_iff hnl _ y).mpr (Or.inl ((hex_surv x.1 x.2 hxu).choose_spec.trans hy.symm))
  have hι_inj : Function.Injective ι := by
    intro a b hEq
    by_cases ha : a.1 = u₀ <;> by_cases hb : b.1 = u₀
    · exact Subtype.ext (ha.trans hb.symm)
    · simp only [ι, ha, hb, ↓reduceDIte, zstar] at hEq
      have hm := (contractEdge_vertOf_eq_iff hnl xv _).mp hEq
      rcases hm with h1 | ⟨_, h2⟩
      · exact absurd ((hex_surv b.1 b.2 hb).choose_spec.symm.trans (h1.symm.trans hdv_v)) b.2
      · rcases h2 with h2a | h2b
        · exact absurd ((hex_surv b.1 b.2 hb).choose_spec.symm.trans h2a) b.2
        · exact absurd ((hex_surv b.1 b.2 hb).choose_spec.symm.trans h2b) hb
    · simp only [ι, ha, hb, ↓reduceDIte, zstar] at hEq
      have hm := (contractEdge_vertOf_eq_iff hnl _ xv).mp hEq
      rcases hm with h1 | ⟨h1, _⟩
      · exact absurd ((hex_surv a.1 a.2 ha).choose_spec.symm.trans (h1.trans hdv_v)) a.2
      · rcases h1 with h1a | h1b
        · exact absurd ((hex_surv a.1 a.2 ha).choose_spec.symm.trans h1a) a.2
        · exact absurd ((hex_surv a.1 a.2 ha).choose_spec.symm.trans h1b) ha
    · simp only [ι, ha, hb, ↓reduceDIte] at hEq
      have hm := (contractEdge_vertOf_eq_iff hnl _ _).mp hEq
      rcases hm with h1 | ⟨h1, _⟩
      · exact Subtype.ext ((hex_surv a.1 a.2 ha).choose_spec.symm.trans
          (h1.trans (hex_surv b.1 b.2 hb).choose_spec))
      · rcases h1 with h1a | h1b
        · exact absurd ((hex_surv a.1 a.2 ha).choose_spec.symm.trans h1a) a.2
        · exact absurd ((hex_surv a.1 a.2 ha).choose_spec.symm.trans h1b) ha
  let hι_hom : GraphHom (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) M'.toSimpleGraph :=
    ⟨ι, fun {a b} hadj => by
      rcases hadj with ⟨hne, d, hda, hdb⟩
      have hd1 : d ≠ d₀ := fun h => a.2 (hda.symm.trans (congrArg M.vertOf h))
      have hd2 : d ≠ M.α d₀ := fun h => b.2 (hdb.symm.trans (by rw [h, M.α_invol]))
      let y : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} := ⟨d, hd1, hd2⟩
      exact ⟨fun h => hne (congrArg Subtype.val (hι_inj h)), y,
        (hι_mk a y hda).symm, (hι_mk b (M'.α y) hdb).symm⟩⟩
  let c : M.Vertex → Fin k := fun x => if h : x ≠ v then c' (ι ⟨x, h⟩) else c' zstar
  have hc_acyc : IsAcyclicColoring (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) k
      (fun x => c x.1) := by
    have hpull := isAcyclicColoring_of_inj_hom hι_hom hι_inj hc'
    convert hpull using 1
    ext ⟨x, hx⟩
    have hxv : x ≠ v := hx
    simp [c, hxv, hι_hom]
  refine ⟨c, hc_acyc, fun w hvw hwu => ?_⟩
  obtain ⟨dw, hdw_v, hdw_w⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hvw
  have hdw1 : dw ≠ d₀ := fun h => hwu (hdw_w.symm.trans (congrArg (fun x => M.vertOf (M.α x)) h))
  have hdw2 : dw ≠ M.α d₀ := fun h => hnl (hdw_v.symm.trans (congrArg M.vertOf h))
  let yw : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} := ⟨dw, hdw1, hdw2⟩
  have hu0_ne_v : u₀ ≠ v := hnl.symm
  have hw_ne_v : w ≠ v := hvw.ne.symm
  have hcu0 : c u₀ = c' zstar := by simp [c, hu0_ne_v, ι]
  have hcw : c w = c' (M'.vertOf (M'.α yw)) := by
    dsimp only [c]
    rw [dite_eq_left hw_ne_v, hι_mk ⟨w, hw_ne_v⟩ (M'.α yw) hdw_w]
  rw [hcu0, hcw]
  have h1 : M'.vertOf yw = zstar :=
    (contractEdge_vertOf_eq_iff hnl yw xv).mpr (Or.inl (hdw_v.trans hdv_v.symm))
  have hne' : zstar ≠ M'.vertOf (M'.α yw) := by
    intro hEq
    have hm := (contractEdge_vertOf_eq_iff hnl xv (M'.α yw)).mp hEq
    rcases hm with h | ⟨_, h⟩
    · exact hw_ne_v (hdw_w.symm.trans (h.symm.trans hdv_v))
    · rcases h with ha | hb
      · exact hw_ne_v (hdw_w.symm.trans ha)
      · exact hwu (hdw_w.symm.trans hb)
  exact hc'.1 _ _ ⟨hne', yw, h1, rfl⟩

/-- **Minimum Degree `≥ 4` on Minimal Planar Triangulation Counterexamples (`k ≥ 4`):** -/
theorem triangulation_minDeg_ge_four {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    {k : ℕ} (hk4 : 4 ≤ k)
    (hno : ¬ HasAcyclicColoring M.toSimpleGraph k)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasAcyclicColoring M'.toSimpleGraph k)
    (v : M.Vertex) : 4 ≤ M.vertexDeg v := by
  by_contra hlt4
  obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
  have hd₀' : M.vertOf d₀ = v := hd₀
  have hv_pos : 1 ≤ M.vertexDeg v :=
    Finset.card_pos.mpr ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀⟩⟩
  obtain ⟨c', hc'⟩ := planar_proper_induced_hasAcyclicColoring M hP (by omega) ihV {v} (Finset.singleton_nonempty v)
  let c : M.Vertex → Fin k := fun x => if h : x ≠ v then c' ⟨x, by simpa using h⟩ else ⟨0, by omega⟩
  have hc_rest : IsAcyclicColoring (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) k
      (fun x => c x.1) := by
    let iso : GraphIso (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v})
        (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ∉ ({v} : Finset M.Vertex)}) :=
      ⟨⟨fun x => ⟨x.1, by simp [x.2]⟩, fun x => ⟨x.1, by simpa using x.2⟩,
        fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩
    have hpull := isAcyclicColoring_of_inj_hom ⟨iso, fun h => iso.map_rel_iff.mpr h⟩ iso.injective hc'
    convert hpull using 1
    ext ⟨x, hx⟩
    have hxv : x ≠ v := hx
    dsimp only [c, Function.comp_apply, iso]
    rw [dite_eq_left hxv]
    rfl
  have hprop_rest : ∀ x y : M.Vertex, x ≠ v → y ≠ v → M.toSimpleGraph.Adj x y → c x ≠ c y :=
    fun x y hx hy hxy => hc_rest.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have horb := orbit_pow_bijection M.σ d₀
  let m := M.vertexDeg v
  have hm_eq : orbitSize M.σ (orbitOf M.σ d₀) = m := by rw [hd₀]; rfl
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  -- Helper: any neighbor of `v` is `M.vertOf (M.α ((M.σ ^ i) d₀))` for some `i < m`.
  have hnbr_pow : ∀ u : M.Vertex, M.toSimpleGraph.Adj v u →
      ∃ i : Fin m, u = M.vertOf (M.α ((M.σ ^ i.1) d₀)) := by
    intro u hu
    obtain ⟨d, hdv, hdu⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hu
    obtain ⟨j, hj⟩ := (horb.2.2 d).mp (hdv.trans hd₀.symm)
    exact ⟨⟨j.1, hm_eq ▸ j.2⟩, hdu.symm.trans (congrArg (fun z => M.vertOf (M.α z)) hj.symm)⟩
  rcases hm_cases with hm1 | hm2 | hm3
  · apply hno
    have hNv : (Finset.univ.filter fun u => M.toSimpleGraph.Adj v u).card ≤ 1 := by
      have : (Finset.univ.filter fun u => M.toSimpleGraph.Adj v u).card = undirDeg M.toSimpleGraph v := by
        unfold undirDeg; congr 1
      rw [this, ← vertexDeg_eq_undirDeg M hS v]; omega
    exact extend_acyclicColoring_deg_le_one (by omega) v hNv c hc_rest
  · -- `m = 2`: `u₀ ~ u₁` by `triangulation_ring_step_of_faceDeg`, so 2 distinct colors!
    let u₀ := M.vertOf (M.α d₀)
    let u₁ := M.vertOf (M.α (M.σ d₀))
    have hadj01 : M.toSimpleGraph.Adj u₀ u₁ := (triangulation_ring_step_of_faceDeg M hS hface3 d₀).2.2
    have hc01 : c u₀ ≠ c u₁ :=
      hprop_rest u₀ u₁ (hd₀' ▸ hS.1 d₀).symm (by have h1v : M.vertOf (M.σ d₀) = v := (M.vertOf_σ d₀).trans hd₀'; exact (h1v ▸ hS.1 (M.σ d₀)).symm) hadj01
    let used : Finset (Fin k) := {c u₀, c u₁}
    have hlt : used.card < k := lt_of_le_of_lt Finset.card_le_two (by omega)
    have hex : ∃ α : Fin k, α ∉ used := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin k)) ⊆ used from fun a _ => hall a)
      rw [Finset.card_univ, Fintype.card_fin] at hle; omega
    obtain ⟨α, hα⟩ := hex
    have hN2 : ∀ u : M.Vertex, M.toSimpleGraph.Adj v u → u = u₀ ∨ u = u₁ := fun u hu => by
      obtain ⟨⟨i, hi⟩, rfl⟩ := hnbr_pow u hu
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · left; simp [u₀]
      · right; simp [u₁]
    exact hno ⟨Function.update c v α, extend_acyclicColoring_of_inj_nbrs v c α hc_rest
      (fun u hu heq => by rcases hN2 u hu with rfl | rfl <;> exact hα (by simp [used, heq]))
      (fun x y hx hy heq => by
        rcases hN2 x hx with rfl | rfl <;> rcases hN2 y hy with rfl | rfl
        · rfl
        · exact absurd heq hc01
        · exact absurd heq.symm hc01
        · rfl)⟩
  · -- `m = 3`: `u₀ ~ u₁ ~ u₂ ~ u₀` is a triangle, so 3 pairwise distinct colors!
    let u₀ := M.vertOf (M.α d₀)
    let u₁ := M.vertOf (M.α (M.σ d₀))
    let u₂ := M.vertOf (M.α (M.σ (M.σ d₀)))
    have hadj01 : M.toSimpleGraph.Adj u₀ u₁ := (triangulation_ring_step_of_faceDeg M hS hface3 d₀).2.2
    have hadj12 : M.toSimpleGraph.Adj u₁ u₂ := (triangulation_ring_step_of_faceDeg M hS hface3 (M.σ d₀)).2.2
    have hadj20 : M.toSimpleGraph.Adj u₂ u₀ := by
      have h := (triangulation_ring_step_of_faceDeg M hS hface3 (M.σ (M.σ d₀))).2.2
      have hfix : M.σ (M.σ (M.σ d₀)) = d₀ := by
        have h3 := horb.2.1
        rw [hm_eq, hm3] at h3
        simpa [pow_succ', Equiv.Perm.mul_apply] using h3
      rwa [hfix] at h
    have hne0 : u₀ ≠ v := (hd₀' ▸ hS.1 d₀).symm
    have hne1 : u₁ ≠ v := by
      have h1v : M.vertOf (M.σ d₀) = v := (M.vertOf_σ d₀).trans hd₀'
      exact (h1v ▸ hS.1 (M.σ d₀)).symm
    have hne2 : u₂ ≠ v := by
      have h2v : M.vertOf (M.σ (M.σ d₀)) = v := by rw [M.vertOf_σ, M.vertOf_σ, hd₀']
      exact (h2v ▸ hS.1 (M.σ (M.σ d₀))).symm
    have hc01 : c u₀ ≠ c u₁ := hprop_rest u₀ u₁ hne0 hne1 hadj01
    have hc12 : c u₁ ≠ c u₂ := hprop_rest u₁ u₂ hne1 hne2 hadj12
    have hc20 : c u₂ ≠ c u₀ := hprop_rest u₂ u₀ hne2 hne0 hadj20
    let used : Finset (Fin k) := {c u₀, c u₁, c u₂}
    have hlt : used.card < k := lt_of_le_of_lt Finset.card_le_three (by omega)
    have hex : ∃ α : Fin k, α ∉ used := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin k)) ⊆ used from fun a _ => hall a)
      rw [Finset.card_univ, Fintype.card_fin] at hle; omega
    obtain ⟨α, hα⟩ := hex
    have hN3 : ∀ u : M.Vertex, M.toSimpleGraph.Adj v u → u = u₀ ∨ u = u₁ ∨ u = u₂ := fun u hu => by
      obtain ⟨⟨i, hi⟩, rfl⟩ := hnbr_pow u hu
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · left; simp [u₀]
      · right; left; simp [u₁]
      · right; right; simp [u₂, pow_succ', Equiv.Perm.mul_apply]
    exact hno ⟨Function.update c v α, extend_acyclicColoring_of_inj_nbrs v c α hc_rest
      (fun u hu heq => by rcases hN3 u hu with rfl | rfl | rfl <;> exact hα (by simp [used, heq]))
      (fun x y hx hy heq => by
        rcases hN3 x hx with rfl | rfl | rfl <;> rcases hN3 y hy with rfl | rfl | rfl
        · rfl
        · exact absurd heq hc01
        · exact absurd heq.symm hc20
        · exact absurd heq.symm hc01
        · rfl
        · exact absurd heq hc12
        · exact absurd heq hc20
        · exact absurd heq.symm hc12
        · rfl)⟩

/-- **Degree-`4` Neighbor Lower Bound on Minimal Planar Triangulations (`∀ k ≥ 5`):**
In any minimal planar triangulation counterexample at `k ≥ 5`, EVERY neighbor `u` of EVERY
degree-`4` vertex `v` has degree `≥ k`! -/
theorem triangulation_deg4_nbrs_ge_k {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hno : ¬ HasAcyclicColoring M.toSimpleGraph k)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasAcyclicColoring M'.toSimpleGraph k)
    {v u : M.Vertex} (hv4 : M.vertexDeg v = 4) (hvu : M.toSimpleGraph.Adj v u) :
    k ≤ M.vertexDeg u := by
  obtain ⟨d₀, hd₀_v, hd₀_u⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hvu
  have horb := orbit_pow_bijection M.σ d₀
  have hdeg0 : M.vertexDeg (M.vertOf d₀) = 4 := hd₀_v ▸ hv4
  let d₁ := M.σ d₀
  let d₂ := M.σ d₁
  let d₃ := M.σ d₂
  have hdv1 : M.vertOf d₁ = v := (M.vertOf_σ d₀).trans hd₀_v
  have hdv2 : M.vertOf d₂ = v := (M.vertOf_σ d₁).trans hdv1
  have hdv3 : M.vertOf d₃ = v := (M.vertOf_σ d₂).trans hdv2
  let u₀ := M.vertOf (M.α d₀)
  let u₁ := M.vertOf (M.α d₁)
  let u₂ := M.vertOf (M.α d₂)
  let u₃ := M.vertOf (M.α d₃)
  have hu0_eq : u₀ = u := hd₀_u
  have hfix4 : M.σ d₃ = d₀ := by
    have h4 := horb.2.1
    change (M.σ ^ M.vertexDeg (M.vertOf d₀)) d₀ = d₀ at h4
    rw [hdeg0] at h4
    simpa [d₁, d₂, d₃, pow_succ', Equiv.Perm.mul_apply] using h4
  have h01 : M.toSimpleGraph.Adj u₀ u₁ := (triangulation_ring_step_of_faceDeg M hS hface3 d₀).2.2
  have h12 : M.toSimpleGraph.Adj u₁ u₂ := (triangulation_ring_step_of_faceDeg M hS hface3 d₁).2.2
  have h23 : M.toSimpleGraph.Adj u₂ u₃ := (triangulation_ring_step_of_faceDeg M hS hface3 d₂).2.2
  have h30 : M.toSimpleGraph.Adj u₃ u₀ := by
    have h := (triangulation_ring_step_of_faceDeg M hS hface3 d₃).2.2
    rwa [hfix4] at h
  have hN4 : ∀ w : M.Vertex, M.toSimpleGraph.Adj v w ↔ w = u₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ := fun w => by
    constructor
    · intro hw
      obtain ⟨d, hdv, hdw⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hw
      obtain ⟨⟨i, hi⟩, hi_eq⟩ := (horb.2.2 d).mp (hdv.trans hd₀_v.symm)
      have hi4 : i < 4 := by change i < M.vertexDeg (M.vertOf d₀) at hi; omega
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · left; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z)) hi_eq.symm)
      · right; left; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z)) (by simpa [d₁] using hi_eq.symm))
      · right; right; left; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z))
          (by simpa [d₁, d₂, pow_succ', Equiv.Perm.mul_apply] using hi_eq.symm))
      · right; right; right; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z))
          (by simpa [d₁, d₂, d₃, pow_succ', Equiv.Perm.mul_apply] using hi_eq.symm))
    · rintro (rfl | rfl | rfl | rfl)
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d₀, hd₀_v, rfl⟩
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d₁, hdv1, rfl⟩
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d₂, hdv2, rfl⟩
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d₃, hdv3, rfl⟩
  have hne_u : ∀ i j : Fin 4, i ≠ j → M.vertOf (M.α ((M.σ ^ i.1) d₀)) ≠ M.vertOf (M.α ((M.σ ^ j.1) d₀)) := by
    intro i j hij hEq
    have hdart_eq : (M.σ ^ i.1) d₀ = (M.σ ^ j.1) d₀ := by
      have hi_v : M.vertOf ((M.σ ^ i.1) d₀) = M.vertOf d₀ :=
        (horb.2.2 _).mpr ⟨⟨i.1, by change i.1 < M.vertexDeg (M.vertOf d₀); omega⟩, rfl⟩
      have hj_v : M.vertOf ((M.σ ^ j.1) d₀) = M.vertOf d₀ :=
        (horb.2.2 _).mpr ⟨⟨j.1, by change j.1 < M.vertexDeg (M.vertOf d₀); omega⟩, rfl⟩
      exact hS.2 _ _ (hi_v.trans hj_v.symm) hEq
    have hfin := horb.1 (a₁ := ⟨i.1, by change i.1 < M.vertexDeg (M.vertOf d₀); omega⟩)
      (a₂ := ⟨j.1, by change j.1 < M.vertexDeg (M.vertOf d₀); omega⟩) hdart_eq
    have hval : (⟨i.1, by change i.1 < M.vertexDeg (M.vertOf d₀); omega⟩ : Fin (orbitSize M.σ (orbitOf M.σ d₀))).1 =
        (⟨j.1, by change j.1 < M.vertexDeg (M.vertOf d₀); omega⟩ : Fin (orbitSize M.σ (orbitOf M.σ d₀))).1 :=
      congrArg Fin.val hfin
    exact hij (Fin.ext hval)
  have hu01 : u₀ ≠ u₁ := by simpa [u₀, u₁, d₁] using hne_u 0 1 (by decide)
  have hu02 : u₀ ≠ u₂ := by simpa [u₀, u₂, d₁, d₂, pow_succ', Equiv.Perm.mul_apply] using hne_u 0 2 (by decide)
  have hu03 : u₀ ≠ u₃ := by simpa [u₀, u₃, d₁, d₂, d₃, pow_succ', Equiv.Perm.mul_apply] using hne_u 0 3 (by decide)
  have hu12 : u₁ ≠ u₂ := by simpa [u₁, u₂, d₁, d₂, pow_succ', Equiv.Perm.mul_apply] using hne_u 1 2 (by decide)
  have hu13 : u₁ ≠ u₃ := by simpa [u₁, u₃, d₁, d₂, d₃, pow_succ', Equiv.Perm.mul_apply] using hne_u 1 3 (by decide)
  have hu23 : u₂ ≠ u₃ := by simpa [u₂, u₃, d₁, d₂, d₃, pow_succ', Equiv.Perm.mul_apply] using hne_u 2 3 (by decide)
  -- Contract edge `d₁` (`v → u₁`), guaranteeing `c u₁ ≠ c u₀, c u₂, c u₃`!
  obtain ⟨c, hc_rest, hc_u1_ne⟩ :=
    planar_contractEdge_acyclic_coloring_of_min M hP hS ihV d₁ (by rw [hdv1, hv4]; omega)
  rw [hdv1] at hc_rest hc_u1_ne
  have hprop_rest : ∀ x y : M.Vertex, x ≠ v → y ≠ v → M.toSimpleGraph.Adj x y → c x ≠ c y :=
    fun x y hx hy hxy => hc_rest.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have hne0v : u₀ ≠ v := (hd₀_v ▸ hS.1 d₀).symm
  have hne1v : u₁ ≠ v := (hdv1 ▸ hS.1 d₁).symm
  have hne2v : u₂ ≠ v := (hdv2 ▸ hS.1 d₂).symm
  have hne3v : u₃ ≠ v := (hdv3 ▸ hS.1 d₃).symm
  have hc10 : c u₁ ≠ c u₀ := hc_u1_ne u₀ ((hN4 u₀).mpr (Or.inl rfl)) hu01
  have hc12 : c u₁ ≠ c u₂ := hc_u1_ne u₂ ((hN4 u₂).mpr (Or.inr (Or.inr (Or.inl rfl)))) hu12.symm
  have hc13 : c u₁ ≠ c u₃ := hc_u1_ne u₃ ((hN4 u₃).mpr (Or.inr (Or.inr (Or.inr rfl)))) hu13.symm
  have hc30 : c u₃ ≠ c u₀ := hprop_rest u₃ u₀ hne3v hne0v h30
  have hc23 : c u₂ ≠ c u₃ := hprop_rest u₂ u₃ hne2v hne3v h23
  -- Must have `c u₀ = c u₂` (otherwise all 4 colors distinct and `k ≥ 5` extends immediately!).
  have hc02 : c u₀ = c u₂ := by
    by_contra hne02
    let used : Finset (Fin k) := {c u₀, c u₁, c u₂, c u₃}
    have hlt : used.card < k := by
      have h4 : used.card ≤ 4 := by
        calc used.card ≤ ({c u₁, c u₂, c u₃} : Finset (Fin k)).card + 1 := Finset.card_insert_le _ _
          _ ≤ 3 + 1 := Nat.add_le_add_right Finset.card_le_three 1
      omega
    have hex : ∃ α : Fin k, α ∉ used := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin k)) ⊆ used from fun a _ => hall a)
      rw [Finset.card_univ, Fintype.card_fin] at hle; omega
    obtain ⟨α, hα⟩ := hex
    exact hno ⟨Function.update c v α, extend_acyclicColoring_of_inj_nbrs v c α hc_rest
      (fun w hw heq => by rcases (hN4 w).mp hw with rfl | rfl | rfl | rfl <;> exact hα (by simp [used, heq]))
      (fun x y hx hy heq => by
        rcases (hN4 x).mp hx with rfl | rfl | rfl | rfl <;> rcases (hN4 y).mp hy with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd heq.symm hc10
        · exact absurd heq hne02
        · exact absurd heq.symm hc30
        · exact absurd heq hc10
        · rfl
        · exact absurd heq hc12
        · exact absurd heq hc13
        · exact absurd heq.symm hne02
        · exact absurd heq.symm hc12
        · rfl
        · exact absurd heq hc23
        · exact absurd heq hc30
        · exact absurd heq.symm hc13
        · exact absurd heq.symm hc23
        · rfl)⟩
  -- Every color `α ∈ Fin k \ {c u₀}` must appear on `N_{G-v}(u₀)`!
  let N0 : Finset M.Vertex := Finset.univ.filter fun w => w ≠ v ∧ M.toSimpleGraph.Adj u₀ w
  have hcover : (Finset.univ : Finset (Fin k)).erase (c u₀) ⊆ N0.image c := by
    intro α hα
    have hα0 : α ≠ c u₀ := (Finset.mem_erase.mp hα).1
    by_cases hα1 : α = c u₁
    · rw [hα1]; exact Finset.mem_image.mpr ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1v, h01⟩, rfl⟩
    · by_cases hα3 : α = c u₃
      · rw [hα3]; exact Finset.mem_image.mpr ⟨u₃, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne3v, h30.symm⟩, rfl⟩
      · by_contra hnot_in
        have hno_u0 : ∀ w : M.Vertex, w ≠ v → M.toSimpleGraph.Adj u₀ w → c w ≠ α := fun w hw hadj hcw =>
          hnot_in (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw⟩)
        have hno_path : ¬ BichromReachAvoid M.toSimpleGraph c v α (c u₀) u₀ u₂ :=
          not_bichromReachAvoid_of_no_nbr_color hprop_rest hu02 hα0.symm hno_u0
        refine hno ⟨Function.update c v α, extend_acyclicColoring_vertex v c α hc_rest ?_ ?_⟩
        · intro w hw heq
          rcases (hN4 w).mp hw with rfl | rfl | rfl | rfl
          · exact hα0 heq.symm
          · exact hα1 heq.symm
          · exact hα0 (hc02.trans heq).symm
          · exact hα3 heq.symm
        · intro x y hxy hx hy hsame
          have hpair : (x = u₀ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₀) := by
            rcases (hN4 x).mp hx with rfl | rfl | rfl | rfl <;> rcases (hN4 y).mp hy with rfl | rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact absurd hsame.symm hc10
            · exact Or.inl ⟨rfl, rfl⟩
            · exact absurd hsame.symm hc30
            · exact absurd hsame hc10
            · exact absurd rfl hxy
            · exact absurd hsame hc12
            · exact absurd hsame hc13
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd hsame.symm hc12
            · exact absurd rfl hxy
            · exact absurd hsame hc23
            · exact absurd hsame hc30
            · exact absurd hsame.symm hc13
            · exact absurd hsame.symm hc23
            · exact absurd rfl hxy
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hno_path
          · intro hr; rw [← hc02] at hr; exact hno_path hr.symm
  have hcard_le : k - 1 ≤ N0.card := by
    have h1 := Finset.card_le_card hcover
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans Finset.card_image_le
  have hN0_sub : N0 ⊆ (Finset.univ.filter fun w => M.toSimpleGraph.Adj u₀ w).erase v := fun w hw => by
    rcases Finset.mem_filter.mp hw with ⟨_, hwv, huw⟩
    exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩
  have hN0_le : N0.card ≤ M.vertexDeg u₀ - 1 := by
    have h1 := Finset.card_le_card hN0_sub
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu0_eq ▸ hvu).symm⟩)] at h1
    have h2 : (Finset.univ.filter fun w => M.toSimpleGraph.Adj u₀ w).card = M.vertexDeg u₀ := by
      rw [vertexDeg_eq_undirDeg M hS u₀]; unfold undirDeg; congr 1
    omega
  rw [← hu0_eq]; omega

/-- **Planar Jordan Non-Crossing Lemma for Bichromatic Paths Around a `5`-Vertex:**
Around any degree-`5` vertex `v` (`u₀, u₁, u₂, u₃, u₄`) of a connected simple planar map `M`,
if `c u₁ = c u₃ = a` and `c u₂ = c u₄ = b` (`a ≠ b`), then for any two distinct colors
`α ≠ β` outside `{a, b}`, it is impossible for `M - v` to contain BOTH an `(α, a)`-path from
`u₁` to `u₃` AND a `(β, b)`-path from `u₂` to `u₄`! -/
theorem bichrom_jordan_no_cross {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (d₀ : D) (hv5 : M.vertexDeg (M.vertOf d₀) = 5)
    {k : ℕ} (c : M.Vertex → Fin k) {a b α β : Fin k}
    (hab : a ≠ b) (_hαa : α ≠ a) (hαb : α ≠ b) (hβa : β ≠ a) (_hβb : β ≠ b) (hαβ : α ≠ β)
    (hc1 : c (M.vertOf (M.α (M.σ d₀))) = a)
    (hc2 : c (M.vertOf (M.α ((M.σ ^ 2) d₀))) = b)
    (_hc3 : c (M.vertOf (M.α ((M.σ ^ 3) d₀))) = a)
    (hc4 : c (M.vertOf (M.α ((M.σ ^ 4) d₀))) = b) :
    ¬ (BichromReachAvoid M.toSimpleGraph c (M.vertOf d₀) α a
          (M.vertOf (M.α (M.σ d₀))) (M.vertOf (M.α ((M.σ ^ 3) d₀))) ∧
       BichromReachAvoid M.toSimpleGraph c (M.vertOf d₀) β b
          (M.vertOf (M.α ((M.σ ^ 2) d₀))) (M.vertOf (M.α ((M.σ ^ 4) d₀)))) := by
  rintro ⟨hr13, hr24⟩
  let v := M.vertOf d₀
  let d₁ := M.σ d₀
  let d₂ := (M.σ ^ 2) d₀
  let d₃ := (M.σ ^ 3) d₀
  let d₄ := (M.σ ^ 4) d₀
  let u₁ := M.vertOf (M.α d₁)
  let u₂ := M.vertOf (M.α d₂)
  let u₃ := M.vertOf (M.α d₃)
  let u₄ := M.vertOf (M.α d₄)
  have hv5' : M.vertexDeg v = 5 := hv5
  have horb := orbit_pow_bijection M.σ d₀
  have hdv : ∀ i : ℕ, M.vertOf ((M.σ ^ i) d₀) = v := fun i => by
    induction i with
    | zero => simp [v]
    | succ i ihi => rw [pow_succ', Equiv.Perm.mul_apply, M.vertOf_σ, ihi]
  have hd_inj : ∀ i j : Fin 5, i ≠ j → (M.σ ^ i.1) d₀ ≠ (M.σ ^ j.1) d₀ := fun i j hij hEq => by
    have h := horb.1 (a₁ := ⟨i.1, by change i.1 < M.vertexDeg v; omega⟩)
      (a₂ := ⟨j.1, by change j.1 < M.vertexDeg v; omega⟩) hEq
    have hval : (⟨i.1, by change i.1 < M.vertexDeg v; omega⟩ : Fin (orbitSize M.σ (orbitOf M.σ d₀))).1 =
        (⟨j.1, by change j.1 < M.vertexDeg v; omega⟩ : Fin (orbitSize M.σ (orbitOf M.σ d₀))).1 :=
      congrArg Fin.val h
    exact hij (Fin.ext hval)
  have hu13 : u₁ ≠ u₃ := fun h => by
    have hdart := hS.2 d₁ d₃ ((hdv 1).trans (hdv 3).symm) h
    exact hd_inj 1 3 (by decide) (by simpa [d₁, d₃] using hdart)
  have hu1v : u₁ ≠ v := (hdv 1 ▸ hS.1 d₁).symm
  have hu3v : u₃ ≠ v := (hdv 3 ▸ hS.1 d₃).symm
  -- Extract a shortest vertex list `l` from `u₁` to `u₃` in `G - v` with colors in `{α, a}`.
  have hex_path : ∀ {x y : M.Vertex}, BichromReachAvoid M.toSimpleGraph c v α a x y →
      x ≠ v → (c x = α ∨ c x = a) →
      ∃ l : List M.Vertex, ∃ (hl1 : 1 ≤ l.length),
        l[0]'(by omega) = x ∧ l[l.length - 1]'(by omega) = y ∧
        (∀ w ∈ l, w ≠ v ∧ (c w = α ∨ c w = a)) ∧
        (∀ i : ℕ, (hi : i + 1 < l.length) → M.toSimpleGraph.Adj (l[i]'(by omega)) (l[i + 1]'hi)) := by
    intro x y hr hxv hcx
    induction hr with
    | refl =>
      exact ⟨[x], by simp, rfl, rfl, fun w hw => by rw [List.mem_singleton.mp hw]; exact ⟨hxv, hcx⟩,
        fun _ hi => by simp at hi⟩
    | @tail y₁ z _ hstep ih =>
      obtain ⟨l, hl1, h0, hlast, hmem, hst⟩ := ih
      refine ⟨l ++ [z], by simp, ?_, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left (by omega)]; exact h0
      · rw [List.getElem_append_right (by simp)]; simp
      · intro w hw
        rcases List.mem_append.mp hw with h1 | h2
        · exact hmem w h1
        · rw [List.mem_singleton.mp h2]; exact ⟨hstep.2.1, hstep.2.2.2.2⟩
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < l.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact hst i hlt
        · have hi_eq : i = l.length - 1 := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have h0' : i + 1 - l.length = 0 := by omega
          simp only [h0', List.getElem_singleton]
          have hli : l[i]'(by omega) = y₁ := by rw [← hlast]; congr 1
          rw [hli]; exact hstep.2.2.1
  have hex_len : ∃ L : ℕ, ∃ (hL1 : 1 ≤ L), ∃ l : List M.Vertex, ∃ (hlen : l.length = L),
      l[0]'(by omega) = u₁ ∧ l[L - 1]'(by omega) = u₃ ∧
      (∀ w ∈ l, w ≠ v ∧ (c w = α ∨ c w = a)) ∧
      (∀ i : ℕ, (hi : i + 1 < L) → M.toSimpleGraph.Adj (l[i]'(by omega)) (l[i + 1]'(by omega))) := by
    obtain ⟨l, hl1, h0, hlast, hmem, hst⟩ := hex_path hr13 hu1v (Or.inr hc1)
    exact ⟨l.length, hl1, l, rfl, h0, hlast, hmem, hst⟩
  let L := Nat.find hex_len
  rcases Nat.find_spec hex_len with ⟨hL1, l, hlen, hl0, hlLast, hlMem, hlStep⟩
  have hL1' : 1 ≤ L := hL1
  have hlen_L : l.length = L := hlen
  have hlLast' : l[L - 1]'(by omega) = u₃ := hlLast
  have hlStep' : ∀ i : ℕ, (hi : i + 1 < L) → M.toSimpleGraph.Adj (l[i]'(by omega)) (l[i + 1]'(by omega)) := hlStep
  have hL2 : 2 ≤ L := by
    by_contra hlt2
    have hL1_eq : L = 1 := by omega
    have hidx : l[L - 1]'(by omega) = l[0]'(by omega) := by congr 1; omega
    exact hu13 (hl0.symm.trans (hidx.symm.trans hlLast'))
  have hnodup : l.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    have hval : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    have hlt_case : ∀ (p q : Fin l.length), p.1 < q.1 → l[p.1]'p.2 = l[q.1]'q.2 → False := by
      intro p q hpq hpq_eq
      let l' : List M.Vertex := l.take p.1 ++ l.drop q.1
      have hlp : p.1 < L := by have := p.2; omega
      have hlq : q.1 < L := by have := q.2; omega
      have htake_len : (l.take p.1).length = p.1 := by
        rw [List.length_take]; exact Nat.min_eq_left (le_of_lt p.2)
      have hdrop_len : (l.drop q.1).length = L - q.1 := by
        rw [List.length_drop]; omega
      have hlen' : l'.length = p.1 + (L - q.1) := by
        rw [List.length_append, htake_len, hdrop_len]
      have hltL : l'.length < L := by omega
      have hpos' : 1 ≤ l'.length := by omega
      refine Nat.find_min hex_len hltL ⟨hpos', l', rfl, ?_, ?_, ?_, ?_⟩
      · by_cases hp0 : p.1 = 0
        · rw [List.getElem_append_right (by rw [htake_len]; omega)]
          simp only [hp0, List.getElem_drop]
          have h0q : l[q.1]'q.2 = l[0]'(by omega) := hpq_eq.symm.trans (by congr 1)
          exact (by congr 1 : l[q.1 + (0 - (l.take 0).length)]'(by omega) = l[q.1]'q.2).trans (h0q.trans hl0)
        · rw [List.getElem_append_left (by rw [htake_len]; omega)]
          simp only [List.getElem_take]; exact hl0
      · rw [List.getElem_append_right (by rw [htake_len]; omega)]
        simp only [htake_len, List.getElem_drop]
        have hidx : q.1 + (l'.length - 1 - p.1) = L - 1 := by omega
        exact (by congr 1 : l[q.1 + (l'.length - 1 - p.1)]'(by omega) = l[L - 1]'(by omega)).trans hlLast'
      · intro w hw
        rcases List.mem_append.mp hw with h1 | h2
        · exact hlMem w (List.mem_of_mem_take h1)
        · exact hlMem w (List.mem_of_mem_drop h2)
      · intro r hr
        by_cases hr1 : r + 1 < p.1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          simp only [List.getElem_take]; exact hlStep' r (by omega)
        · by_cases hr2 : r + 1 = p.1
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [List.getElem_take, htake_len, hr2, Nat.sub_self, List.getElem_drop, Nat.add_zero]
            have hstep' := hlStep' r (by omega)
            have hmid : l[r + 1]'(by omega) = l[q.1]'q.2 :=
              (by congr 1 : l[r + 1]'(by omega) = l[p.1]'p.2).trans hpq_eq
            rwa [hmid] at hstep'
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp only [htake_len, List.getElem_drop]
            have hidx : q.1 + (r + 1 - p.1) = q.1 + (r - p.1) + 1 := by omega
            have hstep' := hlStep' (q.1 + (r - p.1)) (by omega)
            have heq_elem : l[q.1 + (r - p.1) + 1]'(by omega) = l[q.1 + (r + 1 - p.1)]'(by omega) := by
              congr 1; omega
            exact heq_elem ▸ hstep'
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact hlt_case i j hlt hij
    · exact hlt_case j i hgt hij.symm
  -- Build the simple dart cycle `cyc : Fin (L + 1) → D`: `d₁`, then `l[0]→l[1]→…→l[L-1]`, then `M.α d₃`!
  have hex_edge : ∀ i : ℕ, (hi : i + 1 < L) →
      ∃ d : D, M.vertOf d = l[i]'(by omega) ∧ M.vertOf (M.α d) = l[i + 1]'(by omega) :=
    fun i hi => (M.toSimpleGraph_adj_iff_of_simple hS).mp (hlStep' i hi)
  let cyc : Fin (L + 1) → D := fun i =>
    if h0 : i.1 = 0 then d₁
    else if hlt : i.1 < L then (hex_edge (i.1 - 1) (by omega)).choose
    else M.α d₃
  have hcyc_v : ∀ i : Fin (L + 1),
      M.vertOf (cyc i) = if h0 : i.1 = 0 then v else l[i.1 - 1]'(by have := i.2; omega) := fun i => by
    dsimp only [cyc]
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceDIte]; exact hdv 1
    · by_cases hlt : i.1 < L
      · simp only [h0, hlt, ↓reduceDIte]; exact (hex_edge (i.1 - 1) (by omega)).choose_spec.1
      · have hiL : i.1 = L := by have := i.2; omega
        simp only [h0, hlt, ↓reduceDIte]
        change u₃ = l[i.1 - 1]'(by have := i.2; omega)
        rw [← hlLast']; congr 1; omega
  have hcyc_step : ∀ i : Fin (L + 1),
      M.vertOf (M.α (cyc i)) = M.vertOf (cyc ⟨(i.1 + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩) := fun i => by
    rw [hcyc_v ⟨(i.1 + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩]
    by_cases h0 : i.1 = 0
    · have hmod : (i.1 + 1) % (L + 1) = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      have h10 : (1 : ℕ) ≠ 0 := by omega
      dsimp only [cyc]
      rw [dite_eq_left h0, dite_eq_right (by rw [hmod]; exact h10)]
      change u₁ = l[(i.1 + 1) % (L + 1) - 1]'(by omega)
      rw [← hl0]; congr 1; omega
    · by_cases hlt : i.1 < L
      · have hmod : (i.1 + 1) % (L + 1) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [cyc]
        rw [dite_eq_right h0, dite_eq_left hlt, dite_eq_right (by rw [hmod]; omega)]
        have hspec := (hex_edge (i.1 - 1) (by omega)).choose_spec.2
        exact hspec.trans (by congr 1; omega)
      · have hiL : i.1 = L := by have := i.2; omega
        have hmod : (i.1 + 1) % (L + 1) = 0 := by rw [hiL, Nat.mod_self]
        dsimp only [cyc]
        rw [dite_eq_right h0, dite_eq_right hlt, dite_eq_left hmod, M.α_invol]
        exact hdv 3
  have hcyc_inj : Function.Injective fun i : Fin (L + 1) => M.vertOf (cyc i) := fun i j hEq => by
    dsimp only at hEq
    rw [hcyc_v i, hcyc_v j] at hEq
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · simp only [hi0, hj0, ↓reduceDIte] at hEq
      exact absurd hEq.symm (hlMem _ (List.getElem_mem _)).1
    · simp only [hi0, hj0, ↓reduceDIte] at hEq
      exact absurd hEq (hlMem _ (List.getElem_mem _)).1
    · simp only [hi0, hj0, ↓reduceDIte] at hEq
      have h := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i.1 - 1, by have := i.2; omega⟩) (a₂ := ⟨j.1 - 1, by have := j.2; omega⟩) hEq
      have hval : (⟨i.1 - 1, by have := i.2; omega⟩ : Fin l.length).1 =
          (⟨j.1 - 1, by have := j.2; omega⟩ : Fin l.length).1 := congrArg Fin.val h
      dsimp only at hval
      exact Fin.ext (by omega)
  have hcyc_no_opp : ∀ i j : Fin (L + 1), cyc i ≠ M.α (cyc j) := fun i j hEq => by
    have h1 : M.vertOf (cyc i) = M.vertOf (M.α (cyc j)) := congrArg M.vertOf hEq
    have h2 : M.vertOf (M.α (cyc i)) = M.vertOf (cyc j) := by
      have := congrArg (fun z => M.vertOf (M.α z)) hEq; rwa [M.α_invol] at this
    rw [hcyc_step j] at h1
    rw [hcyc_step i] at h2
    have hi_eq : i = ⟨(j.1 + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ := hcyc_inj h1
    have hj_eq : j = ⟨(i.1 + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ := (hcyc_inj h2).symm
    have hsum : (j.1 + 2) % (L + 1) = j.1 := by
      have hv1 : i.1 = (j.1 + 1) % (L + 1) := congrArg Fin.val hi_eq
      have hv2 : j.1 = (i.1 + 1) % (L + 1) := congrArg Fin.val hj_eq
      rw [hv1, Nat.mod_add_mod, add_assoc] at hv2
      exact hv2.symm
    have hj_lt := j.2
    by_cases hlt2 : j.1 + 2 < L + 1
    · rw [Nat.mod_eq_of_lt hlt2] at hsum; omega
    · have hsub : (j.1 + 2) % (L + 1) = j.1 + 2 - (L + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hsum; omega
  -- Apply algebraic Jordan separation to `cyc`!
  obtain ⟨U, hU_cyc, hU_edge, hU_vert, hU_sep⟩ :=
    simple_dicycle_dual_dicut_separation M hconn hP (m := L + 1) (by omega) cyc hcyc_step hcyc_inj hcyc_no_opp
  -- Locate `u₂` inside `U` and `u₄` outside `U`!
  have hcyc0 : cyc ⟨0, by omega⟩ = d₁ := by simp [cyc]
  have hcycL : cyc ⟨L, by omega⟩ = M.α d₃ := by
    dsimp only [cyc]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hf_d1 : M.faceOf d₁ ∈ U := hcyc0 ▸ (hU_cyc ⟨0, by omega⟩).1
  have hf_d3 : M.faceOf d₃ ∉ U := by
    have h := (hU_cyc ⟨L, by omega⟩).2
    rw [hcycL, M.α_invol] at h; exact h
  have hf_u2 : M.faceOf (M.α d₂) ∈ U := by
    have hstep2 : d₂ = M.σ d₁ := by simp [d₁, d₂, pow_succ', Equiv.Perm.mul_apply]
    rw [hstep2, M.faceOf_α_σ]; exact hf_d1
  have hf_u4 : M.faceOf (M.α d₄) ∉ U := by
    have hstep4 : d₄ = M.σ d₃ := by simp [d₃, d₄, pow_succ', Equiv.Perm.mul_apply]
    rw [hstep4, M.faceOf_α_σ]; exact hf_d3
  -- No vertex with `x ≠ v` and `c x ∈ {β, b}` can lie on `cyc`!
  have hnot_on_cyc : ∀ x : M.Vertex, x ≠ v → (c x = β ∨ c x = b) →
      ∀ t : Fin (L + 1), x ≠ M.vertOf (cyc t) := by
    intro x hxv hcx t hEq
    rw [hcyc_v t] at hEq
    by_cases ht0 : t.1 = 0
    · simp only [ht0, ↓reduceDIte] at hEq; exact hxv hEq
    · simp only [ht0, ↓reduceDIte] at hEq
      have hct := (hlMem (l[t.1 - 1]'(by have := t.2; omega)) (List.getElem_mem (by have := t.2; omega))).2
      rw [← hEq] at hct
      rcases hcx with hcx | hcx <;> rcases hct with hct | hct
      · exact hαβ (hct.symm.trans hcx)
      · exact hβa (hcx.symm.trans hct)
      · exact hαb (hct.symm.trans hcx)
      · exact hab (hct.symm.trans hcx)
  -- Walk along `hr24` from `u₂` to `u₄`: every reached vertex has an incident face in `U`!
  have hreach_inU : ∀ {x y : M.Vertex}, BichromReachAvoid M.toSimpleGraph c v β b x y →
      (∃ dx : D, M.vertOf dx = x ∧ M.faceOf dx ∈ U) →
      x ≠ v → (c x = β ∨ c x = b) →
      ∃ dy : D, M.vertOf dy = y ∧ M.faceOf dy ∈ U := by
    intro x y hr hxU hxv hcx
    induction hr with
    | refl => exact hxU
    | @tail y₁ z _ hstep ih =>
      obtain ⟨dy₁, hdy1_v, hdy1_f⟩ := ih
      obtain ⟨dz, hdz_v⟩ := orbitOf_surjective M.σ z
      have hdz_v' : M.vertOf dz = z := hdz_v
      refine ⟨dz, hdz_v', ?_⟩
      by_contra hdz_notU
      have hno := (hU_sep dy₁ dz
        (fun t => hdy1_v.symm ▸ hnot_on_cyc y₁ hstep.1 hstep.2.2.2.1 t)
        (fun t => hdz_v'.symm ▸ hnot_on_cyc z hstep.2.1 hstep.2.2.2.2 t) hdy1_f hdz_notU).2
      rw [hdy1_v, hdz_v'] at hno
      exact hno hstep.2.2.1
  have hu2v : u₂ ≠ v := (hdv 2 ▸ hS.1 d₂).symm
  have hu4v : u₄ ≠ v := (hdv 4 ▸ hS.1 d₄).symm
  obtain ⟨d4', hd4'_v, hd4'_f⟩ := hreach_inU hr24 ⟨M.α d₂, rfl, hf_u2⟩ hu2v (Or.inr hc2)
  exact hf_u4 ((hU_vert d4' (M.α d₄) hd4'_v (fun t => hd4'_v.symm ▸ hnot_on_cyc u₄ hu4v (Or.inr hc4) t)).mp hd4'_f)

/-- **All-`k` Degree-`5` Ring Theorem on Minimal Planar Triangulations (`∀ k ≥ 6`):**
In any connected simple planar triangulation minimal counterexample at `k ≥ 6`, around ANY
degree-`5` vertex `v = M.vertOf d₀` with cyclic neighbors `u i = M.vertOf (M.α ((M.σ ^ i) d₀))`,
at least one of the three pairs `(u 1, u 3)`, `(u 2, u 4)`, `(u 1, u 4)` has BOTH degrees `≥ k - 1`
and AT LEAST ONE degree `≥ k`! -/
theorem triangulation_deg5_ring_theorem {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    {k : ℕ} (hk6 : 6 ≤ k)
    (hno : ¬ HasAcyclicColoring M.toSimpleGraph k)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasAcyclicColoring M'.toSimpleGraph k)
    (d₀ : D) (hv5 : M.vertexDeg (M.vertOf d₀) = 5) :
    let u : ℕ → M.Vertex := fun i => M.vertOf (M.α ((M.σ ^ i) d₀))
    (k - 1 ≤ M.vertexDeg (u 1) ∧ k - 1 ≤ M.vertexDeg (u 3) ∧ (k ≤ M.vertexDeg (u 1) ∨ k ≤ M.vertexDeg (u 3))) ∨
    (k - 1 ≤ M.vertexDeg (u 2) ∧ k - 1 ≤ M.vertexDeg (u 4) ∧ (k ≤ M.vertexDeg (u 2) ∨ k ≤ M.vertexDeg (u 4))) ∨
    (k - 1 ≤ M.vertexDeg (u 1) ∧ k - 1 ≤ M.vertexDeg (u 4) ∧ (k ≤ M.vertexDeg (u 1) ∨ k ≤ M.vertexDeg (u 4))) := by
  intro u
  let v := M.vertOf d₀
  have hv5' : M.vertexDeg v = 5 := hv5
  have horb := orbit_pow_bijection M.σ d₀
  have hdv : ∀ i : ℕ, M.vertOf ((M.σ ^ i) d₀) = v := fun i => by
    induction i with
    | zero => simp [v]
    | succ i ihi => rw [pow_succ', Equiv.Perm.mul_apply, M.vertOf_σ, ihi]
  have hfix5 : (M.σ ^ 5) d₀ = d₀ := by
    have h := horb.2.1; change (M.σ ^ M.vertexDeg v) d₀ = d₀ at h; rwa [hv5'] at h
  have hadj_ring : ∀ i : ℕ, M.toSimpleGraph.Adj (u i) (u (i + 1)) := fun i => by
    dsimp only [u]; rw [pow_succ', Equiv.Perm.mul_apply]
    exact (triangulation_ring_step_of_faceDeg M hS hface3 ((M.σ ^ i) d₀)).2.2
  have h01 : M.toSimpleGraph.Adj (u 0) (u 1) := hadj_ring 0
  have h12 : M.toSimpleGraph.Adj (u 1) (u 2) := hadj_ring 1
  have h23 : M.toSimpleGraph.Adj (u 2) (u 3) := hadj_ring 2
  have h34 : M.toSimpleGraph.Adj (u 3) (u 4) := hadj_ring 3
  have h40 : M.toSimpleGraph.Adj (u 4) (u 0) := by
    have h := hadj_ring 4; dsimp only [u] at h ⊢; rw [hfix5] at h; simpa using h
  have hne_u : ∀ i j : Fin 5, i ≠ j → u i.1 ≠ u j.1 := fun i j hij hEq => by
    have hdart := hS.2 ((M.σ ^ i.1) d₀) ((M.σ ^ j.1) d₀) ((hdv i.1).trans (hdv j.1).symm) hEq
    have h := horb.1 (a₁ := ⟨i.1, by change i.1 < M.vertexDeg v; omega⟩)
      (a₂ := ⟨j.1, by change j.1 < M.vertexDeg v; omega⟩) hdart
    have hval : (⟨i.1, by change i.1 < M.vertexDeg v; omega⟩ : Fin (orbitSize M.σ (orbitOf M.σ d₀))).1 =
        (⟨j.1, by change j.1 < M.vertexDeg v; omega⟩ : Fin (orbitSize M.σ (orbitOf M.σ d₀))).1 :=
      congrArg Fin.val h
    exact hij (Fin.ext hval)
  have hvu : ∀ i : ℕ, M.toSimpleGraph.Adj v (u i) := fun i =>
    (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ i) d₀, hdv i, rfl⟩
  have hN5 : ∀ w : M.Vertex, M.toSimpleGraph.Adj v w ↔
      w = u 0 ∨ w = u 1 ∨ w = u 2 ∨ w = u 3 ∨ w = u 4 := fun w => by
    constructor
    · intro hw
      obtain ⟨d, hdv', hdw⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hw
      obtain ⟨⟨i, hi⟩, hi_eq⟩ := (horb.2.2 d).mp hdv'
      have hi5 : i < 5 := by change i < M.vertexDeg v at hi; omega
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · left; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z)) hi_eq.symm)
      · right; left; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z)) hi_eq.symm)
      · right; right; left; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z)) hi_eq.symm)
      · right; right; right; left; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z)) hi_eq.symm)
      · right; right; right; right; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z)) hi_eq.symm)
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact hvu _
  -- Contract edge `d₀` (`v → u 0`), guaranteeing `c (u 0) ≠ c (u 1), c (u 2), c (u 3), c (u 4)`!
  obtain ⟨c, hc_rest, hc_u0_ne⟩ :=
    planar_contractEdge_acyclic_coloring_of_min M hP hS ihV d₀ (by rw [hv5]; omega)
  have hprop_rest : ∀ x y : M.Vertex, x ≠ v → y ≠ v → M.toSimpleGraph.Adj x y → c x ≠ c y :=
    fun x y hx hy hxy => hc_rest.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have hnev : ∀ i : ℕ, u i ≠ v := fun i => (hvu i).ne.symm
  have hc01 : c (u 0) ≠ c (u 1) := by simpa [u] using hc_u0_ne (u 1) (hvu 1) (hne_u 1 0 (by decide))
  have hc02 : c (u 0) ≠ c (u 2) := by simpa [u] using hc_u0_ne (u 2) (hvu 2) (hne_u 2 0 (by decide))
  have hc03 : c (u 0) ≠ c (u 3) := by simpa [u] using hc_u0_ne (u 3) (hvu 3) (hne_u 3 0 (by decide))
  have hc04 : c (u 0) ≠ c (u 4) := by simpa [u] using hc_u0_ne (u 4) (hvu 4) (hne_u 4 0 (by decide))
  have hc12 : c (u 1) ≠ c (u 2) := hprop_rest _ _ (hnev 1) (hnev 2) h12
  have hc23 : c (u 2) ≠ c (u 3) := hprop_rest _ _ (hnev 2) (hnev 3) h23
  have hc34 : c (u 3) ≠ c (u 4) := hprop_rest _ _ (hnev 3) (hnev 4) h34
  let Nrest : M.Vertex → Finset M.Vertex := fun x =>
    Finset.univ.filter fun w => w ≠ v ∧ M.toSimpleGraph.Adj x w
  have hNrest_card : ∀ i : ℕ, (Nrest (u i)).card = M.vertexDeg (u i) - 1 := fun i => by
    have heq : Nrest (u i) = (Finset.univ.filter fun w => M.toSimpleGraph.Adj (u i) w).erase v := by
      ext w; simp [Nrest]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hvu i).symm⟩)]
    have hdeg : (Finset.univ.filter fun w => M.toSimpleGraph.Adj (u i) w).card = M.vertexDeg (u i) := by
      rw [vertexDeg_eq_undirDeg M hS (u i)]; unfold undirDeg; congr 1
    rw [hdeg]
  -- Reusable helper for any single-repeat pattern `{p, q}` with the other 3 ring vertices `r, s, t`
  -- having pairwise distinct colors (`c p = c q = a`, `c r, c s, c t` distinct and `≠ a`),
  -- where `p` is adjacent to `r, s` and `q` is adjacent to `s, t` (or `r, t`) on the ring!
  have hsingle_pair : ∀ (p q r s t : M.Vertex),
      p ≠ q → p ≠ r → p ≠ s → p ≠ t → q ≠ r → q ≠ s → q ≠ t →
      M.toSimpleGraph.Adj v p → M.toSimpleGraph.Adj v q →
      M.toSimpleGraph.Adj v r → M.toSimpleGraph.Adj v s → M.toSimpleGraph.Adj v t →
      (∀ w : M.Vertex, M.toSimpleGraph.Adj v w ↔ w = p ∨ w = q ∨ w = r ∨ w = s ∨ w = t) →
      c p = c q → c p ≠ c r → c p ≠ c s → c p ≠ c t →
      c r ≠ c s → c r ≠ c t → c s ≠ c t →
      M.toSimpleGraph.Adj p r → M.toSimpleGraph.Adj p s →
      M.toSimpleGraph.Adj q s → M.toSimpleGraph.Adj q t →
      (Nrest p).card = M.vertexDeg p - 1 → (Nrest q).card = M.vertexDeg q - 1 →
      k - 1 ≤ M.vertexDeg p ∧ k - 1 ≤ M.vertexDeg q ∧ (k ≤ M.vertexDeg p ∨ k ≤ M.vertexDeg q) := by
    intro p q r s t hpq hpr hps hpt hqr hqs hqt hvp hvq hvr hvs hvt hN'
      hcpq hcpr hcps hcpt hcrs hcrt hcst hAdj_pr hAdj_ps hAdj_qs hAdj_qt hNp_card hNq_card
    have hnpv : p ≠ v := hvp.ne.symm
    have hnqv : q ≠ v := hvq.ne.symm
    have hnrv : r ≠ v := hvr.ne.symm
    have hnsv : s ≠ v := hvs.ne.symm
    have hntv : t ≠ v := hvt.ne.symm
    let R : Finset (Fin k) := ((((Finset.univ : Finset (Fin k)).erase (c p)).erase (c r)).erase (c s)).erase (c t)
    have hR_card : R.card = k - 4 := by
      have ht_in : c t ∈ (((Finset.univ : Finset (Fin k)).erase (c p)).erase (c r)).erase (c s) :=
        Finset.mem_erase.mpr ⟨hcst.symm, Finset.mem_erase.mpr ⟨hcrt.symm, Finset.mem_erase.mpr ⟨hcpt.symm, Finset.mem_univ _⟩⟩⟩
      have hs_in : c s ∈ ((Finset.univ : Finset (Fin k)).erase (c p)).erase (c r) :=
        Finset.mem_erase.mpr ⟨hcrs.symm, Finset.mem_erase.mpr ⟨hcps.symm, Finset.mem_univ _⟩⟩
      have hr_in : c r ∈ (Finset.univ : Finset (Fin k)).erase (c p) :=
        Finset.mem_erase.mpr ⟨hcpr.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem ht_in, Finset.card_erase_of_mem hs_in, Finset.card_erase_of_mem hr_in,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    -- Every `α ∈ R` MUST appear in BOTH `(Nrest p).image c` AND `(Nrest q).image c`!
    have hR_in : ∀ α ∈ R, α ∈ (Nrest p).image c ∧ α ∈ (Nrest q).image c := by
      intro α hα
      have hαt : α ≠ c t := (Finset.mem_erase.mp hα).1
      have hαs : α ≠ c s := (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).1
      have hαr : α ≠ c r := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).2).1
      have hαp : α ≠ c p := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).2).2).1
      have hmust_reach : BichromReachAvoid M.toSimpleGraph c v α (c p) p q := by
        by_contra hno_reach
        refine hno ⟨Function.update c v α, extend_acyclicColoring_vertex v c α hc_rest ?_ ?_⟩
        · intro w hw heq
          rcases (hN' w).mp hw with rfl | rfl | rfl | rfl | rfl
          · exact hαp heq.symm
          · exact hαp (hcpq.trans heq).symm
          · exact hαr heq.symm
          · exact hαs heq.symm
          · exact hαt heq.symm
        · intro x y hxy hx hy hsame
          have hpair : (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
            rcases (hN' x).mp hx with rfl | rfl | rfl | rfl | rfl <;>
            rcases (hN' y).mp hy with rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact Or.inl ⟨rfl, rfl⟩
            · exact absurd hsame hcpr
            · exact absurd hsame hcps
            · exact absurd hsame hcpt
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hxy
            · exact absurd (hcpq.trans hsame) hcpr
            · exact absurd (hcpq.trans hsame) hcps
            · exact absurd (hcpq.trans hsame) hcpt
            · exact absurd hsame.symm hcpr
            · exact absurd (hcpq.trans hsame.symm) hcpr
            · exact absurd rfl hxy
            · exact absurd hsame hcrs
            · exact absurd hsame hcrt
            · exact absurd hsame.symm hcps
            · exact absurd (hcpq.trans hsame.symm) hcps
            · exact absurd hsame.symm hcrs
            · exact absurd rfl hxy
            · exact absurd hsame hcst
            · exact absurd hsame.symm hcpt
            · exact absurd (hcpq.trans hsame.symm) hcpt
            · exact absurd hsame.symm hcrt
            · exact absurd hsame.symm hcst
            · exact absurd rfl hxy
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hno_reach
          · intro hr; rw [← hcpq] at hr; exact hno_reach hr.symm
      constructor
      · by_contra hnot
        exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hpq hαp.symm
          (fun w hw hadj hcw => hnot (Finset.mem_image.mpr
            ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw⟩)) hmust_reach
      · by_contra hnot
        have hreach_qp : BichromReachAvoid M.toSimpleGraph c v α (c q) q p := by
          rw [← hcpq]; exact hmust_reach.symm
        exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hpq.symm (hcpq ▸ hαp.symm)
          (fun w hw hadj hcw => hnot (Finset.mem_image.mpr
            ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw⟩)) hreach_qp
    let Cp : Finset (Fin k) := (Nrest p).image c
    let Cq : Finset (Fin k) := (Nrest q).image c
    let Tp : Finset (Fin k) := insert (c r) (insert (c s) R)
    let Tq : Finset (Fin k) := insert (c s) (insert (c t) R)
    have hTp_sub : Tp ⊆ Cp := fun α hα => by
      rcases Finset.mem_insert.mp hα with rfl | h1
      · exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnrv, hAdj_pr⟩, rfl⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnsv, hAdj_ps⟩, rfl⟩
        · exact (hR_in α h2).1
    have hTq_sub : Tq ⊆ Cq := fun α hα => by
      rcases Finset.mem_insert.mp hα with rfl | h1
      · exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnsv, hAdj_qs⟩, rfl⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hntv, hAdj_qt⟩, rfl⟩
        · exact (hR_in α h2).2
    have hcr_notR : c r ∉ R := fun h =>
      (Finset.notMem_erase (c r) _) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have hcs_notR : c s ∉ R := fun h => (Finset.notMem_erase (c s) _) (Finset.mem_of_mem_erase h)
    have hct_notR : c t ∉ R := fun h => (Finset.notMem_erase (c t) _) h
    have hTp_card : Tp.card = k - 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hcrs, hcr_notR]),
          Finset.card_insert_of_notMem hcs_notR, hR_card]; omega
    have hTq_card : Tq.card = k - 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hcst, hcs_notR]),
          Finset.card_insert_of_notMem hct_notR, hR_card]; omega
    have hdeg_p : k - 1 ≤ M.vertexDeg p := by
      have h1 := Finset.card_le_card hTp_sub
      have h2 : Cp.card ≤ (Nrest p).card := Finset.card_image_le
      omega
    have hdeg_q : k - 1 ≤ M.vertexDeg q := by
      have h1 := Finset.card_le_card hTq_sub
      have h2 : Cq.card ≤ (Nrest q).card := Finset.card_image_le
      omega
    refine ⟨hdeg_p, hdeg_q, ?_⟩
    -- If BOTH `deg p = k - 1` and `deg q = k - 1`, recolor `p ↦ c t`, `q ↦ c r`, then `v ↦ c p`!
    by_contra hboth
    push Not at hboth
    have hdp_eq : M.vertexDeg p = k - 1 := by omega
    have hdq_eq : M.vertexDeg q = k - 1 := by omega
    have hCp_eq : Cp = Tp := Finset.eq_of_subset_of_card_le hTp_sub (by
      have : Cp.card ≤ (Nrest p).card := Finset.card_image_le; omega) |>.symm
    have hCq_eq : Cq = Tq := Finset.eq_of_subset_of_card_le hTq_sub (by
      have : Cq.card ≤ (Nrest q).card := Finset.card_image_le; omega) |>.symm
    have hp_inj : ∀ w₁ ∈ Nrest p, ∀ w₂ ∈ Nrest p, c w₁ = c w₂ → w₁ = w₂ := by
      have hce : (Nrest p).card = Cp.card := by rw [hCp_eq, hTp_card, hNp_card, hdp_eq]; omega
      exact fun w₁ hw₁ w₂ hw₂ heq => Finset.injOn_of_card_image_eq hce.symm hw₁ hw₂ heq
    have hq_inj : ∀ w₁ ∈ Nrest q, ∀ w₂ ∈ Nrest q, c w₁ = c w₂ → w₁ = w₂ := by
      have hce : (Nrest q).card = Cq.card := by rw [hCq_eq, hTq_card, hNq_card, hdq_eq]; omega
      exact fun w₁ hw₁ w₂ hw₂ heq => Finset.injOn_of_card_image_eq hce.symm hw₁ hw₂ heq
    have hct_notCp : c t ∉ Cp := by rw [hCp_eq]; simp [Tp, hcrt.symm, hcst.symm, hct_notR]
    have hcr_notCq : c r ∉ Cq := by rw [hCq_eq]; simp [Tq, hcrs, hcrt, hcr_notR]
    have hcp_notCp : c p ∉ Cp := fun h => by
      rcases Finset.mem_image.mp h with ⟨w, hw, hcw⟩
      have hf := Finset.mem_filter.mp hw
      exact hprop_rest p w hnpv hf.2.1 hf.2.2 hcw.symm
    have hcp_notCq : c p ∉ Cq := fun h => by
      rcases Finset.mem_image.mp h with ⟨w, hw, hcw⟩
      have hf := Finset.mem_filter.mp hw
      exact hprop_rest q w hnqv hf.2.1 hf.2.2 (hcpq.symm.trans hcw.symm)
    have hnot_adj_pq : ¬ M.toSimpleGraph.Adj p q := fun hadj => hprop_rest p q hnpv hnqv hadj hcpq
    let c1 : M.Vertex → Fin k := Function.update c p (c t)
    have hc1_rest : IsAcyclicColoring (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) k
        (fun x => c1 x.1) := by
      have hrec := recolor_vertex_acyclic_of_inj_nbrs
        (G := inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) ⟨p, hnpv⟩ (fun x => c x.1) (c t) hc_rest
        (fun w hw heq => hct_notCp (Finset.mem_image.mpr ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw⟩, heq⟩))
        (fun w₁ w₂ h1 h2 heq => Subtype.ext (hp_inj w₁.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁.2, h1⟩)
          w₂.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₂.2, h2⟩) heq))
      convert hrec using 1
      ext ⟨x, hx⟩
      by_cases hxp : x = p
      · subst hxp; simp [c1]
      · have hne' : (⟨x, hx⟩ : {x : M.Vertex | x ≠ v}) ≠ ⟨p, hnpv⟩ := fun h => hxp (congrArg Subtype.val h)
        simp [c1, Function.update_of_ne hxp, Function.update_of_ne hne']
    let c2 : M.Vertex → Fin k := Function.update c1 q (c r)
    have hc2_rest : IsAcyclicColoring (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) k
        (fun x => c2 x.1) := by
      have hrec := recolor_vertex_acyclic_of_inj_nbrs
        (G := inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) ⟨q, hnqv⟩ (fun x => c1 x.1) (c r) hc1_rest
        (fun w hw heq => by
          have hwp : w.1 ≠ p := fun h => hnot_adj_pq (h ▸ hw.symm)
          simp only [c1, Function.update_of_ne hwp] at heq
          exact hcr_notCq (Finset.mem_image.mpr ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw⟩, heq⟩))
        (fun w₁ w₂ h1 h2 heq => by
          have hwp1 : w₁.1 ≠ p := fun h => hnot_adj_pq (h ▸ h1.symm)
          have hwp2 : w₂.1 ≠ p := fun h => hnot_adj_pq (h ▸ h2.symm)
          simp only [c1, Function.update_of_ne hwp1, Function.update_of_ne hwp2] at heq
          exact Subtype.ext (hq_inj w₁.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁.2, h1⟩)
            w₂.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₂.2, h2⟩) heq))
      convert hrec using 1
      ext ⟨x, hx⟩
      by_cases hxq : x = q
      · subst hxq; simp [c2]
      · have hne' : (⟨x, hx⟩ : {x : M.Vertex | x ≠ v}) ≠ ⟨q, hnqv⟩ := fun h => hxq (congrArg Subtype.val h)
        simp [c2, Function.update_of_ne hxq, Function.update_of_ne hne']
    have hprop_c2 : ∀ x y : M.Vertex, x ≠ v → y ≠ v → M.toSimpleGraph.Adj x y → c2 x ≠ c2 y :=
      fun x y hx hy hxy => hc2_rest.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hc2p : c2 p = c t := by simp [c2, c1, Function.update_of_ne hpq]
    have hc2q : c2 q = c r := by simp [c2]
    have hc2r : c2 r = c r := by simp [c2, c1, Function.update_of_ne hqr.symm, Function.update_of_ne hpr.symm]
    have hc2s : c2 s = c s := by simp [c2, c1, Function.update_of_ne hqs.symm, Function.update_of_ne hps.symm]
    have hc2t : c2 t = c t := by simp [c2, c1, Function.update_of_ne hqt.symm, Function.update_of_ne hpt.symm]
    refine hno ⟨Function.update c2 v (c p), extend_acyclicColoring_vertex v c2 (c p) hc2_rest ?_ ?_⟩
    · intro w hw
      rcases (hN' w).mp hw with rfl | rfl | rfl | rfl | rfl
      · rw [hc2p]; exact hcpt.symm
      · rw [hc2q]; exact hcpr.symm
      · rw [hc2r]; exact hcpr.symm
      · rw [hc2s]; exact hcps.symm
      · rw [hc2t]; exact hcpt.symm
    · intro x y hxy hx hy hsame
      have hno_p : ∀ w : M.Vertex, w ≠ v → M.toSimpleGraph.Adj p w → c2 w ≠ c p := fun w hw hadj => by
        by_cases hwp : w = p
        · exact absurd (hwp ▸ hadj) (M.toSimpleGraph.loopless.irrefl p)
        · by_cases hwq : w = q
          · exact absurd (hwq ▸ hadj) hnot_adj_pq
          · simp only [c2, c1, Function.update_of_ne hwq, Function.update_of_ne hwp]
            intro heq
            exact hcp_notCp (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, heq⟩)
      have hno_q : ∀ w : M.Vertex, w ≠ v → M.toSimpleGraph.Adj q w → c2 w ≠ c p := fun w hw hadj => by
        by_cases hwp : w = p
        · exact absurd (hwp ▸ hadj.symm) hnot_adj_pq
        · by_cases hwq : w = q
          · exact absurd (hwq ▸ hadj) (M.toSimpleGraph.loopless.irrefl q)
          · simp only [c2, c1, Function.update_of_ne hwq, Function.update_of_ne hwp]
            intro heq
            exact hcp_notCq (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, heq⟩)
      have hpair : (x = p ∧ y = t) ∨ (x = t ∧ y = p) ∨ (x = q ∧ y = r) ∨ (x = r ∧ y = q) := by
        rcases (hN' x).mp hx with rfl | rfl | rfl | rfl | rfl <;>
        rcases (hN' y).mp hy with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hxy
        · rw [hc2p, hc2q] at hsame; exact absurd hsame.symm hcrt
        · rw [hc2p, hc2r] at hsame; exact absurd hsame.symm hcrt
        · rw [hc2p, hc2s] at hsame; exact absurd hsame.symm hcst
        · exact Or.inl ⟨rfl, rfl⟩
        · rw [hc2q, hc2p] at hsame; exact absurd hsame hcrt
        · exact absurd rfl hxy
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rw [hc2q, hc2s] at hsame; exact absurd hsame hcrs
        · rw [hc2q, hc2t] at hsame; exact absurd hsame hcrt
        · rw [hc2r, hc2p] at hsame; exact absurd hsame hcrt
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact absurd rfl hxy
        · rw [hc2r, hc2s] at hsame; exact absurd hsame hcrs
        · rw [hc2r, hc2t] at hsame; exact absurd hsame hcrt
        · rw [hc2s, hc2p] at hsame; exact absurd hsame hcst
        · rw [hc2s, hc2q] at hsame; exact absurd hsame.symm hcrs
        · rw [hc2s, hc2r] at hsame; exact absurd hsame.symm hcrs
        · exact absurd rfl hxy
        · rw [hc2s, hc2t] at hsame; exact absurd hsame hcst
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · rw [hc2t, hc2q] at hsame; exact absurd hsame.symm hcrt
        · rw [hc2t, hc2r] at hsame; exact absurd hsame.symm hcrt
        · rw [hc2t, hc2s] at hsame; exact absurd hsame.symm hcst
        · exact absurd rfl hxy
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact not_bichromReachAvoid_of_no_nbr_color hprop_c2 hpt (hc2p ▸ hcpt.symm) hno_p
      · intro hr; rw [hc2t, ← hc2p] at hr
        exact not_bichromReachAvoid_of_no_nbr_color hprop_c2 hpt (hc2p ▸ hcpt.symm) hno_p hr.symm
      · exact not_bichromReachAvoid_of_no_nbr_color hprop_c2 hqr (hc2q ▸ hcpr.symm) hno_q
      · intro hr; rw [hc2r, ← hc2q] at hr
        exact not_bichromReachAvoid_of_no_nbr_color hprop_c2 hqr (hc2q ▸ hcpr.symm) hno_q hr.symm
  -- Now split on the color equalities among `{u 1, u 2, u 3, u 4}`!
  by_cases h13 : c (u 1) = c (u 3)
  · by_cases h24 : c (u 2) = c (u 4)
    · -- Pattern 4: `c (u 1) = c (u 3) = a` AND `c (u 2) = c (u 4) = b`, `c (u 0) = e`!
      let a := c (u 1); let b := c (u 2); let e := c (u 0)
      let R : Finset (Fin k) := (((Finset.univ : Finset (Fin k)).erase a).erase b).erase e
      have hR_card : R.card = k - 3 := by
        have he_in : e ∈ ((Finset.univ : Finset (Fin k)).erase a).erase b :=
          Finset.mem_erase.mpr ⟨hc02, Finset.mem_erase.mpr ⟨hc01, Finset.mem_univ _⟩⟩
        have hb_in : b ∈ (Finset.univ : Finset (Fin k)).erase a :=
          Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem he_in, Finset.card_erase_of_mem hb_in,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      let S13 : Finset (Fin k) := R.filter fun α =>
        BichromReachAvoid M.toSimpleGraph c v α a (u 1) (u 3)
      let S24 : Finset (Fin k) := R.filter fun α =>
        BichromReachAvoid M.toSimpleGraph c v α b (u 2) (u 4)
      -- Every `α ∈ R` lies in `S13 ∪ S24`!
      have hR_cov : ∀ α ∈ R, α ∈ S13 ∨ α ∈ S24 := by
        intro α hα
        by_contra hneither
        push Not at hneither
        have hnr13 : ¬ BichromReachAvoid M.toSimpleGraph c v α a (u 1) (u 3) :=
          fun h => hneither.1 (Finset.mem_filter.mpr ⟨hα, h⟩)
        have hnr24 : ¬ BichromReachAvoid M.toSimpleGraph c v α b (u 2) (u 4) :=
          fun h => hneither.2 (Finset.mem_filter.mpr ⟨hα, h⟩)
        have hαe : α ≠ e := (Finset.mem_erase.mp hα).1
        have hαb : α ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).1
        have hαa : α ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).2).1
        refine hno ⟨Function.update c v α, extend_acyclicColoring_vertex v c α hc_rest ?_ ?_⟩
        · intro w hw heq
          rcases (hN5 w).mp hw with rfl | rfl | rfl | rfl | rfl
          · exact hαe heq.symm
          · exact hαa heq.symm
          · exact hαb heq.symm
          · exact hαa (h13.trans heq).symm
          · exact hαb (h24.trans heq).symm
        · intro x y hxy hx hy hsame
          have hpair : (x = u 1 ∧ y = u 3) ∨ (x = u 3 ∧ y = u 1) ∨
              (x = u 2 ∧ y = u 4) ∨ (x = u 4 ∧ y = u 2) := by
            rcases (hN5 x).mp hx with rfl | rfl | rfl | rfl | rfl <;>
            rcases (hN5 y).mp hy with rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact absurd hsame hc01
            · exact absurd hsame hc02
            · exact absurd hsame hc03
            · exact absurd hsame hc04
            · exact absurd hsame.symm hc01
            · exact absurd rfl hxy
            · exact absurd hsame hc12
            · exact Or.inl ⟨rfl, rfl⟩
            · exact absurd (hsame.trans h24.symm) hc12
            · exact absurd hsame.symm hc02
            · exact absurd hsame.symm hc12
            · exact absurd rfl hxy
            · exact absurd hsame hc23
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · exact absurd hsame.symm hc03
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact absurd hsame.symm hc23
            · exact absurd rfl hxy
            · exact absurd hsame hc34
            · exact absurd hsame.symm hc04
            · exact absurd (h24.trans hsame) hc12.symm
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
            · exact absurd hsame.symm hc34
            · exact absurd rfl hxy
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnr13
          · intro hr; rw [← h13] at hr; exact hnr13 hr.symm
          · exact hnr24
          · intro hr; rw [← h24] at hr; exact hnr24 hr.symm
      -- By `bichrom_jordan_no_cross`, NO `α ∈ S13` and `β ∈ S24` can be distinct!
      have hno_cross : ∀ α ∈ S13, ∀ β ∈ S24, α = β := by
        intro α hα β hβ
        by_contra hne
        have hαR := (Finset.mem_filter.mp hα).1
        have hβR := (Finset.mem_filter.mp hβ).1
        have hαb : α ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hαR).2).1
        have hαa : α ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hαR).2).2).1
        have hβb : β ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hβR).2).1
        have hβa : β ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hβR).2).2).1
        exact bichrom_jordan_no_cross M hconn hP hS d₀ hv5 c hc12 hαa hαb hβa hβb hne
          (by simp [u])
          (by simp [u])
          (by simpa [u, a] using h13.symm)
          (by simpa [u, b] using h24.symm)
          ⟨by have h1 := (Finset.mem_filter.mp hα).2; simpa [u, v, a, pow_one] using h1,
           by have h2 := (Finset.mem_filter.mp hβ).2; simpa [u, v, b] using h2⟩
      -- Since `|R| = k - 3 ≥ 3`, either `S13 = R` or `S24 = R`!
      have hfull : S13 = R ∨ S24 = R := by
        by_cases h1 : 2 ≤ S13.card
        · left
          obtain ⟨α₁, hα1, α₂, hα2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S13.card)
          have h24_emp : S24 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun β hβ =>
            hne12 ((hno_cross α₁ hα1 β hβ).trans (hno_cross α₂ hα2 β hβ).symm)
          refine Finset.Subset.antisymm (Finset.filter_subset _ _) fun α hα => ?_
          rcases hR_cov α hα with h | h
          · exact h
          · rw [h24_emp] at h; exact absurd h (Finset.notMem_empty _)
        · right
          have h24_ge2 : 2 ≤ S24.card := by
            have hle : R.card ≤ S13.card + S24.card := by
              have hsub : R ⊆ S13 ∪ S24 := fun α hα => Finset.mem_union.mpr (hR_cov α hα)
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            omega
          obtain ⟨β₁, hβ1, β₂, hβ2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S24.card)
          have h13_emp : S13 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun α hα =>
            hne12 ((hno_cross α hα β₁ hβ1).symm.trans (hno_cross α hα β₂ hβ2))
          refine Finset.Subset.antisymm (Finset.filter_subset _ _) fun α hα => ?_
          rcases hR_cov α hα with h | h
          · rw [h13_emp] at h; exact absurd h (Finset.notMem_empty _)
          · exact h
      rcases hfull with h13R | h24R
      · -- `S13 = R` (`k - 3` colors!) + `u 0 (e)`, `u 2 (b)` at `u 1` and `u 2 (b)`, `u 4 (b)` at `u 3`!
        -- Wait: `u 1` has `v`, `u 0 (e)`, `u 2 (b)`, AND `k - 3` colors in `R` → `deg (u 1) ≥ k`!
        -- `u 3` has `v`, `u 2 (b)`, `u 4 (b)` (2 distinct neighbors of color `b`!) AND `k - 3` neighbors in `R` → `deg (u 3) ≥ k`!
        left
        have h1_ge : k ≤ M.vertexDeg (u 1) := by
          have hsub : insert e (insert b R) ⊆ (Nrest (u 1)).image c := fun α hα => by
            rcases Finset.mem_insert.mp hα with rfl | h1'
            · exact Finset.mem_image.mpr ⟨u 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnev 0, h01.symm⟩, rfl⟩
            · rcases Finset.mem_insert.mp h1' with rfl | h2'
              · exact Finset.mem_image.mpr ⟨u 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnev 2, h12⟩, rfl⟩
              · have hr := (Finset.mem_filter.mp (h13R.symm ▸ h2')).2
                by_contra hnot
                have hαa : α ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h2').2).2).1
                exact not_bichromReachAvoid_of_no_nbr_color hprop_rest (hne_u 1 3 (by decide)) hαa.symm
                  (fun w hw hadj hcw => hnot (Finset.mem_image.mpr
                    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw⟩)) hr
          have he_not : e ∉ R := Finset.notMem_erase _ _
          have hb_not : b ∉ R := fun h => (Finset.notMem_erase b _) (Finset.mem_of_mem_erase h)
          have heb : e ≠ b := hc02
          have hcard : (insert e (insert b R)).card = k - 1 := by
            rw [Finset.card_insert_of_notMem (by simp [heb, he_not]),
                Finset.card_insert_of_notMem hb_not, hR_card]; omega
          have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
          have hN1 := hNrest_card 1; omega
        have h3_ge : k ≤ M.vertexDeg (u 3) := by
          -- Every `α ∈ R` gives a neighbor in `Nrest (u 3) \ {u 2, u 4}` (since `c (u 2) = c (u 4) = b ∉ R`)!
          let N3R : Finset M.Vertex := (Nrest (u 3)).filter fun w => c w ∈ R
          have hR_sub : R ⊆ N3R.image c := fun α hα => by
            have hr := (Finset.mem_filter.mp (h13R.symm ▸ hα)).2
            have hr' : BichromReachAvoid M.toSimpleGraph c v α (c (u 3)) (u 3) (u 1) := by
              rw [← h13]; exact hr.symm
            by_contra hnot
            have hαa : α ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).2).1
            exact not_bichromReachAvoid_of_no_nbr_color hprop_rest (hne_u 3 1 (by decide)) (h13 ▸ hαa.symm)
              (fun w hw hadj hcw => hnot (Finset.mem_image.mpr
                ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw ▸ hα⟩, hcw⟩)) hr'
          have hN3R_ge : k - 3 ≤ N3R.card := by
            have hle := (Finset.card_le_card hR_sub).trans Finset.card_image_le; omega
          have hu2_in : u 2 ∈ Nrest (u 3) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnev 2, h23.symm⟩
          have hu4_in : u 4 ∈ Nrest (u 3) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnev 4, h34⟩
          have hb_notR : b ∉ R := fun h => (Finset.notMem_erase b _) (Finset.mem_of_mem_erase h)
          have hdisj : Disjoint ({u 2, u 4} : Finset M.Vertex) N3R := Finset.disjoint_left.mpr fun w hw1 hw2 => by
            have hcR := (Finset.mem_filter.mp hw2).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
            rcases hw1 with rfl | rfl
            · exact hb_notR hcR
            · exact hb_notR (by change c (u 2) ∈ R; rwa [h24])
          have hun_sub : ({u 2, u 4} : Finset M.Vertex) ∪ N3R ⊆ Nrest (u 3) :=
            Finset.union_subset (fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl; exact hu2_in; exact hu4_in) (Finset.filter_subset _ _)
          have h24ne : u 2 ≠ u 4 := hne_u 2 4 (by decide)
          have hle := Finset.card_le_card hun_sub
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair h24ne] at hle
          have hN3 := hNrest_card 3; omega
        exact ⟨by omega, by omega, Or.inl h1_ge⟩
      · -- Symmetric: `S24 = R` → `deg (u 2) ≥ k` AND `deg (u 4) ≥ k`!
        right; left
        have h4_ge : k ≤ M.vertexDeg (u 4) := by
          have hsub : insert e (insert a R) ⊆ (Nrest (u 4)).image c := fun α hα => by
            rcases Finset.mem_insert.mp hα with rfl | h1'
            · exact Finset.mem_image.mpr ⟨u 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnev 0, h40⟩, rfl⟩
            · rcases Finset.mem_insert.mp h1' with rfl | h2'
              · exact Finset.mem_image.mpr ⟨u 3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnev 3, h34.symm⟩, h13.symm⟩
              · have hr := (Finset.mem_filter.mp (h24R.symm ▸ h2')).2
                have hr' : BichromReachAvoid M.toSimpleGraph c v α (c (u 4)) (u 4) (u 2) := by
                  rw [← h24]; exact hr.symm
                by_contra hnot
                have hαb : α ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp h2').2).1
                exact not_bichromReachAvoid_of_no_nbr_color hprop_rest (hne_u 4 2 (by decide)) (h24 ▸ hαb.symm)
                  (fun w hw hadj hcw => hnot (Finset.mem_image.mpr
                    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw⟩)) hr'
          have he_not : e ∉ R := Finset.notMem_erase _ _
          have ha_not : a ∉ R := fun h => (Finset.notMem_erase a _) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
          have hea : e ≠ a := hc01
          have hcard : (insert e (insert a R)).card = k - 1 := by
            rw [Finset.card_insert_of_notMem (by simp [hea, he_not]),
                Finset.card_insert_of_notMem ha_not, hR_card]; omega
          have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
          have hN4 := hNrest_card 4; omega
        have h2_ge : k ≤ M.vertexDeg (u 2) := by
          let N2R : Finset M.Vertex := (Nrest (u 2)).filter fun w => c w ∈ R
          have hR_sub : R ⊆ N2R.image c := fun α hα => by
            have hr := (Finset.mem_filter.mp (h24R.symm ▸ hα)).2
            by_contra hnot
            have hαb : α ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).1
            exact not_bichromReachAvoid_of_no_nbr_color hprop_rest (hne_u 2 4 (by decide)) hαb.symm
              (fun w hw hadj hcw => hnot (Finset.mem_image.mpr
                ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw ▸ hα⟩, hcw⟩)) hr
          have hN2R_ge : k - 3 ≤ N2R.card := by
            have hle := (Finset.card_le_card hR_sub).trans Finset.card_image_le; omega
          have hu1_in : u 1 ∈ Nrest (u 2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnev 1, h12.symm⟩
          have hu3_in : u 3 ∈ Nrest (u 2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnev 3, h23⟩
          have ha_notR : a ∉ R := fun h => (Finset.notMem_erase a _) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
          have hdisj : Disjoint ({u 1, u 3} : Finset M.Vertex) N2R := Finset.disjoint_left.mpr fun w hw1 hw2 => by
            have hcR := (Finset.mem_filter.mp hw2).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
            rcases hw1 with rfl | rfl
            · exact ha_notR hcR
            · exact ha_notR (by change c (u 1) ∈ R; rwa [h13])
          have hun_sub : ({u 1, u 3} : Finset M.Vertex) ∪ N2R ⊆ Nrest (u 2) :=
            Finset.union_subset (fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl; exact hu1_in; exact hu3_in) (Finset.filter_subset _ _)
          have h13ne : u 1 ≠ u 3 := hne_u 1 3 (by decide)
          have hle := Finset.card_le_card hun_sub
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair h13ne] at hle
          have hN2 := hNrest_card 2; omega
        exact ⟨by omega, by omega, Or.inl h2_ge⟩
    · -- Pattern 1: only `c (u 1) = c (u 3)`!
      left
      exact hsingle_pair (u 1) (u 3) (u 0) (u 2) (u 4)
        (hne_u 1 3 (by decide)) (hne_u 1 0 (by decide)) (hne_u 1 2 (by decide)) (hne_u 1 4 (by decide))
        (hne_u 3 0 (by decide)) (hne_u 3 2 (by decide)) (hne_u 3 4 (by decide))
        (hvu 1) (hvu 3) (hvu 0) (hvu 2) (hvu 4) (fun w => by rw [hN5 w]; tauto)
        h13 hc01.symm hc12 (h13 ▸ hc34) hc02 hc04 h24
        h01.symm h12 h23.symm h34 (hNrest_card 1) (hNrest_card 3)
  · by_cases h24 : c (u 2) = c (u 4)
    · -- Pattern 2: only `c (u 2) = c (u 4)`!
      right; left
      exact hsingle_pair (u 2) (u 4) (u 1) (u 3) (u 0)
        (hne_u 2 4 (by decide)) (hne_u 2 1 (by decide)) (hne_u 2 3 (by decide)) (hne_u 2 0 (by decide))
        (hne_u 4 1 (by decide)) (hne_u 4 3 (by decide)) (hne_u 4 0 (by decide))
        (hvu 2) (hvu 4) (hvu 1) (hvu 3) (hvu 0) (fun w => by rw [hN5 w]; tauto)
        h24 hc12.symm hc23 hc02.symm h13 hc01.symm hc03.symm
        h12.symm h23 h34.symm h40 (hNrest_card 2) (hNrest_card 4)
    · by_cases h14 : c (u 1) = c (u 4)
      · -- Pattern 3: only `c (u 1) = c (u 4)`!
        right; right
        exact hsingle_pair (u 1) (u 4) (u 2) (u 0) (u 3)
          (hne_u 1 4 (by decide)) (hne_u 1 2 (by decide)) (hne_u 1 0 (by decide)) (hne_u 1 3 (by decide))
          (hne_u 4 2 (by decide)) (hne_u 4 0 (by decide)) (hne_u 4 3 (by decide))
          (hvu 1) (hvu 4) (hvu 2) (hvu 0) (hvu 3) (fun w => by rw [hN5 w]; tauto)
          h14 hc12 hc01.symm h13 hc02.symm hc23 hc03
          h12 h01.symm h40 h34.symm (hNrest_card 1) (hNrest_card 4)
      · -- Pattern 0: All 5 colors pairwise distinct! Since `k ≥ 6`, color `v` with a 6th color!
        exfalso
        let used : Finset (Fin k) := {c (u 0), c (u 1), c (u 2), c (u 3), c (u 4)}
        have hlt : used.card < k := by
          have h5 : used.card ≤ 5 := by
            calc used.card ≤ ({c (u 1), c (u 2), c (u 3), c (u 4)} : Finset (Fin k)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({c (u 2), c (u 3), c (u 4)} : Finset (Fin k)).card + 1 + 1 :=
                  Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ ≤ 3 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_three 1) 1
          omega
        have hex : ∃ α : Fin k, α ∉ used := by
          by_contra hall; push Not at hall
          have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin k)) ⊆ used from fun a _ => hall a)
          rw [Finset.card_univ, Fintype.card_fin] at hle; omega
        obtain ⟨α, hα⟩ := hex
        exact hno ⟨Function.update c v α, extend_acyclicColoring_of_inj_nbrs v c α hc_rest
          (fun w hw heq => by rcases (hN5 w).mp hw with rfl | rfl | rfl | rfl | rfl <;> exact hα (by simp [used, heq]))
          (fun x y hx hy heq => by
            rcases (hN5 x).mp hx with rfl | rfl | rfl | rfl | rfl <;>
            rcases (hN5 y).mp hy with rfl | rfl | rfl | rfl | rfl
            · rfl
            · exact absurd heq hc01
            · exact absurd heq hc02
            · exact absurd heq hc03
            · exact absurd heq hc04
            · exact absurd heq.symm hc01
            · rfl
            · exact absurd heq hc12
            · exact absurd heq h13
            · exact absurd heq h14
            · exact absurd heq.symm hc02
            · exact absurd heq.symm hc12
            · rfl
            · exact absurd heq hc23
            · exact absurd heq h24
            · exact absurd heq.symm hc03
            · exact absurd heq.symm h13
            · exact absurd heq.symm hc23
            · rfl
            · exact absurd heq hc34
            · exact absurd heq.symm hc04
            · exact absurd heq.symm h14
            · exact absurd heq.symm h24
            · exact absurd heq.symm hc34
            · rfl)⟩

/-- **Corollary 1 of `triangulation_deg5_ring_theorem` (`∀ k ≥ 6`):**
Every degree-`5` vertex has at least `2` neighbors of degree `≥ k`. -/
theorem triangulation_deg5_at_least_two_ge_k {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    {k : ℕ} (hk6 : 6 ≤ k)
    (hno : ¬ HasAcyclicColoring M.toSimpleGraph k)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasAcyclicColoring M'.toSimpleGraph k)
    (v : M.Vertex) (hv5 : M.vertexDeg v = 5) :
    2 ≤ (Finset.univ.filter fun u : M.Vertex => M.toSimpleGraph.Adj v u ∧ k ≤ M.vertexDeg u).card := by
  let H : Finset M.Vertex := Finset.univ.filter fun u : M.Vertex => M.toSimpleGraph.Adj v u ∧ k ≤ M.vertexDeg u
  by_contra hlt
  have hlt' : ¬ 2 ≤ H.card := hlt
  have hle1 : H.card ≤ 1 := by omega
  obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
  -- Choose a base dart `db` at `v` whose neighbor `M.vertOf (M.α db)` covers the (at most one) vertex of `H`!
  have hex_db : ∃ db : D, M.vertOf db = v ∧
      ∀ w : M.Vertex, M.toSimpleGraph.Adj v w → w ≠ M.vertOf (M.α db) → M.vertexDeg w < k := by
    by_cases hH : H.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hH
      have hvu₀ : M.toSimpleGraph.Adj v u₀ := (Finset.mem_filter.mp hu₀).2.1
      obtain ⟨db, hdb_v, hdb_u⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hvu₀
      refine ⟨db, hdb_v, fun w hvw hne => ?_⟩
      by_contra hge; push Not at hge
      have hwH : w ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw, hge⟩
      exact hne ((Finset.card_le_one.mp hle1 w hwH u₀ hu₀).trans hdb_u.symm)
    · rw [Finset.not_nonempty_iff_eq_empty] at hH
      refine ⟨d₀, hd₀, fun w hvw _ => ?_⟩
      by_contra hge; push Not at hge
      have hwH : w ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw, hge⟩
      rw [hH] at hwH; exact Finset.notMem_empty w hwH
  obtain ⟨db, hdb_v, hdb_all⟩ := hex_db
  have hring := triangulation_deg5_ring_theorem M hconn hP hS hface3 hk6 hno ihV db (hdb_v ▸ hv5)
  have horb := orbit_pow_bijection M.σ db
  have hdv : ∀ i : ℕ, M.vertOf ((M.σ ^ i) db) = v := fun i => by
    induction i with | zero => simpa using hdb_v | succ i ihi => rw [pow_succ', Equiv.Perm.mul_apply, M.vertOf_σ, ihi]
  have hne0 : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → M.vertOf (M.α ((M.σ ^ i) db)) ≠ M.vertOf (M.α db) := fun i hi1 hi4 hEq => by
    have hdart := hS.2 ((M.σ ^ i) db) db ((hdv i).trans hdb_v.symm) hEq
    have h := horb.1 (a₁ := ⟨i, by change i < M.vertexDeg (M.vertOf db); rw [hdb_v, hv5]; omega⟩)
      (a₂ := ⟨0, by change 0 < M.vertexDeg (M.vertOf db); rw [hdb_v, hv5]; omega⟩) (by simpa using hdart)
    have : i = 0 := congrArg Fin.val h; omega
  have hlt_i : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → M.vertexDeg (M.vertOf (M.α ((M.σ ^ i) db))) < k := fun i hi1 hi4 =>
    hdb_all _ ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ i) db, hdv i, rfl⟩) (hne0 i hi1 hi4)
  rcases hring with ⟨_, _, h | h⟩ | ⟨_, _, h | h⟩ | ⟨_, _, h | h⟩
  · exact absurd h (not_le.mpr (hlt_i 1 (by omega) (by omega)))
  · exact absurd h (not_le.mpr (hlt_i 3 (by omega) (by omega)))
  · exact absurd h (not_le.mpr (hlt_i 2 (by omega) (by omega)))
  · exact absurd h (not_le.mpr (hlt_i 4 (by omega) (by omega)))
  · exact absurd h (not_le.mpr (hlt_i 1 (by omega) (by omega)))
  · exact absurd h (not_le.mpr (hlt_i 4 (by omega) (by omega)))

/-- **Corollary 2 of `triangulation_deg5_ring_theorem` (`∀ k ≥ 6`):**
Every degree-`5` vertex has at least `3` neighbors of degree `≥ k - 1`. -/
theorem triangulation_deg5_at_least_three_ge_k_sub_one {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    {k : ℕ} (hk6 : 6 ≤ k)
    (hno : ¬ HasAcyclicColoring M.toSimpleGraph k)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasAcyclicColoring M'.toSimpleGraph k)
    (v : M.Vertex) (hv5 : M.vertexDeg v = 5) :
    3 ≤ (Finset.univ.filter fun u : M.Vertex => M.toSimpleGraph.Adj v u ∧ k - 1 ≤ M.vertexDeg u).card := by
  let H : Finset M.Vertex := Finset.univ.filter fun u : M.Vertex => M.toSimpleGraph.Adj v u ∧ k - 1 ≤ M.vertexDeg u
  by_contra hlt
  have hlt' : ¬ 3 ≤ H.card := hlt
  have hle2 : H.card ≤ 2 := by omega
  -- Since `v` has at least `2` neighbors `≥ k`, `H` is nonempty; pick `u₀ ∈ H`!
  have h2ge := triangulation_deg5_at_least_two_ge_k M hconn hP hS hface3 hk6 hno ihV v hv5
  have hH_ne : H.Nonempty := Finset.card_pos.mp (by
    have hsub : (Finset.univ.filter fun u : M.Vertex => M.toSimpleGraph.Adj v u ∧ k ≤ M.vertexDeg u) ⊆ H :=
      fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1,
        by have := (Finset.mem_filter.mp hu).2.2; omega⟩
    have := Finset.card_le_card hsub; omega)
  obtain ⟨u₀, hu₀⟩ := hH_ne
  obtain ⟨db, hdb_v, hdb_u⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp (Finset.mem_filter.mp hu₀).2.1
  have hring := triangulation_deg5_ring_theorem M hconn hP hS hface3 hk6 hno ihV db (hdb_v ▸ hv5)
  have horb := orbit_pow_bijection M.σ db
  have hdv : ∀ i : ℕ, M.vertOf ((M.σ ^ i) db) = v := fun i => by
    induction i with | zero => simpa using hdb_v | succ i ihi => rw [pow_succ', Equiv.Perm.mul_apply, M.vertOf_σ, ihi]
  have hu_inj : ∀ i j : Fin 5, i ≠ j → M.vertOf (M.α ((M.σ ^ i.1) db)) ≠ M.vertOf (M.α ((M.σ ^ j.1) db)) :=
    fun i j hij hEq => by
      have hdart := hS.2 ((M.σ ^ i.1) db) ((M.σ ^ j.1) db) ((hdv i.1).trans (hdv j.1).symm) hEq
      have h := horb.1 (a₁ := ⟨i.1, by change i.1 < M.vertexDeg (M.vertOf db); rw [hdb_v, hv5]; omega⟩)
        (a₂ := ⟨j.1, by change j.1 < M.vertexDeg (M.vertOf db); rw [hdb_v, hv5]; omega⟩) hdart
      have hval : (⟨i.1, by change i.1 < M.vertexDeg (M.vertOf db); rw [hdb_v, hv5]; omega⟩ : Fin (orbitSize M.σ (orbitOf M.σ db))).1 =
          (⟨j.1, by change j.1 < M.vertexDeg (M.vertOf db); rw [hdb_v, hv5]; omega⟩ : Fin (orbitSize M.σ (orbitOf M.σ db))).1 :=
        congrArg Fin.val h
      exact hij (Fin.ext hval)
  -- Any pair `(a, b)` among `{1, 2, 3, 4}` in `H`, together with `u₀`, gives 3 distinct elements of `H`!
  have hcontra3 : ∀ (a b : Fin 5), a ≠ 0 → b ≠ 0 → a ≠ b →
      k - 1 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ a.1) db))) →
      k - 1 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ b.1) db))) → False := by
    intro a b ha0 hb0 hab hda hdb'
    let ua := M.vertOf (M.α ((M.σ ^ a.1) db))
    let ub := M.vertOf (M.α ((M.σ ^ b.1) db))
    have hua_H : ua ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ a.1) db, hdv a.1, rfl⟩, hda⟩
    have hub_H : ub ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ b.1) db, hdv b.1, rfl⟩, hdb'⟩
    have h0a : u₀ ≠ ua := by rw [← hdb_u]; exact hu_inj 0 a ha0.symm
    have h0b : u₀ ≠ ub := by rw [← hdb_u]; exact hu_inj 0 b hb0.symm
    have h_ab : ua ≠ ub := hu_inj a b hab
    have hsub : ({u₀, ua, ub} : Finset M.Vertex) ⊆ H := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl; exact hu₀; exact hua_H; exact hub_H
    have hcard3 : ({u₀, ua, ub} : Finset M.Vertex).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h0a, h0b]), Finset.card_pair h_ab]
    have := Finset.card_le_card hsub; omega
  rcases hring with ⟨h1, h3, _⟩ | ⟨h2, h4, _⟩ | ⟨h1, h4, _⟩
  · exact hcontra3 1 3 (by decide) (by decide) (by decide) h1 h3
  · exact hcontra3 2 4 (by decide) (by decide) (by decide) h2 h4
  · exact hcontra3 1 4 (by decide) (by decide) (by decide) h1 h4

/-- **Corollary 3 of `triangulation_deg5_ring_theorem` (`∀ k ≥ 7`):**
In any minimal planar triangulation counterexample at `k ≥ 7`, NO vertex `w` of ANY degree `m`
can have THREE CONSECUTIVE degree-`5` neighbors on its cyclic ring! -/
theorem triangulation_no_three_consec_deg5 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    {k : ℕ} (hk7 : 7 ≤ k)
    (hno : ¬ HasAcyclicColoring M.toSimpleGraph k)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasAcyclicColoring M'.toSimpleGraph k)
    (d : D) :
    ¬ (M.vertexDeg (M.vertOf (M.α d)) = 5 ∧
       M.vertexDeg (M.vertOf (M.α (M.σ d))) = 5 ∧
       M.vertexDeg (M.vertOf (M.α (M.σ (M.σ d)))) = 5) := by
  rintro ⟨h0, h1, h2⟩
  -- Focus on the middle degree-`5` vertex `v := M.vertOf (M.α (M.σ d))`, with base dart `e₀ := M.α (M.σ d)` (pointing back to `w`)!
  let e₀ : D := M.α (M.σ d)
  have he0_deg5 : M.vertexDeg (M.vertOf e₀) = 5 := h1
  have hring := triangulation_deg5_ring_theorem M hconn hP hS hface3 (by omega) hno ihV e₀ he0_deg5
  -- By `triangulation_ring_step_of_faceDeg`:
  -- `M.vertOf (M.α (M.σ e₀)) = M.vertOf (M.α (M.σ⁻¹ (M.σ d))) = M.vertOf (M.α d)` (deg 5!),
  -- `M.vertOf (M.α (M.σ⁻¹ e₀)) = M.vertOf (M.α (M.σ (M.σ d)))` (deg 5!).
  have hstep := triangulation_ring_step_of_faceDeg M hS hface3 (M.σ d)
  have hu1_eq : M.vertOf (M.α (M.σ e₀)) = M.vertOf (M.α d) := by
    have := hstep.2.1
    rw [show M.σ⁻¹ (M.σ d) = d from M.σ.symm_apply_apply d] at this
    exact this
  have hu4_eq : M.vertOf (M.α ((M.σ ^ 4) e₀)) = M.vertOf (M.α (M.σ (M.σ d))) := by
    have hpow4 : (M.σ ^ 4) e₀ = M.σ⁻¹ e₀ :=
      sigma_pow_deg_sub_one M e₀ he0_deg5 (by omega)
    rw [hpow4]
    exact hstep.1
  have hd1_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) e₀))) = 5 := by
    simpa [pow_one, hu1_eq] using h0
  have hd4_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) e₀))) = 5 := by
    rw [hu4_eq]; exact h2
  -- Every single disjunct of `hring` requires either `u 1` or `u 4` to have degree `≥ k - 1 ≥ 6`, contradicting `5`!
  dsimp only at hring
  rcases hring with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> omega

end PlanarReducibilityEngine

/-! ## Section 5: Pure-Kernel Discharging & Unconditional General Planar Acyclic Coloring -/

section GeneralPlanarColoring

/-- Boolean predicate on a 2-bucket 7-ring forbidding three consecutive `0` slots (`deg = 5`). -/
def noThreeConsec0_7 (w : RingWord 2 7) : Bool :=
  allFin 7 fun k =>
    !(w.get k == 0 &&
      w.get ⟨(k.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ == 0 &&
      w.get ⟨(k.1 + 2) % 7, Nat.mod_lt _ (by omega)⟩ == 0)

/-- Scaled (`× 24`) minimum final charge of a degree-`7` vertex (`init = 24`, sending `6` to each
degree-`5` neighbor (`0`-slot)). -/
def minFinalScaled2Deg7 (w : RingWord 2 7) : ℤ :=
  24 - sumFinInt 7 fun k => if w.get k == 0 then 6 else 0

/-- **Pure-Kernel Certificate (`d = 7`, `2^7 = 128` words):**
Every cyclic binary 7-word avoiding three consecutive `0`s has at most four `0`s
(`24 - 6 * #0 ≥ 0`). -/
theorem cert_deg7_noThreeConsec0 :
    checkAllRingWords 2
      (fun w : RingWord 2 7 => !noThreeConsec0_7 w || decide (0 ≤ minFinalScaled2Deg7 w)) = true := by
  decide +kernel

/-- Reflected degree-`7` cyclic ring budget: any 7-ring avoiding three consecutive `0`-slots sends
at most `24` (at `6` per `0`-slot). -/
theorem deg7_ring_budget_nonneg (w : Fin 7 → Fin 2)
    (hno3 : ∀ k : Fin 7,
      ¬ (w k = 0 ∧
         w ⟨(k.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ = 0 ∧
         w ⟨(k.1 + 2) % 7, Nat.mod_lt _ (by omega)⟩ = 0)) :
    ∑ k : Fin 7, (if w k = 0 then (6 : ℤ) else 0) ≤ 24 := by
  have hadm : noThreeConsec0_7 (RingWord.ofFn w) = true := by
    unfold noThreeConsec0_7
    rw [allFin_eq_true_iff]
    intro k
    simp only [RingWord.get_ofFn, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    by_cases h0 : w k = 0
    · by_cases h1 : w ⟨(k.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ = 0
      · right; intro h2; exact hno3 k ⟨h0, h1, h2⟩
      · exact Or.inl (Or.inr h1)
    · exact Or.inl (Or.inl h0)
  have hnn := forall_ringWord_nonneg_of_checkAllRingWords noThreeConsec0_7 minFinalScaled2Deg7
    cert_deg7_noThreeConsec0 w hadm
  unfold minFinalScaled2Deg7 at hnn
  rw [sumFinInt_eq_sum] at hnn
  have hsum : (∑ k : Fin 7, if (RingWord.ofFn w).get k == 0 then (6 : ℤ) else 0) =
      ∑ k : Fin 7, if w k = 0 then (6 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun k _ => by simp [RingWord.get_ofFn]
  rw [hsum] at hnn
  omega

/-- **Discharging Contradiction on Minimal Planar Triangulation Counterexamples (`k = 8`):**
Combines `triangulation_minDeg_ge_four`, `triangulation_deg4_nbrs_ge_k`,
`triangulation_deg5_at_least_two_ge_k`, `triangulation_deg5_at_least_three_ge_k_sub_one`,
`triangulation_no_three_consec_deg5`, the pure-kernel `RingWordAutomaton` certificate
`cert_deg7_noThreeConsec0`, and `Discharging.cyclic_shift_amortize_le` on the scaled Euler
charge `init(v) = 24 * (deg v - 6)` (`∑ init = -288 < 0`) to derive `False`. -/
theorem triangulation_min_counterexample_false_k8 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    (hno : ¬ HasAcyclicColoring M.toSimpleGraph 8)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasAcyclicColoring M'.toSimpleGraph 8) :
    False := by
  have hmin4 := triangulation_minDeg_ge_four M hP hS hface3 (by omega) hno ihV
  have h4nbr : ∀ v : M.Vertex, M.vertexDeg v = 4 → ∀ u : M.Vertex, M.toSimpleGraph.Adj v u → 8 ≤ M.vertexDeg u :=
    fun _ hv _ hu => triangulation_deg4_nbrs_ge_k M hP hS hface3 (by omega) hno ihV hv hu
  have h5two := triangulation_deg5_at_least_two_ge_k M hconn hP hS hface3 (by omega) hno ihV
  have h5three := triangulation_deg5_at_least_three_ge_k_sub_one M hconn hP hS hface3 (by omega) hno ihV
  have hno3 := triangulation_no_three_consec_deg5 M hconn hP hS hface3 (by omega) hno ihV
  let init : M.Vertex → ℤ := fun v => 24 * ((M.vertexDeg v : ℤ) - 6)
  let send : M.Vertex → M.Vertex → ℤ := fun u v =>
    if M.toSimpleGraph.Adj u v then
      if 8 ≤ M.vertexDeg u ∧ M.vertexDeg v = 4 then 12
      else if 8 ≤ M.vertexDeg u ∧ M.vertexDeg v = 5 then 9
      else if M.vertexDeg u = 7 ∧ M.vertexDeg v = 5 then 6
      else 0
    else 0
  have hsend_nn : ∀ u v : M.Vertex, 0 ≤ send u v := fun u v => by
    dsimp only [send]; split_ifs <;> omega
  have hneg : ∑ v : M.Vertex, init v < 0 := by
    have hsum := triangulation_scaled_charge_sum M hconn hP hface3 24
    change ∑ v : M.Vertex, init v = -12 * 24 at hsum
    omega
  refine discharging_false_of_sum_neg init send hneg fun v => ?_
  have hdv4 : 4 ≤ M.vertexDeg v := hmin4 v
  have hin_nn : 0 ≤ ∑ u : M.Vertex, send u v := Finset.sum_nonneg fun u _ => hsend_nn u v
  by_cases hv4 : M.vertexDeg v = 4
  · -- Degree `4`: `init = -48`, all 4 neighbors have `deg ≥ 8` and each sends `12` → `final = 0`.
    have hout0 : ∑ u : M.Vertex, send v u = 0 :=
      Finset.sum_eq_zero fun u _ => by dsimp only [send]; split_ifs <;> omega
    let N : Finset M.Vertex := Finset.univ.filter fun u => M.toSimpleGraph.Adj v u
    have hN_card : N.card = 4 := by
      have h1 : N.card = undirDeg M.toSimpleGraph v := by unfold N undirDeg; congr 1
      rw [h1, ← vertexDeg_eq_undirDeg M hS v, hv4]
    have hin_ge : 48 ≤ ∑ u : M.Vertex, send u v := by
      have hsub : ∑ u ∈ N, send u v ≤ ∑ u : M.Vertex, send u v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N) fun u _ _ => hsend_nn u v
      have hN_sum : ∑ u ∈ N, send u v = 48 := by
        have hconst : ∀ u ∈ N, send u v = 12 := fun u hu => by
          have hadj : M.toSimpleGraph.Adj v u := (Finset.mem_filter.mp hu).2
          have hu8 : 8 ≤ M.vertexDeg u := h4nbr v hv4 u hadj
          dsimp only [send]
          rw [ite_eq_left hadj.symm, ite_eq_left ⟨hu8, hv4⟩]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hN_card]; norm_num
      omega
    unfold finalChargeOfSend; dsimp only [init]; rw [hv4, hout0]; omega
  · by_cases hv5 : M.vertexDeg v = 5
    · -- Degree `5`: `init = -24`, `≥ 2` neighbors of `deg ≥ 8` (`+9` each) and `≥ 3` of `deg ≥ 7` (`+6` each).
      have hout0 : ∑ u : M.Vertex, send v u = 0 :=
        Finset.sum_eq_zero fun u _ => by dsimp only [send]; split_ifs <;> omega
      let H8 : Finset M.Vertex := Finset.univ.filter fun u => M.toSimpleGraph.Adj v u ∧ 8 ≤ M.vertexDeg u
      let H7 : Finset M.Vertex := Finset.univ.filter fun u => M.toSimpleGraph.Adj v u ∧ M.vertexDeg u = 7
      have hH8_ge : 2 ≤ H8.card := h5two v hv5
      have hdisj : Disjoint H8 H7 := Finset.disjoint_left.mpr fun u h1 h2 => by
        have := (Finset.mem_filter.mp h1).2.2
        have := (Finset.mem_filter.mp h2).2.2
        omega
      have hunion_eq : H8 ∪ H7 = Finset.univ.filter fun u : M.Vertex =>
          M.toSimpleGraph.Adj v u ∧ 8 - 1 ≤ M.vertexDeg u := by
        ext u; simp only [H8, H7, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨ha, h8⟩ | ⟨ha, h7⟩) <;> exact ⟨ha, by omega⟩
        · rintro ⟨ha, h7⟩
          by_cases h8 : 8 ≤ M.vertexDeg u
          · exact Or.inl ⟨ha, h8⟩
          · exact Or.inr ⟨ha, by omega⟩
      have hsum_card : 3 ≤ H8.card + H7.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion_eq]
        exact h5three v hv5
      have hin_ge : 24 ≤ ∑ u : M.Vertex, send u v := by
        have hsub : ∑ u ∈ H8 ∪ H7, send u v ≤ ∑ u : M.Vertex, send u v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => hsend_nn u v
        rw [Finset.sum_union hdisj] at hsub
        have hsum8 : ∑ u ∈ H8, send u v = 9 * (H8.card : ℤ) := by
          have hc : ∀ u ∈ H8, send u v = 9 := fun u hu => by
            rcases (Finset.mem_filter.mp hu).2 with ⟨hadj, hu8⟩
            dsimp only [send]
            rw [ite_eq_left hadj.symm, ite_eq_right (by omega), ite_eq_left ⟨hu8, hv5⟩]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hsum7 : ∑ u ∈ H7, send u v = 6 * (H7.card : ℤ) := by
          have hc : ∀ u ∈ H7, send u v = 6 := fun u hu => by
            rcases (Finset.mem_filter.mp hu).2 with ⟨hadj, hu7⟩
            dsimp only [send]
            rw [ite_eq_left hadj.symm, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hu7, hv5⟩]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hsum8, hsum7] at hsub
        omega
      unfold finalChargeOfSend; dsimp only [init]; rw [hv5, hout0]; omega
    · by_cases hv6 : M.vertexDeg v = 6
      · -- Degree `6`: `init = 0`, sends `0` → `final ≥ 0`.
        have hout0 : ∑ u : M.Vertex, send v u = 0 :=
          Finset.sum_eq_zero fun u _ => by dsimp only [send]; split_ifs <;> omega
        unfold finalChargeOfSend; dsimp only [init]; rw [hv6, hout0]; omega
      · by_cases hv7 : M.vertexDeg v = 7
        · -- Degree `7`: `init = 24`, no 3 consecutive `5`-neighbors → sends `≤ 24` via `cert_deg7_noThreeConsec0`!
          obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
          have hd₀' : M.vertOf d₀ = v := hd₀
          have hdeg_d0 : M.vertexDeg (M.vertOf d₀) = 7 := hd₀'.symm ▸ hv7
          have hring_sum : ∑ u : M.Vertex, send v u =
              ∑ k : Fin 7, send v (M.vertOf (M.α ((M.σ ^ k.1) d₀))) := by
            have h := sum_neighbors_eq_ring_sum M hS d₀ hdeg_d0 (fun u => send v u)
              (fun u hna => by dsimp only [send]; rw [ite_eq_right (hd₀' ▸ hna)])
            exact h
          let w : Fin 7 → Fin 2 := fun k =>
            if M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₀))) = 5 then 0 else 1
          have hno3_w : ∀ k : Fin 7,
              ¬ (w k = 0 ∧
                 w ⟨(k.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ = 0 ∧
                 w ⟨(k.1 + 2) % 7, Nat.mod_lt _ (by omega)⟩ = 0) := by
            intro k ⟨h0, h1, h2⟩
            have hd0_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₀))) = 5 := by
              dsimp only [w] at h0; split_ifs at h0 with h; exact h; exact absurd h0 (by decide)
            have hd1_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((k.1 + 1) % 7)) d₀))) = 5 := by
              dsimp only [w] at h1; split_ifs at h1 with h; exact h; exact absurd h1 (by decide)
            have hd2_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((k.1 + 2) % 7)) d₀))) = 5 := by
              dsimp only [w] at h2; split_ifs at h2 with h; exact h; exact absurd h2 (by decide)
            have hsh1 : M.σ ((M.σ ^ k.1) d₀) = (M.σ ^ ((k.1 + 1) % 7)) d₀ := by
              simpa [pow_one] using sigma_pow_shift M d₀ hdeg_d0 k.1 1
            have hsh2 : M.σ (M.σ ((M.σ ^ k.1) d₀)) = (M.σ ^ ((k.1 + 2) % 7)) d₀ := by
              simpa [pow_succ', Equiv.Perm.mul_apply] using sigma_pow_shift M d₀ hdeg_d0 k.1 2
            exact hno3 ((M.σ ^ k.1) d₀) ⟨hd0_5, by rw [hsh1]; exact hd1_5, by rw [hsh2]; exact hd2_5⟩
          have hbud := deg7_ring_budget_nonneg w hno3_w
          have hout_le : ∑ u : M.Vertex, send v u ≤ 24 := by
            rw [hring_sum]
            refine le_trans (Finset.sum_le_sum fun k _ => ?_) hbud
            dsimp only [send, w]
            split_ifs <;> omega
          unfold finalChargeOfSend; dsimp only [init]; rw [hv7]; omega
        · -- Degree `m ≥ 8`: `init = 24 * (m - 6)`, cyclic slot-shift amortization bounds outgoing by `6 * m`!
          let m := M.vertexDeg v
          have hm8 : 8 ≤ m := by omega
          obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
          have hd₀' : M.vertOf d₀ = v := hd₀
          have hdeg_d0 : M.vertexDeg (M.vertOf d₀) = m := hd₀'.symm ▸ rfl
          let u : Fin m → M.Vertex := fun k => M.vertOf (M.α ((M.σ ^ k.1) d₀))
          let prev : Fin m → Fin m := fun k => ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
          have hstep_prev : ∀ k : Fin m, M.σ ((M.σ ^ (prev k).1) d₀) = (M.σ ^ k.1) d₀ := fun k => by
            have h1 : M.σ ((M.σ ^ (prev k).1) d₀) = (M.σ ^ (((prev k).1 + 1) % m)) d₀ := by
              simpa [pow_one] using sigma_pow_shift M d₀ hdeg_d0 (prev k).1 1
            have h2 : (⟨((prev k).1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k :=
              (cyclicPrevEquiv (by omega : 1 ≤ m)).left_inv k
            have h2val : ((prev k).1 + 1) % m = k.1 := congrArg Fin.val h2
            rw [h1, h2val]
          have hadj_prev : ∀ k : Fin m, M.toSimpleGraph.Adj (u (prev k)) (u k) := fun k => by
            have h := (triangulation_ring_step_of_faceDeg M hS hface3 ((M.σ ^ (prev k).1) d₀)).2.2
            rwa [hstep_prev k] at h
          have hno3_prev : ∀ k : Fin m,
              ¬ (M.vertexDeg (u (prev (prev k))) = 5 ∧
                 M.vertexDeg (u (prev k)) = 5 ∧
                 M.vertexDeg (u k) = 5) := fun k ⟨h0, h1, h2⟩ => by
            have hs1 : M.σ ((M.σ ^ (prev (prev k)).1) d₀) = (M.σ ^ (prev k).1) d₀ :=
              hstep_prev (prev k)
            have hs2 : M.σ (M.σ ((M.σ ^ (prev (prev k)).1) d₀)) = (M.σ ^ k.1) d₀ := by
              rw [hs1]; exact hstep_prev k
            exact hno3 ((M.σ ^ (prev (prev k)).1) d₀)
              ⟨h0, by rw [hs1]; exact h1, by rw [hs2]; exact h2⟩
          let s : Fin m → ℤ := fun k => send v (u k)
          let c : Fin m → ℤ := fun k =>
            if M.vertexDeg (u k) = 4 then 6
            else if M.vertexDeg (u k) = 5 then
              if M.vertexDeg (u (prev k)) = 5 then 6 else 3
            else 0
          have hc_le6 : ∀ j : Fin m, c j ≤ 6 := fun j => by dsimp only [c]; split_ifs <;> omega
          have hpt : ∀ k : Fin m, s k - c k + c (prev k) ≤ 6 := fun k => by
            by_cases hk4 : M.vertexDeg (u k) = 4
            · have hp8 : 8 ≤ M.vertexDeg (u (prev k)) := h4nbr (u k) hk4 (u (prev k)) (hadj_prev k).symm
              have hsk : s k ≤ 12 := by dsimp only [s, send]; split_ifs <;> omega
              have hck : c k = 6 := by dsimp only [c]; rw [ite_eq_left hk4]
              have hcp : c (prev k) = 0 := by dsimp only [c]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              omega
            · by_cases hk5 : M.vertexDeg (u k) = 5
              · have hsk : s k ≤ 9 := by dsimp only [s, send]; split_ifs <;> omega
                by_cases hp5 : M.vertexDeg (u (prev k)) = 5
                · have hpp5 : M.vertexDeg (u (prev (prev k))) ≠ 5 := fun h => hno3_prev k ⟨h, hp5, hk5⟩
                  have hck : c k = 6 := by dsimp only [c]; rw [ite_eq_right hk4, ite_eq_left hk5, ite_eq_left hp5]
                  have hcp : c (prev k) = 3 := by dsimp only [c]; rw [ite_eq_right (by omega), ite_eq_left hp5, ite_eq_right hpp5]
                  omega
                · have hp4 : M.vertexDeg (u (prev k)) ≠ 4 := fun h => by
                    have := h4nbr (u (prev k)) h (u k) (hadj_prev k); omega
                  have hck : c k = 3 := by dsimp only [c]; rw [ite_eq_right hk4, ite_eq_left hk5, ite_eq_right hp5]
                  have hcp : c (prev k) = 0 := by dsimp only [c]; rw [ite_eq_right hp4, ite_eq_right hp5]
                  omega
              · have hsk : s k = 0 := by dsimp only [s, send]; split_ifs <;> omega
                have hck : c k = 0 := by dsimp only [c]; rw [ite_eq_right hk4, ite_eq_right hk5]
                have hcp : c (prev k) ≤ 6 := hc_le6 (prev k)
                omega
          have hout_ring : ∑ k : Fin m, s k ≤ 6 * (m : ℤ) :=
            cyclic_shift_amortize_le (by omega) s c 6 hpt
          have hout_eq : ∑ w : M.Vertex, send v w = ∑ k : Fin m, s k :=
            sum_neighbors_eq_ring_sum M hS d₀ hdeg_d0 (fun w => send v w)
              (fun w hna => by dsimp only [send]; rw [ite_eq_right (hd₀' ▸ hna)])
          unfold finalChargeOfSend; dsimp only [init]; rw [hout_eq]
          change 0 ≤ 24 * ((m : ℤ) - 6) + (∑ u : M.Vertex, send u v) - ∑ k : Fin m, s k
          omega

/-- **Unconditional General Planar Acyclic `8`-Coloring Theorem (Mitchem 1974):**
EVERY finite planar combinatorial map `M : CombMap D` (`M.IsPlanarMap`, with zero simplicity,
connectivity, girth, or triangulation assumptions!) admits an undirected acyclic `8`-coloring of
`M.toSimpleGraph`. -/
theorem planar_combMap_hasAcyclicEightColoring {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) :
    HasAcyclicColoring M.toSimpleGraph 8 := by
  suffices h : ∀ (n : ℕ) {D : Type} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.numVertices = n → M.IsPlanarMap → HasAcyclicColoring M.toSimpleGraph 8 from
    h M.numVertices M rfl hP
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ M hn hP
    by_cases hle8 : n ≤ 8
    · exact HasAcyclicColoring.of_card_le M.toSimpleGraph (by change M.numVertices ≤ 8; omega)
    -- Step 1: Simplify `M` (remove loops & parallel edges while preserving planarity and all simple edges).
    obtain ⟨D₁, hF₁, hDec₁, M₁, ι, hP₁, hS₁, hV₁, hι_inj, hι_adj, hι_cov⟩ := simplify_planar_map M hP
    suffices hM1 : HasAcyclicColoring M₁.toSimpleGraph 8 by
      rcases hM1 with ⟨c₁, hc₁⟩
      let c : M.Vertex → Fin 8 := fun v =>
        if h : ∃ v' : M₁.Vertex, ι v' = v then c₁ h.choose else 0
      have hc_eq : ∀ v' : M₁.Vertex, c (ι v') = c₁ v' := fun v' => by
        have hex : ∃ x : M₁.Vertex, ι x = ι v' := ⟨v', rfl⟩
        simp only [c, hex, ↓reduceDIte]
        exact congrArg c₁ (hι_inj hex.choose_spec)
      refine ⟨c, (isAcyclicColoring_iff_no_bichrom_cycle _ _ _).mpr ⟨?_, ?_⟩⟩
      · intro u v hadj
        obtain ⟨u', v', rfl, rfl⟩ := hι_cov u v hadj
        rw [hc_eq u', hc_eq v']
        exact hc₁.1 u' v' ((hι_adj u' v').mpr hadj)
      · intro a b m hm3 φ hstep hcol
        have hex : ∀ i : Fin m, ∃ v' : M₁.Vertex, ι v' = φ i := fun i => by
          obtain ⟨u', _, hu', _⟩ := hι_cov _ _ (hstep i)
          exact ⟨u', hu'⟩
        let ψ : Fin m ↪ M₁.Vertex :=
          ⟨fun i => (hex i).choose, fun i j hEq =>
            φ.injective ((hex i).choose_spec.symm.trans ((congrArg ι hEq).trans (hex j).choose_spec))⟩
        have hψ_step : ∀ i : Fin m,
            M₁.toSimpleGraph.Adj (ψ i) (ψ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := fun i => by
          rw [hι_adj]
          change M.toSimpleGraph.Adj (ι (hex i).choose) (ι (hex ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).choose)
          rw [(hex i).choose_spec, (hex _).choose_spec]
          exact hstep i
        have hψ_col : ∀ i : Fin m, c₁ (ψ i) = a ∨ c₁ (ψ i) = b := fun i => by
          have h1 := hc_eq (hex i).choose
          rw [(hex i).choose_spec] at h1
          change c₁ (hex i).choose = a ∨ c₁ (hex i).choose = b
          rw [← h1]; exact hcol i
        exact ((isAcyclicColoring_iff_no_bichrom_cycle _ _ _).mp hc₁).2 a b m hm3 ψ hψ_step hψ_col
    by_cases hlt₁ : M₁.numVertices < n
    · exact ih M₁.numVertices hlt₁ M₁ rfl hP₁
    have hV1_eq : M₁.numVertices = n := by omega
    have ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
        M'.IsPlanarMap → M'.numVertices < M₁.numVertices → HasAcyclicColoring M'.toSimpleGraph 8 :=
      fun M' hP' hlt => ih M'.numVertices (by omega) M' rfl hP'
    -- Step 2: Reduce to a connected simple planar map (`M₁.numComps = 1`).
    have hM1_ne : Nonempty M₁.Vertex := Fintype.card_pos_iff.mp (by change 0 < M₁.numVertices; omega)
    obtain ⟨v₀⟩ := hM1_ne
    obtain ⟨d₀, _⟩ := orbitOf_surjective M₁.σ v₀
    have hC1_pos : 1 ≤ M₁.numComps := Fintype.card_pos_iff.mpr ⟨M₁.compOf d₀⟩
    by_cases hconn : M₁.numComps = 1
    · -- Step 3: Reduce to a 2-connected (`NoCutVertex`) simple planar map via `of_clique_separator`.
      by_cases h2c : NoCutVertex M₁.toSimpleGraph
      · -- Step 4: Embed into a triangulation `M_T` via `exists_triangulation_supergraph`, color `M_T`, and pull back!
        obtain ⟨D_T, hFT, hDecT, M_T, e, hconnT, hPT, hST, hfaceT, hVT, hmapT⟩ :=
          exists_triangulation_supergraph M₁ hconn hP₁ hS₁ (by omega) h2c
        have hT_col : HasAcyclicColoring M_T.toSimpleGraph 8 := by
          by_contra hnoT
          exact triangulation_min_counterexample_false_k8 M_T hconnT hPT hST hfaceT hnoT
            (fun M' hP' hlt => ihV M' hP' (hVT ▸ hlt))
        exact hT_col.of_embedding ⟨e, fun h => hmapT _ _ h⟩ e.injective
      · unfold NoCutVertex at h2c
        push Not at h2c
        obtain ⟨v, A, B, hunion, hinter, hAne, hBne, hno_edge⟩ := h2c
        have hcover : ∀ x : M₁.Vertex, x ∈ A ∨ x ∈ B := fun x => by
          have hx : x ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ x
          exact Finset.mem_union.mp hx
        have hsep : ∀ a ∈ A, ∀ b ∈ B, a ∉ B → b ∉ A → ¬ M₁.toSimpleGraph.Adj a b :=
          fun a haA b hbB haB hbA => by
            have hav : a ≠ v := fun h => haB (by
              have hv : v ∈ A ∩ B := by rw [hinter]; exact Finset.mem_singleton_self v
              rw [h]; exact (Finset.mem_inter.mp hv).2)
            have hbv : b ≠ v := fun h => hbA (by
              have hv : v ∈ A ∩ B := by rw [hinter]; exact Finset.mem_singleton_self v
              rw [h]; exact (Finset.mem_inter.mp hv).1)
            exact hno_edge a (Finset.mem_sdiff.mpr ⟨haA, Finset.notMem_singleton.mpr hav⟩)
              b (Finset.mem_sdiff.mpr ⟨hbB, Finset.notMem_singleton.mpr hbv⟩)
        have hclique : ∀ u ∈ A ∩ B, ∀ w ∈ A ∩ B, u ≠ w → M₁.toSimpleGraph.Adj u w :=
          fun u hu w hw hne => by
            rw [hinter, Finset.mem_singleton] at hu hw
            exact absurd (hu.trans hw.symm) hne
        have hA_col : HasAcyclicColoring (inducedSubgraph M₁.toSimpleGraph {x : M₁.Vertex | x ∈ A}) 8 := by
          let DelA : Finset M₁.Vertex := Finset.univ \ A
          have hDelA_ne : DelA.Nonempty := by
            obtain ⟨b, hb⟩ := hBne
            rcases Finset.mem_sdiff.mp hb with ⟨hbB, hbv⟩
            refine ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hbA => ?_⟩⟩
            have hbi : b ∈ A ∩ B := Finset.mem_inter.mpr ⟨hbA, hbB⟩
            rw [hinter] at hbi; exact hbv hbi
          have hcol := planar_proper_induced_hasAcyclicColoring M₁ hP₁ (by omega) ihV DelA hDelA_ne
          let iso : GraphIso (inducedSubgraph M₁.toSimpleGraph {x : M₁.Vertex | x ∈ A})
              (inducedSubgraph M₁.toSimpleGraph {x : M₁.Vertex | x ∉ DelA}) :=
            ⟨⟨fun x => ⟨x.1, fun h => (Finset.mem_sdiff.mp h).2 x.2⟩,
              fun x => ⟨x.1, by by_contra h; exact x.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)⟩,
              fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩
          exact (HasAcyclicColoring.of_iso iso).mpr hcol
        have hB_col : HasAcyclicColoring (inducedSubgraph M₁.toSimpleGraph {x : M₁.Vertex | x ∈ B}) 8 := by
          let DelB : Finset M₁.Vertex := Finset.univ \ B
          have hDelB_ne : DelB.Nonempty := by
            obtain ⟨a, ha⟩ := hAne
            rcases Finset.mem_sdiff.mp ha with ⟨haA, hav⟩
            refine ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun haB => ?_⟩⟩
            have hai : a ∈ A ∩ B := Finset.mem_inter.mpr ⟨haA, haB⟩
            rw [hinter] at hai; exact hav hai
          have hcol := planar_proper_induced_hasAcyclicColoring M₁ hP₁ (by omega) ihV DelB hDelB_ne
          let iso : GraphIso (inducedSubgraph M₁.toSimpleGraph {x : M₁.Vertex | x ∈ B})
              (inducedSubgraph M₁.toSimpleGraph {x : M₁.Vertex | x ∉ DelB}) :=
            ⟨⟨fun x => ⟨x.1, fun h => (Finset.mem_sdiff.mp h).2 x.2⟩,
              fun x => ⟨x.1, by by_contra h; exact x.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)⟩,
              fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩
          exact (HasAcyclicColoring.of_iso iso).mpr hcol
        exact HasAcyclicColoring.of_clique_separator A B hcover hsep hclique hA_col hB_col
    · -- Disconnected case (`M₁.numComps ≥ 2`): color each connected component `M₁.compSub k` by IH!
      have hC_ge2 : 2 ≤ M₁.numComps := by omega
      have hsumV : ∑ k : M₁.Comp, (M₁.compSub k).numVertices = M₁.numVertices :=
        M₁.sum_compSub_numOrbits M₁.σ (fun k => (M₁.compSub k).σ) (fun _ _ => rfl) M₁.compOf_σ
      have hcomp_pos : ∀ k : M₁.Comp, 1 ≤ (M₁.compSub k).numVertices := fun k => by
        obtain ⟨d, hd⟩ := M₁.compOf_surjective k
        exact Fintype.card_pos_iff.mpr ⟨(M₁.compSub k).vertOf ⟨d, hd⟩⟩
      have hcomp_lt : ∀ k : M₁.Comp, (M₁.compSub k).numVertices < M₁.numVertices := fun k => by
        have hgt1 : 1 < Fintype.card M₁.Comp := by change 1 < M₁.numComps; omega
        obtain ⟨k', hk'⟩ := Fintype.exists_ne_of_one_lt_card hgt1 k
        have hpair : (M₁.compSub k).numVertices + (M₁.compSub k').numVertices ≤
            ∑ j : M₁.Comp, (M₁.compSub j).numVertices := by
          have hsub : ({k, k'} : Finset M₁.Comp) ⊆ Finset.univ := Finset.subset_univ _
          have hle : ∑ j ∈ ({k, k'} : Finset M₁.Comp), (M₁.compSub j).numVertices ≤
              ∑ j : M₁.Comp, (M₁.compSub j).numVertices :=
            Finset.sum_le_sum_of_subset hsub
          rw [Finset.sum_pair hk'.symm] at hle
          exact hle
        have := hcomp_pos k'; omega
      have hcomp_col : ∀ k : M₁.Comp, HasAcyclicColoring (M₁.compSub k).toSimpleGraph 8 := fun k =>
        ihV (M₁.compSub k) (M₁.isPlanarMap_compSub hP₁ k) (hcomp_lt k)
      let vComp : M₁.Vertex → M₁.Comp :=
        Quotient.lift M₁.compOf fun x y h => M₁.compOf_eq_iff.mpr (M₁.compRel_of_sameCycle_σ h)
      let compVertMap : ∀ k : M₁.Comp, (M₁.compSub k).Vertex → M₁.Vertex := fun k =>
        Quotient.lift (fun x => M₁.vertOf x.1) fun x y h =>
          orbitOf_eq_iff.mpr ((CombMap.restrictSub_sameCycle_iff M₁.σ (M₁.compSub k).σ (fun _ => rfl) x y).mp h)
      have hcompVert_inj : ∀ k : M₁.Comp, Function.Injective (compVertMap k) := fun k w₁ w₂ h => by
        obtain ⟨x₁, rfl⟩ := orbitOf_surjective (M₁.compSub k).σ w₁
        obtain ⟨x₂, rfl⟩ := orbitOf_surjective (M₁.compSub k).σ w₂
        exact orbitOf_eq_iff.mpr
          ((CombMap.restrictSub_sameCycle_iff M₁.σ (M₁.compSub k).σ (fun _ => rfl) x₁ x₂).mpr (orbitOf_eq_iff.mp h))
      have hcompVert_comp : ∀ (k : M₁.Comp) (w : (M₁.compSub k).Vertex), vComp (compVertMap k w) = k := fun k w => by
        obtain ⟨x, rfl⟩ := orbitOf_surjective (M₁.compSub k).σ w
        exact x.2
      have hex_pre : ∀ v : M₁.Vertex, ∃ w : (M₁.compSub (vComp v)).Vertex, compVertMap (vComp v) w = v := fun v => by
        obtain ⟨d, rfl⟩ := orbitOf_surjective M₁.σ v
        exact ⟨(M₁.compSub (M₁.compOf d)).vertOf ⟨d, rfl⟩, rfl⟩
      let c : M₁.Vertex → Fin 8 := fun v => (hcomp_col (vComp v)).choose (hex_pre v).choose
      have hc_on : ∀ (k : M₁.Comp) (w : (M₁.compSub k).Vertex),
          c (compVertMap k w) = (hcomp_col k).choose w := fun k w => by
        have haux : ∀ (k₁ k₂ : M₁.Comp) (hk : k₁ = k₂)
            (w₁ : (M₁.compSub k₁).Vertex) (w₂ : (M₁.compSub k₂).Vertex),
            compVertMap k₁ w₁ = compVertMap k₂ w₂ →
            (hcomp_col k₁).choose w₁ = (hcomp_col k₂).choose w₂ := by
          intro k₁ k₂ hk w₁ w₂ hEq
          subst hk
          exact congrArg _ (hcompVert_inj k₁ hEq)
        exact haux (vComp (compVertMap k w)) k (hcompVert_comp k w)
          (hex_pre (compVertMap k w)).choose w (hex_pre (compVertMap k w)).choose_spec
      have hadj_lift : ∀ u v : M₁.Vertex, M₁.toSimpleGraph.Adj u v →
          ∃ (k : M₁.Comp) (wu wv : (M₁.compSub k).Vertex),
            compVertMap k wu = u ∧ compVertMap k wv = v ∧ (M₁.compSub k).toSimpleGraph.Adj wu wv := by
        intro u v hadj
        obtain ⟨d, hdu, hdv⟩ := (M₁.toSimpleGraph_adj_iff_of_simple hS₁).mp hadj
        let k := M₁.compOf d
        let x : {z : D₁ // M₁.compOf z = k} := ⟨d, rfl⟩
        let wu : (M₁.compSub k).Vertex := (M₁.compSub k).vertOf x
        let wv : (M₁.compSub k).Vertex := (M₁.compSub k).vertOf ((M₁.compSub k).α x)
        have hwu : compVertMap k wu = u := hdu
        have hwv : compVertMap k wv = v := hdv
        have hne' : wu ≠ wv := fun h => hadj.ne (hwu.symm.trans ((congrArg (compVertMap k) h).trans hwv))
        exact ⟨k, wu, wv, hwu, hwv, hne', x, rfl, rfl⟩
      refine ⟨c, (isAcyclicColoring_iff_no_bichrom_cycle _ _ _).mpr ⟨?_, ?_⟩⟩
      · intro u v hadj
        obtain ⟨k, wu, wv, rfl, rfl, hadj'⟩ := hadj_lift u v hadj
        rw [hc_on k wu, hc_on k wv]
        exact (hcomp_col k).choose_spec.1 wu wv hadj'
      · intro a b m hm3 φ hstep hcol
        let k₀ : M₁.Comp := vComp (φ ⟨0, by omega⟩)
        have hall_k0 : ∀ t : ℕ, (ht : t < m) → vComp (φ ⟨t, ht⟩) = k₀ := fun t => by
          induction t with
          | zero => intro _; rfl
          | succ t iht =>
            intro ht
            obtain ⟨k, wu, wv, hu, hv, _⟩ := hadj_lift _ _ (hstep ⟨t, by omega⟩)
            have hmod : (t + 1) % m = t + 1 := Nat.mod_eq_of_lt ht
            have hnext : φ ⟨(t + 1) % m, Nat.mod_lt _ (by omega)⟩ = φ ⟨t + 1, ht⟩ := by
              congr 1; exact Fin.ext hmod
            rw [hnext] at hv
            have hku : k = k₀ := (hcompVert_comp k wu).symm.trans (by rw [hu]; exact iht (by omega))
            rw [← hv, hcompVert_comp k wv, hku]
        have hex_w : ∀ i : Fin m, ∃ w : (M₁.compSub k₀).Vertex, compVertMap k₀ w = φ i := fun i => by
          have hk : vComp (φ i) = k₀ := hall_k0 i.1 i.2
          obtain ⟨d, hd⟩ := orbitOf_surjective M₁.σ (φ i)
          have hd' : M₁.vertOf d = φ i := hd
          have hdk : M₁.compOf d = k₀ := by
            have : vComp (M₁.vertOf d) = M₁.compOf d := rfl
            rw [← this, hd']; exact hk
          exact ⟨(M₁.compSub k₀).vertOf ⟨d, hdk⟩, hd⟩
        let ψ : Fin m ↪ (M₁.compSub k₀).Vertex :=
          ⟨fun i => (hex_w i).choose, fun i j hEq =>
            φ.injective ((hex_w i).choose_spec.symm.trans
              ((congrArg (compVertMap k₀) hEq).trans (hex_w j).choose_spec))⟩
        have hψ_step : ∀ i : Fin m,
            (M₁.compSub k₀).toSimpleGraph.Adj (ψ i) (ψ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := fun i => by
          obtain ⟨k, wu, wv, hu, hv, hadj'⟩ := hadj_lift _ _ (hstep i)
          have hkk0 : k = k₀ := (hcompVert_comp k wu).symm.trans (by rw [hu]; exact hall_k0 i.1 i.2)
          subst hkk0
          have h1 : wu = ψ i := hcompVert_inj k₀ (hu.trans (hex_w i).choose_spec.symm)
          have h2 : wv = ψ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
            hcompVert_inj k₀ (hv.trans (hex_w _).choose_spec.symm)
          rwa [← h1, ← h2]
        have hψ_col : ∀ i : Fin m, (hcomp_col k₀).choose (ψ i) = a ∨ (hcomp_col k₀).choose (ψ i) = b := fun i => by
          have h1 := hc_on k₀ (hex_w i).choose
          rw [(hex_w i).choose_spec] at h1
          change (hcomp_col k₀).choose (hex_w i).choose = a ∨ (hcomp_col k₀).choose (hex_w i).choose = b
          rw [← h1]; exact hcol i
        exact ((isAcyclicColoring_iff_no_bichrom_cycle _ _ _).mp (hcomp_col k₀).choose_spec).2
          a b m hm3 ψ hψ_step hψ_col

end GeneralPlanarColoring

/-! ## Section 6: Universal Orientation Corollaries (`HoleRotation` & `DirectedTreewidth`) -/

section OrientationCorollaries

/-- Every orientation of any finite planar combinatorial map admits an integral directed acyclic
`4`-coloring. -/
theorem planar_combMap_oriented_hasDirectedAcyclicFourColoring
    {D : Type} [Fintype D] [DecidableEq D] (M : CombMap D) (hP : M.IsPlanarMap)
    (G_or : Digraph M.Vertex) (hOr : G_or.IsOriented)
    (hsub : ∀ u v : M.Vertex, G_or.adj u v → M.toSimpleGraph.Adj u v) :
    ∃ c : M.Vertex → Fin 4, G_or.IsAcyclicColoring 4 c :=
  hasAcyclicColoring_implies_directed_acyclicColoring
    (planar_combMap_hasAcyclicEightColoring M hP) G_or hOr hsub

/-- Every orientation of any finite planar combinatorial map admits a random induced DAG of vertex
marginal `1 / 4`. -/
theorem planar_combMap_oriented_hasRandomDAG_quarter
    {D : Type} [Fintype D] [DecidableEq D] (M : CombMap D) (hP : M.IsPlanarMap)
    (G_or : Digraph M.Vertex) (hOr : G_or.IsOriented)
    (hsub : ∀ u v : M.Vertex, G_or.adj u v → M.toSimpleGraph.Adj u v) :
    HasRandomDAG G_or (1 / 4 : ℝ) := by
  have h := hasAcyclicColoring_implies_randomDAG (by omega : 2 ≤ 8)
    (planar_combMap_hasAcyclicEightColoring M hP) G_or hOr hsub
  have heq : (2 : ℝ) / (8 : ℕ) = 1 / 4 := by norm_num
  rwa [heq] at h

/-- Every orientation of any finite planar combinatorial map admits a fractional acyclic cover of
total weight `4`. -/
theorem planar_combMap_oriented_hasFracAcyclicCover_four
    {D : Type} [Fintype D] [DecidableEq D] (M : CombMap D) (hP : M.IsPlanarMap)
    (G_or : Digraph M.Vertex) (hOr : G_or.IsOriented)
    (hsub : ∀ u v : M.Vertex, G_or.adj u v → M.toSimpleGraph.Adj u v) :
    G_or.HasFracAcyclicCover 4 := by
  have h := hasAcyclicColoring_implies_fracAcyclicCover (by omega : 2 ≤ 8)
    (planar_combMap_hasAcyclicEightColoring M hP) G_or hOr hsub
  have heq : ((8 : ℕ) : ℝ) / 2 = 4 := by norm_num
  rwa [heq] at h

/-- Every orientation of any simple planar combinatorial map of girth `≥ 6` admits an integral
directed acyclic `2`-coloring. -/
theorem planar_girth6_oriented_hasDirectedAcyclicTwoColoring
    {D : Type} [Fintype D] [DecidableEq D] (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hgirth6 : ∀ m : ℕ, 3 ≤ m → m < 6 → ¬ HasUndirCycleOfLen M.toSimpleGraph m)
    (G_or : Digraph M.Vertex) (hOr : G_or.IsOriented)
    (hsub : ∀ u v : M.Vertex, G_or.adj u v → M.toSimpleGraph.Adj u v) :
    ∃ c : M.Vertex → Fin 2, G_or.IsAcyclicColoring 2 c :=
  hasAcyclicColoring_implies_directed_acyclicColoring
    (planar_girth6_hasAcyclicFourColoring M hP hS hgirth6) G_or hOr hsub

/-- Every orientation of any simple planar combinatorial map of girth `≥ 8` admits a fractional
acyclic cover of weight `3 / 2` and a random induced DAG of marginal `2 / 3`. -/
theorem planar_girth8_oriented_hasFracAcyclicCover_threeHalves
    {D : Type} [Fintype D] [DecidableEq D] (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hgirth8 : ∀ m : ℕ, 3 ≤ m → m < 8 → ¬ HasUndirCycleOfLen M.toSimpleGraph m)
    (G_or : Digraph M.Vertex) (hOr : G_or.IsOriented)
    (hsub : ∀ u v : M.Vertex, G_or.adj u v → M.toSimpleGraph.Adj u v) :
    G_or.HasFracAcyclicCover (3 / 2 : ℝ) ∧ HasRandomDAG G_or (2 / 3 : ℝ) := by
  have hcol := planar_girth8_hasAcyclicThreeColoring M hP hS hgirth8
  have h1 := hasAcyclicColoring_implies_fracAcyclicCover (by omega : 2 ≤ 3) hcol G_or hOr hsub
  have h2 := hasAcyclicColoring_implies_randomDAG (by omega : 2 ≤ 3) hcol G_or hOr hsub
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- Every orientation of any finite `K₄`-minor-free graph admits a fractional acyclic cover of
weight `3 / 2` and a random induced DAG of marginal `2 / 3`. -/
theorem k4MinorFree_oriented_hasFracAcyclicCover_threeHalves
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : K4MinorFree G)
    (G_or : Digraph V) (hOr : G_or.IsOriented)
    (hsub : ∀ u v : V, G_or.adj u v → G.Adj u v) :
    G_or.HasFracAcyclicCover (3 / 2 : ℝ) ∧ HasRandomDAG G_or (2 / 3 : ℝ) := by
  have hcol := k4MinorFree_hasAcyclicThreeColoring hG
  have h1 := hasAcyclicColoring_implies_fracAcyclicCover (by omega : 2 ≤ 3) hcol G_or hOr hsub
  have h2 := hasAcyclicColoring_implies_randomDAG (by omega : 2 ≤ 3) hcol G_or hOr hsub
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- Every orientation of any finite subcubic graph (`Δ ≤ 3`) admits an integral directed acyclic
`2`-coloring. -/
theorem subcubic_oriented_hasDirectedAcyclicTwoColoring
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hΔ : ∀ v : V, undirDeg G v ≤ 3)
    (G_or : Digraph V) (hOr : G_or.IsOriented)
    (hsub : ∀ u v : V, G_or.adj u v → G.Adj u v) :
    ∃ c : V → Fin 2, G_or.IsAcyclicColoring 2 c :=
  hasAcyclicColoring_implies_directed_acyclicColoring
    (subcubic_hasAcyclicFourColoring hΔ) G_or hOr hsub

end OrientationCorollaries

end DATG.Core.AcyclicPlanarColoring
