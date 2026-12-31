/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.InCyclePacking
import DATG.Targets.BT
import DATG.Targets.BT.AllKSevenAndHighGirth
import DATG.Targets.BT.K4InCycleStructure
import Mathlib.Tactic

/-!
# DATG.Targets.BT.K4TriangleFreeMiracle — Pure-Analytic McCuaig-Free Triangle-Free `MinCEK4` Miracle, 3-Vertex DAG Magic Contraction, & Girth-6 Spanning Arborescence

Pure-analytic, 100% McCuaig-free, search-free structural theorems for triangle-free minimal
counterexamples `MinCEK4 N H` to the Bermond–Thomassen Conjecture at `k = 4` (Neon #144 Round 7,
Theorems 4, 5, and 6):

1. **Section 1 — Universal Shortest-Cycle Zero-Entrance Miracle (`MinCycleLenGe`, Round 7
   Theorem 4, `[McCuaig-free]`):**
   - `MinCycleLenGe` and `HasDirectedGirth` with bridge lemmas to `IsTriangleFree`,
     `IsInducedDirCycle`, induced subdigraphs, and `AllKSevenAndHighGirth.directedGirth`.
   - `shortest_cycle_hit_le_two_of_entrance` and `shortest_cycle_hit_le_three_of_dist_le_two`:
     closed-walk length bounds capping `|O(z) ∩ C|` at `≤ 2` (length-`1` entrance) and `≤ 3`
     (length-`2` entrance) on any shortest directed cycle `C`.
   - `shortest_cycle_zero_entrance_of_hit_ge_three`: in any finite digraph with `MinCycleLenGe D g`
     and any cycle `C` of length `g`, any `z ∉ C` with `3 ≤ |O(z) ∩ C|` receives zero arcs from `C`.
   - `minCEK4_shortest_cycle_hit_ge_three_preserves_inCycle_and_dom`: every `z ∉ C` with
     `3 ≤ |O(z) ∩ C|` retains its full in-neighborhood `I_{H-C}(z) = I_H(z)`, its in-cycle, and
     common predecessors inside `H - C` for every incident arc.
   - `minCEK4_shortest_cycle_max_hit_le_three_gives_inCycle_ce`: if every `z ∉ C` hits `C` at most
     `3` times, then `H.induce (univ \ C)` is a nonempty orientation of girth `≥ g` with `δ⁺ ≥ 4`,
     `InCycleAtDeg 4`, and `¬ HasKDisjointDirCycles 3`.
   - `minCEK4_girth4_univPreds_barrier`: at girth `4`, `|U(C)| ≤ 3`, `AcyclicOn H (U(C))`, zero
     arcs go from `C` to `I_H(z)` for every `z ∈ U(C)` (yielding three disjoint cycles avoiding
     `{z} ∪ (O_H(z) \ C)`), and for every `z ∈ U(C)` and `v ∈ O_H(z) \ C`, at most `5`
     three-hitters of `C` lie in `I_{H-C}(z) ∩ I_{H-C}(v)`.

2. **Section 2 — 3-Vertex DAG Magic Contraction Lemma (Round 7 Theorem 5, `[McCuaig-free]`):**
   - `exists_magic_contraction_of_triangleFree_outDeg_three`: in any finite triangle-free
     orientation `H` and for any `z` with `outDeg H z = 3` and `HasInCycle H z`, there exists an
     exit `v* ∈ O_H(z)` such that `H' = contractArcOutPruned H z v*` is an orientation with
     `ν(H') ≤ ν(H)`, preserves `HasInCycle` at EVERY surviving vertex `q ≠ z`, and decreases
     out-degree strictly by `1` on `I_H(z) ∩ I_H(v*)` and by `0` elsewhere.
   - `minCEK4_girth4_single_univPred_contraction_inCycle_ce` (Corollary 2): single-`4`-hitter
     contraction criterion producing a `k = 3` In-Cycle counterexample.

3. **Section 3 — Girth-6 Dichotomy Sharpening (Round 7 Theorem 6, `[McCuaig-free]`):**
   - `minCEK4_girth6_cyclic_outNbr_extPred_dist_le_two`: when some `t` has cyclic `O_H(t)`
     (cycle `K ⊆ O_H(t)`) and induced in-cycle `C_t ⊆ I_H(t)`, every `z ∈ E_H(C_t)` has a directed
     path of length `1` or `2` from `C_t` to `z`, zero arcs go from `K` to `E_H(C_t)`, and zero
     arcs go from `K` to `E_H(C')` for any `C' ⊆ E_H(C_t)`.
   - `minCEK4_girth6_cyclic_outNbr_len6_gives_inCycle_ce`: whenever `|C_t| = 6` and `O_H(t)` is
     cyclic, `∀ z ∉ C_t, |O_H(z) ∩ C_t| ≤ 3`, so `H - C_t` is a girth-`≥ 6` `k = 3` In-Cycle
     counterexample.
   - `IsSpanningArborescence`, `selectedSubdigraph`, `isSpanningArborescence_arc_card_and_unique_path`,
     and `minCEK4_girth6_all_acyclic_unique_spanning_arborescence`: when `O_H(x)` is acyclic for
     every `x`, every local in-cycle has length `6`, each `O_H(x)` has a unique source `f(x)`, the
     selected arcs inside `O_H(z)` form a unique `6`-arc spanning arborescence rooted at `f(z)`,
     `O_H(z) ∩ I_H(f(z)) = ∅`, and `1 ≤ |I_H(z) ∩ I_H(f(z))| ≤ 6` with
     `I_H(z) ∩ I_H(f(z)) ⊆ C_{f(z)}`.
-/

namespace DATG.Targets.BT.K4TriangleFreeMiracle

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Core.InCyclePacking
open DATG.Targets.BT (HasKDisjointDirCycles)
open DATG.Targets.BT.AllKSevenAndHighGirth (MinCEK4 directedGirth
  directedGirth_le_of_isDirCycle exists_isDirCycle_length_eq_directedGirth)
open DATG.Targets.BT.K4InCycleStructure (minCEK4_triangleFree_no_K44
  hasKDisjointDirCycles_iff_hasDisjointDirCycles)

/-! ## Private Walk & Cyclic-Arc Helpers -/

section WalkHelpers

variable {V : Type*}

private lemma isDirWalk_of_getElem {D : Digraph V} :
    ∀ {l : List V},
      (∀ (i : ℕ) (hi : i + 1 < l.length), D.adj (l[i]'(by omega)) (l[i + 1]'hi)) →
      IsDirWalk D l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: r, h =>
    ⟨h 0 (by simp), isDirWalk_of_getElem (l := b :: r) fun i hi => h (i + 1) (by simpa using hi)⟩

private lemma isDirWalk_cons_of_adj_head {D : Digraph V} {a : V} {p : List V}
    (hp : p ≠ []) (hadj : D.adj a (p.head hp)) (hw : IsDirWalk D p) :
    IsDirWalk D (a :: p) := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons b r => exact ⟨hadj, hw⟩

/-- Every nonempty closed directed walk contains a simple directed cycle of at most its length. -/
private lemma exists_dirCycle_of_closed_walk {D : Digraph V} :
    ∀ {l : List V} (hne : l ≠ []),
      IsDirWalk D l → D.adj (l.getLast hne) (l.head hne) →
      ∃ c : List V, IsDirCycle D c ∧ c.length ≤ l.length := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    intro hne hw hcl
    by_cases hnd : l.Nodup
    · exact ⟨l, ⟨hne, hnd, hw, hcl⟩, hn.le⟩
    · obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split_list hnd
      let sub : List V := a :: l₂
      have hsub_ne : sub ≠ [] := List.cons_ne_nil a l₂
      have hsub_lt : sub.length < n := by
        rw [← hn]; simp [sub]; omega
      have hsplit : l₁ ++ a :: l₂ ++ a :: l₃ = l₁ ++ ((sub ++ [a]) ++ l₃) := by
        simp [sub, List.append_assoc]
      have hw_sa : IsDirWalk D (sub ++ [a]) := by
        rw [hsplit] at hw
        exact isDirWalk_of_append_left (isDirWalk_of_append_right hw)
      have hsub_w : IsDirWalk D sub := isDirWalk_of_append_left hw_sa
      have hsub_cl : D.adj (sub.getLast hsub_ne) (sub.head hsub_ne) := by
        have hdrop : sub ++ [a] = sub.dropLast ++ sub.getLast hsub_ne :: a :: [] := by
          have := List.dropLast_append_getLast hsub_ne
          calc sub ++ [a] = (sub.dropLast ++ [sub.getLast hsub_ne]) ++ [a] := by rw [this]
            _ = sub.dropLast ++ sub.getLast hsub_ne :: a :: [] := by simp [List.append_assoc]
        rw [hdrop] at hw_sa
        simpa [sub] using isDirWalk_adj_of_cons_append hw_sa
      obtain ⟨c, hc, hcle⟩ := ih sub.length hsub_lt rfl hsub_ne hsub_w hsub_cl
      exact ⟨c, hc, hcle.trans (le_of_lt hsub_lt)⟩

/-- Forward cyclic arc walk from `C[j]` to `C[i]` along a directed cycle `C`, of length
`((i + C.length - j) % C.length) + 1`. -/
private lemma dicycle_arc_walk {D : Digraph V} {C : List V} (hC : IsDirCycle D C)
    {i j : ℕ} (hi : i < C.length) (hj : j < C.length) :
    let d : ℕ := (i + C.length - j) % C.length
    ∃ p : List V, ∃ hp : p ≠ [],
      p.length = d + 1 ∧
      IsDirWalk D p ∧
      p.head hp = C[j]'hj ∧
      p.getLast hp = C[i]'hi := by
  intro d
  have hlen_pos : 0 < C.length := by omega
  let p : List V := List.ofFn fun t : Fin (d + 1) => C[(j + t.1) % C.length]'(Nat.mod_lt _ hlen_pos)
  have hplen : p.length = d + 1 := List.length_ofFn
  have hp_ne : p ≠ [] := by intro h; rw [h] at hplen; simp at hplen
  have hp_head : p.head hp_ne = C[j]'hj := by
    rw [List.head_eq_getElem_zero hp_ne]
    simp only [p, List.getElem_ofFn, add_zero, Nat.mod_eq_of_lt hj]
  have hp_last : p.getLast hp_ne = C[i]'hi := by
    rw [List.getLast_eq_getElem hp_ne]
    simp only [p, List.getElem_ofFn]
    congr 1
    have hidx : p.length - 1 = d := by omega
    rw [hidx]
    dsimp only [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : j + (i + C.length - j) = i + C.length := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hp_walk : IsDirWalk D p := by
    refine isDirWalk_of_getElem fun t ht => ?_
    simp only [p, List.getElem_ofFn]
    have hadj := dicycle_adj_succ hC ((j + t) % C.length) (Nat.mod_lt _ hlen_pos)
    have hmod : ((j + t) % C.length + 1) % C.length = (j + (t + 1)) % C.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hge : C[((j + t) % C.length + 1) % C.length]'(Nat.mod_lt _ hlen_pos) =
        C[(j + (t + 1)) % C.length]'(Nat.mod_lt _ hlen_pos) := by congr 1
    exact hge ▸ hadj
  exact ⟨p, hp_ne, hplen, hp_walk, hp_head, hp_last⟩

private lemma index_eq_of_sub_mod_eq {g i j r : ℕ}
    (_hg : 0 < g) (hi : i < g) (hj : j < g) (hr : r ≤ g)
    (hmod : (i + g - j) % g = g - r) :
    j = (i + r) % g := by
  have hj_add : (j + (i + g - j) % g) % g = i := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : j + (i + g - j) = i + g := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  rw [hmod] at hj_add
  calc j = (j + g) % g := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    _ = (j + (g - r) + r) % g := by congr 1; omega
    _ = ((j + (g - r)) % g + r % g) % g := Nat.add_mod _ _ _
    _ = (i % g + r % g) % g := by rw [hj_add, Nat.mod_eq_of_lt hi]
    _ = (i + r) % g := (Nat.add_mod i r g).symm

private lemma outDeg_induce_sdiff_add_hitCount {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H) (S : Finset (Fin N)) (z : {v : Fin N // v ∈ Finset.univ \ S}) :
    outDeg (H.induce (Finset.univ \ S)) z + (outNeighbors H z.1 ∩ S).card = 7 := by
  rw [outDeg_induce_eq_filter_card]
  have h1 : ((Finset.univ \ S).filter fun w => H.adj z.1 w) = outNeighbors H z.1 \ S := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_outNeighbors_iff,
      and_comm]
  rw [h1, Finset.card_sdiff_add_card_inter, card_outNeighbors, hCE.out_regular_seven z.1]

end WalkHelpers

/-! ## Section 1: Universal Shortest-Cycle Zero-Entrance Miracle (`g ∈ {4, 5, 6}`, Round 7 Theorem 4) -/

section ShortestCycleZeroEntrance

variable {V : Type*}

/-- Every simple directed cycle in `D` has length at least `g`. -/
def MinCycleLenGe (D : Digraph V) (g : ℕ) : Prop :=
  ∀ c : List V, IsDirCycle D c → g ≤ c.length

/-- `D` has directed girth exactly `g`: every directed cycle has length `≥ g`, and `D` contains
a directed cycle of length `g`. -/
def HasDirectedGirth (D : Digraph V) (g : ℕ) : Prop :=
  MinCycleLenGe D g ∧ ∃ c : List V, IsDirCycle D c ∧ c.length = g

lemma minCycleLenGe_mono {D : Digraph V} {g₁ g₂ : ℕ} (hle : g₁ ≤ g₂) (h : MinCycleLenGe D g₂) :
    MinCycleLenGe D g₁ :=
  fun c hc => hle.trans (h c hc)

lemma isTriangleFree_of_minCycleLenGe_four {D : Digraph V} (h : MinCycleLenGe D 4) :
    IsTriangleFree D := by
  intro a b c ⟨hab, hbc, hca⟩
  have hlen := h [a, b, c] (isDirTriangle_of_adj hab hbc hca).isDirCycle
  simp at hlen

lemma minCycleLenGe_induce {D : Digraph V} {S : Finset V} {g : ℕ} (h : MinCycleLenGe D g) :
    MinCycleLenGe (D.induce S) g := by
  intro c hc
  obtain ⟨hcD, _⟩ := lift_dirCycle_from_induce hc
  simpa using h (c.map Subtype.val) hcD

lemma hasDirectedGirth_iff_directedGirth_eq {D : Digraph V} {g : ℕ}
    (hex : ∃ c : List V, IsDirCycle D c) :
    HasDirectedGirth D g ↔ directedGirth D = g := by
  constructor
  · rintro ⟨hge, c, hc, hlen⟩
    have hle : directedGirth D ≤ g := hlen ▸ directedGirth_le_of_isDirCycle hc
    obtain ⟨c₀, hc₀, hlen₀⟩ := exists_isDirCycle_length_eq_directedGirth hex
    have hge' : g ≤ directedGirth D := hlen₀ ▸ hge c₀ hc₀
    omega
  · intro heq
    refine ⟨fun c hc => heq ▸ directedGirth_le_of_isDirCycle hc, ?_⟩
    obtain ⟨c₀, hc₀, hlen₀⟩ := exists_isDirCycle_length_eq_directedGirth hex
    exact ⟨c₀, hc₀, hlen₀.trans heq⟩

lemma isInducedDirCycle_of_minCycleLenGe_of_length_eq {D : Digraph V} {g : ℕ}
    (hg : MinCycleLenGe D g) {C : List V} (hC : IsDirCycle D C) (hClen : C.length = g) :
    IsInducedDirCycle D C := by
  refine ⟨hC, fun i j hi hj hadj => ?_⟩
  by_contra hne_succ
  have h2 : 2 ≤ C.length := dicycle_length_ge_two hC
  have hlen_pos : 0 < C.length := by omega
  obtain ⟨p, hp_ne, hp_len, hp_walk, hp_head, hp_last⟩ := dicycle_arc_walk hC hi hj
  have hcl : D.adj (p.getLast hp_ne) (p.head hp_ne) := by rw [hp_last, hp_head]; exact hadj
  obtain ⟨c', hc', hc'_le⟩ := exists_dirCycle_of_closed_walk hp_ne hp_walk hcl
  have hc'_ge : g ≤ c'.length := hg c' hc'
  have hd_lt : (i + C.length - j) % C.length < C.length := Nat.mod_lt _ hlen_pos
  have hd_eq : (i + C.length - j) % C.length = C.length - 1 := by omega
  exact hne_succ (index_eq_of_sub_mod_eq hlen_pos hi hj (by omega) hd_eq)

/-- **Length-1 Entrance Hit Cap on Any Shortest Cycle:**
If `MinCycleLenGe D g`, `C` is a directed cycle of length `g`, and `C` sends at least one arc
`c → z`, then `|O_D(z) ∩ C| ≤ 2`. -/
theorem shortest_cycle_hit_le_two_of_entrance [Fintype V] [DecidableEq V]
    {D : Digraph V} {g : ℕ} (hg : MinCycleLenGe D g)
    {C : List V} (hC : IsDirCycle D C) (hClen : C.length = g)
    {z : V} (hent : ∃ c ∈ C, D.adj c z) :
    (outNeighbors D z ∩ C.toFinset).card ≤ 2 := by
  obtain ⟨c₀, hc₀C, hc₀z⟩ := hent
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc₀C
  have h2 : 2 ≤ C.length := dicycle_length_ge_two hC
  have hlen_pos : 0 < C.length := by omega
  let T : Finset V :=
    {C[(i + 1) % C.length]'(Nat.mod_lt _ hlen_pos),
     C[(i + 2) % C.length]'(Nat.mod_lt _ hlen_pos)}
  have hsub : outNeighbors D z ∩ C.toFinset ⊆ T := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwO, hwC⟩
    have hzw : D.adj z w := mem_outNeighbors_iff.mp hwO
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hwC)
    obtain ⟨p, hp_ne, hp_len, hp_walk, hp_head, hp_last⟩ := dicycle_arc_walk hC hi hj
    have hzp_walk : IsDirWalk D (z :: p) :=
      isDirWalk_cons_of_adj_head hp_ne (hp_head.symm ▸ hzw) hp_walk
    have hzp_cl : D.adj ((z :: p).getLast (List.cons_ne_nil z p))
        ((z :: p).head (List.cons_ne_nil z p)) := by
      rw [List.getLast_cons hp_ne, List.head_cons, hp_last]; exact hc₀z
    obtain ⟨c', hc', hc'_le⟩ := exists_dirCycle_of_closed_walk (List.cons_ne_nil z p) hzp_walk hzp_cl
    have hc'_ge : g ≤ c'.length := hg c' hc'
    simp only [List.length_cons, hp_len] at hc'_le
    have hd_lt : (i + C.length - j) % C.length < C.length := Nat.mod_lt _ hlen_pos
    have hcases : (i + C.length - j) % C.length = C.length - 1 ∨
        (i + C.length - j) % C.length = C.length - 2 := by omega
    simp only [T, Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with hd1 | hd2
    · left
      have hj1 := index_eq_of_sub_mod_eq hlen_pos hi hj (by omega) hd1
      congr 1
    · right
      have hj2 := index_eq_of_sub_mod_eq hlen_pos hi hj (by omega) hd2
      congr 1
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- **Length-2 Entrance Hit Cap on Any Shortest Cycle (`3 ≤ g`):**
If `MinCycleLenGe D g` with `3 ≤ g`, `C` is a directed cycle of length `g`, and `C` reaches `z`
by a directed path of length `2` (`c → u → z`), then `|O_D(z) ∩ C| ≤ 3`. -/
theorem shortest_cycle_hit_le_three_of_dist_two [Fintype V] [DecidableEq V]
    {D : Digraph V} {g : ℕ} (hg3 : 3 ≤ g) (hg : MinCycleLenGe D g)
    {C : List V} (hC : IsDirCycle D C) (hClen : C.length = g)
    {z : V} (hdist2 : ∃ c ∈ C, ∃ u : V, D.adj c u ∧ D.adj u z) :
    (outNeighbors D z ∩ C.toFinset).card ≤ 3 := by
  obtain ⟨c₀, hc₀C, u, hc₀u, huz⟩ := hdist2
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc₀C
  have hlen_pos : 0 < C.length := by omega
  let T : Finset V :=
    {C[(i + 1) % C.length]'(Nat.mod_lt _ hlen_pos),
     C[(i + 2) % C.length]'(Nat.mod_lt _ hlen_pos),
     C[(i + 3) % C.length]'(Nat.mod_lt _ hlen_pos)}
  have hsub : outNeighbors D z ∩ C.toFinset ⊆ T := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwO, hwC⟩
    have hzw : D.adj z w := mem_outNeighbors_iff.mp hwO
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hwC)
    obtain ⟨p, hp_ne, hp_len, hp_walk, hp_head, hp_last⟩ := dicycle_arc_walk hC hi hj
    have hzp_walk : IsDirWalk D (z :: p) :=
      isDirWalk_cons_of_adj_head hp_ne (hp_head.symm ▸ hzw) hp_walk
    have huzp_walk : IsDirWalk D (u :: z :: p) := ⟨huz, hzp_walk⟩
    have huzp_cl : D.adj ((u :: z :: p).getLast (List.cons_ne_nil u _))
        ((u :: z :: p).head (List.cons_ne_nil u _)) := by
      rw [List.getLast_cons (List.cons_ne_nil z p), List.getLast_cons hp_ne,
        List.head_cons, hp_last]
      exact hc₀u
    obtain ⟨c', hc', hc'_le⟩ :=
      exists_dirCycle_of_closed_walk (List.cons_ne_nil u _) huzp_walk huzp_cl
    have hc'_ge : g ≤ c'.length := hg c' hc'
    simp only [List.length_cons, hp_len] at hc'_le
    have hd_lt : (i + C.length - j) % C.length < C.length := Nat.mod_lt _ hlen_pos
    have hcases : (i + C.length - j) % C.length = C.length - 1 ∨
        (i + C.length - j) % C.length = C.length - 2 ∨
        (i + C.length - j) % C.length = C.length - 3 := by omega
    simp only [T, Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with hd1 | hd2 | hd3
    · left
      have hj1 := index_eq_of_sub_mod_eq hlen_pos hi hj (by omega) hd1
      congr 1
    · right; left
      have hj2 := index_eq_of_sub_mod_eq hlen_pos hi hj (by omega) hd2
      congr 1
    · right; right
      have hj3 := index_eq_of_sub_mod_eq hlen_pos hi hj (by omega) hd3
      congr 1
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

/-- **Universal Shortest-Cycle Zero-Entrance Miracle (Round 7 Theorem 4(a), `[McCuaig-free]`):**
In any finite digraph `D` with all directed cycles of length `≥ g` (in particular any orientation
with `g ∈ {4, 5, 6}`), for any directed cycle `C` of length `g` and any vertex `z ∉ C` sending at
least `3` arcs into `C` (`3 ≤ |O_D(z) ∩ C|`), **ZERO arcs go from `C` to `z`**. -/
theorem shortest_cycle_zero_entrance_of_hit_ge_three [Fintype V] [DecidableEq V]
    {D : Digraph V} {g : ℕ} (hg : MinCycleLenGe D g)
    {C : List V} (hC : IsDirCycle D C) (hClen : C.length = g)
    {z : V} (_hz : z ∉ C) (hhit : 3 ≤ (outNeighbors D z ∩ C.toFinset).card) :
    ∀ c ∈ C, ¬ D.adj c z := by
  intro c hc hcz
  have hle := shortest_cycle_hit_le_two_of_entrance hg hC hClen ⟨c, hc, hcz⟩
  omega

/-- **In-Neighborhood, In-Cycle, and Incident-Arc-Domination Preservation (Theorem 4(a) for `MinCEK4`):**
In any `MinCEK4` with `MinCycleLenGe H g` and shortest cycle `C` (`C.length = g`), every
`z ∈ R = univ \ C` with `3 ≤ |O_H(z) ∩ C|` receives zero arcs from `C`, retains its entire
in-neighborhood `I_{H-C}(z) = I_H(z)`, retains a directed cycle in `I_{H-C}(z)`, and retains common
predecessors inside `H - C` for every incident arc (incoming or outgoing). -/
theorem minCEK4_shortest_cycle_hit_ge_three_preserves_inCycle_and_dom
    {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H) {g : ℕ} (hg : MinCycleLenGe H g)
    {C : List (Fin N)} (hC : IsDirCycle H C) (hClen : C.length = g)
    (z : {v : Fin N // v ∈ Finset.univ \ C.toFinset})
    (hhit : 3 ≤ (outNeighbors H z.1 ∩ C.toFinset).card) :
    let R := Finset.univ \ C.toFinset
    let H' := H.induce R
    (∀ c ∈ C, ¬ H.adj c z.1) ∧
    inNeighbors H z.1 ⊆ R ∧
    (inNeighbors H' z).image Subtype.val = inNeighbors H z.1 ∧
    HasInCycle H' z ∧
    (∀ u : {v : Fin N // v ∈ R}, H'.adj u z → ∃ p : {v : Fin N // v ∈ R}, H'.adj p u ∧ H'.adj p z) ∧
    (∀ v : {v : Fin N // v ∈ R}, H'.adj z v → ∃ p : {v : Fin N // v ∈ R}, H'.adj p z ∧ H'.adj p v) := by
  intro R H'
  have hz_not_C : z.1 ∉ C := fun h => (Finset.mem_sdiff.mp z.2).2 (List.mem_toFinset.mpr h)
  have hno_ent : ∀ c ∈ C, ¬ H.adj c z.1 :=
    shortest_cycle_zero_entrance_of_hit_ge_three hg hC hClen hz_not_C hhit
  have hin_sub_R : inNeighbors H z.1 ⊆ R := by
    intro p hp
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, fun hpC => ?_⟩
    exact hno_ent p (List.mem_toFinset.mp hpC) (mem_inNeighbors_iff.mp hp)
  have hin_img : (inNeighbors H' z).image Subtype.val = inNeighbors H z.1 := by
    ext p
    simp only [Finset.mem_image, mem_inNeighbors_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact hq
    · intro hpz
      exact ⟨⟨p, hin_sub_R (mem_inNeighbors_iff.mpr hpz)⟩, hpz, rfl⟩
  have hincyc : HasInCycle H' z := by
    have hin_z : ∃ u : Fin N, H.adj u z.1 := by
      have hpos : 0 < inDeg H z.1 := by have := hCE.inDeg_ge_three z.1; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨u, (Finset.mem_filter.mp hu).2⟩
    obtain ⟨cz, hcz_ind, hcz_in⟩ :=
      arcDominated_inNeighbors_has_induced_dirCycle hCE.arc_dominated hin_z
    obtain ⟨cz', hcz', hmap⟩ := restrict_dirCycle_to_induce (S := R) hcz_ind.1
      fun u hu => hin_sub_R (mem_inNeighbors_iff.mpr (hcz_in u hu))
    refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨cz', hcz', fun u hu => ?_⟩
    exact hcz_in u.1 (hmap ▸ List.mem_map.mpr ⟨u, hu, rfl⟩)
  have hdom_in : ∀ u : {v : Fin N // v ∈ R}, H'.adj u z →
      ∃ p : {v : Fin N // v ∈ R}, H'.adj p u ∧ H'.adj p z := by
    intro u huz
    obtain ⟨p, hpu, hpz⟩ := hCE.arc_dominated u.1 z.1 huz
    exact ⟨⟨p, hin_sub_R (mem_inNeighbors_iff.mpr hpz)⟩, hpu, hpz⟩
  have hdom_out : ∀ v : {v : Fin N // v ∈ R}, H'.adj z v →
      ∃ p : {v : Fin N // v ∈ R}, H'.adj p z ∧ H'.adj p v := by
    intro v hzv
    obtain ⟨p, hpz, hpv⟩ := hCE.arc_dominated z.1 v.1 hzv
    exact ⟨⟨p, hin_sub_R (mem_inNeighbors_iff.mpr hpz)⟩, hpz, hpv⟩
  exact ⟨hno_ent, hin_sub_R, hin_img, hincyc, hdom_in, hdom_out⟩

/-- **Reduction to the `k = 3` In-Cycle Conjecture (Round 7 Theorem 4(b), `[McCuaig-free]`):**
In any `MinCEK4` with `MinCycleLenGe H g` and shortest cycle `C` (`C.length = g`), if
`∀ z ∉ C, |O_H(z) ∩ C| ≤ 3`, then `H' = H.induce (univ \ C)` is a nonempty orientation of girth
`≥ g` with `δ⁺ ≥ 4`, `InCycleAtDeg 4`, and `¬ HasKDisjointDirCycles 3`. -/
theorem minCEK4_shortest_cycle_max_hit_le_three_gives_inCycle_ce
    {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H) {g : ℕ} (hg : MinCycleLenGe H g)
    {C : List (Fin N)} (hC : IsDirCycle H C) (hClen : C.length = g)
    (hmax : ∀ z : Fin N, z ∉ C → (outNeighbors H z ∩ C.toFinset).card ≤ 3) :
    let R := Finset.univ \ C.toFinset
    let H' := H.induce R
    Nonempty {v : Fin N // v ∈ R} ∧
    IsOriented H' ∧
    MinCycleLenGe H' g ∧
    (∀ z : {v : Fin N // v ∈ R}, 4 ≤ outDeg H' z) ∧
    InCycleAtDeg H' 4 ∧
    ¬ HasKDisjointDirCycles H' 3 := by
  intro R H'
  have hC_ind : IsInducedDirCycle H C := isInducedDirCycle_of_minCycleLenGe_of_length_eq hg hC hClen
  have hRne : Nonempty {v : Fin N // v ∈ R} := by
    obtain ⟨cE, hcE, hcE_prop⟩ := external_predecessor_cycle_of_induced hCE.oriented hCE.arc_dominated hC_ind
    have hne : cE ≠ [] := hcE.choose
    let w := cE.head hne
    have hw_notC : w ∉ C := (hcE_prop w (List.head_mem hne)).1
    exact ⟨⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h => hw_notC (List.mem_toFinset.mp h)⟩⟩⟩
  have hori' : IsOriented H' := fun u v huv hvu => hCE.oriented u.1 v.1 huv hvu
  have hg' : MinCycleLenGe H' g := minCycleLenGe_induce hg
  have hdeg4 : ∀ z : {v : Fin N // v ∈ R}, 4 ≤ outDeg H' z := fun z => by
    have hsp : outDeg H' z + (outNeighbors H z.1 ∩ C.toFinset).card = 7 :=
      outDeg_induce_sdiff_add_hitCount hCE C.toFinset z
    have hz_notC : z.1 ∉ C := fun h => (Finset.mem_sdiff.mp z.2).2 (List.mem_toFinset.mpr h)
    have hle := hmax z.1 hz_notC
    omega
  have hincyc4 : InCycleAtDeg H' 4 := fun z hz4 => by
    have hsp : outDeg H' z + (outNeighbors H z.1 ∩ C.toFinset).card = 7 :=
      outDeg_induce_sdiff_add_hitCount hCE C.toFinset z
    exact (minCEK4_shortest_cycle_hit_ge_three_preserves_inCycle_and_dom hCE hg hC hClen z
      (by omega)).2.2.2.1
  have hno3 : ¬ HasKDisjointDirCycles H' 3 := by
    intro h3
    obtain ⟨K3, hK3_cyc, hK3_inR, hK3_disj⟩ := lift_hasDisjointDirCycles_from_induce h3
    refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad hC (hK3_cyc 0) (hK3_cyc 1) (hK3_cyc 2)
      (fun v hvC hv0 => (Finset.mem_sdiff.mp (hK3_inR 0 v hv0)).2 (List.mem_toFinset.mpr hvC))
      (fun v hvC hv1 => (Finset.mem_sdiff.mp (hK3_inR 1 v hv1)).2 (List.mem_toFinset.mpr hvC))
      (fun v hvC hv2 => (Finset.mem_sdiff.mp (hK3_inR 2 v hv2)).2 (List.mem_toFinset.mpr hvC))
      (hK3_disj 0 1 (by decide)) (hK3_disj 0 2 (by decide)) (hK3_disj 1 2 (by decide)))
  exact ⟨hRne, hori', hg', hdeg4, hincyc4, hno3⟩

/-- **4-Cycle Universal-Predecessor Barrier & Sharp 3-Hitter Cap (Round 7 Theorem 4(c), `[McCuaig-free]`):**
In any girth-`≥ 4` `MinCEK4` with a `4`-cycle `C`:
1. `|U(C)| ≤ 3` and `AcyclicOn H (U(C))`;
2. In `H' = H.induce (univ \ C)`, every vertex has `outDeg H' z ≥ 3`, with `outDeg H' z = 3 ↔ z ∈ U(C)`;
3. For every `z ∈ U(C)`, zero arcs go from `C` to `I_H(z)`, and for any in-cycle `C_z ⊆ I_H(z)`
   and external predecessor cycle `K ⊆ E_H(C_z)`, `(C, C_z, K)` are three pairwise disjoint cycles
   completely avoiding `{z} ∪ (O_H(z) \ C)`;
4. For every `z ∈ U(C)` and `v ∈ O_H(z) \ C`, at most `5` three-hitters of `C` lie in
   `I_{H-C}(z) ∩ I_{H-C}(v)`. -/
theorem minCEK4_girth4_univPreds_barrier {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    (hg4 : MinCycleLenGe H 4) {C : List (Fin N)} (hC : IsDirCycle H C) (hClen : C.length = 4) :
    let S := C.toFinset
    let R := Finset.univ \ S
    let H' := H.induce R
    let U := univPreds H S
    U.card ≤ 3 ∧
    AcyclicOn H U ∧
    (∀ z : {v : Fin N // v ∈ R}, 3 ≤ outDeg H' z ∧ (outDeg H' z = 3 ↔ z.1 ∈ U)) ∧
    (∀ z ∈ U, ∀ c ∈ C, ∀ p ∈ inNeighbors H z, ¬ H.adj c p) ∧
    (∀ z ∈ U, ∀ Cz K : List (Fin N),
      IsDirCycle H Cz → (∀ p ∈ Cz, H.adj p z) →
      IsDirCycle H K → (∀ u ∈ K, u ∉ Cz ∧ ∃ p ∈ Cz, H.adj u p) →
      (∀ w, w ∈ C → w ∉ Cz) ∧ (∀ w, w ∈ C → w ∉ K) ∧ (∀ w, w ∈ Cz → w ∉ K) ∧
      (∀ w, w ∈ C ∨ w ∈ Cz ∨ w ∈ K → w ≠ z) ∧
      (∀ w, w ∈ C ∨ w ∈ Cz ∨ w ∈ K → w ∉ outNeighbors H z \ S)) ∧
    (∀ z ∈ U, ∀ v ∈ outNeighbors H z \ S,
      ((inNeighbors H z ∩ inNeighbors H v ∩ R).filter
        fun p => (outNeighbors H p ∩ S).card = 3).card ≤ 5) := by
  intro S R H' U
  have htf : IsTriangleFree H := isTriangleFree_of_minCycleLenGe_four hg4
  have hnoK44 : ¬ HasDirBiclique H 4 4 := minCEK4_triangleFree_no_K44 hCE htf
  have hCnd : C.Nodup := hC.choose_spec.1
  have hScard : S.card = 4 := by rw [List.toFinset_card_of_nodup hCnd, hClen]
  -- 1. `U.card ≤ 3` by `¬ HasDirBiclique H 4 4`, forcing `AcyclicOn H U` since every cycle has length `≥ 4`.
  have hUle3 : U.card ≤ 3 := by
    by_contra hge
    have h4 : 4 ≤ U.card := by omega
    obtain ⟨U₀, hU₀sub, hU₀card⟩ := Finset.exists_subset_card_eq h4
    refine hnoK44 ⟨U₀, S, (disjoint_univPreds_self H S).mono_left hU₀sub, hU₀card, hScard, ?_⟩
    intro u hu s hs
    exact (mem_univPreds_iff.mp (hU₀sub hu)) s hs
  have hUacyc : AcyclicOn H U := by
    rw [acyclicOn_iff_no_dirCycle_in]
    intro c hc hcU
    have hge4 : 4 ≤ c.length := hg4 c hc
    have hsub : c.toFinset ⊆ U := fun x hx => hcU x (List.mem_toFinset.mp hx)
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hc.choose_spec.1] at hle
    omega
  -- 2. Degree-3 characterization in `H'`.
  have hdeg3 : ∀ z : {v : Fin N // v ∈ R}, 3 ≤ outDeg H' z ∧ (outDeg H' z = 3 ↔ z.1 ∈ U) := by
    intro z
    have hsp : outDeg H' z + (outNeighbors H z.1 ∩ S).card = 7 :=
      outDeg_induce_sdiff_add_hitCount hCE S z
    have hle4 : (outNeighbors H z.1 ∩ S).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hScard.le
    refine ⟨by omega, ?_⟩
    rw [mem_univPreds_iff]
    constructor
    · intro h3 s hsS
      have hcard4 : (outNeighbors H z.1 ∩ S).card = 4 := by omega
      have heq : outNeighbors H z.1 ∩ S = S :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hsI : s ∈ outNeighbors H z.1 ∩ S := heq.symm ▸ hsS
      exact mem_outNeighbors_iff.mp (Finset.mem_inter.mp hsI).1
    · intro hall
      have heq : outNeighbors H z.1 ∩ S = S := by
        ext s
        simp only [Finset.mem_inter, mem_outNeighbors_iff, and_iff_right_iff_imp]
        exact hall s
      rw [heq, hScard] at hsp
      omega
  -- 3. Zero arcs `C → I_H(z)` for `z ∈ U`, and three-cycle barrier.
  have hnoCI : ∀ z ∈ U, ∀ c ∈ C, ∀ p ∈ inNeighbors H z, ¬ H.adj c p := by
    intro z hzU c hcC p hpI hcp
    have hzc : H.adj z c := (mem_univPreds_iff.mp hzU) c (List.mem_toFinset.mpr hcC)
    have hpz : H.adj p z := mem_inNeighbors_iff.mp hpI
    exact htf z c p ⟨hzc, hcp, hpz⟩
  have hbarrier : ∀ z ∈ U, ∀ Cz K : List (Fin N),
      IsDirCycle H Cz → (∀ p ∈ Cz, H.adj p z) →
      IsDirCycle H K → (∀ u ∈ K, u ∉ Cz ∧ ∃ p ∈ Cz, H.adj u p) →
      (∀ w, w ∈ C → w ∉ Cz) ∧ (∀ w, w ∈ C → w ∉ K) ∧ (∀ w, w ∈ Cz → w ∉ K) ∧
      (∀ w, w ∈ C ∨ w ∈ Cz ∨ w ∈ K → w ≠ z) ∧
      (∀ w, w ∈ C ∨ w ∈ Cz ∨ w ∈ K → w ∉ outNeighbors H z \ S) := by
    intro z hzU Cz K _ hCz_in _ hK_ext
    have hC_Cz : ∀ w, w ∈ C → w ∉ Cz := fun w hwC hwCz =>
      hCE.oriented z w ((mem_univPreds_iff.mp hzU) w (List.mem_toFinset.mpr hwC)) (hCz_in w hwCz)
    have hC_K : ∀ w, w ∈ C → w ∉ K := fun w hwC hwK => by
      obtain ⟨_, p, hpCz, hwp⟩ := hK_ext w hwK
      exact hnoCI z hzU w hwC p (mem_inNeighbors_iff.mpr (hCz_in p hpCz)) hwp
    have hCz_K : ∀ w, w ∈ Cz → w ∉ K := fun w hwCz hwK => (hK_ext w hwK).1 hwCz
    have hne_z : ∀ w, w ∈ C ∨ w ∈ Cz ∨ w ∈ K → w ≠ z := by
      rintro w (hwC | hwCz | hwK) rfl
      · exact H.loopless w ((mem_univPreds_iff.mp hzU) w (List.mem_toFinset.mpr hwC))
      · exact H.loopless w (hCz_in w hwCz)
      · obtain ⟨_, p, hpCz, hwp⟩ := hK_ext w hwK
        exact hCE.oriented w p hwp (hCz_in p hpCz)
    have havoid_O : ∀ w, w ∈ C ∨ w ∈ Cz ∨ w ∈ K → w ∉ outNeighbors H z \ S := by
      rintro w (hwC | hwCz | hwK) hwO
      · exact (Finset.mem_sdiff.mp hwO).2 (List.mem_toFinset.mpr hwC)
      · exact hCE.oriented z w (mem_outNeighbors_iff.mp (Finset.mem_sdiff.mp hwO).1) (hCz_in w hwCz)
      · obtain ⟨_, p, hpCz, hwp⟩ := hK_ext w hwK
        exact htf z w p ⟨mem_outNeighbors_iff.mp (Finset.mem_sdiff.mp hwO).1, hwp, hCz_in p hpCz⟩
    exact ⟨hC_Cz, hC_K, hCz_K, hne_z, havoid_O⟩
  -- 4. Sharp 3-hitter cap `≤ 5` in `I_{H-C}(z) ∩ I_{H-C}(v)`.
  have hcap5 : ∀ z ∈ U, ∀ v ∈ outNeighbors H z \ S,
      ((inNeighbors H z ∩ inNeighbors H v ∩ R).filter
        fun p => (outNeighbors H p ∩ S).card = 3).card ≤ 5 := by
    intro z hzU v hvO
    let T3 : Finset (Fin N) :=
      (inNeighbors H z ∩ inNeighbors H v ∩ R).filter fun p => (outNeighbors H p ∩ S).card = 3
    have hzv : H.adj z v := mem_outNeighbors_iff.mp (Finset.mem_sdiff.mp hvO).1
    have hzv_ne : z ≠ v := fun h => H.loopless z (h ▸ hzv)
    have hz_notS : z ∉ S := Finset.disjoint_left.mp (disjoint_univPreds_self H S) hzU
    have hv_notS : v ∉ S := (Finset.mem_sdiff.mp hvO).2
    let M : Fin N → Finset (Fin N) := fun a => T3.filter fun p => ¬ H.adj p a
    -- Every `p ∈ T3` misses exactly `1` vertex of `S`, so `∑ a ∈ S, (M a).card = T3.card`.
    have hmiss_one : ∀ p ∈ T3, (S.filter fun a => ¬ H.adj p a).card = 1 := by
      intro p hp
      have hhit3 : (outNeighbors H p ∩ S).card = 3 := (Finset.mem_filter.mp hp).2
      have heq_hit : (S.filter fun a => H.adj p a) = outNeighbors H p ∩ S := by
        ext a; simp only [Finset.mem_filter, Finset.mem_inter, mem_outNeighbors_iff, and_comm]
      have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun a => H.adj p a)
      rw [heq_hit, hhit3, hScard] at hpart
      omega
    have hsum_M : ∑ a ∈ S, (M a).card = T3.card := by
      have h1 : ∑ a ∈ S, (M a).card =
          ∑ a ∈ S, ∑ p ∈ T3, if ¬ H.adj p a then 1 else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [M, Finset.card_filter]
      rw [h1, Finset.sum_comm]
      have h2 : ∑ p ∈ T3, ∑ a ∈ S, (if ¬ H.adj p a then 1 else 0) = ∑ _p ∈ T3, 1 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.card_filter]
        exact hmiss_one p hp
      rw [h2]; simp
    -- For every pair of distinct `a, b ∈ S`, `T3.card ≤ 3 + (M a).card + (M b).card` by `¬ K_{4,4}`.
    have hpair_bound : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → T3.card ≤ 3 + (M a).card + (M b).card := by
      intro a haS b hbS hab
      let B : Finset (Fin N) := T3.filter fun p => H.adj p a ∧ H.adj p b
      have hcov : T3 ⊆ B ∪ M a ∪ M b := by
        intro p hp
        by_cases hpa : H.adj p a
        · by_cases hpb : H.adj p b
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hpa, hpb⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hpb⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hpa⟩))
      have hcov_card : T3.card ≤ B.card + (M a).card + (M b).card := by
        have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_union_le B (M a)
        omega
      have hB_le3 : B.card ≤ 3 := by
        by_contra hge
        have h4 : 4 ≤ B.card := by omega
        obtain ⟨B₀, hB₀sub, hB₀card⟩ := Finset.exists_subset_card_eq h4
        let W : Finset (Fin N) := {z, v, a, b}
        have hza : z ≠ a := fun h => hz_notS (h ▸ haS)
        have hzb : z ≠ b := fun h => hz_notS (h ▸ hbS)
        have hva : v ≠ a := fun h => hv_notS (h ▸ haS)
        have hvb : v ≠ b := fun h => hv_notS (h ▸ hbS)
        have hWcard : W.card = 4 := by
          dsimp only [W]
          rw [Finset.card_insert_of_notMem (by simp [hzv_ne, hza, hzb]),
              Finset.card_insert_of_notMem (by simp [hva, hvb]),
              Finset.card_pair hab]
        have hB₀_W : ∀ p ∈ B₀, ∀ w ∈ W, H.adj p w := by
          intro p hp w hw
          have hpB := hB₀sub hp
          have hpT3 := (Finset.mem_filter.mp hpB).1
          have hpab := (Finset.mem_filter.mp hpB).2
          have hpzv := (Finset.mem_inter.mp (Finset.mem_filter.mp hpT3).1).1
          simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact mem_inNeighbors_iff.mp (Finset.mem_inter.mp hpzv).1
          · exact mem_inNeighbors_iff.mp (Finset.mem_inter.mp hpzv).2
          · exact hpab.1
          · exact hpab.2
        have hdisj : Disjoint B₀ W := by
          rw [Finset.disjoint_left]
          intro p hpB₀ hpW
          exact H.loopless p (hB₀_W p hpB₀ p hpW)
        exact hnoK44 ⟨B₀, W, hdisj, hB₀card, hWcard, hB₀_W⟩
      omega
    -- Unpack the `4` distinct vertices of `C` and finish by `omega`.
    have h4elem : ∃ a₀ a₁ a₂ a₃ : Fin N,
        a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₀ ≠ a₃ ∧ a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
        S = {a₀, a₁, a₂, a₃} := by
      generalize hCeq : C = L at hCnd hClen
      match L, hClen with
      | [a₀, a₁, a₂, a₃], _ =>
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hCnd
        refine ⟨a₀, a₁, a₂, a₃, hCnd.1.1, hCnd.1.2.1, hCnd.1.2.2,
          hCnd.2.1.1, hCnd.2.1.2, hCnd.2.2.1, ?_⟩
        simp [S, hCeq]
    obtain ⟨a₀, a₁, a₂, a₃, h01, h02, h03, h12, h13, h23, hSeq⟩ := h4elem
    have hsum4 : (M a₀).card + (M a₁).card + (M a₂).card + (M a₃).card = T3.card := by
      rw [← hsum_M, hSeq,
        Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_pair h23]
      omega
    have hm0 : a₀ ∈ S := by rw [hSeq]; simp
    have hm1 : a₁ ∈ S := by rw [hSeq]; simp
    have hm2 : a₂ ∈ S := by rw [hSeq]; simp
    have hm3 : a₃ ∈ S := by rw [hSeq]; simp
    have hb01 := hpair_bound a₀ hm0 a₁ hm1 h01
    have hb02 := hpair_bound a₀ hm0 a₂ hm2 h02
    have hb03 := hpair_bound a₀ hm0 a₃ hm3 h03
    have hb12 := hpair_bound a₁ hm1 a₂ hm2 h12
    have hb13 := hpair_bound a₁ hm1 a₃ hm3 h13
    have hb23 := hpair_bound a₂ hm2 a₃ hm3 h23
    change T3.card ≤ 5
    omega
  exact ⟨hUle3, hUacyc, hdeg3, hnoCI, hbarrier, hcap5⟩

end ShortestCycleZeroEntrance

/-! ## Section 2: 3-Vertex DAG Magic Contraction Lemma (Round 7 Theorem 5) -/

section MagicContraction

variable {V : Type*}

/-- Every arc of `H - {z}` survives verbatim in `contractArcOutPruned H z v`. -/
lemma contractArcOutPruned_adj_of_adj {H : Digraph V} {z v : V}
    {a b : {w : V // w ≠ z}} (hab : H.adj a.1 b.1) :
    (contractArcOutPruned H z v).adj a b := by
  refine ⟨fun h => H.loopless a.1 (congrArg Subtype.val h ▸ hab), ?_⟩
  by_cases hav : a.1 = v
  · simp only [hav, ↓reduceIte]; exact hav ▸ hab
  · by_cases hbv : b.1 = v
    · simp only [hav, hbv, ↓reduceIte]; exact Or.inl (hbv ▸ hab)
    · simp only [hav, hbv, ↓reduceIte]; exact hab

/-- Exact out-degree formula under out-pruned contraction `contractArcOutPruned H z v` of an arc
`z → v` in a finite orientation `H`: out-degree drops by `1` precisely on `I_H(z) ∩ I_H(v)` and
is unchanged on every other surviving vertex. -/
theorem contractArcOutPruned_outDeg [Fintype V] [DecidableEq V]
    {H : Digraph V} (hori : IsOriented H) {z v : V} (hzv : H.adj z v)
    (p : {w : V // w ≠ z}) :
    outDeg (contractArcOutPruned H z v) p =
      outDeg H p.1 - if H.adj p.1 z ∧ H.adj p.1 v then 1 else 0 := by
  let H' := contractArcOutPruned H z v
  have hvz_ne : v ≠ z := fun h => H.loopless z (h ▸ hzv)
  by_cases hpv : p.1 = v
  · have hnot : ¬ (H.adj p.1 z ∧ H.adj p.1 v) := fun h => H.loopless v (hpv ▸ h.2)
    simp only [hnot, ↓reduceIte, Nat.sub_zero]
    refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro w hw
      have hpw : H'.adj p w := (Finset.mem_filter.mp hw).2
      have h2 := hpw.2
      simp only [hpv, ↓reduceIte] at h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv.symm ▸ h2⟩
    · intro u hu
      have hpu : H.adj p.1 u := (Finset.mem_filter.mp hu).2
      have hvu : H.adj v u := hpv ▸ hpu
      have huz : u ≠ z := fun h => hori z v hzv (h ▸ hvu)
      refine ⟨⟨u, huz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact contractArcOutPruned_adj_of_adj hpu
  · by_cases hpz : H.adj p.1 z
    · by_cases hpv_adj : H.adj p.1 v
      · simp only [hpz, hpv_adj, and_self, ↓reduceIte]
        have hmem_z : z ∈ outNeighbors H p.1 := mem_outNeighbors_iff.mpr hpz
        have hcard_er : ((outNeighbors H p.1).erase z).card = outDeg H p.1 - 1 := by
          rw [Finset.card_erase_of_mem hmem_z, card_outNeighbors]
        rw [← hcard_er]
        refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro w hw
          have hpw : H'.adj p w := (Finset.mem_filter.mp hw).2
          refine Finset.mem_erase.mpr ⟨w.2, mem_outNeighbors_iff.mpr ?_⟩
          have h2 := hpw.2
          by_cases hwv : w.1 = v
          · exact hwv.symm ▸ hpv_adj
          · simp only [hpv, hwv, ↓reduceIte] at h2; exact h2
        · intro u hu
          rcases Finset.mem_erase.mp hu with ⟨huz, huO⟩
          exact ⟨⟨u, huz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            contractArcOutPruned_adj_of_adj (mem_outNeighbors_iff.mp huO)⟩, rfl⟩
      · have hnot : ¬ (H.adj p.1 z ∧ H.adj p.1 v) := fun h => hpv_adj h.2
        simp only [hnot, ↓reduceIte, Nat.sub_zero]
        have hmem_z : z ∈ outNeighbors H p.1 := mem_outNeighbors_iff.mpr hpz
        have hv_not : v ∉ (outNeighbors H p.1).erase z := fun h =>
          hpv_adj (mem_outNeighbors_iff.mp (Finset.mem_erase.mp h).2)
        have hcard_eq : (insert v ((outNeighbors H p.1).erase z)).card = outDeg H p.1 := by
          rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem hmem_z, card_outNeighbors]
          have hpos : 0 < outDeg H p.1 := Finset.card_pos.mpr ⟨z, hmem_z⟩
          omega
        rw [← hcard_eq]
        refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro w hw
          have hpw : H'.adj p w := (Finset.mem_filter.mp hw).2
          by_cases hwv : w.1 = v
          · rw [hwv]; exact Finset.mem_insert_self v _
          · have h2 := hpw.2
            simp only [hpv, hwv, ↓reduceIte] at h2
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨w.2, mem_outNeighbors_iff.mpr h2⟩)
        · intro u hu
          rcases Finset.mem_insert.mp hu with huv | hu'
          · refine ⟨⟨v, hvz_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨fun h => hpv (congrArg Subtype.val h), ?_⟩⟩, huv.symm⟩
            simp only [hpv, ↓reduceIte]; exact Or.inr hpz
          · rcases Finset.mem_erase.mp hu' with ⟨huz, huO⟩
            exact ⟨⟨u, huz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              contractArcOutPruned_adj_of_adj (mem_outNeighbors_iff.mp huO)⟩, rfl⟩
    · have hnot : ¬ (H.adj p.1 z ∧ H.adj p.1 v) := fun h => hpz h.1
      simp only [hnot, ↓reduceIte, Nat.sub_zero]
      refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro w hw
        have hpw : H'.adj p w := (Finset.mem_filter.mp hw).2
        have h2 := hpw.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hwv : w.1 = v
        · simp only [hpv, hwv, ↓reduceIte] at h2
          rcases h2 with h | h
          · exact hwv.symm ▸ h
          · exact False.elim (hpz h)
        · simp only [hpv, hwv, ↓reduceIte] at h2; exact h2
      · intro u hu
        have hpu : H.adj p.1 u := (Finset.mem_filter.mp hu).2
        have huz : u ≠ z := fun h => hpz (h ▸ hpu)
        exact ⟨⟨u, huz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          contractArcOutPruned_adj_of_adj hpu⟩, rfl⟩

/-- Helper: lift a walk avoiding `z` in `H` verbatim into `contractArcOutPruned H z v`. -/
private lemma lift_dirWalk_to_contractArcOutPruned {H : Digraph V} {z v : V} :
    ∀ {l : List V} (hl : ∀ x ∈ l, x ≠ z),
      IsDirWalk H l → IsDirWalk (contractArcOutPruned H z v) (l.pmap Subtype.mk hl)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: r, hl, hw =>
    ⟨contractArcOutPruned_adj_of_adj hw.1,
     lift_dirWalk_to_contractArcOutPruned (l := b :: r)
       (fun x hx => hl x (List.mem_cons_of_mem a hx)) hw.2⟩

private lemma pmap_subtype_val {P : V → Prop} :
    ∀ (l : List V) (hl : ∀ x ∈ l, P x), (l.pmap Subtype.mk hl).map Subtype.val = l
  | [], _ => rfl
  | a :: t, hl => congrArg (a :: ·) (pmap_subtype_val t fun x hx => hl x (List.mem_cons_of_mem a hx))

/-- **3-Vertex DAG Magic Contraction Lemma (Round 7 Theorem 5, `[McCuaig-free]`):**
In any finite triangle-free orientation `H` and for any vertex `z` with `outDeg H z = 3` and
`HasInCycle H z`, there exists a magic exit `v* ∈ O_H(z)` such that `H' = contractArcOutPruned H z v*`
satisfies:
1. `IsOriented H'` (zero digons),
2. `∀ k, HasDisjointDirCycles H' k → HasDisjointDirCycles H k` (so `ν(H') ≤ ν(H)`),
3. **Universal in-cycle preservation:** for EVERY surviving vertex `q ≠ z` with `HasInCycle H q.1`,
   `HasInCycle H' q` still holds,
4. Exact out-degree change: `outDeg H' p = outDeg H p.1 - if H.adj p.1 z ∧ H.adj p.1 v* then 1 else 0`. -/
theorem exists_magic_contraction_of_triangleFree_outDeg_three [Fintype V] [DecidableEq V]
    {H : Digraph V} (hori : IsOriented H) (htf : IsTriangleFree H)
    {z : V} (hout3 : outDeg H z = 3) (hincyc : HasInCycle H z) :
    ∃ v : V, H.adj z v ∧
      let H' := contractArcOutPruned H z v
      IsOriented H' ∧
      (∀ k : ℕ, HasDisjointDirCycles H' k → HasDisjointDirCycles H k) ∧
      (∀ q : {w : V // w ≠ z}, HasInCycle H q.1 → HasInCycle H' q) ∧
      (∀ p : {w : V // w ≠ z},
        outDeg H' p = outDeg H p.1 - if H.adj p.1 z ∧ H.adj p.1 v then 1 else 0) := by
  let S : Finset V := outNeighbors H z
  have hS3 : S.card = 3 := hout3
  -- `S` is a 3-vertex DAG since `H` is a triangle-free orientation (every cycle has length `≥ 4`).
  have hSacyc : AcyclicOn H S := by
    rw [acyclicOn_iff_no_dirCycle_in]
    intro c hc hcS
    have h4 := triangleFree_oriented_dicycle_length_ge_four hori htf hc
    have hle := Finset.card_le_card (show c.toFinset ⊆ S from fun x hx => hcS x (List.mem_toFinset.mp hx))
    rw [List.toFinset_card_of_nodup hc.choose_spec.1, hS3] at hle
    omega
  -- Topologically order `S = {a, b, c}` so that `b ↛ a`, `c ↛ a`, `c ↛ b`.
  obtain ⟨a, haS, ha_src⟩ := exists_source_on hSacyc (Finset.card_pos.mp (by omega : 0 < S.card))
  have hSa_card : (S.erase a).card = 2 := by rw [Finset.card_erase_of_mem haS, hS3]
  have hSa_acyc : AcyclicOn H (S.erase a) := acyclicOn_subset (Finset.erase_subset a S) hSacyc
  obtain ⟨b, hbSa, hb_src⟩ := exists_source_on hSa_acyc (Finset.card_pos.mp (by omega : 0 < (S.erase a).card))
  have hba_ne : b ≠ a := (Finset.mem_erase.mp hbSa).1
  have hbS : b ∈ S := (Finset.mem_erase.mp hbSa).2
  have hSab_card : ((S.erase a).erase b).card = 1 := by rw [Finset.card_erase_of_mem hbSa, hSa_card]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hSab_card
  have hcSab : c ∈ (S.erase a).erase b := hc_eq ▸ Finset.mem_singleton_self c
  have hcb_ne : c ≠ b := (Finset.mem_erase.mp hcSab).1
  have hcSa : c ∈ S.erase a := (Finset.mem_erase.mp hcSab).2
  have hca_ne : c ≠ a := (Finset.mem_erase.mp hcSa).1
  have hcS : c ∈ S := (Finset.mem_erase.mp hcSa).2
  have hSeq : S = {a, b, c} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hxS
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr (Or.inl hxb)
        · right; right
          have hxSab : x ∈ (S.erase a).erase b :=
            Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxS⟩⟩
          exact Finset.mem_singleton.mp (hc_eq ▸ hxSab)
    · rintro (rfl | rfl | rfl) <;> assumption
  have hno_ba : ¬ H.adj b a := ha_src b hbS
  have hno_ca : ¬ H.adj c a := ha_src c hcS
  have hno_cb : ¬ H.adj c b := hb_src c hcSa
  -- Unified magic exit selection across all 6 DAG isomorphism classes on `{a, b, c}`:
  -- `∃ v ∈ S, ∀ w ∈ S, w ≠ v → ∀ q ∈ S, H.adj q w → q = v ∨ (H.adj v q ∧ H.adj v w)`.
  have hmagic : ∃ v ∈ S, ∀ w ∈ S, w ≠ v → ∀ q ∈ S, H.adj q w →
      q = v ∨ (H.adj v q ∧ H.adj v w) := by
    by_cases hab : H.adj a b
    · by_cases hac : H.adj a c
      · refine ⟨a, haS, fun w hwS hwa q hqS hqw => ?_⟩
        rw [hSeq] at hwS hqS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwS hqS
        rcases hwS with rfl | rfl | rfl
        · exact False.elim (hwa rfl)
        · rcases hqS with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (H.loopless _ hqw)
          · exact False.elim (hno_cb hqw)
        · rcases hqS with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨hab, hac⟩
          · exact False.elim (H.loopless _ hqw)
      · refine ⟨b, hbS, fun w hwS hwb q hqS hqw => ?_⟩
        rw [hSeq] at hwS hqS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwS hqS
        rcases hwS with rfl | rfl | rfl
        · exact False.elim (ha_src q (by rw [hSeq]; simp [hqS]) hqw)
        · exact False.elim (hwb rfl)
        · rcases hqS with rfl | rfl | rfl
          · exact False.elim (hac hqw)
          · exact Or.inl rfl
          · exact False.elim (H.loopless _ hqw)
    · refine ⟨c, hcS, fun w hwS hwc q hqS hqw => ?_⟩
      rw [hSeq] at hwS hqS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwS hqS
      rcases hwS with rfl | rfl | rfl
      · exact False.elim (ha_src q (by rw [hSeq]; simp [hqS]) hqw)
      · rcases hqS with rfl | rfl | rfl
        · exact False.elim (hab hqw)
        · exact False.elim (H.loopless _ hqw)
        · exact False.elim (hno_cb hqw)
      · exact False.elim (hwc rfl)
  obtain ⟨v, hvS, hv_magic⟩ := hmagic
  have hzv : H.adj z v := mem_outNeighbors_iff.mp hvS
  have hvz_ne : v ≠ z := fun h => H.loopless z (h ▸ hzv)
  let H' := contractArcOutPruned H z v
  refine ⟨v, hzv,
    isOriented_contractArcOutPruned_of_triangleFree hori htf hzv,
    fun _ hk => hasDisjointDirCycles_of_contractArcOutPruned hzv hk,
    ?_,
    fun p => contractArcOutPruned_outDeg hori hzv p⟩
  -- Prove universal in-cycle preservation for every surviving vertex `q ≠ z`.
  intro q hq_in
  rw [hasInCycle_iff_exists_dirCycle_in]
  by_cases hqv : q.1 = v
  · -- Case 1: `q.1 = v` inherits `I_H(z)`'s directed cycle!
    obtain ⟨cz, hcz, hcz_in⟩ := hasInCycle_iff_exists_dirCycle_in.mp hincyc
    have hcz_nez : ∀ x ∈ cz, x ≠ z := fun x hx h => H.loopless z (h ▸ hcz_in x hx)
    let cl := cz.pmap Subtype.mk hcz_nez
    have hcl_map : cl.map Subtype.val = cz := pmap_subtype_val cz hcz_nez
    rcases hcz with ⟨hne, hnd, hw, hcl_adj⟩
    have hcl_ne : cl ≠ [] := fun h => by rw [h, List.map_nil] at hcl_map; exact hne hcl_map.symm
    have hcl_nd : cl.Nodup := List.Nodup.of_map Subtype.val (hcl_map.symm ▸ hnd)
    have hcl_walk : IsDirWalk H' cl := lift_dirWalk_to_contractArcOutPruned hcz_nez hw
    have hcl_last : (cl.getLast hcl_ne).1 = cz.getLast hne := by
      have h1 := List.getLast_map (f := Subtype.val) (l := cl) (by rw [hcl_map]; exact hne)
      have h2 : (cl.map Subtype.val).getLast (by rw [hcl_map]; exact hne) = cz.getLast hne := by congr 1
      exact h1.symm.trans h2
    have hcl_head : (cl.head hcl_ne).1 = cz.head hne := by
      have h1 := List.head_map (f := Subtype.val) (l := cl) (by rw [hcl_map]; exact hne)
      have h2 : (cl.map Subtype.val).head (by rw [hcl_map]; exact hne) = cz.head hne := by congr 1
      exact h1.symm.trans h2
    have hcl_close : H'.adj (cl.getLast hcl_ne) (cl.head hcl_ne) :=
      contractArcOutPruned_adj_of_adj (by rw [hcl_last, hcl_head]; exact hcl_adj)
    refine ⟨cl, ⟨hcl_ne, hcl_nd, hcl_walk, hcl_close⟩, fun x hx => ?_⟩
    have hxcz : x.1 ∈ cz := hcl_map ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
    have hxz : H.adj x.1 z := hcz_in x.1 hxcz
    have hxv : x.1 ≠ v := fun h => hori z v hzv (h ▸ hxz)
    refine ⟨fun h => hxv (hqv ▸ congrArg Subtype.val h), ?_⟩
    simp only [hxv, hqv, ↓reduceIte]; exact Or.inr hxz
  · -- Case 2: `q.1 ≠ v`.
    obtain ⟨cq, hcq, hcq_in⟩ := hasInCycle_iff_exists_dirCycle_in.mp hq_in
    by_cases hz_mem : z ∈ cq
    · -- `z ∈ cq` forces `H.adj z q.1`, i.e., `q.1 ∈ S \ {v}`!
      have hzq : H.adj z q.1 := hcq_in z hz_mem
      have hqS : q.1 ∈ S := mem_outNeighbors_iff.mpr hzq
      obtain ⟨r, hrot, hrot_len, hrot_mem⟩ := dicycle_rotate hcq hz_mem
      have hlen4 : 4 ≤ (z :: r).length := by
        rw [hrot_len]; exact triangleFree_oriented_dicycle_length_ge_four hori htf hcq
      rcases hrot with ⟨_, hnd, hwalk, hclose⟩
      cases r with
      | nil => simp at hlen4
      | cons y rest =>
        have hrest_ne : rest ≠ [] := by
          cases rest with
          | nil => simp at hlen4
          | cons _ _ => exact List.cons_ne_nil _ _
        have hyr_ne : y :: rest ≠ [] := List.cons_ne_nil y rest
        have hzy : H.adj z y := hwalk.1
        have hyS : y ∈ S := mem_outNeighbors_iff.mpr hzy
        have hyq : H.adj y q.1 := hcq_in y ((hrot_mem y).mp (List.mem_cons_of_mem z List.mem_cons_self))
        have hnd_z : z ∉ y :: rest := (List.nodup_cons.mp hnd).1
        have hnd_yr : (y :: rest).Nodup := (List.nodup_cons.mp hnd).2
        have hnez_yr : ∀ x ∈ y :: rest, x ≠ z := fun x hx h => hnd_z (h ▸ hx)
        have hin_yr : ∀ x ∈ y :: rest, H.adj x q.1 := fun x hx =>
          hcq_in x ((hrot_mem x).mp (List.mem_cons_of_mem z hx))
        let p : V := rest.getLast hrest_ne
        have hp_last_yr : (y :: rest).getLast hyr_ne = p := List.getLast_cons hrest_ne
        have hp_last_zyr : (z :: y :: rest).getLast (List.cons_ne_nil z _) = p := by
          rw [List.getLast_cons hyr_ne, hp_last_yr]
        have hpz : H.adj p z := by simpa [hp_last_zyr] using hclose
        have hpv_ne : p ≠ v := fun h => hori z v hzv (h ▸ hpz)
        have hpz_ne : p ≠ z := fun h => H.loopless z (h ▸ hpz)
        have hp_adj_v : H'.adj ⟨p, hpz_ne⟩ ⟨v, hvz_ne⟩ := by
          refine ⟨fun h => hpv_ne (congrArg Subtype.val h), ?_⟩
          simp only [hpv_ne, ↓reduceIte]; exact Or.inr hpz
        -- Helper turning any nonempty `Nodup` `H`-walk `L` avoiding `z`, lying in `I_H(q.1)`,
        -- with `L.head = v` and `L.getLast = p`, into a cycle of `H'` inside `I_{H'}(q)`.
        have hmk_cyc : ∀ (L : List V) (hLne : L ≠ []),
            L.Nodup → IsDirWalk H L → (∀ x ∈ L, x ≠ z) → (∀ x ∈ L, H.adj x q.1) →
            L.head hLne = v → L.getLast hLne = p →
            ∃ c' : List {w : V // w ≠ z}, IsDirCycle H' c' ∧ ∀ x ∈ c', H'.adj x q := by
          intro L hLne hLnd hLw hLnez hLin hLhd hLlt
          let cl := L.pmap Subtype.mk hLnez
          have hcl_map : cl.map Subtype.val = L := pmap_subtype_val L hLnez
          have hcl_ne : cl ≠ [] := fun h => by rw [h, List.map_nil] at hcl_map; exact hLne hcl_map.symm
          have hcl_nd : cl.Nodup := List.Nodup.of_map Subtype.val (hcl_map.symm ▸ hLnd)
          have hcl_walk : IsDirWalk H' cl := lift_dirWalk_to_contractArcOutPruned hLnez hLw
          have hcl_last : cl.getLast hcl_ne = ⟨p, hpz_ne⟩ := by
            apply Subtype.ext
            have h1 := List.getLast_map (f := Subtype.val) (l := cl) (by rw [hcl_map]; exact hLne)
            have h2 : (cl.map Subtype.val).getLast (by rw [hcl_map]; exact hLne) = L.getLast hLne := by congr 1
            exact (h1.symm.trans h2).trans hLlt
          have hcl_head : cl.head hcl_ne = ⟨v, hvz_ne⟩ := by
            apply Subtype.ext
            have h1 := List.head_map (f := Subtype.val) (l := cl) (by rw [hcl_map]; exact hLne)
            have h2 : (cl.map Subtype.val).head (by rw [hcl_map]; exact hLne) = L.head hLne := by congr 1
            exact (h1.symm.trans h2).trans hLhd
          refine ⟨cl, ⟨hcl_ne, hcl_nd, hcl_walk, by rw [hcl_last, hcl_head]; exact hp_adj_v⟩, fun x hx => ?_⟩
          have hxL : x.1 ∈ L := hcl_map ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
          exact contractArcOutPruned_adj_of_adj (hLin x.1 hxL)
        -- Apply unified magic property `hv_magic` to `y → q.1`!
        rcases hv_magic q.1 hqS hqv y hyS hyq with rfl | ⟨hvy, hvq⟩
        · -- Subcase 2a: `y = v`: contract `p → z → v` directly to `p → v` on `v :: rest`.
          exact hmk_cyc (y :: rest) hyr_ne hnd_yr hwalk.2 hnez_yr hin_yr rfl hp_last_yr
        · -- Subcase 2b: `v → y` and `v → q.1`.
          have hvy_ne : v ≠ y := fun h => H.loopless v (h ▸ hvy)
          by_cases hv_in : v ∈ rest
          · -- `v` already appears on `rest`: take suffix `v :: r₂` ending at `p`.
            obtain ⟨r₁, r₂, hrest_eq⟩ := List.append_of_mem hv_in
            have hsub_yr : ∀ x ∈ v :: r₂, x ∈ y :: rest := fun x hx => by
              rw [hrest_eq]; exact List.mem_cons_of_mem y (List.mem_append_right r₁ hx)
            have hnd_vr : (v :: r₂).Nodup := by
              have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd_yr).2
              rw [hrest_eq, List.nodup_append] at hnd_r
              exact hnd_r.2.1
            have hw_vr : IsDirWalk H (v :: r₂) := by
              have hw_r : IsDirWalk H rest := isDirWalk_of_append_right (l₁ := [y]) hwalk.2
              rw [hrest_eq] at hw_r
              exact isDirWalk_of_append_right hw_r
            have hlast_vr : (v :: r₂).getLast (List.cons_ne_nil v r₂) = p := by
              dsimp only [p]
              have heq : (r₁ ++ v :: r₂).getLast (by simp) = (v :: r₂).getLast (List.cons_ne_nil v r₂) :=
                List.getLast_append_of_ne_nil (by simp) (List.cons_ne_nil v r₂)
              have hcast : rest.getLast hrest_ne = (r₁ ++ v :: r₂).getLast (by simp) := by
                congr 1
              exact (hcast.trans heq).symm
            exact hmk_cyc (v :: r₂) (List.cons_ne_nil v r₂) hnd_vr hw_vr
              (fun x hx => hnez_yr x (hsub_yr x hx))
              (fun x hx => hin_yr x (hsub_yr x hx))
              rfl hlast_vr
          · -- `v ∉ rest` (and `v ≠ y`): replace `z` by `v` to get `v :: y :: rest`!
            have hv_not_yr : v ∉ y :: rest := by
              simp only [List.mem_cons, not_or]; exact ⟨hvy_ne, hv_in⟩
            refine hmk_cyc (v :: y :: rest) (List.cons_ne_nil v _)
              (List.nodup_cons.mpr ⟨hv_not_yr, hnd_yr⟩) ⟨hvy, hwalk.2⟩
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hvz_ne
                · exact hnez_yr x hx')
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hvq
                · exact hin_yr x hx')
              rfl (by rw [List.getLast_cons hyr_ne, hp_last_yr])
    · -- `z ∉ cq`: `cq` survives verbatim in `H'`!
      have hcq_nez : ∀ x ∈ cq, x ≠ z := fun x hx h => hz_mem (h ▸ hx)
      let cl := cq.pmap Subtype.mk hcq_nez
      have hcl_map : cl.map Subtype.val = cq := pmap_subtype_val cq hcq_nez
      rcases hcq with ⟨hne, hnd, hw, hcl_adj⟩
      have hcl_ne : cl ≠ [] := fun h => by rw [h, List.map_nil] at hcl_map; exact hne hcl_map.symm
      have hcl_nd : cl.Nodup := List.Nodup.of_map Subtype.val (hcl_map.symm ▸ hnd)
      have hcl_walk : IsDirWalk H' cl := lift_dirWalk_to_contractArcOutPruned hcq_nez hw
      have hcl_last : (cl.getLast hcl_ne).1 = cq.getLast hne := by
        have h1 := List.getLast_map (f := Subtype.val) (l := cl) (by rw [hcl_map]; exact hne)
        have h2 : (cl.map Subtype.val).getLast (by rw [hcl_map]; exact hne) = cq.getLast hne := by congr 1
        exact h1.symm.trans h2
      have hcl_head : (cl.head hcl_ne).1 = cq.head hne := by
        have h1 := List.head_map (f := Subtype.val) (l := cl) (by rw [hcl_map]; exact hne)
        have h2 : (cl.map Subtype.val).head (by rw [hcl_map]; exact hne) = cq.head hne := by congr 1
        exact h1.symm.trans h2
      have hcl_close : H'.adj (cl.getLast hcl_ne) (cl.head hcl_ne) :=
        contractArcOutPruned_adj_of_adj (by rw [hcl_last, hcl_head]; exact hcl_adj)
      refine ⟨cl, ⟨hcl_ne, hcl_nd, hcl_walk, hcl_close⟩, fun x hx => ?_⟩
      exact contractArcOutPruned_adj_of_adj (hcq_in x.1 (hcl_map ▸ List.mem_map.mpr ⟨x, hx, rfl⟩))

/-- **4-Cycle Single-4-Hitter Contraction Criterion (Round 7 Corollary 2, `[McCuaig-free]`):**
If a `4`-cycle `C` in a girth-`≥ 4` `MinCEK4` has a unique universal predecessor `U(C) = {z}`, and
for EVERY exit `v ∈ O_{H-C}(z)` (or specifically for the magic exit `v*`), no `3`-hitter of `C`
lies in `I_{H-C}(z) ∩ I_{H-C}(v*)`, then contracting `z → v*` in `H - C` produces a nonempty
orientation with `δ⁺ ≥ 4`, `InCycleAtDeg 4`, and `¬ HasKDisjointDirCycles 3`! -/
theorem minCEK4_girth4_single_univPred_contraction_inCycle_ce
    {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    (hg4 : MinCycleLenGe H 4) {C : List (Fin N)} (hC : IsDirCycle H C) (hClen : C.length = 4)
    {z : {v : Fin N // v ∈ Finset.univ \ C.toFinset}}
    (hUeq : univPreds H C.toFinset = {z.1})
    (hno3hit : ∀ v : {v : Fin N // v ∈ Finset.univ \ C.toFinset},
      (H.induce (Finset.univ \ C.toFinset)).adj z v →
      ∀ p : {v : Fin N // v ∈ Finset.univ \ C.toFinset},
        (H.induce (Finset.univ \ C.toFinset)).adj p z →
        (H.induce (Finset.univ \ C.toFinset)).adj p v →
        (outNeighbors H p.1 ∩ C.toFinset).card ≠ 3) :
    let R := Finset.univ \ C.toFinset
    let H' := H.induce R
    ∃ v : {w : Fin N // w ∈ R}, H'.adj z v ∧
      let H'' := contractArcOutPruned H' z v
      Nonempty {w : {x : Fin N // x ∈ R} // w ≠ z} ∧
      IsOriented H'' ∧
      (∀ q, 4 ≤ outDeg H'' q) ∧
      InCycleAtDeg H'' 4 ∧
      ¬ HasKDisjointDirCycles H'' 3 := by
  intro R H'
  have htf : IsTriangleFree H := isTriangleFree_of_minCycleLenGe_four hg4
  have htf' : IsTriangleFree H' := fun a b c h => htf a.1 b.1 c.1 h
  have hori' : IsOriented H' := fun a b hab hba => hCE.oriented a.1 b.1 hab hba
  have hbar := minCEK4_girth4_univPreds_barrier hCE hg4 hC hClen
  have hzU : z.1 ∈ univPreds H C.toFinset := hUeq ▸ Finset.mem_singleton_self z.1
  have hz3 : outDeg H' z = 3 := (hbar.2.2.1 z).2.mpr hzU
  have hz_incyc : HasInCycle H' z := by
    have hsp : outDeg H' z + (outNeighbors H z.1 ∩ C.toFinset).card = 7 :=
      outDeg_induce_sdiff_add_hitCount hCE C.toFinset z
    exact (minCEK4_shortest_cycle_hit_ge_three_preserves_inCycle_and_dom hCE hg4 hC hClen z
      (by omega)).2.2.2.1
  obtain ⟨v, hzv, hori'', hpack'', hincyc'', hdeg''⟩ :=
    exists_magic_contraction_of_triangleFree_outDeg_three hori' htf' hz3 hz_incyc
  let H'' := contractArcOutPruned H' z v
  have hvz_ne : v ≠ z := fun h => H'.loopless z (h ▸ hzv)
  have hne'' : Nonempty {w : {x : Fin N // x ∈ R} // w ≠ z} := ⟨⟨v, hvz_ne⟩⟩
  have hdeg4' : ∀ q : {w : {x : Fin N // x ∈ R} // w ≠ z}, 4 ≤ outDeg H' q.1 := by
    intro q
    have h3 : 3 ≤ outDeg H' q.1 := (hbar.2.2.1 q.1).1
    have hq_notU : q.1.1 ∉ univPreds H C.toFinset := by
      rw [hUeq, Finset.mem_singleton]
      exact fun heq => q.2 (Subtype.ext heq)
    have hne3 : outDeg H' q.1 ≠ 3 := fun h => hq_notU ((hbar.2.2.1 q.1).2.mp h)
    omega
  have hdeg4'' : ∀ q : {w : {x : Fin N // x ∈ R} // w ≠ z}, 4 ≤ outDeg H'' q := by
    intro q
    change 4 ≤ outDeg (contractArcOutPruned H' z v) q
    rw [hdeg'' q]
    split_ifs with hboth
    · have hsp : outDeg H' q.1 + (outNeighbors H q.1.1 ∩ C.toFinset).card = 7 :=
        outDeg_induce_sdiff_add_hitCount hCE C.toFinset q.1
      have hne3 := hno3hit v hzv q.1 hboth.1 hboth.2
      have h4 := hdeg4' q
      omega
    · rw [Nat.sub_zero]
      exact hdeg4' q
  have hincyc4'' : InCycleAtDeg H'' 4 := by
    intro q hq4
    refine hincyc'' q ?_
    have hd : outDeg H'' q = outDeg H' q.1 - if H'.adj q.1 z ∧ H'.adj q.1 v then 1 else 0 :=
      hdeg'' q
    split_ifs at hd with hboth
    · -- `q.1 ∈ I_{H'}(z)`: by Theorem 4(c), zero arcs go from `C` to `q.1`, so `I_{H'}(q.1) = I_H(q.1)`!
      have hin_sub_R : inNeighbors H q.1.1 ⊆ R := by
        intro p hp
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, fun hpC => ?_⟩
        exact hbar.2.2.2.1 z.1 hzU p (List.mem_toFinset.mp hpC) q.1.1
          (mem_inNeighbors_iff.mpr hboth.1) (mem_inNeighbors_iff.mp hp)
      have hin_q : ∃ u : Fin N, H.adj u q.1.1 := by
        have hpos : 0 < inDeg H q.1.1 := by have := hCE.inDeg_ge_three q.1.1; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        exact ⟨u, (Finset.mem_filter.mp hu).2⟩
      obtain ⟨cq, hcq_ind, hcq_in⟩ :=
        arcDominated_inNeighbors_has_induced_dirCycle hCE.arc_dominated hin_q
      obtain ⟨cq', hcq', hmap⟩ := restrict_dirCycle_to_induce (S := R) hcq_ind.1
        fun u hu => hin_sub_R (mem_inNeighbors_iff.mpr (hcq_in u hu))
      refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨cq', hcq', fun u hu => ?_⟩
      exact hcq_in u.1 (hmap ▸ List.mem_map.mpr ⟨u, hu, rfl⟩)
    · -- Out-degree unchanged, so `outDeg H' q.1 = 4`, hence `3` hits on `C` and Theorem 4(a) applies!
      have hq4' : outDeg H' q.1 = 4 := by
        rw [Nat.sub_zero] at hd
        omega
      have hsp : outDeg H' q.1 + (outNeighbors H q.1.1 ∩ C.toFinset).card = 7 :=
        outDeg_induce_sdiff_add_hitCount hCE C.toFinset q.1
      exact (minCEK4_shortest_cycle_hit_ge_three_preserves_inCycle_and_dom hCE hg4 hC hClen q.1
        (by omega)).2.2.2.1
  have hno3'' : ¬ HasKDisjointDirCycles H'' 3 := by
    intro h3''
    have h3' : HasDisjointDirCycles H' 3 := hpack'' 3 h3''
    obtain ⟨K3, hK3_cyc, hK3_inR, hK3_disj⟩ := lift_hasDisjointDirCycles_from_induce h3'
    refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad hC (hK3_cyc 0) (hK3_cyc 1) (hK3_cyc 2)
      (fun w hwC hw0 => (Finset.mem_sdiff.mp (hK3_inR 0 w hw0)).2 (List.mem_toFinset.mpr hwC))
      (fun w hwC hw1 => (Finset.mem_sdiff.mp (hK3_inR 1 w hw1)).2 (List.mem_toFinset.mpr hwC))
      (fun w hwC hw2 => (Finset.mem_sdiff.mp (hK3_inR 2 w hw2)).2 (List.mem_toFinset.mpr hwC))
      (hK3_disj 0 1 (by decide)) (hK3_disj 0 2 (by decide)) (hK3_disj 1 2 (by decide)))
  exact ⟨v, hzv, hne'', hori'', hdeg4'', hincyc4'', hno3''⟩

end MagicContraction

/-! ## Section 3: Girth-6 Dichotomy Sharpening (Round 7 Theorem 6) -/

section Girth6Structure

/-- **Universal Cyclic-`O(t)` External-Predecessor Distance-`≤ 2` Theorem (Round 7 Theorem 6(a),
`[McCuaig-free]`):**
In any girth-`≥ 6` `MinCEK4`, if `t` has a directed cycle `K ⊆ O_H(t)` and an induced in-cycle
`Ct ⊆ I_H(t)` (of any length `≥ 6`), then:
1. Every external predecessor `z ∈ E_H(Ct)` admits a directed path of length `1` or `2` from `Ct` to `z`;
2. Zero arcs go from `K` to `E_H(Ct)`;
3. Zero arcs go from `K` to `E_H(C')` for any `C' ⊆ E_H(Ct)`. -/
theorem minCEK4_girth6_cyclic_outNbr_extPred_dist_le_two
    {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H) (hg6 : MinCycleLenGe H 6)
    {t : Fin N} {K Ct : List (Fin N)}
    (hK : IsDirCycle H K) (hK_out : ∀ k ∈ K, H.adj t k)
    (hCt : IsInducedDirCycle H Ct) (hCt_in : ∀ a ∈ Ct, H.adj a t) :
    (∀ z : Fin N, z ∉ Ct → (∃ a ∈ Ct, H.adj z a) →
      (∃ a ∈ Ct, H.adj a z) ∨ (∃ a ∈ Ct, ∃ u : Fin N, H.adj a u ∧ H.adj u z)) ∧
    (∀ k ∈ K, ∀ z : Fin N, z ∉ Ct → (∃ a ∈ Ct, H.adj z a) → ¬ H.adj k z) ∧
    (∀ C' : List (Fin N), (∀ z ∈ C', z ∉ Ct ∧ ∃ a ∈ Ct, H.adj z a) →
      ∀ k ∈ K, ∀ w : Fin N, w ∉ C' → (∃ z ∈ C', H.adj w z) → ¬ H.adj k w) := by
  have hno_short : ∀ (l : List (Fin N)) (hne : l ≠ []),
      IsDirWalk H l → H.adj (l.getLast hne) (l.head hne) → l.length < 6 → False := by
    intro l hne hw hcl hlt
    obtain ⟨c, hc, hcle⟩ := exists_dirCycle_of_closed_walk hne hw hcl
    have h6 := hg6 c hc
    omega
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Every `z ∈ E_H(Ct)` has distance `≤ 2` from `Ct`.
    intro z _ ⟨a₀, ha₀Ct, hza₀⟩
    by_contra hno
    push Not at hno
    rcases hno with ⟨hno1, hno2⟩
    have hin_z : ∃ u : Fin N, H.adj u z := by
      have hpos : 0 < inDeg H z := by have := hCE.inDeg_ge_three z; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨u, (Finset.mem_filter.mp hu).2⟩
    obtain ⟨B, hB_ind, hB_in⟩ :=
      arcDominated_inNeighbors_has_induced_dirCycle hCE.arc_dominated hin_z
    obtain ⟨C'', hC''_cyc, hC''_prop⟩ :=
      external_predecessor_cycle_of_induced hCE.oriented hCE.arc_dominated hB_ind
    refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad hCt.1 hB_ind.1 hK hC''_cyc
      (fun v hvCt hvB => hno1 v hvCt (hB_in v hvB))
      (fun v hvCt hvK => hCE.oriented v t (hCt_in v hvCt) (hK_out v hvK))
      (fun v hvCt hvC'' => by
        obtain ⟨_, b, hbB, hvb⟩ := hC''_prop v hvC''
        exact hno2 v hvCt b hvb (hB_in b hbB))
      (fun v hvB hvK =>
        hno_short [z, a₀, t, v] (List.cons_ne_nil _ _)
          ⟨hza₀, hCt_in a₀ ha₀Ct, hK_out v hvK, trivial⟩
          (by simpa using hB_in v hvB) (by simp))
      (fun v hvB hvC'' => (hC''_prop v hvC'').1 hvB)
      (fun k hkK hkC'' => by
        obtain ⟨_, b, hbB, hkb⟩ := hC''_prop k hkC''
        exact hno_short [z, a₀, t, k, b] (List.cons_ne_nil _ _)
          ⟨hza₀, hCt_in a₀ ha₀Ct, hK_out k hkK, hkb, trivial⟩
          (by simpa using hB_in b hbB) (by simp)))
  · -- Part 2: Zero arcs `K → E_H(Ct)` (a 4-walk `t → k → z → a → t`).
    intro k hkK z _ ⟨a, haCt, hza⟩ hkz
    exact hno_short [t, k, z, a] (List.cons_ne_nil _ _)
      ⟨hK_out k hkK, hkz, hza, trivial⟩ (by simpa using hCt_in a haCt) (by simp)
  · -- Part 3: Zero arcs `K → E_H(C')` (a 5-walk `t → k → w → z → a → t`).
    intro C' hC' k hkK w _ ⟨z, hzC', hwz⟩ hkw
    obtain ⟨_, a, haCt, hza⟩ := hC' z hzC'
    exact hno_short [t, k, w, z, a] (List.cons_ne_nil _ _)
      ⟨hK_out k hkK, hkw, hwz, hza, trivial⟩ (by simpa using hCt_in a haCt) (by simp)

/-- **Girth-6 Length-6 Cyclic-`O(t)` Reduction to `k = 3` In-Cycle (Round 7 Theorem 6(a),
`[McCuaig-free]`):**
In any girth-`≥ 6` `MinCEK4`, whenever `O_H(t)` contains a cycle `K` and `I_H(t)` contains a
`6`-cycle `Ct`, every `z ∉ Ct` hits `Ct` at most `3` times, and `H - Ct` is a girth-`≥ 6`
counterexample to the `k = 3` In-Cycle Conjecture! -/
theorem minCEK4_girth6_cyclic_outNbr_len6_gives_inCycle_ce
    {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H) (hg6 : MinCycleLenGe H 6)
    {t : Fin N} {K Ct : List (Fin N)}
    (hK : IsDirCycle H K) (hK_out : ∀ k ∈ K, H.adj t k)
    (hCt : IsDirCycle H Ct) (hCt6 : Ct.length = 6) (hCt_in : ∀ a ∈ Ct, H.adj a t) :
    (∀ z : Fin N, z ∉ Ct → (outNeighbors H z ∩ Ct.toFinset).card ≤ 3) ∧
    let R := Finset.univ \ Ct.toFinset
    let H' := H.induce R
    Nonempty {v : Fin N // v ∈ R} ∧
    IsOriented H' ∧
    MinCycleLenGe H' 6 ∧
    (∀ z : {v : Fin N // v ∈ R}, 4 ≤ outDeg H' z) ∧
    InCycleAtDeg H' 4 ∧
    ¬ HasKDisjointDirCycles H' 3 := by
  have hCt_ind : IsInducedDirCycle H Ct :=
    isInducedDirCycle_of_minCycleLenGe_of_length_eq hg6 hCt hCt6
  have hdist := (minCEK4_girth6_cyclic_outNbr_extPred_dist_le_two hCE hg6 hK hK_out hCt_ind hCt_in).1
  have hmax3 : ∀ z : Fin N, z ∉ Ct → (outNeighbors H z ∩ Ct.toFinset).card ≤ 3 := by
    intro z hz_not
    by_cases h0 : (outNeighbors H z ∩ Ct.toFinset).card = 0
    · omega
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (outNeighbors H z ∩ Ct.toFinset).card)
      rcases Finset.mem_inter.mp ha with ⟨haO, haC⟩
      have hex : ∃ a ∈ Ct, H.adj z a := ⟨a, List.mem_toFinset.mp haC, mem_outNeighbors_iff.mp haO⟩
      rcases hdist z hz_not hex with h1 | h2
      · exact (shortest_cycle_hit_le_two_of_entrance hg6 hCt hCt6 h1).trans (by omega)
      · exact shortest_cycle_hit_le_three_of_dist_two (by omega) hg6 hCt hCt6 h2
  exact ⟨hmax3, minCEK4_shortest_cycle_max_hit_le_three_gives_inCycle_ce hCE hg6 hCt hCt6 hmax3⟩

/-- Spanning directed tree (arborescence) rooted at `r`: acyclic digraph where `r` has in-degree
`0`, every non-root vertex has in-degree `1`, and `r` reaches every vertex. -/
def IsSpanningArborescence {W : Type*} [Fintype W] (T : Digraph W) (r : W) : Prop :=
  (∀ c : List W, ¬ IsDirCycle T c) ∧
  inDeg T r = 0 ∧
  (∀ y : W, y ≠ r → inDeg T y = 1) ∧
  (∀ y : W, T.Reaches r y)

/-- Selected-arc subdigraph inside `O_H(z)` induced by a source selector `f`: keeps arcs `x → y`
within `O_H(z)` satisfying `y ≠ f x`. -/
def selectedSubdigraph {N : ℕ} (H : Digraph (Fin N)) (f : Fin N → Fin N) (z : Fin N) :
    Digraph {v : Fin N // v ∈ outNeighbors H z} where
  adj x y := H.adj x.1 y.1 ∧ y.1 ≠ f x.1
  loopless x h := H.loopless x.1 h.1

/-- **Arborescence Arc Count & Unique Directed Paths:**
Every spanning arborescence `T` rooted at `r` on a finite vertex set `W` has `|A(T)| + 1 = |W|`
arcs and admits a unique simple directed path from `r` to every vertex `y : W`. -/
theorem isSpanningArborescence_arc_card_and_unique_path {W : Type*} [Fintype W] [DecidableEq W]
    {T : Digraph W} {r : W} (harb : IsSpanningArborescence T r) :
    (arcFinset T).card + 1 = Fintype.card W ∧
    ∀ y : W, ∃! p : List W, IsDirPath T r y p := by
  rcases harb with ⟨_, hr0, hy1, hreach⟩
  have hcard : (arcFinset T).card + 1 = Fintype.card W := by
    rw [← sum_inDeg_eq_arcFinset_card]
    have hsplit := Finset.add_sum_erase Finset.univ (fun y : W => inDeg T y) (Finset.mem_univ r)
    have hrest : ∑ y ∈ Finset.univ.erase r, inDeg T y = ∑ _y ∈ Finset.univ.erase r, 1 :=
      Finset.sum_congr rfl fun y hy => hy1 y (Finset.mem_erase.mp hy).1
    rw [hr0, zero_add, hrest] at hsplit
    have her : (Finset.univ.erase r).card + 1 = Fintype.card W := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
      have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
      omega
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsplit
    omega
  -- Helper: any two reverse walks from the same vertex ending at `r` are identical.
  have hrev_uniq : ∀ (l₁ l₂ : List W) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
      IsDirWalk (reverseDigraph T) l₁ → IsDirWalk (reverseDigraph T) l₂ →
      l₁.head h1 = l₂.head h2 → l₁.getLast h1 = r → l₂.getLast h2 = r → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil => intro _ h1; exact (h1 rfl).elim
    | cons a t₁ ih =>
      intro l₂ _ h2 hw1 hw2 hhd hl1 hl2
      cases l₂ with
      | nil => exact (h2 rfl).elim
      | cons b t₂ =>
        simp only [List.head_cons] at hhd
        subst hhd
        cases t₁ with
        | nil =>
          cases t₂ with
          | nil => rfl
          | cons c r₂ =>
            simp only [List.getLast_singleton] at hl1
            have hcr : T.adj c r := hl1 ▸ hw2.1
            have hpos : 0 < inDeg T r :=
              Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcr⟩⟩
            omega
        | cons c₁ r₁ =>
          cases t₂ with
          | nil =>
            simp only [List.getLast_singleton] at hl2
            have hcr : T.adj c₁ r := hl2 ▸ hw1.1
            have hpos : 0 < inDeg T r :=
              Finset.card_pos.mpr ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, hcr⟩⟩
            omega
          | cons c₂ r₂ =>
            have h1a : T.adj c₁ a := hw1.1
            have h2a : T.adj c₂ a := hw2.1
            have har : a ≠ r := by
              rintro rfl
              have hpos : 0 < inDeg T a :=
                Finset.card_pos.mpr ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, h1a⟩⟩
              omega
            have hc_eq : c₁ = c₂ := by
              have h1in : c₁ ∈ Finset.univ.filter fun u => T.adj u a :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, h1a⟩
              have h2in : c₂ ∈ Finset.univ.filter fun u => T.adj u a :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, h2a⟩
              obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp (hy1 a har)
              rw [hu₀, Finset.mem_singleton] at h1in h2in
              exact h1in.trans h2in.symm
            subst hc_eq
            congr 1
            exact ih (c₁ :: r₂) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hw1.2 hw2.2 rfl
              (by simpa [List.getLast_cons (List.cons_ne_nil c₁ r₁)] using hl1)
              (by simpa [List.getLast_cons (List.cons_ne_nil c₁ r₂)] using hl2)
  have hwalk_rev : ∀ l : List W, IsDirWalk T l → IsDirWalk (reverseDigraph T) l.reverse := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _; trivial
      | cons b rest =>
        intro hw
        have hne_br : (b :: rest).reverse ≠ [] :=
          List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
        have hlast_rev : (b :: rest).reverse.getLast hne_br = b := by simp
        rw [List.reverse_cons]
        exact isDirWalk_append_arc hne_br (List.cons_ne_nil _ _) (ih hw.2) trivial
          (by rw [hlast_rev, List.head_cons]; exact hw.1)
  refine ⟨hcard, fun y => ?_⟩
  obtain ⟨p₀, hp₀⟩ := reaches_iff_exists_dirPath.mp (hreach y)
  refine ⟨p₀, hp₀, fun p hp => ?_⟩
  rcases hp₀ with ⟨hne₀, _, hw₀, hhd₀, hlt₀⟩
  rcases hp with ⟨hne, _, hw, hhd, hlt⟩
  have hrev := hrev_uniq p.reverse p₀.reverse
    (List.reverse_ne_nil_iff.mpr hne) (List.reverse_ne_nil_iff.mpr hne₀)
    (hwalk_rev p hw) (hwalk_rev p₀ hw₀)
    (by rw [List.head_reverse, List.head_reverse, hlt, hlt₀])
    (by rw [List.getLast_reverse, hhd])
    (by rw [List.getLast_reverse, hhd₀])
  simpa using congrArg List.reverse hrev

/-- **All-Acyclic Girth-6 Unique Spanning Arborescence Theorem (Round 7 Theorem 6(b),
`[McCuaig-free]`):**
In any girth-`≥ 6` `MinCEK4` where `O_H(x)` is acyclic for every vertex `x`, there exist a unique
source selector `f : Fin N → Fin N` and induced local in-cycles `C : Fin N → List (Fin N)` such
that:
1. Every `C y` is an induced `6`-cycle inside `I_H(y)`;
2. For every `x`, `f x` is the UNIQUE source of `H.induce (O_H(x))`, and for every `y ∈ O_H(x)`,
   `x ∈ C y ↔ y ≠ f x`;
3. Every selected arc `x → y` (`y ≠ f x`) has a UNIQUE common predecessor `p ∈ I_H(x) ∩ I_H(y)`,
   and `p ∈ C y`;
4. For every `z`, the selected-arc subdigraph `selectedSubdigraph H f z` on `O_H(z)` is a spanning
   arborescence rooted at `f z` with exactly `6` arcs (and unique incoming selected arc for each
   `y ∈ O_H(z) \ {f z}`, namely the successor of `z` on `C y`);
5. For every `z`, `O_H(z) ∩ I_H(f z) = ∅`, `I_H(z) ∩ I_H(f z) ⊆ C (f z)`, and
   `1 ≤ |I_H(z) ∩ I_H(f z)| ≤ 6`. -/
theorem minCEK4_girth6_all_acyclic_unique_spanning_arborescence
    {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H) (hg6 : MinCycleLenGe H 6)
    (hacyc : ∀ x : Fin N, AcyclicOn H (outNeighbors H x)) :
    ∃ (f : Fin N → Fin N) (C : Fin N → List (Fin N)),
      (∀ y : Fin N, IsInducedDirCycle H (C y) ∧ (C y).length = 6 ∧ ∀ u ∈ C y, H.adj u y) ∧
      (∀ x : Fin N,
        f x ∈ outNeighbors H x ∧
        (∀ w ∈ outNeighbors H x, ¬ H.adj w (f x)) ∧
        (∀ s ∈ outNeighbors H x, (∀ w ∈ outNeighbors H x, ¬ H.adj w s) → s = f x) ∧
        ∀ y ∈ outNeighbors H x, x ∈ C y ↔ y ≠ f x) ∧
      (∀ x y : Fin N, H.adj x y → y ≠ f x →
        ∃ p₀ ∈ C y, inNeighbors H x ∩ inNeighbors H y = {p₀}) ∧
      (∀ z : Fin N,
        ∃ hfz : f z ∈ outNeighbors H z,
          let Tz := selectedSubdigraph H f z
          IsSpanningArborescence Tz ⟨f z, hfz⟩ ∧
          (arcFinset Tz).card = 6 ∧
          Disjoint (outNeighbors H z) (inNeighbors H (f z)) ∧
          inNeighbors H z ∩ inNeighbors H (f z) ⊆ (C (f z)).toFinset ∧
          1 ≤ (inNeighbors H z ∩ inNeighbors H (f z)).card ∧
          (inNeighbors H z ∩ inNeighbors H (f z)).card ≤ 6) := by
  -- Step 1: Pick an induced in-cycle `C y ⊆ I_H(y)` for every `y : Fin N`.
  have hexC : ∀ y : Fin N, ∃ c : List (Fin N), IsInducedDirCycle H c ∧ ∀ u ∈ c, H.adj u y := by
    intro y
    have hin : ∃ u : Fin N, H.adj u y := by
      have hpos : 0 < inDeg H y := by have := hCE.inDeg_ge_three y; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨u, (Finset.mem_filter.mp hu).2⟩
    exact arcDominated_inNeighbors_has_induced_dirCycle hCE.arc_dominated hin
  choose C hC_ind hC_in using hexC
  -- Step 2: Source-omission double counting forces `|C y| = 6` and `|{y | x ∈ C y}| = 6` everywhere!
  have hC_ge6 : ∀ y : Fin N, 6 ≤ (C y).toFinset.card := fun y => by
    rw [List.toFinset_card_of_nodup (hC_ind y).1.choose_spec.1]
    exact hg6 (C y) (hC_ind y).1
  have hsrc_omit : ∀ x s : Fin N, s ∈ outNeighbors H x →
      (∀ w ∈ outNeighbors H x, ¬ H.adj w s) → x ∉ C s := by
    intro x s _ hsrc hxC
    obtain ⟨w, hwC, hxw⟩ := dicycle_exists_succ (hC_ind s).1 hxC
    exact hsrc w (mem_outNeighbors_iff.mpr hxw) (hC_in s w hwC)
  let memY : Fin N → Finset (Fin N) := fun x => Finset.univ.filter fun y => x ∈ C y
  have hmemY_sub : ∀ x : Fin N, memY x ⊆ outNeighbors H x := fun x y hy =>
    mem_outNeighbors_iff.mpr (hC_in y x (Finset.mem_filter.mp hy).2)
  have hmemY_le6 : ∀ x : Fin N, (memY x).card ≤ 6 := by
    intro x
    have hne : (outNeighbors H x).Nonempty := by
      rw [← Finset.card_pos, card_outNeighbors, hCE.out_regular_seven x]; omega
    obtain ⟨s, hsO, hs_src⟩ := exists_source_on (hacyc x) hne
    have hsub : memY x ⊆ (outNeighbors H x).erase s := fun y hy =>
      Finset.mem_erase.mpr ⟨fun hys => hsrc_omit x s hsO hs_src (hys ▸ (Finset.mem_filter.mp hy).2),
        hmemY_sub x hy⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hsO, card_outNeighbors, hCE.out_regular_seven x] at hle
    exact hle
  have hdouble : ∑ y : Fin N, (C y).toFinset.card = ∑ x : Fin N, (memY x).card := by
    have h1 : ∑ y : Fin N, (C y).toFinset.card =
        ∑ y : Fin N, ∑ x : Fin N, if x ∈ C y then 1 else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext x; simp
    have h2 : ∑ x : Fin N, (memY x).card =
        ∑ x : Fin N, ∑ y : Fin N, if x ∈ C y then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [memY]
      rw [Finset.card_filter]
    rw [h1, h2, Finset.sum_comm]
  have hsum_lb : 6 * N ≤ ∑ y : Fin N, (C y).toFinset.card := by
    calc 6 * N = ∑ _y : Fin N, 6 := by simp [mul_comm]
      _ ≤ ∑ y : Fin N, (C y).toFinset.card := Finset.sum_le_sum fun y _ => hC_ge6 y
  have hsum_ub : ∑ x : Fin N, (memY x).card ≤ 6 * N := by
    calc ∑ x : Fin N, (memY x).card ≤ ∑ _x : Fin N, 6 := Finset.sum_le_sum fun x _ => hmemY_le6 x
      _ = 6 * N := by simp [mul_comm]
  have hsum_C_eq : ∑ y : Fin N, (C y).toFinset.card = ∑ _y : Fin N, 6 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
  have hsum_X_eq : ∑ x : Fin N, (memY x).card = ∑ _x : Fin N, 6 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
  have hC_card6 : ∀ y : Fin N, (C y).toFinset.card = 6 := fun y =>
    ((Finset.sum_eq_sum_iff_of_le (fun w _ => hC_ge6 w)).mp hsum_C_eq.symm y (Finset.mem_univ y)).symm
  have hC_len6 : ∀ y : Fin N, (C y).length = 6 := fun y => by
    have := hC_card6 y
    rwa [List.toFinset_card_of_nodup (hC_ind y).1.choose_spec.1] at this
  have hmemY_eq6 : ∀ x : Fin N, (memY x).card = 6 := fun x =>
    (Finset.sum_eq_sum_iff_of_le (fun w _ => hmemY_le6 w)).mp hsum_X_eq x (Finset.mem_univ x)
  -- Step 3: Unique source `f x` of `O_H(x)` and exact membership `x ∈ C y ↔ y ≠ f x`.
  have hex_f : ∀ x : Fin N, ∃ s ∈ outNeighbors H x,
      (∀ w ∈ outNeighbors H x, ¬ H.adj w s) ∧
      (∀ s' ∈ outNeighbors H x, (∀ w ∈ outNeighbors H x, ¬ H.adj w s') → s' = s) ∧
      ∀ y ∈ outNeighbors H x, x ∈ C y ↔ y ≠ s := by
    intro x
    have hne : (outNeighbors H x).Nonempty := by
      rw [← Finset.card_pos, card_outNeighbors, hCE.out_regular_seven x]; omega
    obtain ⟨s, hsO, hs_src⟩ := exists_source_on (hacyc x) hne
    have hsub_er : memY x ⊆ (outNeighbors H x).erase s := fun y hy =>
      Finset.mem_erase.mpr ⟨fun hys => hsrc_omit x s hsO hs_src (hys ▸ (Finset.mem_filter.mp hy).2),
        hmemY_sub x hy⟩
    have her_card : ((outNeighbors H x).erase s).card = 6 := by
      rw [Finset.card_erase_of_mem hsO, card_outNeighbors, hCE.out_regular_seven x]
    have hmemY_eq_er : memY x = (outNeighbors H x).erase s :=
      Finset.eq_of_subset_of_card_le hsub_er (by rw [hmemY_eq6 x, her_card])
    have hiff : ∀ y ∈ outNeighbors H x, x ∈ C y ↔ y ≠ s := by
      intro y hyO
      have h1 : y ∈ memY x ↔ y ∈ (outNeighbors H x).erase s := by rw [hmemY_eq_er]
      simpa [memY, hyO] using h1
    refine ⟨s, hsO, hs_src, ?_, hiff⟩
    intro s' hs'O hs'_src
    by_contra hne_s
    exact hsrc_omit x s' hs'O hs'_src ((hiff s' hs'O).mpr hne_s)
  choose f hf_out hf_src hf_uniq hf_iff using hex_f
  -- Step 4: Every selected arc `x → y` (`y ≠ f x`) has a unique common predecessor (lying on `C y`).
  have hdom_uniq : ∀ x y : Fin N, H.adj x y → y ≠ f x →
      ∃ p₀ ∈ C y, inNeighbors H x ∩ inNeighbors H y = {p₀} := by
    intro x y hxy hynf
    have hxC : x ∈ C y := (hf_iff x y (mem_outNeighbors_iff.mpr hxy)).mpr hynf
    obtain ⟨j, hj, hget_x⟩ := List.mem_iff_getElem.mp hxC
    have hlen : (C y).length = 6 := hC_len6 y
    let k : ℕ := (j + (C y).length - 1) % (C y).length
    have hk : k < (C y).length := Nat.mod_lt _ (by omega)
    let p₀ : Fin N := (C y)[k]'hk
    have hk_succ : (k + 1) % (C y).length = j := by
      dsimp only [k]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : j + (C y).length - 1 + 1 = j + (C y).length := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hp₀x : H.adj p₀ x := by
      have hadj := dicycle_adj_succ (hC_ind y).1 k hk
      have hge : (C y)[(k + 1) % (C y).length]'(Nat.mod_lt _ (by omega)) = (C y)[j]'hj := by
        congr 1
      rw [hge, hget_x] at hadj
      exact hadj
    have hp₀C : p₀ ∈ C y := List.getElem_mem hk
    have hp₀y : H.adj p₀ y := hC_in y p₀ hp₀C
    refine ⟨p₀, hp₀C, ?_⟩
    ext p
    simp only [Finset.mem_inter, mem_inNeighbors_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hpx, hpy⟩
      have hpC : p ∈ C y := by
        have hynfp : y ≠ f p := fun heq =>
          hf_src p x (mem_outNeighbors_iff.mpr hpx) (heq ▸ hxy)
        exact (hf_iff p y (mem_outNeighbors_iff.mpr hpy)).mpr hynfp
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hpC
      have hsucc := (hC_ind y).2 m j hm hj (hget_x.symm ▸ hpx)
      have hmk : m = k := by
        dsimp only [k]
        by_cases hm1 : m + 1 < (C y).length
        · rw [Nat.mod_eq_of_lt hm1] at hsucc
          have hsum : j + (C y).length - 1 = m + (C y).length := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
        · have hmlast : m = (C y).length - 1 := by omega
          have hmod0 : (m + 1) % (C y).length = 0 := by
            rw [show m + 1 = (C y).length by omega, Nat.mod_self]
          rw [hmod0] at hsucc
          subst hsucc
          simp [Nat.mod_eq_of_lt (by omega : (C y).length - 1 < (C y).length), hmlast]
      dsimp only [p₀]
      congr 1
    · rintro rfl
      exact ⟨hp₀x, hp₀y⟩
  -- Step 5: Spanning arborescence on `O_H(z)` and common-predecessor localization on `C (f z)`.
  refine ⟨f, C, fun y => ⟨hC_ind y, hC_len6 y, hC_in y⟩,
    fun x => ⟨hf_out x, hf_src x, hf_uniq x, hf_iff x⟩, hdom_uniq, ?_⟩
  intro z
  refine ⟨hf_out z, ?_⟩
  let Oz := outNeighbors H z
  let Tz := selectedSubdigraph H f z
  let r : {v : Fin N // v ∈ Oz} := ⟨f z, hf_out z⟩
  have hTz_sub : ∀ a b : {v : Fin N // v ∈ Oz}, Tz.adj a b → (H.induce Oz).adj a b := fun _ _ h => h.1
  have hTz_acyc : ∀ c : List {v : Fin N // v ∈ Oz}, ¬ IsDirCycle Tz c := by
    intro c ⟨hne, hnd, hw, hcl⟩
    exact hacyc z c ⟨hne, hnd, isDirWalk_mono hTz_sub hw, hTz_sub _ _ hcl⟩
  have hr_in0 : inDeg Tz r = 0 := by
    unfold inDeg
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact hf_src z x.1 x.2 (Finset.mem_filter.mp hx).2.1
  have hy_in1 : ∀ y : {v : Fin N // v ∈ Oz}, y ≠ r → inDeg Tz y = 1 := by
    intro y hyr
    have hynf : y.1 ≠ f z := fun h => hyr (Subtype.ext h)
    have hzC : z ∈ C y.1 := (hf_iff z y.1 y.2).mpr hynf
    obtain ⟨i, hi, hget_z⟩ := List.mem_iff_getElem.mp hzC
    have hlen : (C y.1).length = 6 := hC_len6 y.1
    let x₀ : Fin N := (C y.1)[(i + 1) % (C y.1).length]'(Nat.mod_lt _ (by omega))
    have hzx₀ : H.adj z x₀ := by
      have hadj := dicycle_adj_succ (hC_ind y.1).1 i hi
      rwa [hget_z] at hadj
    have hx₀O : x₀ ∈ Oz := mem_outNeighbors_iff.mpr hzx₀
    have hx₀C : x₀ ∈ C y.1 := List.getElem_mem _
    have hx₀y : H.adj x₀ y.1 := hC_in y.1 x₀ hx₀C
    have hynfx₀ : y.1 ≠ f x₀ := (hf_iff x₀ y.1 (mem_outNeighbors_iff.mpr hx₀y)).mp hx₀C
    have hfilt_eq : (Finset.univ.filter fun u : {v : Fin N // v ∈ Oz} => Tz.adj u y) =
        {⟨x₀, hx₀O⟩} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨huy, hynfu⟩
        have huC : u.1 ∈ C y.1 := (hf_iff u.1 y.1 (mem_outNeighbors_iff.mpr huy)).mpr hynfu
        obtain ⟨j, hj, hget_u⟩ := List.mem_iff_getElem.mp huC
        have hzu : H.adj z u.1 := mem_outNeighbors_iff.mp u.2
        have hj_eq := (hC_ind y.1).2 i j hi hj (hget_z.symm ▸ hget_u.symm ▸ hzu)
        apply Subtype.ext
        rw [← hget_u]
        dsimp only [x₀]
        congr 1
      · rintro rfl
        exact ⟨hx₀y, hynfx₀⟩
    unfold inDeg
    rw [hfilt_eq, Finset.card_singleton]
  have hTz_reach : ∀ y : {v : Fin N // v ∈ Oz}, Tz.Reaches r y := by
    by_contra hnot
    push Not at hnot
    let U : Finset {v : Fin N // v ∈ Oz} := Finset.univ.filter fun y => ¬ Tz.Reaches r y
    have hUne : U.Nonempty := by
      obtain ⟨y, hy⟩ := hnot
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
    have hUacyc : AcyclicOn Tz U := by
      rw [acyclicOn_iff_no_dirCycle_in]
      intro c hc _
      exact hTz_acyc c hc
    obtain ⟨y₀, hy₀U, hy₀_src⟩ := exists_source_on hUacyc hUne
    have hy₀_not : ¬ Tz.Reaches r y₀ := (Finset.mem_filter.mp hy₀U).2
    have hy₀_ne : y₀ ≠ r := fun h => hy₀_not (h ▸ Relation.ReflTransGen.refl)
    have hpos : 0 < inDeg Tz y₀ := by rw [hy_in1 y₀ hy₀_ne]; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hxy₀ : Tz.adj x y₀ := (Finset.mem_filter.mp hx).2
    have hx_reach : Tz.Reaches r x := by
      by_contra hx_not
      exact hy₀_src x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_not⟩) hxy₀
    exact hy₀_not (hx_reach.tail hxy₀)
  have harb : IsSpanningArborescence Tz r := ⟨hTz_acyc, hr_in0, hy_in1, hTz_reach⟩
  have harc6 : (arcFinset Tz).card = 6 := by
    have h1 := (isSpanningArborescence_arc_card_and_unique_path harb).1
    have hcardO : Fintype.card {v : Fin N // v ∈ outNeighbors H z} = 7 := by
      rw [Fintype.card_coe]; exact hCE.out_regular_seven z
    omega
  have hdisj_OI : Disjoint (outNeighbors H z) (inNeighbors H (f z)) := by
    rw [Finset.disjoint_left]
    intro w hwO hwI
    exact hf_src z w hwO (mem_inNeighbors_iff.mp hwI)
  have hcommon_sub : inNeighbors H z ∩ inNeighbors H (f z) ⊆ (C (f z)).toFinset := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hpz, hpfz⟩
    have hpz' : H.adj p z := mem_inNeighbors_iff.mp hpz
    have hpfz' : H.adj p (f z) := mem_inNeighbors_iff.mp hpfz
    have hne_fp : f z ≠ f p := by
      intro heq
      exact hf_src p z (mem_outNeighbors_iff.mpr hpz') (heq ▸ mem_outNeighbors_iff.mp (hf_out z))
    exact List.mem_toFinset.mpr ((hf_iff p (f z) (mem_outNeighbors_iff.mpr hpfz')).mpr hne_fp)
  have hcommon_ge1 : 1 ≤ (inNeighbors H z ∩ inNeighbors H (f z)).card := by
    obtain ⟨p, hpz, hpfz⟩ := hCE.arc_dominated z (f z) (mem_outNeighbors_iff.mp (hf_out z))
    exact Finset.card_pos.mpr
      ⟨p, Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hpz, mem_inNeighbors_iff.mpr hpfz⟩⟩
  have hcommon_le6 : (inNeighbors H z ∩ inNeighbors H (f z)).card ≤ 6 := by
    exact (Finset.card_le_card hcommon_sub).trans (hC_card6 (f z)).le
  exact ⟨harb, harc6, hdisj_OI, hcommon_sub, hcommon_ge1, hcommon_le6⟩

end Girth6Structure

end DATG.Targets.BT.K4TriangleFreeMiracle
