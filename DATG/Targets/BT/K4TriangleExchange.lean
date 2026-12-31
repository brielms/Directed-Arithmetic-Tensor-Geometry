/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.DirectedConnectivity
import DATG.Core.SPaths
import DATG.Core.InCyclePacking
import DATG.Core.IntercyclicClassification
import DATG.Targets.BT
import DATG.Targets.BT.AllKSevenAndHighGirth
import DATG.Targets.BT.K4InCycleStructure
import DATG.Targets.BT.K4FourExceptions
import Mathlib.Tactic

/-!
# DATG.Targets.BT.K4TriangleExchange — Pure-Analytic `MinCEK4` Three-Cut Anatomy, Forbidden `K_{4,4}` on `Y`, Cross-Dominating Pairs, & Complete All-`N` Three-Triangle Exchange Termination

Unconditional, 100% pure-analytic formalization of:
1. **Section 1 — Three-Cut Anatomy, Target-Side `K_{4,4}` Exclusion, Forbidden `K_{4,4}` on `Y`,
   & Double-Dominator Cap-3** (Round 6 Theorem 7 & Round 7 Theorem 3(a)–(b)):
   - `minCEK4_three_cut_complete_and_disjoint_Y`: in any `3`-cut `H - Q = A ⊔ B` (no `B → A`),
     `Q → A` completely, every `B`-target of an `A`-row misses `Q`, and `A ∩ Y = ∅`.
   - `minCEK4_target_side_no_K44`: every `K_{4,4}` `(U, V)` forces a `3`-cut triangle `Q` with
     `V ⊆ B`, `(U ∩ A).Nonempty`, `Q → A`, `A ∩ Y = ∅`, and `Q ∩ (V ∪ O_H(V)) = ∅`.
   - `minCEK4_no_K44_on_Y`: no four distinct vertices on directed triangles share four common
     out-neighbors.
   - `minCEK4_nuTriOne_univPreds_no_four_fourth_target`: when all directed triangles pairwise
     intersect, no four members of `U(T)` share a fourth target outside `T`.
   - `minCEK4_double_dominator_in_Y_and_card_le_three`: for disjoint triangles `T₁, T₂`,
     `U(T₁) ∩ U(T₂) ⊆ Y` and `|U(T₁) ∩ U(T₂)| ≤ 3`.
2. **Section 2 — Cross-Dominating Disjoint Pair & Acyclic Double Dominators** (Round 6 Theorem 8):
   - `minCEK4_exists_crossDom_disjoint_triangles`: any disjoint triangles yield a disjoint pair
     with one vertex of the first triangle dominating the entire second triangle.
   - `minCEK4_double_dominators_acyclic`: `AcyclicOn H (U(A) ∩ U(B))` for any disjoint triangles.
3. **Section 3 — Complete All-`N` Pure-Analytic Elimination of ALL Periodic `(3, 2, 2)` Exchange
   SCCs & Exact Reduction to `(3, 3, 1)`-Only Sink Triples** (Round 6 Theorem 9 + Round 7 Lemma 1,
   Theorems 1–2, & Corollary 1):
   - `earliest_arc_S_to_W`: Universal Earliest-Arc Lemma for `S → W`.
   - Complete elimination of `|P| ≤ 3`, `|P| = 4`, `(3, 3, *)`, `(3, 2, 0)`, `(3, 1, 1)`,
     `(3, 2, 1)`, `(3, 2, 2)`, `(2, 2, 2)`, and `(2, 2, 1)`.
   - `minCEK4_nuTriThree_reaches_331_only_sink_triple`: from ANY triple of three pairwise
     vertex-disjoint directed triangles in a `MinCEK4`, a finite sequence of `(3, 2, 2)` swaps
     reaches a triple whose complementary DAG is nonempty and has EVERY sink of hit-profile
     `(3, 3, 1)`.
-/

namespace DATG.Targets.BT.K4TriangleExchange

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Core.InCyclePacking
open DATG.Core.IntercyclicClassification
open DATG.Targets.BT (HasKDisjointDirCycles)
open DATG.Targets.BT.AllKSevenAndHighGirth (MinCEK4)
open DATG.Targets.BT.K4InCycleStructure
open DATG.Targets.BT.K4FourExceptions

/-! ## Foundational Combinatorial & Directed-Cycle Helpers -/

section Helpers

/-- Any nonempty predicate on an acyclic finite set `S` has an earliest witness with no
in-neighbor in `S` satisfying the predicate. -/
private lemma exists_earliest_on_acyclic {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {S : Finset V} (hA : AcyclicOn D S) {P : V → Prop} (hex : ∃ x ∈ S, P x) :
    ∃ x ∈ S, P x ∧ ∀ y ∈ S, D.adj y x → ¬ P y := by
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic S.card (D.induce S)
    (Fintype.card_coe S) hA
  let T : Finset {v : V // v ∈ S} := Finset.univ.filter fun v => P v.1
  have hTne : T.Nonempty := by
    obtain ⟨x, hxS, hPx⟩ := hex
    exact ⟨⟨x, hxS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPx⟩⟩
  obtain ⟨m, hmT, hm_min⟩ := Finset.exists_min_image T (fun v => (ord v).val) hTne
  refine ⟨m.1, m.2, (Finset.mem_filter.mp hmT).2, fun y hyS hyx hPy => ?_⟩
  have hlt : (ord ⟨y, hyS⟩).val < (ord m).val := hord ⟨y, hyS⟩ m hyx
  have hle : (ord m).val ≤ (ord ⟨y, hyS⟩).val :=
    hm_min ⟨y, hyS⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPy⟩)
  omega

/-- If a directed cycle contains both a vertex satisfying `P` and a vertex failing `P`, then it
contains a consecutive arc from a `P`-vertex to a `¬ P`-vertex. -/
private lemma dicycle_exists_arc_crossing {V : Type*} {D : Digraph V} {c : List V}
    (hc : IsDirCycle D c) {P : V → Prop} {x y : V}
    (hx : x ∈ c) (hPx : P x) (hy : y ∈ c) (hny : ¬ P y) :
    ∃ u ∈ c, ∃ v ∈ c, D.adj u v ∧ P u ∧ ¬ P v := by
  obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp hy
  have hlen_pos : 0 < c.length := by omega
  by_contra hno
  push Not at hno
  have hall : ∀ d : ℕ, P (c[(ix + d) % c.length]'(Nat.mod_lt _ hlen_pos)) := by
    intro d
    induction d with
    | zero =>
      have hge : c[(ix + 0) % c.length]'(Nat.mod_lt _ hlen_pos) = c[ix]'hix := by
        congr 1; simp [Nat.mod_eq_of_lt hix]
      rwa [hge]
    | succ d ih =>
      let idx := (ix + d) % c.length
      have hidx : idx < c.length := Nat.mod_lt _ hlen_pos
      have hadj := dicycle_adj_succ hc idx hidx
      have hmod : (idx + 1) % c.length = (ix + (d + 1)) % c.length := by
        dsimp only [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hge : c[(idx + 1) % c.length]'(Nat.mod_lt _ hlen_pos) =
          c[(ix + (d + 1)) % c.length]'(Nat.mod_lt _ hlen_pos) := by congr 1
      rw [hge] at hadj
      exact hno _ (List.getElem_mem _) _ (List.getElem_mem _) hadj ih
  let d := (iy + c.length - ix) % c.length
  have hmod : (ix + d) % c.length = iy := by
    dsimp only [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : ix + (iy + c.length - ix) = iy + c.length := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hiy]
  have hge : c[(ix + d) % c.length]'(Nat.mod_lt _ hlen_pos) = c[iy]'hiy := by congr 1
  exact hny (hge ▸ hall d)

/-- If a directed cycle meets a predicate `P` and no arc on the cycle leaves `P`, then every vertex
of the cycle satisfies `P`. -/
private lemma dicycle_all_of_no_exit {V : Type*} {D : Digraph V} {c : List V}
    (hc : IsDirCycle D c) {P : V → Prop}
    (hclosed : ∀ u ∈ c, ∀ v ∈ c, D.adj u v → P u → P v)
    {x : V} (hx : x ∈ c) (hPx : P x) : ∀ v ∈ c, P v := by
  intro y hy
  by_contra hny
  obtain ⟨u, hu, v, hv, huv, hPu, hnv⟩ := dicycle_exists_arc_crossing hc hx hPx hy hny
  exact hnv (hclosed u hu v hv huv hPu)

/-- On an induced directed cycle `K`, any nonempty subset `A ⊆ K` with `δ⁺(D[A]) ≥ 1` equals all
of `K`. -/
private lemma subset_induced_cycle_eq_of_minOutDeg_pos {V : Type*} [DecidableEq V] {D : Digraph V}
    {K : List V} (hK : IsInducedDirCycle D K) {A : Finset V}
    (hAK : A ⊆ K.toFinset) (hAne : A.Nonempty) (hdeg : ∀ v ∈ A, ∃ w ∈ A, D.adj v w) :
    A = K.toFinset := by
  apply Finset.Subset.antisymm hAK
  intro y hyK
  obtain ⟨x, hxA⟩ := hAne
  have hxK : x ∈ K := List.mem_toFinset.mp (hAK hxA)
  refine dicycle_all_of_no_exit hK.1 (P := fun v => v ∈ A) (fun u huK v hvK huv huA => ?_)
    hxK hxA y (List.mem_toFinset.mp hyK)
  obtain ⟨w, hwA, huw⟩ := hdeg u huA
  obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp huK
  obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hvK
  obtain ⟨iw, hiw, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hAK hwA))
  have hv_eq := hK.2 iu iv hiu hiv huv
  have hw_eq := hK.2 iu iw hiu hiw huw
  have heq : iv = iw := hv_eq.trans hw_eq.symm
  subst heq
  exact hwA

/-- Every vertex in a `MinCEK4` has at least one in-neighbor. -/
private lemma minCEK4_exists_inNbr {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H) (v : Fin N) :
    ∃ u : Fin N, H.adj u v := by
  have hpos : 0 < inDeg H v := by have := hCE.inDeg_ge_three v; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

/-- Every vertex `v` in a `MinCEK4` has an induced directed cycle inside `inNeighbors H v`. -/
private lemma minCEK4_inCycle {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H) (v : Fin N) :
    ∃ c : List (Fin N), IsInducedDirCycle H c ∧ ∀ x ∈ c, H.adj x v :=
  arcDominated_inNeighbors_has_induced_dirCycle hCE.arc_dominated (minCEK4_exists_inNbr hCE v)

/-- A directed triangle `{a, b, c}` has cardinality `3`. -/
private lemma tri_card {V : Type*} [DecidableEq V] {D : Digraph V} {a b c : V}
    (ht : IsDirTriangle D a b c) : ({a, b, c} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [ht.1, ht.2.2.1.symm]), Finset.card_pair ht.2.1]

/-- All three vertices of a directed triangle satisfy `OnTriangle`. -/
private lemma onTriangle_of_isDirTriangle {V : Type*} {D : Digraph V} {a b c : V}
    (ht : IsDirTriangle D a b c) : OnTriangle D a ∧ OnTriangle D b ∧ OnTriangle D c :=
  ⟨⟨b, c, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩,
   ⟨c, a, ht.2.2.2.2.1, ht.2.2.2.2.2, ht.2.2.2.1⟩,
   ⟨a, b, ht.2.2.2.2.2, ht.2.2.2.1, ht.2.2.2.2.1⟩⟩

/-- Every directed triangle in an oriented digraph is an induced directed cycle. -/
private lemma isInducedDirCycle_of_isDirTriangle {V : Type*} {D : Digraph V} (hori : IsOriented D)
    {a b c : V} (ht : IsDirTriangle D a b c) : IsInducedDirCycle D [a, b, c] := by
  refine ⟨ht.isDirCycle, fun i j hi hj hadj => ?_⟩
  simp only [List.length_cons, List.length_nil] at hi hj ⊢
  interval_cases i <;> interval_cases j <;> simp at hadj ⊢
  · exact False.elim (D.loopless a hadj)
  · exact False.elim (hori c a ht.2.2.2.2.2 hadj)
  · exact False.elim (hori a b ht.2.2.2.1 hadj)
  · exact False.elim (D.loopless b hadj)
  · exact False.elim (hori b c ht.2.2.2.2.1 hadj)
  · exact False.elim (D.loopless c hadj)

/-- Forward cyclic arc-segment along a directed cycle `K` starting at index `ix` of step-length `d`
(`d < K.length`, visiting `d + 1` vertices). -/
private def cycleSegIdx {V : Type*} (K : List V) (hpos : 0 < K.length) (ix d : ℕ) : List V :=
  (List.range (d + 1)).map fun t => K[(ix + t) % K.length]'(Nat.mod_lt _ hpos)

private lemma cycleSegIdx_spec {V : Type*} {D : Digraph V} {K : List V} (hK : IsDirCycle D K)
    {ix iy : ℕ} (hix : ix < K.length) (hiy : iy < K.length) :
    let hpos : 0 < K.length := by omega
    let d : ℕ := (iy + K.length - ix) % K.length
    let seg := cycleSegIdx K hpos ix d
    IsDirPath D (K[ix]'hix) (K[iy]'hiy) seg ∧
    seg.length = d + 1 ∧
    (∀ v : V, v ∈ seg ↔ ∃ t ≤ d, K[(ix + t) % K.length]'(Nat.mod_lt _ hpos) = v) ∧
    (∀ v ∈ seg, v ∈ K) ∧
    (K[(iy + 1) % K.length]'(Nat.mod_lt _ hpos) ∉ seg ↔ ix ≠ (iy + 1) % K.length) := by
  have hpos : 0 < K.length := by omega
  set d : ℕ := (iy + K.length - ix) % K.length
  have hd_lt : d < K.length := Nat.mod_lt _ hpos
  have hd_end : (ix + d) % K.length = iy := by
    dsimp only [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : ix + (iy + K.length - ix) = iy + K.length := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hiy]
  set seg := cycleSegIdx K hpos ix d
  have hlen : seg.length = d + 1 := by simp [seg, cycleSegIdx]
  have hne : seg ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hget : ∀ (t : ℕ) (ht : t < seg.length),
      seg[t]'ht = K[(ix + t) % K.length]'(Nat.mod_lt _ hpos) := fun t ht => by
    simp [seg, cycleSegIdx]
  have hnd : seg.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha : a.val ≤ d := by have := a.isLt; omega
    have hb : b.val ≤ d := by have := b.isLt; omega
    dsimp only at hab
    rw [hget a.val a.isLt, hget b.val b.isLt] at hab
    have hinj := List.nodup_iff_injective_getElem.mp hK.choose_spec.1
    have hfin := hinj (a₁ := ⟨(ix + a.val) % K.length, Nat.mod_lt _ hpos⟩)
      (a₂ := ⟨(ix + b.val) % K.length, Nat.mod_lt _ hpos⟩) hab
    have hmod : (ix + a.val) % K.length = (ix + b.val) % K.length := congrArg Fin.val hfin
    have heq : a.val = b.val := by
      have ha_sub : (ix + a.val) % K.length = if ix + a.val < K.length then ix + a.val else ix + a.val - K.length := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have hsub : ix + a.val = (ix + a.val - K.length) + K.length := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hb_sub : (ix + b.val) % K.length = if ix + b.val < K.length then ix + b.val else ix + b.val - K.length := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have hsub : ix + b.val = (ix + b.val - K.length) + K.length := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ha_sub, hb_sub] at hmod
      split_ifs at hmod <;> omega
    exact Fin.ext heq
  have hwalk : IsDirWalk D seg := by
    have hstep : ∀ (l : List V),
        (∀ (j : ℕ) (hj : j + 1 < l.length), D.adj (l[j]'(by omega)) (l[j + 1]'hj)) →
        IsDirWalk D l := by
      intro l; induction l with
      | nil => intro _; trivial
      | cons a r ih =>
        cases r with
        | nil => intro _; trivial
        | cons b r' => intro hs; exact ⟨hs 0 (by simp), ih fun j hj => hs (j + 1) (by simpa using hj)⟩
    refine hstep seg fun t ht => ?_
    rw [hget t (by omega), hget (t + 1) ht]
    have hadj := dicycle_adj_succ hK ((ix + t) % K.length) (Nat.mod_lt _ hpos)
    have hmod : ((ix + t) % K.length + 1) % K.length = (ix + (t + 1)) % K.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hge : K[((ix + t) % K.length + 1) % K.length]'(Nat.mod_lt _ hpos) =
        K[(ix + (t + 1)) % K.length]'(Nat.mod_lt _ hpos) := by congr 1
    rwa [hge] at hadj
  have hhead : seg.head hne = K[ix]'hix := by
    rw [List.head_eq_getElem_zero hne, hget 0 (by omega)]
    congr 1; simp [Nat.mod_eq_of_lt hix]
  have hlast : seg.getLast hne = K[iy]'hiy := by
    rw [List.getLast_eq_getElem hne, hget (seg.length - 1) (by omega)]
    congr 1; simp [hlen, hd_end]
  have hmem : ∀ v : V, v ∈ seg ↔ ∃ t ≤ d, K[(ix + t) % K.length]'(Nat.mod_lt _ hpos) = v := by
    intro v; simp [seg, cycleSegIdx]
  have hsub : ∀ v ∈ seg, v ∈ K := by
    intro v hv
    obtain ⟨t, _, rfl⟩ := (hmem v).mp hv
    exact List.getElem_mem _
  have hsucc_not : K[(iy + 1) % K.length]'(Nat.mod_lt _ hpos) ∉ seg ↔ ix ≠ (iy + 1) % K.length := by
    rw [hmem]
    have hinj := List.nodup_iff_injective_getElem.mp hK.choose_spec.1
    constructor
    · intro hnot heq
      apply hnot
      refine ⟨0, Nat.zero_le d, ?_⟩
      congr 1; rw [Nat.add_zero, Nat.mod_eq_of_lt hix, heq]
    · rintro hne' ⟨t, ht, heq⟩
      have hfin := hinj (a₁ := ⟨(ix + t) % K.length, Nat.mod_lt _ hpos⟩)
        (a₂ := ⟨(iy + 1) % K.length, Nat.mod_lt _ hpos⟩) heq
      have hmod : (ix + t) % K.length = (iy + 1) % K.length := congrArg Fin.val hfin
      have hmod2 : (iy + 1) % K.length = (ix + (d + 1)) % K.length := by
        rw [← hd_end, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [hmod2] at hmod
      have hd_ne : d ≠ K.length - 1 := by
        intro hdeq
        apply hne'
        rw [hmod2, hdeq]
        have : ix + (K.length - 1 + 1) = ix + K.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hix]
      have ht_lt : t < K.length := by omega
      have hd1_lt : d + 1 < K.length := by omega
      have h1 : (ix + t) % K.length = if ix + t < K.length then ix + t else ix + t - K.length := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have hsub : ix + t = (ix + t - K.length) + K.length := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (ix + (d + 1)) % K.length =
          if ix + (d + 1) < K.length then ix + (d + 1) else ix + (d + 1) - K.length := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have hsub : ix + (d + 1) = (ix + (d + 1) - K.length) + K.length := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at hmod
      split_ifs at hmod <;> omega
  exact ⟨⟨hne, hnd, hwalk, hhead, hlast⟩, hlen, hmem, hsub, hsucc_not⟩

/-- Gluing two vertex-disjoint directed paths `p : a ⇝ b` and `q : c ⇝ d` via arcs `b → c` and
`d → a` yields a simple directed cycle `p ++ q`. -/
private lemma isDirCycle_append_paths {V : Type*} {D : Digraph V} {a b c d : V} {p q : List V}
    (hp : IsDirPath D a b p) (hq : IsDirPath D c d q)
    (hbc : D.adj b c) (hda : D.adj d a)
    (hdisj : ∀ v : V, v ∈ p → v ∉ q) :
    IsDirCycle D (p ++ q) := by
  rcases hp with ⟨hp_ne, hp_nd, hp_w, hp_hd, hp_lt⟩
  rcases hq with ⟨hq_ne, hq_nd, hq_w, hq_hd, hq_lt⟩
  refine ⟨List.append_ne_nil_of_left_ne_nil hp_ne q, ?_, ?_, ?_⟩
  · exact List.nodup_append.mpr ⟨hp_nd, hq_nd, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩
  · exact isDirWalk_append_arc hp_ne hq_ne hp_w hq_w (hp_lt.symm ▸ hq_hd.symm ▸ hbc)
  · rw [List.getLast_append_of_ne_nil _ hq_ne, List.head_append_of_ne_nil hp_ne, hq_lt, hp_hd]
    exact hda

/-- Elementary 3-slot Hall / SDR lemma: if three finite sets have no pairwise distinct
transversal `(x₀, x₁, x₂) ∈ X₀ × X₁ × X₂`, then some set is empty, some pairwise union has size
`≤ 1`, or the triple union has size `≤ 2`. -/
private lemma hall_three_slots {α : Type*} [DecidableEq α] (X₀ X₁ X₂ : Finset α)
    (hno : ∀ x₀ ∈ X₀, ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, x₀ = x₁ ∨ x₀ = x₂ ∨ x₁ = x₂) :
    X₀ = ∅ ∨ X₁ = ∅ ∨ X₂ = ∅ ∨
    (X₀ ∪ X₁).card ≤ 1 ∨ (X₀ ∪ X₂).card ≤ 1 ∨ (X₁ ∪ X₂).card ≤ 1 ∨
    (X₀ ∪ X₁ ∪ X₂).card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨h0ne, h1ne, h2ne, h01, h02, h12, h012⟩ := h
  obtain ⟨a₀, ha₀⟩ := h0ne
  obtain ⟨a₁, ha₁⟩ := h1ne
  obtain ⟨a₂, ha₂⟩ := h2ne
  -- First pick distinct `x₀ ∈ X₀`, `x₁ ∈ X₁`.
  have hex01 : ∃ x₀ ∈ X₀, ∃ x₁ ∈ X₁, x₀ ≠ x₁ := by
    by_cases hne : a₀ ≠ a₁
    · exact ⟨a₀, ha₀, a₁, ha₁, hne⟩
    · push Not at hne; subst hne
      have hgt1 : 1 < (X₀ ∪ X₁).card := h01
      obtain ⟨y, hy, hyne⟩ := Finset.exists_mem_ne hgt1 a₀
      rcases Finset.mem_union.mp hy with hy0 | hy1
      · exact ⟨y, hy0, a₀, ha₁, hyne⟩
      · exact ⟨a₀, ha₀, y, hy1, hyne.symm⟩
  obtain ⟨x₀, hx₀, x₁, hx₁, hne01⟩ := hex01
  -- Every element of `X₂` must lie in `{x₀, x₁}`.
  have hX₂_sub : X₂ ⊆ {x₀, x₁} := by
    intro z hz
    rcases hno x₀ hx₀ x₁ hx₁ z hz with heq | rfl | rfl
    · exact (hne01 heq).elim
    · simp
    · simp
  -- Since `(X₀ ∪ X₁ ∪ X₂).card ≥ 3`, pick `z ∈ (X₀ ∪ X₁ ∪ X₂) \ {x₀, x₁}`, so `z ∈ X₀ ∪ X₁`.
  have hex_z : ∃ z ∈ X₀ ∪ X₁, z ≠ x₀ ∧ z ≠ x₁ := by
    by_contra hsub
    push Not at hsub
    have hle : (X₀ ∪ X₁ ∪ X₂).card ≤ ({x₀, x₁} : Finset α).card := by
      refine Finset.card_le_card fun w hw => ?_
      rcases Finset.mem_union.mp hw with hw01 | hw2
      · by_cases h0 : w = x₀
        · simp [h0]
        · simp [hsub w hw01 h0]
      · exact hX₂_sub hw2
    rw [Finset.card_pair hne01] at hle
    omega
  obtain ⟨z, hz01, hzx₀, hzx₁⟩ := hex_z
  rcases Finset.mem_union.mp hz01 with hz0 | hz1
  · -- `z ∈ X₀ \ {x₀, x₁}`. If `x₀ ∈ X₂`, `(z, x₁, x₀)` is a distinct transversal!
    by_cases hx02 : x₀ ∈ X₂
    · rcases hno z hz0 x₁ hx₁ x₀ hx02 with h1 | h2 | h3
      · exact hzx₁ h1
      · exact hzx₀ h2
      · exact hne01 h3.symm
    · -- Otherwise `X₂ ⊆ {x₁}`, so `X₂ = {x₁}` and `x₁ ∈ X₂`.
      have hx12 : x₁ ∈ X₂ := by
        have hmem := hX₂_sub ha₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact (hx02 ha₂).elim
        · exact ha₂
      -- Since `(X₁ ∪ X₂).card ≥ 2` and `X₂ ⊆ {x₁}`, there exists `y₁ ∈ X₁`, `y₁ ≠ x₁`.
      have hex_y1 : ∃ y₁ ∈ X₁, y₁ ≠ x₁ := by
        obtain ⟨y, hy, hyne⟩ := Finset.exists_mem_ne h12 x₁
        rcases Finset.mem_union.mp hy with hy1 | hy2
        · exact ⟨y, hy1, hyne⟩
        · have hm := hX₂_sub hy2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact (hx02 hy2).elim
          · exact (hyne rfl).elim
      obtain ⟨y₁, hy₁, hy1_ne⟩ := hex_y1
      by_cases hyz : y₁ ≠ z
      · rcases hno z hz0 y₁ hy₁ x₁ hx12 with h1 | h2 | h3
        · exact hyz h1.symm
        · exact hzx₁ h2
        · exact hy1_ne h3
      · push Not at hyz; subst hyz
        rcases hno x₀ hx₀ y₁ hy₁ x₁ hx12 with h1 | h2 | h3
        · exact hzx₀ h1.symm
        · exact hne01 h2
        · exact hy1_ne h3
  · -- Symmetric: `z ∈ X₁ \ {x₀, x₁}`.
    by_cases hx12 : x₁ ∈ X₂
    · rcases hno x₀ hx₀ z hz1 x₁ hx12 with h1 | h2 | h3
      · exact hzx₀ h1.symm
      · exact hne01 h2
      · exact hzx₁ h3
    · have hx02 : x₀ ∈ X₂ := by
        have hmem := hX₂_sub ha₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact ha₂
        · exact (hx12 ha₂).elim
      have hex_y0 : ∃ y₀ ∈ X₀, y₀ ≠ x₀ := by
        obtain ⟨y, hy, hyne⟩ := Finset.exists_mem_ne h02 x₀
        rcases Finset.mem_union.mp hy with hy0 | hy2
        · exact ⟨y, hy0, hyne⟩
        · have hm := hX₂_sub hy2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact (hyne rfl).elim
          · exact (hx12 hy2).elim
      obtain ⟨y₀, hy₀, hy0_ne⟩ := hex_y0
      by_cases hyz : y₀ ≠ z
      · rcases hno y₀ hy₀ z hz1 x₀ hx02 with h1 | h2 | h3
        · exact hyz h1
        · exact hy0_ne h2
        · exact hzx₀ h3
      · push Not at hyz; subst hyz
        rcases hno y₀ hy₀ x₁ hx₁ x₀ hx02 with h1 | h2 | h3
        · exact hzx₁ h1
        · exact hy0_ne h2
        · exact hne01 h3.symm

/-- Extract two vertex-disjoint induced directed cycles inside `W` from
`HasKDisjointDirCycles (H.induce W) 2`. -/
private lemma exists_two_disjoint_induced_of_hasTwo {V : Type*} [DecidableEq V]
    {D : Digraph V} {W : Finset V} (h2 : HasKDisjointDirCycles (D.induce W) 2) :
    ∃ K₁ K₂ : List V,
      IsInducedDirCycle D K₁ ∧ IsInducedDirCycle D K₂ ∧
      (∀ v ∈ K₁, v ∈ W) ∧ (∀ v ∈ K₂, v ∈ W) ∧
      (∀ v : V, v ∈ K₁ → v ∉ K₂) := by
  obtain ⟨C, hC_cyc, hC_inW, hC_disj⟩ := lift_hasDisjointDirCycles_from_induce h2
  obtain ⟨K₁, hK₁, hsub₁, _⟩ := exists_induced_dirCycle_of_dirCycle (hC_cyc 0)
  obtain ⟨K₂, hK₂, hsub₂, _⟩ := exists_induced_dirCycle_of_dirCycle (hC_cyc 1)
  exact ⟨K₁, K₂, hK₁, hK₂, fun v hv => hC_inW 0 v (hsub₁ v hv),
    fun v hv => hC_inW 1 v (hsub₂ v hv),
    fun v hv1 hv2 => hC_disj 0 1 (by decide) v (hsub₁ v hv1) (hsub₂ v hv2)⟩

end Helpers

/-! ## Section 1: Three-Cut Anatomy, Target-Side `K_{4,4}` Exclusion, & Forbidden `K_{4,4}` on `Y` (Round 6 Theorem 7 & Round 7 Theorem 3(a)–(b)) -/

section ThreeCutAndK44OnY

/-- **Round 6 Theorem 7 (Part 1 — Exact `3`-Cut Anatomy):**
In any `3`-cut `H - Q = A ⊔ B` (nonempty shores, zero arcs `B → A`) of a `MinCEK4 N H`:
1. `Q → A` completely (`∀ q ∈ Q, ∀ a ∈ A, H.adj q a`);
2. every target in `B` of an `A`-row misses `Q` completely (`∀ a ∈ A, ∀ b ∈ B, H.adj a b → ∀ q ∈ Q, ¬ H.adj b q`);
3. `A` is completely disjoint from `Y` (`∀ a ∈ A, ¬ OnTriangle H a`). -/
theorem minCEK4_three_cut_complete_and_disjoint_Y {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H) {Q A B : Finset (Fin N)} (hQ3 : Q.card = 3)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAB : Disjoint A B) (hQA : Disjoint Q A) (hQB : Disjoint Q B)
    (huniv : Q ∪ A ∪ B = Finset.univ) (hnoBA : ∀ b ∈ B, ∀ a ∈ A, ¬ H.adj b a) :
    (∀ q ∈ Q, ∀ a ∈ A, H.adj q a) ∧
    (∀ a ∈ A, ∀ b ∈ B, H.adj a b → ∀ q ∈ Q, ¬ H.adj b q) ∧
    (∀ a ∈ A, ¬ OnTriangle H a) := by
  have hcut := minCEK4_three_cut_is_triangle_inCycle hCE hQ3 hAne hBne hAB hQA hQB huniv hnoBA
  have hAacyc : AcyclicOn H A := hcut.2.1
  -- Step 1: Zero arcs `A → Q`.
  have hnoAQ : ∀ a ∈ A, ∀ q ∈ Q, ¬ H.adj a q := by
    by_contra hex
    push Not at hex
    obtain ⟨a, haA, ⟨q₀, hq₀Q, haq₀⟩, ha_early⟩ :=
      exists_earliest_on_acyclic hAacyc (P := fun x => ∃ q ∈ Q, H.adj x q) hex
    obtain ⟨Ca, hCa_ind, hCa_in⟩ := minCEK4_inCycle hCE a
    have hCa_QA : ∀ u ∈ Ca, u ∈ Q ∨ u ∈ A := by
      intro u hu
      have huall : u ∈ Q ∪ A ∪ B := huniv ▸ Finset.mem_univ u
      simp only [Finset.mem_union] at huall
      rcases huall with (huQ | huA) | huB
      · exact Or.inl huQ
      · exact Or.inr huA
      · exact False.elim (hnoBA u huB a haA (hCa_in u hu))
    have hexQ : ∃ q ∈ Ca, q ∈ Q := by
      by_contra hnoQ; push Not at hnoQ
      exact acyclicOn_iff_no_dirCycle_in.mp hAacyc Ca hCa_ind.1 fun u hu =>
        (hCa_QA u hu).resolve_left (hnoQ u hu)
    have hCa_Q : ∀ u ∈ Ca, u ∈ Q := by
      intro u hu
      by_contra hu_notQ
      obtain ⟨q₁, hq₁c, hq₁Q⟩ := hexQ
      obtain ⟨x, hxc, y, hyc, hxy, hx_notQ, hyQ⟩ :=
        dicycle_exists_arc_crossing hCa_ind.1 (P := fun v => v ∉ Q) hu hu_notQ hq₁c
          (not_not.mpr hq₁Q)
      have hxA : x ∈ A := (hCa_QA x hxc).resolve_left hx_notQ
      exact ha_early x hxA (hCa_in x hxc) ⟨y, not_not.mp hyQ, hxy⟩
    have hsubQ : Ca.toFinset ⊆ Q := fun u hu => hCa_Q u (List.mem_toFinset.mp hu)
    have hlen3 := oriented_dicycle_length_ge_three hCE.oriented hCa_ind.1
    have heqQ : Ca.toFinset = Q := Finset.eq_of_subset_of_card_le hsubQ
      (by rw [List.toFinset_card_of_nodup hCa_ind.1.choose_spec.1, hQ3]; exact hlen3)
    have hq₀_in : q₀ ∈ Ca := List.mem_toFinset.mp (heqQ.symm ▸ hq₀Q)
    exact hCE.oriented a q₀ haq₀ (hCa_in q₀ hq₀_in)
  -- Step 2: `Q → A` completely (every `C_a` lies inside `Q`, hence equals `Q`).
  have hQA_all : ∀ q ∈ Q, ∀ a ∈ A, H.adj q a := by
    intro q hqQ a haA
    obtain ⟨Ca, hCa_ind, hCa_in⟩ := minCEK4_inCycle hCE a
    have hCa_QA : ∀ u ∈ Ca, u ∈ Q ∨ u ∈ A := by
      intro u hu
      have huall : u ∈ Q ∪ A ∪ B := huniv ▸ Finset.mem_univ u
      simp only [Finset.mem_union] at huall
      rcases huall with (huQ | huA) | huB
      · exact Or.inl huQ
      · exact Or.inr huA
      · exact False.elim (hnoBA u huB a haA (hCa_in u hu))
    have hexQ : ∃ q₁ ∈ Ca, q₁ ∈ Q := by
      by_contra hnoQ; push Not at hnoQ
      exact acyclicOn_iff_no_dirCycle_in.mp hAacyc Ca hCa_ind.1 fun u hu =>
        (hCa_QA u hu).resolve_left (hnoQ u hu)
    have hCa_Q : ∀ u ∈ Ca, u ∈ Q := by
      intro u hu
      by_contra hu_notQ
      obtain ⟨q₁, hq₁c, hq₁Q⟩ := hexQ
      obtain ⟨x, hxc, y, hyc, hxy, hx_notQ, hyQ⟩ :=
        dicycle_exists_arc_crossing hCa_ind.1 (P := fun v => v ∉ Q) hu hu_notQ hq₁c
          (not_not.mpr hq₁Q)
      exact hnoAQ x ((hCa_QA x hxc).resolve_left hx_notQ) y (not_not.mp hyQ) hxy
    have hsubQ : Ca.toFinset ⊆ Q := fun u hu => hCa_Q u (List.mem_toFinset.mp hu)
    have hlen3 := oriented_dicycle_length_ge_three hCE.oriented hCa_ind.1
    have heqQ : Ca.toFinset = Q := Finset.eq_of_subset_of_card_le hsubQ
      (by rw [List.toFinset_card_of_nodup hCa_ind.1.choose_spec.1, hQ3]; exact hlen3)
    exact hCa_in q (List.mem_toFinset.mp (heqQ.symm ▸ hqQ))
  -- Step 3: Every `b ∈ B` receiving from `A` misses `Q` completely.
  have hB_miss_Q : ∀ a ∈ A, ∀ b ∈ B, H.adj a b → ∀ q ∈ Q, ¬ H.adj b q := by
    intro a haA b hbB hab q hqQ hbq
    have htri : IsDirTriangle H a b q := isDirTriangle_of_adj hab hbq (hQA_all q hqQ a haA)
    have hU5 := minCEK4_univPreds_triangle_ge_five hCE htri
    have hsubQ : univPreds H {a, b, q} ⊆ Q := by
      intro z hz
      have hza : H.adj z a := (mem_univPreds_iff.mp hz) a (by simp)
      have hzq : H.adj z q := (mem_univPreds_iff.mp hz) q (by simp)
      have hzall : z ∈ Q ∪ A ∪ B := huniv ▸ Finset.mem_univ z
      simp only [Finset.mem_union] at hzall
      rcases hzall with (hzQ | hzA) | hzB
      · exact hzQ
      · exact False.elim (hnoAQ z hzA q hqQ hzq)
      · exact False.elim (hnoBA z hzB a haA hza)
    have hle := Finset.card_le_card hsubQ
    omega
  -- Step 4: `A ∩ Y = ∅`.
  have hA_noTri : ∀ a ∈ A, ¬ OnTriangle H a := by
    intro a haA ⟨x, y, hax, hxy, hya⟩
    have hxall : x ∈ Q ∪ A ∪ B := huniv ▸ Finset.mem_univ x
    have hyall : y ∈ Q ∪ A ∪ B := huniv ▸ Finset.mem_univ y
    simp only [Finset.mem_union] at hxall hyall
    rcases hxall with (hxQ | hxA) | hxB
    · exact hnoAQ a haA x hxQ hax
    · rcases hyall with (hyQ | hyA) | hyB
      · exact hnoAQ x hxA y hyQ hxy
      · exact acyclicOn_iff_no_dirCycle_in.mp hAacyc [a, x, y]
          (isDirTriangle_of_adj hax hxy hya).isDirCycle fun v hv => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl <;> assumption
      · exact hnoBA y hyB a haA hya
    · rcases hyall with (hyQ | hyA) | hyB
      · exact hB_miss_Q a haA x hxB hax y hyQ hxy
      · exact hnoBA x hxB y hyA hxy
      · exact hnoBA y hyB a haA hya
  exact ⟨hQA_all, hB_miss_Q, hA_noTri⟩

/-- **Round 7 Theorem 3(b) (Target-Side `K_{4,4}` Exclusion — Even Off `Y`):**
In any `MinCEK4 N H`, whenever `U, V : Finset (Fin N)` satisfy `|U| = |V| = 4` and `U → V`
completely (with NO hypothesis `U ⊆ Y`), there exists a `3`-cut `H - Q = A ⊔ B` (`Q` a directed
triangle, no `B → A`) such that `V ⊆ B`, `(U ∩ A).Nonempty`, `Q → A` completely, `A ∩ Y = ∅`, and
`Q ∩ (V ∪ O_H(V)) = ∅` (i.e. `Disjoint Q V` and zero arcs `V → Q`). -/
theorem minCEK4_target_side_no_K44 {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {U V : Finset (Fin N)} (hU4 : U.card = 4) (hV4 : V.card = 4)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, H.adj u v) :
    ∃ Q A B : Finset (Fin N),
      Q.card = 3 ∧
      (∃ t₁ t₂ t₃ : Fin N, IsDirTriangle H t₁ t₂ t₃ ∧ Q = {t₁, t₂, t₃}) ∧
      A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ Disjoint Q A ∧ Disjoint Q B ∧ Q ∪ A ∪ B = Finset.univ ∧
      (∀ b ∈ B, ∀ a ∈ A, ¬ H.adj b a) ∧
      V ⊆ B ∧ (U ∩ A).Nonempty ∧
      (∀ q ∈ Q, ∀ a ∈ A, H.adj q a) ∧
      (∀ a ∈ A, ¬ OnTriangle H a) ∧
      (∀ v ∈ V, ∀ q ∈ Q, ¬ H.adj v q) := by
  -- Build the unit-vertex Menger auxiliary digraph `D'` with `s → V` and `U → t`.
  let s : Fin N ⊕ Bool := Sum.inr false
  let t : Fin N ⊕ Bool := Sum.inr true
  let D' : Digraph (Fin N ⊕ Bool) :=
    { adj := fun x y =>
        match x, y with
        | Sum.inl a, Sum.inl b => H.adj a b
        | Sum.inr false, Sum.inl v => v ∈ V
        | Sum.inl u, Sum.inr true => u ∈ U
        | _, _ => False
      loopless := fun x => by
        cases x with
        | inl a => exact H.loopless a
        | inr b => cases b <;> exact id }
  have hst : s ≠ t := fun h => by dsimp only [s, t] at h; cases h
  have hnadj : ¬ D'.adj s t := id
  -- `D'` cannot have `4` internally vertex-disjoint `s → t` paths, else `H` has `4` disjoint cycles.
  have hnot_sep4 : ¬ (∀ X : Finset (Fin N ⊕ Bool), IsSTVertexSep D' s t X → 4 ≤ X.card) := by
    intro hsep
    obtain ⟨P, hP_paths, hP_disj⟩ := (directed_menger_vertex D' hst hnadj 4).mpr hsep
    have hex_cyc : ∀ i : Fin 4, ∃ c : List (Fin N), IsDirCycle H c ∧ ∀ v ∈ c, Sum.inl v ∈ P i := by
      intro i
      obtain ⟨hne, hnd, hwalk, hhead, hlast⟩ := hP_paths i
      have hlen3 : 3 ≤ (P i).length := by
        cases hp : P i with
        | nil => exact (hne hp).elim
        | cons a r =>
          have ha : a = s := by simpa [hp] using hhead
          cases r with
          | nil =>
            have : a = t := by simpa [hp] using hlast
            exact (hst (ha.symm.trans this)).elim
          | cons b r' =>
            cases r' with
            | nil =>
              have hb : b = t := by simpa [hp] using hlast
              rw [hp] at hwalk
              exact (hnadj (ha ▸ hb ▸ hwalk.1)).elim
            | cons _ _ => simp
      let m : List (Fin N ⊕ Bool) := (P i).tail.dropLast
      have hm_len : m.length = (P i).length - 2 := by
        simp only [m, List.length_dropLast, List.length_tail]; omega
      have hm_ne : m ≠ [] := by intro h; rw [h] at hm_len; simp at hm_len; omega
      have hm_sub : ∀ z ∈ m, z ∈ P i ∧ z ≠ s ∧ z ≠ t := by
        intro z hz
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
        have hget : m[j]'hj = (P i)[j + 1]'(by omega) := by
          simp only [m, List.getElem_dropLast, List.getElem_tail]
        rw [hget]
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        refine ⟨List.getElem_mem _, fun heq => ?_, fun heq => ?_⟩
        · rw [← hhead, List.head_eq_getElem_zero hne] at heq
          have hfin := hinj (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨0, by omega⟩) heq
          simp at hfin
        · rw [← hlast, List.getLast_eq_getElem hne] at heq
          have hfin := hinj (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨(P i).length - 1, by omega⟩) heq
          simp only [Fin.mk.injEq] at hfin; omega
      let unwrap : ∀ z : Fin N ⊕ Bool, (z ∈ P i ∧ z ≠ s ∧ z ≠ t) → Fin N := fun z hz =>
        match z, hz with
        | Sum.inl v, _ => v
        | Sum.inr false, h => (h.2.1 rfl).elim
        | Sum.inr true, h => (h.2.2 rfl).elim
      let q : List (Fin N) := m.pmap unwrap hm_sub
      have hq_map : q.map Sum.inl = m := by
        have haux : ∀ (l : List (Fin N ⊕ Bool)) (hl : ∀ z ∈ l, z ∈ P i ∧ z ≠ s ∧ z ≠ t),
            (l.pmap unwrap hl).map Sum.inl = l := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons z zs ih =>
            intro hl
            cases z with
            | inl v => exact congrArg (Sum.inl v :: ·) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
            | inr b =>
              cases b
              · exact ((hl (Sum.inr false) List.mem_cons_self).2.1 rfl).elim
              · exact ((hl (Sum.inr true) List.mem_cons_self).2.2 rfl).elim
        exact haux m hm_sub
      have hq_ne : q ≠ [] := by intro h; rw [h, List.map_nil] at hq_map; exact hm_ne hq_map.symm
      have hq_len : q.length = m.length := by rw [← List.length_map (f := Sum.inl), hq_map]
      have hm_nd : m.Nodup := (hnd.sublist (List.tail_sublist _)).sublist (List.dropLast_sublist _)
      have hq_nd : q.Nodup := List.Nodup.of_map Sum.inl (hq_map.symm ▸ hm_nd)
      have hq_get : ∀ (j : ℕ) (hj : j < q.length),
          (Sum.inl (q[j]'hj) : Fin N ⊕ Bool) = (P i)[j + 1]'(by omega) := fun j hj => by
        have h1 : (Sum.inl (q[j]'hj) : Fin N ⊕ Bool) =
            (q.map (Sum.inl : Fin N → Fin N ⊕ Bool))[j]'(by rw [List.length_map]; exact hj) := by
          rw [List.getElem_map]
        have h2_aux : ∀ (l : List (Fin N ⊕ Bool)) (heq : l = m) (hl : j < l.length),
            l[j]'hl = m[j]'(heq ▸ hl) := by rintro _ rfl _; rfl
        have h2 : (q.map (Sum.inl : Fin N → Fin N ⊕ Bool))[j]'(by rw [List.length_map]; exact hj) =
            m[j]'(by omega) := h2_aux _ hq_map (by rw [List.length_map]; exact hj)
        exact h1.trans (h2.trans (by simp only [m, List.getElem_dropLast, List.getElem_tail]))
      have hq_walk : IsDirWalk H q := by
        have hstep : ∀ (l : List (Fin N)),
            (∀ (j : ℕ) (hj : j + 1 < l.length), H.adj (l[j]'(by omega)) (l[j + 1]'hj)) →
            IsDirWalk H l := by
          intro l; induction l with
          | nil => intro _; trivial
          | cons a r ih =>
            cases r with
            | nil => intro _; trivial
            | cons b r' => intro hs; exact ⟨hs 0 (by simp), ih fun j hj => hs (j + 1) (by simpa using hj)⟩
        refine hstep q fun j hj => ?_
        have hstep' := isDirWalk_adj_getElem hwalk (j + 1) (by omega)
        rw [← hq_get j (by omega), ← hq_get (j + 1) hj] at hstep'
        exact hstep'
      have hq_head_V : q.head hq_ne ∈ V := by
        have h01 := isDirWalk_adj_getElem hwalk 0 (by omega)
        have h0 : (P i)[0]'(by omega) = s := by rw [← List.head_eq_getElem_zero hne, hhead]
        have h1 : (P i)[1]'(by omega) = Sum.inl (q.head hq_ne) := by
          rw [List.head_eq_getElem_zero hq_ne]; exact (hq_get 0 (by omega)).symm
        rw [h0, h1] at h01; exact h01
      have hq_last_U : q.getLast hq_ne ∈ U := by
        have hlast_step := isDirWalk_adj_getElem hwalk ((P i).length - 2) (by omega)
        have hl1 : (P i)[(P i).length - 2]'(by omega) = Sum.inl (q.getLast hq_ne) := by
          rw [List.getLast_eq_getElem hq_ne]
          have hidx : q.length - 1 + 1 = (P i).length - 2 := by omega
          simpa [hidx] using (hq_get (q.length - 1) (by omega)).symm
        have hl2 : (P i)[(P i).length - 2 + 1]'(by omega) = t := by
          rw [← hlast, List.getLast_eq_getElem hne]; congr 1; omega
        rw [hl1, hl2] at hlast_step; exact hlast_step
      refine ⟨q, ⟨hq_ne, hq_nd, hq_walk, hUV _ hq_last_U _ hq_head_V⟩, fun v hv => ?_⟩
      exact (hm_sub (Sum.inl v) (hq_map ▸ List.mem_map.mpr ⟨v, hv, rfl⟩)).1
    choose C hC_cyc hC_in using hex_cyc
    refine hCE.no_four_cycles ⟨C, hC_cyc, fun i j hij v hvi hvj => ?_⟩
    rcases hP_disj i j hij (Sum.inl v) (hC_in i v hvi) (hC_in j v hvj) with h | h
    · dsimp only [s] at h; cases h
    · dsimp only [t] at h; cases h
  push Not at hnot_sep4
  obtain ⟨X, ⟨hsX, htX, hXsep⟩, hXlt⟩ := hnot_sep4
  -- Project `X` onto `Q ⊆ Fin N` (`|Q| ≤ 3`) and split `Qᶜ` into reachable shore `B` and `A = Qᶜ \ B`.
  let Q : Finset (Fin N) := Finset.univ.filter fun v : Fin N => Sum.inl v ∈ X
  have hQle : Q.card ≤ 3 := by
    have hsub : Q.image Sum.inl ⊆ X := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective Q (Sum.inl_injective (β := Bool))] at hle
    omega
  have hno_reach : ∀ v ∈ V, ∀ hv : v ∈ Qᶜ, ∀ u ∈ U, ∀ hu : u ∈ Qᶜ,
      ¬ (H.induce Qᶜ).Reaches ⟨v, hv⟩ ⟨u, hu⟩ := by
    intro v hvV hvC u huU huC hreach
    obtain ⟨q, hqne, hqnd, hqwalk, hqhead, hqlast⟩ := reaches_iff_exists_dirPath.mp hreach
    let m : List (Fin N ⊕ Bool) := q.map fun x => Sum.inl x.1
    have hm_ne : m ≠ [] := by intro h; exact hqne (List.map_eq_nil_iff.mp h)
    have hm_nd : m.Nodup := hqnd.map (fun a b h => Subtype.ext (Sum.inl.inj h))
    have hm_walk : IsDirWalk D' m := by
      have hlift : ∀ l : List {x : Fin N // x ∈ Qᶜ},
          IsDirWalk (H.induce Qᶜ) l → IsDirWalk D' (l.map fun x => Sum.inl x.1) := by
        intro l; induction l with
        | nil => intro _; trivial
        | cons a r ih =>
          cases r with
          | nil => intro _; trivial
          | cons b r' => intro hw; exact ⟨hw.1, ih hw.2⟩
      exact hlift q hqwalk
    have hm_head : m.head hm_ne = Sum.inl v := by rw [List.head_map, hqhead]
    have hm_last : m.getLast hm_ne = Sum.inl u := by rw [List.getLast_map, hqlast]
    let p : List (Fin N ⊕ Bool) := s :: (m ++ [t])
    have hs_not_m : s ∉ m := fun h => by
      rcases List.mem_map.mp h with ⟨_, _, heq⟩; dsimp only [s] at heq; cases heq
    have ht_not_m : t ∉ m := fun h => by
      rcases List.mem_map.mp h with ⟨_, _, heq⟩; dsimp only [t] at heq; cases heq
    have hp_nd : p.Nodup := by
      rw [List.nodup_cons]
      refine ⟨by simp [hs_not_m, hst], ?_⟩
      rw [List.nodup_append]
      exact ⟨hm_nd, List.nodup_singleton t, fun x hxm y hyt heq =>
        ht_not_m ((List.mem_singleton.mp hyt) ▸ heq ▸ hxm)⟩
    have hp_walk : IsDirWalk D' p := by
      have hmt : IsDirWalk D' (m ++ [t]) :=
        isDirWalk_append_arc hm_ne (List.cons_ne_nil t []) hm_walk trivial
          (by rw [hm_last, List.head_cons]; exact huU)
      cases hm_eq : m with
      | nil => exact (hm_ne hm_eq).elim
      | cons m0 mt =>
        have hm0 : m0 = Sum.inl v := by simpa [hm_eq] using hm_head
        dsimp only [p]; rw [hm_eq, List.cons_append]
        exact ⟨hm0 ▸ hvV, by rwa [hm_eq, List.cons_append] at hmt⟩
    obtain ⟨z, hzp, hzX⟩ := hXsep p ⟨List.cons_ne_nil _ _, hp_nd, hp_walk, rfl, by simp [p]⟩
    simp only [p, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hzp
    rcases hzp with rfl | hzm | rfl
    · exact hsX hzX
    · rcases List.mem_map.mp hzm with ⟨x, _, rfl⟩
      exact (Finset.mem_compl.mp x.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzX⟩)
    · exact htX hzX
  let B : Finset (Fin N) := Finset.univ.filter fun x : Fin N =>
    ∃ hx : x ∈ Qᶜ, ∃ v ∈ V, ∃ hv : v ∈ Qᶜ, (H.induce Qᶜ).Reaches ⟨v, hv⟩ ⟨x, hx⟩
  let A : Finset (Fin N) := Qᶜ \ B
  have hB_sub_Qc : B ⊆ Qᶜ := fun x hx => (Finset.mem_filter.mp hx).2.choose
  have hV_sdiff_sub_B : V \ Q ⊆ B := by
    intro v hv
    have hvV := (Finset.mem_sdiff.mp hv).1
    have hvC : v ∈ Qᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvC, v, hvV, hvC, Relation.ReflTransGen.refl⟩
  have hU_sdiff_sub_A : U \ Q ⊆ A := by
    intro u hu
    have huU := (Finset.mem_sdiff.mp hu).1
    have huC : u ∈ Qᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp hu).2
    refine Finset.mem_sdiff.mpr ⟨huC, fun huB => ?_⟩
    obtain ⟨hx, v, hvV, hvC, hreach⟩ := (Finset.mem_filter.mp huB).2
    exact hno_reach v hvV hvC u huU hx hreach
  have hVQ_ne : (V \ Q).Nonempty := by
    rw [← Finset.card_pos]
    have hle := Finset.card_le_card (show V ⊆ (V \ Q) ∪ Q from fun x hx => by
      by_cases hxQ : x ∈ Q <;> simp [hx, hxQ])
    have hu := hle.trans (Finset.card_union_le _ _)
    omega
  have hUQ_ne : (U \ Q).Nonempty := by
    rw [← Finset.card_pos]
    have hle := Finset.card_le_card (show U ⊆ (U \ Q) ∪ Q from fun x hx => by
      by_cases hxQ : x ∈ Q <;> simp [hx, hxQ])
    have hu := hle.trans (Finset.card_union_le _ _)
    omega
  have hBne : B.Nonempty := hVQ_ne.mono hV_sdiff_sub_B
  have hUA_ne : (U ∩ A).Nonempty := by
    obtain ⟨u, hu⟩ := hUQ_ne
    exact ⟨u, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hU_sdiff_sub_A hu⟩⟩
  have hAne : A.Nonempty := hUQ_ne.mono hU_sdiff_sub_A
  have hAB : Disjoint A B := Finset.sdiff_disjoint
  have hQA : Disjoint Q A := Finset.disjoint_left.mpr fun x hxQ hxA =>
    Finset.mem_compl.mp (Finset.mem_sdiff.mp hxA).1 hxQ
  have hQB : Disjoint Q B := Finset.disjoint_left.mpr fun x hxQ hxB =>
    Finset.mem_compl.mp (hB_sub_Qc hxB) hxQ
  have huniv : Q ∪ A ∪ B = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, Finset.mem_sdiff, Finset.mem_compl]
    tauto
  have hnoBA : ∀ b ∈ B, ∀ a ∈ A, ¬ H.adj b a := by
    intro b hbB a haA hba
    obtain ⟨hbC, v, hvV, hvC, hreach⟩ := (Finset.mem_filter.mp hbB).2
    have haC : a ∈ Qᶜ := (Finset.mem_sdiff.mp haA).1
    have hreach' : (H.induce Qᶜ).Reaches ⟨v, hvC⟩ ⟨a, haC⟩ :=
      hreach.tail (show (H.induce Qᶜ).adj ⟨b, hbC⟩ ⟨a, haC⟩ from hba)
    exact (Finset.mem_sdiff.mp haA).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, haC, v, hvV, hvC, hreach'⟩)
  -- `3`-strong-connectivity forces `Q.card = 3`.
  have hQ3 : Q.card = 3 := by
    by_contra hne3
    have hlt3 : Q.card < 3 := by omega
    obtain ⟨b, hbB, a, haA, hba⟩ :=
      ((isKStrong_iff_no_small_cut H 3).mp (minCEK4_three_strong hCE)).2
        Q A B hlt3 hAne hBne hAB hQA hQB huniv
    exact hnoBA b hbB a haA hba
  have htri := (minCEK4_three_cut_is_triangle_inCycle hCE hQ3 hAne hBne hAB hQA hQB huniv hnoBA).1
  obtain ⟨hQA_all, hB_miss_Q, hA_noTri⟩ :=
    minCEK4_three_cut_complete_and_disjoint_Y hCE hQ3 hAne hBne hAB hQA hQB huniv hnoBA
  -- Pick `u₀ ∈ U ∩ A`: `Q → u₀ → V` forces `Disjoint V Q` by orientation, so `V ⊆ B` and `V ⊬ Q`.
  obtain ⟨u₀, hu₀⟩ := hUA_ne
  obtain ⟨hu₀U, hu₀A⟩ := Finset.mem_inter.mp hu₀
  have hV_sub_B : V ⊆ B := by
    intro v hvV
    refine hV_sdiff_sub_B (Finset.mem_sdiff.mpr ⟨hvV, fun hvQ => ?_⟩)
    exact hCE.oriented u₀ v (hUV u₀ hu₀U v hvV) (hQA_all v hvQ u₀ hu₀A)
  have hV_miss_Q : ∀ v ∈ V, ∀ q ∈ Q, ¬ H.adj v q := fun v hvV q hqQ =>
    hB_miss_Q u₀ hu₀A v (hV_sub_B hvV) (hUV u₀ hu₀U v hvV) q hqQ
  exact ⟨Q, A, B, hQ3, htri, hAne, hBne, hAB, hQA, hQB, huniv, hnoBA,
    hV_sub_B, ⟨u₀, hu₀⟩, hQA_all, hA_noTri, hV_miss_Q⟩

/-- **Round 6 Theorem 7 (Part 2 — Forbidden `K_{4,4}` on `Y`):**
In any `MinCEK4 N H`, no four distinct vertices lying on directed triangles (`OnTriangle H`) share
four common out-neighbors. -/
theorem minCEK4_no_K44_on_Y {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {U V : Finset (Fin N)} (hUY : ∀ u ∈ U, OnTriangle H u)
    (hU4 : 4 ≤ U.card) (hV4 : 4 ≤ V.card)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, H.adj u v) : False := by
  obtain ⟨U', hU'sub, hU'4⟩ := Finset.exists_subset_card_eq hU4
  obtain ⟨V', hV'sub, hV'4⟩ := Finset.exists_subset_card_eq hV4
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨u, hu⟩, _, hA_noTri, _⟩ :=
    minCEK4_target_side_no_K44 hCE hU'4 hV'4 fun u hu v hv => hUV u (hU'sub hu) v (hV'sub hv)
  exact hA_noTri u (Finset.mem_inter.mp hu).2 (hUY u (hU'sub (Finset.mem_inter.mp hu).1))

/-- **Round 6 Theorem 7 (Part 3 — Intersecting-Triangles Fourth-Target Cap):**
If `ν_Δ(H) = 1` (every two directed triangles intersect), then for any directed triangle
`T = {a, b, c}` and any `w ∉ T`, at most `3` universal predecessors of `T` send an arc to `w`. -/
theorem minCEK4_nuTriOne_univPreds_no_four_fourth_target {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H)
    (hnu1 : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin N, IsDirTriangle H a₁ b₁ c₁ → IsDirTriangle H a₂ b₂ c₂ →
      ¬ Disjoint ({a₁, b₁, c₁} : Finset (Fin N)) {a₂, b₂, c₂})
    {a b c w : Fin N} (ht : IsDirTriangle H a b c) (hwT : w ∉ ({a, b, c} : Finset (Fin N))) :
    ((univPreds H {a, b, c}).filter fun u => H.adj u w).card ≤ 3 := by
  by_contra hgt
  have hge4 : 4 ≤ ((univPreds H {a, b, c}).filter fun u => H.adj u w).card := by omega
  obtain ⟨U, hUsub, hU4⟩ := Finset.exists_subset_card_eq hge4
  let V : Finset (Fin N) := insert w {a, b, c}
  have hV4 : V.card = 4 := by rw [Finset.card_insert_of_notMem hwT, tri_card ht]
  have hUV : ∀ u ∈ U, ∀ v ∈ V, H.adj u v := by
    intro u hu v hv
    have huF := Finset.mem_filter.mp (hUsub hu)
    rcases Finset.mem_insert.mp hv with rfl | hvT
    · exact huF.2
    · exact (mem_univPreds_iff.mp huF.1) v hvT
  obtain ⟨Q, _, B, _, ⟨t₁, t₂, t₃, htQ, hQeq⟩, _, _, _, _, hQB, _, _, hVB, _, _, _, _⟩ :=
    minCEK4_target_side_no_K44 hCE hU4 hV4 hUV
  refine hnu1 a b c t₁ t₂ t₃ ht htQ ?_
  rw [← hQeq]
  exact (Finset.disjoint_of_subset_right
    ((Finset.subset_insert w {a, b, c}).trans hVB) hQB).symm

/-- **Round 7 Theorem 3(a) (Double-Dominator `Y`-Membership & Cap-3):**
For any two vertex-disjoint directed triangles `T₁, T₂` in a `MinCEK4 N H`,
every double dominator `z ∈ U(T₁) ∩ U(T₂)` lies on a directed triangle (`OnTriangle H z`),
and consequently `|U(T₁) ∩ U(T₂)| ≤ 3`. -/
theorem minCEK4_double_dominator_in_Y_and_card_le_three {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H) {a₁ b₁ c₁ a₂ b₂ c₂ : Fin N}
    (ht₁ : IsDirTriangle H a₁ b₁ c₁) (ht₂ : IsDirTriangle H a₂ b₂ c₂)
    (hdisj : Disjoint ({a₁, b₁, c₁} : Finset (Fin N)) {a₂, b₂, c₂}) :
    (∀ z ∈ univPreds H {a₁, b₁, c₁} ∩ univPreds H {a₂, b₂, c₂}, OnTriangle H z) ∧
    (univPreds H {a₁, b₁, c₁} ∩ univPreds H {a₂, b₂, c₂}).card ≤ 3 := by
  have hY : ∀ z ∈ univPreds H {a₁, b₁, c₁} ∩ univPreds H {a₂, b₂, c₂}, OnTriangle H z := by
    intro z hz
    by_contra hnoTri
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
    obtain ⟨Cz, hCz_ind, hCz_in⟩ := minCEK4_inCycle hCE z
    obtain ⟨C', hC'_cyc, hC'_prop⟩ :=
      external_predecessor_cycle_of_induced hCE.oriented hCE.arc_dominated hCz_ind
    refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
      ht₁.isDirCycle ht₂.isDirCycle hCz_ind.1 hC'_cyc
      (fun v h1 h2 => Finset.disjoint_left.mp hdisj (by simpa using h1) (by simpa using h2))
      (fun v h1 hCz => hCE.oriented z v ((mem_univPreds_iff.mp hz1) v (by simpa using h1)) (hCz_in v hCz))
      (fun v h1 hC' => by
        obtain ⟨_, p, hpCz, hvp⟩ := hC'_prop v hC'
        exact hnoTri ⟨v, p, (mem_univPreds_iff.mp hz1) v (by simpa using h1), hvp, hCz_in p hpCz⟩)
      (fun v h2 hCz => hCE.oriented z v ((mem_univPreds_iff.mp hz2) v (by simpa using h2)) (hCz_in v hCz))
      (fun v h2 hC' => by
        obtain ⟨_, p, hpCz, hvp⟩ := hC'_prop v hC'
        exact hnoTri ⟨v, p, (mem_univPreds_iff.mp hz2) v (by simpa using h2), hvp, hCz_in p hpCz⟩)
      (fun v hCz hC' => (hC'_prop v hC').1 hCz))
  refine ⟨hY, ?_⟩
  by_contra hgt
  have hge4 : 4 ≤ (univPreds H {a₁, b₁, c₁} ∩ univPreds H {a₂, b₂, c₂}).card := by omega
  let V : Finset (Fin N) := insert a₂ {a₁, b₁, c₁}
  have ha₂_not1 : a₂ ∉ ({a₁, b₁, c₁} : Finset (Fin N)) :=
    Finset.disjoint_right.mp hdisj (by simp)
  have hV4 : 4 ≤ V.card := by rw [Finset.card_insert_of_notMem ha₂_not1, tri_card ht₁]
  refine minCEK4_no_K44_on_Y hCE hY hge4 hV4 fun u hu v hv => ?_
  obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
  rcases Finset.mem_insert.mp hv with rfl | hv1
  · exact (mem_univPreds_iff.mp hu2) v (by simp)
  · exact (mem_univPreds_iff.mp hu1) v hv1

end ThreeCutAndK44OnY

/-! ## Section 2: Cross-Dominating Disjoint Pair & Acyclic Double Dominators (Round 6 Theorem 8) -/

section DisjointPairs

/-- **Round 6 Theorem 8 (Part 1 — Cross-Dominating Disjoint Triangle Pair):**
From any two vertex-disjoint directed triangles `(a₁, a₂, a₃)` and `(b₁, b₂, b₃)` in a `MinCEK4`,
there exists a pair of vertex-disjoint directed triangles `(x₁, x₂, x₃)` and `(y₁, y₂, y₃)` such
that `x₁` dominates all of `{y₁, y₂, y₃}`. -/
theorem minCEK4_exists_crossDom_disjoint_triangles {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H) {a₁ a₂ a₃ b₁ b₂ b₃ : Fin N}
    (htA : IsDirTriangle H a₁ a₂ a₃) (htB : IsDirTriangle H b₁ b₂ b₃)
    (hdisj : Disjoint ({a₁, a₂, a₃} : Finset (Fin N)) {b₁, b₂, b₃}) :
    ∃ x₁ x₂ x₃ y₁ y₂ y₃ : Fin N,
      IsDirTriangle H x₁ x₂ x₃ ∧ IsDirTriangle H y₁ y₂ y₃ ∧
      Disjoint ({x₁, x₂, x₃} : Finset (Fin N)) {y₁, y₂, y₃} ∧
      x₁ ∈ univPreds H {y₁, y₂, y₃} := by
  let TA : Finset (Fin N) := {a₁, a₂, a₃}
  let TB : Finset (Fin N) := {b₁, b₂, b₃}
  have hAB_list : ∀ v : Fin N, v ∈ ([a₁, a₂, a₃] : List (Fin N)) → v ∉ [b₁, b₂, b₃] :=
    fun v h1 h2 => Finset.disjoint_left.mp hdisj (by simpa [TA] using h1) (by simpa [TB] using h2)
  have hset_eq : ([a₁, a₂, a₃] : List (Fin N)).toFinset ∪ ([b₁, b₂, b₃] : List (Fin N)).toFinset =
      TA ∪ TB := by ext v; simp [TA, TB]
  have hPcard : (TA ∪ TB).card = 6 := by
    rw [Finset.card_union_of_disjoint hdisj, tri_card htA, tri_card htB]
  have hWne : (Finset.univ \ (([a₁, a₂, a₃] : List (Fin N)).toFinset ∪
      ([b₁, b₂, b₃] : List (Fin N)).toFinset)).Nonempty := by
    rw [hset_eq, ← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hPcard]
    have := hCE.card_ge_fifteen; omega
  obtain ⟨z, hz_notP, hcase⟩ :=
    minCEK4_two_cycle_inCycle_test hCE htA.isDirCycle htB.isDirCycle hAB_list hWne
  rw [hset_eq] at hz_notP hcase
  have hz_notA : z ∉ TA := fun h => hz_notP (Finset.mem_union_left _ h)
  have hz_notB : z ∉ TB := fun h => hz_notP (Finset.mem_union_right _ h)
  rcases hcase with h6 | ⟨h5, p, hpP, hpz⟩
  · -- Case 1: `z` hits all `6` vertices of `TA ∪ TB`.
    have heq : (TA ∪ TB).filter (fun q => H.adj z q) = TA ∪ TB :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hPcard]; exact h6)
    have hz_all : ∀ q ∈ TA ∪ TB, H.adj z q := fun q hq =>
      (Finset.mem_filter.mp (heq.symm ▸ hq)).2
    obtain ⟨Cz, hCz_ind, hCz_in⟩ := minCEK4_inCycle hCE z
    have hCz_disjP : ∀ v ∈ Cz, v ∉ TA ∪ TB := fun v hv hvP =>
      hCE.oriented z v (hz_all v hvP) (hCz_in v hv)
    -- Some vertex of `TA ∪ TB` must send an arc into `Cz`, else `(TA, TB, Cz, E(Cz))` gives `4`.
    have hex_arc : ∃ u ∈ TA ∪ TB, ∃ q ∈ Cz, H.adj u q := by
      by_contra hno; push Not at hno
      obtain ⟨C', hC'_cyc, hC'_prop⟩ :=
        external_predecessor_cycle_of_induced hCE.oriented hCE.arc_dominated hCz_ind
      refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
        htA.isDirCycle htB.isDirCycle hCz_ind.1 hC'_cyc hAB_list
        (fun v hvA hvCz => hCz_disjP v hvCz (Finset.mem_union_left _ (by simpa [TA] using hvA)))
        (fun v hvA hvC' => by
          obtain ⟨_, q, hqCz, hvq⟩ := hC'_prop v hvC'
          exact hno v (Finset.mem_union_left _ (by simpa [TA] using hvA)) q hqCz hvq)
        (fun v hvB hvCz => hCz_disjP v hvCz (Finset.mem_union_right _ (by simpa [TB] using hvB)))
        (fun v hvB hvC' => by
          obtain ⟨_, q, hqCz, hvq⟩ := hC'_prop v hvC'
          exact hno v (Finset.mem_union_right _ (by simpa [TB] using hvB)) q hqCz hvq)
        (fun v hvCz hvC' => (hC'_prop v hvC').1 hvCz))
    obtain ⟨u, huP, q, hqCz, huq⟩ := hex_arc
    have htri_zuq : IsDirTriangle H z u q := isDirTriangle_of_adj (hz_all u huP) huq (hCz_in q hqCz)
    rcases Finset.mem_union.mp huP with huA | huB
    · refine ⟨z, u, q, b₁, b₂, b₃, htri_zuq, htB, ?_,
        mem_univPreds_iff.mpr fun v hv => hz_all v (Finset.mem_union_right _ hv)⟩
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
      rcases hv1 with rfl | rfl | rfl
      · exact hz_notB hv2
      · exact Finset.disjoint_left.mp hdisj huA hv2
      · exact hCz_disjP v hqCz (Finset.mem_union_right _ hv2)
    · refine ⟨z, u, q, a₁, a₂, a₃, htri_zuq, htA, ?_,
        mem_univPreds_iff.mpr fun v hv => hz_all v (Finset.mem_union_left _ hv)⟩
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
      rcases hv1 with rfl | rfl | rfl
      · exact hz_notA hv2
      · exact Finset.disjoint_right.mp hdisj huB hv2
      · exact hCz_disjP v hqCz (Finset.mem_union_left _ hv2)
  · -- Case 2: `z` hits `5` vertices of `TA ∪ TB` and receives from `p ∈ TA ∪ TB`, so `z` hits
    -- every vertex of `(TA ∪ TB).erase p`.
    have hsub_er : (TA ∪ TB).filter (fun q => H.adj z q) ⊆ (TA ∪ TB).erase p := fun q hq =>
      Finset.mem_erase.mpr ⟨fun hqp => hCE.oriented p z hpz (hqp ▸ (Finset.mem_filter.mp hq).2),
        (Finset.mem_filter.mp hq).1⟩
    have heq_er : (TA ∪ TB).filter (fun q => H.adj z q) = (TA ∪ TB).erase p :=
      Finset.eq_of_subset_of_card_le hsub_er
        (by rw [Finset.card_erase_of_mem hpP, hPcard, h5])
    have hz_hit : ∀ q ∈ TA ∪ TB, q ≠ p → H.adj z q := fun q hq hne =>
      (Finset.mem_filter.mp (heq_er.symm ▸ Finset.mem_erase.mpr ⟨hne, hq⟩)).2
    rcases Finset.mem_union.mp hpP with hpA | hpB
    · -- `p ∈ TA`: `z` dominates all of `TB`, and `(z, p⁻, p)` is a triangle disjoint from `TB`.
      have hdomB : z ∈ univPreds H TB := mem_univPreds_iff.mpr fun v hv =>
        hz_hit v (Finset.mem_union_right _ hv) fun hvp =>
          Finset.disjoint_left.mp hdisj hpA (hvp ▸ hv)
      have hex_pred : ∃ pm ∈ TA, pm ≠ p ∧ H.adj pm p := by
        simp only [TA, Finset.mem_insert, Finset.mem_singleton] at hpA
        rcases hpA with rfl | rfl | rfl
        · exact ⟨a₃, by simp [TA], htA.2.2.1, htA.2.2.2.2.2⟩
        · exact ⟨a₁, by simp [TA], htA.1, htA.2.2.2.1⟩
        · exact ⟨a₂, by simp [TA], htA.2.1, htA.2.2.2.2.1⟩
      obtain ⟨pm, hpmA, hpm_ne, hpmp⟩ := hex_pred
      have hzpm : H.adj z pm := hz_hit pm (Finset.mem_union_left _ hpmA) hpm_ne
      refine ⟨z, pm, p, b₁, b₂, b₃, isDirTriangle_of_adj hzpm hpmp hpz, htB, ?_, hdomB⟩
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
      rcases hv1 with rfl | rfl | rfl
      · exact hz_notB hv2
      · exact Finset.disjoint_left.mp hdisj hpmA hv2
      · exact Finset.disjoint_left.mp hdisj hpA hv2
    · -- `p ∈ TB`: symmetric! `z` dominates all of `TA`, and `(z, p⁻, p)` is disjoint from `TA`.
      have hdomA : z ∈ univPreds H TA := mem_univPreds_iff.mpr fun v hv =>
        hz_hit v (Finset.mem_union_left _ hv) fun hvp =>
          Finset.disjoint_left.mp hdisj hv (hvp ▸ hpB)
      have hex_pred : ∃ pm ∈ TB, pm ≠ p ∧ H.adj pm p := by
        simp only [TB, Finset.mem_insert, Finset.mem_singleton] at hpB
        rcases hpB with rfl | rfl | rfl
        · exact ⟨b₃, by simp [TB], htB.2.2.1, htB.2.2.2.2.2⟩
        · exact ⟨b₁, by simp [TB], htB.1, htB.2.2.2.1⟩
        · exact ⟨b₂, by simp [TB], htB.2.1, htB.2.2.2.2.1⟩
      obtain ⟨pm, hpmB, hpm_ne, hpmp⟩ := hex_pred
      have hzpm : H.adj z pm := hz_hit pm (Finset.mem_union_right _ hpmB) hpm_ne
      refine ⟨z, pm, p, a₁, a₂, a₃, isDirTriangle_of_adj hzpm hpmp hpz, htA, ?_, hdomA⟩
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
      rcases hv1 with rfl | rfl | rfl
      · exact hz_notA hv2
      · exact Finset.disjoint_right.mp hdisj hpmB hv2
      · exact Finset.disjoint_right.mp hdisj hpB hv2

/-- **Round 6 Theorem 8 (Part 2 — Double Dominators Are Acyclic):**
For any two vertex-disjoint directed triangles `A, B` in a `MinCEK4 N H`,
`univPreds H A ∩ univPreds H B` induces an acyclic subdigraph of `H`. -/
theorem minCEK4_double_dominators_acyclic {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {a₁ a₂ a₃ b₁ b₂ b₃ : Fin N}
    (htA : IsDirTriangle H a₁ a₂ a₃) (htB : IsDirTriangle H b₁ b₂ b₃)
    (hdisj : Disjoint ({a₁, a₂, a₃} : Finset (Fin N)) {b₁, b₂, b₃}) :
    AcyclicOn H (univPreds H {a₁, a₂, a₃} ∩ univPreds H {b₁, b₂, b₃}) := by
  rw [acyclicOn_iff_no_dirCycle_in]
  intro c₀ hc₀ hc₀_sub
  obtain ⟨K, hK_ind, hK_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc₀
  have hK_U : ∀ z ∈ K, z ∈ univPreds H {a₁, a₂, a₃} ∧ z ∈ univPreds H {b₁, b₂, b₃} :=
    fun z hz => Finset.mem_inter.mp (hc₀_sub z (hK_sub z hz))
  obtain ⟨C', hC'_cyc, hC'_prop⟩ :=
    external_predecessor_cycle_of_induced hCE.oriented hCE.arc_dominated hK_ind
  refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
    htA.isDirCycle htB.isDirCycle hK_ind.1 hC'_cyc
    (fun v h1 h2 => Finset.disjoint_left.mp hdisj (by simpa using h1) (by simpa using h2))
    (fun v h1 hK => Finset.disjoint_left.mp (disjoint_univPreds_self H {a₁, a₂, a₃})
      (hK_U v hK).1 (by simpa using h1))
    (fun v h1 hC' => by
      obtain ⟨_, z, hzK, hvz⟩ := hC'_prop v hC'
      exact hCE.oriented z v ((mem_univPreds_iff.mp (hK_U z hzK).1) v (by simpa using h1)) hvz)
    (fun v h2 hK => Finset.disjoint_left.mp (disjoint_univPreds_self H {b₁, b₂, b₃})
      (hK_U v hK).2 (by simpa using h2))
    (fun v h2 hC' => by
      obtain ⟨_, z, hzK, hvz⟩ := hC'_prop v hC'
      exact hCE.oriented z v ((mem_univPreds_iff.mp (hK_U z hzK).2) v (by simpa using h2)) hvz)
    (fun v hK hC' => (hC'_prop v hC').1 hK))

end DisjointPairs

/-! ## Section 3: Three-Triangle Exchange Setup, Terminal SCC Invariants, Round 7 Lemma 1, & Round 6 Theorem 9 -/

section ExchangeFoundations

private lemma fin3_add_one_add_one (j : Fin 3) : (j + 1 : Fin 3) + 1 = j + 2 := by
  fin_cases j <;> decide

private lemma fin3_add_two_add_one (j : Fin 3) : (j + 2 : Fin 3) + 1 = j := by
  fin_cases j <;> decide

private lemma fin3_sub_one_add_one (j : Fin 3) : (j - 1 : Fin 3) + 1 = j := by
  fin_cases j <;> decide

private lemma fin3_sub_one_add_two (j : Fin 3) : (j - 1 : Fin 3) + 2 = j + 1 := by
  fin_cases j <;> decide

private lemma fin3_add_one_ne (j : Fin 3) : (j + 1 : Fin 3) ≠ j := by
  fin_cases j <;> decide

private lemma fin3_add_two_ne (j : Fin 3) : (j + 2 : Fin 3) ≠ j := by
  fin_cases j <;> decide

private lemma fin3_add_two_ne_add_one (j : Fin 3) : (j + 2 : Fin 3) ≠ j + 1 := by
  fin_cases j <;> decide

private lemma fin3_add_one_add_two (j : Fin 3) : (j + 1 : Fin 3) + 2 = j := by
  fin_cases j <;> decide

private lemma fin3_third_eq {a b c x : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) : x = c := by
  apply Fin.ext
  have := a.isLt; have := b.isLt; have := c.isLt; have := x.isLt
  have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have h3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have h4 : x.val ≠ a.val := fun h => hxa (Fin.ext h)
  have h5 : x.val ≠ b.val := fun h => hxb (Fin.ext h)
  omega

private lemma fin3_eq_add_one_or_add_two {j b : Fin 3} (h : b ≠ j) :
    b = j + 1 ∨ b = j + 2 := by
  fin_cases j <;> fin_cases b <;> simp_all

private lemma fin3_eq_or_add_one_of_ne_add_two {j b : Fin 3} (h : b ≠ j + 2) :
    b = j ∨ b = j + 1 := by
  fin_cases j <;> fin_cases b <;> simp_all

private lemma fin3_eq_add_two_of_ne {j b : Fin 3} (h0 : b ≠ j) (h1 : b ≠ j + 1) :
    b = j + 2 := by
  fin_cases j <;> fin_cases b <;> simp_all

private lemma fin3_mem_three (x k : Fin 3) : x = k - 1 ∨ x = k ∨ x = k + 1 := by
  fin_cases x <;> fin_cases k <;> decide

/-- Exact bipartite arc double-counting between two finite vertex subsets `A, B`. -/
private lemma sum_inDeg_eq_sum_outDeg_on {V : Type*} [DecidableEq V]
    (D : Digraph V) (A B : Finset V) :
    ∑ b ∈ B, (A.filter fun a => D.adj a b).card =
    ∑ a ∈ A, (B.filter fun b => D.adj a b).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

/-- Mixed-cycle shortcut on two vertex-disjoint directed cycles `K₁, K₂`:
given arcs `a → y` (`a ∈ K₁, y ∈ K₂`) and `b → x` (`b ∈ K₂, x ∈ K₁`), constructs a simple
directed cycle `C ⊆ K₁ ∪ K₂` omitting the cyclic successor `a⁺` of `a` whenever `x ≠ a⁺` and
omitting the cyclic successor `b⁺` of `b` whenever `y ≠ b⁺`. -/
private lemma mixed_cycle_shortcut {V : Type*} {D : Digraph V} {K₁ K₂ : List V}
    (hK₁ : IsDirCycle D K₁) (hK₂ : IsDirCycle D K₂)
    (hdisj : ∀ v : V, v ∈ K₁ → v ∉ K₂)
    {ia ix : ℕ} (hia : ia < K₁.length) (hix : ix < K₁.length)
    {ib iy : ℕ} (hib : ib < K₂.length) (hiy : iy < K₂.length)
    (hay : D.adj (K₁[ia]'hia) (K₂[iy]'hiy))
    (hbx : D.adj (K₂[ib]'hib) (K₁[ix]'hix)) :
    let hpos₁ : 0 < K₁.length := by omega
    let hpos₂ : 0 < K₂.length := by omega
    ∃ C : List V,
      IsDirCycle D C ∧
      (∀ v ∈ C, v ∈ K₁ ∨ v ∈ K₂) ∧
      (ix ≠ (ia + 1) % K₁.length → K₁[(ia + 1) % K₁.length]'(Nat.mod_lt _ hpos₁) ∉ C) ∧
      (iy ≠ (ib + 1) % K₂.length → K₂[(ib + 1) % K₂.length]'(Nat.mod_lt _ hpos₂) ∉ C) ∧
      (∀ v ∈ K₁, v ∈ C ↔ v ∈ cycleSegIdx K₁ hpos₁ ix ((ia + K₁.length - ix) % K₁.length)) := by
  have hpos₁ : 0 < K₁.length := by omega
  have hpos₂ : 0 < K₂.length := by omega
  obtain ⟨hp₁, _, _, hsub₁, hmiss₁⟩ := cycleSegIdx_spec hK₁ hix hia
  obtain ⟨hp₂, _, _, hsub₂, hmiss₂⟩ := cycleSegIdx_spec hK₂ hiy hib
  let seg₁ := cycleSegIdx K₁ hpos₁ ix ((ia + K₁.length - ix) % K₁.length)
  let seg₂ := cycleSegIdx K₂ hpos₂ iy ((ib + K₂.length - iy) % K₂.length)
  have hdisj_seg : ∀ v : V, v ∈ seg₂ → v ∉ seg₁ := fun v hv2 hv1 =>
    hdisj v (hsub₁ v hv1) (hsub₂ v hv2)
  have hC : IsDirCycle D (seg₂ ++ seg₁) :=
    isDirCycle_append_paths hp₂ hp₁ hbx hay hdisj_seg
  refine ⟨seg₂ ++ seg₁, hC, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with h2 | h1
    · exact Or.inr (hsub₂ v h2)
    · exact Or.inl (hsub₁ v h1)
  · intro hne hmem
    rcases List.mem_append.mp hmem with h2 | h1
    · exact hdisj _ (List.getElem_mem _) (hsub₂ _ h2)
    · exact (hmiss₁.mpr hne) h1
  · intro hne hmem
    rcases List.mem_append.mp hmem with h2 | h1
    · exact (hmiss₂.mpr hne) h2
    · exact hdisj _ (hsub₁ _ h1) (List.getElem_mem _)
  · intro v hvK₁
    simp only [List.mem_append]
    exact ⟨fun h => h.resolve_left fun h2 => hdisj v hvK₁ (hsub₂ v h2), Or.inr⟩

/-- A labeled triple of cyclically ordered triples of vertices in `Fin N`. -/
abbrev LabTriTriple (N : ℕ) := Fin 3 → Fin 3 → Fin N

/-- Vertex set of triangle `i` in a labeled triple `s`. -/
def triVerts {N : ℕ} (s : LabTriTriple N) (i : Fin 3) : Finset (Fin N) :=
  Finset.univ.image fun j : Fin 3 => s i j

/-- Union of all `9` vertices of a labeled triple `s`. -/
def tripleVerts {N : ℕ} (s : LabTriTriple N) : Finset (Fin N) :=
  Finset.univ.image fun p : Fin 3 × Fin 3 => s p.1 p.2

/-- Replace position `(i, j)` of `s` by `v`. -/
def replacePos {N : ℕ} (s : LabTriTriple N) (i j : Fin 3) (v : Fin N) : LabTriTriple N :=
  fun i' j' => if i' = i ∧ j' = j then v else s i' j'

/-- `s` is a valid labeled triple of three pairwise vertex-disjoint directed triangles in `H`. -/
def IsLabDisjTriple {N : ℕ} (H : Digraph (Fin N)) (s : LabTriTriple N) : Prop :=
  Function.Injective (fun p : Fin 3 × Fin 3 => s p.1 p.2) ∧
  ∀ i j : Fin 3, H.adj (s i j) (s i (j + 1))

/-- Number of out-neighbors of `v` inside triangle `i` of `s`. -/
noncomputable def triHitCount {N : ℕ} (H : Digraph (Fin N)) (s : LabTriTriple N)
    (v : Fin N) (i : Fin 3) : ℕ :=
  ((triVerts s i).filter fun x => H.adj v x).card

/-- `v` is a complementary sink of `H - tripleVerts s` with hit-profile `(3, 2, 2)`. -/
def IsSink322 {N : ℕ} (H : Digraph (Fin N)) (s : LabTriTriple N) (v : Fin N) : Prop :=
  v ∉ tripleVerts s ∧
  (∀ u : Fin N, u ∉ tripleVerts s → ¬ H.adj v u) ∧
  ∃ i₀ : Fin 3, triHitCount H s v i₀ = 3 ∧ ∀ i : Fin 3, i ≠ i₀ → triHitCount H s v i = 2

/-- `v` is a complementary sink of `H - tripleVerts s` with hit-profile `(3, 3, 1)`. -/
def IsSink331 {N : ℕ} (H : Digraph (Fin N)) (s : LabTriTriple N) (v : Fin N) : Prop :=
  v ∉ tripleVerts s ∧
  (∀ u : Fin N, u ∉ tripleVerts s → ¬ H.adj v u) ∧
  ∃ i₀ : Fin 3, triHitCount H s v i₀ = 1 ∧ ∀ i : Fin 3, i ≠ i₀ → triHitCount H s v i = 3

/-- Allowed `(3, 2, 2)` sink-exchange move: for a `(3, 2, 2)` sink `v` of `H - tripleVerts s`
receiving from root `s i j`, replace `s i (j + 1)` by `v`. -/
def Swap322 {N : ℕ} (H : Digraph (Fin N)) (s s' : LabTriTriple N) : Prop :=
  IsLabDisjTriple H s ∧
  ∃ (v : Fin N) (i j : Fin 3),
    IsSink322 H s v ∧ H.adj (s i j) v ∧ s' = replacePos s i (j + 1) v

lemma mem_triVerts_iff {N : ℕ} {s : LabTriTriple N} {i : Fin 3} {x : Fin N} :
    x ∈ triVerts s i ↔ ∃ j : Fin 3, s i j = x := by
  simp [triVerts]

lemma mem_tripleVerts_iff {N : ℕ} {s : LabTriTriple N} {x : Fin N} :
    x ∈ tripleVerts s ↔ ∃ i j : Fin 3, s i j = x := by
  simp [tripleVerts]

lemma triVerts_eq_triple {N : ℕ} (s : LabTriTriple N) (i j : Fin 3) :
    triVerts s i = {s i j, s i (j + 1), s i (j + 2)} := by
  ext x
  simp only [mem_triVerts_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases j <;> fin_cases k <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨j, rfl⟩
    · exact ⟨j + 1, rfl⟩
    · exact ⟨j + 2, rfl⟩

lemma isLabDisjTriple_tri_isDirTriangle {N : ℕ} {H : Digraph (Fin N)} {s : LabTriTriple N}
    (hs : IsLabDisjTriple H s) (i j : Fin 3) :
    IsDirTriangle H (s i j) (s i (j + 1)) (s i (j + 2)) :=
  isDirTriangle_of_adj (hs.2 i j) (by simpa [fin3_add_one_add_one j] using hs.2 i (j + 1))
    (by simpa [fin3_add_two_add_one j] using hs.2 i (j + 2))

lemma isLabDisjTriple_triVerts_card {N : ℕ} {H : Digraph (Fin N)} {s : LabTriTriple N}
    (hs : IsLabDisjTriple H s) (i : Fin 3) : (triVerts s i).card = 3 := by
  rw [triVerts, Finset.card_image_of_injective _ fun j₁ j₂ h =>
    (Prod.mk.inj (hs.1 h)).2, Finset.card_univ, Fintype.card_fin]

lemma isLabDisjTriple_tripleVerts_card {N : ℕ} {H : Digraph (Fin N)} {s : LabTriTriple N}
    (hs : IsLabDisjTriple H s) : (tripleVerts s).card = 9 := by
  rw [tripleVerts, Finset.card_image_of_injective _ hs.1, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin]

lemma isLabDisjTriple_triVerts_disjoint {N : ℕ} {H : Digraph (Fin N)} {s : LabTriTriple N}
    (hs : IsLabDisjTriple H s) {i₁ i₂ : Fin 3} (hne : i₁ ≠ i₂) :
    Disjoint (triVerts s i₁) (triVerts s i₂) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rcases mem_triVerts_iff.mp h1 with ⟨j₁, rfl⟩
  rcases mem_triVerts_iff.mp h2 with ⟨j₂, heq⟩
  exact hne (Prod.mk.inj (hs.1 heq.symm)).1

lemma tripleVerts_eq_biUnion {N : ℕ} (s : LabTriTriple N) :
    tripleVerts s = Finset.univ.biUnion (triVerts s) := by
  ext x; simp [mem_tripleVerts_iff, mem_triVerts_iff]

lemma isLabDisjTriple_complement_nonempty_and_acyclic {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H) {s : LabTriTriple N} (hs : IsLabDisjTriple H s) :
    (Finset.univ \ tripleVerts s).Nonempty ∧ AcyclicOn H (Finset.univ \ tripleVerts s) := by
  refine ⟨?_, ?_⟩
  · rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, isLabDisjTriple_tripleVerts_card hs]
    have := hCE.card_ge_fifteen; omega
  · rw [acyclicOn_iff_no_dirCycle_in]
    intro c hc hcR
    refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
      (isLabDisjTriple_tri_isDirTriangle hs 0 0).isDirCycle
      (isLabDisjTriple_tri_isDirTriangle hs 1 0).isDirCycle
      (isLabDisjTriple_tri_isDirTriangle hs 2 0).isDirCycle hc
      (fun v h0 h1 => Finset.disjoint_left.mp (isLabDisjTriple_triVerts_disjoint hs (i₁ := 0) (i₂ := 1) (by decide))
        (by rw [triVerts_eq_triple s 0 0]; simpa using h0)
        (by rw [triVerts_eq_triple s 1 0]; simpa using h1))
      (fun v h0 h2 => Finset.disjoint_left.mp (isLabDisjTriple_triVerts_disjoint hs (i₁ := 0) (i₂ := 2) (by decide))
        (by rw [triVerts_eq_triple s 0 0]; simpa using h0)
        (by rw [triVerts_eq_triple s 2 0]; simpa using h2))
      (fun v h0 hcv => (Finset.mem_sdiff.mp (hcR v hcv)).2 (by
        rw [tripleVerts_eq_biUnion]; refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ?_⟩
        rw [triVerts_eq_triple s 0 0]; simpa using h0))
      (fun v h1 h2 => Finset.disjoint_left.mp (isLabDisjTriple_triVerts_disjoint hs (i₁ := 1) (i₂ := 2) (by decide))
        (by rw [triVerts_eq_triple s 1 0]; simpa using h1)
        (by rw [triVerts_eq_triple s 2 0]; simpa using h2))
      (fun v h1 hcv => (Finset.mem_sdiff.mp (hcR v hcv)).2 (by
        rw [tripleVerts_eq_biUnion]; refine Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, ?_⟩
        rw [triVerts_eq_triple s 1 0]; simpa using h1))
      (fun v h2 hcv => (Finset.mem_sdiff.mp (hcR v hcv)).2 (by
        rw [tripleVerts_eq_biUnion]; refine Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ _, ?_⟩
        rw [triVerts_eq_triple s 2 0]; simpa using h2)))

lemma sink_is_322_or_331 {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {s : LabTriTriple N} (hs : IsLabDisjTriple H s) {v : Fin N}
    (hv_not : v ∉ tripleVerts s) (hsink : ∀ u : Fin N, u ∉ tripleVerts s → ¬ H.adj v u) :
    IsSink322 H s v ∨ IsSink331 H s v := by
  have hout_sub : outNeighbors H v ⊆ tripleVerts s := fun u hu => by
    by_contra hu_not; exact hsink u hu_not (mem_outNeighbors_iff.mp hu)
  have hfilt_eq : (tripleVerts s).filter (fun x => H.adj v x) = outNeighbors H v := by
    ext x; simp only [Finset.mem_filter, mem_outNeighbors_iff, and_iff_right_iff_imp]
    intro hvx; exact hout_sub (mem_outNeighbors_iff.mpr hvx)
  have hsum7 : ∑ i : Fin 3, triHitCount H s v i = 7 := by
    have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ (Finset.univ : Finset (Fin 3)),
        i ≠ j → Disjoint ((triVerts s i).filter fun x => H.adj v x)
          ((triVerts s j).filter fun x => H.adj v x) := fun i _ j _ hij =>
      (isLabDisjTriple_triVerts_disjoint hs hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [show (∑ i : Fin 3, triHitCount H s v i) =
        (Finset.univ.biUnion fun i : Fin 3 => (triVerts s i).filter fun x => H.adj v x).card from
      (Finset.card_biUnion hdisj).symm]
    have hbi : (Finset.univ.biUnion fun i : Fin 3 => (triVerts s i).filter fun x => H.adj v x) =
        (tripleVerts s).filter fun x => H.adj v x := by
      ext x; simp [tripleVerts_eq_biUnion]
    rw [hbi, hfilt_eq, card_outNeighbors, hCE.out_regular_seven v]
  have hle3 : ∀ i : Fin 3, triHitCount H s v i ≤ 3 := fun i =>
    (Finset.card_filter_le _ _).trans (isLabDisjTriple_triVerts_card hs i).le
  rw [Fin.sum_univ_three] at hsum7
  have h0 := hle3 0; have h1 := hle3 1; have h2 := hle3 2
  by_cases h322 : (triHitCount H s v 0 = 3 ∧ triHitCount H s v 1 = 2 ∧ triHitCount H s v 2 = 2) ∨
      (triHitCount H s v 1 = 3 ∧ triHitCount H s v 0 = 2 ∧ triHitCount H s v 2 = 2) ∨
      (triHitCount H s v 2 = 3 ∧ triHitCount H s v 0 = 2 ∧ triHitCount H s v 1 = 2)
  · left; refine ⟨hv_not, hsink, ?_⟩
    rcases h322 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact ⟨0, a, fun i hi => by fin_cases i <;> simp_all⟩
    · exact ⟨1, a, fun i hi => by fin_cases i <;> simp_all⟩
    · exact ⟨2, a, fun i hi => by fin_cases i <;> simp_all⟩
  · right; refine ⟨hv_not, hsink, ?_⟩
    have h331 : (triHitCount H s v 0 = 1 ∧ triHitCount H s v 1 = 3 ∧ triHitCount H s v 2 = 3) ∨
        (triHitCount H s v 1 = 1 ∧ triHitCount H s v 0 = 3 ∧ triHitCount H s v 2 = 3) ∨
        (triHitCount H s v 2 = 1 ∧ triHitCount H s v 0 = 3 ∧ triHitCount H s v 1 = 3) := by omega
    rcases h331 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact ⟨0, a, fun i hi => by fin_cases i <;> simp_all⟩
    · exact ⟨1, a, fun i hi => by fin_cases i <;> simp_all⟩
    · exact ⟨2, a, fun i hi => by fin_cases i <;> simp_all⟩

/-- Exact miss characterization of a `(3, 2, 2)` sink receiving from `s i j`: `v` misses `s i j`
and exactly one other vertex `s i' j'` in a different triangle `i' ≠ i`, and hits all `7` other
vertices of `tripleVerts s`. -/
lemma isSink322_miss_spec {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {s : LabTriTriple N} (hs : IsLabDisjTriple H s) {v : Fin N}
    (hv : IsSink322 H s v) {i j : Fin 3} (hij : H.adj (s i j) v) :
    ∃ i' j' : Fin 3, i' ≠ i ∧ ¬ H.adj v (s i' j') ∧
      ∀ a b : Fin 3, (a, b) ≠ (i, j) → (a, b) ≠ (i', j') → H.adj v (s a b) := by
  obtain ⟨_, _, i₀, hi₀3, hi₀2⟩ := hv
  have hnot_ij : ¬ H.adj v (s i j) := hCE.oriented (s i j) v hij
  have hi_ne : i ≠ i₀ := by
    intro heq; subst heq
    have heqT : (triVerts s i).filter (fun x => H.adj v x) = triVerts s i :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [isLabDisjTriple_triVerts_card hs i]; exact hi₀3.ge)
    exact hnot_ij (Finset.mem_filter.mp (heqT.symm ▸ mem_triVerts_iff.mpr ⟨j, rfl⟩)).2
  -- Pick the unique third triangle index `i' ∉ {i₀, i}`.
  have hex_i' : ∃ i' : Fin 3, i' ≠ i₀ ∧ i' ≠ i := by
    fin_cases i₀ <;> fin_cases i <;> simp_all <;> decide
  obtain ⟨i', hi'_ne0, hi'_nei⟩ := hex_i'
  have hi'2 : triHitCount H s v i' = 2 := hi₀2 i' hi'_ne0
  have hex_j' : ∃ j' : Fin 3, ¬ H.adj v (s i' j') := by
    by_contra hall; push Not at hall
    have heqT : (triVerts s i').filter (fun x => H.adj v x) = triVerts s i' := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx; rcases mem_triVerts_iff.mp hx with ⟨b, rfl⟩; exact hall b
    have hc : triHitCount H s v i' = 3 := by
      unfold triHitCount; rw [heqT, isLabDisjTriple_triVerts_card hs i']
    omega
  obtain ⟨j', hj'_miss⟩ := hex_j'
  refine ⟨i', j', hi'_nei, hj'_miss, fun a b hab1 hab2 => ?_⟩
  by_cases ha0 : a = i₀
  · subst ha0
    have heqT : (triVerts s a).filter (fun x => H.adj v x) = triVerts s a :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [isLabDisjTriple_triVerts_card hs a]; exact hi₀3.ge)
    exact (Finset.mem_filter.mp (heqT.symm ▸ mem_triVerts_iff.mpr ⟨b, rfl⟩)).2
  · by_cases hai : a = i
    · subst hai
      have hbj : b ≠ j := fun h => hab1 (by rw [h])
      have hsub : (triVerts s a).filter (fun x => H.adj v x) ⊆ (triVerts s a).erase (s a j) :=
        fun x hx => Finset.mem_erase.mpr ⟨fun h => hnot_ij (h ▸ (Finset.mem_filter.mp hx).2),
          (Finset.mem_filter.mp hx).1⟩
      have heqE : (triVerts s a).filter (fun x => H.adj v x) = (triVerts s a).erase (s a j) :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_erase_of_mem (mem_triVerts_iff.mpr ⟨j, rfl⟩),
            isLabDisjTriple_triVerts_card hs a]; exact (hi₀2 a ha0).ge)
      have hne_v : s a b ≠ s a j := fun h => hbj (Prod.mk.inj (hs.1 h)).2
      exact (Finset.mem_filter.mp (heqE.symm ▸ Finset.mem_erase.mpr
        ⟨hne_v, mem_triVerts_iff.mpr ⟨b, rfl⟩⟩)).2
    · have hai' : a = i' := fin3_third_eq hi_ne.symm hi'_ne0.symm hi'_nei.symm ha0 hai
      subst hai'
      have hbj' : b ≠ j' := fun h => hab2 (by rw [h])
      have hsub : (triVerts s a).filter (fun x => H.adj v x) ⊆ (triVerts s a).erase (s a j') :=
        fun x hx => Finset.mem_erase.mpr ⟨fun h => hj'_miss (h ▸ (Finset.mem_filter.mp hx).2),
          (Finset.mem_filter.mp hx).1⟩
      have heqE : (triVerts s a).filter (fun x => H.adj v x) = (triVerts s a).erase (s a j') :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_erase_of_mem (mem_triVerts_iff.mpr ⟨j', rfl⟩),
            isLabDisjTriple_triVerts_card hs a]; exact hi'2.ge)
      have hne_v : s a b ≠ s a j' := fun h => hbj' (Prod.mk.inj (hs.1 h)).2
      exact (Finset.mem_filter.mp (heqE.symm ▸ Finset.mem_erase.mpr
        ⟨hne_v, mem_triVerts_iff.mpr ⟨b, rfl⟩⟩)).2

lemma swap322_preserves_valid {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {s s' : LabTriTriple N} (hsw : Swap322 H s s') : IsLabDisjTriple H s' := by
  obtain ⟨hs, v, i, j, hv322, hij, rfl⟩ := hsw
  obtain ⟨i', j', hi'_nei, _, hhit⟩ := isSink322_miss_spec hCE hs hv322 hij
  have hv_j2 : H.adj v (s i (j + 2)) := hhit i (j + 2)
    (fun h => by have := (Prod.mk.inj h).2; fin_cases j <;> simp at this)
    (fun h => hi'_nei (Prod.mk.inj h).1.symm)
  refine ⟨?_, ?_⟩
  · intro p₁ p₂ heq
    dsimp only [replacePos] at heq
    split_ifs at heq with h1 h2 h2
    · exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
    · exact False.elim (hv322.1 (heq ▸ mem_tripleVerts_iff.mpr ⟨p₂.1, p₂.2, rfl⟩))
    · exact False.elim (hv322.1 (heq.symm ▸ mem_tripleVerts_iff.mpr ⟨p₁.1, p₁.2, rfl⟩))
    · exact hs.1 heq
  · intro a b
    dsimp only [replacePos]
    by_cases ha : a = i
    · subst ha
      have h1 : b ≠ b + 1 := by fin_cases b <;> decide
      by_cases hb1 : b = j + 1
      · subst hb1
        have hb2 : (j + 1 : Fin 3) + 1 = j + 2 := fin3_add_one_add_one j
        have hne : (j + 2 : Fin 3) ≠ j + 1 := fin3_add_two_ne_add_one j
        simp only [true_and, ↓reduceIte, hb2, hne]
        exact hv_j2
      · by_cases hb2 : b + 1 = j + 1
        · have hbj : b = j := by fin_cases b <;> fin_cases j <;> simp_all
          subst hbj
          simp only [true_and, hb1, ↓reduceIte]
          exact hij
        · simp only [true_and, hb1, hb2, ↓reduceIte]
          exact hs.2 a b
    · simp only [ha, false_and, ↓reduceIte]
      exact hs.2 a b

lemma swap322_ne {N : ℕ} {H : Digraph (Fin N)} {s s' : LabTriTriple N}
    (hsw : Swap322 H s s') : s ≠ s' := by
  obtain ⟨_, v, i, j, hv322, _, rfl⟩ := hsw
  intro heq
  have h1 : s i (j + 1) = replacePos s i (j + 1) v i (j + 1) := by rw [← heq]
  simp only [replacePos, and_self, ↓reduceIte] at h1
  exact hv322.1 (h1 ▸ mem_tripleVerts_iff.mpr ⟨i, j + 1, rfl⟩)

lemma swap322_exists_of_sink322 {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {s : LabTriTriple N} (hs : IsLabDisjTriple H s) {v : Fin N} (hv : IsSink322 H s v) :
    ∃ s' : LabTriTriple N, Swap322 H s s' := by
  obtain ⟨Cv, hCv_ind, hCv_in⟩ := minCEK4_inCycle hCE v
  have hRacyc := (isLabDisjTriple_complement_nonempty_and_acyclic hCE hs).2
  have hex_root : ∃ x ∈ Cv, x ∈ tripleVerts s := by
    by_contra hno; push Not at hno
    exact acyclicOn_iff_no_dirCycle_in.mp hRacyc Cv hCv_ind.1 fun x hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hno x hx⟩
  obtain ⟨x, hxCv, hxT⟩ := hex_root
  rcases mem_tripleVerts_iff.mp hxT with ⟨i, j, rfl⟩
  exact ⟨replacePos s i (j + 1) v, hs, v, i, j, hv, hCv_in _ hxCv, rfl⟩

/-- A nontrivial terminal strongly connected component of the `(3, 2, 2)` exchange state graph. -/
structure IsTerminalExchangeSCC {N : ℕ} (H : Digraph (Fin N))
    (C : Finset (LabTriTriple N)) : Prop where
  hcard : 2 ≤ C.card
  hvalid : ∀ s ∈ C, IsLabDisjTriple H s
  hstrong : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (Swap322 H) s t
  hclosed : ∀ s ∈ C, ∀ s' : LabTriTriple N, Swap322 H s s' → s' ∈ C

/-- Occupant set of position `p = (i, j)` across all states of `C`. -/
def occSet {N : ℕ} (C : Finset (LabTriTriple N)) (p : Fin 3 × Fin 3) : Finset (Fin N) :=
  C.image fun s => s p.1 p.2

/-- Fixed positions of `C` (positions with a unique occupant). -/
def fixedPos {N : ℕ} (C : Finset (LabTriTriple N)) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter fun p => (occSet C p).card = 1

/-- Changing positions of `C` (positions with at least `2` distinct occupants). -/
def changePos {N : ℕ} (C : Finset (LabTriTriple N)) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter fun p => 2 ≤ (occSet C p).card

/-- Fixed vertex set `P` of `C`. -/
def fixedVerts {N : ℕ} (C : Finset (LabTriTriple N)) : Finset (Fin N) :=
  (fixedPos C).biUnion (occSet C)

/-- Changing vertex set `W` of `C`. -/
def changeVerts {N : ℕ} (C : Finset (LabTriTriple N)) : Finset (Fin N) :=
  (changePos C).biUnion (occSet C)

/-- Outside vertex set `S = V \ (P ∪ W)` of `C`. -/
def outsideVerts {N : ℕ} (C : Finset (LabTriTriple N)) : Finset (Fin N) :=
  Finset.univ \ (fixedVerts C ∪ changeVerts C)

lemma fixedPos_disjoint_changePos {N : ℕ} (C : Finset (LabTriTriple N)) :
    Disjoint (fixedPos C) (changePos C) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have c1 := (Finset.mem_filter.mp h1).2
  have c2 := (Finset.mem_filter.mp h2).2
  omega

lemma mem_outsideVerts_of_not_mem {N : ℕ} {C : Finset (LabTriTriple N)} {x : Fin N}
    (hP : x ∉ fixedVerts C) (hW : x ∉ changeVerts C) : x ∈ outsideVerts C :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hP, hW]⟩

namespace IsTerminalExchangeSCC

lemma nonempty {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExchangeSCC H C) : C.Nonempty :=
  Finset.card_pos.mp (by have := hC.hcard; omega)

lemma occSet_nonempty {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExchangeSCC H C) (p : Fin 3 × Fin 3) : (occSet C p).Nonempty :=
  hC.nonempty.image _

lemma mem_occSet_iff {N : ℕ} {C : Finset (LabTriTriple N)} {p : Fin 3 × Fin 3} {x : Fin N} :
    x ∈ occSet C p ↔ ∃ s ∈ C, s p.1 p.2 = x := by
  simp [occSet]

lemma fixedPos_or_changePos {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExchangeSCC H C) (p : Fin 3 × Fin 3) :
    p ∈ fixedPos C ∨ p ∈ changePos C := by
  have hpos : 1 ≤ (occSet C p).card := Finset.card_pos.mpr (hC.occSet_nonempty p)
  simp only [fixedPos, changePos, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

lemma fixedPos_card_add_changePos_card {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExchangeSCC H C) : (fixedPos C).card + (changePos C).card = 9 := by
  rw [← Finset.card_union_of_disjoint (fixedPos_disjoint_changePos C)]
  have heq : fixedPos C ∪ changePos C = Finset.univ := by
    ext p; simp [hC.fixedPos_or_changePos p]
  rw [heq, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

lemma mem_fixedPos_iff {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExchangeSCC H C) (p : Fin 3 × Fin 3) :
    p ∈ fixedPos C ↔ ∃ x : Fin N, ∀ s ∈ C, s p.1 p.2 = x := by
  simp only [fixedPos, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hc1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
    refine ⟨x, fun s hs => ?_⟩
    have hm : s p.1 p.2 ∈ ({x} : Finset (Fin N)) := hx ▸ mem_occSet_iff.mpr ⟨s, hs, rfl⟩
    exact Finset.mem_singleton.mp hm
  · rintro ⟨x, hx⟩
    have heq : occSet C p = {x} := by
      ext y; simp only [mem_occSet_iff, Finset.mem_singleton]
      exact ⟨fun ⟨s, hs, hsy⟩ => hsy.symm.trans (hx s hs), fun hy => by
        obtain ⟨s, hs⟩ := hC.nonempty; exact ⟨s, hs, (hx s hs).trans hy.symm⟩⟩
    rw [heq, Finset.card_singleton]

lemma changePos_nonempty {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExchangeSCC H C) : (changePos C).Nonempty := by
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp (show 1 < C.card by have := hC.hcard; omega)
  have hex : ∃ p : Fin 3 × Fin 3, s₁ p.1 p.2 ≠ s₂ p.1 p.2 := by
    by_contra hall; push Not at hall
    exact hne (funext fun i => funext fun j => hall (i, j))
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩⟩
  have hsub : ({s₁ p.1 p.2, s₂ p.1 p.2} : Finset (Fin N)) ⊆ occSet C p := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_occSet_iff.mpr ⟨s₁, hs₁, rfl⟩
    · exact mem_occSet_iff.mpr ⟨s₂, hs₂, rfl⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_pair hp] at hle

lemma changeVerts_nonempty {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExchangeSCC H C) : (changeVerts C).Nonempty := by
  obtain ⟨p, hp⟩ := hC.changePos_nonempty
  obtain ⟨w, hw⟩ := hC.occSet_nonempty p
  exact ⟨w, Finset.mem_biUnion.mpr ⟨p, hp, hw⟩⟩

lemma fixedVerts_disjoint_changeVerts {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExchangeSCC H C) : Disjoint (fixedVerts C) (changeVerts C) := by
  rw [Finset.disjoint_left]
  intro x hxP hxW
  rcases Finset.mem_biUnion.mp hxP with ⟨p, hpF, hxp⟩
  rcases Finset.mem_biUnion.mp hxW with ⟨q, hqC, hxq⟩
  obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff p).mp hpF
  rcases mem_occSet_iff.mp hxp with ⟨s₁, hs₁, h1⟩
  have hxy : x = y := h1.symm.trans (hy s₁ hs₁)
  rcases mem_occSet_iff.mp hxq with ⟨s₂, hs₂, h2⟩
  have hpq : p = q := (hC.hvalid s₂ hs₂).1 ((hy s₂ hs₂).trans (hxy.symm.trans h2.symm))
  exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hpF (hpq ▸ hqC)

lemma fixedVerts_card_eq_fixedPos_card {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExchangeSCC H C) : (fixedVerts C).card = (fixedPos C).card := by
  obtain ⟨s₀, hs₀⟩ := hC.nonempty
  have hpw : Set.PairwiseDisjoint (fixedPos C : Set (Fin 3 × Fin 3)) (occSet C) := by
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨y₁, hy₁⟩ := (hC.mem_fixedPos_iff p₁).mp hp₁
    obtain ⟨y₂, hy₂⟩ := (hC.mem_fixedPos_iff p₂).mp hp₂
    rcases mem_occSet_iff.mp hx1 with ⟨s₁, hs₁, h1⟩
    rcases mem_occSet_iff.mp hx2 with ⟨s₂, hs₂, h2⟩
    have hx_eq1 : s₀ p₁.1 p₁.2 = x := (hy₁ s₀ hs₀).trans ((hy₁ s₁ hs₁).symm.trans h1)
    have hx_eq2 : s₀ p₂.1 p₂.2 = x := (hy₂ s₀ hs₀).trans ((hy₂ s₂ hs₂).symm.trans h2)
    exact hne ((hC.hvalid s₀ hs₀).1 (hx_eq1.trans hx_eq2.symm))
  rw [fixedVerts, Finset.card_biUnion hpw]
  calc ∑ p ∈ fixedPos C, (occSet C p).card
      = ∑ _p ∈ fixedPos C, 1 := Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2
    _ = (fixedPos C).card := by simp

lemma fixedVerts_le_eight {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExchangeSCC H C) : (fixedVerts C).card ≤ 8 := by
  rw [hC.fixedVerts_card_eq_fixedPos_card]
  have h1 := hC.fixedPos_card_add_changePos_card
  have h2 : 1 ≤ (changePos C).card := Finset.card_pos.mpr hC.changePos_nonempty
  omega

lemma tripleVerts_between_P_PW {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExchangeSCC H C) {s : LabTriTriple N} (hs : s ∈ C) :
    fixedVerts C ⊆ tripleVerts s ∧ tripleVerts s ⊆ fixedVerts C ∪ changeVerts C := by
  constructor
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨p, hpF, hxp⟩
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff p).mp hpF
    rcases mem_occSet_iff.mp hxp with ⟨s₁, hs₁, h1⟩
    exact mem_tripleVerts_iff.mpr ⟨p.1, p.2, (hy s hs).trans ((hy s₁ hs₁).symm.trans h1)⟩
  · intro x hx
    rcases mem_tripleVerts_iff.mp hx with ⟨i, j, rfl⟩
    rcases hC.fixedPos_or_changePos (i, j) with hpF | hpC
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(i, j), hpF, mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i, j), hpC, mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩)

lemma tripleVerts_inter_W_card {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExchangeSCC H C) {s : LabTriTriple N} (hs : s ∈ C) :
    (tripleVerts s ∩ changeVerts C).card = 9 - (fixedVerts C).card := by
  obtain ⟨hPsub, hsubPW⟩ := hC.tripleVerts_between_P_PW hs
  have hunion : fixedVerts C ∪ (tripleVerts s ∩ changeVerts C) = tripleVerts s := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (hP | ⟨hT, _⟩); exact hPsub hP; exact hT
    · intro hT
      rcases Finset.mem_union.mp (hsubPW hT) with hP | hW
      · exact Or.inl hP
      · exact Or.inr ⟨hT, hW⟩
  have hdisj : Disjoint (fixedVerts C) (tripleVerts s ∩ changeVerts C) :=
    Finset.disjoint_of_subset_right Finset.inter_subset_right hC.fixedVerts_disjoint_changeVerts
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, isLabDisjTriple_tripleVerts_card (hC.hvalid s hs)] at hcard
  omega

lemma outsideVerts_acyclic {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C) :
    AcyclicOn H (outsideVerts C) := by
  obtain ⟨s, hs⟩ := hC.nonempty
  have hsub : outsideVerts C ⊆ Finset.univ \ tripleVerts s := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hT =>
      (Finset.mem_sdiff.mp hx).2 ((hC.tripleVerts_between_P_PW hs).2 hT)⟩
  exact acyclicOn_subset hsub (isLabDisjTriple_complement_nonempty_and_acyclic hCE (hC.hvalid s hs)).2

lemma mem_PW_onTriangle {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExchangeSCC H C) {x : Fin N} (hx : x ∈ fixedVerts C ∪ changeVerts C) :
    OnTriangle H x := by
  have hex : ∃ p : Fin 3 × Fin 3, x ∈ occSet C p := by
    rcases Finset.mem_union.mp hx with hP | hW
    · rcases Finset.mem_biUnion.mp hP with ⟨p, _, hxp⟩; exact ⟨p, hxp⟩
    · rcases Finset.mem_biUnion.mp hW with ⟨p, _, hxp⟩; exact ⟨p, hxp⟩
  obtain ⟨p, hxp⟩ := hex
  rcases mem_occSet_iff.mp hxp with ⟨s, hs, rfl⟩
  exact (onTriangle_of_isDirTriangle (isLabDisjTriple_tri_isDirTriangle (hC.hvalid s hs) p.1 p.2)).1

lemma changeVerts_onTriangle {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExchangeSCC H C) {w : Fin N} (hw : w ∈ changeVerts C) : OnTriangle H w :=
  hC.mem_PW_onTriangle (Finset.mem_union_right _ hw)

/-- Along any `Swap322` path inside `C`, a change in predicate `Q` produces a single `Swap322`
transition inside `C` witnessing the change. -/
private lemma exists_swap_crossing {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExchangeSCC H C) {Q : LabTriTriple N → Prop}
    {s₁ s₂ : LabTriTriple N} (hs₁ : s₁ ∈ C) (hs₂ : s₂ ∈ C)
    (hQ₁ : ¬ Q s₁) (hQ₂ : Q s₂) :
    ∃ s ∈ C, ∃ s' ∈ C, Swap322 H s s' ∧ ¬ Q s ∧ Q s' := by
  have hreach := hC.hstrong s₁ hs₁ s₂ hs₂
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hQ₁ hQ₂).elim
  | @head a b hab hbc ih =>
    have hbC : b ∈ C := hC.hclosed a hs₁ b hab
    by_cases hQb : Q b
    · exact ⟨a, hs₁, b, hbC, hab, hQ₁, hQb⟩
    · exact ih hbC hQb

/-- Every occupant `w` of a changing position `p` has an entry step `s → s'` in `C`. -/
lemma exists_entry_step {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {p : Fin 3 × Fin 3} (hp : p ∈ changePos C) {w : Fin N} (hw : w ∈ occSet C p) :
    ∃ s ∈ C, ∃ s' ∈ C,
      Swap322 H s s' ∧
      IsSink322 H s w ∧
      H.adj (s p.1 (p.2 - 1)) w ∧
      s' = replacePos s p.1 p.2 w ∧
      H.adj w (s p.1 p.2) ∧
      H.adj w (s p.1 (p.2 + 1)) := by
  rcases mem_occSet_iff.mp hw with ⟨s₂, hs₂, hs₂w⟩
  have hgt1 : 1 < (occSet C p).card := by have := (Finset.mem_filter.mp hp).2; omega
  obtain ⟨u, hu, huw⟩ := Finset.exists_mem_ne hgt1 w
  rcases mem_occSet_iff.mp hu with ⟨s₁, hs₁, hs₁u⟩
  obtain ⟨s, hs, s', hs', hsw, hne, heq⟩ :=
    hC.exists_swap_crossing (Q := fun st => st p.1 p.2 = w) hs₁ hs₂ (by rw [hs₁u]; exact huw) hs₂w
  obtain ⟨hvalid, v, i, j, hv322, hij, rfl⟩ := hsw
  have hpos_eq : p.1 = i ∧ p.2 = j + 1 := by
    by_contra hnp
    simp only [replacePos, hnp, ↓reduceIte] at heq
    exact hne heq
  rcases hpos_eq with ⟨hp1, hp2⟩
  have hv_eq : v = w := by simpa [replacePos, hp1, hp2] using heq
  subst hv_eq
  have hj_eq : p.2 - 1 = j := by rw [hp2]; fin_cases j <;> decide
  obtain ⟨i', j', hi'_nei, _, hhit⟩ := isSink322_miss_spec hCE hvalid hv322 hij
  have hw_disp : H.adj v (s p.1 p.2) := by
    rw [hp1, hp2]
    exact hhit i (j + 1) (fun h => by have := (Prod.mk.inj h).2; fin_cases j <;> simp at this)
      (fun h => hi'_nei (Prod.mk.inj h).1.symm)
  have hw_next : H.adj v (s p.1 (p.2 + 1)) := by
    rw [hp1, hp2]
    have h2 : (j + 1 : Fin 3) + 1 = j + 2 := by fin_cases j <;> decide
    rw [h2]
    exact hhit i (j + 2) (fun h => by have := (Prod.mk.inj h).2; fin_cases j <;> simp at this)
      (fun h => hi'_nei (Prod.mk.inj h).1.symm)
  exact ⟨s, hs, replacePos s i (j + 1) v, hs', ⟨hvalid, v, i, j, hv322, hij, rfl⟩,
    hv322, by rw [hp1, hj_eq]; exact hij, by rw [hp1, hp2], hw_disp, hw_next⟩

/-- Every occupant `w` of a changing position `p` has a departure step `s → s'` in `C`. -/
lemma exists_departure_step {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {p : Fin 3 × Fin 3} (hp : p ∈ changePos C) {w : Fin N} (hw : w ∈ occSet C p) :
    ∃ s ∈ C, ∃ s' ∈ C, ∃ t : Fin N,
      Swap322 H s s' ∧
      s p.1 p.2 = w ∧
      s' = replacePos s p.1 p.2 t ∧
      IsSink322 H s t ∧
      H.adj (s p.1 (p.2 - 1)) t ∧
      H.adj t w ∧
      H.adj t (s p.1 (p.2 + 1)) := by
  rcases mem_occSet_iff.mp hw with ⟨s₁, hs₁, hs₁w⟩
  have hgt1 : 1 < (occSet C p).card := by have := (Finset.mem_filter.mp hp).2; omega
  obtain ⟨u, hu, huw⟩ := Finset.exists_mem_ne hgt1 w
  rcases mem_occSet_iff.mp hu with ⟨s₂, hs₂, hs₂u⟩
  obtain ⟨s, hs, s', hs', hsw, hnotne, hne'⟩ :=
    hC.exists_swap_crossing (Q := fun st => st p.1 p.2 ≠ w) hs₁ hs₂ (not_not.mpr hs₁w)
      (by rw [hs₂u]; exact huw)
  have hsw_eq : s p.1 p.2 = w := not_not.mp hnotne
  obtain ⟨hvalid, t, i, j, ht322, hij, rfl⟩ := hsw
  have hpos_eq : p.1 = i ∧ p.2 = j + 1 := by
    by_contra hnp
    simp only [replacePos, hnp, ↓reduceIte] at hne'
    exact hne' hsw_eq
  rcases hpos_eq with ⟨hp1, hp2⟩
  have hj_eq : p.2 - 1 = j := by rw [hp2]; fin_cases j <;> decide
  obtain ⟨i', j', hi'_nei, _, hhit⟩ := isSink322_miss_spec hCE hvalid ht322 hij
  have ht_w : H.adj t w := by
    rw [← hsw_eq, hp1, hp2]
    exact hhit i (j + 1) (fun h => by have := (Prod.mk.inj h).2; fin_cases j <;> simp at this)
      (fun h => hi'_nei (Prod.mk.inj h).1.symm)
  have ht_next : H.adj t (s p.1 (p.2 + 1)) := by
    rw [hp1, hp2]
    have h2 : (j + 1 : Fin 3) + 1 = j + 2 := by fin_cases j <;> decide
    rw [h2]
    exact hhit i (j + 2) (fun h => by have := (Prod.mk.inj h).2; fin_cases j <;> simp at this)
      (fun h => hi'_nei (Prod.mk.inj h).1.symm)
  exact ⟨s, hs, replacePos s i (j + 1) t, hs', t,
    ⟨hvalid, t, i, j, ht322, hij, rfl⟩, hsw_eq, by rw [hp1, hp2], ht322,
    by rw [hp1, hj_eq]; exact hij, ht_w, ht_next⟩

lemma no_W_to_S {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {w u : Fin N} (hw : w ∈ changeVerts C) (hu : u ∈ outsideVerts C) :
    ¬ H.adj w u := by
  rcases Finset.mem_biUnion.mp hw with ⟨p, hpC, hwp⟩
  obtain ⟨s, hs, _, _, _, hw322, _, _, _, _⟩ := hC.exists_entry_step hCE hpC hwp
  have hu_notT : u ∉ tripleVerts s := fun hT =>
    (Finset.mem_sdiff.mp hu).2 ((hC.tripleVerts_between_P_PW hs).2 hT)
  exact hw322.2.1 u hu_notT

lemma W_outNbr_sub_PW {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {w : Fin N} (hw : w ∈ changeVerts C) :
    outNeighbors H w ⊆ fixedVerts C ∪ changeVerts C := by
  intro u hu
  by_contra hnot
  exact hC.no_W_to_S hCE hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩)
    (mem_outNeighbors_iff.mp hu)

lemma W_miss_P_le_two {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {w : Fin N} (hw : w ∈ changeVerts C) :
    (fixedVerts C \ outNeighbors H w).card ≤ 2 := by
  rcases Finset.mem_biUnion.mp hw with ⟨p, hpC, hwp⟩
  obtain ⟨s, hs, _, _, _, hw322, hpre, _, _, _⟩ := hC.exists_entry_step hCE hpC hwp
  obtain ⟨i', j', _, _, hhit⟩ := isSink322_miss_spec hCE (hC.hvalid s hs) hw322 hpre
  have hsub : fixedVerts C \ outNeighbors H w ⊆ {s p.1 (p.2 - 1), s i' j'} := by
    intro x hx
    obtain ⟨hxP, hxno⟩ := Finset.mem_sdiff.mp hx
    have hxT : x ∈ tripleVerts s := (hC.tripleVerts_between_P_PW hs).1 hxP
    rcases mem_tripleVerts_iff.mp hxT with ⟨a, b, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hne; push Not at hne
    have h1 : (a, b) ≠ (p.1, p.2 - 1) := fun h => hne.1 (by rw [Prod.mk.inj h |>.1, Prod.mk.inj h |>.2])
    have h2 : (a, b) ≠ (i', j') := fun h => hne.2 (by rw [Prod.mk.inj h |>.1, Prod.mk.inj h |>.2])
    exact hxno (mem_outNeighbors_iff.mpr (hhit a b h1 h2))
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma W_inNbr_P_le_two {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {w : Fin N} (hw : w ∈ changeVerts C) :
    (inNeighbors H w ∩ fixedVerts C).card ≤ 2 := by
  have hsub : inNeighbors H w ∩ fixedVerts C ⊆ fixedVerts C \ outNeighbors H w := by
    intro x hx
    obtain ⟨hxin, hxP⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxP, fun hxout =>
      hCE.oriented x w (mem_inNeighbors_iff.mp hxin) (mem_outNeighbors_iff.mp hxout)⟩
  exact (Finset.card_le_card hsub).trans (hC.W_miss_P_le_two hCE hw)

lemma W_outDeg_le {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {w : Fin N} (hw : w ∈ changeVerts C) :
    ((changeVerts C).filter fun u => H.adj w u).card ≤ 9 - (fixedVerts C).card := by
  rcases Finset.mem_biUnion.mp hw with ⟨p, hpC, hwp⟩
  obtain ⟨s, hs, _, _, _, hw322, _, _, _, _⟩ := hC.exists_entry_step hCE hpC hwp
  have hsub : ((changeVerts C).filter fun u => H.adj w u) ⊆ tripleVerts s ∩ changeVerts C := by
    intro u hu
    obtain ⟨huW, hwu⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_inter.mpr ⟨?_, huW⟩
    by_contra hu_notT
    exact hw322.2.1 u hu_notT hwu
  exact (Finset.card_le_card hsub).trans (hC.tripleVerts_inter_W_card hs).le

lemma W_outDeg_add_P_eq_seven {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {w : Fin N} (hw : w ∈ changeVerts C) :
    ((changeVerts C).filter fun u => H.adj w u).card +
      ((fixedVerts C).filter fun u => H.adj w u).card = 7 := by
  have hdisj : Disjoint ((changeVerts C).filter fun u => H.adj w u)
      ((fixedVerts C).filter fun u => H.adj w u) :=
    hC.fixedVerts_disjoint_changeVerts.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← Finset.card_union_of_disjoint hdisj]
  have heq : ((changeVerts C).filter fun u => H.adj w u) ∪
      ((fixedVerts C).filter fun u => H.adj w u) = outNeighbors H w := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro hwu
      rcases Finset.mem_union.mp (hC.W_outNbr_sub_PW hCE hw (mem_outNeighbors_iff.mpr hwu)) with hP | hW
      · exact Or.inr ⟨hP, hwu⟩
      · exact Or.inl ⟨hW, hwu⟩
  rw [heq, card_outNeighbors, hCE.out_regular_seven w]

lemma occSet_has_cycle {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {p : Fin 3 × Fin 3} (hp : p ∈ changePos C) :
    ∃ c : List (Fin N), IsDirCycle H c ∧ ∀ v ∈ c, v ∈ occSet C p := by
  have : Nonempty {v : Fin N // v ∈ occSet C p} := by
    obtain ⟨w, hw⟩ := hC.occSet_nonempty p; exact ⟨⟨w, hw⟩⟩
  have hdeg : ∀ w : {v : Fin N // v ∈ occSet C p}, 1 ≤ outDeg (H.induce (occSet C p)) w := fun w => by
    rw [outDeg_induce_eq_filter_card]
    obtain ⟨s, hs, _, _, _, _, _, _, hw_disp, _⟩ := hC.exists_entry_step hCE hp w.2
    exact Finset.card_pos.mpr ⟨s p.1 p.2, Finset.mem_filter.mpr
      ⟨mem_occSet_iff.mpr ⟨s, hs, rfl⟩, hw_disp⟩⟩
  obtain ⟨c', hc'⟩ := exists_dirCycle_of_minOutDeg_pos (H.induce (occSet C p)) hdeg
  exact ⟨c'.map Subtype.val, lift_dirCycle_from_induce hc'⟩

lemma occSet_card_ge_three {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {p : Fin 3 × Fin 3} (hp : p ∈ changePos C) :
    3 ≤ (occSet C p).card := by
  obtain ⟨c, hc, hc_in⟩ := hC.occSet_has_cycle hCE hp
  have hlen3 := oriented_dicycle_length_ge_three hCE.oriented hc
  have hle := Finset.card_le_card (show c.toFinset ⊆ occSet C p from fun v hv => hc_in v (List.mem_toFinset.mp hv))
  rw [List.toFinset_card_of_nodup hc.choose_spec.1] at hle
  omega

/-- **Fixed-Vertex Exit Identity:** for a fixed position `(i, j)` with unique occupant `f`,
`outNeighbors H f ∩ W` is empty if `(i, j + 1)` is fixed, and equals `occSet C (i, j + 1)` if
`(i, j + 1)` is changing. -/
lemma fixed_outNbr_inter_W {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {i j : Fin 3} {f : Fin N} (hf : ∀ s ∈ C, s i j = f) :
    ((i, j + 1) ∈ fixedPos C → outNeighbors H f ∩ changeVerts C = ∅) ∧
    ((i, j + 1) ∈ changePos C → outNeighbors H f ∩ changeVerts C = occSet C (i, j + 1)) := by
  have hfw_occ : ∀ w ∈ changeVerts C, H.adj f w → w ∈ occSet C (i, j + 1) := by
    intro w hw hfw
    rcases Finset.mem_biUnion.mp hw with ⟨p, hpC, hwp⟩
    obtain ⟨s, hs, _, _, _, hw322, _, _, _, _⟩ := hC.exists_entry_step hCE hpC hwp
    have hsw : Swap322 H s (replacePos s i (j + 1) w) :=
      ⟨hC.hvalid s hs, w, i, j, hw322, by rw [hf s hs]; exact hfw, rfl⟩
    have hmemC : replacePos s i (j + 1) w ∈ C := hC.hclosed s hs _ hsw
    exact mem_occSet_iff.mpr ⟨replacePos s i (j + 1) w, hmemC, by simp [replacePos]⟩
  constructor
  · intro hnextF
    ext w; simp only [Finset.mem_inter, mem_outNeighbors_iff, Finset.notMem_empty, iff_false, not_and]
    intro hfw hwW
    have hwP : w ∈ fixedVerts C := Finset.mem_biUnion.mpr ⟨(i, j + 1), hnextF, hfw_occ w hwW hfw⟩
    exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts hwP hwW
  · intro hnextC
    ext w; simp only [Finset.mem_inter, mem_outNeighbors_iff]
    constructor
    · rintro ⟨hfw, hwW⟩; exact hfw_occ w hwW hfw
    · intro hw_occ
      rcases mem_occSet_iff.mp hw_occ with ⟨s, hs, rfl⟩
      exact ⟨by rw [← hf s hs]; exact (hC.hvalid s hs).2 i j,
        Finset.mem_biUnion.mpr ⟨(i, j + 1), hnextC, hw_occ⟩⟩

lemma occSet_card_le_seven_of_fixed_pred {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {i j : Fin 3} {f : Fin N} (hf : ∀ s ∈ C, s i j = f)
    (hnextC : (i, j + 1) ∈ changePos C) :
    (occSet C (i, j + 1)).card ≤ 7 := by
  rw [← (hC.fixed_outNbr_inter_W hCE hf).2 hnextC]
  exact (Finset.card_le_card Finset.inter_subset_left).trans (by rw [card_outNeighbors, hCE.out_regular_seven f])

/-- Every `w ∈ W` has `inDeg H w ≥ 7`, and at any departure triangle `(f, w, b)` whose universal
predecessors avoid `S`, `w` has at least `5` in-neighbors inside `W`. -/
lemma W_departure_inDeg {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {p : Fin 3 × Fin 3} (hp : p ∈ changePos C) {w : Fin N} (hw : w ∈ occSet C p) :
    ∃ s ∈ C, ∃ t ∈ occSet C p,
      s p.1 p.2 = w ∧
      let f := s p.1 (p.2 - 1)
      let b := s p.1 (p.2 + 1)
      IsDirTriangle H f w b ∧
      f ∈ fixedVerts C ∪ changeVerts C ∧
      t ∈ changeVerts C ∧
      f ≠ t ∧
      f ∉ univPreds H {f, w, b} ∧
      t ∉ univPreds H {f, w, b} ∧
      H.adj f w ∧ H.adj t w ∧
      univPreds H {f, w, b} ⊆ inNeighbors H w := by
  obtain ⟨s, hs, s', hs', t, _, hsw, hs'eq, _, hft, htw, _⟩ := hC.exists_departure_step hCE hp hw
  have ht_occ : t ∈ occSet C p := mem_occSet_iff.mpr ⟨s', hs', by simp [hs'eq, replacePos]⟩
  have htri : IsDirTriangle H (s p.1 (p.2 - 1)) w (s p.1 (p.2 + 1)) := by
    have h0 := isLabDisjTriple_tri_isDirTriangle (hC.hvalid s hs) p.1 (p.2 - 1)
    simpa [fin3_sub_one_add_one p.2, fin3_sub_one_add_two p.2, hsw] using h0
  refine ⟨s, hs, t, ht_occ, hsw, htri,
    (hC.tripleVerts_between_P_PW hs).2 (mem_tripleVerts_iff.mpr ⟨p.1, p.2 - 1, rfl⟩),
    Finset.mem_biUnion.mpr ⟨p, hp, ht_occ⟩,
    fun h => H.loopless _ (h ▸ hft),
    fun hfU => H.loopless _ ((mem_univPreds_iff.mp hfU) _ (by simp)),
    fun htU => hCE.oriented _ _ hft ((mem_univPreds_iff.mp htU) _ (by simp)),
    htri.2.2.2.1, htw,
    fun z hz => mem_inNeighbors_iff.mpr ((mem_univPreds_iff.mp hz) w (by simp))⟩

lemma W_inDeg_ge_seven {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {w : Fin N} (hw : w ∈ changeVerts C) : 7 ≤ inDeg H w := by
  rcases Finset.mem_biUnion.mp hw with ⟨p, hpC, hwp⟩
  obtain ⟨s, _, t, _, _, htri, _, _, hft_ne, hfU, htU, hfw, htw, hUsub⟩ :=
    hC.W_departure_inDeg hCE hpC hwp
  set f := s p.1 (p.2 - 1)
  set b := s p.1 (p.2 + 1)
  have h5 := minCEK4_univPreds_triangle_ge_five hCE htri
  have hsub : insert f (insert t (univPreds H {f, w, b})) ⊆ inNeighbors H w := by
    intro x hx; simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxU
    · exact mem_inNeighbors_iff.mpr hfw
    · exact mem_inNeighbors_iff.mpr htw
    · exact hUsub hxU
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hft_ne, hfU]),
    Finset.card_insert_of_notMem htU, card_inNeighbors] at hle
  omega

lemma W_inDeg_W_ge_five_of_dep_disj_S {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {w f b t : Fin N} (hw : w ∈ changeVerts C)
    (htri : IsDirTriangle H f w b)
    (hfPW : f ∈ fixedVerts C ∪ changeVerts C) (htW : t ∈ changeVerts C)
    (hft_ne : f ≠ t) (hfU : f ∉ univPreds H {f, w, b}) (htU : t ∉ univPreds H {f, w, b})
    (hfw : H.adj f w) (htw : H.adj t w)
    (hU_noS : Disjoint (univPreds H {f, w, b}) (outsideVerts C)) :
    5 ≤ ((changeVerts C).filter fun u => H.adj u w).card := by
  have h5 := minCEK4_univPreds_triangle_ge_five hCE htri
  have hsub : insert f (insert t (univPreds H {f, w, b})) ⊆
      inNeighbors H w ∩ (fixedVerts C ∪ changeVerts C) := by
    intro x hx; simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxU
    · exact Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hfw, hfPW⟩
    · exact Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr htw, Finset.mem_union_right _ htW⟩
    · refine Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr ((mem_univPreds_iff.mp hxU) w (by simp)), ?_⟩
      by_contra hnot
      exact Finset.disjoint_left.mp hU_noS hxU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
  have h7 : 7 ≤ (inNeighbors H w ∩ (fixedVerts C ∪ changeVerts C)).card := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hft_ne, hfU]), Finset.card_insert_of_notMem htU] at hle
    omega
  have hsplit : inNeighbors H w ∩ (fixedVerts C ∪ changeVerts C) =
      (inNeighbors H w ∩ fixedVerts C) ∪ ((changeVerts C).filter fun u => H.adj u w) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_filter, mem_inNeighbors_iff]
    tauto
  rw [hsplit] at h7
  have hle_sum := h7.trans (Finset.card_union_le _ _)
  have hP2 := hC.W_inNbr_P_le_two hCE hw
  omega

/-- **Round 7 Lemma 1 (Universal Earliest-Arc Lemma for `S → W`):**
For any `w ∈ W` receiving an arc from `S`, an earliest `u ∈ S` with `u → w` satisfies:
1. `I(u) ∩ I(w) ⊆ P ∩ I(w)` (nonempty, size `≤ 2`);
2. zero directed triangles contain `u → w` (`∀ t, H.adj w t → ¬ H.adj t u`);
3. `u` has an induced in-cycle `C_u ⊆ I(u)` lying entirely inside `S ∪ (P \ O_H(w))`. -/
theorem earliest_arc_S_to_W {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {w : Fin N} (hw : w ∈ changeVerts C) (hex : ∃ u ∈ outsideVerts C, H.adj u w) :
    ∃ u ∈ outsideVerts C, H.adj u w ∧
      (inNeighbors H u ∩ inNeighbors H w ⊆ fixedVerts C ∩ inNeighbors H w) ∧
      (fixedVerts C ∩ inNeighbors H w).Nonempty ∧
      (inNeighbors H u ∩ inNeighbors H w).card ≤ 2 ∧
      (∀ t : Fin N, H.adj w t → ¬ H.adj t u) ∧
      ∃ Cu : List (Fin N), IsInducedDirCycle H Cu ∧ (∀ x ∈ Cu, H.adj x u) ∧
        ∀ x ∈ Cu, x ∈ outsideVerts C ∪ (fixedVerts C \ outNeighbors H w) := by
  obtain ⟨u, huS, huw, hu_early⟩ :=
    exists_earliest_on_acyclic (hC.outsideVerts_acyclic hCE) (P := fun x => H.adj x w) hex
  have hsubP : inNeighbors H u ∩ inNeighbors H w ⊆ fixedVerts C ∩ inNeighbors H w := by
    intro p hp
    obtain ⟨hpu, hpw⟩ := Finset.mem_inter.mp hp
    refine Finset.mem_inter.mpr ⟨?_, hpw⟩
    by_cases hpP : p ∈ fixedVerts C
    · exact hpP
    · by_cases hpW : p ∈ changeVerts C
      · exact False.elim (hC.no_W_to_S hCE hpW huS (mem_inNeighbors_iff.mp hpu))
      · have hpS : p ∈ outsideVerts C :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, by simp [hpP, hpW]⟩
        exact False.elim (hu_early p hpS (mem_inNeighbors_iff.mp hpu) (mem_inNeighbors_iff.mp hpw))
  obtain ⟨p₀, hp₀u, hp₀w⟩ := hCE.arc_dominated u w huw
  have hPne : (fixedVerts C ∩ inNeighbors H w).Nonempty :=
    ⟨p₀, hsubP (Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hp₀u, mem_inNeighbors_iff.mpr hp₀w⟩)⟩
  have hle2 : (inNeighbors H u ∩ inNeighbors H w).card ≤ 2 := by
    have h1 := Finset.card_le_card hsubP
    have h2 := hC.W_inNbr_P_le_two hCE hw
    rw [Finset.inter_comm (fixedVerts C)] at h1
    omega
  have hno_tri : ∀ t : Fin N, H.adj w t → ¬ H.adj t u := by
    intro t hwt htu
    have htri := isDirTriangle_of_adj huw hwt htu
    have h5 := minCEK4_univPreds_triangle_ge_five hCE htri
    have hUsub : univPreds H {u, w, t} ⊆ inNeighbors H u ∩ inNeighbors H w := fun z hz =>
      Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr ((mem_univPreds_iff.mp hz) u (by simp)),
        mem_inNeighbors_iff.mpr ((mem_univPreds_iff.mp hz) w (by simp))⟩
    have hle := Finset.card_le_card hUsub
    omega
  obtain ⟨Cu, hCu_ind, hCu_in⟩ := minCEK4_inCycle hCE u
  refine ⟨u, huS, huw, hsubP, hPne, hle2, hno_tri, Cu, hCu_ind, hCu_in, fun x hx => ?_⟩
  have hxu : H.adj x u := hCu_in x hx
  by_cases hxS : x ∈ outsideVerts C
  · exact Finset.mem_union_left _ hxS
  · by_cases hxW : x ∈ changeVerts C
    · exact False.elim (hC.no_W_to_S hCE hxW huS hxu)
    · have hxP : x ∈ fixedVerts C := by
        by_contra hxnotP
        exact hxS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxnotP, hxW]⟩)
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxP, fun hwx =>
        hno_tri x (mem_outNeighbors_iff.mp hwx) hxu⟩)

lemma no_S_to_W_of_P_inNbr_empty {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {w : Fin N} (hw : w ∈ changeVerts C) (hemp : fixedVerts C ∩ inNeighbors H w = ∅) :
    ∀ u ∈ outsideVerts C, ¬ H.adj u w := by
  intro u huS huw
  obtain ⟨_, _, _, _, hne, _, _, _⟩ := hC.earliest_arc_S_to_W hCE hw ⟨u, huS, huw⟩
  rw [hemp] at hne
  exact Finset.not_nonempty_empty hne

/-- For every terminal SCC with `|P| ≥ 4`, there is at least one arc `S → W` (and in particular
`S` is nonempty). -/
lemma exists_arc_S_to_W_of_fixed_ge_four {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    (hP4 : 4 ≤ (fixedVerts C).card) :
    ∃ u ∈ outsideVerts C, ∃ w ∈ changeVerts C, H.adj u w := by
  by_contra hnoSW
  push Not at hnoSW
  set W := changeVerts C
  set P := fixedVerts C
  have hWne : W.Nonempty := hC.changeVerts_nonempty
  -- Every `w ∈ W` has `5 ≤ d^-_W(w)`.
  have hin5 : ∀ w ∈ W, 5 ≤ (W.filter fun u => H.adj u w).card := by
    intro w hw
    have h7 := hC.W_inDeg_ge_seven hCE hw
    have hP2 : (inNeighbors H w ∩ P).card ≤ 2 := hC.W_inNbr_P_le_two hCE hw
    have hsub : inNeighbors H w ⊆ (inNeighbors H w ∩ P) ∪ (W.filter fun u => H.adj u w) := by
      intro u hu
      have huw : H.adj u w := mem_inNeighbors_iff.mp hu
      by_cases huP : u ∈ P
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huP⟩)
      · by_cases huW : u ∈ W
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huW, huw⟩)
        · exact False.elim (hnoSW u (mem_outsideVerts_of_not_mem huP huW) w hw huw)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_inNeighbors] at hle
    omega
  have hsum_eq := sum_inDeg_eq_sum_outDeg_on H W W
  have hlb : 5 * W.card ≤ ∑ w ∈ W, (W.filter fun u => H.adj u w).card := by
    calc 5 * W.card = ∑ _w ∈ W, 5 := by simp [mul_comm]
      _ ≤ ∑ w ∈ W, (W.filter fun u => H.adj u w).card := Finset.sum_le_sum hin5
  by_cases hP5 : 5 ≤ P.card
  · have hub : ∑ w ∈ W, (W.filter fun u => H.adj w u).card ≤ 4 * W.card := by
      calc ∑ w ∈ W, (W.filter fun u => H.adj w u).card
          ≤ ∑ _w ∈ W, 4 := Finset.sum_le_sum fun w hw => by
              have hle : (W.filter fun u => H.adj w u).card ≤ 9 - P.card := hC.W_outDeg_le hCE hw
              omega
        _ = 4 * W.card := by simp [mul_comm]
    have hpos : 0 < W.card := Finset.card_pos.mpr hWne
    omega
  · -- `P.card = 4`: `|changePos C| = 5`, so some triangle has two consecutive changing positions,
    -- giving a vertex `w₀ ∈ W` with `d^+_W(w₀) ≤ 4`.
    have hPeq4 : P.card = 4 := by omega
    have hch5 : (changePos C).card = 5 := by
      have h1 := hC.fixedPos_card_add_changePos_card
      have h2 : P.card = (fixedPos C).card := hC.fixedVerts_card_eq_fixedPos_card
      omega
    have hex_consec : ∃ i j : Fin 3, (i, j) ∈ changePos C ∧ (i, j + 1) ∈ changePos C := by
      by_contra hno; push Not at hno
      have hle1 : ∀ i : Fin 3, (Finset.univ.filter fun j : Fin 3 => (i, j) ∈ changePos C).card ≤ 1 := by
        intro i
        by_contra hgt1
        obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp
          (show 1 < (Finset.univ.filter fun j : Fin 3 => (i, j) ∈ changePos C).card by omega)
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        rcases fin3_eq_add_one_or_add_two hne.symm with rfl | rfl
        · exact hno i j₁ h1 h2
        · exact hno i (j₁ + 2) h2 (by rwa [fin3_add_two_add_one])
      have hsum_le : (changePos C).card ≤ 3 := by
        have hfib : (changePos C).card =
            ∑ i : Fin 3, (Finset.univ.filter fun j : Fin 3 => (i, j) ∈ changePos C).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun i _ => Finset.card_bij (fun p _ => p.2)
            (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rcases p with ⟨a, b⟩
              have h := Finset.mem_filter.mp hp; dsimp only at h ⊢; rw [← h.2]; exact h.1⟩)
            (fun p₁ hp₁ p₂ hp₂ heq => Prod.ext
              ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq)
            (fun j hj => ⟨(i, j), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩, rfl⟩)
        rw [hfib, Fin.sum_univ_three]
        have := hle1 0; have := hle1 1; have := hle1 2; omega
      omega
    obtain ⟨i, j, hjC, hj1C⟩ := hex_consec
    obtain ⟨w₀, hw₀_occ⟩ := hC.occSet_nonempty (i, j + 1)
    have hw₀W : w₀ ∈ W := Finset.mem_biUnion.mpr ⟨(i, j + 1), hj1C, hw₀_occ⟩
    obtain ⟨s, hs, _, _, _, hw₀322, hpre, _, _, _⟩ := hC.exists_entry_step hCE hj1C hw₀_occ
    have hj_sub : (j + 1 : Fin 3) - 1 = j := by fin_cases j <;> decide
    rw [hj_sub] at hpre
    have hpred_mem : s i j ∈ tripleVerts s ∩ W :=
      Finset.mem_inter.mpr ⟨mem_tripleVerts_iff.mpr ⟨i, j, rfl⟩,
        Finset.mem_biUnion.mpr ⟨(i, j), hjC, mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩⟩
    have hsub4 : (W.filter fun u => H.adj w₀ u) ⊆ (tripleVerts s ∩ W).erase (s i j) := by
      intro u hu
      obtain ⟨huW, hwu⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_erase.mpr ⟨fun h => hCE.oriented _ _ hpre (h ▸ hwu),
        Finset.mem_inter.mpr ⟨?_, huW⟩⟩
      by_contra hnotT; exact hw₀322.2.1 u hnotT hwu
    have hw₀_le4 : (W.filter fun u => H.adj w₀ u).card ≤ 4 := by
      have hle := Finset.card_le_card hsub4
      have htr : (tripleVerts s ∩ W).card = 9 - P.card := hC.tripleVerts_inter_W_card hs
      rw [Finset.card_erase_of_mem hpred_mem, htr, hPeq4] at hle
      exact hle
    have hub_lt : ∑ w ∈ W, (W.filter fun u => H.adj w u).card < 5 * W.card := by
      rw [← Finset.add_sum_erase _ _ hw₀W]
      have hrest : ∑ w ∈ W.erase w₀, (W.filter fun u => H.adj w u).card ≤ 5 * (W.card - 1) := by
        calc ∑ w ∈ W.erase w₀, (W.filter fun u => H.adj w u).card
            ≤ ∑ _w ∈ W.erase w₀, 5 := Finset.sum_le_sum fun w hw => by
                have hle : (W.filter fun u => H.adj w u).card ≤ 9 - P.card :=
                  hC.W_outDeg_le hCE (Finset.mem_erase.mp hw).2
                omega
          _ = 5 * (W.card - 1) := by rw [Finset.sum_const, Finset.card_erase_of_mem hw₀W, smul_eq_mul, mul_comm]
      have hpos : 1 ≤ W.card := Finset.card_pos.mpr hWne
      omega
    omega

end IsTerminalExchangeSCC

end ExchangeFoundations

/-! ## Section 3A: Round 6 Theorem 9 Profile Eliminations (`|P| ≤ 3`, `|P| = 4`, `(3, 3, *)`, `(3, 2, 0)`, `(3, 1, 1)`, `(3, 2, 1)`, `(3, 2, 2)`) -/

section Round6ProfileEliminations

/-- Repeated-triangle-edge in-degree surplus when `V = Y` (every vertex lies on a directed
triangle): if `u → v` lies on two triangles `(u, v, w₁)` and `(u, v, w₂)` with `w₁ ≠ w₂`, then
`inDeg H u ≥ 9` and `inDeg H v ≥ 8`. -/
private lemma repeated_triangle_edge_inDeg {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    (hallY : ∀ x : Fin N, OnTriangle H x) {u v w₁ w₂ : Fin N}
    (ht₁ : IsDirTriangle H u v w₁) (ht₂ : IsDirTriangle H u v w₂) (hne : w₁ ≠ w₂) :
    9 ≤ inDeg H u ∧ 8 ≤ inDeg H v := by
  let U₁ := univPreds H {u, v, w₁}
  let U₂ := univPreds H {u, v, w₂}
  have h5₁ := minCEK4_univPreds_triangle_ge_five hCE ht₁
  have h5₂ := minCEK4_univPreds_triangle_ge_five hCE ht₂
  have hinter_le3 : (U₁ ∩ U₂).card ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ (U₁ ∩ U₂).card := by omega
    let V : Finset (Fin N) := insert w₂ {u, v, w₁}
    have hw₂_not : w₂ ∉ ({u, v, w₁} : Finset (Fin N)) := by
      simp [ht₂.2.2.1, ht₂.2.1.symm, hne.symm]
    have hV4 : 4 ≤ V.card := by rw [Finset.card_insert_of_notMem hw₂_not, tri_card ht₁]
    refine minCEK4_no_K44_on_Y hCE (fun x _ => hallY x) h4 hV4 fun z hz x hx => ?_
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact (mem_univPreds_iff.mp hz2) x (by simp)
    · exact (mem_univPreds_iff.mp hz1) x hx1
  have hunion7 : 7 ≤ (U₁ ∪ U₂).card := by
    have h := Finset.card_union_add_card_inter U₁ U₂
    change 5 ≤ U₁.card at h5₁
    change 5 ≤ U₂.card at h5₂
    omega
  have hw₁_not : w₁ ∉ U₁ ∪ U₂ := by
    intro hm; rcases Finset.mem_union.mp hm with h1 | h2
    · exact H.loopless w₁ ((mem_univPreds_iff.mp h1) w₁ (by simp))
    · exact hCE.oriented v w₁ ht₁.2.2.2.2.1 ((mem_univPreds_iff.mp h2) v (by simp))
  have hw₂_not : w₂ ∉ U₁ ∪ U₂ := by
    intro hm; rcases Finset.mem_union.mp hm with h1 | h2
    · exact hCE.oriented v w₂ ht₂.2.2.2.2.1 ((mem_univPreds_iff.mp h1) v (by simp))
    · exact H.loopless w₂ ((mem_univPreds_iff.mp h2) w₂ (by simp))
  have hu_not : u ∉ U₁ ∪ U₂ := by
    intro hm; rcases Finset.mem_union.mp hm with h1 | h2
    · exact H.loopless u ((mem_univPreds_iff.mp h1) u (by simp))
    · exact H.loopless u ((mem_univPreds_iff.mp h2) u (by simp))
  constructor
  · have hsub : insert w₁ (insert w₂ (U₁ ∪ U₂)) ⊆ inNeighbors H u := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_union] at hz
      rcases hz with rfl | rfl | h1 | h2
      · exact mem_inNeighbors_iff.mpr ht₁.2.2.2.2.2
      · exact mem_inNeighbors_iff.mpr ht₂.2.2.2.2.2
      · exact mem_inNeighbors_iff.mpr ((mem_univPreds_iff.mp h1) u (by simp))
      · exact mem_inNeighbors_iff.mpr ((mem_univPreds_iff.mp h2) u (by simp))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hne, hw₁_not]),
      Finset.card_insert_of_notMem hw₂_not, card_inNeighbors] at hle
    omega
  · have hsub : insert u (U₁ ∪ U₂) ⊆ inNeighbors H v := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_union] at hz
      rcases hz with rfl | h1 | h2
      · exact mem_inNeighbors_iff.mpr ht₁.2.2.2.1
      · exact mem_inNeighbors_iff.mpr ((mem_univPreds_iff.mp h1) v (by simp))
      · exact mem_inNeighbors_iff.mpr ((mem_univPreds_iff.mp h2) v (by simp))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu_not, card_inNeighbors] at hle
    omega

/-- **Round 6 Theorem 9 (Case `|P| ≤ 3`):**
No nontrivial terminal `(3, 2, 2)` exchange SCC has at most `3` fixed positions. -/
theorem no_terminal_scc_fixed_le_three {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    (hPle3 : (fixedVerts C).card ≤ 3) : False := by
  set P := fixedVerts C
  set W := changeVerts C
  set S := outsideVerts C
  have hPW_disj : Disjoint P W := hC.fixedVerts_disjoint_changeVerts
  have hWne : W.Nonempty := hC.changeVerts_nonempty
  -- Step 1: `S = ∅`.
  have hSemp : S = ∅ := by
    by_contra hSne_ne
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSne_ne
    have hPS : Disjoint P S := Finset.disjoint_left.mpr fun x hxP hxS =>
      (Finset.mem_sdiff.mp hxS).2 (Finset.mem_union_left _ hxP)
    have hWS : Disjoint W S := Finset.disjoint_left.mpr fun x hxW hxS =>
      (Finset.mem_sdiff.mp hxS).2 (Finset.mem_union_right _ hxW)
    have huniv : P ∪ S ∪ W = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, S, outsideVerts,
        Finset.mem_sdiff]; tauto
    have hnoWS : ∀ w ∈ W, ∀ u ∈ S, ¬ H.adj w u := fun w hw u hu => hC.no_W_to_S hCE hw hu
    have hP3 : P.card = 3 := by
      by_contra hne3
      obtain ⟨w, hwW, u, huS, hwu⟩ :=
        ((isKStrong_iff_no_small_cut H 3).mp (minCEK4_three_strong hCE)).2
          P S W (by omega) hSne hWne hWS.symm hPS hPW_disj huniv
      exact hnoWS w hwW u huS hwu
    obtain ⟨hPS_all, hSW_miss_P, _⟩ :=
      minCEK4_three_cut_complete_and_disjoint_Y hCE hP3 hSne hWne hWS.symm hPS hPW_disj huniv hnoWS
    -- No arc leaves `S` at all (`S ⊬ P` by orientation, `S ⊬ W` since every `w ∈ W` hits `P`).
    have hSprop : S ≠ Finset.univ := fun heq => by
      obtain ⟨w, hwW⟩ := hWne
      exact Finset.disjoint_left.mp hWS hwW (heq ▸ Finset.mem_univ w)
    obtain ⟨u, huS, v, hv_notS, huv⟩ :=
      (isStronglyConnected_iff_cut H).mp hCE.strongly_connected S hSne hSprop
    have hvPW : v ∈ P ∪ W := by
      by_contra hnot; exact hv_notS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
    rcases Finset.mem_union.mp hvPW with hvP | hvW
    · exact hCE.oriented v u (hPS_all v hvP u huS) huv
    · have hmiss2 := hC.W_miss_P_le_two hCE hvW
      have hex_hit : ∃ p ∈ P, H.adj v p := by
        by_contra hno; push Not at hno
        have heq : P \ outNeighbors H v = P := by
          ext p; simp only [Finset.mem_sdiff, mem_outNeighbors_iff, and_iff_left_iff_imp]
          exact hno p
        rw [heq, hP3] at hmiss2; omega
      obtain ⟨p, hpP, hvp⟩ := hex_hit
      exact hSW_miss_P u huS v hvW huv p hpP hvp
  -- Step 2: `V = P ∪ W = Y` and `∑ x, inDeg H x = 7 * N`.
  have hPW_univ : P ∪ W = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true]
    by_contra hnot
    have hxS : x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩
    rw [hSemp] at hxS; simp at hxS
  have hallY : ∀ x : Fin N, OnTriangle H x := fun x =>
    hC.mem_PW_onTriangle (hPW_univ ▸ Finset.mem_univ x)
  have hsum7N : ∑ x : Fin N, inDeg H x = 7 * N := by
    rw [sum_inDeg_eq_arcFinset_card, ← sum_outDeg_eq_arcFinset_card]
    calc ∑ x : Fin N, outDeg H x = ∑ _x : Fin N, 7 := Finset.sum_congr rfl fun x _ => hCE.out_regular_seven x
      _ = 7 * N := by simp [mul_comm]
  by_cases hfull : ∃ i₀ : Fin 3, ∀ j : Fin 3, (i₀, j) ∈ fixedPos C
  · -- Subcase (ii): One triangle `T` is fully fixed (`P = T`, `|P| = 3`).
    obtain ⟨i₀, hi₀⟩ := hfull
    obtain ⟨s₀, hs₀⟩ := hC.nonempty
    have hPeqT : P = triVerts s₀ i₀ := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨p, hpF, hxp⟩
        have hpi₀ : p.1 = i₀ := by
          by_contra hne
          have hsub : insert p (Finset.univ.image fun j : Fin 3 => (i₀, j)) ⊆ fixedPos C := by
            intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact hpF
            · rcases Finset.mem_image.mp hq' with ⟨j, _, rfl⟩; exact hi₀ j
          have hnot_mem : p ∉ Finset.univ.image fun j : Fin 3 => (i₀, j) := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨j, _, hEq⟩
            exact hne (Prod.mk.inj hEq).1.symm
          have h4 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot_mem,
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            Finset.card_univ, Fintype.card_fin, ← hC.fixedVerts_card_eq_fixedPos_card] at h4
          change 4 ≤ P.card at h4
          omega
        obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff p).mp hpF
        rcases IsTerminalExchangeSCC.mem_occSet_iff.mp hxp with ⟨s₁, hs₁, h1⟩
        exact mem_triVerts_iff.mpr ⟨p.2, by rw [← hpi₀, hy s₀ hs₀, ← hy s₁ hs₁, h1]⟩
      · rw [isLabDisjTriple_triVerts_card (hC.hvalid s₀ hs₀) i₀]
        have hsub : Finset.univ.image (fun j : Fin 3 => (i₀, j)) ⊆ fixedPos C := by
          intro q hq; rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩; exact hi₀ j
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_univ, Fintype.card_fin, ← hC.fixedVerts_card_eq_fixedPos_card] at hle
        exact hle
    have hP3 : P.card = 3 := by rw [hPeqT, isLabDisjTriple_triVerts_card (hC.hvalid s₀ hs₀) i₀]
    -- Every `w ∈ W` hits at least `2` vertices of `P = T`, and `T` has `3` internal arcs.
    have hsumP : 3 + 2 * W.card ≤ ∑ t ∈ P, inDeg H t := by
      have hpt : ∀ t ∈ P, (P.filter fun x => H.adj x t).card + (W.filter fun w => H.adj w t).card ≤ inDeg H t := by
        intro t _
        have hdisj : Disjoint (P.filter fun x => H.adj x t) (W.filter fun w => H.adj w t) :=
          hPW_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [← Finset.card_union_of_disjoint hdisj, ← card_inNeighbors]
        exact Finset.card_le_card fun x hx => by
          rcases Finset.mem_union.mp hx with h1 | h2
          · exact mem_inNeighbors_iff.mpr (Finset.mem_filter.mp h1).2
          · exact mem_inNeighbors_iff.mpr (Finset.mem_filter.mp h2).2
      have h1 := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib] at h1
      have hPP : 3 ≤ ∑ t ∈ P, (P.filter fun x => H.adj x t).card := by
        have hge1 : ∀ t ∈ P, 1 ≤ (P.filter fun x => H.adj x t).card := fun t ht => by
          rw [hPeqT] at ht ⊢
          rcases mem_triVerts_iff.mp ht with ⟨j, rfl⟩
          have hstep : H.adj (s₀ i₀ (j - 1)) (s₀ i₀ j) := by
            have h := (hC.hvalid s₀ hs₀).2 i₀ (j - 1)
            have hw : (j - 1 : Fin 3) + 1 = j := by fin_cases j <;> decide
            rwa [hw] at h
          exact Finset.card_pos.mpr ⟨s₀ i₀ (j - 1),
            Finset.mem_filter.mpr ⟨mem_triVerts_iff.mpr ⟨j - 1, rfl⟩, hstep⟩⟩
        calc 3 = ∑ _t ∈ P, 1 := by simp [hP3]
          _ ≤ ∑ t ∈ P, (P.filter fun x => H.adj x t).card := Finset.sum_le_sum hge1
      have hWP : 2 * W.card ≤ ∑ t ∈ P, (W.filter fun w => H.adj w t).card := by
        rw [sum_inDeg_eq_sum_outDeg_on H W P]
        calc 2 * W.card = ∑ _w ∈ W, 2 := by simp [mul_comm]
          _ ≤ ∑ w ∈ W, (P.filter fun t => H.adj w t).card := Finset.sum_le_sum fun w hw => by
              rcases Finset.mem_biUnion.mp hw with ⟨p, hpC, hwp⟩
              obtain ⟨s, hs, _, _, _, hw322, _, _, _, _⟩ := hC.exists_entry_step hCE hpC hwp
              have hTeq : triVerts s i₀ = P := by
                rw [hPeqT]; ext x; simp only [mem_triVerts_iff]
                constructor <;> rintro ⟨j, rfl⟩
                · obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₀, j)).mp (hi₀ j)
                  exact ⟨j, (hy s₀ hs₀).trans (hy s hs).symm⟩
                · obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₀, j)).mp (hi₀ j)
                  exact ⟨j, (hy s hs).trans (hy s₀ hs₀).symm⟩
              obtain ⟨i₁, hi₁3, hi₁2⟩ := hw322.2.2
              have hge2 : 2 ≤ triHitCount H s w i₀ := by
                by_cases h : i₀ = i₁; · rw [h, hi₁3]; omega
                · rw [hi₁2 i₀ h]
              simpa [triHitCount, hTeq] using hge2
      omega
    have hsumW : 7 * W.card ≤ ∑ w ∈ W, inDeg H w := by
      calc 7 * W.card = ∑ _w ∈ W, 7 := by simp [mul_comm]
        _ ≤ ∑ w ∈ W, inDeg H w := Finset.sum_le_sum fun w hw => hC.W_inDeg_ge_seven hCE hw
    have htot : (∑ t ∈ P, inDeg H t) + (∑ w ∈ W, inDeg H w) = 7 * N := by
      rw [← Finset.sum_union hPW_disj, hPW_univ, hsum7N]
    have hN_eq : 3 + W.card = N := by
      have h := Finset.card_union_of_disjoint hPW_disj
      rw [hPW_univ, Finset.card_univ, Fintype.card_fin, hP3] at h
      omega
    have hN15 := hCE.card_ge_fifteen
    omega
  · -- Subcase (i): No triangle is fully fixed; every `x ∈ P` lies on a repeated triangle edge
    -- (so `inDeg H x ≥ 8`), every `w ∈ W` has `inDeg H w ≥ 7`, and at least one vertex has `≥ 9`.
    push Not at hfull
    have hin_ge7 : ∀ x : Fin N, 7 ≤ inDeg H x := by
      intro x
      rcases Finset.mem_union.mp (hPW_univ ▸ Finset.mem_univ x) with hxP | hxW
      · rcases Finset.mem_biUnion.mp hxP with ⟨p, hpF, hxp⟩
        obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff p).mp hpF
        rcases IsTerminalExchangeSCC.mem_occSet_iff.mp hxp with ⟨s₁, hs₁, h1⟩
        have hx_eq : ∀ s ∈ C, s p.1 p.2 = x := fun s hs => (hy s hs).trans ((hy s₁ hs₁).symm.trans h1)
        obtain ⟨j_ch, hj_notF⟩ := hfull p.1
        have hj_ch : (p.1, j_ch) ∈ changePos C := (hC.fixedPos_or_changePos (p.1, j_ch)).resolve_left hj_notF
        obtain ⟨w₁, hw₁⟩ := hC.occSet_nonempty (p.1, j_ch)
        obtain ⟨s, hs, s', hs', t, hsw, hsw₁, hs'eq, _, _, _, _⟩ := hC.exists_departure_step hCE hj_ch hw₁
        have ht_ne : t ≠ w₁ := fun h => swap322_ne hsw (by
          funext a b; rw [hs'eq]; dsimp only [replacePos]; split_ifs with hab
          · rw [hab.1, hab.2, h, hsw₁]
          · rfl)
        have htri₁ := isLabDisjTriple_tri_isDirTriangle (hC.hvalid s hs) p.1 (j_ch + 1)
        have htri₂ := isLabDisjTriple_tri_isDirTriangle (hC.hvalid s' hs') p.1 (j_ch + 1)
        have h1_eq : s' p.1 (j_ch + 1) = s p.1 (j_ch + 1) := by
          simp [hs'eq, replacePos, fin3_add_one_ne j_ch]
        have h2_eq : s' p.1 ((j_ch + 1) + 1) = s p.1 ((j_ch + 1) + 1) := by
          rw [fin3_add_one_add_one]; simp [hs'eq, replacePos, fin3_add_two_ne j_ch]
        have h3_s : s p.1 ((j_ch + 1) + 2) = w₁ := by rw [fin3_add_one_add_two, hsw₁]
        have h3_s' : s' p.1 ((j_ch + 1) + 2) = t := by simp [fin3_add_one_add_two, hs'eq, replacePos]
        rw [h3_s] at htri₁
        rw [h1_eq, h2_eq, h3_s'] at htri₂
        have ⟨h9, h8⟩ := repeated_triangle_edge_inDeg hCE hallY htri₁ htri₂ ht_ne.symm
        have hp2_ne : p.2 ≠ j_ch := fun h => hj_notF (h ▸ hpF)
        have hcases : p.2 = j_ch + 1 ∨ p.2 = (j_ch + 1) + 1 := by
          rw [fin3_add_one_add_one]; exact fin3_eq_add_one_or_add_two hp2_ne
        rcases hcases with h | h
        · rw [← hx_eq s hs, h]; omega
        · rw [← hx_eq s hs, h]; omega
      · exact hC.W_inDeg_ge_seven hCE hxW
    -- Pick ANY changing position to get a vertex with `inDeg ≥ 9`.
    obtain ⟨p₀, hp₀C⟩ := hC.changePos_nonempty
    obtain ⟨w₁, hw₁⟩ := hC.occSet_nonempty p₀
    obtain ⟨s, hs, s', hs', t, hsw, hsw₁, hs'eq, _, _, _, _⟩ := hC.exists_departure_step hCE hp₀C hw₁
    have ht_ne : t ≠ w₁ := fun h => swap322_ne hsw (by
      funext a b; rw [hs'eq]; dsimp only [replacePos]; split_ifs with hab
      · rw [hab.1, hab.2, h, hsw₁]
      · rfl)
    have htri₁ := isLabDisjTriple_tri_isDirTriangle (hC.hvalid s hs) p₀.1 (p₀.2 + 1)
    have htri₂ := isLabDisjTriple_tri_isDirTriangle (hC.hvalid s' hs') p₀.1 (p₀.2 + 1)
    have h1_eq : s' p₀.1 (p₀.2 + 1) = s p₀.1 (p₀.2 + 1) := by
      simp [hs'eq, replacePos, fin3_add_one_ne p₀.2]
    have h2_eq : s' p₀.1 ((p₀.2 + 1) + 1) = s p₀.1 ((p₀.2 + 1) + 1) := by
      rw [fin3_add_one_add_one]; simp [hs'eq, replacePos, fin3_add_two_ne p₀.2]
    rw [fin3_add_one_add_two, hsw₁] at htri₁
    rw [h1_eq, h2_eq, fin3_add_one_add_two, show s' p₀.1 p₀.2 = t by simp [hs'eq, replacePos]] at htri₂
    have h9 := (repeated_triangle_edge_inDeg hCE hallY htri₁ htri₂ ht_ne.symm).1
    set u₀ := s p₀.1 (p₀.2 + 1)
    have hgt : 7 * N < ∑ x : Fin N, inDeg H x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
      have hrest : 7 * (N - 1) ≤ ∑ x ∈ Finset.univ.erase u₀, inDeg H x := by
        calc 7 * (N - 1) = ∑ _x ∈ Finset.univ.erase u₀, 7 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ,
                Fintype.card_fin, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ Finset.univ.erase u₀, inDeg H x := Finset.sum_le_sum fun x _ => hin_ge7 x
      have hpos := hCE.n_pos
      omega
    omega

/-- **Round 6 Theorem 9 (Case `|P| = 4`):**
No nontrivial terminal `(3, 2, 2)` exchange SCC has exactly `4` fixed positions. -/
theorem no_terminal_scc_fixed_four {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    (hP4 : (fixedVerts C).card = 4) : False := by
  set P := fixedVerts C
  set W := changeVerts C
  set S := outsideVerts C
  have hPW_disj : Disjoint P W := hC.fixedVerts_disjoint_changeVerts
  -- `W` has `δ⁺ ≥ 3`, hence two disjoint cycles `CW₁, CW₂ ⊆ W`.
  have : Nonempty {v : Fin N // v ∈ W} := by obtain ⟨w, hw⟩ := hC.changeVerts_nonempty; exact ⟨⟨w, hw⟩⟩
  have hWdeg3 : ∀ w : {v : Fin N // v ∈ W}, 3 ≤ outDeg (H.induce W) w := fun w => by
    rw [outDeg_induce_eq_filter_card]
    have hsp : (W.filter fun u => H.adj w.1 u).card + (P.filter fun u => H.adj w.1 u).card = 7 :=
      hC.W_outDeg_add_P_eq_seven hCE w.2
    have hPle : (P.filter fun u => H.adj w.1 u).card ≤ P.card := Finset.card_filter_le _ _
    omega
  obtain ⟨CW₁, CW₂, hCW₁, hCW₂, hCW₁W, hCW₂W, hCW_disj⟩ :=
    exists_two_disjoint_induced_of_hasTwo (hasDisjointDirCycles_two_of_minOutDeg_ge_three (H.induce W) hWdeg3)
  have hSacyc : AcyclicOn H S := hC.outsideVerts_acyclic hCE
  -- Claim: every `s ∈ S` receives from at least `3` vertices of `P`.
  have hS_inP3 : ∀ s ∈ S, 3 ≤ (P.filter fun p => H.adj p s).card := by
    by_cases hSP : ∃ s ∈ S, ∃ t ∈ P, H.adj s t
    · obtain ⟨s₀, hs₀S, ⟨t, htP, hs₀t⟩, hs₀_early⟩ :=
        exists_earliest_on_acyclic hSacyc (P := fun x => ∃ p ∈ P, H.adj x p) hSP
      obtain ⟨Cs₀, hCs₀_ind, hCs₀_in⟩ := minCEK4_inCycle hCE s₀
      have hCs₀_PS : ∀ u ∈ Cs₀, u ∈ P ∨ u ∈ S := fun u hu => by
        by_cases huP : u ∈ P; · exact Or.inl huP
        · by_cases huW : u ∈ W
          · exact False.elim (hC.no_W_to_S hCE huW hs₀S (hCs₀_in u hu))
          · exact Or.inr (mem_outsideVerts_of_not_mem huP huW)
      have hexP : ∃ p ∈ Cs₀, p ∈ P := by
        by_contra hnoP; push Not at hnoP
        exact acyclicOn_iff_no_dirCycle_in.mp hSacyc Cs₀ hCs₀_ind.1 fun u hu =>
          (hCs₀_PS u hu).resolve_left (hnoP u hu)
      have hCs₀_P : ∀ u ∈ Cs₀, u ∈ P := by
        intro u hu; by_contra hu_notP
        obtain ⟨p₁, hp₁c, hp₁P⟩ := hexP
        obtain ⟨x, hxc, y, hyc, hxy, hx_notP, hyP⟩ :=
          dicycle_exists_arc_crossing hCs₀_ind.1 (P := fun v => v ∉ P) hu hu_notP hp₁c (not_not.mpr hp₁P)
        exact hs₀_early x ((hCs₀_PS x hxc).resolve_left hx_notP) (hCs₀_in x hxc) ⟨y, not_not.mp hyP, hxy⟩
      let K : Finset (Fin N) := P.erase t
      have hK3 : K.card = 3 := by rw [Finset.card_erase_of_mem htP, hP4]
      have hCs₀_subK : Cs₀.toFinset ⊆ K := fun u hu =>
        Finset.mem_erase.mpr ⟨fun hut => hCE.oriented s₀ t hs₀t (hut ▸ hCs₀_in u (List.mem_toFinset.mp hu)),
          hCs₀_P u (List.mem_toFinset.mp hu)⟩
      have hCs₀_eqK : Cs₀.toFinset = K := Finset.eq_of_subset_of_card_le hCs₀_subK
        (by rw [List.toFinset_card_of_nodup hCs₀_ind.1.choose_spec.1, hK3]
            exact oriented_dicycle_length_ge_three hCE.oriented hCs₀_ind.1)
      -- No `t → K`.
      have hno_tK : ∀ k ∈ K, ¬ H.adj t k := by
        intro k hk htk
        have hks₀ : H.adj k s₀ := hCs₀_in k (List.mem_toFinset.mp (hCs₀_eqK.symm ▸ hk))
        have htri := isDirTriangle_of_adj hs₀t htk hks₀
        have h5 := minCEK4_univPreds_triangle_ge_five hCE htri
        have hUsubP : univPreds H {s₀, t, k} ⊆ P := by
          intro z hz
          have hzs₀ : H.adj z s₀ := (mem_univPreds_iff.mp hz) s₀ (by simp)
          have hzt : H.adj z t := (mem_univPreds_iff.mp hz) t (by simp)
          by_cases hzP : z ∈ P; · exact hzP
          · by_cases hzW : z ∈ W
            · exact False.elim (hC.no_W_to_S hCE hzW hs₀S hzs₀)
            · exact False.elim (hs₀_early z (mem_outsideVerts_of_not_mem hzP hzW) hzs₀ ⟨t, htP, hzt⟩)
        have hle := Finset.card_le_card hUsubP
        omega
      -- Every cycle inside `P ∪ S` must meet `K` (else `4` disjoint cycles with `Cs₀, CW₁, CW₂`).
      have hmeets_K : ∀ cy : List (Fin N), IsDirCycle H cy → (∀ v ∈ cy, v ∈ P ∨ v ∈ S) →
          ∃ k ∈ cy, k ∈ K := by
        intro cy hcy hcyPS
        by_contra hnoK; push Not at hnoK
        refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad hcy hCs₀_ind.1 hCW₁.1 hCW₂.1
          ?_ ?_ ?_ ?_ ?_ hCW_disj)
        all_goals intro v h1 h2
        · exact hnoK v h1 (hCs₀_eqK ▸ List.mem_toFinset.mpr h2)
        · rcases hcyPS v h1 with hP | hS
          · exact Finset.disjoint_left.mp hPW_disj hP (hCW₁W v h2)
          · exact (Finset.mem_sdiff.mp hS).2 (Finset.mem_union_right _ (hCW₁W v h2))
        · rcases hcyPS v h1 with hP | hS
          · exact Finset.disjoint_left.mp hPW_disj hP (hCW₂W v h2)
          · exact (Finset.mem_sdiff.mp hS).2 (Finset.mem_union_right _ (hCW₂W v h2))
        · exact Finset.disjoint_left.mp hPW_disj (hCs₀_P v h1) (hCW₁W v h2)
        · exact Finset.disjoint_left.mp hPW_disj (hCs₀_P v h1) (hCW₂W v h2)
      -- No `S → K`.
      have hno_SK : ∀ u ∈ S, ∀ k ∈ K, ¬ H.adj u k := by
        by_contra hex; push Not at hex
        obtain ⟨u, huS, ⟨k₀, hk₀K, huk₀⟩, hu_early⟩ :=
          exists_earliest_on_acyclic hSacyc (P := fun x => ∃ k ∈ K, H.adj x k) hex
        obtain ⟨Cu, hCu_ind, hCu_in⟩ := minCEK4_inCycle hCE u
        have hCu_PS : ∀ x ∈ Cu, x ∈ P ∨ x ∈ S := fun x hx => by
          by_cases hxP : x ∈ P; · exact Or.inl hxP
          · by_cases hxW : x ∈ W
            · exact False.elim (hC.no_W_to_S hCE hxW huS (hCu_in x hx))
            · exact Or.inr (mem_outsideVerts_of_not_mem hxP hxW)
        obtain ⟨k₁, hk₁c, hk₁K⟩ := hmeets_K Cu hCu_ind.1 hCu_PS
        have hCu_K : ∀ x ∈ Cu, x ∈ K := by
          intro x hx; by_contra hx_notK
          obtain ⟨a, hac, b, hbc, hab, ha_notK, hbK⟩ :=
            dicycle_exists_arc_crossing hCu_ind.1 (P := fun v => v ∉ K) hx hx_notK hk₁c (not_not.mpr hk₁K)
          rcases hCu_PS a hac with haP | haS
          · have hat : a = t := by
              by_contra hne; exact ha_notK (Finset.mem_erase.mpr ⟨hne, haP⟩)
            exact hno_tK b (not_not.mp hbK) (hat ▸ hab)
          · exact hu_early a haS (hCu_in a hac) ⟨b, not_not.mp hbK, hab⟩
        have hCu_eqK : Cu.toFinset = K := Finset.eq_of_subset_of_card_le
          (fun x hx => hCu_K x (List.mem_toFinset.mp hx))
          (by rw [List.toFinset_card_of_nodup hCu_ind.1.choose_spec.1, hK3]
              exact oriented_dicycle_length_ge_three hCE.oriented hCu_ind.1)
        exact hCE.oriented u k₀ huk₀ (hCu_in k₀ (List.mem_toFinset.mp (hCu_eqK.symm ▸ hk₀K)))
      -- Every `s ∈ S` has `C_s = K`, hence receives from all `3` vertices of `K ⊆ P`.
      intro s hsS
      obtain ⟨Cs, hCs_ind, hCs_in⟩ := minCEK4_inCycle hCE s
      have hCs_PS : ∀ x ∈ Cs, x ∈ P ∨ x ∈ S := fun x hx => by
        by_cases hxP : x ∈ P; · exact Or.inl hxP
        · by_cases hxW : x ∈ W
          · exact False.elim (hC.no_W_to_S hCE hxW hsS (hCs_in x hx))
          · exact Or.inr (mem_outsideVerts_of_not_mem hxP hxW)
      obtain ⟨k₁, hk₁c, hk₁K⟩ := hmeets_K Cs hCs_ind.1 hCs_PS
      have hCs_K : ∀ x ∈ Cs, x ∈ K := by
        intro x hx; by_contra hx_notK
        obtain ⟨a, hac, b, hbc, hab, ha_notK, hbK⟩ :=
          dicycle_exists_arc_crossing hCs_ind.1 (P := fun v => v ∉ K) hx hx_notK hk₁c (not_not.mpr hk₁K)
        rcases hCs_PS a hac with haP | haS
        · have hat : a = t := by
            by_contra hne; exact ha_notK (Finset.mem_erase.mpr ⟨hne, haP⟩)
          exact hno_tK b (not_not.mp hbK) (hat ▸ hab)
        · exact hno_SK a haS b (not_not.mp hbK) hab
      have hsub : Cs.toFinset ⊆ P.filter fun p => H.adj p s := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hCs_K x (List.mem_toFinset.mp hx)),
          hCs_in x (List.mem_toFinset.mp hx)⟩
      have hle := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hCs_ind.1.choose_spec.1] at hle
      exact (oriented_dicycle_length_ge_three hCE.oriented hCs_ind.1).trans hle
    · -- Zero `S → P`: every `C_s` lies in `P`.
      push Not at hSP
      intro s hsS
      obtain ⟨Cs, hCs_ind, hCs_in⟩ := minCEK4_inCycle hCE s
      have hCs_PS : ∀ x ∈ Cs, x ∈ P ∨ x ∈ S := fun x hx => by
        by_cases hxP : x ∈ P; · exact Or.inl hxP
        · by_cases hxW : x ∈ W
          · exact False.elim (hC.no_W_to_S hCE hxW hsS (hCs_in x hx))
          · exact Or.inr (mem_outsideVerts_of_not_mem hxP hxW)
      have hexP : ∃ p ∈ Cs, p ∈ P := by
        by_contra hnoP; push Not at hnoP
        exact acyclicOn_iff_no_dirCycle_in.mp hSacyc Cs hCs_ind.1 fun u hu =>
          (hCs_PS u hu).resolve_left (hnoP u hu)
      have hCs_P : ∀ x ∈ Cs, x ∈ P := by
        intro x hx; by_contra hx_notP
        obtain ⟨p₁, hp₁c, hp₁P⟩ := hexP
        obtain ⟨a, hac, b, hbc, hab, ha_notP, hbP⟩ :=
          dicycle_exists_arc_crossing hCs_ind.1 (P := fun v => v ∉ P) hx hx_notP hp₁c (not_not.mpr hp₁P)
        exact hSP a ((hCs_PS a hac).resolve_left ha_notP) b (not_not.mp hbP) hab
      have hsub : Cs.toFinset ⊆ P.filter fun p => H.adj p s := fun x hx =>
        Finset.mem_filter.mpr ⟨hCs_P x (List.mem_toFinset.mp hx), hCs_in x (List.mem_toFinset.mp hx)⟩
      have hle := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hCs_ind.1.choose_spec.1] at hle
      exact (oriented_dicycle_length_ge_three hCE.oriented hCs_ind.1).trans hle
  -- Final blow via Round 7 Lemma 1: pick an earliest `s → w` (`s ∈ S, w ∈ W`).
  obtain ⟨u₀, hu₀S, w, hwW, hu₀w⟩ := hC.exists_arc_S_to_W_of_fixed_ge_four hCE hP4.ge
  obtain ⟨u, huS, _, _, _, _, hno_tri, _⟩ := hC.earliest_arc_S_to_W hCE hwW ⟨u₀, hu₀S, hu₀w⟩
  have h3 := hS_inP3 u huS
  have hmiss2 : (P \ outNeighbors H w).card ≤ 2 := hC.W_miss_P_le_two hCE hwW
  have hhit2 : 2 ≤ (P.filter fun p => H.adj w p).card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => H.adj w p)
    have hmiss_eq : (P.filter fun p => ¬ H.adj w p) = P \ outNeighbors H w := by
      ext p; simp [mem_outNeighbors_iff]
    rw [hmiss_eq] at hsum; omega
  have hinter_pos : 0 < ((P.filter fun p => H.adj p u) ∩ (P.filter fun p => H.adj w p)).card := by
    have hu := Finset.card_union_add_card_inter (P.filter fun p => H.adj p u) (P.filter fun p => H.adj w p)
    have hsub : (P.filter fun p => H.adj p u) ∪ (P.filter fun p => H.adj w p) ⊆ P :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hinter_pos
  obtain ⟨hp1, hp2⟩ := Finset.mem_inter.mp hp
  exact hno_tri p (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2

/-- **Round 6 Theorem 9 (Two Fully Fixed Triangles `(3, 3, *)`):**
No nontrivial terminal `(3, 2, 2)` exchange SCC has two fully fixed triangles. -/
theorem no_terminal_scc_two_fixed_triangles {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {i₁ i₂ : Fin 3} (hne : i₁ ≠ i₂)
    (hi₁ : ∀ j : Fin 3, (i₁, j) ∈ fixedPos C) (hi₂ : ∀ j : Fin 3, (i₂, j) ∈ fixedPos C) :
    False := by
  obtain ⟨s₀, hs₀⟩ := hC.nonempty
  obtain ⟨p, hpC⟩ := hC.changePos_nonempty
  obtain ⟨c, hc, hc_occ⟩ := hC.occSet_has_cycle hCE hpC
  obtain ⟨K, hK_ind, hK_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc
  have hK_W : ∀ v ∈ K, v ∈ changeVerts C := fun v hv =>
    Finset.mem_biUnion.mpr ⟨p, hpC, hc_occ v (hK_sub v hv)⟩
  obtain ⟨C', hC'_cyc, hC'_prop⟩ :=
    external_predecessor_cycle_of_induced hCE.oriented hCE.arc_dominated hK_ind
  have hno_from_T : ∀ (i : Fin 3), (∀ j : Fin 3, (i, j) ∈ fixedPos C) →
      ∀ v ∈ triVerts s₀ i, ∀ w ∈ changeVerts C, ¬ H.adj v w := by
    intro i hi v hv w hw hvw
    rcases mem_triVerts_iff.mp hv with ⟨j, rfl⟩
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i, j)).mp (hi j)
    have hf : ∀ s ∈ C, s i j = s₀ i j := fun s hs => (hy s hs).trans (hy s₀ hs₀).symm
    have hemp := (hC.fixed_outNbr_inter_W hCE hf).1 (hi (j + 1))
    have hmem : w ∈ outNeighbors H (s₀ i j) ∩ changeVerts C :=
      Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr hvw, hw⟩
    rw [hemp] at hmem; simp at hmem
  have hT_P : ∀ (i : Fin 3), (∀ j : Fin 3, (i, j) ∈ fixedPos C) →
      triVerts s₀ i ⊆ fixedVerts C := fun i hi x hx => by
    rcases mem_triVerts_iff.mp hx with ⟨j, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨(i, j), hi j, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
  refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
    (isLabDisjTriple_tri_isDirTriangle (hC.hvalid s₀ hs₀) i₁ 0).isDirCycle
    (isLabDisjTriple_tri_isDirTriangle (hC.hvalid s₀ hs₀) i₂ 0).isDirCycle
    hK_ind.1 hC'_cyc ?_ ?_ ?_ ?_ ?_ ?_)
  · intro v h1 h2
    exact Finset.disjoint_left.mp (isLabDisjTriple_triVerts_disjoint (hC.hvalid s₀ hs₀) hne)
      (by rw [triVerts_eq_triple s₀ i₁ 0]; simpa using h1)
      (by rw [triVerts_eq_triple s₀ i₂ 0]; simpa using h2)
  · intro v h1 hK
    exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
      (hT_P i₁ hi₁ (by rw [triVerts_eq_triple s₀ i₁ 0]; simpa using h1)) (hK_W v hK)
  · intro v h1 hC'
    obtain ⟨_, w, hwK, hvw⟩ := hC'_prop v hC'
    exact hno_from_T i₁ hi₁ v (by rw [triVerts_eq_triple s₀ i₁ 0]; simpa using h1) w (hK_W w hwK) hvw
  · intro v h2 hK
    exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
      (hT_P i₂ hi₂ (by rw [triVerts_eq_triple s₀ i₂ 0]; simpa using h2)) (hK_W v hK)
  · intro v h2 hC'
    obtain ⟨_, w, hwK, hvw⟩ := hC'_prop v hC'
    exact hno_from_T i₂ hi₂ v (by rw [triVerts_eq_triple s₀ i₂ 0]; simpa using h2) w (hK_W w hwK) hvw
  · exact fun v hK hC' => (hC'_prop v hC').1 hK

/-- **Round 6 Theorem 9 (Profile `(3, 2, 0)`):**
No nontrivial terminal `(3, 2, 2)` exchange SCC has fixed-position profile `(3, 2, 0)`. -/
theorem no_terminal_scc_profile_320 {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {i₀ i₁ i₂ j₁ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hi₀ : ∀ j : Fin 3, (i₀, j) ∈ fixedPos C)
    (hr_fix : (i₁, j₁) ∈ fixedPos C) (hf_fix : (i₁, j₁ + 1) ∈ fixedPos C)
    (ha_chg : (i₁, j₁ + 2) ∈ changePos C)
    (hi₂ : ∀ j : Fin 3, (i₂, j) ∈ changePos C) : False := by
  obtain ⟨s₀, hs₀⟩ := hC.nonempty
  set P := fixedVerts C
  set W := changeVerts C
  set S := outsideVerts C
  set r := s₀ i₁ j₁
  set f := s₀ i₁ (j₁ + 1)
  set A := occSet C (i₁, j₁ + 2)
  set L := W \ A
  have hr_eq : ∀ s ∈ C, s i₁ j₁ = r := fun s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₁, j₁)).mp hr_fix
    exact (hy s hs).trans (hy s₀ hs₀).symm
  have hf_eq : ∀ s ∈ C, s i₁ (j₁ + 1) = f := fun s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₁, j₁ + 1)).mp hf_fix
    exact (hy s hs).trans (hy s₀ hs₀).symm
  have hT_eq : ∀ j : Fin 3, ∀ s ∈ C, s i₀ j = s₀ i₀ j := fun j s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₀, j)).mp (hi₀ j)
    exact (hy s hs).trans (hy s₀ hs₀).symm
  have hj1_wrap : (j₁ + 1 : Fin 3) + 1 = j₁ + 2 := by fin_cases j₁ <;> decide
  have hf_outW : outNeighbors H f ∩ W = A := by
    have := (hC.fixed_outNbr_inter_W hCE hf_eq).2 (by rwa [hj1_wrap])
    rwa [hj1_wrap] at this
  have hA_le7 : A.card ≤ 7 := by
    have := hC.occSet_card_le_seven_of_fixed_pred hCE hf_eq (by rwa [hj1_wrap])
    rwa [hj1_wrap] at this
  have hP_eq : P = triVerts s₀ i₀ ∪ {r, f} := by
    ext x; simp only [P, fixedVerts, Finset.mem_biUnion, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, mem_triVerts_iff]
    constructor
    · rintro ⟨⟨a, b⟩, habF, hx⟩
      rcases IsTerminalExchangeSCC.mem_occSet_iff.mp hx with ⟨s, hs, rfl⟩
      by_cases ha0 : a = i₀
      · subst ha0; exact Or.inl ⟨b, (hT_eq b s hs).symm⟩
      · have ha1 : a = i₁ := by
          by_contra hne
          have ha2 : a = i₂ := fin3_third_eq h01 h02 h12 ha0 hne
          exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) habF (ha2 ▸ hi₂ b)
        subst ha1
        have hb : b = j₁ ∨ b = j₁ + 1 := by
          by_contra hno; push Not at hno
          have hb2 : b = j₁ + 2 := fin3_eq_add_two_of_ne hno.1 hno.2
          exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) habF (hb2 ▸ ha_chg)
        rcases hb with rfl | rfl
        · exact Or.inr (Or.inl (hr_eq s hs))
        · exact Or.inr (Or.inr (hf_eq s hs))
    · rintro (⟨j, rfl⟩ | rfl | rfl)
      · exact ⟨(i₀, j), hi₀ j, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
      · exact ⟨(i₁, j₁), hr_fix, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
      · exact ⟨(i₁, j₁ + 1), hf_fix, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
  -- Only `f` among `P` sends to `W`, so `I(x) ∩ P = ∅` and `S ⊬ x` for all `x ∈ L`.
  have hL_noP_in : ∀ x ∈ L, P ∩ inNeighbors H x = ∅ := by
    intro x hxL
    obtain ⟨hxW, hxnotA⟩ := Finset.mem_sdiff.mp hxL
    ext p; simp only [Finset.mem_inter, mem_inNeighbors_iff, Finset.notMem_empty, iff_false, not_and]
    intro hpP hpx
    rw [hP_eq] at hpP
    rcases Finset.mem_union.mp hpP with hpT | hprf
    · rcases mem_triVerts_iff.mp hpT with ⟨j, rfl⟩
      have hemp := (hC.fixed_outNbr_inter_W hCE (hT_eq j)).1 (hi₀ (j + 1))
      have hm : x ∈ outNeighbors H (s₀ i₀ j) ∩ W := Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr hpx, hxW⟩
      rw [hemp] at hm; simp at hm
    · rcases Finset.mem_insert.mp hprf with rfl | hpf
      · have hemp := (hC.fixed_outNbr_inter_W hCE hr_eq).1 hf_fix
        have hm : x ∈ outNeighbors H r ∩ W := Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr hpx, hxW⟩
        rw [hemp] at hm; simp at hm
      · rw [Finset.mem_singleton.mp hpf] at hpx
        exact hxnotA (hf_outW ▸ Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr hpx, hxW⟩)
  have hL_noS_in : ∀ x ∈ L, ∀ u ∈ S, ¬ H.adj u x := fun x hxL =>
    hC.no_S_to_W_of_P_inNbr_empty hCE (Finset.mem_sdiff.mp hxL).1 (hL_noP_in x hxL)
  -- Every `x ∈ L` has `d^-_W(x) ≥ 7`.
  have hL_inW7 : ∀ x ∈ L, 7 ≤ (W.filter fun w => H.adj w x).card := by
    intro x hxL
    have h7 := hC.W_inDeg_ge_seven hCE (Finset.mem_sdiff.mp hxL).1
    have hsub : inNeighbors H x ⊆ W.filter fun w => H.adj w x := by
      intro u hu
      have hux : H.adj u x := mem_inNeighbors_iff.mp hu
      refine Finset.mem_filter.mpr ⟨?_, hux⟩
      by_cases huW : u ∈ W; · exact huW
      · by_cases huP : u ∈ P
        · have hm : u ∈ P ∩ inNeighbors H x := Finset.mem_inter.mpr ⟨huP, hu⟩
          rw [hL_noP_in x hxL] at hm; simp at hm
        · exact False.elim (hL_noS_in x hxL u (mem_outsideVerts_of_not_mem huP huW) hux)
    have hle := Finset.card_le_card hsub
    rw [card_inNeighbors] at hle; omega
  -- Double-count `e(W, L)`: `7 |L| ≤ 2 |L| + 3 |A|`, forcing `|L| ≤ 4`.
  have hL_out_le2 : ∀ x ∈ L, (L.filter fun y => H.adj x y).card ≤ 2 := by
    intro x hxL
    obtain ⟨hxW, hxnotA⟩ := Finset.mem_sdiff.mp hxL
    rcases Finset.mem_biUnion.mp hxW with ⟨⟨a, b⟩, habC, hx_occ⟩
    have ha2 : a = i₂ := by
      by_contra hne
      have ha1 : a = i₁ := by
        by_contra hne1
        have ha0 : a = i₀ := fin3_third_eq h12.symm h02.symm h01.symm hne hne1
        exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) (ha0 ▸ hi₀ b) habC
      subst ha1
      have hb : b = j₁ + 2 := by
        by_contra hneb
        rcases fin3_eq_or_add_one_of_ne_add_two hneb with rfl | rfl
        · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hr_fix habC
        · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hf_fix habC
      subst hb; exact hxnotA hx_occ
    subst ha2
    obtain ⟨s, hs, _, _, _, hx322, hpre, _, _, _⟩ := hC.exists_entry_step hCE habC hx_occ
    have hsub : (L.filter fun y => H.adj x y) ⊆ {s a b, s a (b + 1)} := by
      intro y hy
      obtain ⟨hyL, hxy⟩ := Finset.mem_filter.mp hy
      have hyT : y ∈ tripleVerts s := by
        by_contra hnot; exact hx322.2.1 y hnot hxy
      rcases mem_tripleVerts_iff.mp hyT with ⟨c, d, rfl⟩
      have hc2 : c = a := by
        by_contra hne
        have hynotP : s c d ∉ P := fun hP =>
          Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts hP (Finset.mem_sdiff.mp hyL).1
        by_cases hc0 : c = i₀
        · subst hc0; exact hynotP (Finset.mem_biUnion.mpr ⟨(c, d), hi₀ d,
            IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩)
        · have hc1 : c = i₁ := fin3_third_eq h02 h01 h12.symm hc0 hne
          subst hc1
          rcases hC.fixedPos_or_changePos (c, d) with hF | hCh
          · exact hynotP (Finset.mem_biUnion.mpr ⟨(c, d), hF, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩)
          · have hd : d = j₁ + 2 := by
              by_contra hned
              rcases fin3_eq_or_add_one_of_ne_add_two hned with rfl | rfl
              · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hr_fix hCh
              · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hf_fix hCh
            exact (Finset.mem_sdiff.mp hyL).2 (hd ▸ IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩)
      subst hc2
      have hd_ne : d ≠ b - 1 := fun h => hCE.oriented _ _ hpre (h ▸ hxy)
      have hd_or : d = b ∨ d = b + 1 := by
        rcases fin3_mem_three d b with h | h | h
        · exact (hd_ne h).elim
        · exact Or.inl h
        · exact Or.inr h
      rcases hd_or with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hA_out_le3 : ∀ a ∈ A, (L.filter fun y => H.adj a y).card ≤ 3 := by
    intro a haA
    obtain ⟨s, hs, _, _, _, ha322, _, _, _, _⟩ := hC.exists_entry_step hCE ha_chg haA
    have hsub : (L.filter fun y => H.adj a y) ⊆ triVerts s i₂ := by
      intro y hy
      obtain ⟨hyL, hay⟩ := Finset.mem_filter.mp hy
      have hyT : y ∈ tripleVerts s := by
        by_contra hnot; exact ha322.2.1 y hnot hay
      rcases mem_tripleVerts_iff.mp hyT with ⟨c, d, rfl⟩
      have hc2 : c = i₂ := by
        by_contra hne
        have hynotP : s c d ∉ P := fun hP =>
          Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts hP (Finset.mem_sdiff.mp hyL).1
        by_cases hc0 : c = i₀
        · subst hc0; exact hynotP (Finset.mem_biUnion.mpr ⟨(c, d), hi₀ d,
            IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩)
        · have hc1 : c = i₁ := fin3_third_eq h02 h01 h12.symm hc0 hne
          subst hc1
          rcases hC.fixedPos_or_changePos (c, d) with hF | hCh
          · exact hynotP (Finset.mem_biUnion.mpr ⟨(c, d), hF, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩)
          · have hd : d = j₁ + 2 := by
              by_contra hned
              rcases fin3_eq_or_add_one_of_ne_add_two hned with rfl | rfl
              · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hr_fix hCh
              · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hf_fix hCh
            exact (Finset.mem_sdiff.mp hyL).2 (hd ▸ IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩)
      exact hc2 ▸ mem_triVerts_iff.mpr ⟨d, rfl⟩
    exact (Finset.card_le_card hsub).trans (isLabDisjTriple_triVerts_card (hC.hvalid s hs) i₂).le
  have hA_sub_W : A ⊆ W := fun a ha => Finset.mem_biUnion.mpr ⟨(i₁, j₁ + 2), ha_chg, ha⟩
  have hW_eq_LA : W = L ∪ A := by
    ext x; simp only [L, Finset.mem_union, Finset.mem_sdiff]; exact ⟨fun h => by tauto, fun h => h.elim And.left (fun ha => hA_sub_W ha)⟩
  have hLA_disj : Disjoint L A := Finset.sdiff_disjoint
  have hL_le4 : L.card ≤ 4 := by
    have h1 : 7 * L.card ≤ ∑ x ∈ L, (W.filter fun w => H.adj w x).card := by
      calc 7 * L.card = ∑ _x ∈ L, 7 := by simp [mul_comm]
        _ ≤ ∑ x ∈ L, (W.filter fun w => H.adj w x).card := Finset.sum_le_sum hL_inW7
    rw [sum_inDeg_eq_sum_outDeg_on H W L, hW_eq_LA, Finset.sum_union hLA_disj] at h1
    have h2 : ∑ x ∈ L, (L.filter fun y => H.adj x y).card ≤ 2 * L.card := by
      calc ∑ x ∈ L, (L.filter fun y => H.adj x y).card ≤ ∑ _x ∈ L, 2 := Finset.sum_le_sum hL_out_le2
        _ = 2 * L.card := by simp [mul_comm]
    have h3 : ∑ a ∈ A, (L.filter fun y => H.adj a y).card ≤ 3 * A.card := by
      calc ∑ a ∈ A, (L.filter fun y => H.adj a y).card ≤ ∑ _a ∈ A, 3 := Finset.sum_le_sum hA_out_le3
        _ = 3 * A.card := by simp [mul_comm]
    omega
  -- Every `x ∈ L` receives from `A`, hence misses `f` (else `(f, z, x)` has `U ⊆ L`, `|L| ≤ 4 < 5`).
  have hL_miss_f : ∀ x ∈ L, ¬ H.adj x f := by
    intro x hxL hxf
    have h7 := hL_inW7 x hxL
    have hex_A : ∃ z ∈ A, H.adj z x := by
      by_contra hno; push Not at hno
      have hsub : (W.filter fun w => H.adj w x) ⊆ L.erase x := fun w hw => by
        obtain ⟨hwW, hwx⟩ := Finset.mem_filter.mp hw
        refine Finset.mem_erase.mpr ⟨fun h => H.loopless x (h ▸ hwx), ?_⟩
        exact Finset.mem_sdiff.mpr ⟨hwW, fun hwA => hno w hwA hwx⟩
      have hle := (Finset.card_le_card hsub).trans (Finset.card_erase_le)
      omega
    obtain ⟨z, hzA, hzx⟩ := hex_A
    have hfz : H.adj f z := mem_outNeighbors_iff.mp (Finset.mem_inter.mp (hf_outW.symm ▸ hzA)).1
    have htri := isDirTriangle_of_adj hfz hzx hxf
    have h5 := minCEK4_univPreds_triangle_ge_five hCE htri
    have hUsubL : univPreds H {f, z, x} ⊆ L := by
      intro u hu
      have huf : H.adj u f := (mem_univPreds_iff.mp hu) f (by simp)
      have hux : H.adj u x := (mem_univPreds_iff.mp hu) x (by simp)
      have huW : u ∈ W := by
        by_contra hu_notW
        by_cases huP : u ∈ P
        · have hm : u ∈ P ∩ inNeighbors H x := Finset.mem_inter.mpr ⟨huP, mem_inNeighbors_iff.mpr hux⟩
          rw [hL_noP_in x hxL] at hm; simp at hm
        · exact hL_noS_in x hxL u (mem_outsideVerts_of_not_mem huP hu_notW) hux
      refine Finset.mem_sdiff.mpr ⟨huW, fun huA => ?_⟩
      have hfu : H.adj f u := mem_outNeighbors_iff.mp (Finset.mem_inter.mp (hf_outW.symm ▸ huA)).1
      exact hCE.oriented f u hfu huf
    have hle := Finset.card_le_card hUsubL
    omega
  -- Every occupant of triangle `i₂` misses `f`, hence hits all `4` vertices `T ∪ {r}`!
  let Occ2 : Finset (Fin N) := occSet C (i₂, 0) ∪ occSet C (i₂, 1) ∪ occSet C (i₂, 2)
  have hOcc2_Y : ∀ w ∈ Occ2, OnTriangle H w := fun w hw => by
    have hwW : w ∈ W := by
      simp only [Occ2, Finset.mem_union] at hw
      rcases hw with (h | h) | h
      · exact Finset.mem_biUnion.mpr ⟨(i₂, 0), hi₂ 0, h⟩
      · exact Finset.mem_biUnion.mpr ⟨(i₂, 1), hi₂ 1, h⟩
      · exact Finset.mem_biUnion.mpr ⟨(i₂, 2), hi₂ 2, h⟩
    exact hC.changeVerts_onTriangle hwW
  let Target4 : Finset (Fin N) := insert r (triVerts s₀ i₀)
  have hr_notT : r ∉ triVerts s₀ i₀ :=
    Finset.disjoint_right.mp (isLabDisjTriple_triVerts_disjoint (hC.hvalid s₀ hs₀) h01)
      (mem_triVerts_iff.mpr ⟨j₁, rfl⟩)
  have hT4_card : 4 ≤ Target4.card := by
    rw [Finset.card_insert_of_notMem hr_notT, isLabDisjTriple_triVerts_card (hC.hvalid s₀ hs₀) i₀]
  have hOcc2_hit4 : ∀ w ∈ Occ2, ∀ v ∈ Target4, H.adj w v := by
    intro w hw v hv
    have hex_j : ∃ j : Fin 3, w ∈ occSet C (i₂, j) := by
      simp only [Occ2, Finset.mem_union] at hw
      rcases hw with (h | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    obtain ⟨j, hwj⟩ := hex_j
    have hwW : w ∈ W := Finset.mem_biUnion.mpr ⟨(i₂, j), hi₂ j, hwj⟩
    have hnot_wf : ¬ H.adj w f := by
      by_cases hwA : w ∈ A
      · exact hCE.oriented f w (mem_outNeighbors_iff.mp (Finset.mem_inter.mp (hf_outW.symm ▸ hwA)).1)
      · exact hL_miss_f w (Finset.mem_sdiff.mpr ⟨hwW, hwA⟩)
    obtain ⟨s, hs, _, _, _, hw322, hpre, _, _, _⟩ := hC.exists_entry_step hCE (hi₂ j) hwj
    obtain ⟨i', j', hi'_ne, hj'_miss, hhit⟩ := isSink322_miss_spec hCE (hC.hvalid s hs) hw322 hpre
    have hmiss_f : (i', j') = (i₁, j₁ + 1) := by
      by_contra hne
      have h1 : (i₁, j₁ + 1) ≠ (i₂, j - 1) := fun h => h12 (Prod.mk.inj h).1
      exact hnot_wf (hf_eq s hs ▸ hhit i₁ (j₁ + 1) h1 (Ne.symm hne))
    rcases Finset.mem_insert.mp hv with rfl | hvT
    · have h1 : (i₁, j₁) ≠ (i₂, j - 1) := fun h => h12 (Prod.mk.inj h).1
      have h2 : (i₁, j₁) ≠ (i', j') := by
        rw [hmiss_f]; intro h; have := (Prod.mk.inj h).2; fin_cases j₁ <;> simp at this
      exact hr_eq s hs ▸ hhit i₁ j₁ h1 h2
    · rcases mem_triVerts_iff.mp hvT with ⟨k, rfl⟩
      have h1 : (i₀, k) ≠ (i₂, j - 1) := fun h => h02 (Prod.mk.inj h).1
      have h2 : (i₀, k) ≠ (i', j') := by rw [hmiss_f]; intro h; exact h01 (Prod.mk.inj h).1
      exact hT_eq k s hs ▸ hhit i₀ k h1 h2
  -- `|Occ2| ≥ 4`: take the `3` occupants of triangle `i₂` in a departure state `s` plus the replacement `t ∉ tripleVerts s`.
  obtain ⟨w₀, hw₀⟩ := hC.occSet_nonempty (i₂, 0)
  obtain ⟨s, hs, s', hs', t, _, _, hs'eq, ht322, _, _, _⟩ := hC.exists_departure_step hCE (hi₂ 0) hw₀
  have ht_notT : t ∉ triVerts s i₂ := fun h =>
    ht322.1 (by rw [tripleVerts_eq_biUnion]; exact Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ _, h⟩)
  have hsub4 : insert t (triVerts s i₂) ⊆ Occ2 := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s', hs', by simp [hs'eq, replacePos]⟩))
    · rcases mem_triVerts_iff.mp hxT with ⟨k, rfl⟩
      fin_cases k
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩))
      · exact Finset.mem_union_right _ (IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩)
  have hOcc2_ge4 : 4 ≤ Occ2.card := by
    have hle := Finset.card_le_card hsub4
    rwa [Finset.card_insert_of_notMem ht_notT, isLabDisjTriple_triVerts_card (hC.hvalid s hs) i₂] at hle
  exact minCEK4_no_K44_on_Y hCE hOcc2_Y hOcc2_ge4 hT4_card hOcc2_hit4

/-- **Round 6 Theorem 9 (Profiles `(3, 1, 1)` and `(3, 2, 1)`):**
No nontrivial terminal `(3, 2, 2)` exchange SCC has fixed-position profile `(3, 1, 1)` or
`(3, 2, 1)`. -/
theorem no_terminal_scc_profile_311_or_321 {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {i₀ i₁ i₂ j₁ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hi₀ : ∀ j : Fin 3, (i₀, j) ∈ fixedPos C)
    (hf₁_fix : (i₁, j₁) ∈ fixedPos C)
    (ha₁_chg : (i₁, j₁ + 1) ∈ changePos C) (hc₁_chg : (i₁, j₁ + 2) ∈ changePos C)
    (hi₂_case : (∃ j₂ : Fin 3, (i₂, j₂) ∈ fixedPos C ∧ (i₂, j₂ + 1) ∈ changePos C ∧ (i₂, j₂ + 2) ∈ changePos C) ∨
                (∃ j₂ : Fin 3, (i₂, j₂) ∈ fixedPos C ∧ (i₂, j₂ + 1) ∈ fixedPos C ∧ (i₂, j₂ + 2) ∈ changePos C)) :
    False := by
  obtain ⟨s₀, hs₀⟩ := hC.nonempty
  set P := fixedVerts C
  set W := changeVerts C
  set S := outsideVerts C
  set T := triVerts s₀ i₀
  have hT_eq : ∀ j : Fin 3, ∀ s ∈ C, s i₀ j = s₀ i₀ j := fun j s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₀, j)).mp (hi₀ j)
    exact (hy s hs).trans (hy s₀ hs₀).symm
  have hT_sub_P : T ⊆ P := fun x hx => by
    rcases mem_triVerts_iff.mp hx with ⟨j, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨(i₀, j), hi₀ j, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
  have hT_noW : ∀ t ∈ T, ∀ w ∈ W, ¬ H.adj t w := by
    intro t ht w hw htw
    rcases mem_triVerts_iff.mp ht with ⟨j, rfl⟩
    have hemp := (hC.fixed_outNbr_inter_W hCE (hT_eq j)).1 (hi₀ (j + 1))
    have hm : w ∈ outNeighbors H (s₀ i₀ j) ∩ W := Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr htw, hw⟩
    rw [hemp] at hm; simp at hm
  -- `|P| ≥ 5`.
  have hP5 : 5 ≤ P.card := by
    rw [hC.fixedVerts_card_eq_fixedPos_card]
    have hex2 : ∃ j₂ : Fin 3, (i₂, j₂) ∈ fixedPos C := by
      rcases hi₂_case with ⟨j₂, h, _, _⟩ | ⟨j₂, h, _, _⟩ <;> exact ⟨j₂, h⟩
    obtain ⟨j₂, hj₂⟩ := hex2
    let F5 : Finset (Fin 3 × Fin 3) :=
      {(i₀, 0), (i₀, 1), (i₀, 2), (i₁, j₁), (i₂, j₂)}
    have hsub : F5 ⊆ fixedPos C := by
      intro p hp; simp only [F5, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact hi₀ 0
      · exact hi₀ 1
      · exact hi₀ 2
      · exact hf₁_fix
      · exact hj₂
    have hcard5 : F5.card = 5 := by
      dsimp only [F5]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_pair (by intro h; exact h12 (Prod.mk.inj h).1)]
    exact hcard5 ▸ Finset.card_le_card hsub
  -- On side `i₁`: `A₁ = occSet (i₁, j₁ + 1)` and `C₁ = occSet (i₁, j₁ + 2)` are disjoint and hold cycles.
  set f₁ := s₀ i₁ j₁
  have hf₁_eq : ∀ s ∈ C, s i₁ j₁ = f₁ := fun s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₁, j₁)).mp hf₁_fix
    exact (hy s hs).trans (hy s₀ hs₀).symm
  have hA₁C₁_disj : Disjoint (occSet C (i₁, j₁ + 1)) (occSet C (i₁, j₁ + 2)) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    rcases IsTerminalExchangeSCC.mem_occSet_iff.mp h1 with ⟨s₁, hs₁, rfl⟩
    rcases IsTerminalExchangeSCC.mem_occSet_iff.mp h2 with ⟨s₂, hs₂, heq⟩
    have hfw : H.adj f₁ (s₁ i₁ (j₁ + 1)) := by rw [← hf₁_eq s₁ hs₁]; exact (hC.hvalid s₁ hs₁).2 i₁ j₁
    have hwf : H.adj (s₁ i₁ (j₁ + 1)) f₁ := by
      rw [← heq, ← hf₁_eq s₂ hs₂]
      have hw : (j₁ + 2 : Fin 3) + 1 = j₁ := by fin_cases j₁ <;> decide
      simpa [hw] using (hC.hvalid s₂ hs₂).2 i₁ (j₁ + 2)
    exact hCE.oriented _ _ hfw hwf
  obtain ⟨KA₁, hKA₁_cyc, hKA₁_in⟩ := hC.occSet_has_cycle hCE ha₁_chg
  obtain ⟨KC₁, hKC₁_cyc, hKC₁_in⟩ := hC.occSet_has_cycle hCE hc₁_chg
  have hKA₁_W : ∀ v ∈ KA₁, v ∈ W := fun v hv => Finset.mem_biUnion.mpr ⟨(i₁, j₁ + 1), ha₁_chg, hKA₁_in v hv⟩
  have hKC₁_W : ∀ v ∈ KC₁, v ∈ W := fun v hv => Finset.mem_biUnion.mpr ⟨(i₁, j₁ + 2), hc₁_chg, hKC₁_in v hv⟩
  -- `(P ∪ S) \ T` is acyclic, so every `s ∈ S` receives an arc from `T`.
  have hPST_acyc : AcyclicOn H ((P ∪ S) \ T) := by
    rw [acyclicOn_iff_no_dirCycle_in]
    intro cy hcy hcy_sub
    refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
      (isLabDisjTriple_tri_isDirTriangle (hC.hvalid s₀ hs₀) i₀ 0).isDirCycle hKA₁_cyc hKC₁_cyc hcy
      ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals intro v h1 h2
    · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
        (hT_sub_P (by dsimp only [T]; rw [triVerts_eq_triple s₀ i₀ 0]; simpa using h1)) (hKA₁_W v h2)
    · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
        (hT_sub_P (by dsimp only [T]; rw [triVerts_eq_triple s₀ i₀ 0]; simpa using h1)) (hKC₁_W v h2)
    · exact (Finset.mem_sdiff.mp (hcy_sub v h2)).2 (by dsimp only [T]; rw [triVerts_eq_triple s₀ i₀ 0]; simpa using h1)
    · exact Finset.disjoint_left.mp hA₁C₁_disj (hKA₁_in v h1) (hKC₁_in v h2)
    · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp (hcy_sub v h2)).1 with hP | hS
      · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts hP (hKA₁_W v h1)
      · exact (Finset.mem_sdiff.mp hS).2 (Finset.mem_union_right _ (hKA₁_W v h1))
    · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp (hcy_sub v h2)).1 with hP | hS
      · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts hP (hKC₁_W v h1)
      · exact (Finset.mem_sdiff.mp hS).2 (Finset.mem_union_right _ (hKC₁_W v h1))
  have hS_from_T : ∀ u ∈ S, ∃ t ∈ T, H.adj t u := by
    intro u huS
    obtain ⟨Cu, hCu_ind, hCu_in⟩ := minCEK4_inCycle hCE u
    by_contra hnoT; push Not at hnoT
    refine acyclicOn_iff_no_dirCycle_in.mp hPST_acyc Cu hCu_ind.1 fun x hx => ?_
    have hxu := hCu_in x hx
    refine Finset.mem_sdiff.mpr ⟨?_, fun hxT => hnoT x hxT hxu⟩
    by_cases hxP : x ∈ P; · exact Finset.mem_union_left _ hxP
    · by_cases hxW : x ∈ W
      · exact False.elim (hC.no_W_to_S hCE hxW huS hxu)
      · exact Finset.mem_union_right _ (mem_outsideVerts_of_not_mem hxP hxW)
  -- Any `w ∈ W` hitting all of `T` has zero incoming arcs from `S`.
  have hnoS_of_hitT : ∀ w ∈ W, (∀ t ∈ T, H.adj w t) → ∀ u ∈ S, ¬ H.adj u w := by
    intro w hwW hhitT u₀ hu₀S hu₀w
    obtain ⟨u, huS, _, _, _, _, hno_tri, _⟩ := hC.earliest_arc_S_to_W hCE hwW ⟨u₀, hu₀S, hu₀w⟩
    obtain ⟨t, htT, htu⟩ := hS_from_T u huS
    exact hno_tri t (hhitT t htT) htu
  -- On any 1-fixed side `i` (`(i, j)` fixed, `(i, j + 1), (i, j + 2)` changing), every occupant of
  -- `(i, j + 2)` has zero incoming arcs from `S`.
  have hnoS_oneFixed_c : ∀ (i j : Fin 3), i ≠ i₀ →
      (i, j) ∈ fixedPos C → (i, j + 1) ∈ changePos C → (i, j + 2) ∈ changePos C →
      ∀ w ∈ occSet C (i, j + 2), ∀ u ∈ S, ¬ H.adj u w := by
    intro i j hi0 hf_fix ha_ch hc_ch w hwc
    have hwW : w ∈ W := Finset.mem_biUnion.mpr ⟨(i, j + 2), hc_ch, hwc⟩
    by_cases hemp : P ∩ inNeighbors H w = ∅
    · exact hC.no_S_to_W_of_P_inNbr_empty hCE hwW hemp
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨hpP, hpw⟩ := Finset.mem_inter.mp hp
      have hpw_adj : H.adj p w := mem_inNeighbors_iff.mp hpw
      obtain ⟨s, hs, _, _, _, hw322, hpre, _, _, _⟩ := hC.exists_entry_step hCE hc_ch hwc
      obtain ⟨i', j', hi'_nei, _, hhit⟩ := isSink322_miss_spec hCE (hC.hvalid s hs) hw322 hpre
      have hpT_s : p ∈ tripleVerts s := (hC.tripleVerts_between_P_PW hs).1 hpP
      rcases mem_tripleVerts_iff.mp hpT_s with ⟨a, b, rfl⟩
      have ha_ne0 : a ≠ i₀ := fun h => hT_noW _ (h ▸ hT_eq b s hs ▸ mem_triVerts_iff.mpr ⟨b, rfl⟩) w hwW hpw_adj
      have ha_nei : a ≠ i := by
        intro h; subst h
        have hbj : b = j := by
          by_contra hne
          have hch : (a, b) ∈ changePos C := by
            have : b = j + 1 ∨ b = j + 2 := by fin_cases j <;> fin_cases b <;> simp_all
            rcases this with rfl | rfl; exact ha_ch; exact hc_ch
          exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts hpP
            (Finset.mem_biUnion.mpr ⟨(a, b), hch, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩)
        subst hbj
        obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (a, b)).mp hf_fix
        rcases IsTerminalExchangeSCC.mem_occSet_iff.mp hwc with ⟨s₂, hs₂, hs₂w⟩
        have hwf : H.adj w (s a b) := by
          rw [← hs₂w, (hy s hs).trans (hy s₂ hs₂).symm]
          have hwrap : (b + 2 : Fin 3) + 1 = b := by fin_cases b <;> decide
          simpa [hwrap] using (hC.hvalid s₂ hs₂).2 a (b + 2)
        exact hCE.oriented _ _ hpw_adj hwf
      have hab_eq : (a, b) = (i', j') := by
        by_contra hne
        have h1 : (a, b) ≠ (i, (j + 2) - 1) := fun h => ha_nei (Prod.mk.inj h).1
        exact hCE.oriented _ _ hpw_adj (hhit a b h1 hne)
      refine hnoS_of_hitT w hwW (fun t htT => ?_)
      rcases mem_triVerts_iff.mp htT with ⟨k, rfl⟩
      have h1 : (i₀, k) ≠ (i, (j + 2) - 1) := fun h => hi0 (Prod.mk.inj h).1.symm
      have h2 : (i₀, k) ≠ (i', j') := by rw [← hab_eq]; intro h; exact ha_ne0 (Prod.mk.inj h).1.symm
      exact hT_eq k s hs ▸ hhit i₀ k h1 h2
  -- Show EVERY `w ∈ W` has `5 ≤ d^-_W(w)` via a departure triangle avoiding `S` in its `univPreds`.
  have hW_in5 : ∀ w ∈ W, 5 ≤ (W.filter fun u => H.adj u w).card := by
    intro w hwW
    have hside1 : ∀ (i j : Fin 3), i ≠ i₀ →
        (i, j) ∈ fixedPos C → (i, j + 1) ∈ changePos C → (i, j + 2) ∈ changePos C →
        ∀ k : Fin 3, (i, k) ∈ changePos C → w ∈ occSet C (i, k) →
        5 ≤ (W.filter fun u => H.adj u w).card := by
      intro i j hi0 hf_fix ha_ch hc_ch k hk_ch hwk
      obtain ⟨s, hs, t, _, hsw, htri, hfPW, htW, hft_ne, hfU, htU, hfw, htw, _⟩ :=
        hC.W_departure_inDeg hCE hk_ch hwk
      refine hC.W_inDeg_W_ge_five_of_dep_disj_S hCE hwW htri hfPW htW hft_ne hfU htU hfw htw ?_
      rw [Finset.disjoint_left]; intro u huU huS
      have hc_mem : s i (j + 2) ∈ ({s i (k - 1), w, s i (k + 1)} : Finset (Fin N)) := by
        rw [← hsw]; rcases fin3_mem_three (j + 2) k with h | h | h <;> simp [h]
      exact hnoS_oneFixed_c i j hi0 hf_fix ha_ch hc_ch (s i (j + 2))
        (IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩) u huS
        ((mem_univPreds_iff.mp huU) _ hc_mem)
    by_cases hw1 : w ∈ occSet C (i₁, j₁ + 1)
    · exact hside1 i₁ j₁ h01.symm hf₁_fix ha₁_chg hc₁_chg (j₁ + 1) ha₁_chg hw1
    · by_cases hw2 : w ∈ occSet C (i₁, j₁ + 2)
      · exact hside1 i₁ j₁ h01.symm hf₁_fix ha₁_chg hc₁_chg (j₁ + 2) hc₁_chg hw2
      · -- `w` must lie on a changing position of triangle `i₂`.
        rcases Finset.mem_biUnion.mp hwW with ⟨⟨a, b⟩, habC, hwa⟩
        have ha2 : a = i₂ := by
          by_contra hne
          by_cases ha0 : a = i₀
          · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) (ha0 ▸ hi₀ b) habC
          · have ha1 : a = i₁ := fin3_third_eq h02 h01 h12.symm ha0 hne
            subst ha1
            have hb : b = j₁ + 1 ∨ b = j₁ + 2 := by
              by_contra hno; push Not at hno
              have hbj : b = j₁ := by
                by_contra hne_j
                rcases fin3_eq_add_one_or_add_two hne_j with h1 | h2
                · exact hno.1 h1
                · exact hno.2 h2
              exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) (hbj ▸ hf₁_fix) habC
            rcases hb with rfl | rfl; exact hw1 hwa; exact hw2 hwa
        subst ha2
        rcases hi₂_case with ⟨j₂, hf₂, ha₂, hc₂⟩ | ⟨j₂, hr₂, hf₂, ha₂⟩
        · exact hside1 a j₂ h02.symm hf₂ ha₂ hc₂ b habC hwa
        · have hb : b = j₂ + 2 := by
            by_contra hne
            rcases fin3_eq_or_add_one_of_ne_add_two hne with rfl | rfl
            · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hr₂ habC
            · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hf₂ habC
          subst hb
          obtain ⟨s, hs, t, _, hsw, htri, hfPW, htW, hft_ne, hfU, htU, hfw, htw, _⟩ :=
            hC.W_departure_inDeg hCE habC hwa
          refine hC.W_inDeg_W_ge_five_of_dep_disj_S hCE hwW htri hfPW htW hft_ne hfU htU hfw htw ?_
          rw [Finset.disjoint_left]; intro u huU huS
          obtain ⟨Cu, hCu_ind, hCu_in⟩ := minCEK4_inCycle hCE u
          have hCu_notW : ∀ x ∈ Cu, x ∉ W := fun x hx hxW =>
            hC.no_W_to_S hCE hxW huS (hCu_in x hx)
          have hsub_t : ∀ v ∈ ([s a ((j₂ + 2) - 1), w, s a ((j₂ + 2) + 1)] : List (Fin N)),
              v = s a ((j₂ + 2) - 1) ∨ v = w ∨ v = s a ((j₂ + 2) + 1) := by simp
          have hfix1 : s a ((j₂ + 2) - 1) ∈ P := Finset.mem_biUnion.mpr ⟨(a, (j₂ + 2) - 1),
            by have : (j₂ + 2 : Fin 3) - 1 = j₂ + 1 := by fin_cases j₂ <;> decide
               rw [this]; exact hf₂,
            IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩
          have hfix2 : s a ((j₂ + 2) + 1) ∈ P := Finset.mem_biUnion.mpr ⟨(a, (j₂ + 2) + 1),
            by rw [fin3_add_two_add_one]; exact hr₂,
            IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩
          refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad hCu_ind.1
            htri.isDirCycle hKA₁_cyc hKC₁_cyc
            ?_ ?_ ?_ ?_ ?_ ?_)
          all_goals intro v h1 h2
          · exact hCE.oriented u v ((mem_univPreds_iff.mp huU) v (by simpa using h2)) (hCu_in v h1)
          · exact hCu_notW v h1 (hKA₁_W v h2)
          · exact hCu_notW v h1 (hKC₁_W v h2)
          · rcases hsub_t v h1 with rfl | rfl | rfl
            · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts hfix1 (hKA₁_W _ h2)
            · exact hw1 (hKA₁_in _ h2)
            · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts hfix2 (hKA₁_W _ h2)
          · rcases hsub_t v h1 with rfl | rfl | rfl
            · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts hfix1 (hKC₁_W _ h2)
            · exact hw2 (hKC₁_in _ h2)
            · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts hfix2 (hKC₁_W _ h2)
          · exact Finset.disjoint_left.mp hA₁C₁_disj (hKA₁_in v h1) (hKC₁_in v h2)
  -- Contradiction: `5 * |W| ≤ ∑ d^-_W = ∑ d^+_W ≤ (9 - |P|) * |W| ≤ 4 * |W|`.
  have hsum_eq := sum_inDeg_eq_sum_outDeg_on H W W
  have hlb : 5 * W.card ≤ ∑ w ∈ W, (W.filter fun u => H.adj u w).card := by
    calc 5 * W.card = ∑ _w ∈ W, 5 := by simp [mul_comm]
      _ ≤ ∑ w ∈ W, (W.filter fun u => H.adj u w).card := Finset.sum_le_sum hW_in5
  have hub : ∑ w ∈ W, (W.filter fun u => H.adj w u).card ≤ 4 * W.card := by
    calc ∑ w ∈ W, (W.filter fun u => H.adj w u).card
        ≤ ∑ _w ∈ W, 4 := Finset.sum_le_sum fun w hw => by
            have hle : (W.filter fun u => H.adj w u).card ≤ 9 - P.card := hC.W_outDeg_le hCE hw; omega
      _ = 4 * W.card := by simp [mul_comm]
  have hpos : 0 < W.card := Finset.card_pos.mpr hC.changeVerts_nonempty
  omega

/-- **Round 6 Theorem 9 (Profile `(3, 2, 2)`):**
No nontrivial terminal `(3, 2, 2)` exchange SCC has fixed-position profile `(3, 2, 2)`. -/
theorem no_terminal_scc_profile_322 {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {i₀ i₁ i₂ j₁ j₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hi₀ : ∀ j : Fin 3, (i₀, j) ∈ fixedPos C)
    (hr₁ : (i₁, j₁) ∈ fixedPos C) (hf₁ : (i₁, j₁ + 1) ∈ fixedPos C) (ha₁ : (i₁, j₁ + 2) ∈ changePos C)
    (hr₂ : (i₂, j₂) ∈ fixedPos C) (hf₂ : (i₂, j₂ + 1) ∈ fixedPos C) (ha₂ : (i₂, j₂ + 2) ∈ changePos C) :
    False := by
  obtain ⟨s₀, hs₀⟩ := hC.nonempty
  set P := fixedVerts C
  set W := changeVerts C
  set S := outsideVerts C
  set T := triVerts s₀ i₀
  set r₁ := s₀ i₁ j₁
  set f₁ := s₀ i₁ (j₁ + 1)
  set r₂ := s₀ i₂ j₂
  set f₂ := s₀ i₂ (j₂ + 1)
  set A := occSet C (i₁, j₁ + 2)
  set B := occSet C (i₂, j₂ + 2)
  have hT_eq : ∀ j : Fin 3, ∀ s ∈ C, s i₀ j = s₀ i₀ j := fun j s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₀, j)).mp (hi₀ j); exact (hy s hs).trans (hy s₀ hs₀).symm
  have hr₁_eq : ∀ s ∈ C, s i₁ j₁ = r₁ := fun s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₁, j₁)).mp hr₁; exact (hy s hs).trans (hy s₀ hs₀).symm
  have hf₁_eq : ∀ s ∈ C, s i₁ (j₁ + 1) = f₁ := fun s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₁, j₁ + 1)).mp hf₁; exact (hy s hs).trans (hy s₀ hs₀).symm
  have hr₂_eq : ∀ s ∈ C, s i₂ j₂ = r₂ := fun s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₂, j₂)).mp hr₂; exact (hy s hs).trans (hy s₀ hs₀).symm
  have hf₂_eq : ∀ s ∈ C, s i₂ (j₂ + 1) = f₂ := fun s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₂, j₂ + 1)).mp hf₂; exact (hy s hs).trans (hy s₀ hs₀).symm
  have hW_eq : W = A ∪ B := by
    ext x; simp only [W, changeVerts, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨⟨c, d⟩, hcdC, hx⟩
      by_cases hc0 : c = i₀
      · exact False.elim (Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) (hc0 ▸ hi₀ d) hcdC)
      · by_cases hc1 : c = i₁
        · subst hc1
          have hd : d = j₁ + 2 := by
            by_contra hne
            rcases fin3_eq_or_add_one_of_ne_add_two hne with rfl | rfl
            · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hr₁ hcdC
            · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hf₁ hcdC
          subst hd; exact Or.inl hx
        · have hc2 : c = i₂ := fin3_third_eq h01 h02 h12 hc0 hc1
          subst hc2
          have hd : d = j₂ + 2 := by
            by_contra hne
            rcases fin3_eq_or_add_one_of_ne_add_two hne with rfl | rfl
            · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hr₂ hcdC
            · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hf₂ hcdC
          subst hd; exact Or.inr hx
    · rintro (hA | hB)
      · exact ⟨(i₁, j₁ + 2), ha₁, hA⟩
      · exact ⟨(i₂, j₂ + 2), ha₂, hB⟩
  have hP7 : P.card = 7 := by
    have hch2 : (changePos C).card = 2 := by
      have heq : changePos C = {(i₁, j₁ + 2), (i₂, j₂ + 2)} := by
        ext ⟨c, d⟩; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro hcd
          by_cases hc0 : c = i₀
          · exact False.elim (Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) (hc0 ▸ hi₀ d) hcd)
          · by_cases hc1 : c = i₁
            · left; refine ⟨hc1, ?_⟩; subst hc1; by_contra hne
              rcases fin3_eq_or_add_one_of_ne_add_two hne with rfl | rfl
              · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hr₁ hcd
              · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hf₁ hcd
            · right
              have hc2 : c = i₂ := fin3_third_eq h01 h02 h12 hc0 hc1
              refine ⟨hc2, ?_⟩; subst hc2; by_contra hne
              rcases fin3_eq_or_add_one_of_ne_add_two hne with rfl | rfl
              · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hr₂ hcd
              · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hf₂ hcd
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact ha₁; exact ha₂
      rw [heq, Finset.card_pair (fun h => h12 (Prod.mk.inj h).1)]
    have h1 := hC.fixedPos_card_add_changePos_card
    have h2 : P.card = (fixedPos C).card := hC.fixedVerts_card_eq_fixedPos_card
    omega
  have hP_eq : P = T ∪ {r₁, f₁, r₂, f₂} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨⟨c, d⟩, hcdF, hxo⟩
      rcases IsTerminalExchangeSCC.mem_occSet_iff.mp hxo with ⟨s, hs, rfl⟩
      by_cases hc0 : c = i₀
      · subst hc0; exact Finset.mem_union_left _ (mem_triVerts_iff.mpr ⟨d, (hT_eq d s hs).symm⟩)
      · by_cases hc1 : c = i₁
        · subst hc1
          have hd : d = j₁ ∨ d = j₁ + 1 := by
            by_contra hno; push Not at hno
            exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hcdF
              (fin3_eq_add_two_of_ne hno.1 hno.2 ▸ ha₁)
          rcases hd with rfl | rfl
          · exact Finset.mem_union_right _ (by simp [hr₁_eq s hs])
          · exact Finset.mem_union_right _ (by simp [hf₁_eq s hs])
        · have hc2 : c = i₂ := fin3_third_eq h01 h02 h12 hc0 hc1
          subst hc2
          have hd : d = j₂ ∨ d = j₂ + 1 := by
            by_contra hno; push Not at hno
            exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hcdF
              (fin3_eq_add_two_of_ne hno.1 hno.2 ▸ ha₂)
          rcases hd with rfl | rfl
          · exact Finset.mem_union_right _ (by simp [hr₂_eq s hs])
          · exact Finset.mem_union_right _ (by simp [hf₂_eq s hs])
    · rw [hP7]
      have hsub : T ∪ {r₁, f₁, r₂, f₂} ⊆ P := by
        intro x hx; rcases Finset.mem_union.mp hx with hT | h4
        · rcases mem_triVerts_iff.mp hT with ⟨j, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨(i₀, j), hi₀ j, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h4
          rcases h4 with rfl | rfl | rfl | rfl
          · exact Finset.mem_biUnion.mpr ⟨(i₁, j₁), hr₁, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨(i₁, j₁ + 1), hf₁, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨(i₂, j₂), hr₂, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨(i₂, j₂ + 1), hf₂, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
      exact (Finset.card_le_card hsub).trans hP7.le
  have hTriA : ∀ a ∈ A, IsDirTriangle H r₁ f₁ a := fun a ha => by
    rcases IsTerminalExchangeSCC.mem_occSet_iff.mp ha with ⟨s, hs, rfl⟩
    have h0 := isLabDisjTriple_tri_isDirTriangle (hC.hvalid s hs) i₁ j₁
    rwa [hr₁_eq s hs, hf₁_eq s hs] at h0
  have hTriB : ∀ b ∈ B, IsDirTriangle H r₂ f₂ b := fun b hb => by
    rcases IsTerminalExchangeSCC.mem_occSet_iff.mp hb with ⟨s, hs, rfl⟩
    have h0 := isLabDisjTriple_tri_isDirTriangle (hC.hvalid s hs) i₂ j₂
    rwa [hr₂_eq s hs, hf₂_eq s hs] at h0
  have hP_distinct : ∀ {a₁ b₁ a₂ b₂ : Fin 3}, (a₁, b₁) ≠ (a₂, b₂) → s₀ a₁ b₁ ≠ s₀ a₂ b₂ :=
    fun hne heq => hne ((hC.hvalid s₀ hs₀).1 heq)
  -- Simultaneous triangles: for ANY distinct `a ∈ A, b ∈ B`, `W \ {a, b}` is acyclic.
  have hW_sdiff_acyc : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → AcyclicOn H (W \ {a, b}) := by
    intro a ha b hb hab
    rw [acyclicOn_iff_no_dirCycle_in]
    intro cy hcy hcy_sub
    have hP_notW : ∀ x ∈ P, x ∉ W := fun x hxP hxW =>
      Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts hxP hxW
    have hT_P : ∀ v ∈ ([s₀ i₀ 0, s₀ i₀ 1, s₀ i₀ 2] : List (Fin N)), v ∈ P := fun v hv => by
      rw [hP_eq]; exact Finset.mem_union_left _ (by dsimp only [T]; rw [triVerts_eq_triple s₀ i₀ 0]; simpa using hv)
    have hdisj_TA : ∀ v, v ∈ ([s₀ i₀ 0, s₀ i₀ 1, s₀ i₀ 2] : List (Fin N)) → v ∉ [r₁, f₁, a] := by
      intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h2 with rfl | rfl | rfl
      · rcases h1 with h | h | h <;> exact hP_distinct (by simp [h01]) h.symm
      · rcases h1 with h | h | h <;> exact hP_distinct (by simp [h01]) h.symm
      · exact hP_notW _ (hT_P _ (by simp [h1])) (hW_eq ▸ Finset.mem_union_left _ ha)
    have hdisj_TB : ∀ v, v ∈ ([s₀ i₀ 0, s₀ i₀ 1, s₀ i₀ 2] : List (Fin N)) → v ∉ [r₂, f₂, b] := by
      intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h2 with rfl | rfl | rfl
      · rcases h1 with h | h | h <;> exact hP_distinct (by simp [h02]) h.symm
      · rcases h1 with h | h | h <;> exact hP_distinct (by simp [h02]) h.symm
      · exact hP_notW _ (hT_P _ (by simp [h1])) (hW_eq ▸ Finset.mem_union_right _ hb)
    have hdisj_AB : ∀ v, v ∈ ([r₁, f₁, a] : List (Fin N)) → v ∉ [r₂, f₂, b] := by
      intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
      · exact hP_distinct (by simp [h12]) h
      · exact hP_distinct (by simp [h12]) h
      · exact hP_notW r₁ (by rw [hP_eq]; simp) (h ▸ hW_eq ▸ Finset.mem_union_right _ hb)
      · exact hP_distinct (by simp [h12]) h
      · exact hP_distinct (by simp [h12]) h
      · exact hP_notW f₁ (by rw [hP_eq]; simp) (h ▸ hW_eq ▸ Finset.mem_union_right _ hb)
      · exact hP_notW r₂ (by rw [hP_eq]; simp) (h ▸ hW_eq ▸ Finset.mem_union_left _ ha)
      · exact hP_notW f₂ (by rw [hP_eq]; simp) (h ▸ hW_eq ▸ Finset.mem_union_left _ ha)
      · exact hab h
    refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
      (isLabDisjTriple_tri_isDirTriangle (hC.hvalid s₀ hs₀) i₀ 0).isDirCycle
      (hTriA a ha).isDirCycle (hTriB b hb).isDirCycle hcy
      hdisj_TA hdisj_TB
      (fun v h1 hcyv => hP_notW v (hT_P v h1) (Finset.mem_sdiff.mp (hcy_sub v hcyv)).1)
      hdisj_AB
      (fun v h1 hcyv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl
        · exact hP_notW r₁ (by rw [hP_eq]; simp) (Finset.mem_sdiff.mp (hcy_sub r₁ hcyv)).1
        · exact hP_notW f₁ (by rw [hP_eq]; simp) (Finset.mem_sdiff.mp (hcy_sub f₁ hcyv)).1
        · exact (Finset.mem_sdiff.mp (hcy_sub v hcyv)).2 (by simp))
      (fun v h1 hcyv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl
        · exact hP_notW r₂ (by rw [hP_eq]; simp) (Finset.mem_sdiff.mp (hcy_sub r₂ hcyv)).1
        · exact hP_notW f₂ (by rw [hP_eq]; simp) (Finset.mem_sdiff.mp (hcy_sub f₂ hcyv)).1
        · exact (Finset.mem_sdiff.mp (hcy_sub v hcyv)).2 (by simp)))
  -- Helper: no vertex of `A` (nor symmetrically `B`) can have `d^+_W(x) ≤ 1`.
  have hdeg2_side : ∀ (jA jB : Fin 3) (iA iB : Fin 3),
      i₀ ≠ iA → i₀ ≠ iB → iA ≠ iB →
      (iA, jA) ∈ fixedPos C → (iA, jA + 1) ∈ fixedPos C → (iA, jA + 2) ∈ changePos C →
      (iB, jB) ∈ fixedPos C → (iB, jB + 1) ∈ fixedPos C → (iB, jB + 2) ∈ changePos C →
      W = occSet C (iA, jA + 2) ∪ occSet C (iB, jB + 2) →
      P = T ∪ {s₀ iA jA, s₀ iA (jA + 1), s₀ iB jB, s₀ iB (jB + 1)} →
      ∀ x ∈ occSet C (iA, jA + 2), 2 ≤ (W.filter fun u => H.adj x u).card := by
    intro jA jB iA iB h0A h0B hAB hrA hfA haA hrB hfB haB hW_ab hP_ab x hxA
    by_contra hlt2
    have hxW : x ∈ W := hW_ab ▸ Finset.mem_union_left _ hxA
    have hsp : (W.filter fun u => H.adj x u).card + (P.filter fun p => H.adj x p).card = 7 :=
      hC.W_outDeg_add_P_eq_seven hCE hxW
    have hP_hit6 : 6 ≤ (P.filter fun p => H.adj x p).card := by omega
    have hrA_eq : ∀ s ∈ C, s iA jA = s₀ iA jA := fun s hs => by
      obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (iA, jA)).mp hrA; exact (hy s hs).trans (hy s₀ hs₀).symm
    have hfA_eq : ∀ s ∈ C, s iA (jA + 1) = s₀ iA (jA + 1) := fun s hs => by
      obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (iA, jA + 1)).mp hfA; exact (hy s hs).trans (hy s₀ hs₀).symm
    have hrB_eq : ∀ s ∈ C, s iB jB = s₀ iB jB := fun s hs => by
      obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (iB, jB)).mp hrB; exact (hy s hs).trans (hy s₀ hs₀).symm
    have hfB_eq : ∀ s ∈ C, s iB (jB + 1) = s₀ iB (jB + 1) := fun s hs => by
      obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (iB, jB + 1)).mp hfB; exact (hy s hs).trans (hy s₀ hs₀).symm
    have hTriA' : ∀ a ∈ occSet C (iA, jA + 2), IsDirTriangle H (s₀ iA jA) (s₀ iA (jA + 1)) a := fun a ha => by
      rcases IsTerminalExchangeSCC.mem_occSet_iff.mp ha with ⟨s, hs, rfl⟩
      have h0 := isLabDisjTriple_tri_isDirTriangle (hC.hvalid s hs) iA jA
      rwa [hrA_eq s hs, hfA_eq s hs] at h0
    have hTriB' : ∀ b ∈ occSet C (iB, jB + 2), IsDirTriangle H (s₀ iB jB) (s₀ iB (jB + 1)) b := fun b hb => by
      rcases IsTerminalExchangeSCC.mem_occSet_iff.mp hb with ⟨s, hs, rfl⟩
      have h0 := isLabDisjTriple_tri_isDirTriangle (hC.hvalid s hs) iB jB
      rwa [hrB_eq s hs, hfB_eq s hs] at h0
    have hfx : H.adj (s₀ iA (jA + 1)) x := (hTriA' x hxA).2.2.2.2.1
    have hfA_P : s₀ iA (jA + 1) ∈ P := by rw [hP_ab]; simp
    have hP_er : P.filter (fun p => H.adj x p) = P.erase (s₀ iA (jA + 1)) :=
      Finset.eq_of_subset_of_card_le
        (fun p hp => Finset.mem_erase.mpr ⟨fun h => hCE.oriented _ _ hfx (h ▸ (Finset.mem_filter.mp hp).2),
          (Finset.mem_filter.mp hp).1⟩)
        (by rw [Finset.card_erase_of_mem hfA_P, hP7]; omega)
    have hx_hit : ∀ p ∈ P, p ≠ s₀ iA (jA + 1) → H.adj x p := fun p hp hne =>
      (Finset.mem_filter.mp (hP_er.symm ▸ Finset.mem_erase.mpr ⟨hne, hp⟩)).2
    have hx_notB : x ∉ occSet C (iB, jB + 2) := fun hxB =>
      hCE.oriented _ _ (hTriB' x hxB).2.2.2.2.1
        (hx_hit (s₀ iB (jB + 1)) (by rw [hP_ab]; simp) (hP_distinct (by simp [hAB.symm])))
    by_cases hBsubA : occSet C (iB, jB + 2) ⊆ occSet C (iA, jA + 2)
    · -- `B ⊆ A`: all `≥ 3` vertices of `B` plus `x ∉ B` hit `T ∪ {rA}` (`4` vertices)!
      let U4 := insert x (occSet C (iB, jB + 2))
      have hU4_card : 4 ≤ U4.card := by
        rw [Finset.card_insert_of_notMem hx_notB]
        have := hC.occSet_card_ge_three hCE haB; omega
      let V4 := insert (s₀ iA jA) T
      have hrA_notT : s₀ iA jA ∉ T :=
        Finset.disjoint_right.mp (isLabDisjTriple_triVerts_disjoint (hC.hvalid s₀ hs₀) h0A)
          (mem_triVerts_iff.mpr ⟨jA, rfl⟩)
      have hV4_card : 4 ≤ V4.card := by
        rw [Finset.card_insert_of_notMem hrA_notT, isLabDisjTriple_triVerts_card (hC.hvalid s₀ hs₀) i₀]
      refine minCEK4_no_K44_on_Y hCE (fun u hu => hC.changeVerts_onTriangle (show u ∈ W from by
        rcases Finset.mem_insert.mp hu with rfl | huB
        · exact hxW
        · exact hW_ab ▸ Finset.mem_union_right _ huB)) hU4_card hV4_card fun u hu v hv => ?_
      have hv_ne_fA : v ≠ s₀ iA (jA + 1) := by
        rcases Finset.mem_insert.mp hv with rfl | hvT
        · exact hP_distinct (by intro h; have := (Prod.mk.inj h).2; fin_cases jA <;> simp at this)
        · rcases mem_triVerts_iff.mp hvT with ⟨k, rfl⟩; exact hP_distinct (by simp [h0A])
      have hv_ne_fB : v ≠ s₀ iB (jB + 1) := by
        rcases Finset.mem_insert.mp hv with rfl | hvT
        · exact hP_distinct (by simp [hAB])
        · rcases mem_triVerts_iff.mp hvT with ⟨k, rfl⟩; exact hP_distinct (by simp [h0B])
      have hvP : v ∈ P := by
        rw [hP_ab]; rcases Finset.mem_insert.mp hv with rfl | hvT
        · exact Finset.mem_union_right _ (by simp)
        · exact Finset.mem_union_left _ hvT
      rcases Finset.mem_insert.mp hu with rfl | huB
      · exact hx_hit v hvP hv_ne_fA
      · have huW : u ∈ W := hW_ab ▸ Finset.mem_union_right _ huB
        have hspu : (W.filter fun v => H.adj u v).card + (P.filter fun p => H.adj u p).card = 7 :=
          hC.W_outDeg_add_P_eq_seven hCE huW
        have hle2 : (W.filter fun v => H.adj u v).card ≤ 9 - P.card := hC.W_outDeg_le hCE huW
        have hP5u : 5 ≤ (P.filter fun p => H.adj u p).card := by omega
        have hsub : P.filter (fun p => H.adj u p) ⊆ (P.erase (s₀ iA (jA + 1))).erase (s₀ iB (jB + 1)) := by
          intro p hp; obtain ⟨hpP, hup⟩ := Finset.mem_filter.mp hp
          refine Finset.mem_erase.mpr ⟨fun h => hCE.oriented _ _ (hTriB' u huB).2.2.2.2.1 (h ▸ hup),
            Finset.mem_erase.mpr ⟨fun h => hCE.oriented _ _ (hTriA' u (hBsubA huB)).2.2.2.2.1 (h ▸ hup), hpP⟩⟩
        have hne_f : s₀ iB (jB + 1) ≠ s₀ iA (jA + 1) := hP_distinct (by simp [hAB.symm])
        have heq5 : P.filter (fun p => H.adj u p) = (P.erase (s₀ iA (jA + 1))).erase (s₀ iB (jB + 1)) :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_f, by rw [hP_ab]; simp⟩),
              Finset.card_erase_of_mem hfA_P, hP7]; omega)
        exact (Finset.mem_filter.mp (heq5.symm ▸ Finset.mem_erase.mpr ⟨hv_ne_fB,
          Finset.mem_erase.mpr ⟨hv_ne_fA, hvP⟩⟩)).2
    · -- `∃ b ∈ B \ A`: first rule out `S → x`, then `U(rA, fA, x) ⊆ B` all hit `rB` (`K_{4,4}` on `Y`)!
      obtain ⟨b, hbB, hb_notA⟩ := Finset.not_subset.mp hBsubA
      have hnoSx : ∀ u ∈ S, ¬ H.adj u x := by
        intro u₀ hu₀S hu₀x
        obtain ⟨u, _, _, _, _, _, _, Cu, hCu_ind, _, hCu_sub⟩ :=
          hC.earliest_arc_S_to_W hCE hxW ⟨u₀, hu₀S, hu₀x⟩
        have hCu_SfA : ∀ v ∈ Cu, v ∈ S ∨ v = s₀ iA (jA + 1) := fun v hv => by
          rcases Finset.mem_union.mp (hCu_sub v hv) with hvS | hvP
          · exact Or.inl hvS
          · obtain ⟨hvP', hvnot⟩ := Finset.mem_sdiff.mp hvP
            right; by_contra hne
            exact hvnot (mem_outNeighbors_iff.mpr (hx_hit v hvP' hne))
        obtain ⟨KA, hKA_cyc, hKA_in⟩ := hC.occSet_has_cycle hCE haA
        have hP_notW : ∀ v ∈ P, v ∉ W := fun v hvP hvW =>
          Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts hvP hvW
        refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad hCu_ind.1
          (isLabDisjTriple_tri_isDirTriangle (hC.hvalid s₀ hs₀) i₀ 0).isDirCycle hKA_cyc
          (hTriB' b hbB).isDirCycle ?_ ?_ ?_ ?_ ?_ ?_)
        all_goals intro v h1 h2
        · have hvT : v ∈ T := by dsimp only [T]; rw [triVerts_eq_triple s₀ i₀ 0]; simpa using h2
          rcases hCu_SfA v h1 with hvS | rfl
          · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (show v ∈ P from by rw [hP_ab]; exact Finset.mem_union_left _ hvT))
          · rcases mem_triVerts_iff.mp hvT with ⟨k, hk⟩; exact hP_distinct (by simp [h0A]) hk
        · have hvW : v ∈ W := hW_ab ▸ Finset.mem_union_left _ (hKA_in v h2)
          rcases hCu_SfA v h1 with hvS | rfl
          · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ hvW)
          · exact hP_notW _ hfA_P hvW
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases hCu_SfA v h1 with hvS | rfl
          · rcases h2 with rfl | rfl | rfl
            · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (show s₀ iB jB ∈ P from by rw [hP_ab]; simp))
            · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (show s₀ iB (jB + 1) ∈ P from by rw [hP_ab]; simp))
            · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (show v ∈ W from hW_ab ▸ Finset.mem_union_right _ hbB))
          · rcases h2 with h | h | h
            · exact hP_distinct (by simp [hAB]) h
            · exact hP_distinct (by simp [hAB]) h
            · exact hP_notW _ hfA_P (h ▸ hW_ab ▸ Finset.mem_union_right _ hbB)
        · have hvT : v ∈ T := by dsimp only [T]; rw [triVerts_eq_triple s₀ i₀ 0]; simpa using h1
          exact hP_notW v (by rw [hP_ab]; exact Finset.mem_union_left _ hvT)
            (hW_ab ▸ Finset.mem_union_left _ (hKA_in v h2))
        · have hvT : v ∈ T := by dsimp only [T]; rw [triVerts_eq_triple s₀ i₀ 0]; simpa using h1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl
          · rcases mem_triVerts_iff.mp hvT with ⟨k, hk⟩; exact hP_distinct (by simp [h0B]) hk
          · rcases mem_triVerts_iff.mp hvT with ⟨k, hk⟩; exact hP_distinct (by simp [h0B]) hk
          · exact hP_notW _ (by rw [hP_ab]; exact Finset.mem_union_left _ hvT) (hW_ab ▸ Finset.mem_union_right _ hbB)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          have hvW : v ∈ W := hW_ab ▸ Finset.mem_union_left _ (hKA_in v h1)
          rcases h2 with rfl | rfl | rfl
          · exact hP_notW _ (by rw [hP_ab]; simp) hvW
          · exact hP_notW _ (by rw [hP_ab]; simp) hvW
          · exact hb_notA (hKA_in v h1)
      have h5 := minCEK4_univPreds_triangle_ge_five hCE (hTriA' x hxA)
      have hUsubB : univPreds H {s₀ iA jA, s₀ iA (jA + 1), x} ⊆ occSet C (iB, jB + 2) := by
        intro z hz
        have hzf : H.adj z (s₀ iA (jA + 1)) := (mem_univPreds_iff.mp hz) _ (by simp)
        have hzx : H.adj z x := (mem_univPreds_iff.mp hz) x (by simp)
        have hzW : z ∈ W := by
          by_contra hz_notW
          by_cases hzP : z ∈ P
          · by_cases hzfA : z = s₀ iA (jA + 1)
            · exact H.loopless _ (hzfA ▸ hzf)
            · exact hCE.oriented x z (hx_hit z hzP hzfA) hzx
          · exact hnoSx z (mem_outsideVerts_of_not_mem hzP hz_notW) hzx
        rcases Finset.mem_union.mp (hW_ab ▸ hzW) with hzA | hzB
        · exact False.elim (hCE.oriented _ _ (hTriA' z hzA).2.2.2.2.1 hzf)
        · exact hzB
      let V4 : Finset (Fin N) := insert (s₀ iB jB) {s₀ iA jA, s₀ iA (jA + 1), x}
      have hrB_not : s₀ iB jB ∉ ({s₀ iA jA, s₀ iA (jA + 1), x} : Finset (Fin N)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hP_distinct (by simp [hAB.symm]), hP_distinct (by simp [hAB.symm]), fun h => ?_⟩
        exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
          (show s₀ iB jB ∈ P from by rw [hP_ab]; simp) (h ▸ hxW)
      have hV4_card : 4 ≤ V4.card := by
        rw [Finset.card_insert_of_notMem hrB_not, tri_card (hTriA' x hxA)]
      exact minCEK4_no_K44_on_Y hCE (U := univPreds H {s₀ iA jA, s₀ iA (jA + 1), x}) (V := V4)
        (fun z hz => hC.changeVerts_onTriangle (show z ∈ W from hW_ab ▸ Finset.mem_union_right _ (hUsubB hz)))
        (by omega) hV4_card fun z hz v hv => by
          rcases Finset.mem_insert.mp hv with rfl | hv3
          · exact (hTriB' z (hUsubB hz)).2.2.2.2.2
          · exact (mem_univPreds_iff.mp hz) v hv3
  -- Every `x ∈ W` has `d^+_W(x) = 2`.
  have hW_deg2 : ∀ x ∈ W, (W.filter fun u => H.adj x u).card = 2 := by
    intro x hxW
    have hle : (W.filter fun u => H.adj x u).card ≤ 9 - P.card := hC.W_outDeg_le hCE hxW
    have hge : 2 ≤ (W.filter fun u => H.adj x u).card := by
      rcases Finset.mem_union.mp (hW_eq ▸ hxW) with hxA | hxB
      · exact hdeg2_side j₁ j₂ i₁ i₂ h01 h02 h12 hr₁ hf₁ ha₁ hr₂ hf₂ ha₂ hW_eq hP_eq x hxA
      · have hW_ba : W = B ∪ A := by rw [hW_eq, Finset.union_comm]
        have hP_ba : P = T ∪ {r₂, f₂, r₁, f₁} := by
          rw [hP_eq]; ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        exact hdeg2_side j₂ j₁ i₂ i₁ h02 h01 h12.symm hr₂ hf₂ ha₂ hr₁ hf₁ ha₁ hW_ba hP_ba x hxB
    omega
  -- `A` and `B` are disjoint.
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro z hzA hzB
    have hzW : z ∈ W := hW_eq ▸ Finset.mem_union_left _ hzA
    let W' := W.erase z
    have hW'ne : Nonempty {v : Fin N // v ∈ W'} := by
      have h3 := hC.occSet_card_ge_three hCE ha₁
      have hWge3 : 3 ≤ W.card := h3.trans (Finset.card_le_card (by rw [hW_eq]; exact Finset.subset_union_left))
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hzW]; omega : 0 < W'.card)
      exact ⟨⟨v, hv⟩⟩
    have hdeg1 : ∀ w : {v : Fin N // v ∈ W'}, 1 ≤ outDeg (H.induce W') w := fun w => by
      rw [outDeg_induce_eq_filter_card]
      have h2 := hW_deg2 w.1 (Finset.mem_of_mem_erase w.2)
      have hsub : (W.filter fun u => H.adj w.1 u) ⊆ (W'.filter fun u => H.adj w.1 u) ∪ {z} := by
        intro u hu; obtain ⟨huW, hwu⟩ := Finset.mem_filter.mp hu
        by_cases huz : u = z
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr huz)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huz, huW⟩, hwu⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_singleton] at hle; omega
    obtain ⟨c', hc'⟩ := exists_dirCycle_of_minOutDeg_pos (H.induce W') hdeg1
    obtain ⟨hc, hc_inW'⟩ := lift_dirCycle_from_induce hc'
    obtain ⟨K, hK_ind, hK_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc
    have hK_W' : ∀ v ∈ K, v ∈ W' := fun v hv => hc_inW' v (hK_sub v hv)
    have hK_eq_W' : K.toFinset = W' := by
      refine Finset.Subset.antisymm (fun v hv => hK_W' v (List.mem_toFinset.mp hv)) fun v hv => ?_
      by_contra hv_notK
      have hvz : v ≠ z := (Finset.mem_erase.mp hv).1
      have hvW : v ∈ W := (Finset.mem_erase.mp hv).2
      have hK_sub_sdiff : ∀ u ∈ K, u ∈ W \ {v, z} := fun u hu => by
        have huW' := hK_W' u hu
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase huW', ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hv_notK (List.mem_toFinset.mpr (h ▸ hu)), (Finset.mem_erase.mp huW').1⟩
      rcases Finset.mem_union.mp (hW_eq ▸ hvW) with hvA | hvB
      · exact acyclicOn_iff_no_dirCycle_in.mp (hW_sdiff_acyc v hvA z hzB hvz) K hK_ind.1 hK_sub_sdiff
      · exact acyclicOn_iff_no_dirCycle_in.mp (hW_sdiff_acyc z hzA v hvB hvz.symm) K hK_ind.1 fun u hu => by
          have := hK_sub_sdiff u hu; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this ⊢
          tauto
    -- Since `K = W'` is chordless, every `w ∈ W'` sends its second exit to `z`, contradicting `d^+_W(z) = 2`.
    have hall_to_z : ∀ w ∈ W', H.adj w z := by
      intro w hw
      have hwK : w ∈ K := List.mem_toFinset.mp (hK_eq_W'.symm ▸ hw)
      obtain ⟨iw, hiw, hgetw⟩ := List.mem_iff_getElem.mp hwK
      have hpos : 0 < K.length := by omega
      let wNext := K[(iw + 1) % K.length]'(Nat.mod_lt _ hpos)
      have h2 := hW_deg2 w (Finset.mem_of_mem_erase hw)
      have hsub : (W.filter fun u => H.adj w u) ⊆ {wNext, z} := by
        intro u hu
        obtain ⟨huW, hwu⟩ := Finset.mem_filter.mp hu
        by_cases huz : u = z
        · simp [huz]
        · have huK : u ∈ K := List.mem_toFinset.mp (hK_eq_W'.symm ▸ Finset.mem_erase.mpr ⟨huz, huW⟩)
          obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp huK
          have hiu_eq := hK_ind.2 iw iu hiw hiu (hgetw.symm ▸ hwu)
          simp only [Finset.mem_insert, Finset.mem_singleton]; left
          dsimp only [wNext]; congr 1
      by_contra hnoz
      have hsub1 : (W.filter fun u => H.adj w u) ⊆ {wNext} := fun u hu => by
        have hm := hsub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact Finset.mem_singleton.mpr (hm.resolve_right fun h => hnoz (h ▸ (Finset.mem_filter.mp hu).2))
      have hle := Finset.card_le_card hsub1
      rw [Finset.card_singleton] at hle; omega
    have hz2 := hW_deg2 z hzW
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter fun u => H.adj z u).card)
    obtain ⟨hwW, hzw⟩ := Finset.mem_filter.mp hw
    have hwW' : w ∈ W' := Finset.mem_erase.mpr ⟨fun h => H.loopless z (h ▸ hzw), hwW⟩
    exact hCE.oriented z w hzw (hall_to_z w hwW')
  -- `A` and `B` are disjoint chordless cycles `KA, KB`.
  obtain ⟨cA, hcA, hcA_in⟩ := hC.occSet_has_cycle hCE ha₁
  obtain ⟨KA, hKA_ind, hKA_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hcA
  have hKA_eq_A : KA.toFinset = A := by
    refine Finset.Subset.antisymm (fun v hv => hcA_in v (hKA_sub v (List.mem_toFinset.mp hv))) fun a haA => ?_
    by_contra ha_notKA
    obtain ⟨b, hbB⟩ := hC.occSet_nonempty (i₂, j₂ + 2)
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hAB_disj haA (h ▸ hbB)
    exact acyclicOn_iff_no_dirCycle_in.mp (hW_sdiff_acyc a haA b hbB hab) KA hKA_ind.1 fun v hv => by
      have hvA : v ∈ A := hcA_in v (hKA_sub v hv)
      refine Finset.mem_sdiff.mpr ⟨hW_eq ▸ Finset.mem_union_left _ hvA, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => ha_notKA (List.mem_toFinset.mpr (h ▸ hv)),
        fun h => Finset.disjoint_left.mp hAB_disj hvA (h ▸ hbB)⟩
  obtain ⟨cB, hcB, hcB_in⟩ := hC.occSet_has_cycle hCE ha₂
  obtain ⟨KB, hKB_ind, hKB_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hcB
  have hKB_eq_B : KB.toFinset = B := by
    refine Finset.Subset.antisymm (fun v hv => hcB_in v (hKB_sub v (List.mem_toFinset.mp hv))) fun b hbB => ?_
    by_contra hb_notKB
    obtain ⟨a, haA⟩ := hC.occSet_nonempty (i₁, j₁ + 2)
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hAB_disj haA (h ▸ hbB)
    exact acyclicOn_iff_no_dirCycle_in.mp (hW_sdiff_acyc a haA b hbB hab) KB hKB_ind.1 fun v hv => by
      have hvB : v ∈ B := hcB_in v (hKB_sub v hv)
      refine Finset.mem_sdiff.mpr ⟨hW_eq ▸ Finset.mem_union_right _ hvB, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp hAB_disj haA (h.symm ▸ hvB),
        fun h => hb_notKB (List.mem_toFinset.mpr (h ▸ hv))⟩
  have hKA_len3 : 3 ≤ KA.length := oriented_dicycle_length_ge_three hCE.oriented hKA_ind.1
  have hKB_len3 : 3 ≤ KB.length := oriented_dicycle_length_ge_three hCE.oriented hKB_ind.1
  have hKA_KB_disj : ∀ v : Fin N, v ∈ KA → v ∉ KB := fun v h1 h2 =>
    Finset.disjoint_left.mp hAB_disj (hKA_eq_A ▸ List.mem_toFinset.mpr h1) (hKB_eq_B ▸ List.mem_toFinset.mpr h2)
  -- Every `KA[i]` sends an arc to some `KB[F i]`, and every `KB[j]` sends an arc to some `KA[G j]`.
  have hex_F : ∀ (ia : ℕ) (hia : ia < KA.length), ∃ ib : ℕ, ∃ hib : ib < KB.length,
      H.adj (KA[ia]'hia) (KB[ib]'hib) := by
    intro ia hia
    have haA : KA[ia]'hia ∈ A := hKA_eq_A ▸ List.mem_toFinset.mpr (List.getElem_mem hia)
    have h2 := hW_deg2 (KA[ia]'hia) (hW_eq ▸ Finset.mem_union_left _ haA)
    have hpos : 0 < KA.length := by omega
    have hA_le1 : (A.filter fun u => H.adj (KA[ia]'hia) u).card ≤ 1 := by
      have hsub : (A.filter fun u => H.adj (KA[ia]'hia) u) ⊆ {KA[(ia + 1) % KA.length]'(Nat.mod_lt _ hpos)} := by
        intro u hu
        obtain ⟨huA, hau⟩ := Finset.mem_filter.mp hu
        obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKA_eq_A.symm ▸ huA))
        have hiu_eq := hKA_ind.2 ia iu hia hiu hau
        simp only [Finset.mem_singleton]; congr 1
      exact (Finset.card_le_card hsub).trans (by simp)
    have hB_pos : 0 < (B.filter fun u => H.adj (KA[ia]'hia) u).card := by
      have hsub : (W.filter fun u => H.adj (KA[ia]'hia) u) ⊆
          (A.filter fun u => H.adj (KA[ia]'hia) u) ∪ (B.filter fun u => H.adj (KA[ia]'hia) u) := by
        intro u hu; obtain ⟨huW, hau⟩ := Finset.mem_filter.mp hu
        rcases Finset.mem_union.mp (hW_eq ▸ huW) with hA | hB
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, hau⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB, hau⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hB_pos
    obtain ⟨hyB, hay⟩ := Finset.mem_filter.mp hy
    obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKB_eq_B.symm ▸ hyB))
    exact ⟨ib, hib, hay⟩
  have hex_G : ∀ (ib : ℕ) (hib : ib < KB.length), ∃ ia : ℕ, ∃ hia : ia < KA.length,
      H.adj (KB[ib]'hib) (KA[ia]'hia) := by
    intro ib hib
    have hbB : KB[ib]'hib ∈ B := hKB_eq_B ▸ List.mem_toFinset.mpr (List.getElem_mem hib)
    have h2 := hW_deg2 (KB[ib]'hib) (hW_eq ▸ Finset.mem_union_right _ hbB)
    have hpos : 0 < KB.length := by omega
    have hB_le1 : (B.filter fun u => H.adj (KB[ib]'hib) u).card ≤ 1 := by
      have hsub : (B.filter fun u => H.adj (KB[ib]'hib) u) ⊆ {KB[(ib + 1) % KB.length]'(Nat.mod_lt _ hpos)} := by
        intro u hu
        obtain ⟨huB, hbu⟩ := Finset.mem_filter.mp hu
        obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKB_eq_B.symm ▸ huB))
        have hiu_eq := hKB_ind.2 ib iu hib hiu hbu
        simp only [Finset.mem_singleton]; congr 1
      exact (Finset.card_le_card hsub).trans (by simp)
    have hA_pos : 0 < (A.filter fun u => H.adj (KB[ib]'hib) u).card := by
      have hsub : (W.filter fun u => H.adj (KB[ib]'hib) u) ⊆
          (A.filter fun u => H.adj (KB[ib]'hib) u) ∪ (B.filter fun u => H.adj (KB[ib]'hib) u) := by
        intro u hu; obtain ⟨huW, hbu⟩ := Finset.mem_filter.mp hu
        rcases Finset.mem_union.mp (hW_eq ▸ huW) with hA | hB
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, hbu⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB, hbu⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hA_pos
    obtain ⟨hxA, hbx⟩ := Finset.mem_filter.mp hx
    obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKA_eq_A.symm ▸ hxA))
    exact ⟨ia, hia, hbx⟩
  -- Pick `ia = 0` and `ia = 1` in `KA`, their cross-exits `y₀, y₁` in `KB`, and `ib ∈ {0, 1, 2}`
  -- with `(ib + 1) % KB.length ∉ {y₀, y₁}`: mixed-cycle shortcut forces `G(ib) = 1 % |KA|` AND `2 % |KA|`, impossible!
  obtain ⟨y₀, hy₀, h0y₀⟩ := hex_F 0 (by omega)
  obtain ⟨y₁, hy₁, h1y₁⟩ := hex_F 1 (by omega)
  have hex_ib : ∃ ib : ℕ, ∃ hib : ib < KB.length,
      (ib + 1) % KB.length ≠ y₀ ∧ (ib + 1) % KB.length ≠ y₁ := by
    by_cases h0 : 1 ≠ y₀ ∧ 1 ≠ y₁
    · exact ⟨0, by omega, by simpa [Nat.mod_eq_of_lt (by omega : 1 < KB.length)] using h0.1,
        by simpa [Nat.mod_eq_of_lt (by omega : 1 < KB.length)] using h0.2⟩
    · by_cases h1 : 2 ≠ y₀ ∧ 2 ≠ y₁
      · exact ⟨1, by omega, by simpa [Nat.mod_eq_of_lt (by omega : 2 < KB.length)] using h1.1,
          by simpa [Nat.mod_eq_of_lt (by omega : 2 < KB.length)] using h1.2⟩
      · refine ⟨KB.length - 1, by omega, ?_, ?_⟩
        · rw [show KB.length - 1 + 1 = KB.length by omega, Nat.mod_self]; omega
        · rw [show KB.length - 1 + 1 = KB.length by omega, Nat.mod_self]; omega
  obtain ⟨ib, hib, hby₀, hby₁⟩ := hex_ib
  obtain ⟨x, hx, hbx⟩ := hex_G ib hib
  have hrule : ∀ (ia : ℕ) (hia : ia < KA.length) (iy : ℕ) (hiy : iy < KB.length),
      H.adj (KA[ia]'hia) (KB[iy]'hiy) → (ib + 1) % KB.length ≠ iy → x = (ia + 1) % KA.length := by
    intro ia hia iy hiy hay hne_y
    by_contra hne_x
    obtain ⟨Cmix, hCmix, hCsub, hmissA, hmissB, _⟩ :=
      mixed_cycle_shortcut hKA_ind.1 hKB_ind.1 hKA_KB_disj hia hx hib hiy hay hbx
    let a' := KA[(ia + 1) % KA.length]'(Nat.mod_lt _ (by omega))
    let b' := KB[(ib + 1) % KB.length]'(Nat.mod_lt _ (by omega))
    have ha'A : a' ∈ A := hKA_eq_A ▸ List.mem_toFinset.mpr (List.getElem_mem _)
    have hb'B : b' ∈ B := hKB_eq_B ▸ List.mem_toFinset.mpr (List.getElem_mem _)
    have hab' : a' ≠ b' := fun h => Finset.disjoint_left.mp hAB_disj ha'A (h ▸ hb'B)
    refine acyclicOn_iff_no_dirCycle_in.mp (hW_sdiff_acyc a' ha'A b' hb'B hab') Cmix hCmix fun v hv => ?_
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rcases hCsub v hv with h1 | h2
      · exact hW_eq ▸ Finset.mem_union_left _ (hKA_eq_A ▸ List.mem_toFinset.mpr h1)
      · exact hW_eq ▸ Finset.mem_union_right _ (hKB_eq_B ▸ List.mem_toFinset.mpr h2)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hmissA hne_x (by dsimp only [a'] at h; exact h ▸ hv),
             fun h => hmissB hne_y.symm (by dsimp only [b'] at h; exact h ▸ hv)⟩
  have hx1 := hrule 0 (by omega) y₀ hy₀ h0y₀ hby₀
  have hx2 := hrule 1 (by omega) y₁ hy₁ h1y₁ hby₁
  rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < KA.length)] at hx1
  rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < KA.length)] at hx2
  omega

end Round6ProfileEliminations

/-! ## Section 3B: Round 7 Profile Eliminations (`(2, 2, 2)`, `(2, 2, 1)`) & Complete All-`N` Exchange Termination Master Theorem -/

section Round7ProfileEliminationsAndMaster

private lemma mod_succ_eq_iff {L a b : ℕ} (ha : a < L) (hb : b < L) :
    (a + 1) % L = (b + 1) % L ↔ a = b := by
  have h1 : (a + 1) % L = if a + 1 < L then a + 1 else 0 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show a + 1 = L by omega, Nat.mod_self]
  have h2 : (b + 1) % L = if b + 1 < L then b + 1 else 0 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show b + 1 = L by omega, Nat.mod_self]
  rw [h1, h2]
  constructor <;> intro h
  · split_ifs at h <;> omega
  · subst h; rfl

private lemma mod_pred_of_succ {L a x : ℕ} (ha : a < L) (hx : x = (a + 1) % L) :
    (x + L - 1) % L = a := by
  have h1 : (a + 1) % L = if a + 1 < L then a + 1 else 0 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show a + 1 = L by omega, Nat.mod_self]
  rw [hx, h1]
  split_ifs with h
  · rw [show a + 1 + L - 1 = a + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · rw [show 0 + L - 1 = a by omega, Nat.mod_eq_of_lt ha]

private lemma mod_sub_eq_of_add_mod {L a b d : ℕ} (ha : a < L) (hd : d < L)
    (h : (a + d) % L = b) : (b + L - a) % L = d := by
  have h1 : (a + d) % L = if a + d < L then a + d else a + d - L := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hsub : a + d = (a + d - L) + L := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [← h, h1]
  split_ifs with hlt
  · rw [show a + d + L - a = d + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · rw [show a + d - L + L - a = d by omega, Nat.mod_eq_of_lt hd]

private lemma mod_add_sub_cancel {L a b : ℕ} (ha : a < L) (hb : b < L) :
    (a + (b + L - a) % L) % L = b := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a + (b + L - a) = b + L by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma mod_sub_rev {L a b : ℕ} (ha : a < L) (hb : b < L) (hne : a ≠ b) :
    (a + L - b) % L = L - (b + L - a) % L := by
  by_cases hlt : a < b
  · have h1 : (b + L - a) % L = b - a := by
      rw [show b + L - a = (b - a) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (a + L - b) % L = a + L - b := Nat.mod_eq_of_lt (by omega)
    omega
  · have h1 : (b + L - a) % L = b + L - a := Nat.mod_eq_of_lt (by omega)
    have h2 : (a + L - b) % L = a - b := by
      rw [show a + L - b = (a - b) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Any nonempty predicate on an acyclic finite set `S` has a latest witness with no
out-neighbor in `S` satisfying the predicate. -/
private lemma exists_latest_on_acyclic {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {S : Finset V} (hA : AcyclicOn D S) {P : V → Prop} (hex : ∃ x ∈ S, P x) :
    ∃ x ∈ S, P x ∧ ∀ y ∈ S, D.adj x y → ¬ P y := by
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic S.card (D.induce S)
    (Fintype.card_coe S) hA
  let T : Finset {v : V // v ∈ S} := Finset.univ.filter fun v => P v.1
  have hTne : T.Nonempty := by
    obtain ⟨x, hxS, hPx⟩ := hex
    exact ⟨⟨x, hxS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPx⟩⟩
  obtain ⟨m, hmT, hm_max⟩ := Finset.exists_max_image T (fun v => (ord v).val) hTne
  refine ⟨m.1, m.2, (Finset.mem_filter.mp hmT).2, fun y hyS hmy hPy => ?_⟩
  have hlt : (ord m).val < (ord ⟨y, hyS⟩).val := hord m ⟨y, hyS⟩ hmy
  have hle : (ord ⟨y, hyS⟩).val ≤ (ord m).val :=
    hm_max ⟨y, hyS⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPy⟩)
  omega

/-- Every nonempty finite acyclic vertex set has a sink (no outgoing arc inside `S`). -/
private lemma exists_sink_on_acyclic {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {S : Finset V} (hA : AcyclicOn D S) (hne : S.Nonempty) :
    ∃ s ∈ S, ∀ u ∈ S, ¬ D.adj s u := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨s, hs, _, hno⟩ := exists_latest_on_acyclic hA (P := fun _ => True) ⟨x, hx, trivial⟩
  exact ⟨s, hs, fun u hu hsu => hno u hu hsu trivial⟩

/-- Lift a simple directed path in `D.induce S` to a simple directed path in `D` lying inside `S`. -/
private lemma lift_dirPath_from_induce {V : Type*} {D : Digraph V} {S : Finset V}
    {u v : {x : V // x ∈ S}} {p : List {x : V // x ∈ S}}
    (hp : IsDirPath (D.induce S) u v p) :
    IsDirPath D u.1 v.1 (p.map Subtype.val) ∧ ∀ x ∈ p.map Subtype.val, x ∈ S := by
  rcases hp with ⟨hne, hnd, hw, hhd, hlt⟩
  have hne' : p.map Subtype.val ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
  have hwalk : IsDirWalk D (p.map Subtype.val) := by
    clear hne hne' hnd hhd hlt
    induction p with
    | nil => trivial
    | cons a r ih =>
      cases r with
      | nil => trivial
      | cons b r' => exact ⟨hw.1, ih hw.2⟩
  refine ⟨⟨hne', hnd.map Subtype.val_injective, hwalk, ?_, ?_⟩, fun x hx => ?_⟩
  · rw [List.head_map, hhd]
  · rw [List.getLast_map, hlt]
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.2

/-- From any vertex `y` in an acyclic set `S`, there exists a sink `s ∈ S` of `S` reachable
from `y` inside `S` (both as `(D.induce S).Reaches` and as a lifted simple `IsDirPath`). -/
private lemma exists_sink_reachable_in_acyclic {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S : Finset V} (hA : AcyclicOn D S) {y : V} (hy : y ∈ S) :
    ∃ s : V, ∃ hs : s ∈ S,
      (D.induce S).Reaches ⟨y, hy⟩ ⟨s, hs⟩ ∧
      (∀ u ∈ S, ¬ D.adj s u) ∧
      ∃ p : List V, IsDirPath D y s p ∧ ∀ x ∈ p, x ∈ S := by
  let P : V → Prop := fun z => ∃ hz : z ∈ S, (D.induce S).Reaches ⟨y, hy⟩ ⟨z, hz⟩
  obtain ⟨s, hs, ⟨hs', hreach⟩, hno⟩ :=
    exists_latest_on_acyclic hA (P := P) ⟨y, hy, ⟨hy, Relation.ReflTransGen.refl⟩⟩
  have hsink : ∀ u ∈ S, ¬ D.adj s u := fun u hu hsu =>
    hno u hu hsu ⟨hu, hreach.trans (Relation.ReflTransGen.single hsu)⟩
  obtain ⟨p', hp'⟩ := reaches_iff_exists_dirPath.mp hreach
  obtain ⟨hp, hpS⟩ := lift_dirPath_from_induce hp'
  exact ⟨s, hs, hreach, hsink, p'.map Subtype.val, hp, hpS⟩

/-- Bundled data for a terminal `(3, 2, 2)` exchange SCC with fixed-position profile `(2, 2, 2)`. -/
private structure P222 {N : ℕ} (H : Digraph (Fin N)) (C : Finset (LabTriTriple N)) where
  hCE : MinCEK4 N H
  hC : IsTerminalExchangeSCC H C
  j : Fin 3 → Fin 3
  hr : ∀ i : Fin 3, (i, j i) ∈ fixedPos C
  hf : ∀ i : Fin 3, (i, j i + 1) ∈ fixedPos C
  ha : ∀ i : Fin 3, (i, j i + 2) ∈ changePos C
  s₀ : LabTriTriple N
  hs₀ : s₀ ∈ C

namespace P222

variable {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}

private abbrev r (ctx : P222 H C) (i : Fin 3) : Fin N := ctx.s₀ i (ctx.j i)
private abbrev f (ctx : P222 H C) (i : Fin 3) : Fin N := ctx.s₀ i (ctx.j i + 1)
private abbrev A (ctx : P222 H C) (i : Fin 3) : Finset (Fin N) := occSet C (i, ctx.j i + 2)
private noncomputable abbrev D (ctx : P222 H C) (i : Fin 3) : Finset (Fin N) :=
  (ctx.A i).filter fun w => ((changeVerts C).filter fun u => H.adj w u).card = 2

private lemma r_eq (ctx : P222 H C) (i : Fin 3) {s : LabTriTriple N} (hs : s ∈ C) :
    s i (ctx.j i) = ctx.r i := by
  obtain ⟨y, hy⟩ := (ctx.hC.mem_fixedPos_iff (i, ctx.j i)).mp (ctx.hr i)
  exact (hy s hs).trans (hy ctx.s₀ ctx.hs₀).symm

private lemma f_eq (ctx : P222 H C) (i : Fin 3) {s : LabTriTriple N} (hs : s ∈ C) :
    s i (ctx.j i + 1) = ctx.f i := by
  obtain ⟨y, hy⟩ := (ctx.hC.mem_fixedPos_iff (i, ctx.j i + 1)).mp (ctx.hf i)
  exact (hy s hs).trans (hy ctx.s₀ ctx.hs₀).symm

private lemma P_distinct (ctx : P222 H C) {a₁ b₁ a₂ b₂ : Fin 3} (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    ctx.s₀ a₁ b₁ ≠ ctx.s₀ a₂ b₂ :=
  fun heq => hne ((ctx.hC.hvalid ctx.s₀ ctx.hs₀).1 heq)

private lemma P_notW (ctx : P222 H C) {x : Fin N} (hxP : x ∈ fixedVerts C) : x ∉ changeVerts C :=
  fun hxW => Finset.disjoint_left.mp ctx.hC.fixedVerts_disjoint_changeVerts hxP hxW

private lemma ch_eq (ctx : P222 H C) :
    changePos C = {(0, ctx.j 0 + 2), (1, ctx.j 1 + 2), (2, ctx.j 2 + 2)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro hab
    have hb : b = ctx.j a + 2 := by
      by_contra hne
      rcases fin3_eq_or_add_one_of_ne_add_two hne with rfl | rfl
      · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) (ctx.hr a) hab
      · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) (ctx.hf a) hab
    fin_cases a <;> simp [hb]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ctx.ha _

private lemma P6 (ctx : P222 H C) : (fixedVerts C).card = 6 := by
  have hch3 : (changePos C).card = 3 := by
    rw [ctx.ch_eq, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  have h1 := ctx.hC.fixedPos_card_add_changePos_card
  have h2 := ctx.hC.fixedVerts_card_eq_fixedPos_card
  omega

private lemma P_mem_r (ctx : P222 H C) (i : Fin 3) : ctx.r i ∈ fixedVerts C :=
  Finset.mem_biUnion.mpr ⟨(i, ctx.j i), ctx.hr i,
    IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨ctx.s₀, ctx.hs₀, rfl⟩⟩

private lemma P_mem_f (ctx : P222 H C) (i : Fin 3) : ctx.f i ∈ fixedVerts C :=
  Finset.mem_biUnion.mpr ⟨(i, ctx.j i + 1), ctx.hf i,
    IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨ctx.s₀, ctx.hs₀, rfl⟩⟩

private lemma P_mem_iff (ctx : P222 H C) (x : Fin N) :
    x ∈ fixedVerts C ↔ (∃ i : Fin 3, x = ctx.r i) ∨ (∃ i : Fin 3, x = ctx.f i) := by
  constructor
  · intro hxP
    rcases Finset.mem_biUnion.mp hxP with ⟨⟨a, b⟩, habF, hxo⟩
    rcases IsTerminalExchangeSCC.mem_occSet_iff.mp hxo with ⟨s, hs, rfl⟩
    have hb_ne : b ≠ ctx.j a + 2 := fun hb =>
      Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) habF (hb ▸ ctx.ha a)
    rcases fin3_eq_or_add_one_of_ne_add_two hb_ne with rfl | rfl
    · exact Or.inl ⟨a, ctx.r_eq a hs⟩
    · exact Or.inr ⟨a, ctx.f_eq a hs⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ctx.P_mem_r i
    · exact ctx.P_mem_f i

private lemma W_eq (ctx : P222 H C) : changeVerts C = ctx.A 0 ∪ ctx.A 1 ∪ ctx.A 2 := by
  ext w
  simp only [changeVerts, ctx.ch_eq, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_union]
  constructor
  · rintro ⟨p, (rfl | rfl | rfl), hw⟩
    · exact Or.inl (Or.inl hw)
    · exact Or.inl (Or.inr hw)
    · exact Or.inr hw
  · rintro ((h0 | h1) | h2)
    · exact ⟨(0, ctx.j 0 + 2), Or.inl rfl, h0⟩
    · exact ⟨(1, ctx.j 1 + 2), Or.inr (Or.inl rfl), h1⟩
    · exact ⟨(2, ctx.j 2 + 2), Or.inr (Or.inr rfl), h2⟩

private lemma W_iff (ctx : P222 H C) (w : Fin N) : w ∈ changeVerts C ↔ ∃ i : Fin 3, w ∈ ctx.A i := by
  rw [ctx.W_eq]
  constructor
  · intro hw; simp only [Finset.mem_union] at hw
    rcases hw with (h0 | h1) | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  · rintro ⟨i, hi⟩
    simp only [Finset.mem_union]
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

private lemma A_sub_W (ctx : P222 H C) (i : Fin 3) : ctx.A i ⊆ changeVerts C :=
  fun w hw => (ctx.W_iff w).mpr ⟨i, hw⟩

private lemma Tri (ctx : P222 H C) (i : Fin 3) {a : Fin N} (ha_mem : a ∈ ctx.A i) :
    IsDirTriangle H (ctx.r i) (ctx.f i) a := by
  rcases IsTerminalExchangeSCC.mem_occSet_iff.mp ha_mem with ⟨s, hs, rfl⟩
  have h0 := isLabDisjTriple_tri_isDirTriangle (ctx.hC.hvalid s hs) i (ctx.j i)
  rwa [ctx.r_eq i hs, ctx.f_eq i hs] at h0

private lemma f_outW (ctx : P222 H C) (i : Fin 3) :
    outNeighbors H (ctx.f i) ∩ changeVerts C = ctx.A i := by
  have h1 := (ctx.hC.fixed_outNbr_inter_W ctx.hCE (fun _ hs => ctx.f_eq i hs)).2
  rw [fin3_add_one_add_one (ctx.j i)] at h1
  exact h1 (ctx.ha i)

private lemma r_outW (ctx : P222 H C) (i : Fin 3) :
    outNeighbors H (ctx.r i) ∩ changeVerts C = ∅ :=
  (ctx.hC.fixed_outNbr_inter_W ctx.hCE (fun _ hs => ctx.r_eq i hs)).1 (ctx.hf i)

private lemma A_le7 (ctx : P222 H C) (i : Fin 3) : (ctx.A i).card ≤ 7 := by
  have h1 := ctx.hC.occSet_card_le_seven_of_fixed_pred ctx.hCE (fun _ hs => ctx.f_eq i hs)
  rw [fin3_add_one_add_one (ctx.j i)] at h1
  exact h1 (ctx.ha i)

private lemma A_ge3 (ctx : P222 H C) (i : Fin 3) : 3 ≤ (ctx.A i).card :=
  ctx.hC.occSet_card_ge_three ctx.hCE (ctx.ha i)

private lemma A_minOut1 (ctx : P222 H C) (i : Fin 3) :
    ∀ a ∈ ctx.A i, 1 ≤ ((ctx.A i).filter fun u => H.adj a u).card := by
  intro a ha_mem
  obtain ⟨s, hs, _, _, _, _, _, _, ha_disp, _⟩ := ctx.hC.exists_entry_step ctx.hCE (ctx.ha i) ha_mem
  exact Finset.card_pos.mpr ⟨s i (ctx.j i + 2), Finset.mem_filter.mpr
    ⟨IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩, ha_disp⟩⟩

private lemma fw_iff (ctx : P222 H C) {w : Fin N} (hw : w ∈ changeVerts C) (i : Fin 3) :
    H.adj (ctx.f i) w ↔ w ∈ ctx.A i := by
  constructor
  · intro hfw
    have hm : w ∈ outNeighbors H (ctx.f i) ∩ changeVerts C :=
      Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr hfw, hw⟩
    rwa [ctx.f_outW i] at hm
  · intro hwA; exact (ctx.Tri i hwA).2.2.2.2.1

private lemma rw_no (ctx : P222 H C) {w : Fin N} (hw : w ∈ changeVerts C) (i : Fin 3) :
    ¬ H.adj (ctx.r i) w := by
  intro hrw
  have hm : w ∈ outNeighbors H (ctx.r i) ∩ changeVerts C :=
    Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr hrw, hw⟩
  rw [ctx.r_outW i] at hm; simp at hm

private lemma A_no_triple (ctx : P222 H C) (w : Fin N)
    (h0 : w ∈ ctx.A 0) (h1 : w ∈ ctx.A 1) : w ∉ ctx.A 2 := by
  intro h2
  have hwW : w ∈ changeVerts C := ctx.A_sub_W 0 h0
  have hsub : ({ctx.f 0, ctx.f 1, ctx.f 2} : Finset (Fin N)) ⊆ inNeighbors H w ∩ fixedVerts C := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr ((ctx.Tri 0 h0).2.2.2.2.1), ctx.P_mem_f 0⟩
    · exact Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr ((ctx.Tri 1 h1).2.2.2.2.1), ctx.P_mem_f 1⟩
    · exact Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr ((ctx.Tri 2 h2).2.2.2.2.1), ctx.P_mem_f 2⟩
  have h3 : ({ctx.f 0, ctx.f 1, ctx.f 2} : Finset (Fin N)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ctx.P_distinct (by simp), ctx.P_distinct (by simp)⟩),
        Finset.card_pair (ctx.P_distinct (by simp))]
  have hle := Finset.card_le_card hsub
  have h2' := ctx.hC.W_inNbr_P_le_two ctx.hCE hwW
  omega

private lemma W_deg_range (ctx : P222 H C) {w : Fin N} (hw : w ∈ changeVerts C) :
    2 ≤ ((changeVerts C).filter fun u => H.adj w u).card ∧
    ((changeVerts C).filter fun u => H.adj w u).card ≤ 3 := by
  have hub := ctx.hC.W_outDeg_le ctx.hCE hw
  have hsum := ctx.hC.W_outDeg_add_P_eq_seven ctx.hCE hw
  have hP6 := ctx.P6
  obtain ⟨i, hi⟩ := (ctx.W_iff w).mp hw
  have hsub : ((fixedVerts C).filter fun u => H.adj w u) ⊆ (fixedVerts C).erase (ctx.f i) := fun u hu =>
    Finset.mem_erase.mpr ⟨fun h => ctx.hCE.oriented _ _ (ctx.Tri i hi).2.2.2.2.1
      (h ▸ (Finset.mem_filter.mp hu).2), (Finset.mem_filter.mp hu).1⟩
  have hP5 : ((fixedVerts C).filter fun u => H.adj w u).card ≤ 5 := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (ctx.P_mem_f i), hP6] at hle; exact hle
  omega

private lemma ov_spec (ctx : P222 H C) {i₁ i₂ : Fin 3} (hne : i₁ ≠ i₂) {w : Fin N}
    (h1 : w ∈ ctx.A i₁) (h2 : w ∈ ctx.A i₂) :
    ((changeVerts C).filter fun u => H.adj w u).card = 3 ∧
    ∀ x ∈ fixedVerts C, x ≠ ctx.f i₁ → x ≠ ctx.f i₂ → H.adj w x := by
  have hwW : w ∈ changeVerts C := ctx.A_sub_W i₁ h1
  have hub := (ctx.W_deg_range hwW).2
  have hsum := ctx.hC.W_outDeg_add_P_eq_seven ctx.hCE hwW
  have hP6 := ctx.P6
  have hfne : ctx.f i₁ ≠ ctx.f i₂ := ctx.P_distinct (fun h => hne (Prod.mk.inj h).1)
  have hsub : ((fixedVerts C).filter fun u => H.adj w u) ⊆ ((fixedVerts C).erase (ctx.f i₁)).erase (ctx.f i₂) :=
    fun u hu => Finset.mem_erase.mpr ⟨fun h => ctx.hCE.oriented _ _ (ctx.Tri i₂ h2).2.2.2.2.1
      (h ▸ (Finset.mem_filter.mp hu).2),
      Finset.mem_erase.mpr ⟨fun h => ctx.hCE.oriented _ _ (ctx.Tri i₁ h1).2.2.2.2.1
        (h ▸ (Finset.mem_filter.mp hu).2), (Finset.mem_filter.mp hu).1⟩⟩
  have hcard4 : (((fixedVerts C).erase (ctx.f i₁)).erase (ctx.f i₂)).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hfne.symm, ctx.P_mem_f i₂⟩),
      Finset.card_erase_of_mem (ctx.P_mem_f i₁), hP6]
  have hle4 := (Finset.card_le_card hsub).trans hcard4.le
  have hW3 : ((changeVerts C).filter fun u => H.adj w u).card = 3 := by omega
  have hP4 : ((fixedVerts C).filter fun u => H.adj w u).card = 4 := by omega
  have heq : ((fixedVerts C).filter fun u => H.adj w u) = ((fixedVerts C).erase (ctx.f i₁)).erase (ctx.f i₂) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨hW3, fun x hxP hx1 hx2 => ?_⟩
  exact (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_erase.mpr
    ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hxP⟩⟩)).2

private lemma deg2_spec (ctx : P222 H C) {i : Fin 3} {w : Fin N} (hwA : w ∈ ctx.A i)
    (hdeg2 : ((changeVerts C).filter fun u => H.adj w u).card = 2) :
    (∀ x ∈ fixedVerts C, x ≠ ctx.f i → H.adj w x) ∧ ∀ i' : Fin 3, i' ≠ i → w ∉ ctx.A i' := by
  have hwW : w ∈ changeVerts C := ctx.A_sub_W i hwA
  have hsum := ctx.hC.W_outDeg_add_P_eq_seven ctx.hCE hwW
  have hP6 := ctx.P6
  have hsub : ((fixedVerts C).filter fun u => H.adj w u) ⊆ (fixedVerts C).erase (ctx.f i) := fun u hu =>
    Finset.mem_erase.mpr ⟨fun h => ctx.hCE.oriented _ _ (ctx.Tri i hwA).2.2.2.2.1
      (h ▸ (Finset.mem_filter.mp hu).2), (Finset.mem_filter.mp hu).1⟩
  have hcard5 : ((fixedVerts C).erase (ctx.f i)).card = 5 := by
    rw [Finset.card_erase_of_mem (ctx.P_mem_f i), hP6]
  have heq : ((fixedVerts C).filter fun u => H.adj w u) = (fixedVerts C).erase (ctx.f i) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨fun x hxP hxf => (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_erase.mpr ⟨hxf, hxP⟩)).2,
    fun i' hne hwA' => ?_⟩
  have h3 := (ctx.ov_spec hne hwA' hwA).1
  omega

private lemma deg3_hits_all_A (ctx : P222 H C) {w : Fin N} (hw : w ∈ changeVerts C)
    (hdeg3 : ((changeVerts C).filter fun u => H.adj w u).card = 3) (k : Fin 3) :
    ∃ u ∈ ctx.A k, H.adj w u := by
  obtain ⟨i, hi⟩ := (ctx.W_iff w).mp hw
  obtain ⟨s, hs, _, _, _, hw322, _, _, _, _⟩ := ctx.hC.exists_entry_step ctx.hCE (ctx.ha i) hi
  let T3 : Finset (Fin N) := {s 0 (ctx.j 0 + 2), s 1 (ctx.j 1 + 2), s 2 (ctx.j 2 + 2)}
  have hT3_card : T3.card = 3 := by
    have hne01 : s 0 (ctx.j 0 + 2) ≠ s 1 (ctx.j 1 + 2) := fun h => by
      have := Prod.mk.inj ((ctx.hC.hvalid s hs).1 h); simp at this
    have hne02 : s 0 (ctx.j 0 + 2) ≠ s 2 (ctx.j 2 + 2) := fun h => by
      have := Prod.mk.inj ((ctx.hC.hvalid s hs).1 h); simp at this
    have hne12 : s 1 (ctx.j 1 + 2) ≠ s 2 (ctx.j 2 + 2) := fun h => by
      have := Prod.mk.inj ((ctx.hC.hvalid s hs).1 h); simp at this
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  have hsub : ((changeVerts C).filter fun u => H.adj w u) ⊆ T3 := by
    intro u hu
    obtain ⟨huW, hwu⟩ := Finset.mem_filter.mp hu
    have huT : u ∈ tripleVerts s := by by_contra hnot; exact hw322.2.1 u hnot hwu
    rcases mem_tripleVerts_iff.mp huT with ⟨a, b, rfl⟩
    have hb : b = ctx.j a + 2 := by
      by_contra hneb
      rcases fin3_eq_or_add_one_of_ne_add_two hneb with rfl | rfl
      · exact ctx.P_notW (ctx.r_eq a hs ▸ ctx.P_mem_r a) huW
      · exact ctx.P_notW (ctx.f_eq a hs ▸ ctx.P_mem_f a) huW
    subst hb
    fin_cases a <;> simp [T3]
  have heq : ((changeVerts C).filter fun u => H.adj w u) = T3 :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : s k (ctx.j k + 2) ∈ T3 := by fin_cases k <;> simp [T3]
  exact ⟨s k (ctx.j k + 2), IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩,
    (Finset.mem_filter.mp (heq.symm ▸ hmem)).2⟩

private lemma W_out_le1_of_disj (ctx : P222 H C) {i : Fin 3}
    (hdisj : ∀ m : Fin 3, m ≠ i → Disjoint (ctx.A i) (ctx.A m))
    {x : Fin N} (hx : x ∈ changeVerts C \ ctx.A i) :
    ((ctx.A i).filter fun u => H.adj x u).card ≤ 1 := by
  obtain ⟨hxW, _⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨m, hm⟩ := (ctx.W_iff x).mp hxW
  obtain ⟨s, hs, _, _, _, hx322, _, _, _, _⟩ := ctx.hC.exists_entry_step ctx.hCE (ctx.ha m) hm
  have hsub : ((ctx.A i).filter fun u => H.adj x u) ⊆ {s i (ctx.j i + 2)} := by
    intro u hu
    obtain ⟨huA, hxu⟩ := Finset.mem_filter.mp hu
    have huT : u ∈ tripleVerts s := by by_contra hnot; exact hx322.2.1 u hnot hxu
    rcases mem_tripleVerts_iff.mp huT with ⟨a, b, rfl⟩
    have hb : b = ctx.j a + 2 := by
      by_contra hneb
      rcases fin3_eq_or_add_one_of_ne_add_two hneb with rfl | rfl
      · exact ctx.P_notW (ctx.r_eq a hs ▸ ctx.P_mem_r a) (ctx.A_sub_W i huA)
      · exact ctx.P_notW (ctx.f_eq a hs ▸ ctx.P_mem_f a) (ctx.A_sub_W i huA)
    subst hb
    have hai : a = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj a hne) huA
        (IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩)
    subst hai; simp
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma W_transversal_acyc (ctx : P222 H C) (a : Fin 3 → Fin N)
    (ha_mem : ∀ i : Fin 3, a i ∈ ctx.A i) (ha_inj : Function.Injective a) :
    AcyclicOn H (changeVerts C \ {a 0, a 1, a 2}) := by
  rw [acyclicOn_iff_no_dirCycle_in]
  intro cy hcy hcy_sub
  have htri_disj : ∀ {m₁ m₂ : Fin 3}, m₁ ≠ m₂ →
      ∀ v, v ∈ ([ctx.r m₁, ctx.f m₁, a m₁] : List (Fin N)) → v ∉ [ctx.r m₂, ctx.f m₂, a m₂] := by
    intro m₁ m₂ hne v h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact ctx.P_distinct (fun he => hne (Prod.mk.inj he).1) h
    · exact ctx.P_distinct (fun he => hne (Prod.mk.inj he).1) h
    · exact ctx.P_notW (ctx.P_mem_r m₁) (h ▸ ctx.A_sub_W m₂ (ha_mem m₂))
    · exact ctx.P_distinct (fun he => hne (Prod.mk.inj he).1) h
    · exact ctx.P_distinct (fun he => hne (Prod.mk.inj he).1) h
    · exact ctx.P_notW (ctx.P_mem_f m₁) (h ▸ ctx.A_sub_W m₂ (ha_mem m₂))
    · exact ctx.P_notW (ctx.P_mem_r m₂) (h.symm ▸ ctx.A_sub_W m₁ (ha_mem m₁))
    · exact ctx.P_notW (ctx.P_mem_f m₂) (h.symm ▸ ctx.A_sub_W m₁ (ha_mem m₁))
    · exact hne (ha_inj h)
  have htri_cy : ∀ m : Fin 3, ∀ v, v ∈ ([ctx.r m, ctx.f m, a m] : List (Fin N)) → v ∉ cy := by
    intro m v h1 h2
    obtain ⟨hvW, hv_not⟩ := Finset.mem_sdiff.mp (hcy_sub v h2)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl
    · exact ctx.P_notW (ctx.P_mem_r m) hvW
    · exact ctx.P_notW (ctx.P_mem_f m) hvW
    · exact hv_not (by fin_cases m <;> simp)
  exact ctx.hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
    (ctx.Tri 0 (ha_mem 0)).isDirCycle (ctx.Tri 1 (ha_mem 1)).isDirCycle (ctx.Tri 2 (ha_mem 2)).isDirCycle hcy
    (htri_disj (by decide)) (htri_disj (by decide)) (htri_cy 0)
    (htri_disj (by decide)) (htri_cy 1) (htri_cy 2))

private lemma T7_cap (ctx : P222 H C) {i₁ i₂ i₃ : Fin 3} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    (ctx.A i₁ ∩ ctx.A i₂).card + (ctx.D i₁).card + (ctx.D i₂).card ≤ 3 := by
  by_contra hgt
  let U : Finset (Fin N) := (ctx.A i₁ ∩ ctx.A i₂) ∪ ctx.D i₁ ∪ ctx.D i₂
  let V : Finset (Fin N) := {ctx.r 0, ctx.r 1, ctx.r 2, ctx.f i₃}
  have hdisj1 : Disjoint (ctx.A i₁ ∩ ctx.A i₂) (ctx.D i₁) := Finset.disjoint_left.mpr fun w h1 h2 =>
    (ctx.deg2_spec (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h2).2).2 i₂ h12.symm
      (Finset.mem_inter.mp h1).2
  have hdisj2 : Disjoint ((ctx.A i₁ ∩ ctx.A i₂) ∪ ctx.D i₁) (ctx.D i₂) := Finset.disjoint_left.mpr fun w h1 h2 => by
    have hnot1 := (ctx.deg2_spec (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h2).2).2 i₁ h12
    rcases Finset.mem_union.mp h1 with h12m | hd1
    · exact hnot1 (Finset.mem_inter.mp h12m).1
    · exact hnot1 (Finset.mem_filter.mp hd1).1
  have hU4 : 4 ≤ U.card := by
    dsimp only [U]
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
    omega
  have hV4 : 4 ≤ V.card := by
    have hne_rf : ∀ k : Fin 3, ctx.r k ≠ ctx.f i₃ := fun k =>
      ctx.P_distinct (fun he => by
        have ⟨h1, h2⟩ := Prod.mk.inj he
        subst h1; exact (fin3_add_one_ne (ctx.j k)).symm h2)
    dsimp only [V]
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ctx.P_distinct (by simp), ctx.P_distinct (by simp), hne_rf 0⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ctx.P_distinct (by simp), hne_rf 1⟩),
        Finset.card_pair (hne_rf 2)]
  have hU_Y : ∀ w ∈ U, OnTriangle H w := fun w hw => by
    refine ctx.hC.changeVerts_onTriangle ?_
    rcases Finset.mem_union.mp hw with h12d | hd2
    · rcases Finset.mem_union.mp h12d with h12m | hd1
      · exact ctx.A_sub_W i₁ (Finset.mem_inter.mp h12m).1
      · exact ctx.A_sub_W i₁ (Finset.mem_filter.mp hd1).1
    · exact ctx.A_sub_W i₂ (Finset.mem_filter.mp hd2).1
  have hUV : ∀ w ∈ U, ∀ x ∈ V, H.adj w x := by
    intro w hw x hx
    have hxP : x ∈ fixedVerts C := by
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ctx.P_mem_r 0
      · exact ctx.P_mem_r 1
      · exact ctx.P_mem_r 2
      · exact ctx.P_mem_f i₃
    have hne_f : ∀ m : Fin 3, m ≠ i₃ → x ≠ ctx.f m := fun m hm => by
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ctx.P_distinct (fun he => by have ⟨h1, h2⟩ := Prod.mk.inj he; subst h1; exact (fin3_add_one_ne _).symm h2)
      · exact ctx.P_distinct (fun he => by have ⟨h1, h2⟩ := Prod.mk.inj he; subst h1; exact (fin3_add_one_ne _).symm h2)
      · exact ctx.P_distinct (fun he => by have ⟨h1, h2⟩ := Prod.mk.inj he; subst h1; exact (fin3_add_one_ne _).symm h2)
      · exact ctx.P_distinct (fun he => hm.symm (Prod.mk.inj he).1)
    rcases Finset.mem_union.mp hw with h12d | hd2
    · rcases Finset.mem_union.mp h12d with h12m | hd1
      · exact (ctx.ov_spec h12 (Finset.mem_inter.mp h12m).1 (Finset.mem_inter.mp h12m).2).2 x hxP
          (hne_f i₁ h13) (hne_f i₂ h23)
      · exact (ctx.deg2_spec (Finset.mem_filter.mp hd1).1 (Finset.mem_filter.mp hd1).2).1 x hxP (hne_f i₁ h13)
    · exact (ctx.deg2_spec (Finset.mem_filter.mp hd2).1 (Finset.mem_filter.mp hd2).2).1 x hxP (hne_f i₂ h23)
  exact minCEK4_no_K44_on_Y ctx.hCE (U := U) (V := V) hU_Y hU4 hV4 hUV

private lemma Cyc_hall (ctx : P222 H C) {K : List (Fin N)} (hK : IsDirCycle H K)
    (hKW : ∀ v ∈ K, v ∈ changeVerts C) :
    (∃ i : Fin 3, ctx.A i ⊆ K.toFinset) ∨
    (∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ ((ctx.A i₁ ∪ ctx.A i₂) \ K.toFinset).card ≤ 1) ∨
    (changeVerts C \ K.toFinset).card ≤ 2 := by
  have hno : ∀ x₀ ∈ ctx.A 0 \ K.toFinset, ∀ x₁ ∈ ctx.A 1 \ K.toFinset, ∀ x₂ ∈ ctx.A 2 \ K.toFinset,
      x₀ = x₁ ∨ x₀ = x₂ ∨ x₁ = x₂ := by
    intro x₀ hx₀ x₁ hx₁ x₂ hx₂
    by_contra hne; push Not at hne
    let a : Fin 3 → Fin N := ![x₀, x₁, x₂]
    have ha_mem : ∀ i : Fin 3, a i ∈ ctx.A i := fun i => by
      fin_cases i
      · exact (Finset.mem_sdiff.mp hx₀).1
      · exact (Finset.mem_sdiff.mp hx₁).1
      · exact (Finset.mem_sdiff.mp hx₂).1
    have ha_inj : Function.Injective a := fun m₁ m₂ heq => by
      fin_cases m₁ <;> fin_cases m₂
      · rfl
      · exact (hne.1 heq).elim
      · exact (hne.2.1 heq).elim
      · exact (hne.1 heq.symm).elim
      · rfl
      · exact (hne.2.2 heq).elim
      · exact (hne.2.1 heq.symm).elim
      · exact (hne.2.2 heq.symm).elim
      · rfl
    refine acyclicOn_iff_no_dirCycle_in.mp (ctx.W_transversal_acyc a ha_mem ha_inj) K hK fun v hv => ?_
    refine Finset.mem_sdiff.mpr ⟨hKW v hv, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, a, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact ⟨fun h => (Finset.mem_sdiff.mp hx₀).2 (List.mem_toFinset.mpr (h ▸ hv)),
           fun h => (Finset.mem_sdiff.mp hx₁).2 (List.mem_toFinset.mpr (h ▸ hv)),
           fun h => (Finset.mem_sdiff.mp hx₂).2 (List.mem_toFinset.mpr (h ▸ hv))⟩
  rcases hall_three_slots (ctx.A 0 \ K.toFinset) (ctx.A 1 \ K.toFinset) (ctx.A 2 \ K.toFinset) hno with
    h0 | h1 | h2 | h01 | h02 | h12 | h012
  · exact Or.inl ⟨0, Finset.sdiff_eq_empty_iff_subset.mp h0⟩
  · exact Or.inl ⟨1, Finset.sdiff_eq_empty_iff_subset.mp h1⟩
  · exact Or.inl ⟨2, Finset.sdiff_eq_empty_iff_subset.mp h2⟩
  · exact Or.inr (Or.inl ⟨0, 1, by decide, by rwa [Finset.union_sdiff_distrib]⟩)
  · exact Or.inr (Or.inl ⟨0, 2, by decide, by rwa [Finset.union_sdiff_distrib]⟩)
  · exact Or.inr (Or.inl ⟨1, 2, by decide, by rwa [Finset.union_sdiff_distrib]⟩)
  · exact Or.inr (Or.inr (by rw [ctx.W_eq, Finset.union_sdiff_distrib, Finset.union_sdiff_distrib]; exact h012))

private lemma not_all_disj (ctx : P222 H C) :
    ¬ (Disjoint (ctx.A 0) (ctx.A 1) ∧ Disjoint (ctx.A 0) (ctx.A 2) ∧ Disjoint (ctx.A 1) (ctx.A 2)) := by
  rintro ⟨hd01, hd02, hd12⟩
  have hP6 := ctx.P6
  obtain ⟨u, huS, _, _, _⟩ := ctx.hC.exists_arc_S_to_W_of_fixed_ge_four ctx.hCE (by omega)
  obtain ⟨Cu, hCu_ind, hCu_in⟩ := minCEK4_inCycle ctx.hCE u
  have hCu_notW : ∀ v ∈ Cu, v ∉ changeVerts C := fun v hv hvW => ctx.hC.no_W_to_S ctx.hCE hvW huS (hCu_in v hv)
  obtain ⟨c0, hc0, hc0A⟩ := ctx.hC.occSet_has_cycle ctx.hCE (ctx.ha 0)
  obtain ⟨c1, hc1, hc1A⟩ := ctx.hC.occSet_has_cycle ctx.hCE (ctx.ha 1)
  obtain ⟨c2, hc2, hc2A⟩ := ctx.hC.occSet_has_cycle ctx.hCE (ctx.ha 2)
  exact ctx.hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad hCu_ind.1 hc0 hc1 hc2
    (fun v h1 h2 => hCu_notW v h1 (ctx.A_sub_W 0 (hc0A v h2)))
    (fun v h1 h2 => hCu_notW v h1 (ctx.A_sub_W 1 (hc1A v h2)))
    (fun v h1 h2 => hCu_notW v h1 (ctx.A_sub_W 2 (hc2A v h2)))
    (fun v h1 h2 => Finset.disjoint_left.mp hd01 (hc0A v h1) (hc1A v h2))
    (fun v h1 h2 => Finset.disjoint_left.mp hd02 (hc0A v h1) (hc2A v h2))
    (fun v h1 h2 => Finset.disjoint_left.mp hd12 (hc1A v h1) (hc2A v h2)))

private lemma subcase_A11_sym (ctx : P222 H C) {c x y : Fin 3} {rc : Fin N}
    {Kx Ky : List (Fin N)}
    (hrc_c : rc ∈ ctx.A c)
    (hxy : x ≠ y) (hxc : x ≠ c) (hyc : y ≠ c)
    (hKx_ind : IsInducedDirCycle H Kx) (hKy_ind : IsInducedDirCycle H Ky)
    (hKx_eq : Kx.toFinset = ctx.A x) (hKy_eq : Ky.toFinset = ctx.A y)
    (hKxy_disj : ∀ v : Fin N, v ∈ Kx → v ∉ Ky)
    (hrcx : rc ∉ ctx.A x) (hrcy : rc ∉ ctx.A y)
    (he_le : ((ctx.A y).filter fun u => ((ctx.A x).filter (H.adj u)).Nonempty).card ≤
      ((ctx.A x).filter fun u => ((ctx.A y).filter (H.adj u)).Nonempty).card) : False := by
  have hCE := ctx.hCE; have hC := ctx.hC
  set P := fixedVerts C; set W := changeVerts C; set S := outsideVerts C
  set r := ctx.r; set f := ctx.f; set A := ctx.A; set D := ctx.D
  have hP_distinct : ∀ {a₁ b₁ a₂ b₂ : Fin 3}, (a₁, b₁) ≠ (a₂, b₂) → ctx.s₀ a₁ b₁ ≠ ctx.s₀ a₂ b₂ :=
    fun hne => ctx.P_distinct hne
  have hP_notW : ∀ t ∈ P, t ∉ W := fun _ ht => ctx.P_notW ht
  have hP_mem_r : ∀ i : Fin 3, r i ∈ P := ctx.P_mem_r
  have hP_mem_f : ∀ i : Fin 3, f i ∈ P := ctx.P_mem_f
  have hP_mem_iff : ∀ t : Fin N, t ∈ P ↔ (∃ i : Fin 3, t = r i) ∨ (∃ i : Fin 3, t = f i) := ctx.P_mem_iff
  have hW_iff : ∀ w : Fin N, w ∈ W ↔ ∃ i : Fin 3, w ∈ A i := ctx.W_iff
  have hA_sub_W : ∀ i : Fin 3, A i ⊆ W := ctx.A_sub_W
  have hTri : ∀ (i : Fin 3) {a : Fin N}, a ∈ A i → IsDirTriangle H (r i) (f i) a := fun i _ ha => ctx.Tri i ha
  have hA_le7 : ∀ i : Fin 3, (A i).card ≤ 7 := ctx.A_le7
  have hA_ge3 : ∀ i : Fin 3, 3 ≤ (A i).card := ctx.A_ge3
  have hfw_iff : ∀ {w : Fin N}, w ∈ W → ∀ i : Fin 3, H.adj (f i) w ↔ w ∈ A i := fun hw => ctx.fw_iff hw
  have hrw_no : ∀ {w : Fin N}, w ∈ W → ∀ i : Fin 3, ¬ H.adj (r i) w := fun hw => ctx.rw_no hw
  have hW_deg_range : ∀ w ∈ W, 2 ≤ (W.filter fun u => H.adj w u).card ∧ (W.filter fun u => H.adj w u).card ≤ 3 :=
    fun _ hw => ctx.W_deg_range hw
  have hdeg2_spec : ∀ {i : Fin 3} {w : Fin N}, w ∈ A i → (W.filter fun u => H.adj w u).card = 2 →
      (∀ t ∈ P, t ≠ f i → H.adj w t) ∧ ∀ i' : Fin 3, i' ≠ i → w ∉ A i' := fun hw h2 => ctx.deg2_spec hw h2
  have hdeg3_hits_all_A : ∀ {w : Fin N}, w ∈ W → (W.filter fun u => H.adj w u).card = 3 →
      ∀ k : Fin 3, ∃ u ∈ A k, H.adj w u := fun hw h3 => ctx.deg3_hits_all_A hw h3
  have hW_out_le1_of_disj : ∀ {i : Fin 3}, (∀ m : Fin 3, m ≠ i → Disjoint (A i) (A m)) →
      ∀ u ∈ W \ A i, ((A i).filter fun t => H.adj u t).card ≤ 1 := fun hd _ hu => ctx.W_out_le1_of_disj hd hu
  have hW_transversal_acyc : ∀ (a : Fin 3 → Fin N), (∀ i : Fin 3, a i ∈ A i) →
      Function.Injective a → AcyclicOn H (W \ {a 0, a 1, a 2}) := ctx.W_transversal_acyc
  have hT7_cap : ∀ {i₁ i₂ i₃ : Fin 3}, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      (A i₁ ∩ A i₂).card + (D i₁).card + (D i₂).card ≤ 3 := fun h1 h2 h3 => ctx.T7_cap h1 h2 h3
  have hnot_all_disj : ¬ (Disjoint (A 0) (A 1) ∧ Disjoint (A 0) (A 2) ∧ Disjoint (A 1) (A 2)) := ctx.not_all_disj
  have hLx3 : 3 ≤ Kx.length := oriented_dicycle_length_ge_three hCE.oriented hKx_ind.1
  have hLy3 : 3 ≤ Ky.length := oriented_dicycle_length_ge_three hCE.oriented hKy_ind.1
  have hxy_disj : Disjoint (A x) (A y) := Finset.disjoint_left.mpr fun v h1 h2 =>
    hKxy_disj v (List.mem_toFinset.mp (hKx_eq.symm ▸ h1)) (List.mem_toFinset.mp (hKy_eq.symm ▸ h2))
  -- Mixed-cycle shortcut rule: for `Kx[ia] → Ky[iy]` and `Ky[ib] → Kx[ix]`, either `ix = ia⁺` or `iy = ib⁺`.
  have hmix_rule : ∀ {ia ix : ℕ} (hia : ia < Kx.length) (hix : ix < Kx.length)
      {ib iy : ℕ} (hib : ib < Ky.length) (hiy : iy < Ky.length),
      H.adj (Kx[ia]'hia) (Ky[iy]'hiy) → H.adj (Ky[ib]'hib) (Kx[ix]'hix) →
      ix = (ia + 1) % Kx.length ∨ iy = (ib + 1) % Ky.length := by
    intro ia ix hia hix ib iy hib hiy h1 h2
    by_contra hno; push Not at hno
    obtain ⟨Cmix, hCmix, hCsub, hmissX, hmissY, _⟩ :=
      mixed_cycle_shortcut hKx_ind.1 hKy_ind.1 hKxy_disj hia hix hib hiy h1 h2
    let vx := Kx[(ia + 1) % Kx.length]'(Nat.mod_lt _ (by omega))
    let vy := Ky[(ib + 1) % Ky.length]'(Nat.mod_lt _ (by omega))
    have hvxA : vx ∈ A x := hKx_eq ▸ List.mem_toFinset.mpr (List.getElem_mem _)
    have hvyA : vy ∈ A y := hKy_eq ▸ List.mem_toFinset.mpr (List.getElem_mem _)
    let tr : Fin 3 → Fin N := fun m => if m = x then vx else if m = y then vy else rc
    have htr_mem : ∀ m : Fin 3, tr m ∈ A m := fun m => by
      dsimp only [tr]; split_ifs with hm1 hm2
      · exact hm1 ▸ hvxA
      · exact hm2 ▸ hvyA
      · have hmc : m = c := fin3_third_eq hxy hxc hyc hm1 hm2
        exact hmc ▸ hrc_c
    have htr_inj : Function.Injective tr := fun m₁ m₂ heq => by
      by_contra hne
      have hne_val : tr m₁ ≠ tr m₂ := by
        dsimp only [tr]
        by_cases h1x : m₁ = x <;> by_cases h2x : m₂ = x
        · exact (hne (h1x.trans h2x.symm)).elim
        · simp only [h1x, h2x, ↓reduceIte]; split_ifs
          · exact fun h => Finset.disjoint_left.mp hxy_disj hvxA (h ▸ hvyA)
          · exact fun h => hrcx (h ▸ hvxA)
        · simp only [h1x, h2x, ↓reduceIte]; split_ifs
          · exact fun h => Finset.disjoint_left.mp hxy_disj (h ▸ hvxA) hvyA
          · exact fun h => hrcx (h.symm ▸ hvxA)
        · simp only [h1x, h2x, ↓reduceIte]
          by_cases h1y : m₁ = y <;> by_cases h2y : m₂ = y
          · exact (hne (h1y.trans h2y.symm)).elim
          · simp only [h1y, h2y, ↓reduceIte]; exact fun h => hrcy (h ▸ hvyA)
          · simp only [h1y, h2y, ↓reduceIte]; exact fun h => hrcy (h.symm ▸ hvyA)
          · exact (hne ((fin3_third_eq hxy hxc hyc h1x h1y).trans
              (fin3_third_eq hxy hxc hyc h2x h2y).symm)).elim
      exact hne_val heq
    refine acyclicOn_iff_no_dirCycle_in.mp (hW_transversal_acyc tr htr_mem htr_inj)
      Cmix hCmix fun v hv => Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rcases hCsub v hv with hX | hY
      · exact hA_sub_W x (hKx_eq ▸ List.mem_toFinset.mpr hX)
      · exact hA_sub_W y (hKy_eq ▸ List.mem_toFinset.mpr hY)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have hnot_tr : ∀ m : Fin 3, v ≠ tr m := fun m h => by
        dsimp only [tr] at h; split_ifs at h
        · exact hmissX hno.1 (by dsimp only [vx] at h; exact h ▸ hv)
        · exact hmissY hno.2 (by dsimp only [vy] at h; exact h ▸ hv)
        · rcases hCsub v hv with hX | hY
          · exact hrcx (h ▸ hKx_eq ▸ List.mem_toFinset.mpr hX)
          · exact hrcy (h ▸ hKy_eq ▸ List.mem_toFinset.mpr hY)
      exact ⟨hnot_tr 0, hnot_tr 1, hnot_tr 2⟩
  -- Helper: any degree-2 vertex in `D z` (`z ∈ {x, y}`, partner `z' ∈ {y, x}`) has `S ⊬ v` and
  -- receives from at least `2` vertices of `A z'`.
  have hdeg2_noS_and_recv2 : ∀ (z z' : Fin 3) (Kz : List (Fin N)),
      z ≠ z' → z ≠ c → z' ≠ c →
      IsInducedDirCycle H Kz → Kz.toFinset = A z → Disjoint (A z) (A z') →
      rc ∉ A z → rc ∉ A z' →
      ∀ v ∈ D z, (∀ u ∈ S, ¬ H.adj u v) ∧ 2 ≤ ((A z').filter fun u => H.adj u v).card := by
    intro z z' Kz hzz' hzc hz'c hKz_ind hKz_eq hzz'_disj hrcz hrcz' v hvD
    obtain ⟨hvA, hv2⟩ := Finset.mem_filter.mp hvD
    have hvW : v ∈ W := hA_sub_W z hvA
    have hv_noS : ∀ u ∈ S, ¬ H.adj u v := by
      intro u huS huv
      obtain ⟨_, _, _, _, _, _, _, Cu, hCu_ind, _, hCu_sub⟩ :=
        hC.earliest_arc_S_to_W hCE hvW ⟨u, huS, huv⟩
      have hCu_Sf : ∀ t ∈ Cu, t ∈ S ∨ t = f z := fun t ht => by
        rcases Finset.mem_union.mp (hCu_sub t ht) with htS | htP
        · exact Or.inl htS
        · right
          obtain ⟨htP', htno⟩ := Finset.mem_sdiff.mp htP
          by_contra hne
          exact htno (mem_outNeighbors_iff.mpr ((hdeg2_spec hvA hv2).1 t htP' hne))
      obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (show 0 < (A z').card by have := hA_ge3 z'; omega)
      have hdisj_tri : ∀ {m₁ m₂ : Fin 3} {v₁ v₂ : Fin N}, m₁ ≠ m₂ → v₁ ∈ A m₁ → v₂ ∈ A m₂ → v₁ ≠ v₂ →
          ∀ t, t ∈ ([r m₁, f m₁, v₁] : List (Fin N)) → t ∉ [r m₂, f m₂, v₂] := by
        intro m₁ m₂ v₁ v₂ hne h1 h2 hvne t ht1 ht2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1 ht2
        rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with h | h | h
        · exact hP_distinct (fun he => hne (Prod.mk.inj he).1) h
        · exact hP_distinct (fun he => hne (Prod.mk.inj he).1) h
        · exact hP_notW _ (hP_mem_r m₁) (h ▸ hA_sub_W m₂ h2)
        · exact hP_distinct (fun he => hne (Prod.mk.inj he).1) h
        · exact hP_distinct (fun he => hne (Prod.mk.inj he).1) h
        · exact hP_notW _ (hP_mem_f m₁) (h ▸ hA_sub_W m₂ h2)
        · exact hP_notW _ (hP_mem_r m₂) (h.symm ▸ hA_sub_W m₁ h1)
        · exact hP_notW _ (hP_mem_f m₂) (h.symm ▸ hA_sub_W m₁ h1)
        · exact hvne h
      refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
        hCu_ind.1 hKz_ind.1 (hTri z' hb0).isDirCycle (hTri c hrc_c).isDirCycle
        ?_ ?_ ?_ ?_ ?_ ?_)
      · intro t h1 h2
        have htW : t ∈ W := hA_sub_W z (hKz_eq ▸ List.mem_toFinset.mpr h2)
        rcases hCu_Sf t h1 with htS | rfl
        · exact (Finset.mem_sdiff.mp htS).2 (Finset.mem_union_right _ htW)
        · exact hP_notW _ (hP_mem_f z) htW
      · intro t h1 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases hCu_Sf t h1 with htS | rfl
        · rcases h2 with rfl | rfl | rfl
          · exact (Finset.mem_sdiff.mp htS).2 (Finset.mem_union_left _ (hP_mem_r z'))
          · exact (Finset.mem_sdiff.mp htS).2 (Finset.mem_union_left _ (hP_mem_f z'))
          · exact (Finset.mem_sdiff.mp htS).2 (Finset.mem_union_right _ (hA_sub_W z' hb0))
        · rcases h2 with h | h | h
          · exact hP_distinct (fun he => hzz' (Prod.mk.inj he).1) h
          · exact hP_distinct (fun he => hzz' (Prod.mk.inj he).1) h
          · exact hP_notW _ (hP_mem_f z) (h ▸ hA_sub_W z' hb0)
      · intro t h1 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases hCu_Sf t h1 with htS | rfl
        · rcases h2 with rfl | rfl | rfl
          · exact (Finset.mem_sdiff.mp htS).2 (Finset.mem_union_left _ (hP_mem_r c))
          · exact (Finset.mem_sdiff.mp htS).2 (Finset.mem_union_left _ (hP_mem_f c))
          · exact (Finset.mem_sdiff.mp htS).2 (Finset.mem_union_right _ (hA_sub_W c hrc_c))
        · rcases h2 with h | h | h
          · exact hP_distinct (fun he => hzc (Prod.mk.inj he).1) h
          · exact hP_distinct (fun he => hzc (Prod.mk.inj he).1) h
          · exact hP_notW _ (hP_mem_f z) (h ▸ hA_sub_W c hrc_c)
      · intro t h1 h2
        have htA : t ∈ A z := hKz_eq ▸ List.mem_toFinset.mpr h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · exact hP_notW _ (hP_mem_r z') (hA_sub_W z htA)
        · exact hP_notW _ (hP_mem_f z') (hA_sub_W z htA)
        · exact Finset.disjoint_left.mp hzz'_disj htA hb0
      · intro t h1 h2
        have htA : t ∈ A z := hKz_eq ▸ List.mem_toFinset.mpr h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · exact hP_notW _ (hP_mem_r c) (hA_sub_W z htA)
        · exact hP_notW _ (hP_mem_f c) (hA_sub_W z htA)
        · exact hrcz htA
      · exact hdisj_tri hz'c hb0 hrc_c (fun h => hrcz' (h ▸ hb0))
    refine ⟨hv_noS, ?_⟩
    let U := univPreds H {r z, f z, v}
    have hU5 : 5 ≤ U.card := minCEK4_univPreds_triangle_ge_five hCE (hTri z hvA)
    have hU_sub : U ⊆ A z' ∪ A c := by
      intro u hu
      have hur : H.adj u (r z) := (mem_univPreds_iff.mp hu) (r z) (by simp)
      have huf : H.adj u (f z) := (mem_univPreds_iff.mp hu) (f z) (by simp)
      have huv : H.adj u v := (mem_univPreds_iff.mp hu) v (by simp)
      have huW : u ∈ W := by
        by_contra hu_notW
        by_cases huP : u ∈ P
        · rcases (hP_mem_iff u).mp huP with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact hrw_no hvW m huv
          · have hmz : m = z := by
              by_contra hne
              exact (hdeg2_spec hvA hv2).2 m hne ((hfw_iff hvW m).mp huv)
            subst hmz; exact H.loopless _ huf
        · exact hv_noS u (mem_outsideVerts_of_not_mem huP hu_notW) huv
      obtain ⟨m, hm⟩ := (hW_iff u).mp huW
      have hmz : m ≠ z := fun h => hCE.oriented _ _ (hTri z (h ▸ hm)).2.2.2.2.1 huf
      by_cases hmz' : m = z'
      · exact Finset.mem_union_left _ (hmz' ▸ hm)
      · have hmc : m = c := fin3_third_eq hzz' hzc hz'c hmz hmz'
        exact Finset.mem_union_right _ (hmc ▸ hm)
    have hUc_le3 : (U ∩ A c).card ≤ 3 := by
      by_contra hgt
      let V4 : Finset (Fin N) := {r z, f z, r c, v}
      have hV4_card : 4 ≤ V4.card := by
        dsimp only [V4]
        rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hP_distinct (fun he => (fin3_add_one_ne (ctx.j z)).symm (Prod.mk.inj he).2),
                     hP_distinct (fun he => hzc (Prod.mk.inj he).1),
                     fun h => hP_notW _ (hP_mem_r z) (h ▸ hvW)⟩),
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hP_distinct (fun he => hzc (Prod.mk.inj he).1),
                     fun h => hP_notW _ (hP_mem_f z) (h ▸ hvW)⟩),
            Finset.card_pair (fun (h : r c = v) => hP_notW _ (hP_mem_r c) (h ▸ hvW))]
      refine minCEK4_no_K44_on_Y hCE (U := U ∩ A c) (V := V4)
        (fun u hu => hC.changeVerts_onTriangle (hA_sub_W c (Finset.mem_inter.mp hu).2))
        (by omega) hV4_card fun u hu t ht => ?_
      obtain ⟨huU, huAc⟩ := Finset.mem_inter.mp hu
      simp only [V4, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact (mem_univPreds_iff.mp huU) (r z) (by simp)
      · exact (mem_univPreds_iff.mp huU) (f z) (by simp)
      · exact (hTri c huAc).2.2.2.2.2
      · exact (mem_univPreds_iff.mp huU) t (by simp)
    have hsub_u : U ⊆ ((A z').filter fun u => H.adj u v) ∪ (U ∩ A c) := fun u hu => by
      rcases Finset.mem_union.mp (hU_sub hu) with hz' | hc'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hz', (mem_univPreds_iff.mp hu) v (by simp)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, hc'⟩)
    have hle := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    omega
  let Ex : Finset (Fin N) := (A x).filter fun u => ((A y).filter (H.adj u)).Nonempty
  let Ey : Finset (Fin N) := (A y).filter fun u => ((A x).filter (H.adj u)).Nonempty
  have hEx_ge : (A x).card - (D x).card ≤ Ex.card := by
    have hsub : A x \ D x ⊆ Ex := fun u hu => by
      obtain ⟨huA, hunD⟩ := Finset.mem_sdiff.mp hu
      have hdeg3 : (W.filter fun t => H.adj u t).card = 3 := by
        have hrng := hW_deg_range u (hA_sub_W x huA)
        have hne2 : (W.filter fun t => H.adj u t).card ≠ 2 := fun h2 =>
          hunD (Finset.mem_filter.mpr ⟨huA, h2⟩)
        omega
      obtain ⟨t, htA, hut⟩ := hdeg3_hits_all_A (hA_sub_W x huA) hdeg3 y
      exact Finset.mem_filter.mpr ⟨huA, ⟨t, Finset.mem_filter.mpr ⟨htA, hut⟩⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hle
    exact hle
  have hEy_ge : (A y).card - (D y).card ≤ Ey.card := by
    have hsub : A y \ D y ⊆ Ey := fun u hu => by
      obtain ⟨huA, hunD⟩ := Finset.mem_sdiff.mp hu
      have hdeg3 : (W.filter fun t => H.adj u t).card = 3 := by
        have hrng := hW_deg_range u (hA_sub_W y huA)
        have hne2 : (W.filter fun t => H.adj u t).card ≠ 2 := fun h2 =>
          hunD (Finset.mem_filter.mpr ⟨huA, h2⟩)
        omega
      obtain ⟨t, htA, hut⟩ := hdeg3_hits_all_A (hA_sub_W y huA) hdeg3 x
      exact Finset.mem_filter.mpr ⟨huA, ⟨t, Finset.mem_filter.mpr ⟨htA, hut⟩⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hle
    exact hle
  -- Split on `Ey.card`: `0`, `1`, `2 ∧ Ex.card = 2`, or `2 ≤ Ey.card ∧ 3 ≤ Ex.card`.
  by_cases hEy0 : Ey.card = 0
  · -- Case `e_y = 0`: `D y = A y`, `|A y| = 3`, `A y` disjoint `A x ∪ A c`, `15 ≤ 13` contradiction!
    have hDy_eq : D y = A y := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hcap := hT7_cap hyc hxy.symm hxc.symm
    have hAy_ge3 := hA_ge3 y
    have hAy3 : (A y).card = 3 := by rw [hDy_eq] at hcap; omega
    have hoyc0 : (A y ∩ A c).card = 0 := by rw [hDy_eq] at hcap; omega
    have hyc_disj : Disjoint (A y) (A c) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hoyc0)
    have hAxAc_inter : 1 ≤ (A x ∩ A c).card := by
      by_contra h0
      have hxc_disj : Disjoint (A x) (A c) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
      refine hnot_all_disj ⟨?_, ?_, ?_⟩
      · have hm : ∀ m₁ m₂ : Fin 3, m₁ ≠ m₂ → Disjoint (A m₁) (A m₂) := fun m₁ m₂ hne => by
          by_cases h1 : m₁ = x
          · subst h1; by_cases h2 : m₂ = y; · exact h2 ▸ hxy_disj
            · exact (fin3_third_eq hxy hxc hyc hne.symm h2) ▸ hxc_disj
          · by_cases h1' : m₁ = y
            · subst h1'; by_cases h2 : m₂ = x; · exact h2 ▸ hxy_disj.symm
              · exact (fin3_third_eq hxy hxc hyc h2 hne.symm) ▸ hyc_disj
            · have h1c : m₁ = c := fin3_third_eq hxy hxc hyc h1 h1'
              subst h1c; by_cases h2 : m₂ = x; · exact h2 ▸ hxc_disj.symm
              · have h2y : m₂ = y := fin3_third_eq hxc.symm hyc.symm hxy hne.symm h2
                exact h2y ▸ hyc_disj.symm
        exact hm 0 1 (by decide)
      · by_cases h0x : (0 : Fin 3) = x
        · by_cases h2y : (2 : Fin 3) = y
          · exact h0x ▸ h2y ▸ hxy_disj
          · have h2c : (2 : Fin 3) = c := fin3_third_eq hxy hxc hyc (by rw [← h0x]; decide) h2y
            exact h0x ▸ h2c ▸ hxc_disj
        · by_cases h0y : (0 : Fin 3) = y
          · by_cases h2x : (2 : Fin 3) = x
            · exact h0y ▸ h2x ▸ hxy_disj.symm
            · have h2c : (2 : Fin 3) = c := fin3_third_eq hxy hxc hyc h2x (by rw [← h0y]; decide)
              exact h0y ▸ h2c ▸ hyc_disj
          · have h0c : (0 : Fin 3) = c := fin3_third_eq hxy hxc hyc h0x h0y
            by_cases h2x : (2 : Fin 3) = x
            · exact h0c ▸ h2x ▸ hxc_disj.symm
            · have h2y : (2 : Fin 3) = y := fin3_third_eq hxc.symm hyc.symm hxy (by rw [← h0c]; decide) h2x
              exact h0c ▸ h2y ▸ hyc_disj.symm
      · by_cases h1x : (1 : Fin 3) = x
        · by_cases h2y : (2 : Fin 3) = y
          · exact h1x ▸ h2y ▸ hxy_disj
          · have h2c : (2 : Fin 3) = c := fin3_third_eq hxy hxc hyc (by rw [← h1x]; decide) h2y
            exact h1x ▸ h2c ▸ hxc_disj
        · by_cases h1y : (1 : Fin 3) = y
          · by_cases h2x : (2 : Fin 3) = x
            · exact h1y ▸ h2x ▸ hxy_disj.symm
            · have h2c : (2 : Fin 3) = c := fin3_third_eq hxy hxc hyc h2x (by rw [← h1y]; decide)
              exact h1y ▸ h2c ▸ hyc_disj
          · have h1c : (1 : Fin 3) = c := fin3_third_eq hxy hxc hyc h1x h1y
            by_cases h2x : (2 : Fin 3) = x
            · exact h1c ▸ h2x ▸ hxc_disj.symm
            · have h2y : (2 : Fin 3) = y := fin3_third_eq hxc.symm hyc.symm hxy (by rw [← h1c]; decide) h2x
              exact h1c ▸ h2y ▸ hyc_disj.symm
    have hW_sdiff_eq : W \ A y = A x ∪ A c := by
      ext w; simp only [Finset.mem_sdiff, hW_iff, Finset.mem_union]
      constructor
      · rintro ⟨⟨m, hm⟩, hny⟩
        by_cases hmx : m = x; · exact Or.inl (hmx ▸ hm)
        · have hmc : m = c := fin3_third_eq hxy hxc hyc hmx (fun h => hny (h ▸ hm))
          exact Or.inr (hmc ▸ hm)
      · rintro (hx' | hc')
        · exact ⟨⟨x, hx'⟩, fun hy' => Finset.disjoint_left.mp hxy_disj hx' hy'⟩
        · exact ⟨⟨c, hc'⟩, fun hy' => Finset.disjoint_left.mp hyc_disj hy' hc'⟩
    have hlb : 15 ≤ ∑ v ∈ A y, ((W \ A y).filter fun u => H.adj u v).card := by
      have h5 : ∀ v ∈ A y, 5 ≤ ((W \ A y).filter fun u => H.adj u v).card := by
        intro v hv
        have hv_noS := (hdeg2_noS_and_recv2 y x Ky hxy.symm hyc hxc hKy_ind hKy_eq hxy_disj.symm
          hrcy hrcx v (hDy_eq.symm ▸ hv)).1
        have hU5 := minCEK4_univPreds_triangle_ge_five hCE (hTri y hv)
        have hUsub : univPreds H {r y, f y, v} ⊆ (W \ A y).filter fun u => H.adj u v := by
          intro u hu
          have huf : H.adj u (f y) := (mem_univPreds_iff.mp hu) (f y) (by simp)
          have huv : H.adj u v := (mem_univPreds_iff.mp hu) v (by simp)
          have huW : u ∈ W := by
            by_contra hunW
            by_cases huP : u ∈ P
            · rcases (hP_mem_iff u).mp huP with ⟨m, rfl⟩ | ⟨m, rfl⟩
              · exact hrw_no (hA_sub_W y hv) m huv
              · have hmy : m = y := by
                  by_contra hne
                  exact (hdeg2_spec hv (Finset.mem_filter.mp (show v ∈ (A y).filter _ from hDy_eq.symm ▸ hv)).2).2 m hne
                    ((hfw_iff (hA_sub_W y hv) m).mp huv)
                subst hmy; exact H.loopless _ huf
            · exact hv_noS u (mem_outsideVerts_of_not_mem huP hunW) huv
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨huW, fun huAy => hCE.oriented _ _ (hTri y huAy).2.2.2.2.1 huf⟩, huv⟩
        exact hU5.trans (Finset.card_le_card hUsub)
      calc 15 = ∑ _v ∈ A y, 5 := by rw [Finset.sum_const, hAy3]; rfl
        _ ≤ ∑ v ∈ A y, ((W \ A y).filter fun u => H.adj u v).card := Finset.sum_le_sum h5
    have hub : ∑ u ∈ W \ A y, ((A y).filter fun v => H.adj u v).card ≤ 13 := by
      have hdisj_y : ∀ m : Fin 3, m ≠ y → Disjoint (A y) (A m) := fun m hm => by
        by_cases hmx : m = x; · exact hmx ▸ hxy_disj.symm
        · exact (fin3_third_eq hxy hxc hyc hmx hm) ▸ hyc_disj
      have hle1 : ∑ u ∈ W \ A y, ((A y).filter fun v => H.adj u v).card ≤ (W \ A y).card :=
        calc ∑ u ∈ W \ A y, ((A y).filter fun v => H.adj u v).card
            ≤ ∑ _u ∈ W \ A y, 1 := Finset.sum_le_sum fun u hu => hW_out_le1_of_disj hdisj_y u hu
          _ = (W \ A y).card := by simp
      have hcard13 : (W \ A y).card ≤ 13 := by
        rw [hW_sdiff_eq]
        have h1 := Finset.card_union_add_card_inter (A x) (A c)
        have h2 := hA_le7 x; have h3 := hA_le7 c
        omega
      omega
    have hdc := sum_inDeg_eq_sum_outDeg_on H (W \ A y) (A y)
    omega
  · by_cases hEy1 : Ey.card = 1
    · -- Case `e_y = 1`: `Ey = {b₀}`, `|D y| ≥ 2`, pick `v₂ ∈ D y \ {b₀⁺}` receiving from `2` vertices of `A x`.
      obtain ⟨b₀, hb₀_eq⟩ := Finset.card_eq_one.mp hEy1
      have hb₀Ey : b₀ ∈ Ey := hb₀_eq.symm ▸ Finset.mem_singleton_self b₀
      obtain ⟨hb₀A, ⟨x₀, hx₀⟩⟩ := Finset.mem_filter.mp hb₀Ey
      obtain ⟨hx₀A, hb₀x₀⟩ := Finset.mem_filter.mp hx₀
      obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKy_eq.symm ▸ hb₀A))
      obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ hx₀A))
      have hDy2 : 2 ≤ (D y).card := by have := hA_ge3 y; omega
      let bsucc := Ky[(ib + 1) % Ky.length]'(Nat.mod_lt _ (by omega))
      obtain ⟨v₂, hv₂D, hv₂_ne⟩ := Finset.exists_mem_ne (show 1 < (D y).card by omega) bsucc
      have hv₂_recv := (hdeg2_noS_and_recv2 y x Ky hxy.symm hyc hxc hKy_ind hKy_eq hxy_disj.symm
        hrcy hrcx v₂ hv₂D).2
      obtain ⟨a₁, ha₁, a₂, ha₂, ha_ne⟩ := Finset.one_lt_card.mp (show 1 < ((A x).filter fun u => H.adj u v₂).card by omega)
      obtain ⟨ha₁A, ha₁v⟩ := Finset.mem_filter.mp ha₁
      obtain ⟨ha₂A, ha₂v⟩ := Finset.mem_filter.mp ha₂
      obtain ⟨ia₁, hia₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ ha₁A))
      obtain ⟨ia₂, hia₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ ha₂A))
      have hv₂A : v₂ ∈ A y := (Finset.mem_filter.mp hv₂D).1
      obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKy_eq.symm ▸ hv₂A))
      have hiy_ne : iy ≠ (ib + 1) % Ky.length := fun h => hv₂_ne (by simp only [bsucc]; congr 1)
      have h1 := (hmix_rule hia₁ hix hib hiy ha₁v hb₀x₀).resolve_right hiy_ne
      have h2 := (hmix_rule hia₂ hix hib hiy ha₂v hb₀x₀).resolve_right hiy_ne
      have hia_eq : ia₁ = ia₂ := by
        have hmod : (ia₁ + 1) % Kx.length = (ia₂ + 1) % Kx.length := h1.symm.trans h2
        have hm1 : (ia₁ + 1) % Kx.length = if ia₁ + 1 < Kx.length then ia₁ + 1 else 0 := by
          split_ifs with h; · exact Nat.mod_eq_of_lt h
          · rw [show ia₁ + 1 = Kx.length by omega, Nat.mod_self]
        have hm2 : (ia₂ + 1) % Kx.length = if ia₂ + 1 < Kx.length then ia₂ + 1 else 0 := by
          split_ifs with h; · exact Nat.mod_eq_of_lt h
          · rw [show ia₂ + 1 = Kx.length by omega, Nat.mod_self]
        rw [hm1, hm2] at hmod; split_ifs at hmod <;> omega
      exact ha_ne (by congr 1)
    · -- Now `2 ≤ Ey.card ≤ Ex.card`.
      have hEy_ge2 : 2 ≤ Ey.card := by omega
      by_cases hEx3 : 3 ≤ Ex.card
      · -- Case `e_x ≥ 3, e_y ≥ 2`.
        obtain ⟨b₁, hb₁, b₂, hb₂, hb_ne⟩ := Finset.one_lt_card.mp (show 1 < Ey.card by omega)
        obtain ⟨hb₁A, ⟨x₁, hx₁⟩⟩ := Finset.mem_filter.mp hb₁
        obtain ⟨hb₂A, ⟨x₂, hx₂⟩⟩ := Finset.mem_filter.mp hb₂
        obtain ⟨hx₁A, hb₁x₁⟩ := Finset.mem_filter.mp hx₁
        obtain ⟨hx₂A, hb₂x₂⟩ := Finset.mem_filter.mp hx₂
        obtain ⟨ib₁, hib₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKy_eq.symm ▸ hb₁A))
        obtain ⟨ib₂, hib₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKy_eq.symm ▸ hb₂A))
        obtain ⟨ix₁, hix₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ hx₁A))
        obtain ⟨ix₂, hix₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ hx₂A))
        -- Pick `a₀ ∈ Ex` whose successor on `Kx` is neither `Kx[ix₁]` nor `Kx[ix₂]`.
        let bad : Finset (Fin N) :=
          {Kx[(ix₁ + Kx.length - 1) % Kx.length]'(Nat.mod_lt _ (by omega)),
           Kx[(ix₂ + Kx.length - 1) % Kx.length]'(Nat.mod_lt _ (by omega))}
        have hex_a0 : (Ex \ bad).Nonempty := Finset.card_pos.mp (by
          have h1 := Finset.card_sdiff_add_card_inter Ex bad
          have h2 : (Ex ∩ bad).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
          omega)
        obtain ⟨a₀, ha₀_sd⟩ := hex_a0
        obtain ⟨ha₀Ex, ha₀_nbad⟩ := Finset.mem_sdiff.mp ha₀_sd
        obtain ⟨ha₀A, ⟨y₀, hy₀⟩⟩ := Finset.mem_filter.mp ha₀Ex
        obtain ⟨hy₀A, ha₀y₀⟩ := Finset.mem_filter.mp hy₀
        obtain ⟨ia₀, hia₀, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ ha₀A))
        obtain ⟨iy₀, hiy₀, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKy_eq.symm ▸ hy₀A))
        have hne_ix1' : ix₁ ≠ (ia₀ + 1) % Kx.length := fun heq => ha₀_nbad (by
          have hm := mod_pred_of_succ hia₀ heq
          simp only [bad, Finset.mem_insert, Finset.mem_singleton]
          left; congr 1; exact hm.symm)
        have hne_ix2' : ix₂ ≠ (ia₀ + 1) % Kx.length := fun heq => ha₀_nbad (by
          have hm := mod_pred_of_succ hia₀ heq
          simp only [bad, Finset.mem_insert, Finset.mem_singleton]
          right; congr 1; exact hm.symm)
        have hy1 := (hmix_rule hia₀ hix₁ hib₁ hiy₀ ha₀y₀ hb₁x₁).resolve_left hne_ix1'
        have hy2 := (hmix_rule hia₀ hix₂ hib₂ hiy₀ ha₀y₀ hb₂x₂).resolve_left hne_ix2'
        have hib_eq := (mod_succ_eq_iff hib₁ hib₂).mp (hy1.symm.trans hy2)
        exact hb_ne (by congr 1)
      · -- Case `e_x = 2, e_y = 2`.
        have he_le' : Ey.card ≤ Ex.card := he_le
        have hEx2 : Ex.card = 2 := by omega
        have hEy2 : Ey.card = 2 := by omega
        obtain ⟨a₁, a₂, ha_ne, hEx_eq⟩ := Finset.card_eq_two.mp hEx2
        obtain ⟨b₁, b₂, hb_ne, hEy_eq⟩ := Finset.card_eq_two.mp hEy2
        have ha₁Ex : a₁ ∈ Ex := hEx_eq.symm ▸ Finset.mem_insert_self _ _
        have ha₂Ex : a₂ ∈ Ex := hEx_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hb₁Ey : b₁ ∈ Ey := hEy_eq.symm ▸ Finset.mem_insert_self _ _
        have hb₂Ey : b₂ ∈ Ey := hEy_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        obtain ⟨ha₁A, ⟨y₁, hy₁⟩⟩ := Finset.mem_filter.mp ha₁Ex
        obtain ⟨ha₂A, ⟨y₂, hy₂⟩⟩ := Finset.mem_filter.mp ha₂Ex
        obtain ⟨hb₁A, ⟨x₁, hx₁⟩⟩ := Finset.mem_filter.mp hb₁Ey
        obtain ⟨hb₂A, ⟨x₂, hx₂⟩⟩ := Finset.mem_filter.mp hb₂Ey
        obtain ⟨hy₁A, ha₁y₁⟩ := Finset.mem_filter.mp hy₁
        obtain ⟨hy₂A, ha₂y₂⟩ := Finset.mem_filter.mp hy₂
        obtain ⟨hx₁A, hb₁x₁⟩ := Finset.mem_filter.mp hx₁
        obtain ⟨hx₂A, hb₂x₂⟩ := Finset.mem_filter.mp hx₂
        obtain ⟨ia₁, hia₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ ha₁A))
        obtain ⟨ia₂, hia₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ ha₂A))
        obtain ⟨ib₁, hib₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKy_eq.symm ▸ hb₁A))
        obtain ⟨ib₂, hib₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKy_eq.symm ▸ hb₂A))
        obtain ⟨iy₁, hiy₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKy_eq.symm ▸ hy₁A))
        obtain ⟨iy₂, hiy₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKy_eq.symm ▸ hy₂A))
        obtain ⟨ix₁, hix₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ hx₁A))
        obtain ⟨ix₂, hix₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ hx₂A))
        have hia_ne : ia₁ ≠ ia₂ := fun h => ha_ne (by congr 1)
        have hib_ne : ib₁ ≠ ib₂ := fun h => hb_ne (by congr 1)
        have hia_succ_ne : (ia₁ + 1) % Kx.length ≠ (ia₂ + 1) % Kx.length :=
          fun h => hia_ne ((mod_succ_eq_iff hia₁ hia₂).mp h)
        have hib_succ_ne : (ib₁ + 1) % Ky.length ≠ (ib₂ + 1) % Ky.length :=
          fun h => hib_ne ((mod_succ_eq_iff hib₁ hib₂).mp h)
        -- Both `ib₁⁺` and `ib₂⁺` must belong to `{iy₁, iy₂}`.
        have hb1_in : (ib₁ + 1) % Ky.length = iy₁ ∨ (ib₁ + 1) % Ky.length = iy₂ := by
          by_contra hno; push Not at hno
          have h1 := (hmix_rule hia₁ hix₁ hib₁ hiy₁ ha₁y₁ hb₁x₁).resolve_right hno.1.symm
          have h2 := (hmix_rule hia₂ hix₁ hib₁ hiy₂ ha₂y₂ hb₁x₁).resolve_right hno.2.symm
          exact hia_succ_ne (h1.symm.trans h2)
        have hb2_in : (ib₂ + 1) % Ky.length = iy₁ ∨ (ib₂ + 1) % Ky.length = iy₂ := by
          by_contra hno; push Not at hno
          have h1 := (hmix_rule hia₁ hix₂ hib₂ hiy₁ ha₁y₁ hb₂x₂).resolve_right hno.1.symm
          have h2 := (hmix_rule hia₂ hix₂ hib₂ hiy₂ ha₂y₂ hb₂x₂).resolve_right hno.2.symm
          exact hia_succ_ne (h1.symm.trans h2)
        -- Pick `v ∈ D x` (exists since `|D x| ≥ |A x| - 2 ≥ 1`). By `hdeg2_noS_and_recv2`, `v` receives
        -- from `≥ 2` vertices of `A y`, which MUST be BOTH `b₁` and `b₂`!
        have hDx_ne : (D x).Nonempty := Finset.card_pos.mp (by have := hA_ge3 x; omega)
        obtain ⟨v, hvD⟩ := hDx_ne
        have hv_recv := (hdeg2_noS_and_recv2 x y Kx hxy hxc hyc hKx_ind hKx_eq hxy_disj
          hrcx hrcy v hvD).2
        have hvA : v ∈ A x := (Finset.mem_filter.mp hvD).1
        have hsub_Ey : (A y).filter (fun u => H.adj u v) ⊆ Ey := fun u hu => by
          obtain ⟨huA, huv⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨huA, ⟨v, Finset.mem_filter.mpr ⟨hvA, huv⟩⟩⟩
        have heq_Ey : (A y).filter (fun u => H.adj u v) = Ey :=
          Finset.eq_of_subset_of_card_le hsub_Ey (by omega)
        have hb₁v : H.adj (Ky[ib₁]'hib₁) v :=
          (Finset.mem_filter.mp (show Ky[ib₁]'hib₁ ∈ (A y).filter (fun u => H.adj u v) from
            heq_Ey.symm ▸ hb₁Ey)).2
        have hb₂v : H.adj (Ky[ib₂]'hib₂) v :=
          (Finset.mem_filter.mp (show Ky[ib₂]'hib₂ ∈ (A y).filter (fun u => H.adj u v) from
            heq_Ey.symm ▸ hb₂Ey)).2
        obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ hvA))
        -- Since `{ib₁⁺, ib₂⁺} = {iy₁, iy₂}` (distinct!), one of `b₁, b₂` misses `iy₁` (forcing `iv = ia₁⁺`)
        -- and the other misses `iy₂` (forcing `iv = ia₂⁺`), contradiction!
        rcases hb1_in with h11 | h12 <;> rcases hb2_in with h21 | h22
        · exact hib_succ_ne (h11.trans h21.symm)
        · have hv1 := (hmix_rule hia₂ hiv hib₁ hiy₂ ha₂y₂ hb₁v).resolve_right (by rw [← h22]; exact hib_succ_ne.symm)
          have hv2 := (hmix_rule hia₁ hiv hib₂ hiy₁ ha₁y₁ hb₂v).resolve_right (by rw [← h11]; exact hib_succ_ne)
          exact hia_succ_ne (hv2.symm.trans hv1)
        · have hv1 := (hmix_rule hia₁ hiv hib₁ hiy₁ ha₁y₁ hb₁v).resolve_right (by rw [← h21]; exact hib_succ_ne.symm)
          have hv2 := (hmix_rule hia₂ hiv hib₂ hiy₂ ha₂y₂ hb₂v).resolve_right (by rw [← h12]; exact hib_succ_ne)
          exact hia_succ_ne (hv1.symm.trans hv2)
        · exact hib_succ_ne (h12.trans h22.symm)
private lemma subcase_A12_sym (ctx : P222 H C) {c x y : Fin 3}
    {Kx Ky : List (Fin N)}
    (hxy : x ≠ y) (hxc : x ≠ c) (hyc : y ≠ c)
    (hKx_ind : IsInducedDirCycle H Kx) (hKy_ind : IsInducedDirCycle H Ky)
    (hKx_eq : Kx.toFinset = ctx.A x) (hKy_eq : Ky.toFinset = ctx.A y)
    (hKxy_disj : ∀ v : Fin N, v ∈ Kx → v ∉ Ky)
    (hW_xy : changeVerts C = ctx.A x ∪ ctx.A y) (hAc_xy : ctx.A c ⊆ ctx.A x ∪ ctx.A y)
    (hox2 : 2 ≤ (ctx.A x ∩ ctx.A c).card) : False := by
  have hCE := ctx.hCE
  set W := changeVerts C
  set A := ctx.A; set D := ctx.D
  have hA_sub_W : ∀ i : Fin 3, A i ⊆ W := ctx.A_sub_W
  have hA_ge3 : ∀ i : Fin 3, 3 ≤ (A i).card := ctx.A_ge3
  have hW_deg_range : ∀ w ∈ W, 2 ≤ (W.filter fun u => H.adj w u).card ∧ (W.filter fun u => H.adj w u).card ≤ 3 :=
    fun _ hw => ctx.W_deg_range hw
  have hov_spec : ∀ {i₁ i₂ : Fin 3}, i₁ ≠ i₂ → ∀ {w : Fin N}, w ∈ A i₁ → w ∈ A i₂ →
      (W.filter fun u => H.adj w u).card = 3 ∧
      ∀ t ∈ fixedVerts C, t ≠ ctx.f i₁ → t ≠ ctx.f i₂ → H.adj w t := fun hne _ h1 h2 => ctx.ov_spec hne h1 h2
  have hW_transversal_acyc : ∀ (a : Fin 3 → Fin N), (∀ i : Fin 3, a i ∈ A i) →
      Function.Injective a → AcyclicOn H (W \ {a 0, a 1, a 2}) := ctx.W_transversal_acyc
  have hT7_cap : ∀ {i₁ i₂ i₃ : Fin 3}, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      (A i₁ ∩ A i₂).card + (D i₁).card + (D i₂).card ≤ 3 := fun h1 h2 h3 => ctx.T7_cap h1 h2 h3
  have hLx3 : 3 ≤ Kx.length := oriented_dicycle_length_ge_three hCE.oriented hKx_ind.1
  have hLy3 : 3 ≤ Ky.length := oriented_dicycle_length_ge_three hCE.oriented hKy_ind.1
  have hpos_x : 0 < Kx.length := by omega
  have hxy_disj : Disjoint (A x) (A y) := Finset.disjoint_left.mpr fun v h1 h2 =>
    hKxy_disj v (List.mem_toFinset.mp (hKx_eq.symm ▸ h1)) (List.mem_toFinset.mp (hKy_eq.symm ▸ h2))
  -- Induced cycle out-degree inside itself is at most `1`.
  have hKx_in_le1 : ∀ (i : ℕ) (hi : i < Kx.length), ((A x).filter fun u => H.adj (Kx[i]'hi) u).card ≤ 1 := by
    intro i hi
    have hsub : ((A x).filter fun u => H.adj (Kx[i]'hi) u) ⊆ {Kx[(i + 1) % Kx.length]'(Nat.mod_lt _ hpos_x)} := by
      intro u hu
      obtain ⟨huA, hiu⟩ := Finset.mem_filter.mp hu
      obtain ⟨iu, hiu_lt, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ huA))
      have heq := hKx_ind.2 i iu hi hiu_lt hiu
      simp only [Finset.mem_singleton]; congr 1
    exact (Finset.card_le_card hsub).trans (by simp)
  have hKy_in_le1 : ∀ (i : ℕ) (hi : i < Ky.length), ((A y).filter fun u => H.adj (Ky[i]'hi) u).card ≤ 1 := by
    intro i hi
    have hsub : ((A y).filter fun u => H.adj (Ky[i]'hi) u) ⊆ {Ky[(i + 1) % Ky.length]'(Nat.mod_lt _ (by omega))} := by
      intro u hu
      obtain ⟨huA, hiu⟩ := Finset.mem_filter.mp hu
      obtain ⟨iu, hiu_lt, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKy_eq.symm ▸ huA))
      have heq := hKy_ind.2 i iu hi hiu_lt hiu
      simp only [Finset.mem_singleton]; congr 1
    exact (Finset.card_le_card hsub).trans (by simp)
  -- Core Claim: for distinct `i1, i2 < Kx.length` in `A c`, and ANY `ib < Ky.length`, `ix < Kx.length`
  -- with `Ky[ib] → Kx[ix]`: `ix ≠ i1`, and if `d2 < dx` then `dx ≤ 2`.
  have hClaim : ∀ {i1 i2 ix : ℕ} (hi1 : i1 < Kx.length) (hi2 : i2 < Kx.length) (hix : ix < Kx.length),
      i1 ≠ i2 → Kx[i1]'hi1 ∈ A c → Kx[i2]'hi2 ∈ A c →
      ∀ {ib : ℕ} (hib : ib < Ky.length), H.adj (Ky[ib]'hib) (Kx[ix]'hix) →
      ix ≠ i1 ∧ ¬ ((i2 + Kx.length - i1) % Kx.length < (ix + Kx.length - i1) % Kx.length ∧
                   3 ≤ (ix + Kx.length - i1) % Kx.length) := by
    intro i1 i2 ix hi1 hi2 hix h12 h1c h2c ib hib hbx
    -- `Kx[i1] ∈ A x ∩ A c` has `d^+_W = 3`, `≤ 1` exit in `A x`, hence `≥ 2` exits in `A y`.
    have h1A : Kx[i1]'hi1 ∈ A x := hKx_eq ▸ List.mem_toFinset.mpr (List.getElem_mem hi1)
    have hdeg3 : (W.filter fun u => H.adj (Kx[i1]'hi1) u).card = 3 := (hov_spec hxc h1A h1c).1
    have hy_ge2 : 2 ≤ ((A y).filter fun u => H.adj (Kx[i1]'hi1) u).card := by
      have hsub : (W.filter fun u => H.adj (Kx[i1]'hi1) u) ⊆
          ((A x).filter fun u => H.adj (Kx[i1]'hi1) u) ∪ ((A y).filter fun u => H.adj (Kx[i1]'hi1) u) := by
        intro u hu; obtain ⟨huW, h1u⟩ := Finset.mem_filter.mp hu
        rcases Finset.mem_union.mp (hW_xy ▸ huW) with hx' | hy'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx', h1u⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy', h1u⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h1le := hKx_in_le1 i1 hi1
      omega
    let bsucc := Ky[(ib + 1) % Ky.length]'(Nat.mod_lt _ (by omega))
    obtain ⟨yv, hyv, hyv_ne⟩ := Finset.exists_mem_ne (show 1 < ((A y).filter fun u => H.adj (Kx[i1]'hi1) u).card by omega) bsucc
    obtain ⟨hyvA, h1y⟩ := Finset.mem_filter.mp hyv
    obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKy_eq.symm ▸ hyvA))
    have hiy_ne : iy ≠ (ib + 1) % Ky.length := fun h => hyv_ne (by simp only [bsucc]; congr 1)
    obtain ⟨Cmix, hCmix, hCsub, _, hmissY, hCmemX⟩ :=
      mixed_cycle_shortcut hKx_ind.1 hKy_ind.1 hKxy_disj hi1 hix hib hiy h1y hbx
    have hbsucc_notC : bsucc ∉ Cmix := hmissY hiy_ne
    have hbsucc_Ay : bsucc ∈ A y := hKy_eq ▸ List.mem_toFinset.mpr (List.getElem_mem _)
    have hC_no_pair : ∀ (k : ℕ) (hk : k < Kx.length), k ≠ i2 →
        Kx[k]'hk ∉ Cmix → Kx[i2]'hi2 ∉ Cmix → False := by
      intro k hk hk2 hk_not h2_not
      let vx := Kx[k]'hk
      let vc := Kx[i2]'hi2
      have hvxA : vx ∈ A x := hKx_eq ▸ List.mem_toFinset.mpr (List.getElem_mem hk)
      have hvcA : vc ∈ A x := hKx_eq ▸ List.mem_toFinset.mpr (List.getElem_mem hi2)
      have hvx_ne_vc : vx ≠ vc := fun h => hk2 (congrArg Fin.val
        (List.nodup_iff_injective_getElem.mp hKx_ind.1.choose_spec.1 (a₁ := ⟨k, hk⟩) (a₂ := ⟨i2, hi2⟩) h))
      let tr : Fin 3 → Fin N := fun m => if m = x then vx else if m = y then bsucc else vc
      have htr_mem : ∀ m : Fin 3, tr m ∈ A m := fun m => by
        dsimp only [tr]; split_ifs with hm1 hm2
        · exact hm1 ▸ hvxA
        · exact hm2 ▸ hbsucc_Ay
        · exact (fin3_third_eq hxy hxc hyc hm1 hm2) ▸ h2c
      have htr_inj : Function.Injective tr := fun m₁ m₂ heq => by
        by_contra hne
        have htr_x : tr x = vx := by dsimp only [tr]; simp
        have htr_y : tr y = bsucc := by dsimp only [tr]; simp [hxy.symm]
        have htr_other : ∀ m : Fin 3, m ≠ x → m ≠ y → tr m = vc := fun m h1 h2 => by
          dsimp only [tr]; simp [h1, h2]
        have hne_val : tr m₁ ≠ tr m₂ := by
          by_cases hm1x : m₁ = x <;> by_cases hm2x : m₂ = x
          · exact (hne (hm1x.trans hm2x.symm)).elim
          · subst hm1x; rw [htr_x]
            by_cases hm2y : m₂ = y
            · subst hm2y; rw [htr_y]; exact fun h => Finset.disjoint_left.mp hxy_disj (h ▸ hvxA) hbsucc_Ay
            · rw [htr_other m₂ hm2x hm2y]; exact hvx_ne_vc
          · subst hm2x; rw [htr_x]
            by_cases hm1y : m₁ = y
            · subst hm1y; rw [htr_y]; exact fun h => Finset.disjoint_left.mp hxy_disj hvxA (h ▸ hbsucc_Ay)
            · rw [htr_other m₁ hm1x hm1y]; exact hvx_ne_vc.symm
          · by_cases hm1y : m₁ = y <;> by_cases hm2y : m₂ = y
            · exact (hne (hm1y.trans hm2y.symm)).elim
            · subst hm1y; rw [htr_y, htr_other m₂ hm2x hm2y]
              exact fun h => Finset.disjoint_left.mp hxy_disj hvcA (h ▸ hbsucc_Ay)
            · subst hm2y; rw [htr_other m₁ hm1x hm1y, htr_y]
              exact fun h => Finset.disjoint_left.mp hxy_disj (h ▸ hvcA) hbsucc_Ay
            · exact (hne ((fin3_third_eq hxy hxc hyc hm1x hm1y).trans
                (fin3_third_eq hxy hxc hyc hm2x hm2y).symm)).elim
        exact hne_val heq
      refine acyclicOn_iff_no_dirCycle_in.mp (hW_transversal_acyc tr htr_mem htr_inj)
        Cmix hCmix fun v hv => Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rcases hCsub v hv with hX | hY
        · exact hA_sub_W x (hKx_eq ▸ List.mem_toFinset.mpr hX)
        · exact hA_sub_W y (hKy_eq ▸ List.mem_toFinset.mpr hY)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        have hnot_tr : ∀ m : Fin 3, v ≠ tr m := fun m h => by
          dsimp only [tr] at h; split_ifs at h
          · dsimp only [vx] at h; exact hk_not (h ▸ hv)
          · exact hbsucc_notC (h ▸ hv)
          · dsimp only [vc] at h; exact h2_not (h ▸ hv)
        exact ⟨hnot_tr 0, hnot_tr 1, hnot_tr 2⟩
    have hix_ne : ix ≠ i1 := by
      intro heq; subst heq
      have hseg0 : ∀ (k : ℕ) (hk : k < Kx.length), k ≠ ix → Kx[k]'hk ∉ Cmix := by
        intro k hk hne hmem
        have hms := (hCmemX _ (List.getElem_mem hk)).mp hmem
        obtain ⟨_, _, hmem_seg, _, _⟩ := cycleSegIdx_spec hKx_ind.1 hix hix
        obtain ⟨t, ht, hteq⟩ := (hmem_seg _).mp hms
        have ht0 : t = 0 := by
          have : (ix + Kx.length - ix) % Kx.length = 0 := by
            rw [show ix + Kx.length - ix = Kx.length by omega, Nat.mod_self]
          omega
        subst ht0
        have hfin := List.nodup_iff_injective_getElem.mp hKx_ind.1.choose_spec.1
          (a₁ := ⟨(ix + 0) % Kx.length, Nat.mod_lt _ hpos_x⟩) (a₂ := ⟨k, hk⟩) hteq
        have hval : (ix + 0) % Kx.length = k := congrArg Fin.val hfin
        rw [Nat.add_zero, Nat.mod_eq_of_lt hix] at hval
        exact hne hval.symm
      -- Pick `k₀ ∈ {0, 1, 2}` distinct from `ix` and `i2`.
      have hex_k : ∃ k : ℕ, ∃ hk : k < Kx.length, k ≠ ix ∧ k ≠ i2 := by
        by_cases h0 : 0 ≠ ix ∧ 0 ≠ i2; · exact ⟨0, by omega, h0.1, h0.2⟩
        · by_cases h1 : 1 ≠ ix ∧ 1 ≠ i2; · exact ⟨1, by omega, h1.1, h1.2⟩
          · exact ⟨2, by omega, by omega, by omega⟩
      obtain ⟨k, hk, hkx, hk2⟩ := hex_k
      exact hC_no_pair k hk hk2 (hseg0 k hk hkx) (hseg0 i2 hi2 h12.symm)
    refine ⟨hix_ne, ?_⟩
    rintro ⟨hd2_lt, hdx_ge3⟩
    set dx := (ix + Kx.length - i1) % Kx.length
    set d2 := (i2 + Kx.length - i1) % Kx.length
    have hdx_lt : dx < Kx.length := Nat.mod_lt _ hpos_x
    have hd2_pos : 0 < d2 := by
      by_contra h0
      have hd20 : d2 = 0 := by omega
      have hback := mod_add_sub_cancel hi1 hi2
      rw [show (i2 + Kx.length - i1) % Kx.length = 0 from hd20, Nat.add_zero, Nat.mod_eq_of_lt hi1] at hback
      exact h12 hback
    have hd_seg_eq : (i1 + Kx.length - ix) % Kx.length = Kx.length - dx :=
      mod_sub_rev hi1 hix hix_ne.symm
    -- Any `t` with `1 ≤ t < dx` gives `Kx[(i1 + t) % L] ∉ Cmix`.
    have hopen_notC : ∀ (t : ℕ), 1 ≤ t → t < dx →
        Kx[(i1 + t) % Kx.length]'(Nat.mod_lt _ hpos_x) ∉ Cmix := by
      intro t ht1 htdx hmem
      have hms := (hCmemX _ (List.getElem_mem _)).mp hmem
      obtain ⟨_, _, hmem_seg, _, _⟩ := cycleSegIdx_spec hKx_ind.1 hix hi1
      obtain ⟨s, hs, hseq⟩ := (hmem_seg _).mp hms
      have hs_le : s ≤ Kx.length - dx := by rw [← hd_seg_eq]; exact hs
      have hfin := List.nodup_iff_injective_getElem.mp hKx_ind.1.choose_spec.1
        (a₁ := ⟨(ix + s) % Kx.length, Nat.mod_lt _ hpos_x⟩)
        (a₂ := ⟨(i1 + t) % Kx.length, Nat.mod_lt _ hpos_x⟩) hseq
      have hmod : (ix + s) % Kx.length = (i1 + t) % Kx.length := congrArg Fin.val hfin
      have hix_eq : (i1 + dx) % Kx.length = ix := mod_add_sub_cancel hi1 hix
      have hmod' : (i1 + (dx + s)) % Kx.length = (i1 + t) % Kx.length := by
        calc (i1 + (dx + s)) % Kx.length
            = ((i1 + dx) + s) % Kx.length := by rw [Nat.add_assoc]
          _ = ((i1 + dx) % Kx.length + s % Kx.length) % Kx.length := Nat.add_mod _ _ _
          _ = (ix + s % Kx.length) % Kx.length := by rw [hix_eq]
          _ = (ix % Kx.length + s % Kx.length) % Kx.length := by rw [Nat.mod_eq_of_lt hix]
          _ = (ix + s) % Kx.length := (Nat.add_mod _ _ _).symm
          _ = (i1 + t) % Kx.length := hmod
      by_cases hsumL : dx + s = Kx.length
      · rw [hsumL, Nat.add_mod_right, Nat.mod_eq_of_lt hi1] at hmod'
        have hsplit : (i1 + t) % Kx.length = if i1 + t < Kx.length then i1 + t else i1 + t - Kx.length := by
          split_ifs with hlt; · exact Nat.mod_eq_of_lt hlt
          · have hsub : i1 + t = (i1 + t - Kx.length) + Kx.length := by omega
            conv_lhs => rw [hsub]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsplit] at hmod'; split_ifs at hmod' <;> omega
      · have hds_lt : dx + s < Kx.length := by omega
        have hs1 : (i1 + (dx + s)) % Kx.length =
            if i1 + (dx + s) < Kx.length then i1 + (dx + s) else i1 + (dx + s) - Kx.length := by
          split_ifs with hlt; · exact Nat.mod_eq_of_lt hlt
          · have hsub : i1 + (dx + s) = (i1 + (dx + s) - Kx.length) + Kx.length := by omega
            conv_lhs => rw [hsub]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hs2 : (i1 + t) % Kx.length =
            if i1 + t < Kx.length then i1 + t else i1 + t - Kx.length := by
          split_ifs with hlt; · exact Nat.mod_eq_of_lt hlt
          · have hsub : i1 + t = (i1 + t - Kx.length) + Kx.length := by omega
            conv_lhs => rw [hsub]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hs1, hs2] at hmod'; split_ifs at hmod' <;> omega
    let t₀ : ℕ := if d2 = 1 then 2 else 1
    have ht₀_1 : 1 ≤ t₀ := by dsimp only [t₀]; split_ifs <;> omega
    have ht₀_lt : t₀ < dx := by dsimp only [t₀]; split_ifs <;> omega
    have ht₀_ne : t₀ ≠ d2 := by dsimp only [t₀]; split_ifs <;> omega
    let k₀ := (i1 + t₀) % Kx.length
    have hk₀_lt : k₀ < Kx.length := Nat.mod_lt _ hpos_x
    have hk₀_ne_i2 : k₀ ≠ i2 := fun h =>
      ht₀_ne ((mod_sub_eq_of_add_mod hi1 (by omega) h).symm)
    have hi2_notC : Kx[i2]'hi2 ∉ Cmix := by
      have htmp := hopen_notC d2 hd2_pos hd2_lt
      have hback : (i1 + d2) % Kx.length = i2 := mod_add_sub_cancel hi1 hi2
      have hge : Kx[(i1 + d2) % Kx.length]'(Nat.mod_lt _ hpos_x) = Kx[i2]'hi2 := by congr 1
      rwa [hge] at htmp
    exact hC_no_pair k₀ hk₀_lt hk₀_ne_i2 (hopen_notC t₀ ht₀_1 ht₀_lt) hi2_notC
  -- Pinning Corollary: for distinct `i1, i2` in `A x ∩ A c` and any `ix` receiving from `A y`,
  -- `(d2 = 1 ∧ dx = 2) ∨ (d2 = L - 1 ∧ dx = 1)`.
  have hPin : ∀ {i1 i2 ix : ℕ} (hi1 : i1 < Kx.length) (hi2 : i2 < Kx.length) (hix : ix < Kx.length),
      i1 ≠ i2 → Kx[i1]'hi1 ∈ A c → Kx[i2]'hi2 ∈ A c →
      (∃ ib : ℕ, ∃ hib : ib < Ky.length, H.adj (Ky[ib]'hib) (Kx[ix]'hix)) →
      ((i2 + Kx.length - i1) % Kx.length = 1 ∧ (ix + Kx.length - i1) % Kx.length = 2) ∨
      ((i2 + Kx.length - i1) % Kx.length = Kx.length - 1 ∧ (ix + Kx.length - i1) % Kx.length = 1) := by
    intro i1 i2 ix hi1 hi2 hix h12 h1c h2c ⟨ib, hib, hbx⟩
    obtain ⟨hix1, hc12⟩ := hClaim hi1 hi2 hix h12 h1c h2c hib hbx
    obtain ⟨hix2, hc21⟩ := hClaim hi2 hi1 hix h12.symm h2c h1c hib hbx
    set d2 := (i2 + Kx.length - i1) % Kx.length
    set dx := (ix + Kx.length - i1) % Kx.length
    have hd2_lt : d2 < Kx.length := Nat.mod_lt _ hpos_x
    have hdx_lt : dx < Kx.length := Nat.mod_lt _ hpos_x
    have hd2_pos : 1 ≤ d2 := by
      by_contra h0; have hd20 : d2 = 0 := by omega
      have hb := mod_add_sub_cancel hi1 hi2
      rw [show (i2 + Kx.length - i1) % Kx.length = 0 from hd20, Nat.add_zero, Nat.mod_eq_of_lt hi1] at hb
      exact h12 hb
    have hdx_pos : 1 ≤ dx := by
      by_contra h0; have hdx0 : dx = 0 := by omega
      have hb := mod_add_sub_cancel hi1 hix
      rw [show (ix + Kx.length - i1) % Kx.length = 0 from hdx0, Nat.add_zero, Nat.mod_eq_of_lt hi1] at hb
      exact hix1 hb.symm
    have hdx_ne_d2 : dx ≠ d2 := fun heq => by
      have h1 := mod_add_sub_cancel hi1 hix
      have h2 := mod_add_sub_cancel hi1 hi2
      exact hix2 (h1.symm.trans (by rw [show (ix + Kx.length - i1) % Kx.length = d2 from heq]; exact h2))
    by_cases hlt : d2 < dx
    · left; omega
    · right
      have hdx_lt_d2 : dx < d2 := by omega
      have hd1' : (i1 + Kx.length - i2) % Kx.length = Kx.length - d2 :=
        mod_sub_rev hi1 hi2 h12
      have hdx' : (ix + Kx.length - i2) % Kx.length = Kx.length - d2 + dx := by
        refine mod_sub_eq_of_add_mod hi2 (by omega) ?_
        have h2 := mod_add_sub_cancel hi1 hi2
        have h1 := mod_add_sub_cancel hi1 hix
        calc (i2 + (Kx.length - d2 + dx)) % Kx.length
            = ((i1 + d2) % Kx.length + (Kx.length - d2 + dx)) % Kx.length := by rw [h2]
          _ = (i1 + d2 + (Kx.length - d2 + dx)) % Kx.length := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (i1 + dx + Kx.length) % Kx.length := by congr 1; omega
          _ = (i1 + dx) % Kx.length := Nat.add_mod_right _ _
          _ = ix := h1
      rw [hd1', hdx'] at hc21
      omega
  -- Pick two distinct vertices in `A x ∩ A c`: every `A y → A x` target is uniquely pinned!
  obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp (show 1 < (A x ∩ A c).card by omega)
  obtain ⟨hz1x, hz1c⟩ := Finset.mem_inter.mp hz1
  obtain ⟨hz2x, hz2c⟩ := Finset.mem_inter.mp hz2
  obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ hz1x))
  obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ hz2x))
  have hi12 : i1 ≠ i2 := fun h => hz12 (by congr 1)
  have hAy_targ_le1 : ((A x).filter fun u => ∃ bv ∈ A y, H.adj bv u).card ≤ 1 := by
    by_contra hgt
    obtain ⟨u1, hu1, u2, hu2, hu_ne⟩ := Finset.one_lt_card.mp
      (show 1 < ((A x).filter fun u => ∃ bv ∈ A y, H.adj bv u).card by omega)
    obtain ⟨hu1A, ⟨b1, hb1A, hb1u1⟩⟩ := Finset.mem_filter.mp hu1
    obtain ⟨hu2A, ⟨b2, hb2A, hb2u2⟩⟩ := Finset.mem_filter.mp hu2
    obtain ⟨ix1, hix1, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ hu1A))
    obtain ⟨ix2, hix2, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ hu2A))
    obtain ⟨ib1, hib1, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKy_eq.symm ▸ hb1A))
    obtain ⟨ib2, hib2, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKy_eq.symm ▸ hb2A))
    have hp1 := hPin hi1 hi2 hix1 hi12 hz1c hz2c ⟨ib1, hib1, hb1u1⟩
    have hp2 := hPin hi1 hi2 hix2 hi12 hz1c hz2c ⟨ib2, hib2, hb2u2⟩
    have hdx_eq : (ix1 + Kx.length - i1) % Kx.length = (ix2 + Kx.length - i1) % Kx.length := by
      rcases hp1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    have hix_eq : ix1 = ix2 :=
      (mod_add_sub_cancel hi1 hix1).symm.trans (by rw [hdx_eq]; exact mod_add_sub_cancel hi1 hix2)
    exact hu_ne (by congr 1)
  -- Hence every `bv ∈ A y` has `d^+_W(bv) ≤ 2`, so `D y = A y`, forcing `A y ∩ A c = ∅` and `|A x ∩ A c| ≥ 3`.
  have hDy_eq : D y = A y := by
    ext bv
    change bv ∈ (A y).filter (fun w => (W.filter fun u => H.adj w u).card = 2) ↔ bv ∈ A y
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hbvA
    obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKy_eq.symm ▸ hbvA))
    have hrng := hW_deg_range _ (hA_sub_W y hbvA)
    have hsub : (W.filter fun u => H.adj (Ky[ib]'hib) u) ⊆
        ((A y).filter fun u => H.adj (Ky[ib]'hib) u) ∪
        ((A x).filter fun u => ∃ bv ∈ A y, H.adj bv u) := by
      intro u hu; obtain ⟨huW, hbu⟩ := Finset.mem_filter.mp hu
      rcases Finset.mem_union.mp (hW_xy ▸ huW) with hx' | hy'
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx', ⟨_, hbvA, hbu⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy', hbu⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 := hKy_in_le1 ib hib
    omega
  have hcap := hT7_cap hyc hxy.symm hxc.symm
  have hAy_ge3 := hA_ge3 y
  have hoyc0 : (A y ∩ A c).card = 0 := by rw [hDy_eq] at hcap; omega
  have hox3 : 3 ≤ (A x ∩ A c).card := by
    have hAc_sub' : A c ⊆ (A x ∩ A c) ∪ (A y ∩ A c) := fun u hu => by
      rcases Finset.mem_union.mp (hAc_xy hu) with hx' | hy'
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx', hu⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy', hu⟩)
    have hle := (Finset.card_le_card hAc_sub').trans (Finset.card_union_le _ _)
    have h3 := hA_ge3 c
    omega
  -- Pick a third vertex `z3 ∈ (A x ∩ A c) \ {z1, z2}` and ANY arc `Ky[0] → Kx[ix]`.
  have hex_z3 : ((A x ∩ A c) \ {Kx[i1]'hi1, Kx[i2]'hi2}).Nonempty := Finset.card_pos.mp (by
    have h1 := Finset.card_sdiff_add_card_inter (A x ∩ A c) {Kx[i1]'hi1, Kx[i2]'hi2}
    have h2 : ((A x ∩ A c) ∩ {Kx[i1]'hi1, Kx[i2]'hi2}).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    omega)
  obtain ⟨z3, hz3_sd⟩ := hex_z3
  obtain ⟨hz3, hz3_ne⟩ := Finset.mem_sdiff.mp hz3_sd
  obtain ⟨hz3x, hz3c⟩ := Finset.mem_inter.mp hz3
  obtain ⟨i3, hi3, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ hz3x))
  have hi13 : i1 ≠ i3 := fun h => hz3_ne (by simp [h])
  have hi23 : i2 ≠ i3 := fun h => hz3_ne (by simp [h])
  -- `Ky[0]` has `d^+_W = 2` and `≤ 1` exit in `A y`, hence sends an arc to some `Kx[ix]`.
  have h0y : Ky[0]'(by omega) ∈ A y := hKy_eq ▸ List.mem_toFinset.mpr (List.getElem_mem _)
  have hex_ix : ∃ ix : ℕ, ∃ hix : ix < Kx.length, H.adj (Ky[0]'(by omega)) (Kx[ix]'hix) := by
    have h2 := (hW_deg_range _ (hA_sub_W y h0y)).1
    have h1 := hKy_in_le1 0 (by omega)
    have hsub : (W.filter fun u => H.adj (Ky[0]'(by omega)) u) ⊆
        ((A y).filter fun u => H.adj (Ky[0]'(by omega)) u) ∪
        ((A x).filter fun u => H.adj (Ky[0]'(by omega)) u) := by
      intro u hu; obtain ⟨huW, h0u⟩ := Finset.mem_filter.mp hu
      rcases Finset.mem_union.mp (hW_xy ▸ huW) with hx' | hy'
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx', h0u⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy', h0u⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < ((A x).filter fun u => H.adj (Ky[0]'(by omega)) u).card by omega)
    obtain ⟨huA, h0u⟩ := Finset.mem_filter.mp hu
    obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hKx_eq.symm ▸ huA))
    exact ⟨ix, hix, h0u⟩
  obtain ⟨ix, hix, h0ix⟩ := hex_ix
  have hp12 := hPin hi1 hi2 hix hi12 hz1c hz2c ⟨0, by omega, h0ix⟩
  have hp13 := hPin hi1 hi3 hix hi13 hz1c hz3c ⟨0, by omega, h0ix⟩
  have hd23_ne : (i2 + Kx.length - i1) % Kx.length ≠ (i3 + Kx.length - i1) % Kx.length := fun heq =>
    hi23 ((mod_add_sub_cancel hi1 hi2).symm.trans (by rw [heq]; exact mod_add_sub_cancel hi1 hi3))
  rcases hp12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp13 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
private lemma subcase_A1 (ctx : P222 H C) {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {Ka Kb : List (Fin N)}
    (hKa_ind : IsInducedDirCycle H Ka) (hKb_ind : IsInducedDirCycle H Kb)
    (hKa_eq : Ka.toFinset = ctx.A a) (hKb_eq : Kb.toFinset = ctx.A b)
    (hKab_disj : ∀ v : Fin N, v ∈ Ka → v ∉ Kb) : False := by
  have hAb_disj : Disjoint (ctx.A a) (ctx.A b) := Finset.disjoint_left.mpr fun v h1 h2 =>
    hKab_disj v (List.mem_toFinset.mp (hKa_eq.symm ▸ h1)) (List.mem_toFinset.mp (hKb_eq.symm ▸ h2))
  let R3 : Finset (Fin N) := ctx.A c \ (ctx.A a ∪ ctx.A b)
  by_cases hR3 : R3.Nonempty
  · obtain ⟨rc, hrc⟩ := hR3
    have hrc_c : rc ∈ ctx.A c := (Finset.mem_sdiff.mp hrc).1
    have hrc_notab : rc ∉ ctx.A a ∪ ctx.A b := (Finset.mem_sdiff.mp hrc).2
    have hrc_nota : rc ∉ ctx.A a := fun h => hrc_notab (Finset.mem_union_left _ h)
    have hrc_notb : rc ∉ ctx.A b := fun h => hrc_notab (Finset.mem_union_right _ h)
    by_cases hle : ((ctx.A b).filter fun u => ((ctx.A a).filter (H.adj u)).Nonempty).card ≤
        ((ctx.A a).filter fun u => ((ctx.A b).filter (H.adj u)).Nonempty).card
    · exact ctx.subcase_A11_sym hrc_c hab hac hbc hKa_ind hKb_ind hKa_eq hKb_eq hKab_disj hrc_nota hrc_notb hle
    · exact ctx.subcase_A11_sym hrc_c hab.symm hbc hac hKb_ind hKa_ind hKb_eq hKa_eq
        (fun v h1 h2 => hKab_disj v h2 h1) hrc_notb hrc_nota (by omega)
  · have hAc_sub : ctx.A c ⊆ ctx.A a ∪ ctx.A b := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.not_nonempty_iff_eq_empty.mp hR3)
    have hW_ab : changeVerts C = ctx.A a ∪ ctx.A b := by
      ext w; simp only [ctx.W_iff, Finset.mem_union]
      constructor
      · rintro ⟨m, hm⟩
        by_cases hma : m = a; · exact Or.inl (hma ▸ hm)
        · by_cases hmb : m = b; · exact Or.inr (hmb ▸ hm)
          · have hmc : m = c := fin3_third_eq hab hac hbc hma hmb
            exact Finset.mem_union.mp (hAc_sub (hmc ▸ hm))
      · rintro (ha' | hb')
        · exact ⟨a, ha'⟩
        · exact ⟨b, hb'⟩
    have hsum_Ac : (ctx.A a ∩ ctx.A c).card + (ctx.A b ∩ ctx.A c).card = (ctx.A c).card := by
      rw [← Finset.card_union_of_disjoint (hAb_disj.mono Finset.inter_subset_left Finset.inter_subset_left)]
      congr 1; ext w; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h; rcases Finset.mem_union.mp (hAc_sub h) with ha' | hb'
        · exact Or.inl ⟨ha', h⟩
        · exact Or.inr ⟨hb', h⟩
    have hAc3 := ctx.A_ge3 c
    by_cases h2a : 2 ≤ (ctx.A a ∩ ctx.A c).card
    · exact ctx.subcase_A12_sym hab hac hbc hKa_ind hKb_ind hKa_eq hKb_eq hKab_disj hW_ab hAc_sub h2a
    · exact ctx.subcase_A12_sym hab.symm hbc hac hKb_ind hKa_ind hKb_eq hKa_eq
        (fun v h1 h2 => hKab_disj v h2 h1) (by rw [hW_ab, Finset.union_comm])
        (by rw [Finset.union_comm]; exact hAc_sub) (by omega)

private lemma step3_from_A1 (ctx : P222 H C) {i₁ i₂ i₃ : Fin 3} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {Ka Kb : List (Fin N)}
    (hKa_ind : IsInducedDirCycle H Ka) (hKb_ind : IsInducedDirCycle H Kb)
    (hKbW : ∀ v ∈ Kb, v ∈ changeVerts C) (hKa_eq : Ka.toFinset = ctx.A i₁)
    (hKab_disj : ∀ v : Fin N, v ∈ Ka → v ∉ Kb) : False := by
  have hCE := ctx.hCE; have hC := ctx.hC
  set P := fixedVerts C; set W := changeVerts C; set S := outsideVerts C
  set r := ctx.r; set f := ctx.f; set A := ctx.A; set D := ctx.D
  have ha := ctx.ha
  have hP_distinct : ∀ {a₁ b₁ a₂ b₂ : Fin 3}, (a₁, b₁) ≠ (a₂, b₂) → ctx.s₀ a₁ b₁ ≠ ctx.s₀ a₂ b₂ :=
    fun hne => ctx.P_distinct hne
  have hP_notW : ∀ t ∈ P, t ∉ W := fun _ ht => ctx.P_notW ht
  have hP_mem_r : ∀ i : Fin 3, r i ∈ P := ctx.P_mem_r
  have hP_mem_f : ∀ i : Fin 3, f i ∈ P := ctx.P_mem_f
  have hP_mem_iff : ∀ t : Fin N, t ∈ P ↔ (∃ i : Fin 3, t = r i) ∨ (∃ i : Fin 3, t = f i) := ctx.P_mem_iff
  have hW_iff : ∀ w : Fin N, w ∈ W ↔ ∃ i : Fin 3, w ∈ A i := ctx.W_iff
  have hA_sub_W : ∀ i : Fin 3, A i ⊆ W := ctx.A_sub_W
  have hTri : ∀ (i : Fin 3) {a : Fin N}, a ∈ A i → IsDirTriangle H (r i) (f i) a := fun i _ ha' => ctx.Tri i ha'
  have hA_le7 : ∀ i : Fin 3, (A i).card ≤ 7 := ctx.A_le7
  have hA_ge3 : ∀ i : Fin 3, 3 ≤ (A i).card := ctx.A_ge3
  have hA_minOut1 : ∀ i : Fin 3, ∀ a ∈ A i, 1 ≤ ((A i).filter fun u => H.adj a u).card := ctx.A_minOut1
  have hfw_iff : ∀ {w : Fin N}, w ∈ W → ∀ i : Fin 3, H.adj (f i) w ↔ w ∈ A i := fun hw => ctx.fw_iff hw
  have hrw_no : ∀ {w : Fin N}, w ∈ W → ∀ i : Fin 3, ¬ H.adj (r i) w := fun hw => ctx.rw_no hw
  have hA_no_triple : ∀ w : Fin N, w ∈ A 0 → w ∈ A 1 → w ∉ A 2 := ctx.A_no_triple
  have hW_out_le1_of_disj : ∀ {i : Fin 3}, (∀ m : Fin 3, m ≠ i → Disjoint (A i) (A m)) →
      ∀ u ∈ W \ A i, ((A i).filter fun t => H.adj u t).card ≤ 1 := fun hd _ hu => ctx.W_out_le1_of_disj hd hu
  have hT7_cap : ∀ {a₁ a₂ a₃ : Fin 3}, a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
      (A a₁ ∩ A a₂).card + (D a₁).card + (D a₂).card ≤ 3 := fun h1 h2 h3 => ctx.T7_cap h1 h2 h3
  have hCyc_hall : ∀ K : List (Fin N), IsDirCycle H K → (∀ v ∈ K, v ∈ W) →
      (∃ i : Fin 3, A i ⊆ K.toFinset) ∨
      (∃ a₁ a₂ : Fin 3, a₁ ≠ a₂ ∧ ((A a₁ ∪ A a₂) \ K.toFinset).card ≤ 1) ∨
      (W \ K.toFinset).card ≤ 2 := fun _ hK hKW => ctx.Cyc_hall hK hKW
  have hA1_subcase : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      ∀ (K₁ K₂ : List (Fin N)),
        IsInducedDirCycle H K₁ → IsInducedDirCycle H K₂ →
        K₁.toFinset = A a → K₂.toFinset = A b →
        (∀ v : Fin N, v ∈ K₁ → v ∉ K₂) → False :=
    fun _ _ _ h1 h2 h3 _ _ hi1 hi2 he1 he2 hd => ctx.subcase_A1 h1 h2 h3 hi1 hi2 he1 he2 hd
  have hKb_len3 : 3 ≤ Kb.length := oriented_dicycle_length_ge_three hCE.oriented hKb_ind.1
  have hKa_card3 : 3 ≤ Ka.toFinset.card := by
    rw [List.toFinset_card_of_nodup hKa_ind.1.choose_spec.1]
    exact oriented_dicycle_length_ge_three hCE.oriented hKa_ind.1
  have hA₁_disj_Kb : Disjoint (A i₁) Kb.toFinset := Finset.disjoint_left.mpr fun v h1 h2 =>
    hKab_disj v (List.mem_toFinset.mp (hKa_eq.symm ▸ h1)) (List.mem_toFinset.mp h2)
  have hA₁_sdiff_ge3 : 3 ≤ (A i₁ \ Kb.toFinset).card := by
    rw [Finset.sdiff_eq_self_of_disjoint hA₁_disj_Kb]; exact hA_ge3 i₁
  have hA_exOut : ∀ (m : Fin 3), ∀ v ∈ A m, ∃ w ∈ A m, H.adj v w := fun m v hv => by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < ((A m).filter fun u => H.adj v u).card by
      have := hA_minOut1 m v hv; omega)
    exact ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
  rcases hCyc_hall Kb hKb_ind.1 hKbW with ⟨m, hm_sub⟩ | ⟨m₁, m₂, hm12, hm_le1⟩ | hW_le2
  · -- Some `A m ⊆ Kb`: `m ≠ i₁`, so `A m = Kb.toFinset` -> Subcase A1!
    have hm_ne1 : m ≠ i₁ := fun heq => by
      subst heq
      have h0 : A m \ Kb.toFinset = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hm_sub
      rw [h0] at hA₁_sdiff_ge3; simp at hA₁_sdiff_ge3
    have hKb_eq_Am : Kb.toFinset = A m :=
      (subset_induced_cycle_eq_of_minOutDeg_pos hKb_ind hm_sub
        (Finset.card_pos.mp (show 0 < (A m).card by have := hA_ge3 m; omega)) (hA_exOut m)).symm
    by_cases hm2 : m = i₂
    · subst hm2; exact hA1_subcase i₁ m i₃ h12 h13 h23 Ka Kb hKa_ind hKb_ind hKa_eq hKb_eq_Am hKab_disj
    · have hm3 : m = i₃ := fin3_third_eq h12 h13 h23 hm_ne1 hm2
      subst hm3; exact hA1_subcase i₁ m i₂ h13 h12 h23.symm Ka Kb hKa_ind hKb_ind hKa_eq hKb_eq_Am hKab_disj
  · -- `|(A m₁ ∪ A m₂) \ Kb| ≤ 1`: must be `{m₁, m₂} = {i₂, i₃}` (Subcase A2!).
    have hm1_ne : m₁ ≠ i₁ := fun h => by
      have hle : (A i₁ \ Kb.toFinset).card ≤ ((A m₁ ∪ A m₂) \ Kb.toFinset).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff (h ▸ Finset.subset_union_left) Subset.rfl)
      omega
    have hm2_ne : m₂ ≠ i₁ := fun h => by
      have hle : (A i₁ \ Kb.toFinset).card ≤ ((A m₁ ∪ A m₂) \ Kb.toFinset).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff (h ▸ Finset.subset_union_right) Subset.rfl)
      omega
    have hpair_eq : A m₁ ∪ A m₂ = A i₂ ∪ A i₃ := by
      by_cases h1 : m₁ = i₂
      · subst h1
        have h2 : m₂ = i₃ := fin3_third_eq h12 h13 h23 hm2_ne hm12.symm
        rw [h2]
      · have h1' : m₁ = i₃ := fin3_third_eq h12 h13 h23 hm1_ne h1
        subst h1'
        have h2 : m₂ = i₂ := fin3_third_eq h13 h12 h23.symm hm2_ne hm12.symm
        rw [h2, Finset.union_comm]
    rw [hpair_eq] at hm_le1
    -- If `A i₂ ⊆ Kb` or `A i₃ ⊆ Kb`, reduce immediately to Subcase A1.
    by_cases h2sub : A i₂ ⊆ Kb.toFinset
    · exact hA1_subcase i₁ i₂ i₃ h12 h13 h23 Ka Kb hKa_ind hKb_ind hKa_eq
        (subset_induced_cycle_eq_of_minOutDeg_pos hKb_ind h2sub
          (Finset.card_pos.mp (show 0 < (A i₂).card by have := hA_ge3 i₂; omega)) (hA_exOut i₂)).symm hKab_disj
    · by_cases h3sub : A i₃ ⊆ Kb.toFinset
      · exact hA1_subcase i₁ i₃ i₂ h13 h12 h23.symm Ka Kb hKa_ind hKb_ind hKa_eq
          (subset_induced_cycle_eq_of_minOutDeg_pos hKb_ind h3sub
            (Finset.card_pos.mp (show 0 < (A i₃).card by have := hA_ge3 i₃; omega)) (hA_exOut i₃)).symm hKab_disj
      · -- Genuine **Subcase A2**: unique `z ∈ A i₂ ∩ A i₃` with `(A i₂ ∪ A i₃) \ Kb = {z}`.
        obtain ⟨z2, hz2_mem⟩ := Finset.nonempty_iff_ne_empty.mpr
          (fun h => h2sub (Finset.sdiff_eq_empty_iff_subset.mp h))
        obtain ⟨z3, hz3_mem⟩ := Finset.nonempty_iff_ne_empty.mpr
          (fun h => h3sub (Finset.sdiff_eq_empty_iff_subset.mp h))
        have hz2_u : z2 ∈ (A i₂ ∪ A i₃) \ Kb.toFinset :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hz2_mem).1,
            (Finset.mem_sdiff.mp hz2_mem).2⟩
        have hz3_u : z3 ∈ (A i₂ ∪ A i₃) \ Kb.toFinset :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hz3_mem).1,
            (Finset.mem_sdiff.mp hz3_mem).2⟩
        have hz_eq : z2 = z3 := Finset.card_le_one.mp hm_le1 z2 hz2_u z3 hz3_u
        set z := z2
        have hz2 : z ∈ A i₂ := (Finset.mem_sdiff.mp hz2_mem).1
        have hz3 : z ∈ A i₃ := hz_eq ▸ (Finset.mem_sdiff.mp hz3_mem).1
        have hz_not1 : z ∉ A i₁ := by
          intro hz1
          have hall : ∀ m : Fin 3, z ∈ A m := fun m => by
            by_cases h1 : m = i₁; · exact h1 ▸ hz1
            · by_cases h2 : m = i₂; · exact h2 ▸ hz2
              · exact (fin3_third_eq h12 h13 h23 h1 h2) ▸ hz3
          exact hA_no_triple z (hall 0) (hall 1) (hall 2)
        -- Hence `A i₁` is completely disjoint from `A i₂ ∪ A i₃`!
        have hA₁_disj23 : Disjoint (A i₁) (A i₂ ∪ A i₃) := by
          rw [Finset.disjoint_left]; intro w hw1 hw23
          by_cases hwKb : w ∈ Kb.toFinset
          · exact Finset.disjoint_left.mp hA₁_disj_Kb hw1 hwKb
          · have hw_u : w ∈ (A i₂ ∪ A i₃) \ Kb.toFinset := Finset.mem_sdiff.mpr ⟨hw23, hwKb⟩
            have hwz : w = z := Finset.card_le_one.mp hm_le1 w hw_u z2 hz2_u
            exact hz_not1 (hwz ▸ hw1)
        have hA₁_disj2 : Disjoint (A i₁) (A i₂) :=
          hA₁_disj23.mono_right Finset.subset_union_left
        have hA₁_disj3 : Disjoint (A i₁) (A i₃) :=
          hA₁_disj23.mono_right Finset.subset_union_right
        -- If `A i₂ ⊆ A i₃` or `A i₃ ⊆ A i₂`, the smaller one has size `3` and is an induced cycle -> Subcase A1!
        by_cases h2in3 : A i₂ ⊆ A i₃
        · have hle3 : (A i₂).card ≤ 3 := by
            have hcap := hT7_cap h23 h12.symm h13.symm
            have heq : A i₂ ∩ A i₃ = A i₂ := Finset.inter_eq_left.mpr h2in3
            rw [heq] at hcap; omega
          obtain ⟨c2, hc2, hc2A⟩ := hC.occSet_has_cycle hCE (ha i₂)
          obtain ⟨K2', hK2'_ind, hK2'_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc2
          have hK2'_eq : K2'.toFinset = A i₂ := Finset.eq_of_subset_of_card_le
            (fun v hv => hc2A v (hK2'_sub v (List.mem_toFinset.mp hv)))
            (by rw [List.toFinset_card_of_nodup hK2'_ind.1.choose_spec.1]
                have := oriented_dicycle_length_ge_three hCE.oriented hK2'_ind.1; omega)
          exact hA1_subcase i₁ i₂ i₃ h12 h13 h23 Ka K2' hKa_ind hK2'_ind hKa_eq hK2'_eq
            (fun v h1 h2 => Finset.disjoint_left.mp hA₁_disj2
              (hKa_eq ▸ List.mem_toFinset.mpr h1) (hK2'_eq ▸ List.mem_toFinset.mpr h2))
        · by_cases h3in2 : A i₃ ⊆ A i₂
          · have hle3 : (A i₃).card ≤ 3 := by
              have hcap := hT7_cap h23 h12.symm h13.symm
              have heq : A i₂ ∩ A i₃ = A i₃ := Finset.inter_eq_right.mpr h3in2
              rw [heq] at hcap; omega
            obtain ⟨c3, hc3, hc3A⟩ := hC.occSet_has_cycle hCE (ha i₃)
            obtain ⟨K3', hK3'_ind, hK3'_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc3
            have hK3'_eq : K3'.toFinset = A i₃ := Finset.eq_of_subset_of_card_le
              (fun v hv => hc3A v (hK3'_sub v (List.mem_toFinset.mp hv)))
              (by rw [List.toFinset_card_of_nodup hK3'_ind.1.choose_spec.1]
                  have := oriented_dicycle_length_ge_three hCE.oriented hK3'_ind.1; omega)
            exact hA1_subcase i₁ i₃ i₂ h13 h12 h23.symm Ka K3' hKa_ind hK3'_ind hKa_eq hK3'_eq
              (fun v h1 h2 => Finset.disjoint_left.mp hA₁_disj3
                (hKa_eq ▸ List.mem_toFinset.mpr h1) (hK3'_eq ▸ List.mem_toFinset.mpr h2))
          · -- Both `A i₂ \ A i₃` and `A i₃ \ A i₂` are nonempty -> prove `S ⊬ A i₁`, then `15 ≤ 13`!
            obtain ⟨x2, hx2⟩ := Finset.nonempty_iff_ne_empty.mpr
              (fun h => h2in3 (Finset.sdiff_eq_empty_iff_subset.mp h))
            obtain ⟨x3, hx3⟩ := Finset.nonempty_iff_ne_empty.mpr
              (fun h => h3in2 (Finset.sdiff_eq_empty_iff_subset.mp h))
            obtain ⟨hx2_2, hx2_n3⟩ := Finset.mem_sdiff.mp hx2
            obtain ⟨hx3_3, hx3_n2⟩ := Finset.mem_sdiff.mp hx3
            obtain ⟨c2, hc2, hc2A⟩ := hC.occSet_has_cycle hCE (ha i₂)
            obtain ⟨c3, hc3, hc3A⟩ := hC.occSet_has_cycle hCE (ha i₃)
            have hnoS_A1 : ∀ w ∈ A i₁, ∀ u ∈ S, ¬ H.adj u w := by
              intro w hw1 u huS huw
              obtain ⟨_, _, _, _, _, _, _, Cu, hCu_ind, _, hCu_sub⟩ :=
                hC.earliest_arc_S_to_W hCE (hA_sub_W i₁ hw1) ⟨u, huS, huw⟩
              have hmiss2 : (P \ outNeighbors H w).card ≤ 2 := hC.W_miss_P_le_two hCE (hA_sub_W i₁ hw1)
              have hf1_miss : f i₁ ∈ P \ outNeighbors H w :=
                Finset.mem_sdiff.mpr ⟨hP_mem_f i₁, fun hm =>
                  hCE.oriented _ _ (hTri i₁ hw1).2.2.2.2.1 (mem_outNeighbors_iff.mp hm)⟩
              -- `P \ O(w)` cannot meet BOTH `{r i₂, f i₂}` AND `{r i₃, f i₃}` (else card ≥ 3).
              have hmiss_avoid : (r i₂ ∉ P \ outNeighbors H w ∧ f i₂ ∉ P \ outNeighbors H w) ∨
                  (r i₃ ∉ P \ outNeighbors H w ∧ f i₃ ∉ P \ outNeighbors H w) := by
                by_contra hboth; push Not at hboth
                obtain ⟨h2m, h3m⟩ := hboth
                have hex2 : ∃ p2 ∈ P \ outNeighbors H w, p2 = r i₂ ∨ p2 = f i₂ := by
                  by_cases hr2m : r i₂ ∈ P \ outNeighbors H w
                  · exact ⟨r i₂, hr2m, Or.inl rfl⟩
                  · exact ⟨f i₂, h2m hr2m, Or.inr rfl⟩
                have hex3 : ∃ p3 ∈ P \ outNeighbors H w, p3 = r i₃ ∨ p3 = f i₃ := by
                  by_cases hr3m : r i₃ ∈ P \ outNeighbors H w
                  · exact ⟨r i₃, hr3m, Or.inl rfl⟩
                  · exact ⟨f i₃, h3m hr3m, Or.inr rfl⟩
                obtain ⟨p2, hp2, hp2_eq⟩ := hex2
                obtain ⟨p3, hp3, hp3_eq⟩ := hex3
                have hne12 : f i₁ ≠ p2 := by
                  rcases hp2_eq with rfl | rfl <;> exact hP_distinct (fun he => h12 (Prod.mk.inj he).1)
                have hne13 : f i₁ ≠ p3 := by
                  rcases hp3_eq with rfl | rfl <;> exact hP_distinct (fun he => h13 (Prod.mk.inj he).1)
                have hne23 : p2 ≠ p3 := by
                  rcases hp2_eq with rfl | rfl <;> rcases hp3_eq with rfl | rfl <;>
                    exact hP_distinct (fun he => h23 (Prod.mk.inj he).1)
                have hsub3 : ({f i₁, p2, p3} : Finset (Fin N)) ⊆ P \ outNeighbors H w := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl | rfl <;> assumption
                have hle3 := Finset.card_le_card hsub3
                rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23] at hle3
                omega
              have hkill_side : ∀ (m_t m_c : Fin 3) (xt : Fin N) (cc : List (Fin N)),
                  m_t ≠ i₁ → m_c ≠ i₁ → m_t ≠ m_c →
                  xt ∈ A m_t → xt ∉ A m_c →
                  IsDirCycle H cc → (∀ v ∈ cc, v ∈ A m_c) →
                  Disjoint (A i₁) (A m_t) → Disjoint (A i₁) (A m_c) →
                  r m_t ∉ P \ outNeighbors H w → f m_t ∉ P \ outNeighbors H w → False := by
                intro m_t m_c xt cc hmt1 hmc1 hmtc hxt_t hxt_nc hcc hccA hd1t hd1c hrm hfm
                refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
                  hCu_ind.1 hKa_ind.1 hcc (hTri m_t hxt_t).isDirCycle ?_ ?_ ?_ ?_ ?_ ?_)
                · intro v h1 h2
                  have hvW : v ∈ W := hA_sub_W i₁ (hKa_eq ▸ List.mem_toFinset.mpr h2)
                  rcases Finset.mem_union.mp (hCu_sub v h1) with hvS | hvP
                  · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ hvW)
                  · exact hP_notW v (Finset.mem_sdiff.mp hvP).1 hvW
                · intro v h1 h2
                  have hvW : v ∈ W := hA_sub_W m_c (hccA v h2)
                  rcases Finset.mem_union.mp (hCu_sub v h1) with hvS | hvP
                  · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ hvW)
                  · exact hP_notW v (Finset.mem_sdiff.mp hvP).1 hvW
                · intro v h1 h2
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                  rcases Finset.mem_union.mp (hCu_sub v h1) with hvS | hvP
                  · rcases h2 with rfl | rfl | rfl
                    · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (hP_mem_r m_t))
                    · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (hP_mem_f m_t))
                    · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (hA_sub_W m_t hxt_t))
                  · rcases h2 with rfl | rfl | rfl
                    · exact hrm hvP
                    · exact hfm hvP
                    · exact hP_notW _ (Finset.mem_sdiff.mp hvP).1 (hA_sub_W m_t hxt_t)
                · intro v h1 h2
                  exact Finset.disjoint_left.mp hd1c (hKa_eq ▸ List.mem_toFinset.mpr h1) (hccA v h2)
                · intro v h1 h2
                  have hv1 : v ∈ A i₁ := hKa_eq ▸ List.mem_toFinset.mpr h1
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                  rcases h2 with rfl | rfl | rfl
                  · exact hP_notW _ (hP_mem_r m_t) (hA_sub_W i₁ hv1)
                  · exact hP_notW _ (hP_mem_f m_t) (hA_sub_W i₁ hv1)
                  · exact Finset.disjoint_left.mp hd1t hv1 hxt_t
                · intro v h1 h2
                  have hvc : v ∈ A m_c := hccA v h1
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                  rcases h2 with rfl | rfl | rfl
                  · exact hP_notW _ (hP_mem_r m_t) (hA_sub_W m_c hvc)
                  · exact hP_notW _ (hP_mem_f m_t) (hA_sub_W m_c hvc)
                  · exact hxt_nc hvc
              rcases hmiss_avoid with ⟨hrm2, hfm2⟩ | ⟨hrm3, hfm3⟩
              · exact hkill_side i₂ i₃ x2 c3 h12.symm h13.symm h23 hx2_2 hx2_n3 hc3 hc3A hA₁_disj2 hA₁_disj3 hrm2 hfm2
              · exact hkill_side i₃ i₂ x3 c2 h13.symm h12.symm h23.symm hx3_3 hx3_n2 hc2 hc2A hA₁_disj3 hA₁_disj2 hrm3 hfm3
            -- Double-count `e(W \ A i₁, A i₁)`: `15 ≤ 5 |A i₁| ≤ e ≤ |A i₂ ∪ A i₃| ≤ 13`!
            have hW_sdiff_eq : W \ A i₁ = A i₂ ∪ A i₃ := by
              ext w; simp only [Finset.mem_sdiff, hW_iff, Finset.mem_union]
              constructor
              · rintro ⟨⟨m, hm⟩, hn1⟩
                by_cases h2 : m = i₂; · exact Or.inl (h2 ▸ hm)
                · have h3 : m = i₃ := fin3_third_eq h12 h13 h23 (fun h => hn1 (h ▸ hm)) h2
                  exact Or.inr (h3 ▸ hm)
              · rintro (h2 | h3)
                · exact ⟨⟨i₂, h2⟩, fun h1 => Finset.disjoint_left.mp hA₁_disj2 h1 h2⟩
                · exact ⟨⟨i₃, h3⟩, fun h1 => Finset.disjoint_left.mp hA₁_disj3 h1 h3⟩
            have hlb : 15 ≤ ∑ w ∈ A i₁, ((W \ A i₁).filter fun u => H.adj u w).card := by
              have h5 : ∀ w ∈ A i₁, 5 ≤ ((W \ A i₁).filter fun u => H.adj u w).card := by
                intro w hw1
                have hU5 := minCEK4_univPreds_triangle_ge_five hCE (hTri i₁ hw1)
                have hUsub : univPreds H {r i₁, f i₁, w} ⊆ (W \ A i₁).filter fun u => H.adj u w := by
                  intro u hu
                  have huf : H.adj u (f i₁) := (mem_univPreds_iff.mp hu) (f i₁) (by simp)
                  have huw : H.adj u w := (mem_univPreds_iff.mp hu) w (by simp)
                  have huW : u ∈ W := by
                    by_contra hunW
                    by_cases huP : u ∈ P
                    · rcases (hP_mem_iff u).mp huP with ⟨m, rfl⟩ | ⟨m, rfl⟩
                      · exact hrw_no (hA_sub_W i₁ hw1) m huw
                      · have hwm : w ∈ A m := (hfw_iff (hA_sub_W i₁ hw1) m).mp huw
                        have hm1 : m = i₁ := by
                          by_contra hne
                          by_cases hm2 : m = i₂
                          · exact Finset.disjoint_left.mp hA₁_disj2 hw1 (hm2 ▸ hwm)
                          · exact Finset.disjoint_left.mp hA₁_disj3 hw1
                              ((fin3_third_eq h12 h13 h23 hne hm2) ▸ hwm)
                        subst hm1; exact H.loopless _ huf
                    · exact hnoS_A1 w hw1 u (mem_outsideVerts_of_not_mem huP hunW) huw
                  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                    ⟨huW, fun hu1 => hCE.oriented _ _ (hTri i₁ hu1).2.2.2.2.1 huf⟩, huw⟩
                exact hU5.trans (Finset.card_le_card hUsub)
              have hge3 := hA_ge3 i₁
              calc 15 ≤ 5 * (A i₁).card := by omega
                _ = ∑ _w ∈ A i₁, 5 := by simp [mul_comm]
                _ ≤ ∑ w ∈ A i₁, ((W \ A i₁).filter fun u => H.adj u w).card := Finset.sum_le_sum h5
            have hub : ∑ u ∈ W \ A i₁, ((A i₁).filter fun w => H.adj u w).card ≤ 13 := by
              have hdisj1 : ∀ m : Fin 3, m ≠ i₁ → Disjoint (A i₁) (A m) := fun m hm => by
                by_cases h2 : m = i₂; · exact h2 ▸ hA₁_disj2
                · exact (fin3_third_eq h12 h13 h23 hm h2) ▸ hA₁_disj3
              have hle1 : ∑ u ∈ W \ A i₁, ((A i₁).filter fun w => H.adj u w).card ≤ (W \ A i₁).card :=
                calc ∑ u ∈ W \ A i₁, ((A i₁).filter fun w => H.adj u w).card
                    ≤ ∑ _u ∈ W \ A i₁, 1 := Finset.sum_le_sum fun u hu => hW_out_le1_of_disj hdisj1 u hu
                  _ = (W \ A i₁).card := by simp
              have hcard13 : (W \ A i₁).card ≤ 13 := by
                rw [hW_sdiff_eq]
                have h1 := Finset.card_union_add_card_inter (A i₂) (A i₃)
                have h2 := hA_le7 i₂; have h3 := hA_le7 i₃
                have hinter1 : 1 ≤ (A i₂ ∩ A i₃).card :=
                  Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hz2, hz3⟩⟩
                omega
              omega
            have hdc := sum_inDeg_eq_sum_outDeg_on H (W \ A i₁) (A i₁)
            omega
  · -- `|W \ Kb| ≤ 2`: impossible since `Ka.toFinset ⊆ W \ Kb` has card `≥ 3`.
    have hsub : Ka.toFinset ⊆ W \ Kb.toFinset := fun v hv =>
      Finset.mem_sdiff.mpr ⟨hA_sub_W i₁ (hKa_eq ▸ hv), fun h2 =>
        hKab_disj v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp h2)⟩
    have hle := Finset.card_le_card hsub
    omega
private lemma nu_two (ctx : P222 H C) (hnu2 : HasKDisjointDirCycles (H.induce (changeVerts C)) 2) :
    False := by
  have hCE := ctx.hCE
  set W := changeVerts C
  set A := ctx.A
  have hA_ge3 : ∀ i : Fin 3, 3 ≤ (A i).card := ctx.A_ge3
  have hA_minOut1 : ∀ i : Fin 3, ∀ a ∈ A i, 1 ≤ ((A i).filter fun u => H.adj a u).card := ctx.A_minOut1
  have hCyc_hall : ∀ K : List (Fin N), IsDirCycle H K → (∀ v ∈ K, v ∈ W) →
      (∃ i : Fin 3, A i ⊆ K.toFinset) ∨
      (∃ a₁ a₂ : Fin 3, a₁ ≠ a₂ ∧ ((A a₁ ∪ A a₂) \ K.toFinset).card ≤ 1) ∨
      (W \ K.toFinset).card ≤ 2 := fun _ hK hKW => ctx.Cyc_hall hK hKW
  obtain ⟨K₁, K₂, hK₁_ind, hK₂_ind, hK₁W, hK₂W, hK_disj⟩ :=
    exists_two_disjoint_induced_of_hasTwo hnu2
  have hK₁_len3 : 3 ≤ K₁.length := oriented_dicycle_length_ge_three hCE.oriented hK₁_ind.1
  have hK₂_len3 : 3 ≤ K₂.length := oriented_dicycle_length_ge_three hCE.oriented hK₂_ind.1
  have hK₁_card3 : 3 ≤ K₁.toFinset.card := by
    rw [List.toFinset_card_of_nodup hK₁_ind.1.choose_spec.1]; exact hK₁_len3
  have hK₂_card3 : 3 ≤ K₂.toFinset.card := by
    rw [List.toFinset_card_of_nodup hK₂_ind.1.choose_spec.1]; exact hK₂_len3
  have hex_contain : (∃ i : Fin 3, A i ⊆ K₁.toFinset) ∨ (∃ i : Fin 3, A i ⊆ K₂.toFinset) := by
    rcases hCyc_hall K₁ hK₁_ind.1 hK₁W with ⟨i, hi⟩ | ⟨a, b, hab, hab_le1⟩ | hW_le2
    · exact Or.inl ⟨i, hi⟩
    · right
      rcases hCyc_hall K₂ hK₂_ind.1 hK₂W with ⟨i, hi⟩ | ⟨c₁, c₂, hc12, hc_le1⟩ | hW_le2'
      · exact ⟨i, hi⟩
      · have hK2_inter : (K₂.toFinset ∩ (A a ∪ A b)).card ≤ 1 := by
          have hsub : K₂.toFinset ∩ (A a ∪ A b) ⊆ (A a ∪ A b) \ K₁.toFinset := fun v hv => by
            obtain ⟨h2, habv⟩ := Finset.mem_inter.mp hv
            exact Finset.mem_sdiff.mpr ⟨habv, fun h1 =>
              hK_disj v (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)⟩
          exact (Finset.card_le_card hsub).trans hab_le1
        have ha_sd2 : 2 ≤ (A a \ K₂.toFinset).card := by
          have h1 := Finset.card_sdiff_add_card_inter (A a) K₂.toFinset
          have h2 : (A a ∩ K₂.toFinset).card ≤ (K₂.toFinset ∩ (A a ∪ A b)).card :=
            Finset.card_le_card fun v hv => Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp hv).2, Finset.mem_union_left _ (Finset.mem_inter.mp hv).1⟩
          have h3 := hA_ge3 a
          omega
        have hb_sd2 : 2 ≤ (A b \ K₂.toFinset).card := by
          have h1 := Finset.card_sdiff_add_card_inter (A b) K₂.toFinset
          have h2 : (A b ∩ K₂.toFinset).card ≤ (K₂.toFinset ∩ (A a ∪ A b)).card :=
            Finset.card_le_card fun v hv => Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp hv).2, Finset.mem_union_right _ (Finset.mem_inter.mp hv).1⟩
          have h3 := hA_ge3 b
          omega
        have hc1_ne_a : c₁ ≠ a := fun h => by
          have hle : (A a \ K₂.toFinset).card ≤ ((A c₁ ∪ A c₂) \ K₂.toFinset).card :=
            Finset.card_le_card (Finset.sdiff_subset_sdiff (h ▸ Finset.subset_union_left) Subset.rfl)
          omega
        have hc1_ne_b : c₁ ≠ b := fun h => by
          have hle : (A b \ K₂.toFinset).card ≤ ((A c₁ ∪ A c₂) \ K₂.toFinset).card :=
            Finset.card_le_card (Finset.sdiff_subset_sdiff (h ▸ Finset.subset_union_left) Subset.rfl)
          omega
        have hc2_ne_a : c₂ ≠ a := fun h => by
          have hle : (A a \ K₂.toFinset).card ≤ ((A c₁ ∪ A c₂) \ K₂.toFinset).card :=
            Finset.card_le_card (Finset.sdiff_subset_sdiff (h ▸ Finset.subset_union_right) Subset.rfl)
          omega
        have hc2_ne_b : c₂ ≠ b := fun h => by
          have hle : (A b \ K₂.toFinset).card ≤ ((A c₁ ∪ A c₂) \ K₂.toFinset).card :=
            Finset.card_le_card (Finset.sdiff_subset_sdiff (h ▸ Finset.subset_union_right) Subset.rfl)
          omega
        exact (hc12 (fin3_third_eq hab hc1_ne_a.symm hc1_ne_b.symm hc2_ne_a hc2_ne_b).symm).elim
      · have hsub : K₁.toFinset ⊆ W \ K₂.toFinset := fun v hv =>
          Finset.mem_sdiff.mpr ⟨hK₁W v (List.mem_toFinset.mp hv), fun h2 =>
            hK_disj v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp h2)⟩
        have hle := Finset.card_le_card hsub; omega
    · have hsub : K₂.toFinset ⊆ W \ K₁.toFinset := fun v hv =>
        Finset.mem_sdiff.mpr ⟨hK₂W v (List.mem_toFinset.mp hv), fun h1 =>
          hK_disj v (List.mem_toFinset.mp h1) (List.mem_toFinset.mp hv)⟩
      have hle := Finset.card_le_card hsub; omega
  have hA_exOut : ∀ (m : Fin 3), ∀ v ∈ A m, ∃ w ∈ A m, H.adj v w := fun m v hv => by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < ((A m).filter fun u => H.adj v u).card by
      have := hA_minOut1 m v hv; omega)
    exact ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
  rcases hex_contain with ⟨i₁, hi₁_sub⟩ | ⟨i₁, hi₁_sub⟩
  · have hK₁_eq : K₁.toFinset = A i₁ :=
      (subset_induced_cycle_eq_of_minOutDeg_pos hK₁_ind hi₁_sub
        (Finset.card_pos.mp (show 0 < (A i₁).card by have := hA_ge3 i₁; omega)) (hA_exOut i₁)).symm
    exact ctx.step3_from_A1 (fin3_add_one_ne i₁).symm (fin3_add_two_ne i₁).symm
      (fin3_add_two_ne_add_one i₁).symm hK₁_ind hK₂_ind hK₂W hK₁_eq hK_disj
  · have hK₂_eq : K₂.toFinset = A i₁ :=
      (subset_induced_cycle_eq_of_minOutDeg_pos hK₂_ind hi₁_sub
        (Finset.card_pos.mp (show 0 < (A i₁).card by have := hA_ge3 i₁; omega)) (hA_exOut i₁)).symm
    exact ctx.step3_from_A1 (fin3_add_one_ne i₁).symm (fin3_add_two_ne i₁).symm
      (fin3_add_two_ne_add_one i₁).symm hK₂_ind hK₁_ind hK₁W hK₂_eq (fun v h1 h2 => hK_disj v h2 h1)

private lemma nu_one (ctx : P222 H C) (hnu2 : ¬ HasKDisjointDirCycles (H.induce (changeVerts C)) 2) :
    False := by
  have hCE := ctx.hCE; have hC := ctx.hC
  set P := fixedVerts C; set W := changeVerts C; set S := outsideVerts C
  set r := ctx.r; set f := ctx.f; set A := ctx.A; set D := ctx.D
  have ha := ctx.ha
  have hP_distinct : ∀ {a₁ b₁ a₂ b₂ : Fin 3}, (a₁, b₁) ≠ (a₂, b₂) → ctx.s₀ a₁ b₁ ≠ ctx.s₀ a₂ b₂ :=
    fun hne => ctx.P_distinct hne
  have hP_notW : ∀ t ∈ P, t ∉ W := fun _ ht => ctx.P_notW ht
  have hP_mem_r : ∀ i : Fin 3, r i ∈ P := ctx.P_mem_r
  have hP_mem_f : ∀ i : Fin 3, f i ∈ P := ctx.P_mem_f
  have hP_mem_iff : ∀ t : Fin N, t ∈ P ↔ (∃ i : Fin 3, t = r i) ∨ (∃ i : Fin 3, t = f i) := ctx.P_mem_iff
  have hW_iff : ∀ w : Fin N, w ∈ W ↔ ∃ i : Fin 3, w ∈ A i := ctx.W_iff
  have hA_sub_W : ∀ i : Fin 3, A i ⊆ W := ctx.A_sub_W
  have hTri : ∀ (i : Fin 3) {a : Fin N}, a ∈ A i → IsDirTriangle H (r i) (f i) a := fun i _ ha' => ctx.Tri i ha'
  have hfw_iff : ∀ {w : Fin N}, w ∈ W → ∀ i : Fin 3, H.adj (f i) w ↔ w ∈ A i := fun hw => ctx.fw_iff hw
  have hrw_no : ∀ {w : Fin N}, w ∈ W → ∀ i : Fin 3, ¬ H.adj (r i) w := fun hw => ctx.rw_no hw
  have hA_no_triple : ∀ w : Fin N, w ∈ A 0 → w ∈ A 1 → w ∉ A 2 := ctx.A_no_triple
  have hW_deg_range : ∀ w ∈ W, 2 ≤ (W.filter fun u => H.adj w u).card ∧ (W.filter fun u => H.adj w u).card ≤ 3 :=
    fun _ hw => ctx.W_deg_range hw
  have hdeg2_spec : ∀ {i : Fin 3} {w : Fin N}, w ∈ A i → (W.filter fun u => H.adj w u).card = 2 →
      (∀ t ∈ P, t ≠ f i → H.adj w t) ∧ ∀ i' : Fin 3, i' ≠ i → w ∉ A i' := fun hw h2 => ctx.deg2_spec hw h2
  have hW_transversal_acyc : ∀ (a : Fin 3 → Fin N), (∀ i : Fin 3, a i ∈ A i) →
      Function.Injective a → AcyclicOn H (W \ {a 0, a 1, a 2}) := ctx.W_transversal_acyc
  have hT7_cap : ∀ {i₁ i₂ i₃ : Fin 3}, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      (A i₁ ∩ A i₂).card + (D i₁).card + (D i₂).card ≤ 3 := fun h1 h2 h3 => ctx.T7_cap h1 h2 h3
  have ho_pos : ∀ {i₁ i₂ : Fin 3}, i₁ ≠ i₂ → 1 ≤ (A i₁ ∩ A i₂).card := by
    intro i₁ i₂ hne
    by_contra h0
    have hdisj : Disjoint (A i₁) (A i₂) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    obtain ⟨c₁, hc₁, hc₁A⟩ := hC.occSet_has_cycle hCE (ha i₁)
    obtain ⟨c₂, hc₂, hc₂A⟩ := hC.occSet_has_cycle hCE (ha i₂)
    refine hnu2 ?_
    have hlift : ∀ (c : List (Fin N)), IsDirCycle H c → (∀ v ∈ c, v ∈ W) →
        ∃ c' : List {v : Fin N // v ∈ W}, IsDirCycle (H.induce W) c' ∧ c'.map Subtype.val = c := by
      intro c hc hcW
      refine ⟨c.attach.map fun x => ⟨x.1, hcW x.1 x.2⟩, ?_, ?_⟩
      · rcases hc with ⟨hne_c, hnd, hw, hadj⟩
        have hne' : (c.attach.map fun x => (⟨x.1, hcW x.1 x.2⟩ : {v : Fin N // v ∈ W})) ≠ [] := by
          intro h; exact hne_c (by simpa using congrArg List.length h)
        have hnd' : (c.attach.map fun x => (⟨x.1, hcW x.1 x.2⟩ : {v : Fin N // v ∈ W})).Nodup := by
          refine List.Nodup.map (fun a b hab => Subtype.ext (congrArg (Subtype.val : {v : Fin N // v ∈ W} → Fin N) hab)) ?_
          exact List.nodup_attach.mpr hnd
        have hmap_eq : (c.attach.map fun x => (⟨x.1, hcW x.1 x.2⟩ : {v : Fin N // v ∈ W})).map Subtype.val = c := by
          simp [List.map_map]
        have hw' : IsDirWalk (H.induce W) (c.attach.map fun x => (⟨x.1, hcW x.1 x.2⟩ : {v : Fin N // v ∈ W})) := by
          have hgen : ∀ (l : List {v : Fin N // v ∈ W}), IsDirWalk H (l.map Subtype.val) →
              IsDirWalk (H.induce W) l := by
            intro l; induction l with
            | nil => intro _; trivial
            | cons a r ih =>
              cases r with
              | nil => intro _; trivial
              | cons b r' => intro h; exact ⟨h.1, ih h.2⟩
          exact hgen _ (hmap_eq.symm ▸ hw)
        refine ⟨hne', hnd', hw', ?_⟩
        have hhd : ((c.attach.map fun x => (⟨x.1, hcW x.1 x.2⟩ : {v : Fin N // v ∈ W})).head hne').1 = c.head hne_c := by
          have h := List.head_map (f := Subtype.val)
            (l := c.attach.map fun x => (⟨x.1, hcW x.1 x.2⟩ : {v : Fin N // v ∈ W})) (by rwa [hmap_eq])
          simp only [hmap_eq] at h; exact h.symm
        have hlt : ((c.attach.map fun x => (⟨x.1, hcW x.1 x.2⟩ : {v : Fin N // v ∈ W})).getLast hne').1 = c.getLast hne_c := by
          have h := List.getLast_map (f := Subtype.val)
            (l := c.attach.map fun x => (⟨x.1, hcW x.1 x.2⟩ : {v : Fin N // v ∈ W})) (by rwa [hmap_eq])
          simp only [hmap_eq] at h; exact h.symm
        show H.adj _ _
        rw [hlt, hhd]; exact hadj
      · simp [List.map_map]
    obtain ⟨c₁', hc₁', hmap₁⟩ := hlift c₁ hc₁ (fun v hv => hA_sub_W i₁ (hc₁A v hv))
    obtain ⟨c₂', hc₂', hmap₂⟩ := hlift c₂ hc₂ (fun v hv => hA_sub_W i₂ (hc₂A v hv))
    refine ⟨![c₁', c₂'], fun k => by fin_cases k; exact hc₁'; exact hc₂', fun a b hab v hv1 hv2 => ?_⟩
    fin_cases a <;> fin_cases b <;> simp at hab hv1 hv2
    · exact Finset.disjoint_left.mp hdisj
        (hc₁A v.1 (hmap₁ ▸ List.mem_map_of_mem hv1))
        (hc₂A v.1 (hmap₂ ▸ List.mem_map_of_mem hv2))
    · exact Finset.disjoint_left.mp hdisj
        (hc₁A v.1 (hmap₁ ▸ List.mem_map_of_mem hv2))
        (hc₂A v.1 (hmap₂ ▸ List.mem_map_of_mem hv1))
  -- Two-exception BT `k = 2` on `H.induce W` gives `3 ≤ (D 0).card + (D 1).card + (D 2).card`.
  have hD_sum3 : 3 ≤ (D 0).card + (D 1).card + (D 2).card := by
    have hExc_gt2 : 2 < (Finset.univ.filter fun w : {v : Fin N // v ∈ W} =>
        outDeg (H.induce W) w < 3).card := by
      by_contra hle2
      have : Nonempty {v : Fin N // v ∈ W} := by
        obtain ⟨w, hw⟩ := hC.changeVerts_nonempty; exact ⟨⟨w, hw⟩⟩
      have hle_eq2 : (Finset.univ.filter fun v : {v : Fin N // v ∈ W} =>
          outDeg (H.induce W) v = 2).card ≤
          (Finset.univ.filter fun w : {v : Fin N // v ∈ W} =>
            outDeg (H.induce W) w < 3).card :=
        Finset.card_le_card fun v hv => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hv).2; omega⟩
      refine hnu2 (hasDisjointDirCycles_two_of_minOutDeg_two_at_most_two_exceptions
        (D := H.induce W)
        (fun w => by
          rw [outDeg_induce_eq_filter_card]
          exact (hW_deg_range w.1 w.2).1)
        (by omega))
    have hsub : (Finset.univ.filter fun w : {v : Fin N // v ∈ W} => outDeg (H.induce W) w < 3).image Subtype.val ⊆
        D 0 ∪ D 1 ∪ D 2 := by
      intro w hw
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
      have hlt3 := (Finset.mem_filter.mp hw').2
      rw [outDeg_induce_eq_filter_card] at hlt3
      have hdeg2 : (W.filter fun u => H.adj w'.1 u).card = 2 := by
        have := hW_deg_range w'.1 w'.2; omega
      obtain ⟨i, hi⟩ := (hW_iff w'.1).mp w'.2
      have hmemD : w'.1 ∈ D i := Finset.mem_filter.mpr ⟨hi, hdeg2⟩
      fin_cases i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hmemD)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hmemD)
      · exact Finset.mem_union_right _ hmemD
    have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
    omega
  -- Unique collapse: `o_{01} = o_{02} = o_{12} = 1` and `d_0 = d_1 = d_2 = 1`!
  have h01 := hT7_cap (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  have h02 := hT7_cap (i₁ := 0) (i₂ := 2) (i₃ := 1) (by decide) (by decide) (by decide)
  have h12 := hT7_cap (i₁ := 1) (i₂ := 2) (i₃ := 0) (by decide) (by decide) (by decide)
  have ho01 := ho_pos (i₁ := 0) (i₂ := 1) (by decide)
  have ho02 := ho_pos (i₁ := 0) (i₂ := 2) (by decide)
  have ho12 := ho_pos (i₁ := 1) (i₂ := 2) (by decide)
  have hd0 : (D 0).card = 1 := by omega
  have hd1 : (D 1).card = 1 := by omega
  have hd2 : (D 2).card = 1 := by omega
  have hd_one : ∀ i : Fin 3, (D i).card = 1 := fun i => by
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
  -- Extract unique degree-2 vertices `v i ∈ D i` (`i : Fin 3`).
  have hex_v : ∀ i : Fin 3, ∃ v : Fin N, v ∈ D i := fun i => Finset.card_pos.mp (by rw [hd_one i]; omega)
  choose v hvD using hex_v
  have hvA : ∀ i : Fin 3, v i ∈ A i := fun i => (Finset.mem_filter.mp (hvD i)).1
  have hv_deg2 : ∀ i : Fin 3, (W.filter fun u => H.adj (v i) u).card = 2 := fun i =>
    (Finset.mem_filter.mp (hvD i)).2
  have hv_priv : ∀ {i m : Fin 3}, m ≠ i → v i ∉ A m := fun {i m} hne =>
    (hdeg2_spec (hvA i) (hv_deg2 i)).2 m hne
  have hv_inj : Function.Injective v := fun i₁ i₂ heq => by
    by_contra hne; exact hv_priv (Ne.symm hne) (heq ▸ hvA i₂)
  -- 1. `S ⊬ v 0`.
  have hv0_noS : ∀ u ∈ S, ¬ H.adj u (v 0) := by
    intro u huS huv
    obtain ⟨_, _, _, _, _, _, _, Cu, hCu_ind, _, hCu_sub⟩ :=
      hC.earliest_arc_S_to_W hCE (hA_sub_W 0 (hvA 0)) ⟨u, huS, huv⟩
    have hCu_Sf0 : ∀ t ∈ Cu, t ∈ S ∨ t = f 0 := fun t ht => by
      rcases Finset.mem_union.mp (hCu_sub t ht) with htS | htP
      · exact Or.inl htS
      · right
        obtain ⟨htP', htno⟩ := Finset.mem_sdiff.mp htP
        by_contra hne
        exact htno (mem_outNeighbors_iff.mpr ((hdeg2_spec (hvA 0) (hv_deg2 0)).1 t htP' hne))
    obtain ⟨c0, hc0, hc0A⟩ := hC.occSet_has_cycle hCE (ha 0)
    refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
      hCu_ind.1 hc0 (hTri 1 (hvA 1)).isDirCycle (hTri 2 (hvA 2)).isDirCycle
      ?_ ?_ ?_ ?_ ?_ ?_)
    · intro t h1 h2
      have htW : t ∈ W := hA_sub_W 0 (hc0A t h2)
      rcases hCu_Sf0 t h1 with htS | rfl
      · exact (Finset.mem_sdiff.mp htS).2 (Finset.mem_union_right _ htW)
      · exact hP_notW _ (hP_mem_f 0) htW
    · intro t h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases hCu_Sf0 t h1 with htS | rfl
      · rcases h2 with rfl | rfl | rfl
        · exact (Finset.mem_sdiff.mp htS).2 (Finset.mem_union_left _ (hP_mem_r 1))
        · exact (Finset.mem_sdiff.mp htS).2 (Finset.mem_union_left _ (hP_mem_f 1))
        · exact (Finset.mem_sdiff.mp htS).2 (Finset.mem_union_right _ (hA_sub_W 1 (hvA 1)))
      · rcases h2 with h | h | h
        · exact hP_distinct (by simp) h
        · exact hP_distinct (by simp) h
        · exact hP_notW _ (hP_mem_f 0) (h ▸ hA_sub_W 1 (hvA 1))
    · intro t h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases hCu_Sf0 t h1 with htS | rfl
      · rcases h2 with rfl | rfl | rfl
        · exact (Finset.mem_sdiff.mp htS).2 (Finset.mem_union_left _ (hP_mem_r 2))
        · exact (Finset.mem_sdiff.mp htS).2 (Finset.mem_union_left _ (hP_mem_f 2))
        · exact (Finset.mem_sdiff.mp htS).2 (Finset.mem_union_right _ (hA_sub_W 2 (hvA 2)))
      · rcases h2 with h | h | h
        · exact hP_distinct (by simp) h
        · exact hP_distinct (by simp) h
        · exact hP_notW _ (hP_mem_f 0) (h ▸ hA_sub_W 2 (hvA 2))
    · intro t h1 h2
      have ht0 : t ∈ A 0 := hc0A t h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl
      · exact hP_notW _ (hP_mem_r 1) (hA_sub_W 0 ht0)
      · exact hP_notW _ (hP_mem_f 1) (hA_sub_W 0 ht0)
      · exact hv_priv (i := 1) (m := 0) (by decide) ht0
    · intro t h1 h2
      have ht0 : t ∈ A 0 := hc0A t h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl
      · exact hP_notW _ (hP_mem_r 2) (hA_sub_W 0 ht0)
      · exact hP_notW _ (hP_mem_f 2) (hA_sub_W 0 ht0)
      · exact hv_priv (i := 2) (m := 0) (by decide) ht0
    · intro t h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
      · exact hP_distinct (by simp) h
      · exact hP_distinct (by simp) h
      · exact hP_notW _ (hP_mem_r 1) (h ▸ hA_sub_W 2 (hvA 2))
      · exact hP_distinct (by simp) h
      · exact hP_distinct (by simp) h
      · exact hP_notW _ (hP_mem_f 1) (h ▸ hA_sub_W 2 (hvA 2))
      · exact hP_notW _ (hP_mem_r 2) (h.symm ▸ hA_sub_W 1 (hvA 1))
      · exact hP_notW _ (hP_mem_f 2) (h.symm ▸ hA_sub_W 1 (hvA 1))
      · exact (by decide : (1 : Fin 3) ≠ 2) (hv_inj h)
  -- 2. Universal predecessors `U₀ = univPreds H {r 0, f 0, v 0}` (`|U₀| ≥ 5`):
  --    `|(U₀ ∩ (A 1 \ (A 0 ∪ A 2)))| ≥ 2` and `|(U₀ ∩ (A 2 \ (A 0 ∪ A 1)))| ≥ 2`.
  let U₀ := univPreds H {r 0, f 0, v 0}
  have hU₀_5 : 5 ≤ U₀.card := minCEK4_univPreds_triangle_ge_five hCE (hTri 0 (hvA 0))
  have hU₀_sub : U₀ ⊆ (A 1 \ A 0) ∪ (A 2 \ A 0) := by
    intro z hz
    have hzf : H.adj z (f 0) := (mem_univPreds_iff.mp hz) (f 0) (by simp)
    have hzv : H.adj z (v 0) := (mem_univPreds_iff.mp hz) (v 0) (by simp)
    have hzW : z ∈ W := by
      by_contra hznW
      by_cases hzP : z ∈ P
      · rcases (hP_mem_iff z).mp hzP with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact hrw_no (hA_sub_W 0 (hvA 0)) m hzv
        · have hm0 : m = 0 := by
            by_contra hne
            exact hv_priv (i := 0) (m := m) hne ((hfw_iff (hA_sub_W 0 (hvA 0)) m).mp hzv)
          subst hm0; exact H.loopless _ hzf
      · exact hv0_noS z (mem_outsideVerts_of_not_mem hzP hznW) hzv
    have hz_n0 : z ∉ A 0 := fun hz0 => hCE.oriented _ _ (hTri 0 hz0).2.2.2.2.1 hzf
    obtain ⟨m, hm⟩ := (hW_iff z).mp hzW
    fin_cases m
    · exact (hz_n0 hm).elim
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hm, hz_n0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hm, hz_n0⟩)
  have hU₀_cap : ∀ (m : Fin 3), m ≠ 0 → (U₀ ∩ A m).card ≤ 3 := by
    intro m hm0
    by_contra hgt
    let V4 : Finset (Fin N) := {r 0, f 0, r m, v 0}
    have hV4 : 4 ≤ V4.card := by
      dsimp only [V4]
      rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hP_distinct (fun he => (fin3_add_one_ne (ctx.j 0)).symm (Prod.mk.inj he).2),
                   hP_distinct (fun he => hm0.symm (Prod.mk.inj he).1),
                   fun h => hP_notW _ (hP_mem_r 0) (h ▸ hA_sub_W 0 (hvA 0))⟩),
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hP_distinct (fun he => hm0.symm (Prod.mk.inj he).1),
                   fun h => hP_notW _ (hP_mem_f 0) (h ▸ hA_sub_W 0 (hvA 0))⟩),
          Finset.card_pair (fun (h : r m = v 0) => hP_notW _ (hP_mem_r m) (h ▸ hA_sub_W 0 (hvA 0)))]
    refine minCEK4_no_K44_on_Y hCE (U := U₀ ∩ A m) (V := V4)
      (fun z hz => hC.changeVerts_onTriangle (hA_sub_W m (Finset.mem_inter.mp hz).2))
      (by omega) hV4 fun z hz t ht => ?_
    obtain ⟨hzU, hzA⟩ := Finset.mem_inter.mp hz
    simp only [V4, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (mem_univPreds_iff.mp hzU) (r 0) (by simp)
    · exact (mem_univPreds_iff.mp hzU) (f 0) (by simp)
    · exact (hTri m hzA).2.2.2.2.2
    · exact (mem_univPreds_iff.mp hzU) (v 0) (by simp)
  -- 3. Chordlessness of `A 0, A 1, A 2`.
  have hA_chordless : ∀ i : Fin 3, ∃ K : List (Fin N), IsInducedDirCycle H K ∧ K.toFinset = A i := by
    intro i
    obtain ⟨ci, hci, hciA⟩ := hC.occSet_has_cycle hCE (ha i)
    obtain ⟨K, hK_ind, hK_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hci
    refine ⟨K, hK_ind, Finset.Subset.antisymm (fun x hx => hciA x (hK_sub x (List.mem_toFinset.mp hx))) ?_⟩
    intro a ha_mem
    by_contra ha_notK
    let tr : Fin 3 → Fin N := fun m => if m = i then a else v m
    have htr_mem : ∀ m : Fin 3, tr m ∈ A m := fun m => by
      dsimp only [tr]; split_ifs with hm; · exact hm ▸ ha_mem
      · exact hvA m
    have htr_inj : Function.Injective tr := fun m₁ m₂ heq => by
      by_contra hne
      dsimp only [tr] at heq
      split_ifs at heq with h1 h2 h2
      · exact hne (h1.trans h2.symm)
      · exact hv_priv (i := m₂) (m := i) (fun h => h2 h.symm) (heq ▸ ha_mem)
      · exact hv_priv (i := m₁) (m := i) (fun h => h1 h.symm) (heq.symm ▸ ha_mem)
      · exact hne (hv_inj heq)
    refine acyclicOn_iff_no_dirCycle_in.mp (hW_transversal_acyc tr htr_mem htr_inj)
      K hK_ind.1 fun x hx => Finset.mem_sdiff.mpr ⟨hA_sub_W i (hciA x (hK_sub x hx)), ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    have hnot_tr : ∀ m : Fin 3, x ≠ tr m := fun m h => by
      dsimp only [tr] at h; split_ifs at h with hm
      · exact ha_notK (List.mem_toFinset.mpr (h ▸ hx))
      · exact hv_priv (i := m) (m := i) (fun h' => hm h'.symm) (h ▸ hciA x (hK_sub x hx))
    exact ⟨hnot_tr 0, hnot_tr 1, hnot_tr 2⟩
  -- 4. Killer cycle: `v 0` sends an arc to some `u ∈ (A 1 \ A 0) ∪ (A 2 \ A 0)`.
  obtain ⟨K₀, hK₀_ind, hK₀_eq⟩ := hA_chordless 0
  have hex_u : ∃ u ∈ W \ A 0, H.adj (v 0) u := by
    obtain ⟨iv0, hiv0, hv0_get⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hK₀_eq.symm ▸ hvA 0))
    have h0_le1 : ((A 0).filter fun u => H.adj (v 0) u).card ≤ 1 := by
      have hpos0 : 0 < K₀.length := by omega
      have hsub : ((A 0).filter fun u => H.adj (v 0) u) ⊆ {K₀[(iv0 + 1) % K₀.length]'(Nat.mod_lt _ hpos0)} := by
        intro u hu
        obtain ⟨hu0, hv0u⟩ := Finset.mem_filter.mp hu
        obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hK₀_eq.symm ▸ hu0))
        have heq := hK₀_ind.2 iv0 iu hiv0 hiu (hv0_get.symm ▸ hv0u)
        simp only [Finset.mem_singleton]; congr 1
      exact (Finset.card_le_card hsub).trans (by simp)
    have hsubW : (W.filter fun u => H.adj (v 0) u) ⊆
        ((A 0).filter fun u => H.adj (v 0) u) ∪ ((W \ A 0).filter fun u => H.adj (v 0) u) := by
      intro u hu; obtain ⟨huW, hvu⟩ := Finset.mem_filter.mp hu
      by_cases hu0 : u ∈ A 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu0, hvu⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huW, hu0⟩, hvu⟩)
    have hle := (Finset.card_le_card hsubW).trans (Finset.card_union_le _ _)
    have hdeg2 := hv_deg2 0
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < ((W \ A 0).filter fun u => H.adj (v 0) u).card by omega)
    exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  obtain ⟨u, hu_sd, hv0u⟩ := hex_u
  obtain ⟨huW, hu_n0⟩ := Finset.mem_sdiff.mp hu_sd
  -- Symmetric killer given `u ∈ A i₂ \ A 0`, `{i₂, i₃} = {1, 2}`.
  have hkiller : ∀ (i₂ i₃ : Fin 3), i₂ ≠ 0 → i₃ ≠ 0 → i₂ ≠ i₃ → u ∈ A i₂ → False := by
    intro i₂ i₃ hi20 hi30 hi23 hu2
    have hU2_priv : 2 ≤ (U₀ ∩ (A i₂ \ (A 0 ∪ A i₃))).card := by
      have hsub : U₀ ⊆ (U₀ ∩ (A i₂ \ (A 0 ∪ A i₃))) ∪ (U₀ ∩ A i₃) := fun z hz => by
        by_cases hz3 : z ∈ A i₃
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hz3⟩)
        · rcases Finset.mem_union.mp (hU₀_sub hz) with h1 | h2
          · obtain ⟨hz1, hz_n0⟩ := Finset.mem_sdiff.mp h1
            have h12 : (1 : Fin 3) = i₂ := by
              by_contra hne
              have h13 : (1 : Fin 3) = i₃ := fin3_third_eq hi20.symm hi30.symm hi23 (by decide) hne
              exact hz3 (h13 ▸ hz1)
            exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, Finset.mem_sdiff.mpr ⟨h12 ▸ hz1, by simp [hz_n0, hz3]⟩⟩)
          · obtain ⟨hz2, hz_n0⟩ := Finset.mem_sdiff.mp h2
            have h22 : (2 : Fin 3) = i₂ := by
              by_contra hne
              have h23 : (2 : Fin 3) = i₃ := fin3_third_eq hi20.symm hi30.symm hi23 (by decide) hne
              exact hz3 (h23 ▸ hz2)
            exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, Finset.mem_sdiff.mpr ⟨h22 ▸ hz2, by simp [hz_n0, hz3]⟩⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcap3 := hU₀_cap i₃ hi30
      omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp
      (show 1 < (U₀ ∩ (A i₂ \ (A 0 ∪ A i₃))).card by omega)
    obtain ⟨hw₁U, hw₁sd⟩ := Finset.mem_inter.mp hw₁
    obtain ⟨hw₂U, hw₂sd⟩ := Finset.mem_inter.mp hw₂
    obtain ⟨hw₁_2, hw₁_n03⟩ := Finset.mem_sdiff.mp hw₁sd
    obtain ⟨hw₂_2, hw₂_n03⟩ := Finset.mem_sdiff.mp hw₂sd
    obtain ⟨K₂, hK₂_ind, hK₂_eq⟩ := hA_chordless i₂
    have hL2_3 : 3 ≤ K₂.length := oriented_dicycle_length_ge_three hCE.oriented hK₂_ind.1
    have hpos2 : 0 < K₂.length := by omega
    obtain ⟨iu, hiu, hu_get⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hK₂_eq.symm ▸ hu2))
    obtain ⟨i1, hi1, hw1_get⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hK₂_eq.symm ▸ hw₁_2))
    obtain ⟨i2, hi2, hw2_get⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hK₂_eq.symm ▸ hw₂_2))
    have hi12 : i1 ≠ i2 := fun h => hw12 (hw1_get.symm.trans (by subst h; exact hw2_get))
    have hiu1 : iu ≠ i1 := fun h =>
      hCE.oriented _ _ hv0u (hu_get.symm ▸ h ▸ hw1_get ▸ (mem_univPreds_iff.mp hw₁U) (v 0) (by simp))
    have hiu2 : iu ≠ i2 := fun h =>
      hCE.oriented _ _ hv0u (hu_get.symm ▸ h ▸ hw2_get ▸ (mem_univPreds_iff.mp hw₂U) (v 0) (by simp))
    -- Compare cyclic distances from `iu` along `K₂`; take the closer one (`w_near`) and omit the farther (`w_far`).
    let d1 := (i1 + K₂.length - iu) % K₂.length
    let d2 := (i2 + K₂.length - iu) % K₂.length
    have hd12_ne : d1 ≠ d2 := fun heq =>
      hi12 ((mod_add_sub_cancel hiu hi1).symm.trans (by rw [show (i1 + K₂.length - iu) % K₂.length = d2 from heq]; exact mod_add_sub_cancel hiu hi2))
    have hclose : ∀ (in_ if_ : ℕ) (hin : in_ < K₂.length) (hif : if_ < K₂.length)
        (wn wf : Fin N), K₂[in_]'hin = wn → K₂[if_]'hif = wf →
        H.adj wn (v 0) → wf ∈ A i₂ \ (A 0 ∪ A i₃) →
        (in_ + K₂.length - iu) % K₂.length < (if_ + K₂.length - iu) % K₂.length → False := by
      intro in_ if_ hin hif wn wf hwn_g hwf_g hwnv0 hwf_sd hdist_lt
      obtain ⟨hp_seg, _, hmem_seg, hsub_seg, _⟩ := cycleSegIdx_spec hK₂_ind.1 hiu hin
      let seg := cycleSegIdx K₂ hpos2 iu ((in_ + K₂.length - iu) % K₂.length)
      have hv0_not_seg : v 0 ∉ seg := fun hv =>
        hv_priv (i := 0) (m := i₂) hi20 (hK₂_eq ▸ List.mem_toFinset.mpr (hsub_seg _ hv))
      have hwf_not_seg : wf ∉ seg := fun hmem => by
        obtain ⟨t, ht, hteq⟩ := (hmem_seg wf).mp hmem
        have hfin := List.nodup_iff_injective_getElem.mp hK₂_ind.1.choose_spec.1
          (a₁ := ⟨(iu + t) % K₂.length, Nat.mod_lt _ hpos2⟩) (a₂ := ⟨if_, hif⟩) (hteq.trans hwf_g.symm)
        have hmod : (iu + t) % K₂.length = if_ := congrArg Fin.val hfin
        have ht_lt : t < K₂.length := lt_of_le_of_lt ht (Nat.mod_lt _ hpos2)
        have heq := mod_sub_eq_of_add_mod hiu ht_lt hmod
        omega
      have hp_v0 : IsDirPath H (v 0) (v 0) [v 0] := ⟨List.cons_ne_nil _ _, List.nodup_singleton _, trivial, rfl, rfl⟩
      have hCstar : IsDirCycle H ([v 0] ++ seg) :=
        isDirCycle_append_paths hp_v0 hp_seg (hu_get.symm ▸ hv0u) (hwn_g.symm ▸ hwnv0)
          (fun t ht => by simp only [List.mem_singleton] at ht; exact ht ▸ hv0_not_seg)
      -- Transversal `(x03, wf, v i₃)` completely avoids `C* = [v 0] ++ seg`!
      obtain ⟨x03, hx03⟩ := Finset.card_pos.mp (ho_pos hi30.symm)
      obtain ⟨hx03_0, hx03_3⟩ := Finset.mem_inter.mp hx03
      obtain ⟨hwf_2, hwf_n03⟩ := Finset.mem_sdiff.mp hwf_sd
      have hx03_n2 : x03 ∉ A i₂ := fun hx2 => by
        have hall : ∀ m : Fin 3, x03 ∈ A m := fun m => by
          by_cases h0 : m = 0; · exact h0 ▸ hx03_0
          · by_cases h2 : m = i₂; · exact h2 ▸ hx2
            · exact (fin3_third_eq hi20.symm hi30.symm hi23 h0 h2) ▸ hx03_3
        exact hA_no_triple x03 (hall 0) (hall 1) (hall 2)
      have hwf_n0 : wf ∉ A 0 := fun h => hwf_n03 (Finset.mem_union_left _ h)
      have hwf_n3 : wf ∉ A i₃ := fun h => hwf_n03 (Finset.mem_union_right _ h)
      let tr : Fin 3 → Fin N := fun m => if m = 0 then x03 else if m = i₂ then wf else v i₃
      have htr_mem : ∀ m : Fin 3, tr m ∈ A m := fun m => by
        dsimp only [tr]; split_ifs with hm0 hm2
        · exact hm0 ▸ hx03_0
        · exact hm2 ▸ hwf_2
        · exact (fin3_third_eq hi20.symm hi30.symm hi23 hm0 hm2) ▸ hvA i₃
      have htr_inj : Function.Injective tr := fun m₁ m₂ heq => by
        by_contra hne
        have hne_val : tr m₁ ≠ tr m₂ := by
          dsimp only [tr]
          by_cases h10 : m₁ = 0 <;> by_cases h20 : m₂ = 0
          · exact (hne (h10.trans h20.symm)).elim
          · simp only [h10, h20, ↓reduceIte]; split_ifs
            · exact fun h => hwf_n0 (h ▸ hx03_0)
            · exact fun h => hv_priv (i := i₃) (m := 0) hi30.symm (h ▸ hx03_0)
          · simp only [h10, h20, ↓reduceIte]; split_ifs
            · exact fun h => hwf_n0 (h.symm ▸ hx03_0)
            · exact fun h => hv_priv (i := i₃) (m := 0) hi30.symm (h.symm ▸ hx03_0)
          · simp only [h10, h20, ↓reduceIte]
            by_cases h12' : m₁ = i₂ <;> by_cases h22' : m₂ = i₂
            · exact (hne (h12'.trans h22'.symm)).elim
            · simp only [h12', h22', ↓reduceIte]; exact fun h => hwf_n3 (h ▸ hvA i₃)
            · simp only [h12', h22', ↓reduceIte]; exact fun h => hwf_n3 (h.symm ▸ hvA i₃)
            · exact (hne ((fin3_third_eq hi20.symm hi30.symm hi23 h10 h12').trans
                (fin3_third_eq hi20.symm hi30.symm hi23 h20 h22').symm)).elim
        exact hne_val heq
      refine acyclicOn_iff_no_dirCycle_in.mp (hW_transversal_acyc tr htr_mem htr_inj)
        ([v 0] ++ seg) hCstar fun t ht => Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rcases List.mem_append.mp ht with ht1 | ht2
        · simp only [List.mem_singleton] at ht1; exact ht1 ▸ hA_sub_W 0 (hvA 0)
        · exact hA_sub_W i₂ (hK₂_eq ▸ List.mem_toFinset.mpr (hsub_seg t ht2))
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        have hnot_tr : ∀ m : Fin 3, t ≠ tr m := fun m h => by
          dsimp only [tr] at h; split_ifs at h
          · rcases List.mem_append.mp ht with ht1 | ht2
            · simp only [List.mem_singleton] at ht1; exact hv_priv (i := 0) (m := i₃) hi30 (ht1 ▸ h ▸ hx03_3)
            · exact hx03_n2 (h ▸ hK₂_eq ▸ List.mem_toFinset.mpr (hsub_seg t ht2))
          · rcases List.mem_append.mp ht with ht1 | ht2
            · simp only [List.mem_singleton] at ht1; exact hwf_n0 (h.symm ▸ ht1 ▸ hvA 0)
            · exact hwf_not_seg (h ▸ ht2)
          · rcases List.mem_append.mp ht with ht1 | ht2
            · simp only [List.mem_singleton] at ht1; exact hi30.symm (hv_inj (ht1.symm.trans h))
            · exact hv_priv (i := i₃) (m := i₂) hi23 (h ▸ hK₂_eq ▸ List.mem_toFinset.mpr (hsub_seg t ht2))
        exact ⟨hnot_tr 0, hnot_tr 1, hnot_tr 2⟩
    by_cases hlt : d1 < d2
    · exact hclose i1 i2 hi1 hi2 w₁ w₂ hw1_get hw2_get ((mem_univPreds_iff.mp hw₁U) (v 0) (by simp)) hw₂sd hlt
    · exact hclose i2 i1 hi2 hi1 w₂ w₁ hw2_get hw1_get ((mem_univPreds_iff.mp hw₂U) (v 0) (by simp)) hw₁sd (by omega)
  obtain ⟨m, hm⟩ := (hW_iff u).mp huW
  fin_cases m
  · exact hu_n0 hm
  · exact hkiller 1 2 (by decide) (by decide) (by decide) hm
  · exact hkiller 2 1 (by decide) (by decide) (by decide) hm

end P222

/-- **Round 7 Theorem 1 (Profile `(2, 2, 2)`):**
No nontrivial terminal `(3, 2, 2)` exchange SCC has fixed-position profile `(2, 2, 2)`. -/
theorem no_terminal_scc_profile_222 {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    (j : Fin 3 → Fin 3)
    (hr : ∀ i : Fin 3, (i, j i) ∈ fixedPos C)
    (hf : ∀ i : Fin 3, (i, j i + 1) ∈ fixedPos C)
    (ha : ∀ i : Fin 3, (i, j i + 2) ∈ changePos C) : False := by
  obtain ⟨s₀, hs₀⟩ := hC.nonempty
  let ctx : P222 H C := ⟨hCE, hC, j, hr, hf, ha, s₀, hs₀⟩
  by_cases hnu2 : HasKDisjointDirCycles (H.induce (changeVerts C)) 2
  · exact ctx.nu_two hnu2
  · exact ctx.nu_one hnu2

/-- Bundled data for a terminal `(3, 2, 2)` exchange SCC with fixed-position profile `(2, 2, 1)`. -/
private structure P221 {N : ℕ} (H : Digraph (Fin N)) (C : Finset (LabTriTriple N)) where
  hCE : MinCEK4 N H
  hC : IsTerminalExchangeSCC H C
  i₀ : Fin 3
  i₁ : Fin 3
  i₂ : Fin 3
  j₀ : Fin 3
  j₁ : Fin 3
  j₂ : Fin 3
  h01 : i₀ ≠ i₁
  h02 : i₀ ≠ i₂
  h12 : i₁ ≠ i₂
  hr₀ : (i₀, j₀) ∈ fixedPos C
  hf₀ : (i₀, j₀ + 1) ∈ fixedPos C
  ha₀ : (i₀, j₀ + 2) ∈ changePos C
  hr₁ : (i₁, j₁) ∈ fixedPos C
  hf₁ : (i₁, j₁ + 1) ∈ fixedPos C
  ha₁ : (i₁, j₁ + 2) ∈ changePos C
  hf₂ : (i₂, j₂) ∈ fixedPos C
  ha₂ : (i₂, j₂ + 1) ∈ changePos C
  hb₂ : (i₂, j₂ + 2) ∈ changePos C
  s₀ : LabTriTriple N
  hs₀ : s₀ ∈ C

namespace P221

variable {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}

private def swap01 (ctx : P221 H C) : P221 H C where
  hCE := ctx.hCE
  hC := ctx.hC
  i₀ := ctx.i₁
  i₁ := ctx.i₀
  i₂ := ctx.i₂
  j₀ := ctx.j₁
  j₁ := ctx.j₀
  j₂ := ctx.j₂
  h01 := ctx.h01.symm
  h02 := ctx.h12
  h12 := ctx.h02
  hr₀ := ctx.hr₁
  hf₀ := ctx.hf₁
  ha₀ := ctx.ha₁
  hr₁ := ctx.hr₀
  hf₁ := ctx.hf₀
  ha₁ := ctx.ha₀
  hf₂ := ctx.hf₂
  ha₂ := ctx.ha₂
  hb₂ := ctx.hb₂
  s₀ := ctx.s₀
  hs₀ := ctx.hs₀

private abbrev r₀ (ctx : P221 H C) : Fin N := ctx.s₀ ctx.i₀ ctx.j₀
private abbrev f₀ (ctx : P221 H C) : Fin N := ctx.s₀ ctx.i₀ (ctx.j₀ + 1)
private abbrev r₁ (ctx : P221 H C) : Fin N := ctx.s₀ ctx.i₁ ctx.j₁
private abbrev f₁ (ctx : P221 H C) : Fin N := ctx.s₀ ctx.i₁ (ctx.j₁ + 1)
private abbrev f₂ (ctx : P221 H C) : Fin N := ctx.s₀ ctx.i₂ ctx.j₂
private abbrev A₀ (ctx : P221 H C) : Finset (Fin N) := occSet C (ctx.i₀, ctx.j₀ + 2)
private abbrev A₁ (ctx : P221 H C) : Finset (Fin N) := occSet C (ctx.i₁, ctx.j₁ + 2)
private abbrev A₂ (ctx : P221 H C) : Finset (Fin N) := occSet C (ctx.i₂, ctx.j₂ + 1)
private abbrev B₂ (ctx : P221 H C) : Finset (Fin N) := occSet C (ctx.i₂, ctx.j₂ + 2)

private lemma r₀_eq (ctx : P221 H C) {s : LabTriTriple N} (hs : s ∈ C) : s ctx.i₀ ctx.j₀ = ctx.r₀ := by
  obtain ⟨y, hy⟩ := (ctx.hC.mem_fixedPos_iff (ctx.i₀, ctx.j₀)).mp ctx.hr₀
  exact (hy s hs).trans (hy ctx.s₀ ctx.hs₀).symm

private lemma f₀_eq (ctx : P221 H C) {s : LabTriTriple N} (hs : s ∈ C) : s ctx.i₀ (ctx.j₀ + 1) = ctx.f₀ := by
  obtain ⟨y, hy⟩ := (ctx.hC.mem_fixedPos_iff (ctx.i₀, ctx.j₀ + 1)).mp ctx.hf₀
  exact (hy s hs).trans (hy ctx.s₀ ctx.hs₀).symm

private lemma r₁_eq (ctx : P221 H C) {s : LabTriTriple N} (hs : s ∈ C) : s ctx.i₁ ctx.j₁ = ctx.r₁ :=
  ctx.swap01.r₀_eq hs

private lemma f₁_eq (ctx : P221 H C) {s : LabTriTriple N} (hs : s ∈ C) : s ctx.i₁ (ctx.j₁ + 1) = ctx.f₁ :=
  ctx.swap01.f₀_eq hs

private lemma f₂_eq (ctx : P221 H C) {s : LabTriTriple N} (hs : s ∈ C) : s ctx.i₂ ctx.j₂ = ctx.f₂ := by
  obtain ⟨y, hy⟩ := (ctx.hC.mem_fixedPos_iff (ctx.i₂, ctx.j₂)).mp ctx.hf₂
  exact (hy s hs).trans (hy ctx.s₀ ctx.hs₀).symm

private lemma P_distinct (ctx : P221 H C) {a₁ b₁ a₂ b₂ : Fin 3} (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    ctx.s₀ a₁ b₁ ≠ ctx.s₀ a₂ b₂ :=
  fun heq => hne ((ctx.hC.hvalid ctx.s₀ ctx.hs₀).1 heq)

private lemma P_notW (ctx : P221 H C) {x : Fin N} (hxP : x ∈ fixedVerts C) : x ∉ changeVerts C :=
  fun hxW => Finset.disjoint_left.mp ctx.hC.fixedVerts_disjoint_changeVerts hxP hxW

private lemma ch_eq (ctx : P221 H C) :
    changePos C = {(ctx.i₀, ctx.j₀ + 2), (ctx.i₁, ctx.j₁ + 2), (ctx.i₂, ctx.j₂ + 1), (ctx.i₂, ctx.j₂ + 2)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro hab
    by_cases ha0 : a = ctx.i₀
    · left; refine ⟨ha0, ?_⟩; subst ha0
      by_contra hne
      rcases fin3_eq_or_add_one_of_ne_add_two hne with rfl | rfl
      · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) ctx.hr₀ hab
      · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) ctx.hf₀ hab
    · by_cases ha1 : a = ctx.i₁
      · right; left; refine ⟨ha1, ?_⟩; subst ha1
        by_contra hne
        rcases fin3_eq_or_add_one_of_ne_add_two hne with rfl | rfl
        · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) ctx.hr₁ hab
        · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) ctx.hf₁ hab
      · have ha2 : a = ctx.i₂ := fin3_third_eq ctx.h01 ctx.h02 ctx.h12 ha0 ha1
        subst ha2
        have hbne : b ≠ ctx.j₂ := fun h =>
          Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) ctx.hf₂ (h ▸ hab)
        rcases fin3_eq_add_one_or_add_two hbne with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ctx.ha₀
    · exact ctx.ha₁
    · exact ctx.ha₂
    · exact ctx.hb₂

private lemma P5 (ctx : P221 H C) : (fixedVerts C).card = 5 := by
  have hch4 : (changePos C).card = 4 := by
    rw [ctx.ch_eq,
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
        exact ⟨fun h _ => ctx.h01 h, fun h _ => ctx.h02 h, fun h _ => ctx.h02 h⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
        exact ⟨fun h _ => ctx.h12 h, fun h _ => ctx.h12 h⟩),
      Finset.card_pair (fun h => (fin3_add_two_ne_add_one ctx.j₂).symm (Prod.mk.inj h).2)]
  have h1 := ctx.hC.fixedPos_card_add_changePos_card
  have h2 := ctx.hC.fixedVerts_card_eq_fixedPos_card
  omega

private lemma P_eq (ctx : P221 H C) : fixedVerts C = {ctx.r₀, ctx.f₀, ctx.r₁, ctx.f₁, ctx.f₂} := by
  ext x
  simp only [fixedVerts, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a, b⟩, habF, hxo⟩
    rcases IsTerminalExchangeSCC.mem_occSet_iff.mp hxo with ⟨s, hs, rfl⟩
    by_cases ha0 : a = ctx.i₀
    · subst ha0
      have hb : b ≠ ctx.j₀ + 2 := fun h =>
        Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) habF (h ▸ ctx.ha₀)
      rcases fin3_eq_or_add_one_of_ne_add_two hb with rfl | rfl
      · exact Or.inl (ctx.r₀_eq hs)
      · exact Or.inr (Or.inl (ctx.f₀_eq hs))
    · by_cases ha1 : a = ctx.i₁
      · subst ha1
        have hb : b ≠ ctx.j₁ + 2 := fun h =>
          Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) habF (h ▸ ctx.ha₁)
        rcases fin3_eq_or_add_one_of_ne_add_two hb with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl (ctx.r₁_eq hs)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (ctx.f₁_eq hs))))
      · have ha2 : a = ctx.i₂ := fin3_third_eq ctx.h01 ctx.h02 ctx.h12 ha0 ha1
        subst ha2
        have hb : b = ctx.j₂ := by
          by_contra hne
          rcases fin3_eq_add_one_or_add_two hne with rfl | rfl
          · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) habF ctx.ha₂
          · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) habF ctx.hb₂
        subst hb; exact Or.inr (Or.inr (Or.inr (Or.inr (ctx.f₂_eq hs))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨(ctx.i₀, ctx.j₀), ctx.hr₀, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨ctx.s₀, ctx.hs₀, rfl⟩⟩
    · exact ⟨(ctx.i₀, ctx.j₀ + 1), ctx.hf₀, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨ctx.s₀, ctx.hs₀, rfl⟩⟩
    · exact ⟨(ctx.i₁, ctx.j₁), ctx.hr₁, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨ctx.s₀, ctx.hs₀, rfl⟩⟩
    · exact ⟨(ctx.i₁, ctx.j₁ + 1), ctx.hf₁, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨ctx.s₀, ctx.hs₀, rfl⟩⟩
    · exact ⟨(ctx.i₂, ctx.j₂), ctx.hf₂, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨ctx.s₀, ctx.hs₀, rfl⟩⟩

private lemma W_eq (ctx : P221 H C) : changeVerts C = ctx.A₀ ∪ ctx.A₁ ∪ ctx.A₂ ∪ ctx.B₂ := by
  ext w
  simp only [changeVerts, ctx.ch_eq, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_union]
  constructor
  · rintro ⟨p, (rfl | rfl | rfl | rfl), hw⟩
    · exact Or.inl (Or.inl (Or.inl hw))
    · exact Or.inl (Or.inl (Or.inr hw))
    · exact Or.inl (Or.inr hw)
    · exact Or.inr hw
  · rintro (((h0 | h1) | h2) | hb)
    · exact ⟨(ctx.i₀, ctx.j₀ + 2), Or.inl rfl, h0⟩
    · exact ⟨(ctx.i₁, ctx.j₁ + 2), Or.inr (Or.inl rfl), h1⟩
    · exact ⟨(ctx.i₂, ctx.j₂ + 1), Or.inr (Or.inr (Or.inl rfl)), h2⟩
    · exact ⟨(ctx.i₂, ctx.j₂ + 2), Or.inr (Or.inr (Or.inr rfl)), hb⟩

private lemma A₀_sub_W (ctx : P221 H C) : ctx.A₀ ⊆ changeVerts C := fun _ h => by rw [ctx.W_eq]; simp [h]
private lemma A₁_sub_W (ctx : P221 H C) : ctx.A₁ ⊆ changeVerts C := fun _ h => by rw [ctx.W_eq]; simp [h]
private lemma A₂_sub_W (ctx : P221 H C) : ctx.A₂ ⊆ changeVerts C := fun _ h => by rw [ctx.W_eq]; simp [h]
private lemma B₂_sub_W (ctx : P221 H C) : ctx.B₂ ⊆ changeVerts C := fun _ h => by rw [ctx.W_eq]; simp [h]

private lemma Tri0 (ctx : P221 H C) {a : Fin N} (ha : a ∈ ctx.A₀) : IsDirTriangle H ctx.r₀ ctx.f₀ a := by
  rcases IsTerminalExchangeSCC.mem_occSet_iff.mp ha with ⟨s, hs, rfl⟩
  have h0 := isLabDisjTriple_tri_isDirTriangle (ctx.hC.hvalid s hs) ctx.i₀ ctx.j₀
  rwa [ctx.r₀_eq hs, ctx.f₀_eq hs] at h0

private lemma Tri1 (ctx : P221 H C) {a : Fin N} (ha : a ∈ ctx.A₁) : IsDirTriangle H ctx.r₁ ctx.f₁ a :=
  ctx.swap01.Tri0 ha

private lemma f₀_outW (ctx : P221 H C) : outNeighbors H ctx.f₀ ∩ changeVerts C = ctx.A₀ := by
  have h1 := (ctx.hC.fixed_outNbr_inter_W ctx.hCE (fun _ hs => ctx.f₀_eq hs)).2
  rw [fin3_add_one_add_one ctx.j₀] at h1; exact h1 ctx.ha₀

private lemma f₁_outW (ctx : P221 H C) : outNeighbors H ctx.f₁ ∩ changeVerts C = ctx.A₁ :=
  ctx.swap01.f₀_outW

private lemma f₂_outW (ctx : P221 H C) : outNeighbors H ctx.f₂ ∩ changeVerts C = ctx.A₂ :=
  (ctx.hC.fixed_outNbr_inter_W ctx.hCE (fun _ hs => ctx.f₂_eq hs)).2 ctx.ha₂

private lemma r₀_outW (ctx : P221 H C) : outNeighbors H ctx.r₀ ∩ changeVerts C = ∅ :=
  (ctx.hC.fixed_outNbr_inter_W ctx.hCE (fun _ hs => ctx.r₀_eq hs)).1 ctx.hf₀

private lemma r₁_outW (ctx : P221 H C) : outNeighbors H ctx.r₁ ∩ changeVerts C = ∅ :=
  ctx.swap01.r₀_outW

private lemma A₀_le7 (ctx : P221 H C) : ctx.A₀.card ≤ 7 := by
  have h1 := ctx.hC.occSet_card_le_seven_of_fixed_pred ctx.hCE (fun _ hs => ctx.f₀_eq hs)
  rw [fin3_add_one_add_one ctx.j₀] at h1; exact h1 ctx.ha₀

private lemma A₁_le7 (ctx : P221 H C) : ctx.A₁.card ≤ 7 := ctx.swap01.A₀_le7
private lemma A₂_le7 (ctx : P221 H C) : ctx.A₂.card ≤ 7 :=
  ctx.hC.occSet_card_le_seven_of_fixed_pred ctx.hCE (fun _ hs => ctx.f₂_eq hs) ctx.ha₂

private lemma A₀_ge3 (ctx : P221 H C) : 3 ≤ ctx.A₀.card := ctx.hC.occSet_card_ge_three ctx.hCE ctx.ha₀
private lemma A₁_ge3 (ctx : P221 H C) : 3 ≤ ctx.A₁.card := ctx.hC.occSet_card_ge_three ctx.hCE ctx.ha₁
private lemma A₂_ge3 (ctx : P221 H C) : 3 ≤ ctx.A₂.card := ctx.hC.occSet_card_ge_three ctx.hCE ctx.ha₂
private lemma B₂_ge3 (ctx : P221 H C) : 3 ≤ ctx.B₂.card := ctx.hC.occSet_card_ge_three ctx.hCE ctx.hb₂

private lemma f₂_to_A₂ (ctx : P221 H C) {a : Fin N} (ha : a ∈ ctx.A₂) : H.adj ctx.f₂ a := by
  rcases IsTerminalExchangeSCC.mem_occSet_iff.mp ha with ⟨s, hs, rfl⟩
  rw [← ctx.f₂_eq hs]; exact (ctx.hC.hvalid s hs).2 ctx.i₂ ctx.j₂

private lemma B₂_to_f₂ (ctx : P221 H C) {b : Fin N} (hb : b ∈ ctx.B₂) : H.adj b ctx.f₂ := by
  rcases IsTerminalExchangeSCC.mem_occSet_iff.mp hb with ⟨s, hs, rfl⟩
  rw [← ctx.f₂_eq hs]
  simpa [fin3_add_two_add_one ctx.j₂] using (ctx.hC.hvalid s hs).2 ctx.i₂ (ctx.j₂ + 2)

private lemma A₂_disj_B₂ (ctx : P221 H C) : Disjoint ctx.A₂ ctx.B₂ :=
  Finset.disjoint_left.mpr fun _ ha hb => ctx.hCE.oriented _ _ (ctx.f₂_to_A₂ ha) (ctx.B₂_to_f₂ hb)

private lemma A₂B₂_tri (ctx : P221 H C) {a b : Fin N} (ha : a ∈ ctx.A₂) (hb : b ∈ ctx.B₂) (hab : H.adj a b) :
    IsDirTriangle H ctx.f₂ a b :=
  isDirTriangle_of_adj (ctx.f₂_to_A₂ ha) hab (ctx.B₂_to_f₂ hb)

private lemma A₂_partner (ctx : P221 H C) {a : Fin N} (ha : a ∈ ctx.A₂) :
    ∃ b ∈ ctx.B₂, H.adj a b := by
  rcases IsTerminalExchangeSCC.mem_occSet_iff.mp ha with ⟨s, hs, rfl⟩
  refine ⟨s ctx.i₂ (ctx.j₂ + 2), IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩, ?_⟩
  simpa [fin3_add_one_add_one ctx.j₂] using (ctx.hC.hvalid s hs).2 ctx.i₂ (ctx.j₂ + 1)

private lemma B₂_partner (ctx : P221 H C) {b : Fin N} (hb : b ∈ ctx.B₂) :
    ∃ a ∈ ctx.A₂, H.adj a b := by
  rcases IsTerminalExchangeSCC.mem_occSet_iff.mp hb with ⟨s, hs, rfl⟩
  refine ⟨s ctx.i₂ (ctx.j₂ + 1), IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩, ?_⟩
  simpa [fin3_add_one_add_one ctx.j₂] using (ctx.hC.hvalid s hs).2 ctx.i₂ (ctx.j₂ + 1)

private lemma A_no_triple (ctx : P221 H C) {w : Fin N} (h0 : w ∈ ctx.A₀) (h1 : w ∈ ctx.A₁) : w ∉ ctx.A₂ := by
  intro h2
  have hsub : ({ctx.f₀, ctx.f₁, ctx.f₂} : Finset (Fin N)) ⊆ inNeighbors H w ∩ fixedVerts C := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr (ctx.Tri0 h0).2.2.2.2.1, by rw [ctx.P_eq]; simp⟩
    · exact Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr (ctx.Tri1 h1).2.2.2.2.1, by rw [ctx.P_eq]; simp⟩
    · exact Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr (ctx.f₂_to_A₂ h2), by rw [ctx.P_eq]; simp⟩
  have h3 : ({ctx.f₀, ctx.f₁, ctx.f₂} : Finset (Fin N)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ctx.P_distinct (fun h => ctx.h01 (Prod.mk.inj h).1),
                 ctx.P_distinct (fun h => ctx.h02 (Prod.mk.inj h).1)⟩),
        Finset.card_pair (ctx.P_distinct (fun h => ctx.h12 (Prod.mk.inj h).1))]
  have hle := Finset.card_le_card hsub
  have h2' := ctx.hC.W_inNbr_P_le_two ctx.hCE (ctx.A₀_sub_W h0)
  omega

private lemma B₂_miss_P_le1 (ctx : P221 H C) {b : Fin N} (hb : b ∈ ctx.B₂) :
    (fixedVerts C \ outNeighbors H b).card ≤ 1 := by
  obtain ⟨s, hs, _, _, _, hb322, hpre, _, _, _⟩ := ctx.hC.exists_entry_step ctx.hCE ctx.hb₂ hb
  obtain ⟨i', j', _, _, hhit⟩ := isSink322_miss_spec ctx.hCE (ctx.hC.hvalid s hs) hb322 hpre
  have hj_sub : (ctx.j₂ + 2 : Fin 3) - 1 = ctx.j₂ + 1 := by generalize ctx.j₂ = j₂'; fin_cases j₂' <;> decide
  have hsub : fixedVerts C \ outNeighbors H b ⊆ {s i' j'} := by
    intro x hx
    obtain ⟨hxP, hxno⟩ := Finset.mem_sdiff.mp hx
    have hxT : x ∈ tripleVerts s := (ctx.hC.tripleVerts_between_P_PW hs).1 hxP
    rcases mem_tripleVerts_iff.mp hxT with ⟨a, c, rfl⟩
    simp only [Finset.mem_singleton]
    by_contra hne
    have h1 : (a, c) ≠ (ctx.i₂, (ctx.j₂ + 2) - 1) := fun h => by
      rw [hj_sub] at h
      have h1' := (Prod.mk.inj h).1; have h2' := (Prod.mk.inj h).2
      subst h1'; subst h2'
      exact ctx.P_notW hxP (ctx.A₂_sub_W (IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩))
    have h2 : (a, c) ≠ (i', j') := fun h => hne (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])
    exact hxno (mem_outNeighbors_iff.mpr (hhit a c h1 h2))
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma B₂_inNbr_P_le1 (ctx : P221 H C) {b : Fin N} (hb : b ∈ ctx.B₂) :
    (inNeighbors H b ∩ fixedVerts C).card ≤ 1 := by
  have hsub : inNeighbors H b ∩ fixedVerts C ⊆ fixedVerts C \ outNeighbors H b := fun x hx =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, fun hout =>
      ctx.hCE.oriented _ _ (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx).1) (mem_outNeighbors_iff.mp hout)⟩
  exact (Finset.card_le_card hsub).trans (ctx.B₂_miss_P_le1 hb)

private lemma B₂_no_both_A01 (ctx : P221 H C) {b : Fin N} (hb : b ∈ ctx.B₂) (h0 : b ∈ ctx.A₀) :
    b ∉ ctx.A₁ := by
  intro h1
  have hsub : ({ctx.f₀, ctx.f₁} : Finset (Fin N)) ⊆ inNeighbors H b ∩ fixedVerts C := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr (ctx.Tri0 h0).2.2.2.2.1, by rw [ctx.P_eq]; simp⟩
    · exact Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr (ctx.Tri1 h1).2.2.2.2.1, by rw [ctx.P_eq]; simp⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair (ctx.P_distinct (fun h => ctx.h01 (Prod.mk.inj h).1))] at hle
  have h1' := ctx.B₂_inNbr_P_le1 hb
  omega

private lemma B₂_outDeg_le3 (ctx : P221 H C) {b : Fin N} (hb : b ∈ ctx.B₂) :
    ((changeVerts C).filter fun u => H.adj b u).card ≤ 3 := by
  have hsum := ctx.hC.W_outDeg_add_P_eq_seven ctx.hCE (ctx.B₂_sub_W hb)
  have hmiss := ctx.B₂_miss_P_le1 hb
  have hP5 := ctx.P5
  have hpart : ((fixedVerts C).filter fun u => H.adj b u).card +
      (fixedVerts C \ outNeighbors H b).card = (fixedVerts C).card := by
    have hdisj : Disjoint ((fixedVerts C).filter fun u => H.adj b u) (fixedVerts C \ outNeighbors H b) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (mem_outNeighbors_iff.mpr (Finset.mem_filter.mp h1).2)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, mem_outNeighbors_iff]
    tauto
  omega

private lemma B₂_inter_A₀_spec (ctx : P221 H C) {b : Fin N} (hb : b ∈ ctx.B₂) (h0 : b ∈ ctx.A₀) :
    ((changeVerts C).filter fun u => H.adj b u).card = 3 ∧
    fixedVerts C \ outNeighbors H b = {ctx.f₀} ∧
    ∀ x ∈ fixedVerts C, x ≠ ctx.f₀ → H.adj b x := by
  have hmiss := ctx.B₂_miss_P_le1 hb
  have hf₀_miss : ctx.f₀ ∈ fixedVerts C \ outNeighbors H b :=
    Finset.mem_sdiff.mpr ⟨by rw [ctx.P_eq]; simp, fun hm =>
      ctx.hCE.oriented _ _ (ctx.Tri0 h0).2.2.2.2.1 (mem_outNeighbors_iff.mp hm)⟩
  have heq : fixedVerts C \ outNeighbors H b = {ctx.f₀} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hf₀_miss) (by simpa using hmiss)).symm
  have hall : ∀ x ∈ fixedVerts C, x ≠ ctx.f₀ → H.adj b x := fun x hxP hne => by
    by_contra hno
    have hm : x ∈ ({ctx.f₀} : Finset (Fin N)) := heq ▸ Finset.mem_sdiff.mpr ⟨hxP, fun h => hno (mem_outNeighbors_iff.mp h)⟩
    exact hne (Finset.mem_singleton.mp hm)
  have hP4 : ((fixedVerts C).filter fun u => H.adj b u).card = 4 := by
    have heqF : (fixedVerts C).filter (fun u => H.adj b u) = (fixedVerts C).erase ctx.f₀ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hxP, hbx⟩ => ⟨fun h => ctx.hCE.oriented _ _ (ctx.Tri0 h0).2.2.2.2.1 (h ▸ hbx), hxP⟩,
        fun ⟨hne, hxP⟩ => ⟨hxP, hall x hxP hne⟩⟩
    rw [heqF, Finset.card_erase_of_mem (by rw [ctx.P_eq]; simp), ctx.P5]
  have hsum := ctx.hC.W_outDeg_add_P_eq_seven ctx.hCE (ctx.B₂_sub_W hb)
  exact ⟨by omega, heq, hall⟩

private lemma B₂_inter_A₀_le3 (ctx : P221 H C) : (ctx.B₂ ∩ ctx.A₀).card ≤ 3 := by
  by_contra hgt
  let V4 : Finset (Fin N) := {ctx.r₀, ctx.r₁, ctx.f₁, ctx.f₂}
  have hV4 : 4 ≤ V4.card := by
    dsimp only [V4]
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ctx.P_distinct (fun h => ctx.h01 (Prod.mk.inj h).1),
                 ctx.P_distinct (fun h => ctx.h01 (Prod.mk.inj h).1),
                 ctx.P_distinct (fun h => ctx.h02 (Prod.mk.inj h).1)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ctx.P_distinct (fun h => (fin3_add_one_ne ctx.j₁).symm (Prod.mk.inj h).2),
                 ctx.P_distinct (fun h => ctx.h12 (Prod.mk.inj h).1)⟩),
        Finset.card_pair (ctx.P_distinct (fun h => ctx.h12 (Prod.mk.inj h).1))]
  refine minCEK4_no_K44_on_Y ctx.hCE (U := ctx.B₂ ∩ ctx.A₀) (V := V4)
    (fun b hb => ctx.hC.changeVerts_onTriangle (ctx.B₂_sub_W (Finset.mem_inter.mp hb).1))
    (by omega) hV4 fun b hb x hx => ?_
  have hspec := (ctx.B₂_inter_A₀_spec (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp hb).2).2.2
  simp only [V4, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hspec _ (by rw [ctx.P_eq]; simp) (ctx.P_distinct (fun h => (fin3_add_one_ne ctx.j₀).symm (Prod.mk.inj h).2))
  · exact hspec _ (by rw [ctx.P_eq]; simp) (ctx.P_distinct (fun h => ctx.h01.symm (Prod.mk.inj h).1))
  · exact hspec _ (by rw [ctx.P_eq]; simp) (ctx.P_distinct (fun h => ctx.h01.symm (Prod.mk.inj h).1))
  · exact hspec _ (by rw [ctx.P_eq]; simp) (ctx.P_distinct (fun h => ctx.h02.symm (Prod.mk.inj h).1))

private lemma W_outDeg_le4 (ctx : P221 H C) {w : Fin N} (hw : w ∈ changeVerts C) :
    ((changeVerts C).filter fun u => H.adj w u).card ≤ 4 := by
  have h := ctx.hC.W_outDeg_le ctx.hCE hw; rw [ctx.P5] at h; exact h

private lemma A_outDeg_ge3 (ctx : P221 H C) {w : Fin N} (hw : w ∈ ctx.A₀ ∪ ctx.A₁ ∪ ctx.A₂) :
    3 ≤ ((changeVerts C).filter fun u => H.adj w u).card := by
  have hwW : w ∈ changeVerts C := by
    rw [ctx.W_eq]; exact Finset.mem_union_left _ hw
  have hsum := ctx.hC.W_outDeg_add_P_eq_seven ctx.hCE hwW
  have hP5 := ctx.P5
  have hex_miss : ∃ p ∈ fixedVerts C, ¬ H.adj w p := by
    rcases Finset.mem_union.mp hw with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · exact ⟨ctx.f₀, by rw [ctx.P_eq]; simp, ctx.hCE.oriented _ _ (ctx.Tri0 h0).2.2.2.2.1⟩
      · exact ⟨ctx.f₁, by rw [ctx.P_eq]; simp, ctx.hCE.oriented _ _ (ctx.Tri1 h1).2.2.2.2.1⟩
    · exact ⟨ctx.f₂, by rw [ctx.P_eq]; simp, ctx.hCE.oriented _ _ (ctx.f₂_to_A₂ h2)⟩
  obtain ⟨p, hpP, hnp⟩ := hex_miss
  have hsub : ((fixedVerts C).filter fun u => H.adj w u) ⊆ (fixedVerts C).erase p := fun u hu =>
    Finset.mem_erase.mpr ⟨fun h => hnp (h ▸ (Finset.mem_filter.mp hu).2), (Finset.mem_filter.mp hu).1⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hpP, hP5] at hle
  omega

private lemma A₂_inter_A₀_deg4_and_miss (ctx : P221 H C) {w : Fin N} (h0 : w ∈ ctx.A₀) (h2 : w ∈ ctx.A₂) :
    ((changeVerts C).filter fun u => H.adj w u).card = 4 ∧
    fixedVerts C \ outNeighbors H w = {ctx.f₀, ctx.f₂} := by
  have hwW := ctx.A₀_sub_W h0
  have hle4 := ctx.W_outDeg_le4 hwW
  have hsum := ctx.hC.W_outDeg_add_P_eq_seven ctx.hCE hwW
  have hP5 := ctx.P5
  have hne : ctx.f₀ ≠ ctx.f₂ := ctx.P_distinct (fun h => ctx.h02 (Prod.mk.inj h).1)
  have hf₀m : ctx.f₀ ∈ fixedVerts C \ outNeighbors H w :=
    Finset.mem_sdiff.mpr ⟨by rw [ctx.P_eq]; simp, fun h =>
      ctx.hCE.oriented _ _ (ctx.Tri0 h0).2.2.2.2.1 (mem_outNeighbors_iff.mp h)⟩
  have hf₂m : ctx.f₂ ∈ fixedVerts C \ outNeighbors H w :=
    Finset.mem_sdiff.mpr ⟨by rw [ctx.P_eq]; simp, fun h =>
      ctx.hCE.oriented _ _ (ctx.f₂_to_A₂ h2) (mem_outNeighbors_iff.mp h)⟩
  have hmiss_le2 := ctx.hC.W_miss_P_le_two ctx.hCE hwW
  have hsub2 : ({ctx.f₀, ctx.f₂} : Finset (Fin N)) ⊆ fixedVerts C \ outNeighbors H w := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exact hf₀m; exact hf₂m
  have heq : fixedVerts C \ outNeighbors H w = {ctx.f₀, ctx.f₂} :=
    (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hne]; exact hmiss_le2)).symm
  have hsubP : ((fixedVerts C).filter fun u => H.adj w u) ⊆ ((fixedVerts C).erase ctx.f₀).erase ctx.f₂ :=
    fun u hu => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hf₂m).2 (mem_outNeighbors_iff.mpr (h ▸ (Finset.mem_filter.mp hu).2)),
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hf₀m).2 (mem_outNeighbors_iff.mpr (h ▸ (Finset.mem_filter.mp hu).2)),
        (Finset.mem_filter.mp hu).1⟩⟩
  have hle3 := Finset.card_le_card hsubP
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, by rw [ctx.P_eq]; simp⟩),
    Finset.card_erase_of_mem (by rw [ctx.P_eq]; simp), hP5] at hle3
  exact ⟨by omega, heq⟩

/-- **Step 1 Case 3 Elimination:** `A₀ \ (CA₂ ∪ CB₂) = A₁ \ (CA₂ ∪ CB₂) = {z}` gives a degree surplus on `W`. -/
private lemma elim_case3 (ctx : P221 H C) {CA₂ CB₂ : List (Fin N)}
    (hCA₂ : IsDirCycle H CA₂) (hCB₂ : IsDirCycle H CB₂)
    (hCA₂_in : ∀ v ∈ CA₂, v ∈ ctx.A₂) (hCB₂_in : ∀ v ∈ CB₂, v ∈ ctx.B₂)
    {z : Fin N} (hz0 : z ∈ ctx.A₀) (hz1 : z ∈ ctx.A₁)
    (hA₀_sub : ctx.A₀ \ (CA₂.toFinset ∪ CB₂.toFinset) ⊆ {z})
    (hA₁_sub : ctx.A₁ \ (CA₂.toFinset ∪ CB₂.toFinset) ⊆ {z}) : False := by
  set P := fixedVerts C; set W := changeVerts C; set S := outsideVerts C
  have hP_eq : P = {ctx.r₀, ctx.f₀, ctx.r₁, ctx.f₁, ctx.f₂} := ctx.P_eq
  have hW_eq : W = ctx.A₀ ∪ ctx.A₁ ∪ ctx.A₂ ∪ ctx.B₂ := ctx.W_eq
  have hz_notA₂ : z ∉ ctx.A₂ := ctx.A_no_triple hz0 hz1
  have hz_notB₂ : z ∉ ctx.B₂ := fun hb => ctx.B₂_no_both_A01 hb hz0 hz1
  have hW_split : W = insert z (ctx.A₂ ∪ ctx.B₂) := by
    ext w; rw [hW_eq]; simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro (((h0 | h1) | h2) | hb)
      · by_cases hm : w ∈ CA₂.toFinset ∪ CB₂.toFinset
        · rcases Finset.mem_union.mp hm with hca | hcb
          · exact Or.inr (Or.inl (hCA₂_in w (List.mem_toFinset.mp hca)))
          · exact Or.inr (Or.inr (hCB₂_in w (List.mem_toFinset.mp hcb)))
        · exact Or.inl (Finset.mem_singleton.mp (hA₀_sub (Finset.mem_sdiff.mpr ⟨h0, hm⟩)))
      · by_cases hm : w ∈ CA₂.toFinset ∪ CB₂.toFinset
        · rcases Finset.mem_union.mp hm with hca | hcb
          · exact Or.inr (Or.inl (hCA₂_in w (List.mem_toFinset.mp hca)))
          · exact Or.inr (Or.inr (hCB₂_in w (List.mem_toFinset.mp hcb)))
        · exact Or.inl (Finset.mem_singleton.mp (hA₁_sub (Finset.mem_sdiff.mpr ⟨h1, hm⟩)))
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr hb)
    · rintro (rfl | h2 | hb)
      · exact Or.inl (Or.inl (Or.inl hz0))
      · exact Or.inl (Or.inr h2)
      · exact Or.inr hb
  -- Acyclicity of `S ∪ {r₁, f₁, f₂}` (from `T₀(z), CA₂, CB₂`) and `S ∪ {r₀, f₀, f₂}` (from `T₁(z), CA₂, CB₂`).
  have hAcyc_side : ∀ (c : P221 H C), (∀ v ∈ CA₂, v ∈ c.A₂) → (∀ v ∈ CB₂, v ∈ c.B₂) →
      z ∈ c.A₀ → z ∉ c.A₂ → z ∉ c.B₂ →
      AcyclicOn H (S ∪ {c.r₁, c.f₁, c.f₂}) := by
    intro c hCA_in hCB_in hzc0 hzc2 hzcb
    rw [acyclicOn_iff_no_dirCycle_in]
    intro cy hcy hcy_sub
    refine c.hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
      (c.Tri0 hzc0).isDirCycle hCA₂ hCB₂ hcy ?_ ?_ ?_ ?_ ?_ ?_)
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact c.P_notW (by rw [c.P_eq]; simp) (c.A₂_sub_W (hCA_in _ h2))
      · exact c.P_notW (by rw [c.P_eq]; simp) (c.A₂_sub_W (hCA_in _ h2))
      · exact hzc2 (hCA_in _ h2)
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact c.P_notW (by rw [c.P_eq]; simp) (c.B₂_sub_W (hCB_in _ h2))
      · exact c.P_notW (by rw [c.P_eq]; simp) (c.B₂_sub_W (hCB_in _ h2))
      · exact hzcb (hCB_in _ h2)
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases Finset.mem_union.mp (hcy_sub v h2) with hvS | hv3
      · rcases h1 with rfl | rfl | rfl
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (by rw [c.P_eq]; simp))
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (by rw [c.P_eq]; simp))
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (c.A₀_sub_W hzc0))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
        rcases h1 with rfl | rfl | rfl <;> rcases hv3 with h | h | h
        · exact c.P_distinct (fun he => c.h01 (Prod.mk.inj he).1) h
        · exact c.P_distinct (fun he => c.h01 (Prod.mk.inj he).1) h
        · exact c.P_distinct (fun he => c.h02 (Prod.mk.inj he).1) h
        · exact c.P_distinct (fun he => c.h01 (Prod.mk.inj he).1) h
        · exact c.P_distinct (fun he => c.h01 (Prod.mk.inj he).1) h
        · exact c.P_distinct (fun he => c.h02 (Prod.mk.inj he).1) h
        · exact c.P_notW (by rw [c.P_eq]; simp) (h ▸ c.A₀_sub_W hzc0)
        · exact c.P_notW (by rw [c.P_eq]; simp) (h ▸ c.A₀_sub_W hzc0)
        · exact c.P_notW (by rw [c.P_eq]; simp) (h ▸ c.A₀_sub_W hzc0)
    · exact fun v h1 h2 => Finset.disjoint_left.mp c.A₂_disj_B₂ (hCA_in v h1) (hCB_in v h2)
    · intro v h1 h2; rcases Finset.mem_union.mp (hcy_sub v h2) with hvS | hv3
      · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (c.A₂_sub_W (hCA_in v h1)))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
        rcases hv3 with rfl | rfl | rfl <;>
          exact c.P_notW (by rw [c.P_eq]; simp) (c.A₂_sub_W (hCA_in _ h1))
    · intro v h1 h2; rcases Finset.mem_union.mp (hcy_sub v h2) with hvS | hv3
      · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (c.B₂_sub_W (hCB_in v h1)))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
        rcases hv3 with rfl | rfl | rfl <;>
          exact c.P_notW (by rw [c.P_eq]; simp) (c.B₂_sub_W (hCB_in _ h1))
  have hAcyc1 : AcyclicOn H (S ∪ {ctx.r₁, ctx.f₁, ctx.f₂}) := hAcyc_side ctx hCA₂_in hCB₂_in hz0 hz_notA₂ hz_notB₂
  have hAcyc0 : AcyclicOn H (S ∪ {ctx.r₀, ctx.f₀, ctx.f₂}) := hAcyc_side ctx.swap01 hCA₂_in hCB₂_in hz1 hz_notA₂ hz_notB₂
  -- `S ⊬ A₂` and `S ⊬ B₂`.
  have hnoS_of_miss : ∀ {w : Fin N}, w ∈ W →
      (P \ outNeighbors H w ⊆ {ctx.r₁, ctx.f₁, ctx.f₂} ∨ P \ outNeighbors H w ⊆ {ctx.r₀, ctx.f₀, ctx.f₂}) →
      ∀ u ∈ S, ¬ H.adj u w := by
    intro w hw hmiss u huS huw
    obtain ⟨_, _, _, _, _, _, _, Cu, hCu_ind, _, hCu_sub⟩ :=
      ctx.hC.earliest_arc_S_to_W ctx.hCE hw ⟨u, huS, huw⟩
    rcases hmiss with h1 | h0
    · exact acyclicOn_iff_no_dirCycle_in.mp hAcyc1 Cu hCu_ind.1 fun x hx => by
        rcases Finset.mem_union.mp (hCu_sub x hx) with hS | hP
        · exact Finset.mem_union_left _ hS
        · exact Finset.mem_union_right _ (h1 hP)
    · exact acyclicOn_iff_no_dirCycle_in.mp hAcyc0 Cu hCu_ind.1 fun x hx => by
        rcases Finset.mem_union.mp (hCu_sub x hx) with hS | hP
        · exact Finset.mem_union_left _ hS
        · exact Finset.mem_union_right _ (h0 hP)
  have hnoS_A₂ : ∀ a ∈ ctx.A₂, ∀ u ∈ S, ¬ H.adj u a := by
    intro a ha
    refine hnoS_of_miss (ctx.A₂_sub_W ha) ?_
    have hle2 : (P \ outNeighbors H a).card ≤ 2 := ctx.hC.W_miss_P_le_two ctx.hCE (ctx.A₂_sub_W ha)
    have hf₂m : ctx.f₂ ∈ P \ outNeighbors H a :=
      Finset.mem_sdiff.mpr ⟨by rw [hP_eq]; simp, fun h =>
        ctx.hCE.oriented _ _ (ctx.f₂_to_A₂ ha) (mem_outNeighbors_iff.mp h)⟩
    have hnot_both : ¬ ((ctx.r₀ ∈ P \ outNeighbors H a ∨ ctx.f₀ ∈ P \ outNeighbors H a) ∧
        (ctx.r₁ ∈ P \ outNeighbors H a ∨ ctx.f₁ ∈ P \ outNeighbors H a)) := by
      rintro ⟨h0m, h1m⟩
      obtain ⟨p0, hp0, hp0_eq⟩ : ∃ p0 ∈ P \ outNeighbors H a, p0 = ctx.r₀ ∨ p0 = ctx.f₀ := by
        rcases h0m with h | h; exact ⟨ctx.r₀, h, Or.inl rfl⟩; exact ⟨ctx.f₀, h, Or.inr rfl⟩
      obtain ⟨p1, hp1, hp1_eq⟩ : ∃ p1 ∈ P \ outNeighbors H a, p1 = ctx.r₁ ∨ p1 = ctx.f₁ := by
        rcases h1m with h | h; exact ⟨ctx.r₁, h, Or.inl rfl⟩; exact ⟨ctx.f₁, h, Or.inr rfl⟩
      have hne02 : ctx.f₂ ≠ p0 := by rcases hp0_eq with rfl | rfl <;> exact ctx.P_distinct (fun h => ctx.h02.symm (Prod.mk.inj h).1)
      have hne12 : ctx.f₂ ≠ p1 := by rcases hp1_eq with rfl | rfl <;> exact ctx.P_distinct (fun h => ctx.h12.symm (Prod.mk.inj h).1)
      have hne01 : p0 ≠ p1 := by rcases hp0_eq with rfl | rfl <;> rcases hp1_eq with rfl | rfl <;> exact ctx.P_distinct (fun h => ctx.h01 (Prod.mk.inj h).1)
      have hsub3 : ({ctx.f₂, p0, p1} : Finset (Fin N)) ⊆ P \ outNeighbors H a := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub3
      rw [Finset.card_insert_of_notMem (by simp [hne02, hne12]), Finset.card_pair hne01] at hle; omega
    by_cases h0m : ctx.r₀ ∈ P \ outNeighbors H a ∨ ctx.f₀ ∈ P \ outNeighbors H a
    · right; intro x hx
      have hxP := (Finset.mem_sdiff.mp hx).1; rw [hP_eq] at hxP
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxP ⊢
      rcases hxP with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (hnot_both ⟨h0m, Or.inl hx⟩).elim
      · exact (hnot_both ⟨h0m, Or.inr hx⟩).elim
      · exact Or.inr (Or.inr rfl)
    · left; intro x hx
      have hxP := (Finset.mem_sdiff.mp hx).1; rw [hP_eq] at hxP
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxP ⊢
      rcases hxP with rfl | rfl | rfl | rfl | rfl
      · exact (h0m (Or.inl hx)).elim
      · exact (h0m (Or.inr hx)).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hnoS_B₂ : ∀ b ∈ ctx.B₂, ∀ u ∈ S, ¬ H.adj u b := by
    intro b hb
    refine hnoS_of_miss (ctx.B₂_sub_W hb) ?_
    have hle1 : (P \ outNeighbors H b).card ≤ 1 := ctx.B₂_miss_P_le1 hb
    by_cases hemp : (P \ outNeighbors H b) = ∅
    · left; rw [hemp]; exact Finset.empty_subset _
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have heq : P \ outNeighbors H b = {p} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hp) (by simpa using hle1)).symm
      have hpP := (Finset.mem_sdiff.mp hp).1; rw [hP_eq] at hpP
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpP
      rw [heq]; rcases hpP with rfl | rfl | rfl | rfl | rfl
      · right; intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp
      · right; intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp
      · left; intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp
      · left; intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp
      · left; intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp
  -- Degree-surplus sum over `W = insert z (A₂ ∪ B₂)`.
  have hin_A₂ : ∀ a ∈ ctx.A₂, 5 ≤ (W.filter fun u => H.adj u a).card := by
    intro a ha
    have h7 := ctx.hC.W_inDeg_ge_seven ctx.hCE (ctx.A₂_sub_W ha)
    have hP2 : (inNeighbors H a ∩ P).card ≤ 2 := ctx.hC.W_inNbr_P_le_two ctx.hCE (ctx.A₂_sub_W ha)
    have hsub : inNeighbors H a ⊆ (inNeighbors H a ∩ P) ∪ (W.filter fun u => H.adj u a) := fun u hu => by
      have hua := mem_inNeighbors_iff.mp hu
      by_cases huP : u ∈ P; · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huP⟩)
      · by_cases huW : u ∈ W; · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huW, hua⟩)
        · exact (hnoS_A₂ a ha u (mem_outsideVerts_of_not_mem huP huW) hua).elim
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_inNeighbors] at hle; omega
  have hin_B₂ : ∀ b ∈ ctx.B₂, 6 ≤ (W.filter fun u => H.adj u b).card := by
    intro b hb
    have h7 := ctx.hC.W_inDeg_ge_seven ctx.hCE (ctx.B₂_sub_W hb)
    have hP1 : (inNeighbors H b ∩ P).card ≤ 1 := ctx.B₂_inNbr_P_le1 hb
    have hsub : inNeighbors H b ⊆ (inNeighbors H b ∩ P) ∪ (W.filter fun u => H.adj u b) := fun u hu => by
      have hub := mem_inNeighbors_iff.mp hu
      by_cases huP : u ∈ P; · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huP⟩)
      · by_cases huW : u ∈ W; · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huW, hub⟩)
        · exact (hnoS_B₂ b hb u (mem_outsideVerts_of_not_mem huP huW) hub).elim
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_inNeighbors] at hle; omega
  have hz_not2B : z ∉ ctx.A₂ ∪ ctx.B₂ := by simp [hz_notA₂, hz_notB₂]
  have hsum_eq := sum_inDeg_eq_sum_outDeg_on H W W
  have hlb : 5 * ctx.A₂.card + 6 * ctx.B₂.card ≤ ∑ w ∈ W, (W.filter fun u => H.adj u w).card := by
    have hsplit_sum : ∑ w ∈ W, (W.filter fun u => H.adj u w).card =
        (W.filter fun u => H.adj u z).card +
        (∑ a ∈ ctx.A₂, (W.filter fun u => H.adj u a).card) +
        (∑ b ∈ ctx.B₂, (W.filter fun u => H.adj u b).card) := by
      conv_lhs => arg 1; rw [hW_split]
      rw [Finset.sum_insert hz_not2B, Finset.sum_union ctx.A₂_disj_B₂, Nat.add_assoc]
    have h1 : 5 * ctx.A₂.card ≤ ∑ a ∈ ctx.A₂, (W.filter fun u => H.adj u a).card :=
      calc 5 * ctx.A₂.card = ∑ _a ∈ ctx.A₂, 5 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum hin_A₂
    have h2 : 6 * ctx.B₂.card ≤ ∑ b ∈ ctx.B₂, (W.filter fun u => H.adj u b).card :=
      calc 6 * ctx.B₂.card = ∑ _b ∈ ctx.B₂, 6 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum hin_B₂
    omega
  have hub : ∑ w ∈ W, (W.filter fun u => H.adj w u).card ≤ 4 * ctx.A₂.card + 3 * ctx.B₂.card + 4 := by
    have hsplit_sum : ∑ w ∈ W, (W.filter fun u => H.adj w u).card =
        (W.filter fun u => H.adj z u).card +
        (∑ a ∈ ctx.A₂, (W.filter fun u => H.adj a u).card) +
        (∑ b ∈ ctx.B₂, (W.filter fun u => H.adj b u).card) := by
      conv_lhs => arg 1; rw [hW_split]
      rw [Finset.sum_insert hz_not2B, Finset.sum_union ctx.A₂_disj_B₂, Nat.add_assoc]
    have h0 : (W.filter fun u => H.adj z u).card ≤ 4 := ctx.W_outDeg_le4 (ctx.A₀_sub_W hz0)
    have h1 : ∑ a ∈ ctx.A₂, (W.filter fun u => H.adj a u).card ≤ 4 * ctx.A₂.card :=
      calc _ ≤ ∑ _a ∈ ctx.A₂, 4 := Finset.sum_le_sum fun a ha => ctx.W_outDeg_le4 (ctx.A₂_sub_W ha)
        _ = 4 * ctx.A₂.card := by simp [mul_comm]
    have h2 : ∑ b ∈ ctx.B₂, (W.filter fun u => H.adj b u).card ≤ 3 * ctx.B₂.card :=
      calc _ ≤ ∑ _b ∈ ctx.B₂, 3 := Finset.sum_le_sum fun b hb => ctx.B₂_outDeg_le3 hb
        _ = 3 * ctx.B₂.card := by simp [mul_comm]
    omega
  have hA2_3 := ctx.A₂_ge3; have hB2_3 := ctx.B₂_ge3
  omega

/-- **Steps 2 & 3 (`B₀ = ∅`, `δ^+(W) ≥ 3`, `W \ A₂ → r₁`, universal `S → B₂` & `(2.1)`):**
Assuming `A₀ ⊆ A₂ ∪ B₂`, proves `B₂ ⊆ A₀ ∪ A₁`, `δ^+(W) ≥ 3`, every `w ∈ W \ A₂` hits `r₁`, and
for each side `k ∈ {0, 1}`, whenever `B₂ ∩ A_k ≠ ∅` there exists an induced cycle `Cu ⊆ S ∪ {f_k}`. -/
private lemma steps23 (ctx : P221 H C) (hA₀_sub : ctx.A₀ ⊆ ctx.A₂ ∪ ctx.B₂) :
    ctx.B₂ ⊆ ctx.A₀ ∪ ctx.A₁ ∧
    (∀ w ∈ changeVerts C, 3 ≤ ((changeVerts C).filter fun u => H.adj w u).card) ∧
    (∀ w ∈ changeVerts C \ ctx.A₂, H.adj w ctx.r₁) ∧
    ((ctx.B₂ ∩ ctx.A₀).Nonempty →
      ∃ Cu : List (Fin N), IsInducedDirCycle H Cu ∧ ∀ x ∈ Cu, x ∈ outsideVerts C ∨ x = ctx.f₀) ∧
    ((ctx.B₂ ∩ ctx.A₁).Nonempty →
      ∃ Cu : List (Fin N), IsInducedDirCycle H Cu ∧ ∀ x ∈ Cu, x ∈ outsideVerts C ∨ x = ctx.f₁) := by
  set P := fixedVerts C; set W := changeVerts C; set S := outsideVerts C
  have hP_eq : P = {ctx.r₀, ctx.f₀, ctx.r₁, ctx.f₁, ctx.f₂} := ctx.P_eq
  have hW_eq : W = ctx.A₀ ∪ ctx.A₁ ∪ ctx.A₂ ∪ ctx.B₂ := ctx.W_eq
  let B₀ : Finset (Fin N) := ctx.B₂ \ (ctx.A₀ ∪ ctx.A₁)
  -- Helper: any `w ∈ (B₂ ∩ A₀) ∪ A₁` hits `r₁`.
  have hhit_r1 : ∀ w ∈ (ctx.B₂ ∩ ctx.A₀) ∪ ctx.A₁, H.adj w ctx.r₁ := fun w hw => by
    rcases Finset.mem_union.mp hw with hb0 | ha1
    · exact (ctx.B₂_inter_A₀_spec (Finset.mem_inter.mp hb0).1 (Finset.mem_inter.mp hb0).2).2.2
        ctx.r₁ (by rw [ctx.P_eq]; simp) (ctx.P_distinct (fun h => ctx.h01.symm (Prod.mk.inj h).1))
    · exact (ctx.Tri1 ha1).2.2.2.2.2
  -- Helper: for any `a ∈ A₂, b ∈ B₂` with `a → b`, `{f₂, a, b, r₁}` has card `4`.
  have hV4_card : ∀ {a b : Fin N}, a ∈ ctx.A₂ → b ∈ ctx.B₂ → ({ctx.f₂, a, b, ctx.r₁} : Finset (Fin N)).card = 4 := by
    intro a b ha hb
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp ctx.A₂_disj_B₂ ha (h ▸ hb)
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.A₂_sub_W ha),
                 fun h => ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.B₂_sub_W hb),
                 ctx.P_distinct (fun h => ctx.h12.symm (Prod.mk.inj h).1)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hab, fun h => ctx.P_notW (by rw [ctx.P_eq]; simp) (h.symm ▸ ctx.A₂_sub_W ha)⟩),
        Finset.card_pair (fun h => ctx.P_notW (by rw [ctx.P_eq]; simp) (h.symm ▸ ctx.B₂_sub_W hb))]
  -- Step 2: `B₀ = ∅`.
  have hB₀_emp : B₀ = ∅ := by
    by_contra hne
    have hB₀_ne : B₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hB₀_noP : ∀ b ∈ B₀, P ∩ inNeighbors H b = ∅ := by
      intro b hb; obtain ⟨hbB, hb_n01⟩ := Finset.mem_sdiff.mp hb
      ext x; simp only [Finset.mem_inter, mem_inNeighbors_iff, Finset.notMem_empty, iff_false, not_and]
      intro hxP hxb
      rw [hP_eq] at hxP; simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
      rcases hxP with rfl | rfl | rfl | rfl | rfl
      · have hm : b ∈ outNeighbors H ctx.r₀ ∩ W := Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr hxb, ctx.B₂_sub_W hbB⟩
        rw [ctx.r₀_outW] at hm; simp at hm
      · have hm : b ∈ outNeighbors H ctx.f₀ ∩ W := Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr hxb, ctx.B₂_sub_W hbB⟩
        rw [ctx.f₀_outW] at hm; exact hb_n01 (Finset.mem_union_left _ hm)
      · have hm : b ∈ outNeighbors H ctx.r₁ ∩ W := Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr hxb, ctx.B₂_sub_W hbB⟩
        rw [ctx.r₁_outW] at hm; simp at hm
      · have hm : b ∈ outNeighbors H ctx.f₁ ∩ W := Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr hxb, ctx.B₂_sub_W hbB⟩
        rw [ctx.f₁_outW] at hm; exact hb_n01 (Finset.mem_union_right _ hm)
      · exact ctx.hCE.oriented _ _ hxb (ctx.B₂_to_f₂ hbB)
    have hB₀_in7 : ∀ b ∈ B₀, 7 ≤ (W.filter fun u => H.adj u b).card := by
      intro b hb
      have hbW := ctx.B₂_sub_W (Finset.mem_sdiff.mp hb).1
      have hnoS := ctx.hC.no_S_to_W_of_P_inNbr_empty ctx.hCE hbW (hB₀_noP b hb)
      have h7 := ctx.hC.W_inDeg_ge_seven ctx.hCE hbW
      have hsub : inNeighbors H b ⊆ W.filter fun u => H.adj u b := fun u hu => by
        have hub := mem_inNeighbors_iff.mp hu
        refine Finset.mem_filter.mpr ⟨?_, hub⟩
        by_contra hunW
        by_cases huP : u ∈ P
        · have hm : u ∈ P ∩ inNeighbors H b := Finset.mem_inter.mpr ⟨huP, hu⟩
          rw [hB₀_noP b hb] at hm; simp at hm
        · exact hnoS u (mem_outsideVerts_of_not_mem huP hunW) hub
      have hle := Finset.card_le_card hsub; rw [card_inNeighbors] at hle; omega
    have hW_to_B₀_le1 : ∀ w ∈ W, (B₀.filter fun b => H.adj w b).card ≤ 1 := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨p, hpC, hwp⟩
      obtain ⟨s, hs, _, _, _, hw322, _, _, _, _⟩ := ctx.hC.exists_entry_step ctx.hCE hpC hwp
      have hsub : (B₀.filter fun b => H.adj w b) ⊆ {s ctx.i₂ (ctx.j₂ + 2)} := by
        intro b hb
        obtain ⟨hbB0, hwb⟩ := Finset.mem_filter.mp hb
        obtain ⟨hbB2, hb_n01⟩ := Finset.mem_sdiff.mp hbB0
        have hbT : b ∈ tripleVerts s := by by_contra hnot; exact hw322.2.1 b hnot hwb
        rcases mem_tripleVerts_iff.mp hbT with ⟨a, c, rfl⟩
        rcases ctx.hC.fixedPos_or_changePos (a, c) with hF | hCh
        · exact (ctx.P_notW (Finset.mem_biUnion.mpr ⟨(a, c), hF, IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩)
            (ctx.B₂_sub_W hbB2)).elim
        · rw [ctx.ch_eq] at hCh; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hCh
          rcases hCh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hb_n01 (Finset.mem_union_left _ (IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩))).elim
          · exact (hb_n01 (Finset.mem_union_right _ (IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩))).elim
          · exact (Finset.disjoint_left.mp ctx.A₂_disj_B₂ (IsTerminalExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩) hbB2).elim
          · simp
      exact (Finset.card_le_card hsub).trans (by simp)
    have hW_card_le : W.card ≤ 17 + B₀.card := by
      have hsubW : W ⊆ (ctx.A₂ ∪ ctx.A₁ ∪ (ctx.B₂ ∩ ctx.A₀)) ∪ B₀ := by
        intro w hw; rw [hW_eq] at hw; simp only [Finset.mem_union] at hw ⊢
        rcases hw with ((h0 | h1) | h2) | hb
        · rcases Finset.mem_union.mp (hA₀_sub h0) with h2' | hb'
          · exact Or.inl (Or.inl (Or.inl h2'))
          · exact Or.inl (Or.inr (Finset.mem_inter.mpr ⟨hb', h0⟩))
        · exact Or.inl (Or.inl (Or.inr h1))
        · exact Or.inl (Or.inl (Or.inl h2))
        · by_cases h01 : w ∈ ctx.A₀ ∪ ctx.A₁
          · rcases Finset.mem_union.mp h01 with h0' | h1'
            · exact Or.inl (Or.inr (Finset.mem_inter.mpr ⟨hb, h0'⟩))
            · exact Or.inl (Or.inl (Or.inr h1'))
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨hb, h01⟩)
      have hle := (Finset.card_le_card hsubW).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
      have h1 := ctx.A₂_le7; have h2 := ctx.A₁_le7; have h3 := ctx.B₂_inter_A₀_le3
      omega
    have hB₀_le2 : B₀.card ≤ 2 := by
      have hdc := sum_inDeg_eq_sum_outDeg_on H W B₀
      have hlb : 7 * B₀.card ≤ ∑ b ∈ B₀, (W.filter fun u => H.adj u b).card :=
        calc 7 * B₀.card = ∑ _b ∈ B₀, 7 := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum hB₀_in7
      have hub : ∑ w ∈ W, (B₀.filter fun b => H.adj w b).card ≤ W.card :=
        calc _ ≤ ∑ _w ∈ W, 1 := Finset.sum_le_sum hW_to_B₀_le1
          _ = W.card := by simp
      omega
    obtain ⟨b, hbB₀⟩ := hB₀_ne
    have hbB₂ : b ∈ ctx.B₂ := (Finset.mem_sdiff.mp hbB₀).1
    obtain ⟨a, haA₂, hab⟩ := ctx.B₂_partner hbB₂
    have htri := ctx.A₂B₂_tri haA₂ hbB₂ hab
    let U := univPreds H {ctx.f₂, a, b}
    have hU5 : 5 ≤ U.card := minCEK4_univPreds_triangle_ge_five ctx.hCE htri
    have hnoS_b := ctx.hC.no_S_to_W_of_P_inNbr_empty ctx.hCE (ctx.B₂_sub_W hbB₂) (hB₀_noP b hbB₀)
    have hU_sub : U \ (B₀.erase b) ⊆ (ctx.B₂ ∩ ctx.A₀) ∪ ctx.A₁ := by
      intro z hz
      obtain ⟨hzU, hznB0⟩ := Finset.mem_sdiff.mp hz
      have hzf₂ : H.adj z ctx.f₂ := (mem_univPreds_iff.mp hzU) ctx.f₂ (by simp)
      have hzb : H.adj z b := (mem_univPreds_iff.mp hzU) b (by simp)
      have hzW : z ∈ W := by
        by_contra hznW
        by_cases hzP : z ∈ P
        · have hm : z ∈ P ∩ inNeighbors H b := Finset.mem_inter.mpr ⟨hzP, mem_inNeighbors_iff.mpr hzb⟩
          rw [hB₀_noP b hbB₀] at hm; simp at hm
        · exact hnoS_b z (mem_outsideVerts_of_not_mem hzP hznW) hzb
      have hznA₂ : z ∉ ctx.A₂ := fun hz2 => ctx.hCE.oriented _ _ (ctx.f₂_to_A₂ hz2) hzf₂
      have hzb_ne : z ≠ b := fun h => H.loopless b (h ▸ hzb)
      rw [hW_eq] at hzW; simp only [Finset.mem_union] at hzW
      rcases hzW with ((h0 | h1) | h2) | hb'
      · rcases Finset.mem_union.mp (hA₀_sub h0) with h2' | hb'
        · exact (hznA₂ h2').elim
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hb', h0⟩)
      · exact Finset.mem_union_right _ h1
      · exact (hznA₂ h2).elim
      · by_cases h01 : z ∈ ctx.A₀ ∪ ctx.A₁
        · rcases Finset.mem_union.mp h01 with h0' | h1'
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hb', h0'⟩)
          · exact Finset.mem_union_right _ h1'
        · exact (hznB0 (Finset.mem_erase.mpr ⟨hzb_ne, Finset.mem_sdiff.mpr ⟨hb', h01⟩⟩)).elim
    have hU4 : 4 ≤ (U \ (B₀.erase b)).card := by
      have h1 := Finset.card_sdiff_add_card_inter U (B₀.erase b)
      have h2 : (U ∩ (B₀.erase b)).card ≤ (B₀.erase b).card := Finset.card_le_card Finset.inter_subset_right
      rw [Finset.card_erase_of_mem hbB₀] at h2; omega
    refine minCEK4_no_K44_on_Y ctx.hCE (U := U \ (B₀.erase b)) (V := {ctx.f₂, a, b, ctx.r₁})
      (fun z hz => ctx.hC.changeVerts_onTriangle (by
        rcases Finset.mem_union.mp (hU_sub hz) with h0 | h1
        · exact ctx.B₂_sub_W (Finset.mem_inter.mp h0).1
        · exact ctx.A₁_sub_W h1))
      hU4 (hV4_card haA₂ hbB₂).ge fun z hz x hx => ?_
    have hzU := (Finset.mem_sdiff.mp hz).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (mem_univPreds_iff.mp hzU) ctx.f₂ (by simp)
    · exact (mem_univPreds_iff.mp hzU) x (by simp)
    · exact (mem_univPreds_iff.mp hzU) x (by simp)
    · exact hhit_r1 z (hU_sub hz)
  have hB₂_sub : ctx.B₂ ⊆ ctx.A₀ ∪ ctx.A₁ := Finset.sdiff_eq_empty_iff_subset.mp hB₀_emp
  have hW_sdiff_sub : W \ ctx.A₂ ⊆ (ctx.B₂ ∩ ctx.A₀) ∪ ctx.A₁ := by
    intro w hw; obtain ⟨hwW, hwn2⟩ := Finset.mem_sdiff.mp hw
    rw [hW_eq] at hwW; simp only [Finset.mem_union] at hwW
    rcases hwW with ((h0 | h1) | h2) | hb
    · rcases Finset.mem_union.mp (hA₀_sub h0) with h2' | hb'
      · exact (hwn2 h2').elim
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hb', h0⟩)
    · exact Finset.mem_union_right _ h1
    · exact (hwn2 h2).elim
    · rcases Finset.mem_union.mp (hB₂_sub hb) with h0' | h1'
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hb, h0'⟩)
      · exact Finset.mem_union_right _ h1'
  have hδ3 : ∀ w ∈ W, 3 ≤ (W.filter fun u => H.adj w u).card := by
    intro w hw; rw [hW_eq] at hw
    rcases Finset.mem_union.mp hw with hA | hb
    · exact ctx.A_outDeg_ge3 hA
    · rcases Finset.mem_union.mp (hB₂_sub hb) with h0 | h1
      · exact (ctx.B₂_inter_A₀_spec hb h0).1.ge
      · exact (ctx.swap01.B₂_inter_A₀_spec hb h1).1.ge
  -- Step 3: Every `b ∈ B₂` receives from `S`.
  have hS_to_B₂ : ∀ b ∈ ctx.B₂, ∃ u ∈ S, H.adj u b := by
    intro b hb
    by_contra hnoS; push Not at hnoS
    obtain ⟨a, haA₂, hab⟩ := ctx.B₂_partner hb
    let U := univPreds H {ctx.f₂, a, b}
    have hU5 : 5 ≤ U.card := minCEK4_univPreds_triangle_ge_five ctx.hCE (ctx.A₂B₂_tri haA₂ hb hab)
    have hU_sub : U ⊆ (inNeighbors H b ∩ P) ∪ (U ∩ W) := fun z hz => by
      have hzb : H.adj z b := (mem_univPreds_iff.mp hz) b (by simp)
      by_cases hzP : z ∈ P
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hzb, hzP⟩)
      · by_cases hzW : z ∈ W
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hzW⟩)
        · exact (hnoS z (mem_outsideVerts_of_not_mem hzP hzW) hzb).elim
    have hUW4 : 4 ≤ (U ∩ W).card := by
      have hle := (Finset.card_le_card hU_sub).trans (Finset.card_union_le _ _)
      have hP1 : (inNeighbors H b ∩ P).card ≤ 1 := ctx.B₂_inNbr_P_le1 hb; omega
    refine minCEK4_no_K44_on_Y ctx.hCE (U := U ∩ W) (V := {ctx.f₂, a, b, ctx.r₁})
      (fun z hz => ctx.hC.changeVerts_onTriangle (Finset.mem_inter.mp hz).2)
      hUW4 (hV4_card haA₂ hb).ge fun z hz x hx => ?_
    obtain ⟨hzU, hzW⟩ := Finset.mem_inter.mp hz
    have hzf₂ : H.adj z ctx.f₂ := (mem_univPreds_iff.mp hzU) ctx.f₂ (by simp)
    have hzn2 : z ∉ ctx.A₂ := fun h2 => ctx.hCE.oriented _ _ (ctx.f₂_to_A₂ h2) hzf₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hzf₂
    · exact (mem_univPreds_iff.mp hzU) x (by simp)
    · exact (mem_univPreds_iff.mp hzU) x (by simp)
    · exact hhit_r1 z (hW_sdiff_sub (Finset.mem_sdiff.mpr ⟨hzW, hzn2⟩))
  refine ⟨hB₂_sub, hδ3, fun w hw => hhit_r1 w (hW_sdiff_sub hw), ?_, ?_⟩
  · rintro ⟨b, hb⟩
    obtain ⟨hbB, hb0⟩ := Finset.mem_inter.mp hb
    obtain ⟨_, _, _, _, _, _, _, Cu, hCu_ind, _, hCu_sub⟩ :=
      ctx.hC.earliest_arc_S_to_W ctx.hCE (ctx.B₂_sub_W hbB) (hS_to_B₂ b hbB)
    have hmiss := (ctx.B₂_inter_A₀_spec hbB hb0).2.1
    exact ⟨Cu, hCu_ind, fun x hx => by
      rcases Finset.mem_union.mp (hCu_sub x hx) with hS | hP
      · exact Or.inl hS
      · exact Or.inr (Finset.mem_singleton.mp (hmiss ▸ hP))⟩
  · rintro ⟨b, hb⟩
    obtain ⟨hbB, hb1⟩ := Finset.mem_inter.mp hb
    obtain ⟨_, _, _, _, _, _, _, Cu, hCu_ind, _, hCu_sub⟩ :=
      ctx.hC.earliest_arc_S_to_W ctx.hCE (ctx.B₂_sub_W hbB) (hS_to_B₂ b hbB)
    have hmiss := (ctx.swap01.B₂_inter_A₀_spec hbB hb1).2.1
    exact ⟨Cu, hCu_ind, fun x hx => by
      rcases Finset.mem_union.mp (hCu_sub x hx) with hS | hP
      · exact Or.inl hS
      · exact Or.inr (Finset.mem_singleton.mp (hmiss ▸ hP))⟩

/-- **Shared Sink-Reachability Contradiction (eliminates BOTH Corner 1 AND Corner 2 Subcase 2A when `A₂ \ A₀ ≠ ∅`):**
Given `B₂ ⊆ A₁`, `A₀ ⊆ A₂`, `δ^+(W) ≥ 3`, `Cu₁ ⊆ S ∪ {f₁}`, and `(A₂ \ A₀).Nonempty`, derives `False`. -/
private lemma sink_reach_contra (ctx : P221 H C)
    (hB₂_sub : ctx.B₂ ⊆ ctx.A₁) (hA₀_sub : ctx.A₀ ⊆ ctx.A₂)
    (hδ3 : ∀ w ∈ changeVerts C, 3 ≤ ((changeVerts C).filter fun u => H.adj w u).card)
    {Cu₁ : List (Fin N)} (hCu₁_ind : IsInducedDirCycle H Cu₁)
    (hCu₁_sub : ∀ x ∈ Cu₁, x ∈ outsideVerts C ∨ x = ctx.f₁)
    (hA₂_ne : (ctx.A₂ \ ctx.A₀).Nonempty) : False := by
  set P := fixedVerts C; set W := changeVerts C; set S := outsideVerts C
  -- Helper: for ANY `a₀ ∈ A₀, a₂ ∈ A₂ \ A₀, b₂ ∈ B₂` with `a₂ → b₂`, `W \ {a₀, a₂, b₂}` is acyclic.
  have hW_tri_acyc : ∀ {a₀ a₂ b₂ : Fin N}, a₀ ∈ ctx.A₀ → a₂ ∈ ctx.A₂ \ ctx.A₀ → b₂ ∈ ctx.B₂ →
      H.adj a₂ b₂ → AcyclicOn H (W \ {a₀, a₂, b₂}) := by
    intro a₀ a₂ b₂ ha₀ ha₂_sd hb₂ ha₂b₂
    obtain ⟨ha₂, ha₂_n0⟩ := Finset.mem_sdiff.mp ha₂_sd
    rw [acyclicOn_iff_no_dirCycle_in]
    intro cy hcy hcy_sub
    have ha₀_ne_a₂ : a₀ ≠ a₂ := fun h => ha₂_n0 (h ▸ ha₀)
    have ha₀_ne_b₂ : a₀ ≠ b₂ := fun h => Finset.disjoint_left.mp ctx.A₂_disj_B₂ (hA₀_sub ha₀) (h ▸ hb₂)
    have ha₂_ne_b₂ : a₂ ≠ b₂ := fun h => Finset.disjoint_left.mp ctx.A₂_disj_B₂ ha₂ (h ▸ hb₂)
    refine ctx.hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
      hCu₁_ind.1 (ctx.Tri0 ha₀).isDirCycle (ctx.A₂B₂_tri ha₂ hb₂ ha₂b₂).isDirCycle hcy
      ?_ ?_ ?_ ?_ ?_ ?_)
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases hCu₁_sub v h1 with hvS | rfl
      · rcases h2 with rfl | rfl | rfl
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (by rw [ctx.P_eq]; simp))
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (by rw [ctx.P_eq]; simp))
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (ctx.A₀_sub_W ha₀))
      · rcases h2 with h | h | h
        · exact ctx.P_distinct (fun he => ctx.h01.symm (Prod.mk.inj he).1) h
        · exact ctx.P_distinct (fun he => ctx.h01.symm (Prod.mk.inj he).1) h
        · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.A₀_sub_W ha₀)
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases hCu₁_sub v h1 with hvS | rfl
      · rcases h2 with rfl | rfl | rfl
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (by rw [ctx.P_eq]; simp))
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (ctx.A₂_sub_W ha₂))
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (ctx.B₂_sub_W hb₂))
      · rcases h2 with h | h | h
        · exact ctx.P_distinct (fun he => ctx.h12 (Prod.mk.inj he).1) h
        · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.A₂_sub_W ha₂)
        · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.B₂_sub_W hb₂)
    · intro v h1 h2; have hvW := (Finset.mem_sdiff.mp (hcy_sub v h2)).1
      rcases hCu₁_sub v h1 with hvS | rfl
      · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ hvW)
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) hvW
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
      · exact ctx.P_distinct (fun he => ctx.h02 (Prod.mk.inj he).1) h
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.A₂_sub_W ha₂)
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.B₂_sub_W hb₂)
      · exact ctx.P_distinct (fun he => ctx.h02 (Prod.mk.inj he).1) h
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.A₂_sub_W ha₂)
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.B₂_sub_W hb₂)
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h.symm ▸ ctx.A₀_sub_W ha₀)
      · exact ha₀_ne_a₂ h
      · exact ha₀_ne_b₂ h
    · intro v h1 h2; obtain ⟨hvW, hv_not⟩ := Finset.mem_sdiff.mp (hcy_sub v h2)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) hvW
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) hvW
      · exact hv_not (by simp)
    · intro v h1 h2; obtain ⟨hvW, hv_not⟩ := Finset.mem_sdiff.mp (hcy_sub v h2)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) hvW
      · exact hv_not (by simp)
      · exact hv_not (by simp)
  -- Fix an initial pair `a₂ ∈ A₂ \ A₀, b₂ ∈ B₂` (`a₂ → b₂`) and show `A₀` is an induced cycle `K₀`.
  obtain ⟨a₂, ha₂_sd⟩ := hA₂_ne
  obtain ⟨ha₂, ha₂_n0⟩ := Finset.mem_sdiff.mp ha₂_sd
  obtain ⟨b₂, hb₂, ha₂b₂⟩ := ctx.A₂_partner ha₂
  obtain ⟨c0, hc0, hc0A⟩ := ctx.hC.occSet_has_cycle ctx.hCE ctx.ha₀
  obtain ⟨K₀, hK₀_ind, hK₀_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc0
  have hK₀_eq : K₀.toFinset = ctx.A₀ := Finset.Subset.antisymm
    (fun v hv => hc0A v (hK₀_sub v (List.mem_toFinset.mp hv))) fun a₀ ha₀ => by
    by_contra ha₀_notK
    refine acyclicOn_iff_no_dirCycle_in.mp (hW_tri_acyc ha₀ ha₂_sd hb₂ ha₂b₂) K₀ hK₀_ind.1 fun v hv => ?_
    have hv0 : v ∈ ctx.A₀ := hc0A v (hK₀_sub v hv)
    refine Finset.mem_sdiff.mpr ⟨ctx.A₀_sub_W hv0, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => ha₀_notK (List.mem_toFinset.mpr (h ▸ hv)),
           fun h => ha₂_n0 (h ▸ hv0),
           fun h => Finset.disjoint_left.mp ctx.A₂_disj_B₂ (hA₀_sub hv0) (h ▸ hb₂)⟩
  have hL0_3 : 3 ≤ K₀.length := oriented_dicycle_length_ge_three ctx.hCE.oriented hK₀_ind.1
  have hpos0 : 0 < K₀.length := by omega
  -- Reusable sink anatomy on `D_ab := W \ (A₀ ∪ {a, b})` for ANY `a ∈ A₂ \ A₀, b ∈ B₂, a → b`.
  have hD_sink_spec : ∀ {a b : Fin N} (ha_sd : a ∈ ctx.A₂ \ ctx.A₀) (hb : b ∈ ctx.B₂) (hab : H.adj a b),
      let D' := W \ (ctx.A₀ ∪ {a, b})
      AcyclicOn H D' ∧
      (∀ (iw : ℕ) (hiw : iw < K₀.length), ∃ y ∈ D', H.adj (K₀[iw]'hiw) y) ∧
      (∀ (iw : ℕ) (hiw : iw < K₀.length) {y s : Fin N} (hy : y ∈ D') (hs : s ∈ D'),
        H.adj (K₀[iw]'hiw) y → (H.induce D').Reaches ⟨y, hy⟩ ⟨s, hs⟩ →
        (∀ u ∈ D', ¬ H.adj s u) →
        (W.filter fun u => H.adj s u) = {K₀[(iw + 1) % K₀.length]'(Nat.mod_lt _ hpos0), a, b}) := by
    intro a b ha_sd hb hab
    dsimp only
    let D' := W \ (ctx.A₀ ∪ {a, b})
    have ha0_any : K₀[0]'(by omega) ∈ ctx.A₀ := hK₀_eq ▸ List.mem_toFinset.mpr (List.getElem_mem _)
    have hD'_acyc : AcyclicOn H D' := acyclicOn_subset (fun v hv => by
      obtain ⟨hvW, hvn⟩ := Finset.mem_sdiff.mp hv
      refine Finset.mem_sdiff.mpr ⟨hvW, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hvn (Finset.mem_union_left _ (h ▸ ha0_any)),
             fun h => hvn (Finset.mem_union_right _ (by simp [h])),
             fun h => hvn (Finset.mem_union_right _ (by simp [h]))⟩)
      (hW_tri_acyc ha0_any ha_sd hb hab)
    have hex_exit : ∀ (iw : ℕ) (hiw : iw < K₀.length), ∃ y ∈ D', H.adj (K₀[iw]'hiw) y := by
      intro iw hiw
      have hw0 : K₀[iw]'hiw ∈ ctx.A₀ := hK₀_eq ▸ List.mem_toFinset.mpr (List.getElem_mem hiw)
      have hdeg4 : (W.filter fun u => H.adj (K₀[iw]'hiw) u).card = 4 :=
        (ctx.A₂_inter_A₀_deg4_and_miss hw0 (hA₀_sub hw0)).1
      have hA₀_le1 : (ctx.A₀.filter fun u => H.adj (K₀[iw]'hiw) u).card ≤ 1 := by
        have hsub : (ctx.A₀.filter fun u => H.adj (K₀[iw]'hiw) u) ⊆
            {K₀[(iw + 1) % K₀.length]'(Nat.mod_lt _ hpos0)} := by
          intro u hu; obtain ⟨hu0, hwu⟩ := Finset.mem_filter.mp hu
          obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hK₀_eq.symm ▸ hu0))
          have heq := hK₀_ind.2 iw iu hiw hiu hwu
          simp only [Finset.mem_singleton]; congr 1
        exact (Finset.card_le_card hsub).trans (by simp)
      have hsubW : (W.filter fun u => H.adj (K₀[iw]'hiw) u) ⊆
          (ctx.A₀.filter fun u => H.adj (K₀[iw]'hiw) u) ∪ ({a, b} : Finset (Fin N)) ∪
          (D'.filter fun u => H.adj (K₀[iw]'hiw) u) := by
        intro u hu; obtain ⟨huW, hwu⟩ := Finset.mem_filter.mp hu
        by_cases hu0 : u ∈ ctx.A₀
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu0, hwu⟩))
        · by_cases huab : u ∈ ({a, b} : Finset (Fin N))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ huab)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huW, by
              simp only [Finset.mem_union, not_or]; exact ⟨hu0, huab⟩⟩, hwu⟩)
      have hle := (Finset.card_le_card hsubW).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)) _))
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (D'.filter fun u => H.adj (K₀[iw]'hiw) u).card by omega)
      exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
    refine ⟨hD'_acyc, hex_exit, fun iw hiw y s hy hs hwy hreach hsink => ?_⟩
    obtain ⟨p', hp'⟩ := reaches_iff_exists_dirPath.mp hreach
    let p := p'.map Subtype.val
    obtain ⟨hp, hpD⟩ := lift_dirPath_from_induce hp'
    let wsucc := K₀[(iw + 1) % K₀.length]'(Nat.mod_lt _ hpos0)
    have hsub3 : (W.filter fun u => H.adj s u) ⊆ {wsucc, a, b} := by
      intro u hu; obtain ⟨huW, hsu⟩ := Finset.mem_filter.mp hu
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases huab : u = a ∨ u = b
      · rcases huab with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
      · push Not at huab
        have hu0 : u ∈ ctx.A₀ := by
          by_contra hun0
          exact hsink u (Finset.mem_sdiff.mpr ⟨huW, by simp [hun0, huab.1, huab.2]⟩) hsu
        left
        obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hK₀_eq.symm ▸ hu0))
        by_contra hne_u
        have hiu_ne : iu ≠ (iw + 1) % K₀.length := fun h => hne_u (by simp only [wsucc]; congr 1)
        obtain ⟨hseg, _, _, hseg_sub, hseg_miss⟩ := cycleSegIdx_spec hK₀_ind.1 hiu hiw
        let seg := cycleSegIdx K₀ hpos0 iu ((iw + K₀.length - iu) % K₀.length)
        have hdisj_sp : ∀ v : Fin N, v ∈ seg → v ∉ p := fun v hv1 hv2 =>
          (Finset.mem_sdiff.mp (hpD v hv2)).2 (Finset.mem_union_left _ (hK₀_eq ▸ List.mem_toFinset.mpr (hseg_sub v hv1)))
        have hCmix : IsDirCycle H (seg ++ p) := isDirCycle_append_paths hseg hp hwy hsu hdisj_sp
        have hwsucc_not : wsucc ∉ seg ++ p := fun hm => by
          rcases List.mem_append.mp hm with h1 | h2
          · exact (hseg_miss.mpr hiu_ne) h1
          · exact (Finset.mem_sdiff.mp (hpD _ h2)).2 (Finset.mem_union_left _ (hK₀_eq ▸ List.mem_toFinset.mpr (List.getElem_mem _)))
        have hwsucc_A₀ : wsucc ∈ ctx.A₀ := hK₀_eq ▸ List.mem_toFinset.mpr (List.getElem_mem (Nat.mod_lt _ hpos0))
        refine acyclicOn_iff_no_dirCycle_in.mp (hW_tri_acyc hwsucc_A₀ ha_sd hb hab)
          (seg ++ p) hCmix fun v hv => Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · rcases List.mem_append.mp hv with h1 | h2
          · exact ctx.A₀_sub_W (hK₀_eq ▸ List.mem_toFinset.mpr (hseg_sub v h1))
          · exact (Finset.mem_sdiff.mp (hpD v h2)).1
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => hwsucc_not (h ▸ hv), fun h => ?_, fun h => ?_⟩
          · rcases List.mem_append.mp hv with h1 | h2
            · exact (Finset.mem_sdiff.mp ha_sd).2 (h ▸ hK₀_eq ▸ List.mem_toFinset.mpr (hseg_sub v h1))
            · exact (Finset.mem_sdiff.mp (hpD v h2)).2 (Finset.mem_union_right _ (by simp [h]))
          · rcases List.mem_append.mp hv with h1 | h2
            · exact Finset.disjoint_left.mp ctx.A₂_disj_B₂ (hA₀_sub (hK₀_eq ▸ List.mem_toFinset.mpr (hseg_sub v h1))) (h ▸ hb)
            · exact (Finset.mem_sdiff.mp (hpD v h2)).2 (Finset.mem_union_right _ (by simp [h]))
    have hcard3 : ({wsucc, a, b} : Finset (Fin N)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    have hge3 : 3 ≤ (W.filter fun u => H.adj s u).card := hδ3 s (Finset.mem_sdiff.mp hs).1
    dsimp only [wsucc] at hcard3
    exact Finset.eq_of_subset_of_card_le hsub3 (by omega)
  -- Apply `hD_sink_spec` to `(a₂, b₂)` -> get `D'` and one sink `s_w ∈ D'` for each `iw : Fin K₀.length`.
  obtain ⟨hD'_acyc, hD'_exit, hD'_spec⟩ := hD_sink_spec ha₂_sd hb₂ ha₂b₂
  let D' := W \ (ctx.A₀ ∪ {a₂, b₂})
  have hex_sink : ∀ iw : Fin K₀.length, ∃ y ∈ D', ∃ s ∈ D',
      H.adj (K₀[iw.1]'iw.2) y ∧
      (∀ (hy : y ∈ D') (hs : s ∈ D'), (H.induce D').Reaches ⟨y, hy⟩ ⟨s, hs⟩) ∧
      (∀ u ∈ D', ¬ H.adj s u) := by
    intro iw
    obtain ⟨y, hy, hwy⟩ := hD'_exit iw.1 iw.2
    obtain ⟨s, hs, hreach, hsink, _⟩ := exists_sink_reachable_in_acyclic hD'_acyc hy
    exact ⟨y, hy, s, hs, hwy, fun _ _ => hreach, hsink⟩
  choose yF hyF sF hsF hwyF hreachF hsinkF using hex_sink
  -- Distinct `iw₁ ≠ iw₂` cannot share ANY vertex reachable in `D'`.
  have hreach_disj : ∀ {iw₁ iw₂ : Fin K₀.length}, iw₁ ≠ iw₂ →
      ∀ {x : Fin N} (hx : x ∈ D'),
        (H.induce D').Reaches ⟨yF iw₁, hyF iw₁⟩ ⟨x, hx⟩ →
        ¬ (H.induce D').Reaches ⟨yF iw₂, hyF iw₂⟩ ⟨x, hx⟩ := by
    intro iw₁ iw₂ hne x hx hr1 hr2
    obtain ⟨s, hs, hxs, hsink, _⟩ := exists_sink_reachable_in_acyclic hD'_acyc hx
    have h1 := hD'_spec iw₁.1 iw₁.2 (hyF iw₁) hs (hwyF iw₁) (hr1.trans hxs) hsink
    have h2 := hD'_spec iw₂.1 iw₂.2 (hyF iw₂) hs (hwyF iw₂) (hr2.trans hxs) hsink
    have hmem : K₀[(iw₁.1 + 1) % K₀.length]'(Nat.mod_lt _ hpos0) ∈
        ({K₀[(iw₂.1 + 1) % K₀.length]'(Nat.mod_lt _ hpos0), a₂, b₂} : Finset (Fin N)) := by
      rw [← h2, h1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with heq | ha_eq | hb_eq
    · have hfin := List.nodup_iff_injective_getElem.mp hK₀_ind.1.choose_spec.1
        (a₁ := ⟨(iw₁.1 + 1) % K₀.length, Nat.mod_lt _ hpos0⟩)
        (a₂ := ⟨(iw₂.1 + 1) % K₀.length, Nat.mod_lt _ hpos0⟩) heq
      exact hne (Fin.ext ((mod_succ_eq_iff iw₁.2 iw₂.2).mp (congrArg Fin.val hfin)))
    · exact ha₂_n0 (ha_eq ▸ hK₀_eq ▸ List.mem_toFinset.mpr (List.getElem_mem _))
    · exact Finset.disjoint_left.mp ctx.A₂_disj_B₂ (hA₀_sub (hK₀_eq ▸ List.mem_toFinset.mpr (List.getElem_mem _))) (hb_eq ▸ hb₂)
  have hsF_inj : Function.Injective sF := fun i₁ i₂ heq => by
    by_contra hne
    have hsub : (⟨sF i₂, hsF i₂⟩ : {v : Fin N // v ∈ D'}) = ⟨sF i₁, hsF i₁⟩ := Subtype.ext heq.symm
    exact hreach_disj hne (hsF i₁) (hreachF i₁ (hyF i₁) (hsF i₁))
      (hsub ▸ hreachF i₂ (hyF i₂) (hsF i₂))
  -- No sink `sF iw₀` can lie in `A₂`.
  have hsF_notA₂ : ∀ iw₀ : Fin K₀.length, sF iw₀ ∉ ctx.A₂ := by
    intro iw₀ hsA₂
    have hs_sd : sF iw₀ ∈ ctx.A₂ \ ctx.A₀ := Finset.mem_sdiff.mpr
      ⟨hsA₂, fun h0 => (Finset.mem_sdiff.mp (hsF iw₀)).2 (Finset.mem_union_left _ h0)⟩
    have hs_b₂ : H.adj (sF iw₀) b₂ := by
      have heq := hD'_spec iw₀.1 iw₀.2 (hyF iw₀) (hsF iw₀) (hwyF iw₀) (hreachF iw₀ (hyF iw₀) (hsF iw₀)) (hsinkF iw₀)
      have hm : b₂ ∈ (W.filter fun u => H.adj (sF iw₀) u) := by rw [heq]; simp
      exact (Finset.mem_filter.mp hm).2
    obtain ⟨hD''_acyc, _, hD''_spec⟩ := hD_sink_spec hs_sd hb₂ hs_b₂
    let D'' := W \ (ctx.A₀ ∪ {sF iw₀, b₂})
    have ha₂_in_D'' : a₂ ∈ D'' := Finset.mem_sdiff.mpr ⟨ctx.A₂_sub_W ha₂, by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ha₂_n0, fun h => (Finset.mem_sdiff.mp (hsF iw₀)).2 (Finset.mem_union_right _ (by simp [h])),
        fun h => Finset.disjoint_left.mp ctx.A₂_disj_B₂ ha₂ (h ▸ hb₂)⟩⟩
    obtain ⟨tstar, htstar, ha₂_tstar, htsink, _⟩ := exists_sink_reachable_in_acyclic hD''_acyc ha₂_in_D''
    -- Pick two distinct indices `iw₁, iw₂ ≠ iw₀` (possible since `K₀.length ≥ 3`).
    have hex_pair : ∃ iw₁ iw₂ : Fin K₀.length, iw₁ ≠ iw₀ ∧ iw₂ ≠ iw₀ ∧ iw₁ ≠ iw₂ := by
      have hcard3 : 2 ≤ (Finset.univ.erase iw₀ : Finset (Fin K₀.length)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨i1, hi1, i2, hi2, h12⟩ := Finset.one_lt_card.mp (show 1 < (Finset.univ.erase iw₀).card by omega)
      exact ⟨i1, i2, (Finset.mem_erase.mp hi1).1, (Finset.mem_erase.mp hi2).1, h12⟩
    obtain ⟨iw₁, iw₂, h10, h20, h12⟩ := hex_pair
    -- Any `iw ≠ iw₀` reaches `tstar` inside `D''` via `yF iw ⇝_{D'} sF iw → a₂ ⇝_{D''} tstar`.
    have hreach_D'' : ∀ iw : Fin K₀.length, iw ≠ iw₀ →
        ∃ hy'' : yF iw ∈ D'', (H.induce D'').Reaches ⟨yF iw, hy''⟩ ⟨tstar, htstar⟩ := by
      intro iw hne0
      have hno_hit : ∀ x : {v : Fin N // v ∈ D'}, (H.induce D').Reaches ⟨yF iw, hyF iw⟩ x → x.1 ∈ D'' := by
        intro x hrx
        have hxne : x.1 ≠ sF iw₀ := fun h => by
          have hsub : x = ⟨sF iw₀, hsF iw₀⟩ := Subtype.ext h
          exact hreach_disj hne0 (hsF iw₀) (hsub ▸ hrx) (hreachF iw₀ (hyF iw₀) (hsF iw₀))
        obtain ⟨hxW, hxn⟩ := Finset.mem_sdiff.mp x.2
        refine Finset.mem_sdiff.mpr ⟨hxW, ?_⟩
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hxn ⊢
        exact ⟨hxn.1, hxne, hxn.2.2⟩
      have htr : ∀ {a b : {v : Fin N // v ∈ D'}} (hra : (H.induce D').Reaches ⟨yF iw, hyF iw⟩ a)
          (hab : (H.induce D').Reaches a b),
          (H.induce D'').Reaches ⟨a.1, hno_hit a hra⟩ ⟨b.1, hno_hit b (hra.trans hab)⟩ := by
        intro a b hra hab
        induction hab using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | @head u v huv hvb ih =>
          have hrv : (H.induce D').Reaches ⟨yF iw, hyF iw⟩ v := hra.trans (Relation.ReflTransGen.single huv)
          have huv'' : (H.induce D'').adj ⟨u.1, hno_hit u hra⟩ ⟨v.1, hno_hit v hrv⟩ := huv
          exact Relation.ReflTransGen.head huv'' (ih hrv)
      have hy'' : yF iw ∈ D'' := hno_hit ⟨yF iw, hyF iw⟩ Relation.ReflTransGen.refl
      have hys'' : (H.induce D'').Reaches ⟨yF iw, hy''⟩ ⟨sF iw, hno_hit ⟨sF iw, hsF iw⟩ (hreachF iw (hyF iw) (hsF iw))⟩ :=
        htr Relation.ReflTransGen.refl (hreachF iw (hyF iw) (hsF iw))
      have hs_a₂ : H.adj (sF iw) a₂ := by
        have heq := hD'_spec iw.1 iw.2 (hyF iw) (hsF iw) (hwyF iw) (hreachF iw (hyF iw) (hsF iw)) (hsinkF iw)
        have hm : a₂ ∈ (W.filter fun u => H.adj (sF iw) u) := by rw [heq]; simp
        exact (Finset.mem_filter.mp hm).2
      have hs_a₂' : (H.induce D'').adj
          ⟨sF iw, hno_hit ⟨sF iw, hsF iw⟩ (hreachF iw (hyF iw) (hsF iw))⟩ ⟨a₂, ha₂_in_D''⟩ := hs_a₂
      exact ⟨hy'', hys''.trans ((Relation.ReflTransGen.single hs_a₂').trans ha₂_tstar)⟩
    obtain ⟨hy1'', hr1''⟩ := hreach_D'' iw₁ h10
    obtain ⟨hy2'', hr2''⟩ := hreach_D'' iw₂ h20
    have h1 := hD''_spec iw₁.1 iw₁.2 hy1'' htstar (hwyF iw₁) hr1'' htsink
    have h2 := hD''_spec iw₂.1 iw₂.2 hy2'' htstar (hwyF iw₂) hr2'' htsink
    have hmem : K₀[(iw₁.1 + 1) % K₀.length]'(Nat.mod_lt _ hpos0) ∈
        ({K₀[(iw₂.1 + 1) % K₀.length]'(Nat.mod_lt _ hpos0), sF iw₀, b₂} : Finset (Fin N)) := by
      rw [← h2, h1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with heq | hs_eq | hb_eq
    · have hfin := List.nodup_iff_injective_getElem.mp hK₀_ind.1.choose_spec.1
        (a₁ := ⟨(iw₁.1 + 1) % K₀.length, Nat.mod_lt _ hpos0⟩)
        (a₂ := ⟨(iw₂.1 + 1) % K₀.length, Nat.mod_lt _ hpos0⟩) heq
      exact h12 (Fin.ext ((mod_succ_eq_iff iw₁.2 iw₂.2).mp (congrArg Fin.val hfin)))
    · exact (Finset.mem_sdiff.mp (hsF iw₀)).2 (Finset.mem_union_left _ (hs_eq ▸ hK₀_eq ▸ List.mem_toFinset.mpr (List.getElem_mem _)))
    · exact Finset.disjoint_left.mp ctx.A₂_disj_B₂ (hA₀_sub (hK₀_eq ▸ List.mem_toFinset.mpr (List.getElem_mem _))) (hb_eq ▸ hb₂)
  -- Every `sF iw` lies in `W \ A₂ ⊆ A₁` and has `d^+_W(sF iw) = 3`, hence hits `{r₀, f₀, r₁, f₂}`!
  -- Together with `b₂ ∈ B₂ ⊆ A₁` (`b₂ ∉ D'`), this gives `≥ 4` vertices in `Y` hitting `{r₀, f₀, r₁, f₂}`, contradicting Theorem 7!
  let S_sinks : Finset (Fin N) := Finset.univ.image sF
  have hb₂_notS : b₂ ∉ S_sinks := by
    intro hm; rcases Finset.mem_image.mp hm with ⟨iw, _, heq⟩
    exact (Finset.mem_sdiff.mp (hsF iw)).2 (Finset.mem_union_right _ (by simp [heq]))
  let U4 : Finset (Fin N) := insert b₂ S_sinks
  have hU4 : 4 ≤ U4.card := by
    dsimp only [U4, S_sinks]
    rw [Finset.card_insert_of_notMem hb₂_notS, Finset.card_image_of_injective _ hsF_inj,
      Finset.card_univ, Fintype.card_fin]
    omega
  let V4 : Finset (Fin N) := {ctx.r₀, ctx.f₀, ctx.r₁, ctx.f₂}
  have hV4 : 4 ≤ V4.card := by
    dsimp only [V4]
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ctx.P_distinct (fun h => (fin3_add_one_ne ctx.j₀).symm (Prod.mk.inj h).2),
                 ctx.P_distinct (fun h => ctx.h01 (Prod.mk.inj h).1),
                 ctx.P_distinct (fun h => ctx.h02 (Prod.mk.inj h).1)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ctx.P_distinct (fun h => ctx.h01 (Prod.mk.inj h).1),
                 ctx.P_distinct (fun h => ctx.h02 (Prod.mk.inj h).1)⟩),
        Finset.card_pair (ctx.P_distinct (fun h => ctx.h12 (Prod.mk.inj h).1))]
  refine minCEK4_no_K44_on_Y ctx.hCE (U := U4) (V := V4) ?_ hU4 hV4 ?_
  · intro u hu; rcases Finset.mem_insert.mp hu with rfl | huS
    · exact ctx.hC.changeVerts_onTriangle (ctx.B₂_sub_W hb₂)
    · rcases Finset.mem_image.mp huS with ⟨iw, _, rfl⟩
      exact ctx.hC.changeVerts_onTriangle (Finset.mem_sdiff.mp (hsF iw)).1
  · intro u hu x hx
    have hP_eq : P = {ctx.r₀, ctx.f₀, ctx.r₁, ctx.f₁, ctx.f₂} := ctx.P_eq
    have hW_eq : W = ctx.A₀ ∪ ctx.A₁ ∪ ctx.A₂ ∪ ctx.B₂ := ctx.W_eq
    have hP5 : P.card = 5 := ctx.P5
    have hxP : x ∈ P := by
      simp only [V4, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [hP_eq]; rcases hx with rfl | rfl | rfl | rfl <;> simp
    have hx_nef1 : x ≠ ctx.f₁ := by
      simp only [V4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ctx.P_distinct (fun h => ctx.h01 (Prod.mk.inj h).1)
      · exact ctx.P_distinct (fun h => ctx.h01 (Prod.mk.inj h).1)
      · exact ctx.P_distinct (fun h => (fin3_add_one_ne ctx.j₁).symm (Prod.mk.inj h).2)
      · exact ctx.P_distinct (fun h => ctx.h12.symm (Prod.mk.inj h).1)
    rcases Finset.mem_insert.mp hu with rfl | huS
    · exact (ctx.swap01.B₂_inter_A₀_spec hb₂ (hB₂_sub hb₂)).2.2 x hxP hx_nef1
    · rcases Finset.mem_image.mp huS with ⟨iw, _, rfl⟩
      have hsW := (Finset.mem_sdiff.mp (hsF iw)).1
      have hsA₁ : sF iw ∈ ctx.A₁ := by
        have hW := hsW; rw [hW_eq] at hW; simp only [Finset.mem_union] at hW
        rcases hW with ((h0 | h1) | h2) | hb
        · exact (hsF_notA₂ iw (hA₀_sub h0)).elim
        · exact h1
        · exact (hsF_notA₂ iw h2).elim
        · exact hB₂_sub hb
      have hdeg3 : (W.filter fun v => H.adj (sF iw) v).card = 3 := by
        have hge : 3 ≤ (W.filter fun v => H.adj (sF iw) v).card := hδ3 (sF iw) hsW
        have heq := hD'_spec iw.1 iw.2 (hyF iw) (hsF iw) (hwyF iw) (hreachF iw (hyF iw) (hsF iw)) (hsinkF iw)
        have hle : (W.filter fun v => H.adj (sF iw) v).card ≤ 3 := by
          rw [heq]; exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
        omega
      have hsum : (W.filter fun v => H.adj (sF iw) v).card + (P.filter fun v => H.adj (sF iw) v).card = 7 :=
        ctx.hC.W_outDeg_add_P_eq_seven ctx.hCE hsW
      have hsub : (P.filter fun v => H.adj (sF iw) v) ⊆ P.erase ctx.f₁ := fun v hv =>
        Finset.mem_erase.mpr ⟨fun h => ctx.hCE.oriented _ _ (ctx.Tri1 hsA₁).2.2.2.2.1
          (h ▸ (Finset.mem_filter.mp hv).2), (Finset.mem_filter.mp hv).1⟩
      have heqP : (P.filter fun v => H.adj (sF iw) v) = P.erase ctx.f₁ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem (by rw [hP_eq]; simp), hP5]; omega)
      exact (Finset.mem_filter.mp (heqP.symm ▸ Finset.mem_erase.mpr ⟨hx_nef1, hxP⟩)).2

/-- **Step 4 (Elimination of Corner 1):** `A₀ ⊆ CA₂ ∪ CB₂` and `(A₁ \ (CA₂ ∪ CB₂)).Nonempty`. -/
private lemma corner1 (ctx : P221 H C) {CA₂ CB₂ : List (Fin N)}
    (hCA₂ : IsDirCycle H CA₂) (hCB₂ : IsDirCycle H CB₂)
    (hCA₂_in : ∀ v ∈ CA₂, v ∈ ctx.A₂) (hCB₂_in : ∀ v ∈ CB₂, v ∈ ctx.B₂)
    (hA₀_sub : ctx.A₀ ⊆ ctx.A₂ ∪ ctx.B₂)
    (hB₂_sub01 : ctx.B₂ ⊆ ctx.A₀ ∪ ctx.A₁)
    (hδ3 : ∀ w ∈ changeVerts C, 3 ≤ ((changeVerts C).filter fun u => H.adj w u).card)
    (hW_r1 : ∀ w ∈ changeVerts C \ ctx.A₂, H.adj w ctx.r₁)
    (hCu₀ : (ctx.B₂ ∩ ctx.A₀).Nonempty →
      ∃ Cu : List (Fin N), IsInducedDirCycle H Cu ∧ ∀ x ∈ Cu, x ∈ outsideVerts C ∨ x = ctx.f₀)
    (hCu₁ : (ctx.B₂ ∩ ctx.A₁).Nonempty →
      ∃ Cu : List (Fin N), IsInducedDirCycle H Cu ∧ ∀ x ∈ Cu, x ∈ outsideVerts C ∨ x = ctx.f₁)
    (hC1 : (ctx.A₁ \ (CA₂.toFinset ∪ CB₂.toFinset)).Nonempty) : False := by
  set P := fixedVerts C; set W := changeVerts C; set S := outsideVerts C
  obtain ⟨a₁, ha₁_sd⟩ := hC1
  obtain ⟨ha₁, ha₁_notC⟩ := Finset.mem_sdiff.mp ha₁_sd
  -- `(T₁(a₁), CA₂, CB₂)` forces `S ∪ {r₀, f₀, f₂}` acyclic.
  have hAcyc0 : AcyclicOn H (S ∪ {ctx.r₀, ctx.f₀, ctx.f₂}) := by
    rw [acyclicOn_iff_no_dirCycle_in]; intro cy hcy hcy_sub
    refine ctx.hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
      (ctx.Tri1 ha₁).isDirCycle hCA₂ hCB₂ hcy ?_ ?_ ?_ ?_ ?_ ?_)
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (ctx.A₂_sub_W (hCA₂_in _ h2))
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (ctx.A₂_sub_W (hCA₂_in _ h2))
      · exact ha₁_notC (Finset.mem_union_left _ (List.mem_toFinset.mpr h2))
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (ctx.B₂_sub_W (hCB₂_in _ h2))
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (ctx.B₂_sub_W (hCB₂_in _ h2))
      · exact ha₁_notC (Finset.mem_union_right _ (List.mem_toFinset.mpr h2))
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases Finset.mem_union.mp (hcy_sub v h2) with hvS | hv3
      · rcases h1 with rfl | rfl | rfl
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (by rw [ctx.P_eq]; simp))
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (by rw [ctx.P_eq]; simp))
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (ctx.A₁_sub_W ha₁))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
        rcases h1 with rfl | rfl | rfl <;> rcases hv3 with h | h | h
        · exact ctx.P_distinct (fun he => ctx.h01.symm (Prod.mk.inj he).1) h
        · exact ctx.P_distinct (fun he => ctx.h01.symm (Prod.mk.inj he).1) h
        · exact ctx.P_distinct (fun he => ctx.h12 (Prod.mk.inj he).1) h
        · exact ctx.P_distinct (fun he => ctx.h01.symm (Prod.mk.inj he).1) h
        · exact ctx.P_distinct (fun he => ctx.h01.symm (Prod.mk.inj he).1) h
        · exact ctx.P_distinct (fun he => ctx.h12 (Prod.mk.inj he).1) h
        · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.A₁_sub_W ha₁)
        · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.A₁_sub_W ha₁)
        · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.A₁_sub_W ha₁)
    · exact fun v h1 h2 => Finset.disjoint_left.mp ctx.A₂_disj_B₂ (hCA₂_in v h1) (hCB₂_in v h2)
    · intro v h1 h2; rcases Finset.mem_union.mp (hcy_sub v h2) with hvS | hv3
      · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (ctx.A₂_sub_W (hCA₂_in v h1)))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
        rcases hv3 with rfl | rfl | rfl <;> exact ctx.P_notW (by rw [ctx.P_eq]; simp) (ctx.A₂_sub_W (hCA₂_in _ h1))
    · intro v h1 h2; rcases Finset.mem_union.mp (hcy_sub v h2) with hvS | hv3
      · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (ctx.B₂_sub_W (hCB₂_in v h1)))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
        rcases hv3 with rfl | rfl | rfl <;> exact ctx.P_notW (by rw [ctx.P_eq]; simp) (ctx.B₂_sub_W (hCB₂_in _ h1))
  -- Hence `B₂ ∩ A₀ = ∅`, `B₂ ⊆ A₁`, `A₀ ⊆ A₂`, and `Cu₁` exists!
  have hB₂_disj0 : Disjoint ctx.B₂ ctx.A₀ := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    obtain ⟨Cu₀, hCu₀_ind, hCu₀_sub⟩ := hCu₀ (Finset.nonempty_iff_ne_empty.mpr hne)
    exact acyclicOn_iff_no_dirCycle_in.mp hAcyc0 Cu₀ hCu₀_ind.1 fun x hx => by
      rcases hCu₀_sub x hx with hS | rfl
      · exact Finset.mem_union_left _ hS
      · exact Finset.mem_union_right _ (by simp)
  have hB₂_sub1 : ctx.B₂ ⊆ ctx.A₁ := fun b hb => by
    rcases Finset.mem_union.mp (hB₂_sub01 hb) with h0 | h1
    · exact (Finset.disjoint_left.mp hB₂_disj0 hb h0).elim
    · exact h1
  have hA₀_sub2 : ctx.A₀ ⊆ ctx.A₂ := fun a ha => by
    rcases Finset.mem_union.mp (hA₀_sub ha) with h2 | hb
    · exact h2
    · exact (Finset.disjoint_left.mp hB₂_disj0 hb ha).elim
  have hB₂A₁_ne : (ctx.B₂ ∩ ctx.A₁).Nonempty := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < ctx.B₂.card by have := ctx.B₂_ge3; omega)
    exact ⟨b, Finset.mem_inter.mpr ⟨hb, hB₂_sub1 hb⟩⟩
  obtain ⟨Cu₁, hCu₁_ind, hCu₁_sub⟩ := hCu₁ hB₂A₁_ne
  by_cases hA₂_ne : (ctx.A₂ \ ctx.A₀).Nonempty
  · exact ctx.sink_reach_contra hB₂_sub1 hA₀_sub2 hδ3 hCu₁_ind hCu₁_sub hA₂_ne
  · -- `A₂ = A₀`: `S ⊬ A₀`, so `U(r₀, f₀, w) ∩ W` (`≥ 4` in `W \ A₂`) hits `{r₀, f₀, w, r₁}` -> Theorem 7!
    have hA₂_eq0 : ctx.A₂ = ctx.A₀ := Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hA₂_ne)) hA₀_sub2
    obtain ⟨w, hw0⟩ := Finset.card_pos.mp (show 0 < ctx.A₀.card by have := ctx.A₀_ge3; omega)
    have hnoS_w : ∀ u ∈ S, ¬ H.adj u w := fun u huS huw => by
      obtain ⟨_, _, _, _, _, _, _, Cu, hCu_ind, _, hCu_sub⟩ :=
        ctx.hC.earliest_arc_S_to_W ctx.hCE (ctx.A₀_sub_W hw0) ⟨u, huS, huw⟩
      have hmiss := (ctx.A₂_inter_A₀_deg4_and_miss hw0 (hA₀_sub2 hw0)).2
      exact acyclicOn_iff_no_dirCycle_in.mp hAcyc0 Cu hCu_ind.1 fun x hx => by
        rcases Finset.mem_union.mp (hCu_sub x hx) with hS | hP
        · exact Finset.mem_union_left _ hS
        · rw [hmiss] at hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
          rcases hP with rfl | rfl <;> exact Finset.mem_union_right _ (by simp)
    let U := univPreds H {ctx.r₀, ctx.f₀, w}
    have hU5 : 5 ≤ U.card := minCEK4_univPreds_triangle_ge_five ctx.hCE (ctx.Tri0 hw0)
    have hU_sub : U ⊆ insert ctx.f₂ (U ∩ W) := fun z hz => by
      have hzf₀ := (mem_univPreds_iff.mp hz) ctx.f₀ (by simp)
      have hzw := (mem_univPreds_iff.mp hz) w (by simp)
      by_cases hzW : z ∈ W
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hz, hzW⟩)
      · by_cases hzP : z ∈ P
        · have hm : z ∈ P \ outNeighbors H w :=
            Finset.mem_sdiff.mpr ⟨hzP, fun h => ctx.hCE.oriented _ _ hzw (mem_outNeighbors_iff.mp h)⟩
          have hmissP : P \ outNeighbors H w = {ctx.f₀, ctx.f₂} :=
            (ctx.A₂_inter_A₀_deg4_and_miss hw0 (hA₀_sub2 hw0)).2
          rw [hmissP] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact (H.loopless _ hzf₀).elim
          · exact Finset.mem_insert_self _ _
        · exact (hnoS_w z (mem_outsideVerts_of_not_mem hzP hzW) hzw).elim
    have hUW4 : 4 ≤ (U ∩ W).card := by
      have hle := (Finset.card_le_card hU_sub).trans (Finset.card_insert_le _ _); omega
    let V4 : Finset (Fin N) := {ctx.r₀, ctx.f₀, w, ctx.r₁}
    have hV4 : 4 ≤ V4.card := by
      dsimp only [V4]
      rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨ctx.P_distinct (fun h => (fin3_add_one_ne ctx.j₀).symm (Prod.mk.inj h).2),
                   fun h => ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.A₀_sub_W hw0),
                   ctx.P_distinct (fun h => ctx.h01 (Prod.mk.inj h).1)⟩),
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.A₀_sub_W hw0),
                   ctx.P_distinct (fun h => ctx.h01 (Prod.mk.inj h).1)⟩),
          Finset.card_pair (fun h => ctx.P_notW (by rw [ctx.P_eq]; simp) (h.symm ▸ ctx.A₀_sub_W hw0))]
    refine minCEK4_no_K44_on_Y ctx.hCE (U := U ∩ W) (V := V4)
      (fun z hz => ctx.hC.changeVerts_onTriangle (Finset.mem_inter.mp hz).2) hUW4 hV4 fun z hz x hx => ?_
    obtain ⟨hzU, hzW⟩ := Finset.mem_inter.mp hz
    simp only [V4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (mem_univPreds_iff.mp hzU) ctx.r₀ (by simp)
    · exact (mem_univPreds_iff.mp hzU) ctx.f₀ (by simp)
    · exact (mem_univPreds_iff.mp hzU) x (by simp)
    · have hzn2 : z ∉ ctx.A₂ := fun hz2 =>
        ctx.hCE.oriented _ _ (ctx.Tri0 (hA₂_eq0 ▸ hz2)).2.2.2.2.1 ((mem_univPreds_iff.mp hzU) ctx.f₀ (by simp))
      exact hW_r1 z (Finset.mem_sdiff.mpr ⟨hzW, hzn2⟩)

/-- **Step 5 Subcase 2A:** `W = A₂ ∪ B₂`, `Disjoint A₀ A₁`, `B₂ ⊆ A₁`, `Cu₁ ⊆ S ∪ {f₁}`. -/
private lemma corner2_sub2A (ctx : P221 H C)
    (hW2B : changeVerts C = ctx.A₂ ∪ ctx.B₂) (hA₀₁_disj : Disjoint ctx.A₀ ctx.A₁)
    (hB₂_sub1 : ctx.B₂ ⊆ ctx.A₁)
    (hδ3 : ∀ w ∈ changeVerts C, 3 ≤ ((changeVerts C).filter fun u => H.adj w u).card)
    {Cu₁ : List (Fin N)} (hCu₁_ind : IsInducedDirCycle H Cu₁)
    (hCu₁_sub : ∀ x ∈ Cu₁, x ∈ outsideVerts C ∨ x = ctx.f₁) : False := by
  set W := changeVerts C
  have hA₀_sub2 : ctx.A₀ ⊆ ctx.A₂ := fun a ha => by
    have haW : a ∈ W := ctx.A₀_sub_W ha; rw [hW2B] at haW
    rcases Finset.mem_union.mp haW with h2 | hb
    · exact h2
    · exact (Finset.disjoint_left.mp hA₀₁_disj ha (hB₂_sub1 hb)).elim
  by_cases hA₂_ne : (ctx.A₂ \ ctx.A₀).Nonempty
  · exact ctx.sink_reach_contra hB₂_sub1 hA₀_sub2 hδ3 hCu₁_ind hCu₁_sub hA₂_ne
  · -- `A₂ = A₀` and `B₂ = A₁` (size `3`, a directed triangle `(b₀, b₁, b₂)`!).
    have hA₂_eq0 : ctx.A₂ = ctx.A₀ := Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hA₂_ne)) hA₀_sub2
    have hB₂_card3 : ctx.B₂.card = 3 := by
      have hge := ctx.B₂_ge3
      have hle : (ctx.B₂ ∩ ctx.A₁).card ≤ 3 := ctx.swap01.B₂_inter_A₀_le3
      have heq : ctx.B₂ ∩ ctx.A₁ = ctx.B₂ := Finset.inter_eq_left.mpr hB₂_sub1
      rw [heq] at hle; omega
    obtain ⟨cB, hcB, hcB_in⟩ := ctx.hC.occSet_has_cycle ctx.hCE ctx.hb₂
    have hcB_len3 : cB.length = 3 := by
      have hge := oriented_dicycle_length_ge_three ctx.hCE.oriented hcB
      have hle := Finset.card_le_card (show cB.toFinset ⊆ ctx.B₂ from fun v hv => hcB_in v (List.mem_toFinset.mp hv))
      rw [List.toFinset_card_of_nodup hcB.choose_spec.1, hB₂_card3] at hle; omega
    let b₀ := cB[0]'(by omega); let b₁ := cB[1]'(by omega); let b₂ := cB[2]'(by omega)
    have hb₀B : b₀ ∈ ctx.B₂ := hcB_in _ (List.getElem_mem _)
    have hb₁B : b₁ ∈ ctx.B₂ := hcB_in _ (List.getElem_mem _)
    have hb₂B : b₂ ∈ ctx.B₂ := hcB_in _ (List.getElem_mem _)
    have hb₁₂_adj : H.adj b₁ b₂ := by
      have h := dicycle_adj_succ hcB 1 (by omega)
      simpa [Nat.mod_eq_of_lt (by omega : 2 < cB.length), b₁, b₂] using h
    have hb_eq : ctx.B₂ = {b₀, b₁, b₂} := by
      have hsub : cB.toFinset ⊆ ctx.B₂ := fun v hv => hcB_in v (List.mem_toFinset.mp hv)
      have heq : cB.toFinset = ctx.B₂ := Finset.eq_of_subset_of_card_le hsub
        (by rw [List.toFinset_card_of_nodup hcB.choose_spec.1, hcB_len3, hB₂_card3])
      rw [← heq]; ext v; simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hv; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
        have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk3 with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl) <;> exact List.getElem_mem _
    have hb_ne01 : b₀ ≠ b₁ := fun h => by
      have hfin := List.nodup_iff_injective_getElem.mp hcB.choose_spec.1 (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) h
      simp at hfin
    have hb_ne02 : b₀ ≠ b₂ := fun h => by
      have hfin := List.nodup_iff_injective_getElem.mp hcB.choose_spec.1 (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, by omega⟩) h
      simp at hfin
    have hb_ne12 : b₁ ≠ b₂ := fun h => by
      have hfin := List.nodup_iff_injective_getElem.mp hcB.choose_spec.1 (a₁ := ⟨1, by omega⟩) (a₂ := ⟨2, by omega⟩) h
      simp at hfin
    obtain ⟨a₂, ha₂, ha₂b₀⟩ := ctx.B₂_partner hb₀B
    have ha₂_0 : a₂ ∈ ctx.A₀ := hA₂_eq0 ▸ ha₂
    -- Pick two distinct `a₀, a₀' ∈ A₀.erase a₂` (`|A₀| ≥ 3`).
    obtain ⟨a₀, ha₀_er, a₀', ha₀'_er, ha_ne⟩ := Finset.one_lt_card.mp (by
      rw [Finset.card_erase_of_mem ha₂_0]; have := ctx.A₀_ge3; omega)
    have hpin_b₂ : ∀ a ∈ ctx.A₀.erase a₂, (W.filter fun u => H.adj b₂ u) = {a, a₂, b₀} := by
      intro a ha_er
      obtain ⟨ha_nea₂, ha0⟩ := Finset.mem_erase.mp ha_er
      have hacyc : AcyclicOn H (W \ {a, a₂, b₀}) := by
        rw [acyclicOn_iff_no_dirCycle_in]; intro cy hcy hcy_sub
        refine ctx.hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
          hCu₁_ind.1 (ctx.Tri0 ha0).isDirCycle (ctx.A₂B₂_tri ha₂ hb₀B ha₂b₀).isDirCycle hcy
          ?_ ?_ ?_ ?_ ?_ ?_)
        · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases hCu₁_sub v h1 with hvS | rfl
          · rcases h2 with rfl | rfl | rfl
            · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (by rw [ctx.P_eq]; simp))
            · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (by rw [ctx.P_eq]; simp))
            · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (ctx.A₀_sub_W ha0))
          · rcases h2 with h | h | h
            · exact ctx.P_distinct (fun he => ctx.h01.symm (Prod.mk.inj he).1) h
            · exact ctx.P_distinct (fun he => ctx.h01.symm (Prod.mk.inj he).1) h
            · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.A₀_sub_W ha0)
        · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases hCu₁_sub v h1 with hvS | rfl
          · rcases h2 with rfl | rfl | rfl
            · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (by rw [ctx.P_eq]; simp))
            · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (ctx.A₂_sub_W ha₂))
            · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (ctx.B₂_sub_W hb₀B))
          · rcases h2 with h | h | h
            · exact ctx.P_distinct (fun he => ctx.h12 (Prod.mk.inj he).1) h
            · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.A₂_sub_W ha₂)
            · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.B₂_sub_W hb₀B)
        · intro v h1 h2; have hvW := (Finset.mem_sdiff.mp (hcy_sub v h2)).1
          rcases hCu₁_sub v h1 with hvS | rfl
          · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ hvW)
          · exact ctx.P_notW (by rw [ctx.P_eq]; simp) hvW
        · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
          · exact ctx.P_distinct (fun he => ctx.h02 (Prod.mk.inj he).1) h
          · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.A₂_sub_W ha₂)
          · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.B₂_sub_W hb₀B)
          · exact ctx.P_distinct (fun he => ctx.h02 (Prod.mk.inj he).1) h
          · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.A₂_sub_W ha₂)
          · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.B₂_sub_W hb₀B)
          · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h.symm ▸ ctx.A₀_sub_W ha0)
          · exact ha_nea₂ h
          · exact Finset.disjoint_left.mp ctx.A₂_disj_B₂ (hA₀_sub2 ha0) (h ▸ hb₀B)
        · intro v h1 h2; obtain ⟨hvW, hv_not⟩ := Finset.mem_sdiff.mp (hcy_sub v h2)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl
          · exact ctx.P_notW (by rw [ctx.P_eq]; simp) hvW
          · exact ctx.P_notW (by rw [ctx.P_eq]; simp) hvW
          · exact hv_not (by simp)
        · intro v h1 h2; obtain ⟨hvW, hv_not⟩ := Finset.mem_sdiff.mp (hcy_sub v h2)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl
          · exact ctx.P_notW (by rw [ctx.P_eq]; simp) hvW
          · exact hv_not (by simp)
          · exact hv_not (by simp)
      have hb₂_in : b₂ ∈ W \ {a, a₂, b₀} := Finset.mem_sdiff.mpr ⟨ctx.B₂_sub_W hb₂B, by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => Finset.disjoint_left.mp ctx.A₂_disj_B₂ (hA₀_sub2 ha0) (h ▸ hb₂B),
               fun h => Finset.disjoint_left.mp ctx.A₂_disj_B₂ ha₂ (h ▸ hb₂B), hb_ne02.symm⟩⟩
      obtain ⟨s, hs, hsink⟩ := exists_sink_on_acyclic hacyc ⟨b₂, hb₂_in⟩
      obtain ⟨hsW, hs_not⟩ := Finset.mem_sdiff.mp hs
      have hsub3 : (W.filter fun u => H.adj s u) ⊆ {a, a₂, b₀} := fun u hu => by
        obtain ⟨huW, hsu⟩ := Finset.mem_filter.mp hu
        by_contra hun; exact hsink u (Finset.mem_sdiff.mpr ⟨huW, hun⟩) hsu
      have hcard3 : ({a, a₂, b₀} : Finset (Fin N)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      have hle3 : (W.filter fun u => H.adj s u).card ≤ 3 :=
        (Finset.card_le_card hsub3).trans hcard3
      have hge3 : 3 ≤ (W.filter fun u => H.adj s u).card := hδ3 s hsW
      have hs_notA₂ : s ∉ ctx.A₂ := fun hs2 => by
        have h4 : (W.filter fun u => H.adj s u).card = 4 :=
          (ctx.A₂_inter_A₀_deg4_and_miss (hA₂_eq0 ▸ hs2) hs2).1
        omega
      have hsB₂ : s ∈ ctx.B₂ := by
        rw [hW2B] at hsW; exact (Finset.mem_union.mp hsW).resolve_left hs_notA₂
      rw [hb_eq] at hsB₂; simp only [Finset.mem_insert, Finset.mem_singleton] at hsB₂
      have hs_eq : s = b₂ := by
        rcases hsB₂ with rfl | rfl | rfl
        · exact (hs_not (by simp)).elim
        · exact (hsink b₂ hb₂_in hb₁₂_adj).elim
        · rfl
      subst hs_eq
      exact Finset.eq_of_subset_of_card_le hsub3 (by omega)
    have h1 := hpin_b₂ a₀ ha₀_er
    have h2 := hpin_b₂ a₀' ha₀'_er
    have hm : a₀' ∈ ({a₀, a₂, b₀} : Finset (Fin N)) := by rw [← h1, h2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact ha_ne h.symm
    · exact (Finset.mem_erase.mp ha₀'_er).1 h
    · exact Finset.disjoint_left.mp ctx.A₂_disj_B₂ (hA₀_sub2 (Finset.mem_erase.mp ha₀'_er).2) (h ▸ hb₀B)

/-- **Step 5 Subcase 2B:** `W = A₂ ∪ B₂`, `Disjoint A₀ A₁`, `δ^+(W) ≥ 3`, and BOTH `Cu₀, Cu₁` exist. -/
private lemma corner2_sub2B (ctx : P221 H C)
    (hW2B : changeVerts C = ctx.A₂ ∪ ctx.B₂) (hA₀₁_disj : Disjoint ctx.A₀ ctx.A₁)
    (hδ3 : ∀ w ∈ changeVerts C, 3 ≤ ((changeVerts C).filter fun u => H.adj w u).card)
    {Cu₀ Cu₁ : List (Fin N)}
    (hCu₀_ind : IsInducedDirCycle H Cu₀) (hCu₀_sub : ∀ x ∈ Cu₀, x ∈ outsideVerts C ∨ x = ctx.f₀)
    (hCu₁_ind : IsInducedDirCycle H Cu₁) (hCu₁_sub : ∀ x ∈ Cu₁, x ∈ outsideVerts C ∨ x = ctx.f₁) :
    False := by
  set W := changeVerts C
  -- Acyclicity helper: for `c ∈ {ctx, ctx.swap01}`, given `x ∈ c.A₀, a ∈ c.A₂, b ∈ c.B₂` with `a → b`
  -- and `x ∉ {a, b}`, `W \ {x, a, b}` is acyclic.
  have hW_tri_acyc : ∀ (c : P221 H C) {Cu : List (Fin N)},
      IsInducedDirCycle H Cu → (∀ t ∈ Cu, t ∈ outsideVerts C ∨ t = c.f₁) →
      ∀ {x a b : Fin N}, x ∈ c.A₀ → a ∈ c.A₂ → b ∈ c.B₂ → H.adj a b → x ≠ a → x ≠ b →
      AcyclicOn H (W \ {x, a, b}) := by
    intro c Cu hCu_ind hCu_sub x a b hx ha hb hab hxa hxb
    rw [acyclicOn_iff_no_dirCycle_in]; intro cy hcy hcy_sub
    refine c.hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
      hCu_ind.1 (c.Tri0 hx).isDirCycle (c.A₂B₂_tri ha hb hab).isDirCycle hcy
      ?_ ?_ ?_ ?_ ?_ ?_)
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases hCu_sub v h1 with hvS | rfl
      · rcases h2 with rfl | rfl | rfl
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (by rw [c.P_eq]; simp))
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (by rw [c.P_eq]; simp))
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (c.A₀_sub_W hx))
      · rcases h2 with h | h | h
        · exact c.P_distinct (fun he => c.h01.symm (Prod.mk.inj he).1) h
        · exact c.P_distinct (fun he => c.h01.symm (Prod.mk.inj he).1) h
        · exact c.P_notW (by rw [c.P_eq]; simp) (h ▸ c.A₀_sub_W hx)
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases hCu_sub v h1 with hvS | rfl
      · rcases h2 with rfl | rfl | rfl
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (by rw [c.P_eq]; simp))
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (c.A₂_sub_W ha))
        · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (c.B₂_sub_W hb))
      · rcases h2 with h | h | h
        · exact c.P_distinct (fun he => c.h12 (Prod.mk.inj he).1) h
        · exact c.P_notW (by rw [c.P_eq]; simp) (h ▸ c.A₂_sub_W ha)
        · exact c.P_notW (by rw [c.P_eq]; simp) (h ▸ c.B₂_sub_W hb)
    · intro v h1 h2; have hvW := (Finset.mem_sdiff.mp (hcy_sub v h2)).1
      rcases hCu_sub v h1 with hvS | rfl
      · exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ hvW)
      · exact c.P_notW (by rw [c.P_eq]; simp) hvW
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
      · exact c.P_distinct (fun he => c.h02 (Prod.mk.inj he).1) h
      · exact c.P_notW (by rw [c.P_eq]; simp) (h ▸ c.A₂_sub_W ha)
      · exact c.P_notW (by rw [c.P_eq]; simp) (h ▸ c.B₂_sub_W hb)
      · exact c.P_distinct (fun he => c.h02 (Prod.mk.inj he).1) h
      · exact c.P_notW (by rw [c.P_eq]; simp) (h ▸ c.A₂_sub_W ha)
      · exact c.P_notW (by rw [c.P_eq]; simp) (h ▸ c.B₂_sub_W hb)
      · exact c.P_notW (by rw [c.P_eq]; simp) (h.symm ▸ c.A₀_sub_W hx)
      · exact hxa h
      · exact hxb h
    · intro v h1 h2; obtain ⟨hvW, hv_not⟩ := Finset.mem_sdiff.mp (hcy_sub v h2)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact c.P_notW (by rw [c.P_eq]; simp) hvW
      · exact c.P_notW (by rw [c.P_eq]; simp) hvW
      · exact hv_not (by simp)
    · intro v h1 h2; obtain ⟨hvW, hv_not⟩ := Finset.mem_sdiff.mp (hcy_sub v h2)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact c.P_notW (by rw [c.P_eq]; simp) hvW
      · exact hv_not (by simp)
      · exact hv_not (by simp)
  -- Fix disjoint cycles `C₀ ⊆ A₀` and `C₁ ⊆ A₁` and prove `W ⊆ A₀ ∪ A₁`.
  obtain ⟨C₀, hC₀, hC₀A⟩ := ctx.hC.occSet_has_cycle ctx.hCE ctx.ha₀
  obtain ⟨C₁, hC₁, hC₁A⟩ := ctx.hC.occSet_has_cycle ctx.hCE ctx.ha₁
  have harc_in_A01 : ∀ {a b : Fin N}, a ∈ ctx.A₂ → b ∈ ctx.B₂ → H.adj a b →
      a ∈ ctx.A₀ ∪ ctx.A₁ ∧ b ∈ ctx.A₀ ∪ ctx.A₁ := by
    intro a b ha hb hab
    -- `{a, b}` meets `C₀` (pick `x₁ ∈ A₁ \ {a, b}`) and meets `C₁` (pick `x₀ ∈ A₀ \ {a, b}`).
    have hhit0 : a ∈ C₀ ∨ b ∈ C₀ := by
      by_contra hno; push Not at hno
      have hex1 : (ctx.A₁ \ {a, b}).Nonempty := Finset.card_pos.mp (by
        have h1 := Finset.card_sdiff_add_card_inter ctx.A₁ {a, b}
        have h2 : (ctx.A₁ ∩ {a, b}).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
        have h3 := ctx.A₁_ge3; omega)
      obtain ⟨x₁, hx₁⟩ := hex1
      obtain ⟨hx₁A, hx₁_n⟩ := Finset.mem_sdiff.mp hx₁
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₁_n
      refine acyclicOn_iff_no_dirCycle_in.mp
        (hW_tri_acyc ctx.swap01 hCu₀_ind hCu₀_sub hx₁A ha hb hab hx₁_n.1 hx₁_n.2) C₀ hC₀ fun v hv => ?_
      refine Finset.mem_sdiff.mpr ⟨ctx.A₀_sub_W (hC₀A v hv), ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp hA₀₁_disj (hC₀A v hv) (h ▸ hx₁A),
             fun h => hno.1 (h ▸ hv), fun h => hno.2 (h ▸ hv)⟩
    have hhit1 : a ∈ C₁ ∨ b ∈ C₁ := by
      by_contra hno; push Not at hno
      have hex0 : (ctx.A₀ \ {a, b}).Nonempty := Finset.card_pos.mp (by
        have h1 := Finset.card_sdiff_add_card_inter ctx.A₀ {a, b}
        have h2 : (ctx.A₀ ∩ {a, b}).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
        have h3 := ctx.A₀_ge3; omega)
      obtain ⟨x₀, hx₀⟩ := hex0
      obtain ⟨hx₀A, hx₀_n⟩ := Finset.mem_sdiff.mp hx₀
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₀_n
      refine acyclicOn_iff_no_dirCycle_in.mp
        (hW_tri_acyc ctx hCu₁_ind hCu₁_sub hx₀A ha hb hab hx₀_n.1 hx₀_n.2) C₁ hC₁ fun v hv => ?_
      refine Finset.mem_sdiff.mpr ⟨ctx.A₁_sub_W (hC₁A v hv), ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp hA₀₁_disj (h ▸ hx₀A) (hC₁A v hv),
             fun h => hno.1 (h ▸ hv), fun h => hno.2 (h ▸ hv)⟩
    rcases hhit0 with ha0 | hb0 <;> rcases hhit1 with ha1 | hb1
    · exact (Finset.disjoint_left.mp hA₀₁_disj (hC₀A a ha0) (hC₁A a ha1)).elim
    · exact ⟨Finset.mem_union_left _ (hC₀A a ha0), Finset.mem_union_right _ (hC₁A b hb1)⟩
    · exact ⟨Finset.mem_union_right _ (hC₁A a ha1), Finset.mem_union_left _ (hC₀A b hb0)⟩
    · exact (Finset.disjoint_left.mp hA₀₁_disj (hC₀A b hb0) (hC₁A b hb1)).elim
  have hW_sub_A01 : W ⊆ ctx.A₀ ∪ ctx.A₁ := by
    intro w hw; rw [hW2B] at hw
    rcases Finset.mem_union.mp hw with h2 | hb
    · obtain ⟨b, hb, hab⟩ := ctx.A₂_partner h2; exact (harc_in_A01 h2 hb hab).1
    · obtain ⟨a, ha, hab⟩ := ctx.B₂_partner hb; exact (harc_in_A01 ha hb hab).2
  -- Fix ONE arc `a₂ → b₂`; `W' := W \ {a₂, b₂}` is a chordless cycle `K`, forcing `d^+_W ≤ 3` on `W'`,
  -- hence `A₂ ⊆ {a₂}` (`|A₂| ≤ 1 < 3`), contradiction!
  obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp (show 0 < ctx.A₂.card by have := ctx.A₂_ge3; omega)
  obtain ⟨b₂, hb₂, ha₂b₂⟩ := ctx.A₂_partner ha₂
  let W' : Finset (Fin N) := W \ {a₂, b₂}
  have hW'_ne : W'.Nonempty := Finset.card_pos.mp (by
    have h1 := Finset.card_sdiff_add_card_inter W {a₂, b₂}
    have h2 : (W ∩ {a₂, b₂}).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    have h3 : 3 ≤ W.card := (ctx.A₂_ge3).trans (Finset.card_le_card ctx.A₂_sub_W)
    dsimp only [W']; omega)
  have hW'_min1 : ∀ v : {x : Fin N // x ∈ W'}, 1 ≤ outDeg (H.induce W') v := fun v => by
    rw [outDeg_induce_eq_filter_card]
    have hge3 : 3 ≤ (W.filter fun u => H.adj v.1 u).card := hδ3 v.1 (Finset.mem_sdiff.mp v.2).1
    have hsub : (W.filter fun u => H.adj v.1 u) ⊆ (W'.filter fun u => H.adj v.1 u) ∪ {a₂, b₂} := fun u hu => by
      obtain ⟨huW, hvu⟩ := Finset.mem_filter.mp hu
      by_cases huab : u ∈ ({a₂, b₂} : Finset (Fin N))
      · exact Finset.mem_union_right _ huab
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huW, huab⟩, hvu⟩)
    have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _))
    omega
  have : Nonempty {x : Fin N // x ∈ W'} := by obtain ⟨x, hx⟩ := hW'_ne; exact ⟨⟨x, hx⟩⟩
  obtain ⟨c', hc'⟩ := exists_dirCycle_of_minOutDeg_pos (H.induce W') hW'_min1
  let c := c'.map Subtype.val
  obtain ⟨hc_cyc, hc_inW'⟩ := lift_dirCycle_from_induce hc'
  obtain ⟨K, hK_ind, hK_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc_cyc
  have hK_eq : K.toFinset = W' := Finset.Subset.antisymm
    (fun v hv => hc_inW' v (hK_sub v (List.mem_toFinset.mp hv))) fun v hvW' => by
    by_contra hv_notK
    obtain ⟨hvW, hv_nab⟩ := Finset.mem_sdiff.mp hvW'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_nab
    have hacyc_v : AcyclicOn H (W \ {v, a₂, b₂}) := by
      rcases Finset.mem_union.mp (hW_sub_A01 hvW) with hv0 | hv1
      · exact hW_tri_acyc ctx hCu₁_ind hCu₁_sub hv0 ha₂ hb₂ ha₂b₂ hv_nab.1 hv_nab.2
      · exact hW_tri_acyc ctx.swap01 hCu₀_ind hCu₀_sub hv1 ha₂ hb₂ ha₂b₂ hv_nab.1 hv_nab.2
    refine acyclicOn_iff_no_dirCycle_in.mp hacyc_v K hK_ind.1 fun x hx => ?_
    obtain ⟨hxW, hx_nab⟩ := Finset.mem_sdiff.mp (hc_inW' x (hK_sub x hx))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_nab
    exact Finset.mem_sdiff.mpr ⟨hxW, by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hv_notK (List.mem_toFinset.mpr (h ▸ hx)), hx_nab.1, hx_nab.2⟩⟩
  -- Every `a ∈ A₂` has `d^+_W(a) = 4`, whereas every `v ∈ W' = K` has `d^+_W(v) ≤ 3`, forcing `A₂ ⊆ {a₂}`!
  have hA₂_sub1 : ctx.A₂ ⊆ {a₂} := fun a ha => by
    simp only [Finset.mem_singleton]
    by_contra ha_ne
    have ha_neb : a ≠ b₂ := fun h => Finset.disjoint_left.mp ctx.A₂_disj_B₂ ha (h ▸ hb₂)
    have haW' : a ∈ W' := Finset.mem_sdiff.mpr ⟨ctx.A₂_sub_W ha, by simp [ha_ne, ha_neb]⟩
    have hdeg4 : (W.filter fun u => H.adj a u).card = 4 := by
      rcases Finset.mem_union.mp (hW_sub_A01 (ctx.A₂_sub_W ha)) with ha0 | ha1
      · exact (ctx.A₂_inter_A₀_deg4_and_miss ha0 ha).1
      · exact (ctx.swap01.A₂_inter_A₀_deg4_and_miss ha1 ha).1
    obtain ⟨ia, hia, ha_get⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hK_eq.symm ▸ haW'))
    have hW'_le1 : (W'.filter fun u => H.adj a u).card ≤ 1 := by
      have hpos : 0 < K.length := by omega
      have hsub : (W'.filter fun u => H.adj a u) ⊆ {K[(ia + 1) % K.length]'(Nat.mod_lt _ hpos)} := fun u hu => by
        obtain ⟨huW', hau⟩ := Finset.mem_filter.mp hu
        obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hK_eq.symm ▸ huW'))
        have heq := hK_ind.2 ia iu hia hiu (ha_get.symm ▸ hau)
        simp only [Finset.mem_singleton]; congr 1
      exact (Finset.card_le_card hsub).trans (by simp)
    have hsub3 : (W.filter fun u => H.adj a u) ⊆ (W'.filter fun u => H.adj a u) ∪ {a₂, b₂} := fun u hu => by
      obtain ⟨huW, hau⟩ := Finset.mem_filter.mp hu
      by_cases huab : u ∈ ({a₂, b₂} : Finset (Fin N))
      · exact Finset.mem_union_right _ huab
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huW, huab⟩, hau⟩)
    have hle := (Finset.card_le_card hsub3).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _))
    omega
  have hle1 : ctx.A₂.card ≤ 1 := (Finset.card_le_card hA₂_sub1).trans (by simp)
  have hge3 := ctx.A₂_ge3
  omega

/-- Main Steps 2–5 dispatch assuming `A₀ ⊆ CA₂ ∪ CB₂`. -/
private lemma main_of_A₀_sub (ctx : P221 H C) {CA₂ CB₂ : List (Fin N)}
    (hCA₂ : IsDirCycle H CA₂) (hCB₂ : IsDirCycle H CB₂)
    (hCA₂_in : ∀ v ∈ CA₂, v ∈ ctx.A₂) (hCB₂_in : ∀ v ∈ CB₂, v ∈ ctx.B₂)
    (hA₀_inC : ctx.A₀ ⊆ CA₂.toFinset ∪ CB₂.toFinset) : False := by
  have hA₀_sub : ctx.A₀ ⊆ ctx.A₂ ∪ ctx.B₂ := fun w hw => by
    rcases Finset.mem_union.mp (hA₀_inC hw) with hca | hcb
    · exact Finset.mem_union_left _ (hCA₂_in w (List.mem_toFinset.mp hca))
    · exact Finset.mem_union_right _ (hCB₂_in w (List.mem_toFinset.mp hcb))
  obtain ⟨hB₂_sub01, hδ3, hW_r1, hCu₀, hCu₁⟩ := ctx.steps23 hA₀_sub
  by_cases hC1 : (ctx.A₁ \ (CA₂.toFinset ∪ CB₂.toFinset)).Nonempty
  · exact ctx.corner1 hCA₂ hCB₂ hCA₂_in hCB₂_in hA₀_sub hB₂_sub01 hδ3 hW_r1 hCu₀ hCu₁ hC1
  · -- Corner 2: `A₁ ⊆ CA₂ ∪ CB₂` as well, so `W = A₂ ∪ B₂` and `Disjoint A₀ A₁`.
    have hA₁_inC : ctx.A₁ ⊆ CA₂.toFinset ∪ CB₂.toFinset :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hC1)
    have hA₁_sub : ctx.A₁ ⊆ ctx.A₂ ∪ ctx.B₂ := fun w hw => by
      rcases Finset.mem_union.mp (hA₁_inC hw) with hca | hcb
      · exact Finset.mem_union_left _ (hCA₂_in w (List.mem_toFinset.mp hca))
      · exact Finset.mem_union_right _ (hCB₂_in w (List.mem_toFinset.mp hcb))
    have hW2B : changeVerts C = ctx.A₂ ∪ ctx.B₂ := by
      ext w; rw [ctx.W_eq]; simp only [Finset.mem_union]
      constructor
      · rintro (((h0 | h1) | h2) | hb)
        · exact Finset.mem_union.mp (hA₀_sub h0)
        · exact Finset.mem_union.mp (hA₁_sub h1)
        · exact Or.inl h2
        · exact Or.inr hb
      · rintro (h2 | hb); exact Or.inl (Or.inr h2); exact Or.inr hb
    have hA₀₁_disj : Disjoint ctx.A₀ ctx.A₁ := Finset.disjoint_left.mpr fun w h0 h1 => by
      rcases Finset.mem_union.mp (hA₀_sub h0) with h2 | hb
      · exact ctx.A_no_triple h0 h1 h2
      · exact ctx.B₂_no_both_A01 hb h0 h1
    by_cases h0emp : (ctx.B₂ ∩ ctx.A₀) = ∅
    · have hB₂_sub1 : ctx.B₂ ⊆ ctx.A₁ := fun b hb => by
        rcases Finset.mem_union.mp (hB₂_sub01 hb) with h0 | h1
        · have hm : b ∈ ctx.B₂ ∩ ctx.A₀ := Finset.mem_inter.mpr ⟨hb, h0⟩
          rw [h0emp] at hm; simp at hm
        · exact h1
      have h1ne : (ctx.B₂ ∩ ctx.A₁).Nonempty := by
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < ctx.B₂.card by have := ctx.B₂_ge3; omega)
        exact ⟨b, Finset.mem_inter.mpr ⟨hb, hB₂_sub1 hb⟩⟩
      obtain ⟨Cu₁, hCu₁_ind, hCu₁_sub⟩ := hCu₁ h1ne
      exact ctx.corner2_sub2A hW2B hA₀₁_disj hB₂_sub1 hδ3 hCu₁_ind hCu₁_sub
    · by_cases h1emp : (ctx.B₂ ∩ ctx.A₁) = ∅
      · have hB₂_sub0 : ctx.B₂ ⊆ ctx.A₀ := fun b hb => by
          rcases Finset.mem_union.mp (hB₂_sub01 hb) with h0 | h1
          · exact h0
          · have hm : b ∈ ctx.B₂ ∩ ctx.A₁ := Finset.mem_inter.mpr ⟨hb, h1⟩
            rw [h1emp] at hm; simp at hm
        obtain ⟨Cu₀, hCu₀_ind, hCu₀_sub⟩ := hCu₀ (Finset.nonempty_iff_ne_empty.mpr h0emp)
        exact ctx.swap01.corner2_sub2A hW2B hA₀₁_disj.symm hB₂_sub0 hδ3 hCu₀_ind hCu₀_sub
      · obtain ⟨Cu₀, hCu₀_ind, hCu₀_sub⟩ := hCu₀ (Finset.nonempty_iff_ne_empty.mpr h0emp)
        obtain ⟨Cu₁, hCu₁_ind, hCu₁_sub⟩ := hCu₁ (Finset.nonempty_iff_ne_empty.mpr h1emp)
        exact ctx.corner2_sub2B hW2B hA₀₁_disj hδ3 hCu₀_ind hCu₀_sub hCu₁_ind hCu₁_sub

end P221

/-- **Round 7 Theorem 2 (Profile `(2, 2, 1)`):**
No nontrivial terminal `(3, 2, 2)` exchange SCC has fixed-position profile `(2, 2, 1)`. -/
theorem no_terminal_scc_profile_221 {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C)
    {i₀ i₁ i₂ j₀ j₁ j₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hr₀ : (i₀, j₀) ∈ fixedPos C) (hf₀ : (i₀, j₀ + 1) ∈ fixedPos C) (ha₀ : (i₀, j₀ + 2) ∈ changePos C)
    (hr₁ : (i₁, j₁) ∈ fixedPos C) (hf₁ : (i₁, j₁ + 1) ∈ fixedPos C) (ha₁ : (i₁, j₁ + 2) ∈ changePos C)
    (hf₂ : (i₂, j₂) ∈ fixedPos C) (ha₂ : (i₂, j₂ + 1) ∈ changePos C) (hb₂ : (i₂, j₂ + 2) ∈ changePos C) :
    False := by
  obtain ⟨s₀, hs₀⟩ := hC.nonempty
  let ctx : P221 H C := ⟨hCE, hC, i₀, i₁, i₂, j₀, j₁, j₂, h01, h02, h12,
    hr₀, hf₀, ha₀, hr₁, hf₁, ha₁, hf₂, ha₂, hb₂, s₀, hs₀⟩
  obtain ⟨CA₂, hCA₂, hCA₂_in⟩ := hC.occSet_has_cycle hCE ha₂
  obtain ⟨CB₂, hCB₂, hCB₂_in⟩ := hC.occSet_has_cycle hCE hb₂
  -- Step 1: No distinct `a₀ ∈ A₀ \ (CA₂ ∪ CB₂), a₁ ∈ A₁ \ (CA₂ ∪ CB₂)`.
  have hno_distinct : ∀ a₀ ∈ ctx.A₀ \ (CA₂.toFinset ∪ CB₂.toFinset),
      ∀ a₁ ∈ ctx.A₁ \ (CA₂.toFinset ∪ CB₂.toFinset), a₀ = a₁ := by
    intro a₀ ha₀_sd a₁ ha₁_sd
    by_contra hne
    obtain ⟨ha₀_m, ha₀_nC⟩ := Finset.mem_sdiff.mp ha₀_sd
    obtain ⟨ha₁_m, ha₁_nC⟩ := Finset.mem_sdiff.mp ha₁_sd
    refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
      (ctx.Tri0 ha₀_m).isDirCycle (ctx.Tri1 ha₁_m).isDirCycle hCA₂ hCB₂ ?_ ?_ ?_ ?_ ?_ ?_)
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
      · exact ctx.P_distinct (fun he => h01 (Prod.mk.inj he).1) h
      · exact ctx.P_distinct (fun he => h01 (Prod.mk.inj he).1) h
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.A₁_sub_W ha₁_m)
      · exact ctx.P_distinct (fun he => h01 (Prod.mk.inj he).1) h
      · exact ctx.P_distinct (fun he => h01 (Prod.mk.inj he).1) h
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h ▸ ctx.A₁_sub_W ha₁_m)
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h.symm ▸ ctx.A₀_sub_W ha₀_m)
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (h.symm ▸ ctx.A₀_sub_W ha₀_m)
      · exact hne h
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (ctx.A₂_sub_W (hCA₂_in _ h2))
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (ctx.A₂_sub_W (hCA₂_in _ h2))
      · exact ha₀_nC (Finset.mem_union_left _ (List.mem_toFinset.mpr h2))
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (ctx.B₂_sub_W (hCB₂_in _ h2))
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (ctx.B₂_sub_W (hCB₂_in _ h2))
      · exact ha₀_nC (Finset.mem_union_right _ (List.mem_toFinset.mpr h2))
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (ctx.A₂_sub_W (hCA₂_in _ h2))
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (ctx.A₂_sub_W (hCA₂_in _ h2))
      · exact ha₁_nC (Finset.mem_union_left _ (List.mem_toFinset.mpr h2))
    · intro v h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (ctx.B₂_sub_W (hCB₂_in _ h2))
      · exact ctx.P_notW (by rw [ctx.P_eq]; simp) (ctx.B₂_sub_W (hCB₂_in _ h2))
      · exact ha₁_nC (Finset.mem_union_right _ (List.mem_toFinset.mpr h2))
    · exact fun v h1 h2 => Finset.disjoint_left.mp ctx.A₂_disj_B₂ (hCA₂_in v h1) (hCB₂_in v h2)
  by_cases h0e : (ctx.A₀ \ (CA₂.toFinset ∪ CB₂.toFinset)) = ∅
  · exact ctx.main_of_A₀_sub hCA₂ hCB₂ hCA₂_in hCB₂_in (Finset.sdiff_eq_empty_iff_subset.mp h0e)
  · by_cases h1e : (ctx.A₁ \ (CA₂.toFinset ∪ CB₂.toFinset)) = ∅
    · exact ctx.swap01.main_of_A₀_sub hCA₂ hCB₂ hCA₂_in hCB₂_in (Finset.sdiff_eq_empty_iff_subset.mp h1e)
    · obtain ⟨z0, hz0⟩ := Finset.nonempty_iff_ne_empty.mpr h0e
      obtain ⟨z1, hz1⟩ := Finset.nonempty_iff_ne_empty.mpr h1e
      have hz_eq : z0 = z1 := hno_distinct z0 hz0 z1 hz1
      exact ctx.elim_case3 hCA₂ hCB₂ hCA₂_in hCB₂_in (Finset.mem_sdiff.mp hz0).1
        (hz_eq ▸ (Finset.mem_sdiff.mp hz1).1)
        (fun x hx => Finset.mem_singleton.mpr ((hno_distinct x hx z1 hz1).trans hz_eq.symm))
        (fun x hx => Finset.mem_singleton.mpr (hno_distinct z0 hz0 x hx).symm)

/-- **Complete All-`N` Elimination of Nontrivial Terminal `(3, 2, 2)` Exchange SCCs:**
No `MinCEK4 N H` has ANY nontrivial terminal `(3, 2, 2)` exchange SCC (`|C| ≥ 2`). -/
theorem no_nontrivial_terminal_exchange_scc {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExchangeSCC H C) : False := by
  let cnt : Fin 3 → ℕ := fun i => (Finset.univ.filter fun j : Fin 3 => (i, j) ∈ fixedPos C).card
  have hcnt_le3 : ∀ i : Fin 3, cnt i ≤ 3 := fun i =>
    (Finset.card_filter_le _ _).trans (by simp)
  have hcnt_sum : cnt 0 + cnt 1 + cnt 2 = (fixedVerts C).card := by
    rw [hC.fixedVerts_card_eq_fixedPos_card,
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
      Fin.sum_univ_three]
    have hfib : ∀ i : Fin 3, ((fixedPos C).filter fun p => p.1 = i).card = cnt i := fun i =>
      Finset.card_bij (fun p _ => p.2)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases p with ⟨a, b⟩; have h := Finset.mem_filter.mp hp; dsimp only at h ⊢; rw [← h.2]; exact h.1⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => Prod.ext
          ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq)
        (fun j hj => ⟨(i, j), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩, rfl⟩)
    rw [hfib 0, hfib 1, hfib 2]
  have hshape0 : ∀ i : Fin 3, cnt i = 0 → ∀ j : Fin 3, (i, j) ∈ changePos C := by
    intro i h0 j
    refine (hC.fixedPos_or_changePos (i, j)).resolve_left fun hF => ?_
    have hpos : 0 < cnt i := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩⟩
    omega
  have hshape1 : ∀ i : Fin 3, cnt i = 1 →
      ∃ j : Fin 3, (i, j) ∈ fixedPos C ∧ (i, j + 1) ∈ changePos C ∧ (i, j + 2) ∈ changePos C := by
    intro i h1
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
    have hmem : ∀ k : Fin 3, (i, k) ∈ fixedPos C ↔ k = j := fun k => by
      have hiff : k ∈ (Finset.univ.filter fun m : Fin 3 => (i, m) ∈ fixedPos C) ↔ k = j := by
        rw [hj, Finset.mem_singleton]
      simpa using hiff
    exact ⟨j, (hmem j).mpr rfl,
      (hC.fixedPos_or_changePos (i, j + 1)).resolve_left (fun h => fin3_add_one_ne j ((hmem _).mp h)),
      (hC.fixedPos_or_changePos (i, j + 2)).resolve_left (fun h => fin3_add_two_ne j ((hmem _).mp h))⟩
  have hshape2 : ∀ i : Fin 3, cnt i = 2 →
      ∃ j : Fin 3, (i, j) ∈ fixedPos C ∧ (i, j + 1) ∈ fixedPos C ∧ (i, j + 2) ∈ changePos C := by
    intro i h2
    have hex_ch : ∃ k : Fin 3, (i, k) ∉ fixedPos C := by
      by_contra hall; push Not at hall
      have h3 : cnt i = 3 := by
        have heq : (Finset.univ.filter fun m : Fin 3 => (i, m) ∈ fixedPos C) = Finset.univ := by
          ext m; simp [hall m]
        dsimp only [cnt]; rw [heq]; simp
      omega
    obtain ⟨k, hk_notF⟩ := hex_ch
    have hother : ∀ m : Fin 3, m ≠ k → (i, m) ∈ fixedPos C := by
      have hsub : (Finset.univ.filter fun m : Fin 3 => (i, m) ∈ fixedPos C) ⊆ Finset.univ.erase k := fun m hm =>
        Finset.mem_erase.mpr ⟨fun h => hk_notF (h ▸ (Finset.mem_filter.mp hm).2), Finset.mem_univ _⟩
      have heq : (Finset.univ.filter fun m : Fin 3 => (i, m) ∈ fixedPos C) = Finset.univ.erase k :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          dsimp only [cnt] at h2; omega)
      intro m hne
      exact (Finset.mem_filter.mp (show m ∈ Finset.univ.filter (fun m : Fin 3 => (i, m) ∈ fixedPos C) from
        heq.symm ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)).2
    refine ⟨k + 1, hother (k + 1) (fin3_add_one_ne k), ?_, ?_⟩
    · rw [fin3_add_one_add_one]; exact hother (k + 2) (fin3_add_two_ne k)
    · rw [fin3_add_one_add_two]; exact (hC.fixedPos_or_changePos (i, k)).resolve_left hk_notF
  have hshape3 : ∀ i : Fin 3, cnt i = 3 → ∀ j : Fin 3, (i, j) ∈ fixedPos C := by
    intro i h3 j
    have heq : (Finset.univ.filter fun m : Fin 3 => (i, m) ∈ fixedPos C) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [cnt] at h3 ⊢; omega)
    exact (Finset.mem_filter.mp (show j ∈ Finset.univ.filter (fun m : Fin 3 => (i, m) ∈ fixedPos C) from
      heq.symm ▸ Finset.mem_univ j)).2
  -- Dispatch on `(fixedVerts C).card ≤ 3`, `= 4`, two `3`'s, one `3` (`320`/`311`/`321`/`322`), or no `3` (`222`/`221`).
  by_cases hP3 : (fixedVerts C).card ≤ 3
  · exact no_terminal_scc_fixed_le_three hCE hC hP3
  · by_cases hP4 : (fixedVerts C).card = 4
    · exact no_terminal_scc_fixed_four hCE hC hP4
    · have hP5 : 5 ≤ (fixedVerts C).card := by omega
      have hP8 := hC.fixedVerts_le_eight
      by_cases hex3 : ∃ i₀ : Fin 3, cnt i₀ = 3
      · obtain ⟨i₀, hi₀3⟩ := hex3
        let i₁ := i₀ + 1; let i₂ := i₀ + 2
        have h01 : i₀ ≠ i₁ := (fin3_add_one_ne i₀).symm
        have h02 : i₀ ≠ i₂ := (fin3_add_two_ne i₀).symm
        have h12 : i₁ ≠ i₂ := (fin3_add_two_ne_add_one i₀).symm
        have hsum_rot : cnt i₀ + cnt i₁ + cnt i₂ = (fixedVerts C).card := by
          rw [← hcnt_sum]
          fin_cases i₀
          · change cnt 0 + cnt 1 + cnt 2 = _; omega
          · change cnt 1 + cnt 2 + cnt 0 = _; omega
          · change cnt 2 + cnt 0 + cnt 1 = _; omega
        by_cases h1_3 : cnt i₁ = 3
        · exact no_terminal_scc_two_fixed_triangles hCE hC h01 (hshape3 i₀ hi₀3) (hshape3 i₁ h1_3)
        · by_cases h2_3 : cnt i₂ = 3
          · exact no_terminal_scc_two_fixed_triangles hCE hC h02 (hshape3 i₀ hi₀3) (hshape3 i₂ h2_3)
          · have h1le2 : cnt i₁ ≤ 2 := by have := hcnt_le3 i₁; omega
            have h2le2 : cnt i₂ ≤ 2 := by have := hcnt_le3 i₂; omega
            -- Remaining `(cnt i₁, cnt i₂)` with sum `≥ 2` and each `≤ 2`: `(2,0), (0,2), (1,1), (1,2), (2,1), (2,2)`.
            by_cases h10 : cnt i₁ = 0
            · have h22 : cnt i₂ = 2 := by omega
              obtain ⟨j₂, hr, hf, ha⟩ := hshape2 i₂ h22
              exact no_terminal_scc_profile_320 hCE hC h02 h01 h12.symm (hshape3 i₀ hi₀3) hr hf ha (hshape0 i₁ h10)
            · by_cases h20 : cnt i₂ = 0
              · have h12' : cnt i₁ = 2 := by omega
                obtain ⟨j₁, hr, hf, ha⟩ := hshape2 i₁ h12'
                exact no_terminal_scc_profile_320 hCE hC h01 h02 h12 (hshape3 i₀ hi₀3) hr hf ha (hshape0 i₂ h20)
              · by_cases h11 : cnt i₁ = 1
                · obtain ⟨j₁, hf₁, ha₁, hc₁⟩ := hshape1 i₁ h11
                  by_cases h21 : cnt i₂ = 1
                  · exact no_terminal_scc_profile_311_or_321 hCE hC h01 h02 h12 (hshape3 i₀ hi₀3)
                      hf₁ ha₁ hc₁ (Or.inl (hshape1 i₂ h21))
                  · exact no_terminal_scc_profile_311_or_321 hCE hC h01 h02 h12 (hshape3 i₀ hi₀3)
                      hf₁ ha₁ hc₁ (Or.inr (hshape2 i₂ (by omega)))
                · by_cases h21 : cnt i₂ = 1
                  · obtain ⟨j₂, hf₂, ha₂, hc₂⟩ := hshape1 i₂ h21
                    exact no_terminal_scc_profile_311_or_321 hCE hC h02 h01 h12.symm (hshape3 i₀ hi₀3)
                      hf₂ ha₂ hc₂ (Or.inr (hshape2 i₁ (by omega)))
                  · obtain ⟨j₁, hr₁, hf₁, ha₁⟩ := hshape2 i₁ (by omega)
                    obtain ⟨j₂, hr₂, hf₂, ha₂⟩ := hshape2 i₂ (by omega)
                    exact no_terminal_scc_profile_322 hCE hC h01 h02 h12 (hshape3 i₀ hi₀3) hr₁ hf₁ ha₁ hr₂ hf₂ ha₂
      · -- No `i` has `cnt i = 3`: every `cnt i ≤ 2` and sum `≥ 5`, so `(2,2,2)` or permutation of `(2,2,1)`!
        push Not at hex3
        have hle2 : ∀ i : Fin 3, cnt i ≤ 2 := fun i => by have := hcnt_le3 i; have := hex3 i; omega
        by_cases hall2 : ∀ i : Fin 3, cnt i = 2
        · choose j hj using fun i => hshape2 i (hall2 i)
          exact no_terminal_scc_profile_222 hCE hC j (fun i => (hj i).1) (fun i => (hj i).2.1) (fun i => (hj i).2.2)
        · push Not at hall2
          obtain ⟨i₂, hi₂_ne2⟩ := hall2
          let i₀ := i₂ + 1; let i₁ := i₂ + 2
          have h01 : i₀ ≠ i₁ := (fin3_add_two_ne_add_one i₂).symm
          have h02 : i₀ ≠ i₂ := fin3_add_one_ne i₂
          have h12 : i₁ ≠ i₂ := fin3_add_two_ne i₂
          have hsum_rot : cnt i₀ + cnt i₁ + cnt i₂ = (fixedVerts C).card := by
            rw [← hcnt_sum]
            fin_cases i₂
            · change cnt 1 + cnt 2 + cnt 0 = _; omega
            · change cnt 2 + cnt 0 + cnt 1 = _; omega
            · change cnt 0 + cnt 1 + cnt 2 = _; omega
          have h0 := hle2 i₀; have h1 := hle2 i₁; have h2 := hle2 i₂
          obtain ⟨j₀, hr₀, hf₀, ha₀⟩ := hshape2 i₀ (by omega)
          obtain ⟨j₁, hr₁, hf₁, ha₁⟩ := hshape2 i₁ (by omega)
          obtain ⟨j₂, hf₂, ha₂, hb₂⟩ := hshape1 i₂ (by omega)
          exact no_terminal_scc_profile_221 hCE hC h01 h02 h12 hr₀ hf₀ ha₀ hr₁ hf₁ ha₁ hf₂ ha₂ hb₂

/-- **Headline Master Theorem (Round 7 Corollary 1 — Complete All-`N` Pure-Analytic Termination of
Three-Triangle `(3, 2, 2)` Exchange in `MinCEK4`):**
In any `MinCEK4 N H`, starting from ANY labeled triple `s₀` of three pairwise vertex-disjoint
directed triangles, there is a finite sequence of `(3, 2, 2)` swaps reaching a valid triple `s`
whose complementary DAG `Finset.univ \ tripleVerts s` is nonempty and EVERY sink of
`Finset.univ \ tripleVerts s` has hit-profile `(3, 3, 1)` (i.e. hits all `3` vertices of two
triangles and `1` vertex of the third). -/
theorem minCEK4_nuTriThree_reaches_331_only_sink_triple {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H) {s₀ : LabTriTriple N} (hs₀ : IsLabDisjTriple H s₀) :
    ∃ s : LabTriTriple N,
      Relation.ReflTransGen (Swap322 H) s₀ s ∧
      IsLabDisjTriple H s ∧
      (Finset.univ \ tripleVerts s).Nonempty ∧
      ∀ v : Fin N, v ∉ tripleVerts s → (∀ u : Fin N, u ∉ tripleVerts s → ¬ H.adj v u) →
        IsSink331 H s v := by
  let Reach := {s : LabTriTriple N // Relation.ReflTransGen (Swap322 H) s₀ s}
  let G : Digraph Reach :=
    { adj := fun a b => Swap322 H a.1 b.1
      loopless := fun a h => swap322_ne h rfl }
  have : Nonempty Reach := ⟨⟨s₀, Relation.ReflTransGen.refl⟩⟩
  have hvalid_reach : ∀ a : Reach, IsLabDisjTriple H a.1 := by
    intro ⟨s, hs⟩
    induction hs with
    | refl => exact hs₀
    | tail _ hstep _ => exact swap322_preserves_valid hCE hstep
  have hG_reaches_lift : ∀ {a b : Reach}, G.Reaches a b → Relation.ReflTransGen (Swap322 H) a.1 b.1 := by
    intro a b hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head x y hxy _ ih => exact Relation.ReflTransGen.head hxy ih
  obtain ⟨u, hu_closed⟩ := exists_sink_scc G
  let C : Finset (LabTriTriple N) := (scc G u).image Subtype.val
  have hu_mem : u ∈ scc G u := mem_scc_iff.mpr (stronglyReachable_refl G u)
  -- `C` cannot have size `≥ 2`, else `C` is a nontrivial terminal exchange SCC!
  have hC_card1 : C.card = 1 := by
    have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨u.1, Finset.mem_image.mpr ⟨u, hu_mem, rfl⟩⟩
    by_contra hne1
    have hge2 : 2 ≤ C.card := by omega
    refine no_nontrivial_terminal_exchange_scc hCE (C := C) ⟨hge2, ?_, ?_, ?_⟩
    · intro s hs; rcases Finset.mem_image.mp hs with ⟨a, _, rfl⟩; exact hvalid_reach a
    · intro s hs t ht
      rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp ht with ⟨b, hb, rfl⟩
      exact hG_reaches_lift ((stronglyReachable_trans (stronglyReachable_symm (mem_scc_iff.mp ha))
        (mem_scc_iff.mp hb)).1)
    · intro s hs s' hsw
      rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
      let b : Reach := ⟨s', a.2.trans (Relation.ReflTransGen.single hsw)⟩
      exact Finset.mem_image.mpr ⟨b, hu_closed a ha b hsw, rfl⟩
  -- Hence `u.1` has NO outgoing `Swap322` transition at all!
  have hno_swap : ∀ s' : LabTriTriple N, ¬ Swap322 H u.1 s' := by
    intro s' hsw
    let b : Reach := ⟨s', u.2.trans (Relation.ReflTransGen.single hsw)⟩
    have hb_mem : b ∈ scc G u := hu_closed u hu_mem b hsw
    have huC : u.1 ∈ C := Finset.mem_image.mpr ⟨u, hu_mem, rfl⟩
    have hbC : s' ∈ C := Finset.mem_image.mpr ⟨b, hb_mem, rfl⟩
    exact swap322_ne hsw (Finset.card_le_one.mp hC_card1.le u.1 huC s' hbC)
  have hu_valid : IsLabDisjTriple H u.1 := hvalid_reach u
  refine ⟨u.1, u.2, hu_valid, (isLabDisjTriple_complement_nonempty_and_acyclic hCE hu_valid).1,
    fun v hv_not hsink => ?_⟩
  rcases sink_is_322_or_331 hCE hu_valid hv_not hsink with h322 | h331
  · obtain ⟨s', hsw⟩ := swap322_exists_of_sink322 hCE hu_valid h322
    exact (hno_swap s' hsw).elim
  · exact h331

end Round7ProfileEliminationsAndMaster

end DATG.Targets.BT.K4TriangleExchange
