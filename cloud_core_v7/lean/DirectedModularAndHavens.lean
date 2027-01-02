/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# DirectedModularAndHavens — DATG Core v7 Pillar 4 (`P4-DIR-STRUCT`)

Self-contained, pure-Mathlib Lean 4.35.0 formalization of:

1. **Part A — Unified Directed Modular Decomposition (Gallai 1967 / Ehrenfeucht–Rozenberg 1990):**
   - Arbitrary binary relation invariance, arc-reversal/complement invariance, module uncrossing
     (`module_inter`, `module_union`, `module_sdiff`), and the exact symmetric-difference
     criterion (`module_symmDiff_iff`) with the transitive-triangle separation
     (`t3_symmDiff_not_module`).
   - Laminarity of strong modules (`strongModules_laminar`), unique partition into maximal proper
     strong modules (`maxProperStrongModules_partition`), and lexicographic quotient reconstruction
     (`lex_quotient_reconstruction`).
   - The 4-way mutually exclusive Gallai–Ehrenfeucht–Rozenberg quotient dichotomy
     (`gallai_directed_quotient_dichotomy`) and its strongly connected and oriented refinements
     (`stronglyConnected_quotient_dichotomy`, `stronglyConnected_oriented_quotient_prime`).
   - Universal prime and strong-prime reduction meta-theorems (`universal_prime_reduction`,
     `universal_strong_prime_reduction`) and cross-target bridges to Neumann-Lara (`NL`)
     (`vecChi_lex_eq_weighted`, `vecChi_lex_parallel_linear_complete`) and Bermond–Thomassen (`BT`)
     (`bt_parallel_linear_additivity`, `bt_minCE_has_strong_prime_quotient`).

2. **Part B — Directed Treewidth (`ArbTree`), Directed Havens, Directed Brambles, Directed
   Well-Linkedness, All-`k` Erdős–Pósa / `BT`, and Sharp Dichoosability (`NL` & `ES`):**
   - Inductive rose-tree encoding `ArbTree V` of JRST directed tree decompositions, weak duality
     (`haven_le_dtw_add_one`), strong JRST Theorem 3.3 duality (`no_haven_implies_dtw_le`), and
     exact zero-width equivalence (`dtw_zero_iff_acyclic_and_haven_le_one`).
   - Directed bramble–haven duality (`bramble_implies_haven`), the intercyclic cycle-bramble
     theorem (`intercyclic_cycle_bramble`), and the sharp `C_3` separation
     (`dirC3_bramble_haven_gap`).
   - All-`k` linear bounded-`dtw` Erdős–Pósa and Bermond–Thomassen (`bounded_dtw_erdos_posa_and_bt`,
     `dtw_le_one_bt`).
   - Exact sharp bounded-`dtw` list-dicoloring (`bounded_dtw_list_dicoloring`,
     `dtw_le_one_two_dichoosable`) and the infinite `U(D_N) = K_N`, `dtw(D_N) = 1` separation
     family (`sepFamilyD_separation`).
-/

namespace DirectedModularAndHavens

open Finset
open scoped BigOperators

/-! ## Section 0: Core Loopless Digraphs, Reachability, Simple Cycles, and Acyclicity -/

/-- A loopless directed graph on vertex type `V` (digons `u → v` and `v → u` are allowed). -/
structure Digraph (V : Type*) where
  /-- Directed adjacency relation (`adj u v` means `u → v`). -/
  adj : V → V → Prop
  /-- No self-loops. -/
  loopless : ∀ v : V, ¬ adj v v

namespace Digraph

private lemma ext {V : Type*} {D₁ D₂ : Digraph V}
    (h : ∀ u v : V, D₁.adj u v ↔ D₂.adj u v) : D₁ = D₂ := by
  cases D₁
  cases D₂
  congr 1
  funext u v
  exact propext (h u v)

/-- Off-diagonal loopless digraph induced by an arbitrary binary relation `R`. -/
def ofRel {V : Type*} (R : V → V → Prop) : Digraph V where
  adj u v := u ≠ v ∧ R u v
  loopless _ h := h.1 rfl

/-- Opposite digraph obtained by reversing every arc. -/
def op {V : Type*} (D : Digraph V) : Digraph V where
  adj u v := D.adj v u
  loopless v := D.loopless v

/-- Off-diagonal complement digraph. -/
def compl {V : Type*} (D : Digraph V) : Digraph V where
  adj u v := u ≠ v ∧ ¬ D.adj u v
  loopless _ h := h.1 rfl

/-- Complete bidirected digraph `K_V^↔` (all off-diagonal arcs present). -/
def completeBidirected (V : Type*) : Digraph V where
  adj u v := u ≠ v
  loopless _ h := h rfl

/-- An oriented digraph has no pair of opposite arcs (no digons). -/
def IsOriented {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v : V, D.adj u v → ¬ D.adj v u

/-- Induced subdigraph on a finite vertex subset `W : Finset V`. -/
def induce {V : Type*} (D : Digraph V) (W : Finset V) : Digraph {v : V // v ∈ W} where
  adj u v := D.adj u.1 v.1
  loopless v := D.loopless v.1

/-- Transport of a digraph along an equivalence `e : V ≃ W`. -/
def comap {V W : Type*} (D : Digraph W) (e : V ≃ W) : Digraph V where
  adj u v := D.adj (e u) (e v)
  loopless v := D.loopless (e v)

/-- Lexicographic substitution `B[H]` of a family of digraphs `H i` into a base digraph `B`. -/
def lex {ι : Type*} (B : Digraph ι) {α : ι → Type*} (H : ∀ i, Digraph (α i)) :
    Digraph (Σ i, α i) where
  adj x y := B.adj x.1 y.1 ∨ ∃ h : x.1 = y.1, (H y.1).adj (h ▸ x.2) y.2
  loopless x := by
    rintro (hB | ⟨_, hH⟩)
    · exact B.loopless x.1 hB
    · exact (H x.1).loopless x.2 hH

/-- Global directed reachability `u ⇝ v`. -/
def Reaches {V : Type*} (D : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen D.adj u v

/-- Strong connectivity: every vertex reaches every vertex. -/
def IsStronglyConnected {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v : V, D.Reaches u v

/-- Out-closed vertex subset (no arc leaves `C`). -/
def IsOutClosed {V : Type*} (D : Digraph V) (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ v : V, D.adj u v → v ∈ C

/-- Directed reachability restricted to a vertex subset `S`. -/
def ReachesIn {V : Type*} (D : Digraph V) (S : Finset V) (u v : V) : Prop :=
  u ∈ S ∧ v ∈ S ∧ Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y) u v

/-- Positive-length directed walk restricted to `S`. -/
def PosReachesIn {V : Type*} (D : Digraph V) (S : Finset V) (u v : V) : Prop :=
  Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y) u v

/-- A vertex subset `S` is acyclic iff it contains no positive-length closed directed walk. -/
def IsAcyclicOn {V : Type*} (D : Digraph V) (S : Finset V) : Prop :=
  ∀ u : V, ¬ D.PosReachesIn S u u

/-- A finite digraph is acyclic iff `Finset.univ` is acyclic. -/
def IsAcyclic {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  D.IsAcyclicOn Finset.univ

/-- A simple directed cycle in `D` of length at least `2`. -/
def IsSimpleCycle {V : Type*} (D : Digraph V) (L : List V) : Prop :=
  2 ≤ L.length ∧ L.Nodup ∧
    ∀ (i : ℕ) (hi : i < L.length),
      D.adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))

/-- `S` contains a simple directed cycle of `D`. -/
def HasDirCycleOn {V : Type*} (D : Digraph V) (S : Finset V) : Prop :=
  ∃ L : List V, D.IsSimpleCycle L ∧ ∀ v ∈ L, v ∈ S

/-- `D` contains `k` pairwise vertex-disjoint simple directed cycles (`ν_cyc(D) ≥ k`). -/
def HasKDisjointCycles {V : Type*} (D : Digraph V) (k : ℕ) : Prop :=
  ∃ cycs : Fin k → List V,
    (∀ i, D.IsSimpleCycle (cycs i)) ∧
    ∀ i j : Fin k, i ≠ j → ∀ v : V, v ∈ cycs i → v ∉ cycs j

/-- `F` is a feedback vertex set of `D` (`D \ F` is acyclic). -/
def IsFVS {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (F : Finset V) : Prop :=
  D.IsAcyclicOn (Finset.univ \ F)

/-- `D` admits a feedback vertex set of cardinality at most `m` (`τ_fvs(D) ≤ m`). -/
def HasFVSOfCardLe {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (m : ℕ) : Prop :=
  ∃ F : Finset V, D.IsFVS F ∧ F.card ≤ m

/-- Out-neighborhood of a vertex `v` in `D`. -/
noncomputable def outNeighbors {V : Type*} [Fintype V] (D : Digraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => D.adj v w)

/-- Minimum out-degree lower bound `δ^+(D) ≥ d`. -/
def HasMinOutDegGe {V : Type*} [Fintype V] (D : Digraph V) (d : ℕ) : Prop :=
  ∀ v : V, d ≤ (D.outNeighbors v).card

end Digraph

/-! ### Reachability and Simple-Cycle Equivalence Lemmas -/

section ReachabilityHelpers

private lemma reachesIn_refl {V : Type*} {D : Digraph V} {S : Finset V} {u : V} (hu : u ∈ S) :
    D.ReachesIn S u u :=
  ⟨hu, hu, Relation.ReflTransGen.refl⟩

private lemma reachesIn_single {V : Type*} {D : Digraph V} {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (h : D.adj u v) : D.ReachesIn S u v :=
  ⟨hu, hv, Relation.ReflTransGen.single ⟨hu, hv, h⟩⟩

private lemma reachesIn_trans {V : Type*} {D : Digraph V} {S : Finset V} {u v w : V}
    (h1 : D.ReachesIn S u v) (h2 : D.ReachesIn S v w) : D.ReachesIn S u w :=
  ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

private lemma mem_outNeighbors {V : Type*} [Fintype V] {D : Digraph V} {u v : V} :
    v ∈ D.outNeighbors u ↔ D.adj u v := by
  classical
  simp [Digraph.outNeighbors]

private lemma reachesIn_mono {V : Type*} {D : Digraph V} {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂)
    {u v : V} (h : D.ReachesIn S₁ u v) : D.ReachesIn S₂ u v := by
  rcases h with ⟨hu, hv, hgen⟩
  refine ⟨hsub hu, hsub hv, ?_⟩
  induction hgen with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (ih hstep.1).tail ⟨hsub hstep.1, hsub hstep.2.1, hstep.2.2⟩

private lemma posReachesIn_mono {V : Type*} {D : Digraph V} {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂)
    {u v : V} (h : D.PosReachesIn S₁ u v) : D.PosReachesIn S₂ u v := by
  induction h with
  | single hstep => exact Relation.TransGen.single ⟨hsub hstep.1, hsub hstep.2.1, hstep.2.2⟩
  | tail _ hstep ih => exact ih.tail ⟨hsub hstep.1, hsub hstep.2.1, hstep.2.2⟩

private lemma posReachesIn_trans_reachesIn {V : Type*} {D : Digraph V} {S : Finset V} {u v w : V}
    (h1 : D.PosReachesIn S u v) (h2 : D.ReachesIn S v w) : D.PosReachesIn S u w := by
  rcases h2 with ⟨_, _, hgen⟩
  induction hgen with
  | refl => exact h1
  | tail _ hstep ih => exact (ih hstep.1).tail hstep

private lemma posReachesIn_of_reachesIn_ne {V : Type*} {D : Digraph V} {S : Finset V} {u v : V}
    (h : D.ReachesIn S u v) (hne : u ≠ v) : D.PosReachesIn S u v := by
  rcases Relation.ReflTransGen.cases_head h.2.2 with rfl | ⟨w, hstep, hrest⟩
  · exact (hne rfl).elim
  · exact Relation.TransGen.head' hstep hrest

private lemma reachesIn_of_posReachesIn {V : Type*} {D : Digraph V} {S : Finset V} {u v : V}
    (h : D.PosReachesIn S u v) : D.ReachesIn S u v := by
  induction h with
  | single hstep => exact reachesIn_single hstep.1 hstep.2.1 hstep.2.2
  | tail _ hstep ih => exact reachesIn_trans ih (reachesIn_single hstep.1 hstep.2.1 hstep.2.2)

private lemma reachesIn_subset_of_endpoints {V : Type*} {D : Digraph V} {A B : Finset V}
    {x y : V} (hxy : D.ReachesIn A x y)
    (hB : ∀ z, D.ReachesIn A x z → D.ReachesIn A z y → z ∈ B) :
    D.ReachesIn B x y := by
  have hyA : y ∈ A := hxy.2.1
  have hgen := hxy.2.2
  induction hgen using Relation.ReflTransGen.head_induction_on with
  | refl => exact reachesIn_refl (hB y (reachesIn_refl hyA) (reachesIn_refl hyA))
  | @head a b hstep hrest ih =>
    have haB : a ∈ B := hB a (reachesIn_refl hstep.1) ⟨hstep.1, hyA, hrest.head hstep⟩
    have hrestIn : D.ReachesIn A b y := ⟨hstep.2.1, hyA, hrest⟩
    have hbB : b ∈ B := hB b (reachesIn_single hstep.1 hstep.2.1 hstep.2.2) hrestIn
    have hBy : D.ReachesIn B b y := ih hrestIn (fun z hbz hzy =>
      hB z (reachesIn_trans (reachesIn_single hstep.1 hstep.2.1 hstep.2.2) hbz) hzy)
    exact reachesIn_trans (reachesIn_single haB hbB hstep.2.2) hBy

private lemma isAcyclicOn_mono {V : Type*} {D : Digraph V} {S₁ S₂ : Finset V}
    (hsub : S₁ ⊆ S₂) (h : D.IsAcyclicOn S₂) : D.IsAcyclicOn S₁ :=
  fun u hu => h u (posReachesIn_mono hsub hu)

private lemma isAcyclicOn_of_card_le_one {V : Type*} {D : Digraph V} {S : Finset V}
    (hcard : S.card ≤ 1) : D.IsAcyclicOn S := by
  intro u hu
  rcases Relation.TransGen.head'_iff.mp hu with ⟨w, hstep, _⟩
  have heq : u = w := Finset.card_le_one.mp hcard u hstep.1 w hstep.2.1
  subst heq
  exact D.loopless u hstep.2.2

private lemma exists_closed_walk_of_posReachesIn {V : Type*} {D : Digraph V} {S : Finset V}
    {u : V} (h : D.PosReachesIn S u u) :
    ∃ L : List V, 1 ≤ L.length ∧ (∀ v ∈ L, v ∈ S) ∧
      ∀ (i : ℕ) (hi : i < L.length),
        D.adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
  have hpath : ∀ {a b : V},
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y) a b →
      ∃ L : List V, (∀ v ∈ L, v ∈ S) ∧ (L = [] → a = b) ∧
        (∀ hne : 0 < L.length, L[0]'hne = a) ∧
        (∀ (i : ℕ) (hi : i < L.length),
          D.adj (L[i]'hi) (if h' : i + 1 < L.length then L[i + 1]'h' else b)) := by
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨[], by simp, fun _ => rfl, fun h => by simp at h, fun _ hi => by simp at hi⟩
    | @head x y hstep hrest ih =>
      obtain ⟨L, hLS, hnil, hhead, hLadj⟩ := ih
      refine ⟨x :: L, ?_, by simp, fun _ => rfl, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hvL
        · exact hstep.1
        · exact hLS v hvL
      · intro i hi
        cases i with
        | zero =>
          by_cases hL : L = []
          · subst hL
            have hyb : y = b := hnil rfl
            simpa [hyb] using hstep.2.2
          · have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
            have h0 : L[0]'hpos = y := hhead hpos
            have h1 : 1 < (x :: L).length := by simp; omega
            simp only [List.getElem_cons_zero, Nat.zero_add, h1, dite_true,
              List.getElem_cons_succ, h0]
            exact hstep.2.2
        | succ j =>
          have hj : j < L.length := by simpa using hi
          have hstepJ := hLadj j hj
          by_cases hj1 : j + 1 < L.length
          · have h1 : j + 1 + 1 < (x :: L).length := by simp; omega
            simp only [List.getElem_cons_succ, h1, dite_true]
            simpa [hj1] using hstepJ
          · have h1 : ¬ (j + 1 + 1 < (x :: L).length) := by simp; omega
            simp only [List.getElem_cons_succ, h1, dite_false]
            simpa [hj1] using hstepJ
  rcases Relation.TransGen.head'_iff.mp h with ⟨w, hstep, hrest⟩
  obtain ⟨L, hLS, hnil, hhead, hLadj⟩ := hpath hrest
  refine ⟨u :: L, by simp, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hvL
    · exact hstep.1
    · exact hLS v hvL
  · intro i hi
    cases i with
    | zero =>
      by_cases hL : L = []
      · subst hL
        have hwu : w = u := hnil rfl
        simpa [hwu] using hstep.2.2
      · have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
        have h0 : L[0]'hpos = w := hhead hpos
        have hmod : (0 + 1) % (u :: L).length = 1 := Nat.mod_eq_of_lt (by simp; omega)
        simp only [List.getElem_cons_zero, hmod, List.getElem_cons_succ, h0]
        exact hstep.2.2
    | succ j =>
      have hj : j < L.length := by simpa using hi
      have hstepJ := hLadj j hj
      by_cases hj1 : j + 1 < L.length
      · have hmod : (j + 1 + 1) % (u :: L).length = j + 1 + 1 :=
          Nat.mod_eq_of_lt (by simp; omega)
        simp only [List.getElem_cons_succ, hmod]
        simpa [hj1] using hstepJ
      · have hlen : j + 1 = L.length := by omega
        have hmod : (j + 1 + 1) % (u :: L).length = 0 := by
          simp [hlen]
        simp only [List.getElem_cons_succ, hmod, List.getElem_cons_zero]
        simpa [hj1] using hstepJ

private lemma simpleCycle_of_closed_walk {V : Type*} {D : Digraph V} {S : Finset V} :
    ∀ n : ℕ, ∀ L : List V, L.length = n → 1 ≤ L.length → (∀ v ∈ L, v ∈ S) →
      (∀ (i : ℕ) (hi : i < L.length),
        D.adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))) →
      D.HasDirCycleOn S := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hlen hpos hLS hadj
    by_cases h1 : L.length = 1
    · have h0 : 0 < L.length := by omega
      have hloop := hadj 0 h0
      have hmod : (0 + 1) % L.length = 0 := by simp [h1]
      simp only [hmod] at hloop
      exact (D.loopless _ hloop).elim
    · by_cases hnodup : L.Nodup
      · exact ⟨L, ⟨by omega, hnodup, hadj⟩, hLS⟩
      · classical
        have hdup : ∃ i j : ℕ, ∃ hi : i < L.length, ∃ hj : j < L.length,
            i < j ∧ L[i]'hi = L[j]'hj := by
          by_contra hno
          push Not at hno
          apply hnodup
          rw [List.nodup_iff_injective_get]
          intro ⟨a, ha⟩ ⟨b, hb⟩ hab
          ext
          rcases lt_trichotomy a b with hlt | heq | hgt
          · exact (hno a b ha hb hlt hab).elim
          · exact heq
          · exact (hno b a hb ha hgt hab.symm).elim
        obtain ⟨i, j, hi, hj, hij, heq⟩ := hdup
        let L' : List V := (L.drop i).take (j - i)
        have hlen' : L'.length = j - i := by
          simp [L', List.length_take, List.length_drop]
          omega
        have hget' : ∀ (t : ℕ) (ht : t < L'.length),
            L'[t]'ht = L[i + t]'(by omega) := by
          intro t ht
          simp [L', List.getElem_take, List.getElem_drop]
        refine ih (j - i) (by omega) L' hlen' (by omega) ?_ ?_
        · intro v hv
          exact hLS v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
        · intro t ht
          have h1t := hget' t ht
          rw [h1t]
          by_cases hlast : t + 1 < L'.length
          · have hmod : (t + 1) % L'.length = t + 1 := Nat.mod_eq_of_lt hlast
            have h2t := hget' (t + 1) hlast
            simp only [hmod, h2t]
            have hmodL : (i + t + 1) % L.length = i + (t + 1) := by
              rw [Nat.add_assoc]
              exact Nat.mod_eq_of_lt (by omega)
            have hstep := hadj (i + t) (by omega)
            simp only [hmodL] at hstep
            exact hstep
          · have ht_eq : t + 1 = L'.length := by omega
            have hmod : (t + 1) % L'.length = 0 := by simp [ht_eq]
            have h2t := hget' 0 (by omega)
            simp only [hmod, h2t, Nat.add_zero, heq]
            have hidx : i + t + 1 = j := by omega
            have hmodL : (i + t + 1) % L.length = j := by
              rw [hidx]
              exact Nat.mod_eq_of_lt hj
            have hstep := hadj (i + t) (by omega)
            simp only [hmodL] at hstep
            exact hstep

private lemma hasDirCycleOn_iff_not_isAcyclicOn {V : Type*} {D : Digraph V} {S : Finset V} :
    D.HasDirCycleOn S ↔ ¬ D.IsAcyclicOn S := by
  constructor
  · rintro ⟨L, ⟨hlen, _, hadj⟩, hLS⟩ hacyc
    have h01 := hadj 0 (by omega)
    have hmod1 : (0 + 1) % L.length = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod1] at h01
    have hback : ∀ m : ℕ, 1 ≤ m → m ≤ L.length →
        D.ReachesIn S (L[1]'(by omega)) (L[m % L.length]'(Nat.mod_lt _ (by omega))) := by
      intro m hm hml
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          have hmod1' : 1 % L.length = 1 := Nat.mod_eq_of_lt (by omega)
          simpa [hmod1'] using reachesIn_refl (hLS _ (List.getElem_mem (by omega)))
        · have hprev := ih (by omega) (by omega)
          have hkm : m % L.length = m := Nat.mod_eq_of_lt (by omega)
          have hstep := hadj m (by omega)
          have hprev' : D.ReachesIn S (L[1]'(by omega)) (L[m]'(by omega)) := by
            simpa [hkm] using hprev
          exact reachesIn_trans hprev'
            (reachesIn_single (hLS _ (List.getElem_mem _)) (hLS _ (List.getElem_mem _)) hstep)
    have hloop := hback L.length (by omega) le_rfl
    simp only [Nat.mod_self] at hloop
    have hpos : D.PosReachesIn S (L[0]'(by omega)) (L[0]'(by omega)) :=
      Relation.TransGen.head'
        ⟨hLS _ (List.getElem_mem _), hLS _ (List.getElem_mem _), h01⟩ hloop.2.2
    exact hacyc _ hpos
  · intro hnot
    unfold Digraph.IsAcyclicOn at hnot
    push Not at hnot
    obtain ⟨u, hu⟩ := hnot
    obtain ⟨L, hpos, hLS, hadj⟩ := exists_closed_walk_of_posReachesIn hu
    exact simpleCycle_of_closed_walk L.length L rfl hpos hLS hadj

private lemma isFVS_iff_hits_cycles {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {F : Finset V} :
    D.IsFVS F ↔ ∀ L : List V, D.IsSimpleCycle L → ∃ v ∈ L, v ∈ F := by
  unfold Digraph.IsFVS
  rw [← not_iff_not, ← hasDirCycleOn_iff_not_isAcyclicOn]
  simp [Digraph.HasDirCycleOn]

private lemma isSimpleCycle_map_comap {V W : Type*} {D : Digraph W} {e : V ≃ W} {L : List V}
    (hL : (D.comap e).IsSimpleCycle L) : D.IsSimpleCycle (L.map e) := by
  rcases hL with ⟨hlen, hnodup, hadj⟩
  refine ⟨by simpa using hlen, hnodup.map e.injective, ?_⟩
  intro i hi
  have hi' : i < L.length := by simpa using hi
  have h := hadj i hi'
  simpa [Digraph.comap, List.length_map, List.getElem_map] using h

private lemma isSimpleCycle_digon {V : Type*} {D : Digraph V} {u v : V}
    (huv : D.adj u v) (hvu : D.adj v u) : D.IsSimpleCycle [u, v] := by
  have hne : u ≠ v := fun h => D.loopless u (h ▸ huv)
  refine ⟨by simp, by simp [hne], ?_⟩
  intro i hi
  match i with
  | 0 => simpa using huv
  | 1 => simpa using hvu
  | _ + 2 => simp at hi

end ReachabilityHelpers

/-! ## PART A — Unified Directed Modular Decomposition (Gallai 1967 / Ehrenfeucht–Rozenberg) -/

/-! ### Section 1: Arbitrary Relations, Module Uncrossing, and Symmetric-Difference Criterion -/

/-- A subset `M` is a module of an arbitrary binary relation `R`. -/
def IsRelModule {V : Type*} (R : V → V → Prop) (M : Finset V) : Prop :=
  ∀ u ∈ M, ∀ v ∈ M, ∀ w : V, w ∉ M → (R u w ↔ R v w) ∧ (R w u ↔ R w v)

/-- A subset `M` is a module of a digraph `D`: all vertices in `M` share exterior adjacencies. -/
def Digraph.IsModule {V : Type*} (D : Digraph V) (M : Finset V) : Prop :=
  ∀ u ∈ M, ∀ v ∈ M, ∀ w : V, w ∉ M → (D.adj u w ↔ D.adj v w) ∧ (D.adj w u ↔ D.adj w v)

/-- Two finite sets overlap iff their intersection and both differences are nonempty. -/
def Overlaps {V : Type*} [DecidableEq V] (A B : Finset V) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty

/-- A strong module of `D` is a module that overlaps no other module of `D`. -/
def Digraph.IsStrongModule {V : Type*} [DecidableEq V] (D : Digraph V) (M : Finset V) : Prop :=
  D.IsModule M ∧ ∀ N : Finset V, D.IsModule N → ¬ Overlaps M N

/-- A proper nontrivial module satisfies `2 ≤ |M| < |V|`. -/
def Digraph.IsProperNontrivialModule {V : Type*} [Fintype V] (D : Digraph V)
    (M : Finset V) : Prop :=
  D.IsModule M ∧ 2 ≤ M.card ∧ M.card < Fintype.card V

/-- A digraph is prime iff it admits no proper nontrivial module. -/
def Digraph.IsPrime {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  ∀ M : Finset V, ¬ D.IsProperNontrivialModule M

/-- Arbitrary binary relations have the exact same modules as their off-diagonal loopless
digraphs `Digraph.ofRel R`. -/
theorem isRelModule_iff_ofRel {V : Type*} (R : V → V → Prop) (M : Finset V) :
    IsRelModule R M ↔ (Digraph.ofRel R).IsModule M := by
  constructor
  · intro h u hu v hv w hw
    have huw : u ≠ w := fun heq => hw (heq ▸ hu)
    have hvw : v ≠ w := fun heq => hw (heq ▸ hv)
    obtain ⟨h1, h2⟩ := h u hu v hv w hw
    exact ⟨by simp [Digraph.ofRel, huw, hvw, h1],
      by simp [Digraph.ofRel, huw.symm, hvw.symm, h2]⟩
  · intro h u hu v hv w hw
    have huw : u ≠ w := fun heq => hw (heq ▸ hu)
    have hvw : v ≠ w := fun heq => hw (heq ▸ hv)
    obtain ⟨h1, h2⟩ := h u hu v hv w hw
    exact ⟨by simpa [Digraph.ofRel, huw, hvw] using h1,
      by simpa [Digraph.ofRel, huw.symm, hvw.symm] using h2⟩

/-- info: 'DirectedModularAndHavens.isRelModule_iff_ofRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isRelModule_iff_ofRel

/-- Arc reversal preserves modules identically. -/
theorem isModule_op_iff {V : Type*} (D : Digraph V) (M : Finset V) :
    D.op.IsModule M ↔ D.IsModule M := by
  constructor <;> intro h u hu v hv w hw
  · exact ⟨(h u hu v hv w hw).2, (h u hu v hv w hw).1⟩
  · exact ⟨(h u hu v hv w hw).2, (h u hu v hv w hw).1⟩

/-- info: 'DirectedModularAndHavens.isModule_op_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isModule_op_iff

/-- Off-diagonal complementation preserves modules identically. -/
theorem isModule_compl_iff {V : Type*} (D : Digraph V) (M : Finset V) :
    D.compl.IsModule M ↔ D.IsModule M := by
  constructor <;> intro h u hu v hv w hw
  · have huw : u ≠ w := fun heq => hw (heq ▸ hu)
    have hvw : v ≠ w := fun heq => hw (heq ▸ hv)
    obtain ⟨h1, h2⟩ := h u hu v hv w hw
    dsimp [Digraph.compl] at h1 h2
    simp only [huw, hvw, huw.symm, hvw.symm, not_false_eq_true, true_and] at h1 h2
    exact ⟨not_iff_not.mp h1, not_iff_not.mp h2⟩
  · have huw : u ≠ w := fun heq => hw (heq ▸ hu)
    have hvw : v ≠ w := fun heq => hw (heq ▸ hv)
    obtain ⟨h1, h2⟩ := h u hu v hv w hw
    exact ⟨by simp [Digraph.compl, huw, hvw, h1],
      by simp [Digraph.compl, huw.symm, hvw.symm, h2]⟩

/-- info: 'DirectedModularAndHavens.isModule_compl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isModule_compl_iff

/-- Unconditional intersection closure of modules. -/
theorem module_inter {V : Type*} [DecidableEq V] {D : Digraph V} {M₁ M₂ : Finset V}
    (h₁ : D.IsModule M₁) (h₂ : D.IsModule M₂) : D.IsModule (M₁ ∩ M₂) := by
  intro u hu v hv w hw
  rw [Finset.mem_inter] at hu hv hw
  by_cases hw₁ : w ∈ M₁
  · have hw₂ : w ∉ M₂ := fun h => hw ⟨hw₁, h⟩
    exact h₂ u hu.2 v hv.2 w hw₂
  · exact h₁ u hu.1 v hv.1 w hw₁

/-- info: 'DirectedModularAndHavens.module_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms module_inter

/-- Union closure of intersecting modules. -/
theorem module_union {V : Type*} [DecidableEq V] {D : Digraph V} {M₁ M₂ : Finset V}
    (h₁ : D.IsModule M₁) (h₂ : D.IsModule M₂) (hinter : (M₁ ∩ M₂).Nonempty) :
    D.IsModule (M₁ ∪ M₂) := by
  obtain ⟨z, hz⟩ := hinter
  rw [Finset.mem_inter] at hz
  intro u hu v hv w hw
  rw [Finset.mem_union] at hu hv hw
  push Not at hw
  have hcomp : ∀ x, x ∈ M₁ ∨ x ∈ M₂ → (D.adj x w ↔ D.adj z w) ∧ (D.adj w x ↔ D.adj w z) := by
    intro x hx
    rcases hx with hx₁ | hx₂
    · exact h₁ x hx₁ z hz.1 w hw.1
    · exact h₂ x hx₂ z hz.2 w hw.2
  have hu' := hcomp u hu
  have hv' := hcomp v hv
  exact ⟨hu'.1.trans hv'.1.symm, hu'.2.trans hv'.2.symm⟩

/-- info: 'DirectedModularAndHavens.module_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms module_union

/-- Set-difference closure of modules (`M₁ \ M₂` is a module whenever `M₂ \ M₁` is nonempty). -/
theorem module_sdiff {V : Type*} [DecidableEq V] {D : Digraph V} {M₁ M₂ : Finset V}
    (h₁ : D.IsModule M₁) (h₂ : D.IsModule M₂) (hdiff : (M₂ \ M₁).Nonempty) :
    D.IsModule (M₁ \ M₂) := by
  obtain ⟨y, hy⟩ := hdiff
  rw [Finset.mem_sdiff] at hy
  intro u hu v hv w hw
  rw [Finset.mem_sdiff] at hu hv hw
  by_cases hw₁ : w ∈ M₁
  · have hw₂ : w ∈ M₂ := by
      by_contra hnot
      exact hw ⟨hw₁, hnot⟩
    have huy := h₂ w hw₂ y hy.1 u hu.2
    have hvy := h₂ w hw₂ y hy.1 v hv.2
    have huvy := h₁ u hu.1 v hv.1 y hy.2
    exact ⟨huy.2.trans (huvy.1.trans hvy.2.symm), huy.1.trans (huvy.2.trans hvy.1.symm)⟩
  · exact h₁ u hu.1 v hv.1 w hw₁

/-- info: 'DirectedModularAndHavens.module_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms module_sdiff

/-- Overlapping modules induce a single constant 2-bit relation `(p, q)` across the three
disjoint blocks `(M₁ \ M₂, M₁ ∩ M₂, M₂ \ M₁)`. -/
theorem overlap_uniform_cross_type {V : Type*} [DecidableEq V] {D : Digraph V} {M₁ M₂ : Finset V}
    (h₁ : D.IsModule M₁) (h₂ : D.IsModule M₂)
    {a₀ c₀ : V} (ha₀ : a₀ ∈ M₁ \ M₂) (hc₀ : c₀ ∈ M₂ \ M₁) :
    ∀ a ∈ M₁ \ M₂, ∀ b ∈ M₁ ∩ M₂, ∀ c ∈ M₂ \ M₁,
      ((D.adj a b ↔ D.adj a₀ c₀) ∧ (D.adj a c ↔ D.adj a₀ c₀) ∧ (D.adj b c ↔ D.adj a₀ c₀)) ∧
      ((D.adj b a ↔ D.adj c₀ a₀) ∧ (D.adj c a ↔ D.adj c₀ a₀) ∧ (D.adj c b ↔ D.adj c₀ a₀)) := by
  rw [Finset.mem_sdiff] at ha₀ hc₀
  intro a ha b hb c hc
  rw [Finset.mem_sdiff] at ha hc
  rw [Finset.mem_inter] at hb
  have h_ac_a0c : (D.adj a c ↔ D.adj a₀ c) ∧ (D.adj c a ↔ D.adj c a₀) :=
    h₁ a ha.1 a₀ ha₀.1 c hc.2
  have h_a0c_a0c0 : (D.adj c a₀ ↔ D.adj c₀ a₀) ∧ (D.adj a₀ c ↔ D.adj a₀ c₀) :=
    h₂ c hc.1 c₀ hc₀.1 a₀ ha₀.2
  have h_ab_ac : (D.adj b a ↔ D.adj c a) ∧ (D.adj a b ↔ D.adj a c) :=
    h₂ b hb.2 c hc.1 a ha.2
  have h_bc_ac : (D.adj b c ↔ D.adj a c) ∧ (D.adj c b ↔ D.adj c a) :=
    h₁ b hb.1 a ha.1 c hc.2
  have hac : D.adj a c ↔ D.adj a₀ c₀ := h_ac_a0c.1.trans h_a0c_a0c0.2
  have hca : D.adj c a ↔ D.adj c₀ a₀ := h_ac_a0c.2.trans h_a0c_a0c0.1
  exact ⟨⟨h_ab_ac.2.trans hac, hac, h_bc_ac.1.trans hac⟩,
    ⟨h_ab_ac.1.trans hca, hca, h_bc_ac.2.trans hca⟩⟩

/-- info: 'DirectedModularAndHavens.overlap_uniform_cross_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms overlap_uniform_cross_type

/-- Exact symmetric-difference criterion: for overlapping modules `M₁, M₂`, `M₁ △ M₂` is a module
iff the induced cross-relation `(p, q)` is symmetric (`p ↔ q`). -/
theorem module_symmDiff_iff {V : Type*} [DecidableEq V] {D : Digraph V} {M₁ M₂ : Finset V}
    (h₁ : D.IsModule M₁) (h₂ : D.IsModule M₂) (hov : Overlaps M₁ M₂)
    {a₀ c₀ : V} (ha₀ : a₀ ∈ M₁ \ M₂) (hc₀ : c₀ ∈ M₂ \ M₁) :
    D.IsModule (symmDiff M₁ M₂) ↔ (D.adj a₀ c₀ ↔ D.adj c₀ a₀) := by
  have hcross := overlap_uniform_cross_type h₁ h₂ ha₀ hc₀
  constructor
  · intro hsd
    obtain ⟨b, hb⟩ := hov.1
    have ha_sd : a₀ ∈ symmDiff M₁ M₂ := Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp ha₀))
    have hc_sd : c₀ ∈ symmDiff M₁ M₂ := Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hc₀))
    have hb_not : b ∉ symmDiff M₁ M₂ := by
      rw [Finset.mem_symmDiff]
      rintro (⟨_, h2⟩ | ⟨_, h1⟩)
      · exact h2 (Finset.mem_inter.mp hb).2
      · exact h1 (Finset.mem_inter.mp hb).1
    have heq := (hsd a₀ ha_sd c₀ hc_sd b hb_not).1
    have hrel := hcross a₀ ha₀ b hb c₀ hc₀
    exact hrel.1.1.symm.trans (heq.trans hrel.2.2.2)
  · intro hpq u hu v hv w hw
    by_cases hwU : w ∈ M₁ ∪ M₂
    · have hwB : w ∈ M₁ ∩ M₂ := by
        rw [Finset.mem_union] at hwU
        rw [Finset.mem_symmDiff] at hw
        push Not at hw
        rw [Finset.mem_inter]
        rcases hwU with h1w | h2w
        · exact ⟨h1w, hw.1 h1w⟩
        · exact ⟨hw.2 h2w, h2w⟩
      have hval : ∀ x ∈ symmDiff M₁ M₂,
          (D.adj x w ↔ D.adj a₀ c₀) ∧ (D.adj w x ↔ D.adj a₀ c₀) := by
        intro x hx
        rcases Finset.mem_symmDiff.mp hx with hxA | hxC
        · have hrel := hcross x (Finset.mem_sdiff.mpr hxA) w hwB c₀ hc₀
          exact ⟨hrel.1.1, hrel.2.1.trans hpq.symm⟩
        · have hrel := hcross a₀ ha₀ w hwB x (Finset.mem_sdiff.mpr hxC)
          exact ⟨hrel.2.2.2.trans hpq.symm, hrel.1.2.2⟩
      exact ⟨(hval u hu).1.trans (hval v hv).1.symm, (hval u hu).2.trans (hval v hv).2.symm⟩
    · have hU := module_union h₁ h₂ hov.1
      have hsub : symmDiff M₁ M₂ ⊆ M₁ ∪ M₂ := Finset.symmDiff_subset_union
      exact hU u (hsub hu) v (hsub hv) w hwU

/-- info: 'DirectedModularAndHavens.module_symmDiff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms module_symmDiff_iff

/-- The transitive 3-tournament `T₃` (`0 → 1 → 2`, `0 → 2`). -/
def transT3 : Digraph (Fin 3) where
  adj u v := u < v
  loopless _ h := lt_irrefl _ h

/-- Minimal asymmetric separation: in `T₃`, `{0, 1}` and `{1, 2}` are overlapping modules whose
symmetric difference `{0, 2}` is not a module. -/
theorem t3_symmDiff_not_module :
    transT3.IsModule ({0, 1} : Finset (Fin 3)) ∧
    transT3.IsModule ({1, 2} : Finset (Fin 3)) ∧
    Overlaps ({0, 1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) ∧
    ¬ transT3.IsModule (symmDiff ({0, 1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))) := by
  have h1 : transT3.IsModule ({0, 1} : Finset (Fin 3)) := by
    intro u hu v hv w hw
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp [transT3] at hu hv hw ⊢
  have h2 : transT3.IsModule ({1, 2} : Finset (Fin 3)) := by
    intro u hu v hv w hw
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp [transT3] at hu hv hw ⊢
  have hov : Overlaps ({0, 1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) := by
    refine ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩⟩
  refine ⟨h1, h2, hov, ?_⟩
  rw [module_symmDiff_iff h1 h2 hov (a₀ := 0) (c₀ := 2) (by decide) (by decide)]
  simp [transT3]

/-- info: 'DirectedModularAndHavens.t3_symmDiff_not_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms t3_symmDiff_not_module

/-! ### Section 2: Strong-Module Laminarity, Canonical Partition, and Lex Reconstruction -/

/-- Strong modules of any digraph form a laminar family. -/
theorem strongModules_laminar {V : Type*} [DecidableEq V] {D : Digraph V} {M₁ M₂ : Finset V}
    (h₁ : D.IsStrongModule M₁) (h₂ : D.IsStrongModule M₂) :
    Disjoint M₁ M₂ ∨ M₁ ⊆ M₂ ∨ M₂ ⊆ M₁ := by
  by_cases hdisj : Disjoint M₁ M₂
  · exact Or.inl hdisj
  · right
    by_cases hsub1 : M₁ ⊆ M₂
    · exact Or.inl hsub1
    · right
      by_contra hsub2
      have hinter : (M₁ ∩ M₂).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hdisj
      have hd1 : (M₁ \ M₂).Nonempty := Finset.sdiff_nonempty.mpr hsub1
      have hd2 : (M₂ \ M₁).Nonempty := Finset.sdiff_nonempty.mpr hsub2
      exact h₁.2 M₂ h₂.1 ⟨hinter, hd1, hd2⟩

/-- info: 'DirectedModularAndHavens.strongModules_laminar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strongModules_laminar

private lemma isStrongModule_singleton {V : Type*} [DecidableEq V] (D : Digraph V) (v : V) :
    D.IsStrongModule {v} := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy w _
    rw [Finset.mem_singleton] at hx hy
    subst hx; subst hy
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro N _ ⟨⟨z, hz⟩, ⟨x, hx⟩, _⟩
    rw [Finset.mem_inter, Finset.mem_singleton] at hz
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
    exact hx.2 (hx.1.trans hz.1.symm ▸ hz.2)

/-- A proper strong module is a nonempty strong module strictly contained in `Finset.univ`. -/
def Digraph.IsProperStrongModule {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (M : Finset V) : Prop :=
  D.IsStrongModule M ∧ M.Nonempty ∧ M ≠ Finset.univ

/-- A maximal proper strong module is inclusion-maximal among proper strong modules. -/
def Digraph.IsMaxProperStrongModule {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (M : Finset V) : Prop :=
  D.IsProperStrongModule M ∧ ∀ N : Finset V, D.IsProperStrongModule N → M ⊆ N → N = M

/-- The canonical finset `P(D)` of all maximal proper strong modules of `D`. -/
noncomputable def maxStrongPartition {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) : Finset (Finset V) := by
  classical
  exact (Finset.univ : Finset V).powerset.filter (fun M => D.IsMaxProperStrongModule M)

private lemma mem_maxStrongPartition {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {M : Finset V} :
    M ∈ maxStrongPartition D ↔ D.IsMaxProperStrongModule M := by
  classical
  simp [maxStrongPartition]

private lemma exists_maxProperStrongModule_superset {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {M₀ : Finset V} (hM₀ : D.IsProperStrongModule M₀) :
    ∃ M ∈ maxStrongPartition D, M₀ ⊆ M := by
  classical
  let F : Finset (Finset V) :=
    (Finset.univ : Finset V).powerset.filter (fun N => D.IsProperStrongModule N ∧ M₀ ⊆ N)
  have hne : F.Nonempty := ⟨M₀, by simp [F, hM₀]⟩
  obtain ⟨M, hMF, hmax⟩ := Finset.exists_max_image F Finset.card hne
  have hMprop : D.IsProperStrongModule M ∧ M₀ ⊆ M := by simpa [F] using hMF
  refine ⟨M, mem_maxStrongPartition.mpr ⟨hMprop.1, ?_⟩, hMprop.2⟩
  intro N hN hMN
  have hNF : N ∈ F := by simp [F, hN, hMprop.2.trans hMN]
  exact (Finset.eq_of_subset_of_card_le hMN (hmax N hNF)).symm

/-- For every finite digraph on `|V| ≥ 2`, the maximal proper strong modules form a unique
partition of `V` into at least `2` pairwise disjoint nonempty blocks. -/
theorem maxProperStrongModules_partition {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hcard : 2 ≤ Fintype.card V) :
    (∀ M₁ ∈ maxStrongPartition D, ∀ M₂ ∈ maxStrongPartition D, M₁ ≠ M₂ → Disjoint M₁ M₂) ∧
    (∀ v : V, ∃! M : Finset V, M ∈ maxStrongPartition D ∧ v ∈ M) ∧
    2 ≤ (maxStrongPartition D).card := by
  have hdisj : ∀ M₁ ∈ maxStrongPartition D, ∀ M₂ ∈ maxStrongPartition D,
      M₁ ≠ M₂ → Disjoint M₁ M₂ := by
    intro M₁ h1 M₂ h2 hne
    rw [mem_maxStrongPartition] at h1 h2
    rcases strongModules_laminar h1.1.1 h2.1.1 with hd | hsub | hsub
    · exact hd
    · exact (hne (h1.2 M₂ h2.1 hsub).symm).elim
    · exact (hne (h2.2 M₁ h1.1 hsub)).elim
  have huniq : ∀ v : V, ∃! M : Finset V, M ∈ maxStrongPartition D ∧ v ∈ M := by
    intro v
    have hsing : D.IsProperStrongModule {v} := by
      refine ⟨isStrongModule_singleton D v, Finset.singleton_nonempty v, ?_⟩
      intro heq
      have h1 : ({v} : Finset V).card = Fintype.card V := by rw [heq, Finset.card_univ]
      simp at h1
      omega
    obtain ⟨M, hM, hvM⟩ := exists_maxProperStrongModule_superset hsing
    refine ⟨M, ⟨hM, hvM (Finset.mem_singleton_self v)⟩, ?_⟩
    rintro M' ⟨hM', hvM'⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj M' hM' M hM hne) hvM' (hvM (Finset.mem_singleton_self v))
  have hge2 : 2 ≤ (maxStrongPartition D).card := by
    have hv1 : (Finset.univ : Finset V).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    obtain ⟨v₁, _⟩ := hv1
    obtain ⟨M₁, ⟨hM₁, hv₁M₁⟩, _⟩ := huniq v₁
    have hprop := (mem_maxStrongPartition.mp hM₁).1
    have hneU : (Finset.univ \ M₁).Nonempty :=
      Finset.sdiff_nonempty.mpr (fun hsub => hprop.2.2 (Finset.eq_univ_iff_forall.mpr fun x =>
        hsub (Finset.mem_univ x)))
    obtain ⟨v₂, hv₂⟩ := hneU
    rw [Finset.mem_sdiff] at hv₂
    obtain ⟨M₂, ⟨hM₂, hv₂M₂⟩, _⟩ := huniq v₂
    have hne : M₁ ≠ M₂ := fun heq => hv₂.2 (heq ▸ hv₂M₂)
    have hpair : ({M₁, M₂} : Finset (Finset V)) ⊆ maxStrongPartition D := by
      intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hX'
      · exact hM₁
      · rw [Finset.mem_singleton.mp hX']; exact hM₂
    calc 2 = ({M₁, M₂} : Finset (Finset V)).card := (Finset.card_pair hne).symm
      _ ≤ (maxStrongPartition D).card := Finset.card_le_card hpair
  exact ⟨hdisj, huniq, hge2⟩

/-- info: 'DirectedModularAndHavens.maxProperStrongModules_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms maxProperStrongModules_partition

/-- Subtype of maximal proper strong modules `P(D)` of `D`. -/
abbrev QuotientBlock {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :=
  {M : Finset V // M ∈ maxStrongPartition D}

/-- The canonical quotient digraph `Q(D) = D / P(D)` on maximal proper strong modules. -/
def quotientDigraph {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    Digraph (QuotientBlock D) where
  adj M₁ M₂ := M₁ ≠ M₂ ∧ ∃ u ∈ M₁.1, ∃ v ∈ M₂.1, D.adj u v
  loopless _ h := h.1 rfl

private lemma quotientDigraph_adj_iff_forall {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hcard : 2 ≤ Fintype.card V)
    {M₁ M₂ : QuotientBlock D} (hne : M₁ ≠ M₂)
    {u : V} (hu : u ∈ M₁.1) {v : V} (hv : v ∈ M₂.1) :
    (quotientDigraph D).adj M₁ M₂ ↔ D.adj u v := by
  have hdisj := (maxProperStrongModules_partition D hcard).1 M₁.1 M₁.2 M₂.1 M₂.2
    (fun heq => hne (Subtype.ext heq))
  have hmod1 : D.IsModule M₁.1 := (mem_maxStrongPartition.mp M₁.2).1.1.1
  have hmod2 : D.IsModule M₂.1 := (mem_maxStrongPartition.mp M₂.2).1.1.1
  constructor
  · rintro ⟨_, u', hu', v', hv', hadj⟩
    have hv'not : v' ∉ M₁.1 := Finset.disjoint_right.mp hdisj hv'
    have hunot : u ∉ M₂.1 := Finset.disjoint_left.mp hdisj hu
    have h1 : D.adj u v' ↔ D.adj u' v' := (hmod1 u hu u' hu' v' hv'not).1
    have h2 : D.adj u v ↔ D.adj u v' := (hmod2 v hv v' hv' u hunot).2
    exact h2.mpr (h1.mpr hadj)
  · intro hadj
    exact ⟨hne, u, hu, v, hv, hadj⟩

/-- The unique maximal proper strong module containing vertex `v` (for `|V| ≥ 2`). -/
noncomputable def blockOf {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hcard : 2 ≤ Fintype.card V) (v : V) : QuotientBlock D :=
  let h := (maxProperStrongModules_partition D hcard).2.1 v
  ⟨Classical.choose h, (Classical.choose_spec h).1.1⟩

private lemma mem_blockOf {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hcard : 2 ≤ Fintype.card V) (v : V) :
    v ∈ (blockOf D hcard v).1 :=
  (Classical.choose_spec ((maxProperStrongModules_partition D hcard).2.1 v)).1.2

private lemma blockOf_eq_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hcard : 2 ≤ Fintype.card V) {v : V} {M : QuotientBlock D} (hv : v ∈ M.1) :
    blockOf D hcard v = M := by
  apply Subtype.ext
  have hspec := Classical.choose_spec ((maxProperStrongModules_partition D hcard).2.1 v)
  exact (hspec.2 M.1 ⟨M.2, hv⟩).symm

/-- Canonical bijection `V ≃ Σ M : P(D), {v // v ∈ M}` for `|V| ≥ 2`. -/
noncomputable def lexQuotientEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hcard : 2 ≤ Fintype.card V) :
    V ≃ Σ M : QuotientBlock D, {v : V // v ∈ M.1} where
  toFun v := ⟨blockOf D hcard v, ⟨v, mem_blockOf D hcard v⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨M, ⟨v, hv⟩⟩
    have hM : blockOf D hcard v = M := blockOf_eq_of_mem D hcard hv
    cases hM
    rfl

/-- Exact lexicographic reconstruction: every finite digraph on `|V| ≥ 2` equals the
lexicographic substitution of its induced fibers into its maximal-strong-module quotient `Q(D)`. -/
theorem lex_quotient_reconstruction {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hcard : 2 ≤ Fintype.card V) :
    D = ((quotientDigraph D).lex (fun M => D.induce M.1)).comap (lexQuotientEquiv D hcard) := by
  have hcast : ∀ (B₁ B₂ : QuotientBlock D) (h : B₁ = B₂)
      (x : {w : V // w ∈ B₁.1}) (y : {w : V // w ∈ B₂.1}),
      (D.induce B₂.1).adj (h ▸ x) y ↔ D.adj x.1 y.1 := by
    rintro B _ rfl _ _; rfl
  apply Digraph.ext
  intro u v
  simp only [Digraph.comap, Digraph.lex, lexQuotientEquiv, Equiv.coe_fn_mk]
  by_cases hsame : blockOf D hcard u = blockOf D hcard v
  · constructor
    · intro hadj
      right
      exact ⟨hsame, (hcast _ _ hsame ⟨u, mem_blockOf D hcard u⟩
        ⟨v, mem_blockOf D hcard v⟩).mpr hadj⟩
    · rintro (hQ | ⟨heq, hH⟩)
      · exact (hQ.1 hsame).elim
      · exact (hcast _ _ heq ⟨u, mem_blockOf D hcard u⟩ ⟨v, mem_blockOf D hcard v⟩).mp hH
  · constructor
    · intro hadj
      left
      exact (quotientDigraph_adj_iff_forall D hcard hsame
        (mem_blockOf D hcard u) (mem_blockOf D hcard v)).mpr hadj
    · rintro (hQ | ⟨heq, _⟩)
      · exact (quotientDigraph_adj_iff_forall D hcard hsame
          (mem_blockOf D hcard u) (mem_blockOf D hcard v)).mp hQ
      · exact (hsame heq).elim

/-- info: 'DirectedModularAndHavens.lex_quotient_reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lex_quotient_reconstruction

private lemma quotient_lift_module {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hcard : 2 ≤ Fintype.card V) {S : Finset (QuotientBlock D)}
    (hS : (quotientDigraph D).IsModule S) :
    D.IsModule (S.biUnion fun M => M.1) := by
  intro u hu v hv w hw
  rw [Finset.mem_biUnion] at hu hv hw
  obtain ⟨Mu, hMuS, huMu⟩ := hu
  obtain ⟨Mv, hMvS, hvMv⟩ := hv
  have hMu : blockOf D hcard u = Mu := blockOf_eq_of_mem D hcard huMu
  have hMv : blockOf D hcard v = Mv := blockOf_eq_of_mem D hcard hvMv
  let Mw := blockOf D hcard w
  have hwMw : w ∈ Mw.1 := mem_blockOf D hcard w
  have hMwNotS : Mw ∉ S := fun h => hw ⟨Mw, h, hwMw⟩
  have hne_uw : Mu ≠ Mw := fun heq => hMwNotS (heq ▸ hMuS)
  have hne_vw : Mv ≠ Mw := fun heq => hMwNotS (heq ▸ hMvS)
  have h1 : D.adj u w ↔ (quotientDigraph D).adj Mu Mw :=
    (quotientDigraph_adj_iff_forall D hcard hne_uw huMu hwMw).symm
  have h2 : D.adj v w ↔ (quotientDigraph D).adj Mv Mw :=
    (quotientDigraph_adj_iff_forall D hcard hne_vw hvMv hwMw).symm
  have h3 : D.adj w u ↔ (quotientDigraph D).adj Mw Mu :=
    (quotientDigraph_adj_iff_forall D hcard hne_uw.symm hwMw huMu).symm
  have h4 : D.adj w v ↔ (quotientDigraph D).adj Mw Mv :=
    (quotientDigraph_adj_iff_forall D hcard hne_vw.symm hwMw hvMv).symm
  have hQ := hS Mu hMuS Mv hMvS Mw hMwNotS
  exact ⟨h1.trans (hQ.1.trans h2.symm), h3.trans (hQ.2.trans h4.symm)⟩

private lemma quotient_no_proper_nontrivial_strong_module {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hcard : 2 ≤ Fintype.card V) (S : Finset (QuotientBlock D))
    (hS : (quotientDigraph D).IsStrongModule S) :
    S.card = 0 ∨ S.card = 1 ∨ S.card = Fintype.card (QuotientBlock D) := by
  classical
  by_contra hcontra
  push Not at hcontra
  rcases hcontra with ⟨hne0, hne1, hneFull⟩
  have hle : S.card ≤ Fintype.card (QuotientBlock D) := Finset.card_le_univ S
  have hge2 : 2 ≤ S.card := by omega
  have hlt : S.card < Fintype.card (QuotientBlock D) := by omega
  let M : Finset V := S.biUnion (fun B => B.1)
  have hMmod : D.IsModule M := quotient_lift_module D hcard hS.1
  have hMne : M.Nonempty := by
    obtain ⟨B₀, hB₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨v₀, hv₀⟩ := (mem_maxStrongPartition.mp B₀.2).1.2.1
    exact ⟨v₀, Finset.mem_biUnion.mpr ⟨B₀, hB₀S, hv₀⟩⟩
  have hMproper : M ≠ Finset.univ := by
    have hcomp : (Finset.univ \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (QuotientBlock D)) ⊆ S :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      omega
    obtain ⟨Bout, hBout⟩ := hcomp
    rw [Finset.mem_sdiff] at hBout
    obtain ⟨vout, hvout⟩ := (mem_maxStrongPartition.mp Bout.2).1.2.1
    intro heq
    have hvM : vout ∈ M := heq ▸ Finset.mem_univ vout
    obtain ⟨B', hB'S, hvB'⟩ := Finset.mem_biUnion.mp hvM
    have hEqB : Bout = B' := by
      have h1 := blockOf_eq_of_mem D hcard hvout
      have h2 := blockOf_eq_of_mem D hcard hvB'
      exact h1.symm.trans h2
    exact hBout.2 (hEqB ▸ hB'S)
  have hMstrong : D.IsStrongModule M := by
    refine ⟨hMmod, ?_⟩
    intro N hN hov
    have hblock : ∀ B : QuotientBlock D, B.1 ⊆ N ∨ Disjoint B.1 N := by
      intro B
      have hBstrong : D.IsStrongModule B.1 := (mem_maxStrongPartition.mp B.2).1.1
      have hnotOv : ¬ Overlaps B.1 N := hBstrong.2 N hN
      by_cases hdisj : Disjoint B.1 N
      · exact Or.inr hdisj
      · by_cases hBN : B.1 ⊆ N
        · exact Or.inl hBN
        · have hNB : N ⊆ B.1 := by
            by_contra hnotNB
            exact hnotOv ⟨Finset.not_disjoint_iff_nonempty_inter.mp hdisj,
              Finset.sdiff_nonempty.mpr hBN, Finset.sdiff_nonempty.mpr hnotNB⟩
          by_cases hBS : B ∈ S
          · exfalso
            obtain ⟨x, hx⟩ := hov.2.2
            rw [Finset.mem_sdiff] at hx
            exact hx.2 (Finset.mem_biUnion.mpr ⟨B, hBS, hNB hx.1⟩)
          · exfalso
            obtain ⟨x, hx⟩ := hov.1
            rw [Finset.mem_inter] at hx
            obtain ⟨B', hB'S, hxB'⟩ := Finset.mem_biUnion.mp hx.1
            have hEqB : B = B' := (blockOf_eq_of_mem D hcard (hNB hx.2)).symm.trans
              (blockOf_eq_of_mem D hcard hxB')
            exact hBS (hEqB ▸ hB'S)
    let T : Finset (QuotientBlock D) := Finset.univ.filter (fun B => B.1 ⊆ N)
    have hN_eq : N = T.biUnion (fun B => B.1) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, T]
      constructor
      · intro hxN
        let Bx := blockOf D hcard x
        have hxBx : x ∈ Bx.1 := mem_blockOf D hcard x
        rcases hblock Bx with hsub | hdisj
        · exact ⟨Bx, hsub, hxBx⟩
        · exact (Finset.disjoint_left.mp hdisj hxBx hxN).elim
      · rintro ⟨B, hBN, hxB⟩
        exact hBN hxB
    have hTmod : (quotientDigraph D).IsModule T := by
      intro B₁ hB₁ B₂ hB₂ Bw hBw
      have hB₁N : B₁.1 ⊆ N := (Finset.mem_filter.mp hB₁).2
      have hB₂N : B₂.1 ⊆ N := (Finset.mem_filter.mp hB₂).2
      have hBwDisj : Disjoint Bw.1 N := by
        rcases hblock Bw with hsub | hdisj
        · exact (hBw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩)).elim
        · exact hdisj
      obtain ⟨u₁, hu₁⟩ := (mem_maxStrongPartition.mp B₁.2).1.2.1
      obtain ⟨u₂, hu₂⟩ := (mem_maxStrongPartition.mp B₂.2).1.2.1
      obtain ⟨w, hw⟩ := (mem_maxStrongPartition.mp Bw.2).1.2.1
      have hwNotN : w ∉ N := Finset.disjoint_left.mp hBwDisj hw
      have hne1 : B₁ ≠ Bw := fun heq => hBw (heq ▸ hB₁)
      have hne2 : B₂ ≠ Bw := fun heq => hBw (heq ▸ hB₂)
      rw [quotientDigraph_adj_iff_forall D hcard hne1 hu₁ hw,
        quotientDigraph_adj_iff_forall D hcard hne2 hu₂ hw,
        quotientDigraph_adj_iff_forall D hcard hne1.symm hw hu₁,
        quotientDigraph_adj_iff_forall D hcard hne2.symm hw hu₂]
      exact hN u₁ (hB₁N hu₁) u₂ (hB₂N hu₂) w hwNotN
    have hSTov : Overlaps S T := by
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨x, hx⟩ := hov.1
        rw [Finset.mem_inter] at hx
        obtain ⟨B, hBS, hxB⟩ := Finset.mem_biUnion.mp hx.1
        rw [hN_eq] at hx
        obtain ⟨B', hB'T, hxB'⟩ := Finset.mem_biUnion.mp hx.2
        have hEqB : B = B' :=
          (blockOf_eq_of_mem D hcard hxB).symm.trans (blockOf_eq_of_mem D hcard hxB')
        exact ⟨B, Finset.mem_inter.mpr ⟨hBS, hEqB ▸ hB'T⟩⟩
      · obtain ⟨x, hx⟩ := hov.2.1
        rw [Finset.mem_sdiff] at hx
        obtain ⟨B, hBS, hxB⟩ := Finset.mem_biUnion.mp hx.1
        refine ⟨B, Finset.mem_sdiff.mpr ⟨hBS, fun hBT => hx.2 ?_⟩⟩
        rw [hN_eq]
        exact Finset.mem_biUnion.mpr ⟨B, hBT, hxB⟩
      · obtain ⟨x, hx⟩ := hov.2.2
        rw [Finset.mem_sdiff] at hx
        rw [hN_eq] at hx
        obtain ⟨B, hBT, hxB⟩ := Finset.mem_biUnion.mp hx.1
        exact ⟨B, Finset.mem_sdiff.mpr
          ⟨hBT, fun hBS => hx.2 (Finset.mem_biUnion.mpr ⟨B, hBS, hxB⟩)⟩⟩
    exact hS.2 T hTmod hSTov
  obtain ⟨B₁, hB₁S, B₂, hB₂S, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hB₁sub : B₁.1 ⊆ M := fun x hx => Finset.mem_biUnion.mpr ⟨B₁, hB₁S, hx⟩
  have hEq : M = B₁.1 := (mem_maxStrongPartition.mp B₁.2).2 M ⟨hMstrong, hMne, hMproper⟩ hB₁sub
  obtain ⟨v₂, hv₂⟩ := (mem_maxStrongPartition.mp B₂.2).1.2.1
  have hv₂M : v₂ ∈ M := Finset.mem_biUnion.mpr ⟨B₂, hB₂S, hv₂⟩
  rw [hEq] at hv₂M
  exact hne12 ((blockOf_eq_of_mem D hcard hv₂M).symm.trans (blockOf_eq_of_mem D hcard hv₂))

/-! ### Section 3: Gallai–Ehrenfeucht–Rozenberg 4-Way Quotient Dichotomy -/

/-- A digraph is parallel (edgeless) iff it has no arcs. -/
def Digraph.IsParallel {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v : V, ¬ D.adj u v

/-- A digraph is complete bidirected iff every pair of distinct vertices has arcs in both
directions. -/
def Digraph.IsCompleteBidirected {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v : V, u ≠ v → D.adj u v

/-- A digraph is a linear order (transitive tournament) iff every pair of distinct vertices has
exactly one arc between them and adjacency is transitive. -/
def Digraph.IsTransitiveTournament {V : Type*} (D : Digraph V) : Prop :=
  (∀ u v : V, u ≠ v → (D.adj u v ↔ ¬ D.adj v u)) ∧
  (∀ u v w : V, D.adj u v → D.adj v w → D.adj u w)

/-- A prime quotient is a prime digraph on at least `3` vertices. -/
def Digraph.IsPrimeQuotient {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  D.IsPrime ∧ 3 ≤ Fintype.card V

private lemma exterior_parallel_ind {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Digraph V)
    (hnoS : ∀ S : Finset V, Q.IsStrongModule S →
      S.card = 0 ∨ S.card = 1 ∨ S.card = Fintype.card V) :
    ∀ n : ℕ, ∀ X : Finset V, X.card = n → Q.IsModule X → X.card < Fintype.card V →
      (∀ z : V, z ∉ X → ∀ x ∈ X, ¬ Q.adj x z ∧ ¬ Q.adj z x) →
      ∀ u ∈ X, ∀ v ∈ X, ¬ Q.adj u v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hcard hXmod hXlt hext u hu v hv
    by_cases hle1 : X.card ≤ 1
    · have heq : u = v := Finset.card_le_one.mp hle1 u hu v hv
      subst heq
      exact Q.loopless u
    · have hnotS : ¬ Q.IsStrongModule X := by
        intro hS
        rcases hnoS X hS with h0 | h1 | hf <;> omega
      have hov : ∃ L : Finset V, Q.IsModule L ∧ Overlaps X L := by
        by_contra hno
        push Not at hno
        exact hnotS ⟨hXmod, hno⟩
      obtain ⟨L, hLmod, hovXL⟩ := hov
      let X₁ := X ∩ L
      let X₂ := X \ L
      have hX₁mod : Q.IsModule X₁ := module_inter hXmod hLmod
      have hX₂mod : Q.IsModule X₂ := module_sdiff hXmod hLmod hovXL.2.2
      have hsum : X₁.card + X₂.card = X.card := Finset.card_inter_add_card_sdiff X L
      have hX₁pos : 0 < X₁.card := Finset.card_pos.mpr hovXL.1
      have hX₂pos : 0 < X₂.card := Finset.card_pos.mpr hovXL.2.1
      obtain ⟨z, hz⟩ := hovXL.2.2
      rw [Finset.mem_sdiff] at hz
      have hcross : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, ¬ Q.adj x₁ x₂ ∧ ¬ Q.adj x₂ x₁ := by
        intro x₁ hx₁ x₂ hx₂
        have hx₁L : x₁ ∈ L := (Finset.mem_inter.mp hx₁).2
        have hx₂NotL : x₂ ∉ L := (Finset.mem_sdiff.mp hx₂).2
        have hx₂X : x₂ ∈ X := (Finset.mem_sdiff.mp hx₂).1
        have hL := hLmod x₁ hx₁L z hz.1 x₂ hx₂NotL
        have hzX := hext z hz.2 x₂ hx₂X
        exact ⟨fun h => hzX.2 (hL.1.mp h), fun h => hzX.1 (hL.2.mp h)⟩
      have hext1 : ∀ w : V, w ∉ X₁ → ∀ x ∈ X₁, ¬ Q.adj x w ∧ ¬ Q.adj w x := by
        intro w hw x hx
        by_cases hwX : w ∈ X
        · have hwX₂ : w ∈ X₂ := Finset.mem_sdiff.mpr ⟨hwX, fun hwL =>
            hw (Finset.mem_inter.mpr ⟨hwX, hwL⟩)⟩
          exact hcross x hx w hwX₂
        · exact hext w hwX x (Finset.mem_inter.mp hx).1
      have hext2 : ∀ w : V, w ∉ X₂ → ∀ x ∈ X₂, ¬ Q.adj x w ∧ ¬ Q.adj w x := by
        intro w hw x hx
        by_cases hwX : w ∈ X
        · have hwX₁ : w ∈ X₁ := Finset.mem_inter.mpr ⟨hwX, by
            by_contra hwNotL
            exact hw (Finset.mem_sdiff.mpr ⟨hwX, hwNotL⟩)⟩
          have hc := hcross w hwX₁ x hx
          exact ⟨hc.2, hc.1⟩
        · exact hext w hwX x (Finset.mem_sdiff.mp hx).1
      by_cases huL : u ∈ L <;> by_cases hvL : v ∈ L
      · exact ih X₁.card (by omega) X₁ rfl hX₁mod (by omega) hext1
          u (Finset.mem_inter.mpr ⟨hu, huL⟩) v (Finset.mem_inter.mpr ⟨hv, hvL⟩)
      · exact (hcross u (Finset.mem_inter.mpr ⟨hu, huL⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvL⟩)).1
      · exact (hcross v (Finset.mem_inter.mpr ⟨hv, hvL⟩) u (Finset.mem_sdiff.mpr ⟨hu, huL⟩)).2
      · exact ih X₂.card (by omega) X₂ rfl hX₂mod (by omega) hext2
          u (Finset.mem_sdiff.mpr ⟨hu, huL⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvL⟩)

private lemma exterior_completeBidir_ind {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Digraph V)
    (hnoS : ∀ S : Finset V, Q.IsStrongModule S →
      S.card = 0 ∨ S.card = 1 ∨ S.card = Fintype.card V) :
    ∀ n : ℕ, ∀ X : Finset V, X.card = n → Q.IsModule X → X.card < Fintype.card V →
      (∀ z : V, z ∉ X → ∀ x ∈ X, Q.adj x z ∧ Q.adj z x) →
      ∀ u ∈ X, ∀ v ∈ X, u ≠ v → Q.adj u v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hcard hXmod hXlt hext u hu v hv huv
    by_cases hle1 : X.card ≤ 1
    · exact (huv (Finset.card_le_one.mp hle1 u hu v hv)).elim
    · have hnotS : ¬ Q.IsStrongModule X := by
        intro hS
        rcases hnoS X hS with h0 | h1 | hf <;> omega
      have hov : ∃ L : Finset V, Q.IsModule L ∧ Overlaps X L := by
        by_contra hno
        push Not at hno
        exact hnotS ⟨hXmod, hno⟩
      obtain ⟨L, hLmod, hovXL⟩ := hov
      let X₁ := X ∩ L
      let X₂ := X \ L
      have hX₁mod : Q.IsModule X₁ := module_inter hXmod hLmod
      have hX₂mod : Q.IsModule X₂ := module_sdiff hXmod hLmod hovXL.2.2
      have hsum : X₁.card + X₂.card = X.card := Finset.card_inter_add_card_sdiff X L
      have hX₁pos : 0 < X₁.card := Finset.card_pos.mpr hovXL.1
      have hX₂pos : 0 < X₂.card := Finset.card_pos.mpr hovXL.2.1
      obtain ⟨z, hz⟩ := hovXL.2.2
      rw [Finset.mem_sdiff] at hz
      have hcross : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, Q.adj x₁ x₂ ∧ Q.adj x₂ x₁ := by
        intro x₁ hx₁ x₂ hx₂
        have hx₁L : x₁ ∈ L := (Finset.mem_inter.mp hx₁).2
        have hx₂NotL : x₂ ∉ L := (Finset.mem_sdiff.mp hx₂).2
        have hx₂X : x₂ ∈ X := (Finset.mem_sdiff.mp hx₂).1
        have hL := hLmod x₁ hx₁L z hz.1 x₂ hx₂NotL
        have hzX := hext z hz.2 x₂ hx₂X
        exact ⟨hL.1.mpr hzX.2, hL.2.mpr hzX.1⟩
      have hext1 : ∀ w : V, w ∉ X₁ → ∀ x ∈ X₁, Q.adj x w ∧ Q.adj w x := by
        intro w hw x hx
        by_cases hwX : w ∈ X
        · have hwX₂ : w ∈ X₂ := Finset.mem_sdiff.mpr ⟨hwX, fun hwL =>
            hw (Finset.mem_inter.mpr ⟨hwX, hwL⟩)⟩
          exact hcross x hx w hwX₂
        · exact hext w hwX x (Finset.mem_inter.mp hx).1
      have hext2 : ∀ w : V, w ∉ X₂ → ∀ x ∈ X₂, Q.adj x w ∧ Q.adj w x := by
        intro w hw x hx
        by_cases hwX : w ∈ X
        · have hwX₁ : w ∈ X₁ := Finset.mem_inter.mpr ⟨hwX, by
            by_contra hwNotL
            exact hw (Finset.mem_sdiff.mpr ⟨hwX, hwNotL⟩)⟩
          have hc := hcross w hwX₁ x hx
          exact ⟨hc.2, hc.1⟩
        · exact hext w hwX x (Finset.mem_sdiff.mp hx).1
      by_cases huL : u ∈ L <;> by_cases hvL : v ∈ L
      · exact ih X₁.card (by omega) X₁ rfl hX₁mod (by omega) hext1
          u (Finset.mem_inter.mpr ⟨hu, huL⟩) v (Finset.mem_inter.mpr ⟨hv, hvL⟩) huv
      · exact (hcross u (Finset.mem_inter.mpr ⟨hu, huL⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvL⟩)).1
      · exact (hcross v (Finset.mem_inter.mpr ⟨hv, hvL⟩) u (Finset.mem_sdiff.mpr ⟨hu, huL⟩)).2
      · exact ih X₂.card (by omega) X₂ rfl hX₂mod (by omega) hext2
          u (Finset.mem_sdiff.mpr ⟨hu, huL⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvL⟩) huv

private lemma exterior_asym_ind {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Digraph V)
    (hnoS : ∀ S : Finset V, Q.IsStrongModule S →
      S.card = 0 ∨ S.card = 1 ∨ S.card = Fintype.card V) :
    ∀ n : ℕ, ∀ X : Finset V, X.card = n → Q.IsModule X → X.card < Fintype.card V →
      (∀ z : V, z ∉ X →
        (∀ x ∈ X, Q.adj x z ∧ ¬ Q.adj z x) ∨ (∀ x ∈ X, Q.adj z x ∧ ¬ Q.adj x z)) →
      (∀ u ∈ X, ∀ v ∈ X, u ≠ v → (Q.adj u v ↔ ¬ Q.adj v u)) ∧
      (∀ u ∈ X, ∀ v ∈ X, ∀ w ∈ X, Q.adj u v → Q.adj v w → Q.adj u w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hcard hXmod hXlt hext
    by_cases hle1 : X.card ≤ 1
    · refine ⟨fun u hu v hv huv => (huv (Finset.card_le_one.mp hle1 u hu v hv)).elim, ?_⟩
      intro u hu v hv _ _ huv _
      have heq : u = v := Finset.card_le_one.mp hle1 u hu v hv
      exact (Q.loopless u (heq ▸ huv)).elim
    · have hnotS : ¬ Q.IsStrongModule X := by
        intro hS
        rcases hnoS X hS with h0 | h1 | hf <;> omega
      have hov : ∃ L : Finset V, Q.IsModule L ∧ Overlaps X L := by
        by_contra hno
        push Not at hno
        exact hnotS ⟨hXmod, hno⟩
      obtain ⟨L, hLmod, hovXL⟩ := hov
      let X₁ := X ∩ L
      let X₂ := X \ L
      have hX₁mod : Q.IsModule X₁ := module_inter hXmod hLmod
      have hX₂mod : Q.IsModule X₂ := module_sdiff hXmod hLmod hovXL.2.2
      have hsum : X₁.card + X₂.card = X.card := Finset.card_inter_add_card_sdiff X L
      have hX₁pos : 0 < X₁.card := Finset.card_pos.mpr hovXL.1
      have hX₂pos : 0 < X₂.card := Finset.card_pos.mpr hovXL.2.1
      obtain ⟨z, hz⟩ := hovXL.2.2
      rw [Finset.mem_sdiff] at hz
      have hcross : (∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, Q.adj x₁ x₂ ∧ ¬ Q.adj x₂ x₁) ∨
          (∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, Q.adj x₂ x₁ ∧ ¬ Q.adj x₁ x₂) := by
        rcases hext z hz.2 with hXz | hzX
        · right
          intro x₁ hx₁ x₂ hx₂
          have hL := hLmod x₁ (Finset.mem_inter.mp hx₁).2 z hz.1 x₂ (Finset.mem_sdiff.mp hx₂).2
          have hxz := hXz x₂ (Finset.mem_sdiff.mp hx₂).1
          exact ⟨hL.2.mpr hxz.1, fun h => hxz.2 (hL.1.mp h)⟩
        · left
          intro x₁ hx₁ x₂ hx₂
          have hL := hLmod x₁ (Finset.mem_inter.mp hx₁).2 z hz.1 x₂ (Finset.mem_sdiff.mp hx₂).2
          have hzx := hzX x₂ (Finset.mem_sdiff.mp hx₂).1
          exact ⟨hL.1.mpr hzx.1, fun h => hzx.2 (hL.2.mp h)⟩
      have hext1 : ∀ w : V, w ∉ X₁ →
          (∀ x ∈ X₁, Q.adj x w ∧ ¬ Q.adj w x) ∨ (∀ x ∈ X₁, Q.adj w x ∧ ¬ Q.adj x w) := by
        intro w hw
        by_cases hwX : w ∈ X
        · have hwX₂ : w ∈ X₂ := Finset.mem_sdiff.mpr ⟨hwX, fun hwL =>
            hw (Finset.mem_inter.mpr ⟨hwX, hwL⟩)⟩
          rcases hcross with hc | hc
          · exact Or.inl (fun x hx => hc x hx w hwX₂)
          · exact Or.inr (fun x hx => hc x hx w hwX₂)
        · rcases hext w hwX with h1 | h2
          · exact Or.inl (fun x hx => h1 x (Finset.mem_inter.mp hx).1)
          · exact Or.inr (fun x hx => h2 x (Finset.mem_inter.mp hx).1)
      have hext2 : ∀ w : V, w ∉ X₂ →
          (∀ x ∈ X₂, Q.adj x w ∧ ¬ Q.adj w x) ∨ (∀ x ∈ X₂, Q.adj w x ∧ ¬ Q.adj x w) := by
        intro w hw
        by_cases hwX : w ∈ X
        · have hwX₁ : w ∈ X₁ := Finset.mem_inter.mpr ⟨hwX, by
            by_contra hwNotL
            exact hw (Finset.mem_sdiff.mpr ⟨hwX, hwNotL⟩)⟩
          rcases hcross with hc | hc
          · exact Or.inr (fun x hx => hc w hwX₁ x hx)
          · exact Or.inl (fun x hx => hc w hwX₁ x hx)
        · rcases hext w hwX with h1 | h2
          · exact Or.inl (fun x hx => h1 x (Finset.mem_sdiff.mp hx).1)
          · exact Or.inr (fun x hx => h2 x (Finset.mem_sdiff.mp hx).1)
      have ih1 := ih X₁.card (by omega) X₁ rfl hX₁mod (by omega) hext1
      have ih2 := ih X₂.card (by omega) X₂ rfl hX₂mod (by omega) hext2
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv
        by_cases huL : u ∈ L <;> by_cases hvL : v ∈ L
        · exact ih1.1 u (Finset.mem_inter.mpr ⟨hu, huL⟩) v (Finset.mem_inter.mpr ⟨hv, hvL⟩) huv
        · rcases hcross with hc | hc
          · have h := hc u (Finset.mem_inter.mpr ⟨hu, huL⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvL⟩)
            exact ⟨fun _ => h.2, fun _ => h.1⟩
          · have h := hc u (Finset.mem_inter.mpr ⟨hu, huL⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvL⟩)
            exact ⟨fun ha => (h.2 ha).elim, fun hna => (hna h.1).elim⟩
        · rcases hcross with hc | hc
          · have h := hc v (Finset.mem_inter.mpr ⟨hv, hvL⟩) u (Finset.mem_sdiff.mpr ⟨hu, huL⟩)
            exact ⟨fun ha => (h.2 ha).elim, fun hna => (hna h.1).elim⟩
          · have h := hc v (Finset.mem_inter.mpr ⟨hv, hvL⟩) u (Finset.mem_sdiff.mpr ⟨hu, huL⟩)
            exact ⟨fun _ => h.2, fun _ => h.1⟩
        · exact ih2.1 u (Finset.mem_sdiff.mpr ⟨hu, huL⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvL⟩) huv
      · intro u hu v hv w hw huv hvw
        by_cases huL : u ∈ L <;> by_cases hvL : v ∈ L <;> by_cases hwL : w ∈ L
        · exact ih1.2 u (Finset.mem_inter.mpr ⟨hu, huL⟩) v (Finset.mem_inter.mpr ⟨hv, hvL⟩)
            w (Finset.mem_inter.mpr ⟨hw, hwL⟩) huv hvw
        · rcases hcross with hc | hc
          · exact (hc u (Finset.mem_inter.mpr ⟨hu, huL⟩) w (Finset.mem_sdiff.mpr ⟨hw, hwL⟩)).1
          · exact ((hc v (Finset.mem_inter.mpr ⟨hv, hvL⟩) w (Finset.mem_sdiff.mpr ⟨hw, hwL⟩)).2
              hvw).elim
        · rcases hcross with hc | hc
          · exact ((hc w (Finset.mem_inter.mpr ⟨hw, hwL⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvL⟩)).2
              hvw).elim
          · exact ((hc u (Finset.mem_inter.mpr ⟨hu, huL⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvL⟩)).2
              huv).elim
        · rcases hcross with hc | hc
          · exact (hc u (Finset.mem_inter.mpr ⟨hu, huL⟩) w (Finset.mem_sdiff.mpr ⟨hw, hwL⟩)).1
          · exact ((hc u (Finset.mem_inter.mpr ⟨hu, huL⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvL⟩)).2
              huv).elim
        · rcases hcross with hc | hc
          · exact ((hc v (Finset.mem_inter.mpr ⟨hv, hvL⟩) u (Finset.mem_sdiff.mpr ⟨hu, huL⟩)).2
              huv).elim
          · exact (hc w (Finset.mem_inter.mpr ⟨hw, hwL⟩) u (Finset.mem_sdiff.mpr ⟨hu, huL⟩)).1
        · rcases hcross with hc | hc
          · exact ((hc v (Finset.mem_inter.mpr ⟨hv, hvL⟩) u (Finset.mem_sdiff.mpr ⟨hu, huL⟩)).2
              huv).elim
          · exact ((hc v (Finset.mem_inter.mpr ⟨hv, hvL⟩) w (Finset.mem_sdiff.mpr ⟨hw, hwL⟩)).2
              hvw).elim
        · rcases hcross with hc | hc
          · exact ((hc w (Finset.mem_inter.mpr ⟨hw, hwL⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvL⟩)).2
              hvw).elim
          · exact (hc w (Finset.mem_inter.mpr ⟨hw, hwL⟩) u (Finset.mem_sdiff.mpr ⟨hu, huL⟩)).1
        · exact ih2.2 u (Finset.mem_sdiff.mpr ⟨hu, huL⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvL⟩)
            w (Finset.mem_sdiff.mpr ⟨hw, hwL⟩) huv hvw

private lemma exists_source_in_transitive {V : Type*}
    {Q : Digraph V} (hT : Q.IsTransitiveTournament) {S : Finset V} (hne : S.Nonempty) :
    ∃ s ∈ S, ∀ w ∈ S, w ≠ s → Q.adj s w ∧ ¬ Q.adj w s := by
  classical
  obtain ⟨s, hsS, hmax⟩ :=
    Finset.exists_max_image S (fun x => (S.filter (fun y => Q.adj x y)).card) hne
  refine ⟨s, hsS, ?_⟩
  intro w hwS hws
  have hnotws : ¬ Q.adj w s := by
    intro hws_adj
    have hsub : insert s (S.filter (fun y => Q.adj s y)) ⊆ S.filter (fun y => Q.adj w y) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.mem_filter.mpr ⟨hsS, hws_adj⟩
      · rw [Finset.mem_filter] at hy' ⊢
        exact ⟨hy'.1, hT.2 w s y hws_adj hy'.2⟩
    have hsnot : s ∉ S.filter (fun y => Q.adj s y) := by
      simp [Q.loopless s]
    have hlt : (S.filter (fun y => Q.adj s y)).card < (S.filter (fun y => Q.adj w y)).card := by
      calc (S.filter (fun y => Q.adj s y)).card
          < (insert s (S.filter (fun y => Q.adj s y))).card := by
            rw [Finset.card_insert_of_notMem hsnot]; omega
        _ ≤ (S.filter (fun y => Q.adj w y)).card := Finset.card_le_card hsub
    exact absurd (hmax w hwS) (not_le_of_gt hlt)
  exact ⟨(hT.1 s w hws.symm).mpr hnotws, hnotws⟩

private lemma gallai_classes_exclusive {V : Type*} [Fintype V]
    (Q : Digraph V) (hcard : 2 ≤ Fintype.card V) :
    ¬ (Q.IsParallel ∧ Q.IsCompleteBidirected) ∧
    ¬ (Q.IsParallel ∧ Q.IsTransitiveTournament) ∧
    ¬ (Q.IsCompleteBidirected ∧ Q.IsTransitiveTournament) ∧
    ¬ (Q.IsParallel ∧ Q.IsPrimeQuotient) ∧
    ¬ (Q.IsCompleteBidirected ∧ Q.IsPrimeQuotient) ∧
    ¬ (Q.IsTransitiveTournament ∧ Q.IsPrimeQuotient) := by
  classical
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega :
    1 < (Finset.univ : Finset V).card)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hP, hC⟩
    exact hP a b (hC a b hab)
  · rintro ⟨hP, hT⟩
    exact hP a b ((hT.1 a b hab).mpr (hP b a))
  · rintro ⟨hC, hT⟩
    exact ((hT.1 a b hab).mp (hC a b hab)) (hC b a hab.symm)
  · rintro ⟨hP, hPr, h3⟩
    have hmod : Q.IsModule ({a, b} : Finset V) := by
      intro u _ v _ w _
      exact ⟨by simp [hP u w, hP v w], by simp [hP w u, hP w v]⟩
    exact hPr {a, b} ⟨hmod, by rw [Finset.card_pair hab], by rw [Finset.card_pair hab]; omega⟩
  · rintro ⟨hC, hPr, h3⟩
    have hmod : Q.IsModule ({a, b} : Finset V) := by
      intro u hu v hv w hw
      have huw : u ≠ w := fun heq => hw (heq ▸ hu)
      have hvw : v ≠ w := fun heq => hw (heq ▸ hv)
      exact ⟨by simp [hC u w huw, hC v w hvw], by simp [hC w u huw.symm, hC w v hvw.symm]⟩
    exact hPr {a, b} ⟨hmod, by rw [Finset.card_pair hab], by rw [Finset.card_pair hab]; omega⟩
  · rintro ⟨hT, hPr, h3⟩
    have hneU : (Finset.univ : Finset V).Nonempty := ⟨a, Finset.mem_univ a⟩
    obtain ⟨s₁, _, hs₁⟩ := exists_source_in_transitive hT hneU
    have hneE : (Finset.univ.erase s₁).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ s₁), Finset.card_univ]
      omega
    obtain ⟨s₂, hs₂E, hs₂⟩ := exists_source_in_transitive hT hneE
    have hne12 : s₁ ≠ s₂ := (Finset.mem_erase.mp hs₂E).1.symm
    have hmod : Q.IsModule ({s₁, s₂} : Finset V) := by
      intro u hu v hv w hw
      have hw1 : w ≠ s₁ := fun heq => hw (by simp [heq])
      have hw2 : w ≠ s₂ := fun heq => hw (by simp [heq])
      have hwE : w ∈ Finset.univ.erase s₁ := Finset.mem_erase.mpr ⟨hw1, Finset.mem_univ w⟩
      have hs1w := hs₁ w (Finset.mem_univ w) hw1
      have hs2w := hs₂ w hwE hw2
      have hval : ∀ x ∈ ({s₁, s₂} : Finset V), Q.adj x w ∧ ¬ Q.adj w x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hs1w
        · rw [Finset.mem_singleton.mp hx']; exact hs2w
      exact ⟨⟨fun _ => (hval v hv).1, fun _ => (hval u hu).1⟩,
        ⟨fun h => ((hval u hu).2 h).elim, fun h => ((hval v hv).2 h).elim⟩⟩
    exact hPr {s₁, s₂} ⟨hmod, by rw [Finset.card_pair hne12],
      by rw [Finset.card_pair hne12]; omega⟩

private lemma transitiveTournament_of_three_blocks {V : Type*} {Q : Digraph V} {A B C : Finset V}
    (hpart : ∀ x : V, x ∈ A ∨ x ∈ B ∨ x ∈ C)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, Q.adj a b ∧ ¬ Q.adj b a)
    (hAC : ∀ a ∈ A, ∀ c ∈ C, Q.adj a c ∧ ¬ Q.adj c a)
    (hBC : ∀ b ∈ B, ∀ c ∈ C, Q.adj b c ∧ ¬ Q.adj c b)
    (hA : (∀ u ∈ A, ∀ v ∈ A, u ≠ v → (Q.adj u v ↔ ¬ Q.adj v u)) ∧
          (∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, Q.adj u v → Q.adj v w → Q.adj u w))
    (hB : (∀ u ∈ B, ∀ v ∈ B, u ≠ v → (Q.adj u v ↔ ¬ Q.adj v u)) ∧
          (∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, Q.adj u v → Q.adj v w → Q.adj u w))
    (hC : (∀ u ∈ C, ∀ v ∈ C, u ≠ v → (Q.adj u v ↔ ¬ Q.adj v u)) ∧
          (∀ u ∈ C, ∀ v ∈ C, ∀ w ∈ C, Q.adj u v → Q.adj v w → Q.adj u w)) :
    Q.IsTransitiveTournament := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    rcases hpart u with hu | hu | hu <;> rcases hpart v with hv | hv | hv
    · exact hA.1 u hu v hv huv
    · exact ⟨fun _ => (hAB u hu v hv).2, fun _ => (hAB u hu v hv).1⟩
    · exact ⟨fun _ => (hAC u hu v hv).2, fun _ => (hAC u hu v hv).1⟩
    · exact ⟨fun h => ((hAB v hv u hu).2 h).elim, fun h => (h (hAB v hv u hu).1).elim⟩
    · exact hB.1 u hu v hv huv
    · exact ⟨fun _ => (hBC u hu v hv).2, fun _ => (hBC u hu v hv).1⟩
    · exact ⟨fun h => ((hAC v hv u hu).2 h).elim, fun h => (h (hAC v hv u hu).1).elim⟩
    · exact ⟨fun h => ((hBC v hv u hu).2 h).elim, fun h => (h (hBC v hv u hu).1).elim⟩
    · exact hC.1 u hu v hv huv
  · intro u v w huv hvw
    rcases hpart u with hu | hu | hu
    · rcases hpart w with hw | hw | hw
      · rcases hpart v with hv | hv | hv
        · exact hA.2 u hu v hv w hw huv hvw
        · exact ((hAB w hw v hv).2 hvw).elim
        · exact ((hAC w hw v hv).2 hvw).elim
      · exact (hAB u hu w hw).1
      · exact (hAC u hu w hw).1
    · rcases hpart v with hv | hv | hv
      · exact ((hAB v hv u hu).2 huv).elim
      · rcases hpart w with hw | hw | hw
        · exact ((hAB w hw v hv).2 hvw).elim
        · exact hB.2 u hu v hv w hw huv hvw
        · exact (hBC u hu w hw).1
      · rcases hpart w with hw | hw | hw
        · exact ((hAC w hw v hv).2 hvw).elim
        · exact ((hBC w hw v hv).2 hvw).elim
        · exact (hBC u hu w hw).1
    · rcases hpart v with hv | hv | hv
      · exact ((hAC v hv u hu).2 huv).elim
      · exact ((hBC v hv u hu).2 huv).elim
      · rcases hpart w with hw | hw | hw
        · exact ((hAC w hw v hv).2 hvw).elim
        · exact ((hBC w hw v hv).2 hvw).elim
        · exact hC.2 u hu v hv w hw huv hvw

private lemma no_proper_strong_module_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Digraph V) (hcard : 2 ≤ Fintype.card V)
    (hnoS : ∀ S : Finset V, Q.IsStrongModule S →
      S.card = 0 ∨ S.card = 1 ∨ S.card = Fintype.card V) :
    Q.IsParallel ∨ Q.IsCompleteBidirected ∨ Q.IsTransitiveTournament ∨ Q.IsPrimeQuotient := by
  classical
  by_cases h2 : Fintype.card V = 2
  · have huniv2 : (Finset.univ : Finset V).card = 2 := by rw [Finset.card_univ]; exact h2
    obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp huniv2
    have hmem : ∀ x : V, x = a ∨ x = b := by
      intro x
      have hx : x ∈ ({a, b} : Finset V) := huniv ▸ Finset.mem_univ x
      simpa using hx
    by_cases h1 : Q.adj a b <;> by_cases h2' : Q.adj b a
    · right; left
      intro u v huv
      rcases hmem u with rfl | rfl <;> rcases hmem v with rfl | rfl
      · exact (huv rfl).elim
      · exact h1
      · exact h2'
      · exact (huv rfl).elim
    · right; right; left
      refine ⟨?_, ?_⟩
      · intro u v huv
        rcases hmem u with rfl | rfl <;> rcases hmem v with rfl | rfl
        · exact (huv rfl).elim
        · exact ⟨fun _ => h2', fun _ => h1⟩
        · exact ⟨fun h => (h2' h).elim, fun h => (h h1).elim⟩
        · exact (huv rfl).elim
      · intro u v w huv hvw
        rcases hmem u with rfl | rfl <;> rcases hmem v with rfl | rfl <;>
          rcases hmem w with rfl | rfl <;> simp_all [Q.loopless]
    · right; right; left
      refine ⟨?_, ?_⟩
      · intro u v huv
        rcases hmem u with rfl | rfl <;> rcases hmem v with rfl | rfl
        · exact (huv rfl).elim
        · exact ⟨fun h => (h1 h).elim, fun h => (h h2').elim⟩
        · exact ⟨fun _ => h1, fun _ => h2'⟩
        · exact (huv rfl).elim
      · intro u v w huv hvw
        rcases hmem u with rfl | rfl <;> rcases hmem v with rfl | rfl <;>
          rcases hmem w with rfl | rfl <;> simp_all [Q.loopless]
    · left
      intro u v
      rcases hmem u with rfl | rfl <;> rcases hmem v with rfl | rfl
      · exact Q.loopless _
      · exact h1
      · exact h2'
      · exact Q.loopless _
  · have h3 : 3 ≤ Fintype.card V := by omega
    by_cases hPr : Q.IsPrime
    · exact Or.inr (Or.inr (Or.inr ⟨hPr, h3⟩))
    · unfold Digraph.IsPrime at hPr
      push Not at hPr
      let F : Finset (Finset V) :=
        (Finset.univ : Finset V).powerset.filter (fun M => Q.IsProperNontrivialModule M)
      have hFne : F.Nonempty := by
        obtain ⟨M₀, hM₀⟩ := hPr
        exact ⟨M₀, by simp [F, hM₀]⟩
      obtain ⟨M, hMF, hMmax⟩ := Finset.exists_max_image F Finset.card hFne
      have hMprop : Q.IsProperNontrivialModule M := by simpa [F] using hMF
      obtain ⟨hMmod, hMge2, hMlt⟩ := hMprop
      have hnotS : ¬ Q.IsStrongModule M := by
        intro hS
        rcases hnoS M hS with h0 | h1 | hf <;> omega
      have hov : ∃ N : Finset V, Q.IsModule N ∧ Overlaps M N := by
        by_contra hno
        push Not at hno
        exact hnotS ⟨hMmod, hno⟩
      obtain ⟨N, hNmod, hovMN⟩ := hov
      have hUeq : M ∪ N = Finset.univ := by
        by_contra hneU
        have hUmod : Q.IsModule (M ∪ N) := module_union hMmod hNmod hovMN.1
        have hUlt : (M ∪ N).card < Fintype.card V := by
          rw [← Finset.card_univ]
          exact Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hneU⟩)
        have hMltU : M.card < (M ∪ N).card := by
          obtain ⟨y, hy⟩ := hovMN.2.2
          rw [Finset.mem_sdiff] at hy
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_union_left, fun heq => hy.2 (heq ▸ Finset.mem_union_right M hy.1)⟩)
        have hUF : M ∪ N ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            hUmod, by omega, hUlt⟩
        exact absurd (hMmax (M ∪ N) hUF) (not_le_of_gt hMltU)
      let A := M \ N
      let B := M ∩ N
      let C := N \ M
      have hAmod : Q.IsModule A := module_sdiff hMmod hNmod hovMN.2.2
      have hBmod : Q.IsModule B := module_inter hMmod hNmod
      have hCmod : Q.IsModule C := module_sdiff hNmod hMmod hovMN.2.1
      have hpart : ∀ x : V, x ∈ A ∨ x ∈ B ∨ x ∈ C := by
        intro x
        have hxU : x ∈ M ∪ N := hUeq ▸ Finset.mem_univ x
        by_cases hxM : x ∈ M <;> by_cases hxN : x ∈ N
        · exact Or.inr (Or.inl (Finset.mem_inter.mpr ⟨hxM, hxN⟩))
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hxM, hxN⟩)
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hxN, hxM⟩))
        · exact ((Finset.mem_union.mp hxU).elim hxM hxN).elim
      have hAlt : A.card < Fintype.card V := by
        rw [← Finset.card_univ]
        obtain ⟨b, hb⟩ := hovMN.1
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun heq => (Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ b)).2
            (Finset.mem_inter.mp hb).2⟩)
      have hBlt : B.card < Fintype.card V := by
        rw [← Finset.card_univ]
        obtain ⟨a, ha⟩ := hovMN.2.1
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun heq => (Finset.mem_sdiff.mp ha).2
            (Finset.mem_inter.mp (heq ▸ Finset.mem_univ a)).2⟩)
      have hClt : C.card < Fintype.card V := by
        rw [← Finset.card_univ]
        obtain ⟨b, hb⟩ := hovMN.1
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun heq => (Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ b)).2
            (Finset.mem_inter.mp hb).1⟩)
      obtain ⟨a₀, ha₀⟩ := hovMN.2.1
      obtain ⟨b₀, hb₀⟩ := hovMN.1
      obtain ⟨c₀, hc₀⟩ := hovMN.2.2
      have hcross := overlap_uniform_cross_type hMmod hNmod ha₀ hc₀
      by_cases hp : Q.adj a₀ c₀ <;> by_cases hq : Q.adj c₀ a₀
      · right; left
        have hAB : ∀ a ∈ A, ∀ b ∈ B, Q.adj a b ∧ Q.adj b a := fun a ha b hb =>
          ⟨(hcross a ha b hb c₀ hc₀).1.1.mpr hp, (hcross a ha b hb c₀ hc₀).2.1.mpr hq⟩
        have hAC : ∀ a ∈ A, ∀ c ∈ C, Q.adj a c ∧ Q.adj c a := fun a ha c hc =>
          ⟨(hcross a ha b₀ hb₀ c hc).1.2.1.mpr hp, (hcross a ha b₀ hb₀ c hc).2.2.1.mpr hq⟩
        have hBC : ∀ b ∈ B, ∀ c ∈ C, Q.adj b c ∧ Q.adj c b := fun b hb c hc =>
          ⟨(hcross a₀ ha₀ b hb c hc).1.2.2.mpr hp, (hcross a₀ ha₀ b hb c hc).2.2.2.mpr hq⟩
        have hA := exterior_completeBidir_ind Q hnoS A.card A rfl hAmod hAlt (by
          intro z hz x hx
          rcases hpart z with h | h | h
          · exact (hz h).elim
          · exact hAB x hx z h
          · exact hAC x hx z h)
        have hB := exterior_completeBidir_ind Q hnoS B.card B rfl hBmod hBlt (by
          intro z hz x hx
          rcases hpart z with h | h | h
          · exact ⟨(hAB z h x hx).2, (hAB z h x hx).1⟩
          · exact (hz h).elim
          · exact hBC x hx z h)
        have hC := exterior_completeBidir_ind Q hnoS C.card C rfl hCmod hClt (by
          intro z hz x hx
          rcases hpart z with h | h | h
          · exact ⟨(hAC z h x hx).2, (hAC z h x hx).1⟩
          · exact ⟨(hBC z h x hx).2, (hBC z h x hx).1⟩
          · exact (hz h).elim)
        intro u v huv
        rcases hpart u with hu | hu | hu <;> rcases hpart v with hv | hv | hv
        · exact hA u hu v hv huv
        · exact (hAB u hu v hv).1
        · exact (hAC u hu v hv).1
        · exact (hAB v hv u hu).2
        · exact hB u hu v hv huv
        · exact (hBC u hu v hv).1
        · exact (hAC v hv u hu).2
        · exact (hBC v hv u hu).2
        · exact hC u hu v hv huv
      · right; right; left
        have hAB : ∀ a ∈ A, ∀ b ∈ B, Q.adj a b ∧ ¬ Q.adj b a := fun a ha b hb =>
          ⟨(hcross a ha b hb c₀ hc₀).1.1.mpr hp, fun h => hq ((hcross a ha b hb c₀ hc₀).2.1.mp h)⟩
        have hAC : ∀ a ∈ A, ∀ c ∈ C, Q.adj a c ∧ ¬ Q.adj c a := fun a ha c hc =>
          ⟨(hcross a ha b₀ hb₀ c hc).1.2.1.mpr hp,
            fun h => hq ((hcross a ha b₀ hb₀ c hc).2.2.1.mp h)⟩
        have hBC : ∀ b ∈ B, ∀ c ∈ C, Q.adj b c ∧ ¬ Q.adj c b := fun b hb c hc =>
          ⟨(hcross a₀ ha₀ b hb c hc).1.2.2.mpr hp,
            fun h => hq ((hcross a₀ ha₀ b hb c hc).2.2.2.mp h)⟩
        have hA := exterior_asym_ind Q hnoS A.card A rfl hAmod hAlt (by
          intro z hz
          rcases hpart z with h | h | h
          · exact (hz h).elim
          · exact Or.inl (fun x hx => hAB x hx z h)
          · exact Or.inl (fun x hx => hAC x hx z h))
        have hB := exterior_asym_ind Q hnoS B.card B rfl hBmod hBlt (by
          intro z hz
          rcases hpart z with h | h | h
          · exact Or.inr (fun x hx => hAB z h x hx)
          · exact (hz h).elim
          · exact Or.inl (fun x hx => hBC x hx z h))
        have hC := exterior_asym_ind Q hnoS C.card C rfl hCmod hClt (by
          intro z hz
          rcases hpart z with h | h | h
          · exact Or.inr (fun x hx => hAC z h x hx)
          · exact Or.inr (fun x hx => hBC z h x hx)
          · exact (hz h).elim)
        exact transitiveTournament_of_three_blocks hpart hAB hAC hBC hA hB hC
      · right; right; left
        have hBA : ∀ b ∈ B, ∀ a ∈ A, Q.adj b a ∧ ¬ Q.adj a b := fun b hb a ha =>
          ⟨(hcross a ha b hb c₀ hc₀).2.1.mpr hq, fun h => hp ((hcross a ha b hb c₀ hc₀).1.1.mp h)⟩
        have hCA : ∀ c ∈ C, ∀ a ∈ A, Q.adj c a ∧ ¬ Q.adj a c := fun c hc a ha =>
          ⟨(hcross a ha b₀ hb₀ c hc).2.2.1.mpr hq,
            fun h => hp ((hcross a ha b₀ hb₀ c hc).1.2.1.mp h)⟩
        have hCB : ∀ c ∈ C, ∀ b ∈ B, Q.adj c b ∧ ¬ Q.adj b c := fun c hc b hb =>
          ⟨(hcross a₀ ha₀ b hb c hc).2.2.2.mpr hq,
            fun h => hp ((hcross a₀ ha₀ b hb c hc).1.2.2.mp h)⟩
        have hA := exterior_asym_ind Q hnoS A.card A rfl hAmod hAlt (by
          intro z hz
          rcases hpart z with h | h | h
          · exact (hz h).elim
          · exact Or.inr (fun x hx => hBA z h x hx)
          · exact Or.inr (fun x hx => hCA z h x hx))
        have hB := exterior_asym_ind Q hnoS B.card B rfl hBmod hBlt (by
          intro z hz
          rcases hpart z with h | h | h
          · exact Or.inl (fun x hx => hBA x hx z h)
          · exact (hz h).elim
          · exact Or.inr (fun x hx => hCB z h x hx))
        have hC := exterior_asym_ind Q hnoS C.card C rfl hCmod hClt (by
          intro z hz
          rcases hpart z with h | h | h
          · exact Or.inl (fun x hx => hCA x hx z h)
          · exact Or.inl (fun x hx => hCB x hx z h)
          · exact (hz h).elim)
        have hpartRev : ∀ x : V, x ∈ C ∨ x ∈ B ∨ x ∈ A := fun x =>
          (hpart x).elim (Or.inr ∘ Or.inr) (fun h => h.elim (Or.inr ∘ Or.inl) Or.inl)
        exact transitiveTournament_of_three_blocks hpartRev hCB hCA hBA hC hB hA
      · left
        have hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ Q.adj a b ∧ ¬ Q.adj b a := fun a ha b hb =>
          ⟨fun h => hp ((hcross a ha b hb c₀ hc₀).1.1.mp h),
            fun h => hq ((hcross a ha b hb c₀ hc₀).2.1.mp h)⟩
        have hAC : ∀ a ∈ A, ∀ c ∈ C, ¬ Q.adj a c ∧ ¬ Q.adj c a := fun a ha c hc =>
          ⟨fun h => hp ((hcross a ha b₀ hb₀ c hc).1.2.1.mp h),
            fun h => hq ((hcross a ha b₀ hb₀ c hc).2.2.1.mp h)⟩
        have hBC : ∀ b ∈ B, ∀ c ∈ C, ¬ Q.adj b c ∧ ¬ Q.adj c b := fun b hb c hc =>
          ⟨fun h => hp ((hcross a₀ ha₀ b hb c hc).1.2.2.mp h),
            fun h => hq ((hcross a₀ ha₀ b hb c hc).2.2.2.mp h)⟩
        have hA := exterior_parallel_ind Q hnoS A.card A rfl hAmod hAlt (by
          intro z hz x hx
          rcases hpart z with h | h | h
          · exact (hz h).elim
          · exact hAB x hx z h
          · exact hAC x hx z h)
        have hB := exterior_parallel_ind Q hnoS B.card B rfl hBmod hBlt (by
          intro z hz x hx
          rcases hpart z with h | h | h
          · exact ⟨(hAB z h x hx).2, (hAB z h x hx).1⟩
          · exact (hz h).elim
          · exact hBC x hx z h)
        have hC := exterior_parallel_ind Q hnoS C.card C rfl hCmod hClt (by
          intro z hz x hx
          rcases hpart z with h | h | h
          · exact ⟨(hAC z h x hx).2, (hAC z h x hx).1⟩
          · exact ⟨(hBC z h x hx).2, (hBC z h x hx).1⟩
          · exact (hz h).elim)
        intro u v
        rcases hpart u with hu | hu | hu <;> rcases hpart v with hv | hv | hv
        · exact hA u hu v hv
        · exact (hAB u hu v hv).1
        · exact (hAC u hu v hv).1
        · exact (hAB v hv u hu).2
        · exact hB u hu v hv
        · exact (hBC u hu v hv).1
        · exact (hAC v hv u hu).2
        · exact (hBC v hv u hu).2
        · exact hC u hu v hv

/-- **Gallai–Ehrenfeucht–Rozenberg 4-Way Directed Quotient Dichotomy:**
For every finite digraph `D` on `|V| ≥ 2`, its maximal-strong-module quotient `Q(D)` belongs
to **exactly one** of: Parallel, Complete Bidirected, Linear Order (transitive tournament),
or Prime (`|P(D)| ≥ 3`). -/
theorem gallai_directed_quotient_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hcard : 2 ≤ Fintype.card V) :
    let Q := quotientDigraph D
    (Q.IsParallel ∨ Q.IsCompleteBidirected ∨ Q.IsTransitiveTournament ∨ Q.IsPrimeQuotient) ∧
    (¬ (Q.IsParallel ∧ Q.IsCompleteBidirected) ∧
     ¬ (Q.IsParallel ∧ Q.IsTransitiveTournament) ∧
     ¬ (Q.IsCompleteBidirected ∧ Q.IsTransitiveTournament) ∧
     ¬ (Q.IsParallel ∧ Q.IsPrimeQuotient) ∧
     ¬ (Q.IsCompleteBidirected ∧ Q.IsPrimeQuotient) ∧
     ¬ (Q.IsTransitiveTournament ∧ Q.IsPrimeQuotient)) := by
  have hQcard : 2 ≤ Fintype.card (QuotientBlock D) := by
    rw [Fintype.card_coe]
    exact (maxProperStrongModules_partition D hcard).2.2
  exact ⟨no_proper_strong_module_dichotomy (quotientDigraph D) hQcard
      (quotient_no_proper_nontrivial_strong_module D hcard),
    gallai_classes_exclusive (quotientDigraph D) hQcard⟩

/-- info: 'DirectedModularAndHavens.gallai_directed_quotient_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gallai_directed_quotient_dichotomy

private lemma quotient_isStronglyConnected {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hcard : 2 ≤ Fintype.card V) (hsc : D.IsStronglyConnected) :
    (quotientDigraph D).IsStronglyConnected := by
  intro M₁ M₂
  obtain ⟨u, hu⟩ := (mem_maxStrongPartition.mp M₁.2).1.2.1
  obtain ⟨v, hv⟩ := (mem_maxStrongPartition.mp M₂.2).1.2.1
  have hreach : D.Reaches u v := hsc u v
  have hproj : ∀ x y : V, D.Reaches x y →
      (quotientDigraph D).Reaches (blockOf D hcard x) (blockOf D hcard y) := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      by_cases hsame : blockOf D hcard b = blockOf D hcard c
      · exact hsame ▸ ih
      · exact ih.tail ((quotientDigraph_adj_iff_forall D hcard hsame
          (mem_blockOf D hcard b) (mem_blockOf D hcard c)).mpr hbc)
  have h1 := blockOf_eq_of_mem D hcard hu
  have h2 := blockOf_eq_of_mem D hcard hv
  simpa [h1, h2] using hproj u v hreach

/-- Strongly connected digraphs on `|V| ≥ 2` have strongly connected quotients that are either
Complete Bidirected or Prime (`|P(D)| ≥ 3`). -/
theorem stronglyConnected_quotient_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hcard : 2 ≤ Fintype.card V) (hsc : D.IsStronglyConnected) :
    (quotientDigraph D).IsStronglyConnected ∧
    ((quotientDigraph D).IsCompleteBidirected ∨ (quotientDigraph D).IsPrimeQuotient) := by
  have hQsc := quotient_isStronglyConnected D hcard hsc
  have hQcard : 2 ≤ Fintype.card (QuotientBlock D) := by
    rw [Fintype.card_coe]
    exact (maxProperStrongModules_partition D hcard).2.2
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega :
    1 < (Finset.univ : Finset (QuotientBlock D)).card)
  refine ⟨hQsc, ?_⟩
  rcases (gallai_directed_quotient_dichotomy D hcard).1 with hP | hC | hT | hPr
  · exfalso
    rcases Relation.ReflTransGen.cases_head (hQsc a b) with heq | ⟨w, hstep, _⟩
    · exact hab heq
    · exact hP a w hstep
  · exact Or.inl hC
  · exfalso
    obtain ⟨s, _, hs⟩ := exists_source_in_transitive hT ⟨a, Finset.mem_univ a⟩
    have hother : ∃ t : QuotientBlock D, t ≠ s := by
      by_cases has : a = s
      · exact ⟨b, fun h => hab (has.trans h.symm)⟩
      · exact ⟨a, has⟩
    obtain ⟨t, hts⟩ := hother
    have hreach : (quotientDigraph D).Reaches t s := hQsc t s
    have hnot : ∀ x y : QuotientBlock D, (quotientDigraph D).Reaches x y →
        x ≠ s → y ≠ s := by
      intro x y hxy hxs
      induction hxy with
      | refl => exact hxs
      | @tail p q _ hpq ih =>
        intro hqs
        subst hqs
        exact (hs p (Finset.mem_univ p) ih).2 hpq
    exact hnot t s hreach hts rfl
  · exact Or.inr hPr

/--
info: 'DirectedModularAndHavens.stronglyConnected_quotient_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stronglyConnected_quotient_dichotomy

/-- Every strongly connected oriented (digon-free) digraph on `|V| ≥ 2` has a strictly prime
strongly connected oriented quotient (`|P(D)| ≥ 3`). -/
theorem stronglyConnected_oriented_quotient_prime {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hcard : 2 ≤ Fintype.card V)
    (hsc : D.IsStronglyConnected) (hori : D.IsOriented) :
    (quotientDigraph D).IsStronglyConnected ∧
    (quotientDigraph D).IsOriented ∧
    (quotientDigraph D).IsPrimeQuotient := by
  have hQori : (quotientDigraph D).IsOriented := by
    intro M₁ M₂ h12 h21
    obtain ⟨u, hu⟩ := (mem_maxStrongPartition.mp M₁.2).1.2.1
    obtain ⟨v, hv⟩ := (mem_maxStrongPartition.mp M₂.2).1.2.1
    have huv := (quotientDigraph_adj_iff_forall D hcard h12.1 hu hv).mp h12
    have hvu := (quotientDigraph_adj_iff_forall D hcard h21.1 hv hu).mp h21
    exact hori u v huv hvu
  obtain ⟨hQsc, hCB | hPr⟩ := stronglyConnected_quotient_dichotomy D hcard hsc
  · exfalso
    have hQcard : 2 ≤ Fintype.card (QuotientBlock D) := by
      rw [Fintype.card_coe]
      exact (maxProperStrongModules_partition D hcard).2.2
    obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega :
      1 < (Finset.univ : Finset (QuotientBlock D)).card)
    exact hQori a b (hCB a b hab) (hCB b a hab.symm)
  · exact ⟨hQsc, hQori, hPr⟩

/--
info: 'DirectedModularAndHavens.stronglyConnected_oriented_quotient_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stronglyConnected_oriented_quotient_prime

/-! ### Section 4: Universal Prime Reductions and Cross-Target Modular Bridges (`NL` & `BT`) -/

/-- Closure axioms for reducing a digraph property `Φ` to prime quotients via Gallai
decomposition. -/
structure SubstitutionClosed
    (Φ : ∀ {V : Type} [Fintype V] [DecidableEq V], Digraph V → Prop) : Prop where
  /-- Invariance under digraph isomorphism. -/
  iso : ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D : Digraph W) (e : V ≃ W), Φ D → Φ (D.comap e)
  /-- Base case on `|V| ≤ 1`. -/
  card_le_one : ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V),
    Fintype.card V ≤ 1 → Φ D
  /-- Closure under lexicographic substitution with nonempty fibers. -/
  lex : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (B : Digraph ι)
    {α : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (H : ∀ i, Digraph (α i)),
    (∀ i, Nonempty (α i)) → Φ B → (∀ i, Φ (H i)) → Φ (B.lex H)
  /-- Holds on all parallel (edgeless) digraphs. -/
  parallel : ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V),
    D.IsParallel → Φ D
  /-- Holds on all complete bidirected digraphs. -/
  completeBidir : ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V),
    D.IsCompleteBidirected → Φ D
  /-- Holds on all linear orders (transitive tournaments). -/
  linearOrder : ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V),
    D.IsTransitiveTournament → Φ D

/-- Closure under splitting along a proper nonempty out-closed set `C`. -/
def OutClosedReducible
    (Φ : ∀ {V : Type} [Fintype V] [DecidableEq V], Digraph V → Prop) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V) (C : Finset V),
    C.Nonempty → C ≠ Finset.univ → D.IsOutClosed C →
    Φ (D.induce C) → Φ (D.induce (Finset.univ \ C)) → Φ D

/-- **Universal Prime Reduction Meta-Theorem:** any substitution-closed property holds for all
finite digraphs iff it holds for all prime digraphs on `|V| ≥ 3`. -/
theorem universal_prime_reduction
    {Φ : ∀ {V : Type} [Fintype V] [DecidableEq V], Digraph V → Prop}
    (hSC : SubstitutionClosed Φ) :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V), Φ D) ↔
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V),
      3 ≤ Fintype.card V → D.IsPrime → Φ D) := by
  constructor
  · intro hAll V _ _ D _ _; exact hAll D
  · intro hPrime
    have hInd : ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V),
        Fintype.card V = n → Φ D := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro V _ _ D hcard
        by_cases hle1 : Fintype.card V ≤ 1
        · exact hSC.card_le_one D hle1
        · have hge2 : 2 ≤ Fintype.card V := by omega
          have hrecon := lex_quotient_reconstruction D hge2
          have hQ : Φ (quotientDigraph D) := by
            rcases (gallai_directed_quotient_dichotomy D hge2).1 with hP | hC | hT | hPr
            · exact hSC.parallel _ hP
            · exact hSC.completeBidir _ hC
            · exact hSC.linearOrder _ hT
            · exact hPrime _ hPr.2 hPr.1
          have hfib : ∀ M : QuotientBlock D, Φ (D.induce M.1) := by
            intro M
            have hMprop := (mem_maxStrongPartition.mp M.2).1
            have hMlt : Fintype.card {v : V // v ∈ M.1} < n := by
              rw [Fintype.card_coe, ← hcard, ← Finset.card_univ]
              exact Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hMprop.2.2⟩)
            exact ih _ hMlt (D.induce M.1) rfl
          have hne : ∀ M : QuotientBlock D, Nonempty {v : V // v ∈ M.1} := by
            intro M
            obtain ⟨v, hv⟩ := (mem_maxStrongPartition.mp M.2).1.2.1
            exact ⟨⟨v, hv⟩⟩
          rw [hrecon]
          exact hSC.iso _ (lexQuotientEquiv D hge2)
            (hSC.lex (quotientDigraph D) (fun M => D.induce M.1) hne hQ hfib)
    intro V _ _ D
    exact hInd (Fintype.card V) D rfl

/-- info: 'DirectedModularAndHavens.universal_prime_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms universal_prime_reduction

/-- **Universal Strong-Prime Reduction Meta-Theorem:** any property closed under isomorphism,
`|V| ≤ 1`, lexicographic substitution, complete bidirected bases, and out-closed splitting holds
for all finite digraphs iff it holds for all strongly connected prime digraphs on `|V| ≥ 3`. -/
theorem universal_strong_prime_reduction
    {Φ : ∀ {V : Type} [Fintype V] [DecidableEq V], Digraph V → Prop}
    (hIso : ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (D : Digraph W) (e : V ≃ W), Φ D → Φ (D.comap e))
    (hBase : ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V),
      Fintype.card V ≤ 1 → Φ D)
    (hLex : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (B : Digraph ι)
      {α : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (H : ∀ i, Digraph (α i)),
      (∀ i, Nonempty (α i)) → Φ B → (∀ i, Φ (H i)) → Φ (B.lex H))
    (hCB : ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V),
      D.IsCompleteBidirected → Φ D)
    (hOut : OutClosedReducible Φ) :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V), Φ D) ↔
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V),
      3 ≤ Fintype.card V → D.IsStronglyConnected → D.IsPrime → Φ D) := by
  constructor
  · intro hAll V _ _ D _ _ _; exact hAll D
  · intro hSP
    have hInd : ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V),
        Fintype.card V = n → Φ D := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro V _ _ D hcard
        by_cases hle1 : Fintype.card V ≤ 1
        · exact hBase D hle1
        · by_cases hsc : D.IsStronglyConnected
          · have hge2 : 2 ≤ Fintype.card V := by omega
            have hrecon := lex_quotient_reconstruction D hge2
            have hfib : ∀ M : QuotientBlock D, Φ (D.induce M.1) := by
              intro M
              have hMprop := (mem_maxStrongPartition.mp M.2).1
              have hMlt : Fintype.card {v : V // v ∈ M.1} < n := by
                rw [Fintype.card_coe, ← hcard, ← Finset.card_univ]
                exact Finset.card_lt_card
                  (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hMprop.2.2⟩)
              exact ih _ hMlt (D.induce M.1) rfl
            have hne : ∀ M : QuotientBlock D, Nonempty {v : V // v ∈ M.1} := by
              intro M
              obtain ⟨v, hv⟩ := (mem_maxStrongPartition.mp M.2).1.2.1
              exact ⟨⟨v, hv⟩⟩
            have hQ : Φ (quotientDigraph D) := by
              obtain ⟨hQsc, hQcb | hQpr⟩ := stronglyConnected_quotient_dichotomy D hge2 hsc
              · exact hCB _ hQcb
              · exact hSP _ hQpr.2 hQsc hQpr.1
            rw [hrecon]
            exact hIso _ (lexQuotientEquiv D hge2)
              (hLex (quotientDigraph D) (fun M => D.induce M.1) hne hQ hfib)
          · unfold Digraph.IsStronglyConnected at hsc
            push Not at hsc
            obtain ⟨u, v, huv⟩ := hsc
            let _ : DecidablePred (fun w : V => D.Reaches u w) := Classical.decPred _
            let C : Finset V := Finset.univ.filter (fun w => D.Reaches u w)
            have huC : u ∈ C :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
            have hvNotC : v ∉ C := by simp [C, huv]
            have hCne : C.Nonempty := ⟨u, huC⟩
            have hCneU : C ≠ Finset.univ := fun heq => hvNotC (heq ▸ Finset.mem_univ v)
            have hCout : D.IsOutClosed C := by
              intro x hx y hxy
              simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact hx.tail hxy
            have hClt : Fintype.card ↥C < n := by
              rw [Fintype.card_coe, ← hcard, ← Finset.card_univ]
              exact Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hCneU⟩)
            have hRlt : Fintype.card ↥(Finset.univ \ C) < n := by
              rw [Fintype.card_coe, ← hcard, ← Finset.card_univ]
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.subset_univ _, fun heq =>
                  (Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ u)).2 huC⟩)
            have h1 : Φ (D.induce C) := ih (Fintype.card ↥C) hClt (D.induce C) rfl
            have h2 : Φ (D.induce (Finset.univ \ C)) :=
              ih (Fintype.card ↥(Finset.univ \ C)) hRlt (D.induce (Finset.univ \ C)) rfl
            exact hOut D C hCne hCneU hCout h1 h2
    intro V _ _ D
    exact hInd (Fintype.card V) D rfl

/-- info: 'DirectedModularAndHavens.universal_strong_prime_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms universal_strong_prime_reduction

/-! #### Cross-Target Modular Bridge 1: Neumann-Lara (`NL`) Exact Dichromatic Substitution -/

/-- `D` admits an acyclic `k`-coloring (every color class induces an acyclic subdigraph). -/
def Digraph.HasAcyclicColoring {V : Type*} [Fintype V] (D : Digraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ a : Fin k, D.IsAcyclicOn (Finset.univ.filter (fun v => c v = a))

private lemma exists_acyclicColoring {V : Type*} [Fintype V] (D : Digraph V) :
    ∃ k : ℕ, D.HasAcyclicColoring k := by
  refine ⟨Fintype.card V, Fintype.equivFin V, ?_⟩
  intro a
  apply isAcyclicOn_of_card_le_one
  refine Finset.card_le_one.mpr ?_
  intro u hu v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  exact (Fintype.equivFin V).injective (hu.trans hv.symm)

/-- Integral dichromatic number `vecChi(D) = min {k | HasAcyclicColoring D k}`. -/
noncomputable def Digraph.vecChi {V : Type*} [Fintype V] (D : Digraph V) : ℕ := by
  classical
  exact Nat.find (exists_acyclicColoring D)

private lemma vecChi_spec {V : Type*} [Fintype V] (D : Digraph V) :
    D.HasAcyclicColoring D.vecChi := by
  classical
  exact Nat.find_spec (exists_acyclicColoring D)

private lemma vecChi_le {V : Type*} [Fintype V] {D : Digraph V} {k : ℕ}
    (h : D.HasAcyclicColoring k) : D.vecChi ≤ k := by
  classical
  exact Nat.find_min' (exists_acyclicColoring D) h

private lemma hasAcyclicColoring_mono {V : Type*} [Fintype V] {D : Digraph V} {k m : ℕ}
    (h : D.HasAcyclicColoring k) (hkm : k ≤ m) : D.HasAcyclicColoring m := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun v => Fin.castLE hkm (c v), ?_⟩
  intro a
  by_cases ha : a.1 < k
  · have heq : Finset.univ.filter (fun v => Fin.castLE hkm (c v) = a) =
        Finset.univ.filter (fun v => c v = ⟨a.1, ha⟩) := by
      ext v
      simp [Fin.ext_iff]
    rw [heq]
    exact hc ⟨a.1, ha⟩
  · apply isAcyclicOn_of_card_le_one
    have hemp : Finset.univ.filter (fun v => Fin.castLE hkm (c v) = a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ heq
      have hval : (c v).1 = a.1 := congrArg Fin.val heq
      exact ha (hval ▸ (c v).2)
    simp [hemp]

private lemma isAcyclicOn_lex_iff {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) (S : Finset (Σ i, α i)) :
    (B.lex H).IsAcyclicOn S ↔
      B.IsAcyclicOn (S.image Sigma.fst) ∧
      ∀ i : ι, (H i).IsAcyclicOn
        (Finset.univ.filter (fun a : α i => (⟨i, a⟩ : Σ j, α j) ∈ S)) := by
  classical
  constructor
  · intro hS
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨L, ⟨hlen, _, hadj⟩, hLS⟩ :=
        hasDirCycleOn_iff_not_isAcyclicOn.mpr (fun h => h i hi)
      have hpick : ∀ (t : ℕ) (ht : t < L.length),
          ∃ a : α (L[t]'ht), (⟨L[t]'ht, a⟩ : Σ j, α j) ∈ S := by
        intro t ht
        have hmem := hLS (L[t]'ht) (List.getElem_mem ht)
        obtain ⟨x, hxS, hxfst⟩ := Finset.mem_image.mp hmem
        rcases x with ⟨j, a⟩
        dsimp at hxfst
        subst hxfst
        exact ⟨a, hxS⟩
      let L' : List (Σ j, α j) :=
        (List.finRange L.length).map (fun t => ⟨L[t.1]'t.2, Classical.choose (hpick t.1 t.2)⟩)
      have hlen' : L'.length = L.length := by simp [L']
      have hL'S : ∀ x ∈ L', x ∈ S := by
        intro x hx
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
        exact Classical.choose_spec (hpick t.1 t.2)
      have hL'adj : ∀ (t : ℕ) (ht : t < L'.length),
          (B.lex H).adj (L'[t]'ht) (L'[(t + 1) % L'.length]'(Nat.mod_lt _ (by omega))) := by
        intro t ht
        have htL : t < L.length := by omega
        have ht1L : (t + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
        have hfst1 : (L'[t]'ht).1 = L[t]'htL := by simp [L']
        have hfst2 : (L'[(t + 1) % L'.length]'(Nat.mod_lt _ (by omega))).1 =
            L[(t + 1) % L.length]'ht1L := by simp [L', hlen']
        left
        rw [hfst1, hfst2]
        exact hadj t htL
      have hcyc := simpleCycle_of_closed_walk L'.length L' rfl (by omega) hL'S hL'adj
      exact hasDirCycleOn_iff_not_isAcyclicOn.mp hcyc hS
    · intro i a ha
      have hmap : ∀ x y : α i,
          (H i).PosReachesIn (Finset.univ.filter (fun b => (⟨i, b⟩ : Σ j, α j) ∈ S)) x y →
          (B.lex H).PosReachesIn S ⟨i, x⟩ ⟨i, y⟩ := by
        intro x y hxy
        induction hxy with
        | single hstep =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hstep
          exact Relation.TransGen.single ⟨hstep.1, hstep.2.1, Or.inr ⟨rfl, hstep.2.2⟩⟩
        | tail _ hstep ih =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hstep
          exact Relation.TransGen.tail ih ⟨hstep.1, hstep.2.1, Or.inr ⟨rfl, hstep.2.2⟩⟩
      exact hS ⟨i, a⟩ (hmap a a ha)
  · rintro ⟨hB, hH⟩ x hx
    have hproj : ∀ u v : Σ i, α i,
        (B.lex H).ReachesIn S u v → B.ReachesIn (S.image Sigma.fst) u.1 v.1 := by
      intro u v huv
      have hgen := huv.2.2
      have hvI : v.1 ∈ S.image Sigma.fst := Finset.mem_image_of_mem _ huv.2.1
      induction hgen using Relation.ReflTransGen.head_induction_on with
      | refl => exact reachesIn_refl hvI
      | @head p q hstep hrest ih =>
        have hpI : p.1 ∈ S.image Sigma.fst := Finset.mem_image_of_mem _ hstep.1
        have hqI : q.1 ∈ S.image Sigma.fst := Finset.mem_image_of_mem _ hstep.2.1
        have hih := ih ⟨hstep.2.1, huv.2.1, hrest⟩
        rcases hstep.2.2 with hBadj | ⟨heq, _⟩
        · exact reachesIn_trans (reachesIn_single hpI hqI hBadj) hih
        · exact heq ▸ hih
    have hsame : ∀ u v : Σ i, α i,
        (B.lex H).ReachesIn S x u → (B.lex H).ReachesIn S u v → (B.lex H).ReachesIn S v x →
        u.1 = x.1 := by
      intro u v hxu huv hvx
      by_contra hne
      have h1 : B.PosReachesIn (S.image Sigma.fst) x.1 u.1 :=
        posReachesIn_of_reachesIn_ne (hproj x u hxu) (Ne.symm hne)
      have h2 : B.ReachesIn (S.image Sigma.fst) u.1 x.1 :=
        hproj u x (reachesIn_trans huv hvx)
      exact hB x.1 (posReachesIn_trans_reachesIn h1 h2)
    have hlift : ∀ u v : Σ i, α i,
        (B.lex H).ReachesIn S x u → (B.lex H).PosReachesIn S u v → (B.lex H).ReachesIn S v x →
        ∀ hu : u.1 = x.1, ∀ hv : v.1 = x.1,
        (H x.1).PosReachesIn (Finset.univ.filter (fun b => (⟨x.1, b⟩ : Σ j, α j) ∈ S))
          (hu ▸ u.2) (hv ▸ v.2) := by
      intro u v hxu huv hvx hu hv
      induction huv with
      | @single b hstep =>
        rcases u with ⟨ui, ua⟩
        rcases b with ⟨bi, ba⟩
        dsimp at hu hv
        subst hu; subst hv
        rcases hstep.2.2 with hBadj | ⟨_, hHadj⟩
        · exact (B.loopless _ hBadj).elim
        · exact Relation.TransGen.single
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep.1⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep.2.1⟩, hHadj⟩
      | @tail b c hprev hstep ih =>
        have hb1 : b.1 = x.1 :=
          hsame b c (reachesIn_trans hxu (reachesIn_of_posReachesIn hprev))
            (reachesIn_single hstep.1 hstep.2.1 hstep.2.2) hvx
        have h1 := ih
          (reachesIn_trans (reachesIn_single hstep.1 hstep.2.1 hstep.2.2) hvx) hb1
        rcases b with ⟨bi, ba⟩
        rcases c with ⟨ci, ca⟩
        dsimp at hb1 hv
        subst hb1; subst hv
        rcases hstep.2.2 with hBadj | ⟨_, hHadj⟩
        · exact (B.loopless _ hBadj).elim
        · exact Relation.TransGen.tail h1
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep.1⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep.2.1⟩, hHadj⟩
    have hxS : x ∈ S := (reachesIn_of_posReachesIn hx).1
    exact hH x.1 x.2 (hlift x x (reachesIn_refl hxS) hx (reachesIn_refl hxS) rfl rfl)

/-- **Exact Integral Dichromatic Substitution (`NL` Modular Bridge):**
for every finite base `B` and finite fibers `H i`,
`vecChi(B[H_i]) = vecChi(B[K^↔_{vecChi(H_i)}])`. -/
theorem vecChi_lex_eq_weighted {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) :
    (B.lex H).vecChi =
      (B.lex (fun i => Digraph.completeBidirected (Fin (H i).vecChi))).vecChi := by
  classical
  let K : ∀ i, Digraph (Fin (H i).vecChi) := fun i => Digraph.completeBidirected (Fin (H i).vecChi)
  have hle : (B.lex H).vecChi ≤ (B.lex K).vecChi := by
    apply vecChi_le
    obtain ⟨cK, hcK⟩ := vecChi_spec (B.lex K)
    have hinj : ∀ i : ι, Function.Injective (fun j : Fin (H i).vecChi => cK ⟨i, j⟩) := by
      intro i j₁ j₂ heq
      by_contra hne_j
      have hacyc := hcK (cK ⟨i, j₁⟩)
      have hfib := ((isAcyclicOn_lex_iff B K _).mp hacyc).2 i
      have h1 : j₁ ∈ Finset.univ.filter (fun b => (⟨i, b⟩ : Σ m, Fin (H m).vecChi) ∈
          Finset.univ.filter (fun x => cK x = cK ⟨i, j₁⟩)) := by simp
      have h2 : j₂ ∈ Finset.univ.filter (fun b => (⟨i, b⟩ : Σ m, Fin (H m).vecChi) ∈
          Finset.univ.filter (fun x => cK x = cK ⟨i, j₁⟩)) := by simp [heq]
      have hpos : (K i).PosReachesIn _ j₁ j₁ :=
        Relation.TransGen.tail (Relation.TransGen.single ⟨h1, h2, hne_j⟩)
          ⟨h2, h1, Ne.symm hne_j⟩
      exact hfib j₁ hpos
    let cH : ∀ i, α i → Fin (H i).vecChi := fun i => Classical.choose (vecChi_spec (H i))
    have hcH : ∀ i a, (H i).IsAcyclicOn (Finset.univ.filter (fun v => cH i v = a)) :=
      fun i => Classical.choose_spec (vecChi_spec (H i))
    refine ⟨fun x => cK ⟨x.1, cH x.1 x.2⟩, ?_⟩
    intro a
    rw [isAcyclicOn_lex_iff]
    refine ⟨?_, ?_⟩
    · apply isAcyclicOn_mono _ ((isAcyclicOn_lex_iff B K _).mp (hcK a)).1
      intro i hi
      obtain ⟨⟨j, x⟩, hx, rfl⟩ := Finset.mem_image.mp hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_image.mpr ⟨⟨j, cH j x⟩, by simp [hx], rfl⟩
    · intro i
      by_cases hex : ∃ j : Fin (H i).vecChi, cK ⟨i, j⟩ = a
      · obtain ⟨j, hj⟩ := hex
        have hsub : Finset.univ.filter (fun b : α i =>
            (⟨i, b⟩ : Σ m, α m) ∈ Finset.univ.filter (fun x => cK ⟨x.1, cH x.1 x.2⟩ = a)) ⊆
            Finset.univ.filter (fun b : α i => cH i b = j) := by
          intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact hinj i (hb.trans hj.symm)
        exact isAcyclicOn_mono hsub (hcH i j)
      · push Not at hex
        apply isAcyclicOn_of_card_le_one
        have hemp : Finset.univ.filter (fun b : α i =>
            (⟨i, b⟩ : Σ m, α m) ∈ Finset.univ.filter (fun x => cK ⟨x.1, cH x.1 x.2⟩ = a)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro b _ hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact hex (cH i b) hb
        rw [hemp]
        simp
  have hge : (B.lex K).vecChi ≤ (B.lex H).vecChi := by
    apply vecChi_le
    obtain ⟨c, hc⟩ := vecChi_spec (B.lex H)
    let pal : ι → Finset (Fin (B.lex H).vecChi) :=
      fun i => Finset.univ.image (fun x : α i => c ⟨i, x⟩)
    have hpal_card : ∀ i : ι, (H i).vecChi ≤ (pal i).card := by
      intro i
      apply vecChi_le
      let e := (pal i).equivFin
      refine ⟨fun x => e ⟨c ⟨i, x⟩, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩, ?_⟩
      intro a
      let col : Fin (B.lex H).vecChi := (e.symm a).1
      have hsub : Finset.univ.filter (fun x : α i =>
          e ⟨c ⟨i, x⟩, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ = a) ⊆
          Finset.univ.filter (fun x : α i =>
            (⟨i, x⟩ : Σ m, α m) ∈ Finset.univ.filter (fun y => c y = col)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have h1 : (⟨c ⟨i, x⟩, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ :
            {k // k ∈ pal i}) = e.symm a := e.injective (by simp [hx])
        exact congrArg Subtype.val h1
      exact isAcyclicOn_mono hsub (((isAcyclicOn_lex_iff B H _).mp (hc col)).2 i)
    let pick : ∀ i : ι, Fin (H i).vecChi → Fin (B.lex H).vecChi := fun i j =>
      ((pal i).equivFin.symm (Fin.castLE (hpal_card i) j)).1
    have hpick_mem : ∀ i j, pick i j ∈ pal i := fun i j =>
      ((pal i).equivFin.symm (Fin.castLE (hpal_card i) j)).2
    have hpick_inj : ∀ i, Function.Injective (pick i) := by
      intro i j₁ j₂ heq
      have h1 : (pal i).equivFin.symm (Fin.castLE (hpal_card i) j₁) =
          (pal i).equivFin.symm (Fin.castLE (hpal_card i) j₂) := Subtype.ext heq
      have h2 := (pal i).equivFin.symm.injective h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    refine ⟨fun x => pick x.1 x.2, ?_⟩
    intro a
    rw [isAcyclicOn_lex_iff]
    refine ⟨?_, ?_⟩
    · apply isAcyclicOn_mono _ ((isAcyclicOn_lex_iff B H _).mp (hc a)).1
      intro i hi
      obtain ⟨⟨j, t⟩, ht, rfl⟩ := Finset.mem_image.mp hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hmem : a ∈ pal j := ht ▸ hpick_mem j t
      obtain ⟨x, _, hcx⟩ := Finset.mem_image.mp hmem
      exact Finset.mem_image.mpr ⟨⟨j, x⟩, by simp [hcx], rfl⟩
    · intro i
      apply isAcyclicOn_of_card_le_one
      refine Finset.card_le_one.mpr ?_
      intro j₁ hj₁ j₂ hj₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      exact hpick_inj i (hj₁.trans hj₂.symm)
  exact le_antisymm hle hge

/-- info: 'DirectedModularAndHavens.vecChi_lex_eq_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vecChi_lex_eq_weighted

private lemma isAcyclic_of_parallel {V : Type*} [Fintype V] {D : Digraph V} (hP : D.IsParallel) :
    D.IsAcyclic := by
  intro u hu
  rcases Relation.TransGen.head'_iff.mp hu with ⟨w, hstep, _⟩
  exact hP u w hstep.2.2

private lemma isAcyclic_of_transitive {V : Type*} [Fintype V] {D : Digraph V}
    (hT : D.IsTransitiveTournament) : D.IsAcyclic := by
  intro u hu
  have htrans : ∀ x y : V, D.PosReachesIn Finset.univ x y → D.adj x y := by
    intro x y hxy
    induction hxy with
    | single hstep => exact hstep.2.2
    | tail _ hstep ih => exact hT.2 _ _ _ ih hstep.2.2
  exact D.loopless u (htrans u u hu)

/-- Exact dichromatic substitution formulas on Parallel, Linear-Order (transitive tournament),
and Complete Bidirected quotients (`NL` Modular Bridge). -/
theorem vecChi_lex_parallel_linear_complete {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) :
    (B.IsParallel → (B.lex H).vecChi = Finset.univ.sup (fun i => (H i).vecChi)) ∧
    (B.IsTransitiveTournament → (B.lex H).vecChi = Finset.univ.sup (fun i => (H i).vecChi)) ∧
    (B.IsCompleteBidirected → (B.lex H).vecChi = ∑ i : ι, (H i).vecChi) := by
  classical
  have hAcycBase : B.IsAcyclic → (B.lex H).vecChi = Finset.univ.sup (fun i => (H i).vecChi) := by
    intro hBacyc
    let M : ℕ := Finset.univ.sup (fun i => (H i).vecChi)
    apply le_antisymm
    · apply vecChi_le
      have hcol : ∀ i : ι, (H i).HasAcyclicColoring M := fun i =>
        hasAcyclicColoring_mono (vecChi_spec (H i))
          (Finset.le_sup (f := fun j => (H j).vecChi) (Finset.mem_univ i))
      refine ⟨fun x => Classical.choose (hcol x.1) x.2, ?_⟩
      intro a
      rw [isAcyclicOn_lex_iff]
      refine ⟨isAcyclicOn_mono (Finset.subset_univ _) hBacyc, ?_⟩
      intro i
      simpa using Classical.choose_spec (hcol i) a
    · refine Finset.sup_le ?_
      intro i _
      apply vecChi_le
      obtain ⟨c, hc⟩ := vecChi_spec (B.lex H)
      refine ⟨fun x => c ⟨i, x⟩, ?_⟩
      intro a
      simpa using ((isAcyclicOn_lex_iff B H _).mp (hc a)).2 i
  refine ⟨fun hP => hAcycBase (isAcyclic_of_parallel hP),
    fun hT => hAcycBase (isAcyclic_of_transitive hT), ?_⟩
  intro hCB
  rw [vecChi_lex_eq_weighted B H]
  let K : ∀ i, Digraph (Fin (H i).vecChi) := fun i => Digraph.completeBidirected (Fin (H i).vecChi)
  have hKB : (B.lex K).IsCompleteBidirected := by
    intro x y hxy
    by_cases h1 : x.1 = y.1
    · right
      refine ⟨h1, ?_⟩
      intro heq
      apply hxy
      rcases x with ⟨xi, xa⟩
      rcases y with ⟨yi, ya⟩
      dsimp at h1 heq
      subst h1; subst heq
      rfl
    · exact Or.inl (hCB x.1 y.1 h1)
  have hcard : Fintype.card (Σ i : ι, Fin (H i).vecChi) = ∑ i : ι, (H i).vecChi := by
    simp [Fintype.card_sigma]
  apply le_antisymm
  · rw [← hcard]
    exact vecChi_le ⟨Fintype.equivFin _, fun a => isAcyclicOn_of_card_le_one (by
      refine Finset.card_le_one.mpr fun u hu v hv => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact (Fintype.equivFin _).injective (hu.trans hv.symm))⟩
  · rw [← hcard]
    obtain ⟨c, hc⟩ := vecChi_spec (B.lex K)
    have hinj : Function.Injective c := by
      intro x y heq
      by_contra hne_xy
      have h1 : x ∈ Finset.univ.filter (fun z => c z = c x) := by simp
      have h2 : y ∈ Finset.univ.filter (fun z => c z = c x) := by simp [heq]
      have hpos : (B.lex K).PosReachesIn (Finset.univ.filter (fun z => c z = c x)) x x :=
        Relation.TransGen.tail
          (Relation.TransGen.single ⟨h1, h2, hKB x y hne_xy⟩)
          ⟨h2, h1, hKB y x (Ne.symm hne_xy)⟩
      exact hc (c x) x hpos
    simpa using Fintype.card_le_of_injective c hinj

/--
info: 'DirectedModularAndHavens.vecChi_lex_parallel_linear_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecChi_lex_parallel_linear_complete

/-! #### Cross-Target Modular Bridge 2: Bermond–Thomassen (`BT`) Additivity & Prime Reduction -/

/-- Exact cycle-packing (`ν_cyc`) and feedback-vertex-set (`τ_fvs`) additivity on Parallel and
Linear-Order (acyclic) quotients (`BT` Modular Bridge). -/
theorem bt_parallel_linear_additivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i))
    (hB : B.IsParallel ∨ B.IsTransitiveTournament) :
    (∀ k : ℕ, (B.lex H).HasKDisjointCycles k ↔
      ∃ f : ι → ℕ, (∑ i : ι, f i) = k ∧ ∀ i : ι, (H i).HasKDisjointCycles (f i)) ∧
    (∀ m : ℕ, (B.lex H).HasFVSOfCardLe m ↔
      ∃ f : ι → ℕ, (∑ i : ι, f i) ≤ m ∧ ∀ i : ι, (H i).HasFVSOfCardLe (f i)) := by
  classical
  have hBacyc : B.IsAcyclic := hB.elim isAcyclic_of_parallel isAcyclic_of_transitive
  have hcyc_fiber : ∀ L : List (Σ i, α i), (B.lex H).IsSimpleCycle L →
      ∃ i : ι, ∃ L' : List (α i), (H i).IsSimpleCycle L' ∧ L = L'.map (Sigma.mk i) := by
    intro L hL
    have h0 : 0 < L.length := by have := hL.1; omega
    let i₀ : ι := (L[0]'h0).1
    have hall : ∀ (t : ℕ) (ht : t < L.length), (L[t]'ht).1 = i₀ := by
      have hstep_eq : ∀ (t : ℕ) (ht : t < L.length),
          (L[t]'ht).1 = (L[(t + 1) % L.length]'(Nat.mod_lt _ (by omega))).1 := by
        intro t ht
        have hadj := hL.2.2 t ht
        rcases hadj with hBadj | ⟨heq, _⟩
        · exfalso
          have hreach : ∀ m : ℕ, m ≤ L.length →
              B.ReachesIn Finset.univ
                (L[(t + 1) % L.length]'(Nat.mod_lt _ (by omega))).1
                (L[(t + 1 + m) % L.length]'(Nat.mod_lt _ (by omega))).1 := by
            intro m hm
            induction m with
            | zero => exact reachesIn_refl (Finset.mem_univ _)
            | succ m ih =>
              have hprev := ih (by omega)
              have hidx := hL.2.2 ((t + 1 + m) % L.length) (Nat.mod_lt _ (by omega))
              have hmod : (((t + 1 + m) % L.length + 1) % L.length) =
                  (t + 1 + (m + 1)) % L.length := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
              rcases hidx with hB' | ⟨heq', _⟩
              · have hstep' : B.ReachesIn Finset.univ
                    (L[(t + 1 + m) % L.length]'(Nat.mod_lt _ (by omega))).1
                    (L[(t + 1 + (m + 1)) % L.length]'(Nat.mod_lt _ (by omega))).1 := by
                  simpa [hmod] using reachesIn_single (Finset.mem_univ _) (Finset.mem_univ _) hB'
                exact reachesIn_trans hprev hstep'
              · simpa [hmod, heq'] using hprev
          have hback := hreach (L.length - 1) (by omega)
          have hwrap : (t + 1 + (L.length - 1)) % L.length = t := by
            have h1 : t + 1 + (L.length - 1) = t + L.length := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
          have hback' : B.ReachesIn Finset.univ
              (L[(t + 1) % L.length]'(Nat.mod_lt _ (by omega))).1 (L[t]'ht).1 := by
            simpa [hwrap] using hback
          exact hBacyc (L[t]'ht).1
            (Relation.TransGen.head' ⟨Finset.mem_univ _, Finset.mem_univ _, hBadj⟩ hback'.2.2)
        · exact heq
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hst := hstep_eq t (by omega)
        have hmod : (t + 1) % L.length = t + 1 := Nat.mod_eq_of_lt ht
        simp only [hmod] at hst
        exact hst.symm.trans hprev
    let L' : List (α i₀) :=
      List.ofFn (fun t : Fin L.length => hall t.1 t.2 ▸ (L[t.1]'t.2).2)
    have hL'len : L'.length = L.length := by simp [L']
    have hmap : L = L'.map (Sigma.mk i₀) := by
      apply List.ext_getElem
      · simp [L']
      · intro t h1 h2
        have hget : (L'.map (Sigma.mk i₀))[t]'h2 = ⟨i₀, hall t h1 ▸ (L[t]'h1).2⟩ := by
          simp [L']
        rw [hget]
        have hpair : ∀ (x : Σ i, α i) (heq : x.1 = i₀), x = ⟨i₀, heq ▸ x.2⟩ := by
          intro x heq
          rcases x with ⟨j, a⟩
          dsimp at heq
          cases heq
          rfl
        exact hpair (L[t]'h1) (hall t h1)
    have hL' : (H i₀).IsSimpleCycle L' := by
      refine ⟨by simpa [hL'len] using hL.1, ?_, ?_⟩
      · have hnd := hL.2.1
        rw [hmap] at hnd
        exact List.Nodup.of_map _ hnd
      · intro t ht
        have htL : t < L.length := hL'len ▸ ht
        have ht1L : (t + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
        have hadj := hL.2.2 t htL
        rcases hadj with hBadj | ⟨heq, hHadj⟩
        · exfalso
          have h1 := hall t htL
          have h2 := hall ((t + 1) % L.length) ht1L
          rw [h1, h2] at hBadj
          exact B.loopless i₀ hBadj
        · have hcastAdj : ∀ {i₁ i₂ : ι} (a₁ : α i₁) (a₂ : α i₂)
              (h₁ : i₁ = i₀) (h₂ : i₂ = i₀) (h₁₂ : i₁ = i₂),
              (H i₂).adj (h₁₂ ▸ a₁) a₂ → (H i₀).adj (h₁ ▸ a₁) (h₂ ▸ a₂) := by
            rintro _ _ _ _ rfl rfl _ h; exact h
          have h1 : L'[t]'ht = hall t htL ▸ (L[t]'htL).2 := by simp [L']
          have h2 : L'[(t + 1) % L'.length]'(Nat.mod_lt _ (by omega)) =
              hall ((t + 1) % L.length) ht1L ▸ (L[(t + 1) % L.length]'ht1L).2 := by
            simp [L', hL'len]
          rw [h1, h2]
          exact hcastAdj (L[t]'htL).2 (L[(t + 1) % L.length]'ht1L).2
            (hall t htL) (hall ((t + 1) % L.length) ht1L) heq hHadj
    exact ⟨i₀, L', hL', hmap⟩
  constructor
  · intro k
    constructor
    · rintro ⟨cycs, hcycs, hdisj⟩
      let idx : Fin k → ι := fun t => Classical.choose (hcyc_fiber (cycs t) (hcycs t))
      let fibCyc : ∀ t : Fin k, List (α (idx t)) :=
        fun t => Classical.choose (Classical.choose_spec (hcyc_fiber (cycs t) (hcycs t)))
      have hfibSpec : ∀ t : Fin k, (H (idx t)).IsSimpleCycle (fibCyc t) ∧
          cycs t = (fibCyc t).map (Sigma.mk (idx t)) :=
        fun t => Classical.choose_spec (Classical.choose_spec (hcyc_fiber (cycs t) (hcycs t)))
      let f : ι → ℕ := fun i => (Finset.univ.filter (fun t : Fin k => idx t = i)).card
      refine ⟨f, ?_, ?_⟩
      · have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
          (t := (Finset.univ : Finset ι)) (f := idx) (fun _ _ => Finset.mem_univ _)
        simpa [f] using hsum.symm
      · intro i
        let e := (Finset.univ.filter (fun t : Fin k => idx t = i)).equivFin
        have hcastCyc : ∀ {j : ι} (h : j = i) (L : List (α j)),
            (H j).IsSimpleCycle L → (H i).IsSimpleCycle (h ▸ L) := by
          rintro _ rfl _ hL; exact hL
        have hcastMem : ∀ {j : ι} (h : j = i) (L : List (α j)) (a : α i),
            a ∈ (h ▸ L) → (⟨i, a⟩ : Σ m, α m) ∈ L.map (Sigma.mk j) := by
          rintro _ rfl L a ha; exact List.mem_map.mpr ⟨a, ha, rfl⟩
        refine ⟨fun s =>
          ((Finset.mem_filter.mp (e.symm s).2).2 ▸ fibCyc (e.symm s).1), ?_, ?_⟩
        · intro s
          exact hcastCyc (Finset.mem_filter.mp (e.symm s).2).2 _ (hfibSpec (e.symm s).1).1
        · intro s₁ s₂ hne a ha₁ ha₂
          have hnet : (e.symm s₁).1 ≠ (e.symm s₂).1 :=
            fun heq => hne (e.symm.injective (Subtype.ext heq))
          have hm1 : (⟨i, a⟩ : Σ j, α j) ∈ cycs (e.symm s₁).1 := by
            rw [(hfibSpec (e.symm s₁).1).2]
            exact hcastMem (Finset.mem_filter.mp (e.symm s₁).2).2 _ a ha₁
          have hm2 : (⟨i, a⟩ : Σ j, α j) ∈ cycs (e.symm s₂).1 := by
            rw [(hfibSpec (e.symm s₂).1).2]
            exact hcastMem (Finset.mem_filter.mp (e.symm s₂).2).2 _ a ha₂
          exact hdisj _ _ hnet ⟨i, a⟩ hm1 hm2
    · rintro ⟨f, hsum, hfib⟩
      let e : Fin k ≃ Σ i : ι, Fin (f i) :=
        Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hsum])
      let pick : ∀ i : ι, Fin (f i) → List (α i) := fun i => Classical.choose (hfib i)
      have hpick : ∀ i : ι, (∀ j, (H i).IsSimpleCycle (pick i j)) ∧
          ∀ j₁ j₂, j₁ ≠ j₂ → ∀ v, v ∈ pick i j₁ → v ∉ pick i j₂ :=
        fun i => Classical.choose_spec (hfib i)
      have hlex_map : ∀ (i : ι) (L : List (α i)),
          (H i).IsSimpleCycle L → (B.lex H).IsSimpleCycle (L.map (Sigma.mk i)) := by
        intro i L ⟨hlen, hnd, hadj⟩
        refine ⟨by simpa using hlen, hnd.map (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2), ?_⟩
        intro r hr
        have hr' : r < L.length := by simpa using hr
        have h1 : (L.map (Sigma.mk i))[r]'hr = ⟨i, L[r]'hr'⟩ := List.getElem_map _
        have h2 : (L.map (Sigma.mk i))[(r + 1) % (L.map (Sigma.mk i)).length]'
            (Nat.mod_lt _ (by omega)) =
            ⟨i, L[(r + 1) % L.length]'(Nat.mod_lt _ (by omega))⟩ := by
          simp
        rw [h1, h2]
        exact Or.inr ⟨rfl, hadj r hr'⟩
      refine ⟨fun t => (pick (e t).1 (e t).2).map (Sigma.mk (e t).1), ?_, ?_⟩
      · intro t
        exact hlex_map (e t).1 (pick (e t).1 (e t).2) ((hpick (e t).1).1 (e t).2)
      · intro t₁ t₂ hne x hx₁ hx₂
        obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.mp hx₁
        obtain ⟨a₂, ha₂, heq⟩ := List.mem_map.mp hx₂
        have h1 : (e t₂).1 = (e t₁).1 := (Sigma.mk.inj heq).1
        have h2 : HEq a₂ a₁ := (Sigma.mk.inj heq).2
        have hnet : e t₁ ≠ e t₂ := fun h => hne (e.injective h)
        have hpair : ∀ (p q : Σ i, Fin (f i)), p ≠ q → q.1 = p.1 →
            ∀ (b₁ : α p.1) (b₂ : α q.1), HEq b₂ b₁ →
            b₁ ∈ pick p.1 p.2 → b₂ ∈ pick q.1 q.2 → False := by
          intro p q hpq h1 b₁ b₂ hheq hb₁ hb₂
          rcases p with ⟨i, j₁⟩
          rcases q with ⟨j, j₂⟩
          dsimp at h1
          subst h1
          cases hheq
          have hjne : j₁ ≠ j₂ := fun h => hpq (by subst h; rfl)
          exact (hpick j).2 j₁ j₂ hjne _ hb₁ hb₂
        exact hpair (e t₁) (e t₂) hnet h1 a₁ a₂ h2 ha₁ ha₂
  · intro m
    constructor
    · rintro ⟨F, hF, hFcard⟩
      let Fi : ∀ i : ι, Finset (α i) :=
        fun i => Finset.univ.filter (fun a : α i => (⟨i, a⟩ : Σ j, α j) ∈ F)
      refine ⟨fun i => (Fi i).card, ?_, ?_⟩
      · have hcardF : F.card = ∑ i : ι, (Fi i).card := by
          have hbij := Finset.card_eq_sum_card_fiberwise (s := F)
            (t := (Finset.univ : Finset ι)) (f := Sigma.fst) (fun _ _ => Finset.mem_univ _)
          rw [hbij]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.card_bij (fun x hx => ((Finset.mem_filter.mp hx).2 ▸ x.2 : α i)) ?_ ?_ ?_
          · intro x hx
            rcases x with ⟨j, a⟩
            have hxj := Finset.mem_filter.mp hx
            dsimp at hxj
            rcases hxj with ⟨hxF, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxF⟩
          · intro x₁ hx₁ x₂ hx₂ heq
            rcases x₁ with ⟨j₁, a₁⟩
            rcases x₂ with ⟨j₂, a₂⟩
            have h1 := Finset.mem_filter.mp hx₁
            have h2 := Finset.mem_filter.mp hx₂
            dsimp at h1 h2 heq
            rcases h1 with ⟨_, rfl⟩
            rcases h2 with ⟨_, rfl⟩
            subst heq
            rfl
          · intro a ha
            simp only [Fi, Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact ⟨⟨i, a⟩, Finset.mem_filter.mpr ⟨ha, rfl⟩, rfl⟩
        dsimp only
        omega
      · intro i
        refine ⟨Fi i, ?_, le_rfl⟩
        have hsub : Finset.univ \ Fi i =
            Finset.univ.filter (fun a : α i => (⟨i, a⟩ : Σ j, α j) ∈ Finset.univ \ F) := by
          ext a; simp [Fi]
        rw [Digraph.IsFVS, hsub]
        exact ((isAcyclicOn_lex_iff B H (Finset.univ \ F)).mp hF).2 i
    · rintro ⟨f, hsum, hfib⟩
      let Fi : ∀ i : ι, Finset (α i) := fun i => Classical.choose (hfib i)
      have hFi : ∀ i : ι, (H i).IsFVS (Fi i) ∧ (Fi i).card ≤ f i :=
        fun i => Classical.choose_spec (hfib i)
      let F : Finset (Σ i, α i) := Finset.univ.sigma Fi
      refine ⟨F, ?_, ?_⟩
      · rw [Digraph.IsFVS, isAcyclicOn_lex_iff]
        refine ⟨isAcyclicOn_mono (Finset.subset_univ _) hBacyc, ?_⟩
        intro i
        have hsub : Finset.univ.filter (fun a : α i => (⟨i, a⟩ : Σ j, α j) ∈ Finset.univ \ F) =
            Finset.univ \ Fi i := by
          ext a; simp [F]
        rw [hsub]
        exact (hFi i).1
      · calc F.card = ∑ i : ι, (Fi i).card := by simp [F, Finset.card_sigma]
          _ ≤ ∑ i : ι, f i := Finset.sum_le_sum (fun i _ => (hFi i).2)
          _ ≤ m := hsum

/-- info: 'DirectedModularAndHavens.bt_parallel_linear_additivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bt_parallel_linear_additivity

private lemma completeMultipartite_digon_matching {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*}
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) (hCB : B.IsCompleteBidirected) :
    ∀ M : ℕ, ∀ S : Finset (Σ i, α i),
      M ≤ S.card / 2 →
      M ≤ S.card - Finset.univ.sup (fun i : ι => (S.filter (fun x => x.1 = i)).card) →
      ∃ cycs : Fin M → List (Σ i, α i),
        (∀ t, (B.lex H).IsSimpleCycle (cycs t)) ∧
        (∀ t, ∀ x ∈ cycs t, x ∈ S) ∧
        ∀ t₁ t₂, t₁ ≠ t₂ → ∀ x, x ∈ cycs t₁ → x ∉ cycs t₂ := by
  classical
  intro M
  induction M with
  | zero =>
    intro S _ _
    exact ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t,
      fun t => Fin.elim0 t⟩
  | succ M ih =>
    intro S hMhalf hMdiff
    let cnt : ι → ℕ := fun i => (S.filter (fun x => x.1 = i)).card
    let m : ℕ := Finset.univ.sup cnt
    have hMdiff' : M + 1 ≤ S.card - m := hMdiff
    have hsum : S.card = ∑ i : ι, cnt i :=
      Finset.card_eq_sum_card_fiberwise (s := S) (t := (Finset.univ : Finset ι))
        (f := Sigma.fst) (fun _ _ => Finset.mem_univ _)
    have hSpos : 2 ≤ S.card := by omega
    have hιne : (Finset.univ : Finset ι).Nonempty := by
      obtain ⟨x, _⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨x.1, Finset.mem_univ x.1⟩
    obtain ⟨i₁, _, hi₁max⟩ := Finset.exists_max_image (Finset.univ : Finset ι) cnt hιne
    have hm_eq : m = cnt i₁ := le_antisymm
      (Finset.sup_le fun j _ => hi₁max j (Finset.mem_univ j))
      (Finset.le_sup (f := cnt) (Finset.mem_univ i₁))
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hzero : ∀ j : ι, cnt j = 0 := fun j => by
        have := Finset.le_sup (f := cnt) (Finset.mem_univ j)
        omega
      have : S.card = 0 := by rw [hsum]; simp [hzero]
      omega
    have hrem_pos : ∃ j : ι, j ≠ i₁ ∧ 1 ≤ cnt j := by
      by_contra hno
      push Not at hno
      have hzero : ∀ j ∈ (Finset.univ : Finset ι).erase i₁, cnt j = 0 := by
        intro j hj
        have hne := (Finset.mem_erase.mp hj).1
        have := hno j hne
        omega
      have hScard : S.card = cnt i₁ := by
        rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
        simp [Finset.sum_eq_zero hzero]
      omega
    obtain ⟨j₀, hj₀ne, hj₀pos⟩ := hrem_pos
    have herase_ne : ((Finset.univ : Finset ι).erase i₁).Nonempty :=
      ⟨j₀, Finset.mem_erase.mpr ⟨hj₀ne, Finset.mem_univ j₀⟩⟩
    obtain ⟨i₂, hi₂E, hi₂max⟩ :=
      Finset.exists_max_image ((Finset.univ : Finset ι).erase i₁) cnt herase_ne
    have hi₂ne : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂E).1
    have hcnt2_pos : 1 ≤ cnt i₂ :=
      hj₀pos.trans (hi₂max j₀ (Finset.mem_erase.mpr ⟨hj₀ne, Finset.mem_univ j₀⟩))
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < cnt i₁)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < cnt i₂)
    rw [Finset.mem_filter] at hu hv
    have huv_ne : u ≠ v := fun heq =>
      hi₂ne (hv.2.symm.trans (congrArg Sigma.fst heq.symm |>.trans hu.2))
    let S' : Finset (Σ i, α i) := (S.erase u).erase v
    have hS'card : S'.card = S.card - 2 := by
      have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv_ne.symm, hv.1⟩
      rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu.1]
      omega
    let cnt' : ι → ℕ := fun i => (S'.filter (fun x => x.1 = i)).card
    have hcnt'_i1 : cnt' i₁ = cnt i₁ - 1 := by
      have heq : S'.filter (fun x => x.1 = i₁) = (S.filter (fun x => x.1 = i₁)).erase u := by
        ext x
        simp only [S', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hxu, hxS⟩, hxi⟩; exact ⟨hxu, hxS, hxi⟩
        · rintro ⟨hxu, hxS, hxi⟩
          refine ⟨⟨fun hxv => hi₂ne (hv.2.symm.trans (hxv ▸ hxi)), hxu, hxS⟩, hxi⟩
      rw [show cnt' i₁ = (S'.filter (fun x => x.1 = i₁)).card from rfl, heq,
        Finset.card_erase_of_mem (Finset.mem_filter.mpr hu)]
    have hcnt'_i2 : cnt' i₂ = cnt i₂ - 1 := by
      have heq : S'.filter (fun x => x.1 = i₂) = (S.filter (fun x => x.1 = i₂)).erase v := by
        ext x
        simp only [S', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hxv, _, hxS⟩, hxi⟩; exact ⟨hxv, hxS, hxi⟩
        · rintro ⟨hxv, hxS, hxi⟩
          refine ⟨⟨hxv, fun hxu => hi₂ne (hxi.symm.trans (hxu ▸ hu.2)), hxS⟩, hxi⟩
      rw [show cnt' i₂ = (S'.filter (fun x => x.1 = i₂)).card from rfl, heq,
        Finset.card_erase_of_mem (Finset.mem_filter.mpr hv)]
    have hcnt'_other : ∀ i : ι, i ≠ i₁ → i ≠ i₂ → cnt' i = cnt i := by
      intro i h1 h2
      have heq : S'.filter (fun x => x.1 = i) = S.filter (fun x => x.1 = i) := by
        ext x
        simp only [S', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, _, hxS⟩, hxi⟩; exact ⟨hxS, hxi⟩
        · rintro ⟨hxS, hxi⟩
          exact ⟨⟨fun hxv => h2 (hxi.symm.trans (hxv ▸ hv.2)),
            fun hxu => h1 (hxi.symm.trans (hxu ▸ hu.2)), hxS⟩, hxi⟩
      exact congrArg Finset.card heq
    have hM'half : M ≤ S'.card / 2 := by omega
    have hM'diff : M ≤ S'.card - Finset.univ.sup cnt' := by
      by_cases hthird : ∃ i₃ : ι, i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ cnt i₃ = m
      · obtain ⟨i₃, h31, h32, h3m⟩ := hthird
        have hcnt2_eq : cnt i₂ = m := le_antisymm
          (Finset.le_sup (f := cnt) (Finset.mem_univ i₂))
          (h3m ▸ hi₂max i₃ (Finset.mem_erase.mpr ⟨h31, Finset.mem_univ i₃⟩))
        have htriple : ({i₁, i₂, i₃} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        have hSge3m : 3 * m ≤ S.card := by
          have hsub : ∑ i ∈ ({i₁, i₂, i₃} : Finset ι), cnt i ≤ ∑ i : ι, cnt i :=
            Finset.sum_le_sum_of_subset htriple
          have h12 : i₁ ∉ ({i₂, i₃} : Finset ι) := by
            simp [hi₂ne.symm, h31.symm]
          have h23 : i₂ ∉ ({i₃} : Finset ι) := by simp [h32.symm]
          rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton,
            ← hm_eq, hcnt2_eq, h3m] at hsub
          omega
        have hm'_le : Finset.univ.sup cnt' ≤ m := by
          refine Finset.sup_le fun j _ => ?_
          by_cases hj1 : j = i₁
          · subst hj1; omega
          · by_cases hj2 : j = i₂
            · subst hj2; omega
            · rw [hcnt'_other j hj1 hj2]
              exact Finset.le_sup (f := cnt) (Finset.mem_univ j)
        omega
      · push Not at hthird
        have hm'_le : Finset.univ.sup cnt' ≤ m - 1 := by
          refine Finset.sup_le fun j _ => ?_
          by_cases hj1 : j = i₁
          · subst hj1; omega
          · by_cases hj2 : j = i₂
            · subst hj2
              have hle2 : cnt j ≤ m := Finset.le_sup (f := cnt) (Finset.mem_univ j)
              omega
            · rw [hcnt'_other j hj1 hj2]
              have hle : cnt j ≤ m := Finset.le_sup (f := cnt) (Finset.mem_univ j)
              have hne := hthird j hj1 hj2
              omega
        omega
    obtain ⟨cycs', hcycs', hsub', hdisj'⟩ := ih S' hM'half hM'diff
    have hdigon : (B.lex H).IsSimpleCycle [u, v] :=
      isSimpleCycle_digon (Or.inl (hCB u.1 v.1 (hu.2 ▸ hv.2 ▸ hi₂ne.symm)))
        (Or.inl (hCB v.1 u.1 (hu.2 ▸ hv.2 ▸ hi₂ne)))
    refine ⟨Fin.cons [u, v] cycs', ?_, ?_, ?_⟩
    · intro t
      refine Fin.cases ?_ ?_ t
      · exact hdigon
      · intro j; exact hcycs' j
    · intro t x hx
      refine Fin.cases ?_ ?_ t x hx
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hu.1
        · rw [List.mem_singleton.mp hx']; exact hv.1
      · intro j x hx
        have hxS' := hsub' j x hx
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hxS').2).2
    · intro t₁ t₂ hne x hx₁ hx₂
      refine Fin.cases ?_ ?_ t₁ t₂ hne hx₁ hx₂
      · intro t₂ hne hx₁ hx₂
        refine Fin.cases ?_ ?_ t₂ hne hx₂
        · intro hne _; exact hne rfl
        · intro j _ hx₂
          have hxS' := hsub' j x hx₂
          rcases List.mem_cons.mp hx₁ with rfl | hx'
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hxS').2).1 rfl
          · rw [List.mem_singleton.mp hx'] at hxS'
            exact (Finset.mem_erase.mp hxS').1 rfl
      · intro j₁ t₂ hne hx₁ hx₂
        refine Fin.cases ?_ ?_ t₂ hne hx₂
        · intro _ hx₂
          have hxS' := hsub' j₁ x hx₁
          rcases List.mem_cons.mp hx₂ with rfl | hx'
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hxS').2).1 rfl
          · rw [List.mem_singleton.mp hx'] at hxS'
            exact (Finset.mem_erase.mp hxS').1 rfl
        · intro j₂ hne hx₂
          exact hdisj' j₁ j₂ (fun h => hne (congrArg Fin.succ h)) x hx₁ hx₂

private lemma hasKDisjointCycles_of_induce {V : Type*}
    {D : Digraph V} {U : Finset V} {k : ℕ}
    (h : (D.induce U).HasKDisjointCycles k) :
    ∃ cycs : Fin k → List V,
      (∀ i, D.IsSimpleCycle (cycs i)) ∧
      (∀ i, ∀ v ∈ cycs i, v ∈ U) ∧
      ∀ i j, i ≠ j → ∀ v, v ∈ cycs i → v ∉ cycs j := by
  obtain ⟨cycs, hcycs, hdisj⟩ := h
  refine ⟨fun i => (cycs i).map Subtype.val, ?_, ?_, ?_⟩
  · intro i
    rcases hcycs i with ⟨hlen, hnd, hadj⟩
    refine ⟨by simpa using hlen, hnd.map Subtype.val_injective, ?_⟩
    intro t ht
    have ht' : t < (cycs i).length := by simpa using ht
    simpa [Digraph.induce, List.length_map, List.getElem_map] using hadj t ht'
  · intro i v hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    exact x.2
  · intro i j hne v hv₁ hv₂
    obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.mp hv₁
    obtain ⟨x₂, hx₂, heq⟩ := List.mem_map.mp hv₂
    have hEq : x₁ = x₂ := Subtype.ext heq.symm
    exact hdisj i j hne x₁ hx₁ (hEq ▸ hx₂)

/-- **Bermond–Thomassen Minimal-Counterexample Prime Reduction (`BT` Modular Bridge):**
for every `k ≥ 1` (digons allowed), every vertex-minimal counterexample to Bermond–Thomassen
(`δ^+(D) ≥ 2k - 1 ⇒ ν_cyc(D) ≥ k`) is strongly connected and has a strongly connected prime
quotient `Q(D)` (`|P(D)| ≥ 3`). -/
theorem bt_minCE_has_strong_prime_quotient {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) (hk : 1 ≤ k) (hne : Nonempty V)
    (hdeg : D.HasMinOutDegGe (2 * k - 1)) (hno : ¬ D.HasKDisjointCycles k)
    (hmin : ∀ {W : Type} [Fintype W] [DecidableEq W] (D' : Digraph W) (k' : ℕ),
      Fintype.card W < Fintype.card V → 1 ≤ k' → k' ≤ k → Nonempty W →
      D'.HasMinOutDegGe (2 * k' - 1) → D'.HasKDisjointCycles k') :
    2 ≤ Fintype.card V ∧
      D.IsStronglyConnected ∧
      (quotientDigraph D).IsStronglyConnected ∧
      (quotientDigraph D).IsPrimeQuotient := by
  obtain ⟨v₀⟩ := hne
  have hcard_ge_2k : 2 * k ≤ Fintype.card V := by
    have hsub : D.outNeighbors v₀ ⊆ Finset.univ.erase v₀ := by
      intro w hw
      simp only [Digraph.outNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Finset.mem_erase.mpr ⟨fun heq => D.loopless v₀ (heq ▸ hw), Finset.mem_univ w⟩
    have h1 := hdeg v₀
    have h2 : (D.outNeighbors v₀).card ≤ (Finset.univ.erase v₀).card := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at h2
    omega
  have hcard : 2 ≤ Fintype.card V := by omega
  have hsc : D.IsStronglyConnected := by
    by_contra hnotsc
    unfold Digraph.IsStronglyConnected at hnotsc
    push Not at hnotsc
    obtain ⟨u, v, huv⟩ := hnotsc
    let _ : DecidablePred (fun w : V => D.Reaches u w) := Classical.decPred _
    let C : Finset V := Finset.univ.filter (fun w => D.Reaches u w)
    have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
    have hvNotC : v ∉ C := by simp [C, huv]
    have hClt : Fintype.card {x : V // x ∈ C} < Fintype.card V := by
      rw [Fintype.card_coe, ← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun heq => hvNotC (heq ▸ Finset.mem_univ v)⟩)
    have hCdeg : (D.induce C).HasMinOutDegGe (2 * k - 1) := by
      intro ⟨x, hx⟩
      have hsub : D.outNeighbors x ⊆
          ((D.induce C).outNeighbors ⟨x, hx⟩).image Subtype.val := by
        intro y hy
        rw [mem_outNeighbors] at hy
        have hyC : y ∈ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.tail hy
        exact Finset.mem_image.mpr ⟨⟨y, hyC⟩, mem_outNeighbors.mpr hy, rfl⟩
      calc 2 * k - 1 ≤ (D.outNeighbors x).card := hdeg x
        _ ≤ (((D.induce C).outNeighbors ⟨x, hx⟩).image Subtype.val).card := Finset.card_le_card hsub
        _ ≤ ((D.induce C).outNeighbors ⟨x, hx⟩).card := Finset.card_image_le
    obtain ⟨cycs, hcycs, _, hdisj⟩ := hasKDisjointCycles_of_induce
      (hmin (D.induce C) k hClt hk le_rfl ⟨⟨u, huC⟩⟩ hCdeg)
    exact hno ⟨cycs, hcycs, hdisj⟩
  obtain ⟨hQsc, hCB | hPr⟩ := stronglyConnected_quotient_dichotomy D hcard hsc
  · exfalso
    have hrecon := lex_quotient_reconstruction D hcard
    let e := lexQuotientEquiv D hcard
    let B := quotientDigraph D
    let H : ∀ M : QuotientBlock D, Digraph {v : V // v ∈ M.1} := fun M => D.induce M.1
    have hQne : (Finset.univ : Finset (QuotientBlock D)).Nonempty :=
      ⟨blockOf D hcard v₀, Finset.mem_univ _⟩
    obtain ⟨Mstar, _, hMmax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (QuotientBlock D)) (fun M => M.1.card) hQne
    let m : ℕ := Mstar.1.card
    let R : Finset V := Finset.univ \ Mstar.1
    let t : ℕ := R.card
    have hRcard : m + t = Fintype.card V := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Mstar.1)
      rw [Finset.card_univ] at h
      dsimp only [m, t, R]
      omega
    have ht_pos : 1 ≤ t := by
      have hneU := (mem_maxStrongPartition.mp Mstar.2).1.2.2
      have hneR : R.Nonempty := Finset.sdiff_nonempty.mpr (fun hsub =>
        hneU (Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x)))
      exact Finset.card_pos.mpr hneR
    by_cases hkt : k ≤ t
    · have hSfull : (Finset.univ : Finset (Σ M : QuotientBlock D, {v : V // v ∈ M.1})).card =
          Fintype.card V := by
        rw [Finset.card_univ]
        exact (Fintype.card_congr e).symm
      have hsup : Finset.univ.sup (fun M : QuotientBlock D =>
          ((Finset.univ : Finset (Σ M : QuotientBlock D, {v : V // v ∈ M.1})).filter
            (fun x => x.1 = M)).card) ≤ m := by
        refine Finset.sup_le fun M _ => ?_
        have hEq : ((Finset.univ : Finset (Σ M : QuotientBlock D, {v : V // v ∈ M.1})).filter
            (fun x => x.1 = M)).card = M.1.card := by
          refine Finset.card_bij (fun x _ => x.2.1) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases x with ⟨M', ⟨v, hv⟩⟩
            dsimp at hx
            subst hx
            exact hv
          · intro x₁ hx₁ x₂ hx₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
            rcases x₁ with ⟨M₁, ⟨v₁, hv₁⟩⟩
            rcases x₂ with ⟨M₂, ⟨v₂, hv₂⟩⟩
            dsimp at hx₁ hx₂ heq
            subst hx₁; subst hx₂; subst heq
            rfl
          · intro v hv
            exact ⟨⟨M, ⟨v, hv⟩⟩, by simp, rfl⟩
        rw [hEq]
        exact hMmax M (Finset.mem_univ M)
      obtain ⟨cycs, hcycs, _, hdisj⟩ :=
        completeMultipartite_digon_matching B H hCB k Finset.univ (by omega) (by omega)
      have hadj_symm : ∀ x y, (B.lex H).adj x y → D.adj (e.symm x) (e.symm y) := by
        intro x y hxy
        have heq := congrArg (fun G => G.adj (e.symm x) (e.symm y)) hrecon
        exact heq.mpr (by simpa [Digraph.comap, e] using hxy)
      refine hno ⟨fun i => (cycs i).map e.symm, ?_, ?_⟩
      · intro i
        rcases hcycs i with ⟨hlen, hnd, hadj⟩
        refine ⟨by simpa using hlen, hnd.map e.symm.injective, ?_⟩
        intro r hr
        have hr' : r < (cycs i).length := by simpa using hr
        simpa [List.length_map, List.getElem_map] using hadj_symm _ _ (hadj r hr')
      · intro i j hne v hv₁ hv₂
        obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.mp hv₁
        obtain ⟨x₂, hx₂, heq⟩ := List.mem_map.mp hv₂
        exact hdisj i j hne x₁ hx₁ (e.symm.injective heq.symm ▸ hx₂)
    · have ht_lt_k : t < k := by omega
      have ht_le_m : t ≤ m := by omega
      obtain ⟨S, hSM, hScard⟩ := Finset.exists_subset_card_eq ht_le_m
      let eRS : {v : V // v ∈ R} ≃ {v : V // v ∈ S} :=
        Fintype.equivOfCardEq (by simp [Fintype.card_coe, hScard, t])
      let eFinR : Fin t ≃ {v : V // v ∈ R} :=
        (Fintype.equivOfCardEq (by simp [Fintype.card_coe, t]))
      let digon : Fin t → List V := fun i => [(eFinR i).1, (eRS (eFinR i)).1]
      have hdigon_cyc : ∀ i : Fin t, D.IsSimpleCycle (digon i) := by
        intro i
        let r : V := (eFinR i).1
        let s : V := (eRS (eFinR i)).1
        have hrR : r ∈ R := (eFinR i).2
        have hsM : s ∈ Mstar.1 := hSM (eRS (eFinR i)).2
        have hneB : blockOf D hcard r ≠ Mstar := fun heq =>
          (Finset.mem_sdiff.mp hrR).2 (heq ▸ mem_blockOf D hcard r)
        have hrs := (quotientDigraph_adj_iff_forall D hcard hneB
          (mem_blockOf D hcard r) hsM).mp (hCB _ _ hneB)
        have hsr := (quotientDigraph_adj_iff_forall D hcard hneB.symm
          hsM (mem_blockOf D hcard r)).mp (hCB _ _ hneB.symm)
        exact isSimpleCycle_digon hrs hsr
      let H' : Finset V := Mstar.1 \ S
      have hH'card : H'.card = m - t := by
        rw [Finset.card_sdiff_of_subset hSM, hScard]
      have hH'ne : H'.Nonempty := Finset.card_pos.mp (by omega)
      have hH'lt : Fintype.card {x : V // x ∈ H'} < Fintype.card V := by
        rw [Fintype.card_coe]
        omega
      have hH'deg : (D.induce H').HasMinOutDegGe (2 * (k - t) - 1) := by
        intro ⟨x, hx⟩
        have hsub : D.outNeighbors x ⊆
            (((D.induce H').outNeighbors ⟨x, hx⟩).image Subtype.val) ∪ (R ∪ S) := by
          intro y hy
          rw [mem_outNeighbors] at hy
          by_cases hyH' : y ∈ H'
          · exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨⟨y, hyH'⟩, mem_outNeighbors.mpr hy, rfl⟩)
          · apply Finset.mem_union_right
            by_cases hyM : y ∈ Mstar.1
            · exact Finset.mem_union_right _ (by
                by_contra hyS
                exact hyH' (Finset.mem_sdiff.mpr ⟨hyM, hyS⟩))
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyM⟩)
        have hRS : (R ∪ S).card ≤ 2 * t := by
          calc (R ∪ S).card ≤ R.card + S.card := Finset.card_union_le R S
            _ = 2 * t := by omega
        have h1 := hdeg x
        have h2 := Finset.card_le_card hsub
        have h3 := Finset.card_union_le
          (((D.induce H').outNeighbors ⟨x, hx⟩).image Subtype.val) (R ∪ S)
        have h4 : (((D.induce H').outNeighbors ⟨x, hx⟩).image Subtype.val).card ≤
            ((D.induce H').outNeighbors ⟨x, hx⟩).card := Finset.card_image_le
        omega
      obtain ⟨u', hu'⟩ := hH'ne
      obtain ⟨cycsH, hcycsH, hsubH, hdisjH⟩ := hasKDisjointCycles_of_induce
        (hmin (D.induce H') (k - t) hH'lt (by omega) (by omega) ⟨⟨u', hu'⟩⟩ hH'deg)
      let eK : Fin k ≃ Fin t ⊕ Fin (k - t) :=
        Fintype.equivOfCardEq (by simp; omega)
      refine hno ⟨fun i => (eK i).elim digon cycsH, ?_, ?_⟩
      · intro i
        dsimp only
        cases h : eK i with
        | inl j => exact hdigon_cyc j
        | inr j => exact hcycsH j
      · intro i₁ i₂ hne v hv₁ hv₂
        dsimp only at hv₁ hv₂
        have hne' : eK i₁ ≠ eK i₂ := fun h => hne (eK.injective h)
        cases h1 : eK i₁ with
        | inl j₁ =>
          rw [h1] at hv₁
          cases h2 : eK i₂ with
          | inl j₂ =>
            rw [h2] at hv₂
            have hneJ : j₁ ≠ j₂ := fun h => hne' (by rw [h1, h2, h])
            rcases List.mem_cons.mp hv₁ with hv1 | hv1
            · rcases List.mem_cons.mp hv₂ with hv2 | hv2
              · exact hneJ (eFinR.injective (Subtype.ext (hv1.symm.trans hv2)))
              · have hv2' := List.mem_singleton.mp hv2
                have heq : (eFinR j₁).1 = (eRS (eFinR j₂)).1 := hv1.symm.trans hv2'
                exact (Finset.mem_sdiff.mp (eFinR j₁).2).2 (hSM (heq ▸ (eRS (eFinR j₂)).2))
            · have hv1' := List.mem_singleton.mp hv1
              rcases List.mem_cons.mp hv₂ with hv2 | hv2
              · have heq : (eFinR j₂).1 = (eRS (eFinR j₁)).1 := hv2.symm.trans hv1'
                exact (Finset.mem_sdiff.mp (eFinR j₂).2).2 (hSM (heq ▸ (eRS (eFinR j₁)).2))
              · have hv2' := List.mem_singleton.mp hv2
                exact hneJ (eFinR.injective (eRS.injective (Subtype.ext (hv1'.symm.trans hv2'))))
          | inr j₂ =>
            rw [h2] at hv₂
            have hvH := hsubH j₂ v hv₂
            rcases List.mem_cons.mp hv₁ with rfl | hv₁'
            · exact (Finset.mem_sdiff.mp (eFinR j₁).2).2 (Finset.mem_sdiff.mp hvH).1
            · rw [List.mem_singleton.mp hv₁'] at hvH
              exact (Finset.mem_sdiff.mp hvH).2 (eRS (eFinR j₁)).2
        | inr j₁ =>
          rw [h1] at hv₁
          cases h2 : eK i₂ with
          | inl j₂ =>
            rw [h2] at hv₂
            have hvH := hsubH j₁ v hv₁
            rcases List.mem_cons.mp hv₂ with rfl | hv₂'
            · exact (Finset.mem_sdiff.mp (eFinR j₂).2).2 (Finset.mem_sdiff.mp hvH).1
            · rw [List.mem_singleton.mp hv₂'] at hvH
              exact (Finset.mem_sdiff.mp hvH).2 (eRS (eFinR j₂)).2
          | inr j₂ =>
            rw [h2] at hv₂
            exact hdisjH j₁ j₂ (fun h => hne' (by rw [h1, h2, h])) v hv₁ hv₂
  · exact ⟨hcard, hsc, hQsc, hPr⟩

/-- info: 'DirectedModularAndHavens.bt_minCE_has_strong_prime_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bt_minCE_has_strong_prime_quotient

/-! ## PART B — Directed Treewidth (`ArbTree`), Havens, Brambles, Erdős–Pósa, & Dichoosability -/

/-! ### Section 5: SCCs, Guard-Normality (`IsZNormal`), and Rose-Tree Decompositions (`ArbTree`) -/

/-- A subset `S` is strongly connected in `D` iff it is nonempty and every pair mutually
reaches within `S`. -/
def Digraph.IsStronglyConnectedOn {V : Type*} (D : Digraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, D.ReachesIn S u v

/-- The strongly connected component of `u` inside `D[S]`. -/
noncomputable def Digraph.sccOf {V : Type*} (D : Digraph V) (S : Finset V) (u : V) : Finset V := by
  classical
  exact S.filter (fun v => D.ReachesIn S u v ∧ D.ReachesIn S v u)

/-- `C` is an SCC of `D[S]` iff `C = D.sccOf S u` for some `u ∈ S`. -/
def Digraph.IsSCC {V : Type*} (D : Digraph V) (S C : Finset V) : Prop :=
  ∃ u ∈ S, C = D.sccOf S u

/-- `S` is `Z`-normal in `D` iff no directed walk in `D \ Z` leaves `S` and returns to `S`. -/
def Digraph.IsZNormal {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (S Z : Finset V) : Prop :=
  ∀ a ∈ S \ Z, ∀ b ∈ (Finset.univ \ Z) \ S, ∀ c ∈ S \ Z,
    ¬ (D.ReachesIn (Finset.univ \ Z) a b ∧ D.ReachesIn (Finset.univ \ Z) b c)

section SCCHelpers

private lemma mem_sccOf {V : Type*} {D : Digraph V} {S : Finset V} {u v : V} :
    v ∈ D.sccOf S u ↔ v ∈ S ∧ D.ReachesIn S u v ∧ D.ReachesIn S v u := by
  classical
  simp [Digraph.sccOf]

private lemma sccOf_self {V : Type*} {D : Digraph V} {S : Finset V} {u : V} (hu : u ∈ S) :
    u ∈ D.sccOf S u :=
  mem_sccOf.mpr ⟨hu, reachesIn_refl hu, reachesIn_refl hu⟩

private lemma sccOf_nonempty {V : Type*} {D : Digraph V} {S : Finset V} {u : V} (hu : u ∈ S) :
    (D.sccOf S u).Nonempty :=
  ⟨u, sccOf_self hu⟩

private lemma sccOf_subset {V : Type*} {D : Digraph V} {S : Finset V} {u : V} :
    D.sccOf S u ⊆ S :=
  fun _ hv => (mem_sccOf.mp hv).1

private lemma sccOf_isStronglyConnectedOn {V : Type*} {D : Digraph V} {S : Finset V}
    {u : V} (hu : u ∈ S) : D.IsStronglyConnectedOn (D.sccOf S u) := by
  refine ⟨sccOf_nonempty hu, ?_⟩
  intro x hx y hy
  have hx' := mem_sccOf.mp hx
  have hy' := mem_sccOf.mp hy
  have hxy : D.ReachesIn S x y := reachesIn_trans hx'.2.2 hy'.2.1
  exact reachesIn_subset_of_endpoints hxy (fun z hxz hzy =>
    mem_sccOf.mpr ⟨hxz.2.1, reachesIn_trans hx'.2.1 hxz, reachesIn_trans hzy hy'.2.2⟩)

private lemma sccOf_eq_of_mem {V : Type*} {D : Digraph V} {S : Finset V} {u v : V}
    (hv : v ∈ D.sccOf S u) : D.sccOf S v = D.sccOf S u := by
  have hv' := mem_sccOf.mp hv
  ext w
  simp only [mem_sccOf]
  exact ⟨fun ⟨hw, hvw, hwv⟩ =>
      ⟨hw, reachesIn_trans hv'.2.1 hvw, reachesIn_trans hwv hv'.2.2⟩,
    fun ⟨hw, huw, hwu⟩ =>
      ⟨hw, reachesIn_trans hv'.2.2 huw, reachesIn_trans hwu hv'.2.1⟩⟩

private lemma scc_subset_of_stronglyConnectedOn {V : Type*} [DecidableEq V]
    {D : Digraph V} {S A C : Finset V}
    (hA : D.IsStronglyConnectedOn A) (hAS : A ⊆ S) (hC : D.IsSCC S C)
    (hinter : (A ∩ C).Nonempty) : A ⊆ C := by
  obtain ⟨u, _, rfl⟩ := hC
  obtain ⟨w, hw⟩ := hinter
  rw [Finset.mem_inter] at hw
  have heq : D.sccOf S u = D.sccOf S w := (sccOf_eq_of_mem hw.2).symm
  rw [heq]
  intro x hxA
  exact mem_sccOf.mpr ⟨hAS hxA, reachesIn_mono hAS (hA.2 w hw.1 x hxA),
    reachesIn_mono hAS (hA.2 x hxA w hw.1)⟩

private lemma scc_disjoint_or_eq {V : Type*}
    {D : Digraph V} {S C₁ C₂ : Finset V} (h1 : D.IsSCC S C₁) (h2 : D.IsSCC S C₂) :
    Disjoint C₁ C₂ ∨ C₁ = C₂ := by
  classical
  by_cases hd : Disjoint C₁ C₂
  · exact Or.inl hd
  · right
    obtain ⟨w, hw⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hd
    rw [Finset.mem_inter] at hw
    obtain ⟨u₁, _, rfl⟩ := h1
    obtain ⟨u₂, _, rfl⟩ := h2
    exact (sccOf_eq_of_mem hw.1).symm.trans (sccOf_eq_of_mem hw.2)

private lemma isSCC_subset_of_subset {V : Type*} {D : Digraph V} {S₁ S₂ C : Finset V}
    (hsub : S₁ ⊆ S₂) (hC : D.IsSCC S₁ C) : ∃ K : Finset V, D.IsSCC S₂ K ∧ C ⊆ K := by
  obtain ⟨u, hu, rfl⟩ := hC
  refine ⟨D.sccOf S₂ u, ⟨u, hsub hu, rfl⟩, ?_⟩
  intro x hx
  have hx' := mem_sccOf.mp hx
  exact mem_sccOf.mpr ⟨hsub hx'.1, reachesIn_mono hsub hx'.2.1, reachesIn_mono hsub hx'.2.2⟩

private lemma isSimpleCycle_toFinset_stronglyConnectedOn {V : Type*} [DecidableEq V]
    {D : Digraph V} {L : List V} (hL : D.IsSimpleCycle L) :
    D.IsStronglyConnectedOn L.toFinset := by
  rcases hL with ⟨hlen, _, hadj⟩
  have hstep : ∀ (i : ℕ) (hi : i < L.length) (m : ℕ),
      D.ReachesIn L.toFinset (L[i]'hi)
        (L[(i + m) % L.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi m
    induction m with
    | zero =>
      have hm : (i + 0) % L.length = i := by rw [Nat.add_zero, Nat.mod_eq_of_lt hi]
      have heq : L[(i + 0) % L.length]'(Nat.mod_lt _ (by omega)) = L[i]'hi := by congr 1
      rw [heq]
      exact reachesIn_refl (List.mem_toFinset.mpr (List.getElem_mem hi))
    | succ m ih =>
      have hidx := hadj ((i + m) % L.length) (Nat.mod_lt _ (by omega))
      have hmod : (((i + m) % L.length + 1) % L.length) = (i + (m + 1)) % L.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have h1 : L[(i + m) % L.length]'(Nat.mod_lt _ (by omega)) ∈ L.toFinset :=
        List.mem_toFinset.mpr (List.getElem_mem _)
      have h2 : L[(i + (m + 1)) % L.length]'(Nat.mod_lt _ (by omega)) ∈ L.toFinset :=
        List.mem_toFinset.mpr (List.getElem_mem _)
      have heq : L[((i + m) % L.length + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
          L[(i + (m + 1)) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
      rw [heq] at hidx
      exact reachesIn_trans ih (reachesIn_single h1 h2 hidx)
  refine ⟨⟨L[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩, ?_⟩
  intro u hu v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
  have hmod : (i + (L.length - i + j)) % L.length = j := by
    have h1 : i + (L.length - i + j) = j + L.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  simpa [hmod] using hstep i hi (L.length - i + j)

private lemma isZNormal_of_outClosed_in {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S Z : Finset V}
    (hout : ∀ x ∈ S \ Z, ∀ y ∈ Finset.univ \ Z, D.adj x y → y ∈ S) :
    D.IsZNormal S Z := by
  intro a ha b hb _ _ ⟨hab, _⟩
  have hstay : ∀ x y : V, D.ReachesIn (Finset.univ \ Z) x y → x ∈ S → y ∈ S := by
    intro x y hxy
    rcases hxy with ⟨hx, hy, hgen⟩
    induction hgen with
    | refl => exact id
    | tail _ hstep ih =>
      intro hxS
      exact hout _ (Finset.mem_sdiff.mpr ⟨ih hstep.1 hxS, (Finset.mem_sdiff.mp hstep.1).2⟩)
        _ hstep.2.1 hstep.2.2
  exact (Finset.mem_sdiff.mp hb).2 (hstay a b hab (Finset.mem_sdiff.mp ha).1)

private lemma isZNormal_stronglyConnectedOn_subset {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S Z K : Finset V}
    (hnorm : D.IsZNormal S Z) (hK : D.IsStronglyConnectedOn K)
    (hdisj : Disjoint K Z) (hinter : (K ∩ S).Nonempty) : K ⊆ S := by
  obtain ⟨a, ha⟩ := hinter
  rw [Finset.mem_inter] at ha
  have hKsub : K ⊆ Finset.univ \ Z := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj hx⟩
  have haSZ : a ∈ S \ Z := Finset.mem_sdiff.mpr ⟨ha.2, Finset.disjoint_left.mp hdisj ha.1⟩
  intro b hbK
  by_contra hbNotS
  have hbOut : b ∈ (Finset.univ \ Z) \ S := Finset.mem_sdiff.mpr ⟨hKsub hbK, hbNotS⟩
  exact hnorm a haSZ b hbOut a haSZ
    ⟨reachesIn_mono hKsub (hK.2 a ha.1 b hbK), reachesIn_mono hKsub (hK.2 b hbK a ha.1)⟩

private lemma isZNormal_cycle_subset {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S Z : Finset V} {L : List V}
    (hnorm : D.IsZNormal S Z) (hL : D.IsSimpleCycle L)
    (havoid : ∀ v ∈ L, v ∉ Z) (hhit : ∃ v ∈ L, v ∈ S) : ∀ v ∈ L, v ∈ S := by
  have hK := isSimpleCycle_toFinset_stronglyConnectedOn hL
  have hdisj : Disjoint L.toFinset Z := Finset.disjoint_left.mpr (fun v hv =>
    havoid v (List.mem_toFinset.mp hv))
  obtain ⟨v₀, hv₀L, hv₀S⟩ := hhit
  have hsub := isZNormal_stronglyConnectedOn_subset hnorm hK hdisj
    ⟨v₀, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hv₀L, hv₀S⟩⟩
  exact fun v hv => hsub (List.mem_toFinset.mpr hv)

private lemma exists_sink_in_acyclic {V : Type*} {D : Digraph V} {S : Finset V}
    (hacyc : D.IsAcyclicOn S) (hne : S.Nonempty) :
    ∃ v ∈ S, ∀ w ∈ S, ¬ D.adj v w := by
  classical
  obtain ⟨v, hvS, hmin⟩ := Finset.exists_min_image S
    (fun x => (S.filter (fun y => D.ReachesIn S x y)).card) hne
  refine ⟨v, hvS, ?_⟩
  intro w hwS hvw
  have hsub : S.filter (fun y => D.ReachesIn S w y) ⊆ S.filter (fun y => D.ReachesIn S v y) := by
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, reachesIn_trans (reachesIn_single hvS hwS hvw) hy.2⟩
  have hv_in : v ∈ S.filter (fun y => D.ReachesIn S v y) :=
    Finset.mem_filter.mpr ⟨hvS, reachesIn_refl hvS⟩
  have hv_not : v ∉ S.filter (fun y => D.ReachesIn S w y) := by
    intro hmem
    have hreach := (Finset.mem_filter.mp hmem).2
    exact hacyc v (Relation.TransGen.head' ⟨hvS, hwS, hvw⟩ hreach.2.2)
  have hlt : (S.filter (fun y => D.ReachesIn S w y)).card <
      (S.filter (fun y => D.ReachesIn S v y)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq => hv_not (heq ▸ hv_in)⟩)
  exact absurd (hmin w hwS) (not_le_of_gt hlt)

private lemma exists_source_in_acyclic {V : Type*} {D : Digraph V} {S : Finset V}
    (hacyc : D.IsAcyclicOn S) (hne : S.Nonempty) :
    ∃ v ∈ S, ∀ w ∈ S, ¬ D.adj w v := by
  classical
  obtain ⟨v, hvS, hmin⟩ := Finset.exists_min_image S
    (fun x => (S.filter (fun y => D.ReachesIn S y x)).card) hne
  refine ⟨v, hvS, ?_⟩
  intro w hwS hwv
  have hsub : S.filter (fun y => D.ReachesIn S y w) ⊆ S.filter (fun y => D.ReachesIn S y v) := by
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, reachesIn_trans hy.2 (reachesIn_single hwS hvS hwv)⟩
  have hv_in : v ∈ S.filter (fun y => D.ReachesIn S y v) :=
    Finset.mem_filter.mpr ⟨hvS, reachesIn_refl hvS⟩
  have hv_not : v ∉ S.filter (fun y => D.ReachesIn S y w) := by
    intro hmem
    have hreach := (Finset.mem_filter.mp hmem).2
    exact hacyc w (Relation.TransGen.head' ⟨hwS, hvS, hwv⟩ hreach.2.2)
  have hlt : (S.filter (fun y => D.ReachesIn S y w)).card <
      (S.filter (fun y => D.ReachesIn S y v)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq => hv_not (heq ▸ hv_in)⟩)
  exact absurd (hmin w hwS) (not_le_of_gt hlt)

end SCCHelpers

/-! #### Inductive Rose-Tree Directed Tree Decompositions (`ArbTree V`) -/

/-- Structural rose-tree encoding of a JRST directed tree decomposition `(T, r₀, β, γ)`:
each node holds a bag `bag : Finset V` and a list of `(guard, childSubtree)` pairs. -/
inductive ArbTree (V : Type*) where
  /-- A node with vertex bag `bag` and guarded child subtrees `children`. -/
  | node (bag : Finset V) (children : List (Finset V × ArbTree V)) : ArbTree V

namespace ArbTree

/-- Vertex bag at the root of an `ArbTree`. -/
def bag {V : Type*} : ArbTree V → Finset V
  | .node b _ => b

/-- List of `(guard, child)` pairs of the root of an `ArbTree`. -/
def children {V : Type*} : ArbTree V → List (Finset V × ArbTree V)
  | .node _ ch => ch

/-- Union of all outgoing guards on edges incident to a node. -/
def outGuards {V : Type*} [DecidableEq V] : List (Finset V × ArbTree V) → Finset V
  | [] => ∅
  | (g, _) :: rest => g ∪ outGuards rest

mutual
/-- Union of all vertex bags in an `ArbTree`. -/
def verts {V : Type*} [DecidableEq V] : ArbTree V → Finset V
  | .node b ch => b ∪ vertsList ch

/-- Union of all vertex bags across a list of guarded child subtrees. -/
def vertsList {V : Type*} [DecidableEq V] : List (Finset V × ArbTree V) → Finset V
  | [] => ∅
  | (_, c) :: rest => c.verts ∪ vertsList rest
end

mutual
/-- Number of nodes in an `ArbTree`. -/
def size {V : Type*} : ArbTree V → ℕ
  | .node _ ch => 1 + sizeList ch

/-- Total number of nodes across a list of child subtrees. -/
def sizeList {V : Type*} : List (Finset V × ArbTree V) → ℕ
  | [] => 0
  | (_, c) :: rest => c.size + sizeList rest
end

/-- Extended bag `Γ(t) = inGuard ∪ β(t) ∪ ⋃_{e = (t, c)} γ(e)`. -/
def gamma {V : Type*} [DecidableEq V] (inG : Finset V) : ArbTree V → Finset V
  | .node b ch => inG ∪ b ∪ outGuards ch

mutual
/-- Maximum cardinality of `Γ(t)` across all nodes `t` in the subtree (given incoming guard
`inG`). -/
def maxGamma {V : Type*} [DecidableEq V] (inG : Finset V) : ArbTree V → ℕ
  | .node b ch => max (inG ∪ b ∪ outGuards ch).card (maxGammaList ch)

/-- Maximum `maxGamma` across a list of guarded child subtrees. -/
def maxGammaList {V : Type*} [DecidableEq V] : List (Finset V × ArbTree V) → ℕ
  | [] => 0
  | (g, c) :: rest => max (c.maxGamma g) (maxGammaList rest)
end

mutual
/-- All vertex bags in the `ArbTree` are pairwise disjoint. -/
def IsPartition {V : Type*} [DecidableEq V] : ArbTree V → Prop
  | .node b ch => Disjoint b (vertsList ch) ∧ IsPartitionList ch

/-- Pairwise disjointness across a list of child subtrees. -/
def IsPartitionList {V : Type*} [DecidableEq V] : List (Finset V × ArbTree V) → Prop
  | [] => True
  | (_, c) :: rest => Disjoint c.verts (vertsList rest) ∧ c.IsPartition ∧ IsPartitionList rest
end

mutual
/-- Every tree edge `(g, c)` satisfies JRST guard-normality (`D.IsZNormal c.verts g`). -/
def IsNormal {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) : ArbTree V → Prop
  | .node _ ch => IsNormalList D ch

/-- Guard-normality across a list of guarded child subtrees. -/
def IsNormalList {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    List (Finset V × ArbTree V) → Prop
  | [] => True
  | (g, c) :: rest => D.IsZNormal c.verts g ∧ c.IsNormal D ∧ IsNormalList D rest
end

/-- `T` is a valid JRST directed tree decomposition of `D` partitioning vertex subset `W`. -/
def IsDirTreeDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (W : Finset V) (T : ArbTree V) : Prop :=
  T.verts = W ∧ T.IsPartition ∧ T.IsNormal D

end ArbTree

/-- `D` has directed treewidth at most `w` (`∃` valid `ArbTree` with `max |Γ(t)| ≤ w + 1`). -/
def Digraph.dtwLe {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (w : ℕ) : Prop :=
  ∃ T : ArbTree V, T.IsDirTreeDecomp D Finset.univ ∧ T.maxGamma ∅ ≤ w + 1

section ArbTreeHelpers

private lemma mem_vertsList {V : Type*} [DecidableEq V]
    {ch : List (Finset V × ArbTree V)} {v : V} :
    v ∈ ArbTree.vertsList ch ↔ ∃ p ∈ ch, v ∈ p.2.verts := by
  induction ch with
  | nil => simp [ArbTree.vertsList]
  | cons hd rest ih =>
    rcases hd with ⟨g, c⟩
    simp [ArbTree.vertsList, ih]

private lemma mem_outGuards {V : Type*} [DecidableEq V]
    {ch : List (Finset V × ArbTree V)} {v : V} :
    v ∈ ArbTree.outGuards ch ↔ ∃ p ∈ ch, v ∈ p.1 := by
  induction ch with
  | nil => simp [ArbTree.outGuards]
  | cons hd rest ih =>
    rcases hd with ⟨g, c⟩
    simp [ArbTree.outGuards, ih]

private lemma subset_outGuards {V : Type*} [DecidableEq V]
    {ch : List (Finset V × ArbTree V)} {p : Finset V × ArbTree V} (hp : p ∈ ch) :
    p.1 ⊆ ArbTree.outGuards ch :=
  fun _ hv => mem_outGuards.mpr ⟨p, hp, hv⟩

private lemma verts_subset_vertsList {V : Type*} [DecidableEq V]
    {ch : List (Finset V × ArbTree V)} {p : Finset V × ArbTree V} (hp : p ∈ ch) :
    p.2.verts ⊆ ArbTree.vertsList ch :=
  fun _ hv => mem_vertsList.mpr ⟨p, hp, hv⟩

private lemma size_pos {V : Type*} (T : ArbTree V) : 0 < T.size := by
  cases T
  simp [ArbTree.size]

private lemma size_le_sizeList {V : Type*} {ch : List (Finset V × ArbTree V)}
    {p : Finset V × ArbTree V} (hp : p ∈ ch) : p.2.size ≤ ArbTree.sizeList ch := by
  induction ch with
  | nil => cases hp
  | cons hd rest ih =>
    rcases hd with ⟨g, c⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp [ArbTree.sizeList]
    · have := ih hmem; simp [ArbTree.sizeList]; omega

private lemma size_lt_of_mem {V : Type*} {b : Finset V} {ch : List (Finset V × ArbTree V)}
    {p : Finset V × ArbTree V} (hp : p ∈ ch) :
    p.2.size < (ArbTree.node b ch).size := by
  have := size_le_sizeList hp
  simp [ArbTree.size]
  omega

private lemma maxGammaList_le_iff {V : Type*} [DecidableEq V]
    {ch : List (Finset V × ArbTree V)} {m : ℕ} :
    ArbTree.maxGammaList ch ≤ m ↔ ∀ p ∈ ch, p.2.maxGamma p.1 ≤ m := by
  induction ch with
  | nil => simp [ArbTree.maxGammaList]
  | cons hd rest ih =>
    rcases hd with ⟨g, c⟩
    simp [ArbTree.maxGammaList, ih]

private lemma maxGamma_node_le_iff {V : Type*} [DecidableEq V]
    {inG b : Finset V} {ch : List (Finset V × ArbTree V)} {m : ℕ} :
    (ArbTree.node b ch).maxGamma inG ≤ m ↔
      (inG ∪ b ∪ ArbTree.outGuards ch).card ≤ m ∧ ∀ p ∈ ch, p.2.maxGamma p.1 ≤ m := by
  simp [ArbTree.maxGamma, maxGammaList_le_iff]

private lemma isPartitionList_mem {V : Type*} [DecidableEq V]
    {ch : List (Finset V × ArbTree V)} (h : ArbTree.IsPartitionList ch)
    {p : Finset V × ArbTree V} (hp : p ∈ ch) : p.2.IsPartition := by
  induction ch with
  | nil => cases hp
  | cons hd rest ih =>
    rcases hd with ⟨g, c⟩
    rcases h with ⟨_, hc, hrest⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hc
    · exact ih hrest hmem

private lemma isNormalList_iff {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {ch : List (Finset V × ArbTree V)} :
    ArbTree.IsNormalList D ch ↔ ∀ p ∈ ch, D.IsZNormal p.2.verts p.1 ∧ p.2.IsNormal D := by
  induction ch with
  | nil => simp [ArbTree.IsNormalList]
  | cons hd rest ih =>
    rcases hd with ⟨g, c⟩
    simp [ArbTree.IsNormalList, ih, and_assoc]

/-- Restrict a finite subset `A ⊆ V` to subtype `{v : V // v ∈ U}`. -/
private def restrictSet {V : Type*} [DecidableEq V] (U A : Finset V) :
    Finset {v : V // v ∈ U} :=
  U.attach.filter (fun x => x.1 ∈ A)

private lemma mem_restrictSet {V : Type*} [DecidableEq V] {U A : Finset V}
    {x : {v : V // v ∈ U}} : x ∈ restrictSet U A ↔ x.1 ∈ A := by
  simp [restrictSet]

private lemma restrictSet_empty {V : Type*} [DecidableEq V] (U : Finset V) :
    restrictSet U ∅ = ∅ := by
  ext x; simp [mem_restrictSet]

private lemma restrictSet_univ {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) :
    restrictSet U Finset.univ = Finset.univ := by
  ext x; simp [mem_restrictSet]

private lemma restrictSet_union {V : Type*} [DecidableEq V] (U A B : Finset V) :
    restrictSet U (A ∪ B) = restrictSet U A ∪ restrictSet U B := by
  ext x; simp [mem_restrictSet]

private lemma restrictSet_disjoint {V : Type*} [DecidableEq V] {U A B : Finset V}
    (h : Disjoint A B) : Disjoint (restrictSet U A) (restrictSet U B) :=
  Finset.disjoint_left.mpr (fun _ hxA hxB =>
    Finset.disjoint_left.mp h (mem_restrictSet.mp hxA) (mem_restrictSet.mp hxB))

private lemma card_restrictSet_le {V : Type*} [DecidableEq V] (U A : Finset V) :
    (restrictSet U A).card ≤ A.card := by
  have hsub : (restrictSet U A).image Subtype.val ⊆ A := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact mem_restrictSet.mp hx
  calc (restrictSet U A).card = ((restrictSet U A).image Subtype.val).card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ A.card := Finset.card_le_card hsub

mutual
private def ArbTree.induce {V : Type*} [DecidableEq V] (U : Finset V) :
    ArbTree V → ArbTree {v : V // v ∈ U}
  | .node b ch => .node (restrictSet U b) (ArbTree.induceList U ch)

private def ArbTree.induceList {V : Type*} [DecidableEq V] (U : Finset V) :
    List (Finset V × ArbTree V) → List (Finset {v : V // v ∈ U} × ArbTree {v : V // v ∈ U})
  | [] => []
  | (g, c) :: rest => (restrictSet U g, ArbTree.induce U c) :: ArbTree.induceList U rest
end

private lemma outGuards_induceList {V : Type*} [DecidableEq V] (U : Finset V)
    (ch : List (Finset V × ArbTree V)) :
    ArbTree.outGuards (ArbTree.induceList U ch) = restrictSet U (ArbTree.outGuards ch) := by
  induction ch with
  | nil => simp [ArbTree.induceList, ArbTree.outGuards, restrictSet_empty]
  | cons hd rest ih =>
    rcases hd with ⟨g, c⟩
    simp [ArbTree.induceList, ArbTree.outGuards, ih, restrictSet_union]

private lemma verts_induce_aux {V : Type*} [DecidableEq V] (U : Finset V) :
    ∀ n : ℕ, ∀ T : ArbTree V, T.size ≤ n →
      (ArbTree.induce U T).verts = restrictSet U T.verts := by
  intro n
  induction n with
  | zero => intro T h; have := size_pos T; omega
  | succ n ih =>
    intro T hT
    cases T with
    | node b ch =>
      have hlist : ∀ l : List (Finset V × ArbTree V), ArbTree.sizeList l ≤ n →
          ArbTree.vertsList (ArbTree.induceList U l) = restrictSet U (ArbTree.vertsList l) := by
        intro l
        induction l with
        | nil => intro _; simp [ArbTree.induceList, ArbTree.vertsList, restrictSet_empty]
        | cons hd rest ihL =>
          intro hl
          rcases hd with ⟨g, c⟩
          simp only [ArbTree.sizeList] at hl
          simp only [ArbTree.induceList, ArbTree.vertsList, restrictSet_union]
          rw [ih c (by omega), ihL (by omega)]
      simp only [ArbTree.size] at hT
      simp only [ArbTree.induce, ArbTree.verts, restrictSet_union]
      rw [hlist ch (by omega)]

private lemma isPartition_induce_aux {V : Type*} [DecidableEq V] (U : Finset V) :
    ∀ n : ℕ, ∀ T : ArbTree V, T.size ≤ n → T.IsPartition → (ArbTree.induce U T).IsPartition := by
  intro n
  induction n with
  | zero => intro T h; have := size_pos T; omega
  | succ n ih =>
    intro T hT hpart
    cases T with
    | node b ch =>
      simp only [ArbTree.size] at hT
      have hlist : ∀ l : List (Finset V × ArbTree V), ArbTree.sizeList l ≤ n →
          ArbTree.IsPartitionList l →
          ArbTree.IsPartitionList (ArbTree.induceList U l) ∧
          ArbTree.vertsList (ArbTree.induceList U l) = restrictSet U (ArbTree.vertsList l) := by
        intro l
        induction l with
        | nil =>
          intro _ _
          simp [ArbTree.induceList, ArbTree.IsPartitionList, ArbTree.vertsList, restrictSet_empty]
        | cons hd rest ihL =>
          intro hl hp
          rcases hd with ⟨g, c⟩
          simp only [ArbTree.sizeList] at hl
          rcases hp with ⟨hdisj, hc, hrest⟩
          obtain ⟨hrestP, hrestV⟩ := ihL (by omega) hrest
          have hcV := verts_induce_aux U c.size c le_rfl
          refine ⟨⟨?_, ih c (by omega) hc, hrestP⟩, ?_⟩
          · rw [hcV, hrestV]
            exact restrictSet_disjoint hdisj
          · simp only [ArbTree.induceList, ArbTree.vertsList, restrictSet_union, hcV, hrestV]
      obtain ⟨hchP, hchV⟩ := hlist ch (by omega) hpart.2
      refine ⟨?_, hchP⟩
      rw [hchV]
      exact restrictSet_disjoint hpart.1

private lemma isZNormal_induce {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {U S Z : Finset V} (hnorm : D.IsZNormal S Z) :
    (D.induce U).IsZNormal (restrictSet U S) (restrictSet U Z) := by
  intro a ha b hb c hc ⟨hab, hbc⟩
  have hlift : ∀ x y : {v : V // v ∈ U},
      (D.induce U).ReachesIn (Finset.univ \ restrictSet U Z) x y →
      D.ReachesIn (Finset.univ \ Z) x.1 y.1 := by
    intro x y hxy
    rcases hxy with ⟨hx, hy, hgen⟩
    have hx' : x.1 ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp hx).2 (mem_restrictSet.mpr h)⟩
    have hy' : y.1 ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp hy).2 (mem_restrictSet.mpr h)⟩
    refine ⟨hx', hy', ?_⟩
    induction hgen with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      have hp : _ ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp hstep.1).2 (mem_restrictSet.mpr h)⟩
      have hq : _ ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp hstep.2.1).2 (mem_restrictSet.mpr h)⟩
      exact (ih hstep.1 hp).tail ⟨hp, hq, hstep.2.2⟩
  have ha' : a.1 ∈ S \ Z := Finset.mem_sdiff.mpr
    ⟨mem_restrictSet.mp (Finset.mem_sdiff.mp ha).1,
     fun h => (Finset.mem_sdiff.mp ha).2 (mem_restrictSet.mpr h)⟩
  have hc' : c.1 ∈ S \ Z := Finset.mem_sdiff.mpr
    ⟨mem_restrictSet.mp (Finset.mem_sdiff.mp hc).1,
     fun h => (Finset.mem_sdiff.mp hc).2 (mem_restrictSet.mpr h)⟩
  have hb' : b.1 ∈ (Finset.univ \ Z) \ S := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
       fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2 (mem_restrictSet.mpr h)⟩,
     fun h => (Finset.mem_sdiff.mp hb).2 (mem_restrictSet.mpr h)⟩
  exact hnorm a.1 ha' b.1 hb' c.1 hc' ⟨hlift a b hab, hlift b c hbc⟩

private lemma isNormal_induce_aux {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (U : Finset V) :
    ∀ n : ℕ, ∀ T : ArbTree V, T.size ≤ n → T.IsNormal D →
      (ArbTree.induce U T).IsNormal (D.induce U) := by
  intro n
  induction n with
  | zero => intro T h; have := size_pos T; omega
  | succ n ih =>
    intro T hT hnorm
    cases T with
    | node b ch =>
      simp only [ArbTree.size] at hT
      have hlist : ∀ l : List (Finset V × ArbTree V), ArbTree.sizeList l ≤ n →
          ArbTree.IsNormalList D l →
          ArbTree.IsNormalList (D.induce U) (ArbTree.induceList U l) := by
        intro l
        induction l with
        | nil => intro _ _; trivial
        | cons hd rest ihL =>
          intro hl hn
          rcases hd with ⟨g, c⟩
          simp only [ArbTree.sizeList] at hl
          rcases hn with ⟨hzn, hcN, hrestN⟩
          refine ⟨?_, ih c (by omega) hcN, ihL (by omega) hrestN⟩
          rw [verts_induce_aux U c.size c le_rfl]
          exact isZNormal_induce hzn
      exact hlist ch (by omega) hnorm

private lemma maxGamma_induce_aux {V : Type*} [DecidableEq V] (U : Finset V) :
    ∀ n : ℕ, ∀ T : ArbTree V, T.size ≤ n → ∀ inG : Finset V,
      (ArbTree.induce U T).maxGamma (restrictSet U inG) ≤ T.maxGamma inG := by
  intro n
  induction n with
  | zero => intro T h; have := size_pos T; omega
  | succ n ih =>
    intro T hT inG
    cases T with
    | node b ch =>
      simp only [ArbTree.size] at hT
      have hlist : ∀ l : List (Finset V × ArbTree V), ArbTree.sizeList l ≤ n →
          ArbTree.maxGammaList (ArbTree.induceList U l) ≤ ArbTree.maxGammaList l := by
        intro l
        induction l with
        | nil => intro _; simp [ArbTree.induceList, ArbTree.maxGammaList]
        | cons hd rest ihL =>
          intro hl
          rcases hd with ⟨g, c⟩
          simp only [ArbTree.sizeList] at hl
          simp only [ArbTree.induceList, ArbTree.maxGammaList]
          exact max_le_max (ih c (by omega) g) (ihL (by omega))
      simp only [ArbTree.induce, ArbTree.maxGamma, outGuards_induceList, ← restrictSet_union]
      exact max_le_max (card_restrictSet_le U _) (hlist ch (by omega))

private lemma dtwLe_induce {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {w : ℕ} (U : Finset V) (h : D.dtwLe w) : (D.induce U).dtwLe w := by
  obtain ⟨T, ⟨hverts, hpart, hnorm⟩, hmax⟩ := h
  refine ⟨ArbTree.induce U T, ⟨?_, isPartition_induce_aux U T.size T le_rfl hpart,
    isNormal_induce_aux U T.size T le_rfl hnorm⟩, ?_⟩
  · rw [verts_induce_aux U T.size T le_rfl, hverts, restrictSet_univ]
  · have h1 := maxGamma_induce_aux U T.size T le_rfl ∅
    rw [restrictSet_empty] at h1
    exact h1.trans hmax

end ArbTreeHelpers

/-! ### Section 6: Directed Havens, Directed Brambles, Weak & Strong JRST Duality -/

/-- A directed haven of order `k` in `D` assigns to each separator `Z` of size `< k` an SCC
`h Z` of `D \ Z` monotonically (`Z₁ ⊆ Z₂ ⇒ h Z₂ ⊆ h Z₁`). -/
def Digraph.IsDirectedHaven {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) (h : ∀ Z : Finset V, Z.card < k → Finset V) : Prop :=
  (∀ (Z : Finset V) (hZ : Z.card < k), D.IsSCC (Finset.univ \ Z) (h Z hZ)) ∧
  (∀ (Z₁ Z₂ : Finset V) (h₁ : Z₁.card < k) (h₂ : Z₂.card < k),
    Z₁ ⊆ Z₂ → h Z₂ h₂ ⊆ h Z₁ h₁)

/-- `D` admits a directed haven of order `k`. -/
def Digraph.HasDirectedHaven {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) : Prop :=
  ∃ h : ∀ Z : Finset V, Z.card < k → Finset V, D.IsDirectedHaven k h

/-- **Weak Haven–Treewidth Duality (Exact Sharp Constant `1`):**
if `dtw(D) ≤ w`, then `D` admits no directed haven of order `w + 2`
(`havenOrder(D) ≤ dtw(D) + 1`). -/
theorem haven_le_dtw_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {w : ℕ} (hdtw : D.dtwLe w) : ¬ D.HasDirectedHaven (w + 2) := by
  obtain ⟨T, ⟨hverts, _, hnorm⟩, hmax⟩ := hdtw
  rintro ⟨h, hScc, hMono⟩
  have hStep : ∀ n : ℕ, ∀ (t : ArbTree V) (inG : Finset V),
      t.size ≤ n → t.IsNormal D → t.maxGamma inG ≤ w + 1 →
      (∀ (hG : inG.card < w + 2), h inG hG ⊆ t.verts) → False := by
    intro n
    induction n with
    | zero => intro t _ hsz; have := size_pos t; omega
    | succ n ih =>
      intro t inG hsz htNorm htMax hsub
      cases t with
      | node b ch =>
        let Z : Finset V := inG ∪ b ∪ ArbTree.outGuards ch
        have hZle : Z.card ≤ w + 1 := (maxGamma_node_le_iff.mp htMax).1
        have hZlt : Z.card < w + 2 := by omega
        have hinGsub : inG ⊆ Z := Finset.subset_union_left.trans Finset.subset_union_left
        have hinGlt : inG.card < w + 2 := lt_of_le_of_lt (Finset.card_le_card hinGsub) hZlt
        obtain ⟨u, hu, heqZ⟩ := hScc Z hZlt
        have hxmem : u ∈ h Z hZlt := heqZ ▸ sccOf_self hu
        have hxVerts : u ∈ b ∪ ArbTree.vertsList ch :=
          hsub hinGlt (hMono inG Z hinGlt hZlt hinGsub hxmem)
        have hxNotB : u ∉ b := by
          intro hbu
          have huZ : u ∈ Z := Finset.mem_union_left _ (Finset.mem_union_right _ hbu)
          exact (Finset.mem_sdiff.mp hu).2 huZ
        have hxList : u ∈ ArbTree.vertsList ch :=
          (Finset.mem_union.mp hxVerts).resolve_left hxNotB
        obtain ⟨⟨g, c⟩, hmem, hxc⟩ := mem_vertsList.mp hxList
        have hgsub : g ⊆ Z := (subset_outGuards hmem).trans Finset.subset_union_right
        have hglt : g.card < w + 2 := lt_of_le_of_lt (Finset.card_le_card hgsub) hZlt
        have hNormC := (isNormalList_iff.mp htNorm) (g, c) hmem
        have hMaxC := (maxGamma_node_le_iff.mp htMax).2 (g, c) hmem
        have hSubC : ∀ (hG : g.card < w + 2), h g hG ⊆ c.verts := by
          intro hG
          have hSccG := hScc g hG
          obtain ⟨v₀, hv₀, heqG⟩ := hSccG
          have hSCG : D.IsStronglyConnectedOn (h g hG) := heqG ▸ sccOf_isStronglyConnectedOn hv₀
          have hDisjG : Disjoint (h g hG) g := by
            rw [heqG]
            exact Finset.disjoint_left.mpr (fun x hx =>
              (Finset.mem_sdiff.mp (sccOf_subset hx)).2)
          have huG : u ∈ h g hG := hMono g Z hG hZlt hgsub hxmem
          exact isZNormal_stronglyConnectedOn_subset hNormC.1 hSCG hDisjG
            ⟨u, Finset.mem_inter.mpr ⟨huG, hxc⟩⟩
        exact ih c g (by
          have hlt : c.size < (ArbTree.node b ch).size := size_lt_of_mem (b := b) hmem
          omega) hNormC.2 hMaxC hSubC
  exact hStep T.size T ∅ le_rfl hnorm hmax (fun _ => hverts ▸ Finset.subset_univ _)

/-- info: 'DirectedModularAndHavens.haven_le_dtw_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms haven_le_dtw_add_one

private lemma no_haven_majority_separator {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {k : ℕ} (hno : ¬ D.HasDirectedHaven k) (Z : Finset V) :
    ∃ S : Finset V, S.card < k ∧ ∀ K : Finset V, D.IsSCC (Finset.univ \ S) K →
      2 * (K ∩ Z).card ≤ Z.card := by
  classical
  by_contra hcontra
  push Not at hcontra
  have hpick : ∀ (S : Finset V), S.card < k →
      ∃ K : Finset V, D.IsSCC (Finset.univ \ S) K ∧ Z.card < 2 * (K ∩ Z).card := hcontra
  let h : ∀ (S : Finset V), S.card < k → Finset V := fun S hS => Classical.choose (hpick S hS)
  have hspec : ∀ (S : Finset V) (hS : S.card < k),
      D.IsSCC (Finset.univ \ S) (h S hS) ∧ Z.card < 2 * (h S hS ∩ Z).card :=
    fun S hS => Classical.choose_spec (hpick S hS)
  apply hno
  refine ⟨h, fun S hS => (hspec S hS).1, ?_⟩
  intro S₁ S₂ h₁ h₂ hsub
  have hinter : ((h S₂ h₂ ∩ Z) ∩ (h S₁ h₁ ∩ Z)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (h S₂ h₂ ∩ Z) (h S₁ h₁ ∩ Z) := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hunion : (h S₂ h₂ ∩ Z) ∪ (h S₁ h₁ ∩ Z) ⊆ Z :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hle := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj] at hle
    have hgt1 := (hspec S₁ h₁).2
    have hgt2 := (hspec S₂ h₂).2
    omega
  obtain ⟨w, hw⟩ := hinter
  rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter] at hw
  obtain ⟨u₂, hu₂, heq₂⟩ := (hspec S₂ h₂).1
  have hSC₂ : D.IsStronglyConnectedOn (h S₂ h₂) := heq₂ ▸ sccOf_isStronglyConnectedOn hu₂
  have hsub₂ : h S₂ h₂ ⊆ Finset.univ \ S₁ := by
    rw [heq₂]
    exact sccOf_subset.trans (Finset.sdiff_subset_sdiff Subset.rfl hsub)
  exact scc_subset_of_stronglyConnectedOn hSC₂ hsub₂ (hspec S₁ h₁).1
    ⟨w, Finset.mem_inter.mpr ⟨hw.1.1, hw.2.1⟩⟩

private lemma build_children_from_sccs {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : Finset V} {m : ℕ} :
    ∀ Cs : List (Finset V), Cs.Pairwise Disjoint →
      (∀ C ∈ Cs, ∃ g : Finset V, ∃ T : ArbTree V,
        T.IsDirTreeDecomp D C ∧ D.IsZNormal C g ∧ T.maxGamma g ≤ m ∧ g ⊆ G) →
      ∃ ch : List (Finset V × ArbTree V),
        ArbTree.vertsList ch = Cs.foldr (· ∪ ·) ∅ ∧
        ArbTree.IsPartitionList ch ∧
        ArbTree.IsNormalList D ch ∧
        ArbTree.outGuards ch ⊆ G ∧
        ArbTree.maxGammaList ch ≤ m := by
  intro Cs
  induction Cs with
  | nil =>
    intro _ _
    exact ⟨[], rfl, trivial, trivial, Finset.empty_subset _, by simp [ArbTree.maxGammaList]⟩
  | cons C rest ih =>
    intro hpw hbuild
    rcases List.pairwise_cons.mp hpw with ⟨hCdisj, hrestPW⟩
    obtain ⟨g, T, ⟨hTv, hTp, hTn⟩, hzn, hTmax, hgG⟩ := hbuild C (List.mem_cons_self ..)
    obtain ⟨chRest, hvRest, hpRest, hnRest, hgRest, hmRest⟩ :=
      ih hrestPW (fun C' hC' => hbuild C' (List.mem_cons_of_mem C hC'))
    refine ⟨(g, T) :: chRest, ?_, ?_, ?_, ?_, ?_⟩
    · simp [ArbTree.vertsList, hTv, hvRest]
    · refine ⟨?_, hTp, hpRest⟩
      rw [hTv, hvRest]
      refine Finset.disjoint_right.mpr (fun x hx => ?_)
      have hfold : ∀ l : List (Finset V), x ∈ l.foldr (· ∪ ·) ∅ → ∃ B ∈ l, x ∈ B := by
        intro l
        induction l with
        | nil => simp
        | cons B bs ihB =>
          intro hmem
          rcases Finset.mem_union.mp hmem with hB | hbs
          · exact ⟨B, List.mem_cons_self .., hB⟩
          · obtain ⟨B', hB', hxB'⟩ := ihB hbs
            exact ⟨B', List.mem_cons_of_mem B hB', hxB'⟩
      obtain ⟨B, hB, hxB⟩ := hfold rest hx
      exact Finset.disjoint_right.mp (hCdisj B hB) hxB
    · exact ⟨hTv.symm ▸ hzn, hTn, hnRest⟩
    · exact Finset.union_subset hgG hgRest
    · simp only [ArbTree.maxGammaList]
      exact max_le hTmax hmRest

/-- **Strong Haven–Treewidth Duality (JRST 2001 Theorem 3.3, Exact Bound `3k - 2`):**
for every `k ≥ 1`, if `D` has no directed haven of order `k`, then `dtw(D) ≤ 3k - 2`. -/
theorem no_haven_implies_dtw_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {k : ℕ} (hk : 1 ≤ k) (hno : ¬ D.HasDirectedHaven k) :
    D.dtwLe (3 * k - 2) := by
  classical
  have hMain : ∀ n : ℕ, ∀ W Z : Finset V, W.card = n →
      Disjoint W Z → Z.card ≤ 2 * k - 1 → D.IsZNormal W Z →
      ∃ T : ArbTree V, T.IsDirTreeDecomp D W ∧ T.maxGamma Z ≤ 3 * k - 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W Z hWcard hdisj hZcard hWnorm
      by_cases hle : W.card ≤ k
      · refine ⟨ArbTree.node W [], ⟨by simp [ArbTree.verts, ArbTree.vertsList],
          ⟨by simp [ArbTree.vertsList], trivial⟩, trivial⟩, ?_⟩
        simp only [ArbTree.maxGamma, ArbTree.outGuards, ArbTree.maxGammaList, Finset.union_empty,
          Nat.max_zero]
        calc (Z ∪ W).card ≤ Z.card + W.card := Finset.card_union_le Z W
          _ ≤ 3 * k - 1 := by omega
      · obtain ⟨S, hSlt, hSmaj⟩ := no_haven_majority_separator hno Z
        have hXS : ∃ X S' : Finset V, X ⊆ W ∧ X.Nonempty ∧ X ⊆ S' ∧ S ⊆ S' ∧
            W \ X = W \ S' ∧ S'.card ≤ k := by
          by_cases hSW : (S ∩ W).Nonempty
          · refine ⟨S ∩ W, S, Finset.inter_subset_right, hSW, Finset.inter_subset_left,
              Subset.rfl, ?_, by omega⟩
            ext v; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
          · obtain ⟨x, hxW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
            refine ⟨{x}, insert x S, Finset.singleton_subset_iff.mpr hxW,
              Finset.singleton_nonempty x,
              Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x S),
              Finset.subset_insert x S, ?_, ?_⟩
            · ext v
              simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
              constructor
              · rintro ⟨hvW, hvx⟩
                refine ⟨hvW, ?_⟩
                rintro (rfl | hvS)
                · exact hvx rfl
                · exact hSW ⟨v, Finset.mem_inter.mpr ⟨hvS, hvW⟩⟩
              · rintro ⟨hvW, hvNot⟩
                exact ⟨hvW, fun h => hvNot (Or.inl h)⟩
            · have := Finset.card_insert_le x S; omega
        obtain ⟨X, S', hXW, hXne, hXS', hSS', hWdiff, hS'card⟩ := hXS
        let U : Finset V := W \ X
        let sccSet : Finset (Finset V) := U.image (D.sccOf U)
        let Cs : List (Finset V) := sccSet.toList
        have hCsMem : ∀ C ∈ Cs, D.IsSCC U C := by
          intro C hC
          have hmem : C ∈ sccSet := Finset.mem_toList.mp hC
          obtain ⟨u, huU, rfl⟩ := Finset.mem_image.mp hmem
          exact ⟨u, huU, rfl⟩
        have hCsPW : Cs.Pairwise Disjoint := by
          refine (Finset.nodup_toList sccSet).imp_of_mem ?_
          intro C₁ C₂ h₁ h₂ hne
          exact (scc_disjoint_or_eq (hCsMem C₁ h₁) (hCsMem C₂ h₂)).resolve_right hne
        have hCsFold : Cs.foldr (· ∪ ·) ∅ = U := by
          ext v
          have hfold : ∀ l : List (Finset V), v ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ l, v ∈ B := by
            intro l
            induction l with
            | nil => simp
            | cons B bs ihB => simp [ihB]
          rw [hfold]
          constructor
          · rintro ⟨B, hB, hvB⟩
            obtain ⟨u, _, rfl⟩ := hCsMem B hB
            exact sccOf_subset hvB
          · intro hvU
            exact ⟨D.sccOf U v, Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hvU),
              sccOf_self hvU⟩
        have hBuild : ∀ C ∈ Cs, ∃ g : Finset V, ∃ T : ArbTree V,
            T.IsDirTreeDecomp D C ∧ D.IsZNormal C g ∧ T.maxGamma g ≤ 3 * k - 1 ∧
            g ⊆ Z ∪ S' := by
          intro C hC
          have hCscc := hCsMem C hC
          obtain ⟨u₀, hu₀U, rfl⟩ := hCscc
          have hCsubU : D.sccOf U u₀ ⊆ U := sccOf_subset
          have hUsubS : U ⊆ Finset.univ \ S := by
            intro x hx
            dsimp only [U] at hx
            rw [hWdiff] at hx
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxS =>
              (Finset.mem_sdiff.mp hx).2 (hSS' hxS)⟩
          obtain ⟨K, hKscc, hCK⟩ := isSCC_subset_of_subset hUsubS ⟨u₀, hu₀U, rfl⟩
          let Zc : Finset V := (K ∩ Z) ∪ S'
          have hDisjC : Disjoint (D.sccOf U u₀) Zc := by
            refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
            · exact Finset.disjoint_left.mpr (fun x hx hxKZ =>
                Finset.disjoint_left.mp hdisj
                  ((Finset.mem_sdiff.mp (hCsubU hx)).1) (Finset.mem_inter.mp hxKZ).2)
            · exact Finset.disjoint_left.mpr (fun x hx hxS' => by
                have hxU := hCsubU hx
                dsimp only [U] at hxU
                rw [hWdiff] at hxU
                exact (Finset.mem_sdiff.mp hxU).2 hxS')
          have hZccard : Zc.card ≤ 2 * k - 1 := by
            have hmaj := hSmaj K hKscc
            calc Zc.card ≤ (K ∩ Z).card + S'.card := Finset.card_union_le _ _
              _ ≤ 2 * k - 1 := by omega
          have hCnorm : D.IsZNormal (D.sccOf U u₀) Zc := by
            intro a ha b hb c hc ⟨hab, hbc⟩
            have hSsubZc : S ⊆ Zc := hSS'.trans Finset.subset_union_right
            have hsubS : Finset.univ \ Zc ⊆ Finset.univ \ S :=
              Finset.sdiff_subset_sdiff Subset.rfl hSsubZc
            obtain ⟨uK, huK, hKeq⟩ := hKscc
            have haK : a ∈ K := hCK (Finset.mem_sdiff.mp ha).1
            have hcK : c ∈ K := hCK (Finset.mem_sdiff.mp hc).1
            have hKsc : D.IsStronglyConnectedOn K := hKeq ▸ sccOf_isStronglyConnectedOn huK
            have hcaS : D.ReachesIn (Finset.univ \ S) c a :=
              reachesIn_mono (hKeq ▸ sccOf_subset) (hKsc.2 c hcK a haK)
            have hInK : ∀ y : V, D.ReachesIn (Finset.univ \ Zc) a y →
                D.ReachesIn (Finset.univ \ Zc) y c → y ∈ K := by
              intro y hay hyc
              have h1 := reachesIn_mono hsubS hay
              have h2 := reachesIn_mono hsubS hyc
              have hya : D.ReachesIn (Finset.univ \ S) y a := reachesIn_trans h2 hcaS
              have hKeq' : K = D.sccOf (Finset.univ \ S) a :=
                hKeq.trans (sccOf_eq_of_mem (hKeq ▸ haK)).symm
              rw [hKeq']
              exact mem_sccOf.mpr ⟨h1.2.1, h1, hya⟩
            have hInZ : ∀ y : V, D.ReachesIn (Finset.univ \ Zc) a y →
                D.ReachesIn (Finset.univ \ Zc) y c → y ∈ Finset.univ \ Z := by
              intro y hay hyc
              have hyK := hInK y hay hyc
              have hyNotZc := (Finset.mem_sdiff.mp hay.2.1).2
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyZ =>
                hyNotZc (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyK, hyZ⟩))⟩
            have habZ : D.ReachesIn (Finset.univ \ Z) a b :=
              reachesIn_subset_of_endpoints hab (fun y hay hyb =>
                hInZ y hay (reachesIn_trans hyb hbc))
            have hbcZ : D.ReachesIn (Finset.univ \ Z) b c :=
              reachesIn_subset_of_endpoints hbc (fun y hby hyc =>
                hInZ y (reachesIn_trans hab hby) hyc)
            have haWZ : a ∈ W \ Z := Finset.mem_sdiff.mpr
              ⟨(Finset.mem_sdiff.mp (hCsubU (Finset.mem_sdiff.mp ha).1)).1,
               fun h => Finset.disjoint_left.mp hdisj
                 (Finset.mem_sdiff.mp (hCsubU (Finset.mem_sdiff.mp ha).1)).1 h⟩
            have hcWZ : c ∈ W \ Z := Finset.mem_sdiff.mpr
              ⟨(Finset.mem_sdiff.mp (hCsubU (Finset.mem_sdiff.mp hc).1)).1,
               fun h => Finset.disjoint_left.mp hdisj
                 (Finset.mem_sdiff.mp (hCsubU (Finset.mem_sdiff.mp hc).1)).1 h⟩
            have hInU : ∀ y : V, D.ReachesIn (Finset.univ \ Zc) a y →
                D.ReachesIn (Finset.univ \ Zc) y c → y ∈ U := by
              intro y hay hyc
              have hyZ := hInZ y hay hyc
              have hayZ : D.ReachesIn (Finset.univ \ Z) a y :=
                reachesIn_subset_of_endpoints hay (fun z haz hzy =>
                  hInZ z haz (reachesIn_trans hzy hyc))
              have hycZ : D.ReachesIn (Finset.univ \ Z) y c :=
                reachesIn_subset_of_endpoints hyc (fun z hyz hzc =>
                  hInZ z (reachesIn_trans hay hyz) hzc)
              have hyW : y ∈ W := by
                by_contra hyNotW
                exact hWnorm a haWZ y (Finset.mem_sdiff.mpr ⟨hyZ, hyNotW⟩) c hcWZ ⟨hayZ, hycZ⟩
              have hyNotS' : y ∉ S' := fun h =>
                (Finset.mem_sdiff.mp hay.2.1).2 (Finset.mem_union_right _ h)
              dsimp only [U]
              rw [hWdiff]
              exact Finset.mem_sdiff.mpr ⟨hyW, hyNotS'⟩
            have habU : D.ReachesIn U a b :=
              reachesIn_subset_of_endpoints hab (fun y hay hyb =>
                hInU y hay (reachesIn_trans hyb hbc))
            have hbcU : D.ReachesIn U b c :=
              reachesIn_subset_of_endpoints hbc (fun y hby hyc =>
                hInU y (reachesIn_trans hab hby) hyc)
            have hCsc := sccOf_isStronglyConnectedOn (D := D) hu₀U
            have hcaU : D.ReachesIn U c a :=
              reachesIn_mono hCsubU
                (hCsc.2 c (Finset.mem_sdiff.mp hc).1 a (Finset.mem_sdiff.mp ha).1)
            have hbaU : D.ReachesIn U b a := reachesIn_trans hbcU hcaU
            have hbInC : b ∈ D.sccOf U u₀ := by
              rw [← sccOf_eq_of_mem (Finset.mem_sdiff.mp ha).1]
              exact mem_sccOf.mpr ⟨habU.2.1, habU, hbaU⟩
            exact (Finset.mem_sdiff.mp hb).2 hbInC
          have hClt : (D.sccOf U u₀).card < n := by
            have hUcard : U.card < W.card := by
              have := Finset.card_sdiff_of_subset hXW
              have hXpos : 0 < X.card := Finset.card_pos.mpr hXne
              have := Finset.card_le_card hXW
              dsimp only [U]
              omega
            have := Finset.card_le_card hCsubU
            omega
          obtain ⟨T, hTd, hTmax⟩ := ih (D.sccOf U u₀).card hClt (D.sccOf U u₀) Zc rfl
            hDisjC hZccard hCnorm
          refine ⟨Zc, T, hTd, hCnorm, hTmax,
            Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
              Finset.subset_union_right⟩
        obtain ⟨ch, hvCh, hpCh, hnCh, hgCh, hmCh⟩ := build_children_from_sccs Cs hCsPW hBuild
        refine ⟨ArbTree.node X ch, ⟨?_, ⟨?_, hpCh⟩, hnCh⟩, ?_⟩
        · simp only [ArbTree.verts, hvCh, hCsFold, U]
          exact Finset.union_sdiff_of_subset hXW
        · rw [hvCh, hCsFold]
          exact Finset.disjoint_sdiff
        · rw [maxGamma_node_le_iff]
          refine ⟨?_, maxGammaList_le_iff.mp hmCh⟩
          have hsub : Z ∪ X ∪ ArbTree.outGuards ch ⊆ Z ∪ S' :=
            Finset.union_subset
              (Finset.union_subset Finset.subset_union_left (hXS'.trans Finset.subset_union_right))
              hgCh
          calc (Z ∪ X ∪ ArbTree.outGuards ch).card ≤ (Z ∪ S').card := Finset.card_le_card hsub
            _ ≤ Z.card + S'.card := Finset.card_union_le Z S'
            _ ≤ 3 * k - 1 := by omega
  have hnormU : D.IsZNormal Finset.univ ∅ := by
    intro _ _ b hb
    simp at hb
  obtain ⟨T, hTd, hTmax⟩ :=
    hMain (Fintype.card V) Finset.univ ∅ Finset.card_univ (Finset.disjoint_empty_right Finset.univ)
      (by simp) hnormU
  refine ⟨T, hTd, ?_⟩
  omega

/-- info: 'DirectedModularAndHavens.no_haven_implies_dtw_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_haven_implies_dtw_le

/-- **Exact Zero-Width Characterization:**
`dtw(D) = 0 ↔ D` is acyclic `↔ D` has no directed haven of order `2`. -/
theorem dtw_zero_iff_acyclic_and_haven_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) :
    (D.dtwLe 0 ↔ D.IsAcyclic) ∧ (D.dtwLe 0 ↔ ¬ D.HasDirectedHaven 2) := by
  have hAcycToDtw : D.IsAcyclic → D.dtwLe 0 := by
    intro hacyc
    have hBuild : ∀ n : ℕ, ∀ W : Finset V, W.card = n → D.IsOutClosed W →
        ∃ T : ArbTree V, T.IsDirTreeDecomp D W ∧ T.maxGamma ∅ ≤ 1 := by
      intro n
      induction n with
      | zero =>
        intro W hW _
        have hWe : W = ∅ := Finset.card_eq_zero.mp hW
        subst hWe
        exact ⟨ArbTree.node ∅ [], ⟨by simp [ArbTree.verts, ArbTree.vertsList],
          ⟨by simp [ArbTree.vertsList], trivial⟩, trivial⟩,
          by simp [ArbTree.maxGamma, ArbTree.outGuards, ArbTree.maxGammaList]⟩
      | succ n ih =>
        intro W hW hout
        have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, hvW, hvSrc⟩ := exists_source_in_acyclic
          (isAcyclicOn_mono (Finset.subset_univ W) hacyc) hWne
        let W' : Finset V := W.erase v
        have hW'card : W'.card = n := by rw [Finset.card_erase_of_mem hvW, hW]; simp
        have hW'out : D.IsOutClosed W' := by
          intro x hx y hxy
          have hxW := Finset.mem_of_mem_erase hx
          have hyW := hout x hxW y hxy
          refine Finset.mem_erase.mpr ⟨?_, hyW⟩
          rintro rfl
          exact hvSrc x hxW hxy
        obtain ⟨T', ⟨hT'v, hT'p, hT'n⟩, hT'max⟩ := ih W' hW'card hW'out
        have hW'norm : D.IsZNormal W' ∅ := isZNormal_of_outClosed_in (fun x hx y _ hxy =>
          hW'out x (Finset.mem_sdiff.mp hx).1 y hxy)
        refine ⟨ArbTree.node {v} [(∅, T')], ⟨?_, ?_, ?_⟩, ?_⟩
        · simp only [ArbTree.verts, ArbTree.vertsList, hT'v, Finset.union_empty, W']
          exact Finset.insert_erase hvW
        · refine ⟨?_, ?_, hT'p, trivial⟩
          · simp only [ArbTree.vertsList, hT'v, Finset.union_empty, W']
            exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v W)
          · simp [ArbTree.vertsList]
        · exact ⟨hT'v.symm ▸ hW'norm, hT'n, trivial⟩
        · simp [ArbTree.maxGamma, ArbTree.outGuards, ArbTree.maxGammaList, hT'max]
    exact hBuild (Fintype.card V) Finset.univ Finset.card_univ (fun _ _ _ _ => Finset.mem_univ _)
  have hDtwToNoHaven : D.dtwLe 0 → ¬ D.HasDirectedHaven 2 := haven_le_dtw_add_one
  have hNoHavenToAcyc : ¬ D.HasDirectedHaven 2 → D.IsAcyclic := by
    intro hno
    by_contra hnot
    obtain ⟨L, hL, _⟩ := hasDirCycleOn_iff_not_isAcyclicOn.mpr hnot
    have hKsc := isSimpleCycle_toFinset_stronglyConnectedOn hL
    have hKge2 : 2 ≤ L.toFinset.card := by
      rw [List.toFinset_card_of_nodup hL.2.1]; exact hL.1
    obtain ⟨u₀, hu₀⟩ := hKsc.1
    let C₀ : Finset V := D.sccOf Finset.univ u₀
    have hLC₀ : L.toFinset ⊆ C₀ :=
      scc_subset_of_stronglyConnectedOn hKsc (Finset.subset_univ _)
        ⟨u₀, Finset.mem_univ u₀, rfl⟩
        ⟨u₀, Finset.mem_inter.mpr ⟨hu₀, sccOf_self (Finset.mem_univ u₀)⟩⟩
    have hC₀ge2 : 2 ≤ C₀.card := hKge2.trans (Finset.card_le_card hLC₀)
    have hpick : ∀ (Z : Finset V), Z.card < 2 → ∃ w ∈ C₀, w ∉ Z := by
      intro Z hZ
      have hne : (C₀ \ Z).Nonempty := Finset.card_pos.mp (by
        have h1 : C₀.card - Z.card ≤ (C₀ \ Z).card := Finset.le_card_sdiff Z C₀
        omega)
      obtain ⟨w, hw⟩ := hne
      exact ⟨w, (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩
    let h : ∀ Z : Finset V, Z.card < 2 → Finset V := fun Z hZ =>
      if Z = ∅ then C₀ else D.sccOf (Finset.univ \ Z) (Classical.choose (hpick Z hZ))
    apply hno
    refine ⟨h, ?_, ?_⟩
    · intro Z hZ
      by_cases hZe : Z = ∅
      · simp only [h, hZe, ite_true, Finset.sdiff_empty]
        exact ⟨u₀, Finset.mem_univ u₀, rfl⟩
      · simp only [h, hZe, ite_false]
        have hspec := Classical.choose_spec (hpick Z hZ)
        exact ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hspec.2⟩, rfl⟩
    · intro Z₁ Z₂ h₁ h₂ hsub
      by_cases hEq : Z₁ = Z₂
      · subst hEq; exact Subset.rfl
      · have hZ₁e : Z₁ = ∅ := by
          have hlt : Z₁.card < Z₂.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hEq⟩)
          exact Finset.card_eq_zero.mp (by omega)
        have hZ₂ne : Z₂ ≠ ∅ := fun h0 => hEq (hZ₁e.trans h0.symm)
        simp only [h, hZ₁e, hZ₂ne, ite_true, ite_false]
        have hspec := Classical.choose_spec (hpick Z₂ h₂)
        have hSC := sccOf_isStronglyConnectedOn (D := D)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hspec.2⟩ :
            Classical.choose (hpick Z₂ h₂) ∈ Finset.univ \ Z₂)
        exact scc_subset_of_stronglyConnectedOn hSC (Finset.subset_univ _)
          ⟨u₀, Finset.mem_univ u₀, rfl⟩
          ⟨_, Finset.mem_inter.mpr
            ⟨sccOf_self (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hspec.2⟩), hspec.1⟩⟩
  exact ⟨⟨fun h => hNoHavenToAcyc (hDtwToNoHaven h), hAcycToDtw⟩,
    ⟨hDtwToNoHaven, fun h => hAcycToDtw (hNoHavenToAcyc h)⟩⟩

/--
info: 'DirectedModularAndHavens.dtw_zero_iff_acyclic_and_haven_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dtw_zero_iff_acyclic_and_haven_le_one

/-! #### Directed Brambles, Intercyclic Cycle-Bramble Theorem, and Sharp `C_3` Separation -/

/-- A directed bramble is a nonempty family of strongly connected subsets such that the union
of any two members is strongly connected. -/
def Digraph.IsDirBramble {V : Type*} [DecidableEq V]
    (D : Digraph V) (B : Finset (Finset V)) : Prop :=
  B.Nonempty ∧ (∀ X ∈ B, D.IsStronglyConnectedOn X) ∧
    (∀ X ∈ B, ∀ Y ∈ B, D.IsStronglyConnectedOn (X ∪ Y))

/-- `Z` is a hitting set (cover) of a bramble `B`. -/
def IsBrambleHittingSet {V : Type*} [DecidableEq V]
    (B : Finset (Finset V)) (Z : Finset V) : Prop :=
  ∀ X ∈ B, (X ∩ Z).Nonempty

/-- `D` admits a directed bramble of order (minimum hitting-set size) at least `k`. -/
def Digraph.HasDirectedBramble {V : Type*} [DecidableEq V] (D : Digraph V) (k : ℕ) : Prop :=
  ∃ B : Finset (Finset V), D.IsDirBramble B ∧
    ∀ Z : Finset V, IsBrambleHittingSet B Z → k ≤ Z.card

/-- **Directed Bramble–Haven Duality (Exact Constant `1`):**
every directed bramble of order `≥ k` induces a directed haven of order `k`
(`brambleOrder(D) ≤ havenOrder(D) ≤ dtw(D) + 1`). -/
theorem bramble_implies_haven {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {k : ℕ} (hB : D.HasDirectedBramble k) : D.HasDirectedHaven k := by
  classical
  obtain ⟨B, ⟨_, hSC, hTouch⟩, hOrd⟩ := hB
  have hAvoid : ∀ (Z : Finset V), Z.card < k → ∃ X ∈ B, Disjoint X Z := by
    intro Z hZ
    by_contra hhit
    push Not at hhit
    have hZhit : IsBrambleHittingSet B Z := fun X hX =>
      Finset.not_disjoint_iff_nonempty_inter.mp (hhit X hX)
    exact absurd (hOrd Z hZhit) (not_le_of_gt hZ)
  let pickB : ∀ Z : Finset V, Z.card < k → Finset V := fun Z hZ => Classical.choose (hAvoid Z hZ)
  have hpickB : ∀ Z hZ, pickB Z hZ ∈ B ∧ Disjoint (pickB Z hZ) Z :=
    fun Z hZ => Classical.choose_spec (hAvoid Z hZ)
  let pickV : ∀ Z : Finset V, Z.card < k → V :=
    fun Z hZ => Classical.choose (hSC (pickB Z hZ) (hpickB Z hZ).1).1
  have hpickV : ∀ Z hZ, pickV Z hZ ∈ pickB Z hZ :=
    fun Z hZ => Classical.choose_spec (hSC (pickB Z hZ) (hpickB Z hZ).1).1
  let h : ∀ Z : Finset V, Z.card < k → Finset V :=
    fun Z hZ => D.sccOf (Finset.univ \ Z) (pickV Z hZ)
  have hContains : ∀ (Z : Finset V) (hZ : Z.card < k) (X : Finset V),
      X ∈ B → Disjoint X Z → X ⊆ h Z hZ := by
    intro Z hZ X hXB hXdisj
    have hUnionSC := hTouch X hXB (pickB Z hZ) (hpickB Z hZ).1
    have hUnionSub : X ∪ pickB Z hZ ⊆ Finset.univ \ Z := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      rcases Finset.mem_union.mp hx with hxX | hxP
      · exact Finset.disjoint_left.mp hXdisj hxX
      · exact Finset.disjoint_left.mp (hpickB Z hZ).2 hxP
    have hvMem : pickV Z hZ ∈ Finset.univ \ Z :=
      hUnionSub (Finset.mem_union_right X (hpickV Z hZ))
    have hUsub := scc_subset_of_stronglyConnectedOn hUnionSC hUnionSub
      ⟨pickV Z hZ, hvMem, rfl⟩
      ⟨pickV Z hZ, Finset.mem_inter.mpr
        ⟨Finset.mem_union_right X (hpickV Z hZ), sccOf_self hvMem⟩⟩
    exact Finset.subset_union_left.trans hUsub
  refine ⟨h, ?_, ?_⟩
  · intro Z hZ
    have hvMem : pickV Z hZ ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, Finset.disjoint_left.mp (hpickB Z hZ).2 (hpickV Z hZ)⟩
    exact ⟨pickV Z hZ, hvMem, rfl⟩
  · intro Z₁ Z₂ h₁ h₂ hsub
    have hX := pickB Z₂ h₂
    have hXdisj₁ : Disjoint (pickB Z₂ h₂) Z₁ :=
      Finset.disjoint_of_subset_right hsub (hpickB Z₂ h₂).2
    have hXsub₁ : pickB Z₂ h₂ ⊆ h Z₁ h₁ := hContains Z₁ h₁ _ (hpickB Z₂ h₂).1 hXdisj₁
    have hvMem₂ : pickV Z₂ h₂ ∈ Finset.univ \ Z₂ := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, Finset.disjoint_left.mp (hpickB Z₂ h₂).2 (hpickV Z₂ h₂)⟩
    have hvMem₁ : pickV Z₁ h₁ ∈ Finset.univ \ Z₁ := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, Finset.disjoint_left.mp (hpickB Z₁ h₁).2 (hpickV Z₁ h₁)⟩
    exact scc_subset_of_stronglyConnectedOn (sccOf_isStronglyConnectedOn hvMem₂)
      (sccOf_subset.trans (Finset.sdiff_subset_sdiff Subset.rfl hsub))
      ⟨pickV Z₁ h₁, hvMem₁, rfl⟩
      ⟨pickV Z₂ h₂, Finset.mem_inter.mpr ⟨sccOf_self hvMem₂, hXsub₁ (hpickV Z₂ h₂)⟩⟩

/-- info: 'DirectedModularAndHavens.bramble_implies_haven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bramble_implies_haven

private lemma stronglyConnectedOn_union_of_inter {V : Type*} [DecidableEq V]
    {D : Digraph V} {X Y : Finset V}
    (hX : D.IsStronglyConnectedOn X) (hY : D.IsStronglyConnectedOn Y)
    (hinter : (X ∩ Y).Nonempty) : D.IsStronglyConnectedOn (X ∪ Y) := by
  obtain ⟨w, hw⟩ := hinter
  rw [Finset.mem_inter] at hw
  refine ⟨hX.1.mono Finset.subset_union_left, ?_⟩
  intro u hu v hv
  have huw : D.ReachesIn (X ∪ Y) u w := by
    rcases Finset.mem_union.mp hu with h | h
    · exact reachesIn_mono Finset.subset_union_left (hX.2 u h w hw.1)
    · exact reachesIn_mono Finset.subset_union_right (hY.2 u h w hw.2)
  have hwv : D.ReachesIn (X ∪ Y) w v := by
    rcases Finset.mem_union.mp hv with h | h
    · exact reachesIn_mono Finset.subset_union_left (hX.2 w hw.1 v h)
    · exact reachesIn_mono Finset.subset_union_right (hY.2 w hw.2 v h)
  exact reachesIn_trans huw hwv

/-- **Intercyclic Cycle-Bramble Theorem:**
whenever `ν_cyc(D) = 1` (i.e. `D` has a directed cycle and no two vertex-disjoint directed cycles):
1. The family of cycle vertex sets forms a directed bramble of order `τ_fvs(D)`, so
   `τ_fvs(D) ≤ brambleOrder(D) ≤ havenOrder(D)`.
2. If in addition `τ_fvs(D) ≥ 2`, then `D` admits a directed haven of order `3`
   (hence `dtw(D) ≥ 2`).
-/
theorem intercyclic_cycle_bramble {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hhas : D.HasDirCycleOn Finset.univ) (hnu1 : ¬ D.HasKDisjointCycles 2) :
    (∀ k : ℕ, (∀ F : Finset V, D.IsFVS F → k ≤ F.card) →
      D.HasDirectedBramble k ∧ D.HasDirectedHaven k) ∧
    ((∀ F : Finset V, D.IsFVS F → 2 ≤ F.card) → D.HasDirectedHaven 3 ∧ ¬ D.dtwLe 1) := by
  classical
  have hinterCyc : ∀ L₁ L₂ : List V, D.IsSimpleCycle L₁ → D.IsSimpleCycle L₂ →
      ∃ w : V, w ∈ L₁ ∧ w ∈ L₂ := by
    intro L₁ L₂ h1 h2
    by_contra hno
    push Not at hno
    apply hnu1
    refine ⟨fun i => if i.1 = 0 then L₁ else L₂, ?_, ?_⟩
    · intro i; fin_cases i <;> simpa using ‹_›
    · intro i j hij v hv1 hv2
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact hno v hv1 hv2
      · exact hno v hv2 hv1
      · exact hij rfl
  constructor
  · intro k hk
    let B : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter
      (fun X => ∃ L : List V, D.IsSimpleCycle L ∧ L.toFinset = X)
    have hBbram : D.HasDirectedBramble k := by
      refine ⟨B, ⟨?_, ?_, ?_⟩, ?_⟩
      · obtain ⟨L, hL, _⟩ := hhas
        exact ⟨L.toFinset, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), L, hL, rfl⟩⟩
      · intro X hX
        obtain ⟨L, hL, rfl⟩ := (Finset.mem_filter.mp hX).2
        exact isSimpleCycle_toFinset_stronglyConnectedOn hL
      · intro X hX Y hY
        obtain ⟨L₁, hL₁, rfl⟩ := (Finset.mem_filter.mp hX).2
        obtain ⟨L₂, hL₂, rfl⟩ := (Finset.mem_filter.mp hY).2
        obtain ⟨w, hw1, hw2⟩ := hinterCyc L₁ L₂ hL₁ hL₂
        exact stronglyConnectedOn_union_of_inter
          (isSimpleCycle_toFinset_stronglyConnectedOn hL₁)
          (isSimpleCycle_toFinset_stronglyConnectedOn hL₂)
          ⟨w, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hw1, List.mem_toFinset.mpr hw2⟩⟩
      · intro Z hZhit
        apply hk Z
        rw [isFVS_iff_hits_cycles]
        intro L hL
        have hLB : L.toFinset ∈ B := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), L, hL, rfl⟩
        obtain ⟨w, hw⟩ := hZhit L.toFinset hLB
        rw [Finset.mem_inter, List.mem_toFinset] at hw
        exact ⟨w, hw.1, hw.2⟩
    exact ⟨hBbram, bramble_implies_haven hBbram⟩
  · intro htau2
    have hcycAvoid : ∀ Z : Finset V, Z.card ≤ 1 →
        ∃ L : List V, D.IsSimpleCycle L ∧ ∀ v ∈ L, v ∉ Z := by
      intro Z hZ
      have hnotFVS : ¬ D.IsFVS Z := fun hF => by have := htau2 Z hF; omega
      obtain ⟨L, hL, hLS⟩ := hasDirCycleOn_iff_not_isAcyclicOn.mpr hnotFVS
      exact ⟨L, hL, fun v hv => (Finset.mem_sdiff.mp (hLS v hv)).2⟩
    have hpickW : ∀ Z : Finset V, Z.card < 3 →
        ∃ w ∈ Finset.univ \ Z,
          (Z.card ≤ 1 → ∃ L : List V, D.IsSimpleCycle L ∧ (∀ v ∈ L, v ∉ Z) ∧ w ∈ L) ∧
          (Z.card = 2 → ∀ u ∈ Z, ∃ L : List V, D.IsSimpleCycle L ∧ (∀ v ∈ L, v ≠ u) ∧ w ∈ L) := by
      intro Z hZ
      by_cases hle1 : Z.card ≤ 1
      · obtain ⟨L, hL, hLav⟩ := hcycAvoid Z hle1
        have h0 : 0 < L.length := by have := hL.1; omega
        let w := L[0]'h0
        have hwL : w ∈ L := List.getElem_mem h0
        refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hLav w hwL⟩,
          fun _ => ⟨L, hL, hLav, hwL⟩, fun h2 => by omega⟩
      · have h2 : Z.card = 2 := by omega
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
        obtain ⟨Lu, hLu, hLuAv⟩ := hcycAvoid {u} (by simp)
        obtain ⟨Lv, hLv, hLvAv⟩ := hcycAvoid {v} (by simp)
        obtain ⟨w, hwLu, hwLv⟩ := hinterCyc Lu Lv hLu hLv
        have hwu : w ≠ u := by simpa using hLuAv w hwLu
        have hwv : w ≠ v := by simpa using hLvAv w hwLv
        refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwu, hwv]⟩,
          fun h => by omega, ?_⟩
        intro _ z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact ⟨Lu, hLu, fun x hx => by simpa using hLuAv x hx, hwLu⟩
        · rw [Finset.mem_singleton.mp hz']
          exact ⟨Lv, hLv, fun x hx => by simpa using hLvAv x hx, hwLv⟩
    let h : ∀ Z : Finset V, Z.card < 3 → Finset V :=
      fun Z hZ => D.sccOf (Finset.univ \ Z) (Classical.choose (hpickW Z hZ))
    have hHav3 : D.HasDirectedHaven 3 := by
      refine ⟨h, ?_, ?_⟩
      · intro Z hZ
        exact ⟨_, (Classical.choose_spec (hpickW Z hZ)).1, rfl⟩
      · intro Z₁ Z₂ h₁ h₂ hsub
        by_cases hEq : Z₁ = Z₂
        · subst hEq; exact Subset.rfl
        · have hlt : Z₁.card < Z₂.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hEq⟩)
          have hZ₁le1 : Z₁.card ≤ 1 := by omega
          have hspec₁ := Classical.choose_spec (hpickW Z₁ h₁)
          have hspec₂ := Classical.choose_spec (hpickW Z₂ h₂)
          obtain ⟨L₁, hL₁, hL₁av, hw₁L₁⟩ := hspec₁.2.1 hZ₁le1
          have hL_in_h1 : ∀ L : List V, D.IsSimpleCycle L → (∀ x ∈ L, x ∉ Z₁) →
              L.toFinset ⊆ h Z₁ h₁ := by
            intro L hL hLav
            obtain ⟨z, hzL, hzL₁⟩ := hinterCyc L L₁ hL hL₁
            have hUnionSC := stronglyConnectedOn_union_of_inter
              (isSimpleCycle_toFinset_stronglyConnectedOn hL)
              (isSimpleCycle_toFinset_stronglyConnectedOn hL₁)
              ⟨z, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hzL, List.mem_toFinset.mpr hzL₁⟩⟩
            have hUsub : L.toFinset ∪ L₁.toFinset ⊆ Finset.univ \ Z₁ := by
              intro x hx
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
              rcases Finset.mem_union.mp hx with h | h
              · exact hLav x (List.mem_toFinset.mp h)
              · exact hL₁av x (List.mem_toFinset.mp h)
            have hAll := scc_subset_of_stronglyConnectedOn hUnionSC hUsub
              ⟨_, hspec₁.1, rfl⟩
              ⟨_, Finset.mem_inter.mpr
                ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hw₁L₁), sccOf_self hspec₁.1⟩⟩
            exact Finset.subset_union_left.trans hAll
          have hw₂_in_h1 : Classical.choose (hpickW Z₂ h₂) ∈ h Z₁ h₁ := by
            by_cases hZ₂le1 : Z₂.card ≤ 1
            · obtain ⟨L₂, hL₂, hL₂av, hw₂L₂⟩ := hspec₂.2.1 hZ₂le1
              exact hL_in_h1 L₂ hL₂ (fun x hx hmem => hL₂av x hx (hsub hmem))
                (List.mem_toFinset.mpr hw₂L₂)
            · have hZ₂eq2 : Z₂.card = 2 := by omega
              by_cases hZ₁e : Z₁ = ∅
              · obtain ⟨u, huZ₂⟩ := Finset.card_pos.mp (by omega : 0 < Z₂.card)
                obtain ⟨Lu, hLu, _, hw₂Lu⟩ := hspec₂.2.2 hZ₂eq2 u huZ₂
                exact hL_in_h1 Lu hLu (fun _ _ h => by simp [hZ₁e] at h)
                  (List.mem_toFinset.mpr hw₂Lu)
              · have hZ₁1 : Z₁.card = 1 := by
                  have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hZ₁e)
                  omega
                obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hZ₁1
                obtain ⟨Lu, hLu, hLuAv, hw₂Lu⟩ :=
                  hspec₂.2.2 hZ₂eq2 u (hsub (Finset.mem_singleton_self u))
                exact hL_in_h1 Lu hLu (fun x hx hxU => hLuAv x hx (Finset.mem_singleton.mp hxU))
                  (List.mem_toFinset.mpr hw₂Lu)
          exact scc_subset_of_stronglyConnectedOn (sccOf_isStronglyConnectedOn hspec₂.1)
            (sccOf_subset.trans (Finset.sdiff_subset_sdiff Subset.rfl hsub))
            ⟨_, hspec₁.1, rfl⟩
            ⟨_, Finset.mem_inter.mpr ⟨sccOf_self hspec₂.1, hw₂_in_h1⟩⟩
    exact ⟨hHav3, fun hdtw1 => haven_le_dtw_add_one hdtw1 hHav3⟩

/-- info: 'DirectedModularAndHavens.intercyclic_cycle_bramble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms intercyclic_cycle_bramble

/-- Directed 3-cycle `C⃗₃` (`0 → 1 → 2 → 0`). -/
def dirC3 : Digraph (Fin 3) where
  adj u v := v = u + 1
  loopless u h := by fin_cases u <;> simp at h

/-- **Sharp Bramble–Haven Separation on `C⃗₃`:**
`dirC3` has a directed haven of order `2`, yet admits NO directed bramble of order `2`
(`brambleOrder(C⃗₃) = 1 < 2 = havenOrder(C⃗₃)`). -/
theorem dirC3_bramble_haven_gap :
    dirC3.HasDirectedHaven 2 ∧ ¬ dirC3.HasDirectedBramble 2 := by
  have hcyc : dirC3.HasDirCycleOn Finset.univ := by
    refine ⟨[0, 1, 2], ⟨by decide, by decide, ?_⟩, fun _ _ => Finset.mem_univ _⟩
    intro i hi
    match i with
    | 0 => simp [dirC3]
    | 1 => simp [dirC3]
    | 2 => simp [dirC3]
    | _ + 3 => simp at hi
  have hHav2 : dirC3.HasDirectedHaven 2 := by
    by_contra hno
    have hAcyc := (dtw_zero_iff_acyclic_and_haven_le_one dirC3).1.mp
      ((dtw_zero_iff_acyclic_and_haven_le_one dirC3).2.mpr hno)
    exact hasDirCycleOn_iff_not_isAcyclicOn.mp hcyc hAcyc
  have hNoBram2 : ¬ dirC3.HasDirectedBramble 2 := by
    rintro ⟨B, ⟨_, hSC, hTouch⟩, hOrd⟩
    have hcard_not_2 : ∀ X : Finset (Fin 3), dirC3.IsStronglyConnectedOn X → X.card ≠ 2 := by
      intro X hX h2
      have hnotAcyc : ¬ dirC3.IsAcyclicOn X := by
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
        intro hA
        have hab' := posReachesIn_of_reachesIn_ne (hX.2 a (by simp) b (by simp)) hab
        have hba' := hX.2 b (by simp) a (by simp)
        exact hA a (posReachesIn_trans_reachesIn hab' hba')
      obtain ⟨L, hL, hLX⟩ := hasDirCycleOn_iff_not_isAcyclicOn.mpr hnotAcyc
      have hmiss : ∃ z : Fin 3, z ∉ X := by
        by_contra hall
        push Not at hall
        have hEq : X = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [hEq] at h2
        simp at h2
      obtain ⟨z, hzX⟩ := hmiss
      have hNoCycMiss : ∀ w : Fin 3, dirC3.IsAcyclicOn (Finset.univ.erase w) := by
        intro w
        let rk : Fin 3 → ℕ := fun x => (x.1 + 2 - w.1) % 3
        have hStep : ∀ a b : Fin 3, a ∈ Finset.univ.erase w → b ∈ Finset.univ.erase w →
            dirC3.adj a b → rk a < rk b := by
          intro a b ha hb hadj
          have haw : a ≠ w := (Finset.mem_erase.mp ha).1
          have hbw : b ≠ w := (Finset.mem_erase.mp hb).1
          change b = a + 1 at hadj
          subst hadj
          fin_cases w <;> fin_cases a <;> simp [rk] at haw hbw ⊢
        have haux : ∀ a b : Fin 3, dirC3.PosReachesIn (Finset.univ.erase w) a b →
            rk a < rk b := by
          intro a b hab
          induction hab with
          | single hs => exact hStep _ _ hs.1 hs.2.1 hs.2.2
          | tail _ hs ih => exact lt_trans ih (hStep _ _ hs.1 hs.2.1 hs.2.2)
        intro a ha
        exact lt_irrefl _ (haux a a ha)
      have hsub : X ⊆ Finset.univ.erase z := fun x hx =>
        Finset.mem_erase.mpr ⟨fun heq => hzX (heq ▸ hx), Finset.mem_univ x⟩
      exact hnotAcyc (isAcyclicOn_mono hsub (hNoCycMiss z))
    have hmissB : ∀ v : Fin 3, ∃ X ∈ B, v ∉ X := by
      intro v
      by_contra hhit
      push Not at hhit
      have hvHit : IsBrambleHittingSet B {v} := fun X hX =>
        ⟨v, Finset.mem_inter.mpr ⟨hhit X hX, Finset.mem_singleton_self v⟩⟩
      have := hOrd {v} hvHit
      simp at this
    obtain ⟨X₀, hX₀B, h0Not⟩ := hmissB 0
    have hX₀card1 : X₀.card = 1 := by
      have hpos : 0 < X₀.card := Finset.card_pos.mpr (hSC X₀ hX₀B).1
      have hlt : X₀.card < 3 := by
        have hsub : X₀ ⊆ Finset.univ.erase 0 := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => h0Not (h ▸ hx), Finset.mem_univ x⟩
        calc X₀.card ≤ (Finset.univ.erase (0 : Fin 3)).card := Finset.card_le_card hsub
          _ = 2 := by decide
          _ < 3 := by omega
      have hne2 := hcard_not_2 X₀ (hSC X₀ hX₀B)
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hX₀card1
    obtain ⟨Xₐ, hXₐB, haNot⟩ := hmissB a
    have hXₐcard1 : Xₐ.card = 1 := by
      have hpos : 0 < Xₐ.card := Finset.card_pos.mpr (hSC Xₐ hXₐB).1
      have hlt : Xₐ.card < 3 := by
        have hsub : Xₐ ⊆ Finset.univ.erase a := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => haNot (h ▸ hx), Finset.mem_univ x⟩
        calc Xₐ.card ≤ (Finset.univ.erase a).card := Finset.card_le_card hsub
          _ = 2 := by fin_cases a <;> decide
          _ < 3 := by omega
      have hne2 := hcard_not_2 Xₐ (hSC Xₐ hXₐB)
      omega
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hXₐcard1
    have hab : a ≠ b := fun h => haNot (h ▸ Finset.mem_singleton_self b)
    have hU2 : ({a} ∪ {b} : Finset (Fin 3)).card = 2 := by
      simpa using Finset.card_pair hab
    exact hcard_not_2 ({a} ∪ {b}) (hTouch {a} hX₀B {b} hXₐB) hU2
  exact ⟨hHav2, hNoBram2⟩

/-- info: 'DirectedModularAndHavens.dirC3_bramble_haven_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dirC3_bramble_haven_gap

/-! ### Section 7: All-`k` Erdős–Pósa & Bermond–Thomassen (`BT`), Sharp Dichoosability (`NL`/`ES`),
and the Infinite `U(D_N) = K_N`, `dtw = 1` Separation Family -/

private lemma exists_minimal_cyclic_subtree {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {w : ℕ} :
    ∀ n : ℕ, ∀ (T : ArbTree V) (inG : Finset V), T.size ≤ n →
      T.IsPartition → T.IsNormal D → T.maxGamma inG ≤ w + 1 →
      D.IsZNormal T.verts inG → D.HasDirCycleOn (T.verts \ inG) →
      ∃ (t : ArbTree V) (gIn : Finset V),
        t.IsPartition ∧ t.IsNormal D ∧ D.IsZNormal t.verts gIn ∧
        (t.gamma gIn).card ≤ w + 1 ∧ D.HasDirCycleOn (t.verts \ gIn) ∧
        ∀ p ∈ t.children, D.IsAcyclicOn (p.2.verts \ p.1) := by
  intro n
  induction n with
  | zero => intro T _ h; have := size_pos T; omega
  | succ n ih =>
    intro T inG hsz hpart hnorm hmax hzn hcyc
    cases T with
    | node b ch =>
      by_cases hex : ∃ p ∈ ch, D.HasDirCycleOn (p.2.verts \ p.1)
      · obtain ⟨⟨g, c⟩, hmem, hcycC⟩ := hex
        have hpartC := isPartitionList_mem hpart.2 hmem
        have hnormC := (isNormalList_iff.mp hnorm) (g, c) hmem
        have hmaxC := (maxGamma_node_le_iff.mp hmax).2 (g, c) hmem
        exact ih c g (by
          have hlt : c.size < (ArbTree.node b ch).size := size_lt_of_mem (b := b) hmem
          omega) hpartC hnormC.2 hmaxC hnormC.1 hcycC
      · push Not at hex
        refine ⟨ArbTree.node b ch, inG, hpart, hnorm, hzn,
          (maxGamma_node_le_iff.mp hmax).1, hcyc, ?_⟩
        intro p hp
        exact not_not.mp (hasDirCycleOn_iff_not_isAcyclicOn.not.mp (hex p hp))

private lemma minOutDeg_le_fvs {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [Nonempty V] {F : Finset V} {d : ℕ}
    (hF : D.IsFVS F) (hdeg : D.HasMinOutDegGe d) : d ≤ F.card := by
  by_cases hfull : F = Finset.univ
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsub : D.outNeighbors v₀ ⊆ Finset.univ.erase v₀ := by
      intro w hw
      rw [mem_outNeighbors] at hw
      exact Finset.mem_erase.mpr ⟨fun h => D.loopless v₀ (h ▸ hw), Finset.mem_univ w⟩
    have h1 := hdeg v₀
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at h2
    rw [hfull, Finset.card_univ]
    omega
  · have hRne : (Finset.univ \ F).Nonempty := Finset.sdiff_nonempty.mpr
      (fun hsub => hfull (Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x)))
    obtain ⟨v, hvR, hvSink⟩ := exists_sink_in_acyclic hF hRne
    have hsub : D.outNeighbors v ⊆ F := by
      intro w hw
      rw [mem_outNeighbors] at hw
      by_contra hwNotF
      exact hvSink w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwNotF⟩) hw
    exact (hdeg v).trans (Finset.card_le_card hsub)

/-- **All-`k` Linear Bounded-`dtw` Erdős–Pósa & Bermond–Thomassen (`BT` Bridge):**
for every `w ≥ 0`, `k ≥ 1`, and finite loopless digraph `D` (digons allowed) with `dtw(D) ≤ w`:
1. Either `ν_cyc(D) ≥ k` or `τ_fvs(D) ≤ (w + 1) * (k - 1)`.
2. If `D` is nonempty and `δ^+(D) ≥ (w + 1) * (k - 1) + 1`, then `ν_cyc(D) ≥ k`. -/
theorem bounded_dtw_erdos_posa_and_bt {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (w k : ℕ) :
    (1 ≤ k → D.dtwLe w → D.HasKDisjointCycles k ∨ D.HasFVSOfCardLe ((w + 1) * (k - 1))) ∧
    (Nonempty V → 1 ≤ k → D.dtwLe w → D.HasMinOutDegGe ((w + 1) * (k - 1) + 1) →
      D.HasKDisjointCycles k) := by
  have hEP : ∀ k' : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : Digraph W),
      1 ≤ k' → G.dtwLe w → G.HasKDisjointCycles k' ∨ G.HasFVSOfCardLe ((w + 1) * (k' - 1)) := by
    intro k'
    induction k' with
    | zero => intro _ _ _ _ h0; omega
    | succ k' ih =>
      intro W _ _ G _ hdtw
      by_cases hAcyc : G.IsAcyclic
      · right
        exact ⟨∅, by simpa [Digraph.IsFVS, Digraph.IsAcyclic] using hAcyc, Nat.zero_le _⟩
      · by_cases hk0 : k' = 0
        · subst hk0
          left
          obtain ⟨L, hL, _⟩ := hasDirCycleOn_iff_not_isAcyclicOn.mpr hAcyc
          refine ⟨fun _ => L, fun _ => hL, fun i j hij => (hij (Fin.ext (by omega))).elim⟩
        · obtain ⟨T, ⟨hverts, hpart, hnorm⟩, hmax⟩ := hdtw
          have hnormU : G.IsZNormal T.verts ∅ := by
            rw [hverts]
            intro _ _ b hb; simp at hb
          have hcycU : G.HasDirCycleOn (T.verts \ ∅) := by
            rw [hverts, Finset.sdiff_empty]
            exact hasDirCycleOn_iff_not_isAcyclicOn.mpr hAcyc
          obtain ⟨t, gIn, htPart, htNorm, htZN, hGamCard, hCycStar, hChAcyc⟩ :=
            exists_minimal_cyclic_subtree T.size T ∅ le_rfl hpart hnorm hmax hnormU hcycU
          let Ustar : Finset W := t.verts \ gIn
          let Gam : Finset W := t.gamma gIn
          have hClaim1 : G.IsAcyclicOn (Ustar \ Gam) := by
            by_contra hnot
            obtain ⟨L, hL, hLS⟩ := hasDirCycleOn_iff_not_isAcyclicOn.mpr hnot
            have h0 : 0 < L.length := by have := hL.1; omega
            let v₀ := L[0]'h0
            have hv₀ := hLS v₀ (List.getElem_mem h0)
            cases t with
            | node b ch =>
              have hvIn : v₀ ∈ b ∪ ArbTree.vertsList ch :=
                (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv₀).1).1
              have hvNotB : v₀ ∉ b := fun h => (Finset.mem_sdiff.mp hv₀).2
                (Finset.mem_union_left _ (Finset.mem_union_right _ h))
              obtain ⟨⟨g, c⟩, hmem, hvC⟩ := mem_vertsList.mp
                ((Finset.mem_union.mp hvIn).resolve_left hvNotB)
              have hLav : ∀ x ∈ L, x ∉ g := fun x hx hxg =>
                (Finset.mem_sdiff.mp (hLS x hx)).2
                  (Finset.mem_union_right _ (subset_outGuards hmem hxg))
              have hNormC := (isNormalList_iff.mp htNorm) (g, c) hmem
              have hLsubC := isZNormal_cycle_subset hNormC.1 hL hLav ⟨v₀, List.getElem_mem h0, hvC⟩
              exact hasDirCycleOn_iff_not_isAcyclicOn.mp
                ⟨L, hL, fun x hx => Finset.mem_sdiff.mpr ⟨hLsubC x hx, hLav x hx⟩⟩
                (hChAcyc (g, c) hmem)
          have hClaim2 : ∀ L : List W, G.IsSimpleCycle L → (∀ x ∈ L, x ∉ Gam) →
              ∀ x ∈ L, x ∉ Ustar := by
            intro L hL hLav x hxL hxU
            have hLavG : ∀ y ∈ L, y ∉ gIn := fun y hy hyg =>
              hLav y hy (by cases t; exact Finset.mem_union_left _ (Finset.mem_union_left _ hyg))
            have hLsubT := isZNormal_cycle_subset htZN hL hLavG
              ⟨x, hxL, (Finset.mem_sdiff.mp hxU).1⟩
            exact hasDirCycleOn_iff_not_isAcyclicOn.mp
              ⟨L, hL, fun y hy => Finset.mem_sdiff.mpr
                ⟨Finset.mem_sdiff.mpr ⟨hLsubT y hy, hLavG y hy⟩, hLav y hy⟩⟩ hClaim1
          let V' : Finset W := Finset.univ \ (Ustar ∪ Gam)
          have hdtw' : (G.induce V').dtwLe w := dtwLe_induce V' ⟨T, ⟨hverts, hpart, hnorm⟩, hmax⟩
          rcases ih (G.induce V') (by omega) hdtw' with hCycs' | ⟨F', hF'fvs, hF'card⟩
          · left
            obtain ⟨Cstar, hCstar, hCstarU⟩ := hCycStar
            obtain ⟨cycs', hcycs', hsub', hdisj'⟩ := hasKDisjointCycles_of_induce hCycs'
            refine ⟨Fin.cons Cstar cycs', ?_, ?_⟩
            · intro i
              refine Fin.cases hCstar hcycs' i
            · intro i j hij v hv1 hv2
              refine Fin.cases ?_ ?_ i j hij hv1 hv2
              · intro j hij hv1 hv2
                refine Fin.cases ?_ ?_ j hij hv2
                · intro hij _; exact hij rfl
                · intro j' _ hv2
                  exact (Finset.mem_sdiff.mp (hsub' j' v hv2)).2
                    (Finset.mem_union_left _ (hCstarU v hv1))
              · intro i' j hij hv1 hv2
                refine Fin.cases ?_ ?_ j hij hv2
                · intro _ hv2
                  exact (Finset.mem_sdiff.mp (hsub' i' v hv1)).2
                    (Finset.mem_union_left _ (hCstarU v hv2))
                · intro j' hij hv2
                  exact hdisj' i' j' (fun h => hij (congrArg Fin.succ h)) v hv1 hv2
          · right
            let F : Finset W := F'.image Subtype.val ∪ Gam
            refine ⟨F, ?_, ?_⟩
            · rw [isFVS_iff_hits_cycles]
              intro L hL
              by_cases hGam : ∃ v ∈ L, v ∈ Gam
              · obtain ⟨v, hvL, hvG⟩ := hGam
                exact ⟨v, hvL, Finset.mem_union_right _ hvG⟩
              · push Not at hGam
                have hLV' : ∀ v ∈ L, v ∈ V' := fun v hv => Finset.mem_sdiff.mpr
                  ⟨Finset.mem_univ v, fun hmem =>
                    (Finset.mem_union.mp hmem).elim (hClaim2 L hL hGam v hv) (hGam v hv)⟩
                let L' : List {v : W // v ∈ V'} :=
                  List.ofFn (fun i : Fin L.length => ⟨L[i.1]'i.2, hLV' _ (List.getElem_mem i.2)⟩)
                have hL'len : L'.length = L.length := by simp [L']
                have hL'cyc : (G.induce V').IsSimpleCycle L' := by
                  refine ⟨by simpa [hL'len] using hL.1, ?_, ?_⟩
                  · have hmap : L'.map Subtype.val = L := by
                      apply List.ext_getElem
                      · simp [L']
                      · intro r h1 h2; simp [L']
                    have hnd := hL.2.1
                    rw [← hmap] at hnd
                    exact List.Nodup.of_map _ hnd
                  · intro r hr
                    have hrL : r < L.length := hL'len ▸ hr
                    have h1 : (L'[r]'hr).1 = L[r]'hrL := by simp [L']
                    have h2 : (L'[(r + 1) % L'.length]'(Nat.mod_lt _ (by omega))).1 =
                        L[(r + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
                      simp [L', hL'len]
                    change G.adj _ _
                    rw [h1, h2]
                    exact hL.2.2 r hrL
                obtain ⟨x, hxL', hxF'⟩ := isFVS_iff_hits_cycles.mp hF'fvs L' hL'cyc
                have hxVal : x.1 ∈ L := by
                  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hxL'
                  have hiL : i < L.length := hL'len ▸ hi
                  have : x.1 = L[i]'hiL := by simpa [L'] using congrArg Subtype.val heq.symm
                  exact this ▸ List.getElem_mem hiL
                exact ⟨x.1, hxVal, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxF')⟩
            · have hle1 : (F'.image Subtype.val).card ≤ F'.card := Finset.card_image_le
              have hle2 : F.card ≤ (F'.image Subtype.val).card + Gam.card :=
                Finset.card_union_le _ _
              have hmul : (w + 1) * (k' - 1) + (w + 1) = (w + 1) * k' := by
                have hk1 : (k' - 1) + 1 = k' := by omega
                calc (w + 1) * (k' - 1) + (w + 1)
                    = (w + 1) * ((k' - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
                  _ = (w + 1) * k' := by rw [hk1]
              have hEq : k' + 1 - 1 = k' := by omega
              have hGam' : Gam.card ≤ w + 1 := hGamCard
              rw [hEq]
              omega
  refine ⟨fun hk hdtw => hEP k D hk hdtw, ?_⟩
  intro hne hk hdtw hdeg
  rcases hEP k D hk hdtw with hCycs | ⟨F, hF, hFcard⟩
  · exact hCycs
  · have := @minOutDeg_le_fvs V _ _ D hne F _ hF hdeg
    omega

/-- info: 'DirectedModularAndHavens.bounded_dtw_erdos_posa_and_bt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bounded_dtw_erdos_posa_and_bt

/-- **Exact Sharp All-`k` Bermond–Thomassen for `dtw(D) ≤ 1`:**
for every `k ≥ 1` and nonempty finite digraph `D` (digons allowed) with `dtw(D) ≤ 1`,
`δ^+(D) ≥ 2k - 1 ⇒ ν_cyc(D) ≥ k`. -/
theorem dtw_le_one_bt {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) (hne : Nonempty V) (hk : 1 ≤ k)
    (hdtw : D.dtwLe 1) (hdeg : D.HasMinOutDegGe (2 * k - 1)) :
    D.HasKDisjointCycles k := by
  have hEq : (1 + 1) * (k - 1) + 1 = 2 * k - 1 := by omega
  exact (bounded_dtw_erdos_posa_and_bt D 1 k).2 hne hk hdtw (hEq.symm ▸ hdeg)

/-- info: 'DirectedModularAndHavens.dtw_le_one_bt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dtw_le_one_bt

/-- **Haven-Free All-`k` Bermond–Thomassen:**
combining JRST Theorem 3.3 (`no_haven_implies_dtw_le`) with `bounded_dtw_erdos_posa_and_bt`,
if `D` has no directed haven of order `h ≥ 1`, then `δ^+(D) ≥ (3h - 1)(k - 1) + 1 ⇒ ν_cyc(D) ≥ k`.
-/
theorem no_haven_bt {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (h k : ℕ) (hne : Nonempty V) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hno : ¬ D.HasDirectedHaven h) (hdeg : D.HasMinOutDegGe ((3 * h - 1) * (k - 1) + 1)) :
    D.HasKDisjointCycles k := by
  have hdtw : D.dtwLe (3 * h - 2) := no_haven_implies_dtw_le hh hno
  have hEq : 3 * h - 2 + 1 = 3 * h - 1 := by omega
  exact (bounded_dtw_erdos_posa_and_bt D (3 * h - 2) k).2 hne hk hdtw (hEq.symm ▸ hdeg)

/-- info: 'DirectedModularAndHavens.no_haven_bt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_haven_bt

/-! #### Exact Sharp Bounded-`dtw` List-Dicoloring (`NL` & `ES` Bridge) and `D_N` Separation -/

/-- `D` is `k`-dichoosable (`vec_chi_ℓ(D) ≤ k`): for every assignment of color lists of size
at least `k`, there exists a list coloring whose every color class is acyclic in `D`. -/
def Digraph.HasListDicoloring {V : Type*} [Fintype V] (D : Digraph V) (k : ℕ) : Prop :=
  ∀ {α : Type} [DecidableEq α] (L : V → Finset α),
    (∀ v : V, k ≤ (L v).card) →
    ∃ c : V → α, (∀ v : V, c v ∈ L v) ∧
      ∀ a : α, D.IsAcyclicOn (Finset.univ.filter (fun v => c v = a))

private lemma exists_injective_list_coloring {V α : Type*}
    (X : Finset V) (F : Finset α) (L : V → Finset α)
    (hL : ∀ v ∈ X, F.card + X.card ≤ (L v).card) :
    ∃ f : {v : V // v ∈ X} → α,
      (∀ v, f v ∈ L v.1 ∧ f v ∉ F) ∧ Function.Injective f := by
  classical
  induction X using Finset.induction_on with
  | empty =>
    exact ⟨fun v => absurd v.2 (Finset.notMem_empty _),
      fun v => absurd v.2 (Finset.notMem_empty _),
      fun v => absurd v.2 (Finset.notMem_empty _)⟩
  | @insert x s hx ih =>
    have hLs : ∀ v ∈ s, F.card + s.card ≤ (L v).card := by
      intro v hv
      have h1 := hL v (Finset.mem_insert_of_mem hv)
      rw [Finset.card_insert_of_notMem hx] at h1
      omega
    obtain ⟨fs, hfs, hinj⟩ := ih hLs
    let used : Finset α := F ∪ s.attach.image fs
    have husedCard : used.card ≤ F.card + s.card := by
      calc used.card ≤ F.card + (s.attach.image fs).card := Finset.card_union_le _ _
        _ ≤ F.card + s.attach.card := Nat.add_le_add_left Finset.card_image_le _
        _ = F.card + s.card := by rw [Finset.card_attach]
    have hxCard := hL x (Finset.mem_insert_self x s)
    rw [Finset.card_insert_of_notMem hx] at hxCard
    have hdiffNe : (L x \ used).Nonempty := Finset.card_pos.mp (by
      have := Finset.le_card_sdiff used (L x); omega)
    obtain ⟨a, ha⟩ := hdiffNe
    rw [Finset.mem_sdiff] at ha
    let f : {v : V // v ∈ insert x s} → α := fun v =>
      if h : v.1 = x then a else fs ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left h⟩
    refine ⟨f, ?_, ?_⟩
    · intro v
      by_cases hvx : v.1 = x
      · simp only [f, hvx, dite_true]
        exact ⟨ha.1, fun h => ha.2 (Finset.mem_union_left _ h)⟩
      · simp only [f, hvx, dite_false]
        exact hfs ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left hvx⟩
    · intro u v huv
      by_cases hux : u.1 = x <;> by_cases hvx : v.1 = x
      · exact Subtype.ext (hux.trans hvx.symm)
      · simp only [f, hux, hvx, dite_true, dite_false] at huv
        exfalso
        exact ha.2 (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨v.1, (Finset.mem_insert.mp v.2).resolve_left hvx⟩,
            Finset.mem_attach _ _, huv.symm⟩))
      · simp only [f, hux, hvx, dite_false, dite_true] at huv
        exfalso
        exact ha.2 (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hux⟩,
            Finset.mem_attach _ _, huv⟩))
      · simp only [f, hux, hvx, dite_false] at huv
        have heqS : (⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hux⟩ : {w : V // w ∈ s}) =
            ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left hvx⟩ := hinj huv
        exact Subtype.ext (congrArg (fun p : {w : V // w ∈ s} => p.1) heqS)

private lemma arbtree_leaf_step {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {w : ℕ} :
    ∀ n : ℕ, ∀ (T : ArbTree V) (inG : Finset V), T.size ≤ n →
      T.children ≠ [] → T.IsPartition → T.IsNormal D → T.maxGamma inG ≤ w + 1 →
      (∃ T' : ArbTree V, T'.verts = T.verts ∧ T'.IsPartition ∧ T'.IsNormal D ∧
        T'.maxGamma inG ≤ T.maxGamma inG ∧ T'.size < T.size) ∨
      (∃ b₀ g₀ : Finset V, b₀ ⊆ T.verts ∧ (b₀ \ g₀).Nonempty ∧
        D.IsZNormal b₀ g₀ ∧ (b₀ ∪ g₀).card ≤ w + 1) := by
  intro n
  induction n with
  | zero => intro T _ h; have := size_pos T; omega
  | succ n ih =>
    intro T inG hsz hchNe hpart hnorm hmax
    cases T with
    | node b ch =>
      cases ch with
      | nil => exact (hchNe rfl).elim
      | cons hd rest =>
        rcases hd with ⟨g, c⟩
        cases c with
        | node b₀ ch₀ =>
          cases ch₀ with
          | nil =>
            by_cases hsub : b₀ ⊆ g
            · left
              refine ⟨ArbTree.node (b ∪ b₀) rest, ?_, ?_, ?_, ?_, ?_⟩
              · simp [ArbTree.verts, ArbTree.vertsList, Finset.union_assoc]
              · refine ⟨?_, hpart.2.2.2⟩
                have h1 : Disjoint b (b₀ ∪ ArbTree.vertsList rest) := by
                  simpa [ArbTree.verts, ArbTree.vertsList] using hpart.1
                have h2 : Disjoint b₀ (ArbTree.vertsList rest) := by
                  simpa [ArbTree.verts, ArbTree.vertsList] using hpart.2.1
                exact Finset.disjoint_union_left.mpr
                  ⟨(Finset.disjoint_union_right.mp h1).2, h2⟩
              · exact hnorm.2.2
              · simp only [ArbTree.maxGamma, ArbTree.outGuards, ArbTree.maxGammaList]
                refine max_le_max ?_ (le_max_right _ _)
                apply Finset.card_le_card
                intro x hx
                simp only [Finset.mem_union] at hx ⊢
                rcases hx with ((h1 | (h2 | h3)) | h4)
                · exact Or.inl (Or.inl h1)
                · exact Or.inl (Or.inr h2)
                · exact Or.inr (Or.inl (hsub h3))
                · exact Or.inr (Or.inr h4)
              · simp [ArbTree.size, ArbTree.sizeList]
            · right
              refine ⟨b₀, g, ?_, Finset.sdiff_nonempty.mpr hsub, ?_, ?_⟩
              · intro x hx
                simp [ArbTree.verts, ArbTree.vertsList, hx]
              · simpa [ArbTree.verts, ArbTree.vertsList] using hnorm.1
              · have hcm := (maxGamma_node_le_iff.mp hmax).2 (g, ArbTree.node b₀ [])
                  (List.mem_cons_self ..)
                simp only [ArbTree.maxGamma, ArbTree.outGuards, ArbTree.maxGammaList,
                  Finset.union_empty, Nat.max_zero] at hcm
                simpa [Finset.union_comm] using hcm
          | cons hd₀ rest₀ =>
            let c := ArbTree.node b₀ (hd₀ :: rest₀)
            have hcMem : (g, c) ∈ (g, c) :: rest := List.mem_cons_self ..
            have hcsz : c.size ≤ n := by
              have hlt :
                  c.size < (ArbTree.node b ((g, ArbTree.node b₀ (hd₀ :: rest₀)) :: rest)).size :=
                size_lt_of_mem (b := b) hcMem
              omega
            have hcMax : c.maxGamma g ≤ w + 1 := (maxGamma_node_le_iff.mp hmax).2 (g, c) hcMem
            rcases ih c g hcsz (by simp [c, ArbTree.children]) hpart.2.2.1 hnorm.2.1 hcMax with
              ⟨c', hc'v, hc'p, hc'n, hc'max, hc'sz⟩ | ⟨b₁, g₁, hb₁c, hdiff, hzn, hcard⟩
            · left
              refine ⟨ArbTree.node b ((g, c') :: rest), ?_, ?_, ?_, ?_, ?_⟩
              · simp [ArbTree.verts, ArbTree.vertsList, hc'v, c]
              · exact ⟨by simpa [ArbTree.vertsList, hc'v, c] using hpart.1,
                  by simpa [hc'v, c] using hpart.2.1, hc'p, hpart.2.2.2⟩
              · exact ⟨by simpa [hc'v, c] using hnorm.1, hc'n, hnorm.2.2⟩
              · rw [ArbTree.maxGamma, ArbTree.maxGamma, ArbTree.outGuards, ArbTree.outGuards,
                  ArbTree.maxGammaList, ArbTree.maxGammaList]
                exact max_le_max le_rfl (max_le_max hc'max le_rfl)
              · rw [ArbTree.size, ArbTree.size, ArbTree.sizeList, ArbTree.sizeList]
                have hc'sz' : c'.size < (ArbTree.node b₀ (hd₀ :: rest₀)).size := hc'sz
                omega
            · right
              refine ⟨b₁, g₁, ?_, hdiff, hzn, hcard⟩
              intro x hx
              exact Finset.mem_union_right _ (Finset.mem_union_left _ (hb₁c hx))

/-- **Exact Sharp Bounded-`dtw` List-Dicoloring (`NL` & `ES` Bridge):**
for every `w ≥ 0` and finite loopless digraph `D` with `dtw(D) ≤ w`,
`vec_chi_ℓ(D) ≤ w + 1` (attained sharply on `K_{w+1}^↔`). -/
theorem bounded_dtw_list_dicoloring {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (w : ℕ) (hdtw : D.dtwLe w) : D.HasListDicoloring (w + 1) := by
  have hMain : ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : Digraph W),
      Fintype.card W = n → G.dtwLe w → G.HasListDicoloring (w + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ _ G hcard hdtwG α _ L hL
      have hTree : ∀ s : ℕ, ∀ T : ArbTree W, T.size = s →
          T.IsDirTreeDecomp G Finset.univ → T.maxGamma ∅ ≤ w + 1 →
          ∃ c : W → α, (∀ v : W, c v ∈ L v) ∧
            ∀ a : α, G.IsAcyclicOn (Finset.univ.filter (fun v => c v = a)) := by
        intro s
        induction s using Nat.strong_induction_on with
        | h s ihS =>
          intro T hTsz ⟨hTv, hTp, hTn⟩ hTmax
          cases T with
          | node b ch =>
            cases ch with
            | nil =>
              have hbU : b = Finset.univ := by simpa [ArbTree.verts, ArbTree.vertsList] using hTv
              have hUcard : (Finset.univ : Finset W).card ≤ w + 1 := by
                simp only [ArbTree.maxGamma, ArbTree.outGuards, ArbTree.maxGammaList,
                  Finset.empty_union, Finset.union_empty, Nat.max_zero] at hTmax
                exact hbU ▸ hTmax
              obtain ⟨f, hf, hinj⟩ := exists_injective_list_coloring
                (Finset.univ : Finset W) (∅ : Finset α) L (fun v _ => by
                  have := hL v; simp only [Finset.card_empty, zero_add]; omega)
              refine ⟨fun v => f ⟨v, Finset.mem_univ v⟩, fun v => (hf _).1, ?_⟩
              intro a
              apply isAcyclicOn_of_card_le_one
              refine Finset.card_le_one.mpr fun u hu v hv => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
              exact congrArg Subtype.val (hinj (hu.trans hv.symm))
            | cons hd rest =>
              rcases arbtree_leaf_step s (ArbTree.node b (hd :: rest)) ∅ (by omega)
                (by simp [ArbTree.children]) hTp hTn hTmax with
                ⟨T', hT'v, hT'p, hT'n, hT'max, hT'sz⟩ | ⟨b₀, g₀, _, hdiff, hzn, hbgCard⟩
              · exact ihS T'.size (by omega) T' rfl ⟨hT'v.trans hTv, hT'p, hT'n⟩
                  (hT'max.trans hTmax)
              · let X : Finset W := b₀ \ g₀
                let V' : Finset W := Finset.univ \ X
                have hV'lt : Fintype.card ↥V' < n := by
                  rw [Fintype.card_coe, ← hcard, ← Finset.card_univ]
                  obtain ⟨x₀, hx₀⟩ := hdiff
                  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.subset_univ _, fun heq =>
                      (Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ x₀)).2 hx₀⟩)
                have hdtw' : (G.induce V').dtwLe w :=
                  dtwLe_induce V' ⟨ArbTree.node b (hd :: rest), ⟨hTv, hTp, hTn⟩, hTmax⟩
                obtain ⟨c', hc'L, hc'Acyc⟩ := ih (Fintype.card ↥V') hV'lt (G.induce V') rfl hdtw'
                  (fun x => L x.1) (fun x => hL x.1)
                let F : Finset α := (restrictSet V' g₀).image c'
                have hFcard : F.card + X.card ≤ w + 1 := by
                  have h1 : F.card ≤ (restrictSet V' g₀).card := Finset.card_image_le
                  have h2 : (restrictSet V' g₀).card ≤ g₀.card := card_restrictSet_le V' g₀
                  have h3 : g₀.card + X.card = (b₀ ∪ g₀).card := by
                    have hdisj : Disjoint g₀ X := Finset.disjoint_sdiff
                    have hunion : g₀ ∪ X = b₀ ∪ g₀ := by
                      ext v; simp only [X, Finset.mem_union, Finset.mem_sdiff]; tauto
                    rw [← Finset.card_union_of_disjoint hdisj, hunion]
                  omega
                obtain ⟨fX, hfX, hfinj⟩ := exists_injective_list_coloring X F L
                  (fun v _ => hFcard.trans (hL v))
                let c : W → α := fun v =>
                  if hv : v ∈ X then fX ⟨v, hv⟩
                  else c' ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
                refine ⟨c, ?_, ?_⟩
                · intro v
                  by_cases hv : v ∈ X
                  · simp only [c, hv, dite_true]; exact (hfX ⟨v, hv⟩).1
                  · simp only [c, hv, dite_false]; exact hc'L _
                · intro a
                  by_contra hnot
                  obtain ⟨C, hC, hCcol⟩ := hasDirCycleOn_iff_not_isAcyclicOn.mpr hnot
                  by_cases hhitX : ∃ v ∈ C, v ∈ X
                  · obtain ⟨v₀, hv₀C, hv₀X⟩ := hhitX
                    have haEq : fX ⟨v₀, hv₀X⟩ = a := by
                      have hmem := hCcol v₀ hv₀C
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c, hv₀X,
                        dite_true] at hmem
                      exact hmem
                    have haNotF : a ∉ F := haEq ▸ (hfX ⟨v₀, hv₀X⟩).2
                    have hCavoidG : ∀ z ∈ C, z ∉ g₀ := by
                      intro z hzC hzg
                      have hzNotX : z ∉ X := fun h => (Finset.mem_sdiff.mp h).2 hzg
                      have hzV' : z ∈ V' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzNotX⟩
                      have hcz : c z = a := (Finset.mem_filter.mp (hCcol z hzC)).2
                      have hc'z : c' ⟨z, hzV'⟩ = a := by
                        simpa [c, hzNotX] using hcz
                      exact haNotF (Finset.mem_image.mpr
                        ⟨⟨z, hzV'⟩, mem_restrictSet.mpr hzg, hc'z⟩)
                    have hCsubB := isZNormal_cycle_subset hzn hC hCavoidG
                      ⟨v₀, hv₀C, (Finset.mem_sdiff.mp hv₀X).1⟩
                    have hCsubX : ∀ z ∈ C, z ∈ X := fun z hz =>
                      Finset.mem_sdiff.mpr ⟨hCsubB z hz, hCavoidG z hz⟩
                    have hlen : 2 ≤ C.length := hC.1
                    have hu0 : C[0]'(by omega) ∈ X := hCsubX _ (List.getElem_mem _)
                    have hu1 : C[1]'(by omega) ∈ X := hCsubX _ (List.getElem_mem _)
                    have hne01 : C[0]'(by omega) ≠ C[1]'(by omega) := by
                      intro heq
                      have hinj := List.nodup_iff_injective_get.mp hC.2.1
                      have := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) heq
                      simp at this
                    have hc0 : fX ⟨C[0]'(by omega), hu0⟩ = a := by
                      have h :=
                        (Finset.mem_filter.mp
                          (hCcol (C[0]'(by omega)) (List.getElem_mem (by omega)))).2
                      simpa [c, hu0] using h
                    have hc1 : fX ⟨C[1]'(by omega), hu1⟩ = a := by
                      have h :=
                        (Finset.mem_filter.mp
                          (hCcol (C[1]'(by omega)) (List.getElem_mem (by omega)))).2
                      simpa [c, hu1] using h
                    exact hne01 (congrArg Subtype.val (hfinj (hc0.trans hc1.symm)))
                  · push Not at hhitX
                    have hCV' : ∀ v ∈ C, v ∈ V' := fun v hv =>
                      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hhitX v hv⟩
                    let C' : List {v : W // v ∈ V'} :=
                      List.ofFn (fun i : Fin C.length =>
                        ⟨C[i.1]'i.2, hCV' _ (List.getElem_mem i.2)⟩)
                    have hC'len : C'.length = C.length := by simp [C']
                    have hC'cyc : (G.induce V').IsSimpleCycle C' := by
                      refine ⟨by simpa [hC'len] using hC.1, ?_, ?_⟩
                      · have hmap : C'.map Subtype.val = C := by
                          apply List.ext_getElem
                          · simp [C']
                          · intro r h1 h2; simp [C']
                        have hnd := hC.2.1
                        rw [← hmap] at hnd
                        exact List.Nodup.of_map _ hnd
                      · intro r hr
                        have hrC : r < C.length := hC'len ▸ hr
                        have h1 : (C'[r]'hr).1 = C[r]'hrC := by simp [C']
                        have h2 : (C'[(r + 1) % C'.length]'(Nat.mod_lt _ (by omega))).1 =
                            C[(r + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
                          simp [C', hC'len]
                        change G.adj _ _
                        rw [h1, h2]
                        exact hC.2.2 r hrC
                    have hC'col : ∀ x ∈ C', x ∈ Finset.univ.filter (fun y => c' y = a) := by
                      intro x hx
                      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
                      have hiC : i < C.length := hC'len ▸ hi
                      have hxEq : x.1 = C[i]'hiC := by
                        simpa [C'] using congrArg Subtype.val heq.symm
                      have hmem := (Finset.mem_filter.mp
                        (hCcol x.1 (hxEq ▸ List.getElem_mem hiC))).2
                      have hxNotX : x.1 ∉ X := hhitX x.1 (hxEq ▸ List.getElem_mem hiC)
                      have hc'x : c' x = a := by simpa [c, hxNotX] using hmem
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc'x⟩
                    exact hasDirCycleOn_iff_not_isAcyclicOn.mp ⟨C', hC'cyc, hC'col⟩ (hc'Acyc a)
      obtain ⟨T, hTd, hTmax⟩ := hdtwG
      exact hTree T.size T rfl hTd hTmax
  exact fun {α} _ L hL => hMain (Fintype.card V) D rfl hdtw L hL

/-- info: 'DirectedModularAndHavens.bounded_dtw_list_dicoloring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bounded_dtw_list_dicoloring

/-- **Unconditional `dtw ≤ 1` Closure for `NL` & `ES`:**
every finite digraph with `dtw(D) ≤ 1` is `2`-dichoosable and satisfies `vecChi(D) ≤ 2`. -/
theorem dtw_le_one_two_dichoosable {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hdtw : D.dtwLe 1) :
    D.HasListDicoloring 2 ∧ D.vecChi ≤ 2 := by
  have hL2 : D.HasListDicoloring 2 := bounded_dtw_list_dicoloring D 1 hdtw
  refine ⟨hL2, vecChi_le ?_⟩
  obtain ⟨c, _, hAcyc⟩ := hL2 (α := Fin 2) (fun _ => Finset.univ) (fun _ => by simp)
  exact ⟨c, hAcyc⟩

/-- info: 'DirectedModularAndHavens.dtw_le_one_two_dichoosable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dtw_le_one_two_dichoosable

/-- Infinite separation family `D_N` on `Fin N`: all forward arcs `i → j` (`i < j`) plus
backward arcs `(2r + 1) → (2r)`. Its underlying undirected graph is complete `K_N`
(undirected treewidth `N - 1 → ∞`), yet `dtw(D_N) = 1` for all `N ≥ 2`! -/
def sepFamilyD (N : ℕ) : Digraph (Fin N) where
  adj u v := u.1 < v.1 ∨ (v.1 % 2 = 0 ∧ u.1 = v.1 + 1)
  loopless u h := by rcases h with h1 | ⟨_, h2⟩ <;> omega

private def sepPathTree (N : ℕ) : (k : ℕ) → k < N → ArbTree (Fin N)
  | k, hk =>
    if h : k + 1 < N then
      let g : Finset (Fin N) := if k % 2 = 0 then {⟨k, hk⟩} else ∅
      ArbTree.node {⟨k, hk⟩} [(g, sepPathTree N (k + 1) h)]
    else
      ArbTree.node {⟨k, hk⟩} []
termination_by k _ => N - k

private lemma sepPathTree_verts (N : ℕ) :
    ∀ (k : ℕ) (hk : k < N),
      (sepPathTree N k hk).verts = Finset.univ.filter (fun i : Fin N => k ≤ i.1) := by
  intro k hk
  induction hd : N - k generalizing k with
  | zero => omega
  | succ d ih =>
    unfold sepPathTree
    by_cases hnext : k + 1 < N
    · simp only [hnext, ↓reduceDIte, ArbTree.verts, ArbTree.vertsList, Finset.union_empty]
      rw [ih (k + 1) hnext (by omega)]
      ext i
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.ext_iff]
      omega
    · simp only [hnext, ↓reduceDIte, ArbTree.verts, ArbTree.vertsList, Finset.union_empty]
      ext i
      simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      omega

private lemma sepPathTree_valid (N : ℕ) :
    ∀ (k : ℕ) (hk : k < N) (inG : Finset (Fin N)),
      (k % 2 = 0 → inG = ∅) →
      (k % 2 = 1 → inG.card ≤ 1) →
      (sepPathTree N k hk).IsPartition ∧
      (sepPathTree N k hk).IsNormal (sepFamilyD N) ∧
      (sepPathTree N k hk).maxGamma inG ≤ 2 := by
  intro k hk
  induction hd : N - k generalizing k with
  | zero => omega
  | succ d ih =>
    intro inG hEven hOdd
    unfold sepPathTree
    by_cases hnext : k + 1 < N
    · simp only [hnext, ↓reduceDIte]
      let g : Finset (Fin N) := if k % 2 = 0 then {⟨k, hk⟩} else ∅
      have hChild := ih (k + 1) hnext (by omega) g
        (fun h => by simp [g]; omega)
        (fun _ => by by_cases h0 : k % 2 = 0 <;> simp [g, h0])
      have hvNext := sepPathTree_verts N (k + 1) hnext
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨?_, ?_, hChild.1, trivial⟩
        · simp only [ArbTree.vertsList, Finset.union_empty, hvNext]
          exact Finset.disjoint_singleton_left.mpr (by simp)
        · simp [ArbTree.vertsList]
      · refine ⟨?_, hChild.2.1, trivial⟩
        rw [hvNext]
        apply isZNormal_of_outClosed_in
        intro x hx y hy hadj
        have hxG : k + 1 ≤ x.1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
        have hyNotG : y ∉ g := (Finset.mem_sdiff.mp hy).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
        rcases hadj with hlt | ⟨hyEven, hxy⟩
        · omega
        · by_cases hyk : y.1 = k
          · exfalso
            have hk0 : k % 2 = 0 := by omega
            have hyEq : y = ⟨k, hk⟩ := Fin.ext hyk
            exact hyNotG (by simp [g, hk0, hyEq])
          · omega
      · rw [maxGamma_node_le_iff]
        refine ⟨?_, ?_⟩
        · simp only [ArbTree.outGuards, Finset.union_empty]
          by_cases hk0 : k % 2 = 0
          · have hInE : inG = ∅ := hEven hk0
            simp [hInE, hk0]
          · have hk1 : k % 2 = 1 := by omega
            have hIn1 : inG.card ≤ 1 := hOdd hk1
            simp only [hk0, ite_false, Finset.union_empty]
            calc (inG ∪ {⟨k, hk⟩}).card ≤ inG.card + ({⟨k, hk⟩} : Finset (Fin N)).card :=
                Finset.card_union_le _ _
              _ ≤ 2 := by simp; omega
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hnil
          · exact hChild.2.2
          · cases hnil
    · simp only [hnext, ↓reduceDIte]
      refine ⟨⟨by simp [ArbTree.vertsList], trivial⟩, trivial, ?_⟩
      simp only [ArbTree.maxGamma, ArbTree.outGuards, ArbTree.maxGammaList, Finset.union_empty,
        Nat.max_zero]
      by_cases hk0 : k % 2 = 0
      · simp [hEven hk0]
      · have hIn1 := hOdd (by omega)
        calc (inG ∪ {⟨k, hk⟩}).card ≤ inG.card + ({⟨k, hk⟩} : Finset (Fin N)).card :=
            Finset.card_union_le _ _
          _ ≤ 2 := by simp; omega

/-- **Infinite Arbitrary-Undirected-Treewidth Separation Family (`D_N`):**
for every `N : ℕ`:
1. The underlying undirected graph of `sepFamilyD N` is the complete graph `K_N`
   (undirected treewidth `tw(U(D_N)) = N - 1 → ∞`).
2. `dtw(sepFamilyD N) ≤ 1`, and for all `N ≥ 2` it is exact (`dtw(sepFamilyD N) = 1`).
3. `sepFamilyD N` is `2`-dichoosable with `vecChi(sepFamilyD N) ≤ 2`. -/
theorem sepFamilyD_separation (N : ℕ) :
    (∀ u v : Fin N, u ≠ v → (sepFamilyD N).adj u v ∨ (sepFamilyD N).adj v u) ∧
    (sepFamilyD N).dtwLe 1 ∧
    (2 ≤ N → ¬ (sepFamilyD N).dtwLe 0) ∧
    ((sepFamilyD N).HasListDicoloring 2 ∧ (sepFamilyD N).vecChi ≤ 2) := by
  have hComplete : ∀ u v : Fin N, u ≠ v → (sepFamilyD N).adj u v ∨ (sepFamilyD N).adj v u := by
    intro u v huv
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact (huv (Fin.ext heq)).elim
    · exact Or.inr (Or.inl hgt)
  have hdtw1 : (sepFamilyD N).dtwLe 1 := by
    cases N with
    | zero =>
      refine ⟨ArbTree.node ∅ [], ⟨?_, ⟨by simp [ArbTree.vertsList], trivial⟩, trivial⟩,
        by simp [ArbTree.maxGamma, ArbTree.outGuards, ArbTree.maxGammaList]⟩
      ext x; exact Fin.elim0 x
    | succ m =>
      have h0 : 0 < m + 1 := Nat.succ_pos m
      have hv := sepPathTree_verts (m + 1) 0 h0
      have hval := sepPathTree_valid (m + 1) 0 h0 ∅ (fun _ => rfl) (fun h => by omega)
      refine ⟨sepPathTree (m + 1) 0 h0, ⟨?_, hval.1, hval.2.1⟩, hval.2.2⟩
      rw [hv]
      ext x; simp
  have hnot0 : 2 ≤ N → ¬ (sepFamilyD N).dtwLe 0 := by
    intro hN hdtw0
    have hAcyc := (dtw_zero_iff_acyclic_and_haven_le_one (sepFamilyD N)).1.mp hdtw0
    have h01 : (sepFamilyD N).adj ⟨0, by omega⟩ ⟨1, by omega⟩ := Or.inl Nat.zero_lt_one
    have h10 : (sepFamilyD N).adj ⟨1, by omega⟩ ⟨0, by omega⟩ := Or.inr ⟨rfl, rfl⟩
    exact hasDirCycleOn_iff_not_isAcyclicOn.mp
      ⟨[⟨0, by omega⟩, ⟨1, by omega⟩], isSimpleCycle_digon h01 h10,
        fun _ _ => Finset.mem_univ _⟩ hAcyc
  exact ⟨hComplete, hdtw1, hnot0, dtw_le_one_two_dichoosable (sepFamilyD N) hdtw1⟩

/-- info: 'DirectedModularAndHavens.sepFamilyD_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sepFamilyD_separation

end DirectedModularAndHavens
