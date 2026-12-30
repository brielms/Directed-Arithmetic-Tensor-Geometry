/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.BlossomMatching
import DATG.Core.DirectedConnectivity
import DATG.Core.CyclePacking
import DATG.Core.MatroidIntersection
import DATG.Core.Coverage
import Mathlib.Tactic

/-!
# DATG.Core.SPaths — Gallai's `A`-Paths, Mader's `S`-Paths, & Directed Cycle-Packing Primitives

Maximum-generality sovereign path-packing and directed cycle-packing engine for Directed Arithmetic
Tensor Geometry (DATG) — zero conjecture-specific specializations:

1. **Section 1 — Simple Paths, `A`-Paths, & Deterministic Partial-Involution Orbits:**
   - `IsSimplePath`, `IsAPath`, `HasKDisjointAPaths`, `maxAPaths`, and `gallaiBound`.
   - General finite partial-involution orbit-decomposition lemma powering clean alternating-path
     extraction without symmetric-difference graph boilerplate.
2. **Section 2 — Gallai's `A`-Paths Min-Max Theorem (1961) via Tutte–Berge:**
   - Weak duality (`gallai_aPaths_weak`) and true-twin auxiliary graph (`twinGraph`).
   - Exact matching-number correspondence via `DATG.Core.BlossomMatching.tutte_berge_formula` and
     twin-saturation monotonicity (`gallai_aPaths_minMax`).
3. **Section 3 — Mader's `S`-Paths Min-Max Theorem (1978) via Schrijver's (2001) Proof:**
   - `IsDisjointFamily`, `IsSPathFam`, `HasKDisjointSPathsFam`, `maxSPathsFam`, `MaderPartitionFam`,
     and `maderBoundary`.
   - Weak duality (`mader_sPaths_fam_weak`) and full strong minimax (`mader_sPaths_fam_minMax`) via
     Schrijver's potential induction and path-rerouting reduction to Gallai's `A`-paths theorem.
   - Indexed-family API (`IsSPath`, `HasKDisjointSPaths`, `maxSPaths`, `MaderPartition`,
     `mader_sPaths_weak`, `mader_sPaths_minMax`), singleton-class Gallai collapse
     (`mader_singleton_gallai_collapse`), and exact two-set Menger collapse
     (`mader_r2_menger_collapse`).
4. **Section 4 — Directed Vertex-Disjoint Cycle Packing, Contraction, & Arc-Dominated Digraphs:**
   - `HasDisjointDirCycles`, `dirCyclePackNum`, exact SCC decomposition
     (`dirCyclePackNum_eq_sum_sccs`), out-pruned arc contraction (`contractArcOutPruned`) with
     general `k`-cycle lifting (`hasDisjointDirCycles_of_contractArcOutPruned`), and digon-matching
     lower bounds (`hasDisjointDirCycles_of_digon_matching`).
   - Chordless (induced) directed cycle extraction (`exists_induced_dirCycle_of_dirCycle`),
     in-neighborhood induced cycle existence (`arcDominated_inNeighbors_has_induced_dirCycle`), and
     general arc-dominated oriented digraph cycle theorems
     (`arcDominated_disjoint_cycle_of_acyclic_or_induced`,
     `arcDominated_three_disjoint_of_no_arc_to_induced`).
-/

namespace DATG.Core.SPaths

open Finset
open scoped BigOperators Classical

open DATG.Core.BlossomMatching
open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity

/-! ## Section 1: Finite Simple Paths, `A`-Paths, & Partial-Involution Orbits -/

section SimplePathsAndOrbits

variable {V : Type*}

/-- A simple undirected path in `G` with at least one edge (`length ≥ 2`). -/
def IsSimplePath (G : SimpleGraph V) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧ 2 ≤ p.length

/-- An `A`-path in `G`: a simple path of length `≥ 2` whose two endpoints lie in `A` and whose
internal vertices all lie outside `A`. -/
def IsAPath (G : SimpleGraph V) (A : Finset V) (p : List V) : Prop :=
  ∃ hne : p ≠ [],
    p.Nodup ∧ p.IsChain G.Adj ∧ 2 ≤ p.length ∧
    p.head hne ∈ A ∧ p.getLast hne ∈ A ∧
    ∀ v ∈ p.tail.dropLast, v ∉ A

/-- `G` admits `k` pairwise vertex-disjoint `A`-paths. -/
def HasKDisjointAPaths (G : SimpleGraph V) (A : Finset V) (k : ℕ) : Prop :=
  ∃ P : Fin k → List V,
    (∀ i : Fin k, IsAPath G A (P i)) ∧
    ∀ i j : Fin k, i ≠ j → ∀ v : V, v ∈ P i → v ∉ P j

/-- Maximum number of pairwise vertex-disjoint `A`-paths in a finite simple graph `G`. -/
noncomputable def maxAPaths [Fintype V] (G : SimpleGraph V) (A : Finset V) : ℕ :=
  sSup {k : ℕ | HasKDisjointAPaths G A k}

/-- Gallai's dual objective `|X| + ∑_{K ∈ comp(G - X)} ⌊|K ∩ A| / 2⌋`. -/
noncomputable def gallaiBound [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A X : Finset V) : ℕ :=
  X.card + ∑ C : (deleteVerts G X).ConnectedComponent,
    ((compVerts (deleteVerts G X) C).filter fun x => x.1 ∈ A).card / 2

lemma isChain_reverse_simple {G : SimpleGraph V} {p : List V} (hc : p.IsChain G.Adj) :
    p.reverse.IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hc ⊢
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hstep := hc (p.length - 1 - (i + 1)) (by omega)
  have heq : p[p.length - 1 - (i + 1) + 1]'(by omega) = p[p.length - 1 - i]'(by omega) := by
    congr 1; omega
  rw [heq] at hstep
  exact hstep.symm

lemma tail_dropLast_reverse (p : List V) :
    p.reverse.tail.dropLast = (p.tail.dropLast).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have h1 : i < p.length - 1 - 1 := by simpa using hi1
    rw [List.getElem_dropLast, List.getElem_tail, List.getElem_reverse,
        List.getElem_reverse, List.getElem_dropLast, List.getElem_tail]
    congr 1
    simp only [List.length_dropLast, List.length_tail]
    omega

lemma mem_tail_dropLast_iff {p : List V} (hlen : 2 ≤ p.length) {v : V} :
    v ∈ p.tail.dropLast ↔
      ∃ (i : ℕ) (hi : i < p.length), 0 < i ∧ i + 1 < p.length ∧ p[i]'hi = v := by
  cases p with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      simp only [List.tail_cons, List.length_cons] at hlen ⊢
      constructor
      · intro hv
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hv
        have hj' : j < r.length := by
          simp only [List.length_dropLast, List.length_cons] at hj; omega
        have hget' : (b :: r)[j]'(by simp; omega) = v := by
          simpa [List.getElem_dropLast] using hget
        refine ⟨j + 1, by omega, by omega, by omega, ?_⟩
        simpa using hget'
      · rintro ⟨i, hi, hi0, hi1, hget⟩
        cases i with
        | zero => omega
        | succ j =>
          rw [List.mem_iff_getElem]
          refine ⟨j, by simp only [List.length_dropLast, List.length_cons]; omega, ?_⟩
          rw [List.getElem_dropLast]
          simpa using hget

lemma mem_path_iff_head_last_or_internal {p : List V} (hne : p ≠ []) (hlen : 2 ≤ p.length) {v : V} :
    v ∈ p ↔ v = p.head hne ∨ v = p.getLast hne ∨ v ∈ p.tail.dropLast := by
  constructor
  · intro hv
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hv
    by_cases h0 : i = 0
    · left
      subst h0
      rw [← hget, List.head_eq_getElem_zero]
    · by_cases hl : i + 1 = p.length
      · right; left
        rw [← hget, List.getLast_eq_getElem]
        congr 1; omega
      · right; right
        exact (mem_tail_dropLast_iff hlen).mpr ⟨i, hi, by omega, by omega, hget⟩
  · rintro (rfl | rfl | hint)
    · exact List.head_mem hne
    · exact List.getLast_mem hne
    · obtain ⟨i, hi, _, _, rfl⟩ := (mem_tail_dropLast_iff hlen).mp hint
      exact List.getElem_mem hi

lemma head_ne_getLast_of_nodup {p : List V} (hne : p ≠ []) (hnd : p.Nodup) (hlen : 2 ≤ p.length) :
    p.head hne ≠ p.getLast hne := by
  intro heq
  rw [List.head_eq_getElem_zero, List.getLast_eq_getElem] at heq
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hfin := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩) heq
  simp only [Fin.mk.injEq] at hfin
  omega

lemma isAPath_reverse {G : SimpleGraph V} {A : Finset V} {p : List V} (hp : IsAPath G A p) :
    IsAPath G A p.reverse := by
  rcases hp with ⟨hne, hnd, hch, hlen, hh, hl, hint⟩
  have hne' : p.reverse ≠ [] := by simpa using hne
  refine ⟨hne', List.nodup_reverse.mpr hnd, isChain_reverse_simple hch, by simpa using hlen, ?_, ?_, ?_⟩
  · simpa [List.head_reverse] using hl
  · simpa [List.getLast_reverse] using hh
  · intro v hv
    rw [tail_dropLast_reverse, List.mem_reverse] at hv
    exact hint v hv

lemma hasKDisjointAPaths_zero (G : SimpleGraph V) (A : Finset V) :
    HasKDisjointAPaths G A 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

lemma hasKDisjointAPaths_mono_k {G : SimpleGraph V} {A : Finset V} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : HasKDisjointAPaths G A k₂) : HasKDisjointAPaths G A k₁ := by
  obtain ⟨P, hP, hdisj⟩ := h
  refine ⟨fun i => P (Fin.castLE hle i), fun i => hP _, fun i j hij v hv => ?_⟩
  exact hdisj (Fin.castLE hle i) (Fin.castLE hle j)
    (fun heq => hij (Fin.castLE_injective hle heq)) v hv

lemma hasKDisjointAPaths_two_mul_le [Fintype V] {G : SimpleGraph V} {A : Finset V} {k : ℕ}
    (h : HasKDisjointAPaths G A k) : 2 * k ≤ A.card := by
  obtain ⟨P, hP, hdisj⟩ := h
  let ends : Fin k → Finset V := fun i =>
    {(P i).head (hP i).choose, (P i).getLast (hP i).choose}
  have hcard_each : ∀ i : Fin k, (ends i).card = 2 := fun i => by
    have hspec := (hP i).choose_spec
    exact Finset.card_pair (head_ne_getLast_of_nodup _ hspec.1 hspec.2.2.1)
  have hpw : Pairwise (fun i j : Fin k => Disjoint (ends i) (ends j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hvi hvj
    have h1 : v ∈ P i := hvi.elim (fun h => h ▸ List.head_mem _) (fun h => h ▸ List.getLast_mem _)
    have h2 : v ∈ P j := hvj.elim (fun h => h ▸ List.head_mem _) (fun h => h ▸ List.getLast_mem _)
    exact hdisj i j hij v h1 h2
  have hsub : Finset.univ.biUnion ends ⊆ A := by
    intro v hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    have hspec := (hP i).choose_spec
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hvi
    exact hvi.elim (fun h => h ▸ hspec.2.2.2.1) (fun h => h ▸ hspec.2.2.2.2.1)
  calc 2 * k = ∑ _i : Fin k, 2 := by simp [mul_comm]
    _ = ∑ i : Fin k, (ends i).card := Finset.sum_congr rfl fun i _ => (hcard_each i).symm
    _ = (Finset.univ.biUnion ends).card := (Finset.card_biUnion (fun i _ j _ hij => hpw hij)).symm
    _ ≤ A.card := Finset.card_le_card hsub

lemma bddAbove_hasKDisjointAPaths [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    BddAbove {k : ℕ | HasKDisjointAPaths G A k} :=
  ⟨A.card, fun k hk => by have := hasKDisjointAPaths_two_mul_le hk; omega⟩

theorem hasKDisjointAPaths_maxAPaths [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    HasKDisjointAPaths G A (maxAPaths G A) :=
  Nat.sSup_mem ⟨0, hasKDisjointAPaths_zero G A⟩ (bddAbove_hasKDisjointAPaths G A)

theorem hasKDisjointAPaths_iff_le_maxAPaths [Fintype V] (G : SimpleGraph V) (A : Finset V) (k : ℕ) :
    HasKDisjointAPaths G A k ↔ k ≤ maxAPaths G A :=
  ⟨fun hk => le_csSup (bddAbove_hasKDisjointAPaths G A) hk,
   fun hle => hasKDisjointAPaths_mono_k hle (hasKDisjointAPaths_maxAPaths G A)⟩

/-- Every simple path in `G` lies in a single connected component of `G`. -/
lemma isChain_same_comp {G : SimpleGraph V} :
    ∀ {p : List V}, p.IsChain G.Adj → ∀ u ∈ p, ∀ v ∈ p,
      G.connectedComponentMk u = G.connectedComponentMk v
  | [], _, _, hu, _, _ => by simp at hu
  | [a], _, u, hu, v, hv => by
    simp only [List.mem_singleton] at hu hv
    rw [hu, hv]
  | a :: b :: r, hch, u, hu, v, hv => by
    rw [List.isChain_cons_cons] at hch
    have hab : G.connectedComponentMk a = G.connectedComponentMk b :=
      SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hch.1)
    have ih := isChain_same_comp hch.2
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · rfl
    · exact hab.trans (ih b List.mem_cons_self v hv')
    · exact (ih u hu' b List.mem_cons_self).trans hab.symm
    · exact ih u hu' v hv'

/-! ### Deterministic Partial-Involution Orbit Engine -/

section PartialInvolutionOrbits

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Iterating a partial bijection `(f, g)` forward from a source `x` (`g x = none`) builds a
duplicate-free orbit ending at a sink (`f last = none`). -/
private def traceOrbitAux (f : α → Option α) : ℕ → α → List α
  | 0, x => [x]
  | n + 1, x =>
    match f x with
    | none => [x]
    | some y => x :: traceOrbitAux f n y

omit [Fintype α] [DecidableEq α] in
private lemma traceOrbitAux_ne_nil (f : α → Option α) (n : ℕ) (x : α) :
    traceOrbitAux f n x ≠ [] := by
  cases n with
  | zero => simp [traceOrbitAux]
  | succ m =>
    unfold traceOrbitAux
    cases f x <;> simp

omit [Fintype α] [DecidableEq α] in
private lemma traceOrbitAux_head (f : α → Option α) (n : ℕ) (x : α) :
    (traceOrbitAux f n x).head (traceOrbitAux_ne_nil f n x) = x := by
  cases n with
  | zero => rfl
  | succ m =>
    have h : ∀ o : Option α,
        ((match o with | none => [x] | some y => x :: traceOrbitAux f m y).head
          (by cases o <;> simp)) = x := fun o => by cases o <;> rfl
    exact h (f x)

omit [Fintype α] [DecidableEq α] in
private lemma traceOrbitAux_chain (f : α → Option α) :
    ∀ (n : ℕ) (x : α), (traceOrbitAux f n x).IsChain (fun a b => f a = some b)
  | 0, _ => List.isChain_singleton _
  | n + 1, x => by
    unfold traceOrbitAux
    cases hf : f x with
    | none => exact List.isChain_singleton _
    | some y =>
      dsimp only
      have ih := traceOrbitAux_chain f n y
      cases htr : traceOrbitAux f n y with
      | nil => exact (traceOrbitAux_ne_nil f n y htr).elim
      | cons z zs =>
        have hzy : z = y := by
          have := traceOrbitAux_head f n y
          simp [htr] at this
          exact this
        subst hzy
        rw [List.isChain_cons_cons]
        exact ⟨hf, htr ▸ ih⟩

omit [Fintype α] [DecidableEq α] in
private lemma traceOrbitAux_length_le (f : α → Option α) :
    ∀ (n : ℕ) (x : α), (traceOrbitAux f n x).length ≤ n + 1
  | 0, _ => by simp [traceOrbitAux]
  | n + 1, x => by
    unfold traceOrbitAux
    cases f x with
    | none => simp
    | some y =>
      have := traceOrbitAux_length_le f n y
      simp; omega

omit [Fintype α] [DecidableEq α] in
private lemma traceOrbitAux_getLast_none_of_lt (f : α → Option α) :
    ∀ (n : ℕ) (x : α), (traceOrbitAux f n x).length ≤ n →
      f ((traceOrbitAux f n x).getLast (traceOrbitAux_ne_nil f n x)) = none
  | 0, x, hle => by
    have : (traceOrbitAux f 0 x).length = 1 := rfl
    omega
  | n + 1, x, hle => by
    have hstep : ∀ (o : Option α), f x = o →
        (match o with | none => [x] | some y => x :: traceOrbitAux f n y).length ≤ n + 1 →
        f ((match o with | none => [x] | some y => x :: traceOrbitAux f n y).getLast
          (by cases o <;> simp)) = none := by
      intro o ho hlen
      cases o with
      | none => simpa using ho
      | some y =>
        simp only [List.length_cons] at hlen
        have hsub : (traceOrbitAux f n y).length ≤ n := by omega
        have ih := traceOrbitAux_getLast_none_of_lt f n y hsub
        simpa [List.getLast_cons (traceOrbitAux_ne_nil f n y)] using ih
    exact hstep (f x) rfl hle

omit [Fintype α] [DecidableEq α] in
/-- If `f` and `g` are mutual partial inverses, any chain of `f` starting at a source (`g x = none`)
is duplicate-free. -/
private lemma chain_nodup_of_source {f g : α → Option α}
    (hinv : ∀ a b : α, f a = some b ↔ g b = some a) :
    ∀ {l : List α} (hne : l ≠ []),
      l.IsChain (fun a b => f a = some b) → g (l.head hne) = none → l.Nodup := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | h k ih =>
    intro hne hch hsrc
    by_contra hnd
    obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split_list hnd
    cases l₁ with
    | nil =>
      simp only [List.nil_append] at hsrc hch
      have hsrc_a : g a = none := by simpa using hsrc
      have hpred : ∃ b : α, f b = some a := by
        have hch1 : (a :: l₂ ++ [a]).IsChain (fun x y => f x = some y) := by
          have : a :: l₂ ++ a :: l₃ = (a :: l₂ ++ [a]) ++ l₃ := by simp
          rw [this] at hch
          exact hch.left_of_append
        have hlen2 : 2 ≤ (a :: l₂ ++ [a]).length := by simp
        have hst := List.isChain_iff_getElem.mp hch1 ((a :: l₂ ++ [a]).length - 2) (by omega)
        have hlast : (a :: l₂ ++ [a])[(a :: l₂ ++ [a]).length - 2 + 1]'(by omega) = a := by
          have hidx : (a :: l₂ ++ [a]).length - 2 + 1 = (a :: l₂).length := by simp
          have hget : (a :: l₂ ++ [a])[(a :: l₂ ++ [a]).length - 2 + 1]'(by omega) =
              (a :: l₂ ++ [a])[(a :: l₂).length]'(by simp) := by congr 1
          rw [hget, List.getElem_append_right le_rfl]
          simp
        rw [hlast] at hst
        exact ⟨_, hst⟩
      obtain ⟨b, hb⟩ := hpred
      have hga := (hinv b a).mp hb
      rw [hsrc_a] at hga
      cases hga
    | cons x xs =>
      let full := (x :: xs) ++ a :: l₂ ++ a :: l₃
      let l' : List α := (x :: xs) ++ a :: l₂
      have hch_get := List.isChain_iff_getElem.mp hch
      have hlen_l' : l'.length = (x :: xs).length + (a :: l₂).length := by
        simp [l']; omega
      have hlen_full : full.length = l'.length + (a :: l₃).length := by
        simp [full, l', List.length_append]; omega
      have h1_lt : (x :: xs).length - 1 + 1 < full.length := by simp [full]
      have h2_lt : l'.length - 1 + 1 < full.length := by simp [full, l']
      have hp1 : f (full[(x :: xs).length - 1]'(by omega)) = some a := by
        have hst := hch_get ((x :: xs).length - 1) h1_lt
        have hget : full[(x :: xs).length - 1 + 1]'h1_lt = a := by
          have hidx : (x :: xs).length - 1 + 1 = (x :: xs).length := by simp
          have hg : full[(x :: xs).length - 1 + 1]'h1_lt = full[(x :: xs).length]'(by omega) := by congr 1
          rw [hg]
          simp [full, List.getElem_append_right]
        rwa [hget] at hst
      have hp2 : f (full[l'.length - 1]'(by omega)) = some a := by
        have hst := hch_get (l'.length - 1) h2_lt
        have hget : full[l'.length - 1 + 1]'h2_lt = a := by
          have hidx : l'.length - 1 + 1 = l'.length := by simp [l']
          have hg : full[l'.length - 1 + 1]'h2_lt = full[l'.length]'(by omega) := by congr 1
          rw [hg]
          have hsplit : full = l' ++ (a :: l₃) := by simp [full, l']
          simp [hsplit, List.getElem_append_right]
        rwa [hget] at hst
      have heq_pred : full[(x :: xs).length - 1]'(by omega) = full[l'.length - 1]'(by omega) :=
        Option.some.inj (((hinv _ a).mp hp1).symm.trans ((hinv _ a).mp hp2))
      have hl'_lt : l'.length < k := by rw [← hlen]; simp [l']
      have hl'_ne : l' ≠ [] := by simp [l']
      have hl'_ch : l'.IsChain (fun u v => f u = some v) := by
        have hsplit : (x :: xs) ++ a :: l₂ ++ a :: l₃ = l' ++ (a :: l₃) := by simp [l']
        rw [hsplit] at hch
        exact hch.left_of_append
      have hl'_src : g (l'.head hl'_ne) = none := by simpa [l'] using hsrc
      have hl'_nd : l'.Nodup := ih l'.length hl'_lt rfl hl'_ne hl'_ch hl'_src
      have hidx_ne : ((x :: xs).length - 1 : ℕ) ≠ l'.length - 1 := by simp [l']
      have hsplit : full = l' ++ (a :: l₃) := by simp [full, l']
      have hlt1 : (x :: xs).length - 1 < l'.length := by simp [l']
      have hlt2 : l'.length - 1 < l'.length := by simp [l']
      have hget1 : l'[(x :: xs).length - 1]'hlt1 = full[(x :: xs).length - 1]'(by omega) := by
        have hlt1' : (x :: xs).length - 1 < (l' ++ a :: l₃).length := by simp [l']
        have := List.getElem_append_left (as := l') (bs := a :: l₃) hlt1 (h' := hlt1')
        simpa [hsplit] using this.symm
      have hget2 : l'[l'.length - 1]'hlt2 = full[l'.length - 1]'(by omega) := by
        have hlt2' : l'.length - 1 < (l' ++ a :: l₃).length := by simp [l']
        have := List.getElem_append_left (as := l') (bs := a :: l₃) hlt2 (h' := hlt2')
        simpa [hsplit] using this.symm
      have hinj := List.nodup_iff_injective_getElem.mp hl'_nd
      have hfin := hinj (a₁ := ⟨(x :: xs).length - 1, hlt1⟩) (a₂ := ⟨l'.length - 1, hlt2⟩)
        (by dsimp only; rw [hget1, hget2, heq_pred])
      simp only [Fin.mk.injEq] at hfin
      exact hidx_ne hfin

/-- The full maximal forward orbit from `x` under `f`. -/
private def fullOrbit (f : α → Option α) (x : α) : List α :=
  traceOrbitAux f (Fintype.card α) x

private lemma fullOrbit_spec {f g : α → Option α}
    (hinv : ∀ a b : α, f a = some b ↔ g b = some a)
    (x : α) (hsrc : g x = none) :
    let o := fullOrbit f x
    ∃ hne : o ≠ [],
      o.Nodup ∧
      o.IsChain (fun a b => f a = some b) ∧
      o.head hne = x ∧
      f (o.getLast hne) = none := by
  intro o
  have hne : o ≠ [] := traceOrbitAux_ne_nil f (Fintype.card α) x
  have hch : o.IsChain (fun a b => f a = some b) := traceOrbitAux_chain f (Fintype.card α) x
  have hh : o.head hne = x := traceOrbitAux_head f (Fintype.card α) x
  have hnd : o.Nodup := chain_nodup_of_source hinv hne hch (hh.symm ▸ hsrc)
  have hlen : o.length ≤ Fintype.card α := by
    have := Finset.card_le_univ o.toFinset
    rwa [List.toFinset_card_of_nodup hnd] at this
  exact ⟨hne, hnd, hch, hh, traceOrbitAux_getLast_none_of_lt f (Fintype.card α) x hlen⟩

/-- Two forward chains of a partial bijection `(f, g)` starting from distinct sources (`g = none`)
are completely vertex-disjoint. -/
private lemma fullOrbit_disjoint {f g : α → Option α}
    (hinv : ∀ a b : α, f a = some b ↔ g b = some a)
    (x₁ x₂ : α) (hx₁ : g x₁ = none) (hx₂ : g x₂ = none) (hne : x₁ ≠ x₂) :
    ∀ z : α, z ∈ fullOrbit f x₁ → z ∉ fullOrbit f x₂ := by
  obtain ⟨hne₁, _, hch₁, hh₁, _⟩ := fullOrbit_spec hinv x₁ hx₁
  obtain ⟨hne₂, _, hch₂, hh₂, _⟩ := fullOrbit_spec hinv x₂ hx₂
  intro z hz₁ hz₂
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz₁
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hz₂
  -- Step backward `min i j` steps using `g` to reach a contradiction with `g x₁ = none` or `g x₂ = none`.
  have hback : ∀ d : ℕ, d ≤ i → d ≤ j →
      (fullOrbit f x₁)[i - d]'(by omega) = (fullOrbit f x₂)[j - d]'(by omega) := by
    intro d
    induction d with
    | zero => intro _ _; simpa using hget.symm
    | succ d ih =>
      intro hdi hdj
      have heq := ih (by omega) (by omega)
      have h1 : f ((fullOrbit f x₁)[i - (d + 1)]'(by omega)) =
          some ((fullOrbit f x₁)[i - d]'(by omega)) := by
        have hst := List.isChain_iff_getElem.mp hch₁ (i - (d + 1)) (by omega)
        have hge : (fullOrbit f x₁)[i - (d + 1) + 1]'(by omega) = (fullOrbit f x₁)[i - d]'(by omega) := by
          congr 1; omega
        rwa [hge] at hst
      have h2 : f ((fullOrbit f x₂)[j - (d + 1)]'(by omega)) =
          some ((fullOrbit f x₂)[j - d]'(by omega)) := by
        have hst := List.isChain_iff_getElem.mp hch₂ (j - (d + 1)) (by omega)
        have hge : (fullOrbit f x₂)[j - (d + 1) + 1]'(by omega) = (fullOrbit f x₂)[j - d]'(by omega) := by
          congr 1; omega
        rwa [hge] at hst
      rw [heq] at h1
      have hg1 := (hinv _ _).mp h1
      have hg2 := (hinv _ _).mp h2
      exact Option.some.inj (hg1.symm.trans hg2)
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h0 := hback i le_rfl (le_of_lt hij)
    simp only [Nat.sub_self] at h0
    have hhead : (fullOrbit f x₁)[0]'(by omega) = x₁ := by
      rw [← List.head_eq_getElem_zero hne₁, hh₁]
    rw [hhead] at h0
    have hstep := List.isChain_iff_getElem.mp hch₂ (j - i - 1) (by omega)
    have hge : (fullOrbit f x₂)[j - i - 1 + 1]'(by omega) = (fullOrbit f x₂)[j - i]'(by omega) := by
      congr 1; omega
    rw [hge, ← h0] at hstep
    have hg := (hinv _ _).mp hstep
    rw [hx₁] at hg
    cases hg
  · have h0 := hback i le_rfl le_rfl
    simp only [Nat.sub_self] at h0
    have hhead1 : (fullOrbit f x₁)[0]'(by omega) = x₁ := by
      rw [← List.head_eq_getElem_zero hne₁, hh₁]
    have hhead2 : (fullOrbit f x₂)[0]'(by omega) = x₂ := by
      rw [← List.head_eq_getElem_zero hne₂, hh₂]
    exact hne (hhead1.symm.trans (h0.trans hhead2))
  · have h0 := hback j (le_of_lt hji) le_rfl
    simp only [Nat.sub_self] at h0
    have hhead : (fullOrbit f x₂)[0]'(by omega) = x₂ := by
      rw [← List.head_eq_getElem_zero hne₂, hh₂]
    rw [hhead] at h0
    have hstep := List.isChain_iff_getElem.mp hch₁ (i - j - 1) (by omega)
    have hge : (fullOrbit f x₁)[i - j - 1 + 1]'(by omega) = (fullOrbit f x₁)[i - j]'(by omega) := by
      congr 1; omega
    rw [hge, h0] at hstep
    have hg := (hinv _ _).mp hstep
    rw [hx₂] at hg
    cases hg

/-- Reversal of a maximal forward chain from a source to a sink equals the maximal reverse chain. -/
private lemma fullOrbit_reverse_eq {f g : α → Option α}
    (hinv : ∀ a b : α, f a = some b ↔ g b = some a)
    (x : α) (hsrc : g x = none) :
    let o := fullOrbit f x
    let y := o.getLast (fullOrbit_spec hinv x hsrc).choose
    fullOrbit g y = o.reverse := by
  intro o y
  have hspec := fullOrbit_spec hinv x hsrc
  have hne : o ≠ [] := hspec.choose
  have hch : o.IsChain (fun a b => f a = some b) := hspec.choose_spec.2.1
  have hh : o.head hne = x := hspec.choose_spec.2.2.1
  have hsnk : f y = none := hspec.choose_spec.2.2.2
  have hinv_symm : ∀ a b : α, g a = some b ↔ f b = some a := fun a b => (hinv b a).symm
  have hspec' := fullOrbit_spec hinv_symm y hsnk
  have hne' : fullOrbit g y ≠ [] := hspec'.choose
  have hch' : (fullOrbit g y).IsChain (fun a b => g a = some b) := hspec'.choose_spec.2.1
  have hh' : (fullOrbit g y).head hne' = y := hspec'.choose_spec.2.2.1
  have hsnk' : g ((fullOrbit g y).getLast hne') = none := hspec'.choose_spec.2.2.2
  -- Prove two deterministic `g`-chains with the same head `y` and both ending at `g = none` are equal!
  have hrev_ch : o.reverse.IsChain (fun a b => g a = some b) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hstep := List.isChain_iff_getElem.mp hch (o.length - 1 - (i + 1)) (by omega)
    have hge : o[o.length - 1 - (i + 1) + 1]'(by omega) = o[o.length - 1 - i]'(by omega) := by
      congr 1; omega
    rw [hge] at hstep
    exact (hinv _ _).mp hstep
  have hdet : ∀ (l₁ l₂ : List α) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
      l₁.IsChain (fun a b => g a = some b) →
      l₂.IsChain (fun a b => g a = some b) →
      l₁.head h1 = l₂.head h2 →
      g (l₁.getLast h1) = none →
      g (l₂.getLast h2) = none →
      l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil => intro _ h1; exact (h1 rfl).elim
    | cons a t₁ ih =>
      intro l₂ _ h2 hc1 hc2 hhd hg1 hg2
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
            rw [List.isChain_cons_cons] at hc2
            simp only [List.getLast_singleton] at hg1
            rw [hg1] at hc2
            cases hc2.1
        | cons c₁ r₁ =>
          cases t₂ with
          | nil =>
            rw [List.isChain_cons_cons] at hc1
            simp only [List.getLast_singleton] at hg2
            rw [hg2] at hc1
            cases hc1.1
          | cons c₂ r₂ =>
            rw [List.isChain_cons_cons] at hc1 hc2
            have hc : c₁ = c₂ := Option.some.inj (hc1.1.symm.trans hc2.1)
            subst hc
            congr 1
            exact ih (c₁ :: r₂) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hc1.2 hc2.2 rfl
              (by simpa [List.getLast_cons (List.cons_ne_nil c₁ r₁)] using hg1)
              (by simpa [List.getLast_cons (List.cons_ne_nil c₁ r₂)] using hg2)
  exact hdet (fullOrbit g y) o.reverse hne' (by simpa using hne) hch' hrev_ch
    (by rw [hh', List.head_reverse]) hsnk'
    (by rw [List.getLast_reverse, hh]; exact hsrc)

omit [Fintype α] in
/-- A fixed-point-free involution `τ` on a finite set `S` splits `S` into `S.card / 2` disjoint
paired elements (actually `2 * k = S.card`!). -/
private lemma exists_pairs_of_fpf_involution {S : Finset α} {τ : α → α}
    (hmem : ∀ x ∈ S, τ x ∈ S) (hinv : ∀ x ∈ S, τ (τ x) = x) (hfpf : ∀ x ∈ S, τ x ≠ x) :
    ∃ R : Finset α, R ⊆ S ∧ 2 * R.card = S.card ∧
      ∀ x ∈ R, ∀ y ∈ R, τ x ≠ y := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hS : S = ∅
    · subst hS; exact ⟨∅, Finset.empty_subset _, by simp [← hn], by simp⟩
    · obtain ⟨a, haS⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hτaS : τ a ∈ S := hmem a haS
      have hne : τ a ≠ a := hfpf a haS
      let S' : Finset α := (S.erase a).erase (τ a)
      have hS'_sub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hS'_card : S'.card + 2 = S.card := by
        have h1 : τ a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne, hτaS⟩
        rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem haS]
        have hpos : 2 ≤ S.card := by
          have : ({a, τ a} : Finset α) ⊆ S := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            exact hz.elim (· ▸ haS) (· ▸ hτaS)
          have hc := Finset.card_le_card this
          rwa [Finset.card_pair hne.symm] at hc
        omega
      have hmem' : ∀ x ∈ S', τ x ∈ S' := by
        intro x hx
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hx2.2⟩⟩
        · intro heq
          have := congrArg τ heq
          rw [hinv x hx2.2, hinv a haS] at this
          exact hx2.1 this
        · intro heq
          have := congrArg τ heq
          rw [hinv x hx2.2] at this
          exact hx1.1 this
      obtain ⟨R', hR'sub, hR'card, hR'ind⟩ := ih S'.card (by omega)
        hmem' (fun x hx => hinv x (hS'_sub hx)) (fun x hx => hfpf x (hS'_sub hx)) rfl
      have ha_not_R' : a ∉ R' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hR'sub h)).2).1 rfl
      have hτa_not_R' : τ a ∉ R' := fun h => (Finset.mem_erase.mp (hR'sub h)).1 rfl
      refine ⟨insert a R', Finset.insert_subset haS (hR'sub.trans hS'_sub), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem ha_not_R']; omega
      · intro x hx y hy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hne
        · exact fun heq => hτa_not_R' (heq ▸ hy')
        · intro heq
          have := congrArg τ heq
          rw [hinv x (hS'_sub (hR'sub hx'))] at this
          exact hτa_not_R' (this ▸ hx')
        · exact hR'ind x hx' y hy'

end PartialInvolutionOrbits

end SimplePathsAndOrbits

/-! ## Section 2: Gallai's `A`-Paths Min-Max Theorem (1961) via Tutte–Berge -/

section GallaiAPaths

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Gallai Weak Duality:** for every `X ⊆ V`, `maxAPaths G A ≤ gallaiBound G A X`. -/
theorem gallai_aPaths_weak (G : SimpleGraph V) (A X : Finset V) :
    maxAPaths G A ≤ gallaiBound G A X := by
  obtain ⟨P, hP, hdisj⟩ := hasKDisjointAPaths_maxAPaths G A
  let k := maxAPaths G A
  let hitX : Finset (Fin k) := Finset.univ.filter fun i => ∃ v ∈ P i, v ∈ X
  let avoidX : Finset (Fin k) := Finset.univ.filter fun i => ∀ v ∈ P i, v ∉ X
  have hpart : k = hitX.card + avoidX.card := by
    have hu : hitX ∪ avoidX = Finset.univ := by
      ext i; simp only [hitX, avoidX, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      by_cases h : ∃ v ∈ P i, v ∈ X
      · exact Or.inl h
      · push Not at h; exact Or.inr h
    have hd : Disjoint hitX avoidX := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨v, hvP, hvX⟩ := (Finset.mem_filter.mp h1).2
      exact (Finset.mem_filter.mp h2).2 v hvP hvX
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
  -- Bound 1: `hitX.card ≤ X.card` by picking one vertex in `P i ∩ X` for each `i ∈ hitX`.
  have hhit_le : hitX.card ≤ X.card := by
    let pick : Fin k → V := fun i =>
      if h : ∃ v ∈ P i, v ∈ X then h.choose else (P i).head (hP i).choose
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      simp only [pick, h, ↓reduceDIte]
      exact h.choose_spec.2
    · intro i hi j hj heq
      have h1 := (Finset.mem_filter.mp hi).2
      have h2 := (Finset.mem_filter.mp hj).2
      simp only [pick, h1, h2, ↓reduceDIte] at heq
      by_contra hne
      exact hdisj i j hne h1.choose h1.choose_spec.1 (heq ▸ h2.choose_spec.1)
  -- Bound 2: every `i ∈ avoidX` lies in a single component `compOf i` of `G - X`, using 2 vertices of `C ∩ A`.
  let Gx := deleteVerts G X
  let compOf : ∀ i : Fin k, i ∈ avoidX → Gx.ConnectedComponent := fun i hi =>
    Gx.connectedComponentMk ⟨(P i).head (hP i).choose, (Finset.mem_filter.mp hi).2 _ (List.head_mem _)⟩
  have hmem_comp : ∀ (i : Fin k) (hi : i ∈ avoidX) (v : V) (hv : v ∈ P i),
      (⟨v, (Finset.mem_filter.mp hi).2 v hv⟩ : {x : V // x ∉ X}) ∈ compVerts Gx (compOf i hi) := by
    intro i hi v hv
    rw [mem_compVerts]
    have hav : ∀ w ∈ P i, w ∉ X := (Finset.mem_filter.mp hi).2
    let pLift : List {x : V // x ∉ X} := (P i).pmap (fun w hw => ⟨w, hw⟩) hav
    have hpLift_ch : pLift.IsChain Gx.Adj := by
      have hch := (hP i).choose_spec.2.1
      rw [List.isChain_iff_getElem] at hch ⊢
      intro idx hidx
      rw [List.length_pmap] at hidx
      have := hch idx hidx
      simpa [pLift, Gx] using this
    have hhead_in : (⟨(P i).head (hP i).choose, hav _ (List.head_mem _)⟩ : {x : V // x ∉ X}) ∈ pLift := by
      rw [List.mem_pmap]
      exact ⟨(P i).head (hP i).choose, List.head_mem _, rfl⟩
    have hv_in : (⟨v, hav v hv⟩ : {x : V // x ∉ X}) ∈ pLift := by
      rw [List.mem_pmap]
      exact ⟨v, hv, rfl⟩
    exact isChain_same_comp hpLift_ch _ hv_in _ hhead_in
  have havoid_le : avoidX.card ≤
      ∑ C : Gx.ConnectedComponent, ((compVerts Gx C).filter fun x => x.1 ∈ A).card / 2 := by
    let fib : Gx.ConnectedComponent → Finset (Fin k) := fun C =>
      avoidX.filter fun i => ∃ hi : i ∈ avoidX, compOf i hi = C
    have hsum_fib : avoidX.card = ∑ C : Gx.ConnectedComponent, (fib C).card := by
      have hbi : avoidX = Finset.univ.biUnion fib := by
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fib, Finset.mem_filter]
        exact ⟨fun hi => ⟨compOf i hi, hi, hi, rfl⟩, fun ⟨_, hi, _⟩ => hi⟩
      rw [hbi, Finset.card_biUnion]
      intro C₁ _ C₂ _ hne
      change Disjoint (fib C₁) (fib C₂)
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨_, hi1, hc1⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, hi2, hc2⟩ := Finset.mem_filter.mp h2
      exact hne (hc1.symm.trans hc2)
    rw [hsum_fib]
    refine Finset.sum_le_sum fun C _ => ?_
    -- Each `i ∈ fib C` contributes 2 distinct vertices in `(compVerts Gx C).filter (·.1 ∈ A)`.
    have h2le : 2 * (fib C).card ≤ ((compVerts Gx C).filter fun x => x.1 ∈ A).card := by
      let S : Fin k → Finset {x : V // x ∉ X} := fun i =>
        if hi : i ∈ avoidX then
          {⟨(P i).head (hP i).choose, (Finset.mem_filter.mp hi).2 _ (List.head_mem _)⟩,
           ⟨(P i).getLast (hP i).choose, (Finset.mem_filter.mp hi).2 _ (List.getLast_mem _)⟩}
        else ∅
      have hcard_S : ∀ i ∈ fib C, (S i).card = 2 := fun i hi => by
        have hia : i ∈ avoidX := (Finset.mem_filter.mp hi).1
        simp only [S, hia, ↓reduceDIte]
        have hspec := (hP i).choose_spec
        refine Finset.card_pair fun heq =>
          head_ne_getLast_of_nodup _ hspec.1 hspec.2.2.1 (congrArg Subtype.val heq)
      have hdisj_S : ∀ i ∈ fib C, ∀ j ∈ fib C, i ≠ j → Disjoint (S i) (S j) := by
        intro i hi j hj hne
        have hia : i ∈ avoidX := (Finset.mem_filter.mp hi).1
        have hja : j ∈ avoidX := (Finset.mem_filter.mp hj).1
        rw [Finset.disjoint_left]
        intro x hxi hxj
        simp only [S, hia, hja, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hxi hxj
        have h1 : x.1 ∈ P i := hxi.elim
          (fun h => by rw [congrArg Subtype.val h]; exact List.head_mem _)
          (fun h => by rw [congrArg Subtype.val h]; exact List.getLast_mem _)
        have h2 : x.1 ∈ P j := hxj.elim
          (fun h => by rw [congrArg Subtype.val h]; exact List.head_mem _)
          (fun h => by rw [congrArg Subtype.val h]; exact List.getLast_mem _)
        exact hdisj i j hne x.1 h1 h2
      have hsub_S : (fib C).biUnion S ⊆ (compVerts Gx C).filter fun x => x.1 ∈ A := by
        intro x hx
        obtain ⟨i, hif, hxi⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨hia, _, hcomp⟩ := Finset.mem_filter.mp hif
        simp only [S, hia, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hxi
        have hspec := (hP i).choose_spec
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rcases hxi with rfl | rfl
          · exact hcomp ▸ hmem_comp i hia _ (List.head_mem _)
          · exact hcomp ▸ hmem_comp i hia _ (List.getLast_mem _)
        · rcases hxi with rfl | rfl
          · exact hspec.2.2.2.1
          · exact hspec.2.2.2.2.1
      calc 2 * (fib C).card = ∑ _i ∈ fib C, 2 := by simp [mul_comm]
        _ = ∑ i ∈ fib C, (S i).card := Finset.sum_congr rfl fun i hi => (hcard_S i hi).symm
        _ = ((fib C).biUnion S).card := (Finset.card_biUnion hdisj_S).symm
        _ ≤ ((compVerts Gx C).filter fun x => x.1 ∈ A).card := Finset.card_le_card hsub_S
    omega
  unfold gallaiBound
  change k ≤ X.card + ∑ C : Gx.ConnectedComponent, ((compVerts Gx C).filter fun x => x.1 ∈ A).card / 2
  omega

/-- Helper: exact equivalence between Tutte–Berge odd-component count and floor-half component sum:
`Fintype.card W + U.card = 2 * (U.card + ∑ C, |C|/2) + oddComponents (deleteVerts H U)`. -/
private lemma tutte_berge_floor_identity {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (U : Finset W) :
    Fintype.card W + U.card =
      2 * (U.card + ∑ C : (deleteVerts H U).ConnectedComponent,
        (compVerts (deleteVerts H U) C).card / 2) +
      oddComponents (deleteVerts H U) := by
  have hsum := sum_compVerts_card (deleteVerts H U)
  have hdel := card_vertDel U
  have hle : U.card ≤ Fintype.card W := Finset.card_le_univ U
  have hdiv : ∑ C : (deleteVerts H U).ConnectedComponent, (compVerts (deleteVerts H U) C).card =
      2 * (∑ C : (deleteVerts H U).ConnectedComponent, (compVerts (deleteVerts H U) C).card / 2) +
      oddComponents (deleteVerts H U) := by
    rw [Finset.mul_sum, oddComponents, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases ho : Odd (compVerts (deleteVerts H U) C).card
    · simp only [ho, ↓reduceIte]
      have hmod := Nat.odd_iff.mp ho
      omega
    · simp only [ho, ↓reduceIte]
      have hmod := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
      omega
  omega

/-- Vertex type of the true-twin doubling graph for `(G, A)`: one copy of `V` plus a twin copy
of every vertex outside `A`. -/
abbrev TwinVert (V : Type*) (A : Finset V) : Type _ :=
  V ⊕ {v : V // v ∉ A}

/-- Projection from `TwinVert V A` down to `V`. -/
def twinProj {A : Finset V} : TwinVert V A → V
  | Sum.inl v => v
  | Sum.inr x => x.1

/-- True-twin doubling graph `Gt(G, A)`: distinct vertices `x, y` are adjacent iff they are twins
(`twinProj x = twinProj y`) or their projections are adjacent in `G`. -/
def twinGraph (G : SimpleGraph V) (A : Finset V) : SimpleGraph (TwinVert V A) where
  Adj x y := x ≠ y ∧ (twinProj x = twinProj y ∨ G.Adj (twinProj x) (twinProj y))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun e => Or.inl e.symm) (fun a => Or.inr a.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Twin involution on vertices of `TwinVert V A` whose projection lies outside `A`. -/
def twinOf (A : Finset V) : TwinVert V A → Option (TwinVert V A)
  | Sum.inl v => if h : v ∉ A then some (Sum.inr ⟨v, h⟩) else none
  | Sum.inr x => some (Sum.inl x.1)

omit [Fintype V] in
private lemma twinOf_symm {A : Finset V} {x y : TwinVert V A} :
    twinOf A x = some y ↔ twinOf A y = some x := by
  cases x with
  | inl u =>
    cases y with
    | inl v => simp only [twinOf]; split_ifs <;> simp
    | inr w =>
      simp only [twinOf]
      by_cases hu : u ∉ A
      · simp only [hu, Option.some.injEq]
        exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
      · simp only [hu, dite_false, reduceCtorEq, false_iff, Option.some.injEq]
        intro h; cases h; exact hu w.2
  | inr w =>
    cases y with
    | inl u =>
      simp only [twinOf]
      by_cases hu : u ∉ A
      · simp only [hu, Option.some.injEq]
        exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
      · simp only [hu, dite_false, Option.some.injEq, reduceCtorEq, iff_false]
        intro h; cases h; exact hu w.2
    | inr w' => simp [twinOf]

omit [Fintype V] in
private lemma twinOf_none_iff {A : Finset V} {x : TwinVert V A} :
    twinOf A x = none ↔ ∃ a ∈ A, x = Sum.inl a := by
  cases x with
  | inl v =>
    simp only [twinOf]
    by_cases hv : v ∉ A
    · simp [hv]
    · push Not at hv; simp [hv]
  | inr w => simp [twinOf]

omit [Fintype V] in
private lemma twinOf_proj_and_ne {A : Finset V} {x y : TwinVert V A} (h : twinOf A x = some y) :
    twinProj x = twinProj y ∧ x ≠ y := by
  cases x with
  | inl v =>
    simp only [twinOf] at h
    split_ifs at h with hv
    · cases h; exact ⟨rfl, by simp⟩
  | inr w =>
    simp only [twinOf, Option.some.injEq] at h
    subst h; exact ⟨rfl, by simp⟩

/-- Removing one vertex of a half-deleted twin pair from `U ⊆ TwinVert V A` does not increase
the Tutte–Berge objective `|U| + ∑_C ⌊|C|/2⌋`. -/
private lemma twinGraph_erase_half_twin_le (G : SimpleGraph V) (A : Finset V)
    (U : Finset (TwinVert V A)) {x y : TwinVert V A}
    (htwin : twinOf A x = some y) (hxU : x ∈ U) (hyU : y ∉ U) :
    let Gt := twinGraph G A
    (U.erase x).card + ∑ C : (deleteVerts Gt (U.erase x)).ConnectedComponent,
        (compVerts (deleteVerts Gt (U.erase x)) C).card / 2 ≤
      U.card + ∑ C : (deleteVerts Gt U).ConnectedComponent,
        (compVerts (deleteVerts Gt U) C).card / 2 := by
  intro Gt
  let U' := U.erase x
  let G₁ := deleteVerts Gt U
  let G₂ := deleteVerts Gt U'
  have ⟨hproj, hne_xy⟩ := twinOf_proj_and_ne htwin
  have hx_not_U' : x ∉ U' := Finset.notMem_erase x U
  have hy_not_U' : y ∉ U' := fun h => hyU (Finset.mem_of_mem_erase h)
  have hadj_xy : Gt.Adj x y := ⟨hne_xy, Or.inl hproj⟩
  -- Inclusion `inc : {z // z ∉ U} → {z // z ∉ U'}` induces a bijection on connected components!
  let inc : {z : TwinVert V A // z ∉ U} → {z : TwinVert V A // z ∉ U'} :=
    fun z => ⟨z.1, fun h => z.2 (Finset.mem_of_mem_erase h)⟩
  let hom : G₁ →g G₂ := ⟨inc, fun h => h⟩
  let C_y : G₁.ConnectedComponent := G₁.connectedComponentMk ⟨y, hyU⟩
  -- `x` and `y` lie in the same component of `G₂`, and any walk in `G₂` can bypass `x` via `y`!
  have hreach_iff : ∀ a b : {z : TwinVert V A // z ∉ U},
      G₂.Reachable (inc a) (inc b) ↔ G₁.Reachable a b := by
    intro a b
    constructor
    · intro hr
      -- Replace every occurrence of `x` in a walk of `G₂` by `y`!
      obtain ⟨w⟩ := hr
      have hwalk : ∀ {p q : {z : TwinVert V A // z ∉ U'}}, G₂.Walk p q →
          ∀ (p' q' : {z : TwinVert V A // z ∉ U}),
            (p.1 = p'.1 ∨ (p.1 = x ∧ p'.1 = y)) →
            (q.1 = q'.1 ∨ (q.1 = x ∧ q'.1 = y)) →
            G₁.Reachable p' q' := by
        intro p q walk
        induction walk with
        | nil =>
          intro p' q' hp hq
          rcases hp with h1 | ⟨h1, h2⟩ <;> rcases hq with h3 | ⟨h3, h4⟩
          · have : p' = q' := Subtype.ext (h1.symm.trans h3); subst this; exact SimpleGraph.Reachable.refl _
          · exact False.elim (p'.2 (h1.symm.trans h3 ▸ hxU))
          · exact False.elim (q'.2 (h3.symm.trans h1 ▸ hxU))
          · have : p' = q' := Subtype.ext (h2.trans h4.symm); subst this; exact SimpleGraph.Reachable.refl _
        | @cons u v w hadj rest ih =>
          intro p' q' hp hq
          have h2 : twinProj u.1 = twinProj v.1 ∨ G.Adj (twinProj u.1) (twinProj v.1) := hadj.2
          by_cases hvx : v.1 = x
          · have hrest := ih ⟨y, hyU⟩ q' (Or.inr ⟨hvx, rfl⟩) hq
            rcases hp with hup | ⟨hux, hpy⟩
            · by_cases hpy' : p'.1 = y
              · have : p' = ⟨y, hyU⟩ := Subtype.ext hpy'; subst this; exact hrest
              · have hadj1 : G₁.Adj p' ⟨y, hyU⟩ := by
                  refine ⟨fun heq => hpy' heq, ?_⟩
                  change twinProj p'.1 = twinProj y ∨ G.Adj (twinProj p'.1) (twinProj y)
                  rw [hup, hvx, hproj] at h2
                  exact h2
                exact (SimpleGraph.Adj.reachable hadj1).trans hrest
            · have : p' = ⟨y, hyU⟩ := Subtype.ext hpy; subst this; exact hrest
          · have hvU : v.1 ∉ U := fun h => v.2 (Finset.mem_erase.mpr ⟨hvx, h⟩)
            have hrest := ih ⟨v.1, hvU⟩ q' (Or.inl rfl) hq
            rcases hp with hup | ⟨hux, hpy⟩
            · have hadj1 : G₁.Adj p' ⟨v.1, hvU⟩ := by
                refine ⟨fun heq => hadj.1 (hup.trans heq), ?_⟩
                change twinProj p'.1 = twinProj v.1 ∨ G.Adj (twinProj p'.1) (twinProj v.1)
                rw [hup] at h2; exact h2
              exact (SimpleGraph.Adj.reachable hadj1).trans hrest
            · by_cases hvy : v.1 = y
              · have : (⟨v.1, hvU⟩ : {z : TwinVert V A // z ∉ U}) = p' :=
                  Subtype.ext (hvy.trans hpy.symm)
                rw [← this]; exact hrest
              · have hadj1 : G₁.Adj p' ⟨v.1, hvU⟩ := by
                  refine ⟨fun heq => hvy (heq.symm.trans hpy), ?_⟩
                  change twinProj p'.1 = twinProj v.1 ∨ G.Adj (twinProj p'.1) (twinProj v.1)
                  rw [hux, hproj, ← hpy] at h2; exact h2
                exact (SimpleGraph.Adj.reachable hadj1).trans hrest
      exact hwalk w a b (Or.inl rfl) (Or.inl rfl)
    · exact fun hr => hr.map hom
  -- Therefore `map hom : G₁.ConnectedComponent → G₂.ConnectedComponent` is a bijection!
  have hmap_inj : Function.Injective (SimpleGraph.ConnectedComponent.map hom) := by
    intro C₁ C₂ heq
    obtain ⟨a, rfl⟩ := C₁.exists_rep
    obtain ⟨b, rfl⟩ := C₂.exists_rep
    exact SimpleGraph.ConnectedComponent.sound ((hreach_iff a b).mp
      (SimpleGraph.ConnectedComponent.exact heq))
  have hmap_surj : Function.Surjective (SimpleGraph.ConnectedComponent.map hom) := by
    intro D
    obtain ⟨z, rfl⟩ := D.exists_rep
    by_cases hzx : z.1 = x
    · refine ⟨C_y, ?_⟩
      apply SimpleGraph.ConnectedComponent.sound
      exact SimpleGraph.Adj.reachable (show G₂.Adj (inc ⟨y, hyU⟩) z from by
        change Gt.Adj y z.1; rw [hzx]; exact hadj_xy.symm)
    · have hzU : z.1 ∉ U := fun h => z.2 (Finset.mem_erase.mpr ⟨hzx, h⟩)
      exact ⟨G₁.connectedComponentMk ⟨z.1, hzU⟩, rfl⟩
  let eC : G₁.ConnectedComponent ≃ G₂.ConnectedComponent :=
    Equiv.ofBijective _ ⟨hmap_inj, hmap_surj⟩
  -- For each `C : G₁.ConnectedComponent`, compare `|compVerts G₂ (eC C)|` with `|compVerts G₁ C|`.
  have hcard_C : ∀ C : G₁.ConnectedComponent,
      (compVerts G₂ (eC C)).card = (compVerts G₁ C).card + if C = C_y then 1 else 0 := by
    intro C
    let img := (compVerts G₁ C).image inc
    have himg_card : img.card = (compVerts G₁ C).card :=
      Finset.card_image_of_injective _ fun a b h =>
        Subtype.ext (congrArg (Subtype.val : {w : TwinVert V A // w ∉ U'} → TwinVert V A) h)
    have hx_not_img : (⟨x, hx_not_U'⟩ : {z : TwinVert V A // z ∉ U'}) ∉ img := by
      intro hx
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
      exact a.2 (congrArg (Subtype.val : {w : TwinVert V A // w ∉ U'} → TwinVert V A) ha ▸ hxU)
    have hcomp_eq : compVerts G₂ (eC C) =
        if C = C_y then insert ⟨x, hx_not_U'⟩ img else img := by
      ext z
      by_cases hzx : z.1 = x
      · have hz_eq : z = ⟨x, hx_not_U'⟩ := Subtype.ext hzx
        subst hz_eq
        have hcomp_x : G₂.connectedComponentMk ⟨x, hx_not_U'⟩ = eC C_y :=
          SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj_xy)
        by_cases hCC : C = C_y
        · subst hCC; simp [mem_compVerts, hcomp_x]
        · simp only [hCC, ↓reduceIte, mem_compVerts, hcomp_x]
          exact ⟨fun h => False.elim (hCC (eC.injective h.symm)), fun h => False.elim (hx_not_img h)⟩
      · have hzU : z.1 ∉ U := fun h => z.2 (Finset.mem_erase.mpr ⟨hzx, h⟩)
        have hmem_img : z ∈ img ↔ (⟨z.1, hzU⟩ : {w : TwinVert V A // w ∉ U}) ∈ compVerts G₁ C := by
          simp only [img, Finset.mem_image]
          exact ⟨fun ⟨a, ha, heq⟩ => by
            have : a = ⟨z.1, hzU⟩ :=
              Subtype.ext (congrArg (Subtype.val : {w : TwinVert V A // w ∉ U'} → TwinVert V A) heq)
            rwa [← this],
            fun hz1 => ⟨⟨z.1, hzU⟩, hz1, Subtype.ext rfl⟩⟩
        have hmem_G2 : z ∈ compVerts G₂ (eC C) ↔ (⟨z.1, hzU⟩ : {w : TwinVert V A // w ∉ U}) ∈ compVerts G₁ C := by
          rw [mem_compVerts, mem_compVerts]
          change eC (G₁.connectedComponentMk ⟨z.1, hzU⟩) = eC C ↔ _
          exact eC.injective.eq_iff
        by_cases hCC : C = C_y
        · subst hCC
          simp only [↓reduceIte, Finset.mem_insert]
          rw [hmem_G2, hmem_img]
          exact ⟨Or.inr, fun h => h.elim (fun heq => False.elim (hzx (congrArg Subtype.val heq))) id⟩
        · simp only [hCC, ↓reduceIte, hmem_G2, hmem_img]
    rw [hcomp_eq]
    by_cases hCC : C = C_y
    · simp only [hCC, ↓reduceIte, Finset.card_insert_of_notMem hx_not_img, himg_card]
    · simp only [hCC, ↓reduceIte, add_zero, himg_card]
  have hsum_eq : ∑ D : G₂.ConnectedComponent, (compVerts G₂ D).card / 2 =
      ∑ C : G₁.ConnectedComponent, ((compVerts G₁ C).card + if C = C_y then 1 else 0) / 2 := by
    rw [← Equiv.sum_comp eC]
    exact Finset.sum_congr rfl fun C _ => by rw [hcard_C C]
  rw [hsum_eq, Finset.card_erase_of_mem hxU]
  have hU_pos : 1 ≤ U.card := Finset.card_pos.mpr ⟨x, hxU⟩
  have hdiff : ∑ C : G₁.ConnectedComponent, ((compVerts G₁ C).card + if C = C_y then 1 else 0) / 2 ≤
      (∑ C : G₁.ConnectedComponent, (compVerts G₁ C).card / 2) + 1 := by
    have hsplit : ∀ C : G₁.ConnectedComponent,
        ((compVerts G₁ C).card + if C = C_y then 1 else 0) / 2 ≤
          (compVerts G₁ C).card / 2 + if C = C_y then 1 else 0 := fun C => by
      split_ifs <;> omega
    calc ∑ C : G₁.ConnectedComponent, ((compVerts G₁ C).card + if C = C_y then 1 else 0) / 2
        ≤ ∑ C : G₁.ConnectedComponent, ((compVerts G₁ C).card / 2 + if C = C_y then 1 else 0) :=
          Finset.sum_le_sum fun C _ => hsplit C
      _ = (∑ C : G₁.ConnectedComponent, (compVerts G₁ C).card / 2) +
          ∑ C : G₁.ConnectedComponent, (if C = C_y then 1 else 0) := Finset.sum_add_distrib
      _ = (∑ C : G₁.ConnectedComponent, (compVerts G₁ C).card / 2) + 1 := by simp
  change U.card - 1 + ∑ C : G₁.ConnectedComponent, ((compVerts G₁ C).card + if C = C_y then 1 else 0) / 2 ≤
      U.card + ∑ C : G₁.ConnectedComponent, (compVerts G₁ C).card / 2
  omega

/-- Extract `k` pairwise vertex-disjoint `A`-paths in `G` from any matching `M` of `twinGraph G A`
of size `|V \ A| + k`. -/
private lemma hasKDisjointAPaths_of_twinMatching (G : SimpleGraph V) (A : Finset V)
    {M : Finset (Sym2 (TwinVert V A))} (hM : IsMatching (twinGraph G A) M)
    {k : ℕ} (hcard : (Finset.univ \ A).card + k ≤ M.card) :
    HasKDisjointAPaths G A k := by
  let Gt := twinGraph G A
  -- Partial involution for `M`: `partnerM x = some y ↔ s(x, y) ∈ M`.
  let partnerM : TwinVert V A → Option (TwinVert V A) := fun x =>
    if h : IsCovered M x then some (hM.exists_partner h).choose else none
  have hpartnerM_iff : ∀ x y : TwinVert V A, partnerM x = some y ↔ s(x, y) ∈ M := by
    intro x y
    constructor
    · intro h
      dsimp only [partnerM] at h
      split_ifs at h with hc
      · cases h; exact (hM.exists_partner hc).choose_spec.1
    · intro hxy
      have hc : IsCovered M x := ⟨s(x, y), hxy, Sym2.mem_mk_left x y⟩
      dsimp only [partnerM]
      simp only [hc, ↓reduceDIte, Option.some.injEq]
      exact ((hM.exists_partner hc).choose_spec.2 y hxy).symm
  have hpartnerM_symm : ∀ x y : TwinVert V A, partnerM x = some y ↔ partnerM y = some x := by
    intro x y; rw [hpartnerM_iff, hpartnerM_iff, Sym2.eq_swap]
  have hpartnerM_none : ∀ x : TwinVert V A, partnerM x = none ↔ ¬IsCovered M x := by
    intro x
    dsimp only [partnerM]
    by_cases hc : IsCovered M x <;> simp [hc]
  -- Define mutual partial inverses `f, g` on `TwinVert V A × Bool`.
  -- `f (x, true) = (partnerM x).map (·, false)`; `f (x, false) = (twinOf A x).map (·, true)`.
  let f : TwinVert V A × Bool → Option (TwinVert V A × Bool)
    | (x, true) => (partnerM x).map (·, false)
    | (x, false) => (twinOf A x).map (·, true)
  let g : TwinVert V A × Bool → Option (TwinVert V A × Bool)
    | (x, true) => (twinOf A x).map (·, false)
    | (x, false) => (partnerM x).map (·, true)
  have hinv : ∀ p q : TwinVert V A × Bool, f p = some q ↔ g q = some p := by
    rintro ⟨x, bx⟩ ⟨y, by_⟩
    cases bx <;> cases by_ <;> simp only [f, g, Option.map_eq_some_iff]
    · exact ⟨fun ⟨_, _, h⟩ => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
    · constructor
      · rintro ⟨z, hz, h⟩; cases h; exact ⟨x, twinOf_symm.mp hz, rfl⟩
      · rintro ⟨z, hz, h⟩; cases h; exact ⟨y, twinOf_symm.mpr hz, rfl⟩
    · constructor
      · rintro ⟨z, hz, h⟩; cases h; exact ⟨x, (hpartnerM_symm x y).mp hz, rfl⟩
      · rintro ⟨z, hz, h⟩; cases h; exact ⟨y, (hpartnerM_symm y x).mp hz, rfl⟩
    · exact ⟨fun ⟨_, _, h⟩ => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
  -- Sources for `g` with `b = true` are `(Sum.inl a, true)` for `a ∈ A`.
  have hsrc_A : ∀ a ∈ A, g (Sum.inl a, true) = none := fun a ha => by
    simp only [g, Option.map_eq_none_iff, twinOf_none_iff]
    exact ⟨a, ha, rfl⟩
  -- Define `AM` (covered vertices of `A`) and `UB` (uncovered non-`A` vertices of `TwinVert V A`).
  let AM : Finset V := A.filter fun a => IsCovered M (Sum.inl a)
  let UB : Finset (TwinVert V A) :=
    Finset.univ.filter fun x => (twinProj x ∉ A) ∧ ¬IsCovered M x
  -- Counting identity: `|AM| - |UB| = 2 * (|M| - |V \ A|) ≥ 2 * k`.
  have hcount : 2 * k + UB.card ≤ AM.card := by
    have hcov_card := hM.card_coveredVerts
    have hV_card : Fintype.card (TwinVert V A) = A.card + 2 * (Finset.univ \ A).card := by
      rw [Fintype.card_sum, Fintype.card_subtype]
      have h1 : (Finset.univ.filter fun v : V => v ∉ A) = Finset.univ \ A := by ext v; simp
      rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
      have hle : A.card ≤ Fintype.card V := Finset.card_le_univ A
      omega
    -- Partition `coveredVerts M` into `{Sum.inl a | a ∈ AM}` and `nonA \ UB`.
    let covA : Finset (TwinVert V A) := AM.image Sum.inl
    let nonA : Finset (TwinVert V A) := Finset.univ.filter fun x => twinProj x ∉ A
    have hnonA_card : nonA.card = 2 * (Finset.univ \ A).card := by
      have hdisj : Disjoint (A.image Sum.inl : Finset (TwinVert V A)) nonA := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
        exact (Finset.mem_filter.mp h2).2 ha
      have hunion : (A.image Sum.inl : Finset (TwinVert V A)) ∪ nonA = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_image, nonA, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        cases x with
        | inl v =>
          by_cases hv : v ∈ A
          · exact Or.inl ⟨v, hv, rfl⟩
          · exact Or.inr hv
        | inr w => exact Or.inr w.2
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Finset.card_image_of_injective _ Sum.inl_injective, hV_card] at hsum
      omega
    have hcov_part : coveredVerts M = covA ∪ (nonA \ UB) := by
      ext x
      simp only [coveredVerts, covA, AM, nonA, UB, Finset.mem_union, Finset.mem_image,
        Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      cases x with
      | inl v =>
        by_cases hv : v ∈ A
        · constructor
          · intro hc; exact Or.inl ⟨v, ⟨hv, hc⟩, rfl⟩
          · rintro (⟨a, ⟨_, hc⟩, heq⟩ | ⟨hnot, _⟩)
            · cases heq; exact hc
            · exact False.elim (hnot hv)
        · constructor
          · intro hc; exact Or.inr ⟨hv, fun h => h.2 hc⟩
          · rintro (⟨a, ⟨ha, _⟩, heq⟩ | ⟨_, hnot⟩)
            · cases heq; exact False.elim (hv ha)
            · by_contra hnc; exact hnot ⟨hv, hnc⟩
      | inr w =>
        have hw : w.1 ∉ A := w.2
        constructor
        · intro hc; exact Or.inr ⟨hw, fun h => h.2 hc⟩
        · rintro (⟨_, _, heq⟩ | ⟨_, hnot⟩)
          · cases heq
          · by_contra hnc; exact hnot ⟨hw, hnc⟩
    have hdisj_cov : Disjoint covA (nonA \ UB) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_filter.mp ha).1
    have hUB_sub : UB ⊆ nonA := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
    have hcovA_card : covA.card = AM.card := Finset.card_image_of_injective _ Sum.inl_injective
    have hUB_le : UB.card ≤ nonA.card := Finset.card_le_card hUB_sub
    have hcov_eq := congrArg Finset.card hcov_part
    rw [hcov_card, Finset.card_union_of_disjoint hdisj_cov, hcovA_card,
        Finset.card_sdiff_of_subset hUB_sub, hnonA_card] at hcov_eq
    omega
  -- Map each `a ∈ AM` to the last element `endOf a` of `fullOrbit f (Sum.inl a, true)`.
  let endOf : V → TwinVert V A × Bool := fun a =>
    (fullOrbit f (Sum.inl a, true)).getLast (traceOrbitAux_ne_nil f _ _)
  -- Classify `endOf a` for `a ∈ AM`: either `(Sum.inl a', false)` with `a' ∈ AM \ {a}`, or `(u, true)` with `u ∈ UB`.
  have hendOf_class : ∀ a ∈ AM,
      (∃ a' ∈ AM, a' ≠ a ∧ endOf a = (Sum.inl a', false)) ∨
      (∃ u ∈ UB, endOf a = (u, true)) := by
    intro a haAM
    have haA : a ∈ A := (Finset.mem_filter.mp haAM).1
    have haCov : IsCovered M (Sum.inl a) := (Finset.mem_filter.mp haAM).2
    have hspec := fullOrbit_spec hinv (Sum.inl a, true) (hsrc_A a haA)
    have hne := hspec.choose
    have hnd := hspec.choose_spec.1
    have hch := hspec.choose_spec.2.1
    have hh := hspec.choose_spec.2.2.1
    have hsnk := hspec.choose_spec.2.2.2
    -- Length of `fullOrbit f (Sum.inl a, true)` is `≥ 2` since `a` is covered by `M`.
    have hlen2 : 2 ≤ (fullOrbit f (Sum.inl a, true)).length := by
      by_contra hlt
      have hlen1 : (fullOrbit f (Sum.inl a, true)).length = 1 := by
        have hpos : 0 < (fullOrbit f (Sum.inl a, true)).length := List.length_pos_of_ne_nil hne
        omega
      have hlast_eq : (fullOrbit f (Sum.inl a, true)).getLast hne = (Sum.inl a, true) := by
        rw [List.getLast_eq_getElem]
        have hidx : (fullOrbit f (Sum.inl a, true))[(fullOrbit f (Sum.inl a, true)).length - 1]'(by omega) =
            (fullOrbit f (Sum.inl a, true))[0]'(by omega) := by congr 1; omega
        rw [hidx, ← List.head_eq_getElem_zero hne, hh]
      rw [hlast_eq] at hsnk
      simp only [f, Option.map_eq_none_iff, hpartnerM_none] at hsnk
      exact hsnk haCov
    cases he : endOf a with
    | mk u bu =>
      cases bu with
      | false =>
        have hsnk' : f (u, false) = none := he ▸ hsnk
        simp only [f, Option.map_eq_none_iff, twinOf_none_iff] at hsnk'
        obtain ⟨a', ha'A, rfl⟩ := hsnk'
        -- Predecessor of `(Sum.inl a', false)` gives an `M`-edge covering `Sum.inl a'`.
        have hstep := List.isChain_iff_getElem.mp hch ((fullOrbit f (Sum.inl a, true)).length - 2) (by omega)
        have hlast_g : (fullOrbit f (Sum.inl a, true))[(fullOrbit f (Sum.inl a, true)).length - 2 + 1]'(by omega) =
            (Sum.inl a', false) := by
          have hidx : (fullOrbit f (Sum.inl a, true))[(fullOrbit f (Sum.inl a, true)).length - 2 + 1]'(by omega) =
              (fullOrbit f (Sum.inl a, true))[(fullOrbit f (Sum.inl a, true)).length - 1]'(by omega) := by
            congr 1; omega
          rw [hidx, ← List.getLast_eq_getElem hne]
          exact he
        rw [hlast_g] at hstep
        have hg := (hinv _ _).mp hstep
        simp only [g, Option.map_eq_some_iff] at hg
        obtain ⟨z, hz, _⟩ := hg
        have ha'Cov : IsCovered M (Sum.inl a') := ⟨s(Sum.inl a', z), (hpartnerM_iff _ _).mp hz, Sym2.mem_mk_left _ _⟩
        have ha'_ne : a' ≠ a := by
          intro hEq
          subst a'
          have h0 : (fullOrbit f (Sum.inl a, true))[0]'(by omega) = (Sum.inl a, true) := by
            rw [← List.head_eq_getElem_zero hne, hh]
          -- Wait: `(z, true)` vs `(z₀, false)` — they have opposite `Bool`s!
          -- So `z = z₀` means `fullOrbit` contains BOTH `(z, false)` and `(z, true)`!
          -- Walk backward from `(z, true)`: its `g`-predecessor is `(twinOf z, false)`!
          -- Wait: since `a ∈ A` and `s(Sum.inl a, z) ∈ M`, `z ≠ Sum.inl a`!
          -- Actually, in `f`, `b` flips at every step, so `len` is even (`(a, true)` at idx 0, `(a, false)` at odd idx `2m+1`).
          -- Then at idx `2m` we have `(z, true)` with `f (z, true) = (a, false)`, AND at idx `1` we have `(z, false)` with `f (a, true) = (z, false)`.
          -- Now consider the twin `w` of `z` (if `z ∈ A`, impossible since `len = 2` gives `(a, true), (z, false)` with `z = a`, contradicting loopless!):
          -- In fact, define the involution `flip (x, b) = (x, !b)`! Notice `f (flip p) = (g p).map flip`!
          -- Wait: by induction from `0` and `len - 1`, `o[k] = flip (o[len - 1 - k])`!
          -- For the middle edge `o[m] -> o[m+1]` where `len = 2m + 2`: `o[m+1] = flip (o[m])`,
          -- which means `f (x, b) = (x, !b)` — i.e., `partnerM x = some x` or `twinOf A x = some x`, IMPOSSIBLE!
          have hflip : ∀ p q : TwinVert V A × Bool,
              f p = some q ↔ f (q.1, !q.2) = some (p.1, !p.2) := by
            rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
            cases b₁ <;> cases b₂ <;> simp only [f, Bool.not_true, Bool.not_false, Option.map_eq_some_iff]
            · exact ⟨fun ⟨_, _, h⟩ => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
            · constructor
              · rintro ⟨w, hw, h⟩; cases h; exact ⟨x₁, twinOf_symm.mp hw, rfl⟩
              · rintro ⟨w, hw, h⟩; cases h; exact ⟨x₂, twinOf_symm.mpr hw, rfl⟩
            · constructor
              · rintro ⟨w, hw, h⟩; cases h; exact ⟨x₁, (hpartnerM_symm x₁ x₂).mp hw, rfl⟩
              · rintro ⟨w, hw, h⟩; cases h; exact ⟨x₂, (hpartnerM_symm x₂ x₁).mp hw, rfl⟩
            · exact ⟨fun ⟨_, _, h⟩ => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
          have he_last : (fullOrbit f (Sum.inl a, true)).getLast hne = (Sum.inl a, false) := he
          have hsym : ∀ d (hd : d < (fullOrbit f (Sum.inl a, true)).length),
              (fullOrbit f (Sum.inl a, true))[d]'hd =
                let q := (fullOrbit f (Sum.inl a, true))[(fullOrbit f (Sum.inl a, true)).length - 1 - d]'(by omega)
                (q.1, !q.2) := by
            intro d
            induction d with
            | zero =>
              intro _
              simp only [Nat.sub_zero, ← List.getLast_eq_getElem hne, he_last, Bool.not_false]
              exact h0
            | succ d ih =>
              intro hd
              have hprev := ih (by omega)
              have hs1 := List.isChain_iff_getElem.mp hch d (by omega)
              have hs2 := List.isChain_iff_getElem.mp hch
                ((fullOrbit f (Sum.inl a, true)).length - 1 - (d + 1)) (by omega)
              have hidx : (fullOrbit f (Sum.inl a, true))[(fullOrbit f (Sum.inl a, true)).length - 1 - (d + 1) + 1]'(by omega) =
                  (fullOrbit f (Sum.inl a, true))[(fullOrbit f (Sum.inl a, true)).length - 1 - d]'(by omega) := by
                congr 1; omega
              rw [hidx] at hs2
              have hs2' := (hflip _ _).mp hs2
              rw [← hprev] at hs2'
              exact Option.some.inj (hs1.symm.trans hs2')
          -- `len` must be even because `b` alternates and `o[0].2 = true`, `o[len-1].2 = false`.
          have hpar : ∀ d (hd : d < (fullOrbit f (Sum.inl a, true)).length),
              (fullOrbit f (Sum.inl a, true))[d].2 = decide (Even d) := by
            intro d
            induction d with
            | zero => intro _; simp [h0]
            | succ d ih =>
              intro hd
              have hprev := ih (by omega)
              have hs := List.isChain_iff_getElem.mp hch d (by omega)
              cases hqd : (fullOrbit f (Sum.inl a, true))[d] with
              | mk x b =>
                rw [hqd] at hs hprev
                cases b with
                | true =>
                  simp only [f, Option.map_eq_some_iff] at hs
                  obtain ⟨w, _, hw⟩ := hs
                  rw [← hw]; dsimp only
                  have hev : Even d := of_decide_eq_true hprev.symm
                  have hnev : ¬Even (d + 1) := by obtain ⟨m, hm⟩ := hev; intro ⟨r, hr⟩; omega
                  simp [hnev]
                | false =>
                  simp only [f, Option.map_eq_some_iff] at hs
                  obtain ⟨w, _, hw⟩ := hs
                  rw [← hw]; dsimp only
                  have hnev : ¬Even d := of_decide_eq_false hprev.symm
                  have hev : Even (d + 1) := by
                    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hnev; exact ⟨m + 1, by omega⟩
                  simp [hev]
          have hlast_par := hpar ((fullOrbit f (Sum.inl a, true)).length - 1) (by omega)
          rw [← List.getLast_eq_getElem hne, he_last] at hlast_par
          have hodd_len1 : ¬Even ((fullOrbit f (Sum.inl a, true)).length - 1) :=
            of_decide_eq_false hlast_par.symm
          obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hodd_len1
          have hmid_step := List.isChain_iff_getElem.mp hch m (by omega)
          have hmid_sym := hsym m (by omega)
          have hidx : (fullOrbit f (Sum.inl a, true))[(fullOrbit f (Sum.inl a, true)).length - 1 - m]'(by omega) =
              (fullOrbit f (Sum.inl a, true))[m + 1]'(by omega) := by congr 1; omega
          rw [hidx] at hmid_sym
          cases hqm : (fullOrbit f (Sum.inl a, true))[m + 1]'(by omega) with
          | mk xm bm =>
            rw [hqm] at hmid_sym hmid_step
            rw [hmid_sym] at hmid_step
            cases bm with
            | true =>
              simp only [f, Bool.not_true, Option.map_eq_some_iff] at hmid_step
              obtain ⟨w, hw, heqw⟩ := hmid_step
              cases heqw
              exact (twinOf_proj_and_ne hw).2 rfl
            | false =>
              simp only [f, Bool.not_false, Option.map_eq_some_iff] at hmid_step
              obtain ⟨w, hw, heqw⟩ := hmid_step
              cases heqw
              exact Gt.loopless.irrefl xm (SimpleGraph.mem_edgeFinset.mp (hM.1 ((hpartnerM_iff xm xm).mp hw)))
        exact Or.inl ⟨a', Finset.mem_filter.mpr ⟨ha'A, ha'Cov⟩, ha'_ne, rfl⟩
      | true =>
        have hsnk' : f (u, true) = none := he ▸ hsnk
        simp only [f, Option.map_eq_none_iff, hpartnerM_none] at hsnk'
        -- Also `u` cannot be in `A` (since `(u, true)` is reached by an `M₀`-step from `len - 2`!).
        have hstep := List.isChain_iff_getElem.mp hch ((fullOrbit f (Sum.inl a, true)).length - 2) (by omega)
        have hlast_g : (fullOrbit f (Sum.inl a, true))[(fullOrbit f (Sum.inl a, true)).length - 2 + 1]'(by omega) =
            (u, true) := by
          have hidx : (fullOrbit f (Sum.inl a, true))[(fullOrbit f (Sum.inl a, true)).length - 2 + 1]'(by omega) =
              (fullOrbit f (Sum.inl a, true))[(fullOrbit f (Sum.inl a, true)).length - 1]'(by omega) := by
            congr 1; omega
          rw [hidx, ← List.getLast_eq_getElem hne]
          exact he
        rw [hlast_g] at hstep
        have hg := (hinv _ _).mp hstep
        simp only [g, Option.map_eq_some_iff] at hg
        obtain ⟨z, hz, _⟩ := hg
        have hu_notA : twinProj u ∉ A := by
          cases u with
          | inl v =>
            simp only [twinOf] at hz
            split_ifs at hz with hv
            exact hv
          | inr w => exact w.2
        exact Or.inr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_notA, hsnk'⟩, rfl⟩
  -- Split `AM` into `Apair` (ends in `AM`) and `Aunc` (ends in `UB`).
  let Apair : Finset V := AM.filter fun a => ∃ a' ∈ AM, endOf a = (Sum.inl a', false)
  let Aunc : Finset V := AM.filter fun a => ∃ u ∈ UB, endOf a = (u, true)
  -- `endOf` is injective on `AM` (disjoint orbits!).
  have hendOf_inj : Set.InjOn endOf (AM : Set V) := by
    intro a₁ ha₁ a₂ ha₂ heq
    by_contra hne
    have hdisj_o := fullOrbit_disjoint hinv (Sum.inl a₁, true) (Sum.inl a₂, true)
      (hsrc_A a₁ (Finset.mem_filter.mp ha₁).1) (hsrc_A a₂ (Finset.mem_filter.mp ha₂).1)
      (fun h => hne (Sum.inl.inj (congrArg Prod.fst h)))
    exact hdisj_o (endOf a₁) (List.getLast_mem _) (heq ▸ List.getLast_mem _)
  -- Therefore `Aunc.card ≤ UB.card`, hence `2 * k ≤ Apair.card`!
  have hAunc_le : Aunc.card ≤ UB.card := by
    refine Finset.card_le_card_of_injOn (fun a => (endOf a).1) ?_ ?_
    · intro a ha
      obtain ⟨u, hu, heq⟩ := (Finset.mem_filter.mp ha).2
      simpa [heq] using hu
    · intro a₁ ha₁ a₂ ha₂ heq
      obtain ⟨u₁, _, h1⟩ := (Finset.mem_filter.mp ha₁).2
      obtain ⟨u₂, _, h2⟩ := (Finset.mem_filter.mp ha₂).2
      have hu : u₁ = u₂ := by simpa [h1, h2] using heq
      exact hendOf_inj (Finset.mem_filter.mp ha₁).1 (Finset.mem_filter.mp ha₂).1
        (by rw [h1, h2, hu])
  have hApair_ge : 2 * k ≤ Apair.card := by
    have hpart_AM : AM.card = Apair.card + Aunc.card := by
      have hu : Apair ∪ Aunc = AM := by
        ext a
        simp only [Apair, Aunc, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro ha
          rcases hendOf_class a ha with ⟨a', ha', _, heq⟩ | ⟨u, hu, heq⟩
          · exact Or.inl ⟨ha, a', ha', heq⟩
          · exact Or.inr ⟨ha, u, hu, heq⟩
      have hd : Disjoint Apair Aunc := by
        rw [Finset.disjoint_left]
        intro a h1 h2
        obtain ⟨_, _, heq1⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨_, _, heq2⟩ := (Finset.mem_filter.mp h2).2
        have := heq1.symm.trans heq2
        cases this
      rw [← hu, Finset.card_union_of_disjoint hd]
    omega
  -- Define the fixed-point-free involution `τ` on `Apair`: `τ a = a'` where `endOf a = (Sum.inl a', false)`.
  let τ : V → V := fun a =>
    if h : ∃ a' ∈ AM, endOf a = (Sum.inl a', false) then h.choose else a
  -- Reversing `fullOrbit f (Sum.inl a, true)` shows `fullOrbit f (Sum.inl (τ a), true)` is the flipped reversal!
  have hflip_orbit : ∀ a ∈ Apair,
      let o := fullOrbit f (Sum.inl a, true)
      fullOrbit f (Sum.inl (τ a), true) = o.reverse.map (fun p => (p.1, !p.2)) := by
    intro a ha o
    have haAM : a ∈ AM := (Finset.mem_filter.mp ha).1
    have haA : a ∈ A := (Finset.mem_filter.mp haAM).1
    have hex := (Finset.mem_filter.mp ha).2
    have hτ_eq : endOf a = (Sum.inl (τ a), false) := by
      simp only [τ, hex, ↓reduceDIte]; exact hex.choose_spec.2
    have hτ_AM : τ a ∈ AM := by
      simp only [τ, hex, ↓reduceDIte]; exact hex.choose_spec.1
    have hτ_A : τ a ∈ A := (Finset.mem_filter.mp hτ_AM).1
    have hrev := fullOrbit_reverse_eq hinv (Sum.inl a, true) (hsrc_A a haA)
    have hspec := fullOrbit_spec hinv (Sum.inl (τ a), true) (hsrc_A (τ a) hτ_A)
    have hspec_g := fullOrbit_spec (f := g) (g := f) (fun p q => (hinv q p).symm)
      (Sum.inl (τ a), false)
      (by
        have hsnk := (fullOrbit_spec hinv (Sum.inl a, true) (hsrc_A a haA)).choose_spec.2.2.2
        simpa [endOf, hτ_eq] using hsnk)
    -- Show `fullOrbit f (Sum.inl (τ a), true) = (fullOrbit g (Sum.inl (τ a), false)).map flip`!
    have hflip_fg : ∀ p q : TwinVert V A × Bool,
        g p = some q ↔ f (p.1, !p.2) = some (q.1, !q.2) := by
      rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
      cases b₁ <;> cases b₂ <;> simp [f, g]
    have hflip_none : ∀ p : TwinVert V A × Bool, g p = none ↔ f (p.1, !p.2) = none := by
      rintro ⟨x, b⟩; cases b <;> simp [f, g]
    have htrace_map : ∀ (n : ℕ) (p : TwinVert V A × Bool),
        traceOrbitAux f n (p.1, !p.2) = (traceOrbitAux g n p).map (fun q => (q.1, !q.2)) := by
      intro n
      induction n with
      | zero => intro p; rfl
      | succ m ih =>
        intro p
        dsimp only [traceOrbitAux]
        cases hg : g p with
        | none =>
          have hf := (hflip_none p).mp hg
          simp [hf]
        | some q =>
          have hf := (hflip_fg p q).mp hg
          simp [hf, ih q]
    have hmain := htrace_map (Fintype.card (TwinVert V A × Bool)) (Sum.inl (τ a), false)
    change fullOrbit f (Sum.inl (τ a), true) = (fullOrbit g (Sum.inl (τ a), false)).map (fun q => (q.1, !q.2)) at hmain
    rw [hmain]
    have hrev' : fullOrbit g (Sum.inl (τ a), false) = o.reverse := by
      simpa [o, endOf, hτ_eq] using hrev
    rw [hrev']
  have hτ_props : (∀ a ∈ Apair, τ a ∈ Apair) ∧ (∀ a ∈ Apair, τ (τ a) = a) ∧ (∀ a ∈ Apair, τ a ≠ a) := by
    have h1 : ∀ a ∈ Apair, τ a ∈ Apair ∧ endOf (τ a) = (Sum.inl a, false) := by
      intro a ha
      have haAM : a ∈ AM := (Finset.mem_filter.mp ha).1
      have haA : a ∈ A := (Finset.mem_filter.mp haAM).1
      have hex := (Finset.mem_filter.mp ha).2
      have hτ_AM : τ a ∈ AM := by simp only [τ, hex, ↓reduceDIte]; exact hex.choose_spec.1
      have ho_eq := hflip_orbit a ha
      have hlast : endOf (τ a) = (Sum.inl a, false) := by
        dsimp only [endOf]
        have hne_o := (fullOrbit_spec hinv (Sum.inl a, true) (hsrc_A a haA)).choose
        have hhh := (fullOrbit_spec hinv (Sum.inl a, true) (hsrc_A a haA)).choose_spec.2.2.1
        have hmap_ne : ((fullOrbit f (Sum.inl a, true)).reverse.map fun p => (p.1, !p.2)) ≠ [] := by
          simp [hne_o]
        have hgl : ((fullOrbit f (Sum.inl a, true)).reverse.map fun p => (p.1, !p.2)).getLast hmap_ne =
            (Sum.inl a, false) := by
          rw [List.getLast_map, List.getLast_reverse, hhh]; rfl
        have hcongr : ∀ {l₁ l₂ : List (TwinVert V A × Bool)} (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
            l₁ = l₂ → l₁.getLast h1 = l₂.getLast h2 := by
          intro l₁ l₂ _ _ h; subst h; rfl
        exact (hcongr _ hmap_ne ho_eq).trans hgl
      exact ⟨Finset.mem_filter.mpr ⟨hτ_AM, a, haAM, hlast⟩, hlast⟩
    refine ⟨fun a ha => (h1 a ha).1, fun a ha => ?_, fun a ha => ?_⟩
    · have hex2 := (Finset.mem_filter.mp (h1 a ha).1).2
      have hlast := (h1 a ha).2
      have hττ : endOf (τ a) = (Sum.inl (τ (τ a)), false) := by
        simp only [τ, hex2, ↓reduceDIte]; exact hex2.choose_spec.2
      exact Sum.inl.inj (congrArg Prod.fst (hττ.symm.trans hlast))
    · have haAM := (Finset.mem_filter.mp ha).1
      have hex := (Finset.mem_filter.mp ha).2
      have hτ_eq : endOf a = (Sum.inl (τ a), false) := by
        simp only [τ, hex, ↓reduceDIte]; exact hex.choose_spec.2
      rcases hendOf_class a haAM with ⟨a', _, hne, heq⟩ | ⟨u, _, heq⟩
      · have : τ a = a' := Sum.inl.inj (congrArg Prod.fst (hτ_eq.symm.trans heq))
        exact this ▸ hne
      · have := hτ_eq.symm.trans heq; cases this
  obtain ⟨R, hRsub, hRcard, hRind⟩ := exists_pairs_of_fpf_involution hτ_props.1 hτ_props.2.1 hτ_props.2.2
  have hk_le_R : k ≤ R.card := by omega
  obtain ⟨R', hR'sub, hR'card⟩ := Finset.exists_subset_card_eq hk_le_R
  let eR : Fin k ≃ {a : V // a ∈ R'} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR'card])).symm
  -- Key helper: `twinProj` has at most two preimages (`u` and its twin).
  have htwinProj_cases : ∀ {x y : TwinVert V A}, twinProj x = twinProj y →
      x = y ∨ twinOf A x = some y := by
    intro x y h
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        simp only [twinProj] at h
        exact Or.inl (congrArg Sum.inl h)
      | inr w =>
        simp only [twinProj] at h
        have hu : u ∉ A := h ▸ w.2
        right
        simp only [twinOf, hu]
        exact congrArg (Option.some ∘ Sum.inr) (show (⟨u, hu⟩ : {v : V // v ∉ A}) = w from Subtype.ext h)
    | inr w =>
      cases y with
      | inl u =>
        simp only [twinProj] at h
        right
        simp only [twinOf, Option.some.injEq]
        exact congrArg Sum.inl h
      | inr w' =>
        simp only [twinProj] at h
        exact Or.inl (congrArg Sum.inr (show w = w' from Subtype.ext h))
  -- For `a ∈ Apair`, every vertex `u : TwinVert V A` appears at most once in `fullOrbit f (Sum.inl a, true)`
  -- (across BOTH `Bool` values!), and every non-`A` vertex appears together with its twin!
  have horbit_fst_nodup : ∀ a ∈ Apair,
      ((fullOrbit f (Sum.inl a, true)).map Prod.fst).Nodup := by
    intro a ha
    have haA := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
    have hτA := (Finset.mem_filter.mp (Finset.mem_filter.mp (hτ_props.1 a ha)).1).1
    have hnd := (fullOrbit_spec hinv (Sum.inl a, true) (hsrc_A a haA)).choose_spec.1
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    apply Fin.ext; dsimp only
    rw [List.length_map] at hi hj
    simp only [List.getElem_map] at heq
    by_contra hne
    have hne_pair : (fullOrbit f (Sum.inl a, true))[i]'hi ≠ (fullOrbit f (Sum.inl a, true))[j]'hj := by
      intro hp
      have hfin := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hp
      simp only [Fin.mk.injEq] at hfin
      exact hne hfin
    have hbool_ne : (fullOrbit f (Sum.inl a, true))[i].2 ≠ (fullOrbit f (Sum.inl a, true))[j].2 := by
      intro hb
      exact hne_pair (Prod.ext heq hb)
    -- Therefore `(o[j].1, !o[j].2) = o[i]`, so `o[i] ∈ o ∩ fullOrbit f (Sum.inl (τ a), true)`!
    have hflip_mem : (fullOrbit f (Sum.inl a, true))[i]'hi ∈ fullOrbit f (Sum.inl (τ a), true) := by
      rw [hflip_orbit a ha, List.mem_map]
      refine ⟨(fullOrbit f (Sum.inl a, true))[j]'hj, List.mem_reverse.mpr (List.getElem_mem hj), ?_⟩
      apply Prod.ext
      · exact heq.symm
      · cases hbi : (fullOrbit f (Sum.inl a, true))[i].2 <;>
        cases hbj : (fullOrbit f (Sum.inl a, true))[j].2
        · exact False.elim (hbool_ne (hbi.trans hbj.symm))
        · rfl
        · rfl
        · exact False.elim (hbool_ne (hbi.trans hbj.symm))
    have hdisj_o := fullOrbit_disjoint hinv (Sum.inl a, true) (Sum.inl (τ a), true) (hsrc_A a haA) (hsrc_A (τ a) hτA)
      (fun h => hτ_props.2.2 a ha (Sum.inl.inj (congrArg Prod.fst h)).symm)
    exact hdisj_o _ (List.getElem_mem hi) hflip_mem
  have horbit_has_twin : ∀ a ∈ Apair, ∀ p ∈ fullOrbit f (Sum.inl a, true),
      ∀ y : TwinVert V A, twinOf A p.1 = some y →
        ∃ b : Bool, (y, b) ∈ fullOrbit f (Sum.inl a, true) := by
    intro a ha p hp y hty
    have haA := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
    have hspec := fullOrbit_spec hinv (Sum.inl a, true) (hsrc_A a haA)
    have hne := hspec.choose
    have hch := hspec.choose_spec.2.1
    have hh := hspec.choose_spec.2.2.1
    have hsnk := hspec.choose_spec.2.2.2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    cases hb : (fullOrbit f (Sum.inl a, true))[i].2 with
    | false =>
      -- `i + 1 < length` because `f (p.1, false) = some (y, true) ≠ none`!
      have hi1 : i + 1 < (fullOrbit f (Sum.inl a, true)).length := by
        by_contra hge
        have hlast : i = (fullOrbit f (Sum.inl a, true)).length - 1 := by omega
        have hgl : (fullOrbit f (Sum.inl a, true)).getLast hne =
            ((fullOrbit f (Sum.inl a, true))[i].1, false) := by
          rw [List.getLast_eq_getElem hne]
          have hidx : (fullOrbit f (Sum.inl a, true))[(fullOrbit f (Sum.inl a, true)).length - 1]'(by omega) =
              (fullOrbit f (Sum.inl a, true))[i]'hi := by congr 1; omega
          rw [hidx]
          exact Prod.ext rfl hb
        rw [hgl] at hsnk
        simp [f, hty] at hsnk
      have hstep := List.isChain_iff_getElem.mp hch i hi1
      have hp_eq : (fullOrbit f (Sum.inl a, true))[i] = ((fullOrbit f (Sum.inl a, true))[i].1, false) :=
        Prod.ext rfl hb
      rw [hp_eq] at hstep
      simp only [f, hty, Option.map_some, Option.some.injEq] at hstep
      exact ⟨true, hstep ▸ List.getElem_mem hi1⟩
    | true =>
      -- `0 < i` because `g (p.1, true) = some (y, false) ≠ none`, whereas `g (head) = none`!
      have hi0 : 0 < i := by
        by_contra h0
        have hi_eq : i = 0 := by omega
        have hhd : (fullOrbit f (Sum.inl a, true))[0]'(by omega) = (Sum.inl a, true) := by
          rw [← List.head_eq_getElem_zero hne, hh]
        have hp1 : (fullOrbit f (Sum.inl a, true))[i].1 = Sum.inl a := by
          simp [hi_eq, hhd]
        rw [hp1] at hty
        have hnone : twinOf A (Sum.inl a) = none := twinOf_none_iff.mpr ⟨a, haA, rfl⟩
        rw [hnone] at hty
        cases hty
      have hstep := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
      have hidx : (fullOrbit f (Sum.inl a, true))[i - 1 + 1]'(by omega) =
          (fullOrbit f (Sum.inl a, true))[i]'hi := by congr 1; omega
      rw [hidx] at hstep
      have hg := (hinv _ _).mp hstep
      have hp_eq : (fullOrbit f (Sum.inl a, true))[i] = ((fullOrbit f (Sum.inl a, true))[i].1, true) :=
        Prod.ext rfl hb
      rw [hp_eq] at hg
      simp only [g, hty, Option.map_some, Option.some.injEq] at hg
      exact ⟨false, hg ▸ List.getElem_mem (by omega)⟩
  -- For each `a ∈ Apair`, project `fullOrbit f (Sum.inl a, true)` to a simple `A`-path in `G`!
  let extractPath : V → List V := fun a =>
    ((fullOrbit f (Sum.inl a, true)).filter (fun p => p.2 = true)).map (fun p => twinProj p.1) ++ [τ a]
  have horbit_props : ∀ a ∈ Apair,
      IsAPath G A (extractPath a) ∧
      ∀ v ∈ extractPath a, ∃ p ∈ fullOrbit f (Sum.inl a, true), twinProj p.1 = v := by
    intro a ha
    have haAM := (Finset.mem_filter.mp ha).1
    have haA := (Finset.mem_filter.mp haAM).1
    have hτA := (Finset.mem_filter.mp (Finset.mem_filter.mp (hτ_props.1 a ha)).1).1
    have hex := (Finset.mem_filter.mp ha).2
    have hτ_eq : endOf a = (Sum.inl (τ a), false) := by
      simp only [τ, hex, ↓reduceDIte]; exact hex.choose_spec.2
    have hspec := fullOrbit_spec hinv (Sum.inl a, true) (hsrc_A a haA)
    let o := fullOrbit f (Sum.inl a, true)
    have hne : o ≠ [] := hspec.choose
    have hnd_fst : (o.map Prod.fst).Nodup := horbit_fst_nodup a ha
    have hch : o.IsChain (fun p q => f p = some q) := hspec.choose_spec.2.1
    have hh : o.head hne = (Sum.inl a, true) := hspec.choose_spec.2.2.1
    have hl : o.getLast hne = (Sum.inl (τ a), false) := hτ_eq
    -- Prove inductively on any alternating `f`-chain `l` with `(l.map Prod.fst).Nodup`,
    -- starting at `b = true`, ending at `b = false` with `twinOf A last = none`.
    have hwalk_build : ∀ (l : List (TwinVert V A × Bool)) (hlne : l ≠ []),
        (l.map Prod.fst).Nodup →
        l.IsChain (fun p q => f p = some q) →
        (l.head hlne).2 = true →
        (l.getLast hlne).2 = false →
        twinOf A (l.getLast hlne).1 = none →
        let q := (l.filter (fun p => p.2 = true)).map (fun p => twinProj p.1) ++ [twinProj (l.getLast hlne).1]
        ∃ hqne : q ≠ [],
          q.Nodup ∧ q.IsChain G.Adj ∧ 2 ≤ q.length ∧
          q.head hqne = twinProj (l.head hlne).1 ∧
          q.getLast hqne = twinProj (l.getLast hlne).1 ∧
          (∀ v ∈ q, ∃ p ∈ l, twinProj p.1 = v) ∧
          (∀ v ∈ q.tail.dropLast, v ∉ A) := by
      intro l
      induction hlen : l.length using Nat.strong_induction_on generalizing l with
      | h n ih =>
        intro hlne hfst_nd hlch hlhd hllt hlastA
        cases l with
        | nil => exact (hlne rfl).elim
        | cons p₀ rest =>
          cases p₀ with
          | mk x₀ b₀ =>
            simp only [List.head_cons] at hlhd
            subst hlhd
            cases rest with
            | nil => simp at hllt
            | cons p₁ rest₁ =>
              cases p₁ with
              | mk y₁ b₁ =>
                rw [List.isChain_cons_cons] at hlch
                have hf0 := hlch.1
                simp only [f, Option.map_eq_some_iff] at hf0
                obtain ⟨y₁', hy₁', hy₁_eq⟩ := hf0
                cases hy₁_eq
                have hM0 : s(x₀, y₁) ∈ M := (hpartnerM_iff x₀ y₁).mp hy₁'
                have hG0 := SimpleGraph.mem_edgeFinset.mp (hM.1 hM0)
                cases rest₁ with
                | nil =>
                  simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton] at hlastA
                  have hproj_ne : twinProj x₀ ≠ twinProj y₁ := by
                    intro heq
                    rcases htwinProj_cases heq.symm with hxy | hty
                    · exact hG0.1 hxy.symm
                    · rw [hlastA] at hty; cases hty
                  have hadj0 : G.Adj (twinProj x₀) (twinProj y₁) :=
                    hG0.2.resolve_left hproj_ne
                  refine ⟨by simp, by simp [hproj_ne], by simp [hadj0], by simp, by simp, by simp, ?_, ?_⟩
                  · intro v hv
                    simp at hv
                    rcases hv with rfl | rfl
                    · exact ⟨(x₀, true), by simp, rfl⟩
                    · exact ⟨(y₁, false), by simp, rfl⟩
                  · simp
                | cons p₂ rest₂ =>
                  cases p₂ with
                  | mk z₁ b₂ =>
                    have hlch2 := hlch.2
                    rw [List.isChain_cons_cons] at hlch2
                    have hf1 := hlch2.1
                    simp only [f, Option.map_eq_some_iff] at hf1
                    obtain ⟨z₁', hz₁', hz₁_eq⟩ := hf1
                    cases hz₁_eq
                    have ⟨hproj_yz, hne_yz⟩ := twinOf_proj_and_ne hz₁'
                    have hfst_cons := List.nodup_cons.mp hfst_nd
                    have hfst_cons2 := List.nodup_cons.mp hfst_cons.2
                    have hx₀_ne_z₁ : x₀ ≠ z₁ := fun heq => hfst_cons.1 (by simp [heq])
                    have hproj_ne : twinProj x₀ ≠ twinProj y₁ := by
                      intro heq
                      rcases htwinProj_cases heq.symm with hxy | hty
                      · exact hG0.1 hxy.symm
                      · exact hx₀_ne_z₁ (Option.some.inj (hty.symm.trans hz₁'))
                    have hadj0 : G.Adj (twinProj x₀) (twinProj z₁) := by
                      rw [← hproj_yz]
                      exact hG0.2.resolve_left hproj_ne
                    have hz₁_notA : twinProj z₁ ∉ A := by
                      intro hA
                      have hnone : twinOf A y₁ = none := by
                        have : twinProj y₁ ∈ A := hproj_yz ▸ hA
                        cases y₁ with
                        | inl v => exact twinOf_none_iff.mpr ⟨v, this, rfl⟩
                        | inr w => exact False.elim (w.2 this)
                      rw [hnone] at hz₁'; cases hz₁'
                    let l' : List (TwinVert V A × Bool) := (z₁, true) :: rest₂
                    have hl'_lt : l'.length < n := by rw [← hlen]; simp [l']
                    have hl'_ne : l' ≠ [] := List.cons_ne_nil _ _
                    have hl'_last : l'.getLast hl'_ne =
                        ((x₀, true) :: (y₁, false) :: l').getLast hlne := by
                      simp [l', List.getLast_cons hl'_ne]
                    obtain ⟨hq'ne, hq'nd, hq'ch, hq'len, hq'hd, hq'lt, hq'mem, hq'int⟩ :=
                      ih l'.length hl'_lt l' rfl hl'_ne hfst_cons2.2 hlch2.2 rfl
                        (hl'_last.symm ▸ hllt) (hl'_last.symm ▸ hlastA)
                    let q' := (l'.filter (fun p => p.2 = true)).map (fun p => twinProj p.1) ++
                        [twinProj (l'.getLast hl'_ne).1]
                    change q' ≠ [] at hq'ne
                    change q'.Nodup at hq'nd
                    change q'.IsChain G.Adj at hq'ch
                    change 2 ≤ q'.length at hq'len
                    change q'.head hq'ne = twinProj (l'.head hl'_ne).1 at hq'hd
                    change q'.getLast hq'ne = twinProj (l'.getLast hl'_ne).1 at hq'lt
                    change ∀ v ∈ q', ∃ p ∈ l', twinProj p.1 = v at hq'mem
                    change ∀ v ∈ q'.tail.dropLast, v ∉ A at hq'int
                    have hq_eq : (((x₀, true) :: (y₁, false) :: l').filter (fun p => p.2 = true)).map
                          (fun p => twinProj p.1) ++
                          [twinProj (((x₀, true) :: (y₁, false) :: l').getLast hlne).1] =
                        twinProj x₀ :: q' := by
                      rw [← hl'_last]
                      simp [q']
                    have hx₀_not_q' : twinProj x₀ ∉ q' := by
                      intro hmem
                      obtain ⟨p, hp, hpeq⟩ := hq'mem (twinProj x₀) hmem
                      rcases htwinProj_cases hpeq.symm with hpx | htx
                      · exact hfst_cons.1 (List.mem_cons_of_mem y₁ (List.mem_map.mpr ⟨p, hp, hpx.symm⟩))
                      · have ht_px : twinOf A p.1 = some x₀ := twinOf_symm.mp htx
                        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
                        cases hpb : l'[idx].2 with
                        | false =>
                          have hidx1 : idx + 1 < l'.length := by
                            by_contra hge
                            have hlast_idx : idx = l'.length - 1 := by omega
                            have hlp : l'[idx].1 = (l'.getLast hl'_ne).1 := by
                              rw [List.getLast_eq_getElem hl'_ne]
                              exact congrArg Prod.fst (by congr 1)
                            rw [hlp, hl'_last, hlastA] at ht_px
                            cases ht_px
                          have hst := List.isChain_iff_getElem.mp hlch2.2 idx hidx1
                          have hpe : l'[idx] = (l'[idx].1, false) := Prod.ext rfl hpb
                          rw [hpe] at hst
                          simp only [f, ht_px, Option.map_some, Option.some.injEq] at hst
                          have hx_in : (x₀, true) ∈ l' := hst ▸ List.getElem_mem hidx1
                          exact hfst_cons.1 (List.mem_cons_of_mem y₁ (List.mem_map.mpr ⟨(x₀, true), hx_in, rfl⟩))
                        | true =>
                          cases idx with
                          | zero =>
                            have hz : l'[0] = (z₁, true) := rfl
                            simp only [hz] at ht_px
                            have hxy : y₁ = x₀ := Option.some.inj ((twinOf_symm.mp hz₁').symm.trans ht_px)
                            exact hG0.1 hxy.symm
                          | succ j =>
                            have hst := List.isChain_iff_getElem.mp hlch2.2 j hidx
                            have hg := (hinv _ _).mp hst
                            have hpe : l'[j + 1] = (l'[j + 1].1, true) := Prod.ext rfl hpb
                            rw [hpe] at hg
                            simp only [g, ht_px, Option.map_some, Option.some.injEq] at hg
                            have hx_in : (x₀, false) ∈ l' := hg ▸ List.getElem_mem (by omega)
                            exact hfst_cons.1 (List.mem_cons_of_mem y₁ (List.mem_map.mpr ⟨(x₀, false), hx_in, rfl⟩))
                    refine ⟨by rw [hq_eq]; simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · rw [hq_eq]; exact List.nodup_cons.mpr ⟨hx₀_not_q', hq'nd⟩
                    · rw [hq_eq]
                      cases hqc : q' with
                      | nil => exact (hq'ne hqc).elim
                      | cons u us =>
                        have hu : u = twinProj z₁ := by
                          have h1 := hq'hd
                          rw [List.head_eq_iff_head?_eq_some, hqc] at h1
                          simp only [List.head?_cons, Option.some.injEq, l', List.head_cons] at h1
                          exact h1
                        subst hu
                        rw [List.isChain_cons_cons]
                        exact ⟨hadj0, hqc ▸ hq'ch⟩
                    · rw [hq_eq, List.length_cons]; omega
                    · simp
                    · simp
                    · intro v hv
                      rw [hq_eq, List.mem_cons] at hv
                      rcases hv with rfl | hv'
                      · exact ⟨(x₀, true), List.mem_cons_self, rfl⟩
                      · obtain ⟨p, hp, hpeq⟩ := hq'mem v hv'
                        exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp), hpeq⟩
                    · intro v hv
                      rw [hq_eq, List.tail_cons] at hv
                      cases hqc : q' with
                      | nil => exact (hq'ne hqc).elim
                      | cons u us =>
                        have hu : u = twinProj z₁ := by
                          have h1 := hq'hd
                          rw [List.head_eq_iff_head?_eq_some, hqc] at h1
                          simp only [List.head?_cons, Option.some.injEq, l', List.head_cons] at h1
                          exact h1
                        rw [hqc] at hv hq'len
                        cases us with
                        | nil => simp at hq'len
                        | cons u₂ us₂ =>
                          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.mem_cons] at hv
                          rcases hv with rfl | hv'
                          · exact hu ▸ hz₁_notA
                          · exact hq'int v (by simpa [hqc] using hv')
    have hlastA : twinOf A (o.getLast hne).1 = none := by
      rw [hl]; exact twinOf_none_iff.mpr ⟨τ a, hτA, rfl⟩
    obtain ⟨hqne, hqnd, hqch, hqlen, hqhd, hqlt, hqmem, hqint⟩ :=
      hwalk_build o hne hnd_fst hch (by rw [hh]) (by rw [hl]) hlastA
    have hq_eq : extractPath a =
        (o.filter (fun p => p.2 = true)).map (fun p => twinProj p.1) ++ [twinProj (o.getLast hne).1] := by
      simp [extractPath, o, hl, twinProj]
    refine ⟨?_, fun v hv => hqmem v (hq_eq ▸ hv)⟩
    refine ⟨hq_eq ▸ hqne, hq_eq ▸ hqnd, hq_eq ▸ hqch, hq_eq ▸ hqlen, ?_, ?_, ?_⟩
    · have : (extractPath a).head (hq_eq ▸ hqne) = twinProj (o.head hne).1 := by
        simpa [hq_eq] using hqhd
      rw [this, hh]; exact haA
    · have : (extractPath a).getLast (hq_eq ▸ hqne) = twinProj (o.getLast hne).1 := by
        simp [hq_eq]
      rw [this, hl]; exact hτA
    · intro v hv
      exact hqint v (by simpa [hq_eq] using hv)
  -- Finally assemble the `k` pairwise vertex-disjoint `A`-paths!
  refine ⟨fun i => extractPath (eR i).1,
    fun i => (horbit_props (eR i).1 (hRsub (hR'sub (eR i).2))).1, ?_⟩
  intro i j hij v hvi hvj
  have ha₁ : (eR i).1 ∈ Apair := hRsub (hR'sub (eR i).2)
  have ha₂ : (eR j).1 ∈ Apair := hRsub (hR'sub (eR j).2)
  have ha₁A := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).1
  have ha₂A := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).1
  have hτ₂A := (Finset.mem_filter.mp (Finset.mem_filter.mp (hτ_props.1 _ ha₂)).1).1
  have hne_a : (eR i).1 ≠ (eR j).1 := fun h => hij (eR.injective (Subtype.ext h))
  have hne_τ : (eR i).1 ≠ τ (eR j).1 := fun h =>
    hRind (eR j).1 (hR'sub (eR j).2) (eR i).1 (hR'sub (eR i).2) h.symm
  obtain ⟨p₁, hp₁, hv₁⟩ := (horbit_props _ ha₁).2 v hvi
  obtain ⟨p₂, hp₂, hv₂⟩ := (horbit_props _ ha₂).2 v hvj
  -- Find a common first coordinate `x` appearing in both `o₁` and `o₂`.
  have hex_common : ∃ (x : TwinVert V A) (b₁ b₂ : Bool),
      (x, b₁) ∈ fullOrbit f (Sum.inl (eR i).1, true) ∧
      (x, b₂) ∈ fullOrbit f (Sum.inl (eR j).1, true) := by
    rcases htwinProj_cases (hv₁.trans hv₂.symm) with hpeq | htwin
    · exact ⟨p₁.1, p₁.2, p₂.2, hp₁, hpeq ▸ hp₂⟩
    · obtain ⟨b₁', hb₁'⟩ := horbit_has_twin _ ha₁ p₁ hp₁ p₂.1 htwin
      exact ⟨p₂.1, b₁', p₂.2, hb₁', hp₂⟩
  obtain ⟨x, b₁, b₂, hx₁, hx₂⟩ := hex_common
  by_cases hb : b₁ = b₂
  · subst hb
    exact fullOrbit_disjoint hinv (Sum.inl (eR i).1, true) (Sum.inl (eR j).1, true) (hsrc_A _ ha₁A) (hsrc_A _ ha₂A)
      (fun h => hne_a (Sum.inl.inj (congrArg Prod.fst h))) (x, b₁) hx₁ hx₂
  · have hx₂_flip : (x, b₁) ∈ fullOrbit f (Sum.inl (τ (eR j).1), true) := by
      rw [hflip_orbit _ ha₂, List.mem_map]
      refine ⟨(x, b₂), List.mem_reverse.mpr hx₂, ?_⟩
      apply Prod.ext
      · rfl
      · cases b₁ <;> cases b₂
        · exact False.elim (hb rfl)
        · rfl
        · rfl
        · exact False.elim (hb rfl)
    exact fullOrbit_disjoint hinv (Sum.inl (eR i).1, true) (Sum.inl (τ (eR j).1), true) (hsrc_A _ ha₁A) (hsrc_A _ hτ₂A)
      (fun h => hne_τ (Sum.inl.inj (congrArg Prod.fst h))) (x, b₁) hx₁ hx₂_flip

/-- **Gallai's `A`-Paths Min-Max Theorem (1961):**
For every finite simple graph `G` and terminal subset `A ⊆ V`, there exists a vertex subset
`X ⊆ V` attaining exact equality `maxAPaths G A = gallaiBound G A X`. -/
theorem gallai_aPaths_minMax (G : SimpleGraph V) (A : Finset V) :
    ∃ X : Finset V, maxAPaths G A = gallaiBound G A X := by
  let Gt := twinGraph G A
  obtain ⟨U₀, hU₀⟩ := tutte_berge_formula Gt
  -- Rewrite Tutte–Berge equality in floor-half form:
  -- `matchingNumber Gt = U₀.card + ∑ C, |compVerts (deleteVerts Gt U₀) C| / 2`.
  have hTB_floor : matchingNumber Gt =
      U₀.card + ∑ C : (deleteVerts Gt U₀).ConnectedComponent,
        (compVerts (deleteVerts Gt U₀) C).card / 2 := by
    have hid := tutte_berge_floor_identity Gt U₀
    omega
  -- Iteratively remove half-deleted twin pairs from `U₀` without increasing the floor-half objective!
  let obj : Finset (TwinVert V A) → ℕ := fun U =>
    U.card + ∑ C : (deleteVerts Gt U).ConnectedComponent,
      (compVerts (deleteVerts Gt U) C).card / 2
  have hex_sat : ∀ (U : Finset (TwinVert V A)),
      ∃ U' : Finset (TwinVert V A),
        obj U' ≤ obj U ∧
        ∀ v (hv : v ∉ A), Sum.inl v ∈ U' ↔ Sum.inr ⟨v, hv⟩ ∈ U' := by
    intro U
    induction hcard : U.card using Nat.strong_induction_on generalizing U with
    | h n ih =>
      by_cases hsat : ∀ v (hv : v ∉ A), Sum.inl v ∈ U ↔ Sum.inr ⟨v, hv⟩ ∈ U
      · exact ⟨U, le_rfl, hsat⟩
      · push Not at hsat
        obtain ⟨v, hv, hdiff⟩ := hsat
        have hcases : (Sum.inl v ∈ U ∧ Sum.inr ⟨v, hv⟩ ∉ U) ∨
            (Sum.inr ⟨v, hv⟩ ∈ U ∧ Sum.inl v ∉ U) := by tauto
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hle := twinGraph_erase_half_twin_le G A U
            (show twinOf A (Sum.inl v) = some (Sum.inr ⟨v, hv⟩) by simp [twinOf, hv]) h1 h2
          have hlt : (U.erase (Sum.inl v)).card < n := by
            rw [Finset.card_erase_of_mem h1]
            have hpos : 0 < U.card := Finset.card_pos.mpr ⟨_, h1⟩
            omega
          obtain ⟨U', hU'le, hU'sat⟩ := ih _ hlt (U.erase (Sum.inl v)) rfl
          exact ⟨U', hU'le.trans hle, hU'sat⟩
        · have hle := twinGraph_erase_half_twin_le G A U
            (show twinOf A (Sum.inr ⟨v, hv⟩) = some (Sum.inl v) by simp [twinOf]) h1 h2
          have hlt : (U.erase (Sum.inr ⟨v, hv⟩)).card < n := by
            rw [Finset.card_erase_of_mem h1]
            have hpos : 0 < U.card := Finset.card_pos.mpr ⟨_, h1⟩
            omega
          obtain ⟨U', hU'le, hU'sat⟩ := ih _ hlt (U.erase (Sum.inr ⟨v, hv⟩)) rfl
          exact ⟨U', hU'le.trans hle, hU'sat⟩
  obtain ⟨U, hUle, hUsat⟩ := hex_sat U₀
  -- Define `X := {v : V | Sum.inl v ∈ U}` and prove `obj U = gallaiBound G A X + (Finset.univ \ A).card`!
  let X : Finset V := Finset.univ.filter fun v => Sum.inl v ∈ U
  have hmemU_iff : ∀ z : TwinVert V A, z ∈ U ↔ twinProj z ∈ X := by
    intro z
    cases z with
    | inl v => simp [X, twinProj]
    | inr w => simp [X, twinProj, ← hUsat w.1 w.2]
  -- Card of `U`: `|X| + |(X \ A)| = |X| + |(univ \ A) ∩ X|`.
  have hU_card : U.card = X.card + (X \ A).card := by
    let U1 : Finset (TwinVert V A) := X.image Sum.inl
    let U2 : Finset (TwinVert V A) := (Finset.univ.filter fun w : {v : V // v ∉ A} => w.1 ∈ X).image Sum.inr
    have hpart : U = U1 ∪ U2 := by
      ext z
      rw [hmemU_iff z, Finset.mem_union]
      cases z with
      | inl v => simp [U1, U2, twinProj]
      | inr w => simp [U1, U2, twinProj]
    have hdisj : Disjoint U1 U2 := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      cases h
    have hU2_card : U2.card = (X \ A).card := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective]
      refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro w hw
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).2, w.2⟩
      · intro v hv
        obtain ⟨hvX, hvA⟩ := Finset.mem_sdiff.mp hv
        exact ⟨⟨v, hvA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX⟩, rfl⟩
    rw [hpart, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective, hU2_card]
  -- Bijection between components of `deleteVerts Gt U` and `deleteVerts G X`!
  let Gx := deleteVerts G X
  let Gtu := deleteVerts Gt U
  let projSub : {z : TwinVert V A // z ∉ U} → {v : V // v ∉ X} :=
    fun z => ⟨twinProj z.1, fun h => z.2 ((hmemU_iff z.1).mpr h)⟩
  let liftSub : {v : V // v ∉ X} → {z : TwinVert V A // z ∉ U} :=
    fun v => ⟨Sum.inl v.1, fun h => v.2 ((hmemU_iff (Sum.inl v.1)).mp h)⟩
  have hreach_proj : ∀ a b : {z : TwinVert V A // z ∉ U},
      Gtu.Reachable a b ↔ Gx.Reachable (projSub a) (projSub b) := by
    intro a b
    constructor
    · intro hr
      obtain ⟨w⟩ := hr
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p q r hadj _ ih =>
        rcases hadj.2 with hsame | hG
        · have heq : projSub p = projSub q := Subtype.ext hsame
          rwa [heq]
        · have hG' : Gx.Adj (projSub p) (projSub q) := hG
          exact (SimpleGraph.Adj.reachable hG').trans ih
    · intro hr
      let liftHom : Gx →g Gtu :=
        ⟨liftSub, fun hadj => ⟨fun h => G.ne_of_adj hadj (Sum.inl.inj h), Or.inr hadj⟩⟩
      have hlift_reach : ∀ x y : {v : V // v ∉ X},
          Gx.Reachable x y → Gtu.Reachable (liftSub x) (liftSub y) :=
        fun _ _ hxy => hxy.map liftHom
      have hto_lift : ∀ z : {w : TwinVert V A // w ∉ U}, Gtu.Reachable z (liftSub (projSub z)) := by
        intro z
        cases hz : z.1 with
        | inl v =>
          have hzeq : z = liftSub (projSub z) := Subtype.ext (by simp [liftSub, projSub, hz, twinProj])
          exact hzeq ▸ SimpleGraph.Reachable.refl z
        | inr w =>
          refine SimpleGraph.Adj.reachable ⟨?_, Or.inl (by simp [liftSub, projSub, hz, twinProj])⟩
          intro h
          change z.1 = (liftSub (projSub z)).1 at h
          simp [liftSub, projSub, hz, twinProj] at h
      exact (hto_lift a).trans ((hlift_reach _ _ hr).trans (hto_lift b).symm)
  let mapComp : Gtu.ConnectedComponent → Gx.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift (fun z => Gx.connectedComponentMk (projSub z))
      (fun _ _ h _ => SimpleGraph.ConnectedComponent.sound ((hreach_proj _ _).mp ⟨h⟩))
  have hmap_bij : Function.Bijective mapComp := by
    constructor
    · intro C₁ C₂ heq
      obtain ⟨a, rfl⟩ := C₁.exists_rep
      obtain ⟨b, rfl⟩ := C₂.exists_rep
      exact SimpleGraph.ConnectedComponent.sound ((hreach_proj a b).mpr
        (SimpleGraph.ConnectedComponent.exact heq))
    · intro D
      obtain ⟨v, rfl⟩ := D.exists_rep
      exact ⟨Gtu.connectedComponentMk (liftSub v), rfl⟩
  let eC : Gtu.ConnectedComponent ≃ Gx.ConnectedComponent := Equiv.ofBijective mapComp hmap_bij
  -- For each `C : Gtu.ConnectedComponent`, `|compVerts Gtu C| = |K ∩ A| + 2 * |K \ A|`!
  have hcomp_card : ∀ C : Gtu.ConnectedComponent,
      (compVerts Gtu C).card =
        ((compVerts Gx (eC C)).filter fun x => x.1 ∈ A).card +
        2 * ((compVerts Gx (eC C)).filter fun x => x.1 ∉ A).card := by
    intro C
    let K := compVerts Gx (eC C)
    let KA := K.filter fun x => x.1 ∈ A
    let KB := K.filter fun x => x.1 ∉ A
    have hmemC_iff : ∀ z : {w : TwinVert V A // w ∉ U},
        z ∈ compVerts Gtu C ↔ projSub z ∈ K := by
      intro z
      rw [mem_compVerts, mem_compVerts]
      change Gtu.connectedComponentMk z = C ↔ eC (Gtu.connectedComponentMk z) = eC C
      exact eC.injective.eq_iff.symm
    let S1 : Finset {w : TwinVert V A // w ∉ U} :=
      (compVerts Gtu C).filter fun z => ∃ v, z.1 = Sum.inl v
    let S2 : Finset {w : TwinVert V A // w ∉ U} :=
      (compVerts Gtu C).filter fun z => ∃ w, z.1 = Sum.inr w
    have hpartC : compVerts Gtu C = S1 ∪ S2 := by
      ext z
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
      cases z.1 <;> simp
    have hdisjC : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      obtain ⟨_, v, hv⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, w, hw⟩ := Finset.mem_filter.mp h2
      have := hv.symm.trans hw; cases this
    have hS1_card : S1.card = K.card := by
      refine Finset.card_bij (fun z _ => projSub z) ?_ ?_ ?_
      · intro z hz; exact (hmemC_iff z).mp (Finset.mem_filter.mp hz).1
      · intro z₁ hz₁ z₂ hz₂ heq
        obtain ⟨_, v₁, hv₁⟩ := Finset.mem_filter.mp hz₁
        obtain ⟨_, v₂, hv₂⟩ := Finset.mem_filter.mp hz₂
        have hv : v₁ = v₂ := by simpa [projSub, hv₁, hv₂, twinProj] using congrArg Subtype.val heq
        exact Subtype.ext (hv₁.trans (hv ▸ hv₂.symm))
      · intro x hx
        refine ⟨liftSub x, Finset.mem_filter.mpr ⟨(hmemC_iff (liftSub x)).mpr hx, x.1, rfl⟩, ?_⟩
        exact Subtype.ext rfl
    have hS2_card : S2.card = KB.card := by
      refine Finset.card_bij (fun z _ => projSub z) ?_ ?_ ?_
      · intro z hz
        obtain ⟨hzC, w, hw⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨(hmemC_iff z).mp hzC, by simpa [projSub, hw, twinProj] using w.2⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        obtain ⟨_, w₁, hw₁⟩ := Finset.mem_filter.mp hz₁
        obtain ⟨_, w₂, hw₂⟩ := Finset.mem_filter.mp hz₂
        have hw : w₁ = w₂ := Subtype.ext (by simpa [projSub, hw₁, hw₂, twinProj] using congrArg Subtype.val heq)
        exact Subtype.ext (hw₁.trans (hw ▸ hw₂.symm))
      · intro x hx
        obtain ⟨hxK, hxA⟩ := Finset.mem_filter.mp hx
        have hxU : (Sum.inr ⟨x.1, hxA⟩ : TwinVert V A) ∉ U := fun h =>
          x.2 ((hmemU_iff _).mp h)
        refine ⟨⟨Sum.inr ⟨x.1, hxA⟩, hxU⟩,
          Finset.mem_filter.mpr ⟨(hmemC_iff _).mpr hxK, ⟨x.1, hxA⟩, rfl⟩, Subtype.ext rfl⟩
    have hK_split : K.card = KA.card + KB.card := by
      have hu : KA ∪ KB = K := by
        ext x; simp only [KA, KB, Finset.mem_union, Finset.mem_filter]; tauto
      have hd : Disjoint KA KB := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← hu, Finset.card_union_of_disjoint hd]
    rw [hpartC, Finset.card_union_of_disjoint hdisjC, hS1_card, hS2_card, hK_split]
    change KA.card + KB.card + KB.card = KA.card + 2 * KB.card
    omega
  -- Sum `|compVerts Gtu C| / 2` over all components `C`!
  have hsum_comp :
      ∑ C : Gtu.ConnectedComponent, (compVerts Gtu C).card / 2 =
        (∑ D : Gx.ConnectedComponent, ((compVerts Gx D).filter fun x => x.1 ∈ A).card / 2) +
        ((Finset.univ \ A) \ X).card := by
    have h1 : ∀ C : Gtu.ConnectedComponent,
        (compVerts Gtu C).card / 2 =
          ((compVerts Gx (eC C)).filter fun x => x.1 ∈ A).card / 2 +
          ((compVerts Gx (eC C)).filter fun x => x.1 ∉ A).card := fun C => by
      rw [hcomp_card C]; omega
    simp_rw [h1]
    rw [Finset.sum_add_distrib,
        Equiv.sum_comp eC (fun D => ((compVerts Gx D).filter fun x => x.1 ∈ A).card / 2),
        Equiv.sum_comp eC (fun D => ((compVerts Gx D).filter fun x => x.1 ∉ A).card)]
    congr 1
    -- `∑ D, |(compVerts Gx D).filter (·.1 ∉ A)| = |((univ \ A) \ X)|`.
    have hbi : ∑ D : Gx.ConnectedComponent, ((compVerts Gx D).filter fun x => x.1 ∉ A).card =
        (Finset.univ.filter fun x : {v : V // v ∉ X} => x.1 ∉ A).card := by
      have hdisj : ∀ D₁ ∈ (Finset.univ : Finset Gx.ConnectedComponent),
          ∀ D₂ ∈ Finset.univ, D₁ ≠ D₂ →
            Disjoint ((compVerts Gx D₁).filter fun x => x.1 ∉ A)
                     ((compVerts Gx D₂).filter fun x => x.1 ∉ A) :=
        fun D₁ _ D₂ _ hne => (compVerts_disjoint hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← Finset.card_biUnion hdisj]
      congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, mem_compVerts]
      exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨Gx.connectedComponentMk x, rfl, hx⟩⟩
    rw [hbi]
    refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, x.2⟩
    · intro v hv
      obtain ⟨hv1, hvX⟩ := Finset.mem_sdiff.mp hv
      exact ⟨⟨v, hvX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv1).2⟩, rfl⟩
  have hobj_eq : obj U = gallaiBound G A X + (Finset.univ \ A).card := by
    have hpart_B : (X \ A).card + ((Finset.univ \ A) \ X).card = (Finset.univ \ A).card := by
      have hu : (X \ A) ∪ ((Finset.univ \ A) \ X) = Finset.univ \ A := by
        ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      have hd : Disjoint (X \ A) ((Finset.univ \ A) \ X) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      rw [← Finset.card_union_of_disjoint hd, hu]
    change U.card + ∑ C : Gtu.ConnectedComponent, (compVerts Gtu C).card / 2 =
      X.card + (∑ D : Gx.ConnectedComponent, ((compVerts Gx D).filter fun x => x.1 ∈ A).card / 2) +
      (Finset.univ \ A).card
    rw [hU_card, hsum_comp]
    omega
  -- Also `matchingNumber Gt ≤ obj U` by weak Tutte–Berge, so `matchingNumber Gt = obj U = gallaiBound G A X + |V \ A|`!
  have hweak_U : matchingNumber Gt ≤ obj U := by
    obtain ⟨Mopt, hMopt, hMopt_card⟩ := exists_isMaxMatching Gt
    have hw := tutte_berge_weak Gt Mopt U hMopt
    have hid := tutte_berge_floor_identity Gt U
    dsimp only [obj]
    omega
  have hnu_eq : matchingNumber Gt = gallaiBound G A X + (Finset.univ \ A).card := by
    have h0 : matchingNumber Gt = obj U₀ := hTB_floor
    omega
  -- Extract `gallaiBound G A X` disjoint `A`-paths from a maximum matching of `Gt`!
  obtain ⟨Mmax, hMmax, hMmax_card⟩ := exists_isMaxMatching Gt
  have hhas : HasKDisjointAPaths G A (gallaiBound G A X) :=
    hasKDisjointAPaths_of_twinMatching G A hMmax (by omega)
  have hge : gallaiBound G A X ≤ maxAPaths G A :=
    (hasKDisjointAPaths_iff_le_maxAPaths G A _).mp hhas
  have hle : maxAPaths G A ≤ gallaiBound G A X := gallai_aPaths_weak G A X
  exact ⟨X, le_antisymm hle hge⟩

end GallaiAPaths

/-! ## Section 3: Mader's `S`-Paths Theorem (1978) via Schrijver's (2001) Short Proof, Indexed Family API, & Exact Collapses -/

section MaderSPaths

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite family `S` of pairwise disjoint nonempty terminal subsets of `V`. -/
def IsDisjointFamily (S : Finset (Finset V)) : Prop :=
  (∀ X ∈ S, X.Nonempty) ∧ (S : Set (Finset V)).PairwiseDisjoint id

/-- Union `⋃ S` of all terminal sets in the family `S`. -/
def sUnion (S : Finset (Finset V)) : Finset V :=
  S.biUnion id

omit [Fintype V] in
lemma mem_sUnion {S : Finset (Finset V)} {v : V} :
    v ∈ sUnion S ↔ ∃ X ∈ S, v ∈ X := by
  simp [sUnion]

omit [Fintype V] in
lemma sUnion_unique_part {S : Finset (Finset V)} (hS : IsDisjointFamily S)
    {X Y : Finset V} (hX : X ∈ S) (hY : Y ∈ S) {v : V} (hvX : v ∈ X) (hvY : v ∈ Y) :
    X = Y := by
  by_contra hne
  exact Finset.disjoint_left.mp (hS.2 hX hY hne) hvX hvY

/-- Edge set `E(p) ⊆ Sym2 V` traversed by a vertex list `p`. -/
def pathEdges : List V → Finset (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | a :: b :: rest => insert s(a, b) (pathEdges (b :: rest))

omit [Fintype V] in
lemma mem_pathEdges_iff {p : List V} {e : Sym2 V} :
    e ∈ pathEdges p ↔ ∃ (i : ℕ) (hi : i + 1 < p.length), e = s(p[i], p[i + 1]) := by
  induction p with
  | nil => simp [pathEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons b rest =>
      simp only [pathEdges, Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨i + 1, by simp at hi ⊢; omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => exact Or.inl rfl
        | succ j => exact Or.inr ⟨j, by simp at hi ⊢; omega, rfl⟩

omit [Fintype V] in
lemma mem_pathEdges_verts {p : List V} {u v : V} (he : s(u, v) ∈ pathEdges p) :
    u ∈ p ∧ v ∈ p := by
  obtain ⟨i, hi, hseq⟩ := mem_pathEdges_iff.mp he
  rw [Sym2.eq_iff] at hseq
  rcases hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨List.getElem_mem (by omega), List.getElem_mem hi⟩
  · exact ⟨List.getElem_mem hi, List.getElem_mem (by omega)⟩

omit [Fintype V] in
lemma pathEdges_reverse (p : List V) : pathEdges p.reverse = pathEdges p := by
  ext e
  rw [mem_pathEdges_iff, mem_pathEdges_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.length_reverse] at hi
    refine ⟨p.length - 2 - i, by omega, ?_⟩
    rw [List.getElem_reverse, List.getElem_reverse, Sym2.eq_swap]
    have h1 : p.length - 1 - i = p.length - 2 - i + 1 := by omega
    have h2 : p.length - 1 - (i + 1) = p.length - 2 - i := by omega
    simp [h1, h2]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨p.length - 2 - i, by rw [List.length_reverse]; omega, ?_⟩
    rw [List.getElem_reverse, List.getElem_reverse, Sym2.eq_swap]
    have h1 : p.length - 1 - (p.length - 2 - i) = i + 1 := by omega
    have h2 : p.length - 1 - (p.length - 2 - i + 1) = i := by omega
    simp [h1, h2]

lemma pathEdges_sub_edgeFinset {G : SimpleGraph V} {p : List V} (hch : p.IsChain G.Adj) :
    pathEdges p ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := mem_pathEdges_iff.mp he
  exact SimpleGraph.mem_edgeFinset.mpr (List.isChain_iff_getElem.mp hch i hi)

omit [Fintype V] in
lemma pathEdges_take_union_drop {p : List V} {i : ℕ} (hi : i < p.length) :
    pathEdges p = pathEdges (p.take (i + 1)) ∪ pathEdges (p.drop i) := by
  ext e
  simp only [Finset.mem_union, mem_pathEdges_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases hji : j < i
    · left
      refine ⟨j, by rw [List.length_take]; omega, ?_⟩
      simp [List.getElem_take]
    · right
      refine ⟨j - i, by rw [List.length_drop]; omega, ?_⟩
      have h1 : i + (j - i) = j := by omega
      have h2 : i + (j - i + 1) = j + 1 := by omega
      simp [List.getElem_drop, h1, h2]
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · rw [List.length_take] at hj
      refine ⟨j, by omega, ?_⟩
      simp [List.getElem_take]
    · rw [List.length_drop] at hj
      refine ⟨i + j, by omega, ?_⟩
      have h1 : i + (j + 1) = i + j + 1 := by omega
      simp [List.getElem_drop, h1]

omit [Fintype V] in
lemma pathEdges_take_disjoint_drop {p : List V} (hnd : p.Nodup) {i : ℕ} (hi : i < p.length) :
    Disjoint (pathEdges (p.take (i + 1))) (pathEdges (p.drop i)) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨j, hj, rfl⟩ := mem_pathEdges_iff.mp he1
  obtain ⟨k, hk, hseq⟩ := mem_pathEdges_iff.mp he2
  rw [List.length_take] at hj
  rw [List.length_drop] at hk
  simp only [List.getElem_take, List.getElem_drop] at hseq
  rw [Sym2.eq_iff] at hseq
  rcases hseq with ⟨h1, _⟩ | ⟨h1, _⟩
  · have hidx := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i + k, by omega⟩) h1
    simp only [Fin.mk.injEq] at hidx
    omega
  · have hidx := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i + (k + 1), by omega⟩) h1
    simp only [Fin.mk.injEq] at hidx
    omega

omit [Fintype V] [DecidableEq V] in
lemma isChain_take {G : SimpleGraph V} {p : List V} (hch : p.IsChain G.Adj) (n : ℕ) :
    (p.take n).IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [List.length_take] at hi
  simp only [List.getElem_take]
  exact List.isChain_iff_getElem.mp hch i (by omega)

omit [Fintype V] [DecidableEq V] in
lemma isChain_drop {G : SimpleGraph V} {p : List V} (hch : p.IsChain G.Adj) (n : ℕ) :
    (p.drop n).IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [List.length_drop] at hi
  simp only [List.getElem_drop]
  have h1 : n + (i + 1) = n + i + 1 := by omega
  have hstep := List.isChain_iff_getElem.mp hch (n + i) (by omega)
  have hidx : p[n + (i + 1)]'(by omega) = p[n + i + 1]'(by omega) := by congr 1
  rw [hidx]
  exact hstep

omit [Fintype V] [DecidableEq V] in
lemma isChain_reverse {G : SimpleGraph V} {p : List V} (hch : p.IsChain G.Adj) :
    p.reverse.IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hstep := List.isChain_iff_getElem.mp hch (p.length - 2 - i) (by omega)
  have h1 : p[p.length - 1 - i]'(by omega) = p[p.length - 2 - i + 1]'(by omega) := by
    congr 1; omega
  have h2 : p[p.length - 1 - (i + 1)]'(by omega) = p[p.length - 2 - i]'(by omega) := by
    congr 1; omega
  rw [h1, h2]
  exact hstep.symm

omit [Fintype V] [DecidableEq V] in
private lemma mem_tail_dropLast_iff_getElem {p : List V} {v : V} :
    v ∈ p.tail.dropLast ↔ ∃ (i : ℕ) (hi : i < p.length), 0 < i ∧ i + 1 < p.length ∧ p[i]'hi = v := by
  constructor
  · intro hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    rw [List.length_dropLast, List.length_tail] at hj
    refine ⟨j + 1, by omega, by omega, by omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]
  · rintro ⟨i, hi, hi0, hi1, rfl⟩
    have h1 : (p.tail.dropLast)[i - 1]'(by rw [List.length_dropLast, List.length_tail]; omega) = p[i]'hi := by
      rw [List.getElem_dropLast, List.getElem_tail]
      congr 1; omega
    rw [← h1]
    exact List.getElem_mem _

omit [Fintype V] [DecidableEq V] in
private lemma mem_of_mem_tail_dropLast {p : List V} {v : V} (hv : v ∈ p.tail.dropLast) : v ∈ p := by
  obtain ⟨i, hi, _, _, rfl⟩ := mem_tail_dropLast_iff_getElem.mp hv
  exact List.getElem_mem hi

omit [Fintype V] [DecidableEq V] in
private lemma ne_head_and_last_of_mem_tail_dropLast {p : List V} (hne : p ≠ []) (hnd : p.Nodup)
    {v : V} (hv : v ∈ p.tail.dropLast) : v ≠ p.head hne ∧ v ≠ p.getLast hne := by
  obtain ⟨i, hi, hi0, hi1, rfl⟩ := mem_tail_dropLast_iff_getElem.mp hv
  constructor
  · intro h
    rw [List.head_eq_getElem_zero hne] at h
    have hidx := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨0, by omega⟩) h
    simp only [Fin.mk.injEq] at hidx; omega
  · intro h
    rw [List.getLast_eq_getElem hne] at h
    have hidx := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨p.length - 1, by omega⟩) h
    simp only [Fin.mk.injEq] at hidx; omega

omit [Fintype V] [DecidableEq V] in
private lemma mem_tail_dropLast_of_ne_head_last {p : List V} (hne : p ≠ [])
    {v : V} (hv : v ∈ p) (h1 : v ≠ p.head hne) (h2 : v ≠ p.getLast hne) :
    v ∈ p.tail.dropLast := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  refine mem_tail_dropLast_iff_getElem.mpr ⟨i, hi, ?_, ?_, rfl⟩
  · by_contra h0
    have hi0 : i = 0 := by omega
    apply h1; rw [List.head_eq_getElem_zero hne]; congr 1
  · by_contra hge
    have hilast : i = p.length - 1 := by omega
    apply h2; rw [List.getLast_eq_getElem hne]; congr 1

omit [Fintype V] in
/-- Glue two simple paths `p₁` (ending at `w`) and `p₂` (starting at `w`) that intersect ONLY at `w`. -/
lemma glue_simple_paths {G : SimpleGraph V} {p₁ p₂ : List V} {w : V}
    (h1ne : p₁ ≠ []) (h2ne : p₂ ≠ [])
    (h1nd : p₁.Nodup) (h2nd : p₂.Nodup)
    (h1ch : p₁.IsChain G.Adj) (h2ch : p₂.IsChain G.Adj)
    (h1last : p₁.getLast h1ne = w) (h2head : p₂.head h2ne = w)
    (hinter : ∀ v ∈ p₁, v ∈ p₂ → v = w) :
    let q := p₁.dropLast ++ p₂
    ∃ hqne : q ≠ [],
      q.Nodup ∧ q.IsChain G.Adj ∧
      q.head hqne = p₁.head h1ne ∧ q.getLast hqne = p₂.getLast h2ne ∧
      (∀ v, v ∈ q ↔ v ∈ p₁ ∨ v ∈ p₂) ∧
      pathEdges q = pathEdges p₁ ∪ pathEdges p₂ ∧
      (∀ v ∈ q.tail.dropLast,
        v ∈ p₁.tail.dropLast ∨ v ∈ p₂.tail.dropLast ∨
          (v = w ∧ w ≠ p₁.head h1ne ∧ w ≠ p₂.getLast h2ne)) := by
  intro q
  have hqne : q ≠ [] := List.append_ne_nil_of_right_ne_nil p₁.dropLast h2ne
  have h1split : p₁ = p₁.dropLast ++ [w] := by
    rw [← h1last]; exact (List.dropLast_append_getLast h1ne).symm
  have hw_not_drop : w ∉ p₁.dropLast := by
    have hnd' : (p₁.dropLast ++ [w]).Nodup := h1split ▸ h1nd
    rw [List.nodup_append] at hnd'
    intro hw
    exact hnd'.2.2 w hw w (List.mem_singleton_self w) rfl
  have hqnd : q.Nodup := by
    rw [List.nodup_append]
    refine ⟨h1nd.sublist (List.dropLast_sublist p₁), h2nd, fun a ha b hb heq => ?_⟩
    subst heq
    exact hw_not_drop (hinter a (List.dropLast_subset p₁ ha) hb ▸ ha)
  have hqch : q.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hqlen : q.length = p₁.dropLast.length + p₂.length := List.length_append
    have hdlen : p₁.dropLast.length = p₁.length - 1 := List.length_dropLast
    have hp1pos : 0 < p₁.length := List.length_pos_of_ne_nil h1ne
    have hp2pos : 0 < p₂.length := List.length_pos_of_ne_nil h2ne
    by_cases h1 : i + 1 < p₁.dropLast.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      have hsub := List.isChain_iff_getElem.mp h1ch i (by omega)
      simp only [List.getElem_dropLast]
      exact hsub
    · by_cases h2 : i < p₁.dropLast.length
      · have hi_eq : i = p₁.dropLast.length - 1 := by omega
        rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
        have hi0 : i + 1 - p₁.dropLast.length = 0 := by omega
        have h20 : p₂[i + 1 - p₁.dropLast.length]'(by omega) = w := by
          have : p₂[i + 1 - p₁.dropLast.length]'(by omega) = p₂[0]'hp2pos := by congr 1
          rw [this, ← List.head_eq_getElem_zero h2ne, h2head]
        rw [h20]
        have hstep := List.isChain_iff_getElem.mp h1ch i (by omega)
        have hlast_idx : p₁[i + 1]'(by omega) = w := by
          have : i + 1 = p₁.length - 1 := by omega
          have hge : p₁[i + 1]'(by omega) = p₁[p₁.length - 1]'(by omega) := by congr 1
          rw [hge, ← List.getLast_eq_getElem h1ne, h1last]
        rw [hlast_idx] at hstep
        simp only [List.getElem_dropLast]
        exact hstep
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hk : i + 1 - p₁.dropLast.length = (i - p₁.dropLast.length) + 1 := by omega
        have hstep := List.isChain_iff_getElem.mp h2ch (i - p₁.dropLast.length) (by omega)
        have hge : p₂[i + 1 - p₁.dropLast.length]'(by omega) =
            p₂[(i - p₁.dropLast.length) + 1]'(by omega) := by congr 1
        rw [hge]
        exact hstep
  have hqhead : q.head hqne = p₁.head h1ne := by
    cases hd : p₁.dropLast with
    | nil =>
      have hp1_eq : p₁ = [w] := by rw [h1split, hd]; rfl
      have hq_eq : q = p₂ := by simp [q, hd]
      have h1 : q.head hqne = p₂.head h2ne := by congr 1
      have h2 : p₁.head h1ne = ([w] : List V).head (List.cons_ne_nil _ _) := by congr 1
      rw [h1, h2head, h2, List.head_cons]
    | cons a as =>
      have hne_d : p₁.dropLast ≠ [] := by rw [hd]; exact List.cons_ne_nil _ _
      have h1 : q.head hqne = p₁.dropLast.head hne_d := List.head_append_of_ne_nil hne_d
      have h2 : (p₁.dropLast ++ [w]).head (by rw [← h1split]; exact h1ne) = p₁.dropLast.head hne_d :=
        List.head_append_of_ne_nil hne_d
      have h3 : p₁.head h1ne = (p₁.dropLast ++ [w]).head (by rw [← h1split]; exact h1ne) := by congr 1
      rw [h1, h3, h2]
  have hqlast : q.getLast hqne = p₂.getLast h2ne :=
    List.getLast_append_right h2ne
  have hqmem : ∀ v, v ∈ q ↔ v ∈ p₁ ∨ v ∈ p₂ := by
    intro v
    simp only [q, List.mem_append]
    constructor
    · rintro (h | h)
      · exact Or.inl (List.dropLast_subset p₁ h)
      · exact Or.inr h
    · rintro (h | h)
      · rw [h1split, List.mem_append, List.mem_singleton] at h
        rcases h with h' | rfl
        · exact Or.inl h'
        · exact Or.inr (h2head ▸ List.head_mem h2ne)
      · exact Or.inr h
  have hqedges : pathEdges q = pathEdges p₁ ∪ pathEdges p₂ := by
    have hq_take : q.take (p₁.dropLast.length + 1) = p₁ := by
      have h1 : q.take (p₁.dropLast.length + 1) = p₁.dropLast ++ p₂.take 1 := by
        dsimp only [q]
        rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      rw [h1]
      conv_rhs => rw [h1split]
      congr 1
      cases p₂ with
      | nil => exact (h2ne rfl).elim
      | cons x xs =>
        simp only [List.head_cons] at h2head
        subst h2head; rfl
    have hq_drop : q.drop p₁.dropLast.length = p₂ := by
      dsimp only [q]
      rw [List.drop_append, List.drop_of_length_le le_rfl, Nat.sub_self, List.drop_zero, List.nil_append]
    have hlt : p₁.dropLast.length < q.length := by
      simp [q, List.length_pos_of_ne_nil h2ne]
    rw [pathEdges_take_union_drop hlt, hq_take, hq_drop]
  have hqint : ∀ v ∈ q.tail.dropLast,
      v ∈ p₁.tail.dropLast ∨ v ∈ p₂.tail.dropLast ∨
        (v = w ∧ w ≠ p₁.head h1ne ∧ w ≠ p₂.getLast h2ne) := by
    intro v hv
    have hv_mem : v ∈ q := mem_of_mem_tail_dropLast hv
    have ⟨hv_ne_head, hv_ne_last⟩ := ne_head_and_last_of_mem_tail_dropLast hqne hqnd hv
    rw [hqhead] at hv_ne_head
    rw [hqlast] at hv_ne_last
    by_cases hvw : v = w
    · exact Or.inr (Or.inr ⟨hvw, hvw ▸ hv_ne_head, hvw ▸ hv_ne_last⟩)
    · rcases (hqmem v).mp hv_mem with hv1 | hv2
      · exact Or.inl (mem_tail_dropLast_of_ne_head_last h1ne hv1 hv_ne_head (h1last.symm ▸ hvw))
      · exact Or.inr (Or.inl (mem_tail_dropLast_of_ne_head_last h2ne hv2 (h2head.symm ▸ hvw) hv_ne_last))
  exact ⟨hqne, hqnd, hqch, hqhead, hqlast, hqmem, hqedges, hqint⟩

/-- An `S`-path in `G` (for family `S : Finset (Finset V)`): simple path of length `≥ 2` whose
endpoints lie in distinct parts of `S` and whose internal vertices avoid `⋃ S`. -/
def IsSPathFam (G : SimpleGraph V) (S : Finset (Finset V)) (p : List V) : Prop :=
  ∃ hne : p ≠ [], p.Nodup ∧ p.IsChain G.Adj ∧ 2 ≤ p.length ∧
    (∃ X ∈ S, ∃ Y ∈ S, X ≠ Y ∧ p.head hne ∈ X ∧ p.getLast hne ∈ Y) ∧
    (∀ v ∈ p.tail.dropLast, v ∉ sUnion S)

omit [Fintype V] in
lemma isSPathFam_reverse {G : SimpleGraph V} {S : Finset (Finset V)} {p : List V}
    (hp : IsSPathFam G S p) : IsSPathFam G S p.reverse := by
  rcases hp with ⟨hne, hnd, hch, hlen, ⟨X, hX, Y, hY, hXY, hh, hl⟩, hint⟩
  refine ⟨List.reverse_ne_nil_iff.mpr hne, List.nodup_reverse.mpr hnd, isChain_reverse hch,
    by simp [hlen], ⟨Y, hY, X, hX, hXY.symm, ?_, ?_⟩, ?_⟩
  · rwa [List.head_reverse]
  · rwa [List.getLast_reverse]
  · intro v hv
    apply hint v
    have h1 : p.reverse.tail.dropLast = p.tail.dropLast.reverse := by
      cases p with
      | nil => exact (hne rfl).elim
      | cons a t =>
        cases t with
        | nil => simp
        | cons b rest =>
          have hne_br : b :: rest ≠ [] := List.cons_ne_nil _ _
          have hsplit := List.dropLast_append_getLast hne_br
          have hrev : (a :: b :: rest).reverse =
              (b :: rest).getLast hne_br :: ((b :: rest).dropLast.reverse ++ [a]) := by
            conv_lhs => rw [← hsplit]
            simp [List.reverse_append]
          rw [hrev, List.tail_cons, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
              List.dropLast_singleton, List.append_nil, List.tail_cons]
    rw [h1, List.mem_reverse] at hv
    exact hv

omit [Fintype V] in
lemma isSPathFam_mem_sUnion_iff {G : SimpleGraph V} {S : Finset (Finset V)} {p : List V}
    (hp : IsSPathFam G S p) {v : V} (hv : v ∈ p) :
    v ∈ sUnion S ↔ v = p.head hp.choose ∨ v = p.getLast hp.choose := by
  rcases hp with ⟨hne, _, _, _, ⟨X, hX, Y, hY, _, hh, hl⟩, hint⟩
  constructor
  · intro hvS
    by_contra hneither
    push Not at hneither
    exact hint v (mem_tail_dropLast_of_ne_head_last hne hv hneither.1 hneither.2) hvS
  · rintro (rfl | rfl)
    · exact mem_sUnion.mpr ⟨X, hX, hh⟩
    · exact mem_sUnion.mpr ⟨Y, hY, hl⟩

/-- `G` has `k` pairwise vertex-disjoint `S`-paths (family form). -/
def HasKDisjointSPathsFam (G : SimpleGraph V) (S : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ P : Fin k → List V,
    (∀ i : Fin k, IsSPathFam G S (P i)) ∧
    ∀ i j : Fin k, i ≠ j → ∀ v : V, v ∈ P i → v ∉ P j

/-- Maximum number of pairwise vertex-disjoint `S`-paths (family form). -/
noncomputable def maxSPathsFam (G : SimpleGraph V) (S : Finset (Finset V)) : ℕ :=
  sSup {k : ℕ | HasKDisjointSPathsFam G S k}

omit [Fintype V] in
lemma hasKDisjointSPathsFam_zero (G : SimpleGraph V) (S : Finset (Finset V)) :
    HasKDisjointSPathsFam G S 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

omit [Fintype V] in
lemma hasKDisjointSPathsFam_mono_k {G : SimpleGraph V} {S : Finset (Finset V)} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : HasKDisjointSPathsFam G S k₂) : HasKDisjointSPathsFam G S k₁ := by
  obtain ⟨P, hP, hdisj⟩ := h
  refine ⟨fun i => P (Fin.castLE hle i), fun i => hP _, fun i j hij v hv => ?_⟩
  exact hdisj (Fin.castLE hle i) (Fin.castLE hle j) (fun heq => hij (Fin.castLE_injective hle heq)) v hv

lemma hasKDisjointSPathsFam_two_mul_le {G : SimpleGraph V} {S : Finset (Finset V)} {k : ℕ}
    (h : HasKDisjointSPathsFam G S k) : 2 * k ≤ Fintype.card V := by
  obtain ⟨P, hP, hdisj⟩ := h
  let sets : Fin k → Finset V := fun i => (P i).toFinset
  have hpw : Pairwise (fun i j : Fin k => Disjoint (sets i) (sets j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hdisj i j hij v (List.mem_toFinset.mp hvi) (List.mem_toFinset.mp hvj)
  have hcard : ∀ i : Fin k, 2 ≤ (sets i).card := fun i => by
    rcases hP i with ⟨_, hnd, _, hlen, _, _⟩
    rwa [List.toFinset_card_of_nodup hnd]
  calc 2 * k = ∑ _i : Fin k, 2 := by simp [mul_comm]
    _ ≤ ∑ i : Fin k, (sets i).card := Finset.sum_le_sum fun i _ => hcard i
    _ = (Finset.univ.biUnion sets).card := (Finset.card_biUnion (fun i _ j _ hij => hpw hij)).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

lemma bddAbove_hasKDisjointSPathsFam (G : SimpleGraph V) (S : Finset (Finset V)) :
    BddAbove {k : ℕ | HasKDisjointSPathsFam G S k} :=
  ⟨Fintype.card V, fun k hk => by have := hasKDisjointSPathsFam_two_mul_le hk; omega⟩

lemma hasKDisjointSPathsFam_max (G : SimpleGraph V) (S : Finset (Finset V)) :
    HasKDisjointSPathsFam G S (maxSPathsFam G S) :=
  Nat.sSup_mem ⟨0, hasKDisjointSPathsFam_zero G S⟩ (bddAbove_hasKDisjointSPathsFam G S)

lemma hasKDisjointSPathsFam_iff_le_max (G : SimpleGraph V) (S : Finset (Finset V)) (k : ℕ) :
    HasKDisjointSPathsFam G S k ↔ k ≤ maxSPathsFam G S :=
  ⟨fun hk => le_csSup (bddAbove_hasKDisjointSPathsFam G S) hk,
   fun hle => hasKDisjointSPathsFam_mono_k hle (hasKDisjointSPathsFam_max G S)⟩

/-- Boundary `B(U)` of a part `U` relative to terminal union `T` and separator `U₀`:
vertices of `U` belonging to `T` or adjacent to a vertex outside `U₀ ∪ U`. -/
noncomputable def maderBoundary (G : SimpleGraph V) (T U₀ U : Finset V) : Finset V :=
  U.filter fun v => v ∈ T ∨ ∃ w : V, w ∉ U₀ ∧ w ∉ U ∧ G.Adj v w

/-- A Mader partition `(U₀, parts)` of `V` for `(G, S)`: `U₀` and `parts` partition `V`, and every
`S`-path meets `U₀` or traverses an edge with both endpoints inside some `U ∈ parts`. -/
structure MaderPartitionFam (G : SimpleGraph V) (S : Finset (Finset V)) where
  U₀ : Finset V
  parts : Finset (Finset V)
  parts_disj : (parts : Set (Finset V)).PairwiseDisjoint id
  disj_U₀ : ∀ U ∈ parts, Disjoint U₀ U
  cover : U₀ ∪ parts.biUnion id = Finset.univ
  blocks : ∀ p : List V, IsSPathFam G S p →
    (∃ v ∈ p, v ∈ U₀) ∨
    (∃ U ∈ parts, ∃ (i : ℕ) (hi : i + 1 < p.length), p[i] ∈ U ∧ p[i + 1] ∈ U)

/-- Objective value `|U₀| + ∑_{U ∈ parts} ⌊|B(U)| / 2⌋` of a Mader partition. -/
noncomputable def MaderPartitionFam.val {G : SimpleGraph V} {S : Finset (Finset V)}
    (P : MaderPartitionFam G S) : ℕ :=
  P.U₀.card + ∑ U ∈ P.parts, (maderBoundary G (sUnion S) P.U₀ U).card / 2

/-- Any `S`-path avoiding `U₀` and traversing an edge inside `U` visits at least two distinct
vertices of `maderBoundary G (sUnion S) U₀ U`. -/
lemma isSPathFam_two_boundary_verts {G : SimpleGraph V} {S : Finset (Finset V)}
    {U₀ U : Finset V} {p : List V} (hp : IsSPathFam G S p)
    (havoid : ∀ v ∈ p, v ∉ U₀) {i : ℕ} (hi : i + 1 < p.length)
    (hiU : p[i] ∈ U) (hi1U : p[i + 1] ∈ U) :
    ∃ a b : V, a ∈ p ∧ b ∈ p ∧ a ≠ b ∧
      a ∈ maderBoundary G (sUnion S) U₀ U ∧ b ∈ maderBoundary G (sUnion S) U₀ U := by
  rcases hp with ⟨hne, hnd, hch, _, ⟨X, hX, Y, hY, _, hh, hl⟩, _⟩
  -- Leftmost index `j ≤ i` such that `p[t] ∈ U` for all `j ≤ t ≤ i`.
  have hex_left : ∃ j : ℕ, j ≤ i ∧ ∀ t, j ≤ t → t ≤ i → ∃ ht : t < p.length, p[t] ∈ U :=
    ⟨i, le_rfl, fun t h1 h2 => ⟨by omega, by
      have hti : p[t]'(by omega) = p[i]'(by omega) := by congr 1; omega
      rwa [hti]⟩⟩
  let j := Nat.find hex_left
  have hj_spec := Nat.find_spec hex_left
  have hj_le : j ≤ i := hj_spec.1
  have hj_mem : p[j]'(by omega) ∈ U := (hj_spec.2 j le_rfl hj_le).2
  have hj_bd : p[j]'(by omega) ∈ maderBoundary G (sUnion S) U₀ U := by
    refine Finset.mem_filter.mpr ⟨hj_mem, ?_⟩
    by_cases hj0 : j = 0
    · left
      have h0 : p[j]'(by omega) = p.head hne := by
        rw [List.head_eq_getElem_zero hne]; congr 1
      rw [h0]
      exact mem_sUnion.mpr ⟨X, hX, hh⟩
    · right
      have hjm_notU : p[j - 1]'(by omega) ∉ U := by
        intro hmem
        have hlt : j - 1 < j := by omega
        apply Nat.find_min hex_left hlt
        refine ⟨by omega, fun t h1 h2 => ?_⟩
        by_cases hteq : t = j - 1
        · subst hteq; exact ⟨by omega, hmem⟩
        · exact hj_spec.2 t (by omega) h2
      have hstep := List.isChain_iff_getElem.mp hch (j - 1) (by omega)
      have hge : p[j - 1 + 1]'(by omega) = p[j]'(by omega) := by congr 1; omega
      rw [hge] at hstep
      exact ⟨p[j - 1]'(by omega), havoid _ (List.getElem_mem (by omega)), hjm_notU, hstep.symm⟩
  -- Rightmost index `k ≥ i + 1` (minimizing `p.length - 1 - k`) such that `p[t] ∈ U` for all `i + 1 ≤ t ≤ k`.
  have hex_right : ∃ d : ℕ, d ≤ p.length - 1 - (i + 1) ∧
      ∀ t, i + 1 ≤ t → t ≤ p.length - 1 - d → ∃ ht : t < p.length, p[t] ∈ U :=
    ⟨p.length - 1 - (i + 1), le_rfl, fun t h1 h2 =>
      ⟨by omega, by
        have hti : p[t]'(by omega) = p[i + 1]'hi := by congr 1; omega
        rwa [hti]⟩⟩
  let d := Nat.find hex_right
  have hd_spec := Nat.find_spec hex_right
  let k := p.length - 1 - d
  have hk_ge : i + 1 ≤ k := by omega
  have hk_lt : k < p.length := by omega
  have hk_mem : p[k]'hk_lt ∈ U := (hd_spec.2 k hk_ge le_rfl).2
  have hk_bd : p[k]'hk_lt ∈ maderBoundary G (sUnion S) U₀ U := by
    refine Finset.mem_filter.mpr ⟨hk_mem, ?_⟩
    by_cases hd0 : d = 0
    · left
      have hlast : p[k]'hk_lt = p.getLast hne := by
        rw [List.getLast_eq_getElem hne]; congr 1; omega
      rw [hlast]
      exact mem_sUnion.mpr ⟨Y, hY, hl⟩
    · right
      have hk1_lt : k + 1 < p.length := by omega
      have hk1_notU : p[k + 1]'hk1_lt ∉ U := by
        intro hmem
        have hlt : d - 1 < d := by omega
        apply Nat.find_min hex_right hlt
        refine ⟨by omega, fun t h1 h2 => ?_⟩
        by_cases hteq : t = k + 1
        · subst hteq; exact ⟨hk1_lt, hmem⟩
        · exact hd_spec.2 t h1 (by omega)
      have hstep := List.isChain_iff_getElem.mp hch k hk1_lt
      exact ⟨p[k + 1]'hk1_lt, havoid _ (List.getElem_mem hk1_lt), hk1_notU, hstep⟩
  have hne_jk : p[j]'(by omega) ≠ p[k]'hk_lt := by
    intro heq
    have hidx := List.nodup_iff_injective_getElem.mp hnd
      (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k, hk_lt⟩) heq
    simp only [Fin.mk.injEq] at hidx
    omega
  exact ⟨p[j]'(by omega), p[k]'hk_lt, List.getElem_mem (by omega), List.getElem_mem hk_lt,
    hne_jk, hj_bd, hk_bd⟩

/-- **Mader's `S`-Paths Weak Duality (Family Form):**
`maxSPathsFam G S ≤ P.val` for every Mader partition `P`. -/
theorem mader_sPaths_fam_weak (G : SimpleGraph V) (S : Finset (Finset V))
    (P : MaderPartitionFam G S) :
    maxSPathsFam G S ≤ P.val := by
  have hk_le : ∀ k : ℕ, HasKDisjointSPathsFam G S k → k ≤ P.val := by
    rintro k ⟨Paths, hPaths, hdisj⟩
    let I₀ : Finset (Fin k) := Finset.univ.filter fun idx => ∃ v ∈ Paths idx, v ∈ P.U₀
    have hI₀_le : I₀.card ≤ P.U₀.card := by
      choose f hf_mem hf_U₀ using fun idx : {idx : Fin k // idx ∈ I₀} =>
        (Finset.mem_filter.mp idx.2).2
      have hinj : Function.Injective f := by
        intro a b hab
        by_contra hne
        have hne_i : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
        exact hdisj a.1 b.1 hne_i (f a) (hf_mem a) (hab ▸ hf_mem b)
      calc I₀.card = Fintype.card {idx : Fin k // idx ∈ I₀} := (Fintype.card_coe I₀).symm
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ P.U₀.card := Finset.card_le_card fun v hv => by
            rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩; exact hf_U₀ a
    let rem : Finset (Fin k) := Finset.univ \ I₀
    have hrem_hit : ∀ idx ∈ rem, ∃ U ∈ P.parts,
        ∃ a b : V, a ∈ Paths idx ∧ b ∈ Paths idx ∧ a ≠ b ∧
          a ∈ maderBoundary G (sUnion S) P.U₀ U ∧ b ∈ maderBoundary G (sUnion S) P.U₀ U := by
      intro idx hidx
      have havoid : ∀ v ∈ Paths idx, v ∉ P.U₀ := by
        intro v hv hvU₀
        exact (Finset.mem_sdiff.mp hidx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hvU₀⟩)
      rcases P.blocks (Paths idx) (hPaths idx) with ⟨v, hv, hvU₀⟩ | ⟨U, hU, i, hi, hiU, hi1U⟩
      · exact (havoid v hv hvU₀).elim
      · exact ⟨U, hU, isSPathFam_two_boundary_verts (hPaths idx) havoid hi hiU hi1U⟩
    choose partOf hpartOf_mem hpartOf_two using fun idx : {idx : Fin k // idx ∈ rem} =>
      hrem_hit idx.1 idx.2
    let fiber (U : Finset V) : Finset {idx : Fin k // idx ∈ rem} :=
      Finset.univ.filter fun x => partOf x = U
    have hfiber_le : ∀ U ∈ P.parts, (fiber U).card ≤ (maderBoundary G (sUnion S) P.U₀ U).card / 2 := by
      intro U _
      have h2 : 2 * (fiber U).card ≤ (maderBoundary G (sUnion S) P.U₀ U).card := by
        choose a b ha hb hne haB hbB using fun x : {x : {idx : Fin k // idx ∈ rem} // x ∈ fiber U} =>
          (Finset.mem_filter.mp x.2).2 ▸ hpartOf_two x.1
        let g : {x : {idx : Fin k // idx ∈ rem} // x ∈ fiber U} × Bool → V :=
          fun p => if p.2 then a p.1 else b p.1
        have hg_inj : Function.Injective g := by
          rintro ⟨x₁, c₁⟩ ⟨x₂, c₂⟩ hEq
          by_cases hx : x₁ = x₂
          · subst hx
            cases c₁ <;> cases c₂
            · rfl
            · simp only [g, Bool.false_eq_true, ↓reduceIte] at hEq
              exact (hne x₁ hEq.symm).elim
            · simp only [g, Bool.false_eq_true, ↓reduceIte] at hEq
              exact (hne x₁ hEq).elim
            · rfl
          · have hne_i : x₁.1.1 ≠ x₂.1.1 := fun h => hx (Subtype.ext (Subtype.ext h))
            have hm1 : g (x₁, c₁) ∈ Paths x₁.1.1 := by cases c₁ <;> simp [g, ha, hb]
            have hm2 : g (x₂, c₂) ∈ Paths x₂.1.1 := by cases c₂ <;> simp [g, ha, hb]
            exact (hdisj _ _ hne_i _ hm1 (hEq ▸ hm2)).elim
        calc 2 * (fiber U).card
            = Fintype.card ({x : {idx : Fin k // idx ∈ rem} // x ∈ fiber U} × Bool) := by
              rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, mul_comm]
          _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
          _ ≤ (maderBoundary G (sUnion S) P.U₀ U).card := Finset.card_le_card fun v hv => by
              rcases Finset.mem_image.mp hv with ⟨⟨x, c⟩, _, rfl⟩
              cases c <;> simp [g, haB, hbB]
      omega
    have hrem_sum : rem.card = ∑ U ∈ P.parts, (fiber U).card := by
      rw [← Fintype.card_coe rem]
      exact Finset.card_eq_sum_card_fiberwise (f := partOf) (s := Finset.univ) (t := P.parts)
        fun x _ => hpartOf_mem x
    have hsplit : k = I₀.card + rem.card := by
      have hu : I₀ ∪ rem = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hd : Disjoint I₀ rem := Finset.disjoint_sdiff
      have hcard := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    calc k = I₀.card + rem.card := hsplit
      _ = I₀.card + ∑ U ∈ P.parts, (fiber U).card := by rw [hrem_sum]
      _ ≤ P.U₀.card + ∑ U ∈ P.parts, (maderBoundary G (sUnion S) P.U₀ U).card / 2 :=
        Nat.add_le_add hI₀_le (Finset.sum_le_sum hfiber_le)
  exact hk_le (maxSPathsFam G S) (hasKDisjointSPathsFam_max G S)

/-- Trivial Mader partition `(U₀ = univ, parts = ∅)` with value `|V|`. -/
def trivialMaderPartitionFam (G : SimpleGraph V) (S : Finset (Finset V)) :
    MaderPartitionFam G S where
  U₀ := Finset.univ
  parts := ∅
  parts_disj := by simp
  disj_U₀ := by simp
  cover := by simp
  blocks := fun p hp => Or.inl ⟨p.head hp.choose, List.head_mem hp.choose, Finset.mem_univ _⟩

/-- Minimum objective value of a Mader partition for `(G, S)`. -/
noncomputable def maderMinVal (G : SimpleGraph V) (S : Finset (Finset V)) : ℕ :=
  Nat.find (⟨Fintype.card V, ⟨trivialMaderPartitionFam G S, by
    simp [MaderPartitionFam.val, trivialMaderPartitionFam]⟩⟩ :
    ∃ m : ℕ, ∃ P : MaderPartitionFam G S, P.val = m)

lemma maderMinVal_spec (G : SimpleGraph V) (S : Finset (Finset V)) :
    ∃ P : MaderPartitionFam G S, P.val = maderMinVal G S :=
  Nat.find_spec (⟨Fintype.card V, ⟨trivialMaderPartitionFam G S, by
    simp [MaderPartitionFam.val, trivialMaderPartitionFam]⟩⟩ :
    ∃ m : ℕ, ∃ P : MaderPartitionFam G S, P.val = m)

lemma maderMinVal_le (G : SimpleGraph V) (S : Finset (Finset V)) (P : MaderPartitionFam G S) :
    maderMinVal G S ≤ P.val :=
  Nat.find_min' _ ⟨P, rfl⟩

/-- Cross-part unordered pairs `{x, y}` with `x ∈ X`, `y ∈ Y` for distinct `X, Y ∈ S`. -/
noncomputable def crossPairs (S : Finset (Finset V)) : Finset (Sym2 V) :=
  Finset.univ.filter fun e =>
    ∃ X ∈ S, ∃ Y ∈ S, X ≠ Y ∧ ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y)

/-- Schrijver's induction potential `|E(G)| + |Sym2 V \ crossPairs S|`. -/
noncomputable def schrijverPot (G : SimpleGraph V) (S : Finset (Finset V)) : ℕ :=
  G.edgeFinset.card + (Finset.univ \ crossPairs S).card

omit [Fintype V] in
/-- Discrete intermediate value lemma along a path whose edges all lie in `pathEdges P`:
if a walk starts at index `≤ iu` in `P` and ends at index `> iu` in `P`, then `P[iu]` occurs
strictly before the last element of the walk. -/
private lemma list_step_crosses_index {P q : List V} (hPnd : P.Nodup)
    (hqne : q ≠ []) (hsub : ∀ v ∈ q, v ∈ P)
    (hedges : pathEdges q ⊆ pathEdges P)
    {iu : ℕ} (hiu : iu < P.length)
    (hstart : ∃ i₀ : ℕ, ∃ hi₀ : i₀ < P.length, P[i₀] = q.head hqne ∧ i₀ ≤ iu)
    (hend : ∃ i₁ : ℕ, ∃ hi₁ : i₁ < P.length, P[i₁] = q.getLast hqne ∧ iu < i₁) :
    ∃ m : ℕ, ∃ hm : m + 1 < q.length, q[m]'(by omega) = P[iu] := by
  induction q with
  | nil => exact (hqne rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      obtain ⟨i₀, hi₀, h0, hle⟩ := hstart
      obtain ⟨i₁, hi₁, h1, hgt⟩ := hend
      simp only [List.head_cons, List.getLast_singleton] at h0 h1
      have heq := List.nodup_iff_injective_getElem.mp hPnd
        (a₁ := ⟨i₀, hi₀⟩) (a₂ := ⟨i₁, hi₁⟩) (h0.trans h1.symm)
      simp only [Fin.mk.injEq] at heq
      omega
    | cons b rest' =>
      obtain ⟨i₀, hi₀, h0, hle⟩ := hstart
      simp only [List.head_cons] at h0
      by_cases hi0_eq : i₀ = iu
      · subst hi0_eq
        exact ⟨0, by simp, h0.symm⟩
      · have hab_edge : s(a, b) ∈ pathEdges P :=
          hedges (by simp [pathEdges])
        obtain ⟨k, hk, hseq⟩ := mem_pathEdges_iff.mp hab_edge
        rw [Sym2.eq_iff] at hseq
        have hb_idx : ∃ ib : ℕ, ∃ hib : ib < P.length, P[ib] = b ∧ ib ≤ iu := by
          rcases hseq with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
          · have h1 := List.nodup_iff_injective_getElem.mp hPnd
              (a₁ := ⟨i₀, hi₀⟩) (a₂ := ⟨k, by omega⟩) (h0.trans ha_eq)
            simp only [Fin.mk.injEq] at h1
            exact ⟨k + 1, hk, hb_eq.symm, by omega⟩
          · have h1 := List.nodup_iff_injective_getElem.mp hPnd
              (a₁ := ⟨i₀, hi₀⟩) (a₂ := ⟨k + 1, hk⟩) (h0.trans ha_eq)
            simp only [Fin.mk.injEq] at h1
            exact ⟨k, by omega, hb_eq.symm, by omega⟩
        have hedges' : pathEdges (b :: rest') ⊆ pathEdges P := fun e he =>
          hedges (by simp [pathEdges, he])
        have hend' : ∃ i₁ : ℕ, ∃ hi₁ : i₁ < P.length, P[i₁] = (b :: rest').getLast (List.cons_ne_nil _ _) ∧ iu < i₁ := by
          obtain ⟨i₁, hi₁, h1, hgt⟩ := hend
          exact ⟨i₁, hi₁, by simpa [List.getLast_cons (List.cons_ne_nil b rest')] using h1, hgt⟩
        obtain ⟨m, hm, hqm⟩ := ih (List.cons_ne_nil _ _)
          (fun v hv => hsub v (List.mem_cons_of_mem a hv)) hedges' hb_idx hend'
        exact ⟨m + 1, by simp at hm ⊢; omega, hqm⟩

/-- **Mader's `S`-Paths Min-Max Theorem (1978, Schrijver 2001 Short Proof — Family Form):**
For every finite simple graph `G` and disjoint family `S` of nonempty terminal subsets,
there exists a Mader partition `P` attaining `maxSPathsFam G S = P.val`. -/
theorem mader_sPaths_fam_minMax (G : SimpleGraph V) (S : Finset (Finset V))
    (hS : IsDisjointFamily S) :
    ∃ P : MaderPartitionFam G S, maxSPathsFam G S = P.val := by
  suffices hmain : ∀ n : ℕ, ∀ (G : SimpleGraph V) (S : Finset (Finset V)),
      IsDisjointFamily S → schrijverPot G S = n →
      HasKDisjointSPathsFam G S (maderMinVal G S) by
    obtain ⟨P, hPval⟩ := maderMinVal_spec G S
    refine ⟨P, le_antisymm (mader_sPaths_fam_weak G S P) ?_⟩
    rw [hPval]
    exact (hasKDisjointSPathsFam_iff_le_max G S _).mp (hmain (schrijverPot G S) G S hS rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G S hS hpot
    let μ := maderMinVal G S
    -- Case 1: Some part `X ∈ S` spans an edge of `G`. Delete it!
    by_cases hspan : ∃ X ∈ S, ∃ a ∈ X, ∃ b ∈ X, G.Adj a b
    · obtain ⟨X, hX, a, ha, b, hb, hab⟩ := hspan
      let G' : SimpleGraph V := {
        Adj := fun u v => G.Adj u v ∧ s(u, v) ≠ s(a, b)
        symm := ⟨fun _ _ h => ⟨h.1.symm, fun hEq => h.2 (by rwa [Sym2.eq_swap] at hEq)⟩⟩
        loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩
      }
      have hab_mem : s(a, b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
      have hpot' : schrijverPot G' S < n := by
        rw [← hpot]
        dsimp only [schrijverPot]
        apply Nat.add_lt_add_right
        have hlt_any : ∀ (inst : Fintype G'.edgeSet), (@SimpleGraph.edgeFinset V G' inst).card < G.edgeFinset.card := by
          intro inst
          refine lt_of_le_of_lt (Finset.card_le_card ?_) (Finset.card_erase_lt_of_mem hab_mem)
          intro e he
          induction e using Sym2.ind with
          | h u v =>
            rw [SimpleGraph.mem_edgeFinset] at he
            exact Finset.mem_erase.mpr ⟨he.2, SimpleGraph.mem_edgeFinset.mpr he.1⟩
        exact hlt_any _
      -- No `S`-path of `G` uses edge `s(a, b)`.
      have hspath_iff : ∀ p : List V, IsSPathFam G S p ↔ IsSPathFam G' S p := by
        intro p
        constructor
        · rintro ⟨hne, hnd, hch, hlen, ⟨Xp, hXp, Yp, hYp, hXY, hh, hl⟩, hint⟩
          refine ⟨hne, hnd, ?_, hlen, ⟨Xp, hXp, Yp, hYp, hXY, hh, hl⟩, hint⟩
          rw [List.isChain_iff_getElem]
          intro i hi
          refine ⟨List.isChain_iff_getElem.mp hch i hi, fun hseq => ?_⟩
          have hmem_pi : p[i]'(by omega) ∈ X ∧ p[i + 1]'hi ∈ X := by
            rw [Sym2.eq_iff] at hseq
            rcases hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨ha, hb⟩
            · exact ⟨hb, ha⟩
          have hp_eq : ∀ {v : V}, v ∈ p → (v ∈ sUnion S ↔ v = p.head hne ∨ v = p.getLast hne) :=
            fun hv => isSPathFam_mem_sUnion_iff
              ⟨hne, hnd, hch, hlen, ⟨Xp, hXp, Yp, hYp, hXY, hh, hl⟩, hint⟩ hv
          have hi_end := (hp_eq (List.getElem_mem (by omega))).mp (mem_sUnion.mpr ⟨X, hX, hmem_pi.1⟩)
          have hi1_end := (hp_eq (List.getElem_mem hi)).mp (mem_sUnion.mpr ⟨X, hX, hmem_pi.2⟩)
          have hne_end : p[i]'(by omega) ≠ p[i + 1]'hi := G.ne_of_adj (List.isChain_iff_getElem.mp hch i hi)
          have hboth : p.head hne ∈ X ∧ p.getLast hne ∈ X := by
            rcases hi_end with h1 | h1 <;> rcases hi1_end with h2 | h2
            · exact (hne_end (h1.trans h2.symm)).elim
            · exact ⟨h1 ▸ hmem_pi.1, h2 ▸ hmem_pi.2⟩
            · exact ⟨h2 ▸ hmem_pi.2, h1 ▸ hmem_pi.1⟩
            · exact (hne_end (h1.trans h2.symm)).elim
          have h1 : Xp = X := sUnion_unique_part hS hXp hX hh hboth.1
          have h2 : Yp = X := sUnion_unique_part hS hYp hX hl hboth.2
          exact hXY (h1.trans h2.symm)
        · rintro ⟨hne, hnd, hch, hlen, hend, hint⟩
          refine ⟨hne, hnd, ?_, hlen, hend, hint⟩
          rw [List.isChain_iff_getElem]
          intro i hi
          exact (List.isChain_iff_getElem.mp hch i hi).1
      -- Deleting `s(a, b)` does not change `maderBoundary` for any `U` since `a, b ∈ sUnion S`!
      have hbd_eq : ∀ U₀ U : Finset V,
          maderBoundary G (sUnion S) U₀ U = maderBoundary G' (sUnion S) U₀ U := by
        intro U₀ U
        ext v
        simp only [maderBoundary, Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        constructor
        · rintro (hvT | ⟨w, hw0, hwU, hvw⟩)
          · exact Or.inl hvT
          · by_cases heq : s(v, w) = s(a, b)
            · left
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact mem_sUnion.mpr ⟨X, hX, ha⟩
              · exact mem_sUnion.mpr ⟨X, hX, hb⟩
            · exact Or.inr ⟨w, hw0, hwU, hvw, heq⟩
        · rintro (hvT | ⟨w, hw0, hwU, hvw, _⟩)
          · exact Or.inl hvT
          · exact Or.inr ⟨w, hw0, hwU, hvw⟩
      have hμ_le : μ ≤ maderMinVal G' S := by
        obtain ⟨P', hP'⟩ := maderMinVal_spec G' S
        let P : MaderPartitionFam G S := {
          U₀ := P'.U₀
          parts := P'.parts
          parts_disj := P'.parts_disj
          disj_U₀ := P'.disj_U₀
          cover := P'.cover
          blocks := fun p hp => P'.blocks p ((hspath_iff p).mp hp)
        }
        have hval_eq : P.val = P'.val := by
          simp only [MaderPartitionFam.val, P, hbd_eq]
        rw [← hP', ← hval_eq]
        exact maderMinVal_le G S P
      obtain ⟨Paths, hPaths, hdisj⟩ := ih (schrijverPot G' S) hpot' G' S hS rfl
      have hhas' : HasKDisjointSPathsFam G' S μ :=
        hasKDisjointSPathsFam_mono_k hμ_le ⟨Paths, hPaths, hdisj⟩
      obtain ⟨Paths', hPaths', hdisj'⟩ := hhas'
      exact ⟨Paths', fun i => (hspath_iff _).mpr (hPaths' i), hdisj'⟩
    push Not at hspan
    -- Now every `X ∈ S` is an independent set in `G`.
    -- Case 2: `S.card ≤ 1`: no `S`-paths exist, and singleton partition has value `0`.
    by_cases hScard : S.card ≤ 1
    · let partsSing : Finset (Finset V) := Finset.univ.image fun v : V => ({v} : Finset V)
      let P0 : MaderPartitionFam G S := {
        U₀ := ∅
        parts := partsSing
        parts_disj := by
          intro A hA B hB hAB
          rcases Finset.mem_image.mp hA with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hB with ⟨b, _, rfl⟩
          have hab : a ≠ b := fun h => hAB (by simp [h])
          exact Finset.disjoint_singleton.mpr hab
        disj_U₀ := fun _ _ => Finset.disjoint_empty_left _
        cover := by
          ext v
          simp only [partsSing, Finset.mem_union, Finset.notMem_empty, false_or, Finset.mem_biUnion,
            Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
          exact ⟨{v}, ⟨v, rfl⟩, Finset.mem_singleton_self v⟩
        blocks := fun p hp => by
          rcases hp with ⟨_, _, _, _, ⟨X, hX, Y, hY, hXY, _, _⟩, _⟩
          have h2 : 2 ≤ S.card := by
            have hsub : ({X, Y} : Finset (Finset V)) ⊆ S := by
              intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
              rcases hZ with rfl | rfl <;> assumption
            calc 2 = ({X, Y} : Finset (Finset V)).card := (Finset.card_pair hXY).symm
              _ ≤ S.card := Finset.card_le_card hsub
          omega
      }
      have hP0_val : P0.val = 0 := by
        simp only [MaderPartitionFam.val, P0, Finset.card_empty, zero_add]
        apply Finset.sum_eq_zero
        intro U hU
        rcases Finset.mem_image.mp hU with ⟨v, _, rfl⟩
        have hle1 : (maderBoundary G (sUnion S) ∅ {v}).card ≤ 1 := by
          calc (maderBoundary G (sUnion S) ∅ {v}).card
              ≤ ({v} : Finset V).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = 1 := Finset.card_singleton v
        omega
      have hμ0 : μ = 0 := Nat.eq_zero_of_le_zero (hP0_val ▸ maderMinVal_le G S P0)
      change HasKDisjointSPathsFam G S μ
      rw [hμ0]
      exact hasKDisjointSPathsFam_zero G S
    have hSge2 : 2 ≤ S.card := by omega
    -- Case 3: Every `X ∈ S` is a singleton `{x}` — collapses directly to `gallai_aPaths_minMax`!
    by_cases hall1 : ∀ X ∈ S, X.card = 1
    · let A := sUnion S
      obtain ⟨Xstar, hXstar⟩ := gallai_aPaths_minMax G A
      let Gx := deleteVerts G Xstar
      let compImg : Gx.ConnectedComponent → Finset V := fun C =>
        (compVerts Gx C).map ⟨Subtype.val, Subtype.val_injective⟩
      have hcompImg_inj : Function.Injective compImg := by
        intro C₁ C₂ heq
        obtain ⟨x, hx⟩ := C₁.exists_rep
        have hmem1 : x.1 ∈ compImg C₁ := Finset.mem_map.mpr ⟨x, by rw [mem_compVerts]; exact hx, rfl⟩
        rw [heq] at hmem1
        rcases Finset.mem_map.mp hmem1 with ⟨y, hy, hxy⟩
        have hyx : y = x := Subtype.ext hxy
        rw [mem_compVerts, hyx] at hy
        exact hx.symm.trans hy
      let Pstar : MaderPartitionFam G S := {
        U₀ := Xstar
        parts := Finset.univ.image compImg
        parts_disj := by
          intro U₁ hU₁ U₂ hU₂ hne
          rcases Finset.mem_image.mp hU₁ with ⟨C₁, _, rfl⟩
          rcases Finset.mem_image.mp hU₂ with ⟨C₂, _, rfl⟩
          have hCne : C₁ ≠ C₂ := fun h => hne (by subst h; rfl)
          change Disjoint (compImg C₁) (compImg C₂)
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rcases Finset.mem_map.mp hv1 with ⟨x₁, hx₁, rfl⟩
          rcases Finset.mem_map.mp hv2 with ⟨x₂, hx₂, hx21⟩
          have hx_eq : x₂ = x₁ := Subtype.ext hx21
          exact Finset.disjoint_left.mp (compVerts_disjoint hCne) hx₁ (hx_eq ▸ hx₂)
        disj_U₀ := by
          intro U hU
          rcases Finset.mem_image.mp hU with ⟨C, _, rfl⟩
          rw [Finset.disjoint_left]
          intro v hvX hvU
          rcases Finset.mem_map.mp hvU with ⟨x, _, rfl⟩
          exact x.2 hvX
        cover := by
          ext v
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
            true_and, id_eq, iff_true]
          by_cases hvX : v ∈ Xstar
          · exact Or.inl hvX
          · right
            refine ⟨compImg (Gx.connectedComponentMk ⟨v, hvX⟩), ⟨_, rfl⟩, ?_⟩
            exact Finset.mem_map.mpr ⟨⟨v, hvX⟩, by rw [mem_compVerts], rfl⟩
        blocks := fun p hp => by
          by_cases hhit : ∃ v ∈ p, v ∈ Xstar
          · exact Or.inl hhit
          · right
            push Not at hhit
            rcases hp with ⟨_, _, hch, hlen, _, _⟩
            have h0_notX : p[0]'(by omega) ∉ Xstar := hhit _ (List.getElem_mem (by omega))
            have h1_notX : p[1]'(by omega) ∉ Xstar := hhit _ (List.getElem_mem (by omega))
            have hadj01 : Gx.Adj ⟨p[0]'(by omega), h0_notX⟩ ⟨p[1]'(by omega), h1_notX⟩ :=
              List.isChain_iff_getElem.mp hch 0 (by omega)
            let C := Gx.connectedComponentMk ⟨p[0]'(by omega), h0_notX⟩
            refine ⟨compImg C, Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩, 0, by omega, ?_, ?_⟩
            · exact Finset.mem_map.mpr ⟨⟨p[0]'(by omega), h0_notX⟩, by rw [mem_compVerts], rfl⟩
            · exact Finset.mem_map.mpr ⟨⟨p[1]'(by omega), h1_notX⟩,
                by rw [mem_compVerts]; exact (SimpleGraph.ConnectedComponent.sound hadj01.reachable).symm, rfl⟩
      }
      have hbd_comp : ∀ C : Gx.ConnectedComponent,
          (maderBoundary G A Xstar (compImg C)).card =
            ((compVerts Gx C).filter fun x => x.1 ∈ A).card := by
        intro C
        refine Finset.card_bij
          (fun v hv => ⟨v, by
            have hvU : v ∈ compImg C := (Finset.mem_filter.mp hv).1
            rcases Finset.mem_map.mp hvU with ⟨x, _, rfl⟩
            exact x.2⟩) ?_ ?_ ?_
        · intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvU, hvA | ⟨w, hwX, hwU, hvw⟩⟩
          · rcases Finset.mem_map.mp hvU with ⟨x, hxC, rfl⟩
            exact Finset.mem_filter.mpr ⟨hxC, hvA⟩
          · rcases Finset.mem_map.mp hvU with ⟨x, hxC, rfl⟩
            have hreach : Gx.Reachable x ⟨w, hwX⟩ := SimpleGraph.Adj.reachable hvw
            have hwC : ⟨w, hwX⟩ ∈ compVerts Gx C := by
              rw [mem_compVerts] at hxC ⊢
              exact (SimpleGraph.ConnectedComponent.sound hreach).symm.trans hxC
            exact (hwU (Finset.mem_map.mpr ⟨⟨w, hwX⟩, hwC, rfl⟩)).elim
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxC, hxA⟩
          refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, hxC, rfl⟩, Or.inl hxA⟩,
            Subtype.ext rfl⟩
      have hPstar_val : Pstar.val = gallaiBound G A Xstar := by
        simp only [MaderPartitionFam.val, Pstar, gallaiBound]
        congr 1
        rw [Finset.sum_image (fun C₁ _ C₂ _ h => hcompImg_inj h)]
        exact Finset.sum_congr rfl fun C _ => by rw [hbd_comp C]
      have hμ_le_gal : μ ≤ maxAPaths G A := by
        rw [hXstar, ← hPstar_val]
        exact maderMinVal_le G S Pstar
      obtain ⟨Paths, hPathsA, hdisjA⟩ :=
        (hasKDisjointAPaths_iff_le_maxAPaths G A μ).mpr hμ_le_gal
      refine ⟨Paths, fun i => ?_, hdisjA⟩
      rcases hPathsA i with ⟨hne, hnd, hch, hlen, hhA, hlA, hintA⟩
      obtain ⟨X, hX, hhX⟩ := mem_sUnion.mp hhA
      obtain ⟨Y, hY, hlY⟩ := mem_sUnion.mp hlA
      have hXY : X ≠ Y := by
        intro hEq
        subst hEq
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hall1 X hX)
        rw [hz, Finset.mem_singleton] at hhX hlY
        have hhd_ne_last : (Paths i).head hne ≠ (Paths i).getLast hne := by
          rw [List.head_eq_getElem_zero hne, List.getLast_eq_getElem hne]
          intro heq
          have hidx := List.nodup_iff_injective_getElem.mp hnd
            (a₁ := ⟨0, by omega⟩) (a₂ := ⟨(Paths i).length - 1, by omega⟩) heq
          simp only [Fin.mk.injEq] at hidx
          omega
        exact hhd_ne_last (hhX.trans hlY.symm)
      exact ⟨hne, hnd, hch, hlen, ⟨X, hX, Y, hY, hXY, hhX, hlY⟩, hintA⟩
    -- Case 4 (Schrijver's Main Step): `∃ X ∈ S, 2 ≤ X.card`!
    push Not at hall1
    obtain ⟨X, hX, hXne1⟩ := hall1
    have hXge2 : 2 ≤ X.card := by
      have hpos : 0 < X.card := Finset.card_pos.mpr (hS.1 X hX)
      omega
    obtain ⟨s, hsX⟩ := hS.1 X hX
    let Xs := X.erase s
    have hXs_ne : Xs.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hsX]; omega)
    let S' : Finset (Finset V) := insert ({s} : Finset V) (insert Xs (S.erase X))
    have hS'_fam : IsDisjointFamily S' := by
      constructor
      · intro Z hZ
        simp only [S', Finset.mem_insert, Finset.mem_erase] at hZ
        rcases hZ with rfl | rfl | ⟨_, hZS⟩
        · exact Finset.singleton_nonempty s
        · exact hXs_ne
        · exact hS.1 Z hZS
      · intro Z₁ hZ₁ Z₂ hZ₂ hne
        simp only [Finset.mem_coe, S', Finset.mem_insert, Finset.mem_erase] at hZ₁ hZ₂
        have hdisj_s_Xs : Disjoint ({s} : Finset V) Xs := by simp [Xs]
        have hdisj_s_oth : ∀ Z ∈ S, Z ≠ X → Disjoint ({s} : Finset V) Z := fun Z hZ hZX =>
          (hS.2 hX hZ hZX.symm).mono_left (Finset.singleton_subset_iff.mpr hsX)
        have hdisj_Xs_oth : ∀ Z ∈ S, Z ≠ X → Disjoint Xs Z := fun Z hZ hZX =>
          (hS.2 hX hZ hZX.symm).mono_left (Finset.erase_subset s X)
        rcases hZ₁ with rfl | rfl | ⟨h1ne, h1S⟩ <;> rcases hZ₂ with rfl | rfl | ⟨h2ne, h2S⟩
        · exact (hne rfl).elim
        · exact hdisj_s_Xs
        · exact hdisj_s_oth Z₂ h2S h2ne
        · exact hdisj_s_Xs.symm
        · exact (hne rfl).elim
        · exact hdisj_Xs_oth Z₂ h2S h2ne
        · exact (hdisj_s_oth Z₁ h1S h1ne).symm
        · exact (hdisj_Xs_oth Z₁ h1S h1ne).symm
        · exact hS.2 h1S h2S hne
    have hsUnion_S' : sUnion S' = sUnion S := by
      ext v
      simp only [mem_sUnion, S', Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨Z, rfl | rfl | ⟨_, hZ⟩, hv⟩
        · exact ⟨X, hX, (Finset.mem_singleton.mp hv).symm ▸ hsX⟩
        · exact ⟨X, hX, (Finset.mem_erase.mp hv).2⟩
        · exact ⟨Z, hZ, hv⟩
      · rintro ⟨Z, hZ, hv⟩
        by_cases hZX : Z = X
        · subst Z
          by_cases hvs : v = s
          · exact ⟨{s}, Or.inl rfl, Finset.mem_singleton.mpr hvs⟩
          · exact ⟨Xs, Or.inr (Or.inl rfl), Finset.mem_erase.mpr ⟨hvs, hv⟩⟩
        · exact ⟨Z, Or.inr (Or.inr ⟨hZX, hZ⟩), hv⟩
    have hS_to_S' : ∀ p : List V, IsSPathFam G S p → IsSPathFam G S' p := by
      rintro p ⟨hne, hnd, hch, hlen, ⟨Xp, hXp, Yp, hYp, hXY, hh, hl⟩, hint⟩
      refine ⟨hne, hnd, hch, hlen, ?_, by rwa [hsUnion_S']⟩
      have liftPart : ∀ Z ∈ S, ∀ v ∈ Z, ∃ Z' ∈ S', v ∈ Z' ∧ Z' ⊆ Z := by
        intro Z hZ v hv
        by_cases hZX : Z = X
        · subst Z
          by_cases hvs : v = s
          · exact ⟨{s}, Finset.mem_insert_self _ _, Finset.mem_singleton.mpr hvs,
              Finset.singleton_subset_iff.mpr hsX⟩
          · exact ⟨Xs, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              Finset.mem_erase.mpr ⟨hvs, hv⟩, Finset.erase_subset s X⟩
        · exact ⟨Z, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hZX, hZ⟩)),
            hv, Subset.rfl⟩
      obtain ⟨Xp', hXp', hh', hXp'_sub⟩ := liftPart Xp hXp _ hh
      obtain ⟨Yp', hYp', hl', hYp'_sub⟩ := liftPart Yp hYp _ hl
      have hne' : Xp' ≠ Yp' := by
        intro hEq
        exact Finset.disjoint_left.mp (hS.2 hXp hYp hXY) (hXp'_sub hh') (hYp'_sub (hEq ▸ hh'))
      exact ⟨Xp', hXp', Yp', hYp', hne', hh', hl'⟩
    have hcross_S' : crossPairs S ⊂ crossPairs S' := by
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro e he
        obtain ⟨Xp, hXp, Yp, hYp, hXY, x, hx, y, hy, rfl⟩ := (Finset.mem_filter.mp he).2
        have liftPart : ∀ Z ∈ S, ∀ v ∈ Z, ∃ Z' ∈ S', v ∈ Z' ∧ Z' ⊆ Z := by
          intro Z hZ v hv
          by_cases hZX : Z = X
          · subst Z
            by_cases hvs : v = s
            · exact ⟨{s}, Finset.mem_insert_self _ _, Finset.mem_singleton.mpr hvs,
                Finset.singleton_subset_iff.mpr hsX⟩
            · exact ⟨Xs, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                Finset.mem_erase.mpr ⟨hvs, hv⟩, Finset.erase_subset s X⟩
          · exact ⟨Z, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hZX, hZ⟩)),
              hv, Subset.rfl⟩
        obtain ⟨Xp', hXp', hx', hsubX⟩ := liftPart Xp hXp x hx
        obtain ⟨Yp', hYp', hy', hsubY⟩ := liftPart Yp hYp y hy
        have hne' : Xp' ≠ Yp' := fun hEq =>
          Finset.disjoint_left.mp (hS.2 hXp hYp hXY) (hsubX hx') (hsubY (hEq ▸ hx'))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Xp', hXp', Yp', hYp', hne', x, hx', y, hy', rfl⟩
      · intro heq
        obtain ⟨t, ht⟩ := hXs_ne
        have hst_S' : s(s, t) ∈ crossPairs S' := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, {s}, Finset.mem_insert_self _ _,
            Xs, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_, s,
            Finset.mem_singleton_self s, t, ht, rfl⟩
          intro hEq
          have hs_in : s ∈ Xs := hEq ▸ Finset.mem_singleton_self s
          exact (Finset.mem_erase.mp hs_in).1 rfl
        rw [← heq] at hst_S'
        obtain ⟨Xp, hXp, Yp, hYp, hXY, x, hx, y, hy, hseq⟩ := (Finset.mem_filter.mp hst_S').2
        rw [Sym2.eq_iff] at hseq
        have htX : t ∈ X := (Finset.mem_erase.mp ht).2
        rcases hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hXY ((sUnion_unique_part hS hXp hX hx hsX).trans (sUnion_unique_part hS hYp hX hy htX).symm)
        · exact hXY ((sUnion_unique_part hS hXp hX hx htX).trans (sUnion_unique_part hS hYp hX hy hsX).symm)
    have hpot_S' : schrijverPot G S' < n := by
      rw [← hpot, schrijverPot, schrijverPot]
      have hcard : (crossPairs S).card < (crossPairs S').card := Finset.card_lt_card hcross_S'
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (crossPairs S))
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (crossPairs S'))
      omega
    have hμ_le_S' : μ ≤ maderMinVal G S' := by
      obtain ⟨P', hP'⟩ := maderMinVal_spec G S'
      let P : MaderPartitionFam G S := {
        U₀ := P'.U₀
        parts := P'.parts
        parts_disj := P'.parts_disj
        disj_U₀ := P'.disj_U₀
        cover := P'.cover
        blocks := fun p hp => P'.blocks p (hS_to_S' p hp)
      }
      have hval : P.val = P'.val := by simp [MaderPartitionFam.val, P, hsUnion_S']
      rw [← hP', ← hval]
      exact maderMinVal_le G S P
    obtain ⟨PFam, hPFam_path, hPFam_disj⟩ :=
      hasKDisjointSPathsFam_mono_k hμ_le_S' (ih (schrijverPot G S') hpot_S' G S' hS'_fam rfl)
    -- If every `PFam i` is already an `S`-path, we are done!
    by_cases hPFam_allS : ∀ i : Fin μ, IsSPathFam G S (PFam i)
    · exact ⟨PFam, hPFam_allS, hPFam_disj⟩
    push Not at hPFam_allS
    obtain ⟨i₀, hi₀_notS⟩ := hPFam_allS
    -- `PFam i₀` must connect `s` to `Xs`, and every other `PFam i` (`i ≠ i₀`) IS an `S`-path!
    have hS'_or_X : ∀ p : List V, (hp : IsSPathFam G S' p) →
        IsSPathFam G S p ∨
        (p.head hp.choose = s ∧ p.getLast hp.choose ∈ Xs) ∨
        (p.head hp.choose ∈ Xs ∧ p.getLast hp.choose = s) := by
      intro p hp
      rcases hp with ⟨hne, hnd, hch, hlen, ⟨Xp, hXp, Yp, hYp, hXY, hh, hl⟩, hint⟩
      rw [hsUnion_S'] at hint
      have part_to_S : ∀ Z' ∈ S', ∃ Z ∈ S, Z' ⊆ Z ∧ (Z = X ↔ Z' = {s} ∨ Z' = Xs) := by
        intro Z' hZ'
        simp only [S', Finset.mem_insert, Finset.mem_erase] at hZ'
        rcases hZ' with rfl | rfl | ⟨hZX, hZS⟩
        · exact ⟨X, hX, Finset.singleton_subset_iff.mpr hsX, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩
        · exact ⟨X, hX, Finset.erase_subset s X, ⟨fun _ => Or.inr rfl, fun _ => rfl⟩⟩
        · refine ⟨Z', hZS, Subset.rfl, ⟨fun h => (hZX h).elim, ?_⟩⟩
          rintro (rfl | rfl)
          · exact (Finset.disjoint_left.mp (hS.2 hZS hX hZX) (Finset.mem_singleton_self s) hsX).elim
          · obtain ⟨t, ht⟩ := hXs_ne
            exact (Finset.disjoint_left.mp (hS.2 hZS hX hZX) ht (Finset.mem_erase.mp ht).2).elim
      obtain ⟨Xs1, hXs1, hsub1, hiff1⟩ := part_to_S Xp hXp
      obtain ⟨Ys1, hYs1, hsub2, hiff2⟩ := part_to_S Yp hYp
      by_cases hsame : Xs1 = Ys1
      · subst hsame
        have hXeq : Xs1 = X := by
          by_contra hneX
          have h1' : Xp ∈ S.erase X := by
            simp only [S', Finset.mem_insert] at hXp
            rcases hXp with rfl | rfl | h'
            · exact (hneX (hiff1.mpr (Or.inl rfl))).elim
            · exact (hneX (hiff1.mpr (Or.inr rfl))).elim
            · exact h'
          have h2' : Yp ∈ S.erase X := by
            simp only [S', Finset.mem_insert] at hYp
            rcases hYp with rfl | rfl | h'
            · exact (hneX (hiff2.mpr (Or.inl rfl))).elim
            · exact (hneX (hiff2.mpr (Or.inr rfl))).elim
            · exact h'
          have hXpS : Xp ∈ S := (Finset.mem_erase.mp h1').2
          have hYpS : Yp ∈ S := (Finset.mem_erase.mp h2').2
          have h1eq : Xp = Xs1 := sUnion_unique_part hS hXpS hXs1 hh (hsub1 hh)
          have h2eq : Yp = Xs1 := sUnion_unique_part hS hYpS hXs1 hl (hsub2 hl)
          exact hXY (h1eq.trans h2eq.symm)
        have h1 := hiff1.mp hXeq
        have h2 := hiff2.mp hXeq
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact (hXY rfl).elim
        · exact Or.inr (Or.inl ⟨Finset.mem_singleton.mp hh, hl⟩)
        · exact Or.inr (Or.inr ⟨hh, Finset.mem_singleton.mp hl⟩)
        · exact (hXY rfl).elim
      · exact Or.inl ⟨hne, hnd, hch, hlen, ⟨Xs1, hXs1, Ys1, hYs1, hsame, hsub1 hh, hsub2 hl⟩, hint⟩
    have hi₀_ends : ((PFam i₀).head (hPFam_path i₀).choose = s ∧ (PFam i₀).getLast (hPFam_path i₀).choose ∈ Xs) ∨
        ((PFam i₀).head (hPFam_path i₀).choose ∈ Xs ∧ (PFam i₀).getLast (hPFam_path i₀).choose = s) :=
      (hS'_or_X (PFam i₀) (hPFam_path i₀)).resolve_left hi₀_notS
    have hs_in_i₀ : s ∈ PFam i₀ := by
      rcases hi₀_ends with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1 ▸ List.head_mem _
      · exact h2 ▸ List.getLast_mem _
    have hPFam_other_S : ∀ i : Fin μ, i ≠ i₀ → IsSPathFam G S (PFam i) := by
      intro i hi
      rcases hS'_or_X (PFam i) (hPFam_path i) with hSpath | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hSpath
      · exact (hPFam_disj i i₀ hi s (h1 ▸ List.head_mem _) hs_in_i₀).elim
      · exact (hPFam_disj i i₀ hi s (h2 ▸ List.getLast_mem _) hs_in_i₀).elim
    -- Since `X` is independent in `G`, `PFam i₀` has length `≥ 3`, so `u = (PFam i₀)[1]` is internal & `∉ sUnion S`!
    have hi₀_len3 : 3 ≤ (PFam i₀).length := by
      rcases hPFam_path i₀ with ⟨hne, _, hch, hlen, _, _⟩
      by_contra hlt
      have hlen2 : (PFam i₀).length = 2 := by omega
      have hadj01 := List.isChain_iff_getElem.mp hch 0 (by omega)
      have hhd_eq : (PFam i₀)[0]'(by omega) = (PFam i₀).head hne := (List.head_eq_getElem_zero hne).symm
      have hlt_eq : (PFam i₀)[1]'(by omega) = (PFam i₀).getLast hne := by
        rw [List.getLast_eq_getElem hne]; congr 1; omega
      rw [hhd_eq, hlt_eq] at hadj01
      rcases hi₀_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hspan X hX s hsX _ (Finset.mem_erase.mp h2).2 (h1 ▸ hadj01)
      · exact hspan X hX _ (Finset.mem_erase.mp h1).2 s hsX (h2 ▸ hadj01)
    let u : V := (PFam i₀)[1]'(by omega)
    have hu_mem_i₀ : u ∈ PFam i₀ := List.getElem_mem (by omega)
    have hu_int_i₀ : u ∈ (PFam i₀).tail.dropLast := by
      cases hp0 : PFam i₀ with
      | nil => simp [hp0] at hi₀_len3
      | cons a rest =>
        cases rest with
        | nil => simp [hp0] at hi₀_len3
        | cons b rest' =>
          cases rest' with
          | nil => simp [hp0] at hi₀_len3
          | cons c rest'' =>
            have hu_eq : u = b := by simp [u, hp0]
            rw [hu_eq, List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
            exact List.mem_cons_self
    have hu_notS : u ∉ sUnion S := by
      have hint := (hPFam_path i₀).choose_spec.2.2.2.2
      rw [hsUnion_S'] at hint
      exact hint u hu_int_i₀
    -- Define `S'' = (S \ {X}) ∪ {X ∪ {u}}`.
    let Xu := insert u X
    let S'' : Finset (Finset V) := insert Xu (S.erase X)
    have hS''_fam : IsDisjointFamily S'' := by
      constructor
      · intro Z hZ
        simp only [S'', Finset.mem_insert, Finset.mem_erase] at hZ
        rcases hZ with rfl | ⟨_, hZS⟩
        · exact ⟨u, Finset.mem_insert_self u X⟩
        · exact hS.1 Z hZS
      · intro Z₁ hZ₁ Z₂ hZ₂ hne
        simp only [Finset.mem_coe, S'', Finset.mem_insert, Finset.mem_erase] at hZ₁ hZ₂
        have hdisj_Xu : ∀ Z ∈ S, Z ≠ X → Disjoint Xu Z := fun Z hZ hZX => by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rcases Finset.mem_insert.mp hv1 with rfl | hvX
          · exact hu_notS (mem_sUnion.mpr ⟨Z, hZ, hv2⟩)
          · exact Finset.disjoint_left.mp (hS.2 hX hZ hZX.symm) hvX hv2
        rcases hZ₁ with rfl | ⟨h1ne, h1S⟩ <;> rcases hZ₂ with rfl | ⟨h2ne, h2S⟩
        · exact (hne rfl).elim
        · exact hdisj_Xu Z₂ h2S h2ne
        · exact (hdisj_Xu Z₁ h1S h1ne).symm
        · exact hS.2 h1S h2S hne
    have hsUnion_S'' : sUnion S'' = insert u (sUnion S) := by
      ext v
      simp only [mem_sUnion, S'', Xu, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨Z, rfl | ⟨_, hZ⟩, hv⟩
        · rcases Finset.mem_insert.mp hv with rfl | hvX
          · exact Or.inl rfl
          · exact Or.inr ⟨X, hX, hvX⟩
        · exact Or.inr ⟨Z, hZ, hv⟩
      · rintro (rfl | ⟨Z, hZ, hv⟩)
        · exact ⟨Xu, Or.inl rfl, Finset.mem_insert_self u X⟩
        · by_cases hZX : Z = X
          · subst hZX; exact ⟨Xu, Or.inl rfl, Finset.mem_insert_of_mem hv⟩
          · exact ⟨Z, Or.inr ⟨hZX, hZ⟩, hv⟩
    have hcross_S'' : crossPairs S ⊂ crossPairs S'' := by
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro e he
        obtain ⟨Xp, hXp, Yp, hYp, hXY, x, hx, y, hy, rfl⟩ := (Finset.mem_filter.mp he).2
        have lift2 : ∀ Z ∈ S, ∀ v ∈ Z, ∃ Z'' ∈ S'', v ∈ Z'' ∧ (Z'' = Xu ↔ Z = X) := by
          intro Z hZ v hv
          by_cases hZX : Z = X
          · subst Z; exact ⟨Xu, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hv,
              ⟨fun _ => rfl, fun _ => rfl⟩⟩
          · refine ⟨Z, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hZX, hZ⟩), hv,
              ⟨fun hEq => ?_, fun h => (hZX h).elim⟩⟩
            exact (hu_notS (mem_sUnion.mpr ⟨Z, hZ, hEq ▸ Finset.mem_insert_self u X⟩)).elim
        obtain ⟨Xp'', hXp'', hx'', hiffX⟩ := lift2 Xp hXp x hx
        obtain ⟨Yp'', hYp'', hy'', hiffY⟩ := lift2 Yp hYp y hy
        have hne'' : Xp'' ≠ Yp'' := by
          intro hEq
          subst hEq
          by_cases hXu : Xp'' = Xu
          · exact hXY ((hiffX.mp hXu).trans (hiffY.mp hXu).symm)
          · have hXp_ne : Xp ≠ X := fun h => hXu (hiffX.mpr h)
            have hYp_ne : Yp ≠ X := fun h => hXu (hiffY.mpr h)
            have h1 : Xp'' ∈ S := by
              simp only [S'', Finset.mem_insert, Finset.mem_erase] at hXp''
              exact (hXp''.resolve_left hXu).2
            exact hXY ((sUnion_unique_part hS hXp h1 hx hx'').trans
              (sUnion_unique_part hS hYp h1 hy hy'').symm)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Xp'', hXp'', Yp'', hYp'', hne'', x, hx'', y, hy'', rfl⟩
      · intro heq
        -- Since `2 ≤ S.card`, pick `Y ∈ S \ {X}` and `y ∈ Y`; then `s(u, y) ∈ crossPairs S'' \ crossPairs S`!
        have hexY : (S.erase X).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hX]; omega)
        obtain ⟨Y, hY_er⟩ := hexY
        obtain ⟨hYX, hYS⟩ := Finset.mem_erase.mp hY_er
        obtain ⟨y, hyY⟩ := hS.1 Y hYS
        have huy_S'' : s(u, y) ∈ crossPairs S'' := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Xu, Finset.mem_insert_self _ _,
            Y, Finset.mem_insert_of_mem hY_er, ?_, u, Finset.mem_insert_self u X, y, hyY, rfl⟩
          intro hEq
          exact hu_notS (mem_sUnion.mpr ⟨Y, hYS, hEq ▸ Finset.mem_insert_self u X⟩)
        rw [← heq] at huy_S''
        obtain ⟨Xp, hXp, Yp, hYp, _, x, hx, z, hz, hseq⟩ := (Finset.mem_filter.mp huy_S'').2
        rw [Sym2.eq_iff] at hseq
        rcases hseq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hu_notS (mem_sUnion.mpr ⟨Xp, hXp, hx⟩)
        · exact hu_notS (mem_sUnion.mpr ⟨Yp, hYp, hz⟩)
    have hpot_S'' : schrijverPot G S'' < n := by
      rw [← hpot, schrijverPot, schrijverPot]
      have hcard : (crossPairs S).card < (crossPairs S'').card := Finset.card_lt_card hcross_S''
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (crossPairs S))
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (crossPairs S''))
      omega
    -- Every `MaderPartitionFam G S''` yields a `MaderPartitionFam G S` with `val_S ≤ val_{S''}`!
    have hμ_le_S'' : μ ≤ maderMinVal G S'' := by
      obtain ⟨P'', hP''⟩ := maderMinVal_spec G S''
      have hblocks_S : ∀ p : List V, IsSPathFam G S p →
          (∃ v ∈ p, v ∈ P''.U₀) ∨
          (∃ U ∈ P''.parts, ∃ (i : ℕ) (hi : i + 1 < p.length), p[i] ∈ U ∧ p[i + 1] ∈ U) := by
        intro p hp
        -- Either `u ∉ p` (so `p` is itself an `S''`-path!), or `u ∈ p` (take a subpath from the endpoint outside `X` to `u`!).
        by_cases hup : u ∈ p
        · rcases hp with ⟨hne, hnd, hch, hlen, ⟨Xp, hXp, Yp, hYp, hXY, hh, hl⟩, hint⟩
          -- Orient `p` so its head is NOT in `X` (`q` is either `p` or `p.reverse`).
          have hchoose : ∃ q : List V, ∃ hq : IsSPathFam G S q, u ∈ q ∧
              (∃ Z ∈ S, Z ≠ X ∧ q.head hq.choose ∈ Z) ∧
              (∀ v ∈ q, v ∈ p) ∧ (pathEdges q ⊆ pathEdges p) := by
            by_cases hXpX : Xp = X
            · have hYpX : Yp ≠ X := fun h => hXY (hXpX.trans h.symm)
              have hrev := isSPathFam_reverse ⟨hne, hnd, hch, hlen, ⟨Xp, hXp, Yp, hYp, hXY, hh, hl⟩, hint⟩
              refine ⟨p.reverse, hrev, List.mem_reverse.mpr hup, ⟨Yp, hYp, hYpX, ?_⟩,
                fun v hv => List.mem_reverse.mp hv, by rw [pathEdges_reverse]⟩
              rwa [List.head_reverse]
            · exact ⟨p, ⟨hne, hnd, hch, hlen, ⟨Xp, hXp, Yp, hYp, hXY, hh, hl⟩, hint⟩, hup,
                ⟨Xp, hXp, hXpX, hh⟩, fun _ h => h, Subset.rfl⟩
          obtain ⟨q, hq, huq, ⟨Z, hZS, hZX, hqhdZ⟩, hq_sub_p, hq_edges_p⟩ := hchoose
          rcases hq with ⟨hqne, hqnd, hqch, _, _, hqint⟩
          obtain ⟨iu, hiu, hqiu⟩ := List.mem_iff_getElem.mp huq
          have hiu_pos : 0 < iu := by
            by_contra h0
            have hiu0 : iu = 0 := by omega
            have hu_hd : u = q.head hqne := by
              rw [List.head_eq_getElem_zero hqne, ← hqiu]; congr 1
            exact hu_notS (mem_sUnion.mpr ⟨Z, hZS, hu_hd ▸ hqhdZ⟩)
          let q' := q.take (iu + 1)
          have hq'ne : q' ≠ [] := by
            intro h; have := congrArg List.length h
            rw [List.length_take, List.length_nil] at this; omega
          have hq'_spath'' : IsSPathFam G S'' q' := by
            refine ⟨hq'ne, hqnd.sublist (List.take_sublist _ _), isChain_take hqch _,
              by simp [q', List.length_take]; omega, ?_, ?_⟩
            · refine ⟨Z, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hZX, hZS⟩),
                Xu, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
              · intro hEq
                exact hu_notS (mem_sUnion.mpr ⟨Z, hZS, hEq ▸ Finset.mem_insert_self u X⟩)
              · have h0 : q'.head hq'ne = q.head hqne := by
                  rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [q', List.getElem_take]
                rw [h0]; exact hqhdZ
              · have hl : q'.getLast hq'ne = u := by
                  rw [List.getLast_eq_getElem hq'ne]
                  have hlen' : q'.length = iu + 1 := by simp [q', List.length_take]; omega
                  have hidx : q'[q'.length - 1]'(by omega) = q'[iu]'(by omega) := by congr 1; omega
                  rw [hidx]; simp [q', List.getElem_take, hqiu]
                rw [hl]; exact Finset.mem_insert_self u X
            · intro v hv
              obtain ⟨j, hj, hj_pos, hj_lt, rfl⟩ := mem_tail_dropLast_iff_getElem.mp hv
              have hlen' : q'.length = iu + 1 := by simp [q', List.length_take]; omega
              have hqj : q'[j]'hj = q[j]'(by omega) := by simp [q', List.getElem_take]
              rw [hqj, hsUnion_S'', Finset.mem_insert]
              rintro (hu_eq | hvS)
              · have hidx := List.nodup_iff_injective_getElem.mp hqnd
                  (a₁ := ⟨j, by omega⟩) (a₂ := ⟨iu, hiu⟩) (hu_eq.trans hqiu.symm)
                simp only [Fin.mk.injEq] at hidx; omega
              · exact hqint _ (mem_tail_dropLast_iff_getElem.mpr ⟨j, by omega, hj_pos, by omega, rfl⟩) hvS
          rcases P''.blocks q' hq'_spath'' with ⟨v, hvq', hvU₀⟩ | ⟨U, hU, i, hi, hiU, hi1U⟩
          · exact Or.inl ⟨v, hq_sub_p v (List.take_subset _ _ hvq'), hvU₀⟩
          · right
            have he_q' : s(q'[i]'(by omega), q'[i + 1]'hi) ∈ pathEdges q' :=
              mem_pathEdges_iff.mpr ⟨i, hi, rfl⟩
            have he_q : s(q'[i]'(by omega), q'[i + 1]'hi) ∈ pathEdges q := by
              rw [pathEdges_take_union_drop hiu]; exact Finset.mem_union_left _ he_q'
            obtain ⟨j, hj, hseq⟩ := mem_pathEdges_iff.mp (hq_edges_p he_q)
            rw [Sym2.eq_iff] at hseq
            rcases hseq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨U, hU, j, hj, h1 ▸ hiU, h2 ▸ hi1U⟩
            · exact ⟨U, hU, j, hj, h2 ▸ hi1U, h1 ▸ hiU⟩
        · -- `u ∉ p`, so `p` is directly an `S''`-path!
          have hp'' : IsSPathFam G S'' p := by
            rcases hp with ⟨hne, hnd, hch, hlen, ⟨Xp, hXp, Yp, hYp, hXY, hh, hl⟩, hint⟩
            refine ⟨hne, hnd, hch, hlen, ?_, ?_⟩
            · by_cases hXpX : Xp = X
              · subst Xp
                refine ⟨Xu, Finset.mem_insert_self _ _, Yp,
                  Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hXY.symm, hYp⟩), ?_,
                  Finset.mem_insert_of_mem hh, hl⟩
                intro hEq
                exact hu_notS (mem_sUnion.mpr ⟨Yp, hYp, hEq ▸ Finset.mem_insert_self u X⟩)
              · by_cases hYpX : Yp = X
                · subst Yp
                  refine ⟨Xp, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hXpX, hXp⟩),
                    Xu, Finset.mem_insert_self _ _, ?_, hh, Finset.mem_insert_of_mem hl⟩
                  intro hEq
                  exact hu_notS (mem_sUnion.mpr ⟨Xp, hXp, hEq ▸ Finset.mem_insert_self u X⟩)
                · exact ⟨Xp, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hXpX, hXp⟩),
                    Yp, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hYpX, hYp⟩), hXY, hh, hl⟩
            · intro v hv
              rw [hsUnion_S'', Finset.mem_insert]
              rintro (rfl | hvS)
              · exact hup (mem_of_mem_tail_dropLast hv)
              · exact hint v hv hvS
          exact P''.blocks p hp''
      let P : MaderPartitionFam G S := {
        U₀ := P''.U₀
        parts := P''.parts
        parts_disj := P''.parts_disj
        disj_U₀ := P''.disj_U₀
        cover := P''.cover
        blocks := hblocks_S
      }
      have hval_le : P.val ≤ P''.val := by
        simp only [MaderPartitionFam.val, P]
        apply Nat.add_le_add_left
        apply Finset.sum_le_sum
        intro U _
        apply Nat.div_le_div_right
        apply Finset.card_le_card
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvU, hvT | hnbr⟩
        · exact Finset.mem_filter.mpr ⟨hvU, Or.inl (by rw [hsUnion_S'']; exact Finset.mem_insert_of_mem hvT)⟩
        · exact Finset.mem_filter.mpr ⟨hvU, Or.inr hnbr⟩
      calc μ ≤ P.val := maderMinVal_le G S P
        _ ≤ P''.val := hval_le
        _ = maderMinVal G S'' := hP''
    -- Apply IH to `(G, S'')` to get `μ` disjoint `S''`-paths, chosen minimizing `|E(QFam) \ E(PFam)|`!
    have hexQFam : HasKDisjointSPathsFam G S'' μ :=
      hasKDisjointSPathsFam_mono_k hμ_le_S'' (ih (schrijverPot G S'') hpot_S'' G S'' hS''_fam rfl)
    let EPFam : Finset (Sym2 V) := Finset.univ.biUnion fun i : Fin μ => pathEdges (PFam i)
    let badEdges (QFam : Fin μ → List V) : ℕ :=
      ((Finset.univ.biUnion fun j : Fin μ => pathEdges (QFam j)) \ EPFam).card
    have hex_bad : ∃ m : ℕ, ∃ QFam : Fin μ → List V,
        (∀ j : Fin μ, IsSPathFam G S'' (QFam j)) ∧
        (∀ j₁ j₂ : Fin μ, j₁ ≠ j₂ → ∀ v, v ∈ QFam j₁ → v ∉ QFam j₂) ∧
        badEdges QFam = m := by
      obtain ⟨QFam, h1, h2⟩ := hexQFam
      exact ⟨badEdges QFam, QFam, h1, h2, rfl⟩
    let minBad := Nat.find hex_bad
    obtain ⟨QFam, hQFam_path, hQFam_disj, hQFam_min⟩ := Nat.find_spec hex_bad
    have hQFam_opt : ∀ QFam' : Fin μ → List V,
        (∀ j : Fin μ, IsSPathFam G S'' (QFam' j)) →
        (∀ j₁ j₂ : Fin μ, j₁ ≠ j₂ → ∀ v, v ∈ QFam' j₁ → v ∉ QFam' j₂) →
        badEdges QFam ≤ badEdges QFam' := fun QFam' h1 h2 => by
      rw [hQFam_min]; exact Nat.find_min' hex_bad ⟨QFam', h1, h2, rfl⟩
    -- If every `QFam j` is already an `S`-path, we are done!
    by_cases hQFam_allS : ∀ j : Fin μ, IsSPathFam G S (QFam j)
    · exact ⟨QFam, hQFam_allS, hQFam_disj⟩
    push Not at hQFam_allS
    obtain ⟨j₀, hj₀_notS⟩ := hQFam_allS
    -- Helper: an `S''`-path is an `S`-path unless `u` is one of its endpoints!
    have hS''_or_u : ∀ q : List V, (hq : IsSPathFam G S'' q) →
        IsSPathFam G S q ∨ q.head hq.choose = u ∨ q.getLast hq.choose = u := by
      intro q hq
      rcases hq with ⟨hne, hnd, hch, hlen, ⟨Xq, hXq, Yq, hYq, hXY, hh, hl⟩, hint⟩
      by_cases hhu : q.head hne = u
      · exact Or.inr (Or.inl hhu)
      · by_cases hlu : q.getLast hne = u
        · exact Or.inr (Or.inr hlu)
        · left
          have hlift : ∀ Z'' ∈ S'', ∀ v ∈ Z'', v ≠ u → ∃ Z ∈ S, v ∈ Z ∧ (Z = X ↔ Z'' = Xu) := by
            intro Z'' hZ'' v hv hvu
            simp only [S'', Finset.mem_insert, Finset.mem_erase] at hZ''
            rcases hZ'' with rfl | ⟨hZX, hZS⟩
            · exact ⟨X, hX, (Finset.mem_insert.mp hv).resolve_left hvu, ⟨fun _ => rfl, fun _ => rfl⟩⟩
            · refine ⟨Z'', hZS, hv, ⟨fun h => (hZX h).elim, fun hEq => ?_⟩⟩
              exact (hu_notS (mem_sUnion.mpr ⟨Z'', hZS, hEq ▸ Finset.mem_insert_self u X⟩)).elim
          obtain ⟨X1, hX1, hh1, hiff1⟩ := hlift Xq hXq _ hh hhu
          obtain ⟨Y1, hY1, hl1, hiff2⟩ := hlift Yq hYq _ hl hlu
          have hne1 : X1 ≠ Y1 := by
            intro hEq
            subst hEq
            by_cases hX1X : X1 = X
            · exact hXY ((hiff1.mp hX1X).trans (hiff2.mp hX1X).symm)
            · have h1 : Xq ≠ Xu := fun h => hX1X (hiff1.mpr h)
              have h2 : Yq ≠ Xu := fun h => hX1X (hiff2.mpr h)
              have hXqS : Xq ∈ S := by
                simp only [S'', Finset.mem_insert, Finset.mem_erase] at hXq
                exact (hXq.resolve_left h1).2
              have hYqS : Yq ∈ S := by
                simp only [S'', Finset.mem_insert, Finset.mem_erase] at hYq
                exact (hYq.resolve_left h2).2
              exact hXY ((sUnion_unique_part hS hXqS hX1 hh hh1).trans
                (sUnion_unique_part hS hYqS hX1 hl hl1).symm)
          refine ⟨hne, hnd, hch, hlen, ⟨X1, hX1, Y1, hY1, hne1, hh1, hl1⟩, ?_⟩
          intro v hv hvS
          exact hint v hv (by rw [hsUnion_S'']; exact Finset.mem_insert_of_mem hvS)
    have hu_end_j₀ : (QFam j₀).head (hQFam_path j₀).choose = u ∨ (QFam j₀).getLast (hQFam_path j₀).choose = u :=
      (hS''_or_u (QFam j₀) (hQFam_path j₀)).resolve_left hj₀_notS
    have hu_in_j₀ : u ∈ QFam j₀ := by
      rcases hu_end_j₀ with h1 | h2
      · exact h1 ▸ List.head_mem _
      · exact h2 ▸ List.getLast_mem _
    have hQFam_other_S : ∀ j : Fin μ, j ≠ j₀ → IsSPathFam G S (QFam j) := by
      intro j hj
      rcases hS''_or_u (QFam j) (hQFam_path j) with hSp | h1 | h2
      · exact hSp
      · exact (hQFam_disj j j₀ hj u (h1 ▸ List.head_mem _) hu_in_j₀).elim
      · exact (hQFam_disj j j₀ hj u (h2 ▸ List.getLast_mem _) hu_in_j₀).elim
    -- Count endpoints: `|Ends(PFam)| = 2μ = |Ends(QFam)|`, and `u ∈ Ends(QFam) \ Ends(PFam)`!
    let endPFam : Fin μ × Bool → V := fun p =>
      if p.2 then (PFam p.1).head (hPFam_path p.1).choose else (PFam p.1).getLast (hPFam_path p.1).choose
    let endQFam : Fin μ × Bool → V := fun p =>
      if p.2 then (QFam p.1).head (hQFam_path p.1).choose else (QFam p.1).getLast (hQFam_path p.1).choose
    have hendPFam_inj : Function.Injective endPFam := by
      rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hEq
      by_cases hi : i₁ = i₂
      · subst hi
        cases b₁ <;> cases b₂
        · rfl
        · simp only [endPFam, Bool.false_eq_true, ↓reduceIte] at hEq
          rcases hPFam_path i₁ with ⟨hne, hnd, _, hlen, _, _⟩
          rw [List.getLast_eq_getElem hne, List.head_eq_getElem_zero hne] at hEq
          have hidx := List.nodup_iff_injective_getElem.mp hnd
            (a₁ := ⟨(PFam i₁).length - 1, by omega⟩) (a₂ := ⟨0, by omega⟩) hEq
          simp only [Fin.mk.injEq] at hidx; omega
        · simp only [endPFam, Bool.false_eq_true, ↓reduceIte] at hEq
          rcases hPFam_path i₁ with ⟨hne, hnd, _, hlen, _, _⟩
          rw [List.getLast_eq_getElem hne, List.head_eq_getElem_zero hne] at hEq
          have hidx := List.nodup_iff_injective_getElem.mp hnd
            (a₁ := ⟨0, by omega⟩) (a₂ := ⟨(PFam i₁).length - 1, by omega⟩) hEq
          simp only [Fin.mk.injEq] at hidx; omega
        · rfl
      · have hm1 : endPFam (i₁, b₁) ∈ PFam i₁ := by
          cases b₁ <;> simp [endPFam, List.head_mem, List.getLast_mem]
        have hm2 : endPFam (i₂, b₂) ∈ PFam i₂ := by
          cases b₂ <;> simp [endPFam, List.head_mem, List.getLast_mem]
        exact (hPFam_disj i₁ i₂ hi _ hm1 (hEq ▸ hm2)).elim
    have hendQFam_inj : Function.Injective endQFam := by
      rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ hEq
      by_cases hj : j₁ = j₂
      · subst hj
        cases b₁ <;> cases b₂
        · rfl
        · simp only [endQFam, Bool.false_eq_true, ↓reduceIte] at hEq
          rcases hQFam_path j₁ with ⟨hne, hnd, _, hlen, _, _⟩
          rw [List.getLast_eq_getElem hne, List.head_eq_getElem_zero hne] at hEq
          have hidx := List.nodup_iff_injective_getElem.mp hnd
            (a₁ := ⟨(QFam j₁).length - 1, by omega⟩) (a₂ := ⟨0, by omega⟩) hEq
          simp only [Fin.mk.injEq] at hidx; omega
        · simp only [endQFam, Bool.false_eq_true, ↓reduceIte] at hEq
          rcases hQFam_path j₁ with ⟨hne, hnd, _, hlen, _, _⟩
          rw [List.getLast_eq_getElem hne, List.head_eq_getElem_zero hne] at hEq
          have hidx := List.nodup_iff_injective_getElem.mp hnd
            (a₁ := ⟨0, by omega⟩) (a₂ := ⟨(QFam j₁).length - 1, by omega⟩) hEq
          simp only [Fin.mk.injEq] at hidx; omega
        · rfl
      · have hm1 : endQFam (j₁, b₁) ∈ QFam j₁ := by
          cases b₁ <;> simp [endQFam, List.head_mem, List.getLast_mem]
        have hm2 : endQFam (j₂, b₂) ∈ QFam j₂ := by
          cases b₂ <;> simp [endQFam, List.head_mem, List.getLast_mem]
        exact (hQFam_disj j₁ j₂ hj _ hm1 (hEq ▸ hm2)).elim
    let endsPFam : Finset V := Finset.univ.image endPFam
    let endsQFam : Finset V := Finset.univ.image endQFam
    have hu_in_endsQFam : u ∈ endsQFam := by
      rcases hu_end_j₀ with h1 | h2
      · exact Finset.mem_image.mpr ⟨(j₀, true), Finset.mem_univ _, h1⟩
      · exact Finset.mem_image.mpr ⟨(j₀, false), Finset.mem_univ _, h2⟩
    have hu_not_endsPFam : u ∉ endsPFam := by
      intro huP
      rcases Finset.mem_image.mp huP with ⟨⟨i, b⟩, _, hEq⟩
      rcases hPFam_path i with ⟨hne, _, _, _, ⟨Xp, hXp, Yp, hYp, _, hh, hl⟩, _⟩
      have huS' : u ∈ sUnion S' := by
        cases b with
        | true => simp only [endPFam, ↓reduceIte] at hEq; exact hEq ▸ mem_sUnion.mpr ⟨Xp, hXp, hh⟩
        | false => simp only [endPFam, Bool.false_eq_true, ↓reduceIte] at hEq; exact hEq ▸ mem_sUnion.mpr ⟨Yp, hYp, hl⟩
      rw [hsUnion_S'] at huS'
      exact hu_notS huS'
    have hex_r : ∃ r ∈ endsPFam, r ∉ endsQFam := by
      by_contra hsub
      push Not at hsub
      have hcard_eq : endsPFam.card = endsQFam.card := by
        rw [Finset.card_image_of_injective _ hendPFam_inj, Finset.card_image_of_injective _ hendQFam_inj]
      have hEq : endsPFam = endsQFam := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      exact hu_not_endsPFam (hEq ▸ hu_in_endsQFam)
    obtain ⟨r, hrP, hr_notQFam⟩ := hex_r
    obtain ⟨⟨ir, br⟩, _, rfl⟩ := Finset.mem_image.mp hrP
    let r := endPFam (ir, br)
    have hrS : r ∈ sUnion S := by
      rcases hPFam_path ir with ⟨hne, _, _, _, ⟨Xp, hXp, Yp, hYp, _, hh, hl⟩, _⟩
      rw [← hsUnion_S']
      cases br with
      | true => exact mem_sUnion.mpr ⟨Xp, hXp, hh⟩
      | false => exact mem_sUnion.mpr ⟨Yp, hYp, hl⟩
    have hr_not_anyQFam : ∀ j : Fin μ, r ∉ QFam j := by
      intro j hrj
      have hrS'' : r ∈ sUnion S'' := by rw [hsUnion_S'']; exact Finset.mem_insert_of_mem hrS
      rcases (isSPathFam_mem_sUnion_iff (hQFam_path j) hrj).mp hrS'' with h1 | h2
      · exact hr_notQFam (Finset.mem_image.mpr ⟨(j, true), Finset.mem_univ _, h1.symm⟩)
      · exact hr_notQFam (Finset.mem_image.mpr ⟨(j, false), Finset.mem_univ _, h2.symm⟩)
    -- Orient `P := PFam ir` (or its reverse) so that `P.head = r`.
    let P : List V := if br then PFam ir else (PFam ir).reverse
    have hP_path : IsSPathFam G S' P := by
      dsimp only [P]
      split_ifs
      · exact hPFam_path ir
      · exact isSPathFam_reverse (hPFam_path ir)
    have hP_ne : P ≠ [] := hP_path.choose
    have hP_nd : P.Nodup := hP_path.choose_spec.1
    have hP_ch : P.IsChain G.Adj := hP_path.choose_spec.2.1
    have hP_len : 2 ≤ P.length := hP_path.choose_spec.2.2.1
    have hP_head : P.head hP_ne = r := by
      dsimp only [P, r, endPFam]
      cases br
      · simp [List.head_reverse]
      · simp
    have hP_mem_iff : ∀ v, v ∈ P ↔ v ∈ PFam ir := by
      intro v; dsimp only [P]; split_ifs <;> simp
    have hP_edges : pathEdges P = pathEdges (PFam ir) := by
      dsimp only [P]; split_ifs
      · rfl
      · exact pathEdges_reverse _
    -- If `P` does not meet any `QFam j`, then `ir ≠ i₀` and `(QFam \ {j₀}) ∪ {P}` gives `μ` disjoint `S`-paths!
    by_cases hP_meets : ∃ v ∈ P, ∃ j : Fin μ, v ∈ QFam j
    swap
    · push Not at hP_meets
      have hir_ne_i₀ : ir ≠ i₀ := by
        intro hEq
        subst hEq
        exact hP_meets u ((hP_mem_iff u).mpr hu_mem_i₀) j₀ hu_in_j₀
      have hP_S : IsSPathFam G S P := by
        dsimp only [P]; split_ifs
        · exact hPFam_other_S ir hir_ne_i₀
        · exact isSPathFam_reverse (hPFam_other_S ir hir_ne_i₀)
      let QFam' : Fin μ → List V := fun j => if j = j₀ then P else QFam j
      refine ⟨QFam', fun j => ?_, fun j₁ j₂ hne v hv1 hv2 => ?_⟩
      · dsimp only [QFam']; split_ifs with hj
        · exact hP_S
        · exact hQFam_other_S j hj
      · dsimp only [QFam'] at hv1 hv2
        split_ifs at hv1 hv2 with h1 h2 h2
        · exact hne (h1.trans h2.symm)
        · exact hP_meets v hv1 j₂ hv2
        · exact hP_meets v hv2 j₁ hv1
        · exact hQFam_disj j₁ j₂ hne v hv1 hv2
    -- Follow `P` from `r` to the FIRST vertex `w = P[iw]` lying on some `QFam jw`!
    have hex_iw : ∃ k : ℕ, ∃ hk : k < P.length, ∃ j : Fin μ, P[k]'hk ∈ QFam j := by
      obtain ⟨v, hvP, j, hvj⟩ := hP_meets
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvP
      exact ⟨k, hk, j, hvj⟩
    let iw := Nat.find hex_iw
    have hiw_spec := Nat.find_spec hex_iw
    have hiw_lt : iw < P.length := hiw_spec.1
    obtain ⟨jw, hw_in_jw⟩ := hiw_spec.2
    let w : V := P[iw]'hiw_lt
    have hiw_pos : 0 < iw := by
      by_contra h0
      have hiw0 : iw = 0 := by omega
      have hwr : w = r := by
        rw [← hP_head, List.head_eq_getElem_zero hP_ne]; simp [w, hiw0]
      exact hr_not_anyQFam jw (hwr ▸ hw_in_jw)
    have hfirst_hit : ∀ k : ℕ, (hk : k < iw) → ∀ j : Fin μ, P[k]'(by omega) ∉ QFam j := fun k hk j hmem =>
      Nat.find_min hex_iw hk ⟨by omega, j, hmem⟩
    let P' : List V := P.take (iw + 1)
    have hP'_ne : P' ≠ [] := by
      intro h; have := congrArg List.length h
      rw [List.length_take, List.length_nil] at this; omega
    have hP'_nd : P'.Nodup := hP_nd.sublist (List.take_sublist _ _)
    have hP'_ch : P'.IsChain G.Adj := isChain_take hP_ch _
    have hP'_head : P'.head hP'_ne = r := by
      rw [List.head_eq_getElem_zero hP'_ne, ← hP_head, List.head_eq_getElem_zero hP_ne]
      simp [P', List.getElem_take]
    have hP'_last : P'.getLast hP'_ne = w := by
      rw [List.getLast_eq_getElem hP'_ne]
      have hlen' : P'.length = iw + 1 := by simp [P', List.length_take]; omega
      have hidx : P'[P'.length - 1]'(by omega) = P'[iw]'(by omega) := by congr 1; omega
      rw [hidx]; simp [P', List.getElem_take, w]
    have hP'_edges_sub : pathEdges P' ⊆ EPFam := by
      intro e he
      refine Finset.mem_biUnion.mpr ⟨ir, Finset.mem_univ _, ?_⟩
      rw [← hP_edges, pathEdges_take_union_drop hiw_lt]
      exact Finset.mem_union_left _ he
    have hP'_only_w : ∀ v ∈ P', ∀ j : Fin μ, v ∈ QFam j → v = w := by
      intro v hvP' j hvj
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvP'
      have hlen' : P'.length = iw + 1 := by simp [P', List.length_take]; omega
      by_cases hkiw : k = iw
      · subst hkiw; simp [P', List.getElem_take, w]
      · have hklt : k < iw := by omega
        have heq : P'[k]'hk = P[k]'(by omega) := by simp [P', List.getElem_take]
        exact (hfirst_hit k hklt j (heq ▸ hvj)).elim
    -- Also no internal vertex of `P'` lies in `sUnion S''`!
    have hP'_int_notS'' : ∀ v ∈ P'.tail.dropLast, v ∉ sUnion S'' := by
      intro v hv hvS''
      obtain ⟨k, hk, hk_pos, hk_lt', rfl⟩ := mem_tail_dropLast_iff_getElem.mp hv
      have hlen' : P'.length = iw + 1 := by simp [P', List.length_take]; omega
      have hk_lt : k < iw := by omega
      have hPk : P'[k]'hk = P[k]'(by omega) := by simp [P', List.getElem_take]
      rw [hPk, hsUnion_S'', Finset.mem_insert] at hvS''
      rcases hvS'' with hu_eq | hvS
      · exact hfirst_hit k hk_lt j₀ (hu_eq ▸ hu_in_j₀)
      · have hint := hP_path.choose_spec.2.2.2.2
        rw [hsUnion_S'] at hint
        exact hint _ (mem_tail_dropLast_iff_getElem.mpr ⟨k, by omega, hk_pos, by omega, rfl⟩) hvS
    -- Unique part `Yr ∈ S''` containing `r`.
    have hrS'' : r ∈ sUnion S'' := by rw [hsUnion_S'']; exact Finset.mem_insert_of_mem hrS
    obtain ⟨Yr, hYr_S'', hr_Yr⟩ := mem_sUnion.mp hrS''
    -- Core Schrijver rerouting lemma (10) for ANY orientation `Q` of `QFam jw`:
    have hreroute : ∀ Q : List V, (hQ : IsSPathFam G S'' Q) →
        (∀ v, v ∈ Q ↔ v ∈ QFam jw) → pathEdges Q = pathEdges (QFam jw) →
        ∀ iq : ℕ, (hiq : iq < Q.length) → Q[iq]'hiq = w →
        Q.getLast hQ.choose ∉ Yr →
        pathEdges (Q.take (iq + 1)) ⊆ EPFam := by
      intro Q hQ hQmem hQedges iq hiq hQiq hlast_notYr
      by_contra hnotSub
      -- `pathEdges (Q.take (iq + 1)) ⊈ EPFam` implies `0 < iq`!
      have hiq_pos : 0 < iq := by
        by_contra h0
        have hiq0 : iq = 0 := by omega
        have hlen1 : (Q.take (iq + 1)).length = 1 := by simp [List.length_take, hiq0]; omega
        cases hqt : Q.take (iq + 1) with
        | nil => simp [hqt] at hlen1
        | cons a as =>
          cases as with
          | nil => exact hnotSub (by simp [hqt, pathEdges])
          | cons b bs => simp [hqt] at hlen1
      rcases hQ with ⟨hQne, hQnd, hQch, hQlen, ⟨XQ, hXQ, YQ, hYQ, hXYQ, hQhd, hQlt⟩, hQint⟩
      let Q₁ := Q.take (iq + 1)
      let Q₂ := Q.drop iq
      have hQ₂ne : Q₂ ≠ [] := by
        intro h; have := congrArg List.length h; simp [Q₂, List.length_drop] at this; omega
      have hQ₂nd : Q₂.Nodup := hQnd.sublist (List.drop_sublist _ _)
      have hQ₂ch : Q₂.IsChain G.Adj := isChain_drop hQch _
      have hQ₂head : Q₂.head hQ₂ne = w := by
        rw [List.head_eq_getElem_zero hQ₂ne]; simp [Q₂, List.getElem_drop, hQiq]
      have hQ₂last : Q₂.getLast hQ₂ne = Q.getLast hQne := by
        rw [List.getLast_eq_getElem hQ₂ne, List.getLast_eq_getElem hQne]
        simp only [Q₂, List.getElem_drop, List.length_drop]
        congr 1; omega
      have hglue := glue_simple_paths hP'_ne hQ₂ne hP'_nd hQ₂nd hP'_ch hQ₂ch hP'_last hQ₂head
        (fun v hv1 hv2 => hP'_only_w v hv1 jw ((hQmem v).mp (List.drop_subset _ _ hv2)))
      let R := P'.dropLast ++ Q₂
      obtain ⟨hRne, hRnd, hRch, hRhd, hRlt, hRmem, hRedges, hRint⟩ := hglue
      -- Check `R` is an `S''`-path!
      have hR_len : 2 ≤ R.length := by
        have hne_end : R.head hRne ≠ R.getLast hRne := by
          rw [hRhd, hP'_head, hRlt, hQ₂last]
          intro hEq; exact hlast_notYr (hEq ▸ hr_Yr)
        by_contra hlt
        have hRpos : 0 < R.length := List.length_pos_of_ne_nil hRne
        have h01 : 0 = R.length - 1 := by omega
        have h1 : R.head hRne = R.getLast hRne := by
          rw [List.head_eq_getElem_zero hRne, List.getLast_eq_getElem hRne]; congr 1
        exact hne_end h1
      have hR_spath : IsSPathFam G S'' R := by
        refine ⟨hRne, hRnd, hRch, hR_len, ?_, ?_⟩
        · have hne_part : Yr ≠ YQ := fun hEq => hlast_notYr (hEq ▸ hQlt)
          exact ⟨Yr, hYr_S'', YQ, hYQ, hne_part, hRhd ▸ hP'_head ▸ hr_Yr, hRlt ▸ hQ₂last ▸ hQlt⟩
        · intro v hv
          rcases hRint v hv with h1 | h2 | ⟨rfl, _, hne_last⟩
          · exact hP'_int_notS'' v h1
          · obtain ⟨k, hk, hk_pos, hk_lt, rfl⟩ := mem_tail_dropLast_iff_getElem.mp h2
            have hlen_Q₂ : Q₂.length = Q.length - iq := List.length_drop
            have hQk : Q₂[k]'hk = Q[iq + k]'(by omega) := by simp [Q₂, List.getElem_drop]
            rw [hQk]
            exact hQint _ (mem_tail_dropLast_iff_getElem.mpr ⟨iq + k, by omega, by omega, by omega, rfl⟩)
          · have hiq_lt_last : iq + 1 < Q.length := by
              by_contra hge
              have hiq_eq : iq = Q.length - 1 := by omega
              have hgl : w = Q₂.getLast hQ₂ne := by
                rw [hQ₂last, List.getLast_eq_getElem hQne, ← hQiq]; congr 1
              exact hne_last hgl
            exact hQint w (mem_tail_dropLast_iff_getElem.mpr ⟨iq, hiq, hiq_pos, hiq_lt_last, hQiq⟩)
      -- Replace `QFam jw` by `R` to strictly reduce `badEdges`!
      let QFam' : Fin μ → List V := fun j => if j = jw then R else QFam j
      have hQFam'_path : ∀ j : Fin μ, IsSPathFam G S'' (QFam' j) := fun j => by
        dsimp only [QFam']; split_ifs with hj
        · exact hR_spath
        · exact hQFam_path j
      have hQFam'_disj : ∀ j₁ j₂ : Fin μ, j₁ ≠ j₂ → ∀ v, v ∈ QFam' j₁ → v ∉ QFam' j₂ := by
        intro j₁ j₂ hne v hv1 hv2
        dsimp only [QFam'] at hv1 hv2
        split_ifs at hv1 hv2 with h1 h2 h2
        · exact hne (h1.trans h2.symm)
        · rcases (hRmem v).mp hv1 with hvP' | hvQ₂
          · have hvw := hP'_only_w v hvP' j₂ hv2
            exact hQFam_disj jw j₂ (h1 ▸ hne) w hw_in_jw (hvw ▸ hv2)
          · exact hQFam_disj jw j₂ (h1 ▸ hne) v ((hQmem v).mp (List.drop_subset _ _ hvQ₂)) hv2
        · rcases (hRmem v).mp hv2 with hvP' | hvQ₂
          · have hvw := hP'_only_w v hvP' j₁ hv1
            exact hQFam_disj j₁ jw (h2 ▸ hne) w (hvw ▸ hv1) hw_in_jw
          · exact hQFam_disj j₁ jw (h2 ▸ hne) v hv1 ((hQmem v).mp (List.drop_subset _ _ hvQ₂))
        · exact hQFam_disj j₁ j₂ hne v hv1 hv2
      -- Show `(E(QFam') \ EPFam) ⊂ (E(QFam) \ EPFam)`!
      let EQFam := Finset.univ.biUnion fun j : Fin μ => pathEdges (QFam j)
      let EQFam' := Finset.univ.biUnion fun j : Fin μ => pathEdges (QFam' j)
      have hssub : EQFam' \ EPFam ⊂ EQFam \ EPFam := by
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro e he
          obtain ⟨he', henotP⟩ := Finset.mem_sdiff.mp he
          obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp he'
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩, henotP⟩
          dsimp only [QFam'] at hej
          split_ifs at hej with hj
          · subst hj
            rw [hRedges, Finset.mem_union] at hej
            rcases hej with h1 | h2
            · exact (henotP (hP'_edges_sub h1)).elim
            · rw [← hQedges, pathEdges_take_union_drop hiq]
              exact Finset.mem_union_right _ h2
          · exact hej
        · intro hEq
          -- Pick `e ∈ pathEdges Q₁ \ EPFam`!
          have hex_e : ∃ e ∈ pathEdges Q₁, e ∉ EPFam := by
            by_contra hall
            push Not at hall
            exact hnotSub hall
          obtain ⟨e, heQ₁, he_notP⟩ := hex_e
          have he_in_QFam : e ∈ EQFam \ EPFam := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨jw, Finset.mem_univ _, ?_⟩, he_notP⟩
            rw [← hQedges, pathEdges_take_union_drop hiq]
            exact Finset.mem_union_left _ heQ₁
          rw [← hEq] at he_in_QFam
          obtain ⟨he_in_QFam', _⟩ := Finset.mem_sdiff.mp he_in_QFam
          obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp he_in_QFam'
          dsimp only [QFam'] at hej
          split_ifs at hej with hj
          · rw [hRedges, Finset.mem_union] at hej
            rcases hej with h1 | h2
            · exact he_notP (hP'_edges_sub h1)
            · exact Finset.disjoint_left.mp (pathEdges_take_disjoint_drop hQnd hiq) heQ₁ h2
          · induction e using Sym2.ind with
            | h x y =>
              have hx1 := (mem_pathEdges_verts heQ₁).1
              have hx2 := (mem_pathEdges_verts hej).1
              exact hQFam_disj jw j (Ne.symm hj) x ((hQmem x).mp (List.take_subset _ _ hx1)) hx2
      have hlt : badEdges QFam' < badEdges QFam := Finset.card_lt_card hssub
      have hle := hQFam_opt QFam' hQFam'_path hQFam'_disj
      omega
    -- Orient `Q := QFam jw` (or its reverse) so that `Q.getLast ∉ Yr`!
    have hex_Q : ∃ Q : List V, ∃ hQ : IsSPathFam G S'' Q,
        (∀ v, v ∈ Q ↔ v ∈ QFam jw) ∧ pathEdges Q = pathEdges (QFam jw) ∧
        Q.getLast hQ.choose ∉ Yr := by
      rcases hQFam_path jw with ⟨hne, hnd, hch, hlen, ⟨XQ, hXQ, YQ, hYQ, hXYQ, hh, hl⟩, hint⟩
      by_cases hlt_Yr : (QFam jw).getLast hne ∈ Yr
      · have hhd_notYr : (QFam jw).head hne ∉ Yr := by
          intro hhd_Yr
          have h1 := sUnion_unique_part hS''_fam hXQ hYr_S'' hh hhd_Yr
          have h2 := sUnion_unique_part hS''_fam hYQ hYr_S'' hl hlt_Yr
          exact hXYQ (h1.trans h2.symm)
        have hrev := isSPathFam_reverse ⟨hne, hnd, hch, hlen, ⟨XQ, hXQ, YQ, hYQ, hXYQ, hh, hl⟩, hint⟩
        refine ⟨(QFam jw).reverse, hrev, fun v => List.mem_reverse, pathEdges_reverse _, ?_⟩
        rwa [List.getLast_reverse]
      · exact ⟨QFam jw, ⟨hne, hnd, hch, hlen, ⟨XQ, hXQ, YQ, hYQ, hXYQ, hh, hl⟩, hint⟩,
          fun _ => Iff.rfl, rfl, hlt_Yr⟩
    obtain ⟨Q, hQ, hQmem, hQedges, hQlast_notYr⟩ := hex_Q
    have hw_Q : w ∈ Q := (hQmem w).mpr hw_in_jw
    obtain ⟨iq, hiq, hQiq⟩ := List.mem_iff_getElem.mp hw_Q
    have hQ₁_edges : pathEdges (Q.take (iq + 1)) ⊆ EPFam :=
      hreroute Q hQ hQmem hQedges iq hiq hQiq hQlast_notYr
    -- Helper: any connected path starting at `w ∈ P` with edges in `EPFam` stays ENTIRELY inside `P`!
    have hstay_in_P : ∀ (l : List V) (hlne : l ≠ []),
        l.head hlne = w → pathEdges l ⊆ EPFam →
        (∀ v ∈ l, v ∈ P) ∧ pathEdges l ⊆ pathEdges P := by
      intro l hlne hhd hedges
      have hstep_all : ∀ k : ℕ, (hk : k < l.length) → l[k]'hk ∈ P := by
        intro k
        induction k with
        | zero =>
          intro hk
          have h0 : l[0]'hk = w := by rw [← List.head_eq_getElem_zero hlne, hhd]
          rw [h0]; exact List.getElem_mem hiw_lt
        | succ m ih_m =>
          intro hm1
          have hmP : l[m]'(by omega) ∈ P := ih_m (by omega)
          have hedge : s(l[m]'(by omega), l[m + 1]'hm1) ∈ EPFam :=
            hedges (mem_pathEdges_iff.mpr ⟨m, hm1, rfl⟩)
          obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp hedge
          have hverts := mem_pathEdges_verts hej
          have hj_eq : j = ir := by
            by_contra hne
            exact hPFam_disj j ir hne _ hverts.1 ((hP_mem_iff _).mp hmP)
          subst hj_eq
          exact (hP_mem_iff _).mpr hverts.2
      refine ⟨fun v hv => by obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv; exact hstep_all k hk, ?_⟩
      intro e he
      obtain ⟨m, hm1, rfl⟩ := mem_pathEdges_iff.mp he
      have hedge : s(l[m]'(by omega), l[m + 1]'hm1) ∈ EPFam := hedges he
      obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp hedge
      have hverts := mem_pathEdges_verts hej
      have hj_eq : j = ir := by
        by_contra hne
        exact hPFam_disj j ir hne _ hverts.1 ((hP_mem_iff _).mp (hstep_all m (by omega)))
      subst hj_eq
      rwa [hP_edges]
    let Q₁rev := (Q.take (iq + 1)).reverse
    have hQ₁_ne : Q.take (iq + 1) ≠ [] := by
      intro h; have := congrArg List.length h
      rw [List.length_take, List.length_nil] at this; omega
    have hQ₁rev_ne : Q₁rev ≠ [] := List.reverse_ne_nil_iff.mpr hQ₁_ne
    have hQ₁rev_head : Q₁rev.head hQ₁rev_ne = w := by
      rw [List.head_reverse, List.getLast_eq_getElem hQ₁_ne]
      have hlen1 : (Q.take (iq + 1)).length = iq + 1 := by simp [List.length_take]; omega
      have hidx : (Q.take (iq + 1))[(Q.take (iq + 1)).length - 1]'(by omega) =
          (Q.take (iq + 1))[iq]'(by omega) := by congr 1; omega
      rw [hidx]; simp [List.getElem_take, hQiq]
    have hQ₁rev_last : Q₁rev.getLast hQ₁rev_ne = Q.head hQ.choose := by
      rw [List.getLast_reverse, List.head_eq_getElem_zero hQ₁_ne, List.head_eq_getElem_zero hQ.choose]
      simp [List.getElem_take]
    obtain ⟨hQ₁_in_P, hQ₁_edges_P⟩ := hstay_in_P Q₁rev hQ₁rev_ne hQ₁rev_head
      (by rw [pathEdges_reverse]; exact hQ₁_edges)
    let t' := Q.head hQ.choose
    let t'' := Q.getLast hQ.choose
    have ht'_in_P : t' ∈ P := hQ₁_in_P t' (by dsimp only [t']; rw [← hQ₁rev_last]; exact List.getLast_mem hQ₁rev_ne)
    have ht'_in_S'' : t' ∈ sUnion S'' := by
      rcases hQ with ⟨_, _, _, _, ⟨XQ, hXQ, _, _, _, hh, _⟩, _⟩
      exact mem_sUnion.mpr ⟨XQ, hXQ, hh⟩
    have ht'_ne_r : t' ≠ r := fun hEq => hr_not_anyQFam jw ((hQmem _).mp (hEq ▸ List.head_mem hQ.choose))
    -- Split on whether `ir ≠ i₀` (`P ≠ P₀`) or `ir = i₀` (`P = P₀`)!
    by_cases hir : ir = i₀
    · -- Case `P = P₀`: both ends of `P` lie in `X`, so `Yr = Xu = insert u X`!
      subst hir
      have hrX : r ∈ X := by
        have h1 : P.head hP_ne ∈ X := by
          dsimp only [P]
          rcases hi₀_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · split_ifs
            · exact ha.symm ▸ hsX
            · rw [List.head_reverse]; exact (Finset.mem_erase.mp hb).2
          · split_ifs
            · exact (Finset.mem_erase.mp ha).2
            · rw [List.head_reverse]; exact hb.symm ▸ hsX
        exact hP_head ▸ h1
      have hYr_eq : Yr = Xu :=
        sUnion_unique_part hS''_fam hYr_S'' (Finset.mem_insert_self _ _) hr_Yr (Finset.mem_insert_of_mem hrX)
      -- `u ∈ P` at some index `iu` with `iw ≤ iu` (by minimality of `iw`!) and `0 < iu < P.length - 1`!
      have huP : u ∈ P := (hP_mem_iff u).mpr hu_mem_i₀
      obtain ⟨iu, hiu, hPiu⟩ := List.mem_iff_getElem.mp huP
      have hiw_le_iu : iw ≤ iu := by
        by_contra hlt
        exact hfirst_hit iu (by omega) j₀ (hPiu.symm ▸ hu_in_j₀)
      have hiu_lt_last : iu < P.length - 1 := by
        by_contra hge
        have hiu_eq : iu = P.length - 1 := by omega
        have hu_last : u = P.getLast hP_ne := by
          rw [List.getLast_eq_getElem hP_ne, ← hPiu]; congr 1
        have hlast_S : P.getLast hP_ne ∈ sUnion S := by
          rw [← hsUnion_S']
          rcases hP_path with ⟨_, _, _, _, ⟨_, _, Yp, hYp, _, _, hl⟩, _⟩
          exact mem_sUnion.mpr ⟨Yp, hYp, hl⟩
        exact hu_notS (hu_last ▸ hlast_S)
      -- Show `t' = u`! (Since `t' ∈ P ∩ sUnion S'' = {r, u, P.getLast}`, `t' ≠ r`, and `Q₁rev` cannot cross `u`!)
      have ht'_eq_u : t' = u := by
        by_contra ht'_ne_u
        have ht'_S : t' ∈ sUnion S := by
          rw [hsUnion_S'', Finset.mem_insert] at ht'_in_S''
          exact ht'_in_S''.resolve_left ht'_ne_u
        have ht'_endP := (isSPathFam_mem_sUnion_iff hP_path ht'_in_P).mp (by rwa [hsUnion_S'])
        have ht'_lastP : t' = P.getLast hP_ne := ht'_endP.resolve_left (hP_head.symm ▸ ht'_ne_r)
        -- Apply discrete IVT to `Q₁rev` (from `w = P[iw]` with `iw ≤ iu` to `t' = P[P.length - 1]` with `iu < P.length - 1`)!
        obtain ⟨m, hm, hqm⟩ := list_step_crosses_index hP_nd hQ₁rev_ne hQ₁_in_P hQ₁_edges_P hiu
          ⟨iw, hiw_lt, hQ₁rev_head.symm, hiw_le_iu⟩
          ⟨P.length - 1, by omega, by rw [← List.getLast_eq_getElem hP_ne, hQ₁rev_last]; exact ht'_lastP.symm, hiu_lt_last⟩
        -- `Q₁rev[m] = u` with `m + 1 < Q₁rev.length`!
        have hlen_take : (Q.take (iq + 1)).length = iq + 1 := by rw [List.length_take]; omega
        have hlen_Q₁ : Q₁rev.length = iq + 1 := by simp [Q₁rev, hlen_take]
        by_cases hm0 : m = 0
        · -- Then `w = u`! Since `w ∈ Q` and `u ∈ QFam j₀`, `w` is an endpoint of `Q` (`t'` or `t''`), contradiction!
          have hwu : w = u := by
            subst hm0
            rw [← hQ₁rev_head, List.head_eq_getElem_zero hQ₁rev_ne, ← hPiu, ← hqm]
          have hw_end := (isSPathFam_mem_sUnion_iff hQ hw_Q).mp
            (by rw [hsUnion_S'', hwu]; exact Finset.mem_insert_self _ _)
          rcases hw_end with h1 | h2
          · exact ht'_ne_u (h1.symm.trans hwu)
          · exact hQlast_notYr (hYr_eq ▸ (h2.symm.trans hwu) ▸ Finset.mem_insert_self u X)
        · -- `0 < m < iq`, so `Q[iq - m] = Q₁rev[m] = u` is an INTERNAL vertex of `Q`!
          have hq_idx : Q[iq - m]'(by omega) = u := by
            rw [← hPiu, ← hqm]
            simp only [Q₁rev, List.getElem_reverse, List.getElem_take]
            congr 1; omega
          have hu_Qint : u ∈ Q.tail.dropLast :=
            mem_tail_dropLast_iff_getElem.mpr ⟨iq - m, by omega, by omega, by omega, hq_idx⟩
          exact hQ.choose_spec.2.2.2.2 u hu_Qint (by rw [hsUnion_S'']; exact Finset.mem_insert_self _ _)
      -- Since `u = t' ∈ Q` (so `u ∈ QFam jw`) and `u ∈ QFam j₀`, we have `jw = j₀`!
      have hjw_eq : jw = j₀ := by
        by_contra hne
        exact hQFam_disj jw j₀ hne u ((hQmem u).mp (ht'_eq_u ▸ List.head_mem hQ.choose)) hu_in_j₀
      subst jw
      -- Glue `P'` (from `r` to `w`) and `Q₂ = Q.drop iq` (from `w` to `t''`) to get an `S`-path replacing `QFam j₀`!
      let Q₂ := Q.drop iq
      have hQ₂ne : Q₂ ≠ [] := by
        intro h; have := congrArg List.length h; simp [Q₂, List.length_drop] at this; omega
      have hQ₂nd : Q₂.Nodup := hQ.choose_spec.1.sublist (List.drop_sublist _ _)
      have hQ₂ch : Q₂.IsChain G.Adj := isChain_drop hQ.choose_spec.2.1 _
      have hQ₂head : Q₂.head hQ₂ne = w := by
        rw [List.head_eq_getElem_zero hQ₂ne]; simp [Q₂, List.getElem_drop, hQiq]
      have hQ₂last : Q₂.getLast hQ₂ne = t'' := by
        dsimp only [t'']
        rw [List.getLast_eq_getElem hQ₂ne, List.getLast_eq_getElem hQ.choose]
        simp only [Q₂, List.getElem_drop, List.length_drop]
        congr 1; omega
      obtain ⟨hRne, hRnd, hRch, hRhd, hRlt, hRmem, _, hRint⟩ :=
        glue_simple_paths hP'_ne hQ₂ne hP'_nd hQ₂nd hP'_ch hQ₂ch hP'_last hQ₂head
          (fun v hv1 hv2 => hP'_only_w v hv1 j₀ ((hQmem v).mp (List.drop_subset _ _ hv2)))
      let R := P'.dropLast ++ Q₂
      have ht''_notXu : t'' ∉ Xu := hYr_eq ▸ hQlast_notYr
      have hR_len : 2 ≤ R.length := by
        have hne_end : R.head hRne ≠ R.getLast hRne := by
          rw [hRhd, hP'_head, hRlt, hQ₂last]
          intro hEq; exact ht''_notXu (hEq ▸ Finset.mem_insert_of_mem hrX)
        by_contra hlt
        have hRpos : 0 < R.length := List.length_pos_of_ne_nil hRne
        have h01 : 0 = R.length - 1 := by omega
        have h1 : R.head hRne = R.getLast hRne := by
          rw [List.head_eq_getElem_zero hRne, List.getLast_eq_getElem hRne]; congr 1
        exact hne_end h1
      -- Check `R` is an `S`-path!
      have hR_S : IsSPathFam G S R := by
        rcases hQ with ⟨hQne, hQnd, hQch, hQlen, ⟨_, _, YQ, hYQ, _, _, hQlt⟩, hQint⟩
        have hYQ_ne_Xu : YQ ≠ Xu := fun hEq => ht''_notXu (hEq ▸ hQlt)
        have hYQ_er : YQ ∈ S.erase X := by
          simp only [S'', Finset.mem_insert] at hYQ
          exact hYQ.resolve_left hYQ_ne_Xu
        obtain ⟨hYQ_ne_X, hYQ_S⟩ := Finset.mem_erase.mp hYQ_er
        refine ⟨hRne, hRnd, hRch, hR_len,
          ⟨X, hX, YQ, hYQ_S, hYQ_ne_X.symm, hRhd ▸ hP'_head ▸ hrX, hRlt ▸ hQ₂last ▸ hQlt⟩, ?_⟩
        intro v hv hvS
        rcases hRint v hv with h1 | h2 | ⟨rfl, _, _⟩
        · exact hP'_int_notS'' v h1 (by rw [hsUnion_S'']; exact Finset.mem_insert_of_mem hvS)
        · obtain ⟨k, hk, hk_pos, hk_lt, rfl⟩ := mem_tail_dropLast_iff_getElem.mp h2
          have hlen_Q₂ : Q₂.length = Q.length - iq := List.length_drop
          have hQk : Q₂[k]'hk = Q[iq + k]'(by omega) := by simp [Q₂, List.getElem_drop]
          rw [hQk] at hvS
          exact hQint _ (mem_tail_dropLast_iff_getElem.mpr ⟨iq + k, by omega, by omega, by omega, rfl⟩)
            (by rw [hsUnion_S'']; exact Finset.mem_insert_of_mem hvS)
        · have hint := hP_path.choose_spec.2.2.2.2
          rw [hsUnion_S'] at hint
          exact hint w (mem_tail_dropLast_iff_getElem.mpr ⟨iw, hiw_lt, hiw_pos, by omega, rfl⟩) hvS
      -- Assemble `μ` pairwise vertex-disjoint `S`-paths!
      let QFam' : Fin μ → List V := fun j => if j = j₀ then R else QFam j
      refine ⟨QFam', fun j => ?_, fun j₁ j₂ hne v hv1 hv2 => ?_⟩
      · dsimp only [QFam']; split_ifs with hj
        · exact hR_S
        · exact hQFam_other_S j hj
      · dsimp only [QFam'] at hv1 hv2
        split_ifs at hv1 hv2 with h1 h2 h2
        · exact hne (h1.trans h2.symm)
        · rcases (hRmem v).mp hv1 with hvP' | hvQ₂
          · have hvw := hP'_only_w v hvP' j₂ hv2
            exact hQFam_disj j₀ j₂ (h1 ▸ hne) w hw_in_jw (hvw ▸ hv2)
          · exact hQFam_disj j₀ j₂ (h1 ▸ hne) v ((hQmem v).mp (List.drop_subset _ _ hvQ₂)) hv2
        · rcases (hRmem v).mp hv2 with hvP' | hvQ₂
          · have hvw := hP'_only_w v hvP' j₁ hv1
            exact hQFam_disj j₁ j₀ (h2 ▸ hne) w (hvw ▸ hv1) hw_in_jw
          · exact hQFam_disj j₁ j₀ (h2 ▸ hne) v hv1 ((hQmem v).mp (List.drop_subset _ _ hvQ₂))
        · exact hQFam_disj j₁ j₂ hne v hv1 hv2
    · -- Case `P ≠ P₀` (`ir ≠ i₀`): contradiction via `t' = t'' = P.getLast`!
      have hP_S : IsSPathFam G S P := by
        dsimp only [P]; split_ifs
        · exact hPFam_other_S ir hir
        · exact isSPathFam_reverse (hPFam_other_S ir hir)
      have hu_not_P : u ∉ P := fun huP =>
        hPFam_disj ir i₀ hir u ((hP_mem_iff u).mp huP) hu_mem_i₀
      have ht'_S : t' ∈ sUnion S := by
        rw [hsUnion_S'', Finset.mem_insert] at ht'_in_S''
        exact ht'_in_S''.resolve_left (fun h => hu_not_P (h ▸ ht'_in_P))
      have ht'_eq_lastP : t' = P.getLast hP_S.choose :=
        ((isSPathFam_mem_sUnion_iff hP_S ht'_in_P).mp ht'_S).resolve_left (hP_head.symm ▸ ht'_ne_r)
      -- Since `P` is an `S`-path from `r ∈ Yr` to `t' = P.getLast`, `t' ∉ Yr`!
      have ht'_notYr : t' ∉ Yr := by
        intro ht'_Yr
        rcases hP_S with ⟨hne, _, _, _, ⟨Xp, hXp, Yp, hYp, hXY, hh, hl⟩, _⟩
        have hlift : ∀ Z ∈ S, ∀ v ∈ Z, ∃ Z'' ∈ S'', v ∈ Z'' ∧ (Z'' = Xu ↔ Z = X) := by
          intro Z hZ v hv
          by_cases hZX : Z = X
          · subst Z; exact ⟨Xu, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hv,
              ⟨fun _ => rfl, fun _ => rfl⟩⟩
          · refine ⟨Z, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hZX, hZ⟩), hv,
              ⟨fun hEq => (hu_notS (mem_sUnion.mpr ⟨Z, hZ, hEq ▸ Finset.mem_insert_self u X⟩)).elim,
               fun h => (hZX h).elim⟩⟩
        obtain ⟨Xp'', hXp'', hh'', hiffX⟩ := hlift Xp hXp _ hh
        obtain ⟨Yp'', hYp'', hl'', hiffY⟩ := hlift Yp hYp _ hl
        have h1 : Xp'' = Yr := sUnion_unique_part hS''_fam hXp'' hYr_S'' hh'' (hP_head ▸ hr_Yr)
        have h2 : Yp'' = Yr := sUnion_unique_part hS''_fam hYp'' hYr_S'' hl'' (ht'_eq_lastP ▸ ht'_Yr)
        have heq'' : Xp'' = Yp'' := h1.trans h2.symm
        by_cases hXu : Xp'' = Xu
        · exact hXY ((hiffX.mp hXu).trans (hiffY.mp (heq'' ▸ hXu)).symm)
        · have hXp_ne : Xp ≠ X := fun h => hXu (hiffX.mpr h)
          have hYp_ne : Yp ≠ X := fun h => hXu (heq''.symm ▸ hiffY.mpr h)
          have hXp''S : Xp'' ∈ S := by
            simp only [S'', Finset.mem_insert, Finset.mem_erase] at hXp''
            exact (hXp''.resolve_left hXu).2
          exact hXY ((sUnion_unique_part hS hXp hXp''S hh hh'').trans
            (sUnion_unique_part hS hYp hXp''S hl (heq'' ▸ hl'')).symm)
      -- Apply `hreroute` symmetrically to `Q.reverse`!
      have hQrev_path := isSPathFam_reverse hQ
      have hQrev_mem : ∀ v, v ∈ Q.reverse ↔ v ∈ QFam jw := fun v => by rw [List.mem_reverse]; exact hQmem v
      have hQrev_edges : pathEdges Q.reverse = pathEdges (QFam jw) := by
        rw [pathEdges_reverse]; exact hQedges
      have hQrev_iq : Q.reverse[Q.length - 1 - iq]'(by rw [List.length_reverse]; omega) = w := by
        rw [List.getElem_reverse]; have hidx : Q.length - 1 - (Q.length - 1 - iq) = iq := by omega
        have : Q[Q.length - 1 - (Q.length - 1 - iq)]'(by omega) = Q[iq]'hiq := by congr 1
        rw [this, hQiq]
      have hQrev_last_notYr : Q.reverse.getLast hQrev_path.choose ∉ Yr := by
        rwa [List.getLast_reverse]
      have hQ₂_edges_rev := hreroute Q.reverse hQrev_path hQrev_mem hQrev_edges
        (Q.length - 1 - iq) (by rw [List.length_reverse]; omega) hQrev_iq hQrev_last_notYr
      -- Note `(Q.reverse.take (Q.length - iq)).reverse = Q.drop iq`!
      have hdrop_eq : (Q.reverse.take (Q.length - 1 - iq + 1)).reverse = Q.drop iq := by
        rw [List.reverse_take]
        have : Q.length - (Q.length - 1 - iq + 1) = iq := by omega
        rw [List.length_reverse, List.reverse_reverse, this]
      have hQ₂_ne : Q.drop iq ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
      have hQ₂_head : (Q.drop iq).head hQ₂_ne = w := by
        rw [List.head_eq_getElem_zero hQ₂_ne]; simp [List.getElem_drop, hQiq]
      have hQ₂_last : (Q.drop iq).getLast hQ₂_ne = t'' := by
        dsimp only [t'']
        rw [List.getLast_eq_getElem hQ₂_ne, List.getLast_eq_getElem hQ.choose]
        simp only [List.getElem_drop, List.length_drop]; congr 1; omega
      have hQ₂_edges_sub : pathEdges (Q.drop iq) ⊆ EPFam := by
        rw [← hdrop_eq, pathEdges_reverse]; exact hQ₂_edges_rev
      obtain ⟨hQ₂_in_P, _⟩ := hstay_in_P (Q.drop iq) hQ₂_ne hQ₂_head hQ₂_edges_sub
      have ht''_in_P : t'' ∈ P := hQ₂_in_P t'' (hQ₂_last ▸ List.getLast_mem hQ₂_ne)
      have ht''_in_S'' : t'' ∈ sUnion S'' := by
        rcases hQ with ⟨_, _, _, _, ⟨_, _, YQ, hYQ, _, _, hl⟩, _⟩
        exact mem_sUnion.mpr ⟨YQ, hYQ, hl⟩
      have ht''_S : t'' ∈ sUnion S := by
        rw [hsUnion_S'', Finset.mem_insert] at ht''_in_S''
        exact ht''_in_S''.resolve_left (fun h => hu_not_P (h ▸ ht''_in_P))
      have ht''_ne_r : t'' ≠ r := fun hEq => hr_not_anyQFam jw ((hQmem _).mp (hEq ▸ List.getLast_mem hQ.choose))
      have ht''_eq_lastP : t'' = P.getLast hP_S.choose :=
        ((isSPathFam_mem_sUnion_iff hP_S ht''_in_P).mp ht''_S).resolve_left (hP_head.symm ▸ ht''_ne_r)
      -- Contradiction: `t' = P.getLast = t''`, impossible for an `S''`-path `Q`!
      have ht'_eq_t'' : t' = t'' := ht'_eq_lastP.trans ht''_eq_lastP.symm
      have hQnd := hQ.choose_spec.1
      have hQlen := hQ.choose_spec.2.2.1
      dsimp only [t', t''] at ht'_eq_t''
      rw [List.head_eq_getElem_zero hQ.choose, List.getLast_eq_getElem hQ.choose] at ht'_eq_t''
      have hidx := List.nodup_iff_injective_getElem.mp hQnd
        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨Q.length - 1, by omega⟩) ht'_eq_t''
      simp only [Fin.mk.injEq] at hidx
      omega

/-! ### Indexed `Fin r → Finset V` `S`-Paths API, Full Min-Max Theorem, Singleton Gallai Collapse, & `r = 2` Menger Collapse -/

/-- Terminal union `⋃_{i : Fin r} S i` of an indexed family `S : Fin r → Finset V`. -/
def indexedUnion {r : ℕ} (S : Fin r → Finset V) : Finset V :=
  Finset.univ.biUnion S

/-- Nonempty parts of an indexed pairwise-disjoint family `S : Fin r → Finset V`. -/
noncomputable def familyOfIndexed {r : ℕ} (S : Fin r → Finset V) : Finset (Finset V) :=
  (Finset.univ.image S).filter Finset.Nonempty

omit [Fintype V] in
lemma familyOfIndexed_isDisjointFamily {r : ℕ} {S : Fin r → Finset V}
    (hdisj : Pairwise fun i j : Fin r => Disjoint (S i) (S j)) :
    IsDisjointFamily (familyOfIndexed S) := by
  constructor
  · intro X hX; exact (Finset.mem_filter.mp hX).2
  · intro X hX Y hY hXY
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hX).1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hY).1 with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hXY (by subst h; rfl)
    exact hdisj hij

omit [Fintype V] in
lemma sUnion_familyOfIndexed {r : ℕ} (S : Fin r → Finset V) :
    sUnion (familyOfIndexed S) = indexedUnion S := by
  ext v
  simp only [mem_sUnion, familyOfIndexed, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, indexedUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨_, ⟨⟨i, rfl⟩, _⟩, hv⟩; exact ⟨i, hv⟩
  · rintro ⟨i, hv⟩; exact ⟨S i, ⟨⟨i, rfl⟩, ⟨v, hv⟩⟩, hv⟩

/-- An `S`-path for an indexed family `S : Fin r → Finset V`: simple path of length `≥ 2`
connecting distinct parts `S i` and `S j` (`i ≠ j`) with no internal vertices in `⋃ S`. -/
def IsSPath (G : SimpleGraph V) {r : ℕ} (S : Fin r → Finset V) (p : List V) : Prop :=
  ∃ hne : p ≠ [], p.Nodup ∧ p.IsChain G.Adj ∧ 2 ≤ p.length ∧
    (∃ i j : Fin r, i ≠ j ∧ p.head hne ∈ S i ∧ p.getLast hne ∈ S j) ∧
    (∀ v ∈ p.tail.dropLast, v ∉ indexedUnion S)

omit [Fintype V] in
lemma isSPath_iff_fam (G : SimpleGraph V) {r : ℕ} {S : Fin r → Finset V}
    (hdisj : Pairwise fun i j : Fin r => Disjoint (S i) (S j)) (p : List V) :
    IsSPath G S p ↔ IsSPathFam G (familyOfIndexed S) p := by
  constructor
  · rintro ⟨hne, hnd, hch, hlen, ⟨i, j, hij, hh, hl⟩, hint⟩
    refine ⟨hne, hnd, hch, hlen, ⟨S i, ?_, S j, ?_, ?_, hh, hl⟩, by rwa [sUnion_familyOfIndexed]⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ⟨_, hh⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ⟨_, hl⟩⟩
    · intro hEq
      exact Finset.disjoint_left.mp (hdisj hij) hh (hEq ▸ hh)
  · rintro ⟨hne, hnd, hch, hlen, ⟨X, hX, Y, hY, hXY, hh, hl⟩, hint⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hX).1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hY).1 with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hXY (by subst h; rfl)
    exact ⟨hne, hnd, hch, hlen, ⟨i, j, hij, hh, hl⟩, by rwa [← sUnion_familyOfIndexed]⟩

/-- `G` contains `k` pairwise vertex-disjoint `S`-paths (indexed family form). -/
def HasKDisjointSPaths (G : SimpleGraph V) {r : ℕ} (S : Fin r → Finset V) (k : ℕ) : Prop :=
  ∃ P : Fin k → List V,
    (∀ i : Fin k, IsSPath G S (P i)) ∧
    ∀ i j : Fin k, i ≠ j → ∀ v : V, v ∈ P i → v ∉ P j

/-- Maximum number of pairwise vertex-disjoint `S`-paths (indexed family form). -/
noncomputable def maxSPaths (G : SimpleGraph V) {r : ℕ} (S : Fin r → Finset V) : ℕ :=
  sSup {k : ℕ | HasKDisjointSPaths G S k}

/-- Mader partition for an indexed family `S : Fin r → Finset V`. -/
structure MaderPartition (G : SimpleGraph V) {r : ℕ} (S : Fin r → Finset V) where
  U₀ : Finset V
  parts : Finset (Finset V)
  parts_disj : (parts : Set (Finset V)).PairwiseDisjoint id
  disj_U₀ : ∀ U ∈ parts, Disjoint U₀ U
  cover : U₀ ∪ parts.biUnion id = Finset.univ
  blocks : ∀ p : List V, IsSPath G S p →
    (∃ v ∈ p, v ∈ U₀) ∨
    (∃ U ∈ parts, ∃ (i : ℕ) (hi : i + 1 < p.length), p[i] ∈ U ∧ p[i + 1] ∈ U)

/-- Objective value `|U₀| + ∑_{U ∈ parts} ⌊|B(U)| / 2⌋` of an indexed Mader partition. -/
noncomputable def MaderPartition.val {G : SimpleGraph V} {r : ℕ} {S : Fin r → Finset V}
    (P : MaderPartition G S) : ℕ :=
  P.U₀.card + ∑ U ∈ P.parts, (maderBoundary G (indexedUnion S) P.U₀ U).card / 2

omit [Fintype V] in
lemma maxSPaths_eq_fam (G : SimpleGraph V) {r : ℕ} {S : Fin r → Finset V}
    (hdisj : Pairwise fun i j : Fin r => Disjoint (S i) (S j)) :
    maxSPaths G S = maxSPathsFam G (familyOfIndexed S) := by
  simp only [maxSPaths, maxSPathsFam, HasKDisjointSPaths, HasKDisjointSPathsFam,
    isSPath_iff_fam G hdisj]

/-- **Mader's `S`-Paths Weak Duality (Indexed Family Form):**
For every pairwise disjoint family `S : Fin r → Finset V` and every Mader partition `P`,
`maxSPaths G S ≤ P.val`. -/
theorem mader_sPaths_weak (G : SimpleGraph V) {r : ℕ} {S : Fin r → Finset V}
    (hdisj : Pairwise fun i j : Fin r => Disjoint (S i) (S j))
    (P : MaderPartition G S) :
    maxSPaths G S ≤ P.val := by
  rw [maxSPaths_eq_fam G hdisj]
  let Pfam : MaderPartitionFam G (familyOfIndexed S) := {
    U₀ := P.U₀
    parts := P.parts
    parts_disj := P.parts_disj
    disj_U₀ := P.disj_U₀
    cover := P.cover
    blocks := fun p hp => P.blocks p ((isSPath_iff_fam G hdisj p).mpr hp)
  }
  have hval : Pfam.val = P.val := by
    simp [MaderPartitionFam.val, MaderPartition.val, Pfam, sUnion_familyOfIndexed]
  rw [← hval]
  exact mader_sPaths_fam_weak G (familyOfIndexed S) Pfam

/-- **Mader's `S`-Paths Min-Max Theorem (1978, Indexed Family Form):**
For every finite simple graph `G` and pairwise disjoint terminal family `S : Fin r → Finset V`,
there exists a Mader partition `P` attaining exact equality `maxSPaths G S = P.val`. -/
theorem mader_sPaths_minMax (G : SimpleGraph V) {r : ℕ} {S : Fin r → Finset V}
    (hdisj : Pairwise fun i j : Fin r => Disjoint (S i) (S j)) :
    ∃ P : MaderPartition G S, maxSPaths G S = P.val := by
  obtain ⟨Pfam, hPfam⟩ := mader_sPaths_fam_minMax G (familyOfIndexed S)
    (familyOfIndexed_isDisjointFamily hdisj)
  let P : MaderPartition G S := {
    U₀ := Pfam.U₀
    parts := Pfam.parts
    parts_disj := Pfam.parts_disj
    disj_U₀ := Pfam.disj_U₀
    cover := Pfam.cover
    blocks := fun p hp => Pfam.blocks p ((isSPath_iff_fam G hdisj p).mp hp)
  }
  have hval : P.val = Pfam.val := by
    simp [MaderPartitionFam.val, MaderPartition.val, P, sUnion_familyOfIndexed]
  exact ⟨P, by rw [maxSPaths_eq_fam G hdisj, hPfam, hval]⟩

/-- **Exact Singleton-Parts Collapse (Mader ⇒ Gallai):**
When every terminal part `S i` is a singleton `{x_i}` (pairwise disjoint), `IsSPath G S p`
coincides with `IsAPath G (indexedUnion S) p` and `maxSPaths G S = maxAPaths G (indexedUnion S)`. -/
theorem mader_singleton_gallai_collapse (G : SimpleGraph V) {r : ℕ} {S : Fin r → Finset V}
    (hdisj : Pairwise fun i j : Fin r => Disjoint (S i) (S j))
    (hsing : ∀ i : Fin r, (S i).card = 1) :
    maxSPaths G S = maxAPaths G (indexedUnion S) := by
  let _ := hdisj
  have hiff : ∀ p : List V, IsSPath G S p ↔ IsAPath G (indexedUnion S) p := by
    intro p
    constructor
    · rintro ⟨hne, hnd, hch, hlen, ⟨i, j, _, hh, hl⟩, hint⟩
      exact ⟨hne, hnd, hch, hlen,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hh⟩,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hl⟩, hint⟩
    · rintro ⟨hne, hnd, hch, hlen, hh, hl, hint⟩
      rcases Finset.mem_biUnion.mp hh with ⟨i, _, hhi⟩
      rcases Finset.mem_biUnion.mp hl with ⟨j, _, hlj⟩
      have hij : i ≠ j := by
        intro hEq
        subst hEq
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hsing i)
        rw [hz, Finset.mem_singleton] at hhi hlj
        have hhd_ne_last : p.head hne ≠ p.getLast hne := by
          rw [List.head_eq_getElem_zero hne, List.getLast_eq_getElem hne]
          intro heq
          have hidx := List.nodup_iff_injective_getElem.mp hnd
            (a₁ := ⟨0, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩) heq
          simp only [Fin.mk.injEq] at hidx; omega
        exact hhd_ne_last (hhi.trans hlj.symm)
      exact ⟨hne, hnd, hch, hlen, ⟨i, j, hij, hhi, hlj⟩, hint⟩
  simp only [maxSPaths, maxAPaths, HasKDisjointSPaths, HasKDisjointAPaths, hiff]

/-- Symmetric bidirected digraph associated to a simple graph `G`. -/
def symmDigraph (G : SimpleGraph V) : Coverage.Digraph V where
  adj u v := G.Adj u v
  loopless v h := G.loopless.irrefl v h

/-- **Exact `r = 2` Menger Collapse:**
For two disjoint terminal sets `S : Fin 2 → Finset V` (`A = S 0`, `B = S 1`), the maximum number
`maxSPaths G S` of vertex-disjoint `S`-paths equals the minimum cardinality of a vertex `(A, B)`-separator
in `G` (bridged directly to `DATG.Core.CyclePacking.directed_menger`). -/
theorem mader_r2_menger_collapse (G : SimpleGraph V) (S : Fin 2 → Finset V)
    (hdisj : Pairwise fun i j : Fin 2 => Disjoint (S i) (S j)) :
    (∀ W : Finset V, CyclePacking.IsABSeparator (symmDigraph G) (S 0) (S 1) W →
      maxSPaths G S ≤ W.card) ∧
    (∃ W : Finset V, CyclePacking.IsABSeparator (symmDigraph G) (S 0) (S 1) W ∧
      maxSPaths G S = W.card) := by
  let D := symmDigraph G
  let A := S 0
  let B := S 1
  have hAB_disj : Disjoint A B := hdisj (by decide : (0 : Fin 2) ≠ 1)
  have hwalk_iff : ∀ p : List V, p.IsChain G.Adj ↔ CyclePacking.IsWalk D p := by
    intro p
    induction p with
    | nil => simp [CyclePacking.IsWalk]
    | cons a t ih =>
      cases t with
      | nil => simp [CyclePacking.IsWalk]
      | cons b rest =>
        simp only [List.isChain_cons_cons, CyclePacking.IsWalk, D, symmDigraph, ih]
  -- Every `S`-path (oriented `A → B` or reversed `B → A`) is an `(A, B)`-path in `D`.
  have hS_to_AB : ∀ p : List V, IsSPath G S p →
      ∃ q : List V, CyclePacking.IsABPath D A B q ∧ ∀ v, v ∈ q ↔ v ∈ p := by
    rintro p ⟨hne, hnd, hch, _, ⟨i, j, hij, hh, hl⟩, _⟩
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨p, ⟨hne, hnd, (hwalk_iff p).mp hch, hh, hl⟩, fun _ => Iff.rfl⟩
    · refine ⟨p.reverse, ⟨List.reverse_ne_nil_iff.mpr hne, List.nodup_reverse.mpr hnd,
        (hwalk_iff _).mp (isChain_reverse hch), ?_, ?_⟩, fun _ => List.mem_reverse⟩
      · rwa [List.head_reverse]
      · rwa [List.getLast_reverse]
    · exact (hij rfl).elim
  -- Every `(A, B)`-path in `D` trims to an `S`-path contained in it!
  have hAB_to_S : ∀ q : List V, CyclePacking.IsABPath D A B q →
      ∃ p : List V, IsSPath G S p ∧ ∀ v ∈ p, v ∈ q := by
    rintro q ⟨hne, hnd, hwalk, hhdA, hltB⟩
    have hch : q.IsChain G.Adj := (hwalk_iff q).mpr hwalk
    -- First index in `B`.
    have hexB : ∃ k : ℕ, ∃ hk : k < q.length, q[k]'hk ∈ B :=
      ⟨q.length - 1, by have := List.length_pos_of_ne_nil hne; omega,
        by rw [← List.getLast_eq_getElem hne]; exact hltB⟩
    let kb := Nat.find hexB
    have hkb_lt : kb < q.length := (Nat.find_spec hexB).1
    have hkb_B : q[kb]'hkb_lt ∈ B := (Nat.find_spec hexB).2
    have hbefore_kb_notB : ∀ t : ℕ, (ht : t < kb) → q[t]'(by omega) ∉ B := fun t ht hmem =>
      Nat.find_min hexB ht ⟨by omega, hmem⟩
    -- Last index `≤ kb` in `A` (minimizing `kb - ka`).
    have hexA : ∃ d : ℕ, d ≤ kb ∧ q[kb - d]'(by omega) ∈ A :=
      ⟨kb, le_rfl, by simp only [Nat.sub_self]; rw [← List.head_eq_getElem_zero hne]; exact hhdA⟩
    let da := Nat.find hexA
    have hda_le : da ≤ kb := (Nat.find_spec hexA).1
    let ka := kb - da
    have hka_lt : ka < q.length := by omega
    have hka_A : q[ka]'hka_lt ∈ A := (Nat.find_spec hexA).2
    have hka_lt_kb : ka < kb := by
      by_contra hge
      have heq : ka = kb := by omega
      exact Finset.disjoint_left.mp hAB_disj hka_A (by convert hkb_B)
    have hafter_ka_notA : ∀ t : ℕ, ka < t → (ht : t ≤ kb) → q[t]'(by omega) ∉ A := by
      intro t hgt hle hmem
      have hdlt : kb - t < da := by omega
      apply Nat.find_min hexA hdlt
      refine ⟨by omega, ?_⟩
      have hsub : kb - (kb - t) = t := by omega
      have hge : q[kb - (kb - t)]'(by omega) = q[t]'(by omega) := by congr 1
      rwa [hge]
    let p := (q.take (kb + 1)).drop ka
    have hp_len : p.length = kb - ka + 1 := by simp [p, List.length_drop, List.length_take]; omega
    have hp_ne : p ≠ [] := by intro h; rw [h] at hp_len; simp at hp_len
    have hp_elem : ∀ t : ℕ, (ht : t < p.length) → p[t]'ht = q[ka + t]'(by omega) := fun t ht => by
      simp [p, List.getElem_drop, List.getElem_take]
    refine ⟨p, ⟨hp_ne, (hnd.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _),
      isChain_drop (isChain_take hch _) _, by omega, ⟨0, 1, by decide, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [List.head_eq_getElem_zero hp_ne, hp_elem 0 (by omega)]
      simpa using hka_A
    · rw [List.getLast_eq_getElem hp_ne, hp_elem (p.length - 1) (by omega)]
      have hidx : ka + (p.length - 1) = kb := by omega
      have : q[ka + (p.length - 1)]'(by omega) = q[kb]'hkb_lt := by congr 1
      rwa [this]
    · intro v hv hvU
      obtain ⟨t, ht, ht_pos, ht_lt, rfl⟩ := mem_tail_dropLast_iff_getElem.mp hv
      rw [hp_elem t ht] at hvU
      rcases Finset.mem_biUnion.mp hvU with ⟨i, _, hvi⟩
      fin_cases i
      · exact hafter_ka_notA (ka + t) (by omega) (by omega) hvi
      · exact hbefore_kb_notB (ka + t) (by omega) hvi
    · intro v hv
      exact List.take_subset _ _ (List.drop_subset _ _ hv)
  -- Part 1: Weak duality `maxSPaths G S ≤ W.card` for every `(A, B)`-separator `W`.
  have hweak : ∀ W : Finset V, CyclePacking.IsABSeparator D A B W → maxSPaths G S ≤ W.card := by
    intro W hW
    have hmax : HasKDisjointSPaths G S (maxSPaths G S) := by
      rw [maxSPaths_eq_fam G hdisj]
      obtain ⟨P, hP, hd⟩ := hasKDisjointSPathsFam_max G (familyOfIndexed S)
      exact ⟨P, fun i => (isSPath_iff_fam G hdisj _).mpr (hP i), hd⟩
    obtain ⟨P, hP, hPdisj⟩ := hmax
    have hex_hit : ∀ i : Fin (maxSPaths G S), ∃ w : V, w ∈ P i ∧ w ∈ W := by
      intro i
      obtain ⟨q, hq, hqiff⟩ := hS_to_AB (P i) (hP i)
      obtain ⟨w, hwq, hwW⟩ := hW q hq
      exact ⟨w, (hqiff w).mp hwq, hwW⟩
    choose hit hhitP hhitW using hex_hit
    have hinj : Function.Injective hit := by
      intro i j hij
      by_contra hne
      exact hPdisj i j hne (hit i) (hhitP i) (hij ▸ hhitP j)
    calc maxSPaths G S = Fintype.card (Fin (maxSPaths G S)) := (Fintype.card_fin _).symm
      _ = (Finset.univ.image hit).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ W.card := Finset.card_le_card fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hhitW i
  -- Part 2: Strong equality via `CyclePacking.directed_menger`!
  refine ⟨hweak, ?_⟩
  have hexSep : ∃ m : ℕ, ∃ W : Finset V, CyclePacking.IsABSeparator D A B W ∧ W.card = m :=
    ⟨Fintype.card V, Finset.univ, fun p hp => ⟨p.head hp.choose, List.head_mem hp.choose, Finset.mem_univ _⟩,
      Finset.card_univ⟩
  let m := Nat.find hexSep
  obtain ⟨W, hWsep, hWcard⟩ := Nat.find_spec hexSep
  have hmin : ∀ W' : Finset V, CyclePacking.IsABSeparator D A B W' → m ≤ W'.card := fun W' hW' =>
    Nat.find_min' hexSep ⟨W', hW', rfl⟩
  obtain ⟨L, hLpaths, hLdisj⟩ := CyclePacking.directed_menger D A B m hmin
  choose P hP hPsub using fun i : Fin m => hAB_to_S (L i) (hLpaths i)
  have hhas : HasKDisjointSPaths G S m :=
    ⟨P, hP, fun i j hij v hvi hvj => hLdisj i j hij v (hPsub i v hvi) (hPsub j v hvj)⟩
  have hm_le : m ≤ maxSPaths G S := by
    rw [maxSPaths_eq_fam G hdisj]
    rw [← hasKDisjointSPathsFam_iff_le_max]
    obtain ⟨Pf, hPf, hdf⟩ := hhas
    exact ⟨Pf, fun i => (isSPath_iff_fam G hdisj _).mp (hPf i), hdf⟩
  exact ⟨W, hWsep, le_antisymm (hweak W hWsep) (hWcard ▸ hm_le)⟩

end MaderSPaths

/-! ## Section 4: Directed Vertex-Disjoint Cycle Packing, SCC Decomposition, Out-Pruned Contraction, & Arc-Dominated Oriented Digraphs -/

section DirCyclePacking

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.BlossomMatching

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A digraph is oriented if it has no pair of opposite arcs (no directed 2-cycles). -/
def IsOriented {W : Type*} (D : Digraph W) : Prop :=
  ∀ u v : W, D.adj u v → ¬ D.adj v u

/-- A digraph is arc-dominated if every arc `u → v` has a common in-neighbor `w` (`w → u` and `w → v`). -/
def IsArcDominated {W : Type*} (D : Digraph W) : Prop :=
  ∀ u v : W, D.adj u v → ∃ w : W, D.adj w u ∧ D.adj w v

/-- `D` contains `k` pairwise vertex-disjoint simple directed cycles. -/
def HasDisjointDirCycles {W : Type*} (D : Digraph W) (k : ℕ) : Prop :=
  ∃ C : Fin k → List W,
    (∀ i : Fin k, IsDirCycle D (C i)) ∧
    ∀ i j : Fin k, i ≠ j → ∀ v : W, v ∈ C i → v ∉ C j

/-- Maximum number of pairwise vertex-disjoint directed cycles in `D`. -/
noncomputable def dirCyclePackNum (D : Digraph V) : ℕ :=
  sSup {k : ℕ | HasDisjointDirCycles D k}

/-- Out-neighborhood `N^+(v)` of a vertex `v` in `D`. -/
noncomputable def outNeighbors (D : Digraph V) (v : V) : Finset V :=
  Finset.univ.filter fun u => D.adj v u

/-- In-neighborhood `N^-(v)` of a vertex `v` in `D`. -/
noncomputable def inNeighbors (D : Digraph V) (v : V) : Finset V :=
  Finset.univ.filter fun u => D.adj u v

/-- Reversed digraph `D^{op}` obtained by reversing all arcs of `D`. -/
def reverseDigraph {W : Type*} (D : Digraph W) : Digraph W where
  adj u v := D.adj v u
  loopless v h := D.loopless v h

/-- Simple undirected graph of symmetric bidirected pairs (digons) of `D`. -/
def digonSimpleGraph {W : Type*} (D : Digraph W) : SimpleGraph W where
  Adj u v := D.adj u v ∧ D.adj v u
  symm := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  loopless := ⟨fun v h => D.loopless v h.1⟩

/-- Out-pruned arc contraction `D / (x → y)` onto `{v : W // v ≠ x}`: keeps `y`'s outgoing arcs,
deletes `x`'s other outgoing arcs, and redirects `x`'s incoming arcs into `y`. -/
def contractArcOutPruned {W : Type*} (D : Digraph W) (x y : W) : Digraph {v : W // v ≠ x} where
  adj a b := a ≠ b ∧
    if a.1 = y then D.adj y b.1
    else if b.1 = y then D.adj a.1 y ∨ D.adj a.1 x
    else D.adj a.1 b.1
  loopless _ h := h.1 rfl

lemma hasDisjointDirCycles_zero {W : Type*} (D : Digraph W) : HasDisjointDirCycles D 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

lemma hasDisjointDirCycles_mono_k {W : Type*} {D : Digraph W} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : HasDisjointDirCycles D k₂) : HasDisjointDirCycles D k₁ := by
  obtain ⟨C, hC, hdisj⟩ := h
  refine ⟨fun i => C (Fin.castLE hle i), fun i => hC _, fun i j hij v hv => ?_⟩
  exact hdisj (Fin.castLE hle i) (Fin.castLE hle j) (fun heq => hij (Fin.castLE_injective hle heq)) v hv

lemma hasDisjointDirCycles_of_inj_hom {W₁ W₂ : Type*} {D₁ : Digraph W₁} {D₂ : Digraph W₂}
    (f : W₁ → W₂) (hinj : Function.Injective f) (hhom : ∀ u v, D₁.adj u v → D₂.adj (f u) (f v))
    {k : ℕ} (h : HasDisjointDirCycles D₁ k) : HasDisjointDirCycles D₂ k := by
  obtain ⟨C, hC, hdisj⟩ := h
  have hwalk_map : ∀ l : List W₁, IsDirWalk D₁ l → IsDirWalk D₂ (l.map f) := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _; trivial
      | cons b rest => intro hw; exact ⟨hhom a b hw.1, ih hw.2⟩
  refine ⟨fun i => (C i).map f, fun i => ?_, ?_⟩
  · rcases hC i with ⟨hne, hnd, hw, hl⟩
    refine ⟨by intro hm; exact hne (List.map_eq_nil_iff.mp hm), hnd.map hinj,
      hwalk_map (C i) hw, ?_⟩
    rw [List.getLast_map, List.head_map]
    exact hhom _ _ hl
  · intro i j hij w hwi hwj
    rcases List.mem_map.mp hwi with ⟨u, hu, rfl⟩
    rcases List.mem_map.mp hwj with ⟨v, hv, heq⟩
    exact hdisj i j hij u hu (hinj heq ▸ hv)

theorem hasDisjointDirCycles_two_mul_le {D : Digraph V} {k : ℕ} (h : HasDisjointDirCycles D k) :
    2 * k ≤ Fintype.card V := by
  obtain ⟨C, hC, hdisj⟩ := h
  let sets : Fin k → Finset V := fun i => (C i).toFinset
  have hpw : Pairwise (fun i j : Fin k => Disjoint (sets i) (sets j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hdisj i j hij v (List.mem_toFinset.mp hvi) (List.mem_toFinset.mp hvj)
  have hcard : ∀ i : Fin k, 2 ≤ (sets i).card := fun i => by
    rcases hC i with ⟨hne, hnd, hw, hl⟩
    rw [List.toFinset_card_of_nodup hnd]
    exact dicycle_length_ge_two ⟨hne, hnd, hw, hl⟩
  calc 2 * k = ∑ _i : Fin k, 2 := by simp [mul_comm]
    _ ≤ ∑ i : Fin k, (sets i).card := Finset.sum_le_sum fun i _ => hcard i
    _ = (Finset.univ.biUnion sets).card := (Finset.card_biUnion (fun i _ j _ hij => hpw hij)).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

lemma bddAbove_hasDisjointDirCycles (D : Digraph V) :
    BddAbove {k : ℕ | HasDisjointDirCycles D k} :=
  ⟨Fintype.card V, fun k hk => by have := hasDisjointDirCycles_two_mul_le hk; omega⟩

theorem hasDisjointDirCycles_packNum (D : Digraph V) :
    HasDisjointDirCycles D (dirCyclePackNum D) :=
  Nat.sSup_mem ⟨0, hasDisjointDirCycles_zero D⟩ (bddAbove_hasDisjointDirCycles D)

theorem hasDisjointDirCycles_iff_le_packNum (D : Digraph V) (k : ℕ) :
    HasDisjointDirCycles D k ↔ k ≤ dirCyclePackNum D :=
  ⟨fun hk => le_csSup (bddAbove_hasDisjointDirCycles D) hk,
   fun hle => hasDisjointDirCycles_mono_k hle (hasDisjointDirCycles_packNum D)⟩

/-- Reversing all arcs preserves simple directed cycles. -/
lemma isDirCycle_reverseDigraph {W : Type*} {D : Digraph W} {c : List W}
    (hc : IsDirCycle D c) : IsDirCycle (reverseDigraph D) c.reverse := by
  rcases hc with ⟨hne, hnd, hw, hclose⟩
  have hwalk_rev : ∀ l : List W, IsDirWalk D l → IsDirWalk (reverseDigraph D) l.reverse := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _; trivial
      | cons b rest =>
        intro hw'
        have hne_br : (b :: rest).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
        have hlast_rev : (b :: rest).reverse.getLast hne_br = b := by simp
        rw [List.reverse_cons]
        exact isDirWalk_append_arc hne_br (List.cons_ne_nil _ _) (ih hw'.2) trivial
          (by rw [hlast_rev, List.head_cons]; exact hw'.1)
  refine ⟨List.reverse_ne_nil_iff.mpr hne, List.nodup_reverse.mpr hnd, hwalk_rev c hw, ?_⟩
  rw [List.getLast_reverse, List.head_reverse]
  exact hclose

/-- Reversing all arcs preserves `k` pairwise vertex-disjoint directed cycles. -/
theorem hasDisjointDirCycles_reverseDigraph {W : Type*} {D : Digraph W} {k : ℕ}
    (h : HasDisjointDirCycles D k) : HasDisjointDirCycles (reverseDigraph D) k := by
  obtain ⟨C, hC, hdisj⟩ := h
  refine ⟨fun i => (C i).reverse, fun i => isDirCycle_reverseDigraph (hC i),
    fun i j hij v hvi hvj => hdisj i j hij v (List.mem_reverse.mp hvi) (List.mem_reverse.mp hvj)⟩

omit [DecidableEq V] in
lemma outDeg_reverseDigraph (D : Digraph V) (v : V) :
    outDeg (reverseDigraph D) v = inDeg D v := rfl

/-- **Digon-Matching Cycle Packing Lower Bound:**
Any matching of size `k` in `digonSimpleGraph D` yields `k` pairwise vertex-disjoint directed
2-cycles in `D`. -/
theorem hasDisjointDirCycles_of_digon_matching {D : Digraph V} {k : ℕ}
    (hk : k ≤ matchingNumber (digonSimpleGraph D)) :
    HasDisjointDirCycles D k := by
  obtain ⟨M, hM, hMcard⟩ := exists_isMaxMatching (digonSimpleGraph D)
  obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq (hMcard.symm ▸ hk)
  have hM' : IsMatching (digonSimpleGraph D) M' := hM.subset hM'sub
  let e : Fin k ≃ {ed : Sym2 V // ed ∈ M'} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hM'card])).symm
  have hex_pair : ∀ i : Fin k, ∃ u v : V, (e i).1 = s(u, v) ∧ D.adj u v ∧ D.adj v u := by
    intro i
    have hed : (e i).1 ∈ (digonSimpleGraph D).edgeFinset := hM'.1 (e i).2
    rcases Quot.exists_rep (e i).1 with ⟨⟨u, v⟩, huv⟩
    have heq : (e i).1 = s(u, v) := huv.symm
    rw [heq, SimpleGraph.mem_edgeFinset] at hed
    exact ⟨u, v, heq, hed.1, hed.2⟩
  choose u v huv_eq huv hvu using hex_pair
  refine ⟨fun i => [u i, v i], fun i => ?_, fun i j hij x hxi hxj => ?_⟩
  · have hne : u i ≠ v i := fun h => D.loopless (u i) (h ▸ huv i)
    exact ⟨List.cons_ne_nil _ _, by simp [hne], ⟨huv i, trivial⟩, hvu i⟩
  · have hx_ei : x ∈ (e i).1 := by
      rw [huv_eq i, Sym2.mem_iff]
      simpa using hxi
    have hx_ej : x ∈ (e j).1 := by
      rw [huv_eq j, Sym2.mem_iff]
      simpa using hxj
    exact hij (e.injective (Subtype.ext (hM'.edge_unique (e i).2 (e j).2 hx_ei hx_ej)))

/-- **Out-Pruned Arc Contraction Cycle-Lifting Theorem (All `k`):**
Whenever `D.adj x y`, any `k` pairwise vertex-disjoint directed cycles in `contractArcOutPruned D x y`
lift to `k` pairwise vertex-disjoint directed cycles in `D`. -/
theorem hasDisjointDirCycles_of_contractArcOutPruned {W : Type*} {D : Digraph W} {x y : W}
    (hxy : D.adj x y) {k : ℕ}
    (h : HasDisjointDirCycles (contractArcOutPruned D x y) k) :
    HasDisjointDirCycles D k := by
  have hne_yx : y ≠ x := fun heq => D.loopless x (heq ▸ hxy)
  let y' : {v : W // v ≠ x} := ⟨y, hne_yx⟩
  have hwalk_avoid : ∀ l : List {v : W // v ≠ x},
      IsDirWalk (contractArcOutPruned D x y) l → (∀ z ∈ l, z ≠ y') →
      IsDirWalk D (l.map Subtype.val) := by
    intro l
    induction l with
    | nil => intro _ _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _ _; trivial
      | cons b rest =>
        intro hw hav
        have ha : a.1 ≠ y := fun h => hav a List.mem_cons_self (Subtype.ext h)
        have hb : b.1 ≠ y := fun h => hav b (List.mem_cons_of_mem _ List.mem_cons_self) (Subtype.ext h)
        have hab : D.adj a.1 b.1 := by
          have h1 := hw.1.2
          simp only [ha, hb, ↓reduceIte] at h1
          exact h1
        exact ⟨hab, ih hw.2 fun z hz => hav z (List.mem_cons_of_mem a hz)⟩
  have hlift_one : ∀ c : List {v : W // v ≠ x}, IsDirCycle (contractArcOutPruned D x y) c →
      ∃ c' : List W, IsDirCycle D c' ∧
        (∀ w ∈ c', w = x ∨ ∃ z ∈ c, z.1 = w) ∧
        (y' ∉ c → ∀ w ∈ c', ∃ z ∈ c, z.1 = w) := by
    intro c hc
    by_cases hyc : y' ∈ c
    · obtain ⟨r, hrot, _, hmem_iff⟩ := dicycle_rotate hc hyc
      rcases hrot with ⟨hne, hnd, hwalk, hclose⟩
      have hlen2 : 2 ≤ (y' :: r).length := dicycle_length_ge_two ⟨hne, hnd, hwalk, hclose⟩
      cases r with
      | nil => simp at hlen2
      | cons v₁ rest =>
        have hy'_not_r : ∀ z ∈ v₁ :: rest, z ≠ y' := fun z hz heq =>
          (List.nodup_cons.mp hnd).1 (heq ▸ hz)
        have hwalk_r : IsDirWalk D ((v₁ :: rest).map Subtype.val) :=
          hwalk_avoid (v₁ :: rest) hwalk.2 hy'_not_r
        have hy_v₁ : D.adj y v₁.1 := by
          have h1 := hwalk.1.2
          simp only [y', ↓reduceIte] at h1
          exact h1
        have hne_r : v₁ :: rest ≠ [] := List.cons_ne_nil _ _
        let last := (v₁ :: rest).getLast hne_r
        have hlast_eq : (y' :: v₁ :: rest).getLast hne = last := by
          simp [last, List.getLast_cons hne_r]
        have hlast_ne_y' : last ≠ y' := hy'_not_r last (List.getLast_mem hne_r)
        have hlast_ne_y : last.1 ≠ y := fun h => hlast_ne_y' (Subtype.ext h)
        have hlast_adj : D.adj last.1 y ∨ D.adj last.1 x := by
          rw [hlast_eq, List.head_cons] at hclose
          have h1 := hclose.2
          simp only [hlast_ne_y, y', ↓reduceIte] at h1
          exact h1
        have hnd_map : ((y' :: v₁ :: rest).map Subtype.val).Nodup := hnd.map Subtype.val_injective
        have hmem_base : ∀ w ∈ (y' :: v₁ :: rest).map Subtype.val, ∃ z ∈ c, z.1 = w := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
          exact ⟨z, (hmem_iff z).mp hz, rfl⟩
        rcases hlast_adj with hly | hlx
        · refine ⟨(y' :: v₁ :: rest).map Subtype.val,
            ⟨List.cons_ne_nil _ _, hnd_map, ⟨hy_v₁, hwalk_r⟩, ?_⟩,
            fun w hw => Or.inr (hmem_base w hw), fun hny => False.elim (hny hyc)⟩
          have hlm : ((y' :: v₁ :: rest).map Subtype.val).getLast (List.cons_ne_nil _ _) = last.1 := by
            rw [List.getLast_map, hlast_eq]
          rw [hlm]; exact hly
        · have hx_not : x ∉ (y' :: v₁ :: rest).map Subtype.val := by
            intro hx
            rcases List.mem_map.mp hx with ⟨z, _, hz⟩
            exact z.2 hz
          refine ⟨x :: (y' :: v₁ :: rest).map Subtype.val,
            ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hx_not, hnd_map⟩,
              ⟨hxy, hy_v₁, hwalk_r⟩, ?_⟩,
            fun w hw => by
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact Or.inl rfl
              · exact Or.inr (hmem_base w hw'),
            fun hny => False.elim (hny hyc)⟩
          have hne_m : (y' :: v₁ :: rest).map Subtype.val ≠ [] := List.cons_ne_nil _ _
          have hlm : (x :: (y' :: v₁ :: rest).map Subtype.val).getLast (List.cons_ne_nil _ _) = last.1 := by
            rw [List.getLast_cons hne_m, List.getLast_map, hlast_eq]
          rw [hlm, List.head_cons]; exact hlx
    · rcases hc with ⟨hne, hnd, hwalk, hclose⟩
      have hav : ∀ z ∈ c, z ≠ y' := fun z hz heq => hyc (heq ▸ hz)
      have hlast_ne : (c.getLast hne).1 ≠ y := fun h => hav _ (List.getLast_mem hne) (Subtype.ext h)
      have hhead_ne : (c.head hne).1 ≠ y := fun h => hav _ (List.head_mem hne) (Subtype.ext h)
      have hcl : D.adj (c.getLast hne).1 (c.head hne).1 := by
        have h1 := hclose.2
        simp only [hlast_ne, hhead_ne, ↓reduceIte] at h1
        exact h1
      refine ⟨c.map Subtype.val,
        ⟨by intro hm; exact hne (List.map_eq_nil_iff.mp hm), hnd.map Subtype.val_injective,
          hwalk_avoid c hwalk hav, ?_⟩,
        fun w hw => by rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩; exact Or.inr ⟨z, hz, rfl⟩,
        fun _ w hw => by rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩⟩
      rw [List.getLast_map, List.head_map]; exact hcl
  obtain ⟨C, hC, hdisj⟩ := h
  choose C' hC'_cyc hC'_sub hC'_noY using fun i => hlift_one (C i) (hC i)
  refine ⟨C', hC'_cyc, fun i j hij w hwi hwj => ?_⟩
  rcases hC'_sub i w hwi with hwx | ⟨zi, hzi, rfl⟩
  · have hyi : y' ∈ C i := by
      by_contra hnyi
      obtain ⟨z, _, hz⟩ := hC'_noY i hnyi w hwi
      exact z.2 (hz.trans hwx)
    have hnyj : y' ∉ C j := hdisj i j hij y' hyi
    obtain ⟨z, _, hz⟩ := hC'_noY j hnyj w hwj
    exact z.2 (hz.trans hwx)
  · rcases hC'_sub j zi.1 hwj with hzx | ⟨zj, hzj, hzeq⟩
    · exact zi.2 hzx
    · exact hdisj i j hij zi hzi (Subtype.ext hzeq ▸ hzj)

/-- Vertex set of a strong component `C : SCC D`. -/
noncomputable def sccVerts (D : Digraph V) (C : SCC D) : Finset V :=
  Finset.univ.filter fun v => Quotient.mk (sccSetoid D) v = C

/-- **Exact Strong-Component Decomposition of Directed Cycle Packing (`ν_cyc`):**
`dirCyclePackNum D = ∑ C : SCC D, dirCyclePackNum (D.induce (sccVerts D C))`. -/
theorem dirCyclePackNum_eq_sum_sccs (D : Digraph V) :
    dirCyclePackNum D = ∑ C : SCC D, dirCyclePackNum (D.induce (sccVerts D C)) := by
  have hle : dirCyclePackNum D ≤ ∑ C : SCC D, dirCyclePackNum (D.induce (sccVerts D C)) := by
    obtain ⟨P, hP, hPdisj⟩ := hasDisjointDirCycles_packNum D
    let compOf : Fin (dirCyclePackNum D) → SCC D := fun i =>
      Quotient.mk (sccSetoid D) ((P i).head (hP i).choose)
    let fiber (C : SCC D) : Finset (Fin (dirCyclePackNum D)) :=
      Finset.univ.filter fun i => compOf i = C
    have hfib_le : ∀ C : SCC D, (fiber C).card ≤ dirCyclePackNum (D.induce (sccVerts D C)) := by
      intro C
      rw [← hasDisjointDirCycles_iff_le_packNum]
      let e : Fin (fiber C).card ≃ {i : Fin (dirCyclePackNum D) // i ∈ fiber C} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe (fiber C))).symm
      have hsub_C : ∀ i : Fin (dirCyclePackNum D), i ∈ fiber C →
          ∀ v ∈ P i, v ∈ sccVerts D C := by
        intro i hi v hv
        have hcomp : Quotient.mk (sccSetoid D) ((P i).head (hP i).choose) = C :=
          (Finset.mem_filter.mp hi).2
        have hmem_scc : v ∈ scc D ((P i).head (hP i).choose) :=
          dicycle_subset_scc (hP i) (List.head_mem (hP i).choose) v hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hcomp]
        exact Quotient.sound (stronglyReachable_symm (mem_scc_iff.mp hmem_scc))
      let liftList : (l : List V) → (∀ v ∈ l, v ∈ sccVerts D C) → List {v : V // v ∈ sccVerts D C} :=
        fun l hl => l.pmap Subtype.mk hl
      have hlift_map : ∀ (l : List V) (hl : ∀ v ∈ l, v ∈ sccVerts D C),
          (liftList l hl).map Subtype.val = l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a t ih =>
          intro hl
          exact congrArg (a :: ·) (ih fun v hv => hl v (List.mem_cons_of_mem a hv))
      have hlift_walk : ∀ (l : List V) (hl : ∀ v ∈ l, v ∈ sccVerts D C),
          IsDirWalk D l → IsDirWalk (D.induce (sccVerts D C)) (liftList l hl) := by
        intro l
        induction l with
        | nil => intro _ _; trivial
        | cons a t ih =>
          cases t with
          | nil => intro _ _; trivial
          | cons b rest =>
            intro hl hw
            exact ⟨hw.1, ih (fun v hv => hl v (List.mem_cons_of_mem a hv)) hw.2⟩
      refine ⟨fun j => liftList (P (e j).1) (hsub_C (e j).1 (e j).2),
        fun j => ?_, fun j₁ j₂ hne z hz₁ hz₂ => ?_⟩
      · rcases hP (e j).1 with ⟨hne, hnd, hw, hclose⟩
        have hne_l : liftList (P (e j).1) (hsub_C (e j).1 (e j).2) ≠ [] := by
          intro h
          have := hlift_map (P (e j).1) (hsub_C (e j).1 (e j).2)
          rw [h, List.map_nil] at this
          exact hne this.symm
        have hnd_l : (liftList (P (e j).1) (hsub_C (e j).1 (e j).2)).Nodup := by
          have hm := hlift_map (P (e j).1) (hsub_C (e j).1 (e j).2)
          exact List.Nodup.of_map Subtype.val (hm.symm ▸ hnd)
        refine ⟨hne_l, hnd_l, hlift_walk _ _ hw, ?_⟩
        change D.adj _ _
        have hm := hlift_map (P (e j).1) (hsub_C (e j).1 (e j).2)
        have hlast_eq : ((liftList (P (e j).1) (hsub_C (e j).1 (e j).2)).getLast hne_l).1 =
            (P (e j).1).getLast hne := by
          have h1 := List.getLast_map (f := Subtype.val) (l := liftList (P (e j).1) (hsub_C (e j).1 (e j).2))
            (by rw [hm]; exact hne)
          have h2 : ((liftList (P (e j).1) (hsub_C (e j).1 (e j).2)).map Subtype.val).getLast
              (by rw [hm]; exact hne) = (P (e j).1).getLast hne := by congr 1
          exact h1.symm.trans h2
        have hhead_eq : ((liftList (P (e j).1) (hsub_C (e j).1 (e j).2)).head hne_l).1 =
            (P (e j).1).head hne := by
          have h1 := List.head_map (f := Subtype.val) (l := liftList (P (e j).1) (hsub_C (e j).1 (e j).2))
            (by rw [hm]; exact hne)
          have h2 : ((liftList (P (e j).1) (hsub_C (e j).1 (e j).2)).map Subtype.val).head
              (by rw [hm]; exact hne) = (P (e j).1).head hne := by congr 1
          exact h1.symm.trans h2
        rw [hlast_eq, hhead_eq]
        exact hclose
      · have hz₁' : z.1 ∈ P (e j₁).1 := by
          rw [← hlift_map (P (e j₁).1) (hsub_C (e j₁).1 (e j₁).2)]
          exact List.mem_map.mpr ⟨z, hz₁, rfl⟩
        have hz₂' : z.1 ∈ P (e j₂).1 := by
          rw [← hlift_map (P (e j₂).1) (hsub_C (e j₂).1 (e j₂).2)]
          exact List.mem_map.mpr ⟨z, hz₂, rfl⟩
        have hne_i : (e j₁).1 ≠ (e j₂).1 := fun h => hne (e.injective (Subtype.ext h))
        exact hPdisj (e j₁).1 (e j₂).1 hne_i z.1 hz₁' hz₂'
    calc dirCyclePackNum D = (Finset.univ : Finset (Fin (dirCyclePackNum D))).card := by simp
      _ = ∑ C : SCC D, (fiber C).card :=
          Finset.card_eq_sum_card_fiberwise (f := compOf) (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ C : SCC D, dirCyclePackNum (D.induce (sccVerts D C)) :=
          Finset.sum_le_sum fun C _ => hfib_le C
  have hge : ∑ C : SCC D, dirCyclePackNum (D.induce (sccVerts D C)) ≤ dirCyclePackNum D := by
    rw [← hasDisjointDirCycles_iff_le_packNum]
    choose P hP hPdisj using fun C : SCC D => hasDisjointDirCycles_packNum (D.induce (sccVerts D C))
    let k : SCC D → ℕ := fun C => dirCyclePackNum (D.induce (sccVerts D C))
    let eSum : Fin (∑ C : SCC D, k C) ≃ Σ C : SCC D, Fin (k C) :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])).symm
    have hwalk_lift : ∀ (C : SCC D) (l : List {v : V // v ∈ sccVerts D C}),
        IsDirWalk (D.induce (sccVerts D C)) l → IsDirWalk D (l.map Subtype.val) := by
      intro C l
      induction l with
      | nil => intro _; trivial
      | cons a t ih =>
        cases t with
        | nil => intro _; trivial
        | cons b rest => intro hw; exact ⟨hw.1, ih hw.2⟩
    refine ⟨fun idx => (P (eSum idx).1 (eSum idx).2).map Subtype.val, fun idx => ?_,
      fun idx₁ idx₂ hne v hv₁ hv₂ => ?_⟩
    · rcases hP (eSum idx).1 (eSum idx).2 with ⟨hne, hnd, hw, hclose⟩
      refine ⟨by intro h; exact hne (List.map_eq_nil_iff.mp h), hnd.map Subtype.val_injective,
        hwalk_lift _ _ hw, ?_⟩
      rw [List.getLast_map, List.head_map]; exact hclose
    · have hne_s : eSum idx₁ ≠ eSum idx₂ := fun h => hne (eSum.injective h)
      dsimp only at hv₁ hv₂
      revert hv₁ hv₂ hne_s
      generalize eSum idx₁ = s₁
      generalize eSum idx₂ = s₂
      rcases s₁ with ⟨C₁, i₁⟩
      rcases s₂ with ⟨C₂, i₂⟩
      intro hv₁ hv₂ hne_s
      rcases List.mem_map.mp hv₁ with ⟨x₁, hx₁, rfl⟩
      rcases List.mem_map.mp hv₂ with ⟨x₂, hx₂, hx21⟩
      have hCeq : C₁ = C₂ := by
        have h1 : Quotient.mk (sccSetoid D) x₁.1 = C₁ := (Finset.mem_filter.mp x₁.2).2
        have h2 : Quotient.mk (sccSetoid D) x₂.1 = C₂ := (Finset.mem_filter.mp x₂.2).2
        exact h1.symm.trans (hx21.symm ▸ h2)
      subst hCeq
      have hi_ne : i₁ ≠ i₂ := fun h => hne_s (by rw [h])
      exact hPdisj C₁ i₁ i₂ hi_ne x₁ hx₁ (Subtype.ext hx21 ▸ hx₂)
  exact le_antisymm hle hge

omit [DecidableEq V] in
/-- Every finite nonempty digraph with minimum in-degree `≥ 1` contains a directed cycle. -/
theorem exists_dirCycle_of_minInDeg_pos [Nonempty V] (D : Digraph V)
    (hin : ∀ v : V, ∃ u : V, D.adj u v) :
    ∃ c : List V, IsDirCycle D c := by
  by_contra hno
  push Not at hno
  obtain ⟨s, hs⟩ := exists_source_of_acyclic D hno
  obtain ⟨u, hu⟩ := hin s
  exact hs u hu

/-- An induced (chordless) simple directed cycle: arcs between vertices of `c` exist ONLY
between consecutive cyclic pairs `c[i] → c[(i + 1) % c.length]`. -/
def IsInducedDirCycle {W : Type*} (D : Digraph W) (c : List W) : Prop :=
  IsDirCycle D c ∧
  ∀ (i j : ℕ) (hi : i < c.length) (hj : j < c.length),
    D.adj (c[i]'hi) (c[j]'hj) → j = (i + 1) % c.length

omit [Fintype V] [DecidableEq V] in
/-- **Induced Directed Cycle Extraction:**
Every directed cycle `c` in `D` contains an induced (chordless) directed cycle `c'` on a subset
of its vertices with `c'.length ≤ c.length`. -/
theorem exists_induced_dirCycle_of_dirCycle {D : Digraph V} {c₀ : List V} (hc₀ : IsDirCycle D c₀) :
    ∃ c : List V, IsInducedDirCycle D c ∧ (∀ v ∈ c, v ∈ c₀) ∧ c.length ≤ c₀.length := by
  have hex : ∃ m : ℕ, ∃ c : List V, IsDirCycle D c ∧ (∀ v ∈ c, v ∈ c₀) ∧ c.length = m :=
    ⟨c₀.length, c₀, hc₀, fun _ h => h, rfl⟩
  let m := Nat.find hex
  obtain ⟨c, hc, hc_sub, hc_len⟩ := Nat.find_spec hex
  have hmin : ∀ c' : List V, IsDirCycle D c' → (∀ v ∈ c', v ∈ c₀) → c.length ≤ c'.length := by
    intro c' hc' hsub'
    rw [hc_len]; exact Nat.find_min' hex ⟨c', hc', hsub', rfl⟩
  refine ⟨c, ⟨hc, ?_⟩, hc_sub, by rw [hc_len]; exact Nat.find_min' hex ⟨c₀, hc₀, fun _ h => h, rfl⟩⟩
  intro i j hi hj hadj
  by_contra hne_succ
  rcases hc with ⟨hcne, hcnd, hcwalk, hcclose⟩
  have hlen2 : 2 ≤ c.length := dicycle_length_ge_two ⟨hcne, hcnd, hcwalk, hcclose⟩
  have hij_ne : i ≠ j := fun h => D.loopless _ (by subst h; exact hadj)
  have hwalk_take : ∀ m : ℕ, IsDirWalk D (c.take m) := fun m =>
    isDirWalk_of_append_left (by rwa [List.take_append_drop])
  have hwalk_drop : ∀ m : ℕ, IsDirWalk D (c.drop m) := fun m =>
    isDirWalk_of_append_right (by rwa [List.take_append_drop])
  rcases lt_or_gt_of_ne hij_ne with hij | hji
  · -- Case `i < j`: since `j ≠ (i + 1) % c.length = i + 1`, we have `i + 1 < j`!
    have hij1 : i + 1 < j := by
      have hmod : (i + 1) % c.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hne_succ
      omega
    let p₁ := c.drop j
    let p₂ := c.take (i + 1)
    have hp₁_ne : p₁ ≠ [] := by
      intro h; have := congrArg List.length h; rw [List.length_drop, List.length_nil] at this; omega
    have hp₂_ne : p₂ ≠ [] := by
      intro h; have := congrArg List.length h; rw [List.length_take, List.length_nil] at this; omega
    let short := p₁ ++ p₂
    have hshort_ne : short ≠ [] := List.append_ne_nil_of_left_ne_nil hp₁_ne p₂
    have hshort_len : short.length < c.length := by
      simp only [short, p₁, p₂, List.length_append, List.length_drop, List.length_take]
      omega
    have hshort_nd : short.Nodup := by
      rw [List.nodup_append]
      refine ⟨hcnd.sublist (List.drop_sublist _ _), hcnd.sublist (List.take_sublist _ _), ?_⟩
      intro a ha b hb hEq
      obtain ⟨ka, hka, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨kb, hkb, rfl⟩ := List.mem_iff_getElem.mp hb
      simp only [p₁, p₂, List.length_drop, List.length_take] at hka hkb
      simp only [p₁, p₂, List.getElem_drop, List.getElem_take] at hEq
      have hidx := List.nodup_iff_injective_getElem.mp hcnd
        (a₁ := ⟨j + ka, by omega⟩) (a₂ := ⟨kb, by omega⟩) hEq
      simp only [Fin.mk.injEq] at hidx
      omega
    have hp₁_last : p₁.getLast hp₁_ne = c.getLast hcne := by
      rw [List.getLast_eq_getElem hp₁_ne, List.getLast_eq_getElem hcne]
      simp only [p₁, List.getElem_drop, List.length_drop]; congr 1; omega
    have hp₂_head : p₂.head hp₂_ne = c.head hcne := by
      rw [List.head_eq_getElem_zero hp₂_ne, List.head_eq_getElem_zero hcne]
      simp [p₂, List.getElem_take]
    have hshort_walk : IsDirWalk D short :=
      isDirWalk_append_arc hp₁_ne hp₂_ne (hwalk_drop j) (hwalk_take (i + 1))
        (by rw [hp₁_last, hp₂_head]; exact hcclose)
    have hshort_head : short.head hshort_ne = c[j]'hj := by
      have h1 : short.head hshort_ne = p₁.head hp₁_ne := List.head_append_of_ne_nil hp₁_ne
      rw [h1, List.head_eq_getElem_zero hp₁_ne]
      simp [p₁, List.getElem_drop]
    have hshort_last : short.getLast hshort_ne = c[i]'hi := by
      have h1 : short.getLast hshort_ne = p₂.getLast hp₂_ne := List.getLast_append_right hp₂_ne
      rw [h1, List.getLast_eq_getElem hp₂_ne]
      have hlen2' : p₂.length = i + 1 := by simp [p₂, List.length_take]; omega
      have hidx : p₂[p₂.length - 1]'(by omega) = p₂[i]'(by omega) := by congr 1; omega
      rw [hidx]; simp [p₂, List.getElem_take]
    have hshort_cyc : IsDirCycle D short :=
      ⟨hshort_ne, hshort_nd, hshort_walk, by rw [hshort_last, hshort_head]; exact hadj⟩
    have hshort_sub : ∀ v ∈ short, v ∈ c₀ := fun v hv => by
      rcases List.mem_append.mp hv with h1 | h2
      · exact hc_sub v (List.drop_subset _ _ h1)
      · exact hc_sub v (List.take_subset _ _ h2)
    have hle := hmin short hshort_cyc hshort_sub
    omega
  · -- Case `j < i`: `(c.take (i + 1)).drop j` has length `i - j + 1 < c.length`!
    have hlt_len : i - j + 1 < c.length := by
      by_cases hil : i + 1 < c.length
      · omega
      · have hmod0 : (i + 1) % c.length = 0 := by
          rw [show i + 1 = c.length by omega, Nat.mod_self]
        rw [hmod0] at hne_succ
        omega
    let short := (c.take (i + 1)).drop j
    have hshort_len : short.length = i - j + 1 := by
      simp only [short, List.length_drop, List.length_take]; omega
    have hshort_ne : short ≠ [] := by intro h; rw [h] at hshort_len; simp at hshort_len
    have hshort_nd : short.Nodup :=
      (hcnd.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)
    have hshort_walk : IsDirWalk D short := by
      have h1 : IsDirWalk D (c.take (i + 1)) := hwalk_take (i + 1)
      exact isDirWalk_of_append_right (by rwa [List.take_append_drop])
    have hshort_head : short.head hshort_ne = c[j]'hj := by
      rw [List.head_eq_getElem_zero hshort_ne]
      simp [short, List.getElem_drop, List.getElem_take]
    have hshort_last : short.getLast hshort_ne = c[i]'hi := by
      rw [List.getLast_eq_getElem hshort_ne]
      have hidx : short[short.length - 1]'(by omega) = short[i - j]'(by omega) := by
        congr 1; omega
      rw [hidx]
      simp only [short, List.getElem_drop, List.getElem_take]
      congr 1; omega
    have hshort_cyc : IsDirCycle D short :=
      ⟨hshort_ne, hshort_nd, hshort_walk, by rw [hshort_last, hshort_head]; exact hadj⟩
    have hshort_sub : ∀ v ∈ short, v ∈ c₀ := fun v hv =>
      hc_sub v (List.take_subset _ _ (List.drop_subset _ _ hv))
    have hle := hmin short hshort_cyc hshort_sub
    omega

omit [DecidableEq V] in
/-- **Arc-Dominated In-Neighborhood Cycle Lemma:**
In an arc-dominated digraph, every vertex `v` with at least one in-neighbor has an induced
directed cycle contained entirely inside `inNeighbors D v`. -/
theorem arcDominated_inNeighbors_has_induced_dirCycle {D : Digraph V}
    (hdom : IsArcDominated D) {v : V} (hin : ∃ u : V, D.adj u v) :
    ∃ c : List V, IsInducedDirCycle D c ∧ ∀ x ∈ c, D.adj x v := by
  let S := inNeighbors D v
  have hSne : Nonempty {x : V // x ∈ S} := by
    obtain ⟨u, hu⟩ := hin
    exact ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩⟩
  have hmin : ∀ x : {x : V // x ∈ S}, ∃ y : {x : V // x ∈ S}, (D.induce S).adj y x := by
    intro x
    have hxv : D.adj x.1 v := (Finset.mem_filter.mp x.2).2
    obtain ⟨w, hwx, hwv⟩ := hdom x.1 v hxv
    exact ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩⟩, hwx⟩
  obtain ⟨c₀, hc₀⟩ := exists_dirCycle_of_minInDeg_pos (D.induce S) hmin
  have hwalk_lift : ∀ l : List {x : V // x ∈ S}, IsDirWalk (D.induce S) l → IsDirWalk D (l.map Subtype.val) := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _; trivial
      | cons b rest => intro hw; exact ⟨hw.1, ih hw.2⟩
  have hc₁ : IsDirCycle D (c₀.map Subtype.val) := by
    rcases hc₀ with ⟨hne, hnd, hw, hcl⟩
    exact ⟨by intro h; exact hne (List.map_eq_nil_iff.mp h), hnd.map Subtype.val_injective,
      hwalk_lift c₀ hw, by rw [List.getLast_map, List.head_map]; exact hcl⟩
  obtain ⟨c, hc_ind, hc_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc₁
  refine ⟨c, hc_ind, fun x hx => ?_⟩
  rcases List.mem_map.mp (hc_sub x hx) with ⟨y, _, rfl⟩
  exact (Finset.mem_filter.mp y.2).2

/-- **Arc-Dominated Disjoint-Cycle Theorem (Proposition 4):**
Let `D` be an oriented arc-dominated finite digraph, and let `X ⊆ V` induce either an acyclic
digraph or an induced directed cycle. If `S := {v ∉ X | ∃ x ∈ X, D.adj v x}` is nonempty, then
`D.induce S` contains a directed cycle (hence `D` contains a directed cycle inside `S`). -/
theorem arcDominated_disjoint_cycle_of_acyclic_or_induced {D : Digraph V}
    (hori : IsOriented D) (hdom : IsArcDominated D) (X : Finset V)
    (hX : (∀ c : List {v : V // v ∈ X}, ¬ IsDirCycle (D.induce X) c) ∨
          (∃ c : List V, IsInducedDirCycle D c ∧ c.toFinset = X))
    (hSne : (Finset.univ.filter fun v : V => v ∉ X ∧ ∃ x ∈ X, D.adj v x).Nonempty) :
    ∃ c : List V, IsDirCycle D c ∧ ∀ v ∈ c, v ∉ X ∧ ∃ x ∈ X, D.adj v x := by
  let S : Finset V := Finset.univ.filter fun v : V => v ∉ X ∧ ∃ x ∈ X, D.adj v x
  have hS_nonempty : Nonempty {v : V // v ∈ S} := by
    obtain ⟨v, hv⟩ := hSne; exact ⟨⟨v, hv⟩⟩
  suffices hminS : ∀ v : {v : V // v ∈ S}, ∃ u : {v : V // v ∈ S}, (D.induce S).adj u v by
    obtain ⟨c₀, hc₀⟩ := exists_dirCycle_of_minInDeg_pos (D.induce S) hminS
    have hwalk_lift : ∀ l : List {v : V // v ∈ S}, IsDirWalk (D.induce S) l → IsDirWalk D (l.map Subtype.val) := by
      intro l
      induction l with
      | nil => intro _; trivial
      | cons a t ih =>
        cases t with
        | nil => intro _; trivial
        | cons b rest => intro hw; exact ⟨hw.1, ih hw.2⟩
    rcases hc₀ with ⟨hne, hnd, hw, hcl⟩
    refine ⟨c₀.map Subtype.val,
      ⟨by intro h; exact hne (List.map_eq_nil_iff.mp h), hnd.map Subtype.val_injective,
        hwalk_lift c₀ hw, by rw [List.getLast_map, List.head_map]; exact hcl⟩, fun v hv => ?_⟩
    rcases List.mem_map.mp hv with ⟨w, _, rfl⟩
    exact (Finset.mem_filter.mp w.2).2
  intro v
  by_contra hno_inS
  push Not at hno_inS
  have hv_props := (Finset.mem_filter.mp v.2).2
  obtain ⟨hv_notX, x₀, hx₀X, hvx₀⟩ := hv_props
  let Y : Finset V := X.filter fun x => D.adj v.1 x ∨ D.adj x v.1
  have hx₀Y : x₀ ∈ Y := Finset.mem_filter.mpr ⟨hx₀X, Or.inl hvx₀⟩
  have hY_step : ∀ y ∈ Y, ∃ z ∈ X, D.adj z y ∧ D.adj z v.1 := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyX, hvy | hyv⟩
    · obtain ⟨z, hzv, hzy⟩ := hdom v.1 y hvy
      have hzX : z ∈ X := by
        by_contra hz_notX
        have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_notX, y, hyX, hzy⟩
        exact hno_inS ⟨z, hzS⟩ hzv
      exact ⟨z, hzX, hzy, hzv⟩
    · obtain ⟨z, hzy, hzv⟩ := hdom y v.1 hyv
      have hzX : z ∈ X := by
        by_contra hz_notX
        have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_notX, y, hyX, hzy⟩
        exact hno_inS ⟨z, hzS⟩ hzv
      exact ⟨z, hzX, hzy, hzv⟩
  rcases hX with hacyc | ⟨c, ⟨hc_cyc, hc_ind⟩, hc_set⟩
  · -- `D.induce Y` has minimum in-degree `≥ 1`, giving a directed cycle inside `D.induce X`!
    have hYne : Nonempty {y : V // y ∈ Y} := ⟨⟨x₀, hx₀Y⟩⟩
    have hYmin : ∀ y : {y : V // y ∈ Y}, ∃ z : {y : V // y ∈ Y}, (D.induce Y).adj z y := by
      intro y
      obtain ⟨z, hzX, hzy, hzv⟩ := hY_step y.1 y.2
      exact ⟨⟨z, Finset.mem_filter.mpr ⟨hzX, Or.inr hzv⟩⟩, hzy⟩
    obtain ⟨cY, hcY⟩ := exists_dirCycle_of_minInDeg_pos (D.induce Y) hYmin
    have hwalk_Y : ∀ l : List {y : V // y ∈ Y}, IsDirWalk (D.induce Y) l →
        IsDirWalk (D.induce X) (l.map fun y => ⟨y.1, (Finset.mem_filter.mp y.2).1⟩) := by
      intro l
      induction l with
      | nil => intro _; trivial
      | cons a t ih =>
        cases t with
        | nil => intro _; trivial
        | cons b rest => intro hw; exact ⟨hw.1, ih hw.2⟩
    rcases hcY with ⟨hne, hnd, hw, hcl⟩
    apply hacyc (cY.map fun y => ⟨y.1, (Finset.mem_filter.mp y.2).1⟩)
    refine ⟨by intro h; exact hne (List.map_eq_nil_iff.mp h),
      hnd.map (fun a b h => Subtype.ext (Subtype.mk.inj h)), hwalk_Y cY hw, ?_⟩
    change D.adj _ _
    rw [List.getLast_map, List.head_map]; exact hcl
  · -- `X = c.toFinset` where `c` is an induced cycle: walk backward around `c` from `x₀` to force `D.adj x₀ v.1`!
    have hlen2 : 2 ≤ c.length := dicycle_length_ge_two hc_cyc
    have hx₀_c : x₀ ∈ c := List.mem_toFinset.mp (hc_set.symm ▸ hx₀X)
    obtain ⟨i₀, hi₀, hc_i₀⟩ := List.mem_iff_getElem.mp hx₀_c
    -- Every `c[k] ∈ Y` forces `c[(k + c.length - 1) % c.length]` to satisfy `D.adj _ v.1` (hence `∈ Y`)!
    have hpred_v : ∀ (k : ℕ) (hk : k < c.length), c[k]'hk ∈ Y →
        D.adj (c[(k + c.length - 1) % c.length]'(Nat.mod_lt _ (by omega))) v.1 := by
      intro k hk hkY
      obtain ⟨z, hzX, hzk, hzv⟩ := hY_step (c[k]'hk) hkY
      have hz_c : z ∈ c := List.mem_toFinset.mp (hc_set.symm ▸ hzX)
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hz_c
      have hsucc := hc_ind m k hm hk hzk
      have hm_eq : m = (k + c.length - 1) % c.length := by
        by_cases hm1 : m + 1 < c.length
        · rw [Nat.mod_eq_of_lt hm1] at hsucc
          have : k + c.length - 1 = m + c.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
        · have hmlast : m = c.length - 1 := by omega
          have hmod0 : (m + 1) % c.length = 0 := by
            rw [show m + 1 = c.length by omega, Nat.mod_self]
          rw [hmod0] at hsucc
          subst hsucc
          simp [Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length), hmlast]
      have hge : c[(k + c.length - 1) % c.length]'(Nat.mod_lt _ (by omega)) = c[m]'hm := by
        congr 1; exact hm_eq.symm
      rwa [hge]
    -- By induction on `d = 1, 2, ..., c.length`, `D.adj c[(i₀ + d * (c.length - 1)) % c.length] v.1`!
    have hback : ∀ d : ℕ, 1 ≤ d →
        D.adj (c[(i₀ + d * (c.length - 1)) % c.length]'(Nat.mod_lt _ (by omega))) v.1 := by
      intro d hd
      induction d with
      | zero => omega
      | succ d ih =>
        by_cases hd0 : d = 0
        · subst hd0
          have h1 : (i₀ + 1 * (c.length - 1)) % c.length = (i₀ + c.length - 1) % c.length := by
            congr 1; omega
          have hge : c[(i₀ + 1 * (c.length - 1)) % c.length]'(Nat.mod_lt _ (by omega)) =
              c[(i₀ + c.length - 1) % c.length]'(Nat.mod_lt _ (by omega)) := by congr 1
          rw [hge]
          exact hpred_v i₀ hi₀ (hc_i₀.symm ▸ hx₀Y)
        · have hprev := ih (by omega)
          let idx := (i₀ + d * (c.length - 1)) % c.length
          have hidx_lt : idx < c.length := Nat.mod_lt _ (by omega)
          have hidx_Y : c[idx]'hidx_lt ∈ Y :=
            Finset.mem_filter.mpr ⟨hc_set ▸ List.mem_toFinset.mpr (List.getElem_mem hidx_lt), Or.inr hprev⟩
          have hstep := hpred_v idx hidx_lt hidx_Y
          have hmod_eq : (i₀ + (d + 1) * (c.length - 1)) % c.length =
              (idx + c.length - 1) % c.length := by
            dsimp only [idx]
            have h1 : (i₀ + (d + 1) * (c.length - 1)) % c.length =
                ((i₀ + d * (c.length - 1)) % c.length + (c.length - 1)) % c.length := by
              rw [Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.add_mod,
                  Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length)]
            rw [h1]
            congr 1; omega
          have hge : c[(i₀ + (d + 1) * (c.length - 1)) % c.length]'(Nat.mod_lt _ (by omega)) =
              c[(idx + c.length - 1) % c.length]'(Nat.mod_lt _ (by omega)) := by congr 1
          rwa [hge]
    have hfull := hback c.length (by omega)
    have hmod_full : (i₀ + c.length * (c.length - 1)) % c.length = i₀ := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi₀]
    have hge : c[(i₀ + c.length * (c.length - 1)) % c.length]'(Nat.mod_lt _ (by omega)) = c[i₀]'hi₀ := by
      congr 1
    rw [hge, hc_i₀] at hfull
    exact hori v.1 x₀ hvx₀ hfull

/-- **Arc-Dominated Three-Cycle Corollary (Corollary 5):**
In an oriented arc-dominated finite digraph, if `c₁` and `c₂` are vertex-disjoint directed cycles
with `c₂` induced and NO arc goes from `c₁` to `c₂`, then `D` contains `3` pairwise
vertex-disjoint directed cycles. -/
theorem arcDominated_three_disjoint_of_no_arc_to_induced {D : Digraph V}
    (hori : IsOriented D) (hdom : IsArcDominated D)
    {c₁ c₂ : List V} (hc₁ : IsDirCycle D c₁) (hc₂ : IsInducedDirCycle D c₂)
    (hdisj₁₂ : ∀ v, v ∈ c₁ → v ∉ c₂)
    (hnoarc : ∀ u ∈ c₁, ∀ v ∈ c₂, ¬ D.adj u v) :
    HasDisjointDirCycles D 3 := by
  let X := c₂.toFinset
  have hlen2 : 2 ≤ c₂.length := dicycle_length_ge_two hc₂.1
  -- Show `S := {v ∉ X | ∃ x ∈ X, D.adj v x}` is nonempty using arc dominance on `c₂[0] → c₂[1]`!
  have hSne : (Finset.univ.filter fun v : V => v ∉ X ∧ ∃ x ∈ X, D.adj v x).Nonempty := by
    have hwalk01 : ∀ (l : List V) (hl : 2 ≤ l.length), IsDirWalk D l → D.adj (l[0]'(by omega)) (l[1]'(by omega)) := by
      intro l hl hw
      cases l with
      | nil => simp at hl
      | cons a t =>
        cases t with
        | nil => simp at hl
        | cons b rest => exact hw.1
    have h01 : D.adj (c₂[0]'(by omega)) (c₂[1]'(by omega)) := hwalk01 c₂ hlen2 hc₂.1.choose_spec.2.1
    obtain ⟨w, hw0, hw1⟩ := hdom _ _ h01
    have hw_notX : w ∉ X := by
      intro hwX
      have hwc : w ∈ c₂ := List.mem_toFinset.mp hwX
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hwc
      have h0 := hc₂.2 k 0 hk (by omega) hw0
      have h1 := hc₂.2 k 1 hk (by omega) hw1
      omega
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_notX, c₂[0]'(by omega),
      List.mem_toFinset.mpr (List.getElem_mem (by omega)), hw0⟩⟩
  obtain ⟨c₃, hc₃, hc₃_prop⟩ := arcDominated_disjoint_cycle_of_acyclic_or_induced
    hori hdom X (Or.inr ⟨c₂, hc₂, rfl⟩) hSne
  refine ⟨![c₁, c₂, c₃], ?_, ?_⟩
  · intro i; fin_cases i
    · exact hc₁
    · exact hc₂.1
    · exact hc₃
  · intro i j hij v hvi hvj
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdisj₁₂ v hvi hvj
    · obtain ⟨_, x, hxX, hvx⟩ := hc₃_prop v hvj
      exact hnoarc v hvi x (List.mem_toFinset.mp hxX) hvx
    · exact hdisj₁₂ v hvj hvi
    · exact (hij rfl).elim
    · exact (hc₃_prop v hvj).1 (List.mem_toFinset.mpr hvi)
    · obtain ⟨_, x, hxX, hvx⟩ := hc₃_prop v hvi
      exact hnoarc v hvj x (List.mem_toFinset.mp hxX) hvx
    · exact (hc₃_prop v hvi).1 (List.mem_toFinset.mpr hvj)
    · exact (hij rfl).elim

end DirCyclePacking

end DATG.Core.SPaths
