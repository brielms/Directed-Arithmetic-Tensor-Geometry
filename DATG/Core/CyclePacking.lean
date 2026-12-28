/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.DPCG
import DATG.Core.GaloisResidual
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Antichain

/-!
# DATG.Core.CyclePacking — Menger, Sharp Fractional Cycle Packing, Karp Min Cycle Mean, Gallai–Milgram, & Ai–Yi Price Variance

Pure, maximum-generality directed-connectivity, fractional cycle-packing, tropical cycle-mean
duality, directed path-partition, and quantitative price-variance engine for Directed Arithmetic
Tensor Geometry (DATG) — zero conjecture-specific specialization:

1. **Directed Vertex Menger's Theorem (`directed_menger`):**
   Self-contained proof via Göring's (2000) short arc-deletion induction.
2. **Ai–Yi (Dec 2026) Sharp Fractional Directed-Cycle Price & Packing Theorems:**
   - Out-boundary submodularity (`outBoundary_submodular`) and positive closed-walk price bound
     (`closedWalk_price_ge_two`).
   - `ai_yi_cycle_price_ge_delta_add_one`, `ai_yi_fracFVS_ge`, and
     `ai_yi_fractional_cycle_packing_ge`: for every nonempty finite loopless digraph `D` with
     `δ^+(D) ≥ r ≥ 1`, `ν_cyc*(D) = τ_fvs*(D) ≥ (r + 1) / 2` (bridged directly to
     `DATG.Core.DPCG` minimax duality, with explicit attainment).
3. **General Structural Corollaries:**
   Fractional acyclic-cover floor (`frac_acyclic_cover_lower_bound`) and girth–out-degree bound
   (`girth_mul_minOutDeg_add_one_le`).
4. **Karp's Minimum Cycle Mean & Tropical Potential Duality (1978):**
   - Weak and strong Bellman–Ford potential–cycle duality (`weak_potential_cycle_duality`,
     `strong_potential_cycle_duality`).
   - Exact minimum cycle mean minimax theorem (`karp_min_cycle_mean_duality`), Karp's DP formula
     (`karp_min_cycle_mean_formula`), and the tropical Perron–Frobenius eigenvalue theorem on
     strongly connected digraphs (`tropical_perron_frobenius_eigenvalue`).
5. **Gallai–Milgram Theorem (1960), Rédei's Theorem (1934), & Dilworth's Theorem (1950):**
   - Strong Gallai–Milgram path-partition vs. independence duality (`gallai_milgram_strong`,
     `gallai_milgram_path_partition`), Rédei's Hamiltonian directed path theorem for semicomplete
     digraphs & tournaments (`redei_hamiltonian_path`), and Dilworth's finite-poset chain-partition
     theorem (`dilworth_chain_partition`).
6. **Ai–Yi (Dec 2026) Lemma 4.1 Quantitative Price-Variance Inequality, Weighted Second-Neighborhood Peeling (`1/100`), & Self-Bootstrapped Girth–Out-Degree Kernel:**
   - `ai_yi_quantitative_price_inequality`: `(1 / 2000) * Λ_z ≤ |z| - r` for `[0, 1]`-valued
     feasible cycle prices `z`, via elementary finite-partition integration of directed balls.
   - `weighted_c3Free_nonEdge_peeling_bound`: general weighted `C⃗₃`-free oriented non-edge peeling
     via `DATG.Core.GaloisResidual.exists_real_weighted_secondOutN_ge_outN`.
   - `ai_yi_quantitative_price_inequality_sharp`: `20×` sharpened unrestricted price-variance
     inequality `(1 / 100) * Λ_z ≤ |z| - r` for arbitrary `[0, 1]`-valued feasible cycle prices `z`.
   - `c3Free_outDeg_two_fifths` (`5 * r + 3 ≤ 2 * |V|`) and `c3Free_outDeg_golden_ratio`
     (`r ≤ ((3 - √5) / 2) * |V|`).
   - `girth_outDeg_selfBootstrap_kernel_general`, `girth_outDeg_selfBootstrap_kappa_bound`
     (`κ(q) = (6q - 19) / (25q) → 6/25`, `480×` over `1/2000`), and universal
     `girth_outDeg_38_25_bound` (`25 * q * r ≤ 38 * |V|` for all `q ≥ 2`).
-/

namespace DATG.Core.CyclePacking

open Finset
open scoped BigOperators Classical

section Primitives

open DATG.Core.Coverage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed arc set `A(D) ⊆ V × V` of a finite loopless digraph `D`. -/
noncomputable def arcSet (D : Digraph V) : Finset (V × V) :=
  Finset.univ.filter fun e => D.adj e.1 e.2

/-- Out-degree `d_D^+(v)` of vertex `v` in `D`. -/
noncomputable def outDeg (D : Digraph V) (v : V) : ℕ :=
  (Finset.univ.filter fun u => D.adj v u).card

/-- Directed walk predicate on vertex lists: consecutive vertices are joined by arcs of `D`. -/
def IsWalk {W : Type*} (D : Digraph W) : List W → Prop
  | [] => True
  | [_] => True
  | u :: v :: t => D.adj u v ∧ IsWalk D (v :: t)

/-- A simple directed cycle in `D`, represented as a nonempty duplicate-free vertex list `c`
forming a walk whose last vertex has an arc back to its first vertex. -/
def IsDirectedCycle {W : Type*} (D : Digraph W) (c : List W) : Prop :=
  ∃ (hne : c ≠ []), c.Nodup ∧ IsWalk D c ∧ D.adj (c.getLast hne) (c.head hne)

omit [DecidableEq V] in
lemma mem_arcSet {D : Digraph V} {e : V × V} : e ∈ arcSet D ↔ D.adj e.1 e.2 := by
  simp [arcSet]

/-- Arcs of a nonempty list treated as a cyclic sequence `(v₀→v₁, …, v_{k-1}→v₀)`. -/
private def cycleArcs {W : Type*} : List W → List (W × W)
  | [] => []
  | [v] => [(v, v)]
  | v :: u :: t =>
    let rec go (first : W) : List W → List (W × W)
      | [] => []
      | [last] => [(last, first)]
      | a :: b :: rest => (a, b) :: go first (b :: rest)
    go v (v :: u :: t)

private lemma cycleArcs_go_mem_iff_walk {W : Type*} (D : Digraph W) (first : W) :
    ∀ (l : List W) (hne : l ≠ []),
      (∀ e ∈ cycleArcs.go first l, D.adj e.1 e.2) ↔
        IsWalk D l ∧ D.adj (l.getLast hne) first
  | [], hne => (hne rfl).elim
  | [a], _ => by simp [cycleArcs.go, IsWalk]
  | a :: b :: rest, _ => by
    have ih := cycleArcs_go_mem_iff_walk D first (b :: rest) (List.cons_ne_nil _ _)
    simp only [cycleArcs.go, List.mem_cons, forall_eq_or_imp, IsWalk,
      List.getLast_cons (List.cons_ne_nil b rest)]
    rw [ih, and_assoc]

private lemma cycleArcs_subset_iff_cycle {W : Type*} [DecidableEq W]
    (D : Digraph W) {c : List W} (hne : c ≠ []) (hnd : c.Nodup) :
    (∀ e ∈ cycleArcs c, D.adj e.1 e.2) ↔ IsDirectedCycle D c := by
  cases c with
  | nil => exact (hne rfl).elim
  | cons v t =>
    cases t with
    | nil =>
      simp only [cycleArcs, List.mem_singleton, forall_eq, IsDirectedCycle, IsWalk,
        List.getLast_singleton, List.head_cons, hnd, true_and, exists_prop]
      exact ⟨fun h => (D.loopless v h).elim, fun ⟨_, h⟩ => (D.loopless v h).elim⟩
    | cons u rest =>
      change (∀ e ∈ cycleArcs.go v (v :: u :: rest), D.adj e.1 e.2) ↔ _
      rw [cycleArcs_go_mem_iff_walk D v (v :: u :: rest) (List.cons_ne_nil _ _)]
      constructor
      · rintro ⟨hw, hl⟩
        exact ⟨List.cons_ne_nil _ _, hnd, hw, hl⟩
      · rintro ⟨_, _, hw, hl⟩
        exact ⟨hw, hl⟩

private lemma exists_cycle_of_forall_outDeg_pos {W : Type*} [Fintype W] [DecidableEq W]
    (D : Digraph W) (H : Finset (W × W)) (hHsub : H ⊆ arcSet D)
    (hstep : ∀ u v : W, (u, v) ∈ H → ∃ w : W, (v, w) ∈ H) (hHne : H.Nonempty) :
    ∃ c : List W, IsDirectedCycle D c ∧ (cycleArcs c).toFinset ⊆ H := by
  obtain ⟨⟨u₀, v₀⟩, h0⟩ := hHne
  have hnext : ∀ v : W, (∃ u, (u, v) ∈ H) → ∃ w, (v, w) ∈ H := by
    rintro v ⟨u, huv⟩
    exact hstep u v huv
  let walk : ℕ → {v : W // ∃ u, (u, v) ∈ H} :=
    Nat.rec ⟨v₀, u₀, h0⟩ fun _ cur =>
      ⟨Classical.choose (hnext cur.1 cur.2), cur.1, Classical.choose_spec (hnext cur.1 cur.2)⟩
  have hwalk_arc : ∀ k : ℕ, ((walk k).1, (walk (k + 1)).1) ∈ H := fun k =>
    Classical.choose_spec (hnext (walk k).1 (walk k).2)
  have hrep : ∃ i j : Fin (Fintype.card W + 1), i < j ∧ (walk i.1).1 = (walk j.1).1 := by
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card W + 1) => (walk k.1).1) (by simp)
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨i, j, hij, heq⟩
    · exact ⟨j, i, hji, heq.symm⟩
  have hex_len : ∃ d : ℕ, 0 < d ∧ ∃ i : ℕ, (walk i).1 = (walk (i + d)).1 := by
    obtain ⟨i, j, hij, heq⟩ := hrep
    exact ⟨j.1 - i.1, Nat.sub_pos_of_lt hij, i.1, by rwa [Nat.add_sub_of_le (le_of_lt hij)]⟩
  let d := Nat.find hex_len
  have hd_spec : 0 < d ∧ ∃ i : ℕ, (walk i).1 = (walk (i + d)).1 := Nat.find_spec hex_len
  have hd_pos : 0 < d := hd_spec.1
  obtain ⟨i, hi_eq⟩ := hd_spec.2
  let c : List W := (List.range d).map fun k => (walk (i + k)).1
  have hc_len : c.length = d := by simp [c]
  have hc_ne : c ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [hc_len] at this
    omega
  have hc_nd : c.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    apply Fin.ext
    dsimp only
    simp only [c, List.getElem_map, List.getElem_range] at heq
    by_contra hab
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha heq.symm (Ne.symm hab) (by omega)
    have hdiff_pos : 0 < b - a := Nat.sub_pos_of_lt hlt
    have hb_lt_d : b < d := hc_len ▸ hb
    have hdiff_lt : b - a < d := by omega
    have hmin := Nat.find_min hex_len hdiff_lt
    apply hmin
    refine ⟨hdiff_pos, i + a, ?_⟩
    have : i + a + (b - a) = i + b := by omega
    rw [this]
    exact heq
  have harcs_sub : ∀ e ∈ cycleArcs c, e ∈ H := by
    have hgo : ∀ (m : ℕ) (hm : m ≤ d) (hmp : 0 < m),
        ∀ e ∈ cycleArcs.go (walk i).1 ((List.range m).map fun k => (walk (i + (d - m) + k)).1),
          e ∈ H := by
      intro m
      induction m with
      | zero => intro _ hmp; omega
      | succ m ih =>
        intro hm _
        cases m with
        | zero =>
          intro e he
          have hidx0 : i + (d - 1) + 0 = i + (d - 1) := by omega
          rw [List.range_one, List.map_singleton, hidx0] at he
          simp only [cycleArcs.go, List.mem_singleton] at he
          subst he
          have hlast : i + (d - 1) + 1 = i + d := by omega
          rw [hi_eq, ← hlast]
          exact hwalk_arc (i + (d - 1))
        | succ m' =>
          have hr : List.range (m' + 2) = 0 :: (List.range (m' + 1)).map (· + 1) := by
            simp [List.range_succ_eq_map]
          have hmap : ((List.range (m' + 2)).map fun k => (walk (i + (d - (m' + 2)) + k)).1) =
              (walk (i + (d - (m' + 2)))).1 ::
                ((List.range (m' + 1)).map fun k => (walk (i + (d - (m' + 1)) + k)).1) := by
            rw [hr, List.map_cons, List.map_map]
            simp only [add_zero]
            congr 1
            refine List.map_congr_left fun k _ => ?_
            have : i + (d - (m' + 2)) + (k + 1) = i + (d - (m' + 1)) + k := by omega
            simp [Function.comp, this]
          rw [hmap]
          have hmap2 : ∃ b rest,
              ((List.range (m' + 1)).map fun k => (walk (i + (d - (m' + 1)) + k)).1) = b :: rest ∧
              b = (walk (i + (d - (m' + 1)))).1 := by
            rw [List.range_succ_eq_map, List.map_cons]
            exact ⟨_, _, rfl, by simp⟩
          rcases hmap2 with ⟨b, rest, hbr, rfl⟩
          rw [hbr]
          intro e he
          simp only [cycleArcs.go, List.mem_cons] at he
          rcases he with rfl | he'
          · have : i + (d - (m' + 2)) + 1 = i + (d - (m' + 1)) := by omega
            rw [← this]
            exact hwalk_arc (i + (d - (m' + 2)))
          · rw [← hbr] at he'
            exact ih (by omega) (Nat.succ_pos m') e he'
    cases hd : d with
    | zero => omega
    | succ d' =>
      cases d' with
      | zero =>
        rw [hd] at hi_eq
        have hloop := hwalk_arc i
        rw [← hi_eq] at hloop
        exact (D.loopless _ (mem_arcSet.mp (hHsub hloop))).elim
      | succ d'' =>
        have hcc : c = (walk i).1 :: (walk (i + 1)).1 ::
            ((List.range d'').map fun k => (walk (i + (k + 2))).1) := by
          simp only [c, hd]
          rw [List.range_succ_eq_map, List.map_cons, List.range_succ_eq_map, List.map_cons,
            List.map_cons, List.map_map, List.map_map]
          simp only [add_zero, Function.comp_def]
        intro e he
        have hgo' := hgo d le_rfl hd_pos
        have hsub0 : d - d = 0 := Nat.sub_self d
        simp only [hsub0, add_zero] at hgo'
        have hceq : cycleArcs c = cycleArcs.go (walk i).1 c := by
          rw [hcc]
          rfl
        rw [hceq] at he
        exact hgo' e he
  have hcyc : IsDirectedCycle D c := by
    rw [← cycleArcs_subset_iff_cycle D hc_ne hc_nd]
    intro e he
    exact mem_arcSet.mp (hHsub (harcs_sub e he))
  refine ⟨c, hcyc, fun e he => harcs_sub e (List.mem_toFinset.mp he)⟩


end Primitives

/-! ## Section 3: Directed Vertex Menger's Theorem & Sharp Fractional Cycle Packing (Ai–Yi Dec 2026) -/

section FractionalCyclePacking

open DATG.Core.Coverage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed `(A, B)`-walk: nonempty directed walk starting in `A` and ending in `B`. -/
def IsABWalk (D : Digraph V) (A B : Finset V) (p : List V) : Prop :=
  ∃ hne : p ≠ [], IsWalk D p ∧ p.head hne ∈ A ∧ p.getLast hne ∈ B

/-- Simple directed `(A, B)`-path: duplicate-free directed `(A, B)`-walk. -/
def IsABPath (D : Digraph V) (A B : Finset V) (p : List V) : Prop :=
  ∃ hne : p ≠ [], p.Nodup ∧ IsWalk D p ∧ p.head hne ∈ A ∧ p.getLast hne ∈ B

/-- Vertex separator from `A` to `B` in `D`: meets every simple `(A, B)`-path. -/
def IsABSeparator (D : Digraph V) (A B W : Finset V) : Prop :=
  ∀ p : List V, IsABPath D A B p → ∃ v ∈ p, v ∈ W

/-- Vertex-disjoint linkage of size `ℓ` from `A` to `B` in `D`. -/
def IsLinkage (D : Digraph V) (A B : Finset V) (ℓ : ℕ) (L : Fin ℓ → List V) : Prop :=
  (∀ i : Fin ℓ, IsABPath D A B (L i)) ∧
  ∀ i j : Fin ℓ, i ≠ j → ∀ v : V, v ∈ L i → v ∉ L j

/-- Nonnegative cycle-price vector (`z(C) ≥ 2` on every simple directed cycle `C`). -/
def IsFeasibleCyclePrice (D : Digraph V) (z : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ z v) ∧ ∀ c : List V, IsDirectedCycle D c → (2 : ℝ) ≤ (c.map z).sum

/-- Fractional feedback vertex set (`x ≥ 0`, `∑_{v ∈ C} x_v ≥ 1` on every simple directed cycle `C`). -/
def IsFracFVS (D : Digraph V) (x : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ x v) ∧ ∀ c : List V, IsDirectedCycle D c → (1 : ℝ) ≤ ∑ v ∈ c.toFinset, x v

/-- Vertex sets supporting a simple directed cycle in `D`. -/
def CycleSet (D : Digraph V) : Type _ :=
  {S : Finset V // ∃ c : List V, IsDirectedCycle D c ∧ c.toFinset = S}

noncomputable instance instFintypeCycleSet (D : Digraph V) : Fintype (CycleSet D) :=
  Subtype.fintype _

/-- Cycle–vertex incidence matrix for `DATG.Core.DPCG` minimax duality. -/
noncomputable def cycleIncidence (D : Digraph V) (C : CycleSet D) (v : V) : ℝ :=
  if v ∈ C.1 then 1 else 0

/-- Fractional directed-cycle packing: nonnegative cycle weights summing to `≤ 1` at each vertex. -/
def IsFracCyclePacking (D : Digraph V) (y : CycleSet D → ℝ) : Prop :=
  (∀ C : CycleSet D, 0 ≤ y C) ∧
  ∀ v : V, (∑ C : CycleSet D, if v ∈ C.1 then y C else 0) ≤ 1

/-- Fractional feedback vertex set number `τ_fvs*(D)` via `DATG.Core.DPCG.tauStar`. -/
noncomputable def tauFvsStar (D : Digraph V) : ℝ :=
  DATG.Core.DPCG.tauStar (cycleIncidence D)

/-- Fractional directed-cycle packing number `ν_cyc*(D)` via `DATG.Core.DPCG.nuStar`. -/
noncomputable def nuCycStar (D : Digraph V) : ℝ :=
  DATG.Core.DPCG.nuStar (cycleIncidence D)

/-- External out-boundary `∂^+ Y = N^+(Y) \ Y`. -/
noncomputable def outBoundary (D : Digraph V) (Y : Finset V) : Finset V :=
  D.outN Y \ Y

/-! ### Elementary Walk & Path Surgery Lemmas -/

omit [Fintype V] [DecidableEq V] in
private lemma isWalk_mono {D₁ D₂ : Digraph V} (h : ∀ u v, D₁.adj u v → D₂.adj u v) :
    ∀ {p : List V}, IsWalk D₁ p → IsWalk D₂ p
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, hw => ⟨h _ _ hw.1, isWalk_mono h hw.2⟩

omit [Fintype V] [DecidableEq V] in
private lemma isWalk_append_arc {D : Digraph V} :
    ∀ {p q : List V} (hp : p ≠ []) (hq : q ≠ []),
      IsWalk D p → IsWalk D q → D.adj (p.getLast hp) (q.head hq) → IsWalk D (p ++ q)
  | [], _, hp, _, _, _, _ => (hp rfl).elim
  | [_], _ :: _, _, _, _, hq, hadj => ⟨hadj, hq⟩
  | _ :: b :: r, q, _, hq, hp, hqW, hadj => by
    have ih := isWalk_append_arc (List.cons_ne_nil b r) hq hp.2 hqW
      (by simpa [List.getLast_cons (List.cons_ne_nil b r)] using hadj)
    exact ⟨hp.1, ih⟩

omit [Fintype V] [DecidableEq V] in
private lemma isWalk_dropLast_append {D : Digraph V} :
    ∀ {p q : List V} (hp : p ≠ []) (hq : q ≠ []),
      IsWalk D p → IsWalk D q → p.getLast hp = q.head hq → IsWalk D (p.dropLast ++ q)
  | [], _, hp, _, _, _, _ => (hp rfl).elim
  | [_], _, _, _, _, hqW, _ => by simpa using hqW
  | a :: b :: r, q, _, hq, hpW, hqW, heq => by
    have hdrop : (a :: b :: r).dropLast = a :: (b :: r).dropLast := rfl
    rw [hdrop, List.cons_append]
    have ih := isWalk_dropLast_append (List.cons_ne_nil b r) hq hpW.2 hqW
      (by simpa [List.getLast_cons (List.cons_ne_nil b r)] using heq)
    cases hbr : (b :: r).dropLast with
    | nil =>
      cases r with
      | nil =>
        cases q with
        | nil => exact (hq rfl).elim
        | cons q0 qt =>
          simp only [List.getLast_cons (List.cons_ne_nil b []), List.getLast_singleton,
            List.head_cons] at heq
          rw [List.nil_append, ← heq]
          exact ⟨hpW.1, by simpa [heq] using hqW⟩
      | cons c r' => simp at hbr
    | cons x xs =>
      have hx : x = b := by
        cases r with
        | nil => simp at hbr
        | cons c r' =>
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil c r'), List.cons.injEq] at hbr
          exact hbr.1.symm
      rw [hx, List.cons_append]
      exact ⟨hpW.1, by simpa [hbr, hx] using ih⟩

omit [Fintype V] [DecidableEq V] in
private lemma head_dropLast_append {p q : List V} (hp : p ≠ []) (hq : q ≠ [])
    (heq : p.getLast hp = q.head hq) :
    (p.dropLast ++ q).head (List.append_ne_nil_of_right_ne_nil _ hq) = p.head hp := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons a t =>
    cases t with
    | nil =>
      simp only [List.dropLast_singleton, List.nil_append, List.head_cons]
      simp only [List.getLast_singleton] at heq
      exact heq.symm
    | cons b r =>
      simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b r)]

omit [Fintype V] [DecidableEq V] in
private lemma getLast_dropLast_append {p q : List V} (hq : q ≠ []) :
    (p.dropLast ++ q).getLast (List.append_ne_nil_of_right_ne_nil _ hq) = q.getLast hq :=
  List.getLast_append_of_ne_nil _ hq

omit [Fintype V] [DecidableEq V] in
private lemma mem_dropLast_append_iff {p q : List V} (hp : p ≠ []) (hq : q ≠ [])
    (heq : p.getLast hp = q.head hq) (v : V) :
    v ∈ p.dropLast ++ q ↔ v ∈ p ∨ v ∈ q := by
  rw [List.mem_append]
  constructor
  · rintro (h | h)
    · exact Or.inl (List.dropLast_subset _ h)
    · exact Or.inr h
  · rintro (h | h)
    · have hsplit := List.dropLast_append_getLast hp
      rw [← hsplit, List.mem_append, List.mem_singleton] at h
      rcases h with hd | rfl
      · exact Or.inl hd
      · exact Or.inr (heq ▸ List.head_mem hq)
    · exact Or.inr h

omit [Fintype V] [DecidableEq V] in
private lemma nodup_dropLast_append {p q : List V} (hp : p ≠ []) (hq : q ≠ [])
    (hpnd : p.Nodup) (hqnd : q.Nodup) (heq : p.getLast hp = q.head hq)
    (hinter : ∀ v, v ∈ p → v ∈ q → v = q.head hq) :
    (p.dropLast ++ q).Nodup := by
  rw [List.nodup_append]
  refine ⟨hpnd.sublist (List.dropLast_sublist p), hqnd, ?_⟩
  intro a ha b hb hab
  subst hab
  have ha_p : a ∈ p := List.dropLast_subset _ ha
  have ha_eq : a = p.getLast hp := (hinter a ha_p hb).trans heq.symm
  have hsplit := List.dropLast_append_getLast hp
  rw [← hsplit, List.nodup_append] at hpnd
  exact hpnd.2.2 a ha (p.getLast hp) (List.mem_singleton_self _) ha_eq

omit [Fintype V] [DecidableEq V] in
private lemma exists_dup_split :
    ∀ {l : List V}, ¬ l.Nodup → ∃ l₁ a l₂ l₃, l = l₁ ++ a :: l₂ ++ a :: l₃
  | [], h => (h List.nodup_nil).elim
  | x :: t, h => by
    rw [List.nodup_cons] at h
    by_cases hxt : x ∈ t
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hxt
      exact ⟨[], x, l₂, l₃, by simp⟩
    · have ht : ¬ t.Nodup := fun htnd => h ⟨hxt, htnd⟩
      obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split ht
      exact ⟨x :: l₁, a, l₂, l₃, by simp⟩

omit [Fintype V] [DecidableEq V] in
private lemma isWalk_of_append_left {D : Digraph V} :
    ∀ {l₁ l₂ : List V}, IsWalk D (l₁ ++ l₂) → IsWalk D l₁
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: _ :: _, _, hw => ⟨hw.1, isWalk_of_append_left hw.2⟩

omit [Fintype V] [DecidableEq V] in
private lemma isWalk_of_append_right {D : Digraph V} :
    ∀ {l₁ l₂ : List V}, IsWalk D (l₁ ++ l₂) → IsWalk D l₂
  | [], _, hw => hw
  | [_], [], _ => trivial
  | [_], _ :: _, hw => hw.2
  | _ :: b :: t, l₂, hw => isWalk_of_append_right (l₁ := b :: t) (l₂ := l₂) hw.2

omit [Fintype V] [DecidableEq V] in
private lemma isWalk_remove_loop {D : Digraph V} {l₁ l₂ l₃ : List V} {a : V}
    (hw : IsWalk D (l₁ ++ a :: l₂ ++ a :: l₃)) :
    IsWalk D (l₁ ++ a :: l₃) := by
  have h1 : IsWalk D (l₁ ++ [a]) := by
    have : l₁ ++ a :: l₂ ++ a :: l₃ = (l₁ ++ [a]) ++ (l₂ ++ a :: l₃) := by simp
    rw [this] at hw
    exact isWalk_of_append_left hw
  have h2 : IsWalk D (a :: l₃) := by
    have : l₁ ++ a :: l₂ ++ a :: l₃ = (l₁ ++ a :: l₂) ++ (a :: l₃) := by simp
    rw [this] at hw
    exact isWalk_of_append_right hw
  have hres := isWalk_dropLast_append (p := l₁ ++ [a]) (q := a :: l₃)
    (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    (List.cons_ne_nil _ _) h1 h2 (by simp)
  simpa using hres

omit [Fintype V] [DecidableEq V] in
private lemma abPath_of_abWalk {D : Digraph V} {A B : Finset V} {w : List V}
    (hw : IsABWalk D A B w) :
    ∃ p : List V, IsABPath D A B p ∧ ∀ v ∈ p, v ∈ w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases hw with ⟨hne, hwalk, hhead, hlast⟩
    by_cases hnd : w.Nodup
    · exact ⟨w, ⟨hne, hnd, hwalk, hhead, hlast⟩, fun _ h => h⟩
    · obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split hnd
      let w' : List V := l₁ ++ a :: l₃
      have hw'_len : w'.length < n := by
        rw [← hn]
        simp only [w', List.length_append, List.length_cons]
        omega
      have hw'_ne : w' ≠ [] := by simp [w']
      have hw'_walk : IsWalk D w' := isWalk_remove_loop hwalk
      have hw'_head : w'.head hw'_ne ∈ A := by
        cases l₁ with
        | nil => simpa [w'] using hhead
        | cons x xs => simpa [w'] using hhead
      have hw'_last : w'.getLast hw'_ne ∈ B := by
        have h1 : (l₁ ++ a :: l₂ ++ a :: l₃).getLast hne = (a :: l₃).getLast (List.cons_ne_nil _ _) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
        have h2 : w'.getLast hw'_ne = (a :: l₃).getLast (List.cons_ne_nil _ _) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
        rw [h2, ← h1]
        exact hlast
      obtain ⟨p, hp, hpsub⟩ := ih w'.length hw'_len ⟨hw'_ne, hw'_walk, hw'_head, hw'_last⟩ rfl
      refine ⟨p, hp, fun v hv => ?_⟩
      have hv' := hpsub v hv
      simp only [w', List.mem_append, List.mem_cons] at hv' ⊢
      tauto

omit [Fintype V] [DecidableEq V] in
private lemma isWalk_prefix_to_mem {D : Digraph V} :
    ∀ {p : List V} (hp : p ≠ []), IsWalk D p → ∀ {x : V}, x ∈ p →
      ∃ p₁ : List V, ∃ hp₁ : p₁ ≠ [], p₁ <+: p ∧ IsWalk D p₁ ∧ p₁.head hp₁ = p.head hp ∧
        p₁.getLast hp₁ = x ∧ ∀ v ∈ p₁, v ∈ p
  | [], hp, _, _, _ => (hp rfl).elim
  | a :: t, _, hw, x, hx => by
    by_cases hax : a = x
    · subst hax
      exact ⟨[a], List.cons_ne_nil _ _, ⟨t, rfl⟩, trivial, rfl, rfl, fun v hv => by
        simp only [List.mem_singleton] at hv; simp [hv]⟩
    · have hxt : x ∈ t := by
        simp only [List.mem_cons] at hx
        exact hx.resolve_left (Ne.symm hax)
      cases t with
      | nil => simp at hxt
      | cons b rest =>
        obtain ⟨p₁, hp₁, hpref, hp₁w, hp₁h, hp₁l, hp₁sub⟩ :=
          isWalk_prefix_to_mem (List.cons_ne_nil b rest) hw.2 hxt
        rcases hpref with ⟨r, hr⟩
        refine ⟨a :: p₁, List.cons_ne_nil _ _, ⟨r, by simp [hr]⟩, ?_, rfl,
          by simp [List.getLast_cons hp₁, hp₁l], ?_⟩
        · cases p₁ with
          | nil => exact (hp₁ rfl).elim
          | cons y ys =>
            simp only [List.head_cons] at hp₁h
            subst hp₁h
            exact ⟨hw.1, hp₁w⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hp₁sub v hv')

omit [Fintype V] [DecidableEq V] in
private lemma isWalk_suffix_from_mem {D : Digraph V} :
    ∀ {p : List V} (hp : p ≠ []), IsWalk D p → ∀ {x : V}, x ∈ p →
      ∃ p₂ : List V, ∃ hp₂ : p₂ ≠ [], p₂ <:+ p ∧ IsWalk D p₂ ∧ p₂.head hp₂ = x ∧
        p₂.getLast hp₂ = p.getLast hp ∧ ∀ v ∈ p₂, v ∈ p
  | [], hp, _, _, _ => (hp rfl).elim
  | a :: t, _, hw, x, hx => by
    by_cases hax : a = x
    · subst hax
      exact ⟨a :: t, List.cons_ne_nil _ _, ⟨[], rfl⟩, hw, rfl, rfl, fun _ h => h⟩
    · have hxt : x ∈ t := by
        simp only [List.mem_cons] at hx
        exact hx.resolve_left (Ne.symm hax)
      cases t with
      | nil => simp at hxt
      | cons b rest =>
        obtain ⟨p₂, hp₂, hsuff, hp₂w, hp₂h, hp₂l, hp₂sub⟩ :=
          isWalk_suffix_from_mem (List.cons_ne_nil b rest) hw.2 hxt
        rcases hsuff with ⟨l, hl⟩
        refine ⟨p₂, hp₂, ⟨a :: l, by simp [hl]⟩, hp₂w, hp₂h, ?_,
          fun v hv => List.mem_cons_of_mem a (hp₂sub v hv)⟩
        simpa [List.getLast_cons (List.cons_ne_nil b rest)] using hp₂l

omit [Fintype V] in
/-- Every directed walk meeting `S` has a prefix whose only vertex in `S` is its endpoint. -/
private lemma first_hit_prefix {D : Digraph V} (S : Finset V) :
    ∀ {p : List V} (hp : p ≠ []), IsWalk D p → (∃ x ∈ p, x ∈ S) →
      ∃ p₁ : List V, ∃ hp₁ : p₁ ≠ [],
        IsWalk D p₁ ∧ p₁.head hp₁ = p.head hp ∧ p₁.getLast hp₁ ∈ S ∧
        (∀ v ∈ p₁.dropLast, v ∉ S) ∧ (∀ v ∈ p₁, v ∈ p)
  | [], hp, _, _ => (hp rfl).elim
  | a :: t, _, hw, hhit => by
    by_cases haS : a ∈ S
    · exact ⟨[a], List.cons_ne_nil _ _, trivial, rfl, haS, by simp, fun v hv => by
        simp only [List.mem_singleton] at hv; simp [hv]⟩
    · have hhit_t : ∃ x ∈ t, x ∈ S := by
        rcases hhit with ⟨x, hx, hxS⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxt
        · exact (haS hxS).elim
        · exact ⟨x, hxt, hxS⟩
      cases t with
      | nil => rcases hhit_t with ⟨x, hx, _⟩; simp at hx
      | cons b rest =>
        obtain ⟨p₁, hp₁, hp₁w, hp₁h, hp₁l, hp₁drop, hp₁sub⟩ :=
          first_hit_prefix S (List.cons_ne_nil b rest) hw.2 hhit_t
        refine ⟨a :: p₁, List.cons_ne_nil _ _, ?_, rfl,
          by simpa [List.getLast_cons hp₁] using hp₁l, ?_, ?_⟩
        · cases p₁ with
          | nil => exact (hp₁ rfl).elim
          | cons y ys =>
            simp only [List.head_cons] at hp₁h
            subst hp₁h
            exact ⟨hw.1, hp₁w⟩
        · intro v hv
          rw [List.dropLast_cons_of_ne_nil hp₁, List.mem_cons] at hv
          rcases hv with rfl | hv'
          · exact haS
          · exact hp₁drop v hv'
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hp₁sub v hv')

omit [Fintype V] in
/-- Every directed walk meeting `S` has a suffix whose only vertex in `S` is its start. -/
private lemma last_hit_suffix {D : Digraph V} (S : Finset V) :
    ∀ {p : List V} (hp : p ≠ []), IsWalk D p → (∃ x ∈ p, x ∈ S) →
      ∃ p₂ : List V, ∃ hp₂ : p₂ ≠ [],
        IsWalk D p₂ ∧ p₂.head hp₂ ∈ S ∧ p₂.getLast hp₂ = p.getLast hp ∧
        (∀ v ∈ p₂.tail, v ∉ S) ∧ (∀ v ∈ p₂, v ∈ p)
  | [], hp, _, _ => (hp rfl).elim
  | a :: t, _, hw, hhit => by
    by_cases hhit_t : ∃ x ∈ t, x ∈ S
    · cases t with
      | nil => rcases hhit_t with ⟨x, hx, _⟩; simp at hx
      | cons b rest =>
        obtain ⟨p₂, hp₂, hp₂w, hp₂h, hp₂l, hp₂tail, hp₂sub⟩ :=
          last_hit_suffix S (List.cons_ne_nil b rest) hw.2 hhit_t
        refine ⟨p₂, hp₂, hp₂w, hp₂h,
          by simpa [List.getLast_cons (List.cons_ne_nil b rest)] using hp₂l,
          hp₂tail, fun v hv => List.mem_cons_of_mem a (hp₂sub v hv)⟩
    · have haS : a ∈ S := by
        rcases hhit with ⟨x, hx, hxS⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxt
        · exact hxS
        · exact (hhit_t ⟨x, hxt, hxS⟩).elim
      refine ⟨a :: t, List.cons_ne_nil _ _, hw, haS, rfl, ?_, fun _ h => h⟩
      intro v hv hvS
      exact hhit_t ⟨v, hv, hvS⟩

/-- Single-arc deletion `D - (u, v)`. -/
private def delArc (D : Digraph V) (u v : V) : Digraph V where
  adj x y := D.adj x y ∧ ¬ (x = u ∧ y = v)
  loopless x h := D.loopless x h.1

omit [Fintype V] [DecidableEq V] in
private lemma isWalk_delArc_of_fst_ne {D : Digraph V} {u v : V} :
    ∀ {p : List V}, IsWalk D p → (∀ x ∈ p.dropLast, x ≠ u) → IsWalk (delArc D u v) p
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: rest, hw, hne => by
    have ha : a ≠ u := hne a (by simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rest)])
    have hrest : ∀ x ∈ (b :: rest).dropLast, x ≠ u := fun x hx =>
      hne x (by rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rest)]; exact List.mem_cons_of_mem a hx)
    exact ⟨⟨hw.1, fun h => ha h.1⟩, isWalk_delArc_of_fst_ne hw.2 hrest⟩

omit [Fintype V] [DecidableEq V] in
private lemma isWalk_delArc_of_snd_ne {D : Digraph V} {u v : V} :
    ∀ {p : List V}, IsWalk D p → (∀ y ∈ p.tail, y ≠ v) → IsWalk (delArc D u v) p
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: rest, hw, hne => by
    have hb : b ≠ v := hne b (by simp)
    have hrest : ∀ y ∈ (b :: rest).tail, y ≠ v := fun y hy =>
      hne y (List.mem_cons_of_mem b hy)
    exact ⟨⟨hw.1, fun h => hb h.2⟩, isWalk_delArc_of_snd_ne hw.2 hrest⟩

omit [Fintype V] [DecidableEq V] in
private lemma mem_of_walk_not_delArc {D : Digraph V} {u v : V} :
    ∀ {p : List V}, IsWalk D p → ¬ IsWalk (delArc D u v) p → u ∈ p ∧ v ∈ p
  | [], _, h => (h trivial).elim
  | [_], _, h => (h trivial).elim
  | a :: b :: rest, hw, h => by
    by_cases hab : a = u ∧ b = v
    · exact ⟨by simp [hab.1], by simp [hab.2]⟩
    · have hrest : ¬ IsWalk (delArc D u v) (b :: rest) := fun h' => h ⟨⟨hw.1, hab⟩, h'⟩
      obtain ⟨hu, hv⟩ := mem_of_walk_not_delArc hw.2 hrest
      exact ⟨List.mem_cons_of_mem a hu, List.mem_cons_of_mem a hv⟩

omit [DecidableEq V] in
/-- **Directed Vertex Menger's Theorem (Göring 2000 short arc-deletion proof):**
In any finite loopless digraph `D`, if every vertex separator from `A` to `B` has size at least `ℓ`,
then there exist `ℓ` pairwise vertex-disjoint simple `(A, B)`-paths. -/
theorem directed_menger (D : Digraph V) (A B : Finset V) (ℓ : ℕ)
    (hsep : ∀ W : Finset V, IsABSeparator D A B W → ℓ ≤ W.card) :
    ∃ L : Fin ℓ → List V, IsLinkage D A B ℓ L := by
  induction hm : (arcSet D).card using Nat.strong_induction_on generalizing D A B ℓ with
  | _ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hnoarc : ∀ x y : V, ¬ D.adj x y := by
        intro x y hxy
        have hmem : (x, y) ∈ arcSet D := mem_arcSet.mpr hxy
        have hpos : 0 < (arcSet D).card := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      have hABsep : IsABSeparator D A B (A ∩ B) := by
        rintro p ⟨hne, _, hwalk, hhead, hlast⟩
        cases p with
        | nil => exact (hne rfl).elim
        | cons a t =>
          cases t with
          | nil =>
            simp only [List.head_cons, List.getLast_singleton] at hhead hlast
            exact ⟨a, List.mem_cons_self, Finset.mem_inter.mpr ⟨hhead, hlast⟩⟩
          | cons b rest => exact (hnoarc a b hwalk.1).elim
      have hcard : ℓ ≤ (A ∩ B).card := hsep (A ∩ B) hABsep
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
      let e : Fin ℓ ≃ {x : V // x ∈ T} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
      refine ⟨fun i => [(e i).1], ?_, ?_⟩
      · intro i
        have hmem := hTsub (e i).2
        rw [Finset.mem_inter] at hmem
        exact ⟨List.cons_ne_nil _ _, List.nodup_singleton _, trivial, hmem.1, hmem.2⟩
      · intro i j hij v hvi hvj
        simp only [List.mem_singleton] at hvi hvj
        apply hij
        exact e.injective (Subtype.ext (hvi.symm.trans hvj))
    · have hne_arcs : (arcSet D).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨⟨u, v⟩, huv_mem⟩ := hne_arcs
      have huv : D.adj u v := mem_arcSet.mp huv_mem
      let D' : Digraph V := delArc D u v
      have hD'_sub : ∀ x y, D'.adj x y → D.adj x y := fun _ _ h => h.1
      have hD'_arcs : arcSet D' = (arcSet D).erase (u, v) := by
        ext ⟨x, y⟩
        simp [arcSet, D', delArc, and_comm]
      have hD'_card : (arcSet D').card < m := by
        rw [hD'_arcs, Finset.card_erase_of_mem huv_mem, hm]
        omega
      by_cases hsep' : ∀ W : Finset V, IsABSeparator D' A B W → ℓ ≤ W.card
      · obtain ⟨L, hLpaths, hLdisj⟩ := ih (arcSet D').card hD'_card D' A B ℓ hsep' rfl
        refine ⟨L, fun i => ?_, hLdisj⟩
        rcases hLpaths i with ⟨hne, hnd, hw, hh, hl⟩
        exact ⟨hne, hnd, isWalk_mono hD'_sub hw, hh, hl⟩
      · push Not at hsep'
        obtain ⟨S, hSsep', hScard_lt⟩ := hsep'
        have hS1_sep : IsABSeparator D A B (insert u S) := by
          rintro p ⟨hne, _, hwalk, hhead, hlast⟩
          by_cases hw' : IsWalk D' p
          · obtain ⟨x, hxp, hxS⟩ := hSsep' p ⟨hne, ‹_›, hw', hhead, hlast⟩
            exact ⟨x, hxp, Finset.mem_insert_of_mem hxS⟩
          · obtain ⟨hu, _⟩ := mem_of_walk_not_delArc hwalk hw'
            exact ⟨u, hu, Finset.mem_insert_self u S⟩
        have hS2_sep : IsABSeparator D A B (insert v S) := by
          rintro p ⟨hne, _, hwalk, hhead, hlast⟩
          by_cases hw' : IsWalk D' p
          · obtain ⟨x, hxp, hxS⟩ := hSsep' p ⟨hne, ‹_›, hw', hhead, hlast⟩
            exact ⟨x, hxp, Finset.mem_insert_of_mem hxS⟩
          · obtain ⟨_, hv⟩ := mem_of_walk_not_delArc hwalk hw'
            exact ⟨v, hv, Finset.mem_insert_self v S⟩
        have hS1_ge : ℓ ≤ (insert u S).card := hsep (insert u S) hS1_sep
        have hS2_ge : ℓ ≤ (insert v S).card := hsep (insert v S) hS2_sep
        have huS : u ∉ S := by
          intro h
          rw [Finset.insert_eq_of_mem h] at hS1_ge
          omega
        have hvS : v ∉ S := by
          intro h
          rw [Finset.insert_eq_of_mem h] at hS2_ge
          omega
        have hScard_eq : S.card + 1 = ℓ := by
          have := Finset.card_insert_of_notMem huS
          omega
        let S₁ : Finset V := insert u S
        let S₂ : Finset V := insert v S
        have hS1_card : S₁.card = ℓ := by rw [Finset.card_insert_of_notMem huS, hScard_eq]
        have hS2_card : S₂.card = ℓ := by rw [Finset.card_insert_of_notMem hvS, hScard_eq]
        -- Claim 1: every `(A, S₁)`-separator in `D'` has size `≥ ℓ`.
        have hsep1 : ∀ W : Finset V, IsABSeparator D' A S₁ W → ℓ ≤ W.card := by
          intro W hW
          apply hsep W
          rintro p ⟨hne, _, hwalk, hhead, hlast⟩
          have hhit : ∃ x ∈ p, x ∈ S₁ := hS1_sep p ⟨hne, ‹_›, hwalk, hhead, hlast⟩
          obtain ⟨p₁, hp₁, hp₁w, hp₁h, hp₁l, hp₁drop, hp₁sub⟩ := first_hit_prefix S₁ hne hwalk hhit
          have hp₁w' : IsWalk D' p₁ :=
            isWalk_delArc_of_fst_ne hp₁w (fun x hx hxu => hp₁drop x hx (hxu ▸ Finset.mem_insert_self u S))
          obtain ⟨q, hq, hqsub⟩ := abPath_of_abWalk ⟨hp₁, hp₁w', hp₁h.symm ▸ hhead, hp₁l⟩
          obtain ⟨w, hwq, hwW⟩ := hW q hq
          exact ⟨w, hp₁sub w (hqsub w hwq), hwW⟩
        -- Claim 2: every `(S₂, B)`-separator in `D'` has size `≥ ℓ`.
        have hsep2 : ∀ W : Finset V, IsABSeparator D' S₂ B W → ℓ ≤ W.card := by
          intro W hW
          apply hsep W
          rintro p ⟨hne, _, hwalk, hhead, hlast⟩
          have hhit : ∃ x ∈ p, x ∈ S₂ := hS2_sep p ⟨hne, ‹_›, hwalk, hhead, hlast⟩
          obtain ⟨p₂, hp₂, hp₂w, hp₂h, hp₂l, hp₂tail, hp₂sub⟩ := last_hit_suffix S₂ hne hwalk hhit
          have hp₂w' : IsWalk D' p₂ :=
            isWalk_delArc_of_snd_ne hp₂w (fun y hy hyv => hp₂tail y hy (hyv ▸ Finset.mem_insert_self v S))
          obtain ⟨q, hq, hqsub⟩ := abPath_of_abWalk ⟨hp₂, hp₂w', hp₂h, hp₂l.symm ▸ hlast⟩
          obtain ⟨w, hwq, hwW⟩ := hW q hq
          exact ⟨w, hp₂sub w (hqsub w hwq), hwW⟩
        obtain ⟨L₁, hL₁p, hL₁d⟩ := ih (arcSet D').card hD'_card D' A S₁ ℓ hsep1 rfl
        obtain ⟨L₂, hL₂p, hL₂d⟩ := ih (arcSet D').card hD'_card D' S₂ B ℓ hsep2 rfl
        -- Endpoints of `L₁` biject onto `S₁`; starts of `L₂` biject onto `S₂`.
        let end₁ : Fin ℓ → {x : V // x ∈ S₁} := fun i =>
          ⟨(L₁ i).getLast (hL₁p i).choose, (hL₁p i).choose_spec.2.2.2⟩
        have hend₁_inj : Function.Injective end₁ := by
          intro i j hij
          by_contra hne
          have hval : (L₁ i).getLast (hL₁p i).choose = (L₁ j).getLast (hL₁p j).choose :=
            congrArg Subtype.val hij
          exact hL₁d i j hne _ (List.getLast_mem _) (by rw [hval]; exact List.getLast_mem _)
        have hend₁_bij : Function.Bijective end₁ :=
          (Fintype.bijective_iff_injective_and_card end₁).mpr
            ⟨hend₁_inj, by rw [Fintype.card_fin, Fintype.card_coe, hS1_card]⟩
        let e₁ : {x : V // x ∈ S₁} ≃ Fin ℓ := (Equiv.ofBijective end₁ hend₁_bij).symm
        let start₂ : Fin ℓ → {y : V // y ∈ S₂} := fun j =>
          ⟨(L₂ j).head (hL₂p j).choose, (hL₂p j).choose_spec.2.2.1⟩
        have hstart₂_inj : Function.Injective start₂ := by
          intro i j hij
          by_contra hne
          have hval : (L₂ i).head (hL₂p i).choose = (L₂ j).head (hL₂p j).choose :=
            congrArg Subtype.val hij
          exact hL₂d i j hne _ (List.head_mem _) (by rw [hval]; exact List.head_mem _)
        have hstart₂_bij : Function.Bijective start₂ :=
          (Fintype.bijective_iff_injective_and_card start₂).mpr
            ⟨hstart₂_inj, by rw [Fintype.card_fin, Fintype.card_coe, hS2_card]⟩
        let e₂ : {y : V // y ∈ S₂} ≃ Fin ℓ := (Equiv.ofBijective start₂ hstart₂_bij).symm
        have he₁_last : ∀ x : {x : V // x ∈ S₁},
            (L₁ (e₁ x)).getLast (hL₁p (e₁ x)).choose = x.1 := fun x =>
          congrArg Subtype.val ((Equiv.ofBijective end₁ hend₁_bij).apply_symm_apply x)
        have he₂_head : ∀ y : {y : V // y ∈ S₂},
            (L₂ (e₂ y)).head (hL₂p (e₂ y)).choose = y.1 := fun y =>
          congrArg Subtype.val ((Equiv.ofBijective start₂ hstart₂_bij).apply_symm_apply y)
        -- Each `L₁ i` meets `S₁` ONLY at its last vertex; each `L₂ j` meets `S₂` ONLY at its head.
        have hL₁_only_last : ∀ i : Fin ℓ, ∀ z ∈ L₁ i, z ∈ S₁ → z = (L₁ i).getLast (hL₁p i).choose := by
          intro i z hzL hzS₁
          let k := e₁ ⟨z, hzS₁⟩
          have hzk : z = (L₁ k).getLast (hL₁p k).choose := (he₁_last ⟨z, hzS₁⟩).symm
          have hik : i = k := by
            by_contra hne
            exact hL₁d i k hne z hzL (hzk ▸ List.getLast_mem _)
          subst hik
          exact hzk
        have hL₂_only_head : ∀ j : Fin ℓ, ∀ z ∈ L₂ j, z ∈ S₂ → z = (L₂ j).head (hL₂p j).choose := by
          intro j z hzL hzS₂
          let k := e₂ ⟨z, hzS₂⟩
          have hzk : z = (L₂ k).head (hL₂p k).choose := (he₂_head ⟨z, hzS₂⟩).symm
          have hjk : j = k := by
            by_contra hne
            exact hL₂d j k hne z hzL (hzk ▸ List.head_mem _)
          subst hjk
          exact hzk
        -- Key intersection property: `V(L₁) ∩ V(L₂) ⊆ S`.
        have hinter_sub_S : ∀ i j : Fin ℓ, ∀ z : V, z ∈ L₁ i → z ∈ L₂ j → z ∈ S := by
          intro i j z hz1 hz2
          by_contra hzS
          have h1ne := (hL₁p i).choose
          have h1s := (hL₁p i).choose_spec
          have h2ne := (hL₂p j).choose
          have h2s := (hL₂p j).choose_spec
          obtain ⟨p₁, hp₁ne, hpref, hp₁w, hp₁h, hp₁l, hp₁sub⟩ := isWalk_prefix_to_mem h1ne h1s.2.1 hz1
          obtain ⟨p₂, hp₂ne, hsuff, hp₂w, hp₂h, hp₂l, hp₂sub⟩ := isWalk_suffix_from_mem h2ne h2s.2.1 hz2
          have hjoin_w : IsWalk D' (p₁.dropLast ++ p₂) :=
            isWalk_dropLast_append hp₁ne hp₂ne hp₁w hp₂w (hp₁l.trans hp₂h.symm)
          have hjoin_ne := List.append_ne_nil_of_right_ne_nil p₁.dropLast hp₂ne
          have hjoin_head : (p₁.dropLast ++ p₂).head hjoin_ne ∈ A := by
            rw [head_dropLast_append hp₁ne hp₂ne (hp₁l.trans hp₂h.symm), hp₁h]
            exact h1s.2.2.1
          have hjoin_last : (p₁.dropLast ++ p₂).getLast hjoin_ne ∈ B := by
            rw [getLast_dropLast_append hp₂ne, hp₂l]
            exact h2s.2.2.2
          obtain ⟨q, hq, hqsub⟩ := abPath_of_abWalk ⟨hjoin_ne, hjoin_w, hjoin_head, hjoin_last⟩
          obtain ⟨w, hwq, hwS⟩ := hSsep' q hq
          have hw_join := hqsub w hwq
          rw [mem_dropLast_append_iff hp₁ne hp₂ne (hp₁l.trans hp₂h.symm)] at hw_join
          rcases hw_join with hw1 | hw2
          · have hwL1 := hp₁sub w hw1
            have hw_last : w = (L₁ i).getLast h1ne := hL₁_only_last i w hwL1 (Finset.mem_insert_of_mem hwS)
            rcases hpref with ⟨r, hr⟩
            cases r with
            | nil =>
              have hp1_eq : p₁ = L₁ i := by simpa using hr
              have hzw : z = w := by
                rw [← hp₁l, hw_last]
                congr 1
              exact hzS (hzw ▸ hwS)
            | cons r0 rs =>
              have hnd1 := h1s.1
              rw [← hr, List.nodup_append] at hnd1
              have hwr : w ∈ r0 :: rs := by
                have hgl : (L₁ i).getLast h1ne = (r0 :: rs).getLast (List.cons_ne_nil _ _) := by
                  simp_rw [← hr]
                  exact List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
                rw [hw_last, hgl]
                exact List.getLast_mem _
              exact hnd1.2.2 w hw1 w hwr rfl
          · have hwL2 := hp₂sub w hw2
            have hw_head : w = (L₂ j).head h2ne := hL₂_only_head j w hwL2 (Finset.mem_insert_of_mem hwS)
            rcases hsuff with ⟨l, hl⟩
            cases l with
            | nil =>
              have hp2_eq : p₂ = L₂ j := by simpa using hl
              have hzw : z = w := by
                rw [← hp₂h, hw_head]
                congr 1
              exact hzS (hzw ▸ hwS)
            | cons l0 ls =>
              have hnd2 := h2s.1
              rw [← hl, List.nodup_append] at hnd2
              have hwl : w ∈ l0 :: ls := by
                have hhd : (L₂ j).head h2ne = (l0 :: ls).head (List.cons_ne_nil _ _) := by
                  simp_rw [← hl]
                  exact List.head_append_of_ne_nil (List.cons_ne_nil _ _)
                rw [hw_head, hhd]
                exact List.head_mem _
              exact hnd2.2.2 w hwl w hw2 rfl
        -- Stitch the `ℓ` paths indexed by `i : Fin ℓ` via `x = end₁ i ∈ S₁`!
        let stitch : Fin ℓ → List V := fun i =>
          if hx : (end₁ i).1 ∈ S then
            (L₁ i).dropLast ++ L₂ (e₂ ⟨(end₁ i).1, Finset.mem_insert_of_mem hx⟩)
          else
            L₁ i ++ L₂ (e₂ ⟨v, Finset.mem_insert_self v S⟩)
        refine ⟨stitch, ?_, ?_⟩
        · intro i
          dsimp only [stitch]
          split_ifs with hx
          · let j := e₂ ⟨(end₁ i).1, Finset.mem_insert_of_mem hx⟩
            have h1ne := (hL₁p i).choose
            have h1s := (hL₁p i).choose_spec
            have h2ne := (hL₂p j).choose
            have h2s := (hL₂p j).choose_spec
            have heq : (L₁ i).getLast h1ne = (L₂ j).head h2ne :=
              (he₂_head ⟨(end₁ i).1, Finset.mem_insert_of_mem hx⟩).symm
            have hne := List.append_ne_nil_of_right_ne_nil (L₁ i).dropLast h2ne
            refine ⟨hne, ?_, ?_, ?_, ?_⟩
            · refine nodup_dropLast_append h1ne h2ne h1s.1 h2s.1 heq fun w hw1 hw2 => ?_
              have hwS : w ∈ S := hinter_sub_S i j w hw1 hw2
              exact hL₂_only_head j w hw2 (Finset.mem_insert_of_mem hwS)
            · exact isWalk_mono hD'_sub (isWalk_dropLast_append h1ne h2ne h1s.2.1 h2s.2.1 heq)
            · rw [head_dropLast_append h1ne h2ne heq]; exact h1s.2.2.1
            · rw [getLast_dropLast_append h2ne]; exact h2s.2.2.2
          · have hxu : (end₁ i).1 = u := by
              have hmem := (end₁ i).2
              rw [Finset.mem_insert] at hmem
              exact hmem.resolve_right hx
            let j := e₂ ⟨v, Finset.mem_insert_self v S⟩
            have h1ne := (hL₁p i).choose
            have h1s := (hL₁p i).choose_spec
            have h2ne := (hL₂p j).choose
            have h2s := (hL₂p j).choose_spec
            have hlast1 : (L₁ i).getLast h1ne = u := hxu
            have hhead2 : (L₂ j).head h2ne = v := he₂_head ⟨v, Finset.mem_insert_self v S⟩
            have hne := List.append_ne_nil_of_left_ne_nil h1ne (L₂ j)
            refine ⟨hne, ?_, ?_, ?_, ?_⟩
            · rw [List.nodup_append]
              refine ⟨h1s.1, h2s.1, fun w₁ hw₁ w₂ hw₂ heqw => ?_⟩
              subst heqw
              have hwS : w₁ ∈ S := hinter_sub_S i j w₁ hw₁ hw₂
              have hw_u : w₁ = u := (hL₁_only_last i w₁ hw₁ (Finset.mem_insert_of_mem hwS)).trans hlast1
              exact huS (hw_u ▸ hwS)
            · exact isWalk_append_arc h1ne h2ne (isWalk_mono hD'_sub h1s.2.1)
                (isWalk_mono hD'_sub h2s.2.1) (by rw [hlast1, hhead2]; exact huv)
            · rw [List.head_append_of_ne_nil h1ne]; exact h1s.2.2.1
            · rw [List.getLast_append_of_ne_nil _ h2ne]; exact h2s.2.2.2
        · intro i₁ i₂ hne w hw₁ hw₂
          have hmem_stitch : ∀ i : Fin ℓ, ∀ x ∈ stitch i,
              x ∈ L₁ i ∨
                (∃ hx : (end₁ i).1 ∈ S, x ∈ L₂ (e₂ ⟨(end₁ i).1, Finset.mem_insert_of_mem hx⟩)) ∨
                ((end₁ i).1 = u ∧ x ∈ L₂ (e₂ ⟨v, Finset.mem_insert_self v S⟩)) := by
            intro i x hx
            dsimp only [stitch] at hx
            split_ifs at hx with hS
            · rw [List.mem_append] at hx
              rcases hx with h1 | h2
              · exact Or.inl (List.dropLast_subset _ h1)
              · exact Or.inr (Or.inl ⟨hS, h2⟩)
            · have hxu : (end₁ i).1 = u := (Finset.mem_insert.mp (end₁ i).2).resolve_right hS
              rw [List.mem_append] at hx
              rcases hx with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Or.inr ⟨hxu, h2⟩)
          have hL2_idx : ∀ i : Fin ℓ,
              (∃ hx : (end₁ i).1 ∈ S, w ∈ L₂ (e₂ ⟨(end₁ i).1, Finset.mem_insert_of_mem hx⟩)) ∨
              ((end₁ i).1 = u ∧ w ∈ L₂ (e₂ ⟨v, Finset.mem_insert_self v S⟩)) →
              ∃ j : Fin ℓ, w ∈ L₂ j ∧
                (((end₁ i).1 ∈ S ∧ (L₂ j).head (hL₂p j).choose = (end₁ i).1) ∨
                 ((end₁ i).1 = u ∧ (L₂ j).head (hL₂p j).choose = v)) := by
            rintro i (⟨hx, hw⟩ | ⟨hxu, hw⟩)
            · exact ⟨_, hw, Or.inl ⟨hx, he₂_head ⟨(end₁ i).1, Finset.mem_insert_of_mem hx⟩⟩⟩
            · exact ⟨_, hw, Or.inr ⟨hxu, he₂_head ⟨v, Finset.mem_insert_self v S⟩⟩⟩
          rcases hmem_stitch i₁ w hw₁ with h1a | h1b
          · rcases hmem_stitch i₂ w hw₂ with h2a | h2b
            · exact hL₁d i₁ i₂ hne w h1a h2a
            · obtain ⟨j₂, hwL2, hj₂⟩ := hL2_idx i₂ h2b
              have hwS : w ∈ S := hinter_sub_S i₁ j₂ w h1a hwL2
              have hw1_eq : w = (end₁ i₁).1 := hL₁_only_last i₁ w h1a (Finset.mem_insert_of_mem hwS)
              have hw2_eq : w = (L₂ j₂).head (hL₂p j₂).choose :=
                hL₂_only_head j₂ w hwL2 (Finset.mem_insert_of_mem hwS)
              rcases hj₂ with ⟨_, hj2h⟩ | ⟨_, hj2h⟩
              · exact hne (hend₁_inj (Subtype.ext (hw1_eq.symm.trans (hw2_eq.trans hj2h))))
              · exact hvS (hj2h ▸ hw2_eq ▸ hwS)
          · rcases hmem_stitch i₂ w hw₂ with h2a | h2b
            · obtain ⟨j₁, hwL1, hj₁⟩ := hL2_idx i₁ h1b
              have hwS : w ∈ S := hinter_sub_S i₂ j₁ w h2a hwL1
              have hw2_eq : w = (end₁ i₂).1 := hL₁_only_last i₂ w h2a (Finset.mem_insert_of_mem hwS)
              have hw1_eq : w = (L₂ j₁).head (hL₂p j₁).choose :=
                hL₂_only_head j₁ w hwL1 (Finset.mem_insert_of_mem hwS)
              rcases hj₁ with ⟨_, hj1h⟩ | ⟨_, hj1h⟩
              · exact hne (hend₁_inj (Subtype.ext (hj1h.symm.trans (hw1_eq.symm.trans hw2_eq))))
              · exact hvS (hj1h ▸ hw1_eq ▸ hwS)
            · obtain ⟨j₁, hwL1, hj₁⟩ := hL2_idx i₁ h1b
              obtain ⟨j₂, hwL2, hj₂⟩ := hL2_idx i₂ h2b
              have hj_eq : j₁ = j₂ := by
                by_contra hjne
                exact hL₂d j₁ j₂ hjne w hwL1 hwL2
              subst hj_eq
              rcases hj₁ with ⟨h1S, h1h⟩ | ⟨h1u, h1h⟩
              · rcases hj₂ with ⟨_, h2h⟩ | ⟨_, h2h⟩
                · exact hne (hend₁_inj (Subtype.ext (h1h.symm.trans h2h)))
                · exact hvS (h2h ▸ h1h ▸ h1S)
              · rcases hj₂ with ⟨h2S, h2h⟩ | ⟨h2u, _⟩
                · exact hvS (h1h ▸ h2h ▸ h2S)
                · exact hne (hend₁_inj (Subtype.ext (h1u.trans h2u.symm)))

/-! ### Ai–Yi (Dec 2026) Sharp Fractional Directed-Cycle Packing Theorem -/

/-- Out-boundary submodularity: `|∂^+(Y₁ ∪ Y₂)| + |∂^+(Y₁ ∩ Y₂)| ≤ |∂^+ Y₁| + |∂^+ Y₂|`. -/
theorem outBoundary_submodular (D : Digraph V) (Y₁ Y₂ : Finset V) :
    (outBoundary D (Y₁ ∪ Y₂)).card + (outBoundary D (Y₁ ∩ Y₂)).card ≤
      (outBoundary D Y₁).card + (outBoundary D Y₂).card := by
  let cl : Finset V → Finset V := fun Y => Y ∪ D.outN Y
  have hcl_card : ∀ Y : Finset V, (cl Y).card = Y.card + (outBoundary D Y).card := by
    intro Y
    have hunion : cl Y = Y ∪ outBoundary D Y := by
      ext x; simp [cl, outBoundary]
    have hdisj : Disjoint Y (outBoundary D Y) := Finset.disjoint_sdiff
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcl_union : cl (Y₁ ∪ Y₂) = cl Y₁ ∪ cl Y₂ := by
    ext x
    simp only [cl, Finset.mem_union, Digraph.mem_outN]
    constructor
    · rintro ((h1 | h2) | ⟨y, hy1 | hy2, hadj⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl h2)
      · exact Or.inl (Or.inr ⟨y, hy1, hadj⟩)
      · exact Or.inr (Or.inr ⟨y, hy2, hadj⟩)
    · rintro ((h1 | ⟨y, hy1, hadj⟩) | (h2 | ⟨y, hy2, hadj⟩))
      · exact Or.inl (Or.inl h1)
      · exact Or.inr ⟨y, Or.inl hy1, hadj⟩
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨y, Or.inr hy2, hadj⟩
  have hcl_inter : cl (Y₁ ∩ Y₂) ⊆ cl Y₁ ∩ cl Y₂ := by
    intro x hx
    simp only [cl, Finset.mem_inter, Finset.mem_union, Digraph.mem_outN] at hx ⊢
    rcases hx with ⟨h1, h2⟩ | ⟨y, ⟨hy1, hy2⟩, hadj⟩
    · exact ⟨Or.inl h1, Or.inl h2⟩
    · exact ⟨Or.inr ⟨y, hy1, hadj⟩, Or.inr ⟨y, hy2, hadj⟩⟩
  have hsub := Finset.card_le_card hcl_inter
  have hmod_cl := Finset.card_union_add_card_inter (cl Y₁) (cl Y₂)
  have hmod_Y := Finset.card_union_add_card_inter Y₁ Y₂
  have hc1 := hcl_card Y₁
  have hc2 := hcl_card Y₂
  have hcu := hcl_card (Y₁ ∪ Y₂)
  have hci := hcl_card (Y₁ ∩ Y₂)
  rw [hcl_union] at hcu
  omega

omit [Fintype V] in
/-- Every positive-length closed walk in `D` has price at least `2` under any feasible price vector. -/
theorem closedWalk_price_ge_two {D : Digraph V} {z : V → ℝ}
    (hz : IsFeasibleCyclePrice D z) {w : List V} (hne : w ≠ [])
    (hw : IsWalk D w) (hclose : D.adj (w.getLast hne) (w.head hne)) :
    (2 : ℝ) ≤ (w.map z).sum := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hnd : w.Nodup
    · exact hz.2 w ⟨hne, hnd, hw, hclose⟩
    · obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split hnd
      let c : List V := a :: l₂
      have hc_ne : c ≠ [] := List.cons_ne_nil _ _
      have hc_len : c.length < n := by
        rw [← hn]
        simp [c]
        omega
      have hc_walk_full : IsWalk D (a :: l₂ ++ [a]) := by
        have hsplit : l₁ ++ a :: l₂ ++ a :: l₃ = l₁ ++ ((a :: l₂ ++ [a]) ++ l₃) := by simp
        rw [hsplit] at hw
        exact isWalk_of_append_left (isWalk_of_append_right hw)
      have hc_walk : IsWalk D c := isWalk_of_append_left hc_walk_full
      have hc_close : D.adj (c.getLast hc_ne) (c.head hc_ne) := by
        have hstep : ∀ {p : List V} (hp : p ≠ []) {x : V},
            IsWalk D (p ++ [x]) → D.adj (p.getLast hp) x := by
          intro p
          induction p with
          | nil => intro hp; exact (hp rfl).elim
          | cons u t ihp =>
            intro _ x hwx
            cases t with
            | nil => exact hwx.1
            | cons v r =>
              simpa [List.getLast_cons (List.cons_ne_nil v r)] using
                ihp (List.cons_ne_nil v r) hwx.2
        simpa [c] using hstep hc_ne hc_walk_full
      have hge := ih c.length hc_len hc_ne hc_walk hc_close rfl
      have hle : (c.map z).sum ≤ ((l₁ ++ a :: l₂ ++ a :: l₃).map z).sum := by
        have hnn : ∀ l : List V, (0 : ℝ) ≤ (l.map z).sum := fun l =>
          List.sum_nonneg (by intro r hr; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr; exact hz.1 v)
        simp only [c, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        linarith [hnn l₁, hnn l₃, hz.1 a]
      linarith

/-- Induced subdigraph on `U : Finset V`, keeping the same ambient vertex type `V`. -/
private def restrictDigraph (D : Digraph V) (U : Finset V) : Digraph V where
  adj x y := x ∈ U ∧ y ∈ U ∧ D.adj x y
  loopless x h := D.loopless x h.2.2

/-- **Ai–Yi (Dec 2026) Sharp Fractional Price Lower Bound (Theorem 3.1), induced-subset form:**
If nonempty `U ⊆ V` induces minimum out-degree at least `r ≥ 1` and `z : V → ℝ` is a feasible
cycle price vector on `D`, then `∑_{v ∈ U} z_v ≥ r + 1`. -/
theorem ai_yi_cycle_price_on (D : Digraph V) {z : V → ℝ} (hz : IsFeasibleCyclePrice D z) :
    ∀ (U : Finset V) (r : ℕ), U.Nonempty → 1 ≤ r →
      (∀ u ∈ U, r ≤ (U.filter fun w => D.adj u w).card) →
      (r + 1 : ℝ) ≤ ∑ v ∈ U, z v := by
  intro U
  induction hUcard : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    intro r hUne hr hdeg
    let DU : Digraph V := restrictDigraph D U
    let b : Finset V → ℕ := fun Y => (outBoundary DU Y).card
    have hb_sub : ∀ Y₁ Y₂ : Finset V, b (Y₁ ∪ Y₂) + b (Y₁ ∩ Y₂) ≤ b Y₁ + b Y₂ :=
      fun Y₁ Y₂ => outBoundary_submodular DU Y₁ Y₂
    have hDU_outN_sub : ∀ Y : Finset V, DU.outN Y ⊆ U := by
      intro Y x hx
      rcases (DU.mem_outN).mp hx with ⟨_, _, hadj⟩
      exact hadj.2.1
    have hb_U : b U = 0 := by
      unfold b outBoundary
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      exact hDU_outN_sub U
    let IsFull : Finset V → Prop := fun Q =>
      Q ⊆ U ∧ ∀ Y : Finset V, Y ⊆ U → Y.Nonempty → r ≤ b Y + (Y ∩ Q).card
    have hU_full : IsFull U := by
      refine ⟨Finset.Subset.refl U, fun Y hYU ⟨y, hyY⟩ => ?_⟩
      let N : Finset V := U.filter fun w => D.adj y w
      have hN_sub : insert y N ⊆ Y ∪ outBoundary DU Y := by
        intro w hw
        rw [Finset.mem_insert] at hw
        rcases hw with rfl | hwN
        · exact Finset.mem_union_left _ hyY
        · by_cases hwY : w ∈ Y
          · exact Finset.mem_union_left _ hwY
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hwY⟩)
            rw [Digraph.mem_outN]
            rcases Finset.mem_filter.mp hwN with ⟨hwU, hyw⟩
            exact ⟨y, hyY, hYU hyY, hwU, hyw⟩
      have hy_notN : y ∉ N := by simp [N, D.loopless y]
      have hcard_le := Finset.card_le_card hN_sub
      have hdisj_b : Disjoint Y (outBoundary DU Y) := Finset.disjoint_sdiff
      rw [Finset.card_insert_of_notMem hy_notN,
        Finset.card_union_of_disjoint hdisj_b] at hcard_le
      have hYinter : Y ∩ U = Y := Finset.inter_eq_left.mpr hYU
      have hdy : r ≤ N.card := hdeg y (hYU hyY)
      rw [hYinter]
      dsimp only [b]
      omega
    let fullSets : Finset (Finset V) := U.powerset.filter IsFull
    have hfull_ne : fullSets.Nonempty :=
      ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl U), hU_full⟩⟩
    obtain ⟨Q, hQmem, hQmin⟩ := fullSets.exists_min_image Finset.card hfull_ne
    have hQfull : IsFull Q := (Finset.mem_filter.mp hQmem).2
    have hQU : Q ⊆ U := hQfull.1
    have hQge : r ≤ Q.card := by
      have h1 := hQfull.2 U (Finset.Subset.refl U) hUne
      rw [hb_U, zero_add, Finset.inter_eq_right.mpr hQU] at h1
      exact h1
    let IsTight : Finset V → Prop := fun Y => Y ⊆ U ∧ Y.Nonempty ∧ b Y + (Y ∩ Q).card = r
    have htight_union : ∀ Y₁ Y₂ : Finset V, IsTight Y₁ → IsTight Y₂ → (Y₁ ∩ Y₂).Nonempty →
        IsTight (Y₁ ∪ Y₂) := by
      intro Y₁ Y₂ h1 h2 hinter
      refine ⟨Finset.union_subset h1.1 h2.1, h1.2.1.mono Finset.subset_union_left, ?_⟩
      have hsub := hb_sub Y₁ Y₂
      have hmod : ((Y₁ ∪ Y₂) ∩ Q).card + ((Y₁ ∩ Y₂) ∩ Q).card = (Y₁ ∩ Q).card + (Y₂ ∩ Q).card := by
        rw [Finset.union_inter_distrib_right]
        have heq : (Y₁ ∩ Y₂) ∩ Q = (Y₁ ∩ Q) ∩ (Y₂ ∩ Q) := by ext x; simp [and_left_comm]
        rw [heq]
        exact Finset.card_union_add_card_inter (Y₁ ∩ Q) (Y₂ ∩ Q)
      have hge_u := hQfull.2 (Y₁ ∪ Y₂) (Finset.union_subset h1.1 h2.1)
        (h1.2.1.mono Finset.subset_union_left)
      have hge_i := hQfull.2 (Y₁ ∩ Y₂) (Finset.inter_subset_left.trans h1.1) hinter
      omega
    have hex_tight : ∀ x ∈ Q, ∃ Y : Finset V, IsTight Y ∧ x ∈ Y := by
      intro x hxQ
      have hnotfull : ¬ IsFull (Q.erase x) := by
        intro hf
        have hmem : Q.erase x ∈ fullSets :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x Q).trans hQU), hf⟩
        have hle := hQmin (Q.erase x) hmem
        have hlt := Finset.card_erase_lt_of_mem hxQ
        omega
      have hsubU : Q.erase x ⊆ U := (Finset.erase_subset x Q).trans hQU
      have hnotall : ¬ ∀ Y : Finset V, Y ⊆ U → Y.Nonempty → r ≤ b Y + (Y ∩ Q.erase x).card :=
        fun h => hnotfull ⟨hsubU, h⟩
      push Not at hnotall
      obtain ⟨Y, hYU, hYne, hYlt⟩ := hnotall
      have hYge := hQfull.2 Y hYU hYne
      have hxY : x ∈ Y := by
        by_contra hnx
        have heq : Y ∩ Q.erase x = Y ∩ Q := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hy, _, hyQ⟩ => ⟨hy, hyQ⟩, fun ⟨hy, hyQ⟩ => ⟨hy, fun h => hnx (h ▸ hy), hyQ⟩⟩
        rw [heq] at hYlt
        omega
      have hcard_er : (Y ∩ Q.erase x).card + 1 = (Y ∩ Q).card := by
        have heq : Y ∩ Q.erase x = (Y ∩ Q).erase x := by
          ext y; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
        rw [heq]
        exact Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hxY, hxQ⟩)
      exact ⟨Y, ⟨hYU, hYne, by omega⟩, hxY⟩
    rcases lt_or_eq_of_le hQge with hQgt | hQeq
    · -- Case 1: `|Q| > r`. Maximal tight sets containing elements of `Q` partition `Q` into proper subsets.
      let tightOf : V → Finset (Finset V) := fun x =>
        U.powerset.filter fun Y => IsTight Y ∧ x ∈ Y
      let M : V → Finset V := fun x => (tightOf x).biUnion id
      have hM_tight : ∀ x ∈ Q, IsTight (M x) ∧ x ∈ M x := by
        intro x hxQ
        obtain ⟨Y₀, hY₀t, hxY₀⟩ := hex_tight x hxQ
        have hne_fam : (tightOf x).Nonempty :=
          ⟨Y₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hY₀t.1, hY₀t, hxY₀⟩⟩
        have hbi : ∀ F : Finset (Finset V), F.Nonempty →
            (∀ Y ∈ F, IsTight Y ∧ x ∈ Y) → IsTight (F.biUnion id) ∧ x ∈ F.biUnion id := by
          intro F
          induction F using Finset.induction_on with
          | empty => intro h; exact (Finset.not_nonempty_empty h).elim
          | @insert Y s hYs ihs =>
            intro _ hall
            have hYt := hall Y (Finset.mem_insert_self Y s)
            by_cases hs : s = ∅
            · subst hs
              simpa using hYt
            · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
              have hst := ihs hsne (fun Y' hY' => hall Y' (Finset.mem_insert_of_mem hY'))
              rw [Finset.biUnion_insert, id_eq]
              refine ⟨htight_union Y (s.biUnion id) hYt.1 hst.1
                ⟨x, Finset.mem_inter.mpr ⟨hYt.2, hst.2⟩⟩, Finset.mem_union_left _ hYt.2⟩
        exact hbi (tightOf x) hne_fam (fun Y hY => (Finset.mem_filter.mp hY).2)
      have hM_max : ∀ x ∈ Q, ∀ Y : Finset V, IsTight Y → x ∈ Y → Y ⊆ M x := by
        intro x _ Y hYt hxY
        have hYmem : Y ∈ tightOf x :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYt.1, hYt, hxY⟩
        exact Finset.subset_biUnion_of_mem id hYmem
      let fam : Finset (Finset V) := Q.image M
      have hfam_disj : Set.PairwiseDisjoint (fam : Set (Finset V)) id := by
        intro A hA B hB hne
        change Disjoint A B
        by_contra hnot
        rw [Finset.not_disjoint_iff] at hnot
        obtain ⟨w, hwA, hwB⟩ := hnot
        obtain ⟨x, hxQ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
        obtain ⟨y, hyQ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
        have hU_t : IsTight (M x ∪ M y) :=
          htight_union (M x) (M y) (hM_tight x hxQ).1 (hM_tight y hyQ).1
            ⟨w, Finset.mem_inter.mpr ⟨hwA, hwB⟩⟩
        have h1 : M x ∪ M y ⊆ M x := hM_max x hxQ _ hU_t (Finset.mem_union_left _ (hM_tight x hxQ).2)
        have h2 : M x ∪ M y ⊆ M y := hM_max y hyQ _ hU_t (Finset.mem_union_right _ (hM_tight y hyQ).2)
        exact hne (Finset.Subset.antisymm (Finset.subset_union_left.trans h2)
          (Finset.subset_union_right.trans h1))
      have hfam_each : ∀ Y ∈ fam, ((Y ∩ Q).card + 1 : ℝ) ≤ ∑ v ∈ Y, z v := by
        intro Y hY
        obtain ⟨x, hxQ, rfl⟩ := Finset.mem_image.mp hY
        have hYt := (hM_tight x hxQ).1
        have hxM := (hM_tight x hxQ).2
        have hlt_n : (M x).card < n := by
          rw [← hUcard]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hYt.1, fun heq => ?_⟩
          have hteq := hYt.2.2
          rw [heq, hb_U, zero_add, Finset.inter_eq_right.mpr hQU] at hteq
          omega
        let rY : ℕ := (M x ∩ Q).card
        have hrY_pos : 1 ≤ rY := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxM, hxQ⟩⟩
        have hdegY : ∀ u ∈ M x, rY ≤ ((M x).filter fun w => D.adj u w).card := by
          intro u huM
          have hsub_out : (U.filter fun w => D.adj u w) ⊆
              ((M x).filter fun w => D.adj u w) ∪ outBoundary DU (M x) := by
            intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwU, huw⟩
            by_cases hwM : w ∈ M x
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwM, huw⟩)
            · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hwM⟩)
              rw [Digraph.mem_outN]
              exact ⟨u, huM, hYt.1 huM, hwU, huw⟩
          have hle := (Finset.card_le_card hsub_out).trans (Finset.card_union_le _ _)
          have hdu := hdeg u (hYt.1 huM)
          have hteq := hYt.2.2
          dsimp only [b, rY] at hteq ⊢
          omega
        exact ih (M x).card hlt_n (M x) rfl rY hYt.2.1 hrY_pos hdegY
      have hbi_sub : fam.biUnion id ⊆ U := by
        intro v hv
        obtain ⟨Y, hY, hvY⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨x, hxQ, rfl⟩ := Finset.mem_image.mp hY
        exact (hM_tight x hxQ).1.1 hvY
      have hQ_sub_bi : Q ⊆ fam.biUnion id := by
        intro x hxQ
        exact Finset.mem_biUnion.mpr ⟨M x, Finset.mem_image.mpr ⟨x, hxQ, rfl⟩, (hM_tight x hxQ).2⟩
      have hsum_Q : ∑ Y ∈ fam, (Y ∩ Q).card = Q.card := by
        have hdisjQ : Set.PairwiseDisjoint (fam : Set (Finset V)) (fun Y => Y ∩ Q) := by
          intro A hA B hB hne
          exact (hfam_disj hA hB hne).mono Finset.inter_subset_left Finset.inter_subset_left
        rw [← Finset.card_biUnion hdisjQ]
        congr 1
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · rintro ⟨_, _, _, hxQ⟩; exact hxQ
        · intro hxQ
          exact ⟨M x, Finset.mem_image.mpr ⟨x, hxQ, rfl⟩, (hM_tight x hxQ).2, hxQ⟩
      have hfam_pos : 1 ≤ fam.card :=
        Finset.card_pos.mpr (Finset.Nonempty.image (Finset.card_pos.mp (by omega)) M)
      have hsum_z : ∑ Y ∈ fam, ∑ v ∈ Y, z v ≤ ∑ v ∈ U, z v := by
        have hbi_eq : ∑ v ∈ fam.biUnion id, z v = ∑ Y ∈ fam, ∑ v ∈ Y, z v :=
          Finset.sum_biUnion hfam_disj
        rw [← hbi_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hbi_sub (fun v _ _ => hz.1 v)
      have hbound : ∑ Y ∈ fam, (((Y ∩ Q).card : ℝ) + 1) ≤ ∑ Y ∈ fam, ∑ v ∈ Y, z v :=
        Finset.sum_le_sum fun Y hY => by simpa [Nat.cast_add] using hfam_each Y hY
      have hbound_eval : ∑ Y ∈ fam, (((Y ∩ Q).card : ℝ) + 1) = (Q.card : ℝ) + (fam.card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Nat.cast_sum, hsum_Q, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hnat_ineq : r + 1 ≤ Q.card + fam.card := by omega
      have hreal_ineq : (r + 1 : ℝ) ≤ (Q.card : ℝ) + (fam.card : ℝ) := by exact_mod_cast hnat_ineq
      linarith
    · -- Case 2: `|Q| = r`. Menger linkages from `r` out-neighbors of each `p ∈ Q` to `Q`.
      have hQ_card : Q.card = r := hQeq.symm
      have hlinkage : ∀ A : Finset V, A ⊆ U → A.card = r →
          ∃ L : Fin r → List V, IsLinkage DU A Q r L := by
        intro A hAU hAcard
        apply directed_menger DU A Q r
        intro W hWsep
        by_contra hWlt
        push Not at hWlt
        have hAW_ne : (A \ W).Nonempty := by
          apply Finset.card_pos.mp
          have := Finset.card_sdiff_add_card_inter A W
          have hinter : (A ∩ W).card ≤ W.card := Finset.card_le_card Finset.inter_subset_right
          omega
        let Dminus : Digraph V :=
          { adj := fun x y => DU.adj x y ∧ x ∉ W ∧ y ∉ W
            loopless := fun x h => DU.loopless x h.1 }
        let Y : Finset V := U.filter fun v =>
          v ∉ W ∧ ∃ a ∈ A \ W, Relation.ReflTransGen Dminus.adj a v
        have hYU : Y ⊆ U := Finset.filter_subset _ U
        have hYne : Y.Nonempty := by
          obtain ⟨a, ha⟩ := hAW_ne
          rcases Finset.mem_sdiff.mp ha with ⟨haA, haW⟩
          exact ⟨a, Finset.mem_filter.mpr ⟨hAU haA, haW, a, ha, Relation.ReflTransGen.refl⟩⟩
        have hY_walk : ∀ a v : V, a ∈ A \ W → Relation.ReflTransGen Dminus.adj a v →
            ∃ w : List V, ∃ hne : w ≠ [], IsWalk DU w ∧ w.head hne = a ∧ w.getLast hne = v ∧
              ∀ x ∈ w, x ∉ W := by
          intro a v ha hrt
          induction hrt with
          | refl =>
            exact ⟨[a], List.cons_ne_nil _ _, trivial, rfl, rfl, fun x hx => by
              simp only [List.mem_singleton] at hx; rw [hx]; exact (Finset.mem_sdiff.mp ha).2⟩
          | @tail b c _ hbc ih =>
            obtain ⟨w, hne, hw, hh, hl, hnoW⟩ := ih
            refine ⟨w ++ [c], List.append_ne_nil_of_left_ne_nil hne _, ?_,
              by rw [List.head_append_of_ne_nil hne, hh], by simp, ?_⟩
            · exact isWalk_append_arc hne (List.cons_ne_nil _ _) hw trivial (by simpa [hl] using hbc.1)
            · intro x hx
              rw [List.mem_append, List.mem_singleton] at hx
              rcases hx with hxw | rfl
              · exact hnoW x hxw
              · exact hbc.2.2
        have hYQ_disj : Y ∩ Q = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          rcases Finset.mem_inter.mp hv with ⟨hvY, hvQ⟩
          rcases (Finset.mem_filter.mp hvY).2.2 with ⟨a, ha, hrt⟩
          obtain ⟨w, hne, hw, hh, hl, hnoW⟩ := hY_walk a v ha hrt
          obtain ⟨p, hp, hpsub⟩ := abPath_of_abWalk
            ⟨hne, hw, hh.symm ▸ (Finset.mem_sdiff.mp ha).1, hl.symm ▸ hvQ⟩
          obtain ⟨x, hxp, hxW⟩ := hWsep p hp
          exact hnoW x (hpsub x hxp) hxW
        have hbY_sub : outBoundary DU Y ⊆ W := by
          intro v hv
          rcases Finset.mem_sdiff.mp hv with ⟨hvOut, hvNotY⟩
          rcases (DU.mem_outN).mp hvOut with ⟨u, huY, huv⟩
          by_contra hvW
          have hu_filt := Finset.mem_filter.mp huY
          rcases hu_filt.2.2 with ⟨a, ha, hrt⟩
          have hrt' : Relation.ReflTransGen Dminus.adj a v :=
            Relation.ReflTransGen.tail hrt ⟨huv, hu_filt.2.1, hvW⟩
          exact hvNotY (Finset.mem_filter.mpr ⟨huv.2.1, hvW, a, ha, hrt'⟩)
        have hfull_Y := hQfull.2 Y hYU hYne
        have hbY_le : b Y ≤ W.card := Finset.card_le_card hbY_sub
        rw [hYQ_disj, Finset.card_empty, add_zero] at hfull_Y
        omega
      -- For each `p ∈ Q`, build `r` pairwise vertex-disjoint simple paths `P p q` (`q ∈ Q`)
      -- in `DU` from `N_U^+(p)` to `q`.
      have hpaths : ∀ p ∈ Q, ∃ P : V → List V,
          (∀ q ∈ Q, ∃ hne : (P q) ≠ [], (P q).Nodup ∧ IsWalk DU (P q) ∧
            D.adj p ((P q).head hne) ∧ (P q).getLast hne = q ∧ ∀ v ∈ P q, v ∈ U) ∧
          (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ v : V, v ∈ P q₁ → v ∉ P q₂) := by
        intro p hpQ
        have hNp_card : r ≤ (U.filter fun w => D.adj p w).card := hdeg p (hQU hpQ)
        obtain ⟨Ap, hAp_sub, hAp_card⟩ := Finset.exists_subset_card_eq hNp_card
        have hApU : Ap ⊆ U := hAp_sub.trans (Finset.filter_subset _ U)
        obtain ⟨L, hLp, hLd⟩ := hlinkage Ap hApU hAp_card
        let endL : Fin r → {q : V // q ∈ Q} := fun i =>
          ⟨(L i).getLast (hLp i).choose, (hLp i).choose_spec.2.2.2⟩
        have hend_inj : Function.Injective endL := by
          intro i j hij
          by_contra hne
          have hval : (L i).getLast (hLp i).choose = (L j).getLast (hLp j).choose :=
            congrArg Subtype.val hij
          exact hLd i j hne _ (List.getLast_mem _) (by rw [hval]; exact List.getLast_mem _)
        have hend_bij : Function.Bijective endL :=
          (Fintype.bijective_iff_injective_and_card endL).mpr
            ⟨hend_inj, by rw [Fintype.card_fin, Fintype.card_coe, hQ_card]⟩
        let eQ : {q : V // q ∈ Q} ≃ Fin r := (Equiv.ofBijective endL hend_bij).symm
        let P : V → List V := fun q => if hq : q ∈ Q then L (eQ ⟨q, hq⟩) else []
        have hwalk_in_U : ∀ {l : List V} (hne : l ≠ []), IsWalk DU l → l.head hne ∈ U →
            ∀ v ∈ l, v ∈ U := by
          intro l
          induction l with
          | nil => intro hne; exact (hne rfl).elim
          | cons a t ihl =>
            intro _ hw hh v hv
            simp only [List.mem_cons] at hv
            rcases hv with rfl | hvt
            · exact hh
            · cases t with
              | nil => simp at hvt
              | cons b rest =>
                exact ihl (List.cons_ne_nil b rest) hw.2 hw.1.2.1 v hvt
        refine ⟨P, ?_, ?_⟩
        · intro q hqQ
          dsimp only [P]
          simp only [hqQ, ↓reduceDIte]
          let i := eQ ⟨q, hqQ⟩
          have hne := (hLp i).choose
          have hs := (hLp i).choose_spec
          have hlast : (L i).getLast hne = q :=
            congrArg Subtype.val ((Equiv.ofBijective endL hend_bij).apply_symm_apply ⟨q, hqQ⟩)
          have hhead_adj : D.adj p ((L i).head hne) :=
            (Finset.mem_filter.mp (hAp_sub hs.2.2.1)).2
          have hheadU : (L i).head hne ∈ U := hApU hs.2.2.1
          exact ⟨hne, hs.1, hs.2.1, hhead_adj, hlast, hwalk_in_U hne hs.2.1 hheadU⟩
        · intro q₁ hq₁ q₂ hq₂ hne v hv₁ hv₂
          dsimp only [P] at hv₁ hv₂
          simp only [hq₁, hq₂, ↓reduceDIte] at hv₁ hv₂
          have hieq : eQ ⟨q₁, hq₁⟩ ≠ eQ ⟨q₂, hq₂⟩ := fun h =>
            hne (congrArg Subtype.val (eQ.injective h))
          exact hLd _ _ hieq v hv₁ hv₂
      choose P hP_spec hP_disj using hpaths
      -- Price of `P p q`
      let price : V → V → ℝ := fun p q =>
        if hp : p ∈ Q then ((P p hp q).map z).sum else 0
      -- Diagonal: `2 ≤ price p p`
      have hdiag : ∀ p ∈ Q, (2 : ℝ) ≤ price p p := by
        intro p hpQ
        dsimp only [price]
        simp only [hpQ, ↓reduceDIte]
        obtain ⟨hne, _, hwalk, hadj, hlast, _⟩ := hP_spec p hpQ p hpQ
        have hwalkD : IsWalk D (P p hpQ p) :=
          isWalk_mono (D₁ := DU) (D₂ := D) (fun _ _ h => h.2.2) hwalk
        exact closedWalk_price_ge_two hz hne hwalkD (by rw [hlast]; exact hadj)
      -- Off-diagonal: `2 ≤ price p q + price q p`
      have hoff : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → (2 : ℝ) ≤ price p q + price q p := by
        intro p hpQ q hqQ _
        dsimp only [price]
        simp only [hpQ, hqQ, ↓reduceDIte]
        obtain ⟨hne1, _, hw1, hadj1, hlast1, _⟩ := hP_spec p hpQ q hqQ
        obtain ⟨hne2, _, hw2, hadj2, hlast2, _⟩ := hP_spec q hqQ p hpQ
        have hw1D : IsWalk D (P p hpQ q) :=
          isWalk_mono (D₁ := DU) (D₂ := D) (fun _ _ h => h.2.2) hw1
        have hw2D : IsWalk D (P q hqQ p) :=
          isWalk_mono (D₁ := DU) (D₂ := D) (fun _ _ h => h.2.2) hw2
        have hcat_ne := List.append_ne_nil_of_left_ne_nil hne1 (P q hqQ p)
        have hcat_w : IsWalk D (P p hpQ q ++ P q hqQ p) :=
          isWalk_append_arc hne1 hne2 hw1D hw2D (by rw [hlast1]; exact hadj2)
        have hcat_close : D.adj ((P p hpQ q ++ P q hqQ p).getLast hcat_ne)
            ((P p hpQ q ++ P q hqQ p).head hcat_ne) := by
          rw [List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1, hlast2]
          exact hadj1
        have hge := closedWalk_price_ge_two hz hcat_ne hcat_w hcat_close
        simpa [List.map_append, List.sum_append] using hge
      -- Row upper bound: for each `p ∈ Q`, `∑ q ∈ Q, price p q ≤ ∑ v ∈ U, z v`.
      have hrow_le : ∀ p ∈ Q, ∑ q ∈ Q, price p q ≤ ∑ v ∈ U, z v := by
        intro p hpQ
        have hterm : ∀ q ∈ Q, price p q = ∑ v ∈ (P p hpQ q).toFinset, z v := by
          intro q hqQ
          dsimp only [price]
          simp only [hpQ, ↓reduceDIte]
          obtain ⟨_, hnd, _, _, _, _⟩ := hP_spec p hpQ q hqQ
          rw [← List.sum_toFinset z hnd]
        rw [Finset.sum_congr rfl hterm]
        have hdisjP : Set.PairwiseDisjoint (Q : Set V) (fun q => (P p hpQ q).toFinset) := by
          intro q₁ hq₁ q₂ hq₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          exact hP_disj p hpQ q₁ hq₁ q₂ hq₂ hne v (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)
        rw [← Finset.sum_biUnion hdisjP]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hz.1 v)
        intro v hv
        obtain ⟨q, hqQ, hvq⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨_, _, _, _, _, hsubU⟩ := hP_spec p hpQ q hqQ
        exact hsubU v (List.mem_toFinset.mp hvq)
      -- Double-sum identity & cancellation of `2 * r > 0`.
      have hupper : ∑ p ∈ Q, ∑ q ∈ Q, price p q ≤ (r : ℝ) * ∑ v ∈ U, z v := by
        calc ∑ p ∈ Q, ∑ q ∈ Q, price p q
            ≤ ∑ _p ∈ Q, ∑ v ∈ U, z v := Finset.sum_le_sum hrow_le
          _ = (r : ℝ) * ∑ v ∈ U, z v := by rw [Finset.sum_const, hQ_card, nsmul_eq_mul]
      have hlower : (2 : ℝ) * (r : ℝ) * ((r : ℝ) + 1) ≤ 2 * ∑ p ∈ Q, ∑ q ∈ Q, price p q := by
        have hswap : ∑ p ∈ Q, ∑ q ∈ Q, price p q = ∑ p ∈ Q, ∑ q ∈ Q, price q p :=
          Finset.sum_comm
        have hdouble : 2 * ∑ p ∈ Q, ∑ q ∈ Q, price p q =
            ∑ p ∈ Q, ∑ q ∈ Q, (price p q + price q p) := by
          have : 2 * ∑ p ∈ Q, ∑ q ∈ Q, price p q =
              (∑ p ∈ Q, ∑ q ∈ Q, price p q) + ∑ p ∈ Q, ∑ q ∈ Q, price q p := by
            linarith [hswap]
          rw [this, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => (Finset.sum_add_distrib).symm
        rw [hdouble]
        have hinner : ∀ p ∈ Q, (2 : ℝ) * ((r : ℝ) + 1) ≤ ∑ q ∈ Q, (price p q + price q p) := by
          intro p hpQ
          rw [← Finset.add_sum_erase _ _ hpQ]
          have hd : (4 : ℝ) ≤ price p p + price p p := by linarith [hdiag p hpQ]
          have ho : ∑ q ∈ Q.erase p, (2 : ℝ) ≤ ∑ q ∈ Q.erase p, (price p q + price q p) :=
            Finset.sum_le_sum fun q hq => hoff p hpQ q (Finset.mem_of_mem_erase hq)
              (Ne.symm (Finset.ne_of_mem_erase hq))
          have hoc : ∑ _q ∈ Q.erase p, (2 : ℝ) = ((r - 1 : ℕ) : ℝ) * 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hpQ, hQ_card, nsmul_eq_mul]
          have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            simpa using (Nat.cast_sub hr : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - (1 : ℕ))
          linarith
        calc (2 : ℝ) * (r : ℝ) * ((r : ℝ) + 1)
            = ∑ _p ∈ Q, (2 : ℝ) * ((r : ℝ) + 1) := by
                rw [Finset.sum_const, hQ_card, nsmul_eq_mul]; ring
          _ ≤ ∑ p ∈ Q, ∑ q ∈ Q, (price p q + price q p) := Finset.sum_le_sum hinner
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      nlinarith

/-- **Ai–Yi (Dec 2026) Theorem 3.1 (Sharp Fractional Cycle-Price Lower Bound):**
Every nonempty finite loopless digraph `D` with minimum out-degree at least `r ≥ 1` satisfies
`∑ v, z v ≥ r + 1` for every feasible cycle price vector `z`. -/
theorem ai_yi_cycle_price_ge_delta_add_one [Nonempty V] (D : Digraph V) (r : ℕ) (hr : 1 ≤ r)
    (hdeg : ∀ v : V, r ≤ outDeg D v) {z : V → ℝ} (hz : IsFeasibleCyclePrice D z) :
    (r + 1 : ℝ) ≤ ∑ v : V, z v := by
  exact ai_yi_cycle_price_on D hz Finset.univ r Finset.univ_nonempty hr (fun u _ => hdeg u)

/-- **Sharp Fractional Feedback Vertex Set Lower Bound:**
For every nonempty finite loopless digraph `D` with `δ^+(D) ≥ r ≥ 1`, every fractional feedback
vertex set `x` satisfies `∑ v, x v ≥ (r + 1) / 2`. -/
theorem ai_yi_fracFVS_ge [Nonempty V] (D : Digraph V) (r : ℕ) (hr : 1 ≤ r)
    (hdeg : ∀ v : V, r ≤ outDeg D v) {x : V → ℝ} (hx : IsFracFVS D x) :
    ((r + 1 : ℝ) / 2) ≤ ∑ v : V, x v := by
  let z : V → ℝ := fun v => 2 * x v
  have hz : IsFeasibleCyclePrice D z := by
    refine ⟨fun v => by linarith [hx.1 v], fun c hc => ?_⟩
    rcases hc with ⟨hne, hnd, hw, hlast⟩
    have h1 := hx.2 c ⟨hne, hnd, hw, hlast⟩
    have hsum : (c.map z).sum = 2 * ∑ v ∈ c.toFinset, x v := by
      rw [← List.sum_toFinset z hnd, Finset.mul_sum]
    linarith
  have hbound := ai_yi_cycle_price_ge_delta_add_one D r hr hdeg hz
  have hsumz : ∑ v : V, z v = 2 * ∑ v : V, x v := by
    simp only [z, Finset.mul_sum]
  linarith

/-- Every nonempty finite loopless digraph with `δ^+(D) ≥ 1` contains at least one directed cycle. -/
theorem exists_directedCycle_of_minOutDeg_pos [Nonempty V] (D : Digraph V)
    (hdeg : ∀ v : V, 1 ≤ outDeg D v) :
    ∃ c : List V, IsDirectedCycle D c := by
  have hstep : ∀ u v : V, (u, v) ∈ arcSet D → ∃ w : V, (v, w) ∈ arcSet D := by
    intro _ v _
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (hdeg v)
    exact ⟨w, mem_arcSet.mpr (Finset.mem_filter.mp hw).2⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (hdeg v₀)
  have hne : (arcSet D).Nonempty := ⟨(v₀, w₀), mem_arcSet.mpr (Finset.mem_filter.mp hw₀).2⟩
  obtain ⟨c, hc, _⟩ := exists_cycle_of_forall_outDeg_pos D (arcSet D) (Finset.Subset.refl _) hstep hne
  exact ⟨c, hc⟩

/-- **Ai–Yi (Dec 2026) Theorem 1.3 (Sharp Fractional Directed-Cycle Packing via `DATG.Core.DPCG` Minimax):**
For every nonempty finite loopless digraph `D` with `δ^+(D) ≥ r ≥ 1`:
1. Exact minimax duality `nuCycStar D = tauFvsStar D`,
2. Sharp lower bound `(r + 1) / 2 ≤ nuCycStar D`, and
3. Explicit attainment of a fractional directed-cycle packing `y` of total weight `≥ (r + 1) / 2`. -/
theorem ai_yi_fractional_cycle_packing_ge [Nonempty V] (D : Digraph V) (r : ℕ) (hr : 1 ≤ r)
    (hdeg : ∀ v : V, r ≤ outDeg D v) :
    nuCycStar D = tauFvsStar D ∧
    ((r + 1 : ℝ) / 2) ≤ nuCycStar D ∧
    ∃ y : CycleSet D → ℝ, IsFracCyclePacking D y ∧ ((r + 1 : ℝ) / 2) ≤ ∑ C : CycleSet D, y C := by
  obtain ⟨c₀, hc₀⟩ := exists_directedCycle_of_minOutDeg_pos D (fun v => hr.trans (hdeg v))
  have : Nonempty (CycleSet D) := ⟨⟨c₀.toFinset, c₀, hc₀, rfl⟩⟩
  have hrow_pos : ∀ C : CycleSet D, 0 < ∑ v : V, cycleIncidence D C v := by
    intro C
    rcases C with ⟨S, c, ⟨hne, hnd, hw, hl⟩, rfl⟩
    have hsum : ∑ v : V, cycleIncidence D ⟨c.toFinset, c, ⟨hne, hnd, hw, hl⟩, rfl⟩ v =
        (c.toFinset.card : ℝ) := by
      simp only [cycleIncidence, Finset.sum_boole, Nat.cast_inj]
      congr 1
      ext x
      simp
    rw [hsum]
    exact_mod_cast Finset.card_pos.mpr ⟨c.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩
  have hduality : nuCycStar D = tauFvsStar D :=
    (DATG.Core.DPCG.tauStar_eq_nuStar hrow_pos).symm
  have htau_ge : ((r + 1 : ℝ) / 2) ≤ tauFvsStar D := by
    unfold tauFvsStar DATG.Core.DPCG.tauStar
    have hne_cov : {s : ℝ | ∃ x : V → ℝ, DATG.Core.DPCG.IsCover (cycleIncidence D) x ∧
        s = ∑ v : V, x v}.Nonempty := by
      refine ⟨(Fintype.card V : ℝ), fun _ => 1, ⟨fun _ => zero_le_one, fun C => ?_⟩, by simp⟩
      rcases C.2 with ⟨c, ⟨hne, _, _, _⟩, hS⟩
      change 1 ≤ ∑ v : V, cycleIncidence D C v * 1
      simp only [mul_one, cycleIncidence, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      have hpos : 1 ≤ C.1.card := Finset.card_pos.mpr
        ⟨c.head hne, hS ▸ List.mem_toFinset.mpr (List.head_mem hne)⟩
      exact_mod_cast hpos
    refine le_csInf hne_cov ?_
    rintro s ⟨x, hxCov, rfl⟩
    have hFVS : IsFracFVS D x := by
      refine ⟨hxCov.1, fun c hc => ?_⟩
      let C : CycleSet D := ⟨c.toFinset, c, hc, rfl⟩
      have h1 := hxCov.2 C
      have hmat : DATG.Core.DPCG.matVec (cycleIncidence D) x C = ∑ v ∈ c.toFinset, x v := by
        simp only [DATG.Core.DPCG.matVec, cycleIncidence, C, ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      linarith
    exact ai_yi_fracFVS_ge D r hr hdeg hFVS
  -- Construct an explicit optimal fractional cycle packing `y` from `DATG.Core.DPCG.exists_colMax_eq_vDual`.
  have hv_pos : 0 < DATG.Core.DPCG.vDual (cycleIncidence D) :=
    DATG.Core.DPCG.vDual_pos_of_row_pos hrow_pos
  obtain ⟨y₀, hy₀⟩ := DATG.Core.DPCG.exists_colMax_eq_vDual (cycleIncidence D)
  let y : CycleSet D → ℝ := fun C => (DATG.Core.DPCG.vDual (cycleIncidence D))⁻¹ * y₀ C
  have hy_pack : IsFracCyclePacking D y := by
    refine ⟨fun C => mul_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)) (y₀.nonneg C), fun v => ?_⟩
    have hcol : DATG.Core.DPCG.matTVec (cycleIncidence D) y₀ v ≤
        DATG.Core.DPCG.vDual (cycleIncidence D) := by
      rw [← hy₀]
      exact DATG.Core.DPCG.le_colMax (cycleIncidence D) y₀ v
    have hsum_eq : (∑ C : CycleSet D, if v ∈ C.1 then y C else 0) =
        (DATG.Core.DPCG.vDual (cycleIncidence D))⁻¹ *
          DATG.Core.DPCG.matTVec (cycleIncidence D) y₀ v := by
      simp only [DATG.Core.DPCG.matTVec, cycleIncidence, y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => ?_
      split_ifs <;> ring
    rw [hsum_eq, inv_mul_le_iff₀ hv_pos, mul_one]
    exact hcol
  have hy_sum : ∑ C : CycleSet D, y C = nuCycStar D := by
    have hnu_eq : nuCycStar D = (DATG.Core.DPCG.vDual (cycleIncidence D))⁻¹ :=
      DATG.Core.DPCG.nuStar_eq_inv_vDual hrow_pos
    rw [hnu_eq, ← Finset.mul_sum, y₀.sum_eq_one, mul_one]
  refine ⟨hduality, hduality ▸ htau_ge, y, hy_pack, by rw [hy_sum, hduality]; exact htau_ge⟩

/-! ### General Structural Corollaries (Fractional Acyclic Covers & Girth–Out-Degree) -/

/-- A vertex subset `I` is acyclic in `D` if it contains no directed cycle of `D`. -/
def IsAcyclicSubset (D : Digraph V) (I : Finset V) : Prop :=
  ∀ c : List V, IsDirectedCycle D c → ∃ v ∈ c, v ∉ I

/-- **General Fractional Acyclic-Cover Floor:**
If a nonnegative weight `w` supported on acyclic subsets of `D` covers every vertex to weight `≥ 1`
with total mass `χ = ∑ I, w I > 0`, and `δ^+(D) ≥ r ≥ 1`, then
`(r + 1) / 2 ≤ |V| * (1 - 1 / χ)`. -/
theorem frac_acyclic_cover_lower_bound [Nonempty V] (D : Digraph V) (r : ℕ) (hr : 1 ≤ r)
    (hdeg : ∀ v : V, r ≤ outDeg D v)
    (w : Finset V → ℝ) (hw_nn : ∀ I, 0 ≤ w I)
    (hw_supp : ∀ I, 0 < w I → IsAcyclicSubset D I)
    (hcov : ∀ v : V, (1 : ℝ) ≤ ∑ I : Finset V, if v ∈ I then w I else 0) :
    let χ : ℝ := ∑ I : Finset V, w I
    0 < χ ∧ ((r + 1 : ℝ) / 2) ≤ (Fintype.card V : ℝ) * (1 - 1 / χ) := by
  intro χ
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hχ_ge_one : (1 : ℝ) ≤ χ := by
    calc (1 : ℝ) ≤ ∑ I : Finset V, if v₀ ∈ I then w I else 0 := hcov v₀
      _ ≤ ∑ I : Finset V, w I := Finset.sum_le_sum fun I _ => by
          split_ifs
          · exact le_rfl
          · exact hw_nn I
  have hχ_pos : 0 < χ := by linarith
  refine ⟨hχ_pos, ?_⟩
  let x : V → ℝ := fun v => (∑ I : Finset V, if v ∉ I then w I else 0) / χ
  have hx_fvs : IsFracFVS D x := by
    refine ⟨fun v => div_nonneg
      (Finset.sum_nonneg fun I _ => by by_cases hv : v ∈ I <;> simp [hv, hw_nn I])
      (le_of_lt hχ_pos), fun c hc => ?_⟩
    rw [← Finset.sum_div, one_le_div hχ_pos]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun I _ => ?_
    by_cases hIpos : 0 < w I
    · obtain ⟨v, hvc, hvI⟩ := hw_supp I hIpos c hc
      calc w I = (if v ∉ I then w I else 0) := by simp [hvI]
        _ ≤ ∑ u ∈ c.toFinset, if u ∉ I then w I else 0 :=
            Finset.single_le_sum (f := fun u => if u ∉ I then w I else 0)
              (fun u _ => by by_cases hu : u ∈ I <;> simp [hu, hw_nn I])
              (List.mem_toFinset.mpr hvc)
    · have hI0 : w I = 0 := le_antisymm (not_lt.mp hIpos) (hw_nn I)
      rw [hI0]
      exact Finset.sum_nonneg fun u _ => by by_cases hu : u ∈ I <;> simp [hu]
  have hbound := ai_yi_fracFVS_ge D r hr hdeg hx_fvs
  have hx_le : ∀ v : V, x v ≤ 1 - 1 / χ := by
    intro v
    have hsplit : (∑ I : Finset V, if v ∈ I then w I else 0) +
        (∑ I : Finset V, if v ∉ I then w I else 0) = χ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hv : v ∈ I <;> simp [hv]
    have hnot : (∑ I : Finset V, if v ∉ I then w I else 0) ≤ χ - 1 := by linarith [hcov v]
    have hdiv : (χ - 1) / χ = 1 - 1 / χ := by
      rw [sub_div, div_self (ne_of_gt hχ_pos)]
    dsimp only [x]
    rw [← hdiv]
    exact div_le_div_of_nonneg_right hnot (le_of_lt hχ_pos)
  have hsum_le : ∑ v : V, x v ≤ (Fintype.card V : ℝ) * (1 - 1 / χ) := by
    calc ∑ v : V, x v ≤ ∑ _v : V, (1 - 1 / χ) := Finset.sum_le_sum fun v _ => hx_le v
      _ = (Fintype.card V : ℝ) * (1 - 1 / χ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- **General Girth–Out-Degree Bound (Direct Corollary of Ai–Yi Theorem 3.1):**
If every simple directed cycle in a nonempty finite loopless digraph `D` has length at least `g ≥ 1`
and `δ^+(D) ≥ r ≥ 1`, then `g * (r + 1) ≤ 2 * |V|`. -/
theorem girth_mul_minOutDeg_add_one_le [Nonempty V] (D : Digraph V) (r g : ℕ)
    (hr : 1 ≤ r) (hg : 1 ≤ g)
    (hdeg : ∀ v : V, r ≤ outDeg D v)
    (hgirth : ∀ c : List V, IsDirectedCycle D c → g ≤ c.length) :
    g * (r + 1) ≤ 2 * Fintype.card V := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  let z : V → ℝ := fun _ => (2 : ℝ) / (g : ℝ)
  have hz : IsFeasibleCyclePrice D z := by
    refine ⟨fun _ => by positivity, fun c hc => ?_⟩
    have hlen : (g : ℝ) ≤ (c.length : ℝ) := by exact_mod_cast hgirth c hc
    have hsum : (c.map z).sum = (c.length : ℝ) * ((2 : ℝ) / (g : ℝ)) := by
      simp [z]
    rw [hsum, mul_div_assoc', le_div_iff₀ hg_pos]
    linarith
  have hbound := ai_yi_cycle_price_ge_delta_add_one D r hr hdeg hz
  have hsumz : ∑ _v : V, z _v = (Fintype.card V : ℝ) * ((2 : ℝ) / (g : ℝ)) := by
    simp [z]
  rw [hsumz, mul_div_assoc', le_div_iff₀ hg_pos] at hbound
  have hreal : ((g * (r + 1) : ℕ) : ℝ) ≤ ((2 * Fintype.card V : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hreal

end FractionalCyclePacking

/-! ## Section 4: Karp's Minimum Cycle Mean & Tropical Potential Duality (1978) -/

section KarpMinCycleMean

open DATG.Core.Coverage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total arc weight along a vertex list treated as a directed walk. -/
def walkWeight {W : Type*} (w : W → W → ℝ) : List W → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: t => w u v + walkWeight w (v :: t)

/-- Total arc weight around a nonempty vertex list treated as a closed walk
`(v₀ → v₁ → ⋯ → v_{k-1} → v₀)`. -/
def cycleWeight {W : Type*} (w : W → W → ℝ) : List W → ℝ
  | [] => 0
  | v :: t => walkWeight w (v :: t ++ [v])

/-- Average arc weight `cycleWeight w c / |c|` of a cycle (or nonempty closed walk). -/
noncomputable def cycleMean {W : Type*} (w : W → W → ℝ) (c : List W) : ℝ :=
  cycleWeight w c / (c.length : ℝ)

/-- **Tropical Potential Feasibility (Bellman–Ford convention):**
`HasTropicalPotential D w μ` asserts existence of a vertex potential `π : V → ℝ` such that
`π v + μ ≤ π u + w u v` (equivalently `μ ≤ w u v + π u - π v`, or `π v ≤ π u + (w u v - μ)`)
on every directed arc `u → v` of `D`. -/
def HasTropicalPotential (D : Digraph V) (w : V → V → ℝ) (μ : ℝ) : Prop :=
  ∃ π : V → ℝ, ∀ u v : V, D.adj u v → π v + μ ≤ π u + w u v

/-- Minimum cycle mean `μ*(D, w)` over all simple directed cycles of `D`. -/
noncomputable def minCycleMean (D : Digraph V) (w : V → V → ℝ) : ℝ :=
  sInf { m : ℝ | ∃ c : List V, IsDirectedCycle D c ∧ cycleMean w c = m }

/-- The finite set of all `k`-edge directed walks in `D` ending at `v`, indexed as functions
`Fin (k + 1) → V`. -/
noncomputable def kWalkSet (D : Digraph V) (k : ℕ) (v : V) : Finset (Fin (k + 1) → V) :=
  Finset.univ.filter fun f =>
    f (Fin.last k) = v ∧ ∀ i : Fin k, D.adj (f i.castSucc) (f i.succ)

/-- Total arc weight of a `k`-edge walk `f : Fin (k + 1) → V`. -/
def kWalkWeight (w : V → V → ℝ) {k : ℕ} (f : Fin (k + 1) → V) : ℝ :=
  ∑ i : Fin k, w (f i.castSucc) (f i.succ)

/-- Karp's `F_k(v)`: minimum weight of a `k`-edge directed walk in `D` ending at `v`. -/
noncomputable def minWalkWeight (D : Digraph V) (w : V → V → ℝ) (k : ℕ) (v : V) : ℝ :=
  sInf { r : ℝ | ∃ f ∈ kWalkSet D k v, kWalkWeight w f = r }

/-! ### Elementary Walk-Weight & Closed-Walk Algebra -/

omit [Fintype V] [DecidableEq V] in
private lemma walkWeight_append_singleton (w : V → V → ℝ) :
    ∀ {p : List V} (hp : p ≠ []) (x : V),
      walkWeight w (p ++ [x]) = walkWeight w p + w (p.getLast hp) x
  | [], hp, _ => (hp rfl).elim
  | [a], _, x => by simp [walkWeight]
  | a :: b :: t, _, x => by
    have ih := walkWeight_append_singleton w (List.cons_ne_nil b t) x
    simp only [List.cons_append, walkWeight, List.getLast_cons (List.cons_ne_nil b t)]
    change w a b + walkWeight w (b :: t ++ [x]) = _
    linarith

omit [Fintype V] [DecidableEq V] in
private lemma cycleWeight_eq_walkWeight_add (w : V → V → ℝ) {c : List V} (hc : c ≠ []) :
    cycleWeight w c = walkWeight w c + w (c.getLast hc) (c.head hc) := by
  cases c with
  | nil => exact (hc rfl).elim
  | cons v t =>
    simpa [cycleWeight] using walkWeight_append_singleton w (List.cons_ne_nil v t) v

omit [Fintype V] [DecidableEq V] in
private lemma walkWeight_dropLast_append (w : V → V → ℝ) :
    ∀ {p q : List V} (hp : p ≠ []) (hq : q ≠ []),
      p.getLast hp = q.head hq →
      walkWeight w (p.dropLast ++ q) = walkWeight w p + walkWeight w q
  | [], _, hp, _, _ => (hp rfl).elim
  | [a], q, _, hq, heq => by
    cases q with
    | nil => exact (hq rfl).elim
    | cons b t => simp [walkWeight]
  | a :: b :: t, q, _, hq, heq => by
    have hdrop : (a :: b :: t).dropLast = a :: (b :: t).dropLast := rfl
    rw [hdrop, List.cons_append]
    have ih := walkWeight_dropLast_append w (List.cons_ne_nil b t) hq
      (by simpa [List.getLast_cons (List.cons_ne_nil b t)] using heq)
    cases hbt : (b :: t).dropLast with
    | nil =>
      cases t with
      | nil =>
        cases q with
        | nil => exact (hq rfl).elim
        | cons q0 qt =>
          simp only [List.getLast_cons (List.cons_ne_nil b []), List.getLast_singleton,
            List.head_cons] at heq
          subst heq
          simp [walkWeight]
      | cons c t' => simp at hbt
    | cons x xs =>
      have hx : x = b := by
        cases t with
        | nil => simp at hbt
        | cons c t' =>
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil c t'), List.cons.injEq] at hbt
          exact hbt.1.symm
      rw [hx, List.cons_append]
      simp only [walkWeight]
      rw [hbt, hx, List.cons_append] at ih
      linarith

omit [Fintype V] [DecidableEq V] in
private lemma walkWeight_shift (w : V → V → ℝ) (μ : ℝ) :
    ∀ {p : List V}, p ≠ [] →
      walkWeight (fun u v => w u v - μ) p = walkWeight w p - μ * ((p.length - 1 : ℕ) : ℝ)
  | [], hp => (hp rfl).elim
  | [_], _ => by simp [walkWeight]
  | a :: b :: t, _ => by
    have ih := walkWeight_shift w μ (List.cons_ne_nil b t)
    simp only [walkWeight, List.length_cons, Nat.add_sub_cancel] at ih ⊢
    have hcast : ((t.length + 1 : ℕ) : ℝ) = (t.length : ℝ) + 1 := by push_cast; ring
    rw [ih, hcast]
    ring

omit [Fintype V] [DecidableEq V] in
private lemma cycleWeight_shift (w : V → V → ℝ) (μ : ℝ) {c : List V} (hc : c ≠ []) :
    cycleWeight (fun u v => w u v - μ) c = cycleWeight w c - μ * (c.length : ℝ) := by
  cases c with
  | nil => exact (hc rfl).elim
  | cons v t =>
    have hne : v :: t ++ [v] ≠ [] := List.cons_ne_nil _ _
    have h := walkWeight_shift w μ hne
    simp only [cycleWeight, List.length_append, List.length_cons, List.length_nil,
      Nat.add_sub_cancel] at h ⊢
    exact h

omit [Fintype V] [DecidableEq V] in
private lemma walkWeight_remove_loop (w : V → V → ℝ) (l₁ l₂ l₃ : List V) (a : V) :
    walkWeight w (l₁ ++ a :: l₂ ++ a :: l₃) =
      walkWeight w (l₁ ++ a :: l₃) + cycleWeight w (a :: l₂) := by
  have hdl_snoc : ∀ (xs : List V) (x : V), (xs ++ [x]).dropLast = xs := by
    intro xs x
    induction xs with
    | nil => rfl
    | cons y ys ih => simp [List.dropLast_cons_of_ne_nil, ih]
  have h1 : l₁ ++ a :: l₂ ++ a :: l₃ =
      ((l₁ ++ [a]).dropLast ++ (a :: l₂ ++ [a])).dropLast ++ (a :: l₃) := by
    have hne_mid : a :: l₂ ++ [a] ≠ [] := List.cons_ne_nil _ _
    rw [hdl_snoc l₁ a, List.dropLast_append_of_ne_nil hne_mid,
      show a :: l₂ ++ [a] = (a :: l₂) ++ [a] from rfl, hdl_snoc (a :: l₂) a]
  have h2 : l₁ ++ a :: l₃ = (l₁ ++ [a]).dropLast ++ (a :: l₃) := by simp
  have hne1 : l₁ ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hne2 : a :: l₂ ++ [a] ≠ [] := List.cons_ne_nil _ _
  have hne3 : a :: l₃ ≠ [] := List.cons_ne_nil _ _
  have hne12 : (l₁ ++ [a]).dropLast ++ (a :: l₂ ++ [a]) ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ hne2
  have hwA := walkWeight_dropLast_append w hne12 hne3 (by simp)
  have hwB := walkWeight_dropLast_append w hne1 hne2 (by simp)
  have hwC := walkWeight_dropLast_append w hne1 hne3 (by simp)
  rw [h1, hwA, hwB, h2, hwC]
  simp only [cycleWeight]
  ring

omit [Fintype V] [DecidableEq V] in
private lemma isWalk_getElem {D : Digraph V} :
    ∀ {p : List V}, IsWalk D p →
      ∀ (i : ℕ) (hi : i + 1 < p.length), D.adj p[i] p[i + 1]
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | a :: b :: t, hw, 0, _ => hw.1
  | a :: b :: t, hw, i + 1, hi =>
    isWalk_getElem hw.2 i (by simpa using hi)

omit [Fintype V] [DecidableEq V] in
private lemma isWalk_ofFn_iff {D : Digraph V} :
    ∀ {k : ℕ} (f : Fin (k + 1) → V),
      IsWalk D (List.ofFn f) ↔ ∀ i : Fin k, D.adj (f i.castSucc) (f i.succ)
  | 0, f => by simp [List.ofFn_succ, IsWalk]
  | k + 1, f => by
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [IsWalk]
    have ih := isWalk_ofFn_iff (D := D) (k := k) (fun i => f i.succ)
    rw [List.ofFn_succ] at ih
    rw [ih]
    constructor
    · rintro ⟨h0, hrest⟩ i
      refine Fin.cases ?_ ?_ i
      · exact h0
      · intro j
        exact hrest j
    · intro hall
      exact ⟨hall 0, fun j => hall j.succ⟩

omit [Fintype V] [DecidableEq V] in
private lemma walkWeight_ofFn (w : V → V → ℝ) :
    ∀ {k : ℕ} (f : Fin (k + 1) → V),
      walkWeight w (List.ofFn f) = kWalkWeight w f
  | 0, f => by simp [List.ofFn_succ, walkWeight, kWalkWeight]
  | k + 1, f => by
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [walkWeight]
    have ih := walkWeight_ofFn w (k := k) (fun i => f i.succ)
    rw [List.ofFn_succ] at ih
    rw [ih]
    simp only [kWalkWeight, Fin.sum_univ_succ]
    rfl

omit [Fintype V] [DecidableEq V] in
private lemma ofFn_getLast {k : ℕ} (f : Fin (k + 1) → V) :
    (List.ofFn f).getLast (by simp) = f (Fin.last k) := by
  rw [List.getLast_eq_getElem, List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp [Fin.last]

omit [Fintype V] [DecidableEq V] in
private lemma ofFn_head {k : ℕ} (f : Fin (k + 1) → V) :
    (List.ofFn f).head (by simp) = f 0 := by
  rw [List.head_eq_getElem, List.getElem_ofFn]
  rfl

omit [Fintype V] [DecidableEq V] in
private lemma ofFn_eq_of_length {q : List V} {k : ℕ} (hk : k + 1 = q.length) :
    List.ofFn (fun i : Fin (k + 1) => q[i.1]'(by omega)) = q := by
  apply List.ext_getElem
  · simp [hk]
  · intro i h1 h2
    rw [List.getElem_ofFn]

omit [Fintype V] [DecidableEq V] in
private lemma walk_potential_telescope {D : Digraph V} {w : V → V → ℝ} {π : V → ℝ} {μ : ℝ}
    (hπ : ∀ u v : V, D.adj u v → π v + μ ≤ π u + w u v) :
    ∀ {p : List V} (hp : p ≠ []), IsWalk D p →
      π (p.getLast hp) + μ * ((p.length - 1 : ℕ) : ℝ) ≤ π (p.head hp) + walkWeight w p
  | [], hp, _ => (hp rfl).elim
  | [a], _, _ => by simp [walkWeight]
  | a :: b :: t, _, hw => by
    have ih := walk_potential_telescope hπ (List.cons_ne_nil b t) hw.2
    have hstep := hπ a b hw.1
    simp only [List.getLast_cons (List.cons_ne_nil b t), List.head_cons, walkWeight,
      List.length_cons, Nat.add_sub_cancel] at ih ⊢
    have hcast : ((t.length + 1 : ℕ) : ℝ) = (t.length : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith

omit [Fintype V] [DecidableEq V] in
/-- **Weak Potential–Cycle Duality:**
Any feasible tropical potential `π` at level `μ` bounds every closed walk average and every
directed cycle mean from below by `μ`. -/
theorem weak_potential_cycle_duality {D : Digraph V} {w : V → V → ℝ} {π : V → ℝ} {μ : ℝ}
    (hπ : ∀ u v : V, D.adj u v → π v + μ ≤ π u + w u v) :
    (∀ c : List V, ∀ hne : c ≠ [], IsWalk D c → D.adj (c.getLast hne) (c.head hne) →
      μ * (c.length : ℝ) ≤ cycleWeight w c) ∧
    (∀ c : List V, IsDirectedCycle D c → μ ≤ cycleMean w c) := by
  have hclosed : ∀ c : List V, ∀ hne : c ≠ [], IsWalk D c → D.adj (c.getLast hne) (c.head hne) →
      μ * (c.length : ℝ) ≤ cycleWeight w c := by
    intro c hne hw hclose
    have htel := walk_potential_telescope hπ hne hw
    have hlast := hπ (c.getLast hne) (c.head hne) hclose
    rw [cycleWeight_eq_walkWeight_add w hne]
    have hlen_pos : 1 ≤ c.length := List.length_pos_iff.mpr hne
    have hcast : ((c.length - 1 : ℕ) : ℝ) + 1 = (c.length : ℝ) := by
      rw [Nat.cast_sub hlen_pos]
      push_cast
      ring
    have hmul : μ * (c.length : ℝ) = μ * ((c.length - 1 : ℕ) : ℝ) + μ := by
      rw [← hcast]
      ring
    linarith
  refine ⟨hclosed, fun c ⟨hne, _, hw, hclose⟩ => ?_⟩
  unfold cycleMean
  have hpos : (0 : ℝ) < (c.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
  rw [le_div_iff₀ hpos]
  exact hclosed c hne hw hclose

omit [Fintype V] [DecidableEq V] in
private lemma isWalk_append_singleton_last {D : Digraph V} :
    ∀ {p : List V} (hp : p ≠ []) {x : V},
      IsWalk D (p ++ [x]) → D.adj (p.getLast hp) x
  | [], hp, _, _ => (hp rfl).elim
  | [a], _, x, hw => hw.1
  | _ :: b :: t, _, x, hw => by
    simpa [List.getLast_cons (List.cons_ne_nil b t)] using
      isWalk_append_singleton_last (List.cons_ne_nil b t) hw.2

omit [Fintype V] [DecidableEq V] in
private lemma closedWalk_weight_nonneg_of_cycles {D : Digraph V} {w' : V → V → ℝ}
    (hcyc : ∀ c : List V, IsDirectedCycle D c → 0 ≤ cycleWeight w' c) :
    ∀ {c : List V} (hne : c ≠ []), IsWalk D c → D.adj (c.getLast hne) (c.head hne) →
      0 ≤ cycleWeight w' c := by
  intro c
  induction hn : c.length using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro hne hw hclose
    by_cases hnd : c.Nodup
    · exact hcyc c ⟨hne, hnd, hw, hclose⟩
    · obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split hnd
      let c₁ : List V := l₁ ++ a :: l₃
      let c₂ : List V := a :: l₂
      have hc₁_ne : c₁ ≠ [] := by simp [c₁]
      have hc₂_ne : c₂ ≠ [] := List.cons_ne_nil _ _
      have hc₁_len : c₁.length < n := by
        rw [← hn]; simp only [c₁, List.length_append, List.length_cons]; omega
      have hc₂_len : c₂.length < n := by
        rw [← hn]; simp only [c₂, List.length_append, List.length_cons]; omega
      have hc₁_walk : IsWalk D c₁ := isWalk_remove_loop hw
      have hc₁_close : D.adj (c₁.getLast hc₁_ne) (c₁.head hc₁_ne) := by
        have hh : c₁.head hc₁_ne = (l₁ ++ a :: l₂ ++ a :: l₃).head hne := by
          cases l₁ <;> simp [c₁]
        have hl : c₁.getLast hc₁_ne = (l₁ ++ a :: l₂ ++ a :: l₃).getLast hne := by
          have hA : c₁.getLast hc₁_ne = (a :: l₃).getLast (List.cons_ne_nil _ _) :=
            List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
          have hB : (l₁ ++ a :: l₂ ++ a :: l₃).getLast hne =
              (a :: l₃).getLast (List.cons_ne_nil _ _) :=
            List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
          exact hA.trans hB.symm
        rw [hh, hl]; exact hclose
      have hc₂_full : IsWalk D (a :: l₂ ++ [a]) := by
        have hsplit : l₁ ++ a :: l₂ ++ a :: l₃ = l₁ ++ ((a :: l₂ ++ [a]) ++ l₃) := by simp
        rw [hsplit] at hw
        exact isWalk_of_append_left (isWalk_of_append_right hw)
      have hc₂_walk : IsWalk D c₂ := isWalk_of_append_left hc₂_full
      have hc₂_close : D.adj (c₂.getLast hc₂_ne) (c₂.head hc₂_ne) := by
        simpa [c₂] using isWalk_append_singleton_last hc₂_ne hc₂_full
      have h1 := ih c₁.length hc₁_len rfl hc₁_ne hc₁_walk hc₁_close
      have h2 := ih c₂.length hc₂_len rfl hc₂_ne hc₂_walk hc₂_close
      have hhead_eq : c₁.head hc₁_ne = (l₁ ++ a :: l₂ ++ a :: l₃).head hne := by
        cases l₁ <;> simp [c₁]
      have hdecomp : cycleWeight w' (l₁ ++ a :: l₂ ++ a :: l₃) =
          cycleWeight w' c₁ + cycleWeight w' c₂ := by
        have hA : cycleWeight w' (l₁ ++ a :: l₂ ++ a :: l₃) =
            walkWeight w' (l₁ ++ a :: l₂ ++ a :: (l₃ ++ [(l₁ ++ a :: l₂ ++ a :: l₃).head hne])) := by
          cases l₁ with
          | nil => simp [cycleWeight]
          | cons x xs => simp [cycleWeight]
        have hB : cycleWeight w' c₁ =
            walkWeight w' (l₁ ++ a :: (l₃ ++ [(l₁ ++ a :: l₂ ++ a :: l₃).head hne])) := by
          rw [← hhead_eq]
          cases l₁ with
          | nil => simp [c₁, cycleWeight]
          | cons x xs => simp [c₁, cycleWeight]
        rw [hA, hB]
        exact walkWeight_remove_loop w' l₁ l₂ (l₃ ++ [(l₁ ++ a :: l₂ ++ a :: l₃).head hne]) a
      linarith

/-- Bellman–Ford shortest-walk potential construction: if every simple directed cycle has
nonnegative weight under `w'`, then the minimum weight `π v` over all walks of `< |V|` edges
ending at `v` bounds EVERY walk ending at `v` and satisfies `π v ≤ π u + w' u v` on every arc. -/
private lemma exists_bellman_ford_potential (D : Digraph V) (w' : V → V → ℝ)
    (hcyc : ∀ c : List V, IsDirectedCycle D c → 0 ≤ cycleWeight w' c) :
    ∃ π : V → ℝ,
      (∀ u v : V, D.adj u v → π v ≤ π u + w' u v) ∧
      (∀ v : V, ∃ k < Fintype.card V, ∃ f ∈ kWalkSet D k v, kWalkWeight w' f = π v) ∧
      (∀ v : V, ∀ q : List V, ∀ hq : q ≠ [], IsWalk D q → q.getLast hq = v →
        π v ≤ walkWeight w' q) := by
  let S : V → Finset ℝ := fun v =>
    (Finset.range (Fintype.card V)).biUnion fun k =>
      (kWalkSet D k v).image (kWalkWeight w')
  have hSne : ∀ v : V, (S v).Nonempty := by
    intro v
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    refine ⟨0, Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hcard_pos, ?_⟩⟩
    refine Finset.mem_image.mpr ⟨fun _ => v, ?_, by simp [kWalkWeight]⟩
    simp [kWalkSet]
  let π : V → ℝ := fun v => (S v).min' (hSne v)
  have hpi_att : ∀ v : V, ∃ k < Fintype.card V, ∃ f ∈ kWalkSet D k v, kWalkWeight w' f = π v := by
    intro v
    have hmem : π v ∈ S v := Finset.min'_mem (S v) (hSne v)
    rcases Finset.mem_biUnion.mp hmem with ⟨k, hk, hkf⟩
    rcases Finset.mem_image.mp hkf with ⟨f, hf, hfeq⟩
    exact ⟨k, Finset.mem_range.mp hk, f, hf, hfeq⟩
  have hpi_le_walk : ∀ (v : V) (q : List V) (hq : q ≠ []),
      IsWalk D q → q.getLast hq = v → π v ≤ walkWeight w' q := by
    intro v q
    induction hn : q.length using Nat.strong_induction_on generalizing q with
    | _ n ih =>
      intro hq hqw hqlast
      by_cases hlen : q.length ≤ Fintype.card V
      · have hqpos : 1 ≤ q.length := List.length_pos_iff.mpr hq
        let k : ℕ := q.length - 1
        have hk_lt : k < Fintype.card V := by omega
        have hk1 : k + 1 = q.length := by omega
        let f : Fin (k + 1) → V := fun i => q[i.1]'(by omega)
        have hofFn : List.ofFn f = q := ofFn_eq_of_length hk1
        have hf_mem : f ∈ kWalkSet D k v := by
          rw [kWalkSet, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · have hgl : q.getLast hq = q[q.length - 1]'(by omega) := List.getLast_eq_getElem hq
            simpa [f, k, Fin.last, hgl] using hqlast
          · exact (isWalk_ofFn_iff f).mp (hofFn.symm ▸ hqw)
        have hwf : kWalkWeight w' f = walkWeight w' q := by
          rw [← walkWeight_ofFn w' f, hofFn]
        have hmemS : walkWeight w' q ∈ S v :=
          Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt,
            Finset.mem_image.mpr ⟨f, hf_mem, hwf⟩⟩
        exact Finset.min'_le (S v) _ hmemS
      · have hnotnd : ¬ q.Nodup := by
          intro hnd
          have hcard := hnd.length_le_card
          omega
        obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split hnotnd
        let q' : List V := l₁ ++ a :: l₃
        have hq'_ne : q' ≠ [] := by simp [q']
        have hq'_len : q'.length < n := by
          rw [← hn]; simp only [q', List.length_append, List.length_cons]; omega
        have hq'_walk : IsWalk D q' := isWalk_remove_loop hqw
        have hq'_last : q'.getLast hq'_ne = v := by
          have h1 : q'.getLast hq'_ne = (a :: l₃).getLast (List.cons_ne_nil _ _) :=
            List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
          have h2 : (l₁ ++ a :: l₂ ++ a :: l₃).getLast hq =
              (a :: l₃).getLast (List.cons_ne_nil _ _) :=
            List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
          rw [h1, ← h2, hqlast]
        have hih := ih q'.length hq'_len q' rfl hq'_ne hq'_walk hq'_last
        have hc_full : IsWalk D (a :: l₂ ++ [a]) := by
          have hsplit : l₁ ++ a :: l₂ ++ a :: l₃ = l₁ ++ ((a :: l₂ ++ [a]) ++ l₃) := by simp
          rw [hsplit] at hqw
          exact isWalk_of_append_left (isWalk_of_append_right hqw)
        have hc_ne : a :: l₂ ≠ [] := List.cons_ne_nil _ _
        have hc_walk : IsWalk D (a :: l₂) := isWalk_of_append_left hc_full
        have hc_close : D.adj ((a :: l₂).getLast hc_ne) ((a :: l₂).head hc_ne) := by
          simpa using isWalk_append_singleton_last hc_ne hc_full
        have hc_nn : 0 ≤ cycleWeight w' (a :: l₂) :=
          closedWalk_weight_nonneg_of_cycles hcyc hc_ne hc_walk hc_close
        have hrem := walkWeight_remove_loop w' l₁ l₂ l₃ a
        linarith
  have hpi_arc : ∀ u v : V, D.adj u v → π v ≤ π u + w' u v := by
    intro u v huv
    obtain ⟨k, _, f, hf, hfeq⟩ := hpi_att u
    rw [kWalkSet, Finset.mem_filter] at hf
    let p : List V := List.ofFn f
    have hp_ne : p ≠ [] := by simp [p]
    have hp_walk : IsWalk D p := (isWalk_ofFn_iff f).mpr hf.2.2
    have hp_last : p.getLast hp_ne = u := (ofFn_getLast f).trans hf.2.1
    have hpv_ne : p ++ [v] ≠ [] := List.append_ne_nil_of_left_ne_nil hp_ne [v]
    have hpv_walk : IsWalk D (p ++ [v]) :=
      isWalk_append_arc hp_ne (List.cons_ne_nil _ _) hp_walk trivial (by simpa [hp_last] using huv)
    have hle := hpi_le_walk v (p ++ [v]) hpv_ne hpv_walk (by simp)
    rw [walkWeight_append_singleton w' hp_ne v, hp_last, walkWeight_ofFn w' f, hfeq] at hle
    exact hle
  exact ⟨π, hpi_arc, hpi_att, hpi_le_walk⟩

/-- **Strong Potential–Cycle Duality (Bellman–Ford / Karp Min-Max Criterion):**
For any finite loopless digraph `D`, real arc weights `w`, and threshold `μ : ℝ`, a feasible
tropical potential at level `μ` exists if and only if every simple directed cycle of `D` has
mean weight at least `μ`. -/
theorem strong_potential_cycle_duality (D : Digraph V) (w : V → V → ℝ) (μ : ℝ) :
    HasTropicalPotential D w μ ↔ ∀ c : List V, IsDirectedCycle D c → μ ≤ cycleMean w c := by
  constructor
  · rintro ⟨π, hπ⟩
    exact (weak_potential_cycle_duality hπ).2
  · intro hcyc
    let w' : V → V → ℝ := fun u v => w u v - μ
    have hcyc' : ∀ c : List V, IsDirectedCycle D c → 0 ≤ cycleWeight w' c := by
      intro c hc
      have hne := hc.choose
      have hpos : (0 : ℝ) < (c.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
      have hmu := hcyc c hc
      unfold cycleMean at hmu
      rw [le_div_iff₀ hpos] at hmu
      rw [cycleWeight_shift w μ hne]
      linarith
    obtain ⟨π, hπ, _, _⟩ := exists_bellman_ford_potential D w' hcyc'
    exact ⟨π, fun u v huv => by have := hπ u v huv; dsimp only [w'] at this; linarith⟩

omit [DecidableEq V] in
/-- The set of all simple directed cycle means in a finite digraph is finite. -/
private lemma finite_cycleMean_set (D : Digraph V) (w : V → V → ℝ) :
    { m : ℝ | ∃ c : List V, IsDirectedCycle D c ∧ cycleMean w c = m }.Finite := by
  let allMeans : Finset ℝ :=
    (Finset.Icc 1 (Fintype.card V)).biUnion fun k =>
      (Finset.univ : Finset (Fin k → V)).image fun f => cycleMean w (List.ofFn f)
  refine allMeans.finite_toSet.subset ?_
  rintro m ⟨c, ⟨hne, hnd, _, _⟩, rfl⟩
  rw [Finset.mem_coe, Finset.mem_biUnion]
  refine ⟨c.length, Finset.mem_Icc.mpr ⟨List.length_pos_iff.mpr hne, hnd.length_le_card⟩, ?_⟩
  refine Finset.mem_image.mpr ⟨fun i => c[i.1], Finset.mem_univ _, ?_⟩
  congr 1
  apply List.ext_getElem
  · simp
  · intro i _ _; simp

/-- **Karp's Exact Minimum Cycle Mean Duality Theorem (1978):**
Whenever a finite loopless digraph `D` has at least one directed cycle, the minimum cycle mean
`μ*(D, w)` is attained by a simple directed cycle, admits an attaining tropical potential, and
equals `sSup { μ | HasTropicalPotential D w μ }`. -/
theorem karp_min_cycle_mean_duality (D : Digraph V) (w : V → V → ℝ)
    (hcyc : ∃ c : List V, IsDirectedCycle D c) :
    (∃ c : List V, IsDirectedCycle D c ∧ cycleMean w c = minCycleMean D w) ∧
    (∀ c : List V, IsDirectedCycle D c → minCycleMean D w ≤ cycleMean w c) ∧
    HasTropicalPotential D w (minCycleMean D w) ∧
    sSup { μ : ℝ | HasTropicalPotential D w μ } = minCycleMean D w := by
  let M : Set ℝ := { m : ℝ | ∃ c : List V, IsDirectedCycle D c ∧ cycleMean w c = m }
  have hMne : M.Nonempty := by
    obtain ⟨c, hc⟩ := hcyc
    exact ⟨cycleMean w c, c, hc, rfl⟩
  have hMfin : M.Finite := finite_cycleMean_set D w
  have hMmin : sInf M ∈ M := Set.Nonempty.csInf_mem hMne hMfin
  have hMbdd : BddBelow M := hMfin.bddBelow
  have hle : ∀ c : List V, IsDirectedCycle D c → minCycleMean D w ≤ cycleMean w c :=
    fun c hc => csInf_le hMbdd ⟨c, hc, rfl⟩
  have hatt : ∃ c : List V, IsDirectedCycle D c ∧ cycleMean w c = minCycleMean D w := by
    rcases hMmin with ⟨c, hc, heq⟩
    exact ⟨c, hc, heq⟩
  have hpot : HasTropicalPotential D w (minCycleMean D w) :=
    (strong_potential_cycle_duality D w (minCycleMean D w)).mpr hle
  have hsup : sSup { μ : ℝ | HasTropicalPotential D w μ } = minCycleMean D w := by
    apply le_antisymm
    · refine csSup_le ⟨minCycleMean D w, hpot⟩ ?_
      intro μ hμ
      obtain ⟨c, hc, hceq⟩ := hatt
      rw [← hceq]
      exact (strong_potential_cycle_duality D w μ).mp hμ c hc
    · refine le_csSup ?_ hpot
      refine ⟨minCycleMean D w, ?_⟩
      intro μ hμ
      obtain ⟨c, hc, hceq⟩ := hatt
      rw [← hceq]
      exact (strong_potential_cycle_duality D w μ).mp hμ c hc
  exact ⟨hatt, hle, hpot, hsup⟩

private lemma kWalkSet_nonempty_of_inDeg_pos (D : Digraph V)
    (hin : ∀ v : V, ∃ u : V, D.adj u v) :
    ∀ (k : ℕ) (v : V), (kWalkSet D k v).Nonempty
  | 0, v => ⟨fun _ => v, by simp [kWalkSet]⟩
  | k + 1, v => by
    obtain ⟨u, huv⟩ := hin v
    obtain ⟨f, hf⟩ := kWalkSet_nonempty_of_inDeg_pos D hin k u
    rw [kWalkSet, Finset.mem_filter] at hf
    let g : Fin (k + 2) → V := fun i => if h : i.1 < k + 1 then f ⟨i.1, h⟩ else v
    refine ⟨g, ?_⟩
    rw [kWalkSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, by simp [g, Fin.last], fun i => ?_⟩
    dsimp only [g]
    by_cases hi : i.1 < k
    · simp only [Fin.val_castSucc, Fin.val_succ, show i.1 < k + 1 by omega,
        show i.1 + 1 < k + 1 by omega, ↓reduceDIte]
      exact hf.2.2 ⟨i.1, hi⟩
    · have hieq : i.1 = k := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, show i.1 < k + 1 by omega,
        show ¬ (i.1 + 1 < k + 1) by omega, ↓reduceDIte]
      have hlast : f ⟨i.1, by omega⟩ = u := by
        have : (⟨i.1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hieq
        rw [this]
        exact hf.2.1
      rw [hlast]
      exact huv

private lemma minWalkWeight_mem_and_le (D : Digraph V) (w : V → V → ℝ) {k : ℕ} {v : V}
    (hne : (kWalkSet D k v).Nonempty) :
    (∃ f ∈ kWalkSet D k v, kWalkWeight w f = minWalkWeight D w k v) ∧
    (∀ f ∈ kWalkSet D k v, minWalkWeight D w k v ≤ kWalkWeight w f) := by
  let S : Set ℝ := { r : ℝ | ∃ f ∈ kWalkSet D k v, kWalkWeight w f = r }
  have hSfin : S.Finite := by
    refine ((kWalkSet D k v).image (kWalkWeight w)).finite_toSet.subset ?_
    rintro r ⟨f, hf, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨f, hf, rfl⟩)
  have hSne : S.Nonempty := by
    obtain ⟨f, hf⟩ := hne
    exact ⟨kWalkWeight w f, f, hf, rfl⟩
  have hmin : sInf S ∈ S := Set.Nonempty.csInf_mem hSne hSfin
  refine ⟨hmin, fun f hf => csInf_le hSfin.bddBelow ⟨f, hf, rfl⟩⟩

private lemma minWalkWeight_shift (D : Digraph V) (w : V → V → ℝ) (μ : ℝ) {k : ℕ} {v : V}
    (hne : (kWalkSet D k v).Nonempty) :
    minWalkWeight D (fun u x => w u x - μ) k v = minWalkWeight D w k v - (k : ℝ) * μ := by
  obtain ⟨f₁, hf₁, hf₁eq⟩ := (minWalkWeight_mem_and_le D w hne).1
  have hle₁ := (minWalkWeight_mem_and_le D w hne).2
  obtain ⟨f₂, hf₂, hf₂eq⟩ := (minWalkWeight_mem_and_le D (fun u x => w u x - μ) hne).1
  have hle₂ := (minWalkWeight_mem_and_le D (fun u x => w u x - μ) hne).2
  have hshift : ∀ f : Fin (k + 1) → V,
      kWalkWeight (fun u x => w u x - μ) f = kWalkWeight w f - (k : ℝ) * μ := by
    intro f
    simp [kWalkWeight, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hA : minWalkWeight D (fun u x => w u x - μ) k v ≤ minWalkWeight D w k v - (k : ℝ) * μ := by
    have := hle₂ f₁ hf₁
    rw [hshift f₁, hf₁eq] at this
    exact this
  have hB : minWalkWeight D w k v - (k : ℝ) * μ ≤ minWalkWeight D (fun u x => w u x - μ) k v := by
    have := hle₁ f₂ hf₂
    rw [← hf₂eq, hshift f₂]
    linarith
  linarith

/-- **Karp's Exact Minimum Cycle Mean DP Formula (1978):**
For every nonempty finite loopless digraph `D` in which every vertex has at least one in-neighbor
(in particular every strongly connected digraph of order `≥ 2`), letting `n = |V|` and
`F_k(v) = minWalkWeight D w k v`:
`μ*(D, w) = min_{v : V} max_{0 ≤ k < n} (F_n(v) - F_k(v)) / (n - k)`. -/
theorem karp_min_cycle_mean_formula [Nonempty V] (D : Digraph V) (w : V → V → ℝ)
    (hin : ∀ v : V, ∃ u : V, D.adj u v) :
    let n := Fintype.card V
    let val : V → Fin n → ℝ := fun v k =>
      (minWalkWeight D w n v - minWalkWeight D w k.1 v) / ((n - k.1 : ℕ) : ℝ)
    (∀ v : V, ∃ k : Fin n, minCycleMean D w ≤ val v k) ∧
    (∃ v : V, ∀ k : Fin n, val v k ≤ minCycleMean D w) ∧
    minCycleMean D w = sInf { m : ℝ | ∃ v : V, m = sSup { r : ℝ | ∃ k : Fin n, r = val v k } } := by
  intro n val
  have hdeg_op : ∀ v : V, 1 ≤ outDeg D.op v := by
    intro v
    obtain ⟨u, huv⟩ := hin v
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
  obtain ⟨c_op, ⟨hne_op, hnd_op, hw_op, hclose_op⟩⟩ :=
    exists_directedCycle_of_minOutDeg_pos D.op hdeg_op
  have hrev_walk : ∀ {p : List V}, IsWalk D.op p → IsWalk D p.reverse := by
    intro p
    induction p with
    | nil => intro _; trivial
    | cons a t ih =>
      intro hw
      cases t with
      | nil => trivial
      | cons b r =>
        rw [List.reverse_cons]
        have hbr_ne : (b :: r).reverse ≠ [] := by simp
        refine isWalk_append_arc hbr_ne (List.cons_ne_nil _ _) (ih hw.2) trivial ?_
        have hlast : (b :: r).reverse.getLast hbr_ne = b := by
          simp
        rw [hlast]
        exact hw.1
  have hhasCyc : ∃ c : List V, IsDirectedCycle D c := by
    refine ⟨c_op.reverse, List.reverse_ne_nil_iff.mpr hne_op,
      List.nodup_reverse.mpr hnd_op, hrev_walk hw_op, ?_⟩
    rw [List.getLast_reverse, List.head_reverse]
    exact hclose_op
  obtain ⟨⟨cstar, hcstar, hcstar_eq⟩, hle_all, _, _⟩ := karp_min_cycle_mean_duality D w hhasCyc
  let μstar := minCycleMean D w
  let w' : V → V → ℝ := fun u v => w u v - μstar
  have hcyc'_nn : ∀ c : List V, IsDirectedCycle D c → 0 ≤ cycleWeight w' c := by
    intro c hc
    have hne := hc.choose
    have hpos : (0 : ℝ) < (c.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
    have hmu := hle_all c hc
    unfold cycleMean at hmu
    rw [le_div_iff₀ hpos] at hmu
    rw [cycleWeight_shift w μstar hne]
    linarith
  obtain ⟨π, hπ_arc, hπ_att, hπ_le_walk⟩ := exists_bellman_ford_potential D w' hcyc'_nn
  have hval_shift : ∀ (v : V) (k : Fin n),
      val v k - μstar =
        (minWalkWeight D w' n v - minWalkWeight D w' k.1 v) / ((n - k.1 : ℕ) : ℝ) := by
    intro v k
    have hne_n := kWalkSet_nonempty_of_inDeg_pos D hin n v
    have hne_k := kWalkSet_nonempty_of_inDeg_pos D hin k.1 v
    rw [minWalkWeight_shift D w μstar hne_n, minWalkWeight_shift D w μstar hne_k]
    have hpos : (0 : ℝ) < ((n - k.1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt k.2
    have hsub : ((n - k.1 : ℕ) : ℝ) = (n : ℝ) - (k.1 : ℝ) := Nat.cast_sub (le_of_lt k.2)
    dsimp only [val]
    field_simp [ne_of_gt hpos]
    rw [hsub]
    ring
  -- Part 1: For every `v : V`, `∃ k : Fin n, μ* ≤ val v k` (by pigeonhole loop removal on an `n`-edge walk).
  have hpart1 : ∀ v : V, ∃ k : Fin n, μstar ≤ val v k := by
    intro v
    have hne_n := kWalkSet_nonempty_of_inDeg_pos D hin n v
    obtain ⟨fn, hfn, hfneq⟩ := (minWalkWeight_mem_and_le D w' hne_n).1
    rw [kWalkSet, Finset.mem_filter] at hfn
    let p : List V := List.ofFn fn
    have hp_len : p.length = n + 1 := by simp [p]
    have hp_walk : IsWalk D p := (isWalk_ofFn_iff fn).mpr hfn.2.2
    have hp_ne : p ≠ [] := by simp [p]
    have hp_last : p.getLast hp_ne = v := (ofFn_getLast fn).trans hfn.2.1
    have hp_notnd : ¬ p.Nodup := by
      intro hnd
      have := hnd.length_le_card
      omega
    obtain ⟨l₁, a, l₂, l₃, hp_eq⟩ := exists_dup_split hp_notnd
    let q : List V := l₁ ++ a :: l₃
    have hq_ne : q ≠ [] := by simp [q]
    have hq_walk : IsWalk D q := isWalk_remove_loop (hp_eq ▸ hp_walk)
    have hq_last : q.getLast hq_ne = v := by
      have h1 : q.getLast hq_ne = (a :: l₃).getLast (List.cons_ne_nil _ _) :=
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
      have h2 : p.getLast hp_ne = (a :: l₃).getLast (List.cons_ne_nil _ _) := by
        simp_rw [hp_eq]
        exact List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
      rw [h1, ← h2, hp_last]
    have hq_len_lt : q.length < n + 1 := by
      have : p.length = (l₁ ++ a :: l₂ ++ a :: l₃).length := congrArg List.length hp_eq
      simp only [List.length_append, List.length_cons] at this
      simp only [q, List.length_append, List.length_cons]
      omega
    have hq_len_pos : 1 ≤ q.length := List.length_pos_iff.mpr hq_ne
    let k : ℕ := q.length - 1
    have hk_lt : k < n := by omega
    have hk1 : k + 1 = q.length := by omega
    let fk : Fin (k + 1) → V := fun i => q[i.1]'(by omega)
    have hofFn_k : List.ofFn fk = q := ofFn_eq_of_length hk1
    have hfk_mem : fk ∈ kWalkSet D k v := by
      rw [kWalkSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, (isWalk_ofFn_iff fk).mp (hofFn_k.symm ▸ hq_walk)⟩
      have hgl : q.getLast hq_ne = q[q.length - 1]'(by omega) := List.getLast_eq_getElem hq_ne
      simpa [fk, k, Fin.last, hgl] using hq_last
    have hfk_le : minWalkWeight D w' k v ≤ walkWeight w' q := by
      have hne_k := kWalkSet_nonempty_of_inDeg_pos D hin k v
      have := (minWalkWeight_mem_and_le D w' hne_k).2 fk hfk_mem
      rwa [← walkWeight_ofFn w' fk, hofFn_k] at this
    have hc_full : IsWalk D (a :: l₂ ++ [a]) := by
      have hsplit : l₁ ++ a :: l₂ ++ a :: l₃ = l₁ ++ ((a :: l₂ ++ [a]) ++ l₃) := by simp
      have hpw' := hp_eq ▸ hp_walk
      rw [hsplit] at hpw'
      exact isWalk_of_append_left (isWalk_of_append_right hpw')
    have hc_ne : a :: l₂ ≠ [] := List.cons_ne_nil _ _
    have hc_nn : 0 ≤ cycleWeight w' (a :: l₂) :=
      closedWalk_weight_nonneg_of_cycles hcyc'_nn hc_ne (isWalk_of_append_left hc_full)
        (by simpa using isWalk_append_singleton_last hc_ne hc_full)
    have hw_le : walkWeight w' q ≤ minWalkWeight D w' n v := by
      rw [← hfneq, ← walkWeight_ofFn w' fn]
      change walkWeight w' q ≤ walkWeight w' p
      rw [hp_eq, walkWeight_remove_loop w' l₁ l₂ l₃ a]
      linarith
    refine ⟨⟨k, hk_lt⟩, ?_⟩
    have hshift := hval_shift v ⟨k, hk_lt⟩
    have hpos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk_lt
    have hnn : 0 ≤ (minWalkWeight D w' n v - minWalkWeight D w' k v) / ((n - k : ℕ) : ℝ) :=
      div_nonneg (by linarith) (le_of_lt hpos)
    linarith
  -- Part 2: `∃ v : V, ∀ k : Fin n, val v k ≤ μ*` (extend a shortest path to `cstar[0]` along `cstar`).
  have hpart2 : ∃ v : V, ∀ k : Fin n, val v k ≤ μstar := by
    rcases hcstar with ⟨hc_ne, _, hc_walk, hc_close⟩
    let m : ℕ := cstar.length
    have hm_pos : 0 < m := List.length_pos_iff.mpr hc_ne
    let cyc : ℕ → V := fun t => cstar[t % m]'(Nat.mod_lt t hm_pos)
    have hcyc_adj : ∀ t : ℕ, D.adj (cyc t) (cyc (t + 1)) := by
      intro t
      by_cases hlt : t % m + 1 < m
      · have hmod' : (t + 1) % m = t % m + 1 := by
          have hdm := Nat.div_add_mod t m
          have h1 : t + 1 = m * (t / m) + (t % m + 1) := by omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        simpa only [cyc, hmod'] using isWalk_getElem hc_walk (t % m) hlt
      · have htm : t % m = m - 1 := by
          have := Nat.mod_lt t hm_pos; omega
        have hmod' : (t + 1) % m = 0 := by
          have hdm := Nat.div_add_mod t m
          have hmul : m * (t / m + 1) = m * (t / m) + m := by ring
          have h1 : t + 1 = m * (t / m + 1) := by omega
          rw [h1, Nat.mul_mod_right]
        have hlast : cstar.getLast hc_ne = cstar[m - 1]'(by omega) := List.getLast_eq_getElem hc_ne
        have hhead : cstar.head hc_ne = cstar[0]'hm_pos := List.head_eq_getElem hc_ne
        simpa only [cyc, htm, hmod', ← hlast, ← hhead] using hc_close
    have hcyc_zero : cycleWeight w' cstar = 0 := by
      rw [cycleWeight_shift w μstar hc_ne]
      have hpos : (0 : ℝ) < (cstar.length : ℝ) := by exact_mod_cast hm_pos
      unfold cycleMean at hcstar_eq
      rw [div_eq_iff (ne_of_gt hpos)] at hcstar_eq
      linarith
    have hcyc_sum : ∑ t ∈ Finset.range m, w' (cyc t) (cyc (t + 1)) = cycleWeight w' cstar := by
      let fcyc : Fin (m + 1) → V := fun i => cyc i.1
      have hofFn_cyc : List.ofFn fcyc = cstar ++ [cstar.head hc_ne] := by
        apply List.ext_getElem
        · simp [m]
        · intro i h1 h2
          simp only [List.getElem_ofFn, fcyc, cyc]
          by_cases him : i < m
          · rw [List.getElem_append_left (by omega)]
            simp only [Nat.mod_eq_of_lt him]
          · have hieq : i = m := by simp [m] at h1; omega
            subst hieq
            rw [List.getElem_append_right (le_rfl : cstar.length ≤ cstar.length)]
            simp [Nat.mod_self, List.head_eq_getElem hc_ne]
      have hw_eq := walkWeight_ofFn w' fcyc
      rw [hofFn_cyc] at hw_eq
      have hcw : walkWeight w' (cstar ++ [cstar.head hc_ne]) = cycleWeight w' cstar := by
        cases cstar with
        | nil => exact (hc_ne rfl).elim
        | cons _ _ => rfl
      rw [hcw] at hw_eq
      rw [hw_eq]
      simp only [kWalkWeight, fcyc]
      rw [← Fin.sum_univ_eq_sum_range (fun t => w' (cyc t) (cyc (t + 1)))]
      rfl
    have hcyc_tight : ∀ t : ℕ, π (cyc (t + 1)) = π (cyc t) + w' (cyc t) (cyc (t + 1)) := by
      have hrange_tight : ∀ t ∈ Finset.range m,
          π (cyc t) + w' (cyc t) (cyc (t + 1)) - π (cyc (t + 1)) = 0 := by
        have hsum_zero : ∑ t ∈ Finset.range m,
            (π (cyc t) + w' (cyc t) (cyc (t + 1)) - π (cyc (t + 1))) = 0 := by
          have hsplit : ∑ t ∈ Finset.range m,
              (π (cyc t) + w' (cyc t) (cyc (t + 1)) - π (cyc (t + 1))) =
              (∑ t ∈ Finset.range m, w' (cyc t) (cyc (t + 1))) +
              ∑ t ∈ Finset.range m, (π (cyc t) - π (cyc (t + 1))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => by ring
          have htel : ∑ t ∈ Finset.range m, (π (cyc t) - π (cyc (t + 1))) =
              π (cyc 0) - π (cyc m) := by
            have := Finset.sum_range_sub' (fun t => π (cyc t)) m
            exact this
          have hcycm : cyc m = cyc 0 := by simp [cyc]
          rw [hsplit, hcyc_sum, hcyc_zero, htel, hcycm, sub_self, add_zero]
        exact (Finset.sum_eq_zero_iff_of_nonneg fun t _ => by
          linarith [hπ_arc (cyc t) (cyc (t + 1)) (hcyc_adj t)]).mp hsum_zero
      intro t
      have hmem : t % m ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt t hm_pos)
      have ht0 := hrange_tight (t % m) hmem
      have h1 : cyc (t % m) = cyc t := by simp [cyc]
      have h2 : cyc (t % m + 1) = cyc (t + 1) := by
        simp only [cyc, Nat.add_mod, Nat.mod_mod]
      rw [h1, h2] at ht0
      linarith
    have hcyc_tel : ∀ L : ℕ,
        ∑ t ∈ Finset.range L, w' (cyc t) (cyc (t + 1)) = π (cyc L) - π (cyc 0) := by
      intro L
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.sum_range_succ, ih]
        linarith [hcyc_tight L]
    obtain ⟨ℓ, hℓ_lt, fℓ, hfℓ, hfℓ_eq⟩ := hπ_att (cyc 0)
    rw [kWalkSet, Finset.mem_filter] at hfℓ
    let L : ℕ := n - ℓ
    let v : V := cyc L
    let g : Fin (n + 1) → V := fun i =>
      if hi : i.1 ≤ ℓ then fℓ ⟨i.1, by omega⟩ else cyc (i.1 - ℓ)
    have hg_mem : g ∈ kWalkSet D n v := by
      rw [kWalkSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp only [g, Fin.last]
        split_ifs with h
        · omega
        · rfl
      · intro i
        dsimp only [g]
        by_cases h1 : i.1 + 1 ≤ ℓ
        · have h0 : i.1 ≤ ℓ := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
          have := hfℓ.2.2 ⟨i.1, by omega⟩
          exact this
        · by_cases h0 : i.1 ≤ ℓ
          · have hi_eq : i.1 = ℓ := by omega
            simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
            have hlast : fℓ ⟨i.1, by omega⟩ = cyc 0 := by
              have : (⟨i.1, by omega⟩ : Fin (ℓ + 1)) = Fin.last ℓ := Fin.ext hi_eq
              rw [this]
              exact hfℓ.2.1
            have hsub1 : i.1 + 1 - ℓ = 1 := by omega
            rw [hlast, hsub1]
            exact hcyc_adj 0
          · simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
            have hsub : i.1 + 1 - ℓ = (i.1 - ℓ) + 1 := by omega
            rw [hsub]
            exact hcyc_adj (i.1 - ℓ)
    have hg_wt : kWalkWeight w' g = π v := by
      let stepW : ℕ → ℝ := fun i =>
        if hi : i < n then w' (g ⟨i, by omega⟩) (g ⟨i + 1, by omega⟩) else 0
      have hsplit : kWalkWeight w' g =
          (∑ i ∈ Finset.range ℓ, stepW i) + ∑ j ∈ Finset.range L, stepW (ℓ + j) := by
        unfold kWalkWeight
        have h1 : (∑ i : Fin n, w' (g i.castSucc) (g i.succ)) =
            ∑ i ∈ Finset.range n, stepW i := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [stepW, i.2, ↓reduceDIte]
          rfl
        rw [h1, show n = ℓ + L by omega, Finset.sum_range_add]
      have hleft : (∑ i ∈ Finset.range ℓ, stepW i) = kWalkWeight w' fℓ := by
        unfold kWalkWeight
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [stepW, show i.1 < n by omega, ↓reduceDIte, g,
          show i.1 ≤ ℓ by omega, show i.1 + 1 ≤ ℓ by omega]
        rfl
      have hright : (∑ j ∈ Finset.range L, stepW (ℓ + j)) =
          ∑ j ∈ Finset.range L, w' (cyc j) (cyc (j + 1)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjl : j < L := Finset.mem_range.mp hj
        simp only [stepW, show ℓ + j < n by omega, ↓reduceDIte]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [add_zero, g, le_rfl, ↓reduceDIte, show ¬ (ℓ + 1 ≤ ℓ) by omega,
            Nat.add_sub_cancel_left]
          have hlast : fℓ ⟨ℓ, by omega⟩ = cyc 0 := hfℓ.2.1
          rw [hlast]
        · simp only [g, show ¬ (ℓ + j ≤ ℓ) by omega, show ¬ (ℓ + j + 1 ≤ ℓ) by omega,
            ↓reduceDIte, Nat.add_sub_cancel_left, show ℓ + j + 1 - ℓ = j + 1 by omega]
      rw [hsplit, hleft, hright, hfℓ_eq, hcyc_tel L]
      ring
    have hFn_le : minWalkWeight D w' n v ≤ π v := by
      have hne_n := kWalkSet_nonempty_of_inDeg_pos D hin n v
      rw [← hg_wt]
      exact (minWalkWeight_mem_and_le D w' hne_n).2 g hg_mem
    refine ⟨v, fun k => ?_⟩
    have hne_k := kWalkSet_nonempty_of_inDeg_pos D hin k.1 v
    obtain ⟨fk, hfk, hfkeq⟩ := (minWalkWeight_mem_and_le D w' hne_k).1
    rw [kWalkSet, Finset.mem_filter] at hfk
    have hpi_le_Fk : π v ≤ minWalkWeight D w' k.1 v := by
      rw [← hfkeq, ← walkWeight_ofFn w' fk]
      exact hπ_le_walk v (List.ofFn fk) (by simp) ((isWalk_ofFn_iff fk).mpr hfk.2.2)
        ((ofFn_getLast fk).trans hfk.2.1)
    have hshift := hval_shift v k
    have hpos : (0 : ℝ) < ((n - k.1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt k.2
    have hnp : (minWalkWeight D w' n v - minWalkWeight D w' k.1 v) / ((n - k.1 : ℕ) : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hpos)
    linarith
  -- Part 3: Exact `sInf` / `sSup` formula from Parts 1 & 2.
  have hformula : minCycleMean D w =
      sInf { m : ℝ | ∃ v : V, m = sSup { r : ℝ | ∃ k : Fin n, r = val v k } } := by
    have hn_pos : 0 < n := Fintype.card_pos
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    let Mset : Set ℝ := { m : ℝ | ∃ v : V, m = sSup { r : ℝ | ∃ k : Fin n, r = val v k } }
    have hMne : Mset.Nonempty := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      exact ⟨_, v₀, rfl⟩
    have hsup_bdd : ∀ v : V, BddAbove { r : ℝ | ∃ k : Fin n, r = val v k } := by
      intro v
      exact (Set.finite_range (val v)).bddAbove.mono (by rintro r ⟨k, rfl⟩; exact ⟨k, rfl⟩)
    apply le_antisymm
    · refine le_csInf hMne ?_
      rintro m ⟨v, rfl⟩
      obtain ⟨k, hk⟩ := hpart1 v
      exact hk.trans (le_csSup (hsup_bdd v) ⟨k, rfl⟩)
    · obtain ⟨v, hv⟩ := hpart2
      have hbdd : BddBelow Mset := by
        refine ⟨μstar, ?_⟩
        rintro m ⟨u, rfl⟩
        obtain ⟨k, hk⟩ := hpart1 u
        exact hk.trans (le_csSup (hsup_bdd u) ⟨k, rfl⟩)
      have hle_m : sInf Mset ≤ sSup { r : ℝ | ∃ k : Fin n, r = val v k } :=
        csInf_le hbdd ⟨v, rfl⟩
      have hsup_le : sSup { r : ℝ | ∃ k : Fin n, r = val v k } ≤ μstar := by
        refine csSup_le ⟨val v ⟨0, hn_pos⟩, ⟨0, hn_pos⟩, rfl⟩ ?_
        rintro r ⟨k, rfl⟩
        exact hv k
      exact hle_m.trans hsup_le
  exact ⟨hpart1, hpart2, hformula⟩

omit [DecidableEq V] in
/-- **Tropical Perron–Frobenius Eigenvalue Theorem (Strongly Connected Digraphs):**
On any strongly connected finite loopless digraph `D` of order `≥ 2`, the minimum cycle mean
`μ*(D, w)` is an exact tropical (`(min, +)`) eigenvalue: there exists `π : V → ℝ` such that
`π v + μ*(D, w) = min_{u : D.adj u v} (π u + w u v)` for every vertex `v : V`. -/
theorem tropical_perron_frobenius_eigenvalue [Nonempty V] (D : Digraph V) (w : V → V → ℝ)
    (hcard : 2 ≤ Fintype.card V) (hsc : D.IsStronglyConnected) :
    ∃ π : V → ℝ,
      (∀ u v : V, D.adj u v → π v + minCycleMean D w ≤ π u + w u v) ∧
      (∀ v : V, ∃ u : V, D.adj u v ∧ π u + w u v = π v + minCycleMean D w) := by
  have hreach_walk : ∀ s v : V, D.Reaches s v →
      ∃ p : List V, ∃ hp : p ≠ [], p.Nodup ∧ IsWalk D p ∧ p.head hp = s ∧ p.getLast hp = v := by
    intro s v hrt
    have hw : ∃ p : List V, ∃ hp : p ≠ [], IsWalk D p ∧ p.head hp = s ∧ p.getLast hp = v := by
      induction hrt with
      | refl => exact ⟨[s], List.cons_ne_nil _ _, trivial, rfl, rfl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨p, hp, hpw, hph, hpl⟩ := ih
        refine ⟨p ++ [c], List.append_ne_nil_of_left_ne_nil hp _, ?_,
          by rw [List.head_append_of_ne_nil hp, hph], by simp⟩
        exact isWalk_append_arc hp (List.cons_ne_nil _ _) hpw trivial (by simpa [hpl] using hbc)
    obtain ⟨p, hp, hpw, hph, hpl⟩ := hw
    obtain ⟨q, ⟨hqne, hqnd, hqw, hqh, hql⟩, _⟩ :=
      abPath_of_abWalk (D := D) (A := {s}) (B := {v})
        ⟨hp, hpw, Finset.mem_singleton.mpr hph, Finset.mem_singleton.mpr hpl⟩
    exact ⟨q, hqne, hqnd, hqw, Finset.mem_singleton.mp hqh, Finset.mem_singleton.mp hql⟩
  -- Strong connectivity with `|V| ≥ 2` guarantees every vertex has an in-neighbor and a cycle exists.
  have hin : ∀ v : V, ∃ u : V, D.adj u v := by
    intro v
    have hne_other : ∃ x : V, x ≠ v := by
      by_contra hall
      push Not at hall
      have hle1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b =>
        (hall a).trans (hall b).symm
      omega
    obtain ⟨x, hxv⟩ := hne_other
    obtain ⟨p, hp, _, hpw, hph, hpl⟩ := hreach_walk x v (hsc x v)
    cases p with
    | nil => exact (hp rfl).elim
    | cons a t =>
      cases t with
      | nil =>
        simp only [List.head_cons, List.getLast_singleton] at hph hpl
        exact (hxv (hph.symm.trans hpl)).elim
      | cons b r =>
        have hdrop_ne : (a :: b :: r).dropLast ≠ [] := by simp
        have hsplit := List.dropLast_append_getLast hp
        have hpw' : IsWalk D ((a :: b :: r).dropLast ++ [v]) := by
          rw [← hpl, List.dropLast_append_getLast hp]
          exact hpw
        exact ⟨(a :: b :: r).dropLast.getLast hdrop_ne,
          isWalk_append_singleton_last hdrop_ne hpw'⟩
  have hdeg_op : ∀ v : V, 1 ≤ outDeg D.op v := by
    intro v
    obtain ⟨u, huv⟩ := hin v
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
  obtain ⟨c_op, ⟨hne_op, hnd_op, hw_op, hclose_op⟩⟩ :=
    exists_directedCycle_of_minOutDeg_pos D.op hdeg_op
  have hrev_walk : ∀ {p : List V}, IsWalk D.op p → IsWalk D p.reverse := by
    intro p
    induction p with
    | nil => intro _; trivial
    | cons a t ih =>
      intro hw
      cases t with
      | nil => trivial
      | cons b r =>
        rw [List.reverse_cons]
        have hbr_ne : (b :: r).reverse ≠ [] := by simp
        refine isWalk_append_arc hbr_ne (List.cons_ne_nil _ _) (ih hw.2) trivial ?_
        have hlast : (b :: r).reverse.getLast hbr_ne = b := by simp
        rw [hlast]
        exact hw.1
  have hhasCyc : ∃ c : List V, IsDirectedCycle D c :=
    ⟨c_op.reverse, List.reverse_ne_nil_iff.mpr hne_op, List.nodup_reverse.mpr hnd_op,
      hrev_walk hw_op, by rw [List.getLast_reverse, List.head_reverse]; exact hclose_op⟩
  obtain ⟨⟨cstar, ⟨hc_ne, _, hc_walk, hc_close⟩, hcstar_eq⟩, hle_all, _, _⟩ :=
    karp_min_cycle_mean_duality D w hhasCyc
  let μstar := minCycleMean D w
  let w' : V → V → ℝ := fun u v => w u v - μstar
  have hcyc'_nn : ∀ c : List V, IsDirectedCycle D c → 0 ≤ cycleWeight w' c := by
    intro c hc
    have hne := hc.choose
    have hpos : (0 : ℝ) < (c.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
    have hmu := hle_all c hc
    unfold cycleMean at hmu
    rw [le_div_iff₀ hpos] at hmu
    rw [cycleWeight_shift w μstar hne]
    linarith
  -- Anchor shortest paths at `s := cstar.head hc_ne` on the critical cycle `cstar`.
  let s : V := cstar.head hc_ne
  let S : V → Finset ℝ := fun v =>
    (Finset.range (Fintype.card V)).biUnion fun k =>
      ((kWalkSet D k v).filter fun f => f 0 = s).image (kWalkWeight w')
  have hSne : ∀ v : V, (S v).Nonempty := by
    intro v
    obtain ⟨p, hp, hpnd, hpw, hph, hpl⟩ := hreach_walk s v (hsc s v)
    have hplen : 1 ≤ p.length ∧ p.length ≤ Fintype.card V :=
      ⟨List.length_pos_iff.mpr hp, hpnd.length_le_card⟩
    let k : ℕ := p.length - 1
    have hk_lt : k < Fintype.card V := by omega
    have hk1 : k + 1 = p.length := by omega
    let f : Fin (k + 1) → V := fun i => p[i.1]'(by omega)
    have hofFn : List.ofFn f = p := ofFn_eq_of_length hk1
    refine ⟨kWalkWeight w' f, Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt,
      Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩⟩⟩
    · rw [kWalkSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, (isWalk_ofFn_iff f).mp (hofFn.symm ▸ hpw)⟩
      have hgl : p.getLast hp = p[p.length - 1]'(by omega) := List.getLast_eq_getElem hp
      simpa [f, k, Fin.last, hgl] using hpl
    · have hhd : p.head hp = p[0]'(by omega) := List.head_eq_getElem hp
      simpa [f, hhd] using hph
  let π : V → ℝ := fun v => (S v).min' (hSne v)
  have hpi_le_walk : ∀ (v : V) (q : List V) (hq : q ≠ []),
      IsWalk D q → q.head hq = s → q.getLast hq = v → π v ≤ walkWeight w' q := by
    intro v q
    induction hn : q.length using Nat.strong_induction_on generalizing q with
    | _ n ih =>
      intro hq hqw hqh hql
      by_cases hlen : q.length ≤ Fintype.card V
      · have hqpos : 1 ≤ q.length := List.length_pos_iff.mpr hq
        let k : ℕ := q.length - 1
        have hk_lt : k < Fintype.card V := by omega
        have hk1 : k + 1 = q.length := by omega
        let f : Fin (k + 1) → V := fun i => q[i.1]'(by omega)
        have hofFn : List.ofFn f = q := ofFn_eq_of_length hk1
        have hf_mem : f ∈ (kWalkSet D k v).filter (fun g => g 0 = s) := by
          rw [Finset.mem_filter, kWalkSet, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, ?_, (isWalk_ofFn_iff f).mp (hofFn.symm ▸ hqw)⟩, ?_⟩
          · have hgl : q.getLast hq = q[q.length - 1]'(by omega) := List.getLast_eq_getElem hq
            simpa [f, k, Fin.last, hgl] using hql
          · have hhd : q.head hq = q[0]'(by omega) := List.head_eq_getElem hq
            simpa [f, hhd] using hqh
        have hwf : kWalkWeight w' f = walkWeight w' q := by
          rw [← walkWeight_ofFn w' f, hofFn]
        exact Finset.min'_le (S v) _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt,
          Finset.mem_image.mpr ⟨f, hf_mem, hwf⟩⟩)
      · have hnotnd : ¬ q.Nodup := fun hnd => by have := hnd.length_le_card; omega
        obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split hnotnd
        let q' : List V := l₁ ++ a :: l₃
        have hq'_ne : q' ≠ [] := by simp [q']
        have hq'_len : q'.length < n := by
          rw [← hn]; simp only [q', List.length_append, List.length_cons]; omega
        have hq'_walk : IsWalk D q' := isWalk_remove_loop hqw
        have hq'_head : q'.head hq'_ne = s := by
          have : q'.head hq'_ne = (l₁ ++ a :: l₂ ++ a :: l₃).head hq := by cases l₁ <;> simp [q']
          exact this.trans hqh
        have hq'_last : q'.getLast hq'_ne = v := by
          have h1 : q'.getLast hq'_ne = (a :: l₃).getLast (List.cons_ne_nil _ _) :=
            List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
          have h2 : (l₁ ++ a :: l₂ ++ a :: l₃).getLast hq =
              (a :: l₃).getLast (List.cons_ne_nil _ _) :=
            List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
          rw [h1, ← h2, hql]
        have hih := ih q'.length hq'_len q' rfl hq'_ne hq'_walk hq'_head hq'_last
        have hc_full : IsWalk D (a :: l₂ ++ [a]) := by
          have hsplit : l₁ ++ a :: l₂ ++ a :: l₃ = l₁ ++ ((a :: l₂ ++ [a]) ++ l₃) := by simp
          rw [hsplit] at hqw
          exact isWalk_of_append_left (isWalk_of_append_right hqw)
        have hc_ne' : a :: l₂ ≠ [] := List.cons_ne_nil _ _
        have hc_nn : 0 ≤ cycleWeight w' (a :: l₂) :=
          closedWalk_weight_nonneg_of_cycles hcyc'_nn hc_ne' (isWalk_of_append_left hc_full)
            (by simpa using isWalk_append_singleton_last hc_ne' hc_full)
        rw [walkWeight_remove_loop w' l₁ l₂ l₃ a]
        linarith
  have hpi_att : ∀ v : V, ∃ k < Fintype.card V,
      ∃ f ∈ (kWalkSet D k v).filter (fun g => g 0 = s), kWalkWeight w' f = π v := by
    intro v
    rcases Finset.mem_biUnion.mp (Finset.min'_mem (S v) (hSne v)) with ⟨k, hk, hkf⟩
    rcases Finset.mem_image.mp hkf with ⟨f, hf, hfeq⟩
    exact ⟨k, Finset.mem_range.mp hk, f, hf, hfeq⟩
  have hpi_arc : ∀ u v : V, D.adj u v → π v + μstar ≤ π u + w u v := by
    intro u v huv
    obtain ⟨k, _, f, hf, hfeq⟩ := hpi_att u
    rw [Finset.mem_filter, kWalkSet, Finset.mem_filter] at hf
    let p : List V := List.ofFn f
    have hp_ne : p ≠ [] := by simp [p]
    have hp_walk : IsWalk D p := (isWalk_ofFn_iff f).mpr hf.1.2.2
    have hp_head : p.head hp_ne = s := (ofFn_head f).trans hf.2
    have hp_last : p.getLast hp_ne = u := (ofFn_getLast f).trans hf.1.2.1
    have hpv_ne : p ++ [v] ≠ [] := List.append_ne_nil_of_left_ne_nil hp_ne [v]
    have hpv_walk : IsWalk D (p ++ [v]) :=
      isWalk_append_arc hp_ne (List.cons_ne_nil _ _) hp_walk trivial (by simpa [hp_last] using huv)
    have hle := hpi_le_walk v (p ++ [v]) hpv_ne hpv_walk
      (by rw [List.head_append_of_ne_nil hp_ne, hp_head]) (by simp)
    rw [walkWeight_append_singleton w' hp_ne v, hp_last, walkWeight_ofFn w' f, hfeq] at hle
    dsimp only [w'] at hle
    linarith
  refine ⟨π, hpi_arc, fun v => ?_⟩
  by_cases hvs : v = s
  · subst hvs
    -- `π s = 0` and the predecessor of `s` on the critical cycle `cstar` attains equality!
    have hpi_s_le : π s ≤ 0 := by
      have := hpi_le_walk s [s] (List.cons_ne_nil _ _) trivial rfl rfl
      simpa [walkWeight] using this
    have hpi_s_ge : 0 ≤ π s := by
      obtain ⟨k, _, f, hf, hfeq⟩ := hpi_att s
      rw [Finset.mem_filter, kWalkSet, Finset.mem_filter] at hf
      cases k with
      | zero => simp [kWalkWeight] at hfeq; linarith
      | succ k' =>
        let p : List V := List.ofFn f
        have hp_ne : p ≠ [] := by simp [p]
        have hp_walk : IsWalk D p := (isWalk_ofFn_iff f).mpr hf.1.2.2
        have hp_drop_ne : p.dropLast ≠ [] := by
          intro h
          have := congrArg List.length h
          simp [p] at this
        have hp_split : p = p.dropLast ++ [s] := by
          have hgl : p.getLast hp_ne = s := (ofFn_getLast f).trans hf.1.2.1
          rw [← hgl]
          exact (List.dropLast_append_getLast hp_ne).symm
        have hp_drop_walk : IsWalk D p.dropLast := by
          rw [hp_split] at hp_walk
          exact isWalk_of_append_left hp_walk
        have hp_drop_head : p.dropLast.head hp_drop_ne = s := by
          have haux : ∀ (l : List V) (hl : l ≠ []) (x : V),
              l.head hl = (l ++ [x]).head (List.append_ne_nil_of_left_ne_nil hl [x]) := by
            intro l hl x
            cases l with
            | nil => exact (hl rfl).elim
            | cons a t => rfl
          have h1 : p.dropLast.head hp_drop_ne = p.head hp_ne := by
            have h2 := haux p.dropLast hp_drop_ne s
            simpa only [← hp_split] using h2
          exact h1.trans ((ofFn_head f).trans hf.2)
        have hp_drop_close : D.adj (p.dropLast.getLast hp_drop_ne) (p.dropLast.head hp_drop_ne) := by
          rw [hp_drop_head]
          exact isWalk_append_singleton_last hp_drop_ne (hp_split ▸ hp_walk)
        have hc_nn := closedWalk_weight_nonneg_of_cycles hcyc'_nn hp_drop_ne hp_drop_walk hp_drop_close
        have hcw : cycleWeight w' p.dropLast = walkWeight w' p := by
          cases hd : p.dropLast with
          | nil => exact (hp_drop_ne hd).elim
          | cons a t =>
            have ha : a = s := by simpa [hd] using hp_drop_head
            subst ha
            simp only [cycleWeight]
            rw [← hd, ← hp_split]
        rw [← hfeq, ← walkWeight_ofFn w' f]
        change 0 ≤ walkWeight w' p
        linarith
    have hpi_s_eq : π s = 0 := le_antisymm hpi_s_le hpi_s_ge
    let u : V := cstar.getLast hc_ne
    have hus : D.adj u s := hc_close
    have hpi_u_le : π u ≤ walkWeight w' cstar :=
      hpi_le_walk u cstar hc_ne hc_walk rfl rfl
    have hcw_zero : cycleWeight w' cstar = 0 := by
      rw [cycleWeight_shift w μstar hc_ne]
      have hpos : (0 : ℝ) < (cstar.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hc_ne
      unfold cycleMean at hcstar_eq
      rw [div_eq_iff (ne_of_gt hpos)] at hcstar_eq
      linarith
    have hcw_add := cycleWeight_eq_walkWeight_add w' hc_ne
    have hge := hpi_arc u s hus
    refine ⟨u, hus, ?_⟩
    dsimp only [w', u, s] at hpi_u_le hcw_zero hcw_add ⊢
    linarith
  · obtain ⟨k, _, f, hf, hfeq⟩ := hpi_att v
    rw [Finset.mem_filter, kWalkSet, Finset.mem_filter] at hf
    cases k with
    | zero =>
      have hv0 : v = s := hf.1.2.1.symm.trans hf.2
      exact (hvs hv0).elim
    | succ k' =>
      let u : V := f (Fin.last k').castSucc
      have huv : D.adj u v := by
        have := hf.1.2.2 (Fin.last k')
        simpa [u, hf.1.2.1] using this
      let f' : Fin (k' + 1) → V := fun i => f i.castSucc
      have hf'_walk : IsWalk D (List.ofFn f') := (isWalk_ofFn_iff f').mpr fun i =>
        hf.1.2.2 i.castSucc
      have hf'_head : (List.ofFn f').head (by simp) = s := (ofFn_head f').trans hf.2
      have hf'_last : (List.ofFn f').getLast (by simp) = u := ofFn_getLast f'
      have hpi_u_le : π u ≤ kWalkWeight w' f' := by
        rw [← walkWeight_ofFn w' f']
        exact hpi_le_walk u (List.ofFn f') (by simp) hf'_walk hf'_head hf'_last
      have hsplit : kWalkWeight w' f = kWalkWeight w' f' + w' u v := by
        unfold kWalkWeight
        rw [Fin.sum_univ_castSucc]
        congr 1
        simp [u, hf.1.2.1]
      have hge := hpi_arc u v huv
      refine ⟨u, huv, ?_⟩
      dsimp only [w'] at hsplit
      linarith

end KarpMinCycleMean

/-! ## Section 5: Gallai–Milgram Theorem (1960), Rédei's Theorem, & Dilworth's Theorem -/

section GallaiMilgram

open DATG.Core.Coverage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Simple directed path in `D`: a nonempty duplicate-free directed walk. -/
def IsDirectedPath (D : Digraph V) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ IsWalk D p

/-- Directed path partition of a vertex subset `U ⊆ V`. -/
def IsPathPartitionOn (D : Digraph V) (U : Finset V) (PF : Finset (List V)) : Prop :=
  (∀ p ∈ PF, IsDirectedPath D p ∧ ∀ v ∈ p, v ∈ U) ∧
  (∀ p ∈ PF, ∀ q ∈ PF, p ≠ q → ∀ v : V, v ∈ p → v ∉ q) ∧
  (∀ v ∈ U, ∃ p ∈ PF, v ∈ p)

/-- Directed path partition of the entire vertex set `V`. -/
def IsPathPartition (D : Digraph V) (PF : Finset (List V)) : Prop :=
  (∀ p ∈ PF, IsDirectedPath D p) ∧
  (∀ p ∈ PF, ∀ q ∈ PF, p ≠ q → ∀ v : V, v ∈ p → v ∉ q) ∧
  (∀ v : V, ∃ p ∈ PF, v ∈ p)

/-- Set of starting vertices (heads) of all paths in a path family `PF`. -/
noncomputable def pathHeadSet (PF : Finset (List V)) : Finset V :=
  PF.biUnion fun p => match p with | [] => ∅ | a :: _ => {a}

/-- Independence number `α(D) = max { |S| | D.IsIndep S }` of a finite loopless digraph `D`. -/
noncomputable def indepNum (D : Digraph V) : ℕ :=
  ((Finset.univ.powerset.filter D.IsIndep).image Finset.card).max'
    (by
      refine ⟨0, Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ h => (Finset.notMem_empty _ h).elim⟩,
        rfl⟩⟩)

omit [DecidableEq V] in
lemma card_le_indepNum (D : Digraph V) {S : Finset V} (hS : D.IsIndep S) :
    S.card ≤ indepNum D := by
  refine Finset.le_max' _ S.card ?_
  exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS⟩, rfl⟩

omit [DecidableEq V] in
lemma exists_indep_card_eq_indepNum (D : Digraph V) :
    ∃ S : Finset V, D.IsIndep S ∧ S.card = indepNum D := by
  have hmem := Finset.max'_mem
    ((Finset.univ.powerset.filter D.IsIndep).image Finset.card)
    ⟨0, Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ h => (Finset.notMem_empty _ h).elim⟩,
      rfl⟩⟩
  rcases Finset.mem_image.mp hmem with ⟨S, hS, hcard⟩
  exact ⟨S, (Finset.mem_filter.mp hS).2, hcard⟩

omit [Fintype V] in
private lemma mem_pathHeadSet_iff {PF : Finset (List V)} (_hnonempty : ∀ p ∈ PF, p ≠ []) {v : V} :
    v ∈ pathHeadSet PF ↔ ∃ p ∈ PF, ∃ hp : p ≠ [], p.head hp = v := by
  simp only [pathHeadSet, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hv⟩
    cases p with
    | nil => simp at hv
    | cons a t =>
      simp only [Finset.mem_singleton] at hv
      exact ⟨a :: t, hp, List.cons_ne_nil _ _, hv.symm⟩
  · rintro ⟨p, hp, hne, rfl⟩
    cases p with
    | nil => exact (hne rfl).elim
    | cons a t => exact ⟨a :: t, hp, Finset.mem_singleton_self a⟩

omit [Fintype V] in
private lemma card_pathHeadSet_eq {D : Digraph V} {U : Finset V} {PF : Finset (List V)}
    (hP : IsPathPartitionOn D U PF) :
    (pathHeadSet PF).card = PF.card := by
  unfold pathHeadSet
  rw [Finset.card_biUnion]
  · calc ∑ p ∈ PF, (match p with | [] => (∅ : Finset V) | a :: _ => {a}).card
        = ∑ _p ∈ PF, 1 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            cases p with
            | nil => exact ((hP.1 [] hp).1.1 rfl).elim
            | cons a t => simp
      _ = PF.card := by simp
  · intro p hp q hq hne
    change Disjoint _ _
    cases p with
    | nil => exact ((hP.1 [] hp).1.1 rfl).elim
    | cons a ta =>
      cases q with
      | nil => exact ((hP.1 [] hq).1.1 rfl).elim
      | cons b tb =>
        rw [Finset.disjoint_singleton]
        intro hab
        subst hab
        exact hP.2.1 (a :: ta) hp (a :: tb) hq hne a List.mem_cons_self List.mem_cons_self

omit [Fintype V] in
private lemma pathHeadSet_subset_U {D : Digraph V} {U : Finset V} {PF : Finset (List V)}
    (hP : IsPathPartitionOn D U PF) :
    pathHeadSet PF ⊆ U := by
  intro v hv
  obtain ⟨p, hp, hne, rfl⟩ := (mem_pathHeadSet_iff (fun p hp => (hP.1 p hp).1.1)).mp hv
  exact (hP.1 p hp).2 _ (List.head_mem hne)

omit [Fintype V] in
/-- **Strong Gallai–Milgram Theorem (1960), induced-subset inductive form:**
For any vertex subset `U ⊆ V` and any directed path partition `PF` of `U`, there exist a directed
path partition `PF'` of `U` and an independent set `S ⊆ U` such that:
1. `pathHeadSet PF' ⊆ pathHeadSet PF`,
2. `S` selects one vertex from each path of `PF'` (`S.card = PF'.card` and `∀ p ∈ PF', ∃ v ∈ p, v ∈ S`). -/
theorem gallai_milgram_strong_on (D : Digraph V) :
    ∀ (U : Finset V) (PF : Finset (List V)),
      IsPathPartitionOn D U PF →
      ∃ PF' : Finset (List V), ∃ S : Finset V,
        IsPathPartitionOn D U PF' ∧
        pathHeadSet PF' ⊆ pathHeadSet PF ∧
        S ⊆ U ∧ D.IsIndep S ∧ PF'.card = S.card ∧
        (∀ p ∈ PF', ∃ v ∈ p, v ∈ S) := by
  intro U
  induction hUcard : U.card using Nat.strong_induction_on generalizing U with
  | _ n ihU =>
    intro PF
    induction hPcard : PF.card using Nat.strong_induction_on generalizing PF with
    | _ k ihP =>
      intro hP
      let A : Finset V := pathHeadSet PF
      have hA_card : A.card = k := (card_pathHeadSet_eq hP).trans hPcard
      have hA_sub : A ⊆ U := pathHeadSet_subset_U hP
      by_cases hA_indep : D.IsIndep A
      · refine ⟨PF, A, hP, Finset.Subset.refl _, hA_sub, hA_indep,
          (card_pathHeadSet_eq hP).symm, fun p hp => ?_⟩
        have hpne := (hP.1 p hp).1.1
        exact ⟨p.head hpne, List.head_mem hpne,
          (mem_pathHeadSet_iff (fun q hq => (hP.1 q hq).1.1)).mpr ⟨p, hp, hpne, rfl⟩⟩
      · unfold Digraph.IsIndep at hA_indep
        push Not at hA_indep
        obtain ⟨a, haA, b, hbA, hab⟩ := hA_indep
        have hne_ab : a ≠ b := fun h => D.loopless a (h ▸ hab)
        obtain ⟨Pa, hPa_mem, hPa_ne, hPa_head⟩ :=
          (mem_pathHeadSet_iff (fun q hq => (hP.1 q hq).1.1)).mp haA
        obtain ⟨Pb, hPb_mem, hPb_ne, hPb_head⟩ :=
          (mem_pathHeadSet_iff (fun q hq => (hP.1 q hq).1.1)).mp hbA
        have hPa_ne_Pb : Pa ≠ Pb := by
          intro heq
          subst heq
          exact hne_ab (hPa_head.symm.trans hPb_head)
        cases hPa_eq : Pa with
        | nil => exact (hPa_ne hPa_eq).elim
        | cons a₀ ta =>
          have ha₀ : a₀ = a := by simpa [hPa_eq] using hPa_head
          subst a₀
          cases ta with
          | nil =>
            -- Subcase 2a: `Pa = [a]`; prepend `a` onto `Pb`, strictly decreasing `PF.card`.
            let rem : Finset (List V) := (PF.erase [a]).erase Pb
            let PF₁ : Finset (List V) := insert (a :: Pb) rem
            have hPa_mem' : [a] ∈ PF := hPa_eq ▸ hPa_mem
            have hPa_ne_Pb' : [a] ≠ Pb := hPa_eq ▸ hPa_ne_Pb
            have ha_not_Pb : a ∉ Pb :=
              hP.2.1 [a] hPa_mem' Pb hPb_mem hPa_ne_Pb' a List.mem_cons_self
            have hPb_path := (hP.1 Pb hPb_mem).1
            have hPb_sub := (hP.1 Pb hPb_mem).2
            have ha_in_U : a ∈ U := (hP.1 [a] hPa_mem').2 a List.mem_cons_self
            have haPb_path : IsDirectedPath D (a :: Pb) := by
              refine ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨ha_not_Pb, hPb_path.2.1⟩, ?_⟩
              cases hPb_eq : Pb with
              | nil => exact (hPb_ne hPb_eq).elim
              | cons b₀ tb =>
                have hb₀ : b₀ = b := by simpa [hPb_eq] using hPb_head
                subst b₀
                exact ⟨hab, hPb_eq ▸ hPb_path.2.2⟩
            have hP1_part : IsPathPartitionOn D U PF₁ := by
              refine ⟨?_, ?_, ?_⟩
              · intro p hp
                rcases Finset.mem_insert.mp hp with rfl | hp_rem
                · refine ⟨haPb_path, fun v hv => ?_⟩
                  rcases List.mem_cons.mp hv with rfl | hvPb
                  · exact ha_in_U
                  · exact hPb_sub v hvPb
                · exact hP.1 p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp_rem))
              · intro p hp q hq hpq v hvp hvq
                rcases Finset.mem_insert.mp hp with rfl | hp_rem
                · rcases Finset.mem_insert.mp hq with rfl | hq_rem
                  · exact (hpq rfl).elim
                  · have hqP : q ∈ PF := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq_rem)
                    have hq_ne_Pb : q ≠ Pb := Finset.ne_of_mem_erase hq_rem
                    have hq_ne_Pa : q ≠ [a] := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq_rem)
                    rcases List.mem_cons.mp hvp with hva | hvPb
                    · exact hP.2.1 [a] hPa_mem' q hqP (Ne.symm hq_ne_Pa) a List.mem_cons_self (hva ▸ hvq)
                    · exact hP.2.1 Pb hPb_mem q hqP (Ne.symm hq_ne_Pb) v hvPb hvq
                · rcases Finset.mem_insert.mp hq with rfl | hq_rem
                  · have hpP : p ∈ PF := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp_rem)
                    have hp_ne_Pb : p ≠ Pb := Finset.ne_of_mem_erase hp_rem
                    have hp_ne_Pa : p ≠ [a] := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp_rem)
                    rcases List.mem_cons.mp hvq with hva | hvPb
                    · exact hP.2.1 [a] hPa_mem' p hpP (Ne.symm hp_ne_Pa) a List.mem_cons_self (hva ▸ hvp)
                    · exact hP.2.1 Pb hPb_mem p hpP (Ne.symm hp_ne_Pb) v hvPb hvp
                  · exact hP.2.1 p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp_rem))
                      q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq_rem)) hpq v hvp hvq
              · intro v hvU
                obtain ⟨p, hp, hvp⟩ := hP.2.2 v hvU
                by_cases hp1 : p = [a]
                · subst p
                  rw [List.mem_singleton] at hvp
                  rw [hvp]
                  exact ⟨a :: Pb, Finset.mem_insert_self _ _, List.mem_cons_self⟩
                · by_cases hp2 : p = Pb
                  · subst p
                    exact ⟨a :: Pb, Finset.mem_insert_self _ _, List.mem_cons_of_mem a hvp⟩
                  · exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                      ⟨hp2, Finset.mem_erase.mpr ⟨hp1, hp⟩⟩), hvp⟩
            have hP1_heads : pathHeadSet PF₁ ⊆ A := by
              intro v hv
              obtain ⟨p, hp, hne, rfl⟩ := (mem_pathHeadSet_iff (fun q hq => (hP1_part.1 q hq).1.1)).mp hv
              rcases Finset.mem_insert.mp hp with rfl | hp_rem
              · exact haA
              · exact (mem_pathHeadSet_iff (fun q hq => (hP.1 q hq).1.1)).mpr
                  ⟨p, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp_rem), hne, rfl⟩
            have hP1_card_lt : PF₁.card < k := by
              have hPb_in_er : Pb ∈ PF.erase [a] := Finset.mem_erase.mpr ⟨Ne.symm hPa_ne_Pb', hPb_mem⟩
              have hrem_card : rem.card + 2 = PF.card := by
                have h1 := Finset.card_erase_add_one hPb_in_er
                have h2 := Finset.card_erase_add_one hPa_mem'
                dsimp only [rem]
                omega
              have hins_le : PF₁.card ≤ rem.card + 1 := Finset.card_insert_le _ _
              omega
            obtain ⟨PF', S, h1, h2, h3, h4, h5, h6⟩ :=
              ihP PF₁.card hP1_card_lt PF₁ rfl hP1_part
            exact ⟨PF', S, h1, h2.trans hP1_heads, h3, h4, h5, h6⟩
          | cons a' rest =>
            -- Subcase 2b: `Pa = a :: a' :: rest`; delete `a` from `U`, apply outer IH on `U.erase a`.
            let U' : Finset V := U.erase a
            have ha_in_U : a ∈ U := (hP.1 Pa hPa_mem).2 a (hPa_eq ▸ List.mem_cons_self)
            have hU'_card : U'.card < n := by
              rw [← hUcard]
              exact Finset.card_erase_lt_of_mem ha_in_U
            let Pa' : List V := a' :: rest
            have hPa_path := (hP.1 Pa hPa_mem).1
            have hPa_sub := (hP.1 Pa hPa_mem).2
            rw [hPa_eq] at hPa_path hPa_sub
            have ha_not_Pa' : a ∉ Pa' := (List.nodup_cons.mp hPa_path.2.1).1
            have ha_adj_a' : D.adj a a' := hPa_path.2.2.1
            have hPa'_path : IsDirectedPath D Pa' :=
              ⟨List.cons_ne_nil _ _, (List.nodup_cons.mp hPa_path.2.1).2, hPa_path.2.2.2⟩
            let PF_minus : Finset (List V) := insert Pa' (PF.erase Pa)
            have hPminus_part : IsPathPartitionOn D U' PF_minus := by
              refine ⟨?_, ?_, ?_⟩
              · intro p hp
                rcases Finset.mem_insert.mp hp with rfl | hp_er
                · refine ⟨hPa'_path, fun v hv => Finset.mem_erase.mpr
                    ⟨fun h => ha_not_Pa' (h ▸ hv), hPa_sub v (List.mem_cons_of_mem a hv)⟩⟩
                · have hpP : p ∈ PF := Finset.mem_of_mem_erase hp_er
                  have hp_ne : p ≠ Pa := Finset.ne_of_mem_erase hp_er
                  refine ⟨(hP.1 p hpP).1, fun v hv => Finset.mem_erase.mpr ⟨?_, (hP.1 p hpP).2 v hv⟩⟩
                  intro hva
                  exact hP.2.1 Pa hPa_mem p hpP (Ne.symm hp_ne) a (hPa_eq ▸ List.mem_cons_self)
                    (hva ▸ hv)
              · intro p hp q hq hpq v hvp hvq
                rcases Finset.mem_insert.mp hp with rfl | hp_er
                · rcases Finset.mem_insert.mp hq with rfl | hq_er
                  · exact (hpq rfl).elim
                  · exact hP.2.1 Pa hPa_mem q (Finset.mem_of_mem_erase hq_er)
                      (Ne.symm (Finset.ne_of_mem_erase hq_er)) v
                      (hPa_eq ▸ List.mem_cons_of_mem a hvp) hvq
                · rcases Finset.mem_insert.mp hq with rfl | hq_er
                  · exact hP.2.1 Pa hPa_mem p (Finset.mem_of_mem_erase hp_er)
                      (Ne.symm (Finset.ne_of_mem_erase hp_er)) v
                      (hPa_eq ▸ List.mem_cons_of_mem a hvq) hvp
                  · exact hP.2.1 p (Finset.mem_of_mem_erase hp_er)
                      q (Finset.mem_of_mem_erase hq_er) hpq v hvp hvq
              · intro v hvU'
                rcases Finset.mem_erase.mp hvU' with ⟨hva, hvU⟩
                obtain ⟨p, hp, hvp⟩ := hP.2.2 v hvU
                by_cases hpPa : p = Pa
                · subst hpPa
                  rw [hPa_eq] at hvp
                  rcases List.mem_cons.mp hvp with rfl | hvPa'
                  · exact (hva rfl).elim
                  · exact ⟨Pa', Finset.mem_insert_self _ _, hvPa'⟩
                · exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpPa, hp⟩), hvp⟩
            have hPminus_heads : pathHeadSet PF_minus ⊆ insert a' (A.erase a) := by
              intro v hv
              obtain ⟨p, hp, hne, rfl⟩ :=
                (mem_pathHeadSet_iff (fun q hq => (hPminus_part.1 q hq).1.1)).mp hv
              rcases Finset.mem_insert.mp hp with rfl | hp_er
              · exact Finset.mem_insert_self a' _
              · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ?_⟩)
                · intro hhead_a
                  exact hP.2.1 Pa hPa_mem p (Finset.mem_of_mem_erase hp_er)
                    (Ne.symm (Finset.ne_of_mem_erase hp_er)) a (hPa_eq ▸ List.mem_cons_self)
                    (hhead_a ▸ List.head_mem hne)
                · exact (mem_pathHeadSet_iff (fun q hq => (hP.1 q hq).1.1)).mpr
                    ⟨p, Finset.mem_of_mem_erase hp_er, hne, rfl⟩
            obtain ⟨PF₁, S₁, hP1_part, hP1_heads_raw, hS1_sub, hS1_indep, hP1_card, hS1_hit⟩ :=
              ihU U'.card hU'_card U' rfl PF_minus hPminus_part
            have hP1_heads : pathHeadSet PF₁ ⊆ insert a' (A.erase a) :=
              hP1_heads_raw.trans hPminus_heads
            -- Helper: if some `x ∈ pathHeadSet PF₁` satisfies `D.adj a x` and every other head lies in `A.erase a`,
            -- prepend `a` onto the path in `PF₁` starting at `x`!
            have hprepend : ∀ x : V, x ∈ pathHeadSet PF₁ → D.adj a x →
                (pathHeadSet PF₁).erase x ⊆ A.erase a →
                ∃ PF' : Finset (List V), ∃ S : Finset V,
                  IsPathPartitionOn D U PF' ∧ pathHeadSet PF' ⊆ A ∧
                  S ⊆ U ∧ D.IsIndep S ∧ PF'.card = S.card ∧ (∀ p ∈ PF', ∃ v ∈ p, v ∈ S) := by
              intro x hx_head hax hrest_sub
              obtain ⟨Q, hQ_mem, hQ_ne, hQ_head⟩ :=
                (mem_pathHeadSet_iff (fun q hq => (hP1_part.1 q hq).1.1)).mp hx_head
              have ha_not_Q : a ∉ Q := fun haQ =>
                (Finset.mem_erase.mp ((hP1_part.1 Q hQ_mem).2 a haQ)).1 rfl
              have haQ_path : IsDirectedPath D (a :: Q) := by
                refine ⟨List.cons_ne_nil _ _,
                  List.nodup_cons.mpr ⟨ha_not_Q, (hP1_part.1 Q hQ_mem).1.2.1⟩, ?_⟩
                cases hQ_eq : Q with
                | nil => exact (hQ_ne hQ_eq).elim
                | cons x₀ tQ =>
                  have hx₀ : x₀ = x := by simpa [hQ_eq] using hQ_head
                  subst x₀
                  exact ⟨hax, hQ_eq ▸ (hP1_part.1 Q hQ_mem).1.2.2⟩
              let PF' : Finset (List V) := insert (a :: Q) (PF₁.erase Q)
              have haQ_not_er : a :: Q ∉ PF₁.erase Q := fun hmem =>
                (Finset.mem_erase.mp ((hP1_part.1 _ (Finset.mem_of_mem_erase hmem)).2 a
                  List.mem_cons_self)).1 rfl
              have hP'_part : IsPathPartitionOn D U PF' := by
                refine ⟨?_, ?_, ?_⟩
                · intro p hp
                  rcases Finset.mem_insert.mp hp with rfl | hp_er
                  · refine ⟨haQ_path, fun v hv => ?_⟩
                    rcases List.mem_cons.mp hv with rfl | hvQ
                    · exact ha_in_U
                    · exact Finset.mem_of_mem_erase ((hP1_part.1 Q hQ_mem).2 v hvQ)
                  · exact ⟨(hP1_part.1 p (Finset.mem_of_mem_erase hp_er)).1, fun v hv =>
                      Finset.mem_of_mem_erase ((hP1_part.1 p (Finset.mem_of_mem_erase hp_er)).2 v hv)⟩
                · intro p hp q hq hpq v hvp hvq
                  rcases Finset.mem_insert.mp hp with rfl | hp_er
                  · rcases Finset.mem_insert.mp hq with rfl | hq_er
                    · exact (hpq rfl).elim
                    · rcases List.mem_cons.mp hvp with hva | hvQ
                      · exact (Finset.mem_erase.mp ((hP1_part.1 q (Finset.mem_of_mem_erase hq_er)).2
                          a (hva ▸ hvq))).1 rfl
                      · exact hP1_part.2.1 Q hQ_mem q (Finset.mem_of_mem_erase hq_er)
                          (Ne.symm (Finset.ne_of_mem_erase hq_er)) v hvQ hvq
                  · rcases Finset.mem_insert.mp hq with rfl | hq_er
                    · rcases List.mem_cons.mp hvq with hva | hvQ
                      · exact (Finset.mem_erase.mp ((hP1_part.1 p (Finset.mem_of_mem_erase hp_er)).2
                          a (hva ▸ hvp))).1 rfl
                      · exact hP1_part.2.1 Q hQ_mem p (Finset.mem_of_mem_erase hp_er)
                          (Ne.symm (Finset.ne_of_mem_erase hp_er)) v hvQ hvp
                    · exact hP1_part.2.1 p (Finset.mem_of_mem_erase hp_er)
                        q (Finset.mem_of_mem_erase hq_er) hpq v hvp hvq
                · intro v hvU
                  by_cases hva : v = a
                  · rw [hva]
                    exact ⟨a :: Q, Finset.mem_insert_self _ _, List.mem_cons_self⟩
                  · obtain ⟨p, hp, hvp⟩ := hP1_part.2.2 v (Finset.mem_erase.mpr ⟨hva, hvU⟩)
                    by_cases hpQ : p = Q
                    · subst p
                      exact ⟨a :: Q, Finset.mem_insert_self _ _, List.mem_cons_of_mem a hvp⟩
                    · exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpQ, hp⟩), hvp⟩
              have hP'_heads : pathHeadSet PF' ⊆ A := by
                intro v hv
                obtain ⟨p, hp, hne, rfl⟩ :=
                  (mem_pathHeadSet_iff (fun q hq => (hP'_part.1 q hq).1.1)).mp hv
                rcases Finset.mem_insert.mp hp with rfl | hp_er
                · exact haA
                · have hne_x : p.head hne ≠ x := by
                    intro hx_eq
                    exact hP1_part.2.1 Q hQ_mem p (Finset.mem_of_mem_erase hp_er)
                      (Ne.symm (Finset.ne_of_mem_erase hp_er)) x
                      (hQ_head ▸ List.head_mem hQ_ne) (hx_eq ▸ List.head_mem hne)
                  have hmem1 : p.head hne ∈ (pathHeadSet PF₁).erase x :=
                    Finset.mem_erase.mpr ⟨hne_x,
                      (mem_pathHeadSet_iff (fun q hq => (hP1_part.1 q hq).1.1)).mpr
                        ⟨p, Finset.mem_of_mem_erase hp_er, hne, rfl⟩⟩
                  exact Finset.mem_of_mem_erase (hrest_sub hmem1)
              have hP'_card : PF'.card = S₁.card := by
                rw [Finset.card_insert_of_notMem haQ_not_er, Finset.card_erase_add_one hQ_mem,
                  hP1_card]
              refine ⟨PF', S₁, hP'_part, hP'_heads, hS1_sub.trans (Finset.erase_subset a U),
                hS1_indep, hP'_card, fun p hp => ?_⟩
              rcases Finset.mem_insert.mp hp with rfl | hp_er
              · obtain ⟨v, hvQ, hvS⟩ := hS1_hit Q hQ_mem
                exact ⟨v, List.mem_cons_of_mem a hvQ, hvS⟩
              · exact hS1_hit p (Finset.mem_of_mem_erase hp_er)
            by_cases ha'_mem : a' ∈ pathHeadSet PF₁
            · refine hprepend a' ha'_mem ha_adj_a' ?_
              intro v hv
              rcases Finset.mem_erase.mp hv with ⟨hva', hv1⟩
              exact (Finset.mem_insert.mp (hP1_heads hv1)).resolve_left hva'
            · have hP1_sub_Aa : pathHeadSet PF₁ ⊆ A.erase a := by
                intro v hv
                rcases Finset.mem_insert.mp (hP1_heads hv) with rfl | hvA
                · exact (ha'_mem hv).elim
                · exact hvA
              by_cases hb_mem : b ∈ pathHeadSet PF₁
              · exact hprepend b hb_mem hab ((Finset.erase_subset b _).trans hP1_sub_Aa)
              · -- Neither `a'` nor `b` is a head of `PF₁`: add singleton `[a]` and apply inner IH!
                have hP1_sub_Aab : pathHeadSet PF₁ ⊆ (A.erase a).erase b := fun v hv =>
                  Finset.mem_erase.mpr ⟨fun h => hb_mem (h ▸ hv), hP1_sub_Aa hv⟩
                have hP1_card_le : PF₁.card + 2 ≤ k := by
                  have h1 := Finset.card_le_card hP1_sub_Aab
                  rw [card_pathHeadSet_eq hP1_part] at h1
                  have hb_in_Aa : b ∈ A.erase a := Finset.mem_erase.mpr ⟨Ne.symm hne_ab, hbA⟩
                  have h2 := Finset.card_erase_add_one hb_in_Aa
                  have h3 := Finset.card_erase_add_one haA
                  omega
                let PF₂ : Finset (List V) := insert [a] PF₁
                have hP2_part : IsPathPartitionOn D U PF₂ := by
                  refine ⟨?_, ?_, ?_⟩
                  · intro p hp
                    rcases Finset.mem_insert.mp hp with rfl | hp1
                    · exact ⟨⟨List.cons_ne_nil _ _, List.nodup_singleton a, trivial⟩,
                        fun v hv => by rw [List.mem_singleton.mp hv]; exact ha_in_U⟩
                    · exact ⟨(hP1_part.1 p hp1).1, fun v hv =>
                        Finset.mem_of_mem_erase ((hP1_part.1 p hp1).2 v hv)⟩
                  · intro p hp q hq hpq v hvp hvq
                    rcases Finset.mem_insert.mp hp with rfl | hp1
                    · rcases Finset.mem_insert.mp hq with rfl | hq1
                      · exact (hpq rfl).elim
                      · rw [List.mem_singleton.mp hvp] at hvq
                        exact (Finset.mem_erase.mp ((hP1_part.1 q hq1).2 a hvq)).1 rfl
                    · rcases Finset.mem_insert.mp hq with rfl | hq1
                      · rw [List.mem_singleton.mp hvq] at hvp
                        exact (Finset.mem_erase.mp ((hP1_part.1 p hp1).2 a hvp)).1 rfl
                      · exact hP1_part.2.1 p hp1 q hq1 hpq v hvp hvq
                  · intro v hvU
                    by_cases hva : v = a
                    · rw [hva]; exact ⟨[a], Finset.mem_insert_self _ _, List.mem_cons_self⟩
                    · obtain ⟨p, hp, hvp⟩ := hP1_part.2.2 v (Finset.mem_erase.mpr ⟨hva, hvU⟩)
                      exact ⟨p, Finset.mem_insert_of_mem hp, hvp⟩
                have hP2_heads : pathHeadSet PF₂ ⊆ A := by
                  intro v hv
                  obtain ⟨p, hp, hne, rfl⟩ :=
                    (mem_pathHeadSet_iff (fun q hq => (hP2_part.1 q hq).1.1)).mp hv
                  rcases Finset.mem_insert.mp hp with rfl | hp1
                  · exact haA
                  · exact Finset.mem_of_mem_erase (hP1_sub_Aa
                      ((mem_pathHeadSet_iff (fun q hq => (hP1_part.1 q hq).1.1)).mpr
                        ⟨p, hp1, hne, rfl⟩))
                have hP2_card_lt : PF₂.card < k := by
                  have h1 : PF₂.card ≤ PF₁.card + 1 := Finset.card_insert_le [a] PF₁
                  omega
                obtain ⟨PF', S, h1, h2, h3, h4, h5, h6⟩ :=
                  ihP PF₂.card hP2_card_lt PF₂ rfl hP2_part
                exact ⟨PF', S, h1, h2.trans hP2_heads, h3, h4, h5, h6⟩

/-- **Gallai–Milgram Theorem (1960):**
Every finite loopless digraph `D` admits a directed path partition `PF` and an independent set `S`
such that `PF.card = S.card ≤ indepNum D` and `S` contains a vertex from each path in `PF`. -/
theorem gallai_milgram_path_partition (D : Digraph V) :
    ∃ PF : Finset (List V), ∃ S : Finset V,
      IsPathPartition D PF ∧ D.IsIndep S ∧ PF.card = S.card ∧ PF.card ≤ indepNum D ∧
      (∀ p ∈ PF, ∃ v ∈ p, v ∈ S) := by
  let PF₀ : Finset (List V) := Finset.univ.image fun v => [v]
  have hP0 : IsPathPartitionOn D Finset.univ PF₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
      exact ⟨⟨List.cons_ne_nil _ _, List.nodup_singleton v, trivial⟩, fun _ _ => Finset.mem_univ _⟩
    · intro p hp q hq hpq v hvp hvq
      rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨b, _, rfl⟩
      simp only [List.mem_singleton] at hvp hvq
      exact hpq (by rw [← hvp, hvq])
    · intro v _
      exact ⟨[v], Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, List.mem_cons_self⟩
  obtain ⟨PF, S, hP, _, _, hS_indep, hcard, hhit⟩ := gallai_milgram_strong_on D Finset.univ PF₀ hP0
  refine ⟨PF, S, ⟨fun p hp => (hP.1 p hp).1, hP.2.1, fun v => hP.2.2 v (Finset.mem_univ v)⟩,
    hS_indep, hcard, hcard ▸ card_le_indepNum D hS_indep, hhit⟩

/-- **Rédei's Theorem (1934) — Semicomplete / Tournament Hamiltonian Directed Path:**
Every finite nonempty semicomplete digraph (and in particular every finite nonempty tournament)
admits a Hamiltonian directed path visiting every vertex exactly once. -/
theorem redei_hamiltonian_path [Nonempty V] (D : Digraph V) (hsemi : D.IsSemicomplete) :
    ∃ p : List V, IsDirectedPath D p ∧ (∀ v : V, v ∈ p) ∧ p.length = Fintype.card V := by
  obtain ⟨PF, S, hP, hS_indep, hcard, _, _⟩ := gallai_milgram_path_partition D
  have hS_le : S.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u hu v hv => ?_
    by_contra huv
    rcases hsemi u v huv with h1 | h2
    · exact hS_indep u hu v hv h1
    · exact hS_indep v hv u hu h2
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨p, hp, _⟩ := hP.2.2 v₀
  have hP_pos : 1 ≤ PF.card := Finset.card_pos.mpr ⟨p, hp⟩
  have hP_eq_one : PF.card = 1 := by omega
  have hP_sing : PF = {p} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hp, fun q hq => by
      by_contra hqp
      have h2 : 2 ≤ PF.card := Finset.one_lt_card.mpr ⟨q, hq, p, hp, hqp⟩
      omega⟩
  have hcov : ∀ v : V, v ∈ p := by
    intro v
    obtain ⟨q, hq, hvq⟩ := hP.2.2 v
    rw [hP_sing, Finset.mem_singleton] at hq
    exact hq ▸ hvq
  have hlen : p.length = Fintype.card V := by
    have hto : p.toFinset = Finset.univ := by
      ext v; simp [hcov v]
    rw [← List.toFinset_card_of_nodup (hP.1 p hp).2.1, hto, Finset.card_univ]
  exact ⟨p, hP.1 p hp, hcov, hlen⟩

/-- Tournament specialization of Rédei's Theorem. -/
theorem redei_tournament_hamiltonian_path [Nonempty V] (D : Digraph V) (hT : D.IsTournament) :
    ∃ p : List V, IsDirectedPath D p ∧ (∀ v : V, v ∈ p) ∧ p.length = Fintype.card V :=
  redei_hamiltonian_path D hT.isSemicomplete

/-- Strict-order digraph of a partial order (`u → v` iff `u < v`). -/
def posetDigraph (α : Type*) [PartialOrder α] : Digraph α where
  adj u v := u < v
  loopless := lt_irrefl

/-- **Dilworth's Theorem (1950) — Direct Corollary of Gallai–Milgram:**
Every finite partial order admits a partition into nonempty chains and an antichain of equal
cardinality (hence the minimum chain-partition size equals the maximum antichain size). -/
theorem dilworth_chain_partition {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] :
    ∃ (CF : Finset (Finset α)) (A : Finset α),
      (∀ C ∈ CF, C.Nonempty ∧ IsChain (· ≤ ·) (C : Set α)) ∧
      (∀ C₁ ∈ CF, ∀ C₂ ∈ CF, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
      (∀ x : α, ∃ C ∈ CF, x ∈ C) ∧
      IsAntichain (· ≤ ·) (A : Set α) ∧
      CF.card = A.card ∧
      (∀ B : Finset α, IsAntichain (· ≤ ·) (B : Set α) → B.card ≤ A.card) := by
  let D : Digraph α := posetDigraph α
  obtain ⟨PF, A, hP, hA_indep, hcard, _, _⟩ := gallai_milgram_path_partition D
  have hpath_sorted : ∀ {p : List α}, IsWalk D p → p.Pairwise (· < ·) := by
    intro p
    induction p with
    | nil => intro _; exact List.Pairwise.nil
    | cons a t ih =>
      intro hw
      cases t with
      | nil => simp
      | cons b r =>
        have hbr := ih hw.2
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hbr⟩
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact hw.1
        · exact lt_trans hw.1 (List.rel_of_pairwise_cons hbr hyr)
  have hpath_chain : ∀ p ∈ PF, IsChain (· ≤ ·) ((p.toFinset : Finset α) : Set α) := by
    intro p hp x hx y hy hxy
    have hsort := hpath_sorted (hP.1 p hp).2.2
    have hxp : x ∈ p := List.mem_toFinset.mp (Finset.mem_coe.mp hx)
    have hyp : y ∈ p := List.mem_toFinset.mp (Finset.mem_coe.mp hy)
    have hrel : ∀ {l : List α}, l.Pairwise (· < ·) → x ∈ l → y ∈ l → x ≠ y → x ≤ y ∨ y ≤ x := by
      intro l
      induction l with
      | nil => intro _ hx; simp at hx
      | cons a t ihl =>
        intro hpw hx' hy' hne'
        rcases List.pairwise_cons.mp hpw with ⟨ha, ht⟩
        rcases List.mem_cons.mp hx' with rfl | hxt
        · rcases List.mem_cons.mp hy' with rfl | hyt
          · exact (hne' rfl).elim
          · exact Or.inl (le_of_lt (ha y hyt))
        · rcases List.mem_cons.mp hy' with rfl | hyt
          · exact Or.inr (le_of_lt (ha x hxt))
          · exact ihl ht hxt hyt hne'
    exact hrel hsort hxp hyp hxy
  have hA_anti : IsAntichain (· ≤ ·) (A : Set α) := by
    intro x hx y hy hne hle
    exact hA_indep x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) (lt_of_le_of_ne hle hne)
  let CF : Finset (Finset α) := PF.image List.toFinset
  have hinj : Set.InjOn List.toFinset (PF : Set (List α)) := by
    intro p hp q hq heq
    by_contra hpq
    have hpne := (hP.1 p hp).1
    have hv_p : p.head hpne ∈ p := List.head_mem hpne
    have hv_q : p.head hpne ∈ q := by
      have : p.head hpne ∈ p.toFinset := List.mem_toFinset.mpr hv_p
      rw [heq] at this
      exact List.mem_toFinset.mp this
    exact hP.2.1 p hp q hq hpq _ hv_p hv_q
  have hC_card : CF.card = A.card := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have hC_chains : ∀ C ∈ CF, C.Nonempty ∧ IsChain (· ≤ ·) (C : Set α) := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨p, hp, rfl⟩
    have hpne := (hP.1 p hp).1
    exact ⟨⟨p.head hpne, List.mem_toFinset.mpr (List.head_mem hpne)⟩, hpath_chain p hp⟩
  have hC_disj : ∀ C₁ ∈ CF, ∀ C₂ ∈ CF, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨q, hq, rfl⟩
    have hpq : p ≠ q := fun h => hne (congrArg List.toFinset h)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hP.2.1 p hp q hq hpq v (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)
  have hC_cov : ∀ x : α, ∃ C ∈ CF, x ∈ C := by
    intro x
    obtain ⟨p, hp, hxp⟩ := hP.2.2 x
    exact ⟨p.toFinset, Finset.mem_image.mpr ⟨p, hp, rfl⟩, List.mem_toFinset.mpr hxp⟩
  have hmax : ∀ B : Finset α, IsAntichain (· ≤ ·) (B : Set α) → B.card ≤ A.card := by
    intro B hB
    rw [← hC_card]
    have hmap : ∀ x ∈ B, ∃ C ∈ CF, x ∈ C := fun x _ => hC_cov x
    choose f hfC hxf using hmap
    refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ B then f x hx else ∅) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe] at hx
      simp only [hx, ↓reduceDIte]
      exact hfC x hx
    · intro x hx y hy hxy
      simp only [Finset.mem_coe] at hx hy
      simp only [hx, hy, ↓reduceDIte] at hxy
      by_contra hne
      have hchain := (hC_chains (f x hx) (hfC x hx)).2
      have hxf' : x ∈ f x hx := hxf x hx
      have hyf' : y ∈ f x hx := hxy ▸ hxf y hy
      rcases hchain hxf' hyf' hne with hle | hle
      · exact hB hx hy hne hle
      · exact hB hy hx (Ne.symm hne) hle
  exact ⟨CF, A, hC_chains, hC_disj, hC_cov, hA_anti, hC_card, hmax⟩

end GallaiMilgram

/-! ## Section 6: Ai–Yi (Dec 2026) Lemma 4.1 Quantitative Price-Variance Inequality & Girth Corollaries -/

section AiYiPriceVariance

open DATG.Core.Coverage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Elementary Finite Piecewise-Constant Midpoint Integration -/

/-- Riemann midpoint sum of `g : ℝ → ℝ` across consecutive breakpoints of a sorted list. -/
private noncomputable def midpointSum (g : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | t₀ :: t₁ :: rest => (t₁ - t₀) * g ((t₀ + t₁) / 2) + midpointSum g (t₁ :: rest)

/-- `NoSplit x l` asserts that `x` never lies strictly inside any adjacent interval `(t₀, t₁)` of `l`. -/
private def NoSplit (x : ℝ) : List ℝ → Prop
  | [] => True
  | [_] => True
  | t₀ :: t₁ :: rest => (x ≤ t₀ ∨ t₁ ≤ x) ∧ NoSplit x (t₁ :: rest)

private lemma head_le_getLast_of_pairwise_lt :
    ∀ {l : List ℝ} (hl : l ≠ []), l.Pairwise (· < ·) → l.head hl ≤ l.getLast hl
  | [], hl, _ => (hl rfl).elim
  | [_], _, _ => le_rfl
  | t₀ :: t₁ :: rest, _, hpw => by
    rcases List.pairwise_cons.mp hpw with ⟨ht0, hrest⟩
    have hlt : t₀ < t₁ := ht0 t₁ List.mem_cons_self
    have ih := head_le_getLast_of_pairwise_lt (List.cons_ne_nil t₁ rest) hrest
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil t₁ rest)] at ih ⊢
    linarith

private lemma midpointSum_const (C : ℝ) :
    ∀ {l : List ℝ} (hl : l ≠ []),
      midpointSum (fun _ => C) l = C * (l.getLast hl - l.head hl)
  | [], hl => (hl rfl).elim
  | [_], _ => by simp [midpointSum]
  | t₀ :: t₁ :: rest, _ => by
    have ih := midpointSum_const C (List.cons_ne_nil t₁ rest)
    simp only [midpointSum, List.getLast_cons (List.cons_ne_nil t₁ rest), List.head_cons] at ih ⊢
    linarith

private lemma midpointSum_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) :
    ∀ l : List ℝ, midpointSum (fun ξ => ∑ j ∈ s, g j ξ) l = ∑ j ∈ s, midpointSum (g j) l
  | [] => by simp [midpointSum]
  | [_] => by simp [midpointSum]
  | t₀ :: t₁ :: rest => by
    simp only [midpointSum, midpointSum_sum s g (t₁ :: rest), Finset.mul_sum, Finset.sum_add_distrib]

private lemma midpointSum_linear (c₁ c₂ : ℝ) (g₁ g₂ : ℝ → ℝ) :
    ∀ l : List ℝ,
      midpointSum (fun ξ => c₁ * g₁ ξ - c₂ * g₂ ξ) l =
        c₁ * midpointSum g₁ l - c₂ * midpointSum g₂ l
  | [] => by simp [midpointSum]
  | [_] => by simp [midpointSum]
  | t₀ :: t₁ :: rest => by
    simp only [midpointSum, midpointSum_linear c₁ c₂ g₁ g₂ (t₁ :: rest)]
    ring

private lemma midpointSum_mono {g₁ g₂ : ℝ → ℝ} :
    ∀ {l : List ℝ} (hl : l ≠ []), l.Pairwise (· < ·) →
      (∀ ξ : ℝ, l.head hl < ξ → ξ < l.getLast hl → g₁ ξ ≤ g₂ ξ) →
      midpointSum g₁ l ≤ midpointSum g₂ l
  | [], hl, _, _ => (hl rfl).elim
  | [_], _, _, _ => by simp [midpointSum]
  | t₀ :: t₁ :: rest, _, hpw, hle => by
    rcases List.pairwise_cons.mp hpw with ⟨ht0, hrest⟩
    have ht01 : t₀ < t₁ := ht0 t₁ List.mem_cons_self
    have ht1_le : t₁ ≤ (t₁ :: rest).getLast (List.cons_ne_nil t₁ rest) :=
      head_le_getLast_of_pairwise_lt (List.cons_ne_nil t₁ rest) hrest
    have hmid_lo : (t₀ :: t₁ :: rest).head (List.cons_ne_nil _ _) < (t₀ + t₁) / 2 := by
      simp only [List.head_cons]; linarith
    have hmid_hi : (t₀ + t₁) / 2 < (t₀ :: t₁ :: rest).getLast (List.cons_ne_nil _ _) := by
      simp only [List.getLast_cons (List.cons_ne_nil t₁ rest)]; linarith
    have hstep : (t₁ - t₀) * g₁ ((t₀ + t₁) / 2) ≤ (t₁ - t₀) * g₂ ((t₀ + t₁) / 2) :=
      mul_le_mul_of_nonneg_left (hle _ hmid_lo hmid_hi) (by linarith)
    have hih : midpointSum g₁ (t₁ :: rest) ≤ midpointSum g₂ (t₁ :: rest) :=
      midpointSum_mono (List.cons_ne_nil t₁ rest) hrest fun ξ h1 h2 =>
        hle ξ (by simp only [List.head_cons] at h1 ⊢; linarith)
          (by simpa only [List.getLast_cons (List.cons_ne_nil t₁ rest)] using h2)
    simp only [midpointSum]
    linarith

private lemma noSplit_of_le_all {x : ℝ} :
    ∀ {l : List ℝ}, (∀ y ∈ l, x ≤ y) → NoSplit x l
  | [], _ => trivial
  | [_], _ => trivial
  | t₀ :: t₁ :: rest, hall =>
    ⟨Or.inl (hall t₀ List.mem_cons_self),
      noSplit_of_le_all (l := t₁ :: rest) fun y hy => hall y (List.mem_cons_of_mem t₀ hy)⟩

private lemma noSplit_of_mem_pairwise_lt {x : ℝ} :
    ∀ {l : List ℝ}, l.Pairwise (· < ·) → x ∈ l → NoSplit x l
  | [], _, h => (List.not_mem_nil h).elim
  | [_], _, _ => trivial
  | t₀ :: t₁ :: rest, hpw, hx => by
    rcases List.pairwise_cons.mp hpw with ⟨ht0, hrest⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨Or.inl le_rfl, noSplit_of_le_all fun y hy => le_of_lt (ht0 y hy)⟩
    · have ht1_le : t₁ ≤ x := by
        rcases List.mem_cons.mp hx' with rfl | hxr
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hrest).1 x hxr)
      exact ⟨Or.inr ht1_le, noSplit_of_mem_pairwise_lt hrest hx'⟩

private lemma midpointSum_indicator_Ico_aux {u v : ℝ} (huv : u ≤ v) :
    ∀ {l : List ℝ} (hl : l ≠ []), l.Pairwise (· < ·) → NoSplit u l → NoSplit v l →
      midpointSum (fun ξ => if u ≤ ξ ∧ ξ < v then (1 : ℝ) else 0) l =
        max u (min v (l.getLast hl)) - max u (min v (l.head hl))
  | [], hl, _, _, _ => (hl rfl).elim
  | [_], _, _, _, _ => by simp [midpointSum]
  | t₀ :: t₁ :: rest, _, hpw, hnu, hnv => by
    rcases List.pairwise_cons.mp hpw with ⟨ht0, hrest⟩
    have ht01 : t₀ < t₁ := ht0 t₁ List.mem_cons_self
    have ih := midpointSum_indicator_Ico_aux huv (List.cons_ne_nil t₁ rest) hrest hnu.2 hnv.2
    have hstep :
        (t₁ - t₀) * (if u ≤ (t₀ + t₁) / 2 ∧ (t₀ + t₁) / 2 < v then (1 : ℝ) else 0) =
          max u (min v t₁) - max u (min v t₀) := by
      rcases hnu.1 with hu0 | hu1
      · rcases hnv.1 with hv0 | hv1
        · have hnot : ¬ (u ≤ (t₀ + t₁) / 2 ∧ (t₀ + t₁) / 2 < v) := by intro h; linarith
          simp only [hnot, ↓reduceIte, mul_zero]
          rw [min_eq_left (by linarith : v ≤ t₁), min_eq_left (by linarith : v ≤ t₀)]
          ring
        · have hyes : u ≤ (t₀ + t₁) / 2 ∧ (t₀ + t₁) / 2 < v := by constructor <;> linarith
          simp only [hyes.1, hyes.2, and_self, ↓reduceIte, mul_one]
          rw [min_eq_right hv1, min_eq_right (by linarith : t₀ ≤ v),
            max_eq_right (by linarith : u ≤ t₁), max_eq_right hu0]
      · have hnot : ¬ (u ≤ (t₀ + t₁) / 2 ∧ (t₀ + t₁) / 2 < v) := by intro h; linarith
        simp only [hnot, ↓reduceIte, mul_zero]
        have hm1 : min v t₁ ≤ u := (min_le_right v t₁).trans hu1
        have hm0 : min v t₀ ≤ u := (min_le_right v t₀).trans (by linarith)
        rw [max_eq_left hm1, max_eq_left hm0, sub_self]
    simp only [midpointSum, List.getLast_cons (List.cons_ne_nil t₁ rest), List.head_cons] at ih ⊢
    linarith

private lemma midpointSum_indicator_Ico {u v : ℝ} {l : List ℝ} (hl : l ≠ [])
    (hpw : l.Pairwise (· < ·)) (hu_lo : l.head hl ≤ u) (huv : u ≤ v) (hv_hi : v ≤ l.getLast hl)
    (hu_mem : u ∈ l) (hv_mem : v ∈ l) :
    midpointSum (fun ξ => if u ≤ ξ ∧ ξ < v then (1 : ℝ) else 0) l = v - u := by
  rw [midpointSum_indicator_Ico_aux huv hl hpw
    (noSplit_of_mem_pairwise_lt hpw hu_mem) (noSplit_of_mem_pairwise_lt hpw hv_mem)]
  rw [min_eq_left hv_hi, max_eq_right huv, min_eq_right (hu_lo.trans huv), max_eq_left hu_lo]

/-! ### Capped `z`-Length Shortest-Path Metric & Closed-Walk Bounds -/

/-- Arc weight equal to the tail vertex's price `z u`. -/
private def zArcWeight (z : V → ℝ) : V → V → ℝ := fun u _ => z u

omit [Fintype V] [DecidableEq V] in
private lemma walkWeight_zArcWeight (z : V → ℝ) :
    ∀ p : List V, walkWeight (zArcWeight z) p = (p.dropLast.map z).sum
  | [] => by simp [walkWeight]
  | [_] => by simp [walkWeight]
  | a :: b :: t => by
    have ih := walkWeight_zArcWeight z (b :: t)
    simp only [walkWeight, zArcWeight, List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t),
      List.map_cons, List.sum_cons, ih]

omit [Fintype V] [DecidableEq V] in
private lemma walkWeight_zArcWeight_nonneg {z : V → ℝ} (hz : ∀ v : V, 0 ≤ z v) :
    ∀ p : List V, 0 ≤ walkWeight (zArcWeight z) p := by
  intro p
  rw [walkWeight_zArcWeight]
  exact List.sum_nonneg fun r hr => by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
    exact hz v

omit [Fintype V] [DecidableEq V] in
private lemma isWalk_dropLast_of_walk {D : Digraph V} {p : List V} (hp : IsWalk D p) :
    IsWalk D p.dropLast := by
  cases p with
  | nil => trivial
  | cons a t =>
    have hsplit := List.dropLast_append_getLast (List.cons_ne_nil a t)
    rw [← hsplit] at hp
    exact isWalk_of_append_left hp

omit [Fintype V] [DecidableEq V] in
private lemma dropLast_ne_nil_of_head_ne_last {p : List V} (hp : p ≠ [])
    (hne : p.head hp ≠ p.getLast hp) :
    p.dropLast ≠ [] := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons a t =>
    cases t with
    | nil => simp only [List.head_cons, List.getLast_singleton] at hne; exact (hne rfl).elim
    | cons b r => simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b r)]

omit [Fintype V] [DecidableEq V] in
private lemma dropLast_head_eq {p : List V} (hp : p ≠ []) (hd : p.dropLast ≠ []) :
    p.dropLast.head hd = p.head hp := by
  have hsplit := List.dropLast_append_getLast hp
  have haux : ∀ (l : List V) (hl : l ≠ []) (x : V),
      l.head hl = (l ++ [x]).head (List.append_ne_nil_of_left_ne_nil hl [x]) := by
    intro l hl x
    cases l with
    | nil => exact (hl rfl).elim
    | cons a t => rfl
  have h2 := haux p.dropLast hd (p.getLast hp)
  simpa only [hsplit] using h2

omit [Fintype V] [DecidableEq V] in
private lemma dropLast_last_adj {D : Digraph V} {p : List V} (hp : p ≠ []) (hd : p.dropLast ≠ [])
    (hw : IsWalk D p) :
    D.adj (p.dropLast.getLast hd) (p.getLast hp) := by
  have hsplit := List.dropLast_append_getLast hp
  exact isWalk_append_singleton_last hd (hsplit.symm ▸ hw)

/-- Finite set of `< |V|`-edge `z`-walk lengths from `i` to `j`, capped with `2`. -/
private noncomputable def zPathW (D : Digraph V) (z : V → ℝ) (i j : V) : Finset ℝ :=
  insert (2 : ℝ) <|
    (Finset.range (Fintype.card V)).biUnion fun k =>
      ((kWalkSet D k j).filter fun f => f 0 = i).image (kWalkWeight (zArcWeight z))

/-- Capped directed `z`-distance `d_{ij} ∈ [0, 2]` (equal to `2` whenever unreachable or `≥ 2`). -/
private noncomputable def zDist (D : Digraph V) (z : V → ℝ) (i j : V) : ℝ :=
  (zPathW D z i j).min' ⟨2, Finset.mem_insert_self _ _⟩

private lemma zDist_le_two (D : Digraph V) (z : V → ℝ) (i j : V) :
    zDist D z i j ≤ 2 :=
  Finset.min'_le _ 2 (Finset.mem_insert_self _ _)

private lemma zDist_nonneg (D : Digraph V) {z : V → ℝ} (hz : ∀ v : V, 0 ≤ z v) (i j : V) :
    0 ≤ zDist D z i j := by
  have hmem : zDist D z i j ∈ zPathW D z i j := Finset.min'_mem _ _
  rcases Finset.mem_insert.mp hmem with h2 | hbi
  · linarith
  · rcases Finset.mem_biUnion.mp hbi with ⟨k, _, hkf⟩
    rcases Finset.mem_image.mp hkf with ⟨f, _, hfeq⟩
    rw [← hfeq, ← walkWeight_ofFn (zArcWeight z) f]
    exact walkWeight_zArcWeight_nonneg hz (List.ofFn f)

private lemma zDist_le_walk (D : Digraph V) {z : V → ℝ} (hz : ∀ v : V, 0 ≤ z v) (i j : V) :
    ∀ (q : List V) (hq : q ≠ []),
      IsWalk D q → q.head hq = i → q.getLast hq = j →
      zDist D z i j ≤ walkWeight (zArcWeight z) q := by
  intro q
  induction hn : q.length using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    intro hq hqw hqh hql
    by_cases hlen : q.length ≤ Fintype.card V
    · have hqpos : 1 ≤ q.length := List.length_pos_iff.mpr hq
      let k : ℕ := q.length - 1
      have hk_lt : k < Fintype.card V := by omega
      have hk1 : k + 1 = q.length := by omega
      let f : Fin (k + 1) → V := fun t => q[t.1]'(by omega)
      have hofFn : List.ofFn f = q := ofFn_eq_of_length hk1
      have hf_mem : f ∈ (kWalkSet D k j).filter (fun g => g 0 = i) := by
        rw [Finset.mem_filter, kWalkSet, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_, (isWalk_ofFn_iff f).mp (hofFn.symm ▸ hqw)⟩, ?_⟩
        · have hgl : q.getLast hq = q[q.length - 1]'(by omega) := List.getLast_eq_getElem hq
          simpa [f, k, Fin.last, hgl] using hql
        · have hhd : q.head hq = q[0]'(by omega) := List.head_eq_getElem hq
          simpa [f, hhd] using hqh
      have hwf : kWalkWeight (zArcWeight z) f = walkWeight (zArcWeight z) q := by
        rw [← walkWeight_ofFn (zArcWeight z) f, hofFn]
      exact Finset.min'_le (zPathW D z i j) _ (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt,
          Finset.mem_image.mpr ⟨f, hf_mem, hwf⟩⟩))
    · have hnotnd : ¬ q.Nodup := fun hnd => by have := hnd.length_le_card; omega
      obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split hnotnd
      let q' : List V := l₁ ++ a :: l₃
      have hq'_ne : q' ≠ [] := by simp [q']
      have hq'_len : q'.length < n := by
        rw [← hn]; simp only [q', List.length_append, List.length_cons]; omega
      have hq'_walk : IsWalk D q' := isWalk_remove_loop hqw
      have hq'_head : q'.head hq'_ne = i := by
        have : q'.head hq'_ne = (l₁ ++ a :: l₂ ++ a :: l₃).head hq := by cases l₁ <;> simp [q']
        exact this.trans hqh
      have hq'_last : q'.getLast hq'_ne = j := by
        have h1 : q'.getLast hq'_ne = (a :: l₃).getLast (List.cons_ne_nil _ _) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
        have h2 : (l₁ ++ a :: l₂ ++ a :: l₃).getLast hq =
            (a :: l₃).getLast (List.cons_ne_nil _ _) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
        rw [h1, ← h2, hql]
      have hih := ih q'.length hq'_len q' rfl hq'_ne hq'_walk hq'_head hq'_last
      have hc_nn : 0 ≤ cycleWeight (zArcWeight z) (a :: l₂) := by
        simp only [cycleWeight]
        exact walkWeight_zArcWeight_nonneg hz _
      rw [walkWeight_remove_loop (zArcWeight z) l₁ l₂ l₃ a]
      linarith

private lemma zDist_self (D : Digraph V) {z : V → ℝ} (hz : ∀ v : V, 0 ≤ z v) (i : V) :
    zDist D z i i = 0 := by
  apply le_antisymm
  · have := zDist_le_walk D hz i i [i] (List.cons_ne_nil _ _) trivial rfl rfl
    simpa [walkWeight] using this
  · exact zDist_nonneg D hz i i

private lemma zDist_ge_z (D : Digraph V) {z : V → ℝ} (hz : ∀ v : V, 0 ≤ z v)
    (hz_le : ∀ v : V, z v ≤ 1) {i j : V} (hij : i ≠ j) :
    z i ≤ zDist D z i j := by
  have hmem : zDist D z i j ∈ zPathW D z i j := Finset.min'_mem _ _
  rcases Finset.mem_insert.mp hmem with h2 | hbi
  · linarith [hz_le i]
  · rcases Finset.mem_biUnion.mp hbi with ⟨k, _, hkf⟩
    rcases Finset.mem_image.mp hkf with ⟨f, hf, hfeq⟩
    rw [Finset.mem_filter, kWalkSet, Finset.mem_filter] at hf
    cases k with
    | zero => exact (hij (hf.2.symm.trans hf.1.2.1)).elim
    | succ k' =>
      rw [← hfeq]
      unfold kWalkWeight
      rw [Fin.sum_univ_succ]
      have h0 : zArcWeight z (f (0 : Fin (k' + 1)).castSucc) (f (0 : Fin (k' + 1)).succ) = z i := by
        simpa [zArcWeight] using congrArg z hf.2
      have hrest : 0 ≤ ∑ t : Fin k', zArcWeight z (f t.succ.castSucc) (f t.succ.succ) :=
        Finset.sum_nonneg fun t _ => hz _
      linarith

private lemma zDist_att (D : Digraph V) (z : V → ℝ) {i j : V} (hlt2 : zDist D z i j < 2) :
    ∃ p : List V, ∃ hp : p ≠ [], IsWalk D p ∧ p.head hp = i ∧ p.getLast hp = j ∧
      walkWeight (zArcWeight z) p = zDist D z i j := by
  have hmem : zDist D z i j ∈ zPathW D z i j := Finset.min'_mem _ _
  rcases Finset.mem_insert.mp hmem with h2 | hbi
  · linarith
  · rcases Finset.mem_biUnion.mp hbi with ⟨k, _, hkf⟩
    rcases Finset.mem_image.mp hkf with ⟨f, hf, hfeq⟩
    rw [Finset.mem_filter, kWalkSet, Finset.mem_filter] at hf
    refine ⟨List.ofFn f, by simp, (isWalk_ofFn_iff f).mpr hf.1.2.2,
      (ofFn_head f).trans hf.2, (ofFn_getLast f).trans hf.1.2.1, ?_⟩
    rw [walkWeight_ofFn (zArcWeight z) f, hfeq]

private lemma zDist_tri (D : Digraph V) {z : V → ℝ} (hz : ∀ v : V, 0 ≤ z v)
    (i j k : V) (hjk : D.adj j k) :
    zDist D z i k ≤ zDist D z i j + z j := by
  by_cases hlt2 : zDist D z i j < 2
  · obtain ⟨p, hp, hpw, hph, hpl, hpwt⟩ := zDist_att D z hlt2
    have hpk_ne : p ++ [k] ≠ [] := List.append_ne_nil_of_left_ne_nil hp [k]
    have hpk_w : IsWalk D (p ++ [k]) :=
      isWalk_append_arc hp (List.cons_ne_nil _ _) hpw trivial (by simpa [hpl] using hjk)
    have hle := zDist_le_walk D hz i k (p ++ [k]) hpk_ne hpk_w
      (by rw [List.head_append_of_ne_nil hp, hph]) (by simp)
    rw [walkWeight_append_singleton (zArcWeight z) hp k, hpl, hpwt] at hle
    exact hle
  · push Not at hlt2
    linarith [zDist_le_two D z i k, hz j]

private lemma zDist_pair (D : Digraph V) {z : V → ℝ} (hz : IsFeasibleCyclePrice D z)
    {i j : V} (hij : i ≠ j) :
    (2 : ℝ) ≤ zDist D z i j + zDist D z j i := by
  by_cases h1 : zDist D z i j < 2
  · by_cases h2 : zDist D z j i < 2
    · obtain ⟨p, hp, hpw, hph, hpl, hpwt⟩ := zDist_att D z h1
      obtain ⟨q, hq, hqw, hqh, hql, hqwt⟩ := zDist_att D z h2
      have hpd_ne : p.dropLast ≠ [] := dropLast_ne_nil_of_head_ne_last hp (by rw [hph, hpl]; exact hij)
      have hqd_ne : q.dropLast ≠ [] := dropLast_ne_nil_of_head_ne_last hq (by rw [hqh, hql]; exact hij.symm)
      let w : List V := p.dropLast ++ q.dropLast
      have hw_ne : w ≠ [] := List.append_ne_nil_of_left_ne_nil hpd_ne _
      have hw_walk : IsWalk D w :=
        isWalk_append_arc hpd_ne hqd_ne (isWalk_dropLast_of_walk hpw) (isWalk_dropLast_of_walk hqw)
          (by rw [dropLast_head_eq hq hqd_ne, hqh, ← hpl]; exact dropLast_last_adj hp hpd_ne hpw)
      have hw_close : D.adj (w.getLast hw_ne) (w.head hw_ne) := by
        rw [List.getLast_append_of_ne_nil _ hqd_ne, List.head_append_of_ne_nil hpd_ne,
          dropLast_head_eq hp hpd_ne, hph, ← hql]
        exact dropLast_last_adj hq hqd_ne hqw
      have hge := closedWalk_price_ge_two hz hw_ne hw_walk hw_close
      have hsum : (w.map z).sum = zDist D z i j + zDist D z j i := by
        rw [← hpwt, ← hqwt, walkWeight_zArcWeight, walkWeight_zArcWeight]
        simp [w]
      linarith
    · push Not at h2; linarith [zDist_nonneg D hz.1 i j]
  · push Not at h1; linarith [zDist_nonneg D hz.1 j i]

private lemma zDist_triangle (D : Digraph V) {z : V → ℝ} (hz : IsFeasibleCyclePrice D z)
    {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (h1 : zDist D z i j < 2) (h2 : zDist D z j k < 2) (h3 : zDist D z k i < 2) :
    (2 : ℝ) ≤ zDist D z i j + zDist D z j k + zDist D z k i := by
  obtain ⟨p1, hp1, hp1w, hp1h, hp1l, hp1wt⟩ := zDist_att D z h1
  obtain ⟨p2, hp2, hp2w, hp2h, hp2l, hp2wt⟩ := zDist_att D z h2
  obtain ⟨p3, hp3, hp3w, hp3h, hp3l, hp3wt⟩ := zDist_att D z h3
  have hd1 : p1.dropLast ≠ [] := dropLast_ne_nil_of_head_ne_last hp1 (by rw [hp1h, hp1l]; exact hij)
  have hd2 : p2.dropLast ≠ [] := dropLast_ne_nil_of_head_ne_last hp2 (by rw [hp2h, hp2l]; exact hjk)
  have hd3 : p3.dropLast ≠ [] := dropLast_ne_nil_of_head_ne_last hp3 (by rw [hp3h, hp3l]; exact hki)
  let w12 : List V := p1.dropLast ++ p2.dropLast
  have hw12_ne : w12 ≠ [] := List.append_ne_nil_of_left_ne_nil hd1 _
  have hw12_w : IsWalk D w12 :=
    isWalk_append_arc hd1 hd2 (isWalk_dropLast_of_walk hp1w) (isWalk_dropLast_of_walk hp2w)
      (by rw [dropLast_head_eq hp2 hd2, hp2h, ← hp1l]; exact dropLast_last_adj hp1 hd1 hp1w)
  let w : List V := w12 ++ p3.dropLast
  have hw_ne : w ≠ [] := List.append_ne_nil_of_left_ne_nil hw12_ne _
  have hw_w : IsWalk D w :=
    isWalk_append_arc hw12_ne hd3 hw12_w (isWalk_dropLast_of_walk hp3w)
      (by
        rw [List.getLast_append_of_ne_nil _ hd2, dropLast_head_eq hp3 hd3, hp3h, ← hp2l]
        exact dropLast_last_adj hp2 hd2 hp2w)
  have hw_close : D.adj (w.getLast hw_ne) (w.head hw_ne) := by
    rw [List.getLast_append_of_ne_nil _ hd3, List.head_append_of_ne_nil hw12_ne,
      List.head_append_of_ne_nil hd1, dropLast_head_eq hp1 hd1, hp1h, ← hp3l]
    exact dropLast_last_adj hp3 hd3 hp3w
  have hge := closedWalk_price_ge_two hz hw_ne hw_w hw_close
  have hsum : (w.map z).sum = zDist D z i j + zDist D z j k + zDist D z k i := by
    rw [← hp1wt, ← hp2wt, ← hp3wt, walkWeight_zArcWeight, walkWeight_zArcWeight,
      walkWeight_zArcWeight]
    simp [w, w12, add_assoc]
  linarith

/-- Step 1 of Ai–Yi Lemma 4.1: integrating the directed-ball inequality over `ξ ∈ (z i, 1)`. -/
private lemma ai_yi_step1_ball_integral (D : Digraph V) (r : ℕ)
    (hdeg : ∀ v : V, r ≤ outDeg D v) {z : V → ℝ}
    (hz : IsFeasibleCyclePrice D z) (hz_le : ∀ v : V, z v ≤ 1) (i : V) :
    let x : V → V → ℝ := fun u v => min 1 (zDist D z u v)
    let c : V → V → ℝ := fun u v =>
      z u * z v * (x u v - z u) - z u * (1 - z v) * min (z v) (1 - x u v)
    ∑ j ∈ Finset.univ.erase i, c i j ≤ z i * (1 - z i) * ((∑ j : V, z j) - (r : ℝ)) := by
  intro x c
  let Δ : ℝ := (∑ j : V, z j) - (r : ℝ)
  let a : ℝ := z i
  have hx_le_one : ∀ u v : V, x u v ≤ 1 := fun u v => min_le_left 1 (zDist D z u v)
  have hx_ge_z : ∀ u v : V, u ≠ v → z u ≤ x u v := fun u v huv =>
    le_min (hz_le u) (zDist_ge_z D hz.1 hz_le huv)
  by_cases ha1 : a = 1
  · have hzero_lhs : ∑ j ∈ Finset.univ.erase i, c i j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      have hx1 : x i j = 1 := le_antisymm (hx_le_one i j) (by linarith [hx_ge_z i j hji])
      dsimp only [c]
      rw [show z i = 1 from ha1, hx1, sub_self, min_eq_right (hz.1 j)]
      ring
    rw [hzero_lhs, show z i = 1 from ha1]
    simp
  · have ha_lt : a < 1 := lt_of_le_of_ne (hz_le i) ha1
    let g : V → ℝ → ℝ := fun j ξ =>
      z j * (if a ≤ ξ ∧ ξ < x i j then (1 : ℝ) else 0) -
      (1 - z j) * (if x i j ≤ ξ ∧ ξ < min 1 (x i j + z j) then (1 : ℝ) else 0)
    have hpointwise : ∀ ξ : ℝ, a < ξ → ξ < 1 →
        ∑ j ∈ Finset.univ.erase i, g j ξ ≤ Δ := by
      intro ξ hξ_lo hξ_hi
      let B : Finset V := Finset.univ.filter fun j => zDist D z i j + z j ≤ ξ
      let dB : Finset V := Finset.univ.filter fun j => zDist D z i j ≤ ξ ∧ ξ < zDist D z i j + z j
      have hiB : i ∈ B := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [zDist_self D hz.1 i, zero_add]
        exact le_of_lt hξ_lo
      have hB_ne : B.Nonempty := ⟨i, hiB⟩
      have hBdB_disj : Disjoint B dB := by
        rw [Finset.disjoint_left]
        intro j hjB hjdB
        linarith [(Finset.mem_filter.mp hjB).2, (Finset.mem_filter.mp hjdB).2.2]
      have hball_ineq : (r : ℝ) ≤ (dB.card : ℝ) + ∑ j ∈ B, z j := by
        by_cases hdBr : r ≤ dB.card
        · have h1 : (r : ℝ) ≤ (dB.card : ℝ) := by exact_mod_cast hdBr
          have h2 : 0 ≤ ∑ j ∈ B, z j := Finset.sum_nonneg fun j _ => hz.1 j
          linarith
        · push Not at hdBr
          let r' : ℕ := r - dB.card
          have hr' : 1 ≤ r' := by omega
          have hdegB : ∀ u ∈ B, r' ≤ (B.filter fun w => D.adj u w).card := by
            intro u huB
            have hu_le : zDist D z i u + z u ≤ ξ := (Finset.mem_filter.mp huB).2
            have hsub : (Finset.univ.filter fun w => D.adj u w) ⊆
                (B.filter fun w => D.adj u w) ∪ dB := by
              intro w hw
              have huw : D.adj u w := (Finset.mem_filter.mp hw).2
              have hdw : zDist D z i w ≤ ξ := (zDist_tri D hz.1 i u w huw).trans hu_le
              by_cases hdwz : zDist D z i w + z w ≤ ξ
              · exact Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdwz⟩, huw⟩)
              · push Not at hdwz
                exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdw, hdwz⟩)
            have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have hdu : r ≤ (Finset.univ.filter fun w => D.adj u w).card := hdeg u
            omega
          have h31 := ai_yi_cycle_price_on D hz B r' hB_ne hr' hdegB
          have hcast : (r' : ℝ) = (r : ℝ) - (dB.card : ℝ) := Nat.cast_sub (le_of_lt hdBr)
          linarith
      have hsum_split : (∑ j : V, z j) - (∑ j ∈ B, z j) - (dB.card : ℝ) =
          ∑ j : V, ((if j ∉ B then z j else 0) - (if j ∈ dB then (1 : ℝ) else 0)) := by
        have h1 : (∑ j : V, z j) - (∑ j ∈ B, z j) = ∑ j : V, if j ∉ B then z j else 0 := by
          have hadd : (∑ j ∈ B, z j) + (∑ j : V, if j ∉ B then z j else 0) = ∑ j : V, z j := by
            have hBsum : ∑ j ∈ B, z j = ∑ j : V, if j ∈ B then z j else 0 := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            rw [hBsum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by by_cases h : j ∈ B <;> simp [h]
          linarith
        have h2 : (dB.card : ℝ) = ∑ j : V, if j ∈ dB then (1 : ℝ) else 0 := by simp
        rw [h1, h2, ← Finset.sum_sub_distrib]
      have hΔ_ge : ∑ j ∈ Finset.univ.erase i,
          ((if j ∉ B then z j else 0) - (if j ∈ dB then (1 : ℝ) else 0)) ≤ Δ := by
        have hi_not_dB : i ∉ dB := Finset.disjoint_left.mp hBdB_disj hiB
        have hfull : ∑ j : V, ((if j ∉ B then z j else 0) - (if j ∈ dB then (1 : ℝ) else 0)) =
            ∑ j ∈ Finset.univ.erase i,
              ((if j ∉ B then z j else 0) - (if j ∈ dB then (1 : ℝ) else 0)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp [hiB, hi_not_dB]
        rw [← hfull, ← hsum_split]
        dsimp only [Δ]
        linarith
      have hterm_eq : ∀ j ∈ Finset.univ.erase i,
          g j ξ = (if j ∉ B then z j else 0) - (if j ∈ dB then (1 : ℝ) else 0) := by
        intro j _
        have hiff1 : (a ≤ ξ ∧ ξ < x i j) ↔ ξ < zDist D z i j := by
          constructor
          · rintro ⟨_, hlt⟩
            exact lt_of_lt_of_le hlt (min_le_right 1 (zDist D z i j))
          · intro hlt
            exact ⟨le_of_lt hξ_lo, lt_min hξ_hi hlt⟩
        have hiff2 : (x i j ≤ ξ ∧ ξ < min 1 (x i j + z j)) ↔
            (zDist D z i j ≤ ξ ∧ ξ < zDist D z i j + z j) := by
          by_cases hd1 : zDist D z i j < 1
          · have hxeq : x i j = zDist D z i j := min_eq_right (le_of_lt hd1)
            rw [hxeq]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_lt_of_le h2 (min_le_right _ _)⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, lt_min hξ_hi h2⟩
          · push Not at hd1
            have hxeq : x i j = 1 := min_eq_left hd1
            rw [hxeq]
            constructor
            · rintro ⟨h1, _⟩; linarith
            · rintro ⟨h1, _⟩; linarith
        dsimp only [g]
        rw [if_congr hiff1 rfl rfl, if_congr hiff2 rfl rfl]
        have hB_iff : j ∈ B ↔ zDist D z i j + z j ≤ ξ := by simp [B]
        have hdB_iff : j ∈ dB ↔ zDist D z i j ≤ ξ ∧ ξ < zDist D z i j + z j := by simp [dB]
        rw [if_congr (not_congr hB_iff) rfl rfl, if_congr hdB_iff rfl rfl]
        by_cases h1 : ξ < zDist D z i j
        · have h2 : ¬ (zDist D z i j + z j ≤ ξ) := by linarith [hz.1 j]
          have h3 : ¬ (zDist D z i j ≤ ξ ∧ ξ < zDist D z i j + z j) := by intro h; linarith
          simp [h1, h2, h3]
        · push Not at h1
          by_cases h2 : ξ < zDist D z i j + z j
          · have h3 : ¬ (zDist D z i j + z j ≤ ξ) := by linarith
            have h4 : ¬ (ξ < zDist D z i j) := by linarith
            simp [h1, h2, h3, h4]
          · push Not at h2
            have h4 : ¬ (ξ < zDist D z i j) := by linarith
            have h5 : ¬ (zDist D z i j ≤ ξ ∧ ξ < zDist D z i j + z j) := by intro h; linarith
            simp [h2, h4, h5]
      rw [Finset.sum_congr rfl hterm_eq]
      exact hΔ_ge
    let P : Finset ℝ :=
      {a, 1} ∪
      ((Finset.univ.erase i).image fun j => x i j) ∪
      ((Finset.univ.erase i).image fun j => min 1 (x i j + z j))
    let l : List ℝ := P.sort (· ≤ ·)
    have haP : a ∈ P := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self a _))
    have h1P : (1 : ℝ) ∈ P := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)))
    have hP_bounds : ∀ t ∈ P, a ≤ t ∧ t ≤ 1 := by
      intro t ht
      rcases Finset.mem_union.mp ht with ht12 | ht3
      · rcases Finset.mem_union.mp ht12 with ht1 | ht2
        · rcases Finset.mem_insert.mp ht1 with rfl | ht1'
          · exact ⟨le_rfl, le_of_lt ha_lt⟩
          · rw [Finset.mem_singleton.mp ht1']; exact ⟨le_of_lt ha_lt, le_rfl⟩
        · rcases Finset.mem_image.mp ht2 with ⟨j, hj, rfl⟩
          exact ⟨hx_ge_z i j (Ne.symm (Finset.ne_of_mem_erase hj)), hx_le_one i j⟩
      · rcases Finset.mem_image.mp ht3 with ⟨j, hj, rfl⟩
        have hge := hx_ge_z i j (Ne.symm (Finset.ne_of_mem_erase hj))
        exact ⟨le_min (le_of_lt ha_lt) (by linarith [hz.1 j]), min_le_left 1 _⟩
    have hl_mem : ∀ t : ℝ, t ∈ l ↔ t ∈ P := fun t => Finset.mem_sort (· ≤ ·)
    have hl_ne : l ≠ [] := by
      intro h
      have : a ∈ l := (hl_mem a).mpr haP
      rw [h] at this
      simp at this
    have hl_pw : l.Pairwise (· < ·) := by
      have hle := Finset.pairwise_sort P (· ≤ ·)
      have hnd := Finset.sort_nodup P (· ≤ ·)
      exact (List.pairwise_iff_getElem.mpr fun p q hp hq hpq =>
        lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle p q hp hq hpq)
          (fun heq => (Nat.ne_of_lt hpq) (by
            have hinj := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) heq
            exact congrArg Fin.val hinj)))
    have hl_head : l.head hl_ne = a := by
      apply le_antisymm
      · have hmem_a : a ∈ l := (hl_mem a).mpr haP
        obtain ⟨ia, hia, hia_eq⟩ := List.getElem_of_mem hmem_a
        rw [List.head_eq_getElem hl_ne, ← hia_eq]
        by_cases h0 : 0 < ia
        · exact le_of_lt (List.pairwise_iff_getElem.mp hl_pw 0 ia (by omega) hia h0)
        · have heq : ia = 0 := by omega
          subst heq
          exact le_rfl
      · exact (hP_bounds _ ((hl_mem _).mp (List.head_mem hl_ne))).1
    have hl_last : l.getLast hl_ne = 1 := by
      apply le_antisymm
      · exact (hP_bounds _ ((hl_mem _).mp (List.getLast_mem hl_ne))).2
      · have hmem_1 : (1 : ℝ) ∈ l := (hl_mem 1).mpr h1P
        obtain ⟨i1, hi1, hi1_eq⟩ := List.getElem_of_mem hmem_1
        rw [List.getLast_eq_getElem hl_ne, ← hi1_eq]
        by_cases hlt : i1 < l.length - 1
        · exact le_of_lt (List.pairwise_iff_getElem.mp hl_pw i1 (l.length - 1) hi1 (by omega) hlt)
        · have heq : i1 = l.length - 1 := by omega
          subst heq
          exact le_rfl
    have hmono := midpointSum_mono hl_ne hl_pw fun ξ h1 h2 =>
      hpointwise ξ (hl_head ▸ h1) (hl_last ▸ h2)
    rw [midpointSum_sum, midpointSum_const Δ hl_ne, hl_head, hl_last] at hmono
    have heval : ∀ j ∈ Finset.univ.erase i,
        midpointSum (g j) l = z j * (x i j - a) - (1 - z j) * min (z j) (1 - x i j) := by
      intro j hj
      have hji : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      have hge : a ≤ x i j := hx_ge_z i j hji
      have hle1 : x i j ≤ 1 := hx_le_one i j
      have hle2 : x i j ≤ min 1 (x i j + z j) := le_min hle1 (by linarith [hz.1 j])
      have hmem_x : x i j ∈ l := (hl_mem _).mpr
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)))
      have hmem_m : min 1 (x i j + z j) ∈ l := (hl_mem _).mpr
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
      have h1 := midpointSum_indicator_Ico hl_ne hl_pw (by rw [hl_head]) hge (by rw [hl_last]; exact hle1)
        ((hl_mem a).mpr haP) hmem_x
      have h2 := midpointSum_indicator_Ico hl_ne hl_pw (by rw [hl_head]; exact hge) hle2
        (by rw [hl_last]; exact min_le_left 1 _) hmem_x hmem_m
      have hmin_eq : min 1 (x i j + z j) - x i j = min (z j) (1 - x i j) := by
        rw [min_comm (z j) (1 - x i j)]
        by_cases h : x i j + z j ≤ 1
        · rw [min_eq_right h, min_eq_right (by linarith)]; ring
        · push Not at h
          rw [min_eq_left (le_of_lt h), min_eq_left (by linarith)]
      dsimp only [g]
      rw [midpointSum_linear, h1, h2, hmin_eq]
    rw [Finset.sum_congr rfl heval] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (hz.1 i)
    rw [Finset.mul_sum] at hmul
    have hlhs_eq : ∑ j ∈ Finset.univ.erase i,
        a * (z j * (x i j - a) - (1 - z j) * min (z j) (1 - x i j)) =
        ∑ j ∈ Finset.univ.erase i, c i j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [c, a]
      ring
    have hrhs_eq : a * (Δ * (1 - a)) = z i * (1 - z i) * Δ := by
      dsimp only [a]
      ring
    linarith

omit [DecidableEq V] in
/-- **Ai–Yi (Dec 22, 2026) Lemma 4.1 — Quantitative Price-Variance Inequality:**
Let `D` be a nonempty finite loopless digraph with minimum out-degree `δ^+(D) ≥ r ≥ 1`, and let
`z : V → ℝ` be a `[0, 1]`-valued feasible cycle price vector (`z(C) ≥ 2` on every directed cycle).
Then `(1 / 2000) * ∑ i, z i * (1 - z i) ≤ (∑ i, z i) - r`. -/
theorem ai_yi_quantitative_price_inequality [Nonempty V] (D : Digraph V) (r : ℕ) (hr : 1 ≤ r)
    (hdeg : ∀ v : V, r ≤ outDeg D v) {z : V → ℝ}
    (hz : IsFeasibleCyclePrice D z) (hz_le : ∀ v : V, z v ≤ 1) :
    (1 / 2000 : ℝ) * (∑ i : V, z i * (1 - z i)) ≤ (∑ i : V, z i) - (r : ℝ) := by
  let lam : V → ℝ := fun i => z i * (1 - z i)
  let Λ : ℝ := ∑ i : V, lam i
  let Δ : ℝ := (∑ i : V, z i) - (r : ℝ)
  have hlam_nn : ∀ i : V, 0 ≤ lam i := fun i =>
    mul_nonneg (hz.1 i) (sub_nonneg.mpr (hz_le i))
  have hlam_le_quarter : ∀ i : V, lam i ≤ 1 / 4 := fun i => by
    dsimp only [lam]
    nlinarith [sq_nonneg (z i - 1 / 2)]
  -- By contradiction, assume `Δ < (1 / 2000) * Λ`.
  by_contra hlt_contra
  push Not at hlt_contra
  have hΔ_ge_one : (1 : ℝ) ≤ Δ := by
    have h31 := ai_yi_cycle_price_ge_delta_add_one D r hr hdeg hz
    dsimp only [Δ]
    linarith
  have hΛ_gt : (2000 : ℝ) < Λ := by linarith only [hΔ_ge_one, hlt_contra]
  have hΛ_pos : (0 : ℝ) < Λ := by linarith only [hΛ_gt]
  let x : V → V → ℝ := fun i j => min 1 (zDist D z i j)
  have hx_le_one : ∀ i j : V, x i j ≤ 1 := fun i j => min_le_left 1 (zDist D z i j)
  have hx_ge_z : ∀ i j : V, i ≠ j → z i ≤ x i j := fun i j hij =>
    le_min (hz_le i) (zDist_ge_z D hz.1 hz_le hij)
  have hx_one_or : ∀ i j : V, i ≠ j → x i j = 1 ∨ x j i = 1 := by
    intro i j hij
    have hp := zDist_pair D hz hij
    by_cases h1 : 1 ≤ zDist D z i j
    · exact Or.inl (min_eq_left h1)
    · exact Or.inr (min_eq_left (by linarith))
  let c : V → V → ℝ := fun i j =>
    z i * z j * (x i j - z i) - z i * (1 - z j) * min (z j) (1 - x i j)
  let s : V → V → ℝ := fun i j => c i j + c j i
  have hstep1 : ∀ i : V, ∑ j ∈ Finset.univ.erase i, c i j ≤ lam i * Δ :=
    fun i => ai_yi_step1_ball_integral D r hdeg hz hz_le i
  -- Step 2: Pair slack lower bounds & double sum.
  have hsum_s : ∑ i : V, ∑ j ∈ Finset.univ.erase i, s i j ≤ 2 * Λ * Δ := by
    have hsum_c : ∑ i : V, ∑ j ∈ Finset.univ.erase i, c i j ≤ Λ * Δ := by
      calc ∑ i : V, ∑ j ∈ Finset.univ.erase i, c i j
          ≤ ∑ i : V, lam i * Δ := Finset.sum_le_sum fun i _ => hstep1 i
        _ = Λ * Δ := by rw [← Finset.sum_mul]
    have hswap : ∑ i : V, ∑ j ∈ Finset.univ.erase i, c j i =
        ∑ i : V, ∑ j ∈ Finset.univ.erase i, c i j := by
      have h1 : ∀ f : V → V → ℝ, ∑ i : V, ∑ j ∈ Finset.univ.erase i, f i j =
          ∑ i : V, ∑ j : V, if j ≠ i then f i j else 0 := by
        intro f
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp
      rw [h1 (fun i j => c j i), h1 c, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j <;> simp [hij, ne_comm]
    have hdouble : ∑ i : V, ∑ j ∈ Finset.univ.erase i, s i j =
        2 * ∑ i : V, ∑ j ∈ Finset.univ.erase i, c i j := by
      have : ∑ i : V, ∑ j ∈ Finset.univ.erase i, s i j =
          (∑ i : V, ∑ j ∈ Finset.univ.erase i, c i j) +
          ∑ i : V, ∑ j ∈ Finset.univ.erase i, c j i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
      rw [this, hswap]
      ring
    linarith only [hsum_c, hdouble]
  have hs_symm : ∀ i j : V, s i j = s j i := fun i j => add_comm (c i j) (c j i)
  have hs_lower_of_xji : ∀ i j : V, i ≠ j → x j i = 1 →
      0 ≤ s i j ∧ lam i * lam j * (2 * x i j - z i + z j - 1) ≤ s i j := by
    intro i j hij hxji
    have ha0 : 0 ≤ z i := hz.1 i
    have ha1 : z i ≤ 1 := hz_le i
    have hb0 : 0 ≤ z j := hz.1 j
    have hb1 : z j ≤ 1 := hz_le j
    have hxa : z i ≤ x i j := hx_ge_z i j hij
    have hcji : c j i = z i * z j * (1 - z j) := by
      dsimp only [c]
      rw [hxji, sub_self, min_eq_right ha0]
      ring
    have hmax_eq : z j - min (z j) (1 - x i j) = max 0 (x i j + z j - 1) := by
      by_cases h : z j ≤ 1 - x i j
      · rw [min_eq_left h, sub_self, max_eq_left (by linarith)]
      · push Not at h
        rw [min_eq_right (le_of_lt h), max_eq_right (by linarith)]
        ring
    have hs_eq : s i j = z i * z j * (x i j - z i) + z i * (1 - z j) * max 0 (x i j + z j - 1) := by
      dsimp only [s]
      rw [hcji]
      dsimp only [c]
      linear_combination (z i * (1 - z j)) * hmax_eq
    have hnn : 0 ≤ s i j := by
      rw [hs_eq]
      have h1 : 0 ≤ z i * z j * (x i j - z i) := mul_nonneg (mul_nonneg ha0 hb0) (by linarith)
      have h2 : 0 ≤ z i * (1 - z j) * max 0 (x i j + z j - 1) :=
        mul_nonneg (mul_nonneg ha0 (by linarith)) (le_max_left 0 _)
      linarith
    have hlam_ab : lam i * lam j ≤ z i * z j := by
      dsimp only [lam]
      have h1 : (1 - z i) * (1 - z j) ≤ 1 := by nlinarith only [ha0, ha1, hb0, hb1]
      nlinarith only [h1, mul_nonneg ha0 hb0]
    have hlam_a1b : lam i * lam j ≤ z i * (1 - z j) := by
      dsimp only [lam]
      have h1 : (1 - z i) * z j ≤ 1 := by nlinarith only [ha0, ha1, hb0, hb1]
      nlinarith only [h1, mul_nonneg ha0 (show 0 ≤ 1 - z j by linarith)]
    have hlower : lam i * lam j * (2 * x i j - z i + z j - 1) ≤ s i j := by
      rw [hs_eq]
      have ht1 : lam i * lam j * (x i j - z i) ≤ z i * z j * (x i j - z i) :=
        mul_le_mul_of_nonneg_right hlam_ab (by linarith)
      have ht2 : lam i * lam j * (x i j + z j - 1) ≤
          z i * (1 - z j) * max 0 (x i j + z j - 1) := by
        calc lam i * lam j * (x i j + z j - 1)
            ≤ lam i * lam j * max 0 (x i j + z j - 1) :=
              mul_le_mul_of_nonneg_left (le_max_right 0 _) (mul_nonneg (hlam_nn i) (hlam_nn j))
          _ ≤ z i * (1 - z j) * max 0 (x i j + z j - 1) :=
              mul_le_mul_of_nonneg_right hlam_a1b (le_max_left 0 _)
      linarith only [ht1, ht2]
    exact ⟨hnn, hlower⟩
  have hs_nn : ∀ i j : V, i ≠ j → 0 ≤ s i j := by
    intro i j hij
    rcases hx_one_or i j hij with h1 | h2
    · rw [hs_symm]; exact (hs_lower_of_xji j i hij.symm h1).1
    · exact (hs_lower_of_xji i j hij h2).1
  have hs_both_one : ∀ i j : V, x i j = 1 → x j i = 1 → 2 * lam i * lam j ≤ s i j := by
    intro i j h1 h2
    have hcij : c i j = lam i * z j := by
      dsimp only [c, lam]; rw [h1, sub_self, min_eq_right (hz.1 j)]; ring
    have hcji : c j i = lam j * z i := by
      dsimp only [c, lam]; rw [h2, sub_self, min_eq_right (hz.1 i)]; ring
    have hle1 : lam j ≤ z j := by dsimp only [lam]; nlinarith only [hz.1 j, hz_le j]
    have hle2 : lam i ≤ z i := by dsimp only [lam]; nlinarith only [hz.1 i, hz_le i]
    dsimp only [s]
    rw [hcij, hcji]
    nlinarith only [hle1, hle2, hlam_nn i, hlam_nn j]
  -- Step 3: Auxiliary triangle-free oriented graph `θ` on `V₊ = {i | lam i > 0}`.
  let Vpos : Finset V := Finset.univ.filter fun i => 0 < lam i
  have hsum_Vpos : ∑ i ∈ Vpos, lam i = Λ := by
    dsimp only [Λ]
    refine Finset.sum_subset (Finset.subset_univ Vpos) fun i _ hi => ?_
    have hnot : ¬ (0 < lam i) := fun hpos => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    exact le_antisymm (not_lt.mp hnot) (hlam_nn i)
  let θ : V → V → Prop := fun i j =>
    i ∈ Vpos ∧ j ∈ Vpos ∧ i ≠ j ∧ s i j < lam i * lam j / 3 ∧ x i j < 1
  have hθ_asym : ∀ i j : V, θ i j → ¬ θ j i := by
    intro i j h1 h2
    rcases hx_one_or i j h1.2.2.1 with hx1 | hx2
    · linarith only [hx1, h1.2.2.2.2]
    · linarith only [hx2, h2.2.2.2.2]
  have hθ_shift : ∀ i j : V, θ i j →
      zDist D z i j < 1 ∧ zDist D z i j + (z j - z i) / 2 < 2 / 3 ∧ z i + z j < 4 / 3 := by
    intro i j hθ
    rcases hθ with ⟨hi, hj, hij, hs_lt, hx_lt⟩
    have hxji : x j i = 1 := (hx_one_or i j hij).resolve_left (ne_of_lt hx_lt)
    have hdist_lt : zDist D z i j < 1 := by
      by_contra hge
      push Not at hge
      have : x i j = 1 := min_eq_left hge
      linarith only [this, hx_lt]
    have hxeq : x i j = zDist D z i j := min_eq_right (le_of_lt hdist_lt)
    have hlow := (hs_lower_of_xji i j hij hxji).2
    rw [hxeq] at hlow
    have hli : 0 < lam i := (Finset.mem_filter.mp hi).2
    have hlj : 0 < lam j := (Finset.mem_filter.mp hj).2
    have hprod : 0 < lam i * lam j := mul_pos hli hlj
    have hshift : zDist D z i j + (z j - z i) / 2 < 2 / 3 := by
      nlinarith only [hlow, hs_lt, hprod]
    have hsum_z : z i + z j < 4 / 3 := by
      linarith only [hshift, zDist_ge_z D hz.1 hz_le hij]
    exact ⟨hdist_lt, hshift, hsum_z⟩
  have hθ_no_tri : ∀ i j k : V, θ i j → θ j k → ¬ θ k i := by
    intro i j k hij hjk hki
    have h1 := hθ_shift i j hij
    have h2 := hθ_shift j k hjk
    have h3 := hθ_shift k i hki
    have htri := zDist_triangle D hz hij.2.2.1 hjk.2.2.1 hki.2.2.1
      (by linarith only [h1.1]) (by linarith only [h2.1]) (by linarith only [h3.1])
    linarith only [htri, h1.2.1, h2.2.1, h3.2.1]
  have hθ_in_c : ∀ i j : V, θ j i → lam i * lam j ≤ c i j := by
    intro i j hji
    have hxij : x i j = 1 := (hx_one_or j i hji.2.2.1).resolve_left (ne_of_lt hji.2.2.2.2)
    have hcij : c i j = lam i * z j := by
      dsimp only [c, lam]; rw [hxij, sub_self, min_eq_right (hz.1 j)]; ring
    have hlj : lam j ≤ z j := by dsimp only [lam]; nlinarith only [hz.1 j, hz_le j]
    rw [hcij]
    exact mul_le_mul_of_nonneg_left hlj (hlam_nn i)
  let nonAdj : V → V → Prop := fun i j =>
    i ∈ Vpos ∧ j ∈ Vpos ∧ i ≠ j ∧ ¬ θ i j ∧ ¬ θ j i
  have hnonAdj_s : ∀ i j : V, nonAdj i j → lam i * lam j / 3 ≤ s i j := by
    intro i j ⟨hi, hj, hij, h1, h2⟩
    by_contra hlt
    push Not at hlt
    have hli : 0 < lam i := (Finset.mem_filter.mp hi).2
    have hlj : 0 < lam j := (Finset.mem_filter.mp hj).2
    by_cases hx1 : x i j < 1
    · exact h1 ⟨hi, hj, hij, hlt, hx1⟩
    · by_cases hx2 : x j i < 1
      · exact h2 ⟨hj, hi, hij.symm, by rw [hs_symm, mul_comm]; exact hlt, hx2⟩
      · have hxeq1 : x i j = 1 := le_antisymm (hx_le_one i j) (not_lt.mp hx1)
        have hxeq2 : x j i = 1 := le_antisymm (hx_le_one j i) (not_lt.mp hx2)
        have h2l := hs_both_one i j hxeq1 hxeq2
        nlinarith only [hlt, h2l, mul_pos hli hlj]
  let barLam : V → ℝ := fun i => ∑ j ∈ Vpos.filter (fun j => nonAdj i j), lam j
  have hbarLam_sum : ∑ i ∈ Vpos, lam i * barLam i < (3 / 1000 : ℝ) * Λ ^ 2 := by
    have h1 : ∑ i ∈ Vpos, lam i * barLam i ≤
        3 * ∑ i : V, ∑ j ∈ Finset.univ.erase i, s i j := by
      calc ∑ i ∈ Vpos, lam i * barLam i
          = ∑ i ∈ Vpos, ∑ j ∈ Vpos.filter (fun j => nonAdj i j), lam i * lam j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [barLam]
              rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ Vpos, ∑ j ∈ Vpos.filter (fun j => nonAdj i j), 3 * s i j := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
              have hna := (Finset.mem_filter.mp hj).2
              linarith only [hnonAdj_s i j hna]
        _ ≤ ∑ i ∈ Vpos, ∑ j ∈ Finset.univ.erase i, 3 * s i j := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
              · intro j hj
                exact Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_filter.mp hj).2.2.2.1, Finset.mem_univ _⟩
              · intro j hj _
                linarith only [hs_nn i j (Ne.symm (Finset.ne_of_mem_erase hj))]
        _ ≤ ∑ i : V, ∑ j ∈ Finset.univ.erase i, 3 * s i j := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
                Finset.sum_nonneg fun j hj => by
                  linarith only [hs_nn i j (Ne.symm (Finset.ne_of_mem_erase hj))]
        _ = 3 * ∑ i : V, ∑ j ∈ Finset.univ.erase i, s i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    nlinarith only [h1, hsum_s, hlt_contra, hΛ_pos]
  -- Step 4: Heavy core `V₂ ⊆ V₁ ⊆ Vpos` and minimum-out-weight contradiction.
  let V₁ : Finset V := Vpos.filter fun i => barLam i ≤ (3 / 100 : ℝ) * Λ
  have hbad_V₁ : ∑ i ∈ Vpos \ V₁, lam i < (1 / 10 : ℝ) * Λ := by
    have h1 : (3 / 100 : ℝ) * Λ * (∑ i ∈ Vpos \ V₁, lam i) ≤
        ∑ i ∈ Vpos, lam i * barLam i := by
      calc (3 / 100 : ℝ) * Λ * (∑ i ∈ Vpos \ V₁, lam i)
          = ∑ i ∈ Vpos \ V₁, lam i * ((3 / 100 : ℝ) * Λ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i ∈ Vpos \ V₁, lam i * barLam i := by
              refine Finset.sum_le_sum fun i hi => ?_
              rcases Finset.mem_sdiff.mp hi with ⟨hiP, hi1⟩
              have hgt : (3 / 100 : ℝ) * Λ < barLam i := by
                by_contra hle
                push Not at hle
                exact hi1 (Finset.mem_filter.mpr ⟨hiP, hle⟩)
              exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (hlam_nn i)
        _ ≤ ∑ i ∈ Vpos, lam i * barLam i := by
              refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ =>
                mul_nonneg (hlam_nn i) (Finset.sum_nonneg fun j _ => hlam_nn j)
    nlinarith only [h1, hbarLam_sum, hΛ_pos]
  let V₂ : Finset V := V₁.filter fun i => z i ≤ 2 / 3
  let Bhi : Finset V := V₁.filter fun i => 2 / 3 < z i
  have hBhi_le : ∑ i ∈ Bhi, lam i ≤ 1 / 4 + (3 / 100 : ℝ) * Λ := by
    by_cases hne : Bhi.Nonempty
    · obtain ⟨u, hu⟩ := hne
      have huV₁ : u ∈ V₁ := (Finset.mem_filter.mp hu).1
      have huPos : u ∈ Vpos := (Finset.mem_filter.mp huV₁).1
      have hu_gt : 2 / 3 < z u := (Finset.mem_filter.mp hu).2
      have hu_bar : barLam u ≤ (3 / 100 : ℝ) * Λ := (Finset.mem_filter.mp huV₁).2
      have hsub : Bhi.erase u ⊆ Vpos.filter (fun j => nonAdj u j) := by
        intro j hj
        have hju : j ≠ u := Finset.ne_of_mem_erase hj
        have hjB : j ∈ Bhi := Finset.mem_of_mem_erase hj
        have hjPos : j ∈ Vpos := (Finset.mem_filter.mp (Finset.mem_filter.mp hjB).1).1
        have hj_gt : 2 / 3 < z j := (Finset.mem_filter.mp hjB).2
        refine Finset.mem_filter.mpr ⟨hjPos, huPos, hjPos, hju.symm, ?_, ?_⟩
        · intro hθ; linarith only [hu_gt, hj_gt, (hθ_shift u j hθ).2.2]
        · intro hθ; linarith only [hu_gt, hj_gt, (hθ_shift j u hθ).2.2]
      rw [← Finset.add_sum_erase _ _ hu]
      have hsum_le : ∑ j ∈ Bhi.erase u, lam j ≤ barLam u :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hlam_nn j
      linarith only [hsum_le, hu_bar, hlam_le_quarter u]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      linarith only [hΛ_pos]
  have hV₂_wt : (86 / 100 : ℝ) * Λ < ∑ i ∈ V₂, lam i := by
    have hsplit1 : (∑ i ∈ V₁, lam i) + (∑ i ∈ Vpos \ V₁, lam i) = Λ := by
      have hdisj : Disjoint V₁ (Vpos \ V₁) := Finset.disjoint_sdiff
      have hunion : V₁ ∪ (Vpos \ V₁) = Vpos := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      rw [← Finset.sum_union hdisj, hunion, hsum_Vpos]
    have hsplit2 : (∑ i ∈ V₂, lam i) + (∑ i ∈ Bhi, lam i) = ∑ i ∈ V₁, lam i := by
      have hdisj : Disjoint V₂ Bhi := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        linarith only [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      have hunion : V₂ ∪ Bhi = V₁ := by
        ext i
        simp only [V₂, Bhi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases le_or_gt (z i) (2 / 3) with hle | hgt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hgt⟩
      rw [← Finset.sum_union hdisj, hunion]
    linarith only [hsplit1, hsplit2, hbad_V₁, hBhi_le, hΛ_gt]
  have hV₂_ne : V₂.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hV₂_wt
    linarith only [hV₂_wt, hΛ_pos]
  -- Out-weight inside `V₂` for every `i ∈ V₂` exceeds `0.06 * Λ`.
  let outW : V → ℝ := fun i => ∑ j ∈ V₂.filter (fun j => θ i j), lam j
  have houtW_gt : ∀ i ∈ V₂, (6 / 100 : ℝ) * Λ < outW i := by
    intro i hi₂
    have hi₁ : i ∈ V₁ := (Finset.mem_filter.mp hi₂).1
    have hiPos : i ∈ Vpos := (Finset.mem_filter.mp hi₁).1
    have ha_le : z i ≤ 2 / 3 := (Finset.mem_filter.mp hi₂).2
    have hlam_pos : 0 < lam i := (Finset.mem_filter.mp hiPos).2
    have ha_pos : 0 < z i := by
      by_contra hle
      have h0 : z i = 0 := le_antisymm (not_lt.mp hle) (hz.1 i)
      dsimp only [lam] at hlam_pos
      rw [h0, zero_mul] at hlam_pos
      linarith only [hlam_pos]
    have hi_bar : barLam i ≤ (3 / 100 : ℝ) * Λ := (Finset.mem_filter.mp hi₁).2
    let InSet : Finset V := Vpos.filter fun j => θ j i
    let w : ℝ := ∑ j ∈ InSet, lam j
    have hw_nn : 0 ≤ w := Finset.sum_nonneg fun j _ => hlam_nn j
    have hIn_sub : InSet ⊆ Finset.univ.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.2.2.1, Finset.mem_univ _⟩
    have hball_i : lam i * w - z i * (Λ - w) ≤ lam i * Δ := by
      have h1 := hstep1 i
      have hsplit : ∑ j ∈ Finset.univ.erase i, c i j =
          (∑ j ∈ InSet, c i j) + ∑ j ∈ (Finset.univ.erase i) \ InSet, c i j := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hIn_sub]
      have hIn_ge : lam i * w ≤ ∑ j ∈ InSet, c i j := by
        dsimp only [w]
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj => hθ_in_c i j (Finset.mem_filter.mp hj).2
      have hOther_ge : -(z i * (Λ - w)) ≤ ∑ j ∈ (Finset.univ.erase i) \ InSet, c i j := by
        have hc_ge : ∀ j ∈ (Finset.univ.erase i) \ InSet, -(z i * lam j) ≤ c i j := by
          intro j hj
          have hji : i ≠ j := Ne.symm (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hj).1)
          have hterm1 : 0 ≤ z i * z j * (x i j - z i) :=
            mul_nonneg (mul_nonneg (hz.1 i) (hz.1 j)) (by linarith only [hx_ge_z i j hji])
          have hterm2 : z i * (1 - z j) * min (z j) (1 - x i j) ≤ z i * lam j := by
            have hmin : min (z j) (1 - x i j) ≤ z j := min_le_left _ _
            have hcoef : 0 ≤ z i * (1 - z j) := mul_nonneg (hz.1 i) (by linarith only [hz_le j])
            have hmul := mul_le_mul_of_nonneg_left hmin hcoef
            dsimp only [lam]
            linarith only [hmul]
          dsimp only [c]
          linarith only [hterm1, hterm2]
        have hsum_neg : -(z i * ∑ j ∈ (Finset.univ.erase i) \ InSet, lam j) ≤
            ∑ j ∈ (Finset.univ.erase i) \ InSet, c i j := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum hc_ge
        have hsum_le_compl : ∑ j ∈ (Finset.univ.erase i) \ InSet, lam j ≤ Λ - w := by
          have hdisj : Disjoint ((Finset.univ.erase i) \ InSet) InSet := Finset.sdiff_disjoint
          have hsub : ((Finset.univ.erase i) \ InSet) ∪ InSet ⊆ Finset.univ := Finset.subset_univ _
          have htot := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hlam_nn j
          rw [Finset.sum_union hdisj] at htot
          dsimp only [Λ, w]
          linarith only [htot]
        nlinarith only [hsum_neg, hsum_le_compl, hz.1 i]
      linarith only [h1, hsplit, hIn_ge, hOther_ge]
    have hw_lt : w < (76 / 100 : ℝ) * Λ := by
      have hmul_pos : z i * ((2 - z i) * w) ≤ z i * (Λ + (1 - z i) * Δ) := by
        dsimp only [lam] at hball_i
        linarith only [hball_i]
      have hdiv : (2 - z i) * w ≤ Λ + (1 - z i) * Δ := by
        nlinarith only [hmul_pos, ha_pos]
      have h1ma_le : (1 - z i) * Δ ≤ Δ := by
        nlinarith only [hz.1 i, hΔ_ge_one]
      have h2ma_ge : (4 / 3 : ℝ) * w ≤ (2 - z i) * w := by
        nlinarith only [ha_le, hw_nn]
      linarith only [hdiv, h1ma_le, h2ma_ge, hlt_contra, hΛ_pos]
    have hcov_V₂ : V₂ ⊆ ({i} ∪ InSet) ∪ (Vpos.filter (fun j => nonAdj i j)) ∪
        (V₂.filter fun j => θ i j) := by
      intro j hj₂
      have hjPos : j ∈ Vpos := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₂).1).1
      by_cases hji : j = i
      · rw [hji]
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_singleton_self i)))
      · by_cases h1 : θ i j
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj₂, h1⟩)
        · by_cases h2 : θ j i
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjPos, h2⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hjPos, hiPos, hjPos, Ne.symm hji, h1, h2⟩))
    have hsum_cov : ∑ j ∈ V₂, lam j ≤ lam i + w + barLam i + outW i := by
      have hunion_le : ∀ s₁ s₂ : Finset V,
          ∑ j ∈ s₁ ∪ s₂, lam j ≤ (∑ j ∈ s₁, lam j) + ∑ j ∈ s₂, lam j := by
        intro s₁ s₂
        have hmod := Finset.sum_union_inter (f := lam) (s₁ := s₁) (s₂ := s₂)
        have hnn : 0 ≤ ∑ j ∈ s₁ ∩ s₂, lam j := Finset.sum_nonneg fun j _ => hlam_nn j
        linarith only [hmod, hnn]
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov_V₂ fun j _ _ => hlam_nn j
      have h2 := hunion_le (({i} ∪ InSet) ∪ Vpos.filter (fun j => nonAdj i j))
        (V₂.filter fun j => θ i j)
      have h3 := hunion_le ({i} ∪ InSet) (Vpos.filter (fun j => nonAdj i j))
      have h4 := hunion_le {i} InSet
      simp only [Finset.sum_singleton] at h4
      dsimp only [w, barLam, outW]
      linarith only [h1, h2, h3, h4]
    linarith only [hsum_cov, hV₂_wt, hw_lt, hi_bar, hlam_le_quarter i, hΛ_gt]
  -- Pick `v ∈ V₂` minimizing `outW` and derive `μ² / 2 < S ≤ μ² / 2`!
  obtain ⟨v, hv₂, hv_min⟩ := V₂.exists_min_image outW hV₂_ne
  let μ : ℝ := outW v
  let N : Finset V := V₂.filter fun j => θ v j
  have hμ_eq : ∑ u ∈ N, lam u = μ := rfl
  have hμ_gt : (6 / 100 : ℝ) * Λ < μ := houtW_gt v hv₂
  have hv_bar : barLam v ≤ (3 / 100 : ℝ) * Λ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
  have hvPos : v ∈ Vpos := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).1
  have hN_ne : N.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hμ_eq
    linarith only [hμ_eq, hμ_gt, hΛ_pos]
  have hinside_gt : ∀ u ∈ N, μ / 2 < ∑ y ∈ N.filter (fun y => θ u y), lam y := by
    intro u huN
    have hu₂ : u ∈ V₂ := (Finset.mem_filter.mp huN).1
    have hvu : θ v u := (Finset.mem_filter.mp huN).2
    have hOut_split : outW u =
        (∑ y ∈ N.filter (fun y => θ u y), lam y) +
        ∑ y ∈ (V₂.filter fun y => θ u y) \ N, lam y := by
      have hdisj : Disjoint (N.filter fun y => θ u y) ((V₂.filter fun y => θ u y) \ N) :=
        Finset.disjoint_left.mpr fun y h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mp h1).1
      have hunion : (N.filter fun y => θ u y) ∪ ((V₂.filter fun y => θ u y) \ N) =
          V₂.filter fun y => θ u y := by
        ext y
        simp only [N, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
        tauto
      dsimp only [outW]
      rw [← Finset.sum_union hdisj, hunion]
    have hOut_diff_sub : (V₂.filter fun y => θ u y) \ N ⊆ Vpos.filter (fun y => nonAdj v y) := by
      intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hyOut, hyNotN⟩
      rcases Finset.mem_filter.mp hyOut with ⟨hy₂, huy⟩
      have hyPos : y ∈ Vpos := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂).1).1
      have hvy_ne : v ≠ y := fun h => hθ_asym v u hvu (h ▸ huy)
      have hnot_vy : ¬ θ v y := fun hvy => hyNotN (Finset.mem_filter.mpr ⟨hy₂, hvy⟩)
      have hnot_yv : ¬ θ y v := hθ_no_tri v u y hvu huy
      exact Finset.mem_filter.mpr ⟨hyPos, hvPos, hyPos, hvy_ne, hnot_vy, hnot_yv⟩
    have hdiff_le : ∑ y ∈ (V₂.filter fun y => θ u y) \ N, lam y ≤ barLam v :=
      Finset.sum_le_sum_of_subset_of_nonneg hOut_diff_sub fun y _ _ => hlam_nn y
    have hmin_u : μ ≤ outW u := hv_min u hu₂
    linarith only [hOut_split, hdiff_le, hv_bar, hμ_gt, hmin_u]
  let edgeSum : ℝ := ∑ u ∈ N, ∑ y ∈ N, if θ u y then lam u * lam y else 0
  have hedge_gt : μ ^ 2 / 2 < edgeSum := by
    have hstrict : ∑ u ∈ N, lam u * (μ / 2) <
        ∑ u ∈ N, lam u * ∑ y ∈ N.filter (fun y => θ u y), lam y := by
      refine Finset.sum_lt_sum_of_nonempty hN_ne fun u huN => ?_
      have huPos : u ∈ Vpos :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp huN).1).1).1
      exact mul_lt_mul_of_pos_left (hinside_gt u huN) (Finset.mem_filter.mp huPos).2
    have hlhs : ∑ u ∈ N, lam u * (μ / 2) = μ ^ 2 / 2 := by
      rw [← Finset.sum_mul, hμ_eq]
      ring
    have hrhs : ∑ u ∈ N, lam u * ∑ y ∈ N.filter (fun y => θ u y), lam y = edgeSum := by
      dsimp only [edgeSum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
    linarith only [hstrict, hlhs, hrhs]
  have hedge_le : edgeSum ≤ μ ^ 2 / 2 := by
    have hswap : edgeSum = ∑ u ∈ N, ∑ y ∈ N, if θ y u then lam y * lam u else 0 := by
      dsimp only [edgeSum]
      exact Finset.sum_comm
    have h2 : 2 * edgeSum = ∑ u ∈ N, ∑ y ∈ N,
        ((if θ u y then lam u * lam y else 0) + (if θ y u then lam y * lam u else 0)) := by
      have : 2 * edgeSum = edgeSum + ∑ u ∈ N, ∑ y ∈ N, if θ y u then lam y * lam u else 0 := by
        linarith only [hswap]
      rw [this]
      dsimp only [edgeSum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => (Finset.sum_add_distrib).symm
    have hbound : 2 * edgeSum ≤ ∑ u ∈ N, ∑ y ∈ N, lam u * lam y := by
      rw [h2]
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun y _ => ?_
      by_cases h1 : θ u y
      · have h2' : ¬ θ y u := hθ_asym u y h1
        simp [h1, h2']
      · by_cases h2' : θ y u
        · simp [h1, h2', mul_comm]
        · simp [h1, h2']
          exact mul_nonneg (hlam_nn u) (hlam_nn y)
    have hprod : ∑ u ∈ N, ∑ y ∈ N, lam u * lam y = μ ^ 2 := by
      calc ∑ u ∈ N, ∑ y ∈ N, lam u * lam y
          = ∑ u ∈ N, lam u * ∑ y ∈ N, lam y :=
              Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ u ∈ N, lam u) * (∑ y ∈ N, lam y) := (Finset.sum_mul _ _ _).symm
        _ = μ ^ 2 := by rw [hμ_eq]; ring
    linarith only [hbound, hprod]
  linarith only [hedge_gt, hedge_le]

/-! ### General Uniform-Price Girth–Out-Degree Corollaries -/

omit [DecidableEq V] in
/-- **General Uniform-Price Parameterized Girth–Out-Degree Bound:**
If every simple directed cycle in a nonempty finite loopless digraph `D` has length at least
`q + 1` (`q ≥ 2`), `δ^+(D) ≥ r ≥ 1`, and `D` satisfies the `κ`-price-variance inequality
`κ * Λ_z ≤ |z| - r` for `[0, 1]`-valued feasible cycle prices `z`, then
`r ≤ (2 / (q + 1) - 2 * κ * (q - 1) / (q + 1)^2) * |V|`. -/
theorem girth_outDeg_of_kappa_price_inequality [Nonempty V] (D : Digraph V) (r q : ℕ)
    (hq : 2 ≤ q) (κ : ℝ)
    (hgirth : ∀ c : List V, IsDirectedCycle D c → q + 1 ≤ c.length)
    (hkappa : ∀ z : V → ℝ, IsFeasibleCyclePrice D z → (∀ v : V, z v ≤ 1) →
      κ * (∑ i : V, z i * (1 - z i)) ≤ (∑ i : V, z i) - (r : ℝ)) :
    (r : ℝ) ≤ (2 / ((q : ℝ) + 1) - 2 * κ * ((q : ℝ) - 1) / ((q : ℝ) + 1) ^ 2) *
      (Fintype.card V : ℝ) := by
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  let z : V → ℝ := fun _ => (2 : ℝ) / ((q : ℝ) + 1)
  have hz_le : ∀ v : V, z v ≤ 1 := by
    intro _
    dsimp only [z]
    rw [div_le_one hq1_pos]
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hz_feas : IsFeasibleCyclePrice D z := by
    refine ⟨fun _ => by positivity, fun c hc => ?_⟩
    have hlen : ((q : ℝ) + 1) ≤ (c.length : ℝ) := by exact_mod_cast hgirth c hc
    have hsum : (c.map z).sum = (c.length : ℝ) * ((2 : ℝ) / ((q : ℝ) + 1)) := by simp [z]
    rw [hsum, mul_div_assoc', le_div_iff₀ hq1_pos]
    linarith
  have hk := hkappa z hz_feas hz_le
  have hsum_z : ∑ i : V, z i = (2 / ((q : ℝ) + 1)) * (Fintype.card V : ℝ) := by
    simp only [z, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsum_lam : ∑ i : V, z i * (1 - z i) =
      (2 * ((q : ℝ) - 1) / ((q : ℝ) + 1) ^ 2) * (Fintype.card V : ℝ) := by
    have hpt : (2 : ℝ) / ((q : ℝ) + 1) * (1 - 2 / ((q : ℝ) + 1)) =
        2 * ((q : ℝ) - 1) / ((q : ℝ) + 1) ^ 2 := by
      field_simp [ne_of_gt hq1_pos]
      ring
    simp only [z, hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum_z, hsum_lam] at hk
  have hrhs : (2 / ((q : ℝ) + 1)) * (Fintype.card V : ℝ) -
      κ * ((2 * ((q : ℝ) - 1) / ((q : ℝ) + 1) ^ 2) * (Fintype.card V : ℝ)) =
      (2 / ((q : ℝ) + 1) - 2 * κ * ((q : ℝ) - 1) / ((q : ℝ) + 1) ^ 2) * (Fintype.card V : ℝ) := by
    ring
  linarith

omit [DecidableEq V] in
/-- **Unconditional Uniform-Price Girth–Out-Degree Bound (Corollary of Ai–Yi Lemma 4.1):**
If every simple directed cycle in a nonempty finite loopless digraph `D` has length at least
`q + 1` (`q ≥ 2`) and `δ^+(D) ≥ r ≥ 1`, then
`r ≤ (2 / (q + 1) - (q - 1) / (1000 * (q + 1)^2)) * |V|`. -/
theorem girth_outDeg_ai_yi_quantitative_bound [Nonempty V] (D : Digraph V) (r q : ℕ)
    (hr : 1 ≤ r) (hq : 2 ≤ q)
    (hdeg : ∀ v : V, r ≤ outDeg D v)
    (hgirth : ∀ c : List V, IsDirectedCycle D c → q + 1 ≤ c.length) :
    (r : ℝ) ≤ (2 / ((q : ℝ) + 1) - ((q : ℝ) - 1) / (1000 * ((q : ℝ) + 1) ^ 2)) *
      (Fintype.card V : ℝ) := by
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have h := girth_outDeg_of_kappa_price_inequality D r q hq (1 / 2000 : ℝ) hgirth
    (fun _ hz hz_le => ai_yi_quantitative_price_inequality D r hr hdeg hz hz_le)
  have hsimp : 2 / ((q : ℝ) + 1) - 2 * (1 / 2000 : ℝ) * ((q : ℝ) - 1) / ((q : ℝ) + 1) ^ 2 =
      2 / ((q : ℝ) + 1) - ((q : ℝ) - 1) / (1000 * ((q : ℝ) + 1) ^ 2) := by
    field_simp [ne_of_gt hq1_pos]
    ring
  rwa [hsimp] at h

omit [DecidableEq V] in
/-- **Sharp `κ = 1/2` Conditional Girth–Out-Degree Bound:**
If a nonempty finite loopless digraph `D` with girth `≥ q + 1` (`q ≥ 2`) satisfies the
`κ = 1/2` price-variance inequality `(1/2) * Λ_z ≤ |z| - r`, then
`r ≤ ((q + 3) / (q + 1)^2) * |V|`. -/
theorem girth_outDeg_of_kappa_half_price_inequality [Nonempty V] (D : Digraph V) (r q : ℕ)
    (hq : 2 ≤ q)
    (hgirth : ∀ c : List V, IsDirectedCycle D c → q + 1 ≤ c.length)
    (hkappa : ∀ z : V → ℝ, IsFeasibleCyclePrice D z → (∀ v : V, z v ≤ 1) →
      (1 / 2 : ℝ) * (∑ i : V, z i * (1 - z i)) ≤ (∑ i : V, z i) - (r : ℝ)) :
    (r : ℝ) ≤ (((q : ℝ) + 3) / ((q : ℝ) + 1) ^ 2) * (Fintype.card V : ℝ) := by
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have h := girth_outDeg_of_kappa_price_inequality D r q hq (1 / 2 : ℝ) hgirth hkappa
  have hsimp : 2 / ((q : ℝ) + 1) - 2 * (1 / 2 : ℝ) * ((q : ℝ) - 1) / ((q : ℝ) + 1) ^ 2 =
      ((q : ℝ) + 3) / ((q : ℝ) + 1) ^ 2 := by
    field_simp [ne_of_gt hq1_pos]
    ring
  rwa [hsimp] at h

/-! ### Section 6B: Weighted `C⃗₃`-Free Oriented Non-Edge Peeling & `20×` Sharp Ai–Yi (`κ = 1/100`) -/

omit [Fintype V] in
/-- **Weighted `C⃗₃`-Free Oriented Non-Edge Peeling Inequality (via Weighted Second-Neighborhood Expansion):**
On any finite vertex set `S` equipped with an irreflexive, asymmetric, `C⃗₃`-free relation `θ`,
vertex weights `0 ≤ w v ≤ M`, and constants `a > 0`, `b ≥ 0`, `U ≥ 0`, `2 * a - b > 0`:
if every `v ∈ S` satisfies `a * inW_S(v) + b * nonW_S(v) ≤ U`, then letting `W = ∑ v ∈ S, w v`
and `B = U / a`:
`(max 0 (W - B))^2 - M * (max 0 (W - B) + M) ≤ ((2 * a - b) / a) * nonPair(S)`. -/
theorem weighted_c3Free_nonEdge_peeling_bound
    (S : Finset V) (θ : V → V → Prop)
    (hirr : ∀ u ∈ S, ¬ θ u u)
    (hasym : ∀ u ∈ S, ∀ v ∈ S, θ u v → ¬ θ v u)
    (hnotri : ∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ S, θ u v → θ v x → ¬ θ x u)
    (w : V → ℝ) (M : ℝ)
    (hw_nn : ∀ v ∈ S, 0 ≤ w v) (hw_le : ∀ v ∈ S, w v ≤ M)
    (a b U : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hU : 0 ≤ U) (h2ab : 0 < 2 * a - b)
    (hin_non : ∀ v ∈ S,
      a * (∑ u ∈ S.filter (fun u => θ u v), w u) +
      b * (∑ u ∈ S.filter (fun u => u ≠ v ∧ ¬ θ u v ∧ ¬ θ v u), w u) ≤ U) :
    let W := ∑ v ∈ S, w v
    let B := U / a
    let nonPair := ∑ u ∈ S, ∑ v ∈ S.filter (fun v => v ≠ u ∧ ¬ θ u v ∧ ¬ θ v u), w u * w v
    (max 0 (W - B)) ^ 2 - M * (max 0 (W - B) + M) ≤ ((2 * a - b) / a) * nonPair := by
  classical
  intro W B nonPair
  have hB_nn : 0 ≤ B := div_nonneg hU (le_of_lt ha)
  have hcoef_pos : 0 < (2 * a - b) / a := div_pos h2ab ha
  suffices hmain : ∀ n : ℕ, ∀ T : Finset V, T.card = n → T ⊆ S →
      (max 0 ((∑ v ∈ T, w v) - B)) ^ 2 - M * (max 0 ((∑ v ∈ T, w v) - B) + M) ≤
        ((2 * a - b) / a) *
          (∑ u ∈ T, ∑ v ∈ T.filter (fun v => v ≠ u ∧ ¬ θ u v ∧ ¬ θ v u), w u * w v) by
    exact hmain S.card S rfl Finset.Subset.rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hTcard hTS
    let WT : ℝ := ∑ v ∈ T, w v
    let nonPairT : ℝ := ∑ u ∈ T, ∑ v ∈ T.filter (fun v => v ≠ u ∧ ¬ θ u v ∧ ¬ θ v u), w u * w v
    have hnonPairT_nn : 0 ≤ nonPairT :=
      Finset.sum_nonneg fun u hu => Finset.sum_nonneg fun v hv =>
        mul_nonneg (hw_nn u (hTS hu)) (hw_nn v (hTS (Finset.mem_filter.mp hv).1))
    by_cases hleB : WT ≤ B
    · have hmax0 : max 0 (WT - B) = 0 := max_eq_left (by linarith)
      dsimp only [WT, nonPairT] at hmax0 hnonPairT_nn ⊢
      rw [hmax0]
      nlinarith [sq_nonneg M, mul_nonneg (le_of_lt hcoef_pos) hnonPairT_nn]
    · push Not at hleB
      have hWT_pos : 0 < WT := lt_of_le_of_lt hB_nn hleB
      have hTne : T.Nonempty := by
        by_contra hemp
        dsimp only [WT] at hWT_pos
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hWT_pos
        simp at hWT_pos
      have : Nonempty ↥T := ⟨⟨hTne.choose, hTne.choose_spec⟩⟩
      let G : Digraph ↥T :=
        { adj := fun x y => θ x.1 y.1
          loopless := fun x => hirr x.1 (hTS x.2) }
      have hG_ori : DATG.Core.GaloisResidual.IsOriented G := fun x y hxy =>
        hasym x.1 (hTS x.2) y.1 (hTS y.2) hxy
      obtain ⟨v, hv_sec⟩ := DATG.Core.GaloisResidual.exists_real_weighted_secondOutN_ge_outN
        hG_ori (w := fun x : ↥T => w x.1) (fun x => hw_nn x.1 (hTS x.2))
      let OutT : Finset V := T.filter fun u => θ v.1 u
      let InT : Finset V := T.filter fun u => θ u v.1
      let NonT : Finset V := T.filter fun u => u ≠ v.1 ∧ ¬ θ u v.1 ∧ ¬ θ v.1 u
      have hout_eq : ∑ y ∈ G.outN {v}, w y.1 = ∑ u ∈ OutT, w u := by
        refine Finset.sum_bij (fun (y : ↥T) _ => y.1) ?_ ?_ ?_ ?_
        · intro y hy
          have hvy : θ v.1 y.1 := by
            rcases (G.mem_outN (X := {v}) (u := y)).1 hy with ⟨z, hz, hzy⟩
            rw [Finset.mem_singleton.mp hz] at hzy
            exact hzy
          exact Finset.mem_filter.mpr ⟨y.2, hvy⟩
        · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huT, hvu⟩
          refine ⟨⟨u, huT⟩, ?_, rfl⟩
          exact (G.mem_outN (X := {v}) (u := ⟨u, huT⟩)).2 ⟨v, Finset.mem_singleton_self v, hvu⟩
        · intro _ _; rfl
      have hsec_le : ∑ y ∈ DATG.Core.GaloisResidual.secondOutN G v, w y.1 ≤ ∑ u ∈ NonT, w u := by
        let S2 : Finset V := (DATG.Core.GaloisResidual.secondOutN G v).image Subtype.val
        have hsum_eq : ∑ y ∈ DATG.Core.GaloisResidual.secondOutN G v, w y.1 = ∑ u ∈ S2, w u := by
          rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        rw [hsum_eq]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u hu _ => hw_nn u (hTS (Finset.mem_filter.mp hu).1)
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
        unfold DATG.Core.GaloisResidual.secondOutN at hy
        rcases (Finset.mem_filter.mp hy).2 with ⟨hne', hnot_vy, z, hvz, hzy⟩
        have hne : y.1 ≠ v.1 := fun heq => hne' (Subtype.ext heq)
        have hnot_yv : ¬ θ y.1 v.1 :=
          hnotri v.1 (hTS v.2) z.1 (hTS z.2) y.1 (hTS y.2) hvz hzy
        exact Finset.mem_filter.mpr ⟨y.2, hne, hnot_yv, hnot_vy⟩
      have hout_le_non : ∑ u ∈ OutT, w u ≤ ∑ u ∈ NonT, w u := by
        linarith only [hv_sec, hout_eq, hsec_le]
      -- Partition `T' = T.erase v.1` into disjoint `InT ∪ OutT ∪ NonT`.
      let T' : Finset V := T.erase v.1
      have hdisj_IO : Disjoint InT OutT := Finset.disjoint_left.mpr fun u h1 h2 =>
        hasym u (hTS (Finset.mem_filter.mp h1).1) v.1 (hTS v.2)
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hdisj_ION : Disjoint (InT ∪ OutT) NonT := Finset.disjoint_left.mpr fun u h1 h2 => by
        have h2' := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with hI | hO
        · exact h2'.2.1 (Finset.mem_filter.mp hI).2
        · exact h2'.2.2 (Finset.mem_filter.mp hO).2
      have hunion_T' : (InT ∪ OutT) ∪ NonT = T' := by
        ext u
        simp only [InT, OutT, NonT, T', Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ((⟨huT, huv⟩ | ⟨huT, hvu⟩) | ⟨huT, hne, _, _⟩)
          · exact ⟨fun h => hirr v.1 (hTS v.2) (h ▸ huv), huT⟩
          · exact ⟨fun h => hirr v.1 (hTS v.2) (h ▸ hvu), huT⟩
          · exact ⟨hne, huT⟩
        · rintro ⟨hne, huT⟩
          by_cases h1 : θ u v.1
          · exact Or.inl (Or.inl ⟨huT, h1⟩)
          · by_cases h2 : θ v.1 u
            · exact Or.inl (Or.inr ⟨huT, h2⟩)
            · exact Or.inr ⟨huT, hne, h1, h2⟩
      have hWT'_split : ∑ u ∈ T', w u =
          (∑ u ∈ InT, w u) + (∑ u ∈ OutT, w u) + ∑ u ∈ NonT, w u := by
        rw [← hunion_T', Finset.sum_union hdisj_ION, Finset.sum_union hdisj_IO]
      have hWT_eq : WT = (∑ u ∈ T', w u) + w v.1 := by
        dsimp only [WT, T']
        rw [add_comm]
        exact (Finset.add_sum_erase T w v.2).symm
      have hin_non_T : a * (∑ u ∈ InT, w u) + b * (∑ u ∈ NonT, w u) ≤ U := by
        have hIsub : InT ⊆ S.filter (fun u => θ u v.1) :=
          Finset.filter_subset_filter _ hTS
        have hNsub : NonT ⊆ S.filter (fun u => u ≠ v.1 ∧ ¬ θ u v.1 ∧ ¬ θ v.1 u) :=
          Finset.filter_subset_filter _ hTS
        have hI_le : ∑ u ∈ InT, w u ≤ ∑ u ∈ S.filter (fun u => θ u v.1), w u :=
          Finset.sum_le_sum_of_subset_of_nonneg hIsub fun u hu _ =>
            hw_nn u (Finset.mem_filter.mp hu).1
        have hN_le : ∑ u ∈ NonT, w u ≤
            ∑ u ∈ S.filter (fun u => u ≠ v.1 ∧ ¬ θ u v.1 ∧ ¬ θ v.1 u), w u :=
          Finset.sum_le_sum_of_subset_of_nonneg hNsub fun u hu _ =>
            hw_nn u (Finset.mem_filter.mp hu).1
        have hS := hin_non v.1 (hTS v.2)
        nlinarith only [hI_le, hN_le, hS, ha, hb]
      -- Exact decomposition `nonPairT = nonPairT' + 2 * w v.1 * (∑ u ∈ NonT, w u)`.
      let nonPairT' : ℝ :=
        ∑ u ∈ T', ∑ x ∈ T'.filter (fun x => x ≠ u ∧ ¬ θ u x ∧ ¬ θ x u), w u * w x
      have hnonPair_eq : nonPairT = nonPairT' + 2 * w v.1 * ∑ u ∈ NonT, w u := by
        dsimp only [nonPairT, nonPairT']
        rw [← Finset.add_sum_erase T _ v.2]
        have hhead : ∑ x ∈ T.filter (fun x => x ≠ v.1 ∧ ¬ θ v.1 x ∧ ¬ θ x v.1), w v.1 * w x =
            w v.1 * ∑ u ∈ NonT, w u := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext u; simp only [NonT, Finset.mem_filter]; tauto
        have htail : ∀ u ∈ T',
            (∑ x ∈ T.filter (fun x => x ≠ u ∧ ¬ θ u x ∧ ¬ θ x u), w u * w x) =
              (∑ x ∈ T'.filter (fun x => x ≠ u ∧ ¬ θ u x ∧ ¬ θ x u), w u * w x) +
              (if u ∈ NonT then w v.1 * w u else 0) := by
          intro u hu
          have huv : u ≠ v.1 := Finset.ne_of_mem_erase hu
          have huT : u ∈ T := Finset.mem_of_mem_erase hu
          by_cases hmem : u ∈ NonT
          · have hcond : v.1 ≠ u ∧ ¬ θ u v.1 ∧ ¬ θ v.1 u := by
              have := (Finset.mem_filter.mp hmem).2
              exact ⟨huv.symm, this.2.1, this.2.2⟩
            have hv_in : v.1 ∈ T.filter (fun x => x ≠ u ∧ ¬ θ u x ∧ ¬ θ x u) :=
              Finset.mem_filter.mpr ⟨v.2, hcond⟩
            rw [← Finset.add_sum_erase _ _ hv_in, ite_eq_left hmem, add_comm, mul_comm (w u) (w v.1)]
            congr 1
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext x
            simp only [T', Finset.mem_erase, Finset.mem_filter]
            tauto
          · rw [ite_eq_right hmem, add_zero]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext x
            simp only [T', Finset.mem_erase, Finset.mem_filter]
            constructor
            · rintro ⟨hxT, hxu, h1, h2⟩
              refine ⟨⟨?_, hxT⟩, hxu, h1, h2⟩
              intro hxv
              subst hxv
              exact hmem (Finset.mem_filter.mpr ⟨huT, huv, h1, h2⟩)
            · rintro ⟨⟨_, hxT⟩, hxu, h1, h2⟩
              exact ⟨hxT, hxu, h1, h2⟩
        rw [hhead, Finset.sum_congr rfl htail, Finset.sum_add_distrib]
        have hNon_sub : NonT ⊆ T' := by
          intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huT, hne, _, _⟩
          exact Finset.mem_erase.mpr ⟨hne, huT⟩
        have hsum_if : ∑ u ∈ T', (if u ∈ NonT then w v.1 * w u else 0) =
            w v.1 * ∑ u ∈ NonT, w u := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hNon_sub, Finset.mul_sum]
        rw [hsum_if]
        ring
      have hwv_nn : 0 ≤ w v.1 := hw_nn v.1 (hTS v.2)
      have hwv_le : w v.1 ≤ M := hw_le v.1 (hTS v.2)
      by_cases hT'le : ∑ u ∈ T', w u ≤ B
      · have hd_pos : 0 < WT - B := sub_pos.mpr hleB
        have hd_le : WT - B ≤ M := by linarith only [hWT_eq, hT'le, hwv_le]
        have hmax_eq : max 0 (WT - B) = WT - B := max_eq_right (le_of_lt hd_pos)
        dsimp only [WT, nonPairT] at hmax_eq hd_pos hd_le hnonPairT_nn ⊢
        rw [hmax_eq]
        nlinarith only [hd_pos, hd_le, hcoef_pos, hnonPairT_nn]
      · push Not at hT'le
        have hcard_lt : T'.card < n := by
          rw [← hTcard]
          exact Finset.card_erase_lt_of_mem v.2
        have hT'sub : T' ⊆ S := (Finset.erase_subset v.1 T).trans hTS
        have hih := ih T'.card hcard_lt T' rfl hT'sub
        have hmax' : max 0 ((∑ u ∈ T', w u) - B) = (∑ u ∈ T', w u) - B :=
          max_eq_right (by linarith)
        have hmax : max 0 (WT - B) = WT - B := max_eq_right (by linarith)
        rw [hmax'] at hih
        have hstep_non : (∑ u ∈ T', w u) - B ≤ ((2 * a - b) / a) * ∑ u ∈ NonT, w u := by
          have haB : a * B = U := mul_div_cancel₀ U (ne_of_gt ha)
          have hmul : a * ((∑ u ∈ T', w u) - B) ≤ (2 * a - b) * ∑ u ∈ NonT, w u := by
            nlinarith only [hWT'_split, hout_le_non, hin_non_T, haB, ha]
          rw [div_mul_eq_mul_div, le_div_iff₀ ha]
          linarith only [hmul]
        have hstep_mul : 2 * w v.1 * ((∑ u ∈ T', w u) - B) ≤
            ((2 * a - b) / a) * (2 * w v.1 * ∑ u ∈ NonT, w u) := by
          have h1 := mul_le_mul_of_nonneg_left hstep_non (by linarith only [hwv_nn])
          linarith only [h1]
        have hdist : ((2 * a - b) / a) * (nonPairT' + 2 * w v.1 * ∑ u ∈ NonT, w u) =
            ((2 * a - b) / a) * nonPairT' + ((2 * a - b) / a) * (2 * w v.1 * ∑ u ∈ NonT, w u) := by
          ring
        have hih' : (∑ u ∈ T', w u - B) ^ 2 - M * (∑ u ∈ T', w u - B + M) ≤
            ((2 * a - b) / a) * nonPairT' := hih
        dsimp only [WT, nonPairT] at hmax hWT_eq hnonPair_eq ⊢
        rw [hmax, hnonPair_eq, hdist, hWT_eq]
        nlinarith only [hih', hstep_mul, hwv_nn, hwv_le]

omit [DecidableEq V] in
/-- **20× Sharpened Unrestricted Ai–Yi Quantitative Price-Variance Inequality (`κ = 1/100`):**
Let `D` be a nonempty finite loopless digraph with minimum out-degree `δ^+(D) ≥ r ≥ 1`, and let
`z : V → ℝ` be an arbitrary `[0, 1]`-valued feasible cycle price vector (`z(C) ≥ 2` on every
directed cycle). Eliminating Markov's cutoff via weighted `C⃗₃`-free oriented second-neighborhood
peeling (`weighted_c3Free_nonEdge_peeling_bound`) yields
`(1 / 100) * ∑ i, z i * (1 - z i) ≤ (∑ i, z i) - r`. -/
theorem ai_yi_quantitative_price_inequality_sharp [Nonempty V] (D : Digraph V) (r : ℕ) (hr : 1 ≤ r)
    (hdeg : ∀ v : V, r ≤ outDeg D v) {z : V → ℝ}
    (hz : IsFeasibleCyclePrice D z) (hz_le : ∀ v : V, z v ≤ 1) :
    (1 / 100 : ℝ) * (∑ i : V, z i * (1 - z i)) ≤ (∑ i : V, z i) - (r : ℝ) := by
  let lam : V → ℝ := fun i => z i * (1 - z i)
  let Λ : ℝ := ∑ i : V, lam i
  let Δ : ℝ := (∑ i : V, z i) - (r : ℝ)
  have hlam_nn : ∀ i : V, 0 ≤ lam i := fun i =>
    mul_nonneg (hz.1 i) (sub_nonneg.mpr (hz_le i))
  have hlam_le_quarter : ∀ i : V, lam i ≤ 1 / 4 := fun i => by
    dsimp only [lam]; nlinarith [sq_nonneg (z i - 1 / 2)]
  by_contra hlt_contra
  push Not at hlt_contra
  have hΔ_ge_one : (1 : ℝ) ≤ Δ := by
    have h31 := ai_yi_cycle_price_ge_delta_add_one D r hr hdeg hz
    dsimp only [Δ]; linarith
  have hΛ_gt : (100 : ℝ) < Λ := by linarith only [hΔ_ge_one, hlt_contra]
  have hΛ_pos : (0 : ℝ) < Λ := by linarith only [hΛ_gt]
  have hΔ_le_Λ : Δ ≤ Λ := by linarith only [hlt_contra, hΛ_pos]
  let x : V → V → ℝ := fun i j => min 1 (zDist D z i j)
  have hx_le_one : ∀ i j : V, x i j ≤ 1 := fun i j => min_le_left 1 (zDist D z i j)
  have hx_ge_z : ∀ i j : V, i ≠ j → z i ≤ x i j := fun i j hij =>
    le_min (hz_le i) (zDist_ge_z D hz.1 hz_le hij)
  have hx_one_or : ∀ i j : V, i ≠ j → x i j = 1 ∨ x j i = 1 := by
    intro i j hij
    have hp := zDist_pair D hz hij
    by_cases h1 : 1 ≤ zDist D z i j
    · exact Or.inl (min_eq_left h1)
    · exact Or.inr (min_eq_left (by linarith))
  let c : V → V → ℝ := fun i j =>
    z i * z j * (x i j - z i) - z i * (1 - z j) * min (z j) (1 - x i j)
  let s : V → V → ℝ := fun i j => c i j + c j i
  have hstep1 : ∀ i : V, ∑ j ∈ Finset.univ.erase i, c i j ≤ lam i * Δ :=
    fun i => ai_yi_step1_ball_integral D r hdeg hz hz_le i
  have hs_symm : ∀ i j : V, s i j = s j i := fun i j => add_comm (c i j) (c j i)
  have hsum_s : ∑ i : V, ∑ j ∈ Finset.univ.erase i, s i j ≤ 2 * Λ * Δ := by
    have hsum_c : ∑ i : V, ∑ j ∈ Finset.univ.erase i, c i j ≤ Λ * Δ := by
      calc ∑ i : V, ∑ j ∈ Finset.univ.erase i, c i j
          ≤ ∑ i : V, lam i * Δ := Finset.sum_le_sum fun i _ => hstep1 i
        _ = Λ * Δ := by rw [← Finset.sum_mul]
    have hswap : ∑ i : V, ∑ j ∈ Finset.univ.erase i, c j i =
        ∑ i : V, ∑ j ∈ Finset.univ.erase i, c i j := by
      have h1 : ∀ f : V → V → ℝ, ∑ i : V, ∑ j ∈ Finset.univ.erase i, f i j =
          ∑ i : V, ∑ j : V, if j ≠ i then f i j else 0 := by
        intro f
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]; congr 1; ext j; simp
      rw [h1 (fun i j => c j i), h1 c, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j <;> simp [hij, ne_comm]
    have hdouble : ∑ i : V, ∑ j ∈ Finset.univ.erase i, s i j =
        2 * ∑ i : V, ∑ j ∈ Finset.univ.erase i, c i j := by
      have : ∑ i : V, ∑ j ∈ Finset.univ.erase i, s i j =
          (∑ i : V, ∑ j ∈ Finset.univ.erase i, c i j) +
          ∑ i : V, ∑ j ∈ Finset.univ.erase i, c j i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
      rw [this, hswap]; ring
    linarith only [hsum_c, hdouble]
  have hs_eq_of_xji : ∀ i j : V, x j i = 1 →
      s i j = z i * z j * (x i j - z i) + z i * (1 - z j) * max 0 (x i j + z j - 1) := by
    intro i j hxji
    have hcji : c j i = z i * z j * (1 - z j) := by
      dsimp only [c]; rw [hxji, sub_self, min_eq_right (hz.1 i)]; ring
    have hmax_eq : z j - min (z j) (1 - x i j) = max 0 (x i j + z j - 1) := by
      by_cases h : z j ≤ 1 - x i j
      · rw [min_eq_left h, sub_self, max_eq_left (by linarith)]
      · push Not at h; rw [min_eq_right (le_of_lt h), max_eq_right (by linarith)]; ring
    dsimp only [s]; rw [hcji]; dsimp only [c]
    linear_combination (z i * (1 - z j)) * hmax_eq
  have hs_nn : ∀ i j : V, i ≠ j → 0 ≤ s i j := by
    intro i j hij
    have haux : ∀ u v : V, u ≠ v → x v u = 1 → 0 ≤ s u v := by
      intro u v huv hxvu
      rw [hs_eq_of_xji u v hxvu]
      have h1 : 0 ≤ z u * z v * (x u v - z u) :=
        mul_nonneg (mul_nonneg (hz.1 u) (hz.1 v)) (by linarith [hx_ge_z u v huv])
      have h2 : 0 ≤ z u * (1 - z v) * max 0 (x u v + z v - 1) :=
        mul_nonneg (mul_nonneg (hz.1 u) (by linarith [hz_le v])) (le_max_left 0 _)
      linarith
    rcases hx_one_or i j hij with h1 | h2
    · rw [hs_symm]; exact haux j i hij.symm h1
    · exact haux i j hij h2
  have hs_both_one : ∀ i j : V, x i j = 1 → x j i = 1 → 2 * lam i * lam j ≤ s i j := by
    intro i j h1 h2
    have hcij : c i j = lam i * z j := by
      dsimp only [c, lam]; rw [h1, sub_self, min_eq_right (hz.1 j)]; ring
    have hcji : c j i = lam j * z i := by
      dsimp only [c, lam]; rw [h2, sub_self, min_eq_right (hz.1 i)]; ring
    have hle1 : lam j ≤ z j := by dsimp only [lam]; nlinarith only [hz.1 j, hz_le j]
    have hle2 : lam i ≤ z i := by dsimp only [lam]; nlinarith only [hz.1 i, hz_le i]
    dsimp only [s]; rw [hcij, hcji]
    nlinarith only [hle1, hle2, hlam_nn i, hlam_nn j]
  -- Partition `Vpos = {i | 0 < lam i}` into `V₂ = {z ≤ 3/5}` and `Vhi = {3/5 < z}`.
  let Vpos : Finset V := Finset.univ.filter fun i => 0 < lam i
  let V₂ : Finset V := Vpos.filter fun i => z i ≤ 3 / 5
  let Vhi : Finset V := Vpos.filter fun i => 3 / 5 < z i
  have hsum_Vpos : ∑ i ∈ Vpos, lam i = Λ := by
    dsimp only [Λ]
    refine Finset.sum_subset (Finset.subset_univ Vpos) fun i _ hi => ?_
    have hnot : ¬ (0 < lam i) := fun hpos => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    exact le_antisymm (not_lt.mp hnot) (hlam_nn i)
  have hdisj_V₂_Vhi : Disjoint V₂ Vhi := Finset.disjoint_left.mpr fun i h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hunion_V₂_Vhi : V₂ ∪ Vhi = Vpos := by
    ext i
    simp only [V₂, Vhi, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_or_gt (z i) (3 / 5) with hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hgt⟩
  have hW_split : (∑ i ∈ V₂, lam i) + (∑ i ∈ Vhi, lam i) = Λ := by
    rw [← Finset.sum_union hdisj_V₂_Vhi, hunion_V₂_Vhi, hsum_Vpos]
  -- Auxiliary `C⃗₃`-free oriented relation `θ`: `x i j < 1 ∧ x i j + (z j - z i) / 2 < 2 / 3`.
  let θ : V → V → Prop := fun i j =>
    i ∈ Vpos ∧ j ∈ Vpos ∧ i ≠ j ∧ x i j < 1 ∧ x i j + (z j - z i) / 2 < 2 / 3
  have hθ_irr : ∀ i ∈ V₂, ¬ θ i i := fun _ _ h => h.2.2.1 rfl
  have hθ_asym : ∀ i ∈ V₂, ∀ j ∈ V₂, θ i j → ¬ θ j i := fun i _ j _ h1 h2 => by
    rcases hx_one_or i j h1.2.2.1 with hx1 | hx2
    · linarith only [hx1, h1.2.2.2.1]
    · linarith only [hx2, h2.2.2.2.1]
  have hθ_notri : ∀ i ∈ V₂, ∀ j ∈ V₂, ∀ k ∈ V₂, θ i j → θ j k → ¬ θ k i := by
    intro i _ j _ k _ h1 h2 h3
    have hd : ∀ u v : V, x u v < 1 → zDist D z u v = x u v := fun u v hxlt => by
      by_cases hge : 1 ≤ zDist D z u v
      · have : x u v = 1 := min_eq_left hge; linarith only [this, hxlt]
      · exact (min_eq_right (le_of_lt (not_le.mp hge))).symm
    have htri := zDist_triangle D hz h1.2.2.1 h2.2.2.1 h3.2.2.1
      (by rw [hd i j h1.2.2.2.1]; linarith only [h1.2.2.2.1])
      (by rw [hd j k h2.2.2.2.1]; linarith only [h2.2.2.2.1])
      (by rw [hd k i h3.2.2.2.1]; linarith only [h3.2.2.2.1])
    rw [hd i j h1.2.2.2.1, hd j k h2.2.2.2.1, hd k i h3.2.2.2.1] at htri
    linarith only [htri, h1.2.2.2.2, h2.2.2.2.2, h3.2.2.2.2]
  -- (I1) On `V₂ × V₂` non-edges: `(2 / 3) * lam i * lam j ≤ s i j`.
  have hI1 : ∀ i ∈ V₂, ∀ j ∈ V₂, i ≠ j → ¬ θ i j → ¬ θ j i →
      (2 / 3 : ℝ) * lam i * lam j ≤ s i j := by
    have haux : ∀ u ∈ V₂, ∀ v ∈ V₂, u ≠ v → x v u = 1 →
        (2 / 3 : ℝ) ≤ x u v + (z v - z u) / 2 → (2 / 3 : ℝ) * lam u * lam v ≤ s u v := by
      intro u hu v hv huv hxvu hxshift
      have ha0 : 0 ≤ z u := hz.1 u
      have ha35 : z u ≤ 3 / 5 := (Finset.mem_filter.mp hu).2
      have hb0 : 0 ≤ z v := hz.1 v
      have hb35 : z v ≤ 3 / 5 := (Finset.mem_filter.mp hv).2
      let x0 : ℝ := 2 / 3 + (z u - z v) / 2
      have hx_ge_x0 : x0 ≤ x u v := by dsimp only [x0]; linarith only [hxshift]
      rw [hs_eq_of_xji u v hxvu]
      have hs_mono : z u * z v * (x0 - z u) + z u * (1 - z v) * max 0 (x0 + z v - 1) ≤
          z u * z v * (x u v - z u) + z u * (1 - z v) * max 0 (x u v + z v - 1) := by
        have h1 : z u * z v * (x0 - z u) ≤ z u * z v * (x u v - z u) :=
          mul_le_mul_of_nonneg_left (by linarith only [hx_ge_x0]) (mul_nonneg ha0 hb0)
        have h2 : z u * (1 - z v) * max 0 (x0 + z v - 1) ≤
            z u * (1 - z v) * max 0 (x u v + z v - 1) :=
          mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith only [hx_ge_x0]))
            (mul_nonneg ha0 (by linarith only [hb35]))
        linarith only [h1, h2]
      suffices hbase : (2 / 3 : ℝ) * lam u * lam v ≤
          z u * z v * (x0 - z u) + z u * (1 - z v) * max 0 (x0 + z v - 1) by
        linarith only [hs_mono, hbase]
      by_cases hab : z u + z v ≤ 2 / 3
      · have hmax_nn : 0 ≤ z u * (1 - z v) * max 0 (x0 + z v - 1) :=
          mul_nonneg (mul_nonneg ha0 (by linarith only [hb35])) (le_max_left 0 _)
        have hdiff : (z u * z v * (x0 - z u) - (2 / 3 : ℝ) * lam u * lam v) =
            (1 / 6 : ℝ) * z u * z v * (z u + z v - 4 * z u * z v) := by
          dsimp only [x0, lam]; ring
        have h4ab : 4 * z u * z v ≤ (z u + z v) ^ 2 := by nlinarith [sq_nonneg (z u - z v)]
        have hpos_f : 0 ≤ z u + z v - 4 * z u * z v := by nlinarith only [h4ab, hab, ha0, hb0]
        nlinarith only [hmax_nn, hdiff, hpos_f, mul_nonneg ha0 hb0]
      · push Not at hab
        have hmax_eq : max 0 (x0 + z v - 1) = x0 + z v - 1 :=
          max_eq_right (by dsimp only [x0]; linarith only [hab])
        rw [hmax_eq]
        have hP1 : (z u * z v * (x0 - z u) + z u * (1 - z v) * (x0 + z v - 1) -
            (2 / 3 : ℝ) * lam u * lam v) =
            (1 / 6 : ℝ) * z u * ((3 - 2 * z v - 4 * z v ^ 2) * z u +
              (-2 * z v ^ 2 + 5 * z v - 2)) := by
          dsimp only [x0, lam]; ring
        have hcoef : (0 : ℝ) ≤ 3 - 2 * z v - 4 * z v ^ 2 := by nlinarith only [hb0, hb35]
        have hmin_a : (3 - 2 * z v - 4 * z v ^ 2) * (2 / 3 - z v) +
            (-2 * z v ^ 2 + 5 * z v - 2) ≤
            (3 - 2 * z v - 4 * z v ^ 2) * z u + (-2 * z v ^ 2 + 5 * z v - 2) := by
          nlinarith only [hcoef, hab]
        have hval_ge : 0 ≤ (3 - 2 * z v - 4 * z v ^ 2) * (2 / 3 - z v) +
            (-2 * z v ^ 2 + 5 * z v - 2) := by
          have hid : (3 - 2 * z v - 4 * z v ^ 2) * (2 / 3 - z v) +
              (-2 * z v ^ 2 + 5 * z v - 2) =
              (2 / 3 : ℝ) * z v * (6 * (z v - 1 / 3) ^ 2 + 1 / 3) := by ring
          rw [hid]
          nlinarith only [hb0, sq_nonneg (z v - 1 / 3)]
        nlinarith only [hP1, ha0, hmin_a, hval_ge]
    intro i hi j hj hij hnot1 hnot2
    by_cases hx1 : x i j < 1
    · have hxji : x j i = 1 := (hx_one_or i j hij).resolve_left (ne_of_lt hx1)
      have hsh : (2 / 3 : ℝ) ≤ x i j + (z j - z i) / 2 := by
        by_contra hlt; push Not at hlt
        exact hnot1 ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hj).1, hij, hx1, hlt⟩
      exact haux i hi j hj hij hxji hsh
    · by_cases hx2 : x j i < 1
      · have hxij : x i j = 1 := (hx_one_or i j hij).resolve_right (ne_of_lt hx2)
        have hsh : (2 / 3 : ℝ) ≤ x j i + (z i - z j) / 2 := by
          by_contra hlt; push Not at hlt
          exact hnot2 ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hi).1, hij.symm, hx2, hlt⟩
        rw [hs_symm, show (2 / 3 : ℝ) * lam i * lam j = (2 / 3 : ℝ) * lam j * lam i by ring]
        exact haux j hj i hi hij.symm hxij hsh
      · have h1 : x i j = 1 := le_antisymm (hx_le_one i j) (not_lt.mp hx1)
        have h2 : x j i = 1 := le_antisymm (hx_le_one j i) (not_lt.mp hx2)
        have h2l := hs_both_one i j h1 h2
        nlinarith only [h2l, mul_nonneg (hlam_nn i) (hlam_nn j)]
  -- (I2) On `V₂ × V₂` non-edges: `-(2 / 3) * z i * lam j ≤ c i j`.
  have hI2 : ∀ i ∈ V₂, ∀ j ∈ V₂, i ≠ j → ¬ θ i j → ¬ θ j i →
      -(2 / 3 : ℝ) * z i * lam j ≤ c i j := by
    intro i hi j hj hij hnot1 _
    have ha0 : 0 ≤ z i := hz.1 i
    have ha35 : z i ≤ 3 / 5 := (Finset.mem_filter.mp hi).2
    have hb0 : 0 ≤ z j := hz.1 j
    have hb35 : z j ≤ 3 / 5 := (Finset.mem_filter.mp hj).2
    by_cases hx1 : x i j < 1
    · have hsh : (2 / 3 : ℝ) ≤ x i j + (z j - z i) / 2 := by
        by_contra hlt; push Not at hlt
        exact hnot1 ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hj).1, hij, hx1, hlt⟩
      let x0 : ℝ := 2 / 3 + (z i - z j) / 2
      have hx_ge_x0 : x0 ≤ x i j := by dsimp only [x0]; linarith only [hsh]
      have hc_mono : z i * (z j * (x0 - z i) - (1 - z j) * min (z j) (1 - x0)) ≤ c i j := by
        have h1 : z j * (x0 - z i) ≤ z j * (x i j - z i) :=
          mul_le_mul_of_nonneg_left (by linarith only [hx_ge_x0]) hb0
        have h2 : min (z j) (1 - x i j) ≤ min (z j) (1 - x0) :=
          min_le_min_left (z j) (by linarith only [hx_ge_x0])
        have h3 : (1 - z j) * min (z j) (1 - x i j) ≤ (1 - z j) * min (z j) (1 - x0) :=
          mul_le_mul_of_nonneg_left h2 (by linarith only [hb35])
        have hdiff : z j * (x0 - z i) - (1 - z j) * min (z j) (1 - x0) ≤
            z j * (x i j - z i) - (1 - z j) * min (z j) (1 - x i j) := by linarith only [h1, h3]
        have h4 := mul_le_mul_of_nonneg_left hdiff ha0
        have h4' : z i * (z j * (x i j - z i) - (1 - z j) * min (z j) (1 - x i j)) = c i j := by
          dsimp only [c]; ring
        linarith only [h4, h4']
      suffices hbase : -(2 / 3 : ℝ) * lam j ≤ z j * (x0 - z i) - (1 - z j) * min (z j) (1 - x0) by
        have hmul := mul_le_mul_of_nonneg_left hbase ha0
        linarith only [hc_mono, hmul]
      by_cases hab : z i + z j ≤ 2 / 3
      · have hmin_eq : min (z j) (1 - x0) = z j := min_eq_left (by dsimp only [x0]; linarith only [hab])
        rw [hmin_eq]
        have hid : z j * (x0 - z i) - (1 - z j) * z j + (2 / 3 : ℝ) * lam j =
            z j * ((1 / 6 : ℝ) * (2 / 3 - z i - z j) + (1 / 3 : ℝ) * (3 / 5 - z i) + 1 / 45) := by
          dsimp only [x0, lam]; ring
        have hpos : 0 ≤ z j * ((1 / 6 : ℝ) * (2 / 3 - z i - z j) + (1 / 3 : ℝ) * (3 / 5 - z i) + 1 / 45) :=
          mul_nonneg hb0 (by linarith only [hab, ha35])
        linarith only [hid, hpos]
      · push Not at hab
        have hmin_eq : min (z j) (1 - x0) = 1 - x0 :=
          min_eq_right (by dsimp only [x0]; linarith only [hab])
        rw [hmin_eq]
        have hb_lo : (1 / 15 : ℝ) ≤ z j := by linarith only [hab, ha35]
        have hid : z j * (x0 - z i) - (1 - z j) * (1 - x0) + (2 / 3 : ℝ) * lam j =
            (1 / 2 - z j) * z i + (-(2 / 3 : ℝ) * z j ^ 2 + (7 / 6 : ℝ) * z j - 1 / 3) := by
          dsimp only [x0, lam]; ring
        have hval_lo : 0 ≤ (1 / 2 - z j) * (2 / 3 - z j) +
            (-(2 / 3 : ℝ) * z j ^ 2 + (7 / 6 : ℝ) * z j - 1 / 3) := by
          have : (1 / 2 - z j) * (2 / 3 - z j) + (-(2 / 3 : ℝ) * z j ^ 2 + (7 / 6 : ℝ) * z j - 1 / 3) =
              z j ^ 2 / 3 := by ring
          rw [this]; positivity
        have hval_hi : 0 ≤ (1 / 2 - z j) * (3 / 5) +
            (-(2 / 3 : ℝ) * z j ^ 2 + (7 / 6 : ℝ) * z j - 1 / 3) := by
          have : (1 / 2 - z j) * (3 / 5) + (-(2 / 3 : ℝ) * z j ^ 2 + (7 / 6 : ℝ) * z j - 1 / 3) =
              (2 / 3 : ℝ) * (z j - 1 / 15) * (3 / 5 - z j) +
                (11 / 90 : ℝ) * (z j - 1 / 15) + 1 / 675 := by ring
          rw [this]
          nlinarith only [hb_lo, hb35]
        have hgap : (0 : ℝ) ≤ (3 / 5) - (2 / 3 - z j) := by linarith only [hb_lo]
        have hconv : ((3 / 5) - (2 / 3 - z j)) *
            ((1 / 2 - z j) * z i + (-(2 / 3 : ℝ) * z j ^ 2 + (7 / 6 : ℝ) * z j - 1 / 3)) =
            ((3 / 5) - z i) * ((1 / 2 - z j) * (2 / 3 - z j) +
              (-(2 / 3 : ℝ) * z j ^ 2 + (7 / 6 : ℝ) * z j - 1 / 3)) +
            (z i - (2 / 3 - z j)) * ((1 / 2 - z j) * (3 / 5) +
              (-(2 / 3 : ℝ) * z j ^ 2 + (7 / 6 : ℝ) * z j - 1 / 3)) := by ring
        have hprod_nn : 0 ≤ ((3 / 5) - (2 / 3 - z j)) *
            ((1 / 2 - z j) * z i + (-(2 / 3 : ℝ) * z j ^ 2 + (7 / 6 : ℝ) * z j - 1 / 3)) := by
          rw [hconv]
          exact add_nonneg (mul_nonneg (by linarith only [ha35]) hval_lo)
            (mul_nonneg (by linarith only [hab]) hval_hi)
        by_cases hgap0 : (3 / 5 : ℝ) - (2 / 3 - z j) = 0
        · have ha_eq : z i = 3 / 5 := by linarith only [hab, ha35, hgap0]
          have hnn : 0 ≤ (1 / 2 - z j) * z i + (-(2 / 3 : ℝ) * z j ^ 2 + (7 / 6 : ℝ) * z j - 1 / 3) := by
            rw [ha_eq]; exact hval_hi
          linarith only [hid, hnn]
        · have hgap_pos : (0 : ℝ) < (3 / 5) - (2 / 3 - z j) := lt_of_le_of_ne hgap (Ne.symm hgap0)
          have hnn : 0 ≤ (1 / 2 - z j) * z i + (-(2 / 3 : ℝ) * z j ^ 2 + (7 / 6 : ℝ) * z j - 1 / 3) :=
            nonneg_of_mul_nonneg_right hprod_nn hgap_pos
          linarith only [hid, hnn]
    · have hx_eq : x i j = 1 := le_antisymm (hx_le_one i j) (not_lt.mp hx1)
      have hcij : c i j = lam i * z j := by
        dsimp only [c, lam]; rw [hx_eq, sub_self, min_eq_right hb0]; ring
      rw [hcij]
      have h1 : 0 ≤ lam i * z j := mul_nonneg (hlam_nn i) hb0
      have h2 : 0 ≤ (2 / 3 : ℝ) * z i * lam j := mul_nonneg (mul_nonneg (by norm_num) ha0) (hlam_nn j)
      linarith only [h1, h2]
  -- (I3) On `Vhi × Vhi` (`i ≠ j`): `(5 / 6) * lam i * lam j ≤ s i j` and `lam i ≤ 6 / 25`.
  have hI3 : ∀ i ∈ Vhi, ∀ j ∈ Vhi, i ≠ j → (5 / 6 : ℝ) * lam i * lam j ≤ s i j := by
    have haux : ∀ u ∈ Vhi, ∀ v ∈ Vhi, u ≠ v → x v u = 1 → (5 / 6 : ℝ) * lam u * lam v ≤ s u v := by
      intro u hu v hv huv hxvu
      have ha35 : 3 / 5 < z u := (Finset.mem_filter.mp hu).2
      have hb35 : 3 / 5 < z v := (Finset.mem_filter.mp hv).2
      have ha0 : 0 ≤ z u := hz.1 u
      have hb1 : z v ≤ 1 := hz_le v
      rw [hs_eq_of_xji u v hxvu]
      have ht1 : 0 ≤ z u * z v * (x u v - z u) :=
        mul_nonneg (mul_nonneg ha0 (hz.1 v)) (by linarith [hx_ge_z u v huv])
      have hmax_ge : z u + z v - 1 ≤ max 0 (x u v + z v - 1) :=
        le_trans (by linarith [hx_ge_z u v huv]) (le_max_right 0 _)
      have ht2 : z u * (1 - z v) * (z u + z v - 1) ≤ z u * (1 - z v) * max 0 (x u v + z v - 1) :=
        mul_le_mul_of_nonneg_left hmax_ge (mul_nonneg ha0 (by linarith only [hb1]))
      have hid : z u * (1 - z v) * (z u + z v - 1) - (5 / 6 : ℝ) * lam u * lam v =
          (1 / 6 : ℝ) * z u * (1 - z v) *
            (9 * (z u - 3 / 5) + 4 * (z v - 3 / 5) + 5 * (z u - 3 / 5) * (z v - 3 / 5)) := by
        dsimp only [lam]; ring
      have hpos : 0 ≤ 9 * (z u - 3 / 5) + 4 * (z v - 3 / 5) + 5 * (z u - 3 / 5) * (z v - 3 / 5) := by
        nlinarith only [ha35, hb35]
      have hdiff_nn : 0 ≤ z u * (1 - z v) * (z u + z v - 1) - (5 / 6 : ℝ) * lam u * lam v := by
        rw [hid]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) (by linarith only [hb1])) hpos
      linarith only [ht1, ht2, hdiff_nn]
    intro i hi j hj hij
    rcases hx_one_or i j hij with h1 | h2
    · rw [hs_symm, show (5 / 6 : ℝ) * lam i * lam j = (5 / 6 : ℝ) * lam j * lam i by ring]
      exact haux j hj i hi hij.symm h1
    · exact haux i hi j hj hij h2
  have hlam_Vhi_le : ∀ i ∈ Vhi, lam i ≤ 6 / 25 := by
    intro i hi
    have hgt : 3 / 5 < z i := (Finset.mem_filter.mp hi).2
    dsimp only [lam]
    nlinarith only [hgt]
  -- Step 1 uniformization on `V₂`: `(7/5) * inW_{V₂}(v) + (1/3) * nonW_{V₂}(v) ≤ Λ + (2/5) * Δ`.
  have hV₂_unif : ∀ v ∈ V₂,
      (7 / 5 : ℝ) * (∑ u ∈ V₂.filter (fun u => θ u v), lam u) +
      (1 / 3 : ℝ) * (∑ u ∈ V₂.filter (fun u => u ≠ v ∧ ¬ θ u v ∧ ¬ θ v u), lam u) ≤
        Λ + (2 / 5 : ℝ) * Δ := by
    intro v hv₂
    have hvPos : v ∈ Vpos := (Finset.mem_filter.mp hv₂).1
    have ha35 : z v ≤ 3 / 5 := (Finset.mem_filter.mp hv₂).2
    have hlam_pos : 0 < lam v := (Finset.mem_filter.mp hvPos).2
    have ha_pos : 0 < z v := by
      by_contra hle; have h0 : z v = 0 := le_antisymm (not_lt.mp hle) (hz.1 v)
      dsimp only [lam] at hlam_pos; rw [h0, zero_mul] at hlam_pos; linarith only [hlam_pos]
    let InS : Finset V := V₂.filter fun u => θ u v
    let NonS : Finset V := V₂.filter fun u => u ≠ v ∧ ¬ θ u v ∧ ¬ θ v u
    let inW : ℝ := ∑ u ∈ InS, lam u
    let nonW : ℝ := ∑ u ∈ NonS, lam u
    have hIn_sub : InS ⊆ Finset.univ.erase v := fun u hu =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2.2.2.1, Finset.mem_univ _⟩
    have hNon_sub : NonS ⊆ Finset.univ.erase v := fun u hu =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2.1, Finset.mem_univ _⟩
    have hIN_disj : Disjoint InS NonS := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).2
    have hIN_sub : InS ∪ NonS ⊆ Finset.univ.erase v := Finset.union_subset hIn_sub hNon_sub
    have hsum_IN_le : inW + nonW ≤ Λ := by
      dsimp only [inW, nonW, Λ]
      rw [← Finset.sum_union hIN_disj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => hlam_nn u
    have hIn_c : z v * ((1 - z v) * inW) ≤ ∑ u ∈ InS, c v u := by
      have : z v * ((1 - z v) * inW) = ∑ u ∈ InS, lam v * lam u := by
        dsimp only [inW, lam]; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [this]
      refine Finset.sum_le_sum fun u hu => ?_
      have hθuv : θ u v := (Finset.mem_filter.mp hu).2
      have hxvu : x v u = 1 := (hx_one_or u v hθuv.2.2.1).resolve_left (ne_of_lt hθuv.2.2.2.1)
      have hcvu : c v u = lam v * z u := by
        dsimp only [c, lam]; rw [hxvu, sub_self, min_eq_right (hz.1 u)]; ring
      have hlu : lam u ≤ z u := by dsimp only [lam]; nlinarith only [hz.1 u, hz_le u]
      rw [hcvu]
      exact mul_le_mul_of_nonneg_left hlu (hlam_nn v)
    have hNon_c : -(2 / 3 : ℝ) * z v * nonW ≤ ∑ u ∈ NonS, c v u := by
      dsimp only [nonW]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      rcases Finset.mem_filter.mp hu with ⟨hu₂, hne, h1, h2⟩
      exact hI2 v hv₂ u hu₂ hne.symm h2 h1
    have hRest_c : -(z v * (Λ - inW - nonW)) ≤ ∑ u ∈ (Finset.univ.erase v) \ (InS ∪ NonS), c v u := by
      have hpt : ∀ u ∈ (Finset.univ.erase v) \ (InS ∪ NonS), -(z v * lam u) ≤ c v u := by
        intro u hu
        have hvu : v ≠ u := Ne.symm (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hu).1)
        have h1 : 0 ≤ z v * z u * (x v u - z v) :=
          mul_nonneg (mul_nonneg (hz.1 v) (hz.1 u)) (by linarith [hx_ge_z v u hvu])
        have h2 : z v * (1 - z u) * min (z u) (1 - x v u) ≤ z v * lam u := by
          have h1mu : 0 ≤ 1 - z u := by linarith only [hz_le u]
          have hle := mul_le_mul_of_nonneg_left (min_le_left (z u) (1 - x v u))
            (mul_nonneg (hz.1 v) h1mu)
          have heq : z v * (1 - z u) * z u = z v * lam u := by dsimp only [lam]; ring
          linarith only [hle, heq]
        dsimp only [c]; linarith only [h1, h2]
      have hsum_neg : -(z v * ∑ u ∈ (Finset.univ.erase v) \ (InS ∪ NonS), lam u) ≤
          ∑ u ∈ (Finset.univ.erase v) \ (InS ∪ NonS), c v u := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum hpt
      have hcompl_le : ∑ u ∈ (Finset.univ.erase v) \ (InS ∪ NonS), lam u ≤ Λ - inW - nonW := by
        have htot := Finset.sum_le_sum_of_subset_of_nonneg
          (show ((Finset.univ.erase v) \ (InS ∪ NonS)) ∪ (InS ∪ NonS) ⊆ Finset.univ from
            Finset.subset_univ _) fun u _ _ => hlam_nn u
        rw [Finset.sum_union Finset.sdiff_disjoint, Finset.sum_union hIN_disj] at htot
        dsimp only [Λ, inW, nonW]; linarith only [htot]
      nlinarith only [hsum_neg, hcompl_le, hz.1 v]
    have hsplit : ∑ u ∈ Finset.univ.erase v, c v u =
        (∑ u ∈ InS, c v u) + (∑ u ∈ NonS, c v u) +
        ∑ u ∈ (Finset.univ.erase v) \ (InS ∪ NonS), c v u := by
      rw [← Finset.sum_union hIN_disj, ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset hIN_sub]
    have hstep1_v := hstep1 v
    have hraw : (2 - z v) * inW + (1 / 3 : ℝ) * nonW ≤ Λ + (1 - z v) * Δ := by
      have hmul : z v * ((2 - z v) * inW + (1 / 3 : ℝ) * nonW) ≤ z v * (Λ + (1 - z v) * Δ) := by
        dsimp only [lam] at hstep1_v
        linarith only [hstep1_v, hsplit, hIn_c, hNon_c, hRest_c]
      nlinarith only [hmul, ha_pos]
    -- Exact uniformization multiplier `(5 * (5 - 3 * z v) / 16) > 0`!
    have h53_pos : (0 : ℝ) < 5 - 3 * z v := by linarith only [ha35]
    have hcomb : (5 * (5 - 3 * z v) / 16) * ((7 / 5 : ℝ) * inW + (1 / 3 : ℝ) * nonW) ≤
        (5 * (5 - 3 * z v) / 16) * (Λ + (2 / 5 : ℝ) * Δ) := by
      have h1 : (5 * (5 - 3 * z v) / 16) * ((7 / 5 : ℝ) * inW + (1 / 3 : ℝ) * nonW) =
          ((2 - z v) * inW + (1 / 3 : ℝ) * nonW) + ((3 - 5 * z v) / 16) * (inW + nonW) := by ring
      have h2 : (5 * (5 - 3 * z v) / 16) * (Λ + (2 / 5 : ℝ) * Δ) -
          ((Λ + (1 - z v) * Δ) + ((3 - 5 * z v) / 16) * Λ) =
          ((3 - 5 * z v) / 8) * (Λ - Δ) := by ring
      have h3 : 0 ≤ ((3 - 5 * z v) / 8) * (Λ - Δ) :=
        mul_nonneg (by linarith only [ha35]) (by linarith only [hΔ_le_Λ])
      have h4 : ((3 - 5 * z v) / 16) * (inW + nonW) ≤ ((3 - 5 * z v) / 16) * Λ :=
        mul_le_mul_of_nonneg_left hsum_IN_le (by linarith only [ha35])
      linarith only [h1, h2, h3, h4, hraw]
    nlinarith only [hcomb, h53_pos]
  -- Apply Theorem C1 (`weighted_c3Free_nonEdge_peeling_bound`) on `V₂`!
  let W₂ : ℝ := ∑ i ∈ V₂, lam i
  let Whi : ℝ := ∑ i ∈ Vhi, lam i
  let B : ℝ := (Λ + (2 / 5 : ℝ) * Δ) / (7 / 5 : ℝ)
  let nonPairV₂ : ℝ :=
    ∑ u ∈ V₂, ∑ v ∈ V₂.filter (fun v => v ≠ u ∧ ¬ θ u v ∧ ¬ θ v u), lam u * lam v
  have hpeel : (max 0 (W₂ - B)) ^ 2 - (1 / 4 : ℝ) * (max 0 (W₂ - B) + 1 / 4) ≤
      (37 / 21 : ℝ) * nonPairV₂ := by
    have hp := @weighted_c3Free_nonEdge_peeling_bound V (Classical.decEq V) V₂ θ hθ_irr hθ_asym hθ_notri
      lam (1 / 4 : ℝ) (fun v _ => hlam_nn v) (fun v _ => hlam_le_quarter v)
      (7 / 5 : ℝ) (1 / 3 : ℝ) (Λ + (2 / 5 : ℝ) * Δ)
      (by norm_num) (by norm_num) (by linarith only [hΛ_pos, hΔ_ge_one]) (by norm_num)
      (fun v hv => by convert hV₂_unif v hv)
    have hcoef : (2 * (7 / 5 : ℝ) - (1 / 3 : ℝ)) / (7 / 5 : ℝ) = 37 / 21 := by norm_num
    rw [hcoef] at hp
    convert hp using 2
    dsimp only [nonPairV₂]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr (by ext v; simp) (fun _ _ => rfl)
  -- Lower bound `∑ i, ∑ j ≠ i, s i j` by `V₂` non-edges + `Vhi` pairs!
  have hsum_V₂_s : (2 / 3 : ℝ) * nonPairV₂ ≤
      ∑ u ∈ V₂, ∑ v ∈ Finset.univ.erase u, s u v := by
    calc (2 / 3 : ℝ) * nonPairV₂
        = ∑ u ∈ V₂, ∑ v ∈ V₂.filter (fun v => v ≠ u ∧ ¬ θ u v ∧ ¬ θ v u),
            (2 / 3 : ℝ) * lam u * lam v := by
            dsimp only [nonPairV₂]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
      _ ≤ ∑ u ∈ V₂, ∑ v ∈ V₂.filter (fun v => v ≠ u ∧ ¬ θ u v ∧ ¬ θ v u), s u v := by
            refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
            rcases Finset.mem_filter.mp hv with ⟨hv₂, hne, h1, h2⟩
            exact hI1 u hu v hv₂ hne.symm h1 h2
      _ ≤ ∑ u ∈ V₂, ∑ v ∈ Finset.univ.erase u, s u v := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro v hv
              exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2.1, Finset.mem_univ _⟩
            · intro v hv _
              exact hs_nn u v (Ne.symm (Finset.ne_of_mem_erase hv))
  have hsum_Vhi_s : (5 / 6 : ℝ) * (Whi ^ 2 - (6 / 25 : ℝ) * Whi) ≤
      ∑ u ∈ Vhi, ∑ v ∈ Finset.univ.erase u, s u v := by
    have hdiag : ∑ u ∈ Vhi, lam u * lam u ≤ (6 / 25 : ℝ) * Whi := by
      calc ∑ u ∈ Vhi, lam u * lam u
          ≤ ∑ u ∈ Vhi, (6 / 25 : ℝ) * lam u :=
            Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (hlam_Vhi_le u hu) (hlam_nn u)
        _ = (6 / 25 : ℝ) * Whi := by rw [← Finset.mul_sum]
    have hpair_Vhi : Whi ^ 2 - (6 / 25 : ℝ) * Whi ≤
        ∑ u ∈ Vhi, ∑ v ∈ Vhi.erase u, lam u * lam v := by
      have hsq : Whi ^ 2 = (∑ u ∈ Vhi, ∑ v ∈ Vhi.erase u, lam u * lam v) +
          ∑ u ∈ Vhi, lam u * lam u := by
        have h1 : Whi ^ 2 = ∑ u ∈ Vhi, ∑ v ∈ Vhi, lam u * lam v := by
          dsimp only [Whi]; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => Finset.mul_sum Vhi lam (lam u)
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [add_comm, Finset.add_sum_erase Vhi (fun v => lam u * lam v) hu]
      linarith only [hsq, hdiag]
    calc (5 / 6 : ℝ) * (Whi ^ 2 - (6 / 25 : ℝ) * Whi)
        ≤ ∑ u ∈ Vhi, ∑ v ∈ Vhi.erase u, (5 / 6 : ℝ) * lam u * lam v := by
          have h56 : (5 / 6 : ℝ) * (Whi ^ 2 - (6 / 25 : ℝ) * Whi) ≤
              (5 / 6 : ℝ) * ∑ u ∈ Vhi, ∑ v ∈ Vhi.erase u, lam u * lam v :=
            mul_le_mul_of_nonneg_left hpair_Vhi (by norm_num : (0 : ℝ) ≤ 5 / 6)
          refine le_trans h56 (le_of_eq ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ ≤ ∑ u ∈ Vhi, ∑ v ∈ Vhi.erase u, s u v := by
          refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
          exact hI3 u hu v (Finset.mem_of_mem_erase hv) (Ne.symm (Finset.ne_of_mem_erase hv))
      _ ≤ ∑ u ∈ Vhi, ∑ v ∈ Finset.univ.erase u, s u v := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset_erase u (Finset.subset_univ _)) fun v hv _ =>
              hs_nn u v (Ne.symm (Finset.ne_of_mem_erase hv))
  have htotal_low : (14 / 37 : ℝ) * ((max 0 (W₂ - B)) ^ 2 - (1 / 4 : ℝ) * (max 0 (W₂ - B) + 1 / 4)) +
      (5 / 6 : ℝ) * (Whi ^ 2 - (6 / 25 : ℝ) * Whi) < (1 / 50 : ℝ) * Λ ^ 2 := by
    have hdisj_sum : (∑ u ∈ V₂, ∑ v ∈ Finset.univ.erase u, s u v) +
        (∑ u ∈ Vhi, ∑ v ∈ Finset.univ.erase u, s u v) ≤
        ∑ i : V, ∑ j ∈ Finset.univ.erase i, s i j := by
      rw [← Finset.sum_union hdisj_V₂_Vhi]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        Finset.sum_nonneg fun j hj => hs_nn i j (Ne.symm (Finset.ne_of_mem_erase hj))
    have hpeel' : (14 / 37 : ℝ) * ((max 0 (W₂ - B)) ^ 2 - (1 / 4 : ℝ) * (max 0 (W₂ - B) + 1 / 4)) ≤
        (2 / 3 : ℝ) * nonPairV₂ := by linarith only [hpeel]
    nlinarith only [hpeel', hsum_V₂_s, hsum_Vhi_s, hdisj_sum, hsum_s, hlt_contra, hΛ_pos]
  -- Final elementary quadratic contradiction in `Whi` and `Λ`!
  have hWhi_nn : 0 ≤ Whi := Finset.sum_nonneg fun i _ => hlam_nn i
  have hW₂_nn : 0 ≤ W₂ := Finset.sum_nonneg fun i _ => hlam_nn i
  have hWhi_le : Whi ≤ Λ := by linarith only [hW_split, hW₂_nn]
  have hB_ge : (5 / 7 : ℝ) * Λ ≤ B := by dsimp only [B]; linarith only [hΔ_ge_one]
  have hB_lt : B < (251 / 350 : ℝ) * Λ := by dsimp only [B]; linarith only [hlt_contra]
  by_cases hcase : (99 / 350 : ℝ) * Λ ≤ Whi
  · have hpeel_low : -(5 / 64 : ℝ) ≤
        (max 0 (W₂ - B)) ^ 2 - (1 / 4 : ℝ) * (max 0 (W₂ - B) + 1 / 4) := by
      nlinarith only [sq_nonneg (max 0 (W₂ - B) - 1 / 8)]
    nlinarith only [htotal_low, hpeel_low, hcase, hWhi_le, hΛ_gt]
  · push Not at hcase
    have hX_pos : 0 < (99 / 350 : ℝ) * Λ - Whi := by linarith only [hcase]
    have hW₂B_gt : (99 / 350 : ℝ) * Λ - Whi < W₂ - B := by linarith only [hW_split, hB_lt]
    have hmax_eq : max 0 (W₂ - B) = W₂ - B := max_eq_right (by linarith only [hX_pos, hW₂B_gt])
    rw [hmax_eq] at htotal_low
    have hW₂B_le : W₂ - B ≤ (2 / 7 : ℝ) * Λ := by linarith only [hW_split, hWhi_nn, hB_ge]
    have hsq_ge : ((99 / 350 : ℝ) * Λ - Whi) ^ 2 ≤ (W₂ - B) ^ 2 := by
      nlinarith only [hX_pos, hW₂B_gt]
    have hlin_le : (1 / 4 : ℝ) * (W₂ - B + 1 / 4) ≤ (1 / 1400 + 1 / 160000 : ℝ) * Λ ^ 2 := by
      nlinarith only [hW₂B_le, hΛ_gt]
    have hvhi_lin : (6 / 25 : ℝ) * Whi ≤ (6 / 2500 : ℝ) * Whi * Λ := by
      nlinarith only [hWhi_nn, hΛ_gt]
    have hquad : (14 / 37 : ℝ) * (((99 / 350 : ℝ) * Λ - Whi) ^ 2 - (1 / 1400 + 1 / 160000 : ℝ) * Λ ^ 2) +
        (5 / 6 : ℝ) * (Whi ^ 2 - (6 / 2500 : ℝ) * Whi * Λ) - (1 / 50 : ℝ) * Λ ^ 2 =
        (269 / 222 : ℝ) * (Whi - (11991 / 134500 : ℝ) * Λ) ^ 2 +
          (51536119 / 139342000000 : ℝ) * Λ ^ 2 := by ring
    nlinarith only [htotal_low, hsq_ge, hlin_le, hvhi_lin, hquad,
      sq_nonneg (Whi - (11991 / 134500 : ℝ) * Λ), hΛ_pos]

omit [DecidableEq V] in
/-- **Sharpened Unconditional Uniform-Price Girth–Out-Degree Bound (`20×` over `1/2000`):**
Every nonempty finite loopless digraph `D` with girth `≥ q + 1` (`q ≥ 2`) and `δ^+(D) ≥ r ≥ 1`
satisfies `r ≤ (2 / (q + 1) - (q - 1) / (50 * (q + 1)^2)) * |V|`. -/
theorem girth_outDeg_ai_yi_sharp_bound [Nonempty V] (D : Digraph V) (r q : ℕ)
    (hr : 1 ≤ r) (hq : 2 ≤ q)
    (hdeg : ∀ v : V, r ≤ outDeg D v)
    (hgirth : ∀ c : List V, IsDirectedCycle D c → q + 1 ≤ c.length) :
    (r : ℝ) ≤ (2 / ((q : ℝ) + 1) - ((q : ℝ) - 1) / (50 * ((q : ℝ) + 1) ^ 2)) *
      (Fintype.card V : ℝ) := by
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have h := girth_outDeg_of_kappa_price_inequality D r q hq (1 / 100 : ℝ) hgirth
    (fun _ hz hz_le => ai_yi_quantitative_price_inequality_sharp D r hr hdeg hz hz_le)
  have hsimp : 2 / ((q : ℝ) + 1) - 2 * (1 / 100 : ℝ) * ((q : ℝ) - 1) / ((q : ℝ) + 1) ^ 2 =
      2 / ((q : ℝ) + 1) - ((q : ℝ) - 1) / (50 * ((q : ℝ) + 1) ^ 2) := by
    field_simp [ne_of_gt hq1_pos]; ring
  rwa [hsimp] at h

/-! ### Section 6C: Elementary `C⃗₃`-Free Out-Degree Bounds (`2/5` & Golden Ratio `(3 - √5)/2`) -/

omit [DecidableEq V] in
private lemma exists_regular_subdigraph (D : Digraph V) (r : ℕ)
    (hdeg : ∀ v : V, r ≤ outDeg D v) :
    ∃ D' : Digraph V, (∀ u v : V, D'.adj u v → D.adj u v) ∧ (∀ v : V, outDeg D' v = r) := by
  have hsub : ∀ v : V, ∃ S : Finset V, S ⊆ Finset.univ.filter (fun w => D.adj v w) ∧ S.card = r :=
    fun v => Finset.exists_subset_card_eq (hdeg v)
  choose S hSsub hScard using hsub
  refine ⟨{ adj := fun u v => v ∈ S u
            loopless := fun v hv => D.loopless v (Finset.mem_filter.mp (hSsub v hv)).2 },
    fun u v huv => (Finset.mem_filter.mp (hSsub u huv)).2, fun v => ?_⟩
  unfold outDeg; dsimp only
  convert hScard v
  ext w; simp

omit [DecidableEq V] in
private lemma exists_inDeg_ge_of_outReg [Nonempty V] (D : Digraph V) (r : ℕ)
    (hreg : ∀ v : V, outDeg D v = r) :
    ∃ v : V, r ≤ (Finset.univ.filter fun u => D.adj u v).card := by
  by_contra hlt
  push Not at hlt
  have hsum_eq : ∑ v : V, (Finset.univ.filter fun u => D.adj u v).card =
      ∑ u : V, outDeg D u := by
    simp only [outDeg, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_out : ∑ u : V, outDeg D u = Fintype.card V * r := by
    simp [hreg]
  have hsum_in : ∑ v : V, (Finset.univ.filter fun u => D.adj u v).card < Fintype.card V * r := by
    calc ∑ v : V, (Finset.univ.filter fun u => D.adj u v).card
        < ∑ _v : V, r := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ => hlt v
      _ = Fintype.card V * r := by simp
  omega

omit [DecidableEq V] in
/-- **Elementary `C⃗₃`-Free `2/5` Out-Degree Bound (`5 * r + 3 ≤ 2 * |V|`):**
Every nonempty finite loopless oriented `C⃗₃`-free digraph `D` with `δ^+(D) ≥ r ≥ 1` satisfies
`5 * r + 3 ≤ 2 * |V|`. -/
theorem c3Free_outDeg_two_fifths [Nonempty V] (D : Digraph V) (r : ℕ) (hr : 1 ≤ r)
    (hdeg : ∀ v : V, r ≤ outDeg D v)
    (hgirth : ∀ c : List V, IsDirectedCycle D c → 4 ≤ c.length) :
    5 * r + 3 ≤ 2 * Fintype.card V := by
  obtain ⟨D', hD'sub, hD'reg⟩ := exists_regular_subdigraph D r hdeg
  have hD'ori : ∀ u v : V, D'.adj u v → ¬ D'.adj v u := by
    intro u v huv hvu
    have hne : u ≠ v := fun h => D.loopless u (h ▸ hD'sub u v huv)
    have hcyc : IsDirectedCycle D [u, v] :=
      ⟨List.cons_ne_nil _ _, by simp [hne], ⟨hD'sub u v huv, trivial⟩, hD'sub v u hvu⟩
    have := hgirth [u, v] hcyc
    simp at this
  have hD'c3 : ∀ u v w : V, D'.adj u v → D'.adj v w → ¬ D'.adj w u := by
    intro u v w huv hvw hwu
    have huv_ne : u ≠ v := fun h => D.loopless u (h ▸ hD'sub u v huv)
    have hvw_ne : v ≠ w := fun h => D.loopless v (h ▸ hD'sub v w hvw)
    have hwu_ne : w ≠ u := fun h => D.loopless w (h ▸ hD'sub w u hwu)
    have hcyc : IsDirectedCycle D [u, v, w] :=
      ⟨List.cons_ne_nil _ _, by simp [huv_ne, hvw_ne, hwu_ne.symm],
        ⟨hD'sub u v huv, hD'sub v w hvw, trivial⟩, hD'sub w u hwu⟩
    have := hgirth [u, v, w] hcyc
    simp at this
  obtain ⟨v, hv_in⟩ := exists_inDeg_ge_of_outReg D' r hD'reg
  let A : Finset V := Finset.univ.filter fun u => D'.adj v u
  let B : Finset V := Finset.univ.filter fun u => D'.adj u v
  let C : Finset V := Finset.univ \ (insert v (A ∪ B))
  have hAcard : A.card = r := hD'reg v
  have hBcard : r ≤ B.card := hv_in
  have hvA : v ∉ A := fun h => D'.loopless v (Finset.mem_filter.mp h).2
  have hvB : v ∉ B := fun h => D'.loopless v (Finset.mem_filter.mp h).2
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun u h1 h2 =>
    hD'ori v u (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hcard_split : 1 + A.card + B.card + C.card = Fintype.card V := by
    have h1 : (insert v (A ∪ B)).card = 1 + A.card + B.card := by
      rw [Finset.card_insert_of_notMem (by simp [hvA, hvB]), Finset.card_union_of_disjoint hAB]
      omega
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert v (A ∪ B)))
    rw [Finset.card_univ] at h2
    dsimp only [C]
    omega
  -- Every out-arc of `u ∈ A` goes into `A ∪ C`.
  have hout_sub : ∀ u ∈ A, (Finset.univ.filter fun w => D'.adj u w) ⊆
      (A.filter fun w => D'.adj u w) ∪ (C.filter fun w => D'.adj u w) := by
    intro u hu w hw
    have hvu : D'.adj v u := (Finset.mem_filter.mp hu).2
    have huw : D'.adj u w := (Finset.mem_filter.mp hw).2
    by_cases hwA : w ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwA, huw⟩)
    · have hwv : w ≠ v := fun h => hD'ori v u hvu (h ▸ huw)
      have hwB : w ∉ B := fun h => hD'c3 v u w hvu huw (Finset.mem_filter.mp h).2
      have hwC : w ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwv, hwA, hwB]⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwC, huw⟩)
  have hsum_r : r * r ≤ (∑ u ∈ A, (A.filter fun w => D'.adj u w).card) +
      ∑ u ∈ A, (C.filter fun w => D'.adj u w).card := by
    calc r * r = ∑ _u ∈ A, r := by simp [hAcard]
      _ = ∑ u ∈ A, outDeg D' u := Finset.sum_congr rfl fun u _ => (hD'reg u).symm
      _ ≤ ∑ u ∈ A, ((A.filter fun w => D'.adj u w).card + (C.filter fun w => D'.adj u w).card) := by
          refine Finset.sum_le_sum fun u hu => ?_
          exact (Finset.card_le_card (hout_sub u hu)).trans (Finset.card_union_le _ _)
      _ = _ := Finset.sum_add_distrib
  have h2AA : 2 * (∑ u ∈ A, (A.filter fun w => D'.adj u w).card) + A.card ≤ A.card * A.card := by
    have hswap : ∑ u ∈ A, (A.filter fun w => D'.adj u w).card =
        ∑ u ∈ A, (A.filter fun w => D'.adj w u).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have h2 : 2 * (∑ u ∈ A, (A.filter fun w => D'.adj u w).card) + A.card =
        ∑ u ∈ A, ∑ w ∈ A, ((if D'.adj u w then 1 else 0) + (if D'.adj w u then 1 else 0) +
          (if u = w then 1 else 0)) := by
      have hdiag : ∑ u ∈ A, ∑ w ∈ A, (if u = w then (1 : ℕ) else 0) = A.card := by
        simp
      have hsum1 : ∑ u ∈ A, ∑ w ∈ A, ((if D'.adj u w then (1 : ℕ) else 0) +
          (if D'.adj w u then 1 else 0) + (if u = w then 1 else 0)) =
          (∑ u ∈ A, ∑ w ∈ A, if D'.adj u w then 1 else 0) +
          (∑ u ∈ A, ∑ w ∈ A, if D'.adj w u then 1 else 0) +
          (∑ u ∈ A, ∑ w ∈ A, if u = w then 1 else 0) := by
        simp only [Finset.sum_add_distrib]
      rw [hsum1, hdiag]
      simp only [← Finset.card_filter] at hswap ⊢
      omega
    rw [h2]
    calc ∑ u ∈ A, ∑ w ∈ A, ((if D'.adj u w then 1 else 0) + (if D'.adj w u then 1 else 0) +
            (if u = w then 1 else 0))
        ≤ ∑ _u ∈ A, ∑ _w ∈ A, 1 := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
          by_cases huw : u = w
          · subst huw; simp [D'.loopless u]
          · by_cases h1 : D'.adj u w
            · have h2' : ¬ D'.adj w u := hD'ori u w h1
              simp [huw, h1, h2']
            · by_cases h2' : D'.adj w u <;> simp [huw, h1, h2']
      _ = A.card * A.card := by simp
  have hAC : ∑ u ∈ A, (C.filter fun w => D'.adj u w).card ≤ A.card * C.card := by
    calc ∑ u ∈ A, (C.filter fun w => D'.adj u w).card
        ≤ ∑ _u ∈ A, C.card := Finset.sum_le_sum fun u _ => Finset.card_filter_le C _
      _ = A.card * C.card := by simp
  have hmul : r * (r + 1) ≤ r * (2 * C.card) := by
    rw [hAcard] at h2AA hAC
    nlinarith only [hsum_r, h2AA, hAC]
  have hr1 : r + 1 ≤ 2 * C.card := Nat.le_of_mul_le_mul_left hmul (by omega)
  omega

omit [DecidableEq V] in
/-- **Golden-Ratio `C⃗₃`-Free Out-Degree Bound (`r ≤ ((3 - √5) / 2) * |V|`):**
Every nonempty finite loopless oriented `C⃗₃`-free digraph `D` with `δ^+(D) ≥ r` satisfies
`(r : ℝ) ≤ ((3 - Real.sqrt 5) / 2) * |V|` (and in fact `(3 + Real.sqrt 5) / 2 * r ≤ |V|`). -/
theorem c3Free_outDeg_golden_ratio [Nonempty V] (D : Digraph V) (r : ℕ)
    (hdeg : ∀ v : V, r ≤ outDeg D v)
    (hgirth : ∀ c : List V, IsDirectedCycle D c → 4 ≤ c.length) :
    (r : ℝ) ≤ ((3 - Real.sqrt 5) / 2) * (Fintype.card V : ℝ) := by
  let α : ℝ := (3 - Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hα_pos : 0 < α := by
    have hlt : Real.sqrt 5 < 3 := by
      have : Real.sqrt 5 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rwa [show Real.sqrt 9 = 3 by norm_num] at this
    dsimp only [α]; linarith
  have hα_eq : α * (3 - α) = 1 := by
    dsimp only [α]; nlinarith only [hsq5]
  suffices hfin : ∀ n : ℕ, 0 < n → ∀ (G : Digraph (Fin n)) (k : ℕ),
      (∀ v : Fin n, k ≤ outDeg G v) →
      (∀ c : List (Fin n), IsDirectedCycle G c → 4 ≤ c.length) →
      (k : ℝ) ≤ α * (n : ℝ) by
    let e := Fintype.equivFin V
    let G : Digraph (Fin (Fintype.card V)) :=
      { adj := fun i j => D.adj (e.symm i) (e.symm j)
        loopless := fun i => D.loopless (e.symm i) }
    have hGdeg : ∀ i : Fin (Fintype.card V), r ≤ outDeg G i := by
      intro i
      have hcard : outDeg G i = outDeg D (e.symm i) := by
        dsimp only [outDeg]
        refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ h; exact e.symm.injective h
        · intro w hw
          refine ⟨e w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply w⟩
          simpa [G, e.symm_apply_apply] using (Finset.mem_filter.mp hw).2
      rw [hcard]; exact hdeg (e.symm i)
    have hGgirth : ∀ c : List (Fin (Fintype.card V)), IsDirectedCycle G c → 4 ≤ c.length := by
      intro c ⟨hne, hnd, hw, hcl⟩
      have hwalk_map : ∀ {p : List (Fin (Fintype.card V))}, IsWalk G p → IsWalk D (p.map e.symm) := by
        intro p
        induction p with
        | nil => intro _; trivial
        | cons a t ih =>
          cases t with
          | nil => intro _; trivial
          | cons b rest => rintro ⟨hab, hrest⟩; exact ⟨hab, ih hrest⟩
      have hcyc : IsDirectedCycle D (c.map e.symm) := by
        refine ⟨by simp [hne], hnd.map e.symm.injective, hwalk_map hw, ?_⟩
        rw [List.getLast_map, List.head_map]; exact hcl
      have hlen := hgirth (c.map e.symm) hcyc
      simpa using hlen
    exact hfin (Fintype.card V) Fintype.card_pos G r hGdeg hGgirth
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn_pos G k hGdeg hGgirth
    by_cases hk0 : k = 0
    · subst hk0; simp; positivity
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      obtain ⟨G', hG'sub, hG'reg⟩ := exists_regular_subdigraph G k hGdeg
      have hG'ori : ∀ u v : Fin n, G'.adj u v → ¬ G'.adj v u := fun u v huv hvu => by
        have hne : u ≠ v := fun h => G.loopless u (h ▸ hG'sub u v huv)
        have := hGgirth [u, v] ⟨List.cons_ne_nil _ _, by simp [hne], ⟨hG'sub u v huv, trivial⟩, hG'sub v u hvu⟩
        simp at this
      have hG'c3 : ∀ u v w : Fin n, G'.adj u v → G'.adj v w → ¬ G'.adj w u := fun u v w huv hvw hwu => by
        have h1 : u ≠ v := fun h => G.loopless u (h ▸ hG'sub u v huv)
        have h2 : v ≠ w := fun h => G.loopless v (h ▸ hG'sub v w hvw)
        have h3 : w ≠ u := fun h => G.loopless w (h ▸ hG'sub w u hwu)
        have := hGgirth [u, v, w] ⟨List.cons_ne_nil _ _, by simp [h1, h2, h3.symm],
          ⟨hG'sub u v huv, hG'sub v w hvw, trivial⟩, hG'sub w u hwu⟩
        simp at this
      obtain ⟨v, hv_in⟩ := exists_inDeg_ge_of_outReg G' k hG'reg
      let A : Finset (Fin n) := Finset.univ.filter fun u => G'.adj v u
      let B : Finset (Fin n) := Finset.univ.filter fun u => G'.adj u v
      let C : Finset (Fin n) := Finset.univ \ (insert v (A ∪ B))
      have hAcard : A.card = k := hG'reg v
      have hBcard : k ≤ B.card := hv_in
      have hvA : v ∉ A := fun h => G'.loopless v (Finset.mem_filter.mp h).2
      have hvB : v ∉ B := fun h => G'.loopless v (Finset.mem_filter.mp h).2
      have hAB : Disjoint A B := Finset.disjoint_left.mpr fun u h1 h2 =>
        hG'ori v u (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hcard_split : 1 + A.card + B.card + C.card = n := by
        have h1 : (insert v (A ∪ B)).card = 1 + A.card + B.card := by
          rw [Finset.card_insert_of_notMem (by simp [hvA, hvB]), Finset.card_union_of_disjoint hAB]
          omega
        have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert v (A ∪ B)))
        rw [Finset.card_univ, Fintype.card_fin] at h2
        dsimp only [C]; omega
      have hk_lt_n : k < n := by omega
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u₀, hu₀A, hu₀min⟩ := A.exists_min_image (fun u => (A.filter fun w => G'.adj u w).card) hAne
      let k' : ℕ := (A.filter fun w => G'.adj u₀ w).card
      -- Induce `G'` on `A ≃ Fin k` and apply IH!
      let eA : ↥A ≃ Fin k := (Fintype.equivFinOfCardEq (by simp [hAcard]))
      let GA : Digraph (Fin k) :=
        { adj := fun i j => G'.adj (eA.symm i).1 (eA.symm j).1
          loopless := fun i => G'.loopless (eA.symm i).1 }
      have hGA_deg : ∀ i : Fin k, k' ≤ outDeg GA i := by
        intro i
        have hcard : outDeg GA i = (A.filter fun w => G'.adj (eA.symm i).1 w).card := by
          dsimp only [outDeg]
          refine Finset.card_bij (fun j _ => (eA.symm j).1) ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_filter.mpr ⟨(eA.symm j).2, (Finset.mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ h; exact eA.symm.injective (Subtype.ext h)
          · intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwA, hadj⟩
            refine ⟨eA ⟨w, hwA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simpa [GA, eA.symm_apply_apply] using hadj
            · simp [eA.symm_apply_apply]
        rw [hcard]
        exact hu₀min (eA.symm i).1 (eA.symm i).2
      have hGA_girth : ∀ c : List (Fin k), IsDirectedCycle GA c → 4 ≤ c.length := by
        intro c ⟨hne, hnd, hw, hcl⟩
        let f : Fin k → Fin n := fun i => (eA.symm i).1
        have hf_inj : Function.Injective f := fun i j h => eA.symm.injective (Subtype.ext h)
        have hwalk_map : ∀ {p : List (Fin k)}, IsWalk GA p → IsWalk G (p.map f) := by
          intro p
          induction p with
          | nil => intro _; trivial
          | cons a t ih =>
            cases t with
            | nil => intro _; trivial
            | cons b rest => rintro ⟨hab, hrest⟩; exact ⟨hG'sub _ _ hab, ih hrest⟩
        have hcyc : IsDirectedCycle G (c.map f) := by
          refine ⟨by simp [hne], hnd.map hf_inj, hwalk_map hw, ?_⟩
          rw [List.getLast_map, List.head_map]; exact hG'sub _ _ hcl
        simpa using hGgirth (c.map f) hcyc
      have hk'_le : (k' : ℝ) ≤ α * (k : ℝ) := ih k hk_lt_n (by omega) GA k' hGA_deg hGA_girth
      -- Every out-neighbor of `u₀ ∈ A` outside `A` lies in `C`.
      have hC_ge : k ≤ k' + C.card := by
        have hsub : (Finset.univ.filter fun w => G'.adj u₀ w) ⊆
            (A.filter fun w => G'.adj u₀ w) ∪ C := by
          intro w hw
          have hvu₀ : G'.adj v u₀ := (Finset.mem_filter.mp hu₀A).2
          have hu₀w : G'.adj u₀ w := (Finset.mem_filter.mp hw).2
          by_cases hwA : w ∈ A
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwA, hu₀w⟩)
          · have hwv : w ≠ v := fun h => hG'ori v u₀ hvu₀ (h ▸ hu₀w)
            have hwB : w ∉ B := fun h => hG'c3 v u₀ w hvu₀ hu₀w (Finset.mem_filter.mp h).2
            exact Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwv, hwA, hwB]⟩)
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hdeg0 : k = (Finset.univ.filter fun w => G'.adj u₀ w).card := (hG'reg u₀).symm
        dsimp only [k']
        omega
      have hn_ge : (3 - α) * (k : ℝ) ≤ (n : ℝ) := by
        have hnat : 3 * k ≤ k' + n := by omega
        have hcast : (3 : ℝ) * (k : ℝ) ≤ (k' : ℝ) + (n : ℝ) := by exact_mod_cast hnat
        linarith only [hcast, hk'_le]
      have hmul := mul_le_mul_of_nonneg_left hn_ge (le_of_lt hα_pos)
      nlinarith only [hmul, hα_eq]

/-! ### Section 6D: Self-Bootstrapped 1-Vertex Kernel All-`q` Girth–Out-Degree Engine (`480×` Ai–Yi & `25 q r ≤ 38 |V|`) -/

private lemma zDist_triangle_add (D : Digraph V) {z : V → ℝ} (hz : ∀ v : V, 0 ≤ z v) (i u j : V) :
    zDist D z i j ≤ zDist D z i u + zDist D z u j := by
  by_cases h1 : zDist D z i u < 2
  · by_cases h2 : zDist D z u j < 2
    · obtain ⟨p, hp, hpw, hph, hpl, hpwt⟩ := zDist_att D z h1
      obtain ⟨q, hq, hqw, hqh, hql, hqwt⟩ := zDist_att D z h2
      by_cases hiu : i = u
      · subst hiu; rw [zDist_self D hz i, zero_add]
      · have hpd : p.dropLast ≠ [] := dropLast_ne_nil_of_head_ne_last hp (by rw [hph, hpl]; exact hiu)
        let w : List V := p.dropLast ++ q
        have hw_ne : w ≠ [] := List.append_ne_nil_of_left_ne_nil hpd q
        have hw_walk : IsWalk D w :=
          isWalk_append_arc hpd hq (isWalk_dropLast_of_walk hpw) hqw
            (by rw [hqh, ← hpl]; exact dropLast_last_adj hp hpd hpw)
        have hle := zDist_le_walk D hz i j w hw_ne hw_walk
          (by rw [List.head_append_of_ne_nil hpd, dropLast_head_eq hp hpd, hph])
          (by rw [List.getLast_append_of_ne_nil _ hq, hql])
        have hwt : walkWeight (zArcWeight z) w = zDist D z i u + zDist D z u j := by
          rw [walkWeight_zArcWeight, ← hpwt, ← hqwt, walkWeight_zArcWeight, walkWeight_zArcWeight]
          have hdl : w.dropLast = p.dropLast ++ q.dropLast := by
            dsimp only [w]
            exact List.dropLast_append_of_ne_nil hq
          rw [hdl, List.map_append, List.sum_append]
        linarith only [hle, hwt]
    · push Not at h2; linarith [zDist_le_two D z i j, zDist_nonneg D hz i u]
  · push Not at h1; linarith [zDist_le_two D z i j, zDist_nonneg D hz u j]

/-- Self-bootstrapped Step 1 ball integral for uniform price `z ≡ α ∈ (0, 1)` when every proper
sub-ball `B(i, ξ)` (`ξ ∈ (α, 1)`) already satisfies the `κ`-price-variance lower bound. -/
private lemma ai_yi_step1_bootstrapped_uniform_ball_integral (D : Digraph V) (r : ℕ)
    (α κ : ℝ) (hα_pos : 0 < α) (hα_lt : α < 1) (hκ_le : κ * (1 - α) ≤ 1)
    (hdeg : ∀ v : V, r ≤ outDeg D v)
    (hz : IsFeasibleCyclePrice D (fun _ => α))
    (hin_pos : ∀ v : V, ∃ u : V, D.adj u v)
    (hboot : ∀ B : Finset V, B.Nonempty → B.card < Fintype.card V → ∀ r' : ℕ, 1 ≤ r' →
      (∀ u ∈ B, r' ≤ (B.filter fun w => D.adj u w).card) →
      κ * (B.card : ℝ) * α * (1 - α) ≤ (B.card : ℝ) * α - (r' : ℝ))
    (i : V) :
    let z : V → ℝ := fun _ => α
    let y : V → V → ℝ := fun u v => 1 - min 1 (zDist D z u v)
    let Δ : ℝ := (Fintype.card V : ℝ) * α - (r : ℝ)
    (Fintype.card V - 1 : ℝ) - (Δ / α - κ * (1 - α)) ≤
      ∑ j ∈ Finset.univ.erase i,
        (y i j / (1 - α) + min 1 (y i j / α) - κ * max 0 (y i j - α)) := by
  intro z y Δ
  let x : V → V → ℝ := fun u v => min 1 (zDist D z u v)
  have hx_le_one : ∀ u v : V, x u v ≤ 1 := fun u v => min_le_left 1 (zDist D z u v)
  have hx_ge_z : ∀ u v : V, u ≠ v → α ≤ x u v := fun u v huv =>
    le_min (le_of_lt hα_lt) (zDist_ge_z D hz.1 (fun _ => le_of_lt hα_lt) huv)
  let g : V → ℝ → ℝ := fun j ξ =>
    α * (if α ≤ ξ ∧ ξ < x i j then (1 : ℝ) else 0) -
    (1 - α) * (if x i j ≤ ξ ∧ ξ < min 1 (x i j + α) then (1 : ℝ) else 0) +
    (κ * α * (1 - α)) * (if min 1 (x i j + α) ≤ ξ ∧ ξ < 1 then (1 : ℝ) else 0)
  have hpointwise : ∀ ξ : ℝ, α < ξ → ξ < 1 →
      ∑ j ∈ Finset.univ.erase i, g j ξ ≤ Δ - κ * α * (1 - α) := by
    intro ξ hξ_lo hξ_hi
    let B : Finset V := Finset.univ.filter fun j => zDist D z i j + α ≤ ξ
    let dB : Finset V := Finset.univ.filter fun j => zDist D z i j ≤ ξ ∧ ξ < zDist D z i j + α
    have hiB : i ∈ B := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [zDist_self D hz.1 i, zero_add]; exact le_of_lt hξ_lo
    have hB_ne : B.Nonempty := ⟨i, hiB⟩
    have hBdB_disj : Disjoint B dB := Finset.disjoint_left.mpr fun j hjB hjdB => by
      linarith [(Finset.mem_filter.mp hjB).2, (Finset.mem_filter.mp hjdB).2.2]
    -- Every `i` has an in-neighbor `u`, which cannot lie in `B` (since `ξ < 1`), so `B.card < |V|`!
    have hB_lt : B.card < Fintype.card V := by
      obtain ⟨u, hui⟩ := hin_pos i
      have hu_notB : u ∉ B := by
        intro huB
        have hiu_ne : i ≠ u := fun h => D.loopless i (h ▸ hui)
        have hdu : zDist D z i u + α ≤ ξ := (Finset.mem_filter.mp huB).2
        have hdui : zDist D z u i ≤ α := by
          have := zDist_le_walk D hz.1 u i [u, i] (List.cons_ne_nil _ _) ⟨hui, trivial⟩ rfl rfl
          simpa [walkWeight, zArcWeight, z] using this
        have hpair := zDist_pair D hz hiu_ne
        linarith only [hdu, hdui, hpair, hξ_hi]
      exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => hu_notB (h ▸ Finset.mem_univ u))
    have hball_ineq : (r : ℝ) ≤ (dB.card : ℝ) + (B.card : ℝ) * (α - κ * α * (1 - α)) := by
      by_cases hdBr : r ≤ dB.card
      · have h1 : (r : ℝ) ≤ (dB.card : ℝ) := by exact_mod_cast hdBr
        have h2 : 0 ≤ α - κ * α * (1 - α) := by nlinarith only [hα_pos, hκ_le]
        have h3 : 0 ≤ (B.card : ℝ) * (α - κ * α * (1 - α)) := mul_nonneg (Nat.cast_nonneg _) h2
        linarith only [h1, h3]
      · push Not at hdBr
        let r' : ℕ := r - dB.card
        have hr' : 1 ≤ r' := by omega
        have hdegB : ∀ u ∈ B, r' ≤ (B.filter fun w => D.adj u w).card := by
          intro u huB
          have hu_le : zDist D z i u + α ≤ ξ := (Finset.mem_filter.mp huB).2
          have hsub : (Finset.univ.filter fun w => D.adj u w) ⊆
              (B.filter fun w => D.adj u w) ∪ dB := by
            intro w hw
            have huw : D.adj u w := (Finset.mem_filter.mp hw).2
            have hdw : zDist D z i w ≤ ξ := (zDist_tri D hz.1 i u w huw).trans hu_le
            by_cases hdwz : zDist D z i w + α ≤ ξ
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdwz⟩, huw⟩)
            · push Not at hdwz
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdw, hdwz⟩)
          have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hdu : r ≤ (Finset.univ.filter fun w => D.adj u w).card := hdeg u
          omega
        have hbt := hboot B hB_ne hB_lt r' hr' hdegB
        have hcast : (r' : ℝ) = (r : ℝ) - (dB.card : ℝ) := Nat.cast_sub (le_of_lt hdBr)
        linarith only [hbt, hcast]
    have hsum_split : (Fintype.card V : ℝ) * α - (B.card : ℝ) * α - (dB.card : ℝ) +
        (B.card : ℝ) * (κ * α * (1 - α)) =
        ∑ j : V, ((if j ∉ B then α else 0) - (if j ∈ dB then (1 : ℝ) else 0) +
          (if j ∈ B then κ * α * (1 - α) else 0)) := by
      have h1 : ∑ j : V, (if j ∉ B then α else 0) = (Fintype.card V : ℝ) * α - (B.card : ℝ) * α := by
        have hadd : (∑ j : V, if j ∈ B then α else 0) + (∑ j : V, if j ∉ B then α else 0) =
            ∑ _j : V, α := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by by_cases h : j ∈ B <;> simp [h]
        have hB' : ∑ j : V, (if j ∈ B then α else 0) = (B.card : ℝ) * α := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
        have hU' : ∑ _j : V, α = (Fintype.card V : ℝ) * α := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linarith only [hadd, hB', hU']
      have h2 : ∑ j : V, (if j ∈ dB then (1 : ℝ) else 0) = (dB.card : ℝ) := by simp
      have h3 : ∑ j : V, (if j ∈ B then κ * α * (1 - α) else 0) =
          (B.card : ℝ) * (κ * α * (1 - α)) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]
    have hΔ_ge : ∑ j ∈ Finset.univ.erase i,
        ((if j ∉ B then α else 0) - (if j ∈ dB then (1 : ℝ) else 0) +
          (if j ∈ B then κ * α * (1 - α) else 0)) ≤ Δ - κ * α * (1 - α) := by
      have hi_not_dB : i ∉ dB := Finset.disjoint_left.mp hBdB_disj hiB
      have hfull : ∑ j : V, ((if j ∉ B then α else 0) - (if j ∈ dB then (1 : ℝ) else 0) +
          (if j ∈ B then κ * α * (1 - α) else 0)) =
          κ * α * (1 - α) + ∑ j ∈ Finset.univ.erase i,
            ((if j ∉ B then α else 0) - (if j ∈ dB then (1 : ℝ) else 0) +
              (if j ∈ B then κ * α * (1 - α) else 0)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp [hiB, hi_not_dB]
      dsimp only [Δ]
      linarith only [hball_ineq, hsum_split, hfull]
    have hterm_eq : ∀ j ∈ Finset.univ.erase i,
        g j ξ = (if j ∉ B then α else 0) - (if j ∈ dB then (1 : ℝ) else 0) +
          (if j ∈ B then κ * α * (1 - α) else 0) := by
      intro j _
      have hiff1 : (α ≤ ξ ∧ ξ < x i j) ↔ ξ < zDist D z i j := by
        constructor
        · rintro ⟨_, hlt⟩; exact lt_of_lt_of_le hlt (min_le_right 1 _)
        · intro hlt; exact ⟨le_of_lt hξ_lo, lt_min hξ_hi hlt⟩
      have hiff2 : (x i j ≤ ξ ∧ ξ < min 1 (x i j + α)) ↔
          (zDist D z i j ≤ ξ ∧ ξ < zDist D z i j + α) := by
        by_cases hd1 : zDist D z i j < 1
        · have hxeq : x i j = zDist D z i j := min_eq_right (le_of_lt hd1)
          rw [hxeq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, lt_of_lt_of_le h2 (min_le_right _ _)⟩,
            fun ⟨h1, h2⟩ => ⟨h1, lt_min hξ_hi h2⟩⟩
        · push Not at hd1
          have hxeq : x i j = 1 := min_eq_left hd1
          rw [hxeq]
          exact ⟨fun ⟨h1, _⟩ => by linarith, fun ⟨h1, _⟩ => by linarith⟩
      have hiff3 : (min 1 (x i j + α) ≤ ξ ∧ ξ < 1) ↔ zDist D z i j + α ≤ ξ := by
        by_cases hd1 : zDist D z i j < 1
        · have hxeq : x i j = zDist D z i j := min_eq_right (le_of_lt hd1)
          rw [hxeq]
          constructor
          · rintro ⟨h1, _⟩
            rcases le_or_gt 1 (zDist D z i j + α) with hge | hlt
            · rw [min_eq_left hge] at h1; linarith
            · rwa [min_eq_right (le_of_lt hlt)] at h1
          · intro hle
            exact ⟨le_trans (min_le_right 1 _) hle, hξ_hi⟩
        · push Not at hd1
          have hxeq : x i j = 1 := min_eq_left hd1
          rw [hxeq, min_eq_left (by linarith : 1 ≤ 1 + α)]
          exact ⟨fun ⟨h1, _⟩ => by linarith, fun h1 => by linarith⟩
      dsimp only [g]
      rw [if_congr hiff1 rfl rfl, if_congr hiff2 rfl rfl, if_congr hiff3 rfl rfl]
      have hB_iff : j ∈ B ↔ zDist D z i j + α ≤ ξ := by simp [B]
      have hdB_iff : j ∈ dB ↔ zDist D z i j ≤ ξ ∧ ξ < zDist D z i j + α := by simp [dB]
      rw [if_congr (not_congr hB_iff) rfl rfl, if_congr hdB_iff rfl rfl, if_congr hB_iff rfl rfl]
      by_cases h1 : ξ < zDist D z i j
      · have h2 : ¬ (zDist D z i j + α ≤ ξ) := by linarith
        have h3 : ¬ (zDist D z i j ≤ ξ ∧ ξ < zDist D z i j + α) := fun h => by linarith
        simp [h1, h2, h3]
      · push Not at h1
        by_cases h2 : ξ < zDist D z i j + α
        · have h3 : ¬ (zDist D z i j + α ≤ ξ) := by linarith
          have h4 : ¬ (ξ < zDist D z i j) := by linarith
          simp [h1, h2, h3, h4]
        · push Not at h2
          have h4 : ¬ (ξ < zDist D z i j) := by linarith
          have h5 : ¬ (zDist D z i j ≤ ξ ∧ ξ < zDist D z i j + α) := fun h => by linarith
          simp [h2, h4, h5]
    rw [Finset.sum_congr rfl hterm_eq]
    exact hΔ_ge
  let P : Finset ℝ :=
    {α, 1} ∪
    ((Finset.univ.erase i).image fun j => x i j) ∪
    ((Finset.univ.erase i).image fun j => min 1 (x i j + α))
  let l : List ℝ := P.sort (· ≤ ·)
  have haP : α ∈ P := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self α _))
  have h1P : (1 : ℝ) ∈ P := Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)))
  have hP_bounds : ∀ t ∈ P, α ≤ t ∧ t ≤ 1 := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht12 | ht3
    · rcases Finset.mem_union.mp ht12 with ht1 | ht2
      · rcases Finset.mem_insert.mp ht1 with rfl | ht1'
        · exact ⟨le_rfl, le_of_lt hα_lt⟩
        · rw [Finset.mem_singleton.mp ht1']; exact ⟨le_of_lt hα_lt, le_rfl⟩
      · rcases Finset.mem_image.mp ht2 with ⟨j, hj, rfl⟩
        exact ⟨hx_ge_z i j (Ne.symm (Finset.ne_of_mem_erase hj)), hx_le_one i j⟩
    · rcases Finset.mem_image.mp ht3 with ⟨j, hj, rfl⟩
      have hge := hx_ge_z i j (Ne.symm (Finset.ne_of_mem_erase hj))
      exact ⟨le_min (le_of_lt hα_lt) (by linarith), min_le_left 1 _⟩
  have hl_mem : ∀ t : ℝ, t ∈ l ↔ t ∈ P := fun t => Finset.mem_sort (· ≤ ·)
  have hl_ne : l ≠ [] := fun h => by
    have : α ∈ l := (hl_mem α).mpr haP; rw [h] at this; simp at this
  have hl_pw : l.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort P (· ≤ ·)
    have hnd := Finset.sort_nodup P (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun p q hp hq hpq =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle p q hp hq hpq) fun heq =>
        (Nat.ne_of_lt hpq) (congrArg Fin.val
          ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) heq))
  have hl_head : l.head hl_ne = α := by
    apply le_antisymm
    · obtain ⟨ia, hia, hia_eq⟩ := List.getElem_of_mem ((hl_mem α).mpr haP)
      rw [List.head_eq_getElem hl_ne, ← hia_eq]
      by_cases h0 : 0 < ia
      · exact le_of_lt (List.pairwise_iff_getElem.mp hl_pw 0 ia (by omega) hia h0)
      · have heq : ia = 0 := by omega
        subst heq; exact le_rfl
    · exact (hP_bounds _ ((hl_mem _).mp (List.head_mem hl_ne))).1
  have hl_last : l.getLast hl_ne = 1 := by
    apply le_antisymm
    · exact (hP_bounds _ ((hl_mem _).mp (List.getLast_mem hl_ne))).2
    · obtain ⟨i1, hi1, hi1_eq⟩ := List.getElem_of_mem ((hl_mem 1).mpr h1P)
      rw [List.getLast_eq_getElem hl_ne, ← hi1_eq]
      by_cases hlt : i1 < l.length - 1
      · exact le_of_lt (List.pairwise_iff_getElem.mp hl_pw i1 (l.length - 1) hi1 (by omega) hlt)
      · have heq : i1 = l.length - 1 := by omega
        subst heq; exact le_rfl
  have hmono := midpointSum_mono hl_ne hl_pw fun ξ h1 h2 =>
    hpointwise ξ (hl_head ▸ h1) (hl_last ▸ h2)
  rw [midpointSum_sum, midpointSum_const (Δ - κ * α * (1 - α)) hl_ne, hl_head, hl_last] at hmono
  have heval : ∀ j ∈ Finset.univ.erase i,
      midpointSum (g j) l =
        α * (1 - α - y i j) - (1 - α) * min α (y i j) + κ * α * (1 - α) * max 0 (y i j - α) := by
    intro j hj
    have hji : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
    have hge : α ≤ x i j := hx_ge_z i j hji
    have hle1 : x i j ≤ 1 := hx_le_one i j
    have hle2 : x i j ≤ min 1 (x i j + α) := le_min hle1 (by linarith)
    have hmem_x : x i j ∈ l := (hl_mem _).mpr
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)))
    have hmem_m : min 1 (x i j + α) ∈ l := (hl_mem _).mpr
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
    have h1 := midpointSum_indicator_Ico hl_ne hl_pw (by rw [hl_head]) hge (by rw [hl_last]; exact hle1)
      ((hl_mem α).mpr haP) hmem_x
    have h2 := midpointSum_indicator_Ico hl_ne hl_pw (by rw [hl_head]; exact hge) hle2
      (by rw [hl_last]; exact min_le_left 1 _) hmem_x hmem_m
    have h3 := midpointSum_indicator_Ico hl_ne hl_pw (by rw [hl_head]; exact hge.trans hle2)
      (min_le_left 1 _) (by rw [hl_last]) hmem_m ((hl_mem 1).mpr h1P)
    have hlin3 : midpointSum (g j) l =
        α * midpointSum (fun ξ => if α ≤ ξ ∧ ξ < x i j then (1 : ℝ) else 0) l -
        (1 - α) * midpointSum (fun ξ => if x i j ≤ ξ ∧ ξ < min 1 (x i j + α) then (1 : ℝ) else 0) l +
        (κ * α * (1 - α)) * midpointSum (fun ξ => if min 1 (x i j + α) ≤ ξ ∧ ξ < 1 then (1 : ℝ) else 0) l := by
      have hadd : ∀ l' : List ℝ,
          midpointSum (fun ξ =>
            (α * (if α ≤ ξ ∧ ξ < x i j then (1 : ℝ) else 0) -
              (1 - α) * (if x i j ≤ ξ ∧ ξ < min 1 (x i j + α) then (1 : ℝ) else 0)) +
            (κ * α * (1 - α)) * (if min 1 (x i j + α) ≤ ξ ∧ ξ < 1 then (1 : ℝ) else 0)) l' =
          midpointSum (fun ξ =>
            α * (if α ≤ ξ ∧ ξ < x i j then (1 : ℝ) else 0) -
              (1 - α) * (if x i j ≤ ξ ∧ ξ < min 1 (x i j + α) then (1 : ℝ) else 0)) l' +
          (κ * α * (1 - α)) * midpointSum (fun ξ => if min 1 (x i j + α) ≤ ξ ∧ ξ < 1 then (1 : ℝ) else 0) l' := by
        intro l'
        induction l' with
        | nil => simp [midpointSum]
        | cons t₀ rest ih =>
          cases rest with
          | nil => simp [midpointSum]
          | cons t₁ tail =>
            simp only [midpointSum] at ih ⊢
            linarith only [ih]
      dsimp only [g]
      rw [hadd l, midpointSum_linear]
    rw [hlin3, h1, h2, h3]
    have hy_eq : x i j = 1 - y i j := by dsimp only [x, y]; ring
    have hmin_eq : min 1 (x i j + α) - x i j = min α (y i j) := by
      rw [hy_eq]
      by_cases h : α ≤ y i j
      · rw [min_eq_right (by linarith : 1 - y i j + α ≤ 1), min_eq_left h]; ring
      · push Not at h; rw [min_eq_left (by linarith), min_eq_right (le_of_lt h)]; ring
    have hmax_eq : 1 - min 1 (x i j + α) = max 0 (y i j - α) := by
      rw [hy_eq]
      by_cases h : α ≤ y i j
      · rw [min_eq_right (by linarith : 1 - y i j + α ≤ 1), max_eq_right (by linarith)]; ring
      · push Not at h; rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
    rw [hmin_eq, hmax_eq, hy_eq]
    ring
  rw [Finset.sum_congr rfl heval] at hmono
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hα1mα_pos : 0 < α * (1 - α) := mul_pos hα_pos h1mα_pos
  have hcard_erase : ((Finset.univ.erase i).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hrearr : (α * (1 - α)) * ((Fintype.card V - 1 : ℝ) - (Δ / α - κ * (1 - α))) ≤
      (α * (1 - α)) * ∑ j ∈ Finset.univ.erase i,
        (y i j / (1 - α) + min 1 (y i j / α) - κ * max 0 (y i j - α)) := by
    have hterm : ∀ j ∈ Finset.univ.erase i,
        α * (1 - α) * (y i j / (1 - α) + min 1 (y i j / α) - κ * max 0 (y i j - α)) =
          α * (1 - α) - (α * (1 - α - y i j) - (1 - α) * min α (y i j) +
            κ * α * (1 - α) * max 0 (y i j - α)) := by
      intro j _
      have hmin_mul : α * min 1 (y i j / α) = min α (y i j) := by
        rw [mul_min_of_nonneg _ _ (le_of_lt hα_pos), mul_one, mul_div_cancel₀ _ (ne_of_gt hα_pos)]
      have hdiv : α * (1 - α) * (y i j / (1 - α)) = α * y i j := by
        field_simp [ne_of_gt h1mα_pos]
      have hmin_term : α * (1 - α) * min 1 (y i j / α) = (1 - α) * min α (y i j) := by
        calc α * (1 - α) * min 1 (y i j / α)
            = (1 - α) * (α * min 1 (y i j / α)) := by ring
          _ = (1 - α) * min α (y i j) := by rw [hmin_mul]
      linear_combination hdiv + hmin_term
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, hcard_erase]
    have hmul_lhs : (α * (1 - α)) * ((Fintype.card V - 1 : ℝ) - (Δ / α - κ * (1 - α))) =
        ((Fintype.card V : ℝ) - 1) * (α * (1 - α)) - (Δ - κ * α * (1 - α)) * (1 - α) := by
      field_simp [ne_of_gt hα_pos]
    linarith only [hmono, hmul_lhs]
  exact le_of_mul_le_mul_left hrearr hα1mα_pos

omit [DecidableEq V] in
/-- **Self-Bootstrapped 1-Vertex Optimal-`γ` Kernel Theorem (All `q ≥ 4`):**
For any `q ≥ 4` and parameter `κ ∈ [0, 1/2]` such that the 1-vertex linear envelope satisfies
`τ_half ≤ τ_req`, `0 < M`, and `0 ≤ A_Q` (defined from `α = 2 / (q + 1)`, `c = (1/(1-α) - κ)/(1 + κα)`,
`β = (q + 1)/(q - 3)`), EVERY nonempty finite loopless digraph `D` with girth `≥ q + 1` and
`δ^+(D) ≥ r ≥ 1` satisfies the uniform `κ`-price-variance inequality
`κ * |V| * α * (1 - α) ≤ |V| * α - r`, and hence
`r ≤ (2 / (q + 1) - 2 * κ * (q - 1) / (q + 1)^2) * |V|`. -/
theorem girth_outDeg_selfBootstrap_kernel_general [Nonempty V] (D : Digraph V) (r q : ℕ)
    (hr : 1 ≤ r) (hq : 4 ≤ q)
    (hdeg : ∀ v : V, r ≤ outDeg D v)
    (hgirth : ∀ c : List V, IsDirectedCycle D c → q + 1 ≤ c.length)
    (κ : ℝ) (hκ_nn : 0 ≤ κ) (hκ_le : κ ≤ 1 / 2)
    (hM_pos :
      let α : ℝ := 2 / ((q : ℝ) + 1)
      let c : ℝ := (1 / (1 - α) - κ) / (1 + κ * α)
      let β : ℝ := ((q : ℝ) + 1) / ((q : ℝ) - 3)
      let α_env : ℝ := 1 + β
      let b_c : ℝ := β / c
      let τ_half : ℝ := ((1 + c) / 8 + α_env / 4 + b_c / 2) / (1 / 2 + b_c)
      0 < (1 + c) / 2 + b_c - τ_half)
    (hAQ_nn :
      let α : ℝ := 2 / ((q : ℝ) + 1)
      let c : ℝ := (1 / (1 - α) - κ) / (1 + κ * α)
      let β : ℝ := ((q : ℝ) + 1) / ((q : ℝ) - 3)
      let α_env : ℝ := 1 + β
      let b_c : ℝ := β / c
      let τ_half : ℝ := ((1 + c) / 8 + α_env / 4 + b_c / 2) / (1 / 2 + b_c)
      let M : ℝ := (1 + c) / 2 + b_c - τ_half
      0 ≤ α_env - (1 + c) / 2 + 2 * M)
    (hτ_le :
      let α : ℝ := 2 / ((q : ℝ) + 1)
      let c : ℝ := (1 / (1 - α) - κ) / (1 + κ * α)
      let β : ℝ := ((q : ℝ) + 1) / ((q : ℝ) - 3)
      let α_env : ℝ := 1 + β
      let b_c : ℝ := β / c
      let τ_half : ℝ := ((1 + c) / 8 + α_env / 4 + b_c / 2) / (1 / 2 + b_c)
      let τ_req : ℝ := (1 - (1 - α) * κ) / (1 + κ * α)
      τ_half ≤ τ_req) :
    (r : ℝ) ≤ (2 / ((q : ℝ) + 1) - 2 * κ * ((q : ℝ) - 1) / ((q : ℝ) + 1) ^ 2) *
      (Fintype.card V : ℝ) := by
  let α : ℝ := 2 / ((q : ℝ) + 1)
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hq3_pos : (0 : ℝ) < (q : ℝ) - 3 := by linarith
  have hα_pos : 0 < α := div_pos (by norm_num) hq1_pos
  have hα_lt : α < 1 := by dsimp only [α]; rw [div_lt_one hq1_pos]; linarith
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have h1mα_eq : 1 - α = ((q : ℝ) - 1) / ((q : ℝ) + 1) := by
    dsimp only [α]; field_simp [ne_of_gt hq1_pos]; ring
  let c : ℝ := (1 / (1 - α) - κ) / (1 + κ * α)
  let β : ℝ := ((q : ℝ) + 1) / ((q : ℝ) - 3)
  let α_env : ℝ := 1 + β
  let b_c : ℝ := β / c
  let τ_half : ℝ := ((1 + c) / 8 + α_env / 4 + b_c / 2) / (1 / 2 + b_c)
  let τ_req : ℝ := (1 - (1 - α) * κ) / (1 + κ * α)
  let M : ℝ := (1 + c) / 2 + b_c - τ_half
  let A_Q : ℝ := α_env - (1 + c) / 2 + 2 * M
  have h1ka_pos : 0 < 1 + κ * α := by nlinarith only [hκ_nn, hα_pos]
  have h1mka_pos : 0 < 1 - (1 - α) * κ := by nlinarith only [hκ_le, hα_pos, hα_lt]
  have hc_pos : 0 < c := by
    dsimp only [c]
    have hinv : (1 : ℝ) < 1 / (1 - α) := by rw [one_lt_div h1mα_pos]; linarith only [hα_pos]
    exact div_pos (by linarith only [hinv, hκ_le]) h1ka_pos
  have hβ_pos : 0 < β := div_pos hq1_pos hq3_pos
  have hbc_pos : 0 < b_c := div_pos hβ_pos hc_pos
  have hτ_req_pos : 0 < τ_req := div_pos h1mka_pos h1ka_pos
  have hc_le_β : c ≤ β := by
    have h1 : c ≤ 1 / (1 - α) := by
      dsimp only [c]
      rw [div_le_iff₀ h1ka_pos]
      have : (0 : ℝ) ≤ κ * (1 + α / (1 - α)) := mul_nonneg hκ_nn (by positivity)
      have hid : 1 / (1 - α) * (1 + κ * α) - (1 / (1 - α) - κ) = κ * (1 + α / (1 - α)) := by
        field_simp [ne_of_gt h1mα_pos]; ring
      linarith only [this, hid]
    have h2 : 1 / (1 - α) ≤ β := by
      rw [h1mα_eq]
      dsimp only [β]
      have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      rw [one_div_div, div_le_div_iff₀ hqm1_pos hq3_pos]
      nlinarith only [hq1_pos]
    exact h1.trans h2
  have h2β1mα : 2 * β * (1 - α) = α_env := by
    rw [h1mα_eq]
    dsimp only [α_env, β]
    field_simp [ne_of_gt hq1_pos, ne_of_gt hq3_pos]
    ring
  -- Main induction on `n = |V|` over `Fin n` proving `κ * n * α * (1 - α) ≤ n * α - r`.
  suffices hfin : ∀ n : ℕ, 0 < n → ∀ (G : Digraph (Fin n)) (k : ℕ), 1 ≤ k →
      (∀ v : Fin n, k ≤ outDeg G v) →
      (∀ cL : List (Fin n), IsDirectedCycle G cL → q + 1 ≤ cL.length) →
      κ * (n : ℝ) * α * (1 - α) ≤ (n : ℝ) * α - (k : ℝ) by
    let e := Fintype.equivFin V
    let G : Digraph (Fin (Fintype.card V)) :=
      { adj := fun i j => D.adj (e.symm i) (e.symm j)
        loopless := fun i => D.loopless (e.symm i) }
    have hGdeg : ∀ i : Fin (Fintype.card V), r ≤ outDeg G i := by
      intro i
      have hcard : outDeg G i = outDeg D (e.symm i) := by
        dsimp only [outDeg]
        refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ h; exact e.symm.injective h
        · intro w hw
          refine ⟨e w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply w⟩
          simpa [G, e.symm_apply_apply] using (Finset.mem_filter.mp hw).2
      rw [hcard]; exact hdeg (e.symm i)
    have hGgirth : ∀ cL : List (Fin (Fintype.card V)), IsDirectedCycle G cL → q + 1 ≤ cL.length := by
      intro cL ⟨hne, hnd, hw, hcl⟩
      have hwalk_map : ∀ {p : List (Fin (Fintype.card V))}, IsWalk G p → IsWalk D (p.map e.symm) := by
        intro p
        induction p with
        | nil => intro _; trivial
        | cons a t ih =>
          cases t with
          | nil => intro _; trivial
          | cons b rest => rintro ⟨hab, hrest⟩; exact ⟨hab, ih hrest⟩
      have hcyc : IsDirectedCycle D (cL.map e.symm) := by
        refine ⟨by simp [hne], hnd.map e.symm.injective, hwalk_map hw, ?_⟩
        rw [List.getLast_map, List.head_map]; exact hcl
      simpa using hgirth (cL.map e.symm) hcyc
    have hk_main := hfin (Fintype.card V) Fintype.card_pos G r hr hGdeg hGgirth
    have hid : (Fintype.card V : ℝ) * α - κ * (Fintype.card V : ℝ) * α * (1 - α) =
        (2 / ((q : ℝ) + 1) - 2 * κ * ((q : ℝ) - 1) / ((q : ℝ) + 1) ^ 2) * (Fintype.card V : ℝ) := by
      rw [h1mα_eq]; dsimp only [α]; field_simp [ne_of_gt hq1_pos]
    linarith only [hk_main, hid]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn_pos G k hk1 hGdeg hGgirth
    by_contra hcontra
    push Not at hcontra
    -- `n ≥ 2` since `k ≥ 1` and `G` is loopless (if `n = 1`, `outDeg = 0 < 1`).
    have hn_ge2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      have h0 := hGdeg ⟨0, by omega⟩
      have hcard0 : outDeg G ⟨0, by omega⟩ = 0 := by
        rw [outDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _
        have hw : w = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hw]; exact G.loopless _
      omega
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
      linarith
    -- Every vertex has positive in-degree (otherwise delete it and apply IH!).
    have hin_pos : ∀ v : Fin n, ∃ u : Fin n, G.adj u v := by
      intro v
      by_contra hno
      push Not at hno
      let S : Finset (Fin n) := Finset.univ.erase v
      have hScard : S.card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      let eS : ↥S ≃ Fin (n - 1) := Fintype.equivFinOfCardEq (by simp [hScard])
      let GS : Digraph (Fin (n - 1)) :=
        { adj := fun i j => G.adj (eS.symm i).1 (eS.symm j).1
          loopless := fun i => G.loopless (eS.symm i).1 }
      have hGS_deg : ∀ i : Fin (n - 1), k ≤ outDeg GS i := by
        intro i
        have hcard : outDeg GS i = outDeg G (eS.symm i).1 := by
          dsimp only [outDeg]
          refine Finset.card_bij (fun j _ => (eS.symm j).1) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ h; exact eS.symm.injective (Subtype.ext h)
          · intro w hw
            have hadj : G.adj (eS.symm i).1 w := (Finset.mem_filter.mp hw).2
            have hwS : w ∈ S := Finset.mem_erase.mpr ⟨fun h => hno (eS.symm i).1 (h ▸ hadj), Finset.mem_univ w⟩
            refine ⟨eS ⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simpa [GS, eS.symm_apply_apply] using hadj
            · simp [eS.symm_apply_apply]
        rw [hcard]; exact hGdeg (eS.symm i).1
      have hGS_girth : ∀ cL : List (Fin (n - 1)), IsDirectedCycle GS cL → q + 1 ≤ cL.length := by
        intro cL ⟨hne, hnd, hw, hcl⟩
        let f : Fin (n - 1) → Fin n := fun i => (eS.symm i).1
        have hf_inj : Function.Injective f := fun i j h => eS.symm.injective (Subtype.ext h)
        have hwalk_map : ∀ {p : List (Fin (n - 1))}, IsWalk GS p → IsWalk G (p.map f) := by
          intro p
          induction p with
          | nil => intro _; trivial
          | cons a t ih =>
            cases t with
            | nil => intro _; trivial
            | cons b rest => rintro ⟨hab, hrest⟩; exact ⟨hab, ih hrest⟩
        have hcyc : IsDirectedCycle G (cL.map f) := by
          refine ⟨by simp [hne], hnd.map hf_inj, hwalk_map hw, ?_⟩
          rw [List.getLast_map, List.head_map]; exact hcl
        simpa using hGgirth (cL.map f) hcyc
      have hih := ih (n - 1) (by omega) (by omega) GS k hk1 hGS_deg hGS_girth
      have hcast_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hcast_sub] at hih
      nlinarith only [hih, hcontra, hα_pos, h1mka_pos]
    -- Uniform price `z ≡ α` is feasible for `G`, and every proper induced sub-ball obeys IH.
    let z : Fin n → ℝ := fun _ => α
    have hz_feas : IsFeasibleCyclePrice G z := by
      refine ⟨fun _ => le_of_lt hα_pos, fun cL hc => ?_⟩
      have hlen : ((q : ℝ) + 1) ≤ (cL.length : ℝ) := by exact_mod_cast hGgirth cL hc
      have hsum : (cL.map z).sum = (cL.length : ℝ) * (2 / ((q : ℝ) + 1)) := by simp [z, α]
      rw [hsum, mul_div_assoc', le_div_iff₀ hq1_pos]; linarith
    have hboot : ∀ B : Finset (Fin n), B.Nonempty → B.card < Fintype.card (Fin n) →
        ∀ r' : ℕ, 1 ≤ r' → (∀ u ∈ B, r' ≤ (B.filter fun w => G.adj u w).card) →
        κ * (B.card : ℝ) * α * (1 - α) ≤ (B.card : ℝ) * α - (r' : ℝ) := by
      intro B hBne hBlt r' hr' hBdeg
      rw [Fintype.card_fin] at hBlt
      have hBpos : 0 < B.card := Finset.card_pos.mpr hBne
      let eB : ↥B ≃ Fin B.card := Fintype.equivFinOfCardEq (by simp)
      let GB : Digraph (Fin B.card) :=
        { adj := fun i j => G.adj (eB.symm i).1 (eB.symm j).1
          loopless := fun i => G.loopless (eB.symm i).1 }
      have hGB_deg : ∀ i : Fin B.card, r' ≤ outDeg GB i := by
        intro i
        have hcard : outDeg GB i = (B.filter fun w => G.adj (eB.symm i).1 w).card := by
          dsimp only [outDeg]
          refine Finset.card_bij (fun j _ => (eB.symm j).1) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_filter.mpr ⟨(eB.symm j).2, (Finset.mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ h; exact eB.symm.injective (Subtype.ext h)
          · intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwB, hadj⟩
            refine ⟨eB ⟨w, hwB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simpa [GB, eB.symm_apply_apply] using hadj
            · simp [eB.symm_apply_apply]
        rw [hcard]; exact hBdeg (eB.symm i).1 (eB.symm i).2
      have hGB_girth : ∀ cL : List (Fin B.card), IsDirectedCycle GB cL → q + 1 ≤ cL.length := by
        intro cL ⟨hne, hnd, hw, hcl⟩
        let f : Fin B.card → Fin n := fun i => (eB.symm i).1
        have hf_inj : Function.Injective f := fun i j h => eB.symm.injective (Subtype.ext h)
        have hwalk_map : ∀ {p : List (Fin B.card)}, IsWalk GB p → IsWalk G (p.map f) := by
          intro p
          induction p with
          | nil => intro _; trivial
          | cons a t ih =>
            cases t with
            | nil => intro _; trivial
            | cons b rest => rintro ⟨hab, hrest⟩; exact ⟨hab, ih hrest⟩
        have hcyc : IsDirectedCycle G (cL.map f) := by
          refine ⟨by simp [hne], hnd.map hf_inj, hwalk_map hw, ?_⟩
          rw [List.getLast_map, List.head_map]; exact hcl
        simpa using hGgirth (cL.map f) hcyc
      exact ih B.card hBlt hBpos GB r' hr' hGB_deg hGB_girth
    -- Define `y i j = 1 - min 1 (zDist G z i j) ∈ [0, 1 - α]`, `A i j = 1_{0 < y i j}`.
    let y : Fin n → Fin n → ℝ := fun u v => 1 - min 1 (zDist G z u v)
    let A : Fin n → Fin n → ℝ := fun u v => if 0 < y u v then 1 else 0
    have hy_nn : ∀ u v : Fin n, 0 ≤ y u v := fun u v => by
      dsimp only [y]; linarith [min_le_left 1 (zDist G z u v)]
    have hy_le : ∀ u v : Fin n, u ≠ v → y u v ≤ 1 - α := fun u v huv => by
      dsimp only [y]
      have hge := le_min (le_of_lt hα_lt) (zDist_ge_z G hz_feas.1 (fun _ => le_of_lt hα_lt) huv)
      linarith only [hge]
    have hy_pos_iff : ∀ u v : Fin n, 0 < y u v ↔ zDist G z u v < 1 := fun u v => by
      dsimp only [y]
      by_cases h1 : zDist G z u v < 1
      · rw [min_eq_right (le_of_lt h1)]; constructor <;> intro _ <;> linarith
      · rw [min_eq_left (not_lt.mp h1)]; constructor <;> intro h <;> linarith
    have hy_eq_of_pos : ∀ u v : Fin n, 0 < y u v → zDist G z u v = 1 - y u v := fun u v hp => by
      have h1 := (hy_pos_iff u v).mp hp
      dsimp only [y]; rw [min_eq_right (le_of_lt h1)]; ring
    -- Three metric properties of `y`: (O) oriented, (T1) triangle, (M) metric monotonicity.
    have hy_ori : ∀ u v : Fin n, u ≠ v → 0 < y u v → y v u = 0 := by
      intro u v huv hp
      have h1 := (hy_pos_iff u v).mp hp
      have hpair := zDist_pair G hz_feas huv
      have h2 : 1 ≤ zDist G z v u := by linarith only [h1, hpair]
      dsimp only [y]; rw [min_eq_left h2, sub_self]
    have hy_tri : ∀ u v w : Fin n, u ≠ v → v ≠ w → w ≠ u →
        0 < y u v → 0 < y v w → 0 < y w u → y u v + y v w + y w u ≤ 1 := by
      intro u v w huv hvw hwu h1 h2 h3
      have hd1 := (hy_pos_iff u v).mp h1
      have hd2 := (hy_pos_iff v w).mp h2
      have hd3 := (hy_pos_iff w u).mp h3
      have htr := zDist_triangle G hz_feas huv hvw hwu (by linarith) (by linarith) (by linarith)
      rw [hy_eq_of_pos u v h1, hy_eq_of_pos v w h2, hy_eq_of_pos w u h3] at htr
      linarith only [htr]
    have hy_mon : ∀ u v w : Fin n, 0 < y u v → 0 < y v w → y u w = 0 → y u v + y v w ≤ 1 := by
      intro u v w h1 h2 h0
      have hd0 : 1 ≤ zDist G z u w := by
        by_contra hlt; push Not at hlt
        have := (hy_pos_iff u w).mpr hlt; linarith only [this, h0]
      have htr := zDist_triangle_add G hz_feas.1 u v w
      rw [hy_eq_of_pos u v h1, hy_eq_of_pos v w h2] at htr
      linarith only [hd0, htr]
    -- Normalized row/column stats: `p i, q i, Yout i, Yin i`.
    let p : Fin n → ℝ := fun i => (∑ j ∈ Finset.univ.erase i, A i j) / ((n : ℝ) - 1)
    let qv : Fin n → ℝ := fun i => (∑ j ∈ Finset.univ.erase i, A j i) / ((n : ℝ) - 1)
    let Yout : Fin n → ℝ := fun i => (∑ j ∈ Finset.univ.erase i, y i j) / ((n : ℝ) - 1)
    let Yin : Fin n → ℝ := fun i => (∑ j ∈ Finset.univ.erase i, y j i) / ((n : ℝ) - 1)
    -- Step 1 bootstrapped lower bound for EVERY `i : Fin n`: `τ_req < p i + c * Yout i`!
    have hrow_gt : ∀ i : Fin n, τ_req < p i + c * Yout i := by
      intro i
      have hball := ai_yi_step1_bootstrapped_uniform_ball_integral G k α κ
        hα_pos hα_lt (by nlinarith only [hκ_le, hα_pos, hα_lt]) hGdeg hz_feas hin_pos hboot i
      rw [Fintype.card_fin] at hball
      have hΔ_lt : ((n : ℝ) * α - (k : ℝ)) / α - κ * (1 - α) < κ * ((n : ℝ) - 1) * (1 - α) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hα_pos]
        nlinarith only [hcontra]
      have hpt : ∀ j ∈ Finset.univ.erase i,
          y i j / (1 - α) + min 1 (y i j / α) - κ * max 0 (y i j - α) ≤
            (1 + κ * α) * A i j + (1 / (1 - α) - κ) * y i j := by
        intro j _
        by_cases hp : 0 < y i j
        · simp only [A, hp, ↓reduceIte, mul_one]
          by_cases hya : y i j ≤ α
          · have hm1 : min 1 (y i j / α) ≤ 1 := min_le_left _ _
            have hm2 : 0 ≤ max 0 (y i j - α) := le_max_left _ _
            have h1 : y i j / (1 - α) = (1 / (1 - α)) * y i j := by ring
            nlinarith only [hm1, hm2, h1, hya, hκ_nn]
          · push Not at hya
            have hm1 : min 1 (y i j / α) = 1 := min_eq_left (by rw [le_div_iff₀ hα_pos]; linarith)
            have hm2 : max 0 (y i j - α) = y i j - α := max_eq_right (by linarith)
            rw [hm1, hm2]
            have h1 : y i j / (1 - α) = (1 / (1 - α)) * y i j := by ring
            linarith only [h1]
        · have hy0 : y i j = 0 := le_antisymm (not_lt.mp hp) (hy_nn i j)
          simp only [A, hy0, lt_self_iff_false, ↓reduceIte, zero_div, mul_zero, add_zero, zero_sub]
          rw [min_eq_right (by norm_num : (0 : ℝ) ≤ 1), max_eq_left (by linarith only [hα_pos])]
          norm_num
      have hsum_le := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
      have hstrict : ((n : ℝ) - 1) * (1 - (1 - α) * κ) <
          (1 + κ * α) * (∑ j ∈ Finset.univ.erase i, A i j) +
            (1 / (1 - α) - κ) * (∑ j ∈ Finset.univ.erase i, y i j) := by
        nlinarith only [hball, hΔ_lt, hsum_le]
      have hdiv := div_lt_div_of_pos_right hstrict (mul_pos hnm1_pos h1ka_pos)
      have hlhs : ((n : ℝ) - 1) * (1 - (1 - α) * κ) / (((n : ℝ) - 1) * (1 + κ * α)) = τ_req := by
        dsimp only [τ_req]; field_simp [ne_of_gt hnm1_pos, ne_of_gt h1ka_pos]
      have hrhs : ((1 + κ * α) * (∑ j ∈ Finset.univ.erase i, A i j) +
          (1 / (1 - α) - κ) * (∑ j ∈ Finset.univ.erase i, y i j)) / (((n : ℝ) - 1) * (1 + κ * α)) =
          p i + c * Yout i := by
        dsimp only [p, c, Yout]; field_simp [ne_of_gt hnm1_pos, ne_of_gt h1ka_pos]
      linarith only [hdiv, hlhs, hrhs]
    -- Pick optimal vertex `v : Fin n` with `p v + γ * Yout v ≤ qv v + γ * Yin v`!
    let γ : ℝ := β / M
    have hγ_pos : 0 < γ := div_pos hβ_pos hM_pos
    have hex_v : ∃ v : Fin n, p v + γ * Yout v ≤ qv v + γ * Yin v := by
      by_contra hall
      push Not at hall
      have hsum_gt : ∑ i : Fin n, (qv i + γ * Yin i) < ∑ i : Fin n, (p i + γ * Yout i) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hall i
      have hswap : ∀ f : Fin n → Fin n → ℝ,
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f j i =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j := by
        intro f
        have h1 : ∀ g : Fin n → Fin n → ℝ, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j =
            ∑ i : Fin n, ∑ j : Fin n, if j ≠ i then g i j else 0 := fun g =>
          Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter]; congr 1; ext j; simp
        rw [h1 (fun i j => f j i), h1 f, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j <;> simp [hij, ne_comm]
      have hsum_eq : ∑ i : Fin n, (qv i + γ * Yin i) = ∑ i : Fin n, (p i + γ * Yout i) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, p, qv, Yout, Yin, ← Finset.sum_div]
        rw [hswap A, hswap y]
      linarith only [hsum_gt, hsum_eq]
    obtain ⟨v, hv_opt⟩ := hex_v
    let Pset : Finset (Fin n) := (Finset.univ.erase v).filter fun u => 0 < y v u
    let Qset : Finset (Fin n) := (Finset.univ.erase v) \ Pset
    have hPQ_disj : Disjoint Pset Qset := Finset.disjoint_sdiff
    have hPQ_union : Pset ∪ Qset = Finset.univ.erase v :=
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hPcard_eq : (Pset.card : ℝ) = p v * ((n : ℝ) - 1) := by
      have h1 : ∑ j ∈ Finset.univ.erase v, A v j = (Pset.card : ℝ) := by
        dsimp only [A, Pset]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      dsimp only [p]; rw [h1, div_mul_cancel₀ _ (ne_of_gt hnm1_pos)]
    have hQcard_eq : (Qset.card : ℝ) = (1 - p v) * ((n : ℝ) - 1) := by
      have hsum_c : Pset.card + Qset.card = n - 1 := by
        rw [← Finset.card_union_of_disjoint hPQ_disj, hPQ_union,
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      have hcast : (Pset.card : ℝ) + (Qset.card : ℝ) = (n : ℝ) - 1 := by
        have h1 : ((Pset.card + Qset.card : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hsum_c
        rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one] at h1
        exact h1
      linarith only [hcast, hPcard_eq]
    have hPne : Pset.Nonempty := by
      by_contra hemp
      have hP0 : Pset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      have hp0 : p v = 0 := by
        have : p v * ((n : ℝ) - 1) = 0 := by rw [← hPcard_eq, hP0]; simp
        exact (mul_eq_zero.mp this).resolve_right (ne_of_gt hnm1_pos)
      have hY0 : Yout v = 0 := by
        have hsum0 : ∑ j ∈ Finset.univ.erase v, y v j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          by_contra hne
          have hp : 0 < y v j := lt_of_le_of_ne (hy_nn v j) (Ne.symm hne)
          have hmem : j ∈ Pset := Finset.mem_filter.mpr ⟨hj, hp⟩
          rw [hP0] at hmem; simp at hmem
        dsimp only [Yout]; rw [hsum0, zero_div]
      have hgt := hrow_gt v
      rw [hp0, hY0, mul_zero, add_zero] at hgt
      linarith only [hgt, hτ_req_pos]
    have hpv_pos : 0 < p v := by
      have hc : (0 : ℝ) < (Pset.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hPne
      nlinarith only [hc, hPcard_eq, hnm1_pos]
    -- `qv v ≤ 1 - p v` by orientedness `(O)`!
    have hqv_le : qv v ≤ 1 - p v := by
      have h1 : ∑ j ∈ Finset.univ.erase v, (A v j + A j v) ≤ (n : ℝ) - 1 := by
        calc ∑ j ∈ Finset.univ.erase v, (A v j + A j v)
            ≤ ∑ _j ∈ Finset.univ.erase v, (1 : ℝ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hvj : v ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
              by_cases h1 : 0 < y v j
              · have h2 : y j v = 0 := hy_ori v j hvj h1
                simp [A, h1, h2]
              · by_cases h2 : 0 < y j v <;> simp [A, h1, h2]
          _ = ((Finset.univ.erase v).card : ℝ) := by simp
          _ = (n : ℝ) - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
                Nat.cast_sub (by omega), Nat.cast_one]
      rw [Finset.sum_add_distrib] at h1
      dsimp only [p, qv]
      have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hnm1_pos)
      rw [add_div, div_self (ne_of_gt hnm1_pos)] at hdiv
      linarith only [hdiv]
    -- Sum `p u + c * Yout u > τ_req` over `u ∈ Pset`, multiplied by `(n - 1)`!
    have hsum_P_gt : τ_req * (Pset.card : ℝ) * ((n : ℝ) - 1) <
        ∑ u ∈ Pset, ∑ j ∈ Finset.univ.erase u, (A u j + c * y u j) := by
      have hpt : ∀ u ∈ Pset, τ_req * ((n : ℝ) - 1) < ∑ j ∈ Finset.univ.erase u, (A u j + c * y u j) := by
        intro u _
        have hgt := hrow_gt u
        have hmul := mul_lt_mul_of_pos_right hgt hnm1_pos
        dsimp only [p, Yout] at hmul
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hnm1_pos), mul_div_assoc',
          div_mul_cancel₀ _ (ne_of_gt hnm1_pos)] at hmul
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact hmul
      have hsum := Finset.sum_lt_sum_of_nonempty hPne hpt
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      linarith only [hsum]
    -- Split `univ.erase u` into `{v}`, `Pset.erase u`, and `Qset` for each `u ∈ Pset`.
    have hsplit_u : ∀ u ∈ Pset,
        ∑ j ∈ Finset.univ.erase u, (A u j + c * y u j) =
          (∑ w ∈ Pset.erase u, (A u w + c * y u w)) +
          ∑ x ∈ Qset, (A u x + c * y u x) := by
      intro u hu
      have huv : u ≠ v := Finset.ne_of_mem_erase (Finset.mem_filter.mp hu).1
      have hvu_pos : 0 < y v u := (Finset.mem_filter.mp hu).2
      have huv0 : y u v = 0 := hy_ori v u huv.symm hvu_pos
      have hterm_v : A u v + c * y u v = 0 := by simp [A, huv0]
      have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hv_mem, hterm_v, zero_add]
      have hdisj' : Disjoint (Pset.erase u) Qset :=
        Disjoint.mono_left (Finset.erase_subset u Pset) hPQ_disj
      have hunion' : (Pset.erase u) ∪ Qset = (Finset.univ.erase u).erase v := by
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro (⟨hxu, hxP⟩ | hxQ)
          · exact ⟨Finset.ne_of_mem_erase (Finset.mem_filter.mp hxP).1, hxu⟩
          · have hxv : x ≠ v := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hxQ).1
            have hxu : x ≠ u := fun h => (Finset.mem_sdiff.mp hxQ).2 (h ▸ hu)
            exact ⟨hxv, hxu⟩
        · rintro ⟨hxv, hxu⟩
          have hxev : x ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩
          by_cases hxP : x ∈ Pset
          · exact Or.inl ⟨hxu, hxP⟩
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨hxev, hxP⟩)
      rw [← hunion', Finset.sum_union hdisj']
    -- Upper bound on `Pset × Pset`: `≤ ((1 + c) / 2) * |Pset|^2`.
    have hPP_le : ∑ u ∈ Pset, ∑ w ∈ Pset.erase u, (A u w + c * y u w) ≤
        ((1 + c) / 2) * (Pset.card : ℝ) ^ 2 := by
      let f : Fin n → Fin n → ℝ := fun u w => if u ≠ w then A u w + c * y u w else 0
      have heq : ∑ u ∈ Pset, ∑ w ∈ Pset.erase u, (A u w + c * y u w) =
          ∑ u ∈ Pset, ∑ w ∈ Pset, f u w := by
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [f]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext w; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
      have hswap : ∑ u ∈ Pset, ∑ w ∈ Pset, f w u = ∑ u ∈ Pset, ∑ w ∈ Pset, f u w := Finset.sum_comm
      have h2 : 2 * (∑ u ∈ Pset, ∑ w ∈ Pset, f u w) =
          ∑ u ∈ Pset, ∑ w ∈ Pset, (f u w + f w u) := by
        have : ∑ u ∈ Pset, ∑ w ∈ Pset, (f u w + f w u) =
            (∑ u ∈ Pset, ∑ w ∈ Pset, f u w) + ∑ u ∈ Pset, ∑ w ∈ Pset, f w u := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_add_distrib
        linarith only [this, hswap]
      have hpair : ∀ u ∈ Pset, ∀ w ∈ Pset, f u w + f w u ≤ 1 + c := by
        intro u _ w _
        by_cases huw : u = w
        · subst huw; simp [f]; linarith only [hc_pos]
        · have hf1 : f u w = A u w + c * y u w := by simp [f, huw]
          have hf2 : f w u = A w u + c * y w u := by simp [f, Ne.symm huw]
          rw [hf1, hf2]
          by_cases h1 : 0 < y u w
          · have h2 : y w u = 0 := hy_ori u w huw h1
            have hle1 : y u w ≤ 1 := (hy_le u w huw).trans (by linarith only [hα_pos])
            simp only [A, h1, h2, lt_self_iff_false, ↓reduceIte, mul_zero, add_zero]
            nlinarith only [hle1, hc_pos]
          · have h10 : y u w = 0 := le_antisymm (not_lt.mp h1) (hy_nn u w)
            by_cases h2 : 0 < y w u
            · have hle2 : y w u ≤ 1 := (hy_le w u (Ne.symm huw)).trans (by linarith only [hα_pos])
              simp only [A, h10, lt_self_iff_false, h2, ↓reduceIte, mul_zero, add_zero, zero_add]
              nlinarith only [hle2, hc_pos]
            · have h20 : y w u = 0 := le_antisymm (not_lt.mp h2) (hy_nn w u)
              simp only [A, h10, h20, lt_self_iff_false, ↓reduceIte, mul_zero, add_zero]
              linarith only [hc_pos]
      have hsum_le : ∑ u ∈ Pset, ∑ w ∈ Pset, (f u w + f w u) ≤ (1 + c) * (Pset.card : ℝ) ^ 2 := by
        calc ∑ u ∈ Pset, ∑ w ∈ Pset, (f u w + f w u)
            ≤ ∑ _u ∈ Pset, ∑ _w ∈ Pset, (1 + c) :=
              Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw => hpair u hu w hw
          _ = (1 + c) * (Pset.card : ℝ) ^ 2 := by simp [sq]; ring
      rw [heq]; linarith only [h2, hsum_le]
    -- Upper bound on `Pset × Qset`: pointwise `A u x + c * y u x ≤ α_env - β * (y v u + y x v)`!
    have hPQ_pt : ∀ u ∈ Pset, ∀ x ∈ Qset,
        A u x + c * y u x ≤ α_env - β * (y v u + y x v) := by
      intro u hu x hx
      have huv : u ≠ v := Finset.ne_of_mem_erase (Finset.mem_filter.mp hu).1
      have hvu_pos : 0 < y v u := (Finset.mem_filter.mp hu).2
      have hxv : x ≠ v := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hx).1
      have hux : u ≠ x := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hu)
      have hvx0 : y v x = 0 := by
        by_contra hne
        have hp : 0 < y v x := lt_of_le_of_ne (hy_nn v x) (Ne.symm hne)
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hp⟩)
      by_cases hux_pos : 0 < y u x
      · simp only [A, hux_pos, ↓reduceIte]
        by_cases hxv_pos : 0 < y x v
        · have htri := hy_tri v u x huv.symm hux hxv hvu_pos hux_pos hxv_pos
          have hyux_le : y u x ≤ 1 - (y v u + y x v) := by linarith only [htri]
          have h1m_nn : 0 ≤ 1 - (y v u + y x v) := by linarith only [hyux_le, hux_pos]
          dsimp only [α_env]
          nlinarith only [hyux_le, h1m_nn, hc_pos, hc_le_β]
        · have hxv0 : y x v = 0 := le_antisymm (not_lt.mp hxv_pos) (hy_nn x v)
          have hmon := hy_mon v u x hvu_pos hux_pos hvx0
          have hyux_le : y u x ≤ 1 - y v u := by linarith only [hmon]
          have h1m_nn : 0 ≤ 1 - y v u := by linarith only [hyux_le, hux_pos]
          rw [hxv0, add_zero]
          dsimp only [α_env]
          nlinarith only [hyux_le, h1m_nn, hc_pos, hc_le_β]
      · have hux0 : y u x = 0 := le_antisymm (not_lt.mp hux_pos) (hy_nn u x)
        simp only [A, hux0, lt_self_iff_false, ↓reduceIte, mul_zero, add_zero]
        have h1 : y v u ≤ 1 - α := hy_le v u huv.symm
        have h2 : y x v ≤ 1 - α := hy_le x v hxv
        nlinarith only [h1, h2, hβ_pos, h2β1mα]
    have hYout_P : ∑ u ∈ Pset, y v u = Yout v * ((n : ℝ) - 1) := by
      have h1 : ∑ u ∈ Pset, y v u = ∑ u ∈ Finset.univ.erase v, y v u := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
        by_contra hne
        have hp : 0 < y v u := lt_of_le_of_ne (hy_nn v u) (Ne.symm hne)
        exact hnot (Finset.mem_filter.mpr ⟨hu, hp⟩)
      dsimp only [Yout]; rw [h1, div_mul_cancel₀ _ (ne_of_gt hnm1_pos)]
    have hYin_Q : ∑ x ∈ Qset, y x v = Yin v * ((n : ℝ) - 1) := by
      have h1 : ∑ x ∈ Qset, y x v = ∑ x ∈ Finset.univ.erase v, y x v := by
        refine Finset.sum_subset Finset.sdiff_subset fun x hx hnot => ?_
        have hxP : x ∈ Pset := by
          by_contra hnotP; exact hnot (Finset.mem_sdiff.mpr ⟨hx, hnotP⟩)
        exact hy_ori v x (Ne.symm (Finset.ne_of_mem_erase hx)) (Finset.mem_filter.mp hxP).2
      dsimp only [Yin]; rw [h1, div_mul_cancel₀ _ (ne_of_gt hnm1_pos)]
    have hPQ_le : ∑ u ∈ Pset, ∑ x ∈ Qset, (A u x + c * y u x) ≤
        (α_env * p v * (1 - p v) - β * ((1 - p v) * Yout v + p v * Yin v)) * ((n : ℝ) - 1) ^ 2 := by
      calc ∑ u ∈ Pset, ∑ x ∈ Qset, (A u x + c * y u x)
          ≤ ∑ u ∈ Pset, ∑ x ∈ Qset, (α_env - β * (y v u + y x v)) :=
            Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun x hx => hPQ_pt u hu x hx
        _ = α_env * (Pset.card : ℝ) * (Qset.card : ℝ) -
            β * ((Qset.card : ℝ) * (∑ u ∈ Pset, y v u) + (Pset.card : ℝ) * (∑ x ∈ Qset, y x v)) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
              mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
        _ = (α_env * p v * (1 - p v) - β * ((1 - p v) * Yout v + p v * Yin v)) * ((n : ℝ) - 1) ^ 2 := by
            rw [hPcard_eq, hQcard_eq, hYout_P, hYin_Q]; ring
    -- Combine `P × P` and `P × Q`, divide by `(n - 1)^2 > 0`, and apply exact `(p - 1/2)^2` identity!
    have hmain_lt : τ_req * p v <
        ((1 + c) / 2) * (p v) ^ 2 + α_env * p v * (1 - p v) -
          β * ((1 - p v) * Yout v + p v * Yin v) := by
      have hsum_all : ∑ u ∈ Pset, ∑ j ∈ Finset.univ.erase u, (A u j + c * y u j) =
          (∑ u ∈ Pset, ∑ w ∈ Pset.erase u, (A u w + c * y u w)) +
          ∑ u ∈ Pset, ∑ x ∈ Qset, (A u x + c * y u x) := by
        rw [Finset.sum_congr rfl hsplit_u, Finset.sum_add_distrib]
      have hscaled : τ_req * p v * ((n : ℝ) - 1) ^ 2 <
          (((1 + c) / 2) * (p v) ^ 2 + α_env * p v * (1 - p v) -
            β * ((1 - p v) * Yout v + p v * Yin v)) * ((n : ℝ) - 1) ^ 2 := by
        have hlhs : τ_req * (Pset.card : ℝ) * ((n : ℝ) - 1) = τ_req * p v * ((n : ℝ) - 1) ^ 2 := by
          rw [hPcard_eq]; ring
        have hPP' : ((1 + c) / 2) * (Pset.card : ℝ) ^ 2 = ((1 + c) / 2) * (p v) ^ 2 * ((n : ℝ) - 1) ^ 2 := by
          rw [hPcard_eq]; ring
        linarith only [hsum_P_gt, hsum_all, hPP_le, hPQ_le, hlhs, hPP']
      have hsq_pos : 0 < ((n : ℝ) - 1) ^ 2 := sq_pos_of_pos hnm1_pos
      nlinarith only [hscaled, hsq_pos]
    have hYout_ge : (τ_req - p v) / c ≤ Yout v := by
      rw [div_le_iff₀ hc_pos]; linarith only [hrow_gt v]
    have hYdiff_ge : (2 * p v - 1) / γ ≤ Yin v - Yout v := by
      rw [div_le_iff₀ hγ_pos]; linarith only [hv_opt, hqv_le]
    have hcomb_Y : (τ_req - p v) / c + p v * ((2 * p v - 1) / γ) ≤
        (1 - p v) * Yout v + p v * Yin v := by
      have h1 : p v * ((2 * p v - 1) / γ) ≤ p v * (Yin v - Yout v) :=
        mul_le_mul_of_nonneg_left hYdiff_ge (le_of_lt hpv_pos)
      linarith only [hYout_ge, h1]
    have hβ_comb : β * ((1 - p v) * Yout v + p v * Yin v) ≥
        b_c * (τ_req - p v) + M * p v * (2 * p v - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hcomb_Y (le_of_lt hβ_pos)
      have hβγ : β * (p v * ((2 * p v - 1) / γ)) = M * p v * (2 * p v - 1) := by
        dsimp only [γ]; field_simp [ne_of_gt hβ_pos, ne_of_gt hM_pos]
      have hβc : β * ((τ_req - p v) / c) = b_c * (τ_req - p v) := by
        dsimp only [b_c]; ring
      linarith only [hmul, hβγ, hβc]
    have hquad_id : τ_half * (p v + b_c) -
        (((1 + c) / 2) * (p v) ^ 2 + α_env * p v * (1 - p v) + b_c * p v - M * p v * (2 * p v - 1)) =
        A_Q * (p v - 1 / 2) ^ 2 := by
      have hhalf_bc_pos : (0 : ℝ) < 1 / 2 + b_c := by linarith only [hbc_pos]
      have hτM : τ_half * (1 / 2 + b_c) = (1 + c) / 8 + α_env / 4 + b_c / 2 :=
        div_mul_cancel₀ _ (ne_of_gt hhalf_bc_pos)
      dsimp only [A_Q, M]
      linear_combination hτM
    have hAQ_sq : 0 ≤ A_Q * (p v - 1 / 2) ^ 2 := mul_nonneg hAQ_nn (sq_nonneg _)
    have hpbc_pos : 0 < p v + b_c := add_pos hpv_pos hbc_pos
    have hτ_cmp : τ_half * (p v + b_c) ≤ τ_req * (p v + b_c) :=
      mul_le_mul_of_nonneg_right hτ_le (le_of_lt hpbc_pos)
    linarith only [hmain_lt, hβ_comb, hquad_id, hAQ_sq, hτ_cmp]

omit [DecidableEq V] in
/-- **Self-Bootstrapped Explicit `κ(q) = (6q - 19) / (25q)` All-`q` Girth–Out-Degree Bound (`q ≥ 4`):**
Achieves asymptotic price-variance constant `κ(q) → 6 / 25 = 0.24` (`480×` Ai–Yi's `1/2000`),
yielding `r ≤ (2 / (q + 1) - 2 * (6q - 19) * (q - 1) / (25 * q * (q + 1)^2)) * |V|` for all `q ≥ 4`. -/
theorem girth_outDeg_selfBootstrap_kappa_bound [Nonempty V] (D : Digraph V) (r q : ℕ)
    (hr : 1 ≤ r) (hq : 4 ≤ q)
    (hdeg : ∀ v : V, r ≤ outDeg D v)
    (hgirth : ∀ c : List V, IsDirectedCycle D c → q + 1 ≤ c.length) :
    (r : ℝ) ≤ (2 / ((q : ℝ) + 1) -
      2 * ((6 * (q : ℝ) - 19) / (25 * (q : ℝ))) * ((q : ℝ) - 1) / ((q : ℝ) + 1) ^ 2) *
      (Fintype.card V : ℝ) := by
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let u : ℝ := (q : ℝ) - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hq_eq : (q : ℝ) = u + 4 := by dsimp only [u]; ring
  let κ : ℝ := (6 * (q : ℝ) - 19) / (25 * (q : ℝ))
  have hκ_nn : 0 ≤ κ := div_nonneg (by linarith) (by linarith)
  have hκ_le : κ ≤ 1 / 2 := by
    dsimp only [κ]; rw [div_le_iff₀ (by linarith : (0 : ℝ) < 25 * (q : ℝ))]; linarith
  -- Verify `M > 0`, `A_Q ≥ 0`, and `τ_half ≤ τ_req` via exact positive polynomials in `u = q - 4 ≥ 0`!
  let α : ℝ := 2 / ((q : ℝ) + 1)
  let c : ℝ := (1 / (1 - α) - κ) / (1 + κ * α)
  let β : ℝ := ((q : ℝ) + 1) / ((q : ℝ) - 3)
  let α_env : ℝ := 1 + β
  let b_c : ℝ := β / c
  let τ_half : ℝ := ((1 + c) / 8 + α_env / 4 + b_c / 2) / (1 / 2 + b_c)
  let τ_req : ℝ := (1 - (1 - α) * κ) / (1 + κ * α)
  let M : ℝ := (1 + c) / 2 + b_c - τ_half
  let A_Q : ℝ := α_env - (1 + c) / 2 + 2 * M
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hq3_pos : (0 : ℝ) < (q : ℝ) - 3 := by linarith
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have h1mα_pos : 0 < 1 - α := by dsimp only [α]; rw [sub_pos, div_lt_one hq1_pos]; linarith
  have h1ka_pos : 0 < 1 + κ * α := by
    have : 0 < α := div_pos (by norm_num) hq1_pos
    nlinarith only [hκ_nn, this]
  have hc_pos : 0 < c := by
    dsimp only [c]
    have hα_pos : 0 < α := div_pos (by norm_num) hq1_pos
    have hinv : (1 : ℝ) < 1 / (1 - α) := by rw [one_lt_div h1mα_pos]; linarith only [hα_pos]
    exact div_pos (by linarith only [hinv, hκ_le]) h1ka_pos
  have hbc_pos : 0 < b_c := div_pos (div_pos hq1_pos hq3_pos) hc_pos
  have hhalf_bc_pos : (0 : ℝ) < 1 / 2 + b_c := by linarith only [hbc_pos]
  -- Closed-form rational expressions in `u = q - 4 ≥ 0`!
  have hD1 : (0 : ℝ) < 19 * u ^ 2 + 202 * u + 485 := by positivity
  have hD2 : (0 : ℝ) < 25 * u ^ 2 + 237 * u + 510 := by positivity
  have hu1 : (0 : ℝ) < u + 1 := by linarith
  have hu3 : (0 : ℝ) < u + 3 := by linarith
  have hu4 : (0 : ℝ) < u + 4 := by linarith
  have hu5 : (0 : ℝ) < u + 5 := by linarith
  have hα_u : α = 2 / (u + 5) := by dsimp only [α]; rw [hq_eq]; congr 1; ring
  have h1mα_u : 1 - α = (u + 3) / (u + 5) := by rw [hα_u]; field_simp [ne_of_gt hu5]; ring
  have hκ_u : κ = (6 * u + 5) / (25 * (u + 4)) := by dsimp only [κ]; rw [hq_eq]; congr 1; ring
  have hβ_u : β = (u + 5) / (u + 1) := by dsimp only [β]; rw [hq_eq]; congr 1 <;> ring
  have hαenv_u : α_env = 2 * (u + 3) / (u + 1) := by
    dsimp only [α_env]; rw [hβ_u]; field_simp [ne_of_gt hu1]; ring
  have h1ka_u : 1 + κ * α = (25 * u ^ 2 + 237 * u + 510) / (25 * (u + 4) * (u + 5)) := by
    rw [hκ_u, hα_u]; field_simp [ne_of_gt hu4, ne_of_gt hu5]; ring
  have hc_eq : c = (u + 5) * (19 * u ^ 2 + 202 * u + 485) /
      ((u + 3) * (25 * u ^ 2 + 237 * u + 510)) := by
    dsimp only [c]; rw [h1ka_u, h1mα_u, hκ_u]
    field_simp [ne_of_gt hu3, ne_of_gt hu4, ne_of_gt hu5, ne_of_gt hD2]; ring
  have hbc_eq : b_c = (u + 3) * (25 * u ^ 2 + 237 * u + 510) /
      ((u + 1) * (19 * u ^ 2 + 202 * u + 485)) := by
    dsimp only [b_c]; rw [hβ_u, hc_eq]
    field_simp [ne_of_gt hu1, ne_of_gt hu3, ne_of_gt hu5, ne_of_gt hD1, ne_of_gt hD2]
  have hτ_req_eq : τ_req = (19 * u ^ 2 + 202 * u + 485) / (25 * u ^ 2 + 237 * u + 510) := by
    dsimp only [τ_req]; rw [h1ka_u, h1mα_u, hκ_u]
    field_simp [ne_of_gt hu4, ne_of_gt hu5, ne_of_gt hD2]; ring
  have hM_pos : 0 < M := by
    have hM_eq : M * (2 * (1 / 2 + b_c)) =
        (1 + c) * (1 / 2 + b_c) + 2 * b_c * (1 / 2 + b_c) - ((1 + c) / 4 + α_env / 2 + b_c) := by
      dsimp only [M, τ_half]; field_simp [ne_of_gt hhalf_bc_pos]; ring
    have hbc_ge1 : (1 : ℝ) ≤ b_c := by
      rw [hbc_eq, le_div_iff₀ (mul_pos hu1 hD1)]
      nlinarith only [hu, sq_nonneg u]
    have hα_lt_2bc : α_env / 2 < 2 * b_c := by
      rw [hαenv_u, hbc_eq, div_div, div_lt_iff₀ (by linarith : (0 : ℝ) < (u + 1) * 2)]
      have hrhs : 2 * ((u + 3) * (25 * u ^ 2 + 237 * u + 510) /
          ((u + 1) * (19 * u ^ 2 + 202 * u + 485))) * ((u + 1) * 2) =
          4 * (u + 3) * (25 * u ^ 2 + 237 * u + 510) / (19 * u ^ 2 + 202 * u + 485) := by
        field_simp [ne_of_gt hu1, ne_of_gt hD1]; ring
      rw [hrhs, lt_div_iff₀ hD1]
      nlinarith only [hu, sq_nonneg u]
    have hnum_pos : 0 < (1 + c) * (1 / 2 + b_c) + 2 * b_c * (1 / 2 + b_c) - ((1 + c) / 4 + α_env / 2 + b_c) := by
      nlinarith only [hbc_ge1, hα_lt_2bc, hc_pos]
    nlinarith only [hM_eq, hnum_pos, hhalf_bc_pos]
  have hAQ_nn : 0 ≤ A_Q := by
    have hα_ge : (2 : ℝ) ≤ α_env := by
      rw [hαenv_u, le_div_iff₀ hu1]; linarith only [hu]
    have hc_le : c ≤ 3 := by
      rw [hc_eq, div_le_iff₀ (mul_pos hu3 hD2)]
      nlinarith only [hu, sq_nonneg u]
    dsimp only [A_Q]
    nlinarith only [hα_ge, hc_le, hM_pos]
  have hτ_le : τ_half ≤ τ_req := by
    dsimp only [τ_half]
    rw [div_le_iff₀ hhalf_bc_pos]
    have hdiff_eq : τ_req * (1 / 2 + b_c) - ((1 + c) / 8 + α_env / 4 + b_c / 2) =
        (8 * u ^ 6 + 2397 * u ^ 5 + 39215 * u ^ 4 + 243200 * u ^ 3 +
          698556 * u ^ 2 + 918635 * u + 445525) /
          (8 * (u + 1) * (u + 3) * (19 * u ^ 2 + 202 * u + 485) * (25 * u ^ 2 + 237 * u + 510)) := by
      rw [hτ_req_eq, hc_eq, hbc_eq, hαenv_u]
      field_simp [ne_of_gt hu1, ne_of_gt hu3, ne_of_gt hD1, ne_of_gt hD2]
      ring
    have hpos : (0 : ℝ) ≤ (8 * u ^ 6 + 2397 * u ^ 5 + 39215 * u ^ 4 + 243200 * u ^ 3 +
        698556 * u ^ 2 + 918635 * u + 445525) /
        (8 * (u + 1) * (u + 3) * (19 * u ^ 2 + 202 * u + 485) * (25 * u ^ 2 + 237 * u + 510)) := by
      positivity
    linarith only [hdiff_eq, hpos]
  exact girth_outDeg_selfBootstrap_kernel_general D r q hr hq hdeg hgirth κ hκ_nn hκ_le hM_pos hAQ_nn hτ_le

omit [DecidableEq V] in
/-- **Universal All-`q` `38 / (25 q)` Girth–Out-Degree Bound (`25 * q * r ≤ 38 * |V|`, all `q ≥ 2`):**
For EVERY `q ≥ 2` and every nonempty finite loopless digraph `D` with girth `≥ q + 1` and
`δ^+(D) ≥ r`, `25 * q * r ≤ 38 * |V|` (equivalently `(r : ℝ) ≤ (38 / (25 * q)) * |V|`).
Combines oriented handshaking (`q = 2`), `c3Free_outDeg_two_fifths` (`q = 3`), and the
self-bootstrapped 1-vertex kernel (`q ≥ 4`). -/
theorem girth_outDeg_38_25_bound [Nonempty V] (D : Digraph V) (r q : ℕ)
    (hq : 2 ≤ q)
    (hdeg : ∀ v : V, r ≤ outDeg D v)
    (hgirth : ∀ c : List V, IsDirectedCycle D c → q + 1 ≤ c.length) :
    25 * q * r ≤ 38 * Fintype.card V := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
  by_cases hq2 : q = 2
  · subst hq2
    have hori : ∀ u v : V, D.adj u v → ¬ D.adj v u := fun u v huv hvu => by
      have hne : u ≠ v := fun h => D.loopless u (h ▸ huv)
      have := hgirth [u, v] ⟨List.cons_ne_nil _ _, by simp [hne], ⟨huv, trivial⟩, hvu⟩
      simp at this
    have h2e : 2 * (Fintype.card V * r) ≤ Fintype.card V * Fintype.card V := by
      have hsum : Fintype.card V * r ≤ ∑ u : V, outDeg D u := by
        calc Fintype.card V * r = ∑ _u : V, r := by simp
          _ ≤ ∑ u : V, outDeg D u := Finset.sum_le_sum fun u _ => hdeg u
      have hswap : ∑ u : V, outDeg D u = ∑ u : V, (Finset.univ.filter fun w => D.adj w u).card := by
        simp only [outDeg, Finset.card_filter]; exact Finset.sum_comm
      have h2 : 2 * ∑ u : V, outDeg D u =
          ∑ u : V, ∑ w : V, ((if D.adj u w then 1 else 0) + (if D.adj w u then 1 else 0)) := by
        have h1 : ∑ u : V, ∑ w : V, ((if D.adj u w then (1 : ℕ) else 0) + (if D.adj w u then 1 else 0)) =
            (∑ u : V, outDeg D u) + ∑ u : V, (Finset.univ.filter fun w => D.adj w u).card := by
          simp only [Finset.sum_add_distrib, outDeg, Finset.card_filter]
        omega
      have hle : ∑ u : V, ∑ w : V, ((if D.adj u w then 1 else 0) + (if D.adj w u then 1 else 0)) ≤
          Fintype.card V * Fintype.card V := by
        calc _ ≤ ∑ _u : V, ∑ _w : V, 1 := by
              refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
              by_cases h1 : D.adj u w
              · have h2' : ¬ D.adj w u := hori u w h1
                simp [h1, h2']
              · by_cases h2' : D.adj w u <;> simp [h1, h2']
          _ = Fintype.card V * Fintype.card V := by simp
      omega
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
    have h2r : 2 * r ≤ Fintype.card V := by
      have h1 : Fintype.card V * (2 * r) ≤ Fintype.card V * Fintype.card V := by
        linarith only [h2e]
      exact Nat.le_of_mul_le_mul_left h1 hcard_pos
    omega
  by_cases hq3 : q = 3
  · subst hq3
    have h := c3Free_outDeg_two_fifths D r hr hdeg hgirth
    omega
  have hq4_nat : 4 ≤ q := by omega
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4_nat
  let u : ℝ := (q : ℝ) - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hq_eq : (q : ℝ) = u + 4 := by dsimp only [u]; ring
  -- Choose exact `κ` so `2/(q+1) - 2*κ*(q-1)/(q+1)^2 = 38 / (25 * q)`!
  let κ : ℝ := ((q : ℝ) + 1) * (6 * (q : ℝ) - 19) / (25 * (q : ℝ) * ((q : ℝ) - 1))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hq3_pos : (0 : ℝ) < (q : ℝ) - 3 := by linarith
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hκ_nn : 0 ≤ κ := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hκ_le : κ ≤ 1 / 2 := by
    dsimp only [κ]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 25 * (q : ℝ) * ((q : ℝ) - 1))]
    nlinarith only [hq4]
  let α : ℝ := 2 / ((q : ℝ) + 1)
  let c : ℝ := (1 / (1 - α) - κ) / (1 + κ * α)
  let β : ℝ := ((q : ℝ) + 1) / ((q : ℝ) - 3)
  let α_env : ℝ := 1 + β
  let b_c : ℝ := β / c
  let τ_half : ℝ := ((1 + c) / 8 + α_env / 4 + b_c / 2) / (1 / 2 + b_c)
  let τ_req : ℝ := (1 - (1 - α) * κ) / (1 + κ * α)
  let M : ℝ := (1 + c) / 2 + b_c - τ_half
  let A_Q : ℝ := α_env - (1 + c) / 2 + 2 * M
  have h1mα_pos : 0 < 1 - α := by dsimp only [α]; rw [sub_pos, div_lt_one hq1_pos]; linarith
  have h1ka_pos : 0 < 1 + κ * α := by
    have : 0 < α := div_pos (by norm_num) hq1_pos; nlinarith only [hκ_nn, this]
  have hc_pos : 0 < c := by
    dsimp only [c]
    have hα_pos : 0 < α := div_pos (by norm_num) hq1_pos
    have hinv : (1 : ℝ) < 1 / (1 - α) := by rw [one_lt_div h1mα_pos]; linarith only [hα_pos]
    exact div_pos (by linarith only [hinv, hκ_le]) h1ka_pos
  have hbc_pos : 0 < b_c := div_pos (div_pos hq1_pos hq3_pos) hc_pos
  have hhalf_bc_pos : (0 : ℝ) < 1 / 2 + b_c := by linarith only [hbc_pos]
  have hu1 : (0 : ℝ) < u + 1 := by linarith
  have hu3 : (0 : ℝ) < u + 3 := by linarith
  have hu4 : (0 : ℝ) < u + 4 := by linarith
  have hu5 : (0 : ℝ) < u + 5 := by linarith
  have hD : (0 : ℝ) < 25 * u + 62 := by linarith
  have hα_u : α = 2 / (u + 5) := by dsimp only [α]; rw [hq_eq]; congr 1; ring
  have h1mα_u : 1 - α = (u + 3) / (u + 5) := by rw [hα_u]; field_simp [ne_of_gt hu5]; ring
  have hκ_u : κ = (u + 5) * (6 * u + 5) / (25 * (u + 4) * (u + 3)) := by
    dsimp only [κ]; rw [hq_eq]; congr 1 <;> ring
  have hβ_u : β = (u + 5) / (u + 1) := by dsimp only [β]; rw [hq_eq]; congr 1 <;> ring
  have hαenv_u : α_env = 2 * (u + 3) / (u + 1) := by
    dsimp only [α_env]; rw [hβ_u]; field_simp [ne_of_gt hu1]; ring
  have h1ka_u : 1 + κ * α = (u + 5) * (25 * u + 62) / (25 * (u + 3) * (u + 4)) := by
    rw [hκ_u, hα_u]; field_simp [ne_of_gt hu3, ne_of_gt hu4, ne_of_gt hu5]; ring
  have hc_eq : c = 19 * (u + 5) / (25 * u + 62) := by
    dsimp only [c]; rw [h1ka_u, h1mα_u, hκ_u]
    field_simp [ne_of_gt hu3, ne_of_gt hu4, ne_of_gt hu5, ne_of_gt hD]; ring
  have hbc_eq : b_c = (25 * u + 62) / (19 * (u + 1)) := by
    dsimp only [b_c]; rw [hβ_u, hc_eq]
    field_simp [ne_of_gt hu1, ne_of_gt hu5, ne_of_gt hD]
  have hτ_req_eq : τ_req = 19 * (u + 3) / (25 * u + 62) := by
    dsimp only [τ_req]; rw [h1ka_u, h1mα_u, hκ_u]
    field_simp [ne_of_gt hu3, ne_of_gt hu4, ne_of_gt hu5, ne_of_gt hD]; ring
  have hM_pos : 0 < M := by
    have hM_eq : M * (2 * (1 / 2 + b_c)) =
        (1 + c) * (1 / 2 + b_c) + 2 * b_c * (1 / 2 + b_c) - ((1 + c) / 4 + α_env / 2 + b_c) := by
      dsimp only [M, τ_half]; field_simp [ne_of_gt hhalf_bc_pos]; ring
    have hbc_ge1 : (1 : ℝ) ≤ b_c := by
      rw [hbc_eq, le_div_iff₀ (by positivity : (0 : ℝ) < 19 * (u + 1))]
      linarith only [hu]
    have h4bc_gt : α_env / 2 < 2 * b_c := by
      rw [hαenv_u, hbc_eq, div_div, div_lt_iff₀ (by linarith : (0 : ℝ) < (u + 1) * 2)]
      have hrhs : 2 * ((25 * u + 62) / (19 * (u + 1))) * ((u + 1) * 2) = 4 * (25 * u + 62) / 19 := by
        field_simp [ne_of_gt hu1]; ring
      rw [hrhs]
      linarith only [hu]
    have hnum_pos : 0 < (1 + c) * (1 / 2 + b_c) + 2 * b_c * (1 / 2 + b_c) - ((1 + c) / 4 + α_env / 2 + b_c) := by
      nlinarith only [hbc_ge1, h4bc_gt, hc_pos]
    nlinarith only [hM_eq, hnum_pos, hhalf_bc_pos]
  have hAQ_nn : 0 ≤ A_Q := by
    have hα_ge : (2 : ℝ) ≤ α_env := by
      rw [hαenv_u, le_div_iff₀ hu1]; linarith only [hu]
    have hc_le : c ≤ 3 := by
      rw [hc_eq, div_le_iff₀ hD]
      linarith only [hu]
    dsimp only [A_Q]
    nlinarith only [hα_ge, hc_le, hM_pos]
  have hτ_le : τ_half ≤ τ_req := by
    dsimp only [τ_half]
    rw [div_le_iff₀ hhalf_bc_pos]
    have hdiff_eq : τ_req * (1 / 2 + b_c) - ((1 + c) / 8 + α_env / 4 + b_c / 2) =
        (8 * (u - 2) ^ 2 + u + 77) / (152 * (u + 1) * (25 * u + 62)) := by
      rw [hτ_req_eq, hc_eq, hbc_eq, hαenv_u]
      field_simp [ne_of_gt hu1, ne_of_gt hD]
      ring
    have hpos : (0 : ℝ) ≤ (8 * (u - 2) ^ 2 + u + 77) / (152 * (u + 1) * (25 * u + 62)) := by
      positivity
    linarith only [hdiff_eq, hpos]
  have hmain := girth_outDeg_selfBootstrap_kernel_general D r q hr hq4_nat hdeg hgirth
    κ hκ_nn hκ_le hM_pos hAQ_nn hτ_le
  have hcoef_eq : 2 / ((q : ℝ) + 1) - 2 * κ * ((q : ℝ) - 1) / ((q : ℝ) + 1) ^ 2 =
      38 / (25 * (q : ℝ)) := by
    dsimp only [κ]
    field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos, ne_of_gt hqm1_pos]
    ring
  rw [hcoef_eq] at hmain
  have hmul : (25 : ℝ) * (q : ℝ) * (r : ℝ) ≤ (38 : ℝ) * (Fintype.card V : ℝ) := by
    have := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ 25 * (q : ℝ))
    have hrhs : 25 * (q : ℝ) * (38 / (25 * (q : ℝ)) * (Fintype.card V : ℝ)) =
        38 * (Fintype.card V : ℝ) := by
      field_simp [ne_of_gt hq_pos]
    linarith only [this, hrhs]
  exact_mod_cast hmul

end AiYiPriceVariance

end DATG.Core.CyclePacking
