/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.DPCG

/-!
# DATG.Core.CyclePacking — Directed Vertex Menger's Theorem & Sharp Fractional Cycle Packing

Pure, maximum-generality directed-connectivity and fractional directed-cycle packing engine
for Directed Arithmetic Tensor Geometry (DATG) — zero conjecture-specific specialization:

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

end DATG.Core.CyclePacking
