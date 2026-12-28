/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DegeneratePeeling

/-!
# DATG.Core.BackwardSeparator — Backward Separators, Two-Step Weight-and-Incidence Transfer, and All-`q` Diagonal Girth Bounds

Sovereign `DATG.Core` engine built directly on `DATG.Core.DegeneratePeeling` (zero
conjecture-specific specialization):

1. **Seed Balls & Row Restriction (`seedBall`, `restrictOut`):**
   - `seedBall G R 0 = ∅` and `seedBall G R (k + 1) = reachBall G k R`, with one-step
     expansion recurrence, monotonicity in radius/seed/digraph, exact invariance under clearing
     outgoing arcs outside a prefix (`seedBall_restrictOut_eq`), and exact equality
     `seedBall G (G.outN {c}) k = puncturedOutBall G c k` for `k ≤ q` under `QFree G q`.
2. **Inclusive Backward Layers & Small-Set Source Existence (`backBall`, `backLayer`):**
   - Inclusive backward balls `backBall G X c h` and layers `backLayer G X c h` inside `X`,
     exact equivalence with `ReachInOn G X`, disjoint layer decomposition, and source existence
     on every nonempty subset of cardinality at most `q` (`exists_source_of_card_le_q`).
3. **Weight-and-Incidence Transfer Operator (`transferGraph`, `transferWeight`):**
   - Erasing all arcs incident to `u`, adding `a → z` for every old parent `a ≠ z` of `u`, and
     transferring `w u` onto `z` while resetting `u` to weight `1`.
   - Exact 4-case weighted out-degree comparison (`wOutDeg_transfer_cases`), out-weight
     monotonicity (`wOutDeg_le_transfer`), total-mass preservation on `Y \ {u}`, seed-ball
     non-expansion (`seedBall_transfer_subset`), and the two-step girth-preservation theorem
     (`qFree_transfer_of_single_entry`).
4. **Master Local Backward-Separator Theorem & Headline All-`q` Diagonal Bounds (`0 < δ ≤ q`):**
   - `realWeighted_local_seedBall_diagonal_allQ` for ALL `q ≥ 1`, real `0 < δ ≤ q`, and
     arbitrary real weights `w v ≥ 1` (unbounded `w_max`).
   - `realWeighted_diagonal_ball_growth_allQ`, `realWeighted_diagonal_order_secondMoment_allQ`,
     and `realWeighted_diagonal_order_add_one_allQ` for ALL `q ≥ 1`.
   - Unweighted specializations `girth_diagonal_ball_growth_allQ`, `girth_diagonal_order_allQ`,
     and sharp layered-power pullback `layered_power_sharp_ball_bound_allS` for ALL `q / t ≥ 1`.
-/

namespace DATG.Core.BackwardSeparator

open Finset
open scoped BigOperators Classical
open DATG.Core.Coverage DATG.Core.GaloisResidual DATG.Core.LayeredGirth
open DATG.Core.DegeneratePeeling

/-! ## Section 1: Seed Balls and Row Restriction -/

section SeedBalls

variable {V : Type*}

/-- Row restriction `restrictOut G S`: retains outgoing arcs from `u ∈ S` and clears all
outgoing arcs from vertices outside `S`. -/
def restrictOut (G : Digraph V) (S : Finset V) : Digraph V where
  adj u v := u ∈ S ∧ G.adj u v
  loopless u h := G.loopless u h.2

lemma restrictOut_subdigraph (G : Digraph V) (S : Finset V) :
    Subdigraph (restrictOut G S) G :=
  fun _ _ h => h.2

lemma qFree_restrictOut {G : Digraph V} {q : ℕ} (hQ : QFree G q) (S : Finset V) :
    QFree (restrictOut G S) q :=
  qFree_mono (restrictOut_subdigraph G S) hQ

lemma restrictOut_outN_of_mem [Fintype V] (G : Digraph V) (S : Finset V) {u : V} (hu : u ∈ S) :
    (restrictOut G S).outN {u} = G.outN {u} := by
  ext y
  simp [Digraph.mem_outN, restrictOut, hu]

lemma restrictOut_wOutDeg_of_mem [Fintype V] (G : Digraph V) (S : Finset V) (w : V → ℝ)
    {u : V} (hu : u ∈ S) :
    wOutDeg (restrictOut G S) w u = wOutDeg G w u := by
  unfold wOutDeg
  rw [restrictOut_outN_of_mem G S hu]

/-- Positive `k`-step ball from seed set `R`: `seedBall G R 0 = ∅`,
`seedBall G R (k + 1) = reachBall G k R`. -/
noncomputable def seedBall [Fintype V] (G : Digraph V) (R : Finset V) : ℕ → Finset V
  | 0 => ∅
  | k + 1 => reachBall G k R

@[simp]
lemma seedBall_zero [Fintype V] (G : Digraph V) (R : Finset V) :
    seedBall G R 0 = ∅ := rfl

lemma seedBall_succ [Fintype V] (G : Digraph V) (R : Finset V) (k : ℕ) :
    seedBall G R (k + 1) = reachBall G k R := rfl

lemma mem_seedBall_succ [Fintype V] {G : Digraph V} {R : Finset V} {k : ℕ} {y : V} :
    y ∈ seedBall G R (k + 1) ↔ ∃ x ∈ R, ReachLe G k x y := by
  simp [seedBall]

@[simp]
lemma seedBall_one [Fintype V] (G : Digraph V) (R : Finset V) :
    seedBall G R 1 = R := by
  ext y
  simp only [seedBall, mem_reachBall, ReachLe]
  constructor
  · rintro ⟨x, hx, m, hm, hwalk⟩
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    change x = y at hwalk
    exact hwalk ▸ hx
  · intro hy
    exact ⟨y, hy, 0, le_rfl, rfl⟩

lemma seedBall_mono_radius [Fintype V] (G : Digraph V) (R : Finset V) {a b : ℕ} (hab : a ≤ b) :
    seedBall G R a ⊆ seedBall G R b := by
  cases a with
  | zero => exact Finset.empty_subset _
  | succ a' =>
    cases b with
    | zero => omega
    | succ b' =>
      intro y hy
      rcases mem_seedBall_succ.1 hy with ⟨x, hx, m, hm, hwalk⟩
      exact mem_seedBall_succ.2 ⟨x, hx, m, le_trans hm (by omega), hwalk⟩

lemma seedBall_mono_seed [Fintype V] (G : Digraph V) {R₁ R₂ : Finset V} (h : R₁ ⊆ R₂) (k : ℕ) :
    seedBall G R₁ k ⊆ seedBall G R₂ k := by
  cases k with
  | zero => exact Subset.rfl
  | succ k' => exact reachBall_mono G k' h

lemma seedBall_mono_graph [Fintype V] {G₁ G₂ : Digraph V} (h : Subdigraph G₁ G₂)
    (R : Finset V) (k : ℕ) :
    seedBall G₁ R k ⊆ seedBall G₂ R k := by
  cases k with
  | zero => exact Subset.rfl
  | succ k' =>
    intro y hy
    rcases mem_seedBall_succ.1 hy with ⟨x, hx, hrl⟩
    exact mem_seedBall_succ.2 ⟨x, hx, reachLe_mono h hrl⟩

lemma subset_seedBall_of_pos [Fintype V] (G : Digraph V) (R : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    R ⊆ seedBall G R k := by
  simpa [seedBall_one] using seedBall_mono_radius G R hk

/-- One-step expansion recurrence for positive seed balls (`k + 2`). -/
lemma seedBall_succ_succ [Fintype V] (G : Digraph V) (R : Finset V) (k : ℕ) :
    seedBall G R (k + 2) = seedBall G R (k + 1) ∪ G.outN (seedBall G R (k + 1)) := by
  ext y
  simp only [Finset.mem_union, Digraph.mem_outN, mem_seedBall_succ, ReachLe]
  constructor
  · rintro ⟨x, hx, m, hm, hwalk⟩
    by_cases hmk : m ≤ k
    · exact Or.inl ⟨x, hx, m, hmk, hwalk⟩
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      rcases (hasDirWalk_succ_iff_snoc G x y k).1 hwalk with ⟨z, hxz, hzy⟩
      exact Or.inr ⟨z, ⟨x, hx, k, le_rfl, hxz⟩, hzy⟩
  · rintro (⟨x, hx, m, hm, hwalk⟩ | ⟨z, ⟨x, hx, m, hm, hxz⟩, hzy⟩)
    · exact ⟨x, hx, m, le_trans hm (Nat.le_succ k), hwalk⟩
    · exact ⟨x, hx, m + 1, Nat.succ_le_succ hm, hasDirWalk_snoc G hxz hzy⟩

lemma outN_subset_seedBall_succ [Fintype V] (G : Digraph V) (R : Finset V) {k : ℕ} (hk : 1 ≤ k)
    {x : V} (hx : x ∈ seedBall G R k) :
    G.outN {x} ⊆ seedBall G R (k + 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [seedBall_succ_succ]
  intro y hy
  rcases G.mem_outN.1 hy with ⟨z, hz, hzy⟩
  rw [Finset.mem_singleton] at hz
  subst hz
  exact Finset.mem_union_right _ (G.mem_outN.2 ⟨z, hx, hzy⟩)

lemma seedBall_outN_subset_seedBall_succ [Fintype V] (G : Digraph V) (R : Finset V) (k : ℕ) :
    seedBall G (G.outN R) k ⊆ seedBall G R (k + 1) := by
  cases k with
  | zero => exact Finset.empty_subset _
  | succ k' =>
    intro y hy
    rcases mem_seedBall_succ.1 hy with ⟨z, hz, m, hm, hzy⟩
    rcases G.mem_outN.1 hz with ⟨x, hxR, hxz⟩
    exact mem_seedBall_succ.2 ⟨x, hxR, m + 1, Nat.succ_le_succ hm, ⟨z, hxz, hzy⟩⟩

lemma seedBall_outN_pt_subset [Fintype V] (G : Digraph V) {R : Finset V} {c : V} (hc : c ∈ R)
    (k : ℕ) :
    seedBall G (G.outN {c}) k ⊆ seedBall G R (k + 1) := by
  refine Subset.trans (seedBall_mono_seed G ?_ k) (seedBall_outN_subset_seedBall_succ G R k)
  intro y hy
  rcases G.mem_outN.1 hy with ⟨z, hz, hzy⟩
  rw [Finset.mem_singleton] at hz
  exact G.mem_outN.2 ⟨c, hc, hz ▸ hzy⟩

/-- Exact equality `seedBall G (G.outN {c}) k = puncturedOutBall G c k` for `k ≤ q` under
`QFree G q`. -/
lemma seedBall_outN_eq_puncturedOutBall [Fintype V] {G : Digraph V} {q : ℕ}
    (hQ : QFree G q) (c : V) {k : ℕ} (hkq : k ≤ q) :
    seedBall G (G.outN {c}) k = puncturedOutBall G c k := by
  cases k with
  | zero =>
    rw [seedBall_zero, puncturedOutBall_zero]
  | succ k' =>
    ext y
    rw [mem_seedBall_succ, mem_puncturedOutBall, mem_outBall, dirDist_le_coe_iff]
    constructor
    · rintro ⟨z, hz, m, hm, hzy⟩
      rcases G.mem_outN.1 hz with ⟨u, hu, huz⟩
      rw [Finset.mem_singleton] at hu
      have hcz : G.adj c z := hu ▸ huz
      have hwalk : ReachIn G (m + 1) c y := ⟨z, hcz, hzy⟩
      refine ⟨⟨m + 1, Nat.succ_le_succ hm, hwalk⟩, ?_⟩
      rintro rfl
      exact hQ (m + 1) (by omega) (by omega) ⟨y, hwalk⟩
    · rintro ⟨⟨r, hr, hwalk⟩, hne⟩
      cases r with
      | zero => exact absurd hwalk.symm hne
      | succ r' =>
        rcases hwalk with ⟨z, hcz, hzy⟩
        exact ⟨z, G.mem_outN.2 ⟨c, Finset.mem_singleton_self c, hcz⟩, r', by omega, hzy⟩

/-- Clearing all outgoing arcs outside a superset `S` of `seedBall G R k` preserves every seed
ball through radius `k + 1`. -/
lemma seedBall_restrictOut_eq [Fintype V] (G : Digraph V) (R S : Finset V) {k : ℕ}
    (hS : seedBall G R k ⊆ S) :
    ∀ r : ℕ, r ≤ k + 1 → seedBall (restrictOut G S) R r = seedBall G R r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r' ih =>
    intro hr
    cases r' with
    | zero => simp [seedBall_one]
    | succ r'' =>
      have hprev := ih (by omega)
      rw [seedBall_succ_succ, seedBall_succ_succ, hprev]
      congr 1
      ext y
      simp only [Digraph.mem_outN, restrictOut]
      constructor
      · rintro ⟨x, hx, _, hxy⟩
        exact ⟨x, hx, hxy⟩
      · rintro ⟨x, hx, hxy⟩
        have hxS : x ∈ S := hS (seedBall_mono_radius G R (by omega) hx)
        exact ⟨x, hx, hxS, hxy⟩

/-- Every nonseed vertex in `seedBall G R k` has an in-neighbor inside `seedBall G R k`. -/
lemma exists_parent_in_seedBall_of_notMem [Fintype V] {G : Digraph V} {R : Finset V} {k : ℕ}
    {v : V} (hv : v ∈ seedBall G R k) (hvR : v ∉ R) :
    ∃ p ∈ seedBall G R k, G.adj p v := by
  cases k with
  | zero => exact absurd hv (Finset.notMem_empty v)
  | succ k' =>
    rcases mem_seedBall_succ.1 hv with ⟨x, hxR, m, hm, hwalk⟩
    cases m with
    | zero =>
      change x = v at hwalk
      exact absurd (hwalk ▸ hxR) hvR
    | succ m' =>
      rcases (hasDirWalk_succ_iff_snoc G x v m').1 hwalk with ⟨p, hxp, hpv⟩
      exact ⟨p, mem_seedBall_succ.2 ⟨x, hxR, m', by omega, hxp⟩, hpv⟩

end SeedBalls

/-! ## Section 2: Inclusive Backward Layers and Small-Set Source Existence -/

section BackwardLayers

variable {V : Type*} [Fintype V]

/-- Every nonempty vertex subset of cardinality at most `q` in a `QFree G q` digraph contains a
source (a vertex with no in-neighbor inside the subset). -/
lemma exists_source_of_card_le_q {G : Digraph V} {q : ℕ} (hQ : QFree G q)
    {S : Finset V} (hne : S.Nonempty) (hcard : S.card ≤ q) :
    ∃ y ∈ S, ∀ x ∈ S, ¬ G.adj x y := by
  by_contra hno
  push Not at hno
  have : Nonempty {v : V // v ∈ S} := hne.to_subtype
  have hSF : (G.induce S).op.SinkFree := by
    intro ⟨y, hy⟩
    rcases hno y hy with ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, hxy⟩
  have hQop : QFree (G.induce S).op q := (qFree_op_iff (G.induce S) q).2 (qFree_induce hQ S)
  have hlt := qFree_lt_card_of_sinkFree (G.induce S).op hSF hQop
  rw [Fintype.card_coe] at hlt
  omega

/-- Inclusive backward ball of radius `h` inside `X` anchored at `c`. -/
noncomputable def backBall (G : Digraph V) (X : Finset V) (c : V) : ℕ → Finset V
  | 0 => if c ∈ X then {c} else ∅
  | h + 1 => backBall G X c h ∪ (G.inN (backBall G X c h) ∩ X)

/-- `h`-th backward layer inside `X` anchored at `c`. -/
noncomputable def backLayer (G : Digraph V) (X : Finset V) (c : V) : ℕ → Finset V
  | 0 => backBall G X c 0
  | h + 1 => backBall G X c (h + 1) \ backBall G X c h

lemma backBall_subset (G : Digraph V) (X : Finset V) (c : V) (h : ℕ) :
    backBall G X c h ⊆ X := by
  induction h with
  | zero =>
    unfold backBall
    split_ifs with hc
    · exact Finset.singleton_subset_iff.2 hc
    · exact Finset.empty_subset _
  | succ h ih =>
    unfold backBall
    exact Finset.union_subset ih Finset.inter_subset_right

lemma backBall_mono (G : Digraph V) (X : Finset V) (c : V) {a b : ℕ} (hab : a ≤ b) :
    backBall G X c a ⊆ backBall G X c b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; exact Subset.rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Subset.rfl
    · exact Subset.trans (ih (Nat.lt_succ_iff.1 hlt)) Finset.subset_union_left

lemma mem_backBall_zero {G : Digraph V} {X : Finset V} {c x : V} :
    x ∈ backBall G X c 0 ↔ c ∈ X ∧ x = c := by
  unfold backBall
  split_ifs with hc
  · simp [hc]
  · simp [hc]

lemma mem_backBall_of_mem_X {G : Digraph V} {X : Finset V} {c : V} (hc : c ∈ X) (h : ℕ) :
    c ∈ backBall G X c h :=
  backBall_mono G X c (Nat.zero_le h) (mem_backBall_zero.2 ⟨hc, rfl⟩)

lemma mem_backBall_succ_of_adj {G : Digraph V} {X : Finset V} {c x y : V} {h : ℕ}
    (hx : x ∈ X) (hy : y ∈ backBall G X c h) (hxy : G.adj x y) :
    x ∈ backBall G X c (h + 1) := by
  unfold backBall
  exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨G.mem_inN.2 ⟨y, hy, hxy⟩, hx⟩)

omit [Fintype V] in
lemma reachInOn_to_reachIn {G : Digraph V} {X : Finset V} {r : ℕ} {x y : V}
    (h : ReachInOn G X r x y) : ReachIn G r x y := by
  induction r generalizing x with
  | zero => exact h.2
  | succ r ih =>
    rcases h with ⟨_, w, hxw, hwy⟩
    exact ⟨w, hxw, ih hwy⟩

lemma backBall_mem_iff_reachInOn {G : Digraph V} {X : Finset V} {c x : V} {h : ℕ} :
    x ∈ backBall G X c h ↔ ∃ r ≤ h, ReachInOn G X r x c := by
  induction h generalizing x with
  | zero =>
    rw [mem_backBall_zero]
    constructor
    · rintro ⟨hc, rfl⟩
      exact ⟨0, le_rfl, hc, rfl⟩
    · rintro ⟨r, hr, hwalk⟩
      have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst hr0
      rcases hwalk with ⟨hx, rfl⟩
      exact ⟨hx, rfl⟩
  | succ h ih =>
    unfold backBall
    rw [Finset.mem_union, Finset.mem_inter, G.mem_inN]
    constructor
    · rintro (hprev | ⟨⟨y, hy, hxy⟩, hx⟩)
      · rcases (ih (x := x)).1 hprev with ⟨r, hr, hwalk⟩
        exact ⟨r, le_trans hr (Nat.le_succ h), hwalk⟩
      · rcases (ih (x := y)).1 hy with ⟨r, hr, hwalk⟩
        exact ⟨r + 1, Nat.succ_le_succ hr, hx, y, hxy, hwalk⟩
    · rintro ⟨r, hr, hwalk⟩
      cases r with
      | zero =>
        exact Or.inl ((ih (x := x)).2 ⟨0, Nat.zero_le h, hwalk⟩)
      | succ r' =>
        rcases hwalk with ⟨hx, y, hxy, hyc⟩
        exact Or.inr ⟨⟨y, (ih (x := y)).2 ⟨r', by omega, hyc⟩, hxy⟩, hx⟩

lemma backBall_succ_eq_union_backLayer (G : Digraph V) (X : Finset V) (c : V) (h : ℕ) :
    backBall G X c (h + 1) = backBall G X c h ∪ backLayer G X c (h + 1) := by
  unfold backLayer
  exact (Finset.union_sdiff_of_subset (backBall_mono G X c (Nat.le_succ h))).symm

lemma disjoint_backBall_backLayer_succ (G : Digraph V) (X : Finset V) (c : V) (h : ℕ) :
    Disjoint (backBall G X c h) (backLayer G X c (h + 1)) := by
  unfold backLayer
  exact disjoint_sdiff_self_right

lemma card_backBall_succ (G : Digraph V) (X : Finset V) (c : V) (h : ℕ) :
    (backBall G X c (h + 1)).card =
      (backBall G X c h).card + (backLayer G X c (h + 1)).card := by
  rw [backBall_succ_eq_union_backLayer,
    Finset.card_union_of_disjoint (disjoint_backBall_backLayer_succ G X c h)]

lemma card_backBall_eq_sum_backLayer (G : Digraph V) (X : Finset V) (c : V) (h : ℕ) :
    (backBall G X c h).card = ∑ r ∈ Finset.range (h + 1), (backLayer G X c r).card := by
  induction h with
  | zero => simp [backLayer]
  | succ h ih =>
    rw [Finset.sum_range_succ, ← ih, card_backBall_succ]

lemma backLayer_succ_nonempty {G : Digraph V} {q : ℕ} (hQ : QFree G q)
    {X : Finset V} {c : V} (hc : c ∈ X)
    (hpred : ∀ v ∈ X, ∃ u ∈ X, G.adj u v)
    {h : ℕ} (hcard : (backBall G X c h).card ≤ q) :
    (backLayer G X c (h + 1)).Nonempty := by
  have hne : (backBall G X c h).Nonempty := ⟨c, mem_backBall_of_mem_X hc h⟩
  rcases exists_source_of_card_le_q hQ hne hcard with ⟨v, hvB, hvsrc⟩
  rcases hpred v (backBall_subset G X c h hvB) with ⟨u, huX, huv⟩
  refine ⟨u, Finset.mem_sdiff.2 ⟨mem_backBall_succ_of_adj huX hvB huv, ?_⟩⟩
  intro huB
  exact hvsrc u huB huv

lemma disjoint_backBall_puncturedOutBall {G : Digraph V} {q : ℕ} (hQ : QFree G q)
    {X : Finset V} {c : V} {h k : ℕ} (hhk : h + k ≤ q) :
    Disjoint (backBall G X c h) (puncturedOutBall G c k) := by
  rw [Finset.disjoint_left]
  intro x hxB hxH
  rcases backBall_mem_iff_reachInOn.1 hxB with ⟨r₁, hr₁, hxc⟩
  rcases mem_puncturedOutBall.1 hxH with ⟨hxball, hne⟩
  rw [mem_outBall, dirDist_le_coe_iff] at hxball
  rcases hxball with ⟨r₂, hr₂, hcx⟩
  cases r₂ with
  | zero =>
    change c = x at hcx
    exact hne hcx.symm
  | succ r₂' =>
    have hcyc : ReachIn G (r₂' + 1 + r₁) c c :=
      reachIn_trans hcx (reachInOn_to_reachIn hxc)
    exact hQ (r₂' + 1 + r₁) (by omega) (by omega) ⟨c, hcyc⟩

end BackwardLayers

/-! ## Section 3: Weight-and-Incidence Transfer Operator and Two-Step Girth Preservation -/

section Transfer

variable {V : Type*}

/-- Weight-and-incidence transfer digraph `transferGraph G u z`: erases all arcs incident to `u`,
keeps all other arcs of `G`, and adds `a → z` for every old parent `a ≠ z` of `u`. -/
def transferGraph (G : Digraph V) (u z : V) : Digraph V where
  adj a b := a ≠ u ∧ b ≠ u ∧ (G.adj a b ∨ (b = z ∧ a ≠ z ∧ G.adj a u))
  loopless a h := by
    rcases h with ⟨_, _, hadj | ⟨rfl, hne, _⟩⟩
    · exact G.loopless a hadj
    · exact hne rfl

/-- Weight transfer `transferWeight w u z`: moves `w u` onto `z` and resets `u` to weight `1`. -/
noncomputable def transferWeight (w : V → ℝ) (u z : V) (x : V) : ℝ :=
  if x = z then w z + w u else if x = u then 1 else w x

lemma one_le_transferWeight {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) (u z x : V) :
    (1 : ℝ) ≤ transferWeight w u z x := by
  unfold transferWeight
  split_ifs
  · linarith [hw z, hw u]
  · exact le_rfl
  · exact hw x

lemma transferWeight_ge_of_ne {w : V → ℝ} (hw : ∀ v, (0 : ℝ) ≤ w v) {u z x : V} (hx : x ≠ u) :
    w x ≤ transferWeight w u z x := by
  by_cases hxz : x = z
  · subst hxz
    simp only [transferWeight, ↓reduceIte]
    linarith [hw u]
  · simp [transferWeight, hxz, hx]

lemma transferGraph_no_in {G : Digraph V} {u z a : V} :
    ¬ (transferGraph G u z).adj a u :=
  fun h => h.2.1 rfl

lemma transferGraph_no_out {G : Digraph V} {u z b : V} :
    ¬ (transferGraph G u z).adj u b :=
  fun h => h.1 rfl

lemma transferGraph_adj_iff_of_ne {G : Digraph V} {u z a b : V}
    (hzu : ¬ G.adj z u) (ha : a ≠ u) (hb : b ≠ u) :
    (transferGraph G u z).adj a b ↔ G.adj a b ∨ (b = z ∧ G.adj a u) := by
  simp only [transferGraph, ha, hb, ne_eq, not_false_eq_true, true_and]
  constructor
  · rintro (h | ⟨rfl, _, hau⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, hau⟩
  · rintro (h | ⟨rfl, hau⟩)
    · exact Or.inl h
    · refine Or.inr ⟨rfl, ?_, hau⟩
      rintro rfl
      exact hzu hau

lemma transferGraph_subdigraph_of_parents {G : Digraph V} {u z : V}
    (hpar : ∀ a : V, G.adj a u → G.adj a z) :
    Subdigraph (transferGraph G u z) G := by
  intro a b hab
  rcases hab with ⟨_, _, h | ⟨rfl, _, hau⟩⟩
  · exact h
  · exact hpar a hau

/-- Exact 4-case weighted out-degree comparison under `transferGraph` / `transferWeight`. -/
lemma wOutDeg_transfer_cases [Fintype V] (G : Digraph V) (w : V → ℝ) {u z x : V}
    (huz : u ≠ z) (hzu : ¬ G.adj z u) (hx : x ≠ u) :
    wOutDeg (transferGraph G u z) (transferWeight w u z) x =
      wOutDeg G w x +
        (if G.adj x u ∧ ¬ G.adj x z then w z else 0) +
        (if ¬ G.adj x u ∧ G.adj x z then w u else 0) := by
  let f₁ : V → ℝ := fun y =>
    if (transferGraph G u z).adj x y then transferWeight w u z y else 0
  let f₀ : V → ℝ := fun y => if G.adj x y then w y else 0
  have h1 : wOutDeg (transferGraph G u z) (transferWeight w u z) x = ∑ y : V, f₁ y := by
    unfold wOutDeg wSet
    rw [← Finset.sum_filter]
    congr 1
    ext y
    simp [Digraph.mem_outN]
  have h0 : wOutDeg G w x = ∑ y : V, f₀ y := by
    unfold wOutDeg wSet
    rw [← Finset.sum_filter]
    congr 1
    ext y
    simp [Digraph.mem_outN]
  rw [h1, h0]
  have hu_mem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
  have hz_mem : z ∈ (Finset.univ : Finset V).erase u :=
    Finset.mem_erase.2 ⟨huz.symm, Finset.mem_univ z⟩
  have hsum1 : ∑ y : V, f₁ y = f₁ u + f₁ z + ∑ y ∈ ((Finset.univ : Finset V).erase u).erase z, f₁ y := by
    rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hz_mem, add_assoc]
  have hsum0 : ∑ y : V, f₀ y = f₀ u + f₀ z + ∑ y ∈ ((Finset.univ : Finset V).erase u).erase z, f₀ y := by
    rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hz_mem, add_assoc]
  have hrest :
      ∑ y ∈ ((Finset.univ : Finset V).erase u).erase z, f₁ y =
        ∑ y ∈ ((Finset.univ : Finset V).erase u).erase z, f₀ y := by
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyz : y ≠ z := (Finset.mem_erase.1 hy).1
    have hyu : y ≠ u := (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).1
    dsimp only [f₁, f₀, transferWeight]
    rw [transferGraph_adj_iff_of_ne hzu hx hyu]
    simp [hyz, hyu]
  rw [hsum1, hsum0, hrest]
  have hf1u : f₁ u = 0 := by simp [f₁, transferGraph_no_in]
  have hf1z : f₁ z = if G.adj x z ∨ G.adj x u then w z + w u else 0 := by
    dsimp only [f₁, transferWeight]
    rw [transferGraph_adj_iff_of_ne hzu hx huz.symm]
    simp
  rw [hf1u, hf1z]
  dsimp only [f₀]
  by_cases hxu : G.adj x u <;> by_cases hxz : G.adj x z <;> simp [hxu, hxz] <;> ring

lemma wOutDeg_le_transfer [Fintype V] (G : Digraph V) {w : V → ℝ}
    (hw : ∀ v, (0 : ℝ) ≤ w v) {u z x : V}
    (huz : u ≠ z) (hzu : ¬ G.adj z u) (hx : x ≠ u) :
    wOutDeg G w x ≤ wOutDeg (transferGraph G u z) (transferWeight w u z) x := by
  rw [wOutDeg_transfer_cases G w huz hzu hx]
  have h1 : 0 ≤ if G.adj x u ∧ ¬ G.adj x z then w z else 0 := by
    split_ifs
    · exact hw z
    · exact le_rfl
  have h2 : 0 ≤ if ¬ G.adj x u ∧ G.adj x z then w u else 0 := by
    split_ifs
    · exact hw u
    · exact le_rfl
  linarith

lemma wSet_transfer_erase_eq [Fintype V] (w : V → ℝ) {Y : Finset V} {u z : V}
    (hu : u ∈ Y) (hz : z ∈ Y) (huz : u ≠ z) :
    wSet (transferWeight w u z) (Y.erase u) = wSet w Y := by
  unfold wSet
  have hz' : z ∈ Y.erase u := Finset.mem_erase.2 ⟨huz.symm, hz⟩
  rw [← Finset.add_sum_erase _ _ hz']
  have hrest :
      ∑ y ∈ (Y.erase u).erase z, transferWeight w u z y =
        ∑ y ∈ (Y.erase u).erase z, w y := by
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyz : y ≠ z := (Finset.mem_erase.1 hy).1
    have hyu : y ≠ u := (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).1
    simp [transferWeight, hyz, hyu]
  rw [hrest]
  have hwz : transferWeight w u z z = w z + w u := by simp [transferWeight]
  rw [hwz]
  have hY : ∑ y ∈ Y, w y = w u + (w z + ∑ y ∈ (Y.erase u).erase z, w y) := by
    rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ hz']
  linarith

lemma notMem_seedBall_transfer [Fintype V] (G : Digraph V) {R : Finset V} {u z : V}
    (huR : u ∉ R) (k : ℕ) :
    u ∉ seedBall (transferGraph G u z) R k := by
  induction k with
  | zero => exact Finset.notMem_empty u
  | succ k ih =>
    cases k with
    | zero => simpa [seedBall_one] using huR
    | succ k' =>
      rw [seedBall_succ_succ, Finset.mem_union]
      rintro (hprev | hout)
      · exact ih hprev
      · rcases (transferGraph G u z).mem_outN.1 hout with ⟨a, _, hau⟩
        exact transferGraph_no_in hau

/-- If `z ∈ seedBall G R 2`, every seed ball of `transferGraph G u z` is contained in the
corresponding old seed ball of `G`. -/
lemma seedBall_transfer_subset [Fintype V] (G : Digraph V) {R : Finset V} {u z : V}
    (hz2 : z ∈ seedBall G R 2) (k : ℕ) :
    seedBall (transferGraph G u z) R k ⊆ seedBall G R k := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    cases k with
    | zero => simp [seedBall_one]
    | succ k' =>
      rw [seedBall_succ_succ]
      refine Finset.union_subset
        (Subset.trans ih (seedBall_mono_radius G R (Nat.le_succ (k' + 1)))) ?_
      intro b hb
      rcases (transferGraph G u z).mem_outN.1 hb with ⟨a, ha, hab⟩
      have ha_old : a ∈ seedBall G R (k' + 1) := ih ha
      rcases hab with ⟨_, _, hadj | ⟨rfl, _, _⟩⟩
      · exact outN_subset_seedBall_succ G R (by omega) ha_old
          (G.mem_outN.2 ⟨a, Finset.mem_singleton_self a, hadj⟩)
      · exact seedBall_mono_radius G R (by omega) hz2

/-- Walk-splitting helper: any walk in `G'` that is not a walk in `G` contains a first arc of
`G'` missing from `G`. -/
private lemma reachIn_exists_new_arc {G G' : Digraph V} {k : ℕ} {u v : V}
    (hwalk : ReachIn G' k u v) (hnot : ¬ ReachIn G k u v) :
    ∃ (r : ℕ) (a b : V), r + 1 ≤ k ∧
      ReachIn G' r u a ∧ G'.adj a b ∧ ¬ G.adj a b ∧ ReachIn G' (k - r - 1) b v := by
  induction k generalizing u with
  | zero =>
    exact absurd hwalk hnot
  | succ k ih =>
    rcases hwalk with ⟨w, huw, hwv⟩
    by_cases hold : G.adj u w
    · have hnot' : ¬ ReachIn G k w v := fun h => hnot ⟨w, hold, h⟩
      rcases ih hwv hnot' with ⟨r, a, b, hr, hwa, hab, hnab, hbv⟩
      refine ⟨r + 1, a, b, by omega, ⟨w, huw, hwa⟩, hab, hnab, ?_⟩
      simpa [show k + 1 - (r + 1) - 1 = k - r - 1 by omega] using hbv
    · exact ⟨0, u, w, by omega, rfl, huw, hold, by simpa using hwv⟩

/-- First-entry decomposition: any walk from `z ∉ B` to `a ∈ B` has a first arc crossing into
`B`. -/
private lemma reachIn_first_entry {G : Digraph V} {B : Finset V} {k : ℕ} {z a : V}
    (hz : z ∉ B) (ha : a ∈ B) (hwalk : ReachIn G k z a) :
    ∃ (r : ℕ) (x y : V), r + 1 ≤ k ∧ x ∉ B ∧ y ∈ B ∧ ReachIn G r z x ∧ G.adj x y := by
  induction k generalizing z with
  | zero =>
    change z = a at hwalk
    exact absurd (hwalk ▸ ha) hz
  | succ k ih =>
    rcases hwalk with ⟨w, hzw, hwa⟩
    by_cases hwB : w ∈ B
    · exact ⟨0, z, w, by omega, hz, hwB, rfl, hzw⟩
    · rcases ih hwB hwa with ⟨r, x, y, hr, hxB, hyB, hwx, hxy⟩
      exact ⟨r + 1, x, y, by omega, hxB, hyB, ⟨w, hzw, hwx⟩, hxy⟩

/-- **Two-Step Single-Entry Girth-Preservation Theorem (`qFree_transfer_of_single_entry`):**
If all old parents of `u` lie in `B`, `z ∉ B`, every old arc entering `B` from outside comes
from a single vertex `p ∉ B`, and `G` contains an old two-step walk `p → y → z`, then
`transferGraph G u z` preserves `QFree q`. -/
theorem qFree_transfer_of_single_entry {G : Digraph V} {q : ℕ} (hQ : QFree G q)
    {B : Finset V} {u z p : V}
    (hzB : z ∉ B)
    (hu_in : ∀ a : V, G.adj a u → a ∈ B)
    (hB_entry : ∀ x y : V, x ∉ B → y ∈ B → G.adj x y → x = p)
    (hpz : ReachIn G 2 p z) :
    QFree (transferGraph G u z) q := by
  let G' := transferGraph G u z
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hmq ⟨v₀, hcyc⟩
    by_cases hold : ReachIn G m v₀ v₀
    · exact hQ m hm1 hmq ⟨v₀, hold⟩
    · rcases reachIn_exists_new_arc hcyc hold with ⟨r, a, b, hr, hv₀a, hab, hnab, hbv₀⟩
      have hb_eq_z : b = z := by
        rcases hab with ⟨_, _, h | ⟨hbz, _, _⟩⟩
        · exact absurd h hnab
        · exact hbz
      have haB : a ∈ B := by
        rcases hab with ⟨_, _, h | ⟨_, _, hau⟩⟩
        · exact absurd h hnab
        · exact hu_in a hau
      rcases hb_eq_z with rfl
      have hza' : ReachIn G' (m - 1) b a := by
        have hcat := reachIn_trans hbv₀ hv₀a
        rwa [show m - r - 1 + r = m - 1 by omega] at hcat
      have hza_old : ReachIn G (m - 1) b a := by
        by_contra hnot_old
        rcases reachIn_exists_new_arc hza' hnot_old with ⟨r₁, x, y, hr₁, hzx, hxy, hnxy, _⟩
        have hy_eq_z : y = b := by
          rcases hxy with ⟨_, _, h | ⟨hyz, _, _⟩⟩
          · exact absurd h hnxy
          · exact hyz
        have hxz : G'.adj x b := hy_eq_z ▸ hxy
        have hshort : ReachIn G' (r₁ + 1) b b := hasDirWalk_snoc G' hzx hxz
        exact ih (r₁ + 1) (by omega) (by omega) (by omega) ⟨b, hshort⟩
      rcases reachIn_first_entry hzB haB hza_old with ⟨r₂, x, y, hr₂, hxB, hyB, hzx, hxy⟩
      have hxp : x = p := hB_entry x y hxB hyB hxy
      have hzp : ReachIn G r₂ b p := hxp ▸ hzx
      have hclosed : ReachIn G (r₂ + 2) b b := reachIn_trans hzp hpz
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm_eq : m = 1 := by omega
        rw [hm_eq] at hr₂
        omega
      exact hQ (r₂ + 2) (by omega) (by omega) ⟨b, hclosed⟩

end Transfer

/-! ## Section 4: Master Local Backward-Separator Theorem & All-`q` Diagonal Bounds -/

section DiagonalAllQ

variable {V : Type*} [Fintype V]

/-- **Master Local Backward-Separator Theorem (Diagonal `0 < δ ≤ q`, ALL `q ≥ 1`):**
For every `q ≥ 1`, real `0 < δ ≤ q`, radius `1 ≤ j ≤ q` with `j = 1 ∨ δ ≤ 2 * (q - j + 2)`,
`QFree G q` digraph `G`, weights `w v ≥ 1` (unbounded `w_max`), seed set `R`, demand
`0 < s ≤ min δ (wSet w R)`, and degree floor `δ ≤ wOutDeg G w u` on `seedBall G R (j - 1)`:
`((j - 1 : ℕ) : ℝ) * δ + min s (2 * (q - j + 1)) ≤ wSet w (seedBall G R j)`. -/
theorem realWeighted_local_seedBall_diagonal_allQ
    {q : ℕ} (_hq : 1 ≤ q) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ (q : ℝ))
    (j : ℕ) (hj1 : 1 ≤ j) (hjq : j ≤ q) (h2 : j = 1 ∨ δ ≤ 2 * ((q - j + 2 : ℕ) : ℝ)) :
    ∀ (G : Digraph V), QFree G q →
      ∀ (w : V → ℝ), (∀ v, (1 : ℝ) ≤ w v) →
      ∀ (R : Finset V) (s : ℝ), 0 < s → s ≤ δ → s ≤ wSet w R →
      (∀ u ∈ seedBall G R (j - 1), δ ≤ wOutDeg G w u) →
      ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤
        wSet w (seedBall G R j) := by
  induction j with
  | zero => omega
  | succ j' ih_j =>
    cases j' with
    | zero =>
      intro G _ w _ R s _ _ hsR _
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, seedBall_one]
      exact le_trans (min_le_left _ _) hsR
    | succ j'' =>
      let j : ℕ := j'' + 2
      have hj2 : 2 ≤ j := by omega
      have hj_pos : 1 ≤ j - 1 := by omega
      have hδ_prev : δ ≤ 2 * ((q - j + 2 : ℕ) : ℝ) := by
        rcases h2 with h | h
        · omega
        · exact h
      have ih_prev :
          ∀ (G : Digraph V), QFree G q →
            ∀ (w : V → ℝ), (∀ v, (1 : ℝ) ≤ w v) →
            ∀ (R : Finset V) (s : ℝ), 0 < s → s ≤ δ → s ≤ wSet w R →
            (∀ u ∈ seedBall G R (j - 2), δ ≤ wOutDeg G w u) →
            ((j - 2 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 2 : ℕ) : ℝ)) ≤
              wSet w (seedBall G R (j - 1)) := by
        have h2_prev : j'' + 1 = 1 ∨ δ ≤ 2 * ((q - (j'' + 1) + 2 : ℕ) : ℝ) := by
          right
          have hle : q - j + 2 ≤ q - (j'' + 1) + 2 := by omega
          have hcast : ((q - j + 2 : ℕ) : ℝ) ≤ ((q - (j'' + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast hle
          linarith
        have hstep := ih_j (by omega) (by omega) h2_prev
        intro G hQ w hw R s hs_pos hs_δ hs_R hdeg
        simpa [j, show q - (j'' + 1) + 1 = q - j + 2 by omega] using
          hstep G hQ w hw R s hs_pos hs_δ hs_R (by simpa [j] using hdeg)
      -- Strong induction on `m = (seedBall G R (j - 1)).card`
      suffices hstrong : ∀ m : ℕ,
          ∀ (G : Digraph V), QFree G q →
            ∀ (w : V → ℝ), (∀ v, (1 : ℝ) ≤ w v) →
            ∀ (R : Finset V) (s : ℝ), 0 < s → s ≤ δ → s ≤ wSet w R →
            (∀ u ∈ seedBall G R (j - 1), δ ≤ wOutDeg G w u) →
            (seedBall G R (j - 1)).card = m →
            ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤
              wSet w (seedBall G R j) by
        intro G hQ w hw R s hs_pos hs_δ hs_R hdeg
        exact hstrong (seedBall G R (j - 1)).card G hQ w hw R s hs_pos hs_δ hs_R hdeg rfl
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih_m =>
        intro G₀ hQ₀ w hw R₀ s hs_pos hs_δ hs_R₀ hdeg₀ hcard₀
        by_contra hfail
        push Not at hfail
        -- Step 1: Trim `R₀` to an inclusion-minimal subset `R ⊆ R₀` with `s ≤ wSet w R`.
        let cand : Finset (Finset V) := R₀.powerset.filter (fun R' => s ≤ wSet w R')
        have hcand_ne : cand.Nonempty := ⟨R₀, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Subset.rfl, hs_R₀⟩⟩
        rcases Finset.exists_min_image cand Finset.card hcand_ne with ⟨R, hRcand, hRmin⟩
        have hRsub : R ⊆ R₀ := Finset.mem_powerset.1 (Finset.mem_filter.1 hRcand).1
        have hs_R : s ≤ wSet w R := (Finset.mem_filter.1 hRcand).2
        have hXsub : seedBall G₀ R (j - 1) ⊆ seedBall G₀ R₀ (j - 1) :=
          seedBall_mono_seed G₀ hRsub (j - 1)
        have hYsub : seedBall G₀ R j ⊆ seedBall G₀ R₀ j :=
          seedBall_mono_seed G₀ hRsub j
        have hdegR : ∀ u ∈ seedBall G₀ R (j - 1), δ ≤ wOutDeg G₀ w u :=
          fun u hu => hdeg₀ u (hXsub hu)
        have hY_le : wSet w (seedBall G₀ R j) ≤ wSet w (seedBall G₀ R₀ j) :=
          wSet_mono hYsub fun v _ => le_trans zero_le_one (hw v)
        have hfailR : wSet w (seedBall G₀ R j) <
            ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) :=
          lt_of_le_of_lt hY_le hfail
        have hXcard_le : (seedBall G₀ R (j - 1)).card ≤ m := hcard₀ ▸ Finset.card_le_card hXsub
        have hXcard_eq : (seedBall G₀ R (j - 1)).card = m := by
          rcases Nat.eq_or_lt_of_le hXcard_le with heq | hlt
          · exact heq
          · exact absurd (ih_m _ hlt G₀ hQ₀ w hw R s hs_pos hs_δ hs_R hdegR rfl) (not_le_of_gt hfailR)
        -- Minimality of `R` implies `R.Nonempty` and `R.card ≤ q`.
        have hR_ne : R.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp] at hs_R
          simp only [wSet, Finset.sum_empty] at hs_R
          linarith
        have hR_card_le : R.card ≤ q := by
          by_contra hgt
          rcases hR_ne with ⟨x, hxR⟩
          have herase_card : q ≤ (R.erase x).card := by
            rw [Finset.card_erase_of_mem hxR]; omega
          have herase_w : s ≤ wSet w (R.erase x) := by
            have h1 : ((R.erase x).card : ℝ) ≤ wSet w (R.erase x) :=
              card_le_wSet_of_one_le fun v _ => hw v
            have h2 : (q : ℝ) ≤ ((R.erase x).card : ℝ) := by exact_mod_cast herase_card
            linarith
          have herase_cand : R.erase x ∈ cand :=
            Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Subset.trans (Finset.erase_subset _ _) hRsub), herase_w⟩
          have hle := hRmin (R.erase x) herase_cand
          rw [Finset.card_erase_of_mem hxR] at hle
          omega
        -- Step 2: Row restriction `G := restrictOut G₀ X`.
        let X : Finset V := seedBall G₀ R (j - 1)
        let Y : Finset V := seedBall G₀ R j
        let G : Digraph V := restrictOut G₀ X
        have hQ : QFree G q := qFree_restrictOut hQ₀ X
        have hseed_eq : ∀ r : ℕ, r ≤ j → seedBall G R r = seedBall G₀ R r := fun r hr =>
          seedBall_restrictOut_eq G₀ R X Subset.rfl r (by omega)
        have hX_eq : seedBall G R (j - 1) = X := hseed_eq (j - 1) (by omega)
        have hY_eq : seedBall G R j = Y := hseed_eq j le_rfl
        have hRX : R ⊆ X := subset_seedBall_of_pos G₀ R hj_pos
        have hXY : X ⊆ Y := seedBall_mono_radius G₀ R (by omega)
        have hdeg : ∀ u ∈ X, δ ≤ wOutDeg G w u := fun u hu => by
          rw [restrictOut_wOutDeg_of_mem G₀ X w hu]
          exact hdegR u hu
        have hno_out : ∀ u v : V, G.adj u v → u ∈ X := fun _ _ h => h.1
        have hfailG : wSet w Y < ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) := hfailR
        -- Reusable outer IH application at any root `c ∈ R`.
        have hroot_ball : ∀ c ∈ R,
            ((j - 1 : ℕ) : ℝ) * δ ≤ wSet w (puncturedOutBall G c (j - 1)) := by
          intro c hcR
          have hcX : c ∈ X := hRX hcR
          have hsub_prev : seedBall G (G.outN {c}) (j - 2) ⊆ X := by
            rw [← hX_eq]
            simpa [show j - 2 + 1 = j - 1 by omega] using seedBall_outN_pt_subset G hcR (j - 2)
          have hdeg_c : ∀ u ∈ seedBall G (G.outN {c}) (j - 2), δ ≤ wOutDeg G w u :=
            fun u hu => hdeg u (hsub_prev hu)
          have hih := ih_prev G hQ w hw (G.outN {c}) δ hδ_pos le_rfl (hdeg c hcX) hdeg_c
          rw [seedBall_outN_eq_puncturedOutBall hQ c (by omega), min_eq_left hδ_prev] at hih
          have hj_cast : ((j - 1 : ℕ) : ℝ) = ((j - 2 : ℕ) : ℝ) + 1 := by
            have : j - 1 = (j - 2) + 1 := by omega
            exact_mod_cast this
          rw [hj_cast, add_mul, one_mul]
          linarith
        -- Step 3: `2 ≤ R.card` (a singleton seed `{c}` contradicts `hroot_ball`).
        have hR_card_ge2 : 2 ≤ R.card := by
          by_contra hlt
          have hR1 : R.card = 1 := by
            have := Finset.card_pos.2 hR_ne
            omega
          rcases Finset.card_eq_one.1 hR1 with ⟨c, hReq⟩
          have hcR : c ∈ R := hReq ▸ Finset.mem_singleton_self c
          have hwc : s ≤ w c := by
            rw [hReq] at hs_R
            simpa [wSet] using hs_R
          have hH_sub : puncturedOutBall G c (j - 1) ⊆ Y := by
            rw [← hY_eq, ← seedBall_outN_eq_puncturedOutBall hQ c (by omega)]
            simpa [show j - 1 + 1 = j by omega] using seedBall_outN_pt_subset G hcR (j - 1)
          have hdisj : Disjoint ({c} : Finset V) (puncturedOutBall G c (j - 1)) := by
            rw [Finset.disjoint_singleton_left]
            exact notMem_puncturedOutBall_self G c (j - 1)
          have hunion_sub : {c} ∪ puncturedOutBall G c (j - 1) ⊆ Y :=
            Finset.union_subset (Finset.singleton_subset_iff.2 (hXY (hRX hcR))) hH_sub
          have hsum_le : w c + wSet w (puncturedOutBall G c (j - 1)) ≤ wSet w Y := by
            have h1 := wSet_mono hunion_sub (fun v _ => le_trans zero_le_one (hw v))
            unfold wSet at h1 ⊢
            rw [Finset.sum_union hdisj, Finset.sum_singleton] at h1
            exact h1
          have hball := hroot_ball c hcR
          have hmin : min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤ s := min_le_left _ _
          linarith
        -- Step 4: Every `v ∈ X` has a parent in `X`.
        have hpred : ∀ v ∈ X, ∃ p ∈ X, G.adj p v := by
          intro v hvX
          by_cases hvR : v ∈ R
          · by_contra hno_p
            push Not at hno_p
            have hno_in : ∀ a : V, ¬ G.adj a v := fun a hav => hno_p a (hno_out a v hav) hav
            have hne_other : (R.erase v).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hvR]; omega
            rcases hne_other with ⟨z, hz_er⟩
            have hzv : z ≠ v := (Finset.mem_erase.1 hz_er).1
            have hzR : z ∈ R := (Finset.mem_erase.1 hz_er).2
            let G' := transferGraph G v z
            let w' := transferWeight w v z
            let R' := R.erase v
            have hsubG' : Subdigraph G' G :=
              transferGraph_subdigraph_of_parents fun a hav => absurd hav (hno_in a)
            have hQ' : QFree G' q := qFree_mono hsubG' hQ
            have hw' : ∀ x, (1 : ℝ) ≤ w' x := one_le_transferWeight hw v z
            have hs_R' : s ≤ wSet w' R' := by
              rwa [wSet_transfer_erase_eq w hvR hzR hzv.symm]
            have hX'_sub : seedBall G' R' (j - 1) ⊆ X.erase v := by
              intro x hx
              have hxX : x ∈ X := hX_eq ▸ seedBall_mono_graph hsubG' R (j - 1)
                (seedBall_mono_seed G' (Finset.erase_subset v R) (j - 1) hx)
              have hxv : x ≠ v := fun heq =>
                notMem_seedBall_transfer G (Finset.notMem_erase v R) (j - 1) (heq ▸ hx)
              exact Finset.mem_erase.2 ⟨hxv, hxX⟩
            have hY'_sub : seedBall G' R' j ⊆ Y.erase v := by
              intro x hx
              have hxY : x ∈ Y := hY_eq ▸ seedBall_mono_graph hsubG' R j
                (seedBall_mono_seed G' (Finset.erase_subset v R) j hx)
              have hxv : x ≠ v := fun heq =>
                notMem_seedBall_transfer G (Finset.notMem_erase v R) j (heq ▸ hx)
              exact Finset.mem_erase.2 ⟨hxv, hxY⟩
            have hdeg' : ∀ x ∈ seedBall G' R' (j - 1), δ ≤ wOutDeg G' w' x := by
              intro x hx
              have hx_er := hX'_sub hx
              exact le_trans (hdeg x (Finset.mem_erase.1 hx_er).2)
                (wOutDeg_le_transfer G (fun y => le_trans zero_le_one (hw y))
                  hzv.symm (hno_in z) (Finset.mem_erase.1 hx_er).1)
            have hcard_lt : (seedBall G' R' (j - 1)).card < m := by
              rw [← hXcard_eq]
              exact lt_of_le_of_lt (Finset.card_le_card hX'_sub) (Finset.card_erase_lt_of_mem hvX)
            have hIH := ih_m _ hcard_lt G' hQ' w' hw' R' s hs_pos hs_δ hs_R' hdeg' rfl
            have hY'_le : wSet w' (seedBall G' R' j) ≤ wSet w Y := by
              calc
                wSet w' (seedBall G' R' j) ≤ wSet w' (Y.erase v) :=
                  wSet_mono hY'_sub fun y _ => le_trans zero_le_one (hw' y)
                _ = wSet w Y := wSet_transfer_erase_eq w (hXY hvX) (hXY (hRX hzR)) hzv.symm
            linarith
          · rcases exists_parent_in_seedBall_of_notMem (hX_eq.symm ▸ hvX) hvR with ⟨p, hp, hpv⟩
            exact ⟨p, hX_eq ▸ hp, hpv⟩
        -- Step 5: No nonseed `v ∈ X \ R` of weight `< δ` has a unique parent in `X`.
        have hno_uniq : ∀ v ∈ X, v ∉ R → w v < δ →
            ∀ p ∈ X, (∀ a ∈ X, G.adj a v → a = p) → False := by
          intro v hvX hvR hwv p hpX huniq
          have hdeg_p : δ ≤ wSet w (G.outN {p}) := hdeg p hpX
          have hex_z : ∃ z ∈ G.outN {p}, z ≠ v := by
            by_contra hall
            push Not at hall
            have hsub_v : G.outN {p} ⊆ {v} := fun z hz => Finset.mem_singleton.2 (hall z hz)
            have hle : wSet w (G.outN {p}) ≤ w v := by
              have h1 := wSet_mono hsub_v (fun y _ => le_trans zero_le_one (hw y))
              simpa [wSet] using h1
            linarith
          rcases hex_z with ⟨z, hzO, hzv⟩
          have hpz : G.adj p z := by
            rcases G.mem_outN.1 hzO with ⟨x, hx, hxz⟩
            rw [Finset.mem_singleton] at hx
            exact hx ▸ hxz
          have hzY : z ∈ Y := by
            rw [← hY_eq]
            exact outN_subset_seedBall_succ G R hj_pos (hX_eq.symm ▸ hpX) hzO
          have hzv_nadj : ¬ G.adj z v := fun h => by
            have hzp : z = p := huniq z (hno_out z v h) h
            exact G.loopless p (hzp ▸ hpz)
          let G' := transferGraph G v z
          let w' := transferWeight w v z
          have hsubG' : Subdigraph G' G :=
            transferGraph_subdigraph_of_parents fun a hav => by
              have hap : a = p := huniq a (hno_out a v hav) hav
              exact hap ▸ hpz
          have hQ' : QFree G' q := qFree_mono hsubG' hQ
          have hw' : ∀ x, (1 : ℝ) ≤ w' x := one_le_transferWeight hw v z
          have hs_R' : s ≤ wSet w' R := by
            refine le_trans hs_R (Finset.sum_le_sum fun x hxR => ?_)
            exact transferWeight_ge_of_ne (fun y => le_trans zero_le_one (hw y))
              (fun heq => hvR (heq ▸ hxR))
          have hX'_sub : seedBall G' R (j - 1) ⊆ X.erase v := by
            intro x hx
            have hxX : x ∈ X := hX_eq ▸ seedBall_mono_graph hsubG' R (j - 1) hx
            have hxv : x ≠ v := fun heq => notMem_seedBall_transfer G hvR (j - 1) (heq ▸ hx)
            exact Finset.mem_erase.2 ⟨hxv, hxX⟩
          have hY'_sub : seedBall G' R j ⊆ Y.erase v := by
            intro x hx
            have hxY : x ∈ Y := hY_eq ▸ seedBall_mono_graph hsubG' R j hx
            have hxv : x ≠ v := fun heq => notMem_seedBall_transfer G hvR j (heq ▸ hx)
            exact Finset.mem_erase.2 ⟨hxv, hxY⟩
          have hdeg' : ∀ x ∈ seedBall G' R (j - 1), δ ≤ wOutDeg G' w' x := by
            intro x hx
            have hx_er := hX'_sub hx
            exact le_trans (hdeg x (Finset.mem_erase.1 hx_er).2)
              (wOutDeg_le_transfer G (fun y => le_trans zero_le_one (hw y))
                hzv.symm hzv_nadj (Finset.mem_erase.1 hx_er).1)
          have hcard_lt : (seedBall G' R (j - 1)).card < m := by
            rw [← hXcard_eq]
            exact lt_of_le_of_lt (Finset.card_le_card hX'_sub) (Finset.card_erase_lt_of_mem hvX)
          have hIH := ih_m _ hcard_lt G' hQ' w' hw' R s hs_pos hs_δ hs_R' hdeg' rfl
          have hY'_le : wSet w' (seedBall G' R j) ≤ wSet w Y := by
            calc
              wSet w' (seedBall G' R j) ≤ wSet w' (Y.erase v) :=
                wSet_mono hY'_sub fun y _ => le_trans zero_le_one (hw' y)
              _ = wSet w Y := wSet_transfer_erase_eq w (hXY hvX) hzY hzv.symm
          linarith
        -- Step 6: Anchor `c ∈ R` as a source of `G[R]`.
        rcases exists_source_of_card_le_q hQ hR_ne hR_card_le with ⟨c, hcR, hc_src⟩
        have hcX : c ∈ X := hRX hcR
        -- Step 7: Backward ball `B_γ` (`γ = q - j + 1`) and weight ceiling `w(B_γ) < min s (2γ)`.
        let γ : ℕ := q - j + 1
        have hγ1 : 1 ≤ γ := by omega
        let B : ℕ → Finset V := backBall G X c
        let W : ℕ → Finset V := backLayer G X c
        have hBγ_sub_Y : B γ ⊆ Y := Subset.trans (backBall_subset G X c γ) hXY
        have hH_sub_Y : puncturedOutBall G c (j - 1) ⊆ Y := by
          rw [← hY_eq, ← seedBall_outN_eq_puncturedOutBall hQ c (by omega)]
          simpa [show j - 1 + 1 = j by omega] using seedBall_outN_pt_subset G hcR (j - 1)
        have hdisj_BH : Disjoint (B γ) (puncturedOutBall G c (j - 1)) :=
          disjoint_backBall_puncturedOutBall hQ (by omega)
        have hBH_sum : wSet w (B γ) + wSet w (puncturedOutBall G c (j - 1)) ≤ wSet w Y := by
          have h1 := wSet_mono (Finset.union_subset hBγ_sub_Y hH_sub_Y)
            (fun v _ => le_trans zero_le_one (hw v))
          unfold wSet at h1 ⊢
          rw [Finset.sum_union hdisj_BH] at h1
          exact h1
        have hBγ_lt : wSet w (B γ) < min s (2 * (γ : ℝ)) := by
          have hball := hroot_ball c hcR
          linarith
        have hBγ_lt_δ : wSet w (B γ) < δ := lt_of_lt_of_le (lt_of_lt_of_le hBγ_lt (min_le_left _ _)) hs_δ
        have hBγ_lt_2γ : wSet w (B γ) < 2 * (γ : ℝ) := lt_of_lt_of_le hBγ_lt (min_le_right _ _)
        have hBγ_card_le_q : (B γ).card ≤ q := by
          have h1 : ((B γ).card : ℝ) ≤ wSet w (B γ) := card_le_wSet_of_one_le fun v _ => hw v
          have h2 : ((B γ).card : ℝ) < (q : ℝ) := lt_of_le_of_lt h1 (lt_of_lt_of_le hBγ_lt_δ hδ_le)
          have h3 : (B γ).card < q := by exact_mod_cast h2
          omega
        -- `W 1` is nonempty and disjoint from `R`.
        have hW1_ne : (W 1).Nonempty :=
          backLayer_succ_nonempty hQ hcX hpred
            (le_trans (Finset.card_le_card (backBall_mono G X c (Nat.zero_le γ))) hBγ_card_le_q)
        have hW1_disj_R : ∀ u ∈ W 1, u ∉ R := by
          intro u huW1 huR
          rcases Finset.mem_sdiff.1 huW1 with ⟨huB1, huB0⟩
          have huB1' : u ∈ B 0 ∪ (G.inN (B 0) ∩ X) := huB1
          rcases Finset.mem_union.1 huB1' with hu0 | hu_in
          · exact huB0 hu0
          · rcases G.mem_inN.1 (Finset.mem_inter.1 hu_in).1 with ⟨v, hv0, huv⟩
            have hvc : v = c := (mem_backBall_zero.1 hv0).2
            exact hc_src u huR (hvc ▸ huv)
        -- Step 8: Every `W h` for `2 ≤ h ≤ γ` has cardinality at least `2`.
        have hWh_ge2 : ∀ h : ℕ, 2 ≤ h → h ≤ γ → 2 ≤ (W h).card := by
          intro h hh2 hhγ
          obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
          have hBh1_card : (B h').card ≤ q :=
            le_trans (Finset.card_le_card (backBall_mono G X c (by omega))) hBγ_card_le_q
          have hWh_ne : (W (h' + 1)).Nonempty :=
            backLayer_succ_nonempty hQ hcX hpred hBh1_card
          by_contra hlt2
          change ¬ 2 ≤ (W (h' + 1)).card at hlt2
          have hWh1 : (W (h' + 1)).card = 1 := by
            have := Finset.card_pos.2 hWh_ne
            omega
          rcases Finset.card_eq_one.1 hWh1 with ⟨p, hWh_eq⟩
          have hpW : p ∈ W (h' + 1) := hWh_eq ▸ Finset.mem_singleton_self p
          have hpB_succ : p ∈ B (h' + 1) := (Finset.mem_sdiff.1 hpW).1
          have hp_not_prev : p ∉ B h' := (Finset.mem_sdiff.1 hpW).2
          have hpX : p ∈ X := backBall_subset G X c (h' + 1) hpB_succ
          have hBh1_ne : (B h').Nonempty := ⟨c, mem_backBall_of_mem_X hcX h'⟩
          rcases exists_source_of_card_le_q hQ hBh1_ne hBh1_card with ⟨y, hyB, hy_src⟩
          have hyX : y ∈ X := backBall_subset G X c h' hyB
          have hy_uniq : ∀ a ∈ X, G.adj a y → a = p := by
            intro a haX hay
            have ha_notB : a ∉ B h' := fun haB => hy_src a haB hay
            have haB_h : a ∈ B (h' + 1) := mem_backBall_succ_of_adj haX hyB hay
            have haW : a ∈ W (h' + 1) := Finset.mem_sdiff.2 ⟨haB_h, ha_notB⟩
            rw [hWh_eq] at haW
            exact Finset.mem_singleton.1 haW
          rcases hpred y hyX with ⟨a₀, ha₀X, ha₀y⟩
          have hpy : G.adj p y := hy_uniq a₀ ha₀X ha₀y ▸ ha₀y
          have hwy : w y < δ := by
            have hyγ : y ∈ B γ := backBall_mono G X c (by omega) hyB
            have hle : w y ≤ wSet w (B γ) :=
              Finset.single_le_sum (fun v _ => le_trans zero_le_one (hw v)) hyγ
            linarith
          have hyR : y ∈ R := by
            by_contra hy_notR
            exact hno_uniq y hyX hy_notR hwy p hpX hy_uniq
          -- `y ∉ B (h' - 1)` because `p → y` and `p ∉ B h'`.
          have hy_not_prev : y ∉ B (h' - 1) := by
            intro hy2
            have hp_in : p ∈ B h' := by
              have h1 : h' = (h' - 1) + 1 := by omega
              rw [h1]
              exact mem_backBall_succ_of_adj hpX hy2 hpy
            exact hp_not_prev hp_in
          -- Exclude `h' = 1` (`h = 2`): otherwise `y ∈ W 1 ∩ R`, impossible.
          by_cases hh1_eq : h' = 1
          · subst hh1_eq
            have hyW1 : y ∈ W 1 := Finset.mem_sdiff.2 ⟨hyB, hy_not_prev⟩
            exact hW1_disj_R y hyW1 hyR
          · have hh'2 : 2 ≤ h' := by omega
            -- Pick `z ∈ O(y) \ B h'`.
            have hdeg_y : δ ≤ wSet w (G.outN {y}) := hdeg y hyX
            have hBh1_lt_δ : wSet w (B h') < δ :=
              lt_of_le_of_lt (DegeneratePeeling.wSet_mono (backBall_mono G X c (by omega))
                (fun v _ => le_trans zero_le_one (hw v))) hBγ_lt_δ
            have hex_z : ∃ z ∈ G.outN {y}, z ∉ B h' := by
              by_contra hall
              push Not at hall
              have hsub : G.outN {y} ⊆ B h' := hall
              have hle := wSet_mono hsub (fun v _ => le_trans zero_le_one (hw v))
              linarith
            rcases hex_z with ⟨z, hzOy, hz_notB⟩
            have hyz : G.adj y z := by
              rcases G.mem_outN.1 hzOy with ⟨v, hv, hvz⟩
              rw [Finset.mem_singleton] at hv
              exact hv ▸ hvz
            have hz2 : z ∈ seedBall G R 2 := by
              rw [seedBall_succ_succ, seedBall_one]
              exact Finset.mem_union_right _ (G.mem_outN.2 ⟨y, hyR, hyz⟩)
            have hzY : z ∈ Y := hY_eq ▸ seedBall_mono_radius G R hj2 hz2
            rcases hW1_ne with ⟨u, huW1⟩
            have huR : u ∉ R := hW1_disj_R u huW1
            have huB1 : u ∈ B 1 := (Finset.mem_sdiff.1 huW1).1
            have huB : u ∈ B h' := backBall_mono G X c (by omega) huB1
            have huX : u ∈ X := backBall_subset G X c 1 huB1
            have huz : u ≠ z := fun heq => hz_notB (heq ▸ huB)
            have hu_in : ∀ a : V, G.adj a u → a ∈ B h' := fun a hau =>
              backBall_mono G X c (by omega) (mem_backBall_succ_of_adj (hno_out a u hau) huB1 hau)
            have hzu : ¬ G.adj z u := fun h => hz_notB (hu_in z h)
            have hB_entry : ∀ a b : V, a ∉ B h' → b ∈ B h' → G.adj a b → a = p := by
              intro a b ha_notB hbB hab
              have haB_h : a ∈ B (h' + 1) := mem_backBall_succ_of_adj (hno_out a b hab) hbB hab
              have haW : a ∈ W (h' + 1) := Finset.mem_sdiff.2 ⟨haB_h, ha_notB⟩
              rw [hWh_eq] at haW
              exact Finset.mem_singleton.1 haW
            have hpz2 : ReachIn G 2 p z := ⟨y, hpy, ⟨z, hyz, rfl⟩⟩
            let G' := transferGraph G u z
            let w' := transferWeight w u z
            have hQ' : QFree G' q :=
              qFree_transfer_of_single_entry hQ hz_notB hu_in hB_entry hpz2
            have hw' : ∀ v, (1 : ℝ) ≤ w' v := one_le_transferWeight hw u z
            have hs_R' : s ≤ wSet w' R := by
              refine le_trans hs_R (Finset.sum_le_sum fun x hxR => ?_)
              exact transferWeight_ge_of_ne (fun v => le_trans zero_le_one (hw v))
                (fun heq => huR (heq ▸ hxR))
            have hX'_sub : seedBall G' R (j - 1) ⊆ X.erase u := by
              intro x hx
              have hxX : x ∈ X := hX_eq ▸ seedBall_transfer_subset G hz2 (j - 1) hx
              have hxu : x ≠ u := fun heq => notMem_seedBall_transfer G huR (j - 1) (heq ▸ hx)
              exact Finset.mem_erase.2 ⟨hxu, hxX⟩
            have hY'_sub : seedBall G' R j ⊆ Y.erase u := by
              intro x hx
              have hxY : x ∈ Y := hY_eq ▸ seedBall_transfer_subset G hz2 j hx
              have hxu : x ≠ u := fun heq => notMem_seedBall_transfer G huR j (heq ▸ hx)
              exact Finset.mem_erase.2 ⟨hxu, hxY⟩
            have hdeg' : ∀ x ∈ seedBall G' R (j - 1), δ ≤ wOutDeg G' w' x := by
              intro x hx
              have hx_er := hX'_sub hx
              exact le_trans (hdeg x (Finset.mem_erase.1 hx_er).2)
                (wOutDeg_le_transfer G (fun v => le_trans zero_le_one (hw v))
                  huz hzu (Finset.mem_erase.1 hx_er).1)
            have hcard_lt : (seedBall G' R (j - 1)).card < m := by
              rw [← hXcard_eq]
              exact lt_of_le_of_lt (Finset.card_le_card hX'_sub) (Finset.card_erase_lt_of_mem huX)
            have hIH := ih_m _ hcard_lt G' hQ' w' hw' R s hs_pos hs_δ hs_R' hdeg' rfl
            have hY'_le : wSet w' (seedBall G' R j) ≤ wSet w Y := by
              calc
                wSet w' (seedBall G' R j) ≤ wSet w' (Y.erase u) :=
                  wSet_mono hY'_sub fun v _ => le_trans zero_le_one (hw' v)
                _ = wSet w Y := wSet_transfer_erase_eq w (hXY huX) hzY huz
            linarith
        -- Step 9: Cardinality count `|B_γ| ≥ 2γ` contradicts `w(B_γ) < 2γ`.
        have hBγ_card_ge : 2 * γ ≤ (B γ).card := by
          have hcard_ind : ∀ k : ℕ, 1 ≤ k → k ≤ γ → 2 * k ≤ (B k).card := by
            intro k
            induction k with
            | zero => omega
            | succ k' ih_k =>
              intro _ hkγ
              cases k' with
              | zero =>
                have hB0 : (B 0).card = 1 := by simp [B, backBall, hcX]
                have hW1 : 1 ≤ (W 1).card := Finset.card_pos.2 hW1_ne
                have h1 : (B 1).card = (B 0).card + (W 1).card := card_backBall_succ G X c 0
                change 2 * 1 ≤ (B 1).card
                omega
              | succ k'' =>
                have hprev := ih_k (by omega) (by omega)
                have hW := hWh_ge2 (k'' + 2) (by omega) hkγ
                have h1 : (B (k'' + 2)).card = (B (k'' + 1)).card + (W (k'' + 2)).card :=
                  card_backBall_succ G X c (k'' + 1)
                change 2 * (k'' + 2) ≤ (B (k'' + 2)).card
                omega
          exact hcard_ind γ hγ1 le_rfl
        have hBγ_w_ge : 2 * (γ : ℝ) ≤ wSet w (B γ) := by
          have h1 : ((B γ).card : ℝ) ≤ wSet w (B γ) := card_le_wSet_of_one_le fun v _ => hw v
          have h2 : 2 * (γ : ℝ) ≤ ((B γ).card : ℝ) := by exact_mod_cast hBγ_card_ge
          linarith
        linarith

/-- **Headline All-`q` Continuous Real-Weighted Diagonal Ball Growth (`0 < δ ≤ q`, ALL `q ≥ 1`):**
For EVERY `q ≥ 1`, finite `QFree G q` digraph `G`, real weights `w v ≥ 1` (unbounded `w_max`),
and real `0 < δ ≤ q` with `∀ v, δ ≤ wOutDeg G w v`, every root `o` and every radius `1 ≤ j ≤ q`
with `δ ≤ 2 * (q - j + 1)` satisfies `(j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j)`. -/
theorem realWeighted_diagonal_ball_growth_allQ (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ (q : ℝ)) (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    ∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ q → δ ≤ 2 * ((q - j + 1 : ℕ) : ℝ) →
      (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j) := by
  intro o j hj1 hjq h2j
  have h2 : j = 1 ∨ δ ≤ 2 * ((q - j + 2 : ℕ) : ℝ) := by
    right
    have hle : ((q - j + 1 : ℕ) : ℝ) ≤ ((q - j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  have hloc := realWeighted_local_seedBall_diagonal_allQ hq hδ_pos hδ_le j hj1 hjq h2
    G hQ w hw (G.outN {o}) δ hδ_pos le_rfl (hdeg o) (fun u _ => hdeg u)
  rw [seedBall_outN_eq_puncturedOutBall hQ o hjq, min_eq_left h2j] at hloc
  have hj_cast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
    have : j = (j - 1) + 1 := by omega
    exact_mod_cast this
  rw [hj_cast, add_mul, one_mul]
  linarith

/-- **Headline All-`q` Continuous Real-Weighted Diagonal Second-Moment Order Theorem (`0 < δ ≤ q`, ALL `q ≥ 1`):**
For EVERY `q ≥ 1`, nonempty finite `QFree G q` digraph `G`, real weights `w v ≥ 1` (unbounded
`w_max`), and real `0 < δ ≤ q` with `∀ v, δ ≤ wOutDeg G w v`:
`(q : ℝ) * δ + (∑ v, (w v) ^ 2) / totalWeight w ≤ totalWeight w`. -/
theorem realWeighted_diagonal_order_secondMoment_allQ [Nonempty V] (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ (q : ℝ)) (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w := by
  have hW_pos : 0 < totalWeight w := by
    have hcard : (Fintype.card V : ℝ) ≤ totalWeight w := by
      simpa [totalWeight] using card_le_wSet_of_one_le (S := Finset.univ) (fun v _ => hw v)
    have hc : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    linarith
  refine realWeighted_order_secondMoment_of_halfRadius G hq hQ
    (fun v => le_trans zero_le_one (hw v)) hW_pos fun o j hj1 hjl => ?_
  have hjq : j ≤ q := by omega
  have h2j : δ ≤ 2 * ((q - j + 1 : ℕ) : ℝ) := by
    have hnat : q ≤ 2 * (q - j + 1) := by omega
    have hcast : (q : ℝ) ≤ 2 * ((q - j + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  exact realWeighted_diagonal_ball_growth_allQ G hq hQ hw hδ_pos hδ_le hdeg o j hj1 hjq h2j

/-- **Headline All-`q` Continuous Real-Weighted Diagonal Order Corollary (`0 < δ ≤ q`, ALL `q ≥ 1`):**
`(q : ℝ) * δ + 1 ≤ totalWeight w`. -/
theorem realWeighted_diagonal_order_add_one_allQ [Nonempty V] (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ (q : ℝ)) (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (q : ℝ) * δ + 1 ≤ totalWeight w :=
  realWeighted_order_add_one_of_secondMoment hw
    (realWeighted_diagonal_order_secondMoment_allQ G hq hQ hw hδ_pos hδ_le hdeg)

/-- **Unweighted All-`q` Diagonal Ball Growth (`1 ≤ d ≤ q`, ALL `q ≥ 1`, ZERO Finite Cases):**
For every `q ≥ 1`, `1 ≤ d ≤ q`, `QFree G q` digraph `G` with `∀ v, d ≤ outDeg G v`, every root
`o` and every `1 ≤ j ≤ q` with `d ≤ 2 * (q - j + 1)` satisfies
`j * d ≤ (puncturedOutBall G o j).card`. -/
theorem girth_diagonal_ball_growth_allQ (G : Digraph V) {q d : ℕ}
    (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hdq : d ≤ q) (hQ : QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v) :
    ∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ q → d ≤ 2 * (q - j + 1) →
      j * d ≤ (puncturedOutBall G o j).card := by
  intro o j hj1 hjq h2j
  have hδ_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hδ_le : (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast hdq
  have h2j_r : (d : ℝ) ≤ 2 * ((q - j + 1 : ℕ) : ℝ) := by exact_mod_cast h2j
  have hdeg_w : ∀ v : V, (d : ℝ) ≤ wOutDeg G (fun _ => (1 : ℝ)) v := fun v => by
    have hv : (d : ℝ) ≤ (outDeg G v : ℝ) := by exact_mod_cast hdeg v
    simpa [wOutDeg, wSet, outDeg] using hv
  have h := realWeighted_diagonal_ball_growth_allQ G hq hQ (w := fun _ => (1 : ℝ))
    (fun _ => le_rfl) hδ_pos hδ_le hdeg_w o j hj1 hjq h2j_r
  have hcast : ((j * d : ℕ) : ℝ) ≤ ((puncturedOutBall G o j).card : ℝ) := by
    simpa [wSet, Nat.cast_mul] using h
  exact_mod_cast hcast

/-- **Unweighted All-`q` Diagonal Order Theorem (`1 ≤ d ≤ q`, ALL `q ≥ 1`, ZERO Finite Cases):**
For every nonempty finite `QFree G q` digraph (`q ≥ 1`) and `1 ≤ d ≤ q` with
`∀ v, d ≤ outDeg G v`: `q * d + 1 ≤ Fintype.card V`. -/
theorem girth_diagonal_order_allQ [Nonempty V] (G : Digraph V) {q d : ℕ}
    (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hdq : d ≤ q) (hQ : QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v) :
    q * d + 1 ≤ Fintype.card V :=
  card_order_of_halfRadius G hq hQ fun o j hj1 hjl =>
    girth_diagonal_ball_growth_allQ G hq hd1 hdq hQ hdeg o j hj1 (by omega) (by omega)

/-- **Sharp All-`s` Layered-Power Ball Pullback (`1 ≤ q / t`, `|V| ≤ (q / t)^2`):**
For EVERY nonempty finite `QFree G q` digraph and step radius `t` with `1 ≤ q / t`, whenever
`Fintype.card V ≤ (q / t) * (q / t)`, there exists a vertex `v` with
`(puncturedOutBall G v t).card ≤ (Fintype.card V - 1) / (q / t)`. -/
theorem layered_power_sharp_ball_bound_allS [Nonempty V] (G : Digraph V) {q t : ℕ}
    (hQ : QFree G q) (hs : 1 ≤ q / t) (hn : Fintype.card V ≤ (q / t) * (q / t)) :
    ∃ v : V, (puncturedOutBall G v t).card ≤ (Fintype.card V - 1) / (q / t) := by
  let s : ℕ := q / t
  have hs_pos : 0 < s := by omega
  rcases exists_eq_minPuncturedOutBallCard G t with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  change (outBall G v t \ {v}).card ≤ (Fintype.card V - 1) / s
  rw [hv]
  let r := minPuncturedOutBallCard G t
  change r ≤ (Fintype.card V - 1) / s
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · simp [hr0]
  · have hQpow : QFree (digraphPower G t) s := digraphPower_qFree_div G hQ
    have hdeg_r : ∀ u : V, r ≤ outDeg (digraphPower G t) u := minPuncturedOutBallCard_le_outDeg G t
    have hr_le_s : r ≤ s := by
      by_contra hgt
      have hdeg_s : ∀ u : V, s ≤ outDeg (digraphPower G t) u :=
        fun u => le_trans (by omega) (hdeg_r u)
      have hord := girth_diagonal_order_allQ (digraphPower G t) hs hs le_rfl hQpow hdeg_s
      change s * s + 1 ≤ Fintype.card V at hord
      change Fintype.card V ≤ s * s at hn
      omega
    have hord := girth_diagonal_order_allQ (digraphPower G t) hs hrpos hr_le_s hQpow hdeg_r
    change s * r + 1 ≤ Fintype.card V at hord
    have hmul : r * s ≤ Fintype.card V - 1 := by
      rw [Nat.mul_comm]; omega
    exact (Nat.le_div_iff_mul_le hs_pos).2 hmul

end DiagonalAllQ

end DATG.Core.BackwardSeparator
