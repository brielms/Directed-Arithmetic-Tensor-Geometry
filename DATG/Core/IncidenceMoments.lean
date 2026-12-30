/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.FeedbackArcDeficit
import DATG.Core.StationaryReset
import DATG.Core.LovaszTheta
import Mathlib.Tactic

/-!
# DATG.Core.IncidenceMoments — Second Factorial Moments, Opposite-Diagonal Harmonic Inequalities, Correlated Pivot Feedback Bounds, & Unique-Square Load Rigidity

Maximum-generality sovereign `DATG.Core` engine for finite oriented triangle-free digraphs,
common-index second factorial moments, opposite-diagonal harmonic incidence bounds, global and
correlated pivot feedback-arc inequalities, unique-square exact load floors with rigidity,
substitution/arc-deletion closure, and non-edge Lovász `ϑ` stationary obstructions:

1. **Reusable Common-Index Second Factorial Moment (Section 1):**
   - `sum_sq_le_of_pair_load` and `sum_sq_le_of_rel_pair_load`: for any finite family of subsets
     `B : J → Finset α` whose unordered pairs lie in a pair set `P` (or symmetric irreflexive
     relation `R`) with maximum pair load at most `r`,
     `∑ j ∈ S, (B j).card ^ 2 ≤ (∑ j ∈ S, (B j).card) + 2 * r * P.card`.
2. **Diagonals, Parallel Pairs, Shortcut-Surplus Identity, & Unweighted Short-Cycle Floor (Section 2):**
   - `middleSet`, `IsDiagonal`, `IsParallelPair`, `ParallelNonadj`, `ParallelNoShortPath`,
     `UniqueSquare`.
   - Exact shortcut-surplus identity `shortcut_surplus_identity`:
     `G = n * (r * (r + 1) / 2) + U` on every `r`-out-regular `QFree(3)` digraph, where
     `U = ∑ i, nonEdgeCount (D.induce (outNbhd D i))`.
   - `parallel_nonadj_three_outdeg_le`: every nonempty `QFree(3)` digraph with all parallel pairs
     nonadjacent satisfies `3 * r + 1 ≤ |V|` whenever `δ⁺ ≥ r` (unbounded parallel multiplicity and
     squares per diagonal allowed).
   - `qFree3_dense_has_three_r_squares`: any nonempty `QFree(3)` digraph with `δ⁺ ≥ r ≥ 1` and
     `|V| ≤ 3 * r` has a diagonal belonging to at least `3 * r` directed squares.
3. **Symmetric Opposite-Diagonal Harmonic Inequality (Section 3):**
   - Weighted middle masses `midMass`, `avgMidMass`, antisymmetric bias `midBias`, weight factor
     `midRho = 1 - d^2`, and opposite-diagonal incidence `OppDiag`.
   - `reciprocal_incidence_bound`: for every `QFree(3)` digraph, nonnegative vertex weight `w ≥ 0`,
     and dominating function `U` (`OppDiag D p q → avgMidMass D w q.1 q.2 ≤ U p`),
     `harmonicSquareSum D w ≤ ∑_{p diagonal} w_p ρ_p U_p`, together with its non-neighborhood-union,
     unique-square (`≤ D_0`), and opposite-diagonal-union specializations.
4. **Global Unconditional `15 β_w ≤ 11 γ_w` & `QFree(4)` `(3 - √5)/2` Pivot Bounds (Section 4).**
5. **Correlated Fair-Sign Pivot `2 β_w ≤ γ_w` & Order-15 Strict-Separation Witness (Section 5).**
6. **Unique-Square Cyclic Quintic, Exact Load Floor & Rigidity, Extreme-Point Transfer,
   Substitution/Deletion Closure, & Non-Edge `LovaszTheta` Obstructions (Section 6).**
-/

namespace DATG.Core.IncidenceMoments

open Finset Matrix
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.MeasuredStability
open DATG.Core.StationaryQuadratic
open DATG.Core.FeedbackArcDeficit
open DATG.Core.StationaryReset
open DATG.Core.LovaszTheta

universe u

/-- Product-weighted feedback arc set number `β_w(D) = fasWeight D (fun u v => w u * w v)`. -/
noncomputable abbrev weightedFAS {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (w : V → ℝ) : ℝ :=
  fasWeight D (fun u v => w u * w v)


private lemma ite_eq_right {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

/-! ## Section 1: Reusable Common-Index Second Factorial Moment -/

section SecondFactorialMoment

/-- **Reusable Common-Index Second Factorial Moment:**
For any finite family of subsets `B : J → Finset α` indexed by `S : Finset J` whose unordered
distinct pairs all lie in `P : Finset (Sym2 α)`, if every pair `s(x, y) ∈ P` (`x ≠ y`) belongs to
at most `r` sets `B j` (`j ∈ S`), then
`∑ j ∈ S, (B j).card ^ 2 ≤ (∑ j ∈ S, (B j).card) + 2 * r * P.card`. -/
theorem sum_sq_le_of_pair_load {J α : Type*} [DecidableEq α]
    (S : Finset J) (B : J → Finset α) (P : Finset (Sym2 α)) (r : ℕ)
    (hpair : ∀ j ∈ S, ∀ x ∈ B j, ∀ y ∈ B j, x ≠ y → s(x, y) ∈ P)
    (hload : ∀ x y : α, x ≠ y → s(x, y) ∈ P →
      (S.filter fun j => x ∈ B j ∧ y ∈ B j).card ≤ r) :
    ∑ j ∈ S, (B j).card ^ 2 ≤ (∑ j ∈ S, (B j).card) + 2 * r * P.card := by
  have hsq : ∀ j ∈ S, (B j).card ^ 2 = (B j).card + (B j).offDiag.card := fun j _ => by
    have hle : (B j).card ≤ (B j).card * (B j).card := Nat.le_mul_self _
    rw [Finset.offDiag_card, sq]
    omega
  rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib]
  refine Nat.add_le_add_left ?_ _
  let E : Finset (Σ _ : J, α × α) := S.sigma fun j => (B j).offDiag
  have hEcard : ∑ j ∈ S, (B j).offDiag.card = E.card := (Finset.card_sigma S _).symm
  rw [hEcard]
  let f : (Σ _ : J, α × α) → Sym2 α := fun p => s(p.2.1, p.2.2)
  have hmaps : ∀ p ∈ E, f p ∈ P := by
    intro ⟨j, x, y⟩ hp
    rcases Finset.mem_sigma.1 hp with ⟨hjS, hxy⟩
    rcases Finset.mem_offDiag.1 hxy with ⟨hx, hy, hne⟩
    exact hpair j hjS x hx y hy hne
  have hfib : E.card = ∑ e ∈ P, (E.filter fun p => f p = e).card :=
    Finset.card_eq_sum_card_fiberwise (f := f) (s := E) (t := P) hmaps
  rw [hfib]
  have hbound : ∀ e ∈ P, (E.filter fun p => f p = e).card ≤ 2 * r := by
    intro e heP
    induction e using Sym2.ind with
    | _ u v =>
      by_cases huv : u = v
      · subst huv
        have hemp : E.filter (fun p => f p = s(u, u)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ⟨j, x, y⟩ hp
          rcases Finset.mem_filter.1 hp with ⟨hpE, hfeq⟩
          rcases Finset.mem_sigma.1 hpE with ⟨_, hxy⟩
          rcases Finset.mem_offDiag.1 hxy with ⟨_, _, hne⟩
          have heq : (x = u ∧ y = u) ∨ (x = u ∧ y = u) := by
            simpa [f, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk] using hfeq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
      · let T : Finset J := S.filter fun j => u ∈ B j ∧ v ∈ B j
        let U : Finset (Σ _ : J, α × α) := T.sigma fun _ => ({(u, v), (v, u)} : Finset (α × α))
        have hsub : E.filter (fun p => f p = s(u, v)) ⊆ U := by
          intro ⟨j, x, y⟩ hp
          rcases Finset.mem_filter.1 hp with ⟨hpE, hfeq⟩
          rcases Finset.mem_sigma.1 hpE with ⟨hjS, hxy⟩
          rcases Finset.mem_offDiag.1 hxy with ⟨hx, hy, _⟩
          have heq : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
            simpa [f, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk] using hfeq
          refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨hjS, ?_⟩, ?_⟩
          · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hx, hy⟩
            · exact ⟨hy, hx⟩
          · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hpairCard : ({(u, v), (v, u)} : Finset (α × α)).card = 2 :=
          Finset.card_pair (fun h => huv (Prod.mk.inj h).1)
        have hUcard : U.card = 2 * T.card := by
          rw [Finset.card_sigma]
          simp [hpairCard, mul_comm]
        calc (E.filter fun p => f p = s(u, v)).card
            ≤ U.card := Finset.card_le_card hsub
          _ = 2 * T.card := hUcard
          _ ≤ 2 * r := Nat.mul_le_mul_left 2 (hload u v huv heP)
  calc ∑ e ∈ P, (E.filter fun p => f p = e).card
      ≤ ∑ _e ∈ P, 2 * r := Finset.sum_le_sum hbound
    _ = P.card * (2 * r) := by simp
    _ = 2 * r * P.card := Nat.mul_comm _ _

/-- Symmetric-irreflexive-relation specialization of `sum_sq_le_of_pair_load`:
given a finite universe `O : Finset α` and a symmetric irreflexive relation `R : α → α → Prop`,
let `P = (O.offDiag.image (fun p => s(p.1, p.2))).filter ...` be the unordered `R`-pairs in `O`. -/
theorem sum_sq_le_of_rel_pair_load {J α : Type*} [DecidableEq α]
    (S : Finset J) (O : Finset α) (B : J → Finset α) (R : α → α → Prop)
    (hR_symm : ∀ x y : α, R x y → R y x)
    (hB_sub : ∀ j ∈ S, B j ⊆ O)
    (hB_rel : ∀ j ∈ S, ∀ x ∈ B j, ∀ y ∈ B j, x ≠ y → R x y) (r : ℕ)
    (hload : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → R x y →
      (S.filter fun j => x ∈ B j ∧ y ∈ B j).card ≤ r) :
    let P : Finset (Sym2 α) :=
      (O.offDiag.image fun p => s(p.1, p.2)).filter fun e =>
        Sym2.lift ⟨R, fun _ _ => propext ⟨hR_symm _ _, hR_symm _ _⟩⟩ e
    ∑ j ∈ S, (B j).card ^ 2 ≤ (∑ j ∈ S, (B j).card) + 2 * r * P.card := by
  dsimp only
  let P : Finset (Sym2 α) :=
    (O.offDiag.image fun p => s(p.1, p.2)).filter fun e =>
      Sym2.lift ⟨R, fun _ _ => propext ⟨hR_symm _ _, hR_symm _ _⟩⟩ e
  refine sum_sq_le_of_pair_load S B P r ?_ ?_
  · intro j hjS x hx y hy hne
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(x, y),
      Finset.mem_offDiag.2 ⟨hB_sub j hjS hx, hB_sub j hjS hy, hne⟩, rfl⟩, ?_⟩
    simpa using hB_rel j hjS x hx y hy hne
  · intro x y hne hmem
    rcases Finset.mem_filter.1 hmem with ⟨himg, hRxy⟩
    rcases Finset.mem_image.1 himg with ⟨⟨a, b⟩, hab, hseq⟩
    rcases Finset.mem_offDiag.1 hab with ⟨haO, hbO, _⟩
    have heq : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
      simpa [Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk] using hseq
    have hxO : x ∈ O := by rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hyO : y ∈ O := by rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    exact hload x hxO y hyO hne (by simpa using hRxy)

end SecondFactorialMoment

/-! ## Section 2: Diagonals, Parallel Pairs, Shortcut-Surplus Identity, & Unweighted Short-Cycle Floor -/

section DiagonalsAndParallelNonadj

variable {V : Type u}

/-- Middle vertices of directed 2-paths from `i` to `j`: `O_i ∩ I_j`. -/
noncomputable def middleSet [Fintype V] [DecidableEq V] (D : Digraph V) (i j : V) : Finset V :=
  outNbhd D i ∩ inNbhd D j

@[simp]
lemma mem_middleSet [Fintype V] [DecidableEq V] {D : Digraph V} {i j u : V} :
    u ∈ middleSet D i j ↔ D.adj i u ∧ D.adj u j := by
  simp [middleSet, mem_outNbhd, mem_inNbhd]

/-- A pair `(i, j)` is a **diagonal** if there exist directed 2-paths both from `i` to `j`
and from `j` to `i`. -/
def IsDiagonal (D : Digraph V) (i j : V) : Prop :=
  (∃ u : V, D.adj i u ∧ D.adj u j) ∧ (∃ v : V, D.adj j v ∧ D.adj v i)

lemma isDiagonal_symm {D : Digraph V} {i j : V} :
    IsDiagonal D i j ↔ IsDiagonal D j i := by
  unfold IsDiagonal
  exact and_comm

lemma isDiagonal_iff_middleSet_nonempty [Fintype V] [DecidableEq V] {D : Digraph V} {i j : V} :
    IsDiagonal D i j ↔ (middleSet D i j).Nonempty ∧ (middleSet D j i).Nonempty := by
  simp [IsDiagonal, Finset.Nonempty, mem_middleSet]

lemma isDiagonal_implies_nonEdge {D : Digraph V} (hQ : QFree D 3) {i j : V}
    (hd : IsDiagonal D i j) : NonEdge D i j := by
  rcases hd with ⟨⟨u, hiu, huj⟩, ⟨v, hjv, hvi⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    subst heq
    exact hQ 2 (by omega) (by omega) ⟨i, u, hiu, i, huj, rfl⟩
  · intro hij
    exact hQ 3 (by omega) le_rfl ⟨i, j, hij, v, hjv, i, hvi, rfl⟩
  · intro hji
    exact hQ 3 (by omega) le_rfl ⟨j, i, hji, u, hiu, j, huj, rfl⟩

lemma isDiagonal_mono {D₁ D₂ : Digraph V} (hsub : Subdigraph D₁ D₂) {i j : V}
    (hd : IsDiagonal D₁ i j) : IsDiagonal D₂ i j := by
  rcases hd with ⟨⟨u, hiu, huj⟩, ⟨v, hjv, hvi⟩⟩
  exact ⟨⟨u, hsub _ _ hiu, hsub _ _ huj⟩, ⟨v, hsub _ _ hjv, hsub _ _ hvi⟩⟩

lemma isDiagonal_induce_imp {D : Digraph V} {W : Finset V} {i j : {v : V // v ∈ W}}
    (hd : IsDiagonal (D.induce W) i j) : IsDiagonal D i.1 j.1 := by
  rcases hd with ⟨⟨u, hiu, huj⟩, ⟨v, hjv, hvi⟩⟩
  exact ⟨⟨u.1, hiu, huj⟩, ⟨v.1, hjv, hvi⟩⟩

/-- Distinct vertices `u ≠ v` form a **parallel pair** if they belong to the same middle set
`O_i ∩ I_j` of some diagonal `(i, j)`. -/
def IsParallelPair (D : Digraph V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ i j : V, IsDiagonal D i j ∧ D.adj i u ∧ D.adj u j ∧ D.adj i v ∧ D.adj v j

lemma isParallelPair_symm {D : Digraph V} {u v : V} :
    IsParallelPair D u v ↔ IsParallelPair D v u := by
  unfold IsParallelPair
  constructor
  · rintro ⟨hne, i, j, hd, h1, h2, h3, h4⟩
    exact ⟨hne.symm, i, j, hd, h3, h4, h1, h2⟩
  · rintro ⟨hne, i, j, hd, h1, h2, h3, h4⟩
    exact ⟨hne.symm, i, j, hd, h3, h4, h1, h2⟩

lemma isParallelPair_irrefl {D : Digraph V} (u : V) : ¬ IsParallelPair D u u :=
  fun h => h.1 rfl

lemma isParallelPair_mono {D₁ D₂ : Digraph V} (hsub : Subdigraph D₁ D₂) {u v : V}
    (hp : IsParallelPair D₁ u v) : IsParallelPair D₂ u v := by
  rcases hp with ⟨hne, i, j, hd, h1, h2, h3, h4⟩
  exact ⟨hne, i, j, isDiagonal_mono hsub hd, hsub _ _ h1, hsub _ _ h2, hsub _ _ h3, hsub _ _ h4⟩

lemma isParallelPair_induce_imp {D : Digraph V} {W : Finset V} {u v : {x : V // x ∈ W}}
    (hp : IsParallelPair (D.induce W) u v) : IsParallelPair D u.1 v.1 := by
  rcases hp with ⟨hne, i, j, hd, h1, h2, h3, h4⟩
  exact ⟨Subtype.val_injective.ne hne, i.1, j.1, isDiagonal_induce_imp hd, h1, h2, h3, h4⟩

/-- Parallel-nonadjacent hypothesis: every parallel pair is a non-edge. -/
def ParallelNonadj (D : Digraph V) : Prop :=
  ∀ u v : V, IsParallelPair D u v → NonEdge D u v

/-- Stronger parallel no-short-path hypothesis: every parallel pair has no directed path of length
1 or 2 in either direction. -/
def ParallelNoShortPath (D : Digraph V) : Prop :=
  ∀ u v : V, IsParallelPair D u v →
    NonEdge D u v ∧ (∀ w : V, ¬ (D.adj u w ∧ D.adj w v)) ∧ (∀ w : V, ¬ (D.adj v w ∧ D.adj w u))

/-- Unique-square-per-diagonal hypothesis: every non-edge pair `{i, j}` belongs to at most one
directed square (`|O_i ∩ I_j| * |O_j ∩ I_i| ≤ 1`). -/
def UniqueSquare [Fintype V] [DecidableEq V] (D : Digraph V) : Prop :=
  ∀ i j : V, NonEdge D i j → (middleSet D i j).card * (middleSet D j i).card ≤ 1

lemma parallelNoShortPath_implies_parallelNonadj {D : Digraph V} (h : ParallelNoShortPath D) :
    ParallelNonadj D :=
  fun u v hp => (h u v hp).1

lemma parallelNonadj_mono {D₁ D₂ : Digraph V} (hsub : Subdigraph D₁ D₂) (h : ParallelNonadj D₂) :
    ParallelNonadj D₁ := by
  intro u v hp
  rcases h u v (isParallelPair_mono hsub hp) with ⟨hne, h1, h2⟩
  exact ⟨hne, fun h' => h1 (hsub _ _ h'), fun h' => h2 (hsub _ _ h')⟩

lemma parallelNoShortPath_mono {D₁ D₂ : Digraph V} (hsub : Subdigraph D₁ D₂)
    (h : ParallelNoShortPath D₂) : ParallelNoShortPath D₁ := by
  intro u v hp
  rcases h u v (isParallelPair_mono hsub hp) with ⟨⟨hne, h1, h2⟩, h3, h4⟩
  exact ⟨⟨hne, fun h' => h1 (hsub _ _ h'), fun h' => h2 (hsub _ _ h')⟩,
    fun w ⟨a, b⟩ => h3 w ⟨hsub _ _ a, hsub _ _ b⟩,
    fun w ⟨a, b⟩ => h4 w ⟨hsub _ _ a, hsub _ _ b⟩⟩

lemma parallelNonadj_induce {D : Digraph V} (h : ParallelNonadj D) (W : Finset V) :
    ParallelNonadj (D.induce W) := by
  intro u v hp
  rcases h u.1 v.1 (isParallelPair_induce_imp hp) with ⟨hne, h1, h2⟩
  exact ⟨fun heq => hne (congrArg Subtype.val heq), h1, h2⟩

lemma parallelNoShortPath_induce {D : Digraph V} (h : ParallelNoShortPath D) (W : Finset V) :
    ParallelNoShortPath (D.induce W) := by
  intro u v hp
  rcases h u.1 v.1 (isParallelPair_induce_imp hp) with ⟨⟨hne, h1, h2⟩, h3, h4⟩
  exact ⟨⟨fun heq => hne (congrArg Subtype.val heq), h1, h2⟩,
    fun w hw => h3 w.1 hw, fun w hw => h4 w.1 hw⟩

lemma uniqueSquare_no_parallelPair [Fintype V] [DecidableEq V] {D : Digraph V}
    (hQ : QFree D 3) (hUS : UniqueSquare D) {u v : V} : ¬ IsParallelPair D u v := by
  rintro ⟨hne, i, j, hd, hiu, huj, hiv, hvj⟩
  have hne_ij : NonEdge D i j := isDiagonal_implies_nonEdge hQ hd
  have hle := hUS i j hne_ij
  have hge2 : 2 ≤ (middleSet D i j).card := by
    have hsub : ({u, v} : Finset V) ⊆ middleSet D i j := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact mem_middleSet.2 ⟨hiu, huj⟩
      · rw [Finset.mem_singleton.1 hx']
        exact mem_middleSet.2 ⟨hiv, hvj⟩
    have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair hne
    exact hpair ▸ Finset.card_le_card hsub
  have hge1 : 1 ≤ (middleSet D j i).card :=
    Finset.card_pos.2 (isDiagonal_iff_middleSet_nonempty.1 hd).2
  have hmul : 2 ≤ (middleSet D i j).card * (middleSet D j i).card := by nlinarith
  omega

lemma uniqueSquare_implies_parallelNoShortPath [Fintype V] [DecidableEq V] {D : Digraph V}
    (hQ : QFree D 3) (hUS : UniqueSquare D) : ParallelNoShortPath D :=
  fun _ _ hp => (uniqueSquare_no_parallelPair hQ hUS hp).elim

lemma uniqueSquare_induce [Fintype V] [DecidableEq V] {D : Digraph V} (hUS : UniqueSquare D)
    (W : Finset V) : UniqueSquare (D.induce W) := by
  intro i j hne
  have hneD : NonEdge D i.1 j.1 := ⟨Subtype.val_injective.ne hne.1, hne.2.1, hne.2.2⟩
  have hle1 : (middleSet (D.induce W) i j).card ≤ (middleSet D i.1 j.1).card := by
    have himg : (middleSet (D.induce W) i j).image Subtype.val ⊆ middleSet D i.1 j.1 := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
      exact mem_middleSet.2 ((mem_middleSet (D := D.induce W)).1 hy)
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    exact Finset.card_le_card himg
  have hle2 : (middleSet (D.induce W) j i).card ≤ (middleSet D j.1 i.1).card := by
    have himg : (middleSet (D.induce W) j i).image Subtype.val ⊆ middleSet D j.1 i.1 := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
      exact mem_middleSet.2 ((mem_middleSet (D := D.induce W)).1 hy)
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    exact Finset.card_le_card himg
  exact (Nat.mul_le_mul hle1 hle2).trans (hUS i.1 j.1 hneD)

lemma uniqueSquare_mono [Fintype V] [DecidableEq V] {D₁ D₂ : Digraph V} (hsub : Subdigraph D₁ D₂)
    (hQ₂ : QFree D₂ 3) (hUS : UniqueSquare D₂) : UniqueSquare D₁ := by
  intro i j _hne
  by_cases hd : IsDiagonal D₁ i j
  · have hd₂ : IsDiagonal D₂ i j := isDiagonal_mono hsub hd
    have hne₂ : NonEdge D₂ i j := isDiagonal_implies_nonEdge hQ₂ hd₂
    have h1 : (middleSet D₁ i j).card ≤ (middleSet D₂ i j).card :=
      Finset.card_le_card fun u hu => by
        rcases mem_middleSet.1 hu with ⟨a, b⟩
        exact mem_middleSet.2 ⟨hsub _ _ a, hsub _ _ b⟩
    have h2 : (middleSet D₁ j i).card ≤ (middleSet D₂ j i).card :=
      Finset.card_le_card fun u hu => by
        rcases mem_middleSet.1 hu with ⟨a, b⟩
        exact mem_middleSet.2 ⟨hsub _ _ a, hsub _ _ b⟩
    exact (Nat.mul_le_mul h1 h2).trans (hUS i j hne₂)
  · rw [isDiagonal_iff_middleSet_nonempty, not_and_or, Finset.not_nonempty_iff_eq_empty,
      Finset.not_nonempty_iff_eq_empty] at hd
    rcases hd with h | h <;> simp [h]

section UnweightedShortCycle

variable [Fintype V] [DecidableEq V]

/-- Total count `G(D) = ∑_{(i,j) NonEdge} |O_i ∩ I_j|` of induced directed 2-paths. -/
noncomputable def inducedTwoPathCount (D : Digraph V) : ℕ :=
  ∑ i : V, ∑ j : V, if NonEdge D i j then (middleSet D i j).card else 0

/-- Shortcut-surplus count `U(D) = ∑_i nonEdgeCount (D.induce (O_i))`. -/
noncomputable def outNbhdNonEdgeSurplus (D : Digraph V) : ℕ :=
  ∑ i : V, nonEdgeCount (D.induce (outNbhd D i))

/-- Local 2-path vs shortcut decomposition at a fixed vertex `i` in a `QFree(3)` digraph. -/
lemma local_twoPath_shortcut_identity {D : Digraph V} (hQ : QFree D 3) (i : V) :
    (∑ j : V, if NonEdge D i j then (middleSet D i j).card else 0) +
      (arcSet (D.induce (outNbhd D i))).card =
    ∑ u ∈ outNbhd D i, (outNbhd D u).card := by
  let P : Finset (V × V) := (outNbhd D i).biUnion fun u => (outNbhd D u).image fun w => (u, w)
  have hPcard : P.card = ∑ u ∈ outNbhd D i, (outNbhd D u).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => ?_
      exact Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.1 hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.1 hp₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hPmem : ∀ p : V × V, p ∈ P ↔ D.adj i p.1 ∧ D.adj p.1 p.2 := by
    intro ⟨u, w⟩
    simp only [P, Finset.mem_biUnion, Finset.mem_image, mem_outNbhd, Prod.mk.injEq]
    constructor
    · rintro ⟨u', hiu', w', huw', rfl, rfl⟩
      exact ⟨hiu', huw'⟩
    · rintro ⟨hiu, huw⟩
      exact ⟨u, hiu, w, huw, rfl, rfl⟩
  let P_ind : Finset (V × V) := P.filter fun p => NonEdge D i p.2
  let P_sh : Finset (V × V) := P.filter fun p => D.adj i p.2
  have hdisj : Disjoint P_ind P_sh := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.1 h1).2.2.1 (Finset.mem_filter.1 h2).2
  have hunion : P_ind ∪ P_sh = P := by
    ext ⟨u, w⟩
    simp only [Finset.mem_union, P_ind, P_sh, Finset.mem_filter, hPmem]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨hiu, huw⟩
      by_cases hiw : D.adj i w
      · exact Or.inr ⟨⟨hiu, huw⟩, hiw⟩
      · refine Or.inl ⟨⟨hiu, huw⟩, ?_, hiw, ?_⟩
        · intro heq; subst heq
          exact hQ 2 (by omega) (by omega) ⟨i, u, hiu, i, huw, rfl⟩
        · intro hwi
          exact hQ 3 (by omega) le_rfl ⟨i, u, hiu, w, huw, i, hwi, rfl⟩
  have hInd_card : P_ind.card = ∑ j : V, if NonEdge D i j then (middleSet D i j).card else 0 := by
    have hfib : P_ind.card = ∑ j : V, (P_ind.filter fun p => p.2 = j).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    rw [hfib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hne : NonEdge D i j
    · simp only [hne, ↓reduceIte]
      refine Finset.card_nbij Prod.fst ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hp1, rfl⟩
        rcases Finset.mem_filter.1 hp1 with ⟨hpP, _⟩
        exact mem_middleSet.2 ((hPmem p).1 hpP)
      · intro p₁ hp₁ p₂ hp₂ hfst
        have h1 := (Finset.mem_filter.1 hp₁).2
        have h2 := (Finset.mem_filter.1 hp₂).2
        exact Prod.ext hfst (h1.trans h2.symm)
      · intro u hu
        rcases mem_middleSet.1 hu with ⟨hiu, huj⟩
        exact ⟨(u, j), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(hPmem _).2 ⟨hiu, huj⟩, hne⟩, rfl⟩, rfl⟩
    · simp only [hne, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hp1, rfl⟩
      exact hne (Finset.mem_filter.1 hp1).2
  have hSh_card : P_sh.card = (arcSet (D.induce (outNbhd D i))).card := by
    symm
    refine Finset.card_nbij (fun e => (e.1.1, e.2.1)) ?_ ?_ ?_
    · intro e he
      have hadj : D.adj e.1.1 e.2.1 := mem_arcSet.1 he
      exact Finset.mem_filter.2 ⟨(hPmem _).2 ⟨mem_outNbhd.1 e.1.2, hadj⟩, mem_outNbhd.1 e.2.2⟩
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · intro ⟨u, w⟩ hp
      rcases Finset.mem_filter.1 hp with ⟨hpP, hiw⟩
      rcases (hPmem _).1 hpP with ⟨hiu, huw⟩
      exact ⟨(⟨u, mem_outNbhd.2 hiu⟩, ⟨w, mem_outNbhd.2 hiw⟩), mem_arcSet.2 huw, rfl⟩
  rw [← hInd_card, ← hSh_card, ← Finset.card_union_of_disjoint hdisj, hunion, hPcard]

/-- On any oriented finite digraph `H` of order `m`, `2 * |arcSet H| + 2 * nonEdgeCount H + m = m ^ 2`. -/
lemma oriented_arc_nonEdge_card_identity {W : Type*} [Fintype W] [DecidableEq W]
    {H : Digraph W} (hOr : IsOriented H) :
    2 * (arcSet H).card + 2 * nonEdgeCount H + Fintype.card W = Fintype.card W * Fintype.card W := by
  have hne := two_mul_nonEdgeCount H
  let diag : Finset (W × W) := Finset.univ.filter fun p => p.1 = p.2
  let fwd : Finset (W × W) := arcSet H
  let bwd : Finset (W × W) := Finset.univ.filter fun p => H.adj p.2 p.1
  let non : Finset (W × W) := orderedNonEdges H
  have hdiag : diag.card = Fintype.card W := by
    refine Finset.card_nbij Prod.fst ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hfst
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      exact Prod.ext hfst (ha'.symm.trans (hfst.trans hb'))
    · intro w _; exact ⟨(w, w), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hbwd : bwd.card = fwd.card := by
    refine Finset.card_nbij Prod.swap ?_ ?_ ?_
    · intro p hp; exact mem_arcSet.2 (Finset.mem_filter.1 hp).2
    · intro _ _ _ _ h; exact Prod.swap_injective h
    · intro ⟨u, v⟩ hp; exact ⟨(v, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_arcSet.1 hp⟩, rfl⟩
  have hd1 : Disjoint diag fwd := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    have heq : u = v := (Finset.mem_filter.1 h1).2
    subst heq
    exact H.loopless u (mem_arcSet.1 h2)
  have hd2 : Disjoint (diag ∪ fwd) bwd := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    have hvu := (Finset.mem_filter.1 h2).2
    rcases Finset.mem_union.1 h1 with hd | hf
    · have heq : u = v := (Finset.mem_filter.1 hd).2
      subst heq
      exact H.loopless u hvu
    · exact hOr u v (mem_arcSet.1 hf) hvu
  have hd3 : Disjoint (diag ∪ fwd ∪ bwd) non := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    rcases mem_orderedNonEdges.1 h2 with ⟨hne', hna1, hna2⟩
    rcases Finset.mem_union.1 h1 with h12 | hb
    · rcases Finset.mem_union.1 h12 with hd | hf
      · exact hne' (Finset.mem_filter.1 hd).2
      · exact hna1 (mem_arcSet.1 hf)
    · exact hna2 (Finset.mem_filter.1 hb).2
  have huniv : diag ∪ fwd ∪ bwd ∪ non = Finset.univ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, diag, fwd, bwd, non,
      Finset.mem_filter, true_and, mem_arcSet, mem_orderedNonEdges, NonEdge]
    by_cases heq : u = v
    · exact Or.inl (Or.inl (Or.inl heq))
    · by_cases huv : H.adj u v
      · exact Or.inl (Or.inl (Or.inr huv))
      · by_cases hvu : H.adj v u
        · exact Or.inl (Or.inr hvu)
        · exact Or.inr ⟨heq, huv, hvu⟩
  have htot := congrArg Finset.card huniv
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, hdiag, hbwd, ← hne, Finset.card_univ, Fintype.card_prod] at htot
  dsimp only [fwd] at htot
  omega

/-- **Exact Shortcut-Surplus Identity:**
For every `r`-out-regular `QFree(3)` digraph `D` on `n = |V|` vertices,
1. `2 * G(D) = n * r * (r + 1) + 2 * U(D)`,
2. `G(D) = n * (r * (r + 1) / 2) + U(D)`, and
3. `G(D) ≤ n * r ^ 2`. -/
theorem shortcut_surplus_identity {D : Digraph V} (hQ : QFree D 3) {r : ℕ}
    (hreg : ∀ v : V, (outNbhd D v).card = r) :
    2 * inducedTwoPathCount D = Fintype.card V * r * (r + 1) + 2 * outNbhdNonEdgeSurplus D ∧
    inducedTwoPathCount D = Fintype.card V * (r * (r + 1) / 2) + outNbhdNonEdgeSurplus D ∧
    inducedTwoPathCount D ≤ Fintype.card V * r ^ 2 := by
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  have hloc : ∀ i : V,
      2 * (∑ j : V, if NonEdge D i j then (middleSet D i j).card else 0) =
        r * (r + 1) + 2 * nonEdgeCount (D.induce (outNbhd D i)) := fun i => by
    have h1 := local_twoPath_shortcut_identity hQ i
    have h2 : ∑ u ∈ outNbhd D i, (outNbhd D u).card = r * r := by
      simp [hreg]
    have hOr_i : IsOriented (D.induce (outNbhd D i)) := fun u v huv hvu => hOr u.1 v.1 huv hvu
    have h3 := oriented_arc_nonEdge_card_identity hOr_i
    rw [Fintype.card_coe, hreg i] at h3
    rw [h2] at h1
    have hrr : r * (r + 1) = r * r + r := by ring
    omega
  have h2G : 2 * inducedTwoPathCount D =
      Fintype.card V * r * (r + 1) + 2 * outNbhdNonEdgeSurplus D := by
    unfold inducedTwoPathCount outNbhdNonEdgeSurplus
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hloc i, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum]
    ring
  have heven : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
  have hG : inducedTwoPathCount D =
      Fintype.card V * (r * (r + 1) / 2) + outNbhdNonEdgeSurplus D := by
    have hdiv : 2 * (r * (r + 1) / 2) = r * (r + 1) := Nat.mul_div_cancel' heven
    have : 2 * (Fintype.card V * (r * (r + 1) / 2) + outNbhdNonEdgeSurplus D) =
        Fintype.card V * r * (r + 1) + 2 * outNbhdNonEdgeSurplus D := by
      calc 2 * (Fintype.card V * (r * (r + 1) / 2) + outNbhdNonEdgeSurplus D)
          = Fintype.card V * (2 * (r * (r + 1) / 2)) + 2 * outNbhdNonEdgeSurplus D := by ring
        _ = Fintype.card V * (r * (r + 1)) + 2 * outNbhdNonEdgeSurplus D := by rw [hdiv]
        _ = Fintype.card V * r * (r + 1) + 2 * outNbhdNonEdgeSurplus D := by ring
    omega
  have hle : inducedTwoPathCount D ≤ Fintype.card V * r ^ 2 := by
    unfold inducedTwoPathCount
    calc ∑ i : V, ∑ j : V, (if NonEdge D i j then (middleSet D i j).card else 0)
        ≤ ∑ i : V, ∑ u ∈ outNbhd D i, (outNbhd D u).card :=
          Finset.sum_le_sum fun i _ => by linarith [local_twoPath_shortcut_identity hQ i]
      _ = ∑ _i : V, r * r := Finset.sum_congr rfl fun i _ => by simp [hreg]
      _ = Fintype.card V * r ^ 2 := by simp [sq]
  exact ⟨h2G, hG, hle⟩

omit [DecidableEq V] in
/-- Every finite digraph with minimum out-degree at least `r` contains an `r`-out-regular spanning
subdigraph. -/
lemma exists_outRegular_subdigraph (D : Digraph V) {r : ℕ}
    (hdeg : ∀ v : V, r ≤ (outNbhd D v).card) :
    ∃ D' : Digraph V, Subdigraph D' D ∧ ∀ v : V, (outNbhd D' v).card = r := by
  have hpick : ∀ v : V, ∃ S : Finset V, S ⊆ outNbhd D v ∧ S.card = r :=
    fun v => Finset.exists_subset_card_eq (hdeg v)
  choose S hS_sub hS_card using hpick
  refine ⟨⟨fun u v => v ∈ S u, fun v hv => D.loopless v (mem_outNbhd.1 (hS_sub v hv))⟩,
    fun u v huv => mem_outNbhd.1 (hS_sub u huv), fun v => ?_⟩
  have heq : outNbhd ⟨fun u w => w ∈ S u, fun w hw => D.loopless w (mem_outNbhd.1 (hS_sub w hw))⟩ v = S v := by
    ext w; simp [mem_outNbhd]
  rw [heq, hS_card v]

/-- **Unweighted Parallel-Nonadjacent Short-Cycle Floor (`3 * δ⁺ + 1 ≤ |V|`):**
If every parallel pair in a nonempty `QFree(3)` digraph `D` is nonadjacent (allowing unbounded
parallel multiplicities and unbounded squares per diagonal), then `3 * r + 1 ≤ |V|` whenever
every vertex has out-degree at least `r`. -/
theorem parallel_nonadj_three_outdeg_le [Nonempty V] {D : Digraph V} (hQ : QFree D 3)
    (hPN : ParallelNonadj D) {r : ℕ} (hdeg : ∀ v : V, r ≤ (outNbhd D v).card) :
    3 * r + 1 ≤ Fintype.card V := by
  by_cases hr0 : r = 0
  · subst hr0
    have := Fintype.card_pos (α := V)
    omega
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
  obtain ⟨H, hsub, hreg⟩ := exists_outRegular_subdigraph D hdeg
  have hQH : QFree H 3 := qFree_mono hsub hQ
  have hOrH : IsOriented H := isOriented_of_qFree (by omega) hQH
  have hPNH : ParallelNonadj H := parallelNonadj_mono hsub hPN
  by_contra hlt
  push Not at hlt
  set n : ℕ := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_le : n ≤ 3 * r := by omega
  set G : ℕ := inducedTwoPathCount H
  set U : ℕ := outNbhdNonEdgeSurplus H
  set γ : ℕ := nonEdgeCount H
  obtain ⟨h2G, _, hG_le⟩ := shortcut_surplus_identity hQH hreg
  -- Step 1: `2 * γ + n ≤ n * r` (since `|arcSet H| = n * r` and `n ≤ 3 * r`).
  have harc_card : (arcSet H).card = n * r := by
    have hfib : (arcSet H).card = ∑ v : V, ((arcSet H).filter fun e => e.1 = v).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    rw [hfib]
    have hterm : ∀ v : V, ((arcSet H).filter fun e => e.1 = v).card = (outNbhd H v).card := fun v => by
      refine Finset.card_nbij Prod.snd ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.1 he with ⟨heA, rfl⟩
        exact mem_outNbhd.2 (mem_arcSet.1 heA)
      · intro a ha b hb hsnd
        have ha1 := (Finset.mem_filter.1 ha).2
        have hb1 := (Finset.mem_filter.1 hb).2
        exact Prod.ext (ha1.trans hb1.symm) hsnd
      · intro w hw
        exact ⟨(v, w), Finset.mem_filter.2 ⟨mem_arcSet.2 (mem_outNbhd.1 hw), rfl⟩, rfl⟩
    simp_rw [hterm, hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rfl
  have hor_id := oriented_arc_nonEdge_card_identity hOrH
  rw [harc_card] at hor_id
  have h2γ_le : 2 * γ + n ≤ n * r := by
    have hnn : n * n ≤ n * (3 * r) := Nat.mul_le_mul_left n hn_le
    nlinarith
  -- Step 2: Lower bound `2 * r * (n * r + U) ≤ 2 * r * (G - r * γ)` in `ℤ`.
  have hlb_Z : ((n : ℤ) * r + U) ≤ (G : ℤ) - (r : ℤ) * γ := by
    have h2G_Z : 2 * (G : ℤ) = (n : ℤ) * r * (r + 1) + 2 * U := by exact_mod_cast h2G
    have h2γ_Z : 2 * (γ : ℤ) + n ≤ (n : ℤ) * r := by exact_mod_cast h2γ_le
    nlinarith
  -- Step 3: Upper bound `2 * r * (G - r * γ) ≤ ∑_{i, j diag} |middleSet H i j|^2` in `ℤ`.
  set M : ℕ := ∑ i : V, ∑ j : V, if IsDiagonal H i j then (middleSet H i j).card ^ 2 else 0
  have hub1_Z : 2 * (r : ℤ) * ((G : ℤ) - (r : ℤ) * γ) ≤ (M : ℤ) := by
    have hG_sym : (G : ℤ) = ∑ e ∈ nonEdgePairs H,
        Sym2.lift ⟨fun i j => ((middleSet H i j).card : ℤ) + ((middleSet H j i).card : ℤ),
          fun _ _ => add_comm _ _⟩ e := by
      have hord : (G : ℤ) = ∑ p ∈ orderedNonEdges H, ((middleSet H p.1 p.2).card : ℤ) := by
        unfold G inducedTwoPathCount
        push_cast
        rw [← Finset.sum_product']
        have hfilt : orderedNonEdges H = (Finset.univ ×ˢ Finset.univ).filter fun p => NonEdge H p.1 p.2 := by
          ext ⟨u, v⟩; simp [orderedNonEdges]
        rw [hfilt, Finset.sum_filter]
      rw [hord, ← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V => s(p.1, p.2))
        (t := nonEdgePairs H) (fun p hp => mem_nonEdgePairs_mk.2 (mem_orderedNonEdges.1 hp))]
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ u v =>
        have huv : NonEdge H u v := mem_nonEdgePairs_mk.1 he
        have hfib_eq : (orderedNonEdges H).filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, mem_orderedNonEdges, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
          constructor
          · rintro ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨nonEdge_symm.1 huv, Or.inr ⟨rfl, rfl⟩⟩
        rw [hfib_eq, Finset.sum_pair (fun h => huv.1 (Prod.mk.inj h).1)]
        simp
    have hM_sym : (M : ℤ) = ∑ e ∈ nonEdgePairs H,
        Sym2.lift ⟨fun i j =>
          if IsDiagonal H i j then ((middleSet H i j).card : ℤ) ^ 2 + ((middleSet H j i).card : ℤ) ^ 2
          else 0,
          fun i j => by
            by_cases hd : IsDiagonal H i j
            · simp only [hd, isDiagonal_symm.1 hd, ↓reduceIte]; ring
            · simp only [hd, mt isDiagonal_symm.2 hd, ↓reduceIte]⟩ e := by
      have hord : (M : ℤ) = ∑ p ∈ orderedNonEdges H,
          if IsDiagonal H p.1 p.2 then ((middleSet H p.1 p.2).card : ℤ) ^ 2 else 0 := by
        unfold M
        push_cast
        rw [← Finset.sum_product']
        have hfilt : orderedNonEdges H = (Finset.univ ×ˢ Finset.univ).filter fun p => NonEdge H p.1 p.2 := by
          ext ⟨u, v⟩; simp [orderedNonEdges]
        rw [hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => ?_
        by_cases hd : IsDiagonal H u v
        · simp [hd, isDiagonal_implies_nonEdge hQH hd]
        · simp [hd]
      rw [hord, ← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V => s(p.1, p.2))
        (t := nonEdgePairs H) (fun p hp => mem_nonEdgePairs_mk.2 (mem_orderedNonEdges.1 hp))]
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ u v =>
        have huv : NonEdge H u v := mem_nonEdgePairs_mk.1 he
        have hfib_eq : (orderedNonEdges H).filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, mem_orderedNonEdges, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
          constructor
          · rintro ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨nonEdge_symm.1 huv, Or.inr ⟨rfl, rfl⟩⟩
        rw [hfib_eq, Finset.sum_pair (fun h => huv.1 (Prod.mk.inj h).1)]
        simp only [Sym2.lift_mk]
        by_cases hd : IsDiagonal H u v
        · simp [hd, isDiagonal_symm.1 hd]
        · simp [hd, mt isDiagonal_symm.2 hd]
    have hγ_sum : (r : ℤ) * (γ : ℤ) = ∑ _e ∈ nonEdgePairs H, (r : ℤ) := by
      simp [γ, nonEdgeCount, mul_comm]
    rw [hG_sym, hγ_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, hM_sym]
    refine Finset.sum_le_sum fun e _ => ?_
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Sym2.lift_mk]
      set k : ℤ := ((middleSet H i j).card : ℤ)
      set l : ℤ := ((middleSet H j i).card : ℤ)
      have hk_le : k ≤ r := by
        have : (middleSet H i j).card ≤ (outNbhd H i).card :=
          Finset.card_le_card Finset.inter_subset_left
        rw [hreg i] at this
        dsimp only [k]; exact_mod_cast this
      have hl_le : l ≤ r := by
        have : (middleSet H j i).card ≤ (outNbhd H j).card :=
          Finset.card_le_card Finset.inter_subset_left
        rw [hreg j] at this
        dsimp only [l]; exact_mod_cast this
      by_cases hd : IsDiagonal H i j
      · simp only [hd, ↓reduceIte]
        nlinarith [sq_nonneg (k - r), sq_nonneg (l - r)]
      · simp only [hd, ↓reduceIte]
        rw [isDiagonal_iff_middleSet_nonempty, not_and_or, Finset.not_nonempty_iff_eq_empty,
          Finset.not_nonempty_iff_eq_empty] at hd
        rcases hd with h | h
        · have hk0 : k = 0 := by simp [k, h]
          nlinarith
        · have hl0 : l = 0 := by simp [l, h]
          nlinarith
  -- Step 4: Apply `sum_sq_le_of_pair_load` at each `i` to bound `M ≤ G + 2 * r * U`.
  have hM_le : M ≤ G + 2 * r * U := by
    have hrow : ∀ i : V,
        (∑ j : V, if IsDiagonal H i j then (middleSet H i j).card ^ 2 else 0) ≤
          (∑ j : V, if NonEdge H i j then (middleSet H i j).card else 0) +
          2 * r * nonEdgeCount (H.induce (outNbhd H i)) := fun i => by
      let S_i : Finset V := Finset.univ.filter (IsDiagonal H i)
      let P_i : Finset (Sym2 V) :=
        (nonEdgePairs (H.induce (outNbhd H i))).image (Sym2.map Subtype.val)
      have hP_card : P_i.card = nonEdgeCount (H.induce (outNbhd H i)) :=
        Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
      have hsum_lhs : (∑ j : V, if IsDiagonal H i j then (middleSet H i j).card ^ 2 else 0) =
          ∑ j ∈ S_i, (middleSet H i j).card ^ 2 := by
        rw [← Finset.sum_filter]
      have hsum_lin : ∑ j ∈ S_i, (middleSet H i j).card ≤
          ∑ j : V, if NonEdge H i j then (middleSet H i j).card else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hd : IsDiagonal H i j
        · simp [hd, isDiagonal_implies_nonEdge hQH hd]
        · simp [hd]
      have hmom := sum_sq_le_of_pair_load S_i (middleSet H i) P_i r
        (fun j hjS x hx y hy hne => by
          have hd : IsDiagonal H i j := (Finset.mem_filter.1 hjS).2
          rcases mem_middleSet.1 hx with ⟨hix, hxj⟩
          rcases mem_middleSet.1 hy with ⟨hiy, hyj⟩
          have hpar : IsParallelPair H x y := ⟨hne, i, j, hd, hix, hxj, hiy, hyj⟩
          have hne_xy : NonEdge H x y := hPNH x y hpar
          refine Finset.mem_image.2 ⟨s(⟨x, mem_outNbhd.2 hix⟩, ⟨y, mem_outNbhd.2 hiy⟩), ?_, rfl⟩
          exact mem_nonEdgePairs_mk.2 ⟨fun h => hne (congrArg Subtype.val h), hne_xy.2.1, hne_xy.2.2⟩)
        (fun x y _ _ => by
          have hsub_out : S_i.filter (fun j => x ∈ middleSet H i j ∧ y ∈ middleSet H i j) ⊆
              outNbhd H x := fun j hj =>
            mem_outNbhd.2 (mem_middleSet.1 (Finset.mem_filter.1 hj).2.1).2
          exact (Finset.card_le_card hsub_out).trans (hreg x).le)
      rw [hP_card] at hmom
      rw [hsum_lhs]
      omega
    calc M = ∑ i : V, ∑ j : V, if IsDiagonal H i j then (middleSet H i j).card ^ 2 else 0 := rfl
      _ ≤ ∑ i : V, ((∑ j : V, if NonEdge H i j then (middleSet H i j).card else 0) +
            2 * r * nonEdgeCount (H.induce (outNbhd H i))) := Finset.sum_le_sum fun i _ => hrow i
      _ = G + 2 * r * U := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  -- Step 5: `2 * r * (n * r + U) ≤ M ≤ G + 2 * r * U ≤ n * r^2 + 2 * r * U` contradicts `n * r^2 > 0`!
  have hM_le_Z : (M : ℤ) ≤ (n : ℤ) * r ^ 2 + 2 * r * U := by
    have : M ≤ n * r ^ 2 + 2 * r * U := hM_le.trans (Nat.add_le_add_right hG_le _)
    exact_mod_cast this
  have hnr2_pos : (0 : ℤ) < (n : ℤ) * (r : ℤ) ^ 2 := by positivity
  nlinarith

/-- **Unweighted Dense `QFree(3)` Diagnostic (`≥ 3 * r` Squares on a Single Diagonal):**
Any nonempty `QFree(3)` digraph with minimum out-degree `≥ r ≥ 1` and order `|V| ≤ 3 * r`
must possess a non-edge diagonal belonging to at least `3 * r` directed squares. -/
theorem qFree3_dense_has_three_r_squares [Nonempty V] {D : Digraph V} (hQ : QFree D 3)
    {r : ℕ} (hr : 1 ≤ r) (hdeg : ∀ v : V, r ≤ (outNbhd D v).card)
    (hn_le : Fintype.card V ≤ 3 * r) :
    ∃ i j : V, NonEdge D i j ∧ 3 * r ≤ (middleSet D i j).card * (middleSet D j i).card := by
  obtain ⟨H, hsub, hreg⟩ := exists_outRegular_subdigraph D hdeg
  have hQH : QFree H 3 := qFree_mono hsub hQ
  have hOrH : IsOriented H := isOriented_of_qFree (by omega) hQH
  set n : ℕ := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos
  obtain ⟨h2G, _, _⟩ := shortcut_surplus_identity hQH hreg
  have harc_card : (arcSet H).card = n * r := by
    have hfib : (arcSet H).card = ∑ v : V, ((arcSet H).filter fun e => e.1 = v).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    rw [hfib]
    have hterm : ∀ v : V, ((arcSet H).filter fun e => e.1 = v).card = (outNbhd H v).card := fun v => by
      refine Finset.card_nbij Prod.snd ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.1 he with ⟨heA, rfl⟩
        exact mem_outNbhd.2 (mem_arcSet.1 heA)
      · intro a ha b hb hsnd
        exact Prod.ext ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm) hsnd
      · intro w hw
        exact ⟨(v, w), Finset.mem_filter.2 ⟨mem_arcSet.2 (mem_outNbhd.1 hw), rfl⟩, rfl⟩
    simp_rw [hterm, hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rfl
  have hor_id := oriented_arc_nonEdge_card_identity hOrH
  rw [harc_card] at hor_id
  have h2γ_le : 2 * nonEdgeCount H + n ≤ n * r := by
    have hnn : n * n ≤ n * (3 * r) := Nat.mul_le_mul_left n hn_le
    nlinarith
  have hstrict : (r + 2) * (2 * nonEdgeCount H) < 2 * inducedTwoPathCount H := by
    have h1 : (r + 2) * (2 * nonEdgeCount H) + (r + 2) * n ≤ (r + 2) * (n * r) := by
      have := Nat.mul_le_mul_left (r + 2) h2γ_le
      linarith
    have h2 : (r + 2) * (n * r) - (r + 2) * n < n * r * (r + 1) := by
      have : (r + 2) * (n * r) < n * r * (r + 1) + (r + 2) * n := by
        have hnr : n * r + 2 * n = n * (r + 2) := by ring
        nlinarith
      omega
    nlinarith
  have hex : ∃ e ∈ nonEdgePairs H,
      r + 3 ≤ Sym2.lift ⟨fun i j => (middleSet H i j).card + (middleSet H j i).card,
        fun _ _ => add_comm _ _⟩ e := by
    by_contra hno
    push Not at hno
    have hG_sym : inducedTwoPathCount H = ∑ e ∈ nonEdgePairs H,
        Sym2.lift ⟨fun i j => (middleSet H i j).card + (middleSet H j i).card,
          fun _ _ => add_comm _ _⟩ e := by
      have hord : inducedTwoPathCount H = ∑ p ∈ orderedNonEdges H, (middleSet H p.1 p.2).card := by
        unfold inducedTwoPathCount
        rw [← Finset.sum_product']
        have hfilt : orderedNonEdges H = (Finset.univ ×ˢ Finset.univ).filter fun p => NonEdge H p.1 p.2 := by
          ext ⟨u, v⟩; simp [orderedNonEdges]
        rw [hfilt, Finset.sum_filter]
      rw [hord, ← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V => s(p.1, p.2))
        (t := nonEdgePairs H) (fun p hp => mem_nonEdgePairs_mk.2 (mem_orderedNonEdges.1 hp))]
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ u v =>
        have huv : NonEdge H u v := mem_nonEdgePairs_mk.1 he
        have hfib_eq : (orderedNonEdges H).filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, mem_orderedNonEdges, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
          constructor
          · rintro ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨nonEdge_symm.1 huv, Or.inr ⟨rfl, rfl⟩⟩
        rw [hfib_eq, Finset.sum_pair (fun h => huv.1 (Prod.mk.inj h).1)]
        simp
    have hle : inducedTwoPathCount H ≤ (r + 2) * nonEdgeCount H := by
      rw [hG_sym]
      calc ∑ e ∈ nonEdgePairs H, Sym2.lift ⟨fun i j => (middleSet H i j).card + (middleSet H j i).card,
              fun _ _ => add_comm _ _⟩ e
          ≤ ∑ _e ∈ nonEdgePairs H, (r + 2) := Finset.sum_le_sum fun e he => by
              have := hno e he; omega
        _ = (r + 2) * nonEdgeCount H := by simp [nonEdgeCount, mul_comm]
    nlinarith
  obtain ⟨e, heP, hsum_ge⟩ := hex
  induction e using Sym2.ind with
  | _ i j =>
    simp only [Sym2.lift_mk] at hsum_ge
    set k : ℕ := (middleSet H i j).card
    set l : ℕ := (middleSet H j i).card
    have hk_le : k ≤ r := (Finset.card_le_card Finset.inter_subset_left).trans (hreg i).le
    have hl_le : l ≤ r := (Finset.card_le_card Finset.inter_subset_left).trans (hreg j).le
    have hprod_H : 3 * r ≤ k * l := by
      have : (r - k) * (r - l) ≥ 0 := Nat.zero_le _
      zify [hk_le, hl_le] at hsum_ge ⊢
      nlinarith
    have hk_pos : 0 < k := by
      by_contra h0; push Not at h0
      have : k = 0 := by omega
      rw [this, zero_mul] at hprod_H; omega
    have hl_pos : 0 < l := by
      by_contra h0; push Not at h0
      have : l = 0 := by omega
      rw [this, mul_zero] at hprod_H; omega
    have hd_H : IsDiagonal H i j :=
      isDiagonal_iff_middleSet_nonempty.2 ⟨Finset.card_pos.1 hk_pos, Finset.card_pos.1 hl_pos⟩
    have hd_D : IsDiagonal D i j := isDiagonal_mono hsub hd_H
    have hne_D : NonEdge D i j := isDiagonal_implies_nonEdge hQ hd_D
    have hk_mono : k ≤ (middleSet D i j).card :=
      Finset.card_le_card fun u hu => by
        rcases mem_middleSet.1 hu with ⟨a, b⟩
        exact mem_middleSet.2 ⟨hsub _ _ a, hsub _ _ b⟩
    have hl_mono : l ≤ (middleSet D j i).card :=
      Finset.card_le_card fun u hu => by
        rcases mem_middleSet.1 hu with ⟨a, b⟩
        exact mem_middleSet.2 ⟨hsub _ _ a, hsub _ _ b⟩
    exact ⟨i, j, hne_D, hprod_H.trans (Nat.mul_le_mul hk_mono hl_mono)⟩

end UnweightedShortCycle

end DiagonalsAndParallelNonadj

/-! ## Section 3: Symmetric Opposite-Diagonal Harmonic Inequality -/

section ReciprocalIncidence

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Weighted middle mass `k_{ij} = w(O_i ∩ I_j)`. -/
noncomputable def midMass (D : Digraph V) (w : V → ℝ) (i j : V) : ℝ :=
  mass w (middleSet D i j)

/-- Average middle mass `a_{ij} = (k_{ij} + l_{ij}) / 2`. -/
noncomputable def avgMidMass (D : Digraph V) (w : V → ℝ) (i j : V) : ℝ :=
  (midMass D w i j + midMass D w j i) / 2

/-- Antisymmetric middle-mass bias `d_{ij} = (k_{ij} - l_{ij}) / (k_{ij} + l_{ij})` (`0` when `a_{ij} = 0`). -/
noncomputable def midBias (D : Digraph V) (w : V → ℝ) (i j : V) : ℝ :=
  if midMass D w i j + midMass D w j i = 0 then 0
  else (midMass D w i j - midMass D w j i) / (midMass D w i j + midMass D w j i)

/-- Harmonic variance factor `ρ_{ij} = 1 - d_{ij}^2`. -/
noncomputable def midRho (D : Digraph V) (w : V → ℝ) (i j : V) : ℝ :=
  1 - (midBias D w i j) ^ 2

/-- Opposite-diagonal incidence `p ~ q` on ordered vertex pairs: `p` and `q` are opposite
diagonals of a common directed 4-cycle (allowing both orientations of `p` and `q`). -/
def OppDiag (D : Digraph V) (p q : V × V) : Prop :=
  (D.adj p.1 q.1 ∧ D.adj q.1 p.2 ∧ D.adj p.2 q.2 ∧ D.adj q.2 p.1) ∨
  (D.adj p.1 q.2 ∧ D.adj q.2 p.2 ∧ D.adj p.2 q.1 ∧ D.adj q.1 p.1)

/-- Harmonic opposite-diagonal sum `S = ∑_{(i, j) NonEdge} w_i w_j ρ_{ij} a_{ij}`. -/
noncomputable def harmonicSquareSum (D : Digraph V) (w : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V,
    if NonEdge D i j then w i * w j * midRho D w i j * avgMidMass D w i j else 0

/-- Endpoint non-edge sum `D_0 = ∑_i w_i^2 w(R_i)`. -/
noncomputable def endpointNonEdgeSum (D : Digraph V) (w : V → ℝ) : ℝ :=
  ∑ i : V, (w i) ^ 2 * mass w (nonNbhd D i)

lemma midMass_nonneg (D : Digraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (i j : V) :
    0 ≤ midMass D w i j :=
  mass_nonneg hw _

lemma avgMidMass_nonneg (D : Digraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (i j : V) :
    0 ≤ avgMidMass D w i j := by
  unfold avgMidMass
  linarith [midMass_nonneg D hw i j, midMass_nonneg D hw j i]

lemma avgMidMass_symm (D : Digraph V) (w : V → ℝ) (i j : V) :
    avgMidMass D w j i = avgMidMass D w i j := by
  unfold avgMidMass; ring

lemma midBias_antisymm (D : Digraph V) (w : V → ℝ) (i j : V) :
    midBias D w j i = -midBias D w i j := by
  unfold midBias
  have hcomm : midMass D w j i + midMass D w i j = midMass D w i j + midMass D w j i := add_comm _ _
  rw [hcomm]
  split_ifs
  · ring
  · ring

lemma midRho_symm (D : Digraph V) (w : V → ℝ) (i j : V) :
    midRho D w j i = midRho D w i j := by
  unfold midRho
  rw [midBias_antisymm, neg_sq]

lemma abs_midBias_le_one (D : Digraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (i j : V) :
    |midBias D w i j| ≤ 1 := by
  unfold midBias
  have hk : 0 ≤ midMass D w i j := midMass_nonneg D hw i j
  have hl : 0 ≤ midMass D w j i := midMass_nonneg D hw j i
  split_ifs with h0
  · simp
  · have hpos : 0 < midMass D w i j + midMass D w j i := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
    constructor <;> linarith

lemma midRho_nonneg (D : Digraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (i j : V) :
    0 ≤ midRho D w i j := by
  unfold midRho
  have h := abs_midBias_le_one D hw i j
  rw [abs_le] at h
  nlinarith

lemma midRho_le_one (D : Digraph V) (w : V → ℝ) (i j : V) :
    midRho D w i j ≤ 1 := by
  unfold midRho
  linarith [sq_nonneg (midBias D w i j)]

lemma midMass_eq_avgMidMass_mul_one_add_bias (D : Digraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (i j : V) :
    midMass D w i j = avgMidMass D w i j * (1 + midBias D w i j) := by
  unfold avgMidMass midBias
  have hk : 0 ≤ midMass D w i j := midMass_nonneg D hw i j
  have hl : 0 ≤ midMass D w j i := midMass_nonneg D hw j i
  split_ifs with h0
  · have hk0 : midMass D w i j = 0 := by linarith
    have hl0 : midMass D w j i = 0 := by linarith
    simp [hk0, hl0]
  · field_simp [h0]; ring

lemma midMass_mul_eq_midRho_mul_avgMidMass_sq (D : Digraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (i j : V) :
    midMass D w i j * midMass D w j i = midRho D w i j * (avgMidMass D w i j) ^ 2 := by
  have h1 := midMass_eq_avgMidMass_mul_one_add_bias D hw i j
  have h2 := midMass_eq_avgMidMass_mul_one_add_bias D hw j i
  rw [avgMidMass_symm, midBias_antisymm] at h2
  rw [h1, h2, midRho]
  ring

omit [Fintype V] [DecidableEq V] in
lemma oppDiag_symm {D : Digraph V} {p q : V × V} : OppDiag D p q ↔ OppDiag D q p := by
  unfold OppDiag
  tauto

omit [Fintype V] [DecidableEq V] in
lemma oppDiag_implies_isDiagonal {D : Digraph V} {p q : V × V} (h : OppDiag D p q) :
    IsDiagonal D p.1 p.2 ∧ IsDiagonal D q.1 q.2 := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact ⟨⟨⟨q.1, h1, h2⟩, ⟨q.2, h3, h4⟩⟩, ⟨⟨p.2, h2, h3⟩, ⟨p.1, h4, h1⟩⟩⟩
  · exact ⟨⟨⟨q.2, h1, h2⟩, ⟨q.1, h3, h4⟩⟩, ⟨⟨p.1, h4, h1⟩, ⟨p.2, h2, h3⟩⟩⟩

omit [Fintype V] [DecidableEq V] in
lemma oppDiag_implies_nonEdge {D : Digraph V} (hQ : QFree D 3) {p q : V × V} (h : OppDiag D p q) :
    NonEdge D p.1 p.2 ∧ NonEdge D q.1 q.2 := by
  obtain ⟨h1, h2⟩ := oppDiag_implies_isDiagonal h
  exact ⟨isDiagonal_implies_nonEdge hQ h1, isDiagonal_implies_nonEdge hQ h2⟩

lemma sum_oppDiag_eq_two_mul_midMass_mul {D : Digraph V} (hOr : IsOriented D) (w : V → ℝ)
    (p : V × V) :
    ∑ q : V × V, (if OppDiag D p q then w q.1 * w q.2 else 0) =
      2 * midMass D w p.1 p.2 * midMass D w p.2 p.1 := by
  have hsplit : ∀ q : V × V, (if OppDiag D p q then w q.1 * w q.2 else 0) =
      (if q.1 ∈ middleSet D p.1 p.2 ∧ q.2 ∈ middleSet D p.2 p.1 then w q.1 * w q.2 else 0) +
      (if q.2 ∈ middleSet D p.1 p.2 ∧ q.1 ∈ middleSet D p.2 p.1 then w q.1 * w q.2 else 0) := by
    intro ⟨u, v⟩
    simp only [OppDiag, mem_middleSet]
    by_cases h1 : (D.adj p.1 u ∧ D.adj u p.2) ∧ (D.adj p.2 v ∧ D.adj v p.1)
    · have h2 : ¬ ((D.adj p.1 v ∧ D.adj v p.2) ∧ (D.adj p.2 u ∧ D.adj u p.1)) := by
        rintro ⟨_, _, hup⟩
        exact hOr p.1 u h1.1.1 hup
      simp [h1, h2]
    · by_cases h2 : (D.adj p.1 v ∧ D.adj v p.2) ∧ (D.adj p.2 u ∧ D.adj u p.1)
      · simp [h1, h2]
      · have ho : ¬ ((D.adj p.1 u ∧ D.adj u p.2 ∧ D.adj p.2 v ∧ D.adj v p.1) ∨
            (D.adj p.1 v ∧ D.adj v p.2 ∧ D.adj p.2 u ∧ D.adj u p.1)) := by
          rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
          · exact h1 ⟨⟨a, b⟩, ⟨c, d⟩⟩
          · exact h2 ⟨⟨a, b⟩, ⟨c, d⟩⟩
        simp [ho, h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib, Fintype.sum_prod_type]
  have hA : ∑ u : V, ∑ v : V,
      (if u ∈ middleSet D p.1 p.2 ∧ v ∈ middleSet D p.2 p.1 then w u * w v else 0) =
      midMass D w p.1 p.2 * midMass D w p.2 p.1 := by
    unfold midMass mass
    rw [Finset.sum_mul]
    have h1 : ∀ u : V, ∑ v : V, (if u ∈ middleSet D p.1 p.2 ∧ v ∈ middleSet D p.2 p.1 then w u * w v else 0) =
        if u ∈ middleSet D p.1 p.2 then w u * ∑ v ∈ middleSet D p.2 p.1, w v else 0 := fun u => by
      by_cases hu : u ∈ middleSet D p.1 p.2
      · simp only [hu, true_and, ↓reduceIte, Finset.mul_sum, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      · simp [hu]
    simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hB : ∑ u : V, ∑ v : V,
      (if v ∈ middleSet D p.1 p.2 ∧ u ∈ middleSet D p.2 p.1 then w u * w v else 0) =
      midMass D w p.1 p.2 * midMass D w p.2 p.1 := by
    rw [Finset.sum_comm]
    have hrew : ∀ v u : V,
        (if v ∈ middleSet D p.1 p.2 ∧ u ∈ middleSet D p.2 p.1 then w u * w v else 0) =
        if v ∈ middleSet D p.1 p.2 ∧ u ∈ middleSet D p.2 p.1 then w v * w u else 0 := fun _ _ => by
      split_ifs <;> ring
    simp_rw [hrew]
    exact hA
  rw [hA, hB]; ring

/-- **Symmetric Opposite-Diagonal Harmonic Inequality (`reciprocal_incidence_bound`):**
For every finite `QFree(3)` digraph `D`, nonnegative vertex weights `w ≥ 0`, and any function
`U : V × V → ℝ` dominating every opposite diagonal's average middle mass
(`OppDiag D p q → avgMidMass D w q.1 q.2 ≤ U p`),
`harmonicSquareSum D w ≤ ∑ p : V × V, if IsDiagonal D p.1 p.2 then w p.1 * w p.2 * midRho D w p.1 p.2 * U p else 0`. -/
theorem reciprocal_incidence_bound {D : Digraph V} (hQ : QFree D 3) {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) {U : V × V → ℝ}
    (hU : ∀ p q : V × V, OppDiag D p q → avgMidMass D w q.1 q.2 ≤ U p) :
    harmonicSquareSum D w ≤
      ∑ p : V × V,
        if IsDiagonal D p.1 p.2 then w p.1 * w p.2 * midRho D w p.1 p.2 * U p else 0 := by
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  -- Step 1: Express `harmonicSquareSum D w` via opposite-diagonal incidence.
  have hS_eq : harmonicSquareSum D w =
      (1 / 2 : ℝ) * ∑ p : V × V, ∑ q : V × V,
        if OppDiag D p q then (w p.1 * w p.2) * (w q.1 * w q.2) / avgMidMass D w p.1 p.2 else 0 := by
    unfold harmonicSquareSum
    have hlhs_prod : (∑ i : V, ∑ j : V,
          if NonEdge D i j then w i * w j * midRho D w i j * avgMidMass D w i j else 0) =
        ∑ p : V × V,
          if NonEdge D p.1 p.2 then w p.1 * w p.2 * midRho D w p.1 p.2 * avgMidMass D w p.1 p.2 else 0 :=
      (Fintype.sum_prod_type (fun p : V × V =>
        if NonEdge D p.1 p.2 then w p.1 * w p.2 * midRho D w p.1 p.2 * avgMidMass D w p.1 p.2 else 0)).symm
    rw [hlhs_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hfactor : ∑ q : V × V,
          (if OppDiag D p q then (w p.1 * w p.2) * (w q.1 * w q.2) / avgMidMass D w p.1 p.2 else 0) =
        (w p.1 * w p.2 / avgMidMass D w p.1 p.2) *
          ∑ q : V × V, if OppDiag D p q then w q.1 * w q.2 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    by_cases hne_p : NonEdge D p.1 p.2
    · simp only [hne_p, ↓reduceIte]
      rw [hfactor, sum_oppDiag_eq_two_mul_midMass_mul hOr w p, mul_assoc 2,
        midMass_mul_eq_midRho_mul_avgMidMass_sq D hw p.1 p.2]
      by_cases ha : avgMidMass D w p.1 p.2 = 0
      · simp [ha]
      · field_simp [ha]
    · simp only [hne_p, ↓reduceIte]
      have hzero : ∑ q : V × V,
          (if OppDiag D p q then (w p.1 * w p.2) * (w q.1 * w q.2) / avgMidMass D w p.1 p.2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun q _ => ?_
        have hno : ¬ OppDiag D p q := fun h => hne_p (oppDiag_implies_nonEdge hQ h).1
        simp [hno]
      rw [hzero, mul_zero]
  -- Step 2: Symmetrized harmonic inequality `(a_p - a_q)^2 * (a_p + a_q) ≥ 0`.
  let T : ℝ := (1 / 2 : ℝ) * ∑ p : V × V, ∑ q : V × V,
    if OppDiag D p q then
      (w p.1 * w p.2) * (w q.1 * w q.2) * (avgMidMass D w q.1 q.2 / (avgMidMass D w p.1 p.2) ^ 2)
    else 0
  have hS_le_T : harmonicSquareSum D w ≤ T := by
    rw [hS_eq]
    have hdiff : 2 * (T - (1 / 2 : ℝ) * ∑ p : V × V, ∑ q : V × V,
        if OppDiag D p q then (w p.1 * w p.2) * (w q.1 * w q.2) / avgMidMass D w p.1 p.2 else 0) =
        (1 / 2 : ℝ) * ∑ p : V × V, ∑ q : V × V,
          if OppDiag D p q then
            (w p.1 * w p.2) * (w q.1 * w q.2) *
              (avgMidMass D w q.1 q.2 / (avgMidMass D w p.1 p.2) ^ 2 +
               avgMidMass D w p.1 p.2 / (avgMidMass D w q.1 q.2) ^ 2 -
               1 / avgMidMass D w p.1 p.2 - 1 / avgMidMass D w q.1 q.2)
          else 0 := by
      have hswap1 : ∑ p : V × V, ∑ q : V × V,
            (if OppDiag D p q then
              (w p.1 * w p.2) * (w q.1 * w q.2) * (avgMidMass D w p.1 p.2 / (avgMidMass D w q.1 q.2) ^ 2)
            else 0) =
          ∑ p : V × V, ∑ q : V × V,
            (if OppDiag D p q then
              (w p.1 * w p.2) * (w q.1 * w q.2) * (avgMidMass D w q.1 q.2 / (avgMidMass D w p.1 p.2) ^ 2)
            else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        by_cases h : OppDiag D p q
        · simp only [h, oppDiag_symm.1 h, ↓reduceIte]; ring
        · simp only [h, mt oppDiag_symm.2 h, ↓reduceIte]
      have hswap2 : ∑ p : V × V, ∑ q : V × V,
            (if OppDiag D p q then (w p.1 * w p.2) * (w q.1 * w q.2) / avgMidMass D w q.1 q.2 else 0) =
          ∑ p : V × V, ∑ q : V × V,
            (if OppDiag D p q then (w p.1 * w p.2) * (w q.1 * w q.2) / avgMidMass D w p.1 p.2 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        by_cases h : OppDiag D p q
        · simp only [h, oppDiag_symm.1 h, ↓reduceIte]; ring
        · simp only [h, mt oppDiag_symm.2 h, ↓reduceIte]
      have hexp : ∑ p : V × V, ∑ q : V × V,
          (if OppDiag D p q then
            (w p.1 * w p.2) * (w q.1 * w q.2) *
              (avgMidMass D w q.1 q.2 / (avgMidMass D w p.1 p.2) ^ 2 +
               avgMidMass D w p.1 p.2 / (avgMidMass D w q.1 q.2) ^ 2 -
               1 / avgMidMass D w p.1 p.2 - 1 / avgMidMass D w q.1 q.2)
          else 0) =
          (∑ p : V × V, ∑ q : V × V, if OppDiag D p q then
            (w p.1 * w p.2) * (w q.1 * w q.2) * (avgMidMass D w q.1 q.2 / (avgMidMass D w p.1 p.2) ^ 2) else 0) +
          (∑ p : V × V, ∑ q : V × V, if OppDiag D p q then
            (w p.1 * w p.2) * (w q.1 * w q.2) * (avgMidMass D w p.1 p.2 / (avgMidMass D w q.1 q.2) ^ 2) else 0) -
          (∑ p : V × V, ∑ q : V × V, if OppDiag D p q then
            (w p.1 * w p.2) * (w q.1 * w q.2) / avgMidMass D w p.1 p.2 else 0) -
          (∑ p : V × V, ∑ q : V × V, if OppDiag D p q then
            (w p.1 * w p.2) * (w q.1 * w q.2) / avgMidMass D w q.1 q.2 else 0) := by
        simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
          split_ifs <;> ring
      rw [hexp, hswap1, hswap2]
      dsimp only [T]
      ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ p : V × V, ∑ q : V × V,
        if OppDiag D p q then
          (w p.1 * w p.2) * (w q.1 * w q.2) *
            (avgMidMass D w q.1 q.2 / (avgMidMass D w p.1 p.2) ^ 2 +
             avgMidMass D w p.1 p.2 / (avgMidMass D w q.1 q.2) ^ 2 -
             1 / avgMidMass D w p.1 p.2 - 1 / avgMidMass D w q.1 q.2)
        else 0 := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_)
      split_ifs with h
      · have hwp : 0 ≤ w p.1 * w p.2 := mul_nonneg (hw p.1) (hw p.2)
        have hwq : 0 ≤ w q.1 * w q.2 := mul_nonneg (hw q.1) (hw q.2)
        by_cases hprod0 : (w p.1 * w p.2) * (w q.1 * w q.2) = 0
        · rw [hprod0, zero_mul]
        · have hpos : 0 < (w p.1 * w p.2) * (w q.1 * w q.2) :=
            lt_of_le_of_ne (mul_nonneg hwp hwq) (Ne.symm hprod0)
          have hwp1 : 0 < w p.1 := by
            by_contra hle; have h0 : w p.1 = 0 := le_antisymm (le_of_not_gt hle) (hw p.1)
            exact hprod0 (by rw [h0]; ring)
          have hwp2 : 0 < w p.2 := by
            by_contra hle; have h0 : w p.2 = 0 := le_antisymm (le_of_not_gt hle) (hw p.2)
            exact hprod0 (by rw [h0]; ring)
          have hwq1 : 0 < w q.1 := by
            by_contra hle; have h0 : w q.1 = 0 := le_antisymm (le_of_not_gt hle) (hw q.1)
            exact hprod0 (by rw [h0]; ring)
          have hwq2 : 0 < w q.2 := by
            by_contra hle; have h0 : w q.2 = 0 := le_antisymm (le_of_not_gt hle) (hw q.2)
            exact hprod0 (by rw [h0]; ring)
          have hap : 0 < avgMidMass D w p.1 p.2 := by
            rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
            · have hk : w q.1 ≤ midMass D w p.1 p.2 :=
                mass_le_of_mem hw (mem_middleSet.2 ⟨h1, h2⟩)
              have hl : 0 ≤ midMass D w p.2 p.1 := midMass_nonneg D hw _ _
              unfold avgMidMass; linarith
            · have hk : w q.2 ≤ midMass D w p.1 p.2 :=
                mass_le_of_mem hw (mem_middleSet.2 ⟨h1, h2⟩)
              have hl : 0 ≤ midMass D w p.2 p.1 := midMass_nonneg D hw _ _
              unfold avgMidMass; linarith
          have haq : 0 < avgMidMass D w q.1 q.2 := by
            rcases oppDiag_symm.1 h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
            · have hk : w p.1 ≤ midMass D w q.1 q.2 :=
                mass_le_of_mem hw (mem_middleSet.2 ⟨h1, h2⟩)
              have hl : 0 ≤ midMass D w q.2 q.1 := midMass_nonneg D hw _ _
              unfold avgMidMass; linarith
            · have hk : w p.2 ≤ midMass D w q.1 q.2 :=
                mass_le_of_mem hw (mem_middleSet.2 ⟨h1, h2⟩)
              have hl : 0 ≤ midMass D w q.2 q.1 := midMass_nonneg D hw _ _
              unfold avgMidMass; linarith
          set ap := avgMidMass D w p.1 p.2
          set aq := avgMidMass D w q.1 q.2
          have hid : aq / ap ^ 2 + ap / aq ^ 2 - 1 / ap - 1 / aq =
              (ap - aq) ^ 2 * (ap + aq) / (ap ^ 2 * aq ^ 2) := by
            field_simp [hap.ne', haq.ne']
            ring
          rw [hid]
          exact mul_nonneg (le_of_lt hpos) (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity))
      · exact le_rfl
    linarith
  -- Step 3: Bound `T` by substituting `avgMidMass D w q.1 q.2 ≤ U p`.
  have hT_le : T ≤ ∑ p : V × V,
      if IsDiagonal D p.1 p.2 then w p.1 * w p.2 * midRho D w p.1 p.2 * U p else 0 := by
    dsimp only [T]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hd : IsDiagonal D p.1 p.2
    · simp only [hd, ↓reduceIte]
      have hU_nn : 0 ≤ U p := by
        rcases hd with ⟨⟨u, h1, h2⟩, ⟨v, h3, h4⟩⟩
        exact (avgMidMass_nonneg D hw u v).trans (hU p (u, v) (Or.inl ⟨h1, h2, h3, h4⟩))
      by_cases ha : avgMidMass D w p.1 p.2 = 0
      · have h0 : ∑ q : V × V, (if OppDiag D p q then
            (w p.1 * w p.2) * (w q.1 * w q.2) * (avgMidMass D w q.1 q.2 / (avgMidMass D w p.1 p.2) ^ 2)
          else 0) = 0 := by simp [ha]
        rw [h0, mul_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (hw p.1) (hw p.2)) (midRho_nonneg D hw p.1 p.2)) hU_nn
      · calc (1 / 2 : ℝ) * ∑ q : V × V, (if OppDiag D p q then
                (w p.1 * w p.2) * (w q.1 * w q.2) * (avgMidMass D w q.1 q.2 / (avgMidMass D w p.1 p.2) ^ 2)
              else 0)
            ≤ (1 / 2 : ℝ) * ∑ q : V × V, (if OppDiag D p q then
                (w p.1 * w p.2) * (w q.1 * w q.2) * (U p / (avgMidMass D w p.1 p.2) ^ 2)
              else 0) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (by norm_num)
              split_ifs with h
              · exact mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (hU p q h) (sq_nonneg _))
                  (mul_nonneg (mul_nonneg (hw p.1) (hw p.2)) (mul_nonneg (hw q.1) (hw q.2)))
              · exact le_rfl
          _ = (1 / 2 : ℝ) * ((w p.1 * w p.2) * (U p / (avgMidMass D w p.1 p.2) ^ 2)) *
                ∑ q : V × V, if OppDiag D p q then w q.1 * w q.2 else 0 := by
              rw [mul_assoc (1 / 2 : ℝ)]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
          _ = w p.1 * w p.2 * midRho D w p.1 p.2 * U p := by
              rw [sum_oppDiag_eq_two_mul_midMass_mul hOr w p, mul_assoc 2,
                midMass_mul_eq_midRho_mul_avgMidMass_sq D hw p.1 p.2]
              field_simp [ha]
    · simp only [hd, ↓reduceIte]
      have h0 : ∑ q : V × V, (if OppDiag D p q then
          (w p.1 * w p.2) * (w q.1 * w q.2) * (avgMidMass D w q.1 q.2 / (avgMidMass D w p.1 p.2) ^ 2)
        else 0) = 0 := Finset.sum_eq_zero fun q _ => by
        have hno : ¬ OppDiag D p q := fun h => hd (oppDiag_implies_isDiagonal h).1
        simp [hno]
      rw [h0, mul_zero]
  exact hS_le_T.trans hT_le

/-- In a `QFree(3)` digraph, for opposite diagonals `p ~ q` of a square, both middle sets of `q`
are disjoint and contained in `nonNbhd D p.1 ∪ nonNbhd D p.2`. -/
lemma oppDiag_middleSet_subset_nonNbhd_union {D : Digraph V} (hQ : QFree D 3) {p q : V × V}
    (h : OppDiag D p q) :
    Disjoint (middleSet D q.1 q.2) (middleSet D q.2 q.1) ∧
    middleSet D q.1 q.2 ∪ middleSet D q.2 q.1 ⊆ nonNbhd D p.1 ∪ nonNbhd D p.2 := by
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hOr q.1 x (mem_middleSet.1 hx1).1 (mem_middleSet.1 hx2).2
  · intro x hx
    have hside : ∀ a b u v : V, D.adj a u → D.adj u b → D.adj b v → D.adj v a →
        x ∈ middleSet D u v → x ∈ nonNbhd D a := fun a b u v hau hub hbv hva hxuv => by
      rcases mem_middleSet.1 hxuv with ⟨hux, hxv⟩
      refine mem_nonNbhd.2 ⟨?_, ?_, ?_⟩
      · intro heq; subst heq; exact hOr a u hau hux
      · intro hax; exact hQ 3 (by omega) le_rfl ⟨a, x, hax, v, hxv, a, hva, rfl⟩
      · intro hxa; exact hQ 3 (by omega) le_rfl ⟨a, u, hau, x, hux, a, hxa, rfl⟩
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · rcases Finset.mem_union.1 hx with hx1 | hx2
      · exact Finset.mem_union_left _ (hside p.1 p.2 q.1 q.2 h1 h2 h3 h4 hx1)
      · exact Finset.mem_union_right _ (hside p.2 p.1 q.2 q.1 h3 h4 h1 h2 hx2)
    · rcases Finset.mem_union.1 hx with hx1 | hx2
      · exact Finset.mem_union_right _ (hside p.2 p.1 q.1 q.2 h3 h4 h1 h2 hx1)
      · exact Finset.mem_union_left _ (hside p.1 p.2 q.2 q.1 h1 h2 h3 h4 hx2)

/-- **Global Non-Neighborhood-Union Specialization of `reciprocal_incidence_bound`:**
For every `QFree(3)` digraph and `w ≥ 0`,
`harmonicSquareSum D w ≤ ∑_{(i,j) diag} w_i w_j ρ_{ij} * w(R_i ∪ R_j) / 2`. -/
theorem reciprocal_incidence_nonNbhd_union {D : Digraph V} (hQ : QFree D 3) {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) :
    harmonicSquareSum D w ≤
      ∑ p : V × V,
        if IsDiagonal D p.1 p.2 then
          w p.1 * w p.2 * midRho D w p.1 p.2 * (mass w (nonNbhd D p.1 ∪ nonNbhd D p.2) / 2)
        else 0 := by
  refine reciprocal_incidence_bound hQ hw fun p q hpq => ?_
  obtain ⟨hdisj, hsub⟩ := oppDiag_middleSet_subset_nonNbhd_union hQ hpq
  unfold avgMidMass midMass
  have hsum : mass w (middleSet D q.1 q.2) + mass w (middleSet D q.2 q.1) =
      mass w (middleSet D q.1 q.2 ∪ middleSet D q.2 q.1) := (Finset.sum_union hdisj).symm
  have hle : mass w (middleSet D q.1 q.2 ∪ middleSet D q.2 q.1) ≤
      mass w (nonNbhd D p.1 ∪ nonNbhd D p.2) := mass_mono hw hsub
  linarith

/-- **Unique-Square Specialization of `reciprocal_incidence_bound`:**
Under `UniqueSquare D`, `harmonicSquareSum D w ≤ endpointNonEdgeSum D w` (`S ≤ D_0`). -/
theorem reciprocal_incidence_uniqueSquare {D : Digraph V} (hQ : QFree D 3) (hUS : UniqueSquare D)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    harmonicSquareSum D w ≤ endpointNonEdgeSum D w := by
  have h1 := reciprocal_incidence_bound hQ hw (U := fun p => (w p.1 + w p.2) / 2) (fun p q hpq => by
    have hne_q : NonEdge D q.1 q.2 := (oppDiag_implies_nonEdge hQ hpq).2
    have hcard_le := hUS q.1 q.2 hne_q
    have hsing : ∀ a b u v : V, D.adj a u → D.adj u b → D.adj b v → D.adj v a →
        NonEdge D u v → (middleSet D u v).card * (middleSet D v u).card ≤ 1 →
        middleSet D u v = {b} ∧ middleSet D v u = {a} := fun a b u v hau hub hbv hva _ hcl => by
      have hb : b ∈ middleSet D u v := mem_middleSet.2 ⟨hub, hbv⟩
      have ha : a ∈ middleSet D v u := mem_middleSet.2 ⟨hva, hau⟩
      have hc1 : 1 ≤ (middleSet D u v).card := Finset.card_pos.2 ⟨b, hb⟩
      have hc2 : 1 ≤ (middleSet D v u).card := Finset.card_pos.2 ⟨a, ha⟩
      have heq1 : (middleSet D u v).card = 1 := by nlinarith
      have heq2 : (middleSet D v u).card = 1 := by nlinarith
      exact ⟨(Finset.card_eq_one.1 heq1).elim fun x hx => by
              have hbx : b = x := Finset.mem_singleton.1 (hx ▸ hb)
              exact hx.trans (by rw [hbx]),
             (Finset.card_eq_one.1 heq2).elim fun x hx => by
              have hax : a = x := Finset.mem_singleton.1 (hx ▸ ha)
              exact hx.trans (by rw [hax])⟩
    rcases hpq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · obtain ⟨hs1, hs2⟩ := hsing p.1 p.2 q.1 q.2 h1 h2 h3 h4 hne_q hcard_le
      unfold avgMidMass midMass mass
      rw [hs1, hs2, Finset.sum_singleton, Finset.sum_singleton]
      linarith
    · have hne_q' : NonEdge D q.2 q.1 := nonEdge_symm.1 hne_q
      have hcard_le' : (middleSet D q.2 q.1).card * (middleSet D q.1 q.2).card ≤ 1 := by
        linarith
      obtain ⟨hs1, hs2⟩ := hsing p.1 p.2 q.2 q.1 h1 h2 h3 h4 hne_q' hcard_le'
      unfold avgMidMass midMass mass
      rw [hs1, hs2, Finset.sum_singleton, Finset.sum_singleton])
  have h2 : (∑ p : V × V,
      if IsDiagonal D p.1 p.2 then w p.1 * w p.2 * midRho D w p.1 p.2 * ((w p.1 + w p.2) / 2) else 0) ≤
      ∑ p : V × V, if NonEdge D p.1 p.2 then w p.1 * w p.2 * ((w p.1 + w p.2) / 2) else 0 := by
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hd : IsDiagonal D p.1 p.2
    · have hne : NonEdge D p.1 p.2 := isDiagonal_implies_nonEdge hQ hd
      simp only [hd, hne, ↓reduceIte]
      have hnn : 0 ≤ w p.1 * w p.2 * ((w p.1 + w p.2) / 2) := by
        have := hw p.1; have := hw p.2; positivity
      have hrho : midRho D w p.1 p.2 ≤ 1 := midRho_le_one D w p.1 p.2
      nlinarith
    · simp only [hd, ↓reduceIte]
      split_ifs
      · have := hw p.1; have := hw p.2; positivity
      · exact le_rfl
  have h3 : (∑ p : V × V, if NonEdge D p.1 p.2 then w p.1 * w p.2 * ((w p.1 + w p.2) / 2) else 0) =
      endpointNonEdgeSum D w := by
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ i j : V, (if NonEdge D i j then w i * w j * ((w i + w j) / 2) else 0) =
        (1 / 2 : ℝ) * (if NonEdge D i j then (w i) ^ 2 * w j else 0) +
        (1 / 2 : ℝ) * (if NonEdge D i j then (w j) ^ 2 * w i else 0) := fun i j => by
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsym : ∑ i : V, ∑ j : V, (if NonEdge D i j then (w j) ^ 2 * w i else 0) =
        ∑ i : V, ∑ j : V, (if NonEdge D i j then (w i) ^ 2 * w j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : NonEdge D i j
      · simp [h, nonEdge_symm.1 h]
      · simp [h, mt nonEdge_symm.2 h]
    have hD0 : ∑ i : V, ∑ j : V, (if NonEdge D i j then (w i) ^ 2 * w j else 0) =
        endpointNonEdgeSum D w := by
      unfold endpointNonEdgeSum
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfilt : nonNbhd D i = Finset.univ.filter (NonEdge D i) := by ext j; simp
      unfold mass
      rw [hfilt, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsym, hD0]
    ring
  linarith

end ReciprocalIncidence

/-! ## Section 4: Finite Pivot Distributions, Master Margin Identity, Global `15 β_w ≤ 11 γ_w`, & `QFree(4)` `(3 - √5)/2` Bound -/

section PivotFeedbackBounds

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Left side `L(v, S) = I_v ∪ (R_v \ S)` of a pivot placement at `v` sending `S ⊆ R_v` right. -/
noncomputable def pivotLeft (D : Digraph V) (v : V) (S : Finset V) : Finset V :=
  inNbhd D v ∪ (nonNbhd D v \ S)

/-- Right side `R(v, S) = O_v ∪ S` of a pivot placement at `v` sending `S ⊆ R_v` right. -/
noncomputable def pivotRight (D : Digraph V) (v : V) (S : Finset V) : Finset V :=
  outNbhd D v ∪ S

/-- Pivot cut margin at multiplier `lam`:
missing weight separated (incident to `v` plus crossing `L × R`) minus `lam` times backward
arc weight from `R` to `L`. -/
noncomputable def pivotMargin (D : Digraph V) (w : V → ℝ) (lam : ℝ) (v : V) (S : Finset V) : ℝ :=
  w v * mass w (nonNbhd D v) +
    cutNonEdgeWeight D w (pivotLeft D v S) (pivotRight D v S) -
    lam * cutArcWeight D (fun a b => w a * w b) (pivotRight D v S) (pivotLeft D v S)

lemma pivotLeft_disjoint_pivotRight {D : Digraph V} (hOr : IsOriented D) (v : V)
    {S : Finset V} (hS : S ⊆ nonNbhd D v) :
    Disjoint (pivotLeft D v S) (pivotRight D v S) := by
  rw [Finset.disjoint_left]
  intro u huL huR
  rcases Finset.mem_union.1 huL with huI | huLS
  · rcases Finset.mem_union.1 huR with huO | huRS
    · exact hOr v u (mem_outNbhd.1 huO) (mem_inNbhd.1 huI)
    · exact (mem_nonNbhd.1 (hS huRS)).2.2 (mem_inNbhd.1 huI)
  · rcases Finset.mem_union.1 huR with huO | huRS
    · exact (mem_nonNbhd.1 (Finset.mem_sdiff.1 huLS).1).2.1 (mem_outNbhd.1 huO)
    · exact (Finset.mem_sdiff.1 huLS).2 huRS

lemma notMem_pivotLeft_self (D : Digraph V) (v : V) (S : Finset V) :
    v ∉ pivotLeft D v S := by
  intro hv
  rcases Finset.mem_union.1 hv with hvI | hvR
  · exact D.loopless v (mem_inNbhd.1 hvI)
  · exact (mem_nonNbhd.1 (Finset.mem_sdiff.1 hvR).1).1 rfl

lemma notMem_pivotRight_self (D : Digraph V) (v : V) {S : Finset V} (hS : S ⊆ nonNbhd D v) :
    v ∉ pivotRight D v S := by
  intro hv
  rcases Finset.mem_union.1 hv with hvO | hvS
  · exact D.loopless v (mem_outNbhd.1 hvO)
  · exact (mem_nonNbhd.1 (hS hvS)).1 rfl

lemma pivot_insert_left_disjoint_right {D : Digraph V} (hOr : IsOriented D) (v : V)
    {S : Finset V} (hS : S ⊆ nonNbhd D v) :
    Disjoint (insert v (pivotLeft D v S)) (pivotRight D v S) :=
  Finset.disjoint_insert_left.2 ⟨notMem_pivotRight_self D v hS, pivotLeft_disjoint_pivotRight hOr v hS⟩

lemma pivot_insert_left_union_right {D : Digraph V} (v : V) {S : Finset V} (_hS : S ⊆ nonNbhd D v) :
    insert v (pivotLeft D v S) ∪ pivotRight D v S = Finset.univ := by
  ext u
  simp only [Finset.mem_union, Finset.mem_insert, pivotLeft, pivotRight, Finset.mem_sdiff,
    Finset.mem_univ, iff_true, mem_inNbhd, mem_outNbhd, mem_nonNbhd, NonEdge]
  by_cases huv : u = v
  · exact Or.inl (Or.inl huv)
  · by_cases h1 : D.adj u v
    · exact Or.inl (Or.inr (Or.inl h1))
    · by_cases h2 : D.adj v u
      · exact Or.inr (Or.inl h2)
      · by_cases huS : u ∈ S
        · exact Or.inr (Or.inr huS)
        · exact Or.inl (Or.inr (Or.inr ⟨⟨Ne.symm huv, h2, h1⟩, huS⟩))

/-- Weighted feedback arc set subadditivity across a pivot placement `(L, v, R)`. -/
theorem weightedFAS_le_pivot_split {D : Digraph V} (hOr : IsOriented D) {w : V → ℝ}
    (hw : ∀ u : V, 0 ≤ w u) (v : V) {S : Finset V} (hS : S ⊆ nonNbhd D v) :
    weightedFAS D w ≤
      weightedFAS (D.induce (pivotLeft D v S)) (fun x => w x.1) +
      weightedFAS (D.induce (pivotRight D v S)) (fun x => w x.1) +
      cutArcWeight D (fun a b => w a * w b) (pivotRight D v S) (pivotLeft D v S) := by
  let L := pivotLeft D v S
  let R := pivotRight D v S
  let X := insert v L
  have hwc : ∀ a b : V, 0 ≤ w a * w b := fun a b => mul_nonneg (hw a) (hw b)
  have hpart := fasWeight_partition_le D hwc (pivot_insert_left_disjoint_right hOr v hS)
    (pivot_insert_left_union_right v hS)
  -- `v` is a sink inside `D.induce X`, so `weightedFAS (D.induce X) = weightedFAS (D.induce L)`.
  let vX : {x : V // x ∈ X} := ⟨v, Finset.mem_insert_self v L⟩
  have hsink : ∀ u : {x : V // x ∈ X}, ¬ (D.induce X).adj vX u := by
    intro u hvu
    have hvuD : D.adj v u.1 := hvu
    rcases Finset.mem_insert.1 u.2 with huv | huL
    · exact D.loopless v (huv ▸ hvuD)
    · rcases Finset.mem_union.1 huL with huI | huR
      · exact hOr v u.1 hvuD (mem_inNbhd.1 huI)
      · exact (mem_nonNbhd.1 (Finset.mem_sdiff.1 huR).1).2.1 hvuD
  have hdel := fasWeight_delete_sink (D.induce X) (c := fun a b => w a.1 * w b.1)
    (fun a b => hwc a.1 b.1) hsink
  let eL : {y : {x : V // x ∈ X} // y ∈ Finset.univ.erase vX} ≃ {x : V // x ∈ L} :=
    { toFun := fun y => ⟨y.1.1, by
        rcases Finset.mem_insert.1 y.1.2 with heq | hmem
        · exact ((Finset.mem_erase.1 y.2).1 (Subtype.ext heq)).elim
        · exact hmem⟩
      invFun := fun x => ⟨⟨x.1, Finset.mem_insert_of_mem x.2⟩,
        Finset.mem_erase.2 ⟨fun h => by
          have heq : x.1 = v := congrArg Subtype.val h
          have hmem : v ∈ L := heq ▸ x.2
          exact notMem_pivotLeft_self D v S hmem,
          Finset.mem_univ _⟩⟩
      left_inv := fun y => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun x => by apply Subtype.ext; rfl }
  have hcomap : (D.induce X).induce (Finset.univ.erase vX) = (D.induce L).comap eL := by
    ext a b; rfl
  have hX_eq : weightedFAS (D.induce X) (fun x => w x.1) = weightedFAS (D.induce L) (fun x => w x.1) := by
    rw [weightedFAS, hdel, hcomap]
    exact fasWeight_comap (D.induce L) eL (c := fun a b => w a.1 * w b.1) (fun a b => hwc a.1 b.1)
  have hcut_eq : cutArcWeight D (fun a b => w a * w b) R X =
      cutArcWeight D (fun a b => w a * w b) R L := by
    unfold cutArcWeight
    refine Finset.sum_congr rfl fun r hr => ?_
    dsimp only [X]
    rw [Finset.sum_insert (notMem_pivotLeft_self D v S)]
    have hno : ¬ D.adj r v := by
      rcases Finset.mem_union.1 hr with hrO | hrS
      · exact hOr v r (mem_outNbhd.1 hrO)
      · exact (mem_nonNbhd.1 (hS hrS)).2.2
    rw [ite_eq_right hno, zero_add]
  linarith [hpart, hX_eq, hcut_eq]

/-- Exact non-edge weight decomposition across a pivot placement `(L, v, R)`. -/
theorem nonEdgeWeight_eq_pivot_split {D : Digraph V} (hOr : IsOriented D) (w : V → ℝ)
    (v : V) {S : Finset V} (hS : S ⊆ nonNbhd D v) :
    nonEdgeWeight D w =
      nonEdgeWeight (D.induce (pivotLeft D v S)) (fun x => w x.1) +
      nonEdgeWeight (D.induce (pivotRight D v S)) (fun x => w x.1) +
      w v * mass w (nonNbhd D v) +
      cutNonEdgeWeight D w (pivotLeft D v S) (pivotRight D v S) := by
  let L := pivotLeft D v S
  let R := pivotRight D v S
  let X := insert v L
  have hpart1 := nonEdgeWeight_partition D w (pivot_insert_left_disjoint_right hOr v hS)
    (pivot_insert_left_union_right v hS)
  -- Split `nonEdgeWeight (D.induce X)` into `{v}` and `L`.
  let vX : {x : V // x ∈ X} := ⟨v, Finset.mem_insert_self v L⟩
  let UX : Finset {x : V // x ∈ X} := Finset.univ.erase vX
  have hpart2 := nonEdgeWeight_partition (D.induce X) (fun x => w x.1)
    (Finset.disjoint_singleton_left.2 (Finset.notMem_erase vX Finset.univ))
    (by ext y; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase,
          Finset.mem_univ, and_true, iff_true]; tauto)
  have hsing0 : nonEdgeWeight ((D.induce X).induce {vX}) (fun y => w y.1.1) = 0 := by
    have h2 := two_mul_nonEdgeWeight ((D.induce X).induce {vX}) (fun y => w y.1.1)
    have hzero : ∑ a : {y : {x : V // x ∈ X} // y ∈ ({vX} : Finset _)},
        ∑ b : {y : {x : V // x ∈ X} // y ∈ ({vX} : Finset _)},
          (if NonEdge ((D.induce X).induce {vX}) a b then w a.1.1 * w b.1.1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      have ha : a.1 = vX := Finset.mem_singleton.1 a.2
      have hb : b.1 = vX := Finset.mem_singleton.1 b.2
      have hab : a = b := Subtype.ext (ha.trans hb.symm)
      simp [hab, NonEdge]
    linarith
  let eL : {y : {x : V // x ∈ X} // y ∈ UX} ≃ {x : V // x ∈ L} :=
    { toFun := fun y => ⟨y.1.1, by
        rcases Finset.mem_insert.1 y.1.2 with heq | hmem
        · exact ((Finset.mem_erase.1 y.2).1 (Subtype.ext heq)).elim
        · exact hmem⟩
      invFun := fun x => ⟨⟨x.1, Finset.mem_insert_of_mem x.2⟩,
        Finset.mem_erase.2 ⟨fun h => by
          have heq : x.1 = v := congrArg Subtype.val h
          have hmem : v ∈ L := heq ▸ x.2
          exact notMem_pivotLeft_self D v S hmem,
          Finset.mem_univ _⟩⟩
      left_inv := fun y => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun x => by apply Subtype.ext; rfl }
  have hL_ne : nonEdgeWeight ((D.induce X).induce UX) (fun y => w y.1.1) =
      nonEdgeWeight (D.induce L) (fun x => w x.1) := by
    have hcomap : (D.induce X).induce UX = (D.induce L).comap eL := by ext a b; rfl
    rw [hcomap]
    exact nonEdgeWeight_comap (D.induce L) eL (fun x => w x.1)
  have hcut_vL : cutNonEdgeWeight (D.induce X) (fun x => w x.1) {vX} UX =
      w v * mass w (nonNbhd D v \ S) := by
    unfold cutNonEdgeWeight
    rw [Finset.sum_singleton]
    have hbij : ∑ y ∈ UX, (if NonEdge (D.induce X) vX y then w vX.1 * w y.1 else 0) =
        ∑ x ∈ L, if NonEdge D v x then w v * w x else 0 := by
      refine Finset.sum_nbij (fun y => y.1) ?_ ?_ ?_ ?_
      · intro y hy
        rcases Finset.mem_insert.1 y.2 with heq | hmem
        · exact ((Finset.mem_erase.1 hy).1 (Subtype.ext heq)).elim
        · exact hmem
      · intro a _ b _ h; exact Subtype.ext h
      · intro x hx
        exact ⟨⟨x, Finset.mem_insert_of_mem hx⟩,
          Finset.mem_erase.2 ⟨fun h => by
            have heq : x = v := congrArg Subtype.val h
            have hmem : v ∈ L := heq ▸ hx
            exact notMem_pivotLeft_self D v S hmem,
            Finset.mem_univ _⟩, rfl⟩
      · intro y _
        have hiff : NonEdge (D.induce X) vX y ↔ NonEdge D v y.1 := by
          unfold NonEdge Digraph.induce
          exact and_congr (Subtype.val_injective.ne_iff).symm Iff.rfl
        simp [hiff, vX]
    rw [hbij]
    have hfilt : L.filter (NonEdge D v) = nonNbhd D v \ S := by
      ext u
      simp only [Finset.mem_filter, L, pivotLeft, Finset.mem_union, Finset.mem_sdiff,
        mem_inNbhd, mem_nonNbhd]
      constructor
      · rintro ⟨huI | ⟨_, huS⟩, hne⟩
        · exact (hne.2.2 huI).elim
        · exact ⟨hne, huS⟩
      · rintro ⟨hne, huS⟩
        exact ⟨Or.inr ⟨hne, huS⟩, hne⟩
    rw [← Finset.sum_filter, hfilt, ← Finset.mul_sum]; rfl
  have hcut_XY : cutNonEdgeWeight D w X R =
      w v * mass w S + cutNonEdgeWeight D w L R := by
    unfold cutNonEdgeWeight
    rw [Finset.sum_insert (notMem_pivotLeft_self D v S)]
    congr 1
    have hfilt : R.filter (NonEdge D v) = S := by
      ext u
      simp only [Finset.mem_filter, R, pivotRight, Finset.mem_union, mem_outNbhd]
      constructor
      · rintro ⟨huO | huS, hne⟩
        · exact (hne.2.1 huO).elim
        · exact huS
      · intro huS
        exact ⟨Or.inr huS, mem_nonNbhd.1 (hS huS)⟩
    rw [← Finset.sum_filter, hfilt, ← Finset.mul_sum]; rfl
  have hmass_split : mass w (nonNbhd D v \ S) + mass w S = mass w (nonNbhd D v) := by
    unfold mass
    rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hS]
  have hw_split : w v * mass w (nonNbhd D v \ S) + w v * mass w S = w v * mass w (nonNbhd D v) := by
    rw [← mul_add, hmass_split]
  linarith [hpart1, hpart2, hsing0, hL_ne, hcut_vL, hcut_XY, hw_split]

/-- **Generic Hereditary Pivot-Induction Meta-Theorem:**
If a hereditary property `P` of finite `QFree(3)` digraphs guarantees, on every nonempty instance
with `0 < ∑ w`, a pivot `v` and subset `S ⊆ nonNbhd D v` of nonnegative margin at multiplier
`lam > 0`, then `lam * weightedFAS D w ≤ nonEdgeWeight D w` holds on the entire class. -/
theorem weightedFAS_le_of_hereditary_pivotMargin
    (P : ∀ {W : Type u} [Fintype W] [DecidableEq W], Digraph W → Prop)
    (hP_ind : ∀ {W : Type u} [Fintype W] [DecidableEq W] {H : Digraph W},
      P H → ∀ U : Finset W, P (H.induce U))
    {lam : ℝ} (hlam : 0 < lam)
    (hstep : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : Digraph W) (wH : W → ℝ),
      QFree H 3 → P H → (∀ x, 0 ≤ wH x) → 0 < ∑ x, wH x →
      ∃ v : W, ∃ S : Finset W, S ⊆ nonNbhd H v ∧ 0 ≤ pivotMargin H wH lam v S)
    {D : Digraph V} (hQ : QFree D 3) (hP : P D) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    lam * weightedFAS D w ≤ nonEdgeWeight D w := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Fintype W] [DecidableEq W] (H : Digraph W) (wH : W → ℝ),
      Fintype.card W = n → QFree H 3 → P H → (∀ x, 0 ≤ wH x) →
      lam * weightedFAS H wH ≤ nonEdgeWeight H wH from
    h (Fintype.card V) D w rfl hQ hP hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ H wH hcard hQH hPH hwH
    by_cases hsum0 : ∑ x : W, wH x = 0
    · have hw0 : ∀ x : W, wH x = 0 := fun x =>
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hwH y).1 hsum0 x (Finset.mem_univ x)
      have hfas0 : weightedFAS H wH ≤ 0 := by
        have hle := fasWeight_le_of_isFeedbackArcSet (c := fun a b => wH a * wH b)
          (isFeedbackArcSet_arcSet H)
        have hzero : arcWeightSum (arcSet H) (fun a b => wH a * wH b) = 0 :=
          Finset.sum_eq_zero fun e _ => by simp [hw0 e.1]
        linarith
      have hne_nn : 0 ≤ nonEdgeWeight H wH := nonEdgeWeight_nonneg H hwH
      nlinarith
    · have hsum_pos : 0 < ∑ x : W, wH x :=
        lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hwH x) (Ne.symm hsum0)
      have hOrH : IsOriented H := isOriented_of_qFree (by omega) hQH
      obtain ⟨v, S, hS, hmarg⟩ := hstep H wH hQH hPH hwH hsum_pos
      have hcardL : Fintype.card {x : W // x ∈ pivotLeft H v S} < n := by
        rw [Fintype.card_coe, ← hcard, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨Finset.subset_univ _, fun heq => notMem_pivotLeft_self H v S (heq ▸ Finset.mem_univ v)⟩)
      have hcardR : Fintype.card {x : W // x ∈ pivotRight H v S} < n := by
        rw [Fintype.card_coe, ← hcard, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨Finset.subset_univ _, fun heq => notMem_pivotRight_self H v hS (heq ▸ Finset.mem_univ v)⟩)
      have hihL := ih _ hcardL (H.induce (pivotLeft H v S)) (fun x => wH x.1) rfl
        (FeedbackArcDeficit.qFree_induce hQH _) (hP_ind hPH _) (fun x => hwH x.1)
      have hihR := ih _ hcardR (H.induce (pivotRight H v S)) (fun x => wH x.1) rfl
        (FeedbackArcDeficit.qFree_induce hQH _) (hP_ind hPH _) (fun x => hwH x.1)
      have hfas := weightedFAS_le_pivot_split hOrH hwH v hS
      have hne := nonEdgeWeight_eq_pivot_split hOrH wH v hS
      unfold pivotMargin at hmarg
      nlinarith

/-! ### Finite Random Placements: Independent Coins, Common Threshold, & Convex Mixtures -/

/-- A finite random subset placement supported on subsets of `R : Finset V`. -/
structure RandPlacement (R : Finset V) where
  /-- Finite sample space. -/
  Ω : Type u
  [fintypeΩ : Fintype Ω]
  /-- Probability mass on each outcome. -/
  prob : Ω → ℝ
  /-- Realized subset sent to the right side. -/
  subset : Ω → Finset V
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  prob_sum : ∑ ω, prob ω = 1
  subset_sub : ∀ ω, subset ω ⊆ R

attribute [instance] RandPlacement.fintypeΩ

/-- Marginal probability that `u` is placed on the right side. -/
noncomputable def RandPlacement.marginal {R : Finset V} (μ : RandPlacement R) (u : V) : ℝ :=
  ∑ ω : μ.Ω, if u ∈ μ.subset ω then μ.prob ω else 0

/-- Joint probability that `x` is placed right and `y` is placed left. -/
noncomputable def RandPlacement.rlProb {R : Finset V} (μ : RandPlacement R) (x y : V) : ℝ :=
  ∑ ω : μ.Ω, if x ∈ μ.subset ω ∧ y ∉ μ.subset ω then μ.prob ω else 0

/-- Expected pivot margin under a finite random placement `μ`. -/
noncomputable def expectedMargin (D : Digraph V) (w : V → ℝ) (lam : ℝ) (v : V)
    (μ : RandPlacement (nonNbhd D v)) : ℝ :=
  ∑ ω : μ.Ω, μ.prob ω * pivotMargin D w lam v (μ.subset ω)

omit [Fintype V] in
lemma RandPlacement.rlProb_nonneg {R : Finset V} (μ : RandPlacement R) (x y : V) :
    0 ≤ μ.rlProb x y :=
  Finset.sum_nonneg fun ω _ => by split_ifs; exact μ.prob_nonneg ω; exact le_rfl

omit [Fintype V] in
lemma RandPlacement.rlProb_add_swap_le_one {R : Finset V} (μ : RandPlacement R) (x y : V) :
    μ.rlProb x y + μ.rlProb y x ≤ 1 := by
  unfold RandPlacement.rlProb
  rw [← Finset.sum_add_distrib, ← μ.prob_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hx : x ∈ μ.subset ω <;> by_cases hy : y ∈ μ.subset ω <;>
    simp [hx, hy, μ.prob_nonneg ω]

omit [Fintype V] in
lemma RandPlacement.rlProb_sub_swap {R : Finset V} (μ : RandPlacement R) (x y : V) :
    μ.rlProb x y - μ.rlProb y x = μ.marginal x - μ.marginal y := by
  unfold RandPlacement.rlProb RandPlacement.marginal
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hx : x ∈ μ.subset ω <;> by_cases hy : y ∈ μ.subset ω <;> simp [hx, hy]

/-- Probabilistic method extraction: nonnegative `w`-weighted total expected margin yields an
explicit pivot `v` and subset `S ⊆ nonNbhd D v` with `0 ≤ pivotMargin D w lam v S`. -/
lemma exists_nonneg_pivotMargin_of_sum_expected {D : Digraph V} {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) (hw_pos : 0 < ∑ v : V, w v) (lam : ℝ)
    (μ : ∀ v : V, RandPlacement (nonNbhd D v))
    (hsum : 0 ≤ ∑ v : V, w v * expectedMargin D w lam v (μ v)) :
    ∃ v : V, ∃ S : Finset V, S ⊆ nonNbhd D v ∧ 0 ≤ pivotMargin D w lam v S := by
  by_contra hno
  push Not at hno
  have hlt_v : ∀ v : V, expectedMargin D w lam v (μ v) < 0 := fun v => by
    unfold expectedMargin
    have hpos_ω : ∃ ω : (μ v).Ω, 0 < (μ v).prob ω := by
      by_contra hall0
      push Not at hall0
      have h0 : ∑ ω : (μ v).Ω, (μ v).prob ω = 0 :=
        Finset.sum_eq_zero fun ω _ => le_antisymm (hall0 ω) ((μ v).prob_nonneg ω)
      linarith [(μ v).prob_sum]
    obtain ⟨ω₀, hω₀⟩ := hpos_ω
    have hneg : ∀ ω : (μ v).Ω, (μ v).prob ω * pivotMargin D w lam v ((μ v).subset ω) ≤ 0 := fun ω =>
      mul_nonpos_of_nonneg_of_nonpos ((μ v).prob_nonneg ω)
        (le_of_lt (hno v ((μ v).subset ω) ((μ v).subset_sub ω)))
    have hstrict : (μ v).prob ω₀ * pivotMargin D w lam v ((μ v).subset ω₀) < 0 :=
      mul_neg_of_pos_of_neg hω₀ (hno v ((μ v).subset ω₀) ((μ v).subset_sub ω₀))
    have hlt := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun ω : (μ v).Ω => (μ v).prob ω * pivotMargin D w lam v ((μ v).subset ω))
      (g := fun _ => (0 : ℝ)) (fun ω _ => hneg ω) ⟨ω₀, Finset.mem_univ ω₀, hstrict⟩
    simpa using hlt
  have hpos_v : ∃ v : V, 0 < w v := by
    by_contra hall0
    push Not at hall0
    have h0 : ∑ v : V, w v = 0 := Finset.sum_eq_zero fun v _ => le_antisymm (hall0 v) (hw v)
    linarith
  obtain ⟨v₀, hv₀⟩ := hpos_v
  have htot_lt := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun v : V => w v * expectedMargin D w lam v (μ v)) (g := fun _ => (0 : ℝ))
    (fun v _ => mul_nonpos_of_nonneg_of_nonpos (hw v) (le_of_lt (hlt_v v)))
    ⟨v₀, Finset.mem_univ v₀, mul_neg_of_pos_of_neg hv₀ (hlt_v v₀)⟩
  simp at htot_lt
  linarith

/-- Convex mixture of two random placements with weight `1 - η` on `μ₁` and `η` on `μ₂`. -/
noncomputable def mixPlacement {R : Finset V} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (μ₁ μ₂ : RandPlacement R) : RandPlacement R where
  Ω := μ₁.Ω ⊕ μ₂.Ω
  prob := Sum.elim (fun ω => (1 - η) * μ₁.prob ω) (fun ω => η * μ₂.prob ω)
  subset := Sum.elim μ₁.subset μ₂.subset
  prob_nonneg ω := by
    cases ω with
    | inl ω₁ => exact mul_nonneg (by linarith) (μ₁.prob_nonneg ω₁)
    | inr ω₂ => exact mul_nonneg hη0 (μ₂.prob_nonneg ω₂)
  prob_sum := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, μ₁.prob_sum, μ₂.prob_sum]
    ring
  subset_sub ω := by
    cases ω with
    | inl ω₁ => exact μ₁.subset_sub ω₁
    | inr ω₂ => exact μ₂.subset_sub ω₂

omit [Fintype V] in
lemma mixPlacement_marginal {R : Finset V} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (μ₁ μ₂ : RandPlacement R) (u : V) :
    (mixPlacement hη0 hη1 μ₁ μ₂).marginal u = (1 - η) * μ₁.marginal u + η * μ₂.marginal u := by
  unfold RandPlacement.marginal mixPlacement
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h1 : (∑ ω : μ₁.Ω, if u ∈ μ₁.subset ω then (1 - η) * μ₁.prob ω else 0) =
      (1 - η) * ∑ ω : μ₁.Ω, if u ∈ μ₁.subset ω then μ₁.prob ω else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  have h2 : (∑ ω : μ₂.Ω, if u ∈ μ₂.subset ω then η * μ₂.prob ω else 0) =
      η * ∑ ω : μ₂.Ω, if u ∈ μ₂.subset ω then μ₂.prob ω else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  exact congrArg₂ (· + ·) h1 h2

omit [Fintype V] in
lemma mixPlacement_rlProb {R : Finset V} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (μ₁ μ₂ : RandPlacement R) (x y : V) :
    (mixPlacement hη0 hη1 μ₁ μ₂).rlProb x y = (1 - η) * μ₁.rlProb x y + η * μ₂.rlProb x y := by
  unfold RandPlacement.rlProb mixPlacement
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h1 : (∑ ω : μ₁.Ω, if x ∈ μ₁.subset ω ∧ y ∉ μ₁.subset ω then (1 - η) * μ₁.prob ω else 0) =
      (1 - η) * ∑ ω : μ₁.Ω, if x ∈ μ₁.subset ω ∧ y ∉ μ₁.subset ω then μ₁.prob ω else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  have h2 : (∑ ω : μ₂.Ω, if x ∈ μ₂.subset ω ∧ y ∉ μ₂.subset ω then η * μ₂.prob ω else 0) =
      η * ∑ ω : μ₂.Ω, if x ∈ μ₂.subset ω ∧ y ∉ μ₂.subset ω then μ₂.prob ω else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  exact congrArg₂ (· + ·) h1 h2

/-- Product weight of subset `S ⊆ R` under independent coins with probabilities `p`. -/
private noncomputable def indepWeight (R : Finset V) (p : V → ℝ) (S : Finset V) : ℝ :=
  (∏ u ∈ S, p u) * ∏ u ∈ R \ S, (1 - p u)

omit [Fintype V] in
/-- Single-element factorization for sums over `powerset (insert a R)` with independent coins. -/
private lemma indepWeight_sum_insert {R : Finset V} {a : V} (ha : a ∉ R) (p : V → ℝ)
    (f : Finset V → ℝ) :
    ∑ S ∈ (insert a R).powerset, indepWeight (insert a R) p S * f S =
      p a * (∑ S ∈ R.powerset, indepWeight R p S * f (insert a S)) +
      (1 - p a) * ∑ S ∈ R.powerset, indepWeight R p S * f S := by
  have hpow : (insert a R).powerset = R.powerset ∪ R.powerset.image (insert a) :=
    Finset.powerset_insert R a
  have hdisj : Disjoint R.powerset (R.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.1 hS2 with ⟨T, _, rfl⟩
    exact ha (Finset.mem_powerset.1 hS1 (Finset.mem_insert_self a T))
  have hinj : Set.InjOn (insert a) (R.powerset : Set (Finset V)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have ha1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.1 hS₁ h)
    have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.1 hS₂ h)
    ext x
    by_cases hxa : x = a
    · subst hxa; simp [ha1, ha2]
    · have := Finset.ext_iff.1 heq x
      simpa [Finset.mem_insert, hxa] using this
  rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj, add_comm]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
    have hsdiff : insert a R \ insert a S = R \ S := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxR, hnot⟩
        · exact (hnot (Or.inl rfl)).elim
        · exact ⟨hxR, fun hxS => hnot (Or.inr hxS)⟩
      · rintro ⟨hxR, hxS⟩
        refine ⟨Or.inr hxR, ?_⟩
        rintro (rfl | hxS')
        · exact ha hxR
        · exact hxS hxS'
    unfold indepWeight
    rw [Finset.prod_insert haS, hsdiff]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
    have hsdiff : insert a R \ S = insert a (R \ S) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxR, hxS⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxR, hxS⟩
      · rintro (rfl | ⟨hxR, hxS⟩)
        · exact ⟨Or.inl rfl, haS⟩
        · exact ⟨Or.inr hxR, hxS⟩
    have haRS : a ∉ R \ S := fun h => ha (Finset.mem_sdiff.1 h).1
    unfold indepWeight
    rw [hsdiff, Finset.prod_insert haRS]
    ring

omit [Fintype V] in
private lemma indepWeight_sum_one (R : Finset V) (p : V → ℝ) :
    ∑ S ∈ R.powerset, indepWeight R p S = 1 := by
  induction R using Finset.induction_on with
  | empty => simp [indepWeight]
  | insert a R ha ih =>
    have h := indepWeight_sum_insert ha p (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [h, ih]
    ring

omit [Fintype V] in
private lemma indepWeight_sum_mem (R : Finset V) (p : V → ℝ) {u : V} (hu : u ∈ R) :
    ∑ S ∈ R.powerset, (if u ∈ S then indepWeight R p S else 0) = p u := by
  induction R using Finset.induction_on with
  | empty => simp at hu
  | insert a R ha ih =>
    have hrew : ∀ T : Finset V, (∑ S ∈ T.powerset, if u ∈ S then indepWeight T p S else 0) =
        ∑ S ∈ T.powerset, indepWeight T p S * (if u ∈ S then 1 else 0) := fun T =>
      Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hrew, indepWeight_sum_insert ha p (fun S => if u ∈ S then (1 : ℝ) else 0)]
    rcases Finset.mem_insert.1 hu with rfl | huR
    · have h1 : ∑ S ∈ R.powerset, indepWeight R p S * (if u ∈ insert u S then (1 : ℝ) else 0) = 1 := by
        simpa using indepWeight_sum_one R p
      have h2 : ∑ S ∈ R.powerset, indepWeight R p S * (if u ∈ S then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun S hS => by
          have hnot : u ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
          simp [hnot]
      rw [h1, h2]; ring
    · have hua : u ≠ a := fun h => ha (h ▸ huR)
      have h1 : ∑ S ∈ R.powerset, indepWeight R p S * (if u ∈ insert a S then (1 : ℝ) else 0) = p u := by
        have : ∀ S ∈ R.powerset, (if u ∈ insert a S then (1 : ℝ) else 0) = if u ∈ S then 1 else 0 :=
          fun S _ => by simp [Finset.mem_insert, hua]
        rw [Finset.sum_congr rfl fun S hS => by rw [this S hS], ← hrew R, ih huR]
      have h2 : ∑ S ∈ R.powerset, indepWeight R p S * (if u ∈ S then (1 : ℝ) else 0) = p u := by
        rw [← hrew R, ih huR]
      rw [h1, h2]; ring

omit [Fintype V] in
private lemma indepWeight_sum_mem_notMem (R : Finset V) (p : V → ℝ) {x y : V}
    (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y) :
    ∑ S ∈ R.powerset, (if x ∈ S ∧ y ∉ S then indepWeight R p S else 0) = p x * (1 - p y) := by
  induction R using Finset.induction_on with
  | empty => simp at hx
  | insert a R ha ih =>
    have hrew : ∀ T : Finset V, (∑ S ∈ T.powerset, if x ∈ S ∧ y ∉ S then indepWeight T p S else 0) =
        ∑ S ∈ T.powerset, indepWeight T p S * (if x ∈ S ∧ y ∉ S then 1 else 0) := fun T =>
      Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hrew, indepWeight_sum_insert ha p (fun S => if x ∈ S ∧ y ∉ S then (1 : ℝ) else 0)]
    rcases Finset.mem_insert.1 hx with rfl | hxR
    · have hyR : y ∈ R := (Finset.mem_insert.1 hy).resolve_left (Ne.symm hxy)
      have h1 : ∑ S ∈ R.powerset, indepWeight R p S * (if x ∈ insert x S ∧ y ∉ insert x S then (1 : ℝ) else 0) =
          1 - p y := by
        have hterm : ∀ S ∈ R.powerset,
            indepWeight R p S * (if x ∈ insert x S ∧ y ∉ insert x S then (1 : ℝ) else 0) =
            indepWeight R p S - (if y ∈ S then indepWeight R p S else 0) := fun S _ => by
          simp only [Finset.mem_insert_self, true_and, Finset.mem_insert, hxy.symm, false_or]
          by_cases hyS : y ∈ S <;> simp [hyS]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, indepWeight_sum_one R p,
          indepWeight_sum_mem R p hyR]
      have h2 : ∑ S ∈ R.powerset, indepWeight R p S * (if x ∈ S ∧ y ∉ S then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun S hS => by
          have hnot : x ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
          simp [hnot]
      rw [h1, h2]; ring
    · rcases Finset.mem_insert.1 hy with rfl | hyR
      · have h1 : ∑ S ∈ R.powerset, indepWeight R p S * (if x ∈ insert y S ∧ y ∉ insert y S then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun S _ => by simp
        have h2 : ∑ S ∈ R.powerset, indepWeight R p S * (if x ∈ S ∧ y ∉ S then (1 : ℝ) else 0) = p x := by
          have hterm : ∀ S ∈ R.powerset,
              indepWeight R p S * (if x ∈ S ∧ y ∉ S then (1 : ℝ) else 0) =
              if x ∈ S then indepWeight R p S else 0 := fun S hS => by
            have hyNot : y ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
            by_cases hxS : x ∈ S <;> simp [hxS, hyNot]
          rw [Finset.sum_congr rfl hterm, indepWeight_sum_mem R p hxR]
        rw [h1, h2]; ring
      · have hxa : x ≠ a := fun h => ha (h ▸ hxR)
        have hya : y ≠ a := fun h => ha (h ▸ hyR)
        have h1 : ∑ S ∈ R.powerset, indepWeight R p S * (if x ∈ insert a S ∧ y ∉ insert a S then (1 : ℝ) else 0) =
            p x * (1 - p y) := by
          have hterm : ∀ S ∈ R.powerset,
              indepWeight R p S * (if x ∈ insert a S ∧ y ∉ insert a S then (1 : ℝ) else 0) =
              if x ∈ S ∧ y ∉ S then indepWeight R p S else 0 := fun S _ => by
            simp only [Finset.mem_insert, hxa, hya, false_or]
            split_ifs <;> ring
          rw [Finset.sum_congr rfl hterm, ih hxR hyR]
        have h2 : ∑ S ∈ R.powerset, indepWeight R p S * (if x ∈ S ∧ y ∉ S then (1 : ℝ) else 0) =
            p x * (1 - p y) := by
          rw [← hrew R, ih hxR hyR]
        rw [h1, h2]; ring

/-- **Independent-Coin Random Placement** on `R : Finset V` with probabilities `p u ∈ [0, 1]`. -/
noncomputable def indepPlacement (R : Finset V) (p : V → ℝ)
    (hp0 : ∀ u ∈ R, 0 ≤ p u) (hp1 : ∀ u ∈ R, p u ≤ 1) : RandPlacement R where
  Ω := {S : Finset V // S ∈ R.powerset}
  prob S := indepWeight R p S.1
  subset S := S.1
  prob_nonneg S := by
    have hSR : S.1 ⊆ R := Finset.mem_powerset.1 S.2
    exact mul_nonneg
      (Finset.prod_nonneg fun u hu => hp0 u (hSR hu))
      (Finset.prod_nonneg fun u hu => by linarith [hp1 u (Finset.mem_sdiff.1 hu).1])
  prob_sum := by
    rw [Finset.univ_eq_attach, Finset.sum_attach R.powerset (indepWeight R p)]
    exact indepWeight_sum_one R p
  subset_sub S := Finset.mem_powerset.1 S.2

omit [Fintype V] in
lemma indepPlacement_marginal (R : Finset V) (p : V → ℝ)
    (hp0 : ∀ u ∈ R, 0 ≤ p u) (hp1 : ∀ u ∈ R, p u ≤ 1) {u : V} (hu : u ∈ R) :
    (indepPlacement R p hp0 hp1).marginal u = p u := by
  unfold RandPlacement.marginal indepPlacement
  rw [Finset.univ_eq_attach, Finset.sum_attach R.powerset (fun S => if u ∈ S then indepWeight R p S else 0)]
  exact indepWeight_sum_mem R p hu

omit [Fintype V] in
lemma indepPlacement_rlProb (R : Finset V) (p : V → ℝ)
    (hp0 : ∀ u ∈ R, 0 ≤ p u) (hp1 : ∀ u ∈ R, p u ≤ 1) {x y : V}
    (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y) :
    (indepPlacement R p hp0 hp1).rlProb x y = p x * (1 - p y) := by
  unfold RandPlacement.rlProb indepPlacement
  rw [Finset.univ_eq_attach,
    Finset.sum_attach R.powerset (fun S => if x ∈ S ∧ y ∉ S then indepWeight R p S else 0)]
  exact indepWeight_sum_mem_notMem R p hx hy hxy

/-- Telescoping sum on `Fin k` for any `φ : Fin (k + 1) → ℝ`. -/
private lemma fin_telescope (k : ℕ) (φ : Fin (k + 1) → ℝ) :
    ∑ r : Fin k, (φ r.succ - φ r.castSucc) = φ (Fin.last k) - φ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun i => φ i.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at hih
    have hlast : (Fin.last k).castSucc = (Fin.last k).castSucc := rfl
    have h1 : ∑ x : Fin k, (φ x.castSucc.succ - φ x.castSucc.castSucc) =
        φ (Fin.last k).castSucc - φ 0 := hih
    have h2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [h1, h2]
    ring

omit [Fintype V] in
/-- **Common-Threshold (Comonotone) Finite Random Placement** on `R : Finset V`:
partitions `[0, 1]` at the sorted values `{0, 1} ∪ p(R)`, giving exact marginals `p u` and
exact comonotone right-left probability `max 0 (p x - p y)`. -/
private lemma exists_commonThreshPlacement (R : Finset V) (p : V → ℝ)
    (hp0 : ∀ u ∈ R, 0 ≤ p u) (hp1 : ∀ u ∈ R, p u ≤ 1) :
    ∃ μ : RandPlacement R,
      (∀ u ∈ R, μ.marginal u = p u) ∧
      (∀ x ∈ R, ∀ y ∈ R, μ.rlProb x y = max 0 (p x - p y)) := by
  let G : Finset ℝ := insert 0 (insert 1 (R.image p))
  have h0G : (0 : ℝ) ∈ G := Finset.mem_insert_self 0 _
  have h1G : (1 : ℝ) ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hG_bnds : ∀ a ∈ G, 0 ≤ a ∧ a ≤ 1 := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases Finset.mem_insert.1 ha' with rfl | ha''
      · exact ⟨zero_le_one, le_rfl⟩
      · rcases Finset.mem_image.1 ha'' with ⟨u, huR, rfl⟩
        exact ⟨hp0 u huR, hp1 u huR⟩
  let l : List ℝ := G.sort (· ≤ ·)
  have hl_perm : l.Perm G.toList := Finset.sort_perm_toList G (· ≤ ·)
  have hl_mem : ∀ a : ℝ, a ∈ l ↔ a ∈ G := fun a => by
    rw [hl_perm.mem_iff, Finset.mem_toList]
  have hl_sorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort G (· ≤ ·)
  have hl_len2 : 2 ≤ l.length := by
    rw [hl_perm.length_eq, Finset.length_toList]
    have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ G := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact h0G
      · rw [Finset.mem_singleton.1 hx']; exact h1G
    have hc : ({(0 : ℝ), 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    exact hc ▸ Finset.card_le_card hsub
  set k : ℕ := l.length - 1
  have hk_eq : k + 1 = l.length := by omega
  let t : Fin (k + 1) → ℝ := fun i => l[i.val]'(by omega)
  have ht_mono : Monotone t := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.1 hl_sorted a.val b.val (by omega) (by omega) hlt
  have ht_mem : ∀ i : Fin (k + 1), t i ∈ G := fun i => (hl_mem _).1 (List.getElem_mem _)
  have ht_surj : ∀ a ∈ G, ∃ i : Fin (k + 1), t i = a := by
    intro a ha
    rcases List.getElem_of_mem ((hl_mem a).2 ha) with ⟨idx, hidx, hget⟩
    exact ⟨⟨idx, by omega⟩, hget⟩
  have ht0 : t 0 = 0 := by
    obtain ⟨i0, hi0⟩ := ht_surj 0 h0G
    exact le_antisymm (hi0 ▸ ht_mono (Fin.zero_le i0)) (hG_bnds _ (ht_mem 0)).1
  have htk : t (Fin.last k) = 1 := by
    obtain ⟨i1, hi1⟩ := ht_surj 1 h1G
    exact le_antisymm (hG_bnds _ (ht_mem (Fin.last k))).2 (hi1 ▸ ht_mono (Fin.le_last i1))
  have hgrid_split : ∀ a ∈ G, ∀ r : Fin k, t r.succ ≤ a ∨ a ≤ t r.castSucc := by
    intro a ha r
    obtain ⟨j, rfl⟩ := ht_surj a ha
    by_cases hle : r.val + 1 ≤ j.val
    · exact Or.inl (ht_mono (show r.succ ≤ j from hle))
    · exact Or.inr (ht_mono (show j ≤ r.castSucc from by change j.val ≤ r.val; omega))
  let μ : RandPlacement R :=
    { Ω := ULift.{u} (Fin k)
      prob := fun ω => t ω.down.succ - t ω.down.castSucc
      subset := fun ω => R.filter fun u => t ω.down.succ ≤ p u
      prob_nonneg := fun ω => sub_nonneg.2 (ht_mono (show ω.down.castSucc ≤ ω.down.succ by
        change ω.down.val ≤ ω.down.val + 1; omega))
      prob_sum := by
        have hcomp : (∑ ω : ULift.{u} (Fin k), (t ω.down.succ - t ω.down.castSucc)) =
            ∑ r : Fin k, (t r.succ - t r.castSucc) :=
          Equiv.sum_comp Equiv.ulift (fun r : Fin k => t r.succ - t r.castSucc)
        rw [hcomp, fin_telescope k t, htk, ht0, sub_zero]
      subset_sub := fun ω => Finset.filter_subset _ _ }
  have hgrid_sum : ∀ a ∈ G,
      (∑ r : Fin k, if t r.succ ≤ a then t r.succ - t r.castSucc else 0) = a := by
    intro a ha
    have hpt : ∀ r : Fin k, (if t r.succ ≤ a then t r.succ - t r.castSucc else 0) =
        min (t r.succ) a - min (t r.castSucc) a := fun r => by
      have hle_t : t r.castSucc ≤ t r.succ := ht_mono (show r.castSucc ≤ r.succ by
        change r.val ≤ r.val + 1; omega)
      rcases hgrid_split a ha r with h1 | h2
      · simp only [h1, ↓reduceIte, min_eq_left h1, min_eq_left (hle_t.trans h1)]
      · by_cases h1 : t r.succ ≤ a
        · have heq : t r.succ = t r.castSucc := le_antisymm (h1.trans h2) hle_t
          simp [heq]
        · simp only [h1, ↓reduceIte, min_eq_right h2, min_eq_right (h2.trans hle_t), sub_self]
    simp_rw [hpt]
    rw [fin_telescope k (fun i => min (t i) a), htk, ht0]
    obtain ⟨ha0, ha1⟩ := hG_bnds a ha
    rw [min_eq_right ha1, min_eq_left ha0, sub_zero]
  refine ⟨μ, fun u hu => ?_, fun x hx y hy => ?_⟩
  · have hpuG : p u ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem p hu))
    unfold RandPlacement.marginal
    have hcomp : (∑ ω : μ.Ω, if u ∈ μ.subset ω then μ.prob ω else 0) =
        ∑ r : Fin k, if t r.succ ≤ p u then t r.succ - t r.castSucc else 0 := by
      simpa [μ, Finset.mem_filter, hu] using
        Equiv.sum_comp Equiv.ulift (fun r : Fin k => if t r.succ ≤ p u then t r.succ - t r.castSucc else 0)
    rw [hcomp]
    exact hgrid_sum (p u) hpuG
  · have hpxG : p x ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem p hx))
    have hpyG : p y ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem p hy))
    have hminG : min (p x) (p y) ∈ G := by
      rcases le_total (p x) (p y) with h | h
      · rw [min_eq_left h]; exact hpxG
      · rw [min_eq_right h]; exact hpyG
    unfold RandPlacement.rlProb
    have hcomp : (∑ ω : μ.Ω, if x ∈ μ.subset ω ∧ y ∉ μ.subset ω then μ.prob ω else 0) =
        ∑ r : Fin k, if t r.succ ≤ p x ∧ ¬ t r.succ ≤ p y then t r.succ - t r.castSucc else 0 := by
      simpa [μ, Finset.mem_filter, hx, hy] using
        Equiv.sum_comp Equiv.ulift (fun r : Fin k =>
          if t r.succ ≤ p x ∧ ¬ t r.succ ≤ p y then t r.succ - t r.castSucc else 0)
    rw [hcomp]
    have hpt : ∀ r : Fin k,
        (if t r.succ ≤ p x ∧ ¬ t r.succ ≤ p y then t r.succ - t r.castSucc else 0) =
        (if t r.succ ≤ p x then t r.succ - t r.castSucc else 0) -
        (if t r.succ ≤ min (p x) (p y) then t r.succ - t r.castSucc else 0) := fun r => by
      by_cases h1 : t r.succ ≤ p x <;> by_cases h2 : t r.succ ≤ p y
      · simp [h1, h2, le_min h1 h2]
      · have hnot : ¬ t r.succ ≤ min (p x) (p y) := fun h => h2 (h.trans (min_le_right _ _))
        simp [h1, h2, hnot]
      · have hnot : ¬ t r.succ ≤ min (p x) (p y) := fun h => h1 (h.trans (min_le_left _ _))
        simp [h1, h2, hnot]
      · have hnot : ¬ t r.succ ≤ min (p x) (p y) := fun h => h1 (h.trans (min_le_left _ _))
        simp [h1, h2, hnot]
    simp_rw [hpt, Finset.sum_sub_distrib, hgrid_sum _ hpxG, hgrid_sum _ hminG]
    rcases le_total (p x) (p y) with h | h
    · rw [min_eq_left h, sub_self, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]

/-! ### Master Expected-Margin Identity -/

/-- Local expectation of `pivotMargin D w lam v` expanded in terms of `μ.marginal` and `μ.rlProb`. -/
lemma expectedMargin_eq {D : Digraph V} (hQ : QFree D 3) (w : V → ℝ) (lam : ℝ) (v : V)
    (μ : RandPlacement (nonNbhd D v)) :
    expectedMargin D w lam v μ =
      w v * mass w (nonNbhd D v) +
      (∑ i : V, ∑ o : V, if D.adj i v ∧ D.adj v o ∧ NonEdge D i o then w i * w o else 0) +
      (∑ i : V, ∑ u : V, if D.adj i v ∧ NonEdge D v u ∧ NonEdge D i u then w i * w u * μ.marginal u else 0) +
      (∑ u : V, ∑ o : V, if NonEdge D v u ∧ D.adj v o ∧ NonEdge D u o then w u * w o * (1 - μ.marginal u) else 0) +
      (∑ x : V, ∑ y : V, if NonEdge D v x ∧ NonEdge D v y ∧ NonEdge D x y then w x * w y * μ.rlProb y x else 0) -
      lam * (∑ u : V, if NonEdge D v u then w u * midMass D w v u * (1 - μ.marginal u) else 0) -
      lam * (∑ u : V, if NonEdge D v u then w u * midMass D w u v * μ.marginal u else 0) -
      lam * (∑ x : V, ∑ y : V, if NonEdge D v x ∧ NonEdge D v y ∧ D.adj x y then w x * w y * μ.rlProb x y else 0) := by
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  have h1m : ∀ u : V, (∑ ω : μ.Ω, if u ∉ μ.subset ω then μ.prob ω else 0) = 1 - μ.marginal u := by
    intro u
    unfold RandPlacement.marginal
    have hsplit : ∀ ω : μ.Ω, (if u ∈ μ.subset ω then μ.prob ω else 0) +
        (if u ∉ μ.subset ω then μ.prob ω else 0) = μ.prob ω := fun ω => by
      by_cases hu : u ∈ μ.subset ω <;> simp [hu]
    have htot : (∑ ω : μ.Ω, if u ∈ μ.subset ω then μ.prob ω else 0) +
        (∑ ω : μ.Ω, if u ∉ μ.subset ω then μ.prob ω else 0) = 1 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun ω _ => hsplit ω, μ.prob_sum]
    linarith
  -- Pointwise decomposition of `cutNonEdgeWeight` and `cutArcWeight` for any `S ⊆ nonNbhd D v`.
  have hcutNE : ∀ S : Finset V, S ⊆ nonNbhd D v →
      cutNonEdgeWeight D w (pivotLeft D v S) (pivotRight D v S) =
      (∑ i : V, ∑ o : V, if D.adj i v ∧ D.adj v o ∧ NonEdge D i o then w i * w o else 0) +
      (∑ i : V, ∑ u : V, if D.adj i v ∧ NonEdge D v u ∧ NonEdge D i u then (if u ∈ S then w i * w u else 0) else 0) +
      (∑ u : V, ∑ o : V, if NonEdge D v u ∧ D.adj v o ∧ NonEdge D u o then (if u ∉ S then w u * w o else 0) else 0) +
      (∑ x : V, ∑ y : V, if NonEdge D v x ∧ NonEdge D v y ∧ NonEdge D x y then
        (if y ∈ S ∧ x ∉ S then w x * w y else 0) else 0) := by
    intro S hS
    unfold cutNonEdgeWeight pivotLeft pivotRight
    have hdI : Disjoint (inNbhd D v) (nonNbhd D v \ S) := by
      rw [Finset.disjoint_left]; intro u huI huR
      exact (mem_nonNbhd.1 (Finset.mem_sdiff.1 huR).1).2.2 (mem_inNbhd.1 huI)
    have hdO : Disjoint (outNbhd D v) S := by
      rw [Finset.disjoint_left]; intro u huO huS
      exact (mem_nonNbhd.1 (hS huS)).2.1 (mem_outNbhd.1 huO)
    rw [Finset.sum_union hdI]
    simp_rw [Finset.sum_union hdO, Finset.sum_add_distrib]
    have h1 : (∑ i ∈ inNbhd D v, ∑ o ∈ outNbhd D v, if NonEdge D i o then w i * w o else 0) =
        ∑ i : V, ∑ o : V, if D.adj i v ∧ D.adj v o ∧ NonEdge D i o then w i * w o else 0 := by
      have hI : inNbhd D v = Finset.univ.filter (fun i => D.adj i v) := by ext i; simp
      have hO : outNbhd D v = Finset.univ.filter (fun o => D.adj v o) := by ext o; simp
      rw [hI, hO, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : D.adj i v
      · simp only [hi, true_and, ↓reduceIte, Finset.sum_filter]
        refine Finset.sum_congr rfl fun o _ => by by_cases ho : D.adj v o <;> simp [ho]
      · simp [hi]
    have h2 : (∑ i ∈ inNbhd D v, ∑ u ∈ S, if NonEdge D i u then w i * w u else 0) =
        ∑ i : V, ∑ u : V, if D.adj i v ∧ NonEdge D v u ∧ NonEdge D i u then (if u ∈ S then w i * w u else 0) else 0 := by
      have hI : inNbhd D v = Finset.univ.filter (fun i => D.adj i v) := by ext i; simp
      have hS' : S = Finset.univ.filter (fun u => NonEdge D v u ∧ u ∈ S) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hu => ⟨mem_nonNbhd.1 (hS hu), hu⟩, fun h => h.2⟩
      conv_lhs => rw [hI, hS', Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : D.adj i v
      · simp only [hi, true_and, ↓reduceIte, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => by
          by_cases h1' : NonEdge D v u <;> by_cases h2' : NonEdge D i u <;> by_cases h3' : u ∈ S <;>
            simp [h1', h2', h3']
      · simp [hi]
    have h3 : (∑ u ∈ nonNbhd D v \ S, ∑ o ∈ outNbhd D v, if NonEdge D u o then w u * w o else 0) =
        ∑ u : V, ∑ o : V, if NonEdge D v u ∧ D.adj v o ∧ NonEdge D u o then (if u ∉ S then w u * w o else 0) else 0 := by
      have hR : nonNbhd D v \ S = Finset.univ.filter (fun u => NonEdge D v u ∧ u ∉ S) := by
        ext u; simp
      have hO : outNbhd D v = Finset.univ.filter (fun o => D.adj v o) := by ext o; simp
      conv_lhs => rw [hR, hO, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h1' : NonEdge D v u <;> by_cases h2' : u ∉ S
      · rw [ite_eq_left ⟨h1', h2'⟩, Finset.sum_filter]
        refine Finset.sum_congr rfl fun o _ => by
          by_cases ho : D.adj v o <;> by_cases hne : NonEdge D u o <;> simp [h1', h2', ho, hne]
      · simp [h1', h2']
      · simp [h1']
      · simp [h1']
    have h4 : (∑ x ∈ nonNbhd D v \ S, ∑ y ∈ S, if NonEdge D x y then w x * w y else 0) =
        ∑ x : V, ∑ y : V, if NonEdge D v x ∧ NonEdge D v y ∧ NonEdge D x y then
          (if y ∈ S ∧ x ∉ S then w x * w y else 0) else 0 := by
      have hR : nonNbhd D v \ S = Finset.univ.filter (fun x => NonEdge D v x ∧ x ∉ S) := by
        ext x; simp
      have hS' : S = Finset.univ.filter (fun y => NonEdge D v y ∧ y ∈ S) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hy => ⟨mem_nonNbhd.1 (hS hy), hy⟩, fun h => h.2⟩
      conv_lhs => rw [hR, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1' : NonEdge D v x <;> by_cases h2' : x ∉ S
      · rw [ite_eq_left ⟨h1', h2'⟩]
        conv_lhs => rw [hS', Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => by
          by_cases h3' : NonEdge D v y <;> by_cases h4' : NonEdge D x y <;> by_cases h5' : y ∈ S <;>
            simp [h1', h2', h3', h4', h5']
      · simp [h1', h2']
      · simp [h1']
      · simp [h1']
    rw [h1, h2, h3, h4]; ring
  have hcutA : ∀ S : Finset V, S ⊆ nonNbhd D v →
      cutArcWeight D (fun a b => w a * w b) (pivotRight D v S) (pivotLeft D v S) =
      (∑ u : V, if NonEdge D v u then (if u ∉ S then w u * midMass D w v u else 0) else 0) +
      (∑ u : V, if NonEdge D v u then (if u ∈ S then w u * midMass D w u v else 0) else 0) +
      (∑ x : V, ∑ y : V, if NonEdge D v x ∧ NonEdge D v y ∧ D.adj x y then
        (if x ∈ S ∧ y ∉ S then w x * w y else 0) else 0) := by
    intro S hS
    unfold cutArcWeight pivotLeft pivotRight
    have hdI : Disjoint (inNbhd D v) (nonNbhd D v \ S) := by
      rw [Finset.disjoint_left]; intro u huI huR
      exact (mem_nonNbhd.1 (Finset.mem_sdiff.1 huR).1).2.2 (mem_inNbhd.1 huI)
    have hdO : Disjoint (outNbhd D v) S := by
      rw [Finset.disjoint_left]; intro u huO huS
      exact (mem_nonNbhd.1 (hS huS)).2.1 (mem_outNbhd.1 huO)
    rw [Finset.sum_union hdO]
    simp_rw [Finset.sum_union hdI, Finset.sum_add_distrib]
    have hOI0 : ∑ o ∈ outNbhd D v, ∑ i ∈ inNbhd D v, (if D.adj o i then w o * w i else 0) = 0 :=
      Finset.sum_eq_zero fun o ho => Finset.sum_eq_zero fun i hi => by
        have hno : ¬ D.adj o i := fun hoi =>
          hQ 3 (by omega) le_rfl ⟨v, o, mem_outNbhd.1 ho, i, hoi, v, mem_inNbhd.1 hi, rfl⟩
        simp [hno]
    have hOR : (∑ o ∈ outNbhd D v, ∑ u ∈ nonNbhd D v \ S, if D.adj o u then w o * w u else 0) =
        ∑ u : V, if NonEdge D v u then (if u ∉ S then w u * midMass D w v u else 0) else 0 := by
      rw [Finset.sum_comm]
      have hR : nonNbhd D v \ S = Finset.univ.filter (fun u => NonEdge D v u ∧ u ∉ S) := by
        ext u; simp
      conv_lhs => rw [hR, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h1 : NonEdge D v u <;> by_cases h2 : u ∉ S
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]
        have hfilt : (outNbhd D v).filter (fun o => D.adj o u) = middleSet D v u := by
          ext o; simp [mem_middleSet, mem_outNbhd]
        rw [← Finset.sum_filter, hfilt]
        unfold midMass mass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun o _ => mul_comm _ _
      · simp [h1, h2]
      · simp [h1]
      · simp [h1]
    have hSI : (∑ u ∈ S, ∑ i ∈ inNbhd D v, if D.adj u i then w u * w i else 0) =
        ∑ u : V, if NonEdge D v u then (if u ∈ S then w u * midMass D w u v else 0) else 0 := by
      have hS' : S = Finset.univ.filter (fun u => NonEdge D v u ∧ u ∈ S) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hu => ⟨mem_nonNbhd.1 (hS hu), hu⟩, fun h => h.2⟩
      conv_lhs => rw [hS', Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h1 : NonEdge D v u <;> by_cases h2 : u ∈ S
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]
        have hfilt : (inNbhd D v).filter (fun i => D.adj u i) = middleSet D u v := by
          ext i; simp [mem_middleSet, mem_inNbhd, and_comm]
        rw [← Finset.sum_filter, hfilt]
        unfold midMass mass
        rw [Finset.mul_sum]
      · simp [h1, h2]
      · simp [h1]
      · simp [h1]
    have hSR : (∑ x ∈ S, ∑ y ∈ nonNbhd D v \ S, if D.adj x y then w x * w y else 0) =
        ∑ x : V, ∑ y : V, if NonEdge D v x ∧ NonEdge D v y ∧ D.adj x y then
          (if x ∈ S ∧ y ∉ S then w x * w y else 0) else 0 := by
      have h1 : (∑ x ∈ S, ∑ y ∈ nonNbhd D v \ S, if D.adj x y then w x * w y else 0) =
          ∑ x : V, if NonEdge D v x ∧ x ∈ S then
            ∑ y ∈ nonNbhd D v \ S, if D.adj x y then w x * w y else 0 else 0 := by
        rw [← Finset.sum_filter]
        congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hx => ⟨mem_nonNbhd.1 (hS hx), hx⟩, fun h => h.2⟩
      rw [h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1' : NonEdge D v x <;> by_cases h2' : x ∈ S
      · rw [ite_eq_left ⟨h1', h2'⟩]
        have hR : nonNbhd D v \ S = Finset.univ.filter (fun y => NonEdge D v y ∧ y ∉ S) := by ext y; simp
        rw [hR, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => by
          by_cases h3' : NonEdge D v y <;> by_cases h4' : D.adj x y <;> by_cases h5' : y ∉ S <;>
            simp [h1', h2', h3', h4', h5']
      · simp [h1', h2']
      · simp [h1']
      · simp [h1']
    rw [hOI0, hOR, hSI, hSR]; ring
  -- Average `pivotMargin` over `ω : μ.Ω`.
  unfold expectedMargin pivotMargin
  have hterm : ∀ ω : μ.Ω,
      μ.prob ω * (w v * mass w (nonNbhd D v) +
        cutNonEdgeWeight D w (pivotLeft D v (μ.subset ω)) (pivotRight D v (μ.subset ω)) -
        lam * cutArcWeight D (fun a b => w a * w b) (pivotRight D v (μ.subset ω)) (pivotLeft D v (μ.subset ω))) =
      μ.prob ω * (w v * mass w (nonNbhd D v)) +
      μ.prob ω * (∑ i : V, ∑ o : V, if D.adj i v ∧ D.adj v o ∧ NonEdge D i o then w i * w o else 0) +
      μ.prob ω * (∑ i : V, ∑ u : V, if D.adj i v ∧ NonEdge D v u ∧ NonEdge D i u then
        (if u ∈ μ.subset ω then w i * w u else 0) else 0) +
      μ.prob ω * (∑ u : V, ∑ o : V, if NonEdge D v u ∧ D.adj v o ∧ NonEdge D u o then
        (if u ∉ μ.subset ω then w u * w o else 0) else 0) +
      μ.prob ω * (∑ x : V, ∑ y : V, if NonEdge D v x ∧ NonEdge D v y ∧ NonEdge D x y then
        (if y ∈ μ.subset ω ∧ x ∉ μ.subset ω then w x * w y else 0) else 0) -
      lam * (μ.prob ω * ∑ u : V, if NonEdge D v u then (if u ∉ μ.subset ω then w u * midMass D w v u else 0) else 0) -
      lam * (μ.prob ω * ∑ u : V, if NonEdge D v u then (if u ∈ μ.subset ω then w u * midMass D w u v else 0) else 0) -
      lam * (μ.prob ω * ∑ x : V, ∑ y : V, if NonEdge D v x ∧ NonEdge D v y ∧ D.adj x y then
        (if x ∈ μ.subset ω ∧ y ∉ μ.subset ω then w x * w y else 0) else 0) := fun ω => by
    rw [hcutNE _ (μ.subset_sub ω), hcutA _ (μ.subset_sub ω)]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Evaluate each of the 8 expectations by swapping the `ω` sum inside.
  have e1 : (∑ ω : μ.Ω, μ.prob ω * (w v * mass w (nonNbhd D v))) = w v * mass w (nonNbhd D v) := by
    rw [← Finset.sum_mul, μ.prob_sum, one_mul]
  have e2 : (∑ ω : μ.Ω, μ.prob ω * ∑ i : V, ∑ o : V, if D.adj i v ∧ D.adj v o ∧ NonEdge D i o then w i * w o else 0) =
      ∑ i : V, ∑ o : V, if D.adj i v ∧ D.adj v o ∧ NonEdge D i o then w i * w o else 0 := by
    rw [← Finset.sum_mul, μ.prob_sum, one_mul]
  have e3 : (∑ ω : μ.Ω, μ.prob ω * ∑ i : V, ∑ u : V,
        if D.adj i v ∧ NonEdge D v u ∧ NonEdge D i u then (if u ∈ μ.subset ω then w i * w u else 0) else 0) =
      ∑ i : V, ∑ u : V, if D.adj i v ∧ NonEdge D v u ∧ NonEdge D i u then w i * w u * μ.marginal u else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : D.adj i v ∧ NonEdge D v u ∧ NonEdge D i u
    · simp_rw [ite_eq_left h]
      unfold RandPlacement.marginal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    · simp_rw [ite_eq_right h]; simp
  have e4 : (∑ ω : μ.Ω, μ.prob ω * ∑ u : V, ∑ o : V,
        if NonEdge D v u ∧ D.adj v o ∧ NonEdge D u o then (if u ∉ μ.subset ω then w u * w o else 0) else 0) =
      ∑ u : V, ∑ o : V, if NonEdge D v u ∧ D.adj v o ∧ NonEdge D u o then w u * w o * (1 - μ.marginal u) else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases h : NonEdge D v u ∧ D.adj v o ∧ NonEdge D u o
    · simp_rw [ite_eq_left h]
      rw [← h1m u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    · simp_rw [ite_eq_right h]; simp
  have e5 : (∑ ω : μ.Ω, μ.prob ω * ∑ x : V, ∑ y : V,
        if NonEdge D v x ∧ NonEdge D v y ∧ NonEdge D x y then
          (if y ∈ μ.subset ω ∧ x ∉ μ.subset ω then w x * w y else 0) else 0) =
      ∑ x : V, ∑ y : V, if NonEdge D v x ∧ NonEdge D v y ∧ NonEdge D x y then w x * w y * μ.rlProb y x else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : NonEdge D v x ∧ NonEdge D v y ∧ NonEdge D x y
    · simp_rw [ite_eq_left h]
      unfold RandPlacement.rlProb
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    · simp_rw [ite_eq_right h]; simp
  have e6 : (∑ ω : μ.Ω, μ.prob ω * ∑ u : V,
        if NonEdge D v u then (if u ∉ μ.subset ω then w u * midMass D w v u else 0) else 0) =
      ∑ u : V, if NonEdge D v u then w u * midMass D w v u * (1 - μ.marginal u) else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : NonEdge D v u
    · simp_rw [ite_eq_left h]
      rw [← h1m u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    · simp_rw [ite_eq_right h]; simp
  have e7 : (∑ ω : μ.Ω, μ.prob ω * ∑ u : V,
        if NonEdge D v u then (if u ∈ μ.subset ω then w u * midMass D w u v else 0) else 0) =
      ∑ u : V, if NonEdge D v u then w u * midMass D w u v * μ.marginal u else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : NonEdge D v u
    · simp_rw [ite_eq_left h]
      unfold RandPlacement.marginal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    · simp_rw [ite_eq_right h]; simp
  have e8 : (∑ ω : μ.Ω, μ.prob ω * ∑ x : V, ∑ y : V,
        if NonEdge D v x ∧ NonEdge D v y ∧ D.adj x y then
          (if x ∈ μ.subset ω ∧ y ∉ μ.subset ω then w x * w y else 0) else 0) =
      ∑ x : V, ∑ y : V, if NonEdge D v x ∧ NonEdge D v y ∧ D.adj x y then w x * w y * μ.rlProb x y else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : NonEdge D v x ∧ NonEdge D v y ∧ D.adj x y
    · simp_rw [ite_eq_left h]
      unfold RandPlacement.rlProb
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    · simp_rw [ite_eq_right h]; simp
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

/-- **Master Expected-Margin Identity:**
Whenever every pivot placement `μ v` has exact right-marginals
`(μ v).marginal u = (1 + (1 - 1 / lam) * midBias D w v u) / 2` on `nonNbhd D v`, the `w`-weighted
total expected margin decomposes exactly into `D_0`, `-(lam - 1) * S`, the 1-arc triple sum, and
the independent triple sum. -/
theorem sum_expectedMargin_eq {D : Digraph V} (hQ : QFree D 3) {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) {lam : ℝ} (hlam : lam ≠ 0)
    (μ : ∀ v : V, RandPlacement (nonNbhd D v))
    (hmarg : ∀ v u : V, NonEdge D v u →
      (μ v).marginal u = (1 + (1 - 1 / lam) * midBias D w v u) / 2) :
    ∑ v : V, w v * expectedMargin D w lam v (μ v) =
      endpointNonEdgeSum D w -
      (lam - 1) * harmonicSquareSum D w +
      (∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then
          w v * w x * w y *
            (1 + ((1 - 1 / lam) * midBias D w v x - (1 - 1 / lam) * midBias D w v y) / 2 -
              lam * (μ v).rlProb x y)
        else 0) +
      (∑ v : V, ∑ x : V, ∑ y : V,
        if NonEdge D v x ∧ NonEdge D v y ∧ NonEdge D x y then
          w v * w x * w y * (μ v).rlProb y x
        else 0) := by
  have hdist : ∀ v : V, w v * expectedMargin D w lam v (μ v) =
      w v * (w v * mass w (nonNbhd D v)) +
      w v * (∑ i : V, ∑ o : V, if D.adj i v ∧ D.adj v o ∧ NonEdge D i o then w i * w o else 0) +
      w v * (∑ i : V, ∑ u : V, if D.adj i v ∧ NonEdge D v u ∧ NonEdge D i u then w i * w u * (μ v).marginal u else 0) +
      w v * (∑ u : V, ∑ o : V, if NonEdge D v u ∧ D.adj v o ∧ NonEdge D u o then w u * w o * (1 - (μ v).marginal u) else 0) +
      w v * (∑ x : V, ∑ y : V, if NonEdge D v x ∧ NonEdge D v y ∧ NonEdge D x y then w x * w y * (μ v).rlProb y x else 0) -
      w v * (lam * ∑ u : V, if NonEdge D v u then w u * midMass D w v u * (1 - (μ v).marginal u) else 0) -
      w v * (lam * ∑ u : V, if NonEdge D v u then w u * midMass D w u v * (μ v).marginal u else 0) -
      w v * (lam * ∑ x : V, ∑ y : V, if NonEdge D v x ∧ NonEdge D v y ∧ D.adj x y then w x * w y * (μ v).rlProb x y else 0) :=
    fun v => by rw [expectedMargin_eq hQ w lam v (μ v)]; ring
  simp_rw [hdist, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- Piece 1: `∑ v, w v * (w v * mass w (nonNbhd D v)) = endpointNonEdgeSum D w`.
  have p1 : (∑ v : V, w v * (w v * mass w (nonNbhd D v))) = endpointNonEdgeSum D w := by
    unfold endpointNonEdgeSum
    refine Finset.sum_congr rfl fun v _ => by ring
  -- Piece 2: Induced 2-paths sum equals `∑ i, ∑ j, [NonEdge i j] * w_i w_j a_{ij}`.
  have p2 : (∑ v : V, w v * ∑ i : V, ∑ o : V, if D.adj i v ∧ D.adj v o ∧ NonEdge D i o then w i * w o else 0) =
      ∑ i : V, ∑ j : V, if NonEdge D i j then w i * w j * avgMidMass D w i j else 0 := by
    have hmid : (∑ v : V, w v * ∑ i : V, ∑ o : V, if D.adj i v ∧ D.adj v o ∧ NonEdge D i o then w i * w o else 0) =
        ∑ i : V, ∑ j : V, if NonEdge D i j then w i * w j * midMass D w i j else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hne : NonEdge D i j
      · simp only [hne, and_true, ↓reduceIte]
        have hfilt : middleSet D i j = Finset.univ.filter fun v => D.adj i v ∧ D.adj v j := by
          ext v; simp [mem_middleSet]
        unfold midMass mass
        rw [hfilt, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      · simp [hne]
    have hswap : (∑ i : V, ∑ j : V, if NonEdge D i j then w i * w j * midMass D w j i else 0) =
        ∑ i : V, ∑ j : V, if NonEdge D i j then w i * w j * midMass D w i j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hne : NonEdge D i j
      · simp only [hne, nonEdge_symm.1 hne, ↓reduceIte]; ring
      · simp only [hne, mt nonEdge_symm.2 hne, ↓reduceIte]
    have havg : ∑ i : V, ∑ j : V, (if NonEdge D i j then w i * w j * avgMidMass D w i j else 0) =
        (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, if NonEdge D i j then w i * w j * midMass D w i j else 0) +
        (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, if NonEdge D i j then w i * w j * midMass D w j i else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by unfold avgMidMass; split_ifs <;> ring
    linarith
  -- Piece 3: Combine `p2` with backward `(O_v → R_v)` and `(R_v → I_v)` terms to get `-(lam - 1) * S`.
  have p_path :
      (∑ i : V, ∑ j : V, if NonEdge D i j then w i * w j * avgMidMass D w i j else 0) -
      (∑ v : V, w v * (lam * ∑ u : V, if NonEdge D v u then w u * midMass D w v u * (1 - (μ v).marginal u) else 0)) -
      (∑ v : V, w v * (lam * ∑ u : V, if NonEdge D v u then w u * midMass D w u v * (μ v).marginal u else 0)) =
      -(lam - 1) * harmonicSquareSum D w := by
    unfold harmonicSquareSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hne : NonEdge D v u
    · simp only [hne, ↓reduceIte, hmarg v u hne]
      have hk := midMass_eq_avgMidMass_mul_one_add_bias D hw v u
      have hl := midMass_eq_avgMidMass_mul_one_add_bias D hw u v
      rw [avgMidMass_symm, midBias_antisymm] at hl
      rw [hk, hl, midRho]
      field_simp [hlam]
      ring
    · simp [hne]
  -- Piece 4: One-arc triples `(v, x, y)` from `(I_y × S_y)`, `(R_x \ S_x × O_x)`, and `(S_v × (R_v \ S_v))`.
  have p_one1 : (∑ y : V, w y * ∑ x : V, ∑ v : V,
        if D.adj x y ∧ NonEdge D y v ∧ NonEdge D x v then w x * w v * (μ y).marginal v else 0) =
      ∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then
          w v * w x * w y * ((1 - (1 - 1 / lam) * midBias D w v y) / 2) else 0 := by
    simp_rw [Finset.mul_sum]
    have hsw1 : (∑ y : V, ∑ x : V, ∑ v : V,
          w y * if D.adj x y ∧ NonEdge D y v ∧ NonEdge D x v then w x * w v * (μ y).marginal v else 0) =
        ∑ y : V, ∑ v : V, ∑ x : V,
          w y * if D.adj x y ∧ NonEdge D y v ∧ NonEdge D x v then w x * w v * (μ y).marginal v else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hiff : (D.adj x y ∧ NonEdge D y v ∧ NonEdge D x v) ↔ (D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y) := by
      rw [nonEdge_symm (i := y), nonEdge_symm (i := x)]; tauto
    by_cases h : D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h, hmarg y v (nonEdge_symm.1 h.2.2), midBias_antisymm D w v y]
      ring
    · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h, mul_zero]
  have p_one2 : (∑ x : V, w x * ∑ v : V, ∑ y : V,
        if NonEdge D x v ∧ D.adj x y ∧ NonEdge D v y then w v * w y * (1 - (μ x).marginal v) else 0) =
      ∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then
          w v * w x * w y * ((1 + (1 - 1 / lam) * midBias D w v x) / 2) else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => ?_
    have hiff : (NonEdge D x v ∧ D.adj x y ∧ NonEdge D v y) ↔ (D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y) := by
      rw [nonEdge_symm (i := x)]; tauto
    by_cases h : D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h, hmarg x v (nonEdge_symm.1 h.2.1), midBias_antisymm D w v x]
      ring
    · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h, mul_zero]
  have p_one3 : (∑ v : V, w v * (lam * ∑ x : V, ∑ y : V,
        if NonEdge D v x ∧ NonEdge D v y ∧ D.adj x y then w x * w y * (μ v).rlProb x y else 0)) =
      ∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then w v * w x * w y * (lam * (μ v).rlProb x y) else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hiff : (NonEdge D v x ∧ NonEdge D v y ∧ D.adj x y) ↔ (D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y) := by tauto
    by_cases h : D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]; ring
    · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h, mul_zero, mul_zero]
  have p_ind : (∑ v : V, w v * ∑ x : V, ∑ y : V,
        if NonEdge D v x ∧ NonEdge D v y ∧ NonEdge D x y then w x * w y * (μ v).rlProb y x else 0) =
      ∑ v : V, ∑ x : V, ∑ y : V,
        if NonEdge D v x ∧ NonEdge D v y ∧ NonEdge D x y then w v * w x * w y * (μ v).rlProb y x else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  have p_one_comb :
      (∑ v : V, ∑ x : V, ∑ y : V, if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then
        w v * w x * w y * ((1 - (1 - 1 / lam) * midBias D w v y) / 2) else 0) +
      (∑ v : V, ∑ x : V, ∑ y : V, if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then
        w v * w x * w y * ((1 + (1 - 1 / lam) * midBias D w v x) / 2) else 0) -
      (∑ v : V, ∑ x : V, ∑ y : V, if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then
        w v * w x * w y * (lam * (μ v).rlProb x y) else 0) =
      ∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then
          w v * w x * w y *
            (1 + ((1 - 1 / lam) * midBias D w v x - (1 - 1 / lam) * midBias D w v y) / 2 -
              lam * (μ v).rlProb x y)
        else 0 := by
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  rw [p1, p2, p_one1, p_one2, p_one3, p_ind]
  linarith [p_path, p_one_comb]

/-! ### Global Unconditional `15 β_w ≤ 11 γ_w` Theorem -/

/-- Elementary quadratic certificate at `λ = 15/11, η = 8/11`:
`1 - (4/15) |d| - (30/121) (1 - (4/15) |d|)^2 ≥ (8/11) (1 - d^2)` for ALL `d : ℝ`. -/
private lemma global_pivot_quad_bound (d : ℝ) :
    (8 / 11 : ℝ) * (1 - d ^ 2) ≤
      1 - (4 / 15 : ℝ) * |d| - (15 / 11 : ℝ) * (8 / 11 : ℝ) * (1 - (4 / 15 : ℝ) * |d|) ^ 2 / 4 := by
  set u : ℝ := |d|
  have hu2 : u ^ 2 = d ^ 2 := sq_abs d
  rw [← hu2]
  have hid :
      (1 - (4 / 15 : ℝ) * u - (15 / 11 : ℝ) * (8 / 11 : ℝ) * (1 - (4 / 15 : ℝ) * u) ^ 2 / 4) -
      (8 / 11 : ℝ) * (1 - u ^ 2) =
      ((1288 * u - 122) ^ 2 + 43076) / (1815 * 1288) := by
    ring
  have hnn : 0 ≤ ((1288 * u - 122) ^ 2 + 43076) / (1815 * 1288) := by positivity
  linarith

/-- Decomposition of `∑_{(i,j) diag} w_i w_j ρ_{ij} * w(R_i ∪ R_j) / 2` into endpoint `D_0`,
1-arc triples, and independent triples. -/
private lemma sum_nonNbhd_union_decomp {D : Digraph V} (hQ : QFree D 3) {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) :
    (∑ p : V × V, if IsDiagonal D p.1 p.2 then
        w p.1 * w p.2 * midRho D w p.1 p.2 * (mass w (nonNbhd D p.1 ∪ nonNbhd D p.2) / 2) else 0) ≤
      endpointNonEdgeSum D w +
      (∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then
          w v * w x * w y * (midRho D w v x + midRho D w v y)
        else 0) +
      (1 / 2 : ℝ) * ∑ v : V, ∑ x : V, ∑ y : V,
        if NonEdge D v x ∧ NonEdge D v y ∧ NonEdge D x y then
          w v * w x * w y * midRho D w v x
        else 0 := by
  -- Step 1: Enlarge summation from diagonals to all ordered non-edges.
  have hstep1 : (∑ p : V × V, if IsDiagonal D p.1 p.2 then
        w p.1 * w p.2 * midRho D w p.1 p.2 * (mass w (nonNbhd D p.1 ∪ nonNbhd D p.2) / 2) else 0) ≤
      ∑ i : V, ∑ j : V, if NonEdge D i j then
        w i * w j * midRho D w i j * (mass w (nonNbhd D i ∪ nonNbhd D j) / 2) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hd : IsDiagonal D i j
    · simp only [hd, isDiagonal_implies_nonEdge hQ hd, ↓reduceIte, le_rfl]
    · simp only [hd, ↓reduceIte]
      split_ifs
      · exact mul_nonneg (mul_nonneg (mul_nonneg (hw i) (hw j)) (midRho_nonneg D hw i j))
          (div_nonneg (mass_nonneg hw _) (by norm_num))
      · exact le_rfl
  -- Step 2: Pointwise upper bound on `mass w (nonNbhd D i ∪ nonNbhd D j)` for each non-edge `(i, j)`.
  have hunion_le : ∀ i j : V, NonEdge D i j →
      mass w (nonNbhd D i ∪ nonNbhd D j) ≤
        w i + w j +
        (∑ z : V, if D.adj j z ∧ NonEdge D i z then w z else 0) +
        (∑ z : V, if D.adj z j ∧ NonEdge D i z then w z else 0) +
        (∑ z : V, if D.adj i z ∧ NonEdge D j z then w z else 0) +
        (∑ z : V, if D.adj z i ∧ NonEdge D j z then w z else 0) +
        (∑ z : V, if NonEdge D i z ∧ NonEdge D j z then w z else 0) := by
    intro i j _
    have hfilt : mass w (nonNbhd D i ∪ nonNbhd D j) =
        ∑ z : V, if z ∈ nonNbhd D i ∪ nonNbhd D j then w z else 0 := by
      unfold mass
      rw [← Finset.sum_filter]
      congr 1; ext z; simp
    have hwi : w i = ∑ z : V, if z = i then w z else 0 := by simp
    have hwj : w j = ∑ z : V, if z = j then w z else 0 := by simp
    rw [hfilt, hwi, hwj]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have hwz : 0 ≤ w z := hw z
    have h1 : 0 ≤ (if z = i then w z else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ (if z = j then w z else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if D.adj j z ∧ NonEdge D i z then w z else 0) := by split_ifs <;> linarith
    have h4 : 0 ≤ (if D.adj z j ∧ NonEdge D i z then w z else 0) := by split_ifs <;> linarith
    have h5 : 0 ≤ (if D.adj i z ∧ NonEdge D j z then w z else 0) := by split_ifs <;> linarith
    have h6 : 0 ≤ (if D.adj z i ∧ NonEdge D j z then w z else 0) := by split_ifs <;> linarith
    have h7 : 0 ≤ (if NonEdge D i z ∧ NonEdge D j z then w z else 0) := by split_ifs <;> linarith
    by_cases hmem : z ∈ nonNbhd D i ∪ nonNbhd D j
    · rw [ite_eq_left hmem]
      by_cases hzi : z = i
      · have ht : (if z = i then w z else 0) = w z := by simp [hzi]
        linarith
      · by_cases hzj : z = j
        · have ht : (if z = j then w z else 0) = w z := by simp [hzj]
          linarith
        · rcases Finset.mem_union.1 hmem with hni | hnj
          · have hnei : NonEdge D i z := mem_nonNbhd.1 hni
            by_cases hnej : NonEdge D j z
            · have ht : (if NonEdge D i z ∧ NonEdge D j z then w z else 0) = w z := by simp [hnei, hnej]
              linarith
            · have hadj : D.adj j z ∨ D.adj z j := by
                by_contra hno; push Not at hno
                exact hnej ⟨Ne.symm hzj, hno.1, hno.2⟩
              rcases hadj with hjz | hzj'
              · have ht : (if D.adj j z ∧ NonEdge D i z then w z else 0) = w z := by simp [hjz, hnei]
                linarith
              · have ht : (if D.adj z j ∧ NonEdge D i z then w z else 0) = w z := by simp [hzj', hnei]
                linarith
          · have hnej : NonEdge D j z := mem_nonNbhd.1 hnj
            by_cases hnei : NonEdge D i z
            · have ht : (if NonEdge D i z ∧ NonEdge D j z then w z else 0) = w z := by simp [hnei, hnej]
              linarith
            · have hadj : D.adj i z ∨ D.adj z i := by
                by_contra hno; push Not at hno
                exact hnei ⟨Ne.symm hzi, hno.1, hno.2⟩
              rcases hadj with hiz | hzi'
              · have ht : (if D.adj i z ∧ NonEdge D j z then w z else 0) = w z := by simp [hiz, hnej]
                linarith
              · have ht : (if D.adj z i ∧ NonEdge D j z then w z else 0) = w z := by simp [hzi', hnej]
                linarith
    · rw [ite_eq_right hmem]; linarith
  -- Step 3: Multiply by `(w i * w j * midRho D w i j) / 2` and sum over `(i, j)`.
  have hstep2 : (∑ i : V, ∑ j : V, if NonEdge D i j then
        w i * w j * midRho D w i j * (mass w (nonNbhd D i ∪ nonNbhd D j) / 2) else 0) ≤
      (∑ i : V, ∑ j : V, if NonEdge D i j then w i * w j * midRho D w i j * ((w i + w j) / 2) else 0) +
      (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, ∑ z : V,
        if NonEdge D i j ∧ D.adj j z ∧ NonEdge D i z then w i * w j * w z * midRho D w i j else 0) +
      (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, ∑ z : V,
        if NonEdge D i j ∧ D.adj z j ∧ NonEdge D i z then w i * w j * w z * midRho D w i j else 0) +
      (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, ∑ z : V,
        if NonEdge D i j ∧ D.adj i z ∧ NonEdge D j z then w i * w j * w z * midRho D w i j else 0) +
      (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, ∑ z : V,
        if NonEdge D i j ∧ D.adj z i ∧ NonEdge D j z then w i * w j * w z * midRho D w i j else 0) +
      (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, ∑ z : V,
        if NonEdge D i j ∧ NonEdge D i z ∧ NonEdge D j z then w i * w j * w z * midRho D w i j else 0) := by
    have hrew : ∀ (P Q : V → V → V → Prop),
        (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, ∑ z : V,
          if NonEdge D i j ∧ P i j z ∧ Q i j z then w i * w j * w z * midRho D w i j else 0) =
        ∑ i : V, ∑ j : V, if NonEdge D i j then
          w i * w j * midRho D w i j * ((∑ z : V, if P i j z ∧ Q i j z then w z else 0) / 2) else 0 := fun P Q => by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hne : NonEdge D i j
      · rw [ite_eq_left hne, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by
          by_cases hPQ : P i j z ∧ Q i j z
          · rw [ite_eq_left ⟨hne, hPQ⟩, ite_eq_left hPQ]; ring
          · rw [ite_eq_right (fun h => hPQ h.2), ite_eq_right hPQ]; ring
      · rw [ite_eq_right hne]
        exact Finset.sum_eq_zero fun z _ => by rw [ite_eq_right (fun h => hne h.1), mul_zero]
    have hrew1 :
        (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, ∑ z : V,
          if NonEdge D i j ∧ D.adj j z ∧ NonEdge D i z then w i * w j * w z * midRho D w i j else 0) =
        ∑ i : V, ∑ j : V, if NonEdge D i j then
          w i * w j * midRho D w i j * ((∑ z : V, if D.adj j z ∧ NonEdge D i z then w z else 0) / 2) else 0 :=
      hrew (fun _ j z => D.adj j z) (fun i _ z => NonEdge D i z)
    have hrew2 :
        (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, ∑ z : V,
          if NonEdge D i j ∧ D.adj z j ∧ NonEdge D i z then w i * w j * w z * midRho D w i j else 0) =
        ∑ i : V, ∑ j : V, if NonEdge D i j then
          w i * w j * midRho D w i j * ((∑ z : V, if D.adj z j ∧ NonEdge D i z then w z else 0) / 2) else 0 :=
      hrew (fun _ j z => D.adj z j) (fun i _ z => NonEdge D i z)
    have hrew3 :
        (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, ∑ z : V,
          if NonEdge D i j ∧ D.adj i z ∧ NonEdge D j z then w i * w j * w z * midRho D w i j else 0) =
        ∑ i : V, ∑ j : V, if NonEdge D i j then
          w i * w j * midRho D w i j * ((∑ z : V, if D.adj i z ∧ NonEdge D j z then w z else 0) / 2) else 0 :=
      hrew (fun i _ z => D.adj i z) (fun _ j z => NonEdge D j z)
    have hrew4 :
        (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, ∑ z : V,
          if NonEdge D i j ∧ D.adj z i ∧ NonEdge D j z then w i * w j * w z * midRho D w i j else 0) =
        ∑ i : V, ∑ j : V, if NonEdge D i j then
          w i * w j * midRho D w i j * ((∑ z : V, if D.adj z i ∧ NonEdge D j z then w z else 0) / 2) else 0 :=
      hrew (fun i _ z => D.adj z i) (fun _ j z => NonEdge D j z)
    have hrew5 :
        (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, ∑ z : V,
          if NonEdge D i j ∧ NonEdge D i z ∧ NonEdge D j z then w i * w j * w z * midRho D w i j else 0) =
        ∑ i : V, ∑ j : V, if NonEdge D i j then
          w i * w j * midRho D w i j * ((∑ z : V, if NonEdge D i z ∧ NonEdge D j z then w z else 0) / 2) else 0 :=
      hrew (fun i _ z => NonEdge D i z) (fun _ j z => NonEdge D j z)
    rw [hrew1, hrew2, hrew3, hrew4, hrew5]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hne : NonEdge D i j
    · simp only [hne, ↓reduceIte]
      have hfac : 0 ≤ w i * w j * midRho D w i j :=
        mul_nonneg (mul_nonneg (hw i) (hw j)) (midRho_nonneg D hw i j)
      have hle := hunion_le i j hne
      have hsum_eq :
          w i * w j * midRho D w i j * ((w i + w j) / 2) +
          w i * w j * midRho D w i j * ((∑ z : V, if D.adj j z ∧ NonEdge D i z then w z else 0) / 2) +
          w i * w j * midRho D w i j * ((∑ z : V, if D.adj z j ∧ NonEdge D i z then w z else 0) / 2) +
          w i * w j * midRho D w i j * ((∑ z : V, if D.adj i z ∧ NonEdge D j z then w z else 0) / 2) +
          w i * w j * midRho D w i j * ((∑ z : V, if D.adj z i ∧ NonEdge D j z then w z else 0) / 2) +
          w i * w j * midRho D w i j * ((∑ z : V, if NonEdge D i z ∧ NonEdge D j z then w z else 0) / 2) =
          w i * w j * midRho D w i j *
            ((w i + w j +
              (∑ z : V, if D.adj j z ∧ NonEdge D i z then w z else 0) +
              (∑ z : V, if D.adj z j ∧ NonEdge D i z then w z else 0) +
              (∑ z : V, if D.adj i z ∧ NonEdge D j z then w z else 0) +
              (∑ z : V, if D.adj z i ∧ NonEdge D j z then w z else 0) +
              (∑ z : V, if NonEdge D i z ∧ NonEdge D j z then w z else 0)) / 2) := by ring
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_left (by linarith) hfac
    · simp [hne]
  -- Step 4: Bound endpoint term by `D_0` and reindex the 4 one-arc sums.
  have hD0_le : (∑ i : V, ∑ j : V, if NonEdge D i j then
        w i * w j * midRho D w i j * ((w i + w j) / 2) else 0) ≤ endpointNonEdgeSum D w := by
    have h1 : (∑ i : V, ∑ j : V, if NonEdge D i j then
          w i * w j * midRho D w i j * ((w i + w j) / 2) else 0) ≤
        ∑ i : V, ∑ j : V, if NonEdge D i j then w i * w j * ((w i + w j) / 2) else 0 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · have hnn : 0 ≤ w i * w j * ((w i + w j) / 2) := by
          have := hw i; have := hw j; positivity
        have hrho := midRho_le_one D w i j
        nlinarith
      · exact le_rfl
    have h2 : (∑ i : V, ∑ j : V, if NonEdge D i j then w i * w j * ((w i + w j) / 2) else 0) =
        endpointNonEdgeSum D w := by
      have hsplit : ∀ i j : V, (if NonEdge D i j then w i * w j * ((w i + w j) / 2) else 0) =
          (1 / 2 : ℝ) * (if NonEdge D i j then (w i) ^ 2 * w j else 0) +
          (1 / 2 : ℝ) * (if NonEdge D i j then (w j) ^ 2 * w i else 0) := fun i j => by
        split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsym : (∑ i : V, ∑ j : V, if NonEdge D i j then (w j) ^ 2 * w i else 0) =
          ∑ i : V, ∑ j : V, if NonEdge D i j then (w i) ^ 2 * w j else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : NonEdge D i j
        · simp [h, nonEdge_symm.1 h]
        · simp [h, mt nonEdge_symm.2 h]
      have hD0 : (∑ i : V, ∑ j : V, if NonEdge D i j then (w i) ^ 2 * w j else 0) =
          endpointNonEdgeSum D w := by
        unfold endpointNonEdgeSum
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfilt : nonNbhd D i = Finset.univ.filter (NonEdge D i) := by ext j; simp
        unfold mass
        rw [hfilt, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hsym, hD0]; ring
    linarith
  have h1a : (∑ i : V, ∑ j : V, ∑ z : V,
        if NonEdge D i j ∧ D.adj j z ∧ NonEdge D i z then w i * w j * w z * midRho D w i j else 0) =
      ∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then w v * w x * w y * midRho D w v x else 0 := by
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hiff : (NonEdge D v x ∧ D.adj x y ∧ NonEdge D v y) ↔ (D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y) := by tauto
    simp [hiff]
  have h1b : (∑ i : V, ∑ j : V, ∑ z : V,
        if NonEdge D i j ∧ D.adj z j ∧ NonEdge D i z then w i * w j * w z * midRho D w i j else 0) =
      ∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then w v * w x * w y * midRho D w v y else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hiff : (NonEdge D v y ∧ D.adj x y ∧ NonEdge D v x) ↔ (D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y) := by tauto
    by_cases h : D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]; ring
    · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]
  have h1c : (∑ i : V, ∑ j : V, ∑ z : V,
        if NonEdge D i j ∧ D.adj i z ∧ NonEdge D j z then w i * w j * w z * midRho D w i j else 0) =
      ∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then w v * w x * w y * midRho D w v x else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hiff : (NonEdge D x v ∧ D.adj x y ∧ NonEdge D v y) ↔ (D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y) := by
      rw [nonEdge_symm (i := x)]; tauto
    by_cases h : D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h, midRho_symm D w x v]; ring
    · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]
  have h1d : (∑ i : V, ∑ j : V, ∑ z : V,
        if NonEdge D i j ∧ D.adj z i ∧ NonEdge D j z then w i * w j * w z * midRho D w i j else 0) =
      ∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then w v * w x * w y * midRho D w v y else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hiff : (NonEdge D y v ∧ D.adj x y ∧ NonEdge D v x) ↔ (D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y) := by
      rw [nonEdge_symm (i := y)]; tauto
    by_cases h : D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h, midRho_symm D w y v]; ring
    · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]
  have hcomb :
      (1 / 2 : ℝ) * (∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then w v * w x * w y * midRho D w v x else 0) +
      (1 / 2 : ℝ) * (∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then w v * w x * w y * midRho D w v y else 0) +
      (1 / 2 : ℝ) * (∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then w v * w x * w y * midRho D w v x else 0) +
      (1 / 2 : ℝ) * (∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then w v * w x * w y * midRho D w v y else 0) =
      ∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then
          w v * w x * w y * (midRho D w v x + midRho D w v y)
        else 0 := by
    have hadd : (∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then w v * w x * w y * midRho D w v x else 0) +
      (∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then w v * w x * w y * midRho D w v y else 0) =
      ∑ v : V, ∑ x : V, ∑ y : V,
        if D.adj x y ∧ NonEdge D v x ∧ NonEdge D v y then
          w v * w x * w y * (midRho D w v x + midRho D w v y) else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        split_ifs <;> ring
    linarith
  have hind_eq : (∑ i : V, ∑ j : V, ∑ z : V,
        if NonEdge D i j ∧ NonEdge D i z ∧ NonEdge D j z then w i * w j * w z * midRho D w i j else 0) =
      ∑ v : V, ∑ x : V, ∑ y : V,
        if NonEdge D v x ∧ NonEdge D v y ∧ NonEdge D x y then w v * w x * w y * midRho D w v x else 0 := rfl
  rw [h1a, h1b, h1c, h1d, hind_eq] at hstep2
  linarith [hstep1, hstep2, hD0_le, hcomb]

/-- **Global Unconditional Weighted Feedback-Arc Bound (`15 β_w ≤ 11 γ_w`):**
For EVERY finite `QFree(3)` oriented digraph `D` and EVERY nonnegative vertex weight `w : V → ℝ`,
`15 * weightedFAS D w ≤ 11 * nonEdgeWeight D w`. -/
theorem qFree3_fifteen_mul_weightedFAS_le_eleven_mul_nonEdgeWeight {D : Digraph V} (hQ : QFree D 3)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    15 * weightedFAS D w ≤ 11 * nonEdgeWeight D w := by
  have hmain : (15 / 11 : ℝ) * weightedFAS D w ≤ nonEdgeWeight D w := by
    refine weightedFAS_le_of_hereditary_pivotMargin (P := fun _ => True) (fun _ _ => trivial)
      (lam := (15 / 11 : ℝ)) (by norm_num) (fun H wH hQH _ hwH hwH_pos => ?_) hQ trivial hw
    let p : _ → _ → ℝ := fun v u => (1 + (4 / 15 : ℝ) * midBias H wH v u) / 2
    have hp0 : ∀ v u, 0 ≤ p v u := fun v u => by
      have hle := abs_le.1 (abs_midBias_le_one H hwH v u)
      dsimp only [p]; linarith
    have hp1 : ∀ v u, p v u ≤ 1 := fun v u => by
      have hle := abs_le.1 (abs_midBias_le_one H hwH v u)
      dsimp only [p]; linarith
    have hex_th : ∀ v, ∃ μ : RandPlacement (nonNbhd H v),
        (∀ u ∈ nonNbhd H v, μ.marginal u = p v u) ∧
        (∀ x ∈ nonNbhd H v, ∀ y ∈ nonNbhd H v, μ.rlProb x y = max 0 (p v x - p v y)) :=
      fun v => exists_commonThreshPlacement (nonNbhd H v) (p v) (fun u _ => hp0 v u) (fun u _ => hp1 v u)
    choose μ_th hμ_th_marg hμ_th_rl using hex_th
    let μ_in : ∀ v, RandPlacement (nonNbhd H v) := fun v =>
      indepPlacement (nonNbhd H v) (p v) (fun u _ => hp0 v u) (fun u _ => hp1 v u)
    let μ : ∀ v, RandPlacement (nonNbhd H v) := fun v =>
      mixPlacement (η := (8 / 11 : ℝ)) (by norm_num) (by norm_num) (μ_th v) (μ_in v)
    have hmarg : ∀ v u, NonEdge H v u →
        (μ v).marginal u = (1 + (1 - 1 / (15 / 11 : ℝ)) * midBias H wH v u) / 2 := by
      intro v u hne
      have hu : u ∈ nonNbhd H v := mem_nonNbhd.2 hne
      dsimp only [μ, μ_in]
      rw [mixPlacement_marginal, hμ_th_marg v u hu, indepPlacement_marginal _ _ _ _ hu]
      dsimp only [p]; ring
    have hsum_eq := sum_expectedMargin_eq hQH hwH (lam := (15 / 11 : ℝ)) (by norm_num) μ hmarg
    have hS_le : harmonicSquareSum H wH ≤
        endpointNonEdgeSum H wH +
        (∑ v, ∑ x, ∑ y,
          if H.adj x y ∧ NonEdge H v x ∧ NonEdge H v y then
            wH v * wH x * wH y * (midRho H wH v x + midRho H wH v y) else 0) +
        (1 / 2 : ℝ) * ∑ v, ∑ x, ∑ y,
          if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
            wH v * wH x * wH y * midRho H wH v x else 0 :=
      (reciprocal_incidence_nonNbhd_union hQH hwH).trans (sum_nonNbhd_union_decomp hQH hwH)
    -- Piece A: `D_0 ≥ 0`.
    have hD0_nn : 0 ≤ endpointNonEdgeSum H wH := by
      unfold endpointNonEdgeSum
      exact Finset.sum_nonneg fun v _ => mul_nonneg (sq_nonneg _) (mass_nonneg hwH _)
    -- Piece B: 1-arc triples cover `(4/11) * (ρ_{vx} + ρ_{vy})`.
    have h1arc :
        (4 / 11 : ℝ) * (∑ v, ∑ x, ∑ y,
          if H.adj x y ∧ NonEdge H v x ∧ NonEdge H v y then
            wH v * wH x * wH y * (midRho H wH v x + midRho H wH v y) else 0) ≤
        ∑ v, ∑ x, ∑ y,
          if H.adj x y ∧ NonEdge H v x ∧ NonEdge H v y then
            wH v * wH x * wH y *
              (1 + ((1 - 1 / (15 / 11 : ℝ)) * midBias H wH v x -
                    (1 - 1 / (15 / 11 : ℝ)) * midBias H wH v y) / 2 -
                (15 / 11 : ℝ) * (μ v).rlProb x y) else 0 := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      split_ifs with h
      · rcases h with ⟨hxy, hne_vx, hne_vy⟩
        have hne_xy : x ≠ y := fun heq => H.loopless x (heq ▸ hxy)
        have hxR : x ∈ nonNbhd H v := mem_nonNbhd.2 hne_vx
        have hyR : y ∈ nonNbhd H v := mem_nonNbhd.2 hne_vy
        have hrl : (μ v).rlProb x y =
            (1 - (8 / 11 : ℝ)) * max 0 (p v x - p v y) + (8 / 11 : ℝ) * (p v x * (1 - p v y)) := by
          dsimp only [μ, μ_in]
          rw [mixPlacement_rlProb, hμ_th_rl v x hxR y hyR, indepPlacement_rlProb _ _ _ _ hxR hyR hne_xy]
        set dx : ℝ := midBias H wH v x
        set dy : ℝ := midBias H wH v y
        set s : ℝ := (4 / 15 : ℝ) * dx
        set t : ℝ := (4 / 15 : ℝ) * dy
        have hpx : p v x = (1 + s) / 2 := rfl
        have hpy : p v y = (1 + t) / 2 := rfl
        have hmax : max (0 : ℝ) (p v x - p v y) = ((s - t) + |s - t|) / 4 := by
          rw [hpx, hpy]
          rcases le_total s t with hle | hle
          · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
          · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
        have hs_abs : |s| = (4 / 15 : ℝ) * |dx| := by
          dsimp only [s]; rw [abs_mul, abs_of_nonneg (by norm_num)]
        have ht_abs : |t| = (4 / 15 : ℝ) * |dy| := by
          dsimp only [t]; rw [abs_mul, abs_of_nonneg (by norm_num)]
        have hcoef :
            (4 / 11 : ℝ) * (midRho H wH v x + midRho H wH v y) ≤
            1 + ((1 - 1 / (15 / 11 : ℝ)) * dx - (1 - 1 / (15 / 11 : ℝ)) * dy) / 2 -
              (15 / 11 : ℝ) * (μ v).rlProb x y := by
          rw [hrl, hmax, hpx, hpy]
          have hqx := global_pivot_quad_bound dx
          have hqy := global_pivot_quad_bound dy
          have h1 : 0 ≤ (s - t) + |s - t| := by linarith [neg_le_abs (s - t)]
          have h2 : 0 ≤ |s| + |t| - |s - t| := by linarith [abs_sub s t]
          have h3 : 0 ≤ (s + t) ^ 2 := sq_nonneg _
          have hsq_s : |s| ^ 2 = s ^ 2 := sq_abs s
          have hsq_t : |t| ^ 2 = t ^ 2 := sq_abs t
          have hid :
              (1 + ((1 - 1 / (15 / 11 : ℝ)) * dx - (1 - 1 / (15 / 11 : ℝ)) * dy) / 2 -
                (15 / 11 : ℝ) * ((1 - (8 / 11 : ℝ)) * ((s - t + |s - t|) / 4) +
                  (8 / 11 : ℝ) * ((1 + s) / 2 * (1 - (1 + t) / 2)))) -
              ((1 / 2 : ℝ) * (1 - |s| - (15 / 11 : ℝ) * (8 / 11 : ℝ) * (1 - |s|) ^ 2 / 4) +
               (1 / 2 : ℝ) * (1 - |t| - (15 / 11 : ℝ) * (8 / 11 : ℝ) * (1 - |t|) ^ 2 / 4)) =
              (7 / 44 : ℝ) * (s - t + |s - t|) + (122 / 484 : ℝ) * (|s| + |t| - |s - t|) +
              (15 / 121 : ℝ) * (s + t) ^ 2 := by
            have hds : (1 - 1 / (15 / 11 : ℝ)) * dx = s := by dsimp only [s]; ring
            have hdt : (1 - 1 / (15 / 11 : ℝ)) * dy = t := by dsimp only [t]; ring
            rw [hds, hdt]
            linear_combination (15 / 121 : ℝ) * hsq_s + (15 / 121 : ℝ) * hsq_t
          have hge_g : (1 / 2 : ℝ) * (1 - |s| - (15 / 11 : ℝ) * (8 / 11 : ℝ) * (1 - |s|) ^ 2 / 4) +
              (1 / 2 : ℝ) * (1 - |t| - (15 / 11 : ℝ) * (8 / 11 : ℝ) * (1 - |t|) ^ 2 / 4) ≤
              1 + ((1 - 1 / (15 / 11 : ℝ)) * dx - (1 - 1 / (15 / 11 : ℝ)) * dy) / 2 -
                (15 / 11 : ℝ) * ((1 - (8 / 11 : ℝ)) * ((s - t + |s - t|) / 4) +
                  (8 / 11 : ℝ) * ((1 + s) / 2 * (1 - (1 + t) / 2))) := by linarith
          rw [hs_abs, ht_abs] at hge_g
          have hrhox : midRho H wH v x = 1 - dx ^ 2 := rfl
          have hrhoy : midRho H wH v y = 1 - dy ^ 2 := rfl
          rw [hrhox, hrhoy]
          linarith
        have hw_nn : 0 ≤ wH v * wH x * wH y := mul_nonneg (mul_nonneg (hwH v) (hwH x)) (hwH y)
        nlinarith
      · simp
    -- Piece C: Independent triples cover `(4/11) * (1/2) * ∑ ρ_{vx}`.
    have hind :
        (2 / 11 : ℝ) * (∑ v, ∑ x, ∑ y,
          if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
            wH v * wH x * wH y * midRho H wH v x else 0) ≤
        ∑ v, ∑ x, ∑ y,
          if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
            wH v * wH x * wH y * (μ v).rlProb y x else 0 := by
      have hswap_rl : (∑ v, ∑ x, ∑ y,
            if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
              wH v * wH x * wH y * (μ v).rlProb x y else 0) =
          ∑ v, ∑ x, ∑ y,
            if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
              wH v * wH x * wH y * (μ v).rlProb y x else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have hiff : (NonEdge H v y ∧ NonEdge H v x ∧ NonEdge H y x) ↔
            (NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y) := by
          rw [nonEdge_symm (i := y)]; tauto
        by_cases h : NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y
        · rw [ite_eq_left (hiff.2 h), ite_eq_left h]; ring
        · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]
      have hswap_rho : (∑ v, ∑ x, ∑ y,
            if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
              wH v * wH x * wH y * midRho H wH v y else 0) =
          ∑ v, ∑ x, ∑ y,
            if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
              wH v * wH x * wH y * midRho H wH v x else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have hiff : (NonEdge H v y ∧ NonEdge H v x ∧ NonEdge H y x) ↔
            (NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y) := by
          rw [nonEdge_symm (i := y)]; tauto
        by_cases h : NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y
        · rw [ite_eq_left (hiff.2 h), ite_eq_left h]; ring
        · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]
      have hpt : (∑ v, ∑ x, ∑ y,
            if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
              wH v * wH x * wH y * ((2 / 11 : ℝ) * (midRho H wH v x + midRho H wH v y)) else 0) ≤
          ∑ v, ∑ x, ∑ y,
            if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
              wH v * wH x * wH y * ((μ v).rlProb x y + (μ v).rlProb y x) else 0 := by
        refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs with h
        · rcases h with ⟨hne_vx, hne_vy, hne_xy⟩
          have hxR : x ∈ nonNbhd H v := mem_nonNbhd.2 hne_vx
          have hyR : y ∈ nonNbhd H v := mem_nonNbhd.2 hne_vy
          have hrl_sum : (μ v).rlProb x y + (μ v).rlProb y x ≥
              (8 / 11 : ℝ) * (p v x * (1 - p v y) + p v y * (1 - p v x)) := by
            dsimp only [μ, μ_in]
            rw [mixPlacement_rlProb, mixPlacement_rlProb,
              indepPlacement_rlProb _ _ _ _ hxR hyR hne_xy.1,
              indepPlacement_rlProb _ _ _ _ hyR hxR hne_xy.1.symm]
            have h1 := (μ_th v).rlProb_nonneg x y
            have h2 := (μ_th v).rlProb_nonneg y x
            linarith
          set dx : ℝ := midBias H wH v x
          set dy : ℝ := midBias H wH v y
          set s : ℝ := (4 / 15 : ℝ) * dx
          set t : ℝ := (4 / 15 : ℝ) * dy
          have hprod : p v x * (1 - p v y) + p v y * (1 - p v x) = (1 - s * t) / 2 := by
            dsimp only [p, s, t]; ring
          have hge : (2 / 11 : ℝ) * (midRho H wH v x + midRho H wH v y) ≤
              (8 / 11 : ℝ) * ((1 - s * t) / 2) := by
            have hrhox : midRho H wH v x = 1 - dx ^ 2 := rfl
            have hrhoy : midRho H wH v y = 1 - dy ^ 2 := rfl
            rw [hrhox, hrhoy]
            have hst : 2 * s * t ≤ s ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (s - t)]
            have hs2 : s ^ 2 ≤ dx ^ 2 := by dsimp only [s]; nlinarith [sq_nonneg dx]
            have ht2 : t ^ 2 ≤ dy ^ 2 := by dsimp only [t]; nlinarith [sq_nonneg dy]
            linarith
          have hw_nn : 0 ≤ wH v * wH x * wH y := mul_nonneg (mul_nonneg (hwH v) (hwH x)) (hwH y)
          nlinarith
        · exact le_rfl
      have hL : (∑ v, ∑ x, ∑ y,
            if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
              wH v * wH x * wH y * ((2 / 11 : ℝ) * (midRho H wH v x + midRho H wH v y)) else 0) =
          (4 / 11 : ℝ) * ∑ v, ∑ x, ∑ y,
            if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
              wH v * wH x * wH y * midRho H wH v x else 0 := by
        have hsp : (∑ v, ∑ x, ∑ y,
              if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
                wH v * wH x * wH y * ((2 / 11 : ℝ) * (midRho H wH v x + midRho H wH v y)) else 0) =
            (2 / 11 : ℝ) * (∑ v, ∑ x, ∑ y,
              if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
                wH v * wH x * wH y * midRho H wH v x else 0) +
            (2 / 11 : ℝ) * (∑ v, ∑ x, ∑ y,
              if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
                wH v * wH x * wH y * midRho H wH v y else 0) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            split_ifs <;> ring
        rw [hsp, hswap_rho]; ring
      have hR : (∑ v, ∑ x, ∑ y,
            if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
              wH v * wH x * wH y * ((μ v).rlProb x y + (μ v).rlProb y x) else 0) =
          2 * ∑ v, ∑ x, ∑ y,
            if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
              wH v * wH x * wH y * (μ v).rlProb y x else 0 := by
        have hsp : (∑ v, ∑ x, ∑ y,
              if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
                wH v * wH x * wH y * ((μ v).rlProb x y + (μ v).rlProb y x) else 0) =
            (∑ v, ∑ x, ∑ y,
              if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
                wH v * wH x * wH y * (μ v).rlProb x y else 0) +
            (∑ v, ∑ x, ∑ y,
              if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
                wH v * wH x * wH y * (μ v).rlProb y x else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            split_ifs <;> ring
        rw [hsp, hswap_rl]; ring
      linarith
    have hsum_nn : 0 ≤ ∑ v, wH v * expectedMargin H wH (15 / 11 : ℝ) v (μ v) := by
      rw [hsum_eq]
      linarith
    exact exists_nonneg_pivotMargin_of_sum_expected hwH hwH_pos (15 / 11 : ℝ) μ hsum_nn
  linarith

/-- Unweighted specialization of the global `15 β ≤ 11 γ` theorem. -/
theorem qFree3_fifteen_mul_fasNum_le_eleven_mul_nonEdgeCount {D : Digraph V} (hQ : QFree D 3) :
    15 * fasNum D ≤ 11 * nonEdgeCount D := by
  have h := qFree3_fifteen_mul_weightedFAS_le_eleven_mul_nonEdgeWeight hQ
    (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  have hfas : weightedFAS D (fun _ => (1 : ℝ)) = (fasNum D : ℝ) := by
    unfold weightedFAS
    convert fasWeight_ones_eq_fasNum D using 2
    ext a b; ring
  rw [hfas, nonEdgeWeight_ones] at h
  exact_mod_cast h

/-! ### `QFree(4)` Direct `(3 - √5)/2` Pivot Bound -/

omit [Fintype V] [DecidableEq V] in
lemma qFree4_not_isDiagonal {D : Digraph V} (hQ4 : QFree D 4) (i j : V) : ¬ IsDiagonal D i j := by
  rintro ⟨⟨u, hiu, huj⟩, ⟨v, hjv, hvi⟩⟩
  exact hQ4 4 (by omega) le_rfl ⟨i, u, hiu, j, huj, v, hjv, i, hvi, rfl⟩

lemma qFree4_harmonicSquareSum_eq_zero {D : Digraph V} (hQ4 : QFree D 4) {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) : harmonicSquareSum D w = 0 := by
  unfold harmonicSquareSum
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hne
  · have hnd := qFree4_not_isDiagonal hQ4 i j
    have hmul0 : midMass D w i j * midMass D w j i = 0 := by
      by_cases h1 : (middleSet D i j).Nonempty
      · have h2 : ¬ (middleSet D j i).Nonempty := fun h2 =>
          hnd (isDiagonal_iff_middleSet_nonempty.2 ⟨h1, h2⟩)
        unfold midMass mass
        rw [Finset.not_nonempty_iff_eq_empty.1 h2]
        simp
      · unfold midMass mass
        rw [Finset.not_nonempty_iff_eq_empty.1 h1]
        simp
    rw [midMass_mul_eq_midRho_mul_avgMidMass_sq D hw i j] at hmul0
    have hra0 : midRho D w i j * avgMidMass D w i j = 0 := by
      rcases mul_eq_zero.1 hmul0 with hrho | ha2
      · rw [hrho, zero_mul]
      · rw [sq_eq_zero_iff.1 ha2, mul_zero]
    calc w i * w j * midRho D w i j * avgMidMass D w i j
        = w i * w j * (midRho D w i j * avgMidMass D w i j) := by ring
      _ = 0 := by rw [hra0, mul_zero]
  · rfl

/-- **`QFree(4)` Direct Weighted Feedback-Arc Bound (`2 β_w ≤ (3 - √5) γ_w`):**
For every finite oriented digraph without directed cycles of length at most `4` (`QFree D 4`) and
every nonnegative vertex weight `w : V → ℝ`,
`2 * weightedFAS D w ≤ (3 - Real.sqrt 5) * nonEdgeWeight D w`. -/
theorem qFree4_two_mul_weightedFAS_le_three_sub_sqrt5 {D : Digraph V} (hQ4 : QFree D 4)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    2 * weightedFAS D w ≤ (3 - Real.sqrt 5) * nonEdgeWeight D w := by
  set lam : ℝ := (3 + Real.sqrt 5) / 2
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt1 : 1 < Real.sqrt 5 := by
    have : Real.sqrt 1 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using this
  have hsqrt5_lt3 : Real.sqrt 5 < 3 := by
    have : Real.sqrt 5 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hlam_gt1 : 1 < lam := by dsimp only [lam]; linarith
  have hlam_pos : 0 < lam := by linarith
  have hlam_sq : (lam - 1) ^ 2 = lam := by
    dsimp only [lam]
    nlinarith [hsq5]
  have halpha_eq : (lam - 1) * (1 - 1 / lam) = 1 := by
    field_simp [hlam_pos.ne']
    linarith [hlam_sq]
  have hQ3 : QFree D 3 := fun m hm1 hm3 => hQ4 m hm1 (by omega)
  have hmain : lam * weightedFAS D w ≤ nonEdgeWeight D w := by
    refine weightedFAS_le_of_hereditary_pivotMargin (P := fun H => QFree H 4)
      (fun hH U => FeedbackArcDeficit.qFree_induce hH U) hlam_pos (fun H wH hQH3 hQH4 hwH hwH_pos => ?_) hQ3 hQ4 hw
    set α : ℝ := 1 - 1 / lam
    have hα_nn : 0 ≤ α := by
      dsimp only [α]
      have : 1 / lam ≤ 1 := (div_le_one hlam_pos).2 (le_of_lt hlam_gt1)
      linarith
    have hα_le1 : α ≤ 1 := by
      dsimp only [α]
      have : 0 ≤ 1 / lam := div_nonneg zero_le_one (le_of_lt hlam_pos)
      linarith
    let p : _ → _ → ℝ := fun v u => (1 + α * midBias H wH v u) / 2
    have hp0 : ∀ v u, 0 ≤ p v u := fun v u => by
      have hle := abs_le.1 (abs_midBias_le_one H hwH v u)
      dsimp only [p]; nlinarith
    have hp1 : ∀ v u, p v u ≤ 1 := fun v u => by
      have hle := abs_le.1 (abs_midBias_le_one H hwH v u)
      dsimp only [p]; nlinarith
    have hex_th : ∀ v, ∃ μ : RandPlacement (nonNbhd H v),
        (∀ u ∈ nonNbhd H v, μ.marginal u = p v u) ∧
        (∀ x ∈ nonNbhd H v, ∀ y ∈ nonNbhd H v, μ.rlProb x y = max 0 (p v x - p v y)) :=
      fun v => exists_commonThreshPlacement (nonNbhd H v) (p v) (fun u _ => hp0 v u) (fun u _ => hp1 v u)
    choose μ hμ_marg hμ_rl using hex_th
    have hmarg : ∀ v u, NonEdge H v u →
        (μ v).marginal u = (1 + (1 - 1 / lam) * midBias H wH v u) / 2 :=
      fun v u hne => hμ_marg v u (mem_nonNbhd.2 hne)
    have hsum_eq := sum_expectedMargin_eq hQH3 hwH hlam_pos.ne' μ hmarg
    have hS0 : harmonicSquareSum H wH = 0 := qFree4_harmonicSquareSum_eq_zero hQH4 hwH
    have hD0_nn : 0 ≤ endpointNonEdgeSum H wH := by
      unfold endpointNonEdgeSum
      exact Finset.sum_nonneg fun v _ => mul_nonneg (sq_nonneg _) (mass_nonneg hwH _)
    have h1arc_nn : 0 ≤ ∑ v, ∑ x, ∑ y,
        if H.adj x y ∧ NonEdge H v x ∧ NonEdge H v y then
          wH v * wH x * wH y *
            (1 + ((1 - 1 / lam) * midBias H wH v x - (1 - 1 / lam) * midBias H wH v y) / 2 -
              lam * (μ v).rlProb x y) else 0 := by
      refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
      split_ifs with h
      · rcases h with ⟨_, hne_vx, hne_vy⟩
        rw [hμ_rl v x (mem_nonNbhd.2 hne_vx) y (mem_nonNbhd.2 hne_vy)]
        set s : ℝ := α * midBias H wH v x
        set t : ℝ := α * midBias H wH v y
        have hs_b : -α ≤ s ∧ s ≤ α := by
          have := abs_le.1 (abs_midBias_le_one H hwH v x)
          dsimp only [s]; constructor <;> nlinarith
        have ht_b : -α ≤ t ∧ t ≤ α := by
          have := abs_le.1 (abs_midBias_le_one H hwH v y)
          dsimp only [t]; constructor <;> nlinarith
        have hdiff : p v x - p v y = (s - t) / 2 := by dsimp only [p, s, t]; ring
        rw [hdiff]
        have hcoef : 0 ≤ 1 + (s - t) / 2 - lam * max 0 ((s - t) / 2) := by
          rcases le_total s t with hle | hle
          · rw [max_eq_left (by linarith)]
            linarith [hs_b.1, ht_b.2, hα_le1]
          · rw [max_eq_right (by linarith)]
            have hst : (s - t) / 2 ≤ α := by linarith [hs_b.2, ht_b.1]
            nlinarith [halpha_eq, hlam_gt1]
        exact mul_nonneg (mul_nonneg (mul_nonneg (hwH v) (hwH x)) (hwH y)) hcoef
      · exact le_rfl
    have hind_nn : 0 ≤ ∑ v, ∑ x, ∑ y,
        if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
          wH v * wH x * wH y * (μ v).rlProb y x else 0 := by
      refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
      split_ifs
      · exact mul_nonneg (mul_nonneg (mul_nonneg (hwH v) (hwH x)) (hwH y)) ((μ v).rlProb_nonneg y x)
      · exact le_rfl
    have hsum_nn : 0 ≤ ∑ v, wH v * expectedMargin H wH lam v (μ v) := by
      rw [hsum_eq, hS0]; linarith
    exact exists_nonneg_pivotMargin_of_sum_expected hwH hwH_pos lam μ hsum_nn
  have hprod : (3 - Real.sqrt 5) * lam = 2 := by dsimp only [lam]; nlinarith [hsq5]
  have hmul := mul_le_mul_of_nonneg_left hmain (show 0 ≤ 3 - Real.sqrt 5 by linarith)
  rw [← mul_assoc, hprod] at hmul
  exact hmul

end PivotFeedbackBounds

/-! ## Section 5: Correlated Fair-Sign Pivot (`2 β_w ≤ γ_w`) & Order-15 Strict-Separation Witness -/

section CorrelatedFairSignPivot

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Separation probability of two vertices under a finite random placement. -/
noncomputable def sepProb {R : Finset V} (μ : RandPlacement R) (x y : V) : ℝ :=
  μ.rlProb x y + μ.rlProb y x

/-- Union of both middle sets across all diagonals `q` opposite to `(i, j)`. -/
noncomputable def diagOppUnion (D : Digraph V) (i j : V) : Finset V :=
  Finset.univ.filter fun r =>
    ∃ u v : V, OppDiag D (i, j) (u, v) ∧ (r ∈ middleSet D u v ∨ r ∈ middleSet D v u)

/-- Charged independent triple `(j, i, r)`: `i, r` form a parallel pair and both `(j, i)`, `(j, r)`
are diagonals. -/
def ChargedTriple (D : Digraph V) (j i r : V) : Prop :=
  IsParallelPair D i r ∧ IsDiagonal D j i ∧ IsDiagonal D j r

omit [Fintype V] [DecidableEq V] in
lemma chargedTriple_symm {D : Digraph V} {j i r : V} :
    ChargedTriple D j i r ↔ ChargedTriple D j r i := by
  unfold ChargedTriple
  rw [isParallelPair_symm]
  tauto

omit [Fintype V] [DecidableEq V] in
lemma parallelNoShortPath_not_isDiagonal {D : Digraph V} (hP : ParallelNoShortPath D) {u v : V}
    (hp : IsParallelPair D u v) : ¬ IsDiagonal D u v := by
  rintro ⟨⟨w, huw, hwv⟩, _⟩
  exact (hP u v hp).2.1 w ⟨huw, hwv⟩

lemma parallelNoShortPath_midBias_eq_zero {D : Digraph V} (hP : ParallelNoShortPath D)
    (w : V → ℝ) {u v : V} (hp : IsParallelPair D u v) : midBias D w u v = 0 := by
  have hemp1 : middleSet D u v = ∅ := by
    ext x; simp only [mem_middleSet, Finset.notMem_empty, iff_false]
    exact (hP u v hp).2.1 x
  have hemp2 : middleSet D v u = ∅ := by
    ext x; simp only [mem_middleSet, Finset.notMem_empty, iff_false]
    exact (hP u v hp).2.2 x
  unfold midBias midMass mass
  rw [hemp1, hemp2]
  simp

omit [Fintype V] [DecidableEq V] in
lemma chargedTriple_nonEdges {D : Digraph V} (hQ : QFree D 3) (hP : ParallelNoShortPath D)
    {j i r : V} (hc : ChargedTriple D j i r) :
    NonEdge D j i ∧ NonEdge D j r ∧ NonEdge D i r :=
  ⟨isDiagonal_implies_nonEdge hQ hc.2.1, isDiagonal_implies_nonEdge hQ hc.2.2, (hP i r hc.1).1⟩

/-- Every element `r ∈ diagOppUnion D i j` is either `i`, `j`, or forms a `ChargedTriple` with
`(i, j)` (with `r` parallel to one of `i, j` and diagonal to the other). -/
lemma mem_diagOppUnion_cases {D : Digraph V} {i j r : V} (hr : r ∈ diagOppUnion D i j) :
    r = i ∨ r = j ∨ ChargedTriple D j i r ∨ ChargedTriple D i j r := by
  rcases (Finset.mem_filter.1 hr).2 with ⟨u, v, hopp, hmid⟩
  have hduv : IsDiagonal D u v := (oppDiag_implies_isDiagonal hopp).2
  have hdij : IsDiagonal D i j := (oppDiag_implies_isDiagonal hopp).1
  by_cases hri : r = i
  · exact Or.inl hri
  · by_cases hrj : r = j
    · exact Or.inr (Or.inl hrj)
    · rcases hopp with ⟨hiu, huj, hjv, hvi⟩ | ⟨hiv, hvj, hju, hui⟩
      · rcases hmid with hruv | hrvu
        · rcases mem_middleSet.1 hruv with ⟨hur, hrv⟩
          refine Or.inr (Or.inr (Or.inr ⟨⟨Ne.symm hrj, u, v, hduv, huj, hjv, hur, hrv⟩,
            hdij, ⟨⟨u, hiu, hur⟩, ⟨v, hrv, hvi⟩⟩⟩))
        · rcases mem_middleSet.1 hrvu with ⟨hvr, hru⟩
          refine Or.inr (Or.inr (Or.inl ⟨⟨Ne.symm hri, v, u, isDiagonal_symm.1 hduv, hvi, hiu, hvr, hru⟩,
            isDiagonal_symm.1 hdij, ⟨⟨v, hjv, hvr⟩, ⟨u, hru, huj⟩⟩⟩))
      · rcases hmid with hruv | hrvu
        · rcases mem_middleSet.1 hruv with ⟨hur, hrv⟩
          refine Or.inr (Or.inr (Or.inl ⟨⟨Ne.symm hri, u, v, hduv, hui, hiv, hur, hrv⟩,
            isDiagonal_symm.1 hdij, ⟨⟨u, hju, hur⟩, ⟨v, hrv, hvj⟩⟩⟩))
        · rcases mem_middleSet.1 hrvu with ⟨hvr, hru⟩
          refine Or.inr (Or.inr (Or.inr ⟨⟨Ne.symm hrj, v, u, isDiagonal_symm.1 hduv, hvj, hju, hvr, hru⟩,
            hdij, ⟨⟨v, hiv, hvr⟩, ⟨u, hru, hui⟩⟩⟩))

/-- **Opposite-Diagonal-Union Specialization of `reciprocal_incidence_bound`:**
For every `QFree(3)` digraph and `w ≥ 0`, `harmonicSquareSum D w` is bounded by the `diagOppUnion`
endpoint sum plus the charged-triple sum. -/
theorem reciprocal_incidence_diagOppUnion {D : Digraph V} (hQ : QFree D 3) {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) :
    harmonicSquareSum D w ≤
      endpointNonEdgeSum D w +
      (1 / 2 : ℝ) * ∑ j : V, ∑ i : V, ∑ r : V,
        if ChargedTriple D j i r then
          w j * w i * w r * (midRho D w j i + midRho D w j r)
        else 0 := by
  have h1 : harmonicSquareSum D w ≤
      ∑ p : V × V, if IsDiagonal D p.1 p.2 then
        w p.1 * w p.2 * midRho D w p.1 p.2 * (mass w (diagOppUnion D p.1 p.2) / 2) else 0 := by
    refine reciprocal_incidence_bound hQ hw fun p q hpq => ?_
    have hdisj := (oppDiag_middleSet_subset_nonNbhd_union hQ hpq).1
    have hsub : middleSet D q.1 q.2 ∪ middleSet D q.2 q.1 ⊆ diagOppUnion D p.1 p.2 := by
      intro r hr
      refine Finset.mem_filter.2 ⟨Finset.mem_univ r, q.1, q.2, hpq, Finset.mem_union.1 hr⟩
    unfold avgMidMass midMass
    have hsum : mass w (middleSet D q.1 q.2) + mass w (middleSet D q.2 q.1) =
        mass w (middleSet D q.1 q.2 ∪ middleSet D q.2 q.1) := (Finset.sum_union hdisj).symm
    have hle : mass w (middleSet D q.1 q.2 ∪ middleSet D q.2 q.1) ≤
        mass w (diagOppUnion D p.1 p.2) := mass_mono hw hsub
    linarith
  have hunion : ∀ i j : V, mass w (diagOppUnion D i j) ≤
      w i + w j +
      (∑ r : V, if ChargedTriple D j i r then w r else 0) +
      (∑ r : V, if ChargedTriple D i j r then w r else 0) := by
    intro i j
    have hfilt : mass w (diagOppUnion D i j) =
        ∑ r : V, if r ∈ diagOppUnion D i j then w r else 0 := by
      unfold mass; rw [← Finset.sum_filter]; congr 1; ext r; simp
    have hwi : w i = ∑ r : V, if r = i then w r else 0 := by simp
    have hwj : w j = ∑ r : V, if r = j then w r else 0 := by simp
    rw [hfilt, hwi, hwj]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have hwr : 0 ≤ w r := hw r
    by_cases hmem : r ∈ diagOppUnion D i j
    · simp only [hmem, ↓reduceIte]
      rcases mem_diagOppUnion_cases hmem with rfl | rfl | hc1 | hc2
      · have : 0 ≤ (if r = j then w r else 0) + (if ChargedTriple D j r r then w r else 0) +
            (if ChargedTriple D r j r then w r else 0) := by
          repeat first | apply add_nonneg | (split_ifs; exact hwr; exact le_rfl)
        simp only [↓reduceIte]; linarith
      · have : 0 ≤ (if r = i then w r else 0) + (if ChargedTriple D r i r then w r else 0) +
            (if ChargedTriple D i r r then w r else 0) := by
          repeat first | apply add_nonneg | (split_ifs; exact hwr; exact le_rfl)
        simp only [↓reduceIte]; linarith
      · have : 0 ≤ (if r = i then w r else 0) + (if r = j then w r else 0) +
            (if ChargedTriple D i j r then w r else 0) := by
          repeat first | apply add_nonneg | (split_ifs; exact hwr; exact le_rfl)
        simp only [hc1, ↓reduceIte]; linarith
      · have : 0 ≤ (if r = i then w r else 0) + (if r = j then w r else 0) +
            (if ChargedTriple D j i r then w r else 0) := by
          repeat first | apply add_nonneg | (split_ifs; exact hwr; exact le_rfl)
        simp only [hc2, ↓reduceIte]; linarith
    · simp only [hmem, ↓reduceIte]
      repeat first | apply add_nonneg | (split_ifs; exact hwr; exact le_rfl)
  have h2 : (∑ p : V × V, if IsDiagonal D p.1 p.2 then
        w p.1 * w p.2 * midRho D w p.1 p.2 * (mass w (diagOppUnion D p.1 p.2) / 2) else 0) ≤
      (∑ i : V, ∑ j : V, if IsDiagonal D i j then
        w i * w j * midRho D w i j * ((w i + w j) / 2) else 0) +
      (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, ∑ r : V,
        if ChargedTriple D j i r then w i * w j * w r * midRho D w i j else 0) +
      (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, ∑ r : V,
        if ChargedTriple D i j r then w i * w j * w r * midRho D w i j else 0) := by
    rw [Fintype.sum_prod_type]
    have hrew1 : (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, ∑ r : V,
          if ChargedTriple D j i r then w i * w j * w r * midRho D w i j else 0) =
        ∑ i : V, ∑ j : V, if IsDiagonal D i j then
          w i * w j * midRho D w i j * ((∑ r : V, if ChargedTriple D j i r then w r else 0) / 2) else 0 := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hd : IsDiagonal D i j
      · rw [ite_eq_left hd, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      · rw [ite_eq_right hd]
        exact Finset.sum_eq_zero fun r _ => by
          have hnc : ¬ ChargedTriple D j i r := fun hc => hd (isDiagonal_symm.1 hc.2.1)
          rw [ite_eq_right hnc, mul_zero]
    have hrew2 : (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, ∑ r : V,
          if ChargedTriple D i j r then w i * w j * w r * midRho D w i j else 0) =
        ∑ i : V, ∑ j : V, if IsDiagonal D i j then
          w i * w j * midRho D w i j * ((∑ r : V, if ChargedTriple D i j r then w r else 0) / 2) else 0 := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hd : IsDiagonal D i j
      · rw [ite_eq_left hd, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      · rw [ite_eq_right hd]
        exact Finset.sum_eq_zero fun r _ => by
          have hnc : ¬ ChargedTriple D i j r := fun hc => hd hc.2.1
          rw [ite_eq_right hnc, mul_zero]
    rw [hrew1, hrew2]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hd : IsDiagonal D i j
    · simp only [hd, ↓reduceIte]
      have hfac : 0 ≤ w i * w j * midRho D w i j :=
        mul_nonneg (mul_nonneg (hw i) (hw j)) (midRho_nonneg D hw i j)
      have hle := hunion i j
      have heq :
          w i * w j * midRho D w i j * ((w i + w j) / 2) +
          w i * w j * midRho D w i j * ((∑ r : V, if ChargedTriple D j i r then w r else 0) / 2) +
          w i * w j * midRho D w i j * ((∑ r : V, if ChargedTriple D i j r then w r else 0) / 2) =
          w i * w j * midRho D w i j *
            ((w i + w j +
              (∑ r : V, if ChargedTriple D j i r then w r else 0) +
              (∑ r : V, if ChargedTriple D i j r then w r else 0)) / 2) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by linarith) hfac
    · simp [hd]
  have hD0_le : (∑ i : V, ∑ j : V, if IsDiagonal D i j then
        w i * w j * midRho D w i j * ((w i + w j) / 2) else 0) ≤ endpointNonEdgeSum D w := by
    have ha : (∑ i : V, ∑ j : V, if IsDiagonal D i j then
          w i * w j * midRho D w i j * ((w i + w j) / 2) else 0) ≤
        ∑ i : V, ∑ j : V, if NonEdge D i j then w i * w j * ((w i + w j) / 2) else 0 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hd : IsDiagonal D i j
      · simp only [hd, isDiagonal_implies_nonEdge hQ hd, ↓reduceIte]
        have hnn : 0 ≤ w i * w j * ((w i + w j) / 2) := by have := hw i; have := hw j; positivity
        nlinarith [midRho_le_one D w i j]
      · simp only [hd, ↓reduceIte]
        split_ifs
        · have := hw i; have := hw j; positivity
        · exact le_rfl
    have hb : (∑ i : V, ∑ j : V, if NonEdge D i j then w i * w j * ((w i + w j) / 2) else 0) =
        endpointNonEdgeSum D w := by
      have hsplit : ∀ i j : V, (if NonEdge D i j then w i * w j * ((w i + w j) / 2) else 0) =
          (1 / 2 : ℝ) * (if NonEdge D i j then (w i) ^ 2 * w j else 0) +
          (1 / 2 : ℝ) * (if NonEdge D i j then (w j) ^ 2 * w i else 0) := fun i j => by
        split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsym : (∑ i : V, ∑ j : V, if NonEdge D i j then (w j) ^ 2 * w i else 0) =
          ∑ i : V, ∑ j : V, if NonEdge D i j then (w i) ^ 2 * w j else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : NonEdge D i j
        · simp [h, nonEdge_symm.1 h]
        · simp [h, mt nonEdge_symm.2 h]
      have hD0 : (∑ i : V, ∑ j : V, if NonEdge D i j then (w i) ^ 2 * w j else 0) =
          endpointNonEdgeSum D w := by
        unfold endpointNonEdgeSum
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfilt : nonNbhd D i = Finset.univ.filter (NonEdge D i) := by ext j; simp
        unfold mass; rw [hfilt, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hsym, hD0]; ring
    linarith
  have hc1 : (∑ i : V, ∑ j : V, ∑ r : V,
        if ChargedTriple D j i r then w i * w j * w r * midRho D w i j else 0) =
      ∑ j : V, ∑ i : V, ∑ r : V,
        if ChargedTriple D j i r then w j * w i * w r * midRho D w j i else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · rw [midRho_symm D w i j]; ring
    · rfl
  have hc2 : (∑ i : V, ∑ j : V, ∑ r : V,
        if ChargedTriple D i j r then w i * w j * w r * midRho D w i j else 0) =
      ∑ j : V, ∑ i : V, ∑ r : V,
        if ChargedTriple D j i r then w j * w i * w r * midRho D w j r else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases h : ChargedTriple D j i r
    · simp only [chargedTriple_symm.1 h, h, ↓reduceIte]; ring
    · simp [mt chargedTriple_symm.2 h, h]
  have hcomb :
      (1 / 2 : ℝ) * (∑ j : V, ∑ i : V, ∑ r : V,
        if ChargedTriple D j i r then w j * w i * w r * midRho D w j i else 0) +
      (1 / 2 : ℝ) * (∑ j : V, ∑ i : V, ∑ r : V,
        if ChargedTriple D j i r then w j * w i * w r * midRho D w j r else 0) =
      (1 / 2 : ℝ) * ∑ j : V, ∑ i : V, ∑ r : V,
        if ChargedTriple D j i r then w j * w i * w r * (midRho D w j i + midRho D w j r) else 0 := by
    rw [← mul_add]
    congr 1
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
      split_ifs <;> ring
  rw [hc1, hc2] at h2
  linarith

/-! ### Correlated Fair-Sign Placement & Three-Point Separation Theorem -/

/-- Conditional right-placement probability given fair sign `Z = +1`. -/
noncomputable def corrProbPos (D : Digraph V) (w : V → ℝ) (v u : V) : ℝ :=
  if IsParallelPair D v u then 0
  else if IsDiagonal D v u then 1 + min 0 (midBias D w v u / 2)
  else (1 + midBias D w v u / 2) / 2

/-- Conditional right-placement probability given fair sign `Z = -1`. -/
noncomputable def corrProbNeg (D : Digraph V) (w : V → ℝ) (v u : V) : ℝ :=
  if IsParallelPair D v u then 1
  else if IsDiagonal D v u then max 0 (midBias D w v u / 2)
  else (1 + midBias D w v u / 2) / 2

lemma corrProbPos_mem_unit {D : Digraph V} {w : V → ℝ} (hw : ∀ x : V, 0 ≤ w x) (v u : V) :
    0 ≤ corrProbPos D w v u ∧ corrProbPos D w v u ≤ 1 := by
  have hb := abs_le.1 (abs_midBias_le_one D hw v u)
  unfold corrProbPos
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · constructor
    · have : -(1 / 2 : ℝ) ≤ min 0 (midBias D w v u / 2) := le_min (by norm_num) (by linarith)
      linarith
    · linarith [min_le_left (0 : ℝ) (midBias D w v u / 2)]
  · constructor <;> linarith

lemma corrProbNeg_mem_unit {D : Digraph V} {w : V → ℝ} (hw : ∀ x : V, 0 ≤ w x) (v u : V) :
    0 ≤ corrProbNeg D w v u ∧ corrProbNeg D w v u ≤ 1 := by
  have hb := abs_le.1 (abs_midBias_le_one D hw v u)
  unfold corrProbNeg
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · constructor
    · exact le_max_left 0 _
    · exact max_le zero_le_one (by linarith)
  · constructor <;> linarith

/-- **Correlated Fair-Sign Random Placement** at pivot `v`: equal-weight mixture of two
independent-coin placements conditioned on the shared fair sign `Z ∈ {+1, -1}`. -/
noncomputable def corrPlacement (D : Digraph V) {w : V → ℝ} (hw : ∀ x : V, 0 ≤ w x) (v : V) :
    RandPlacement (nonNbhd D v) :=
  mixPlacement (η := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (indepPlacement (nonNbhd D v) (corrProbPos D w v)
      (fun u _ => (corrProbPos_mem_unit hw v u).1) (fun u _ => (corrProbPos_mem_unit hw v u).2))
    (indepPlacement (nonNbhd D v) (corrProbNeg D w v)
      (fun u _ => (corrProbNeg_mem_unit hw v u).1) (fun u _ => (corrProbNeg_mem_unit hw v u).2))

lemma corrPlacement_marginal {D : Digraph V} (hP : ParallelNoShortPath D) {w : V → ℝ}
    (hw : ∀ x : V, 0 ≤ w x) (v u : V) (hne : NonEdge D v u) :
    (corrPlacement D hw v).marginal u = (1 + (1 - 1 / (2 : ℝ)) * midBias D w v u) / 2 := by
  have hu : u ∈ nonNbhd D v := mem_nonNbhd.2 hne
  unfold corrPlacement
  rw [mixPlacement_marginal, indepPlacement_marginal _ _ _ _ hu, indepPlacement_marginal _ _ _ _ hu]
  unfold corrProbPos corrProbNeg
  by_cases hp : IsParallelPair D v u
  · simp only [hp, ↓reduceIte, parallelNoShortPath_midBias_eq_zero hP w hp]; ring
  · by_cases hd : IsDiagonal D v u
    · simp only [hp, hd, ↓reduceIte]
      have hmm : min 0 (midBias D w v u / 2) + max 0 (midBias D w v u / 2) = midBias D w v u / 2 := by
        rcases le_total 0 (midBias D w v u / 2) with h | h
        · rw [min_eq_left h, max_eq_right h]; ring
        · rw [min_eq_right h, max_eq_left h]; ring
      linarith
    · simp only [hp, hd, ↓reduceIte]; ring

lemma corrPlacement_sepProb {D : Digraph V} {w : V → ℝ} (hw : ∀ x : V, 0 ≤ w x) (v x y : V)
    (hx : x ∈ nonNbhd D v) (hy : y ∈ nonNbhd D v) (hxy : x ≠ y) :
    sepProb (corrPlacement D hw v) x y =
      (1 / 2 : ℝ) * (corrProbPos D w v x * (1 - corrProbPos D w v y) +
                     corrProbPos D w v y * (1 - corrProbPos D w v x)) +
      (1 / 2 : ℝ) * (corrProbNeg D w v x * (1 - corrProbNeg D w v y) +
                     corrProbNeg D w v y * (1 - corrProbNeg D w v x)) := by
  unfold sepProb corrPlacement
  rw [mixPlacement_rlProb, mixPlacement_rlProb,
    indepPlacement_rlProb _ _ _ _ hx hy hxy, indepPlacement_rlProb _ _ _ _ hy hx hxy.symm,
    indepPlacement_rlProb _ _ _ _ hx hy hxy, indepPlacement_rlProb _ _ _ _ hy hx hxy.symm]
  ring

/-- **Fair-Sign Three-Point Separation Theorem:**
On every charged independent triple `(j, i, r)` (where `i, r` are parallel and `(j, i)`, `(j, r)`
are diagonals), the three correlated-pivot separation probabilities equal `1 - |s|/2`, `1 - |t|/2`,
and `(|s| + |t|)/2 - max (s * t) 0` (with `s = b_{ji}, t = b_{jr}`), whose sum is
`2 - max (s * t) 0 ≥ ρ_{ji} + ρ_{jr}`. -/
theorem fairSign_three_separations {D : Digraph V} (hQ : QFree D 3) (hP : ParallelNoShortPath D)
    {w : V → ℝ} (hw : ∀ x : V, 0 ≤ w x) {j i r : V} (hc : ChargedTriple D j i r) :
    sepProb (corrPlacement D hw i) j r = 1 - |midBias D w j i / 2| / 2 ∧
    sepProb (corrPlacement D hw r) j i = 1 - |midBias D w j r / 2| / 2 ∧
    sepProb (corrPlacement D hw j) i r =
      (|midBias D w j i / 2| + |midBias D w j r / 2|) / 2 -
        max ((midBias D w j i / 2) * (midBias D w j r / 2)) 0 ∧
    midRho D w j i + midRho D w j r ≤
      sepProb (corrPlacement D hw j) i r +
      sepProb (corrPlacement D hw i) j r +
      sepProb (corrPlacement D hw r) j i := by
  obtain ⟨hne_ji, hne_jr, hne_ir⟩ := chargedTriple_nonEdges hQ hP hc
  set s : ℝ := midBias D w j i / 2
  set t : ℝ := midBias D w j r / 2
  have hnp_ji : ¬ IsParallelPair D j i := fun h => parallelNoShortPath_not_isDiagonal hP h hc.2.1
  have hnp_ij : ¬ IsParallelPair D i j := fun h => hnp_ji (isParallelPair_symm.1 h)
  have hnp_jr : ¬ IsParallelPair D j r := fun h => parallelNoShortPath_not_isDiagonal hP h hc.2.2
  have hnp_rj : ¬ IsParallelPair D r j := fun h => hnp_jr (isParallelPair_symm.1 h)
  -- Pivot `i`, pair `(j, r)`:
  have hsep_i : sepProb (corrPlacement D hw i) j r = 1 - |s| / 2 := by
    rw [corrPlacement_sepProb hw i j r (mem_nonNbhd.2 (nonEdge_symm.1 hne_ji))
      (mem_nonNbhd.2 hne_ir) hne_jr.1]
    have hp1 : corrProbPos D w i r = 0 := by unfold corrProbPos; simp [hc.1]
    have hn1 : corrProbNeg D w i r = 1 := by unfold corrProbNeg; simp [hc.1]
    have hp2 : corrProbPos D w i j = 1 + min 0 (-s) := by
      unfold corrProbPos
      rw [ite_eq_right hnp_ij, ite_eq_left (isDiagonal_symm.1 hc.2.1), midBias_antisymm D w j i]
      congr 2; dsimp only [s]; ring
    have hn2 : corrProbNeg D w i j = max 0 (-s) := by
      unfold corrProbNeg
      rw [ite_eq_right hnp_ij, ite_eq_left (isDiagonal_symm.1 hc.2.1), midBias_antisymm D w j i]
      congr 1; dsimp only [s]; ring
    rw [hp1, hn1, hp2, hn2]
    rcases le_total s 0 with hle | hle
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos hle]; ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg hle]; ring
  -- Pivot `r`, pair `(j, i)`:
  have hsep_r : sepProb (corrPlacement D hw r) j i = 1 - |t| / 2 := by
    rw [corrPlacement_sepProb hw r j i (mem_nonNbhd.2 (nonEdge_symm.1 hne_jr))
      (mem_nonNbhd.2 (nonEdge_symm.1 hne_ir)) hne_ji.1]
    have hp1 : corrProbPos D w r i = 0 := by unfold corrProbPos; simp [isParallelPair_symm.1 hc.1]
    have hn1 : corrProbNeg D w r i = 1 := by unfold corrProbNeg; simp [isParallelPair_symm.1 hc.1]
    have hp2 : corrProbPos D w r j = 1 + min 0 (-t) := by
      unfold corrProbPos
      rw [ite_eq_right hnp_rj, ite_eq_left (isDiagonal_symm.1 hc.2.2), midBias_antisymm D w j r]
      congr 2; dsimp only [t]; ring
    have hn2 : corrProbNeg D w r j = max 0 (-t) := by
      unfold corrProbNeg
      rw [ite_eq_right hnp_rj, ite_eq_left (isDiagonal_symm.1 hc.2.2), midBias_antisymm D w j r]
      congr 1; dsimp only [t]; ring
    rw [hp1, hn1, hp2, hn2]
    rcases le_total t 0 with hle | hle
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos hle]; ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg hle]; ring
  -- Pivot `j`, pair `(i, r)`:
  have hsep_j : sepProb (corrPlacement D hw j) i r = (|s| + |t|) / 2 - max (s * t) 0 := by
    rw [corrPlacement_sepProb hw j i r (mem_nonNbhd.2 hne_ji) (mem_nonNbhd.2 hne_jr) hne_ir.1]
    have hpi : corrProbPos D w j i = 1 + min 0 s := by
      unfold corrProbPos; simp [hnp_ji, hc.2.1, s]
    have hni : corrProbNeg D w j i = max 0 s := by
      unfold corrProbNeg; simp [hnp_ji, hc.2.1, s]
    have hpr : corrProbPos D w j r = 1 + min 0 t := by
      unfold corrProbPos; simp [hnp_jr, hc.2.2, t]
    have hnr : corrProbNeg D w j r = max 0 t := by
      unfold corrProbNeg; simp [hnp_jr, hc.2.2, t]
    rw [hpi, hni, hpr, hnr]
    rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
    · rw [min_eq_left hs, max_eq_right hs, min_eq_left ht, max_eq_right ht,
        abs_of_nonneg hs, abs_of_nonneg ht, max_eq_left (mul_nonneg hs ht)]
      ring
    · rw [min_eq_left hs, max_eq_right hs, min_eq_right ht, max_eq_left ht,
        abs_of_nonneg hs, abs_of_nonpos ht, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs ht)]
      ring
    · rw [min_eq_right hs, max_eq_left hs, min_eq_left ht, max_eq_right ht,
        abs_of_nonpos hs, abs_of_nonneg ht, max_eq_right (mul_nonpos_of_nonpos_of_nonneg hs ht)]
      ring
    · rw [min_eq_right hs, max_eq_left hs, min_eq_right ht, max_eq_left ht,
        abs_of_nonpos hs, abs_of_nonpos ht, max_eq_left (mul_nonneg_of_nonpos_of_nonpos hs ht)]
      ring
  refine ⟨hsep_i, hsep_r, hsep_j, ?_⟩
  rw [hsep_j, hsep_i, hsep_r]
  have hrho_i : midRho D w j i = 1 - 4 * s ^ 2 := by unfold midRho; dsimp only [s]; ring
  have hrho_r : midRho D w j r = 1 - 4 * t ^ 2 := by unfold midRho; dsimp only [t]; ring
  rw [hrho_i, hrho_r]
  have hmax_le : max (s * t) 0 ≤ 4 * s ^ 2 + 4 * t ^ 2 :=
    max_le (by nlinarith [sq_nonneg (s - t), sq_nonneg s, sq_nonneg t]) (by positivity)
  linarith

/-- **Correlated Fair-Sign Sharp Half-Bound (`2 β_w ≤ γ_w` Beyond Unique-Square):**
For every finite `QFree(3)` oriented digraph in which parallel pairs have no directed path of
length 1 or 2 in either direction (`ParallelNoShortPath D`, allowing unbounded parallel
multiplicity and unbounded squares per diagonal), and every nonnegative vertex weight `w : V → ℝ`,
`2 * weightedFAS D w ≤ nonEdgeWeight D w`. -/
theorem parallelNoShortPath_two_mul_weightedFAS_le_nonEdgeWeight {D : Digraph V} (hQ : QFree D 3)
    (hP : ParallelNoShortPath D) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    2 * weightedFAS D w ≤ nonEdgeWeight D w := by
  refine weightedFAS_le_of_hereditary_pivotMargin (P := ParallelNoShortPath)
    (fun hH U => parallelNoShortPath_induce hH U) (lam := (2 : ℝ)) (by norm_num)
    (fun H wH hQH hPH hwH hwH_pos => ?_) hQ hP hw
  let μ := fun v => corrPlacement H hwH v
  have hmarg : ∀ v u, NonEdge H v u →
      (μ v).marginal u = (1 + (1 - 1 / (2 : ℝ)) * midBias H wH v u) / 2 :=
    fun v u hne => corrPlacement_marginal hPH hwH v u hne
  have hsum_eq := sum_expectedMargin_eq hQH hwH (lam := (2 : ℝ)) (by norm_num) μ hmarg
  -- 1-arc triple sum is unconditionally nonnegative at `lam = 2` for any placement with exact marginals!
  have h1arc_nn : 0 ≤ ∑ v, ∑ x, ∑ y,
      if H.adj x y ∧ NonEdge H v x ∧ NonEdge H v y then
        wH v * wH x * wH y *
          (1 + ((1 - 1 / (2 : ℝ)) * midBias H wH v x - (1 - 1 / (2 : ℝ)) * midBias H wH v y) / 2 -
            2 * (μ v).rlProb x y) else 0 := by
    refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    split_ifs with h
    · rcases h with ⟨_, hne_vx, hne_vy⟩
      have hmx := hmarg v x hne_vx
      have hmy := hmarg v y hne_vy
      have hsub := (μ v).rlProb_sub_swap x y
      have hle1 := (μ v).rlProb_add_swap_le_one x y
      have hcoef : 0 ≤ 1 + ((1 - 1 / (2 : ℝ)) * midBias H wH v x -
          (1 - 1 / (2 : ℝ)) * midBias H wH v y) / 2 - 2 * (μ v).rlProb x y := by
        linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (hwH v) (hwH x)) (hwH y)) hcoef
    · exact le_rfl
  -- Independent triple sum dominates `(1/2) * ∑ ChargedTriple (sep_j + sep_i + sep_r)`.
  have hind_ge :
      (1 / 2 : ℝ) * (∑ j, ∑ i, ∑ r,
        if ChargedTriple H j i r then
          wH j * wH i * wH r * (midRho H wH j i + midRho H wH j r) else 0) ≤
      ∑ v, ∑ x, ∑ y,
        if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
          wH v * wH x * wH y * (μ v).rlProb y x else 0 := by
    -- Split the independent triple sum into 3 mutually disjoint `ChargedTriple` roles.
    have hdisj_pt : ∀ v x y,
        (if ChargedTriple H v x y then wH v * wH x * wH y * (μ v).rlProb y x else 0) +
        (if ChargedTriple H x v y then wH v * wH x * wH y * (μ v).rlProb y x else 0) +
        (if ChargedTriple H y v x then wH v * wH x * wH y * (μ v).rlProb y x else 0) ≤
        (if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
          wH v * wH x * wH y * (μ v).rlProb y x else 0) := by
      intro v x y
      have hnn : 0 ≤ wH v * wH x * wH y * (μ v).rlProb y x :=
        mul_nonneg (mul_nonneg (mul_nonneg (hwH v) (hwH x)) (hwH y)) ((μ v).rlProb_nonneg y x)
      by_cases h1 : ChargedTriple H v x y
      · have hne := chargedTriple_nonEdges hQH hPH h1
        have hnot2 : ¬ ChargedTriple H x v y := fun h2 =>
          parallelNoShortPath_not_isDiagonal hPH h2.1 h1.2.2
        have hnot3 : ¬ ChargedTriple H y v x := fun h3 =>
          parallelNoShortPath_not_isDiagonal hPH h3.1 h1.2.1
        simp [h1, hnot2, hnot3, hne]
      · by_cases h2 : ChargedTriple H x v y
        · obtain ⟨hne_xv, hne_xy, hne_vy⟩ := chargedTriple_nonEdges hQH hPH h2
          have hnot3 : ¬ ChargedTriple H y v x := fun h3 =>
            parallelNoShortPath_not_isDiagonal hPH h3.1 (isDiagonal_symm.1 h2.2.1)
          simp [h1, h2, hnot3, nonEdge_symm.1 hne_xv, hne_vy, hne_xy]
        · by_cases h3 : ChargedTriple H y v x
          · obtain ⟨hne_yv, hne_yx, hne_vx⟩ := chargedTriple_nonEdges hQH hPH h3
            simp [h1, h2, h3, hne_vx, nonEdge_symm.1 hne_yv, nonEdge_symm.1 hne_yx]
          · simp only [h1, h2, h3, ↓reduceIte, add_zero]
            split_ifs
            · exact hnn
            · exact le_rfl
    have hsplit_le :
        (∑ v, ∑ x, ∑ y, if ChargedTriple H v x y then wH v * wH x * wH y * (μ v).rlProb y x else 0) +
        (∑ v, ∑ x, ∑ y, if ChargedTriple H x v y then wH v * wH x * wH y * (μ v).rlProb y x else 0) +
        (∑ v, ∑ x, ∑ y, if ChargedTriple H y v x then wH v * wH x * wH y * (μ v).rlProb y x else 0) ≤
        ∑ v, ∑ x, ∑ y,
          if NonEdge H v x ∧ NonEdge H v y ∧ NonEdge H x y then
            wH v * wH x * wH y * (μ v).rlProb y x else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        hdisj_pt v x y
    -- Reindex the 3 pieces to `(j, i, r)` with `ChargedTriple H j i r`.
    have hp1 : (∑ v, ∑ x, ∑ y, if ChargedTriple H v x y then wH v * wH x * wH y * (μ v).rlProb y x else 0) =
        (1 / 2 : ℝ) * ∑ j, ∑ i, ∑ r,
          if ChargedTriple H j i r then wH j * wH i * wH r * sepProb (μ j) i r else 0 := by
      have hsw : (∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then wH j * wH i * wH r * (μ j).rlProb i r else 0) =
          ∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then wH j * wH i * wH r * (μ j).rlProb r i else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
        by_cases h : ChargedTriple H j i r
        · simp only [chargedTriple_symm.1 h, h, ↓reduceIte]; ring
        · simp [mt chargedTriple_symm.2 h, h]
      have hadd : (∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then wH j * wH i * wH r * sepProb (μ j) i r else 0) =
          (∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then wH j * wH i * wH r * (μ j).rlProb i r else 0) +
          (∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then wH j * wH i * wH r * (μ j).rlProb r i else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
          unfold sepProb; split_ifs <;> ring
      linarith
    have hp2 : (∑ v, ∑ x, ∑ y, if ChargedTriple H x v y then wH v * wH x * wH y * (μ v).rlProb y x else 0) =
        ∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then wH j * wH i * wH r * (μ i).rlProb r j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
        split_ifs <;> ring
    have hp3 : (∑ v, ∑ x, ∑ y, if ChargedTriple H y v x then wH v * wH x * wH y * (μ v).rlProb y x else 0) =
        ∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then wH j * wH i * wH r * (μ i).rlProb j r else 0 := by
      have hsw1 : (∑ v, ∑ x, ∑ y, if ChargedTriple H y v x then wH v * wH x * wH y * (μ v).rlProb y x else 0) =
          ∑ v, ∑ y, ∑ x, if ChargedTriple H y v x then wH v * wH x * wH y * (μ v).rlProb y x else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hsw1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
        split_ifs <;> ring
    have hp23 : (∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then wH j * wH i * wH r * (μ i).rlProb r j else 0) +
        (∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then wH j * wH i * wH r * (μ i).rlProb j r else 0) =
        (1 / 2 : ℝ) * ∑ j, ∑ i, ∑ r,
          if ChargedTriple H j i r then wH j * wH i * wH r * (sepProb (μ i) j r + sepProb (μ r) j i) else 0 := by
      have hcomb_i : (∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then wH j * wH i * wH r * (μ i).rlProb r j else 0) +
          (∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then wH j * wH i * wH r * (μ i).rlProb j r else 0) =
          ∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then wH j * wH i * wH r * sepProb (μ i) j r else 0 := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
          unfold sepProb; split_ifs <;> ring
      have hsw_ir : (∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then wH j * wH i * wH r * sepProb (μ r) j i else 0) =
          ∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then wH j * wH i * wH r * sepProb (μ i) j r else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
        by_cases h : ChargedTriple H j i r
        · simp only [chargedTriple_symm.1 h, h, ↓reduceIte]; ring
        · simp [mt chargedTriple_symm.2 h, h]
      have hadd_ir : (∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then
            wH j * wH i * wH r * (sepProb (μ i) j r + sepProb (μ r) j i) else 0) =
          (∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then wH j * wH i * wH r * sepProb (μ i) j r else 0) +
          (∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then wH j * wH i * wH r * sepProb (μ r) j i else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
          split_ifs <;> ring
      linarith
    have hpt_sep :
        (∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then
          wH j * wH i * wH r * (midRho H wH j i + midRho H wH j r) else 0) ≤
        ∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then
          wH j * wH i * wH r * (sepProb (μ j) i r + sepProb (μ i) j r + sepProb (μ r) j i) else 0 := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => ?_
      split_ifs with hc
      · have hle := (fairSign_three_separations hQH hPH hwH hc).2.2.2
        exact mul_le_mul_of_nonneg_left hle (mul_nonneg (mul_nonneg (hwH j) (hwH i)) (hwH r))
      · exact le_rfl
    have htot_eq :
        (1 / 2 : ℝ) * (∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then
          wH j * wH i * wH r * sepProb (μ j) i r else 0) +
        (1 / 2 : ℝ) * (∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then
          wH j * wH i * wH r * (sepProb (μ i) j r + sepProb (μ r) j i) else 0) =
        (1 / 2 : ℝ) * ∑ j, ∑ i, ∑ r, if ChargedTriple H j i r then
          wH j * wH i * wH r * (sepProb (μ j) i r + sepProb (μ i) j r + sepProb (μ r) j i) else 0 := by
      rw [← mul_add]; congr 1
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
        split_ifs <;> ring
    linarith [hsplit_le, hp1, hp2, hp3, hp23, htot_eq, hpt_sep]
  have hS_le := reciprocal_incidence_diagOppUnion hQH hwH
  have hsum_nn : 0 ≤ ∑ v, wH v * expectedMargin H wH (2 : ℝ) v (μ v) := by
    rw [hsum_eq]; linarith
  exact exists_nonneg_pivotMargin_of_sum_expected hwH hwH_pos (2 : ℝ) μ hsum_nn

/-- Unweighted specialization of the correlated fair-sign `2 β ≤ γ` theorem. -/
theorem parallelNoShortPath_two_mul_fasNum_le_nonEdgeCount {D : Digraph V} (hQ : QFree D 3)
    (hP : ParallelNoShortPath D) : 2 * fasNum D ≤ nonEdgeCount D := by
  have h := parallelNoShortPath_two_mul_weightedFAS_le_nonEdgeWeight hQ hP
    (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  have hfas : weightedFAS D (fun _ => (1 : ℝ)) = (fasNum D : ℝ) := by
    unfold weightedFAS
    convert fasWeight_ones_eq_fasNum D using 2
    ext a b; ring
  rw [hfas, nonEdgeWeight_ones] at h
  exact_mod_cast h

/-- Immediate specialization to `UniqueSquare` digraphs: `2 * weightedFAS D w ≤ nonEdgeWeight D w`. -/
theorem uniqueSquare_two_mul_weightedFAS_le_nonEdgeWeight {D : Digraph V} (hQ : QFree D 3)
    (hUS : UniqueSquare D) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    2 * weightedFAS D w ≤ nonEdgeWeight D w :=
  parallelNoShortPath_two_mul_weightedFAS_le_nonEdgeWeight hQ
    (uniqueSquare_implies_parallelNoShortPath hQ hUS) hw

/-! ### Explicit Order-15 Strict-Separation Circulant Witness (`jumps {1, 2, 9} mod 15`) -/

/-- Explicit order-15 circulant digraph with jumps `{1, 2, 9} mod 15`: strictly separates
`ParallelNoShortPath` from `UniqueSquare` (triangle-free, every parallel pair has no directed path
of length 1 or 2, yet every diagonal `(i, i + 11)` lies in multiple directed squares). -/
def circulant15 : Digraph (Fin 15) where
  adj i j := (j - i).val = 1 ∨ (j - i).val = 2 ∨ (j - i).val = 9
  loopless i h := by simp at h

private lemma circulant15_step_val {i j : Fin 15} (h : circulant15.adj i j) :
    (j - i).val = 1 ∨ (j - i).val = 2 ∨ (j - i).val = 9 := h

private lemma circulant15_four_cycle_steps {a b c d : ℕ}
    (ha : a = 1 ∨ a = 2 ∨ a = 9) (hb : b = 1 ∨ b = 2 ∨ b = 9)
    (hc : c = 1 ∨ c = 2 ∨ c = 9) (hd : d = 1 ∨ d = 2 ∨ d = 9)
    (hsum : (a + b + c + d) % 15 = 0) :
    (a = 9 ∧ b = 2 ∧ c = 2 ∧ d = 2) ∨
    (a = 2 ∧ b = 9 ∧ c = 2 ∧ d = 2) ∨
    (a = 2 ∧ b = 2 ∧ c = 9 ∧ d = 2) ∨
    (a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 9) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    simp at hsum ⊢

private lemma fin15_sub_add_cancel (a b : Fin 15) : (b - a) + a = b :=
  sub_add_cancel b a

private lemma fin15_sub_add_sub (a b c : Fin 15) : (b - a) + (c - b) = c - a := by
  rw [add_comm]
  exact sub_add_sub_cancel c b a

private lemma fin15_sub_self_zero (a : Fin 15) : a - a = 0 :=
  sub_self a

/-- `circulant15` is oriented and triangle-free (`QFree circulant15 3`). -/
theorem circulant15_qFree3 : QFree circulant15 3 := by
  intro m hm1 hm3 ⟨v, hreach⟩
  match m with
  | 0 => omega
  | 1 =>
    rcases hreach with ⟨u, hvu, rfl⟩
    exact circulant15.loopless u hvu
  | 2 =>
    rcases hreach with ⟨u, h1, w, h2, rfl⟩
    have h0 : (u - w) + (w - u) = (0 : Fin 15) := by
      rw [fin15_sub_add_sub, fin15_sub_self_zero]
    have hsum : ((u - w).val + (w - u).val) % 15 = 0 := by
      have hv := congrArg Fin.val h0
      rw [Fin.val_add, Fin.val_zero] at hv
      exact hv
    rcases circulant15_step_val h1 with ha | ha | ha <;>
      rcases circulant15_step_val h2 with hb | hb | hb <;>
      simp [ha, hb] at hsum
  | 3 =>
    rcases hreach with ⟨u, h1, w, h2, z, h3, rfl⟩
    have h0 : (u - z) + (w - u) + (z - w) = (0 : Fin 15) := by
      rw [fin15_sub_add_sub, fin15_sub_add_sub, fin15_sub_self_zero]
    have hsum : ((u - z).val + (w - u).val + (z - w).val) % 15 = 0 := by
      have hv := congrArg Fin.val h0
      rw [Fin.val_add, Fin.val_add, Nat.mod_add_mod, Fin.val_zero] at hv
      exact hv
    rcases circulant15_step_val h1 with ha | ha | ha <;>
      rcases circulant15_step_val h2 with hb | hb | hb <;>
      rcases circulant15_step_val h3 with hc | hc | hc <;>
      simp [ha, hb, hc] at hsum
  | _ + 4 => omega

/-- Every parallel pair in `circulant15` differs by `±7 mod 15` and therefore has no directed path
of length 1 or 2 in either direction. -/
theorem circulant15_parallelNoShortPath : ParallelNoShortPath circulant15 := by
  intro u v ⟨hne, i, j, ⟨_, ⟨w, hjw, hwi⟩⟩, hiu, huj, hiv, hvj⟩
  have hdiff_ne : (u - i).val ≠ (v - i).val := by
    intro h
    have heq : u - i = v - i := Fin.ext h
    have := congrArg (· + i) heq
    rw [fin15_sub_add_cancel, fin15_sub_add_cancel] at this
    exact hne this
  have hsum1 : ((u - i).val + (j - u).val + (w - j).val + (i - w).val) % 15 = 0 := by
    have h0 : (u - i) + (j - u) + (w - j) + (i - w) = (0 : Fin 15) := by
      rw [fin15_sub_add_sub, fin15_sub_add_sub, fin15_sub_add_sub, fin15_sub_self_zero]
    have hv := congrArg Fin.val h0
    rw [Fin.val_add, Fin.val_add, Fin.val_add, Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod,
      ← Nat.add_assoc, Fin.val_zero] at hv
    exact hv
  have hsum2 : ((v - i).val + (j - v).val + (w - j).val + (i - w).val) % 15 = 0 := by
    have h0 : (v - i) + (j - v) + (w - j) + (i - w) = (0 : Fin 15) := by
      rw [fin15_sub_add_sub, fin15_sub_add_sub, fin15_sub_add_sub, fin15_sub_self_zero]
    have hv := congrArg Fin.val h0
    rw [Fin.val_add, Fin.val_add, Fin.val_add, Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod,
      ← Nat.add_assoc, Fin.val_zero] at hv
    exact hv
  have hc1 := circulant15_four_cycle_steps (circulant15_step_val hiu) (circulant15_step_val huj)
    (circulant15_step_val hjw) (circulant15_step_val hwi) hsum1
  have hc2 := circulant15_four_cycle_steps (circulant15_step_val hiv) (circulant15_step_val hvj)
    (circulant15_step_val hjw) (circulant15_step_val hwi) hsum2
  have hvu_add : ((u - i).val + (v - u).val) % 15 = (v - i).val := by
    have hv := congrArg Fin.val (fin15_sub_add_sub i u v)
    rw [Fin.val_add] at hv
    exact hv
  have hpair : ((u - i).val = 9 ∧ (v - i).val = 2) ∨ ((u - i).val = 2 ∧ (v - i).val = 9) := by
    rcases hc1 with ⟨a1, _, a3, a4⟩ | ⟨a1, _, a3, a4⟩ | ⟨a1, _, a3, a4⟩ | ⟨a1, _, a3, a4⟩ <;>
      rcases hc2 with ⟨b1, _, b3, b4⟩ | ⟨b1, _, b3, b4⟩ | ⟨b1, _, b3, b4⟩ | ⟨b1, _, b3, b4⟩ <;>
      omega
  have hvu_val : (v - u).val = 7 ∨ (v - u).val = 8 := by
    have hlt := (v - u).isLt
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hvu_add <;> omega
  have huv_val : (u - v).val = 7 ∨ (u - v).val = 8 := by
    have h0 : (v - u) + (u - v) = (0 : Fin 15) := by
      rw [fin15_sub_add_sub, fin15_sub_self_zero]
    have hsum : ((v - u).val + (u - v).val) % 15 = 0 := by
      have hv := congrArg Fin.val h0
      rw [Fin.val_add, Fin.val_zero] at hv
      exact hv
    have hlt := (u - v).isLt
    rcases hvu_val with h | h <;> rw [h] at hsum <;> omega
  refine ⟨⟨hne, ?_, ?_⟩, ?_, ?_⟩
  · intro huv
    rcases circulant15_step_val huv with ha | ha | ha <;> rcases hvu_val with h | h <;> omega
  · intro hvu
    rcases circulant15_step_val hvu with ha | ha | ha <;> rcases huv_val with h | h <;> omega
  · intro z ⟨huz, hzv⟩
    have hmod : ((z - u).val + (v - z).val) % 15 = (v - u).val := by
      have hv := congrArg Fin.val (fin15_sub_add_sub u z v)
      rw [Fin.val_add] at hv
      exact hv
    rcases circulant15_step_val huz with ha | ha | ha <;>
      rcases circulant15_step_val hzv with hb | hb | hb <;>
      rcases hvu_val with hc | hc <;> simp [ha, hb, hc] at hmod
  · intro z ⟨hvz, hzu⟩
    have hmod : ((z - v).val + (u - z).val) % 15 = (u - v).val := by
      have hv := congrArg Fin.val (fin15_sub_add_sub v z u)
      rw [Fin.val_add] at hv
      exact hv
    rcases circulant15_step_val hvz with ha | ha | ha <;>
      rcases circulant15_step_val hzu with hb | hb | hb <;>
      rcases huv_val with hc | hc <;> simp [ha, hb, hc] at hmod

/-- `circulant15` strictly violates `UniqueSquare`: the diagonal `(0, 11)` has two forward middle
vertices `2, 9` and backward middle vertex `13`, giving at least `2` directed squares. -/
theorem circulant15_not_uniqueSquare : ¬ UniqueSquare circulant15 := by
  intro hUS
  have hne : NonEdge circulant15 (0 : Fin 15) (11 : Fin 15) := by
    refine ⟨by decide, by simp [circulant15], by simp [circulant15]; decide⟩
  have hle := hUS (0 : Fin 15) (11 : Fin 15) hne
  have h2 : (2 : Fin 15) ∈ middleSet circulant15 (0 : Fin 15) (11 : Fin 15) :=
    mem_middleSet.2 ⟨by simp [circulant15], by simp [circulant15]⟩
  have h9 : (9 : Fin 15) ∈ middleSet circulant15 (0 : Fin 15) (11 : Fin 15) :=
    mem_middleSet.2 ⟨by simp [circulant15], by simp [circulant15]⟩
  have h13 : (13 : Fin 15) ∈ middleSet circulant15 (11 : Fin 15) (0 : Fin 15) :=
    mem_middleSet.2 ⟨by simp [circulant15], by simp [circulant15]; decide⟩
  have hge2 : 2 ≤ (middleSet circulant15 (0 : Fin 15) (11 : Fin 15)).card := by
    have hsub : ({(2 : Fin 15), (9 : Fin 15)} : Finset (Fin 15)) ⊆
        middleSet circulant15 (0 : Fin 15) (11 : Fin 15) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact h2
      · rw [Finset.mem_singleton.1 hx']; exact h9
    have hc : ({(2 : Fin 15), (9 : Fin 15)} : Finset (Fin 15)).card = 2 :=
      Finset.card_pair (by decide)
    exact hc ▸ Finset.card_le_card hsub
  have hge1 : 1 ≤ (middleSet circulant15 (11 : Fin 15) (0 : Fin 15)).card :=
    Finset.card_pos.2 ⟨13, h13⟩
  have hmul : 2 ≤ (middleSet circulant15 (0 : Fin 15) (11 : Fin 15)).card *
      (middleSet circulant15 (11 : Fin 15) (0 : Fin 15)).card := by nlinarith
  omega

/-- Immediate consequence: `circulant15` satisfies `2 * weightedFAS ≤ nonEdgeWeight` for every
nonnegative vertex weight `w : Fin 15 → ℝ`, despite violating `UniqueSquare`. -/
theorem circulant15_two_mul_weightedFAS_le {w : Fin 15 → ℝ} (hw : ∀ v : Fin 15, 0 ≤ w v) :
    2 * weightedFAS circulant15 w ≤ nonEdgeWeight circulant15 w :=
  parallelNoShortPath_two_mul_weightedFAS_le_nonEdgeWeight
    circulant15_qFree3 circulant15_parallelNoShortPath hw

end CorrelatedFairSignPivot

/-! ## Section 6: Unique-Square Cyclic Quintic, Exact Load Floor & Rigidity, Extreme-Point Transfer, Substitution/Deletion Closure, & Non-Edge `LovaszTheta` Obstructions -/

section UniqueSquareLoadAndRigidity

/-! ### 6A: Four-Variable Cyclic Quintic & Square Tangent Inequality -/

/-- The four-variable cyclic quintic polynomial appearing after the tangent lower bound
`1 / (1 - b) ≥ 8 * (1 + 2 * b) / 9` on a directed square with cyclic loads `(a, b, c, d)`. -/
def cyclicQuintic (a b c d : ℝ) : ℝ :=
  (3 * a * c - 18 * a * b * c + 8 * a * b * c * (a + b) * (1 + 2 * b)) +
  (3 * b * d - 18 * b * c * d + 8 * b * c * d * (b + c) * (1 + 2 * c)) +
  (3 * c * a - 18 * c * d * a + 8 * c * d * a * (c + d) * (1 + 2 * d)) +
  (3 * d * b - 18 * d * a * b + 8 * d * a * b * (d + a) * (1 + 2 * a))

lemma cyclicQuintic_rot (a b c d : ℝ) :
    cyclicQuintic b c d a = cyclicQuintic a b c d := by
  unfold cyclicQuintic; ring

private lemma quintic_g1_nonneg {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : 3 * x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : 3 * y ≤ 1) :
    0 ≤ 3 + 9 * x + (9 / 2 : ℝ) * y + 8 * x ^ 2 + 4 * y ^ 2 +
        80 * x ^ 2 * y + 56 * x * y ^ 2 - 116 * x * y := by
  set u : ℝ := 3 * x
  set up : ℝ := 1 - u
  set v : ℝ := 3 * y
  set vp : ℝ := 1 - v
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hup : 0 ≤ up := by dsimp only [up, u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hvp : 0 ≤ vp := by dsimp only [vp, v]; linarith
  have hid :
      54 * (3 + 9 * x + (9 / 2 : ℝ) * y + 8 * x ^ 2 + 4 * y ^ 2 +
        80 * x ^ 2 * y + 56 * x * y ^ 2 - 116 * x * y) =
      162 * up ^ 2 * vp ^ 2 + 405 * up ^ 2 * vp * v + 267 * up ^ 2 * v ^ 2 +
      486 * up * u * vp ^ 2 + 438 * up * u * vp * v + 112 * up * u * v ^ 2 +
      372 * u ^ 2 * vp ^ 2 + 289 * u ^ 2 * vp * v + 53 * u ^ 2 * v ^ 2 := by
    dsimp only [up, vp, u, v]; ring
  have hnn : 0 ≤ 162 * up ^ 2 * vp ^ 2 + 405 * up ^ 2 * vp * v + 267 * up ^ 2 * v ^ 2 +
      486 * up * u * vp ^ 2 + 438 * up * u * vp * v + 112 * up * u * v ^ 2 +
      372 * u ^ 2 * vp ^ 2 + 289 * u ^ 2 * vp * v + 53 * u ^ 2 * v ^ 2 := by positivity
  linarith

private lemma quintic_g2_nonneg {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : 3 * x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : 3 * y ≤ 1) :
    0 ≤ 3 + 9 * x + (9 / 2 : ℝ) * y + 8 * x ^ 2 + 4 * y ^ 2 +
        56 * x ^ 2 * y + 80 * x * y ^ 2 - 116 * x * y := by
  set u : ℝ := 3 * x
  set up : ℝ := 1 - u
  set v : ℝ := 3 * y
  set vp : ℝ := 1 - v
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hup : 0 ≤ up := by dsimp only [up, u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hvp : 0 ≤ vp := by dsimp only [vp, v]; linarith
  have hid :
      54 * (3 + 9 * x + (9 / 2 : ℝ) * y + 8 * x ^ 2 + 4 * y ^ 2 +
        56 * x ^ 2 * y + 80 * x * y ^ 2 - 116 * x * y) =
      162 * up ^ 2 * vp ^ 2 + 405 * up ^ 2 * vp * v + 267 * up ^ 2 * v ^ 2 +
      486 * up * u * vp ^ 2 + 438 * up * u * vp * v + 160 * up * u * v ^ 2 +
      372 * u ^ 2 * vp ^ 2 + 241 * u ^ 2 * vp * v + 53 * u ^ 2 * v ^ 2 := by
    dsimp only [up, vp, u, v]; ring
  have hnn : 0 ≤ 162 * up ^ 2 * vp ^ 2 + 405 * up ^ 2 * vp * v + 267 * up ^ 2 * v ^ 2 +
      486 * up * u * vp ^ 2 + 438 * up * u * vp * v + 160 * up * u * v ^ 2 +
      372 * u ^ 2 * vp ^ 2 + 241 * u ^ 2 * vp * v + 53 * u ^ 2 * v ^ 2 := by positivity
  linarith

private lemma quintic_h1_nonneg {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : 3 * x ≤ 1)
    (hy0 : 0 ≤ y) (hxy : x + 3 * y ≤ 1) :
    0 ≤ 3 * x + (3 / 2 : ℝ) * y - 18 * x * y + 8 * x ^ 2 * y + 4 * x * y ^ 2 := by
  have h1mx : 0 < 1 - x := by linarith
  set u : ℝ := 3 * x
  set up : ℝ := 1 - u
  set v : ℝ := 3 * y / (1 - x)
  set vp : ℝ := 1 - v
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hup : 0 ≤ up := by dsimp only [up, u]; linarith
  have hv : 0 ≤ v := div_nonneg (by linarith) (le_of_lt h1mx)
  have hvp : 0 ≤ vp := by
    dsimp only [vp, v]
    have hle : 3 * y / (1 - x) ≤ 1 := (div_le_one h1mx).2 (by linarith)
    linarith
  have hx_eq : x = u / 3 := by dsimp only [u]; ring
  have hy_eq : y = v * (3 - u) / 9 := by
    dsimp only [v, u]
    field_simp [h1mx.ne']
    ring
  have hid :
      486 * (3 * x + (3 / 2 : ℝ) * y - 18 * x * y + 8 * x ^ 2 * y + 4 * x * y ^ 2) =
      243 * up ^ 3 * vp * v + 243 * up ^ 3 * v ^ 2 +
      486 * up ^ 2 * u * vp ^ 2 + 648 * up ^ 2 * u * vp * v + 234 * up ^ 2 * u * v ^ 2 +
      972 * up * u ^ 2 * vp ^ 2 + 1035 * up * u ^ 2 * vp * v + 159 * up * u ^ 2 * v ^ 2 +
      486 * u ^ 3 * vp ^ 2 + 582 * u ^ 3 * vp * v + 128 * u ^ 3 * v ^ 2 := by
    rw [hx_eq, hy_eq]
    dsimp only [up, vp]; ring
  have hnn : 0 ≤ 243 * up ^ 3 * vp * v + 243 * up ^ 3 * v ^ 2 +
      486 * up ^ 2 * u * vp ^ 2 + 648 * up ^ 2 * u * vp * v + 234 * up ^ 2 * u * v ^ 2 +
      972 * up * u ^ 2 * vp ^ 2 + 1035 * up * u ^ 2 * vp * v + 159 * up * u ^ 2 * v ^ 2 +
      486 * u ^ 3 * vp ^ 2 + 582 * u ^ 3 * vp * v + 128 * u ^ 3 * v ^ 2 := by positivity
  linarith

private lemma quintic_h2_nonneg {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : 3 * x ≤ 1)
    (hy0 : 0 ≤ y) (hxy : x + 3 * y ≤ 1) :
    0 ≤ (3 / 2 : ℝ) * x + 3 * y - 18 * x * y + 8 * x ^ 2 * y + 4 * x * y ^ 2 := by
  have h1mx : 0 < 1 - x := by linarith
  set u : ℝ := 3 * x
  set up : ℝ := 1 - u
  set v : ℝ := 3 * y / (1 - x)
  set vp : ℝ := 1 - v
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hup : 0 ≤ up := by dsimp only [up, u]; linarith
  have hv : 0 ≤ v := div_nonneg (by linarith) (le_of_lt h1mx)
  have hvp : 0 ≤ vp := by
    dsimp only [vp, v]
    have hle : 3 * y / (1 - x) ≤ 1 := (div_le_one h1mx).2 (by linarith)
    linarith
  have hx_eq : x = u / 3 := by dsimp only [u]; ring
  have hy_eq : y = v * (3 - u) / 9 := by
    dsimp only [v, u]
    field_simp [h1mx.ne']
    ring
  have hid :
      486 * ((3 / 2 : ℝ) * x + 3 * y - 18 * x * y + 8 * x ^ 2 * y + 4 * x * y ^ 2) =
      486 * up ^ 3 * vp * v + 486 * up ^ 3 * v ^ 2 +
      243 * up ^ 2 * u * vp ^ 2 + 810 * up ^ 2 * u * vp * v + 639 * up ^ 2 * u * v ^ 2 +
      486 * up * u ^ 2 * vp ^ 2 + 630 * up * u ^ 2 * vp * v + 240 * up * u ^ 2 * v ^ 2 +
      243 * u ^ 3 * vp ^ 2 + 258 * u ^ 3 * vp * v + 47 * u ^ 3 * v ^ 2 := by
    rw [hx_eq, hy_eq]
    dsimp only [up, vp]; ring
  have hnn : 0 ≤ 486 * up ^ 3 * vp * v + 486 * up ^ 3 * v ^ 2 +
      243 * up ^ 2 * u * vp ^ 2 + 810 * up ^ 2 * u * vp * v + 639 * up ^ 2 * u * v ^ 2 +
      486 * up * u ^ 2 * vp ^ 2 + 630 * up * u ^ 2 * vp * v + 240 * up * u ^ 2 * v ^ 2 +
      243 * u ^ 3 * vp ^ 2 + 258 * u ^ 3 * vp * v + 47 * u ^ 3 * v ^ 2 := by positivity
  linarith

private lemma cyclicQuintic_term_hom (x y z u : ℝ) (hu : u = 1) :
    1024 * (3 * (x / 4) * (z / 4) - 18 * (x / 4) * (y / 4) * (z / 4) +
      8 * (x / 4) * (y / 4) * (z / 4) * (x / 4 + y / 4) * (1 + 2 * (y / 4))) =
    3 * x * z * (4 * u) ^ 3 - 18 * x * y * z * (4 * u) ^ 2 +
      8 * x * y * z * (x + y) * (4 * u + 2 * y) := by
  subst hu; ring

private def qTermC0 (x y z : ℝ) : ℝ :=
  16384 * x ^ 2 * y ^ 2 * z + 8192 * x ^ 2 * y * z + 16384 * x * y ^ 3 * z +
  8192 * x * y ^ 2 * z - 18432 * x * y * z + 3072 * x * z

private def qTermC1 (x y z : ℝ) : ℝ :=
  4096 * x ^ 2 * y ^ 2 + 16384 * x ^ 2 * y * z + 2048 * x ^ 2 * y + 2048 * x ^ 2 * z +
  4096 * x * y ^ 3 + 28672 * x * y ^ 2 * z + 2048 * x * y ^ 2 - 28672 * x * y * z -
  4608 * x * y + 4608 * x * z + 768 * x + 4096 * y ^ 3 * z + 2048 * y ^ 2 * z -
  4608 * y * z + 768 * z

private def qTermC2 (x y z : ℝ) : ℝ :=
  4096 * x ^ 2 * y + 3072 * x ^ 2 * z + 512 * x ^ 2 + 7168 * x * y ^ 2 - 3072 * x * y * z -
  7168 * x * y + 1536 * x * z + 1152 * x + 1024 * y ^ 3 + 6144 * y ^ 2 * z + 512 * y ^ 2 -
  7680 * y * z - 1152 * y + 1152 * z + 192

private def qTermC3 (x y z : ℝ) : ℝ :=
  768 * x ^ 2 - 768 * x * y + 768 * x * z + 384 * x + 1536 * y ^ 2 - 1792 * y * z -
  1920 * y + 256 * z + 288

private def qTermC4 (x y _z : ℝ) : ℝ :=
  192 * x - 448 * y + 64

private lemma cyclicQuintic_term_expand (t s x y z : ℝ) :
    3 * (t + 4 * s * x) * (t + 4 * s * z) * (4 * (t + s)) ^ 3 -
    18 * (t + 4 * s * x) * (t + 4 * s * y) * (t + 4 * s * z) * (4 * (t + s)) ^ 2 +
    8 * (t + 4 * s * x) * (t + 4 * s * y) * (t + 4 * s * z) *
      ((t + 4 * s * x) + (t + 4 * s * y)) * (4 * (t + s) + 2 * (t + 4 * s * y)) =
    s ^ 5 * qTermC0 x y z + t * s ^ 4 * qTermC1 x y z + t ^ 2 * s ^ 3 * qTermC2 x y z +
    t ^ 3 * s ^ 2 * qTermC3 x y z + t ^ 4 * s * qTermC4 x y z := by
  set a0 : ℝ := 64 * x * y * z
  set a1 : ℝ := 16 * (x * y + y * z + z * x)
  set a2 : ℝ := 4 * (x + y + z)
  set b0 : ℝ := 16 * (x + y) * (1 + 2 * y)
  set b1 : ℝ := 8 * (3 * x + 5 * y + 1)
  set u0 : ℝ := x * z
  set u1 : ℝ := x + z
  have hXZ : (t + 4 * s * x) * (t + 4 * s * z) = t ^ 2 + 4 * u1 * t * s + 16 * u0 * s ^ 2 := by
    dsimp only [u0, u1]; ring
  have hXYZ : (t + 4 * s * x) * (t + 4 * s * y) * (t + 4 * s * z) =
      t ^ 3 + a2 * t ^ 2 * s + a1 * t * s ^ 2 + a0 * s ^ 3 := by
    dsimp only [a0, a1, a2]; ring
  have hXYU : ((t + 4 * s * x) + (t + 4 * s * y)) * (4 * (t + s) + 2 * (t + 4 * s * y)) =
      12 * t ^ 2 + b1 * t * s + b0 * s ^ 2 := by
    dsimp only [b0, b1]; ring
  have hpoly :
      3 * (t ^ 2 + 4 * u1 * t * s + 16 * u0 * s ^ 2) * (4 * (t + s)) ^ 3 -
      18 * (t ^ 3 + a2 * t ^ 2 * s + a1 * t * s ^ 2 + a0 * s ^ 3) * (4 * (t + s)) ^ 2 +
      8 * (t ^ 3 + a2 * t ^ 2 * s + a1 * t * s ^ 2 + a0 * s ^ 3) *
        (12 * t ^ 2 + b1 * t * s + b0 * s ^ 2) =
      s ^ 5 * (8 * a0 * b0 - 288 * a0 + 3072 * u0) +
      t * s ^ 4 * (8 * a0 * b1 - 576 * a0 + 8 * a1 * b0 - 288 * a1 + 9216 * u0 + 768 * u1) +
      t ^ 2 * s ^ 3 * (-192 * a0 + 8 * a1 * b1 - 576 * a1 + 8 * a2 * b0 - 288 * a2 +
        9216 * u0 + 2304 * u1 + 192) +
      t ^ 3 * s ^ 2 * (-192 * a1 + 8 * a2 * b1 - 576 * a2 + 8 * b0 + 3072 * u0 +
        2304 * u1 + 288) +
      t ^ 4 * s * (-192 * a2 + 8 * b1 + 768 * u1) := by ring
  have hrew :
      3 * (t + 4 * s * x) * (t + 4 * s * z) * (4 * (t + s)) ^ 3 -
      18 * (t + 4 * s * x) * (t + 4 * s * y) * (t + 4 * s * z) * (4 * (t + s)) ^ 2 +
      8 * (t + 4 * s * x) * (t + 4 * s * y) * (t + 4 * s * z) *
        ((t + 4 * s * x) + (t + 4 * s * y)) * (4 * (t + s) + 2 * (t + 4 * s * y)) =
      3 * ((t + 4 * s * x) * (t + 4 * s * z)) * (4 * (t + s)) ^ 3 -
      18 * ((t + 4 * s * x) * (t + 4 * s * y) * (t + 4 * s * z)) * (4 * (t + s)) ^ 2 +
      8 * ((t + 4 * s * x) * (t + 4 * s * y) * (t + 4 * s * z)) *
        (((t + 4 * s * x) + (t + 4 * s * y)) * (4 * (t + s) + 2 * (t + 4 * s * y))) := by ring
  rw [hrew, hXZ, hXYZ, hXYU, hpoly]
  have hc0 : 8 * a0 * b0 - 288 * a0 + 3072 * u0 = qTermC0 x y z := by
    dsimp only [a0, b0, u0, qTermC0]; ring
  have hc1 : 8 * a0 * b1 - 576 * a0 + 8 * a1 * b0 - 288 * a1 + 9216 * u0 + 768 * u1 =
      qTermC1 x y z := by
    dsimp only [a0, a1, b0, b1, u0, u1, qTermC1]; ring
  have hc2 : -192 * a0 + 8 * a1 * b1 - 576 * a1 + 8 * a2 * b0 - 288 * a2 +
      9216 * u0 + 2304 * u1 + 192 = qTermC2 x y z := by
    dsimp only [a0, a1, a2, b0, b1, u0, u1, qTermC2]; ring
  have hc3 : -192 * a1 + 8 * a2 * b1 - 576 * a2 + 8 * b0 + 3072 * u0 + 2304 * u1 + 288 =
      qTermC3 x y z := by
    dsimp only [a1, a2, b0, b1, u0, u1, qTermC3]; ring
  have hc4 : -192 * a2 + 8 * b1 + 768 * u1 = qTermC4 x y z := by
    dsimp only [a2, b1, u1, qTermC4]; ring
  rw [hc0, hc1, hc2, hc3, hc4]

private lemma cyclicQuintic_nonneg_of_min {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hac : a ≤ c) (had : a ≤ d)
    (h1 : a + 3 * b ≤ 1) (h2 : b + 3 * c ≤ 1) (h3 : c + 3 * d ≤ 1) :
    0 ≤ cyclicQuintic a b c d := by
  set t : ℝ := 4 * a
  set s : ℝ := 1 - t
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have hs0 : 0 ≤ s := by dsimp only [s, t]; linarith
  by_cases hs : s = 0
  · have ha4 : a = 1 / 4 := by dsimp only [s, t] at hs; linarith
    have hb4 : b = 1 / 4 := by linarith
    have hc4 : c = 1 / 4 := by linarith
    have hd4 : d = 1 / 4 := by linarith
    rw [ha4, hb4, hc4, hd4]
    unfold cyclicQuintic; norm_num
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    set B : ℝ := (b - a) / s
    set C : ℝ := (c - a) / s
    set D : ℝ := (d - a) / s
    have hB0 : 0 ≤ B := div_nonneg (by linarith) (le_of_lt hs_pos)
    have hC0 : 0 ≤ C := div_nonneg (by linarith) (le_of_lt hs_pos)
    have hD0 : 0 ≤ D := div_nonneg (by linarith) (le_of_lt hs_pos)
    have h3B : 3 * B ≤ 1 := by
      dsimp only [B]; rw [show 3 * ((b - a) / s) = (3 * (b - a)) / s by ring, div_le_one hs_pos]
      dsimp only [s, t]; linarith
    have hBC : B + 3 * C ≤ 1 := by
      dsimp only [B, C]
      rw [show (b - a) / s + 3 * ((c - a) / s) = (b + 3 * c - 4 * a) / s by ring, div_le_one hs_pos]
      dsimp only [s, t]; linarith
    have hCD : C + 3 * D ≤ 1 := by
      dsimp only [C, D]
      rw [show (c - a) / s + 3 * ((d - a) / s) = (c + 3 * d - 4 * a) / s by ring, div_le_one hs_pos]
      dsimp only [s, t]; linarith
    have h3C : 3 * C ≤ 1 := by linarith
    have h3D : 3 * D ≤ 1 := by linarith
    have ha_eq : a = (t + 4 * s * 0) / 4 := by dsimp only [t]; ring
    have hb_eq : b = (t + 4 * s * B) / 4 := by dsimp only [B, t]; field_simp [hs_pos.ne']; ring
    have hc_eq : c = (t + 4 * s * C) / 4 := by dsimp only [C, t]; field_simp [hs_pos.ne']; ring
    have hd_eq : d = (t + 4 * s * D) / 4 := by dsimp only [D, t]; field_simp [hs_pos.ne']; ring
    let Q0 : ℝ := 3 * B * D * (1 - 3 * C) + 4 * B * C * D * (B + C) * (1 + 2 * C)
    let Q1 : ℝ :=
      (3 * B + (3 / 2 : ℝ) * C - 18 * B * C + 8 * B ^ 2 * C + 4 * B * C ^ 2) +
      ((3 / 2 : ℝ) * C + 3 * D - 18 * C * D + 8 * C ^ 2 * D + 4 * C * D ^ 2) +
      B * D * (56 * (C - 1 / 2) ^ 2 + 4) +
      8 * (B ^ 3 * C + B ^ 2 * C ^ 2 + B * C ^ 3 + C ^ 3 * D + C ^ 2 * D ^ 2 + C * D ^ 3) +
      4 * B * D ^ 2 + 4 * B ^ 2 * D + 32 * B ^ 2 * C * D
    let Q2 : ℝ :=
      (3 + 9 * B + (9 / 2 : ℝ) * C + 8 * B ^ 2 + 4 * C ^ 2 +
        80 * B ^ 2 * C + 56 * B * C ^ 2 - 116 * B * C) +
      (3 + 9 * D + (9 / 2 : ℝ) * C + 8 * D ^ 2 + 4 * C ^ 2 +
        56 * D ^ 2 * C + 80 * D * C ^ 2 - 116 * D * C) +
      8 * (B ^ 3 + C ^ 3 + D ^ 3) + 8 * B * D * (3 - 3 * C) + 24 * B * D ^ 2 + 24 * B ^ 2 * D
    let Q3 : ℝ :=
      (197 / 108 : ℝ) + 20 * (B + D) * (1 / 3 - C) + 18 * (C - 5 / 18) ^ 2 +
      6 * (B - D) ^ 2 + 12 * (B + D - 25 / 36) ^ 2
    let Q4 : ℝ := 1 - B - C - D
    have hQ0 : 0 ≤ Q0 := by
      dsimp only [Q0]
      have h1m : 0 ≤ 1 - 3 * C := by linarith
      positivity
    have hQ1 : 0 ≤ Q1 := by
      dsimp only [Q1]
      have hh1 := quintic_h1_nonneg hB0 h3B hC0 hBC
      have hh2 := quintic_h2_nonneg hC0 h3C hD0 hCD
      have hrest : 0 ≤ B * D * (56 * (C - 1 / 2) ^ 2 + 4) +
          8 * (B ^ 3 * C + B ^ 2 * C ^ 2 + B * C ^ 3 + C ^ 3 * D + C ^ 2 * D ^ 2 + C * D ^ 3) +
          4 * B * D ^ 2 + 4 * B ^ 2 * D + 32 * B ^ 2 * C * D := by positivity
      linarith
    have hQ2 : 0 ≤ Q2 := by
      dsimp only [Q2]
      have hg1 := quintic_g1_nonneg hB0 h3B hC0 h3C
      have hg2 := quintic_g2_nonneg hD0 h3D hC0 h3C
      have h3m : 0 ≤ 3 - 3 * C := by linarith
      have hrest : 0 ≤ 8 * (B ^ 3 + C ^ 3 + D ^ 3) + 8 * B * D * (3 - 3 * C) +
          24 * B * D ^ 2 + 24 * B ^ 2 * D := by positivity
      linarith
    have hQ3 : 0 ≤ Q3 := by
      dsimp only [Q3]
      have h13 : 0 ≤ 1 / 3 - C := by linarith
      positivity
    have hQ4 : 0 ≤ Q4 := by dsimp only [Q4]; linarith
    have hslice : 8 * cyclicQuintic a b c d =
        16 * s ^ 5 * Q0 + 4 * t * s ^ 4 * Q1 + t ^ 2 * s ^ 3 * Q2 +
        t ^ 3 * s ^ 2 * Q3 + 2 * t ^ 4 * s * Q4 := by
      have hts : t + s = 1 := by dsimp only [s]; ring
      have hhom : 1024 * cyclicQuintic a b c d =
          s ^ 5 * (qTermC0 0 B C + qTermC0 B C D + qTermC0 C D 0 + qTermC0 D 0 B) +
          t * s ^ 4 * (qTermC1 0 B C + qTermC1 B C D + qTermC1 C D 0 + qTermC1 D 0 B) +
          t ^ 2 * s ^ 3 * (qTermC2 0 B C + qTermC2 B C D + qTermC2 C D 0 + qTermC2 D 0 B) +
          t ^ 3 * s ^ 2 * (qTermC3 0 B C + qTermC3 B C D + qTermC3 C D 0 + qTermC3 D 0 B) +
          t ^ 4 * s * (qTermC4 0 B C + qTermC4 B C D + qTermC4 C D 0 + qTermC4 D 0 B) := by
        rw [ha_eq, hb_eq, hc_eq, hd_eq]
        unfold cyclicQuintic
        rw [mul_add, mul_add, mul_add,
          cyclicQuintic_term_hom _ _ _ (t + s) hts,
          cyclicQuintic_term_hom _ _ _ (t + s) hts,
          cyclicQuintic_term_hom _ _ _ (t + s) hts,
          cyclicQuintic_term_hom _ _ _ (t + s) hts,
          cyclicQuintic_term_expand t s 0 B C,
          cyclicQuintic_term_expand t s B C D,
          cyclicQuintic_term_expand t s C D 0,
          cyclicQuintic_term_expand t s D 0 B]
        ring
      have hs0 : qTermC0 0 B C + qTermC0 B C D + qTermC0 C D 0 + qTermC0 D 0 B = 2048 * Q0 := by
        dsimp only [qTermC0, Q0]; ring
      have hs1 : qTermC1 0 B C + qTermC1 B C D + qTermC1 C D 0 + qTermC1 D 0 B = 512 * Q1 := by
        dsimp only [qTermC1, Q1]; ring
      have hs2 : qTermC2 0 B C + qTermC2 B C D + qTermC2 C D 0 + qTermC2 D 0 B = 128 * Q2 := by
        dsimp only [qTermC2, Q2]; ring
      have hs3 : qTermC3 0 B C + qTermC3 B C D + qTermC3 C D 0 + qTermC3 D 0 B = 128 * Q3 := by
        dsimp only [qTermC3, Q3]; ring
      have hs4 : qTermC4 0 B C + qTermC4 B C D + qTermC4 C D 0 + qTermC4 D 0 B = 256 * Q4 := by
        dsimp only [qTermC4, Q4]; ring
      rw [hs0, hs1, hs2, hs3, hs4] at hhom
      linarith
    have htot : 0 ≤ 16 * s ^ 5 * Q0 + 4 * t * s ^ 4 * Q1 + t ^ 2 * s ^ 3 * Q2 +
        t ^ 3 * s ^ 2 * Q3 + 2 * t ^ 4 * s * Q4 := by positivity
    linarith

/-- **Exact 4-Variable Cyclic Quintic Nonnegativity:**
For every nonnegative `(a, b, c, d)` satisfying the four consecutive load inequalities
`a + 3 b ≤ 1, b + 3 c ≤ 1, c + 3 d ≤ 1, d + 3 a ≤ 1`, `0 ≤ cyclicQuintic a b c d`. -/
theorem uniqueSquare_cyclic_quintic_nonneg {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : a + 3 * b ≤ 1) (h2 : b + 3 * c ≤ 1) (h3 : c + 3 * d ≤ 1) (h4 : d + 3 * a ≤ 1) :
    0 ≤ cyclicQuintic a b c d := by
  by_cases hab : a ≤ b
  · by_cases hac : a ≤ c
    · by_cases had : a ≤ d
      · exact cyclicQuintic_nonneg_of_min ha hab hac had h1 h2 h3
      · rw [← cyclicQuintic_rot, ← cyclicQuintic_rot, ← cyclicQuintic_rot]
        exact cyclicQuintic_nonneg_of_min hd (by linarith) (by linarith) (by linarith) h4 h1 h2
    · by_cases hcd : c ≤ d
      · rw [← cyclicQuintic_rot, ← cyclicQuintic_rot]
        exact cyclicQuintic_nonneg_of_min hc hcd (by linarith) (by linarith) h3 h4 h1
      · rw [← cyclicQuintic_rot, ← cyclicQuintic_rot, ← cyclicQuintic_rot]
        exact cyclicQuintic_nonneg_of_min hd (by linarith) (by linarith) (by linarith) h4 h1 h2
  · by_cases hbc : b ≤ c
    · by_cases hbd : b ≤ d
      · rw [← cyclicQuintic_rot]
        exact cyclicQuintic_nonneg_of_min hb hbc hbd (by linarith) h2 h3 h4
      · rw [← cyclicQuintic_rot, ← cyclicQuintic_rot, ← cyclicQuintic_rot]
        exact cyclicQuintic_nonneg_of_min hd (by linarith) (by linarith) (by linarith) h4 h1 h2
    · by_cases hcd : c ≤ d
      · rw [← cyclicQuintic_rot, ← cyclicQuintic_rot]
        exact cyclicQuintic_nonneg_of_min hc hcd (by linarith) (by linarith) h3 h4 h1
      · rw [← cyclicQuintic_rot, ← cyclicQuintic_rot, ← cyclicQuintic_rot]
        exact cyclicQuintic_nonneg_of_min hd (by linarith) (by linarith) (by linarith) h4 h1 h2

/-- **Square Load Inequality & Strict Uniform-Quarter Rigidity:**
For every `(a, b, c, d)` in `[0, 1)^4` satisfying `a + 3 b ≤ 1, b + 3 c ≤ 1, c + 3 d ≤ 1, d + 3 a ≤ 1`:
1. `a c (b + d - 1/3) + b d (a + c - 1/3) ≤ ∑_{cyc} a b c (a + b) / (2 (1 - b))`;
2. When `a, b, c, d > 0`, equality forces `a = b = c = d = 1 / 4`. -/
theorem uniqueSquare_square_bound {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha1 : a < 1) (hb1 : b < 1) (hc1 : c < 1) (hd1 : d < 1)
    (h1 : a + 3 * b ≤ 1) (h2 : b + 3 * c ≤ 1) (h3 : c + 3 * d ≤ 1) (h4 : d + 3 * a ≤ 1) :
    (a * c * (b + d - 1 / 3) + b * d * (a + c - 1 / 3) ≤
      a * b * c * (a + b) / (2 * (1 - b)) + b * c * d * (b + c) / (2 * (1 - c)) +
      c * d * a * (c + d) / (2 * (1 - d)) + d * a * b * (d + a) / (2 * (1 - a))) ∧
    (0 < a → 0 < b → 0 < c → 0 < d →
      a * c * (b + d - 1 / 3) + b * d * (a + c - 1 / 3) =
        a * b * c * (a + b) / (2 * (1 - b)) + b * c * d * (b + c) / (2 * (1 - c)) +
        c * d * a * (c + d) / (2 * (1 - d)) + d * a * b * (d + a) / (2 * (1 - a)) →
      a = 1 / 4 ∧ b = 1 / 4 ∧ c = 1 / 4 ∧ d = 1 / 4) := by
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have h1c : 0 < 1 - c := by linarith
  have h1d : 0 < 1 - d := by linarith
  have hterm_eq : ∀ p u : ℝ, u < 1 →
      p / (2 * (1 - u)) = p * (8 * (1 + 2 * u)) / 18 + p * (1 - 4 * u) ^ 2 / (18 * (1 - u)) := by
    intro p u hu
    have hne : 1 - u ≠ 0 := by linarith
    field_simp [hne]; ring
  have hgap :
      (a * b * c * (a + b) / (2 * (1 - b)) + b * c * d * (b + c) / (2 * (1 - c)) +
       c * d * a * (c + d) / (2 * (1 - d)) + d * a * b * (d + a) / (2 * (1 - a))) -
      (a * c * (b + d - 1 / 3) + b * d * (a + c - 1 / 3)) =
      cyclicQuintic a b c d / 18 +
      (a * b * c * (a + b) * (1 - 4 * b) ^ 2 / (18 * (1 - b)) +
       b * c * d * (b + c) * (1 - 4 * c) ^ 2 / (18 * (1 - c)) +
       c * d * a * (c + d) * (1 - 4 * d) ^ 2 / (18 * (1 - d)) +
       d * a * b * (d + a) * (1 - 4 * a) ^ 2 / (18 * (1 - a))) := by
    rw [hterm_eq (a * b * c * (a + b)) b hb1, hterm_eq (b * c * d * (b + c)) c hc1,
        hterm_eq (c * d * a * (c + d)) d hd1, hterm_eq (d * a * b * (d + a)) a ha1]
    unfold cyclicQuintic
    ring
  have hP := uniqueSquare_cyclic_quintic_nonneg ha hb hc hd h1 h2 h3 h4
  have hta : 0 ≤ d * a * b * (d + a) * (1 - 4 * a) ^ 2 / (18 * (1 - a)) := by positivity
  have htb : 0 ≤ a * b * c * (a + b) * (1 - 4 * b) ^ 2 / (18 * (1 - b)) := by positivity
  have htc : 0 ≤ b * c * d * (b + c) * (1 - 4 * c) ^ 2 / (18 * (1 - c)) := by positivity
  have htd : 0 ≤ c * d * a * (c + d) * (1 - 4 * d) ^ 2 / (18 * (1 - d)) := by positivity
  refine ⟨by linarith, fun ha_p hb_p hc_p hd_p heq => ?_⟩
  have hzero_a : d * a * b * (d + a) * (1 - 4 * a) ^ 2 / (18 * (1 - a)) = 0 := by linarith
  have hzero_b : a * b * c * (a + b) * (1 - 4 * b) ^ 2 / (18 * (1 - b)) = 0 := by linarith
  have hzero_c : b * c * d * (b + c) * (1 - 4 * c) ^ 2 / (18 * (1 - c)) = 0 := by linarith
  have hzero_d : c * d * a * (c + d) * (1 - 4 * d) ^ 2 / (18 * (1 - d)) = 0 := by linarith
  have hq : ∀ {p u : ℝ}, 0 < p → 0 < 1 - u → p * (1 - 4 * u) ^ 2 / (18 * (1 - u)) = 0 → u = 1 / 4 := by
    intro p u hp hu hz
    have hnum : p * (1 - 4 * u) ^ 2 = 0 := (div_eq_zero_iff.1 hz).resolve_right (by linarith)
    have hsq : (1 - 4 * u) ^ 2 = 0 := (mul_eq_zero.1 hnum).resolve_left hp.ne'
    have hlin : 1 - 4 * u = 0 := sq_eq_zero_iff.1 hsq
    linarith
  exact ⟨hq (by positivity) h1a hzero_a, hq (by positivity) h1b hzero_b,
    hq (by positivity) h1c hzero_c, hq (by positivity) h1d hzero_d⟩

/-! ### 6B: Unique-Square Weighted Exact-Load Floor & Equality Rigidity -/

section ExactLoadFloor

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Ordered directed 4-cycle predicate `(a → b → c → d → a)`. -/
def IsSquareTuple (D : Digraph V) (a b c d : V) : Prop :=
  D.adj a b ∧ D.adj b c ∧ D.adj c d ∧ D.adj d a

omit [Fintype V] [DecidableEq V] in
lemma isSquareTuple_rot {D : Digraph V} {a b c d : V} :
    IsSquareTuple D a b c d ↔ IsSquareTuple D b c d a := by
  unfold IsSquareTuple; tauto

/-- **Weighted Shortcut-Load Lower Bound:**
On any `QFree(3)` digraph with positive exact load `(I + 3 • A) *ᵥ x = 1`, setting `σ = ∑ x_i`,
the weighted induced 2-path excess satisfies
`σ (1 - σ) / 6 + (1 / 6) ∑_{i → j} x_i x_j (x_i + x_j) ≤ G_x - γ_x / 3`. -/
theorem exactLoad_shortcut_lower_bound {D : Digraph V} (hQ : QFree D 3) {x : V → ℝ}
    (hx : ∀ i : V, 0 < x i) (hload : loadMatrix D 3 *ᵥ x = fun _ => 1) :
    let σ := ∑ i : V, x i
    let G := ∑ i : V, ∑ j : V, if NonEdge D i j then x i * x j * midMass D x i j else 0
    σ * (1 - σ) / 6 +
      (1 / 6 : ℝ) * (∑ i : V, ∑ j : V, if D.adj i j then x i * x j * (x i + x j) else 0) ≤
      G - nonEdgeWeight D x / 3 := by
  dsimp only
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  set σ : ℝ := ∑ i : V, x i
  set P2 : ℝ := ∑ i : V, (x i) ^ 2
  set P3 : ℝ := ∑ i : V, (x i) ^ 3
  have hrow : ∀ i : V, x i + 3 * outMass D x i = 1 := fun i => by
    have := congrFun hload i; rwa [loadMatrix_mulVec] at this
  have hs_eq : ∀ i : V, outMass D x i = (1 - x i) / 3 := fun i => by linarith [hrow i]
  -- Step 1: Directed 2-paths split disjointly into induced 2-paths and shortcuts inside `O_i`.
  have h2path :
      (∑ i : V, x i * ∑ u ∈ outNbhd D i, x u * outMass D x u) =
      (∑ i : V, ∑ j : V, if NonEdge D i j then x i * x j * midMass D x i j else 0) +
      (∑ i : V, x i * ∑ u ∈ outNbhd D i, ∑ w ∈ outNbhd D i, if D.adj u w then x u * x w else 0) := by
    have hpt : ∀ i : V,
        (∑ u ∈ outNbhd D i, x u * outMass D x u) =
        (∑ j : V, if NonEdge D i j then x j * midMass D x i j else 0) +
        (∑ u ∈ outNbhd D i, ∑ w ∈ outNbhd D i, if D.adj u w then x u * x w else 0) := fun i => by
      have hL : (∑ u ∈ outNbhd D i, x u * outMass D x u) =
          ∑ u : V, ∑ w : V, if D.adj i u ∧ D.adj u w then x u * x w else 0 := by
        have hO : outNbhd D i = Finset.univ.filter (fun u => D.adj i u) := by ext u; simp
        rw [hO, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hiu : D.adj i u
        · rw [ite_eq_left hiu]
          have hOu : outNbhd D u = Finset.univ.filter (fun w => D.adj u w) := by ext w; simp
          unfold outMass mass
          rw [hOu, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => by
            by_cases huw : D.adj u w
            · rw [ite_eq_left huw, ite_eq_left ⟨hiu, huw⟩]
            · rw [ite_eq_right huw, ite_eq_right (fun h => huw h.2), mul_zero]
        · rw [ite_eq_right hiu]
          exact (Finset.sum_eq_zero fun w _ => by rw [ite_eq_right (fun h => hiu h.1)]).symm
      have hR1 : (∑ j : V, if NonEdge D i j then x j * midMass D x i j else 0) =
          ∑ u : V, ∑ w : V, if D.adj i u ∧ D.adj u w ∧ NonEdge D i w then x u * x w else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hne : NonEdge D i w
        · rw [ite_eq_left hne]
          have hm : middleSet D i w = Finset.univ.filter (fun u => D.adj i u ∧ D.adj u w) := by
            ext u; simp [mem_middleSet]
          unfold midMass mass
          rw [hm, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by
            by_cases h1 : D.adj i u ∧ D.adj u w
            · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2, hne⟩]; ring
            · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), mul_zero]
        · rw [ite_eq_right hne]
          exact (Finset.sum_eq_zero fun u _ => by rw [ite_eq_right (fun h => hne h.2.2)]).symm
      have hR2 : (∑ u ∈ outNbhd D i, ∑ w ∈ outNbhd D i, if D.adj u w then x u * x w else 0) =
          ∑ u : V, ∑ w : V, if D.adj i u ∧ D.adj u w ∧ D.adj i w then x u * x w else 0 := by
        have hO : outNbhd D i = Finset.univ.filter (fun u => D.adj i u) := by ext u; simp
        rw [hO, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hiu : D.adj i u
        · rw [ite_eq_left hiu, Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ => by
            by_cases hiw : D.adj i w <;> by_cases huw : D.adj u w <;> simp [hiu, hiw, huw]
        · rw [ite_eq_right hiu]
          exact (Finset.sum_eq_zero fun w _ => by rw [ite_eq_right (fun h => hiu h.1)]).symm
      rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h1 : D.adj i u ∧ D.adj u w
      · have hwi : ¬ D.adj w i := fun hwi =>
          hQ 3 (by omega) le_rfl ⟨i, u, h1.1, w, h1.2, i, hwi, rfl⟩
        have hiw_ne : i ≠ w := fun heq => hOr i u h1.1 (heq ▸ h1.2)
        by_cases hiw : D.adj i w
        · have hnot : ¬ NonEdge D i w := fun hne => hne.2.1 hiw
          simp [h1, hiw, hnot]
        · have hne : NonEdge D i w := ⟨hiw_ne, hiw, hwi⟩
          simp [h1, hiw, hne]
      · have h1' : ¬ (D.adj i u ∧ D.adj u w ∧ NonEdge D i w) := fun h => h1 ⟨h.1, h.2.1⟩
        have h2' : ¬ (D.adj i u ∧ D.adj u w ∧ D.adj i w) := fun h => h1 ⟨h.1, h.2.1⟩
        simp [h1, h1', h2']
    have hmul : (∑ i : V, x i * ∑ u ∈ outNbhd D i, x u * outMass D x u) =
        (∑ i : V, x i * ∑ j : V, if NonEdge D i j then x j * midMass D x i j else 0) +
        (∑ i : V, x i * ∑ u ∈ outNbhd D i, ∑ w ∈ outNbhd D i, if D.adj u w then x u * x w else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hpt i, mul_add]
    rw [hmul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  -- Step 2: Upper-bound shortcuts inside `O_i` by `(s_i^2 - ∑_{u ∈ O_i} x_u^2) / 2`.
  have hsh_le : ∀ i : V,
      2 * (∑ u ∈ outNbhd D i, ∑ w ∈ outNbhd D i, if D.adj u w then x u * x w else 0) ≤
      (outMass D x i) ^ 2 - ∑ u ∈ outNbhd D i, (x u) ^ 2 := by
    intro i
    have hswap : (∑ u ∈ outNbhd D i, ∑ w ∈ outNbhd D i, if D.adj w u then x u * x w else 0) =
        ∑ u ∈ outNbhd D i, ∑ w ∈ outNbhd D i, if D.adj u w then x u * x w else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
    have hsq : (outMass D x i) ^ 2 =
        (∑ u ∈ outNbhd D i, (x u) ^ 2) +
        ∑ u ∈ outNbhd D i, ∑ w ∈ outNbhd D i, if u ≠ w then x u * x w else 0 := by
      have h1 : (outMass D x i) ^ 2 = ∑ u ∈ outNbhd D i, ∑ w ∈ outNbhd D i, x u * x w := by
        unfold outMass mass; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
      have hsplit : ∀ u w : V, x u * x w =
          (if u = w then (x u) ^ 2 else 0) + (if u ≠ w then x u * x w else 0) := fun u w => by
        by_cases h : u = w
        · subst h; simp [sq]
        · simp [h]
      rw [h1, Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => hsplit u w]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_ite_eq (outNbhd D i) u]; simp [hu]
    have hle : (∑ u ∈ outNbhd D i, ∑ w ∈ outNbhd D i, if D.adj u w then x u * x w else 0) +
        (∑ u ∈ outNbhd D i, ∑ w ∈ outNbhd D i, if D.adj w u then x u * x w else 0) ≤
        ∑ u ∈ outNbhd D i, ∑ w ∈ outNbhd D i, if u ≠ w then x u * x w else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
      have hnn : 0 ≤ x u * x w := mul_nonneg (le_of_lt (hx u)) (le_of_lt (hx w))
      by_cases huw : D.adj u w
      · have hne : u ≠ w := fun h => D.loopless u (h ▸ huw)
        have hnw : ¬ D.adj w u := hOr u w huw
        simp [huw, hnw, hne]
      · by_cases hwu : D.adj w u
        · have hne : u ≠ w := fun h => D.loopless u (h ▸ hwu)
          simp [huw, hwu, hne]
        · simp only [huw, hwu, ↓reduceIte, add_zero]
          split_ifs; exact hnn; exact le_rfl
    linarith
  -- Step 3: Exact algebraic simplification of the lower bound.
  have hG_lb :
      (σ - P3) / 18 + (1 / 6 : ℝ) * ∑ i : V, (x i) ^ 2 * inMass D x i ≤
      ∑ i : V, ∑ j : V, if NonEdge D i j then x i * x j * midMass D x i j else 0 := by
    have hstep :
        (∑ i : V, x i * ((∑ u ∈ outNbhd D i, x u * outMass D x u) -
          ((outMass D x i) ^ 2 - ∑ u ∈ outNbhd D i, (x u) ^ 2) / 2)) ≤
        ∑ i : V, ∑ j : V, if NonEdge D i j then x i * x j * midMass D x i j else 0 := by
      have hle_sh : (∑ i : V, x i * ∑ u ∈ outNbhd D i, ∑ w ∈ outNbhd D i, if D.adj u w then x u * x w else 0) ≤
          ∑ i : V, x i * (((outMass D x i) ^ 2 - ∑ u ∈ outNbhd D i, (x u) ^ 2) / 2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith [hsh_le i]) (le_of_lt (hx i))
      have hsub : (∑ i : V, x i * ((∑ u ∈ outNbhd D i, x u * outMass D x u) -
            ((outMass D x i) ^ 2 - ∑ u ∈ outNbhd D i, (x u) ^ 2) / 2)) =
          (∑ i : V, x i * ∑ u ∈ outNbhd D i, x u * outMass D x u) -
          ∑ i : V, x i * (((outMass D x i) ^ 2 - ∑ u ∈ outNbhd D i, (x u) ^ 2) / 2) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith [h2path, hle_sh, hsub]
    have hsimp :
        (∑ i : V, x i * ((∑ u ∈ outNbhd D i, x u * outMass D x u) -
          ((outMass D x i) ^ 2 - ∑ u ∈ outNbhd D i, (x u) ^ 2) / 2)) =
        (σ - P3) / 18 + (1 / 6 : ℝ) * ∑ i : V, (x i) ^ 2 * inMass D x i := by
      have hpt : ∀ i : V,
          x i * ((∑ u ∈ outNbhd D i, x u * outMass D x u) -
            ((outMass D x i) ^ 2 - ∑ u ∈ outNbhd D i, (x u) ^ 2) / 2) =
          (x i - (x i) ^ 3) / 18 + (1 / 6 : ℝ) * (x i * ∑ u ∈ outNbhd D i, (x u) ^ 2) := fun i => by
        have h1 : (∑ u ∈ outNbhd D i, x u * outMass D x u) =
            (outMass D x i - ∑ u ∈ outNbhd D i, (x u) ^ 2) / 3 := by
          have hrew : ∀ u ∈ outNbhd D i, x u * outMass D x u = (x u - (x u) ^ 2) / 3 := fun u _ => by
            rw [hs_eq u]; ring
          rw [Finset.sum_congr rfl hrew, ← Finset.sum_div, Finset.sum_sub_distrib]; rfl
        rw [h1, hs_eq i]; ring
      rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, ← Finset.sum_div,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      have hsw : (∑ i : V, x i * ∑ u ∈ outNbhd D i, (x u) ^ 2) =
          ∑ u : V, (x u) ^ 2 * inMass D x u := by
        have h1 : (∑ i : V, x i * ∑ u ∈ outNbhd D i, (x u) ^ 2) =
            ∑ i : V, ∑ u : V, if D.adj i u then x i * (x u) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hO : outNbhd D i = Finset.univ.filter (fun u => D.adj i u) := by ext u; simp
          rw [hO, Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hI : inNbhd D u = Finset.univ.filter (fun i => D.adj i u) := by ext i; simp
        unfold inMass mass
        rw [hI, Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [hsw]
    linarith
  -- Step 4: Express `γ_x` and `∑_{i → j} x_i x_j (x_i + x_j)` using `x_i + 3 s_i = 1`.
  have hγ_eq : 6 * nonEdgeWeight D x = 3 * σ ^ 2 - 2 * σ - P2 := by
    have h2γ := two_mul_nonEdgeWeight D x
    have hpart : σ ^ 2 = P2 + 2 * (∑ i : V, x i * outMass D x i) +
        ∑ i : V, ∑ j : V, if NonEdge D i j then x i * x j else 0 := by
      have h1 : σ ^ 2 = ∑ i : V, x i * mass x Finset.univ := by
        unfold mass; rw [sq, Finset.sum_mul]
      have h2 : ∑ i : V, x i * mass x Finset.univ =
          P2 + (∑ i : V, x i * outMass D x i) + (∑ i : V, x i * inMass D x i) +
          ∑ i : V, x i * nonMass D x i := by
        have hpt : ∀ i : V, x i * mass x Finset.univ =
            (x i) ^ 2 + x i * outMass D x i + x i * inMass D x i + x i * nonMass D x i := fun i => by
          rw [oriented_vertex_partition_sum hOr x i]; ring
        rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
      have hio : ∑ i : V, x i * inMass D x i = ∑ i : V, x i * outMass D x i := by
        have := sum_mul_inMass_sub_outMass_eq_zero D x
        have hsub : ∑ i : V, x i * (inMass D x i - outMass D x i) =
            (∑ i : V, x i * inMass D x i) - ∑ i : V, x i * outMass D x i := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        linarith
      have hne : ∑ i : V, x i * nonMass D x i =
          ∑ i : V, ∑ j : V, if NonEdge D i j then x i * x j else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hR : nonNbhd D i = Finset.univ.filter (NonEdge D i) := by ext j; simp
        unfold nonMass mass; rw [hR, Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      linarith
    have harc : ∑ i : V, x i * outMass D x i = (σ - P2) / 3 := by
      have hpt : ∀ i : V, x i * outMass D x i = (x i - (x i) ^ 2) / 3 := fun i => by
        rw [hs_eq i]; ring
      rw [Finset.sum_congr rfl fun i _ => hpt i, ← Finset.sum_div, Finset.sum_sub_distrib]
    linarith
  have harc_sum : (∑ i : V, ∑ j : V, if D.adj i j then x i * x j * (x i + x j) else 0) =
      (P2 - P3) / 3 + ∑ j : V, (x j) ^ 2 * inMass D x j := by
    have hsplit : (∑ i : V, ∑ j : V, if D.adj i j then x i * x j * (x i + x j) else 0) =
        (∑ i : V, ∑ j : V, if D.adj i j then (x i) ^ 2 * x j else 0) +
        (∑ i : V, ∑ j : V, if D.adj i j then x i * (x j) ^ 2 else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hA : (∑ i : V, ∑ j : V, if D.adj i j then (x i) ^ 2 * x j else 0) = (P2 - P3) / 3 := by
      have h1 : (∑ i : V, ∑ j : V, if D.adj i j then (x i) ^ 2 * x j else 0) =
          ∑ i : V, (x i) ^ 2 * outMass D x i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hO : outNbhd D i = Finset.univ.filter (fun j => D.adj i j) := by ext j; simp
        unfold outMass mass; rw [hO, Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [h1]
      have hpt : ∀ i : V, (x i) ^ 2 * outMass D x i = ((x i) ^ 2 - (x i) ^ 3) / 3 := fun i => by
        rw [hs_eq i]; ring
      rw [Finset.sum_congr rfl fun i _ => hpt i, ← Finset.sum_div, Finset.sum_sub_distrib]
    have hB : (∑ i : V, ∑ j : V, if D.adj i j then x i * (x j) ^ 2 else 0) =
        ∑ j : V, (x j) ^ 2 * inMass D x j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hI : inNbhd D j = Finset.univ.filter (fun i => D.adj i j) := by ext i; simp
      unfold inMass mass; rw [hI, Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    linarith
  linarith

/-- **Unique-Square Exact-Load Floor & Equality Rigidity Theorem:**
On every nonempty finite `QFree(3)` digraph `D` satisfying `UniqueSquare D` with positive exact
load `(I + 3 • A) *ᵥ x = 1` (`x > 0`):
1. `1 ≤ ∑ i, x i`;
2. Equality `∑ i, x i = 1` holds IF AND ONLY IF either `|V| = 1`, OR `|V| = 4`, `∀ v, x v = 1/4`,
   and `D` is isomorphic to the directed 4-cycle `dirCycle4`. -/
theorem uniqueSquare_exactLoad_floor_and_rigidity [Nonempty V] {D : Digraph V} (hQ : QFree D 3)
    (hUS : UniqueSquare D) {x : V → ℝ} (hx : ∀ i : V, 0 < x i)
    (hload : loadMatrix D 3 *ᵥ x = fun _ => 1) :
    1 ≤ ∑ i : V, x i ∧
    (∑ i : V, x i = 1 ↔
      Fintype.card V = 1 ∨
      (Fintype.card V = 4 ∧ (∀ v : V, x v = 1 / 4) ∧
        ∃ e : Fin 4 ≃ V, ∀ a b : Fin 4, D.adj (e a) (e b) ↔ dirCycle4.adj a b)) := by
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  have hrow : ∀ i : V, x i + 3 * outMass D x i = 1 := fun i => by
    have := congrFun hload i; rwa [loadMatrix_mulVec] at this
  have hs_eq : ∀ i : V, outMass D x i = (1 - x i) / 3 := fun i => by linarith [hrow i]
  -- Helper for the backward direction of rigidity:
  have hrig_bwd :
      (Fintype.card V = 1 ∨
        (Fintype.card V = 4 ∧ (∀ v : V, x v = 1 / 4) ∧
          ∃ e : Fin 4 ≃ V, ∀ a b : Fin 4, D.adj (e a) (e b) ↔ dirCycle4.adj a b)) →
      ∑ i : V, x i = 1 := by
    rintro (hcard1 | ⟨hcard4, hx4, _⟩)
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      have huniv : (Finset.univ : Finset V) = {v₀} := by
        have hc : (Finset.univ : Finset V).card = 1 := by simpa using hcard1
        obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hc
        have hv0u : v₀ = u := Finset.mem_singleton.1 (hu ▸ Finset.mem_univ v₀)
        exact hu.trans (by rw [hv0u])
      have hO0 : outNbhd D v₀ = ∅ := by
        ext u; simp only [mem_outNbhd, Finset.notMem_empty, iff_false]
        intro h
        have hu : u = v₀ := Finset.mem_singleton.1 (huniv ▸ Finset.mem_univ u)
        exact D.loopless v₀ (hu ▸ h)
      have hs0 : outMass D x v₀ = 0 := by unfold outMass mass; rw [hO0]; simp
      have hx1 : x v₀ = 1 := by linarith [hrow v₀]
      rw [huniv, Finset.sum_singleton, hx1]
    · simp_rw [hx4, Finset.sum_const, Finset.card_univ, hcard4, nsmul_eq_mul]
      norm_num
  -- Split on whether `D` has a sink.
  by_cases hsink : ∃ i₀ : V, outNbhd D i₀ = ∅
  · obtain ⟨i₀, hi₀⟩ := hsink
    have hs0 : outMass D x i₀ = 0 := by unfold outMass mass; rw [hi₀]; simp
    have hxi₀ : x i₀ = 1 := by linarith [hrow i₀]
    have hge1 : 1 ≤ ∑ i : V, x i := by
      rw [← hxi₀]
      exact Finset.single_le_sum (fun i _ => le_of_lt (hx i)) (Finset.mem_univ i₀)
    refine ⟨hge1, ⟨fun hsum1 => Or.inl ?_, hrig_bwd⟩⟩
    have herase : ∑ i ∈ Finset.univ.erase i₀, x i = 0 := by
      have hsp := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)
      linarith
    have hemp : Finset.univ.erase i₀ = ∅ := by
      ext u; simp only [Finset.notMem_empty, iff_false]
      intro hu
      have hu0 : x u = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => le_of_lt (hx i)).1 herase u hu
      linarith [hx u]
    have hcard : (Finset.univ : Finset V).card = 1 := by
      have := Finset.card_erase_of_mem (Finset.mem_univ i₀)
      rw [hemp, Finset.card_empty] at this
      have hpos : 0 < (Finset.univ : Finset V).card := Finset.card_pos.2 ⟨i₀, Finset.mem_univ i₀⟩
      omega
    simpa using hcard
  · -- Sink-free case: every vertex has `s_i > 0` and `0 < x_i < 1`.
    push Not at hsink
    have hO : ∀ i : V, (outNbhd D i).Nonempty := hsink
    have hs_pos : ∀ i : V, 0 < outMass D x i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
    have hx_lt1 : ∀ i : V, x i < 1 := fun i => by linarith [hrow i, hs_pos i]
    have hs_lt : ∀ i : V, outMass D x i < 1 / 3 := fun i => by linarith [hs_eq i, hx i]
    have hadj_load : ∀ i j : V, D.adj i j → x i + 3 * x j ≤ 1 := fun i j hij => by
      have hle : x j ≤ outMass D x i :=
        Finset.single_le_sum (fun u _ => le_of_lt (hx u)) (mem_outNbhd.2 hij)
      linarith [hrow i]
    set σ : ℝ := ∑ i : V, x i
    set G : ℝ := ∑ i : V, ∑ j : V, if NonEdge D i j then x i * x j * midMass D x i j else 0
    have hlb := exactLoad_shortcut_lower_bound hQ hx hload
    -- Express `G - γ_x / 3` as `(1/2) ∑_{NonEdge i j} x_i x_j (k_{ij} + l_{ij} - 1/3)`.
    have hG_sub : G - nonEdgeWeight D x / 3 =
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if NonEdge D i j then x i * x j * (midMass D x i j + midMass D x j i - 1 / 3) else 0 := by
      have h2γ := two_mul_nonEdgeWeight D x
      have hsw : (∑ i : V, ∑ j : V, if NonEdge D i j then x i * x j * midMass D x j i else 0) = G := by
        dsimp only [G]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : NonEdge D i j
        · rw [ite_eq_left (nonEdge_symm.1 h), ite_eq_left h]; ring
        · rw [ite_eq_right (mt nonEdge_symm.2 h), ite_eq_right h]
      have hexp : ∑ i : V, ∑ j : V,
            (if NonEdge D i j then x i * x j * (midMass D x i j + midMass D x j i - 1 / 3) else 0) =
          (∑ i : V, ∑ j : V, if NonEdge D i j then x i * x j * midMass D x i j else 0) +
          (∑ i : V, ∑ j : V, if NonEdge D i j then x i * x j * midMass D x j i else 0) -
          (1 / 3 : ℝ) * (∑ i : V, ∑ j : V, if NonEdge D i j then x i * x j else 0) := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      linarith
    -- Drop non-diagonal non-edges (all strictly negative since `s_i < 1/3`).
    have hdiag_le :
        (∑ i : V, ∑ j : V,
          if NonEdge D i j then x i * x j * (midMass D x i j + midMass D x j i - 1 / 3) else 0) ≤
        ∑ i : V, ∑ j : V,
          if IsDiagonal D i j then x i * x j * (midMass D x i j + midMass D x j i - 1 / 3) else 0 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hd : IsDiagonal D i j
      · rw [ite_eq_left hd, ite_eq_left (isDiagonal_implies_nonEdge hQ hd)]
      · rw [ite_eq_right hd]
        split_ifs with hne
        · have hkl : midMass D x i j + midMass D x j i ≤ 1 / 3 := by
            by_cases h1 : (middleSet D i j).Nonempty
            · have h2 : ¬ (middleSet D j i).Nonempty := fun h2 =>
                hd (isDiagonal_iff_middleSet_nonempty.2 ⟨h1, h2⟩)
              have hm2 : midMass D x j i = 0 := by
                unfold midMass mass; rw [Finset.not_nonempty_iff_eq_empty.1 h2]; simp
              have hm1 : midMass D x i j ≤ outMass D x i :=
                mass_mono (fun u => le_of_lt (hx u)) fun u hu => mem_outNbhd.2 (mem_middleSet.1 hu).1
              linarith [hs_lt i]
            · have hm1 : midMass D x i j = 0 := by
                unfold midMass mass; rw [Finset.not_nonempty_iff_eq_empty.1 h1]; simp
              have hm2 : midMass D x j i ≤ outMass D x j :=
                mass_mono (fun u => le_of_lt (hx u)) fun u hu => mem_outNbhd.2 (mem_middleSet.1 hu).1
              linarith [hs_lt j]
          have hnn : 0 ≤ x i * x j := mul_nonneg (le_of_lt (hx i)) (le_of_lt (hx j))
          nlinarith
        · exact le_rfl
    -- Unique-square bijection: each diagonal `(a, c)` has a unique `(b, d)` with `IsSquareTuple D a b c d`.
    have hUS_sing : ∀ a c : V, IsDiagonal D a c →
        ∃ b d : V, middleSet D a c = {b} ∧ middleSet D c a = {d} := by
      intro a c hd
      have hne := isDiagonal_implies_nonEdge hQ hd
      have hle := hUS a c hne
      obtain ⟨⟨b, hb⟩, ⟨d, hd'⟩⟩ := isDiagonal_iff_middleSet_nonempty.1 hd
      have hc1 : 1 ≤ (middleSet D a c).card := Finset.card_pos.2 ⟨b, hb⟩
      have hc2 : 1 ≤ (middleSet D c a).card := Finset.card_pos.2 ⟨d, hd'⟩
      have he1 : (middleSet D a c).card = 1 := by nlinarith
      have he2 : (middleSet D c a).card = 1 := by nlinarith
      refine ⟨b, d, ?_, ?_⟩
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.1 he1
        have hbu : b = u := Finset.mem_singleton.1 (hu ▸ hb)
        exact hu.trans (by rw [hbu])
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 he2
        have hdv : d = v := Finset.mem_singleton.1 (hv ▸ hd')
        exact hv.trans (by rw [hdv])
    have hdiag_eq_sq :
        (∑ i : V, ∑ j : V,
          if IsDiagonal D i j then x i * x j * (midMass D x i j + midMass D x j i - 1 / 3) else 0) =
        ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V,
          if IsSquareTuple D a b c d then x a * x c * (x b + x d - 1 / 3) else 0 := by
      -- Reorder RHS to `∑ a, ∑ c, ∑ b, ∑ d`.
      have hreord : (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V,
            if IsSquareTuple D a b c d then x a * x c * (x b + x d - 1 / 3) else 0) =
          ∑ a : V, ∑ c : V, ∑ b : V, ∑ d : V,
            if IsSquareTuple D a b c d then x a * x c * (x b + x d - 1 / 3) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hreord]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases hd : IsDiagonal D a c
      · rw [ite_eq_left hd]
        obtain ⟨b₀, d₀, hb₀, hd₀⟩ := hUS_sing a c hd
        have hsq_iff : ∀ b d : V, IsSquareTuple D a b c d ↔ b = b₀ ∧ d = d₀ := fun b d => by
          have hb_iff : (D.adj a b ∧ D.adj b c) ↔ b = b₀ := by
            rw [← mem_middleSet, hb₀, Finset.mem_singleton]
          have hd_iff : (D.adj c d ∧ D.adj d a) ↔ d = d₀ := by
            rw [← mem_middleSet, hd₀, Finset.mem_singleton]
          unfold IsSquareTuple; tauto
        have hm1 : midMass D x a c = x b₀ := by unfold midMass mass; rw [hb₀, Finset.sum_singleton]
        have hm2 : midMass D x c a = x d₀ := by unfold midMass mass; rw [hd₀, Finset.sum_singleton]
        rw [hm1, hm2]
        symm
        rw [Finset.sum_eq_single b₀]
        · rw [Finset.sum_eq_single d₀]
          · rw [ite_eq_left ((hsq_iff b₀ d₀).2 ⟨rfl, rfl⟩)]
          · intro d _ hne; rw [ite_eq_right (fun h => hne ((hsq_iff b₀ d).1 h).2)]
          · intro h; exact (h (Finset.mem_univ d₀)).elim
        · intro b _ hne
          exact Finset.sum_eq_zero fun d _ => by rw [ite_eq_right (fun h => hne ((hsq_iff b d).1 h).1)]
        · intro h; exact (h (Finset.mem_univ b₀)).elim
      · rw [ite_eq_right hd]
        symm
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d _ => ?_
        have hno : ¬ IsSquareTuple D a b c d := fun ⟨h1, h2, h3, h4⟩ => hd ⟨⟨b, h1, h2⟩, ⟨d, h3, h4⟩⟩
        rw [ite_eq_right hno]
    -- Cyclic rotation invariance helper for sums over `IsSquareTuple D a b c d`.
    have hrot_sum : ∀ f : V → V → V → V → ℝ,
        (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then f b c d a else 0) =
        ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then f a b c d else 0 := by
      intro f
      -- Move `a` to the innermost sum: `(a, b, c, d) ↦ (b, c, d, a)`.
      have h1 : (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then f b c d a else 0) =
          ∑ b : V, ∑ a : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then f b c d a else 0 :=
        Finset.sum_comm
      rw [h1]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
      simp only [isSquareTuple_rot (a := a) (b := b) (c := c) (d := d)]
    -- Apply `uniqueSquare_square_bound` pointwise on all square tuples!
    let sqLHS : V → V → V → V → ℝ := fun a b c d =>
      x a * x c * (x b + x d - 1 / 3) + x b * x d * (x a + x c - 1 / 3)
    let sqRHS : V → V → V → V → ℝ := fun a b c d =>
      x a * x b * x c * (x a + x b) / (2 * (1 - x b)) +
      x b * x c * x d * (x b + x c) / (2 * (1 - x c)) +
      x c * x d * x a * (x c + x d) / (2 * (1 - x d)) +
      x d * x a * x b * (x d + x a) / (2 * (1 - x a))
    have hsq_pt_le : ∀ a b c d : V, IsSquareTuple D a b c d → sqLHS a b c d ≤ sqRHS a b c d :=
      fun a b c d ⟨h1, h2, h3, h4⟩ =>
        (uniqueSquare_square_bound (le_of_lt (hx a)) (le_of_lt (hx b)) (le_of_lt (hx c))
          (le_of_lt (hx d)) (hx_lt1 a) (hx_lt1 b) (hx_lt1 c) (hx_lt1 d)
          (hadj_load a b h1) (hadj_load b c h2) (hadj_load c d h3) (hadj_load d a h4)).1
    have hsq_sum_le :
        (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then sqLHS a b c d else 0) ≤
        ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then sqRHS a b c d else 0 :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
        Finset.sum_le_sum fun d _ => by
          split_ifs with h
          · exact hsq_pt_le a b c d h
          · exact le_rfl
    have hLHS_eq :
        (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then sqLHS a b c d else 0) =
        2 * ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V,
          if IsSquareTuple D a b c d then x a * x c * (x b + x d - 1 / 3) else 0 := by
      have hsp : (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then sqLHS a b c d else 0) =
          (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V,
            if IsSquareTuple D a b c d then x a * x c * (x b + x d - 1 / 3) else 0) +
          (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V,
            if IsSquareTuple D a b c d then x b * x d * (x a + x c - 1 / 3) else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
            dsimp only [sqLHS]; split_ifs <;> ring
      have hrot := hrot_sum (fun a b c d => x a * x c * (x b + x d - 1 / 3))
      have hcomm : (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V,
            if IsSquareTuple D a b c d then x b * x d * (x a + x c - 1 / 3) else 0) =
          ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V,
            if IsSquareTuple D a b c d then x b * x d * (x c + x a - 1 / 3) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      linarith
    let sqTerm : V → V → V → V → ℝ := fun a b c _ =>
      x a * x b * x c * (x a + x b) / (2 * (1 - x b))
    have hRHS_eq :
        (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then sqRHS a b c d else 0) =
        4 * ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then sqTerm a b c d else 0 := by
      have hsp : (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then sqRHS a b c d else 0) =
          (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then sqTerm a b c d else 0) +
          (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then sqTerm b c d a else 0) +
          (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then sqTerm c d a b else 0) +
          (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then sqTerm d a b c else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
            dsimp only [sqRHS, sqTerm]; split_ifs <;> ring
      have hr1 := hrot_sum sqTerm
      have hr2 := hrot_sum (fun a b c d => sqTerm b c d a)
      have hr3 := hrot_sum (fun a b c d => sqTerm c d a b)
      linarith
    -- Charge `∑_{IsSquareTuple a b c d} sqTerm a b c d` to arcs `(a → b)` via uniqueness of `d`!
    have hcharge_le :
        (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then sqTerm a b c d else 0) ≤
        (1 / 6 : ℝ) * ∑ a : V, ∑ b : V, if D.adj a b then x a * x b * (x a + x b) else 0 := by
      have hd_uniq : ∀ a b c : V,
          (∑ d : V, if IsSquareTuple D a b c d then sqTerm a b c d else 0) ≤
          if D.adj a b ∧ D.adj b c then sqTerm a b c c else 0 := by
        intro a b c
        by_cases hsq : ∃ d₀ : V, IsSquareTuple D a b c d₀
        · obtain ⟨d₀, hd₀⟩ := hsq
          have hd_ac : IsDiagonal D a c := ⟨⟨b, hd₀.1, hd₀.2.1⟩, ⟨d₀, hd₀.2.2.1, hd₀.2.2.2⟩⟩
          obtain ⟨_, d₁, _, hd₁⟩ := hUS_sing a c hd_ac
          have hd01 : d₀ = d₁ := Finset.mem_singleton.1 (hd₁ ▸ mem_middleSet.2 ⟨hd₀.2.2.1, hd₀.2.2.2⟩)
          have hsum_single : (∑ d : V, if IsSquareTuple D a b c d then sqTerm a b c d else 0) =
              sqTerm a b c d₀ := by
            rw [Finset.sum_eq_single d₀]
            · rw [ite_eq_left hd₀]
            · intro d _ hne
              have hno : ¬ IsSquareTuple D a b c d := fun h =>
                hne ((Finset.mem_singleton.1 (hd₁ ▸ mem_middleSet.2 ⟨h.2.2.1, h.2.2.2⟩)).trans hd01.symm)
              rw [ite_eq_right hno]
            · intro h; exact (h (Finset.mem_univ d₀)).elim
          rw [hsum_single, ite_eq_left ⟨hd₀.1, hd₀.2.1⟩]
        · push Not at hsq
          have h0 : (∑ d : V, if IsSquareTuple D a b c d then sqTerm a b c d else 0) = 0 :=
            Finset.sum_eq_zero fun d _ => by rw [ite_eq_right (hsq d)]
          rw [h0]
          split_ifs
          · dsimp only [sqTerm]
            have := hx a; have := hx b; have := hx c; have : 0 < 1 - x b := by linarith [hx_lt1 b]
            positivity
          · exact le_rfl
      have h1 : (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then sqTerm a b c d else 0) ≤
          ∑ a : V, ∑ b : V, ∑ c : V, if D.adj a b ∧ D.adj b c then sqTerm a b c c else 0 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
          hd_uniq a b c
      have h2 : (∑ a : V, ∑ b : V, ∑ c : V, if D.adj a b ∧ D.adj b c then sqTerm a b c c else 0) =
          (1 / 6 : ℝ) * ∑ a : V, ∑ b : V, if D.adj a b then x a * x b * (x a + x b) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : D.adj a b
        · rw [ite_eq_left hab]
          have hOb : outNbhd D b = Finset.univ.filter (fun c => D.adj b c) := by ext c; simp
          have hsum_c : (∑ c : V, if D.adj a b ∧ D.adj b c then sqTerm a b c c else 0) =
              x a * x b * (x a + x b) / (2 * (1 - x b)) * outMass D x b := by
            unfold outMass mass
            rw [hOb, Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by
              by_cases hbc : D.adj b c
              · rw [ite_eq_left ⟨hab, hbc⟩, ite_eq_left hbc]; dsimp only [sqTerm]; ring
              · rw [ite_eq_right (fun h => hbc h.2), ite_eq_right hbc, mul_zero]
          rw [hsum_c, hs_eq b]
          have hne : 1 - x b ≠ 0 := by linarith [hx_lt1 b]
          field_simp [hne]; ring
        · rw [ite_eq_right hab, mul_zero]
          exact Finset.sum_eq_zero fun c _ => by rw [ite_eq_right (fun h => hab h.1)]
      linarith
    -- Combine lower and upper bounds: `σ * (1 - σ) / 6 ≤ 0`, hence `1 ≤ σ`!
    have hσ_pos : 0 < σ := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      exact Finset.sum_pos' (fun i _ => le_of_lt (hx i)) ⟨v₀, Finset.mem_univ v₀, hx v₀⟩
    have hub : G - nonEdgeWeight D x / 3 ≤
        (1 / 6 : ℝ) * ∑ a : V, ∑ b : V, if D.adj a b then x a * x b * (x a + x b) else 0 := by
      linarith [hG_sub, hdiag_le, hdiag_eq_sq, hLHS_eq, hRHS_eq, hsq_sum_le, hcharge_le]
    have hprod_le : σ * (1 - σ) ≤ 0 := by linarith [hlb, hub]
    have hge1 : 1 ≤ σ := by nlinarith
    refine ⟨hge1, ⟨fun hσ1 => Or.inr ?_, hrig_bwd⟩⟩
    -- Rigidity when `σ = 1` in the sink-free case:
    -- Step A: All inequalities in the chain are equalities!
    have harc_pos : 0 < ∑ a : V, ∑ b : V, if D.adj a b then x a * x b * (x a + x b) else 0 := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      obtain ⟨u₀, hu₀⟩ := hO v₀
      have hterm_pos : 0 < (if D.adj v₀ u₀ then x v₀ * x u₀ * (x v₀ + x u₀) else 0) := by
        rw [ite_eq_left (mem_outNbhd.1 hu₀)]
        have := hx v₀; have := hx u₀; positivity
      have hinner_pos : 0 < ∑ b : V, if D.adj v₀ b then x v₀ * x b * (x v₀ + x b) else 0 :=
        Finset.sum_pos' (fun b _ => by split_ifs; have := hx v₀; have := hx b; positivity; exact le_rfl)
          ⟨u₀, Finset.mem_univ u₀, hterm_pos⟩
      exact Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => by
        split_ifs; have := hx a; have := hx b; positivity; exact le_rfl) ⟨v₀, Finset.mem_univ v₀, hinner_pos⟩
    have hsq_eq_tot :
        (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then sqLHS a b c d else 0) =
        ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then sqRHS a b c d else 0 := by
      have hσ0 : σ * (1 - σ) = 0 := by rw [hσ1]; ring
      linarith [hlb, hG_sub, hdiag_le, hdiag_eq_sq, hLHS_eq, hRHS_eq, hsq_sum_le, hcharge_le, hσ0]
    have hcharge_eq :
        (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, if IsSquareTuple D a b c d then sqTerm a b c d else 0) =
        (1 / 6 : ℝ) * ∑ a : V, ∑ b : V, if D.adj a b then x a * x b * (x a + x b) else 0 := by
      have hσ0 : σ * (1 - σ) = 0 := by rw [hσ1]; ring
      linarith [hlb, hG_sub, hdiag_le, hdiag_eq_sq, hLHS_eq, hRHS_eq, hsq_sum_le, hcharge_le, hσ0]
    -- Step B: There must exist at least one square tuple `(a, b, c, d)`!
    have hex_sq : ∃ a b c d : V, IsSquareTuple D a b c d := by
      by_contra hno
      push Not at hno
      have h0 : (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V,
            if IsSquareTuple D a b c d then sqTerm a b c d else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
          Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by rw [ite_eq_right (hno a b c d)]
      linarith
    obtain ⟨a, b, c, d, hsq⟩ := hex_sq
    -- Step C: Equality in `hsq_sum_le` forces pointwise equality on `(a, b, c, d)`, hence all 4 loads = `1/4`!
    have hpt_eq : sqLHS a b c d = sqRHS a b c d := by
      have hdiff0 : (∑ p : ((V × V) × V) × V,
            if IsSquareTuple D p.1.1.1 p.1.1.2 p.1.2 p.2 then
              sqRHS p.1.1.1 p.1.1.2 p.1.2 p.2 - sqLHS p.1.1.1 p.1.1.2 p.1.2 p.2
            else 0) = 0 := by
        simp only [Fintype.sum_prod_type]
        have hsub : (∑ a' : V, ∑ b' : V, ∑ c' : V, ∑ d' : V,
              if IsSquareTuple D a' b' c' d' then sqRHS a' b' c' d' - sqLHS a' b' c' d' else 0) =
            (∑ a' : V, ∑ b' : V, ∑ c' : V, ∑ d' : V, if IsSquareTuple D a' b' c' d' then sqRHS a' b' c' d' else 0) -
            (∑ a' : V, ∑ b' : V, ∑ c' : V, ∑ d' : V, if IsSquareTuple D a' b' c' d' then sqLHS a' b' c' d' else 0) := by
          simp_rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        linarith
      have hnn : ∀ p : ((V × V) × V) × V,
          0 ≤ if IsSquareTuple D p.1.1.1 p.1.1.2 p.1.2 p.2 then
            sqRHS p.1.1.1 p.1.1.2 p.1.2 p.2 - sqLHS p.1.1.1 p.1.1.2 p.1.2 p.2 else 0 := fun p => by
        split_ifs with h
        · linarith [hsq_pt_le _ _ _ _ h]
        · exact le_rfl
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => hnn p).1 hdiff0 (((a, b), c), d) (Finset.mem_univ _)
      rw [ite_eq_left hsq] at hp0
      linarith
    obtain ⟨hxa, hxb, hxc, hxd⟩ := (uniqueSquare_square_bound (le_of_lt (hx a)) (le_of_lt (hx b))
      (le_of_lt (hx c)) (le_of_lt (hx d)) (hx_lt1 a) (hx_lt1 b) (hx_lt1 c) (hx_lt1 d)
      (hadj_load a b hsq.1) (hadj_load b c hsq.2.1) (hadj_load c d hsq.2.2.1)
      (hadj_load d a hsq.2.2.2)).2 (hx a) (hx b) (hx c) (hx d) hpt_eq
    -- Step D: The four vertices `a, b, c, d` are pairwise distinct and exhaust `V` since `σ = 1`!
    have hab : a ≠ b := fun h => D.loopless a (h ▸ hsq.1)
    have hbc : b ≠ c := fun h => D.loopless b (h ▸ hsq.2.1)
    have hcd : c ≠ d := fun h => D.loopless c (h ▸ hsq.2.2.1)
    have hda : d ≠ a := fun h => D.loopless d (h ▸ hsq.2.2.2)
    have hac : a ≠ c := fun h => hOr a b hsq.1 (h ▸ hsq.2.1)
    have hbd : b ≠ d := fun h => hOr b c hsq.2.1 (h ▸ hsq.2.2.1)
    let S4 : Finset V := {a, b, c, d}
    have hS4_sum : ∑ v ∈ S4, x v = 1 := by
      have ha_nm : a ∉ ({b, c, d} : Finset V) := by simp [hab, hac, hda.symm]
      have hb_nm : b ∉ ({c, d} : Finset V) := by simp [hbc, hbd]
      have hc_nm : c ∉ ({d} : Finset V) := by simp [hcd]
      dsimp only [S4]
      rw [Finset.sum_insert ha_nm, Finset.sum_insert hb_nm, Finset.sum_insert hc_nm,
        Finset.sum_singleton, hxa, hxb, hxc, hxd]
      norm_num
    have hS4_univ : S4 = Finset.univ := by
      have hsdiff0 : ∑ v ∈ Finset.univ \ S4, x v = 0 := by
        have hsp := Finset.sum_sdiff (Finset.subset_univ S4) (f := x)
        linarith
      ext v; simp only [Finset.mem_univ, iff_true]
      by_contra hv
      have hmem : v ∈ Finset.univ \ S4 := Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hv⟩
      have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => le_of_lt (hx u)).1 hsdiff0 v hmem
      linarith [hx v]
    have hcard4 : Fintype.card V = 4 := by
      have ha_nm : a ∉ ({b, c, d} : Finset V) := by simp [hab, hac, hda.symm]
      have hb_nm : b ∉ ({c, d} : Finset V) := by simp [hbc, hbd]
      have hc_nm : c ∉ ({d} : Finset V) := by simp [hcd]
      rw [← Finset.card_univ, ← hS4_univ]
      dsimp only [S4]
      rw [Finset.card_insert_of_notMem ha_nm, Finset.card_insert_of_notMem hb_nm,
        Finset.card_insert_of_notMem hc_nm, Finset.card_singleton]
    have hx4 : ∀ v : V, x v = 1 / 4 := fun v => by
      have hv : v ∈ S4 := hS4_univ ▸ Finset.mem_univ v
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    let f4 : Fin 4 → V := fun i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d
    have hf4_inj : Function.Injective f4 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [f4] at hij
      · rfl
      · exact (hab hij).elim
      · exact (hac hij).elim
      · exact (hda.symm hij).elim
      · exact (hab.symm hij).elim
      · rfl
      · exact (hbc hij).elim
      · exact (hbd hij).elim
      · exact (hac.symm hij).elim
      · exact (hbc.symm hij).elim
      · rfl
      · exact (hcd hij).elim
      · exact (hda hij).elim
      · exact (hbd.symm hij).elim
      · exact (hcd.symm hij).elim
      · rfl
    have hf4_surj : Function.Surjective f4 := by
      intro v
      have hv : v ∈ S4 := hS4_univ ▸ Finset.mem_univ v
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    let e4 : Fin 4 ≃ V := Equiv.ofBijective f4 ⟨hf4_inj, hf4_surj⟩
    refine ⟨hcard4, hx4, e4, fun i j => ?_⟩
    have hno_ac : ¬ D.adj a c := fun h => hQ 3 (by omega) le_rfl ⟨a, c, h, d, hsq.2.2.1, a, hsq.2.2.2, rfl⟩
    have hno_ca : ¬ D.adj c a := fun h => hQ 3 (by omega) le_rfl ⟨a, b, hsq.1, c, hsq.2.1, a, h, rfl⟩
    have hno_bd : ¬ D.adj b d := fun h => hQ 3 (by omega) le_rfl ⟨b, d, h, a, hsq.2.2.2, b, hsq.1, rfl⟩
    have hno_db : ¬ D.adj d b := fun h => hQ 3 (by omega) le_rfl ⟨b, c, hsq.2.1, d, hsq.2.2.1, b, h, rfl⟩
    fin_cases i <;> fin_cases j <;>
      simp only [e4, f4, dirCycle4]
    · exact ⟨fun h => (D.loopless a h).elim, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => hsq.1⟩
    · exact ⟨fun h => (hno_ac h).elim, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => (hOr d a hsq.2.2.2 h).elim, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => (hOr a b hsq.1 h).elim, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => (D.loopless b h).elim, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => hsq.2.1⟩
    · exact ⟨fun h => (hno_bd h).elim, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => (hno_ca h).elim, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => (hOr b c hsq.2.1 h).elim, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => (D.loopless c h).elim, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => hsq.2.2.1⟩
    · exact ⟨fun _ => by decide, fun _ => hsq.2.2.2⟩
    · exact ⟨fun h => (hno_db h).elim, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => (hOr c d hsq.2.2.1 h).elim, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => (D.loopless d h).elim, fun h => absurd h (by decide)⟩

/-! ### 6C: Extreme-Point Transfer to Arbitrary Nonnegative Weights -/

/-- **Generic Hereditary Exact-Load-to-Weighted-Floor Transfer (via `SignedSupport`):**
If a hereditary property `P` of `QFree(3)` digraphs satisfies `1 ≤ ∑ x_i` on every nonempty positive
exact load `(I + q • A) *ᵥ x = 1`, then for EVERY `D` with `QFree D 3 ∧ P D` and EVERY
nonnegative weight `w ≥ 0` with `0 < ∑ w`, there exists a vertex `i` in `supp(w)` satisfying
`w i + q * outMass D w i ≤ ∑ v, w v`. -/
theorem exists_weighted_load_le_of_exactLoad_ge_one
    (P : ∀ {W : Type u} [Fintype W] [DecidableEq W], Digraph W → Prop)
    (hP_ind : ∀ {W : Type u} [Fintype W] [DecidableEq W] {H : Digraph W},
      P H → ∀ U : Finset W, P (H.induce U))
    {q : ℝ}
    (hfloor : ∀ {W : Type u} [Fintype W] [DecidableEq W] [Nonempty W] (H : Digraph W) (x : W → ℝ),
      QFree H 3 → P H → (∀ i, 0 < x i) → loadMatrix H q *ᵥ x = (fun _ => 1) → 1 ≤ ∑ i : W, x i)
    {D : Digraph V} (hQ : QFree D 3) (hP : P D) {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) (hw_pos : 0 < ∑ v : V, w v) :
    ∃ i : V, 0 < w i ∧ w i + q * outMass D w i ≤ ∑ v : V, w v := by
  by_contra hno
  push Not at hno
  let S₀ : Finset V := Finset.univ.filter fun v : V => 0 < w v
  have hS₀_ne : S₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ v : V, w v = 0 := Finset.sum_eq_zero fun v _ => by
      have hnv : ¬ (0 < w v) := fun hp => by
        have : v ∈ S₀ := Finset.mem_filter.2 ⟨Finset.mem_univ v, hp⟩
        rw [hemp] at this; exact Finset.notMem_empty v this
      exact le_antisymm (le_of_not_gt hnv) (hw v)
    linarith
  have : Nonempty {v : V // v ∈ S₀} := ⟨⟨hS₀_ne.choose, hS₀_ne.choose_spec⟩⟩
  let H : Digraph {v : V // v ∈ S₀} := D.induce S₀
  let w' : {v : V // v ∈ S₀} → ℝ := fun v => w v.1
  have hw0_out : ∀ v : V, v ∉ S₀ → w v = 0 := fun v hv =>
    le_antisymm (le_of_not_gt (by simpa [S₀] using hv)) (hw v)
  have hsum_eq : ∑ j : {v : V // v ∈ S₀}, w' j = ∑ v : V, w v := by
    rw [Finset.univ_eq_attach, Finset.sum_attach S₀ w]
    exact Finset.sum_subset (Finset.subset_univ S₀) fun v _ hv => hw0_out v hv
  have hout_eq : ∀ i : {v : V // v ∈ S₀}, outMass H w' i = outMass D w i.1 := by
    intro i
    unfold outMass mass
    have h1 : ∑ j ∈ outNbhd H i, w' j = ∑ j : {v : V // v ∈ S₀}, if D.adj i.1 j.1 then w j.1 else 0 := by
      have hO : outNbhd H i = Finset.univ.filter (fun j => D.adj i.1 j.1) := by ext j; simp [H, Digraph.induce]
      rw [hO, Finset.sum_filter]
    have h2 : ∑ v ∈ outNbhd D i.1, w v = ∑ v : V, if D.adj i.1 v then w v else 0 := by
      have hO : outNbhd D i.1 = Finset.univ.filter (fun v => D.adj i.1 v) := by ext v; simp
      rw [hO, Finset.sum_filter]
    rw [h1, h2, Finset.univ_eq_attach, Finset.sum_attach S₀ (fun v => if D.adj i.1 v then w v else 0)]
    exact Finset.sum_subset (Finset.subset_univ S₀) fun v _ hv => by simp [hw0_out v hv]
  have hwit : SignedSupport.HasStrictPosWitness (loadMatrix H q - SignedSupport.allOnes) := by
    rw [SignedSupport.hasStrictPosWitness_sub_allOnes_iff]
    refine ⟨w', fun i => hw i.1, fun i => ?_⟩
    rw [loadMatrix_mulVec, hsum_eq, hout_eq i]
    exact hno i.1 (Finset.mem_filter.1 i.2).2
  obtain ⟨T, hTne, hTmin⟩ := SignedSupport.exists_minimalPosSupport_of_hasStrictPosWitness hwit
  have hsub_eq : SignedSupport.principalSub (loadMatrix H q - SignedSupport.allOnes) T =
      loadMatrix (H.induce T) q - SignedSupport.allOnes := by
    ext i j
    simp only [SignedSupport.principalSub_apply, Matrix.sub_apply, loadMatrix_apply,
      SignedSupport.allOnes_apply, Digraph.induce, Subtype.ext_iff]
  rw [hsub_eq] at hTmin
  obtain ⟨hu_pos, _, _, hMu, _⟩ := SignedSupport.minimal_support_sub_allOnes_primal_dual_eq hTmin
  set B := (loadMatrix (H.induce T) q - SignedSupport.allOnes)⁻¹
  let u : {y : {v : V // v ∈ S₀} // y ∈ T} → ℝ := B *ᵥ fun _ => 1
  have : Nonempty {y : {v : V // v ∈ S₀} // y ∈ T} := ⟨⟨hTne.choose, hTne.choose_spec⟩⟩
  set U : ℝ := ∑ j : {y : {v : V // v ∈ S₀} // y ∈ T}, u j
  have hU_pos : 0 < U := Finset.sum_pos' (fun j _ => le_of_lt (hu_pos j))
    ⟨Classical.arbitrary _, Finset.mem_univ _, hu_pos _⟩
  have hU1_pos : 0 < U + 1 := by linarith
  let x : {y : {v : V // v ∈ S₀} // y ∈ T} → ℝ := fun j => u j / (U + 1)
  have hx_pos : ∀ j, 0 < x j := fun j => div_pos (hu_pos j) hU1_pos
  have hx_load : loadMatrix (H.induce T) q *ᵥ x = fun _ => 1 := by
    ext i
    have h1 : (loadMatrix (H.induce T) q *ᵥ x) i = (loadMatrix (H.induce T) q *ᵥ u) i / (U + 1) := by
      simp only [Matrix.mulVec, dotProduct, x]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hMu i, div_self hU1_pos.ne']
  have hge1 := hfloor (H.induce T) x (FeedbackArcDeficit.qFree_induce (FeedbackArcDeficit.qFree_induce hQ S₀) T)
    (hP_ind (hP_ind hP S₀) T) hx_pos hx_load
  have hsum_x : ∑ j, x j = U / (U + 1) := by
    dsimp only [x, U]; rw [Finset.sum_div]
  have hlt1 : U / (U + 1) < 1 := (div_lt_one hU1_pos).2 (by linarith)
  linarith

/-- **Unique-Square Arbitrary-Weight Load Floor:**
For EVERY finite `QFree(3)` digraph `D` satisfying `UniqueSquare D` and EVERY nonnegative vertex
weight `w ≥ 0` with `0 < ∑ w`, there exists `i` with `0 < w i` and
`w i + 3 * outMass D w i ≤ ∑ v, w v`. -/
theorem uniqueSquare_weighted_load_floor {D : Digraph V} (hQ : QFree D 3) (hUS : UniqueSquare D)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) (hw_pos : 0 < ∑ v : V, w v) :
    ∃ i : V, 0 < w i ∧ w i + 3 * outMass D w i ≤ ∑ v : V, w v :=
  exists_weighted_load_le_of_exactLoad_ge_one (P := UniqueSquare)
    (fun hH U => uniqueSquare_induce hH U) (q := (3 : ℝ))
    (fun _ _ hQH hUSH hx hload => (uniqueSquare_exactLoad_floor_and_rigidity hQH hUSH hx hload).1)
    hQ hUS hw hw_pos

/-- Unweighted minimum-out-degree specialization of `uniqueSquare_weighted_load_floor`. -/
theorem uniqueSquare_three_outdeg_le [Nonempty V] {D : Digraph V} (hQ : QFree D 3)
    (hUS : UniqueSquare D) (r : ℕ) (hdeg : ∀ v : V, r ≤ (outNbhd D v).card) :
    3 * r + 1 ≤ Fintype.card V := by
  have hw_pos : (0 : ℝ) < ∑ _ : V, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨i, _, hi⟩ := uniqueSquare_weighted_load_floor hQ hUS (w := fun _ => (1 : ℝ))
    (fun _ => zero_le_one) hw_pos
  have hout : outMass D (fun _ => (1 : ℝ)) i = ((outNbhd D i).card : ℝ) := by
    simp [outMass, mass]
  have hsum : ∑ _ : V, (1 : ℝ) = (Fintype.card V : ℝ) := by simp
  rw [hout, hsum] at hi
  have hr : (r : ℝ) ≤ ((outNbhd D i).card : ℝ) := by exact_mod_cast hdeg i
  have hreal : (3 * r + 1 : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
  exact_mod_cast hreal

end ExactLoadFloor

/-! ### 6D: Substitution & Arc-Deletion Closure -/

section SubstitutionAndDeletionClosure

/-- A finite digraph satisfies the weighted half feedback-arc deficit bound if
`2 * weightedFAS D w ≤ nonEdgeWeight D w` holds for all nonnegative vertex weights `w ≥ 0`. -/
def HasWeightedHalfFAS {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) : Prop :=
  ∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) → 2 * weightedFAS D w ≤ nonEdgeWeight D w

/-- A finite digraph satisfies the weighted `q`-load floor if every nonzero nonnegative vertex
weight `w ≥ 0` admits a supported vertex `i` (`0 < w i`) with `w i + q * w(O_i) ≤ w(V)`. -/
def HasWeightedLoadFloor {V : Type*} [Fintype V] [DecidableEq V] (q : ℝ) (D : Digraph V) : Prop :=
  ∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) → 0 < ∑ v : V, w v →
    ∃ i : V, 0 < w i ∧ w i + q * outMass D w i ≤ ∑ v : V, w v

/-- Lexicographic substitution `B[F]` of a family of fiber digraphs `F i` on `V i` into a base
digraph `B` on `I`. -/
def lexDigraph {I : Type*} {V : I → Type*} (B : Digraph I) (F : ∀ i : I, Digraph (V i)) :
    Digraph (Σ i : I, V i) where
  adj x y := B.adj x.1 y.1 ∨ ∃ h : x.1 = y.1, (F y.1).adj (h ▸ x.2) y.2
  loopless x h := by
    rcases h with hB | ⟨_, hF⟩
    · exact B.loopless x.1 hB
    · exact (F x.1).loopless x.2 hF

/-- Arc-deletion closure for `HasWeightedHalfFAS`. -/
theorem hasWeightedHalfFAS_of_subdigraph {V : Type*} [Fintype V] [DecidableEq V]
    {D₁ D₂ : Digraph V} (hsub : Subdigraph D₁ D₂) (h₂ : HasWeightedHalfFAS D₂) :
    HasWeightedHalfFAS D₁ := by
  intro w hw
  have hfas : weightedFAS D₁ w ≤ weightedFAS D₂ w :=
    fasWeight_mono_subdigraph hsub (fun u v => w u * w v)
  have hne : nonEdgeWeight D₂ w ≤ nonEdgeWeight D₁ w := by
    have h1 := two_mul_nonEdgeWeight D₁ w
    have h2 := two_mul_nonEdgeWeight D₂ w
    have hle : (∑ u : V, ∑ v : V, if NonEdge D₂ u v then w u * w v else 0) ≤
        ∑ u : V, ∑ v : V, if NonEdge D₁ u v then w u * w v else 0 :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
        by_cases h : NonEdge D₂ u v
        · have h1' : NonEdge D₁ u v := ⟨h.1, fun a => h.2.1 (hsub _ _ a), fun a => h.2.2 (hsub _ _ a)⟩
          rw [ite_eq_left h, ite_eq_left h1']
        · rw [ite_eq_right h]
          split_ifs; exact mul_nonneg (hw u) (hw v); exact le_rfl
    linarith
  linarith [h₂ w hw]

/-- Arc-deletion closure for `HasWeightedLoadFloor` (for any `q ≥ 0`). -/
theorem hasWeightedLoadFloor_of_subdigraph {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℝ} (hq : 0 ≤ q) {D₁ D₂ : Digraph V} (hsub : Subdigraph D₁ D₂)
    (h₂ : HasWeightedLoadFloor q D₂) : HasWeightedLoadFloor q D₁ := by
  intro w hw hw_pos
  obtain ⟨i, hi_pos, hi_le⟩ := h₂ w hw hw_pos
  refine ⟨i, hi_pos, ?_⟩
  have hout : outMass D₁ w i ≤ outMass D₂ w i :=
    mass_mono hw fun u hu => mem_outNbhd.2 (hsub i u (mem_outNbhd.1 hu))
  nlinarith

/-- Lexicographic substitution closure for `HasWeightedLoadFloor` (for any `q : ℝ`). -/
theorem hasWeightedLoadFloor_lex {I : Type*} [Fintype I] [DecidableEq I]
    {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {q : ℝ} {B : Digraph I} {F : ∀ i : I, Digraph (V i)}
    (hB : HasWeightedLoadFloor q B) (hF : ∀ i : I, HasWeightedLoadFloor q (F i)) :
    HasWeightedLoadFloor q (lexDigraph B F) := by
  intro w hw hw_pos
  let W : I → ℝ := fun i => ∑ x : V i, w ⟨i, x⟩
  have hW_nn : ∀ i : I, 0 ≤ W i := fun i => Finset.sum_nonneg fun x _ => hw ⟨i, x⟩
  have hW_sum : ∑ i : I, W i = ∑ p : Σ i : I, V i, w p := (Fintype.sum_sigma w).symm
  obtain ⟨i₀, hi₀_pos, hi₀_le⟩ := hB W hW_nn (by linarith)
  obtain ⟨x₀, hx₀_pos, hx₀_le⟩ := hF i₀ (fun x => w ⟨i₀, x⟩) (fun x => hw ⟨i₀, x⟩) hi₀_pos
  refine ⟨⟨i₀, x₀⟩, hx₀_pos, ?_⟩
  have hout_lex : outMass (lexDigraph B F) w ⟨i₀, x₀⟩ =
      outMass (F i₀) (fun x => w ⟨i₀, x⟩) x₀ + outMass B W i₀ := by
    have hO : outNbhd (lexDigraph B F) ⟨i₀, x₀⟩ =
        Finset.univ.filter (fun p : Σ i : I, V i => (lexDigraph B F).adj ⟨i₀, x₀⟩ p) := by
      ext p; simp
    unfold outMass mass
    rw [hO, Finset.sum_filter, Fintype.sum_sigma]
    have hsplit : (∑ i : I, ∑ y : V i, if (lexDigraph B F).adj ⟨i₀, x₀⟩ ⟨i, y⟩ then w ⟨i, y⟩ else 0) =
        (∑ y : V i₀, if (F i₀).adj x₀ y then w ⟨i₀, y⟩ else 0) +
        (∑ i : I, if B.adj i₀ i then W i else 0) := by
      have hterm : ∀ i : I,
          (∑ y : V i, if (lexDigraph B F).adj ⟨i₀, x₀⟩ ⟨i, y⟩ then w ⟨i, y⟩ else 0) =
          (if i = i₀ then ∑ y : V i₀, if (F i₀).adj x₀ y then w ⟨i₀, y⟩ else 0 else 0) +
          (if B.adj i₀ i then W i else 0) := fun i => by
        by_cases hi : i = i₀
        · subst hi
          have hnoB : ¬ B.adj i i := B.loopless i
          rw [ite_eq_left rfl, ite_eq_right hnoB, add_zero]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hiff : (lexDigraph B F).adj ⟨i, x₀⟩ ⟨i, y⟩ ↔ (F i).adj x₀ y := by
            simp [lexDigraph, hnoB]
          simp [hiff]
        · rw [ite_eq_right hi, zero_add]
          by_cases hBi : B.adj i₀ i
          · rw [ite_eq_left hBi]
            have hiff : ∀ y : V i, (lexDigraph B F).adj ⟨i₀, x₀⟩ ⟨i, y⟩ := fun _ => Or.inl hBi
            simp only [hiff, ↓reduceIte]; rfl
          · rw [ite_eq_right hBi]
            refine Finset.sum_eq_zero fun y _ => ?_
            have hno : ¬ (lexDigraph B F).adj ⟨i₀, x₀⟩ ⟨i, y⟩ := by
              rintro (h | ⟨heq, _⟩)
              · exact hBi h
              · exact hi heq.symm
            rw [ite_eq_right hno]
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib]
      simp
    rw [hsplit]
    congr 1
    · have hOF : outNbhd (F i₀) x₀ = Finset.univ.filter (fun y => (F i₀).adj x₀ y) := by ext y; simp
      rw [hOF, Finset.sum_filter]
    · have hOB : outNbhd B i₀ = Finset.univ.filter (fun i => B.adj i₀ i) := by ext i; simp
      rw [hOB, Finset.sum_filter]
  rw [hout_lex, ← hW_sum]
  nlinarith

/-- Lexicographic substitution closure for `HasWeightedHalfFAS`. -/
theorem hasWeightedHalfFAS_lex {I : Type*} [Fintype I] [DecidableEq I]
    {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {B : Digraph I} {F : ∀ i : I, Digraph (V i)}
    (hB : HasWeightedHalfFAS B) (hF : ∀ i : I, HasWeightedHalfFAS (F i)) :
    HasWeightedHalfFAS (lexDigraph B F) := by
  intro w hw
  let W : I → ℝ := fun i => ∑ x : V i, w ⟨i, x⟩
  have hW_nn : ∀ i : I, 0 ≤ W i := fun i => Finset.sum_nonneg fun x _ => hw ⟨i, x⟩
  obtain ⟨σB, hσB⟩ := (fasWeight_eq_min_backArcWeight (D := B)
    (c := fun i j => W i * W j) (fun i j => mul_nonneg (hW_nn i) (hW_nn j))).2
  have hexF : ∀ i : I, ∃ σi : V i ≃ Fin (Fintype.card (V i)),
      backArcWeight (F i) σi (fun x y => w ⟨i, x⟩ * w ⟨i, y⟩) =
        weightedFAS (F i) (fun x => w ⟨i, x⟩) :=
    fun i => (fasWeight_eq_min_backArcWeight (D := F i)
      (c := fun x y => w ⟨i, x⟩ * w ⟨i, y⟩) (fun x y => mul_nonneg (hw ⟨i, x⟩) (hw ⟨i, y⟩))).2
  choose σF hσF using hexF
  -- Construct the block-lexicographic feedback arc set `E_back` of `lexDigraph B F`.
  let E_back : Finset ((Σ i : I, V i) × (Σ i : I, V i)) :=
    Finset.univ.filter fun e =>
      (e.1.1, e.2.1) ∈ backArcs B σB ∨
      ∃ h : e.1.1 = e.2.1, (h ▸ e.1.2, e.2.2) ∈ backArcs (F e.2.1) (σF e.2.1)
  have hE_fas : IsFeedbackArcSet (lexDigraph B F) E_back := by
    let M : ℕ := Finset.univ.sup fun i : I => Fintype.card (V i)
    let rk : (Σ i : I, V i) → ℕ := fun p => (σB p.1).val * (M + 1) + (σF p.1 p.2).val
    refine isAcyclic_of_strictOrder rk fun u v huv => ?_
    rcases huv with ⟨hadj, hnotE⟩
    have hnot : ¬ ((u.1, v.1) ∈ backArcs B σB ∨
        ∃ h : u.1 = v.1, (h ▸ u.2, v.2) ∈ backArcs (F v.1) (σF v.1)) := by
      simpa [E_back] using hnotE
    rcases hadj with hBu | ⟨heq, hFu⟩
    · have hne : u.1 ≠ v.1 := fun h => B.loopless u.1 (h ▸ hBu)
      have hne_rk : (σB u.1).val ≠ (σB v.1).val := fun h => hne (σB.injective (Fin.ext h))
      have hnot_lt : ¬ (σB v.1).val < (σB u.1).val := fun hlt =>
        hnot (Or.inl (mem_backArcs.2 ⟨hBu, hlt⟩))
      have hlt : (σB u.1).val < (σB v.1).val := by omega
      have huM : (σF u.1 u.2).val < M + 1 := by
        have h1 : (σF u.1 u.2).val < Fintype.card (V u.1) := (σF u.1 u.2).isLt
        have h2 : Fintype.card (V u.1) ≤ M := Finset.le_sup (f := fun i => Fintype.card (V i)) (Finset.mem_univ u.1)
        omega
      dsimp only [rk]
      have hmul : ((σB u.1).val + 1) * (M + 1) ≤ (σB v.1).val * (M + 1) :=
        Nat.mul_le_mul_right (M + 1) hlt
      nlinarith
    · rcases u with ⟨i, x⟩
      rcases v with ⟨j, y⟩
      dsimp only at heq hFu hnot ⊢
      subst heq
      have hne : x ≠ y := fun h => (F i).loopless x (h ▸ hFu)
      have hne_rk : (σF i x).val ≠ (σF i y).val := fun h => hne ((σF i).injective (Fin.ext h))
      have hnot_lt : ¬ (σF i y).val < (σF i x).val := fun hlt =>
        hnot (Or.inr ⟨rfl, mem_backArcs.2 ⟨hFu, hlt⟩⟩)
      dsimp only [rk]
      omega
  -- Exact weight of `E_back`: equals `backArcWeight B σB (W ⊗ W) + ∑ i, backArcWeight (F i) (σF i)`.
  have hE_wt : arcWeightSum E_back (fun u v => w u * w v) =
      backArcWeight B σB (fun i j => W i * W j) +
      ∑ i : I, backArcWeight (F i) (σF i) (fun x y => w ⟨i, x⟩ * w ⟨i, y⟩) := by
    unfold arcWeightSum backArcWeight arcWeightSum
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_sigma]
    have hsplit : ∀ i : I,
        (∑ x : V i, ∑ j : I, ∑ y : V j,
          if (i, j) ∈ backArcs B σB ∨ ∃ h : i = j, (h ▸ x, y) ∈ backArcs (F j) (σF j)
          then w ⟨i, x⟩ * w ⟨j, y⟩ else 0) =
        (∑ j : I, if (i, j) ∈ backArcs B σB then W i * W j else 0) +
        (∑ x : V i, ∑ y : V i, if (x, y) ∈ backArcs (F i) (σF i) then w ⟨i, x⟩ * w ⟨i, y⟩ else 0) := by
      intro i
      have hsw : (∑ x : V i, ∑ j : I, ∑ y : V j,
            if (i, j) ∈ backArcs B σB ∨ ∃ h : i = j, (h ▸ x, y) ∈ backArcs (F j) (σF j)
            then w ⟨i, x⟩ * w ⟨j, y⟩ else 0) =
          ∑ j : I, ∑ x : V i, ∑ y : V j,
            if (i, j) ∈ backArcs B σB ∨ ∃ h : i = j, (h ▸ x, y) ∈ backArcs (F j) (σF j)
            then w ⟨i, x⟩ * w ⟨j, y⟩ else 0 := Finset.sum_comm
      rw [hsw]
      have hpt : ∀ j : I,
          (∑ x : V i, ∑ y : V j,
            if (i, j) ∈ backArcs B σB ∨ ∃ h : i = j, (h ▸ x, y) ∈ backArcs (F j) (σF j)
            then w ⟨i, x⟩ * w ⟨j, y⟩ else 0) =
          (if (i, j) ∈ backArcs B σB then W i * W j else 0) +
          (if j = i then ∑ x : V i, ∑ y : V i, if (x, y) ∈ backArcs (F i) (σF i) then w ⟨i, x⟩ * w ⟨i, y⟩ else 0 else 0) := by
        intro j
        by_cases hji : j = i
        · subst hji
          have hnoB : (j, j) ∉ backArcs B σB := fun h => B.loopless j (mem_backArcs.1 h).1
          rw [ite_eq_right hnoB, ite_eq_left rfl, zero_add]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp [hnoB]
        · rw [ite_eq_right hji, add_zero]
          by_cases hBmem : (i, j) ∈ backArcs B σB
          · rw [ite_eq_left hBmem]
            simp only [hBmem, true_or, ↓reduceIte]
            dsimp only [W]
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
          · rw [ite_eq_right hBmem]
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
            have hno : ¬ ((i, j) ∈ backArcs B σB ∨ ∃ h : i = j, (h ▸ x, y) ∈ backArcs (F j) (σF j)) := by
              rintro (h | ⟨heq, _⟩)
              · exact hBmem h
              · exact hji heq.symm
            rw [ite_eq_right hno]
      rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib]
      simp
    rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib]
    congr 1
    · have h1 : (∑ e ∈ backArcs B σB, W e.1 * W e.2) =
          ∑ i : I, ∑ j : I, if (i, j) ∈ backArcs B σB then W i * W j else 0 := by
        have hfilt : backArcs B σB = Finset.univ.filter (fun e : I × I => e ∈ backArcs B σB) := by ext e; simp
        calc (∑ e ∈ backArcs B σB, W e.1 * W e.2)
            = ∑ e ∈ Finset.univ.filter (fun e : I × I => e ∈ backArcs B σB), W e.1 * W e.2 := by rw [← hfilt]
          _ = ∑ e : I × I, if e ∈ backArcs B σB then W e.1 * W e.2 else 0 := Finset.sum_filter _ _
          _ = ∑ i : I, ∑ j : I, if (i, j) ∈ backArcs B σB then W i * W j else 0 := Fintype.sum_prod_type _
      rw [h1]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hfilt : backArcs (F i) (σF i) = Finset.univ.filter (fun e : V i × V i => e ∈ backArcs (F i) (σF i)) := by
        ext e; simp
      symm
      calc (∑ e ∈ backArcs (F i) (σF i), w ⟨i, e.1⟩ * w ⟨i, e.2⟩)
          = ∑ e ∈ Finset.univ.filter (fun e : V i × V i => e ∈ backArcs (F i) (σF i)),
              w ⟨i, e.1⟩ * w ⟨i, e.2⟩ := by rw [← hfilt]
        _ = ∑ e : V i × V i, if e ∈ backArcs (F i) (σF i) then w ⟨i, e.1⟩ * w ⟨i, e.2⟩ else 0 :=
            Finset.sum_filter _ _
        _ = ∑ x : V i, ∑ y : V i, if (x, y) ∈ backArcs (F i) (σF i) then w ⟨i, x⟩ * w ⟨i, y⟩ else 0 :=
            Fintype.sum_prod_type _
  -- Exact non-edge weight decomposition of `lexDigraph B F`.
  have hNE_eq : nonEdgeWeight (lexDigraph B F) w =
      nonEdgeWeight B W + ∑ i : I, nonEdgeWeight (F i) (fun x => w ⟨i, x⟩) := by
    have h1 := two_mul_nonEdgeWeight (lexDigraph B F) w
    have h2 := two_mul_nonEdgeWeight B W
    have h3 : ∀ i : I, 2 * nonEdgeWeight (F i) (fun x => w ⟨i, x⟩) =
        ∑ x : V i, ∑ y : V i, if NonEdge (F i) x y then w ⟨i, x⟩ * w ⟨i, y⟩ else 0 :=
      fun i => two_mul_nonEdgeWeight (F i) (fun x => w ⟨i, x⟩)
    have hsum : (∑ u : Σ i : I, V i, ∑ v : Σ i : I, V i, if NonEdge (lexDigraph B F) u v then w u * w v else 0) =
        (∑ i : I, ∑ j : I, if NonEdge B i j then W i * W j else 0) +
        ∑ i : I, ∑ x : V i, ∑ y : V i, if NonEdge (F i) x y then w ⟨i, x⟩ * w ⟨i, y⟩ else 0 := by
      simp_rw [Fintype.sum_sigma]
      have hpt : ∀ i : I,
          (∑ x : V i, ∑ j : I, ∑ y : V j, if NonEdge (lexDigraph B F) ⟨i, x⟩ ⟨j, y⟩ then w ⟨i, x⟩ * w ⟨j, y⟩ else 0) =
          (∑ j : I, if NonEdge B i j then W i * W j else 0) +
          (∑ x : V i, ∑ y : V i, if NonEdge (F i) x y then w ⟨i, x⟩ * w ⟨i, y⟩ else 0) := by
        intro i
        rw [Finset.sum_comm]
        have hinner : ∀ j : I,
            (∑ x : V i, ∑ y : V j, if NonEdge (lexDigraph B F) ⟨i, x⟩ ⟨j, y⟩ then w ⟨i, x⟩ * w ⟨j, y⟩ else 0) =
            (if NonEdge B i j then W i * W j else 0) +
            (if j = i then ∑ x : V i, ∑ y : V i, if NonEdge (F i) x y then w ⟨i, x⟩ * w ⟨i, y⟩ else 0 else 0) := by
          intro j
          by_cases hji : j = i
          · subst hji
            have hnoB : ¬ NonEdge B j j := fun h => h.1 rfl
            rw [ite_eq_right hnoB, ite_eq_left rfl, zero_add]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            have hiff : NonEdge (lexDigraph B F) ⟨j, x⟩ ⟨j, y⟩ ↔ NonEdge (F j) x y := by
              unfold NonEdge lexDigraph
              simp [B.loopless j]
            simp [hiff]
          · rw [ite_eq_right hji, add_zero]
            have hiff : ∀ (x : V i) (y : V j), NonEdge (lexDigraph B F) ⟨i, x⟩ ⟨j, y⟩ ↔ NonEdge B i j := by
              intro x y
              unfold NonEdge lexDigraph
              constructor
              · rintro ⟨_, h1', h2'⟩
                exact ⟨Ne.symm hji, fun h => h1' (Or.inl h), fun h => h2' (Or.inl h)⟩
              · rintro ⟨_, h1', h2'⟩
                refine ⟨fun h => hji (congrArg Sigma.fst h).symm, ?_, ?_⟩
                · rintro (h | ⟨heq, _⟩)
                  · exact h1' h
                  · exact hji heq.symm
                · rintro (h | ⟨heq, _⟩)
                  · exact h2' h
                  · exact hji heq
            by_cases hneB : NonEdge B i j
            · rw [ite_eq_left hneB]
              have htrue : ∀ (x : V i) (y : V j), NonEdge (lexDigraph B F) ⟨i, x⟩ ⟨j, y⟩ :=
                fun x y => (hiff x y).2 hneB
              simp only [htrue, ↓reduceIte]
              dsimp only [W]
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
            · rw [ite_eq_right hneB]
              refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
              rw [ite_eq_right (fun h => hneB ((hiff x y).1 h))]
        rw [Finset.sum_congr rfl fun j _ => hinner j, Finset.sum_add_distrib]
        simp
      rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib]
    have h3sum : 2 * ∑ i : I, nonEdgeWeight (F i) (fun x => w ⟨i, x⟩) =
        ∑ i : I, ∑ x : V i, ∑ y : V i, if NonEdge (F i) x y then w ⟨i, x⟩ * w ⟨i, y⟩ else 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => h3 i
    linarith
  have hfas_le : weightedFAS (lexDigraph B F) w ≤ arcWeightSum E_back (fun u v => w u * w v) :=
    fasWeight_le_of_isFeedbackArcSet hE_fas
  have hB_half := hB W hW_nn
  have hF_half : 2 * ∑ i : I, weightedFAS (F i) (fun x => w ⟨i, x⟩) ≤
      ∑ i : I, nonEdgeWeight (F i) (fun x => w ⟨i, x⟩) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hF i (fun x => w ⟨i, x⟩) (fun x => hw ⟨i, x⟩)
  have hσF_sum : ∑ i : I, backArcWeight (F i) (σF i) (fun x y => w ⟨i, x⟩ * w ⟨i, y⟩) =
      ∑ i : I, weightedFAS (F i) (fun x => w ⟨i, x⟩) :=
    Finset.sum_congr rfl fun i _ => hσF i
  linarith

end SubstitutionAndDeletionClosure

/-! ### 6E: Stationary `U_2` Bridges, Non-Edge `LovaszTheta` Lower Bound, `dirCycle4` Exactness, & `I(7, 2)` Obstruction Witness -/

section StationaryLovaszObstructions

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Universal `19/15` Stationary `U_2` Bridge (from `15 β_w ≤ 11 γ_w`):**
For EVERY nonempty finite `QFree(3)` digraph with positive weights `x > 0`, nonempty out-neighborhoods,
and stationary probability `π` of `weightBiasedMarkov D x`, there exists a linear ordering `σ` with
`15 * backArcWeight D σ (m ⊗ m) ≤ 11 * nonEdgeWeight D m` and
`(19 / 15) * nonEdgeWeight D m - fwdArcWeight D σ (m ⊗ m) + V_0 ≤ powerScore D x h 2`. -/
theorem exponent_two_nonedge_sos_via_fifteen_eleven [Nonempty V] {D : Digraph V} (hQ : QFree D 3)
    {x π : V → ℝ} (hx : ∀ i, 0 < x i) (hO : ∀ i, (outNbhd D i).Nonempty)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let m := dualProb π s
    let h := normPotential π x s
    ∃ σ : V ≃ Fin (Fintype.card V),
      15 * backArcWeight D σ (fun u v => m u * m v) ≤ 11 * nonEdgeWeight D m ∧
      (19 / 15 : ℝ) * nonEdgeWeight D m - fwdArcWeight D σ (fun u v => m u * m v) +
        (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, if NonEdge D i j then x i * x j * (h i - h j) ^ 2 else 0) ≤
        powerScore D x h 2 := by
  dsimp only
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  let s := outMass D x
  let m := dualProb π s
  let h := normPotential π x s
  have hs_pos : ∀ i, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hm_nn : ∀ i, 0 ≤ m i := fun i => le_of_lt (dualProb_pos hπ_pos hs_pos i)
  have hm_sum : ∑ i : V, m i = 1 := dualProb_sum_eq_one hπ_pos hs_pos
  obtain ⟨σ, hσ⟩ := (fasWeight_eq_min_backArcWeight (D := D)
    (fun u v => mul_nonneg (hm_nn u) (hm_nn v))).2
  have h15 := qFree3_fifteen_mul_weightedFAS_le_eleven_mul_nonEdgeWeight hQ hm_nn
  have hC := stationaryQuad_sub_one_eq_fwd_add_back_sub_two_nonEdge hOr σ hm_sum
  have hsos := exponent_two_nonedge_sos hOr hx hO hπ_pos hPπ
  exact ⟨σ, by linarith, by linarith⟩

/-- **Sharp `3/2` Stationary `U_2` Bridge under `ParallelNoShortPath` (including `UniqueSquare`):** -/
theorem exponent_two_nonedge_sos_via_parallelNoShortPath [Nonempty V] {D : Digraph V}
    (hQ : QFree D 3) (hP : ParallelNoShortPath D)
    {x π : V → ℝ} (hx : ∀ i, 0 < x i) (hO : ∀ i, (outNbhd D i).Nonempty)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let m := dualProb π s
    let h := normPotential π x s
    ∃ σ : V ≃ Fin (Fintype.card V),
      2 * backArcWeight D σ (fun u v => m u * m v) ≤ nonEdgeWeight D m ∧
      (3 / 2 : ℝ) * nonEdgeWeight D m - fwdArcWeight D σ (fun u v => m u * m v) +
        (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, if NonEdge D i j then x i * x j * (h i - h j) ^ 2 else 0) ≤
        powerScore D x h 2 := by
  dsimp only
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  let s := outMass D x
  let m := dualProb π s
  let h := normPotential π x s
  have hs_pos : ∀ i, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hm_nn : ∀ i, 0 ≤ m i := fun i => le_of_lt (dualProb_pos hπ_pos hs_pos i)
  have hm_sum : ∑ i : V, m i = 1 := dualProb_sum_eq_one hπ_pos hs_pos
  obtain ⟨σ, hσ⟩ := (fasWeight_eq_min_backArcWeight (D := D)
    (fun u v => mul_nonneg (hm_nn u) (hm_nn v))).2
  have hhalf := parallelNoShortPath_two_mul_weightedFAS_le_nonEdgeWeight hQ hP hm_nn
  have hC := stationaryQuad_sub_one_eq_fwd_add_back_sub_two_nonEdge hOr σ hm_sum
  have hsos := exponent_two_nonedge_sos hOr hx hO hπ_pos hPπ
  exact ⟨σ, by linarith, by linarith⟩

/-- Simple graph whose edges are precisely the unordered non-edges of `D`. -/
def nonEdgeGraph (D : Digraph V) : SimpleGraph V where
  Adj u v := NonEdge D u v
  symm := ⟨fun _ _ h => nonEdge_symm.1 h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Non-Edge `LovaszTheta` Arc-Mass Ceiling:**
For every nonempty finite oriented digraph `D` and probability distribution `m ≥ 0` (`∑ m = 1`),
`arcMass D m ≤ (1 - 1 / lovaszTheta (nonEdgeGraph D)) / 2`. -/
theorem arcMass_le_lovaszTheta_nonEdgeGraph [Nonempty V] {D : Digraph V} (hOr : IsOriented D)
    {m : V → ℝ} (hm_nn : ∀ i : V, 0 ≤ m i) (hm_sum : ∑ i : V, m i = 1) :
    arcMass D m ≤ (1 - 1 / lovaszTheta (nonEdgeGraph D)) / 2 := by
  let N := nonEdgeGraph D
  set α : ℕ := IndependentSets.indepNum N
  have hα_pos : 1 ≤ α := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsing : ({v₀} : Finset V).card ≤ α :=
      IndependentSets.card_le_indepNum fun u hu v hv => by
        rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv]
        exact N.loopless.irrefl v₀
    simpa using hsing
  have hcf : (Nᶜ).CliqueFree (α + 1) := by
    intro S ⟨hS_cl, hS_card⟩
    have hS_ind : ∀ u ∈ S, ∀ v ∈ S, ¬ N.Adj u v := by
      intro u hu v hv hadj
      have hne : u ≠ v := N.ne_of_adj hadj
      exact (hS_cl hu hv hne).2 hadj
    have hle : S.card ≤ α := IndependentSets.card_le_indepNum hS_ind
    omega
  have hms := motzkin_straus_cliqueFree hα_pos hcf hm_nn hm_sum
  have h2arc : ∑ i : V, ∑ j : V, (if (Nᶜ).Adj i j then m i * m j else 0) = 2 * arcMass D m := by
    have hpt : ∀ i j : V, (if (Nᶜ).Adj i j then m i * m j else 0) =
        (if D.adj i j then m i * m j else 0) + (if D.adj j i then m i * m j else 0) := fun i j => by
      by_cases hij : D.adj i j
      · have hne : i ≠ j := fun h => D.loopless i (h ▸ hij)
        have hji : ¬ D.adj j i := hOr i j hij
        have hNc : (Nᶜ).Adj i j := ⟨hne, fun h => h.2.1 hij⟩
        simp [hNc, hij, hji]
      · by_cases hji : D.adj j i
        · have hne : i ≠ j := fun h => D.loopless i (h ▸ hji)
          have hNc : (Nᶜ).Adj i j := ⟨hne, fun h => h.2.2 hji⟩
          simp [hNc, hij, hji]
        · have hNc : ¬ (Nᶜ).Adj i j := by
            intro ⟨hne, hno⟩
            exact hno ⟨hne, hij, hji⟩
          simp [hNc, hij, hji]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j]
    simp_rw [Finset.sum_add_distrib]
    have hsw : (∑ i : V, ∑ j : V, if D.adj j i then m i * m j else 0) = arcMass D m := by
      rw [Finset.sum_comm]
      unfold arcMass
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    unfold arcMass at hsw ⊢
    linarith
  have hα_le_t : (α : ℝ) ≤ lovaszTheta N := indepNum_le_lovaszTheta N
  have hα_rpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 0 < α)
  have ht_pos : 0 < lovaszTheta N := lt_of_lt_of_le hα_rpos hα_le_t
  have hinv : 1 / lovaszTheta N ≤ 1 / (α : ℝ) := by
    rw [div_le_div_iff₀ ht_pos hα_rpos]; linarith
  have h2arc_le : 2 * arcMass D m ≤ 1 - 1 / (α : ℝ) := by
    rw [← h2arc]
    convert hms using 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      by_cases h : (Nᶜ).Adj i j <;> simp [h]
  change arcMass D m ≤ (1 - 1 / lovaszTheta N) / 2
  linarith

/-- **Non-Edge `LovaszTheta` Lower Bound on Stationary `U_2`:**
For every nonempty finite oriented digraph `D` with positive `x > 0`, nonempty out-neighborhoods,
and stationary probability `π`, setting `m = dualProb π s`, `h = normPotential π x s`,
`V_0 = (1 / 2) ∑_{nonedge} x_i x_j (h_i - h_j)^2`, and `t = lovaszTheta (nonEdgeGraph D)`:
`V_0 - ∑ i, (m i)^2 + (3 - t) / (2 * t) ≤ powerScore D x h 2`. -/
theorem exponent_two_nonedge_lovaszTheta_bound [Nonempty V] {D : Digraph V} (hOr : IsOriented D)
    {x π : V → ℝ} (hx : ∀ i, 0 < x i) (hO : ∀ i, (outNbhd D i).Nonempty)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let m := dualProb π s
    let h := normPotential π x s
    let t := lovaszTheta (nonEdgeGraph D)
    let V0 := (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, if NonEdge D i j then x i * x j * (h i - h j) ^ 2 else 0
    V0 - (∑ i : V, (m i) ^ 2) + (3 - t) / (2 * t) ≤ powerScore D x h 2 := by
  dsimp only
  let s := outMass D x
  let m := dualProb π s
  let h := normPotential π x s
  let t := lovaszTheta (nonEdgeGraph D)
  have hs_pos : ∀ i, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hm_nn : ∀ i, 0 ≤ m i := fun i => le_of_lt (dualProb_pos hπ_pos hs_pos i)
  have hm_sum : ∑ i : V, m i = 1 := dualProb_sum_eq_one hπ_pos hs_pos
  have harc_le := arcMass_le_lovaszTheta_nonEdgeGraph hOr hm_nn hm_sum
  have hC_eq : stationaryQuad D 3 m = (∑ i : V, (m i) ^ 2) + 3 * arcMass D m := by
    unfold stationaryQuad arcMass
    have hpt : ∀ i j : V, m i * loadMatrix D 3 i j * m j =
        (if i = j then (m i) ^ 2 else 0) + 3 * (if D.adj i j then m i * m j else 0) := fun i j => by
      rw [loadMatrix_apply]
      by_cases hij : i = j
      · subst hij; simp [D.loopless i, sq]
      · by_cases hadj : D.adj i j
        · simp [hij, hadj]; ring
        · simp [hij, hadj]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by simp
  have hsos := exponent_two_nonedge_sos hOr hx hO hπ_pos hPπ
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (one_le_lovaszTheta (nonEdgeGraph D))
  have halg : 1 - 3 * ((1 - 1 / t) / 2) = (3 - t) / (2 * t) := by
    field_simp [ht_pos.ne']; ring
  linarith

/-- **Exactness of the Non-Edge `LovaszTheta` Bound on `dirCycle4`:**
`lovaszTheta (nonEdgeGraph dirCycle4) = 2`, and on the uniform exact load `x = π = 1 / 4`,
the Lovász lower bound attains `0 = U_2` with zero slack. -/
theorem dirCycle4_lovaszTheta_nonEdgeGraph_exact :
    lovaszTheta (nonEdgeGraph dirCycle4) = 2 ∧
    let x : Fin 4 → ℝ := fun _ => 1 / 4
    let π : Fin 4 → ℝ := fun _ => 1 / 4
    let s := outMass dirCycle4 x
    let m := dualProb π s
    let h := normPotential π x s
    let t := lovaszTheta (nonEdgeGraph dirCycle4)
    let V0 := (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4,
      if NonEdge dirCycle4 i j then x i * x j * (h i - h j) ^ 2 else 0
    V0 - (∑ i : Fin 4, (m i) ^ 2) + (3 - t) / (2 * t) = powerScore dirCycle4 x h 2 ∧
    powerScore dirCycle4 x h 2 = 0 := by
  have ht_eq : lovaszTheta (nonEdgeGraph dirCycle4) = 2 := by
    apply le_antisymm
    · -- Upper bound: clique cover `{0, 2}, {1, 3}` of size 2.
      have hcc : cliqueCover (nonEdgeGraph dirCycle4) ≤ 2 := by
        let C : Fin 2 → Finset (Fin 4) := fun r => if r.val = 0 then {0, 2} else {1, 3}
        refine Nat.sInf_le ⟨C, fun r => ?_, fun v => ?_⟩
        · fin_cases r <;> intro u hu v hv huv
          · simp only [C, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact (huv rfl).elim
            · exact ⟨by decide, by simp [dirCycle4], by simp [dirCycle4]⟩
            · exact ⟨by decide, by simp [dirCycle4], by simp [dirCycle4]⟩
            · exact (huv rfl).elim
          · simp only [C, one_ne_zero, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact (huv rfl).elim
            · exact ⟨by decide, by simp [dirCycle4], by simp [dirCycle4]⟩
            · exact ⟨by decide, by simp [dirCycle4], by simp [dirCycle4]⟩
            · exact (huv rfl).elim
        · fin_cases v
          · exact ⟨0, by simp [C]⟩
          · exact ⟨1, by simp [C]⟩
          · exact ⟨0, by simp [C]⟩
          · exact ⟨1, by simp [C]⟩
      have hle := lovaszTheta_le_cliqueCover (nonEdgeGraph dirCycle4)
      have hcc_r : (cliqueCover (nonEdgeGraph dirCycle4) : ℝ) ≤ 2 := by exact_mod_cast hcc
      linarith
    · -- Lower bound: independent set `{0, 1}` of size 2 in `nonEdgeGraph dirCycle4`.
      have hind : 2 ≤ IndependentSets.indepNum (nonEdgeGraph dirCycle4) := by
        have hle := IndependentSets.card_le_indepNum (G := nonEdgeGraph dirCycle4)
          (I := {(0 : Fin 4), 1}) (fun u hu v hv => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact (nonEdgeGraph dirCycle4).loopless.irrefl 0
            · intro h; exact h.2.1 (by simp [dirCycle4])
            · intro h; exact h.2.2 (by simp [dirCycle4])
            · exact (nonEdgeGraph dirCycle4).loopless.irrefl 1)
        have hc : ({(0 : Fin 4), 1} : Finset (Fin 4)).card = 2 := Finset.card_pair (by decide)
        omega
      have hge := indepNum_le_lovaszTheta (nonEdgeGraph dirCycle4)
      have hind_r : (2 : ℝ) ≤ (IndependentSets.indepNum (nonEdgeGraph dirCycle4) : ℝ) := by
        exact_mod_cast hind
      linarith
  refine ⟨ht_eq, ?_⟩
  dsimp only
  let x : Fin 4 → ℝ := fun _ => 1 / 4
  let π : Fin 4 → ℝ := fun _ => 1 / 4
  have hs_val : ∀ i : Fin 4, outMass dirCycle4 x i = 1 / 4 := fun i => by
    unfold outMass mass
    have hset : outNbhd dirCycle4 i = {i + 1} := by
      ext j; simp only [mem_outNbhd, Finset.mem_singleton, dirCycle4]
      fin_cases i <;> fin_cases j <;> decide
    rw [hset, Finset.sum_singleton]
  have hr_val : ∀ i : Fin 4, nonMass dirCycle4 x i = 1 / 4 := fun i => by
    unfold nonMass mass
    have hset : nonNbhd dirCycle4 i = {i + 2} := by
      ext j; simp only [mem_nonNbhd, NonEdge, Finset.mem_singleton, dirCycle4]
      fin_cases i <;> fin_cases j <;> decide
    rw [hset, Finset.sum_singleton]
  have hm_val : ∀ i : Fin 4, dualProb π (outMass dirCycle4 x) i = 1 / 4 := fun i => by
    unfold dualProb dualLambda dualMeasure
    simp only [hs_val, π, Fin.sum_univ_four]
    norm_num
  have hh_val : ∀ i : Fin 4, normPotential π x (outMass dirCycle4 x) i = 1 := fun i => by
    unfold normPotential; rw [hm_val i]; dsimp only [x]; norm_num
  have hU2 : powerScore dirCycle4 x (normPotential π x (outMass dirCycle4 x)) 2 = 0 := by
    unfold powerScore
    exact Finset.sum_eq_zero fun i _ => by rw [hr_val i, hs_val i]; ring
  have hV0 : (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4,
      (if NonEdge dirCycle4 i j then x i * x j *
        (normPotential π x (outMass dirCycle4 x) i - normPotential π x (outMass dirCycle4 x) j) ^ 2 else 0) = 0 := by
    have h0 : (∑ i : Fin 4, ∑ j : Fin 4, if NonEdge dirCycle4 i j then x i * x j *
        (normPotential π x (outMass dirCycle4 x) i - normPotential π x (outMass dirCycle4 x) j) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hh_val i, hh_val j]; simp
    rw [h0, mul_zero]
  have hmsq : ∑ i : Fin 4, (dualProb π (outMass dirCycle4 x) i) ^ 2 = 1 / 4 := by
    simp only [hm_val, Fin.sum_univ_four]; norm_num
  rw [hV0, hmsq, ht_eq, hU2]
  constructor <;> norm_num

/-- **Certified Obstruction on `I(7, 2)` (`cyclicIntervalDigraph 7 2`):**
The 7-vertex cyclic interval digraph with jumps `{1, 2} mod 7` is `QFree(3)` and admits the uniform
exact load `x = π = m = 1 / 7` with `U_2 = 0` and `V_0 = 0`, yet:
1. `nonEdgeCount = 7` (`nonEdgeWeight m = 1 / 7`), `fasNum = 3` (`weightedFAS m = 3 / 49`),
   and every minimum-backward ordering `σ` has `fwdArcWeight = 11 / 49`, so even the sharp half-bound
   relaxation `(3 / 2) * γ_m - F + V_0 = -1 / 98 < 0`;
2. `3 ≤ lovaszTheta (nonEdgeGraph I(7, 2))`, so the non-edge Lovász lower bound
   `V_0 - ∑ m_i^2 + (3 - t) / (2 * t) ≤ -1 / 7 < 0`. -/
theorem cyclicInterval72_obstruction :
    let D7 := cyclicIntervalDigraph 7 2
    let x : Fin 7 → ℝ := fun _ => 1 / 7
    let π : Fin 7 → ℝ := fun _ => 1 / 7
    let s := outMass D7 x
    let m := dualProb π s
    let h := normPotential π x s
    let t := lovaszTheta (nonEdgeGraph D7)
    let V0 := (1 / 2 : ℝ) * ∑ i : Fin 7, ∑ j : Fin 7,
      if NonEdge D7 i j then x i * x j * (h i - h j) ^ 2 else 0
    QFree D7 3 ∧
    loadMatrix D7 3 *ᵥ x = (fun _ => 1) ∧
    (weightBiasedMarkov D7 x)ᵀ *ᵥ π = π ∧
    powerScore D7 x h 2 = 0 ∧
    nonEdgeCount D7 = 7 ∧
    fasNum D7 = 3 ∧
    (∀ σ : Fin 7 ≃ Fin 7,
      backArcWeight D7 σ (fun u v => m u * m v) = weightedFAS D7 m →
      fwdArcWeight D7 σ (fun u v => m u * m v) = 11 / 49 ∧
      (3 / 2 : ℝ) * nonEdgeWeight D7 m - fwdArcWeight D7 σ (fun u v => m u * m v) + V0 = -(1 / 98 : ℝ)) ∧
    3 ≤ t ∧
    V0 - (∑ i : Fin 7, (m i) ^ 2) + (3 - t) / (2 * t) ≤ -(1 / 7 : ℝ) := by
  dsimp only
  let D7 := cyclicIntervalDigraph 7 2
  let x : Fin 7 → ℝ := fun _ => 1 / 7
  let π : Fin 7 → ℝ := fun _ => 1 / 7
  have hQ7 : QFree D7 3 := by simpa [D7] using cyclicIntervalDigraph_qFree 3 2
  have hout_card : ∀ i : Fin 7, (outNbhd D7 i).card = 2 := fun i => by
    have hset : outNbhd D7 i = {i + 1, i + 2} := by
      ext j; simp only [mem_outNbhd, Finset.mem_insert, Finset.mem_singleton, D7,
        cyclicIntervalDigraph, CyclicIntervalRel, cycDist]
      fin_cases i <;> fin_cases j <;> decide
    rw [hset, Finset.card_pair (by fin_cases i <;> decide)]
  have hin_card : ∀ i : Fin 7, (inNbhd D7 i).card = 2 := fun i => by
    have hset : inNbhd D7 i = {i + 5, i + 6} := by
      ext j; simp only [mem_inNbhd, Finset.mem_insert, Finset.mem_singleton, D7,
        cyclicIntervalDigraph, CyclicIntervalRel, cycDist]
      fin_cases i <;> fin_cases j <;> decide
    rw [hset, Finset.card_pair (by fin_cases i <;> decide)]
  have hnon_card : ∀ i : Fin 7, (nonNbhd D7 i).card = 2 := fun i => by
    have hset : nonNbhd D7 i = {i + 3, i + 4} := by
      ext j; simp only [mem_nonNbhd, NonEdge, Finset.mem_insert, Finset.mem_singleton, D7,
        cyclicIntervalDigraph, CyclicIntervalRel, cycDist]
      fin_cases i <;> fin_cases j <;> decide
    rw [hset, Finset.card_pair (by fin_cases i <;> decide)]
  have hs_val : ∀ i : Fin 7, outMass D7 x i = 2 / 7 := fun i => by
    unfold outMass mass; simp [x, hout_card i]; ring
  have hr_val : ∀ i : Fin 7, nonMass D7 x i = 2 / 7 := fun i => by
    unfold nonMass mass; simp [x, hnon_card i]; ring
  have hload7 : loadMatrix D7 3 *ᵥ x = fun _ => 1 := by
    ext i; rw [loadMatrix_mulVec, hs_val i]; dsimp only [x]; norm_num
  have hPπ7 : (weightBiasedMarkov D7 x)ᵀ *ᵥ π = π := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, weightBiasedMarkov,
      Matrix.of_apply, hs_val]
    have hfilt : (∑ i : Fin 7, (if D7.adj i j then x j / (2 / 7 : ℝ) else 0) * π i) =
        ∑ i ∈ inNbhd D7 j, (1 / 2 : ℝ) * (1 / 7 : ℝ) := by
      have hI : inNbhd D7 j = Finset.univ.filter (fun i => D7.adj i j) := by ext i; simp
      rw [hI, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · dsimp only [x, π]; norm_num
      · ring
    rw [hfilt, Finset.sum_const, hin_card j, nsmul_eq_mul]
    dsimp only [π]; norm_num
  have hm_val : ∀ i : Fin 7, dualProb π (outMass D7 x) i = 1 / 7 := fun i => by
    unfold dualProb dualLambda dualMeasure
    simp only [hs_val, π, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hh_val : ∀ i : Fin 7, normPotential π x (outMass D7 x) i = 1 := fun i => by
    unfold normPotential; rw [hm_val i]; dsimp only [x]; norm_num
  have hU2 : powerScore D7 x (normPotential π x (outMass D7 x)) 2 = 0 := by
    unfold powerScore
    exact Finset.sum_eq_zero fun i _ => by rw [hr_val i, hs_val i]; ring
  have hV0 : (1 / 2 : ℝ) * ∑ i : Fin 7, ∑ j : Fin 7,
      (if NonEdge D7 i j then x i * x j *
        (normPotential π x (outMass D7 x) i - normPotential π x (outMass D7 x) j) ^ 2 else 0) = 0 := by
    have h0 : (∑ i : Fin 7, ∑ j : Fin 7, if NonEdge D7 i j then x i * x j *
        (normPotential π x (outMass D7 x) i - normPotential π x (outMass D7 x) j) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hh_val i, hh_val j]; simp
    rw [h0, mul_zero]
  have hne_cnt : nonEdgeCount D7 = 7 := by
    have h2 := two_mul_nonEdgeCount D7
    have hord : (orderedNonEdges D7).card = 14 := by
      have hcard_sum : (orderedNonEdges D7).card = ∑ i : Fin 7, (nonNbhd D7 i).card := by
        have h1 : (orderedNonEdges D7).card =
            ((Finset.univ : Finset (Fin 7)).sigma fun i => nonNbhd D7 i).card := by
          refine Finset.card_nbij (fun p => ⟨p.1, p.2⟩) ?_ ?_ ?_
          · intro p hp; exact Finset.mem_sigma.2 ⟨Finset.mem_univ p.1, mem_nonNbhd.2 (mem_orderedNonEdges.1 hp)⟩
          · intro a _ b _ h; exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
          · intro ⟨i, j⟩ h
            exact ⟨(i, j), mem_orderedNonEdges.2 (mem_nonNbhd.1 (Finset.mem_sigma.1 h).2), rfl⟩
        rw [h1, Finset.card_sigma]
      rw [hcard_sum]
      simp [hnon_card]
    omega
  -- Exact feedback arc set number `fasNum D7 = 3`.
  have hfas7 : fasNum D7 = 3 := by
    apply le_antisymm
    · let σ0 : Fin 7 ≃ Fin (Fintype.card (Fin 7)) := Equiv.refl (Fin 7)
      have hσ0 : ∀ z : Fin 7, (σ0 z).val = z.val := fun _ => rfl
      have hle := fasNum_le_backArcs_card D7 σ0
      have hset : backArcs D7 σ0 = {((5 : Fin 7), (0 : Fin 7)), (6, 0), (6, 1)} := by
        ext ⟨a, b⟩
        rw [mem_backArcs, hσ0 b, hσ0 a]
        simp only [Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, D7, cyclicIntervalDigraph, CyclicIntervalRel, cycDist]
        fin_cases a <;> fin_cases b <;> decide
      have hc : (backArcs D7 σ0).card = 3 := by rw [hset]; decide
      omega
    · obtain ⟨σ, hσ⟩ := (fasNum_eq_min_backArcs D7).2
      rw [← hσ]
      let u : Fin 7 := σ.symm 6
      let v : Fin 7 := σ.symm 5
      have huv : u ≠ v := fun h => by
        have := congrArg σ h; simp [u, v] at this
      have hσu : (σ u).val = 6 := by simp [u]
      have hσv : (σ v).val = 5 := by simp [v]
      let Bu : Finset (Fin 7 × Fin 7) := (outNbhd D7 u).image fun w => (u, w)
      let Bv : Finset (Fin 7 × Fin 7) := ((outNbhd D7 v).erase u).image fun w => (v, w)
      have hBu_sub : Bu ⊆ backArcs D7 σ := by
        intro e he
        rcases Finset.mem_image.1 he with ⟨w, hw, rfl⟩
        have hadj : D7.adj u w := mem_outNbhd.1 hw
        have hwu : w ≠ u := fun h => D7.loopless u (h ▸ hadj)
        have hlt : (σ w).val < (σ u).val := by
          have hne : (σ w).val ≠ 6 := fun h => hwu (σ.injective (Fin.ext (by omega)))
          have hle6 : (σ w).val < 7 := by simpa using (σ w).isLt
          omega
        exact mem_backArcs.2 ⟨hadj, hlt⟩
      have hBv_sub : Bv ⊆ backArcs D7 σ := by
        intro e he
        rcases Finset.mem_image.1 he with ⟨w, hw, rfl⟩
        rcases Finset.mem_erase.1 hw with ⟨hwu, hwO⟩
        have hadj : D7.adj v w := mem_outNbhd.1 hwO
        have hwv : w ≠ v := fun h => D7.loopless v (h ▸ hadj)
        have hlt : (σ w).val < (σ v).val := by
          have hne6 : (σ w).val ≠ 6 := fun h => hwu (σ.injective (Fin.ext (by omega)))
          have hne5 : (σ w).val ≠ 5 := fun h => hwv (σ.injective (Fin.ext (by omega)))
          have hle6 : (σ w).val < 7 := by simpa using (σ w).isLt
          omega
        exact mem_backArcs.2 ⟨hadj, hlt⟩
      have hdisj : Disjoint Bu Bv := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.1 he1 with ⟨w1, _, rfl⟩
        rcases Finset.mem_image.1 he2 with ⟨w2, _, h⟩
        exact huv (Prod.mk.inj h).1.symm
      have hBu_card : Bu.card = 2 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hout_card u]
      have hBv_card : 1 ≤ Bv.card := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        have hle := Finset.card_erase_le (s := outNbhd D7 v) (a := u)
        by_cases hmem : u ∈ outNbhd D7 v
        · rw [Finset.card_erase_of_mem hmem, hout_card v]
        · rw [Finset.erase_eq_of_notMem hmem, hout_card v]; omega
      have hcard_union : 3 ≤ (Bu ∪ Bv).card := by
        rw [Finset.card_union_of_disjoint hdisj]; omega
      exact hcard_union.trans (Finset.card_le_card (Finset.union_subset hBu_sub hBv_sub))
  -- Exact weighted FAS, non-edge weight, arc mass, and forward mass for `m = 1/7`.
  have hne_m : nonEdgeWeight D7 (dualProb π (outMass D7 x)) = 1 / 7 := by
    have h2 := two_mul_nonEdgeWeight D7 (dualProb π (outMass D7 x))
    have hpt : ∀ u : Fin 7, (∑ v : Fin 7,
          if NonEdge D7 u v then dualProb π (outMass D7 x) u * dualProb π (outMass D7 x) v else 0) = 2 / 49 := by
      intro u
      have hN : nonNbhd D7 u = Finset.univ.filter (fun v => NonEdge D7 u v) := by ext v; simp
      have h1 : (∑ v : Fin 7,
            if NonEdge D7 u v then dualProb π (outMass D7 x) u * dualProb π (outMass D7 x) v else 0) =
          ∑ v ∈ nonNbhd D7 u, (1 / 49 : ℝ) := by
        rw [hN, Finset.sum_filter]
        exact Finset.sum_congr rfl fun v _ => by rw [hm_val u, hm_val v]; split_ifs <;> norm_num
      rw [h1, Finset.sum_const, hnon_card u, nsmul_eq_mul]; norm_num
    have hsum : (∑ u : Fin 7, ∑ v : Fin 7,
          if NonEdge D7 u v then dualProb π (outMass D7 x) u * dualProb π (outMass D7 x) v else 0) = 14 / 49 := by
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have h2' : 2 * nonEdgeWeight D7 (dualProb π (outMass D7 x)) = 14 / 49 := by
      rw [h2]; convert hsum using 1
    linarith
  have harc_m : arcMass D7 (dualProb π (outMass D7 x)) = 14 / 49 := by
    unfold arcMass
    have hpt : ∀ i : Fin 7, (∑ j : Fin 7,
          if D7.adj i j then dualProb π (outMass D7 x) i * dualProb π (outMass D7 x) j else 0) = 2 / 49 := by
      intro i
      have hO : outNbhd D7 i = Finset.univ.filter (fun j => D7.adj i j) := by ext j; simp
      have h1 : (∑ j : Fin 7,
            if D7.adj i j then dualProb π (outMass D7 x) i * dualProb π (outMass D7 x) j else 0) =
          ∑ j ∈ outNbhd D7 i, (1 / 49 : ℝ) := by
        rw [hO, Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by rw [hm_val i, hm_val j]; split_ifs <;> norm_num
      rw [h1, Finset.sum_const, hout_card i, nsmul_eq_mul]; norm_num
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hfas_m : weightedFAS D7 (dualProb π (outMass D7 x)) = 3 / 49 := by
    unfold weightedFAS
    have hsc : ∀ F : Finset (Fin 7 × Fin 7),
        arcWeightSum F (fun u v => dualProb π (outMass D7 x) u * dualProb π (outMass D7 x) v) =
        (F.card : ℝ) / 49 := fun F => by
      unfold arcWeightSum
      have hpt : ∀ e ∈ F, dualProb π (outMass D7 x) e.1 * dualProb π (outMass D7 x) e.2 = (1 / 49 : ℝ) :=
        fun e _ => by rw [hm_val e.1, hm_val e.2]; norm_num
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]; ring
    apply le_antisymm
    · obtain ⟨F, hF, hFc⟩ := exists_isFeedbackArcSet_card_eq_fasNum D7
      have hle := fasWeight_le_of_isFeedbackArcSet
        (c := fun u v => dualProb π (outMass D7 x) u * dualProb π (outMass D7 x) v) hF
      rw [hsc F, hFc, hfas7] at hle; norm_num at hle ⊢; exact hle
    · obtain ⟨F, hF, hFw⟩ := exists_isFeedbackArcSet_weight_eq_fasWeight D7
        (fun u v => dualProb π (outMass D7 x) u * dualProb π (outMass D7 x) v)
      have hge : 3 ≤ F.card := hfas7 ▸ fasNum_le_of_isFeedbackArcSet hF
      have hge_r : (3 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hge
      rw [← hFw, hsc F]; linarith
  -- Lovász `ϑ` lower bound on `nonEdgeGraph D7`: `{0, 1, 2}` is an independent set of size 3!
  have ht_ge3 : 3 ≤ lovaszTheta (nonEdgeGraph D7) := by
    have hind : 3 ≤ IndependentSets.indepNum (nonEdgeGraph D7) := by
      have hle := IndependentSets.card_le_indepNum (G := nonEdgeGraph D7)
        (I := {(0 : Fin 7), 1, 2}) (fun u hu v hv => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact (nonEdgeGraph D7).loopless.irrefl 0
          · intro h; exact h.2.1 (by simp [D7, cyclicIntervalDigraph, CyclicIntervalRel, cycDist])
          · intro h; exact h.2.1 (by simp [D7, cyclicIntervalDigraph, CyclicIntervalRel, cycDist])
          · intro h; exact h.2.2 (by simp [D7, cyclicIntervalDigraph, CyclicIntervalRel, cycDist])
          · exact (nonEdgeGraph D7).loopless.irrefl 1
          · intro h; exact h.2.1 (by simp [D7, cyclicIntervalDigraph, CyclicIntervalRel, cycDist])
          · intro h; exact h.2.2 (by simp [D7, cyclicIntervalDigraph, CyclicIntervalRel, cycDist])
          · intro h; exact h.2.2 (by simp [D7, cyclicIntervalDigraph, CyclicIntervalRel, cycDist])
          · exact (nonEdgeGraph D7).loopless.irrefl 2)
      have hc : ({(0 : Fin 7), 1, 2} : Finset (Fin 7)).card = 3 := by decide
      omega
    have hge := indepNum_le_lovaszTheta (nonEdgeGraph D7)
    have hind_r : (3 : ℝ) ≤ (IndependentSets.indepNum (nonEdgeGraph D7) : ℝ) := by exact_mod_cast hind
    linarith
  have hmsq : ∑ i : Fin 7, (dualProb π (outMass D7 x) i) ^ 2 = 1 / 7 := by
    simp only [hm_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hlov_le : (1 / 2 : ℝ) * ∑ i : Fin 7, ∑ j : Fin 7,
        (if NonEdge D7 i j then x i * x j *
          (normPotential π x (outMass D7 x) i - normPotential π x (outMass D7 x) j) ^ 2 else 0) -
      (∑ i : Fin 7, (dualProb π (outMass D7 x) i) ^ 2) +
      (3 - lovaszTheta (nonEdgeGraph D7)) / (2 * lovaszTheta (nonEdgeGraph D7)) ≤ -(1 / 7 : ℝ) := by
    rw [hV0, hmsq]
    have hnonpos : (3 - lovaszTheta (nonEdgeGraph D7)) / (2 * lovaszTheta (nonEdgeGraph D7)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨hQ7, hload7, hPπ7, hU2, hne_cnt, hfas7, fun σ hσ => ?_, ht_ge3, hlov_le⟩
  have harc_sp := arcMass_eq_fwd_add_back D7 σ (dualProb π (outMass D7 x))
  have hfwd : fwdArcWeight D7 σ (fun u v => dualProb π (outMass D7 x) u * dualProb π (outMass D7 x) v) =
      11 / 49 := by linarith [harc_sp, harc_m, hσ, hfas_m]
  exact ⟨hfwd, by rw [hfwd, hne_m, hV0]; norm_num⟩

end StationaryLovaszObstructions

end UniqueSquareLoadAndRigidity

end DATG.Core.IncidenceMoments
