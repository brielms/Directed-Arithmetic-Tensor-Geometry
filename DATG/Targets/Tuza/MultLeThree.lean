/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.Tuza
import DATG.Targets.Tuza.OrientedTuzaThreeHalves
import DATG.Core.IndependentSets
import DATG.Core.BlossomMatching
import DATG.Core.TotalUnimodularity
import Mathlib.Tactic

/-!
# DATG.Targets.Tuza.MultLeThree — Girth-≥8 Incidence, Eulerian Boundary Parity, `K₄`-Free `C₅`-Rigidity & Multiplicity-`≤ 3` Oriented `C₃`-Tuza

Lean 4.35 certification of Carbon #4 Track B:

1. **Theorem B.1 (Girth-`≥ 8` Incidence & Local Conflict Geometry):**
   - `dirC3_incidence_no_four_cycle`, `dirC3_incidence_no_six_cycle`, `dirC3_incidence_girth_ge_eight`:
     For every finite loopless digraph `D` (arbitrary multiplicity, digons allowed), the bipartite
     triangle–arc incidence graph `triArcIncGraph D` has girth `≥ 8` (no 4-cycle and no 6-cycle).
   - `clique_common_spine_of_card_ge_three`: Every `r`-clique (`r ≥ 3`) in `triangleAdjGraph D`
     shares a single common spine arc.
   - `disjoint_full_books_cross_matching`: Cross-edges between two distinct full books form a
     matching.
   - `multLeThree_conflict_structure`: Under `MultLeThree D`, `Δ(H(D)) ≤ 6`, `H(D)` is `K₄`-free,
     diamond-free, and every open neighborhood `N_H(t)` has maximum degree `≤ 1`.
2. **Theorem B.2 (Odd-Multiplicity Mod-2 Eulerian Boundary Parity):**
   - `odd_multiplicity_eulerian_boundary_mod2`: For every finite loopless `D` and `S ⊆ DirTri D`,
     the odd-multiplicity boundary `oddBoundary D S` has `deg⁺ ≡ deg⁻ (mod 2)` at every vertex.
   - `odd_multiplicity_boundary_ne_one_two`: `|oddBoundary D S| ≠ 1` universally, and
     `|oddBoundary D S| ≠ 2` when `D.IsOriented`.
   - `multLeThree_privateArcFree_threeBooks_zero_or_ge_three`: Any private-arc-free `MultLeThree`
     oriented subsystem with a 3-book has at least three 3-books.
3. **Theorem B.3 (`C₅`-Rigidity Forces `I(5, 2)` & `K₄`-Free `MultLeTwo` `7 / 10` Tuza):**
   - `conflict_c5_forces_I52`: In any oriented (digon-free) `D`, five distinct directed triangles
     forming a 5-cycle across five distinct shared arcs induce `I(5, 2)` (hence `K₅` and `K₄`).
   - `k4Free_multLeTwo_tuza_seven_tenths` (and `k5Free_multLeTwo_tuza_seven_tenths`): Every
     `K₄`-free (or `K₅`-free) `MultLeTwo` oriented digraph satisfies `7 * tauC3 D ≤ 10 * nuC3 D`.
4. **Theorem B.4 (Single-`T₁`-Arc Lemma, `MultLeThree` Residual-Cycle Bounds, `r`-Book Gluing & `ExactThreeReg` Theory):**
   - `single_T1_arc_lemma`: In any finite loopless `D` and maximum packing `I*`, at most one arc of
     each `t ∈ I*` belongs to any triangle hitting `A(I*)` exactly once.
   - `multLeThree_tuza_eleven_fifths`: `5 * tauC3 D ≤ 11 * nuC3 D` unconditionally on all
     `MultLeThree` loopless digraphs.
   - `k4Free_multLeThree_tuza_fifteen_sevenths`: `7 * tauC3 D ≤ 15 * nuC3 D` on all `K₄`-free (and
     `K₅`-free) `MultLeThree` oriented digraphs.
   - `rBook_unitCap_tau_eq_nu` & `rBook_sharedArc_tuza_gluing`: Every `r`-book obeys `τ_c = ν_c`
     for all `0/1` capacities `c ≤ 1`, gluing at `2τ ≤ 3ν` via `unitCap_sharedArc_tuza_gluing`.
   - `exactThreeReg_moore_and_half`: Every nonempty `ExactThreeReg` loopless digraph obeys the
     Tutte 8-cage Moore bound `15 ≤ |DirTri D|` and `2 * tauC3 D ≤ |DirTri D|`.
-/

namespace DATG.Targets.Tuza.MultLeThree

open DATG.Core.HoleRotation
open DATG.Core.IndependentSets
open DATG.Core.BlossomMatching
open DATG.Core.TotalUnimodularity
open DATG.Targets.Tuza
open DATG.Targets.Tuza.OrientedTuzaThreeHalves
open scoped BigOperators Classical

/-! ## Section 1: Core Predicates & Incidence Graphs -/

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.dupNamespace false in
/-- Multiplicity-`≤ 3` predicate: every arc lies in at most `3` directed triangles. -/
def MultLeThree (D : Digraph V) : Prop :=
  ∀ e : Arc D, (trisContaining D e).card ≤ 3

/-- Exact-`3`-regular triangle-arc incidence: every arc lies in `0` or `3` directed triangles. -/
def ExactThreeReg (D : Digraph V) : Prop :=
  ∀ e : Arc D, (trisContaining D e).card = 0 ∨ (trisContaining D e).card = 3

/-- Active arcs of `D`: arcs belonging to at least one directed triangle. -/
noncomputable def activeArcs (D : Digraph V) : Finset (Arc D) :=
  Finset.univ.filter fun e => (trisContaining D e).Nonempty

/-- Underlying undirected simple graph of a loopless digraph `D`. -/
def underlyingGraph (D : Digraph V) : SimpleGraph V where
  Adj u v := D.adj u v ∨ D.adj v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => h.elim (D.loopless v) (D.loopless v)⟩

/-- Bipartite triangle–arc incidence graph `B_inc(D)` on `DirTri D ⊕ Arc D`. -/
def triArcIncGraph (D : Digraph V) : SimpleGraph (DirTri D ⊕ Arc D) where
  Adj x y := match x, y with
    | Sum.inl t, Sum.inr e => triHasArc D t e
    | Sum.inr e, Sum.inl t => triHasArc D t e
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

/-- Odd-multiplicity arc boundary `B_odd(S)` of a set `S` of directed triangles. -/
noncomputable def oddBoundary (D : Digraph V) (S : Finset (DirTri D)) : Finset (Arc D) :=
  Finset.univ.filter fun e => Odd (S.filter fun t => triHasArc D t e).card

omit [DecidableEq V] in
lemma multLeThree_of_exactThreeReg {D : Digraph V} (hreg : ExactThreeReg D) : MultLeThree D :=
  fun e => by rcases hreg e with h0 | h3 <;> omega

omit [DecidableEq V] in
/-- Two distinct arcs in a directed triangle meet head-to-tail and uniquely determine the third arc. -/
lemma dirTri_two_arcs_meet {D : Digraph V} {t : DirTri D} {a b : Arc D}
    (hne : a ≠ b) (ha : triHasArc D t a) (hb : triHasArc D t b) :
    (∃ h : D.adj b.1.2 a.1.1, a.1.2 = b.1.1 ∧ triHasArc D t ⟨(b.1.2, a.1.1), h⟩) ∨
    (∃ h : D.adj a.1.2 b.1.1, b.1.2 = a.1.1 ∧ triHasArc D t ⟨(a.1.2, b.1.1), h⟩) := by
  rcases t with ⟨⟨p, q, r⟩, hpq, hqr, hrp, _⟩
  rcases a with ⟨⟨a1, a2⟩, ha_adj⟩
  rcases b with ⟨⟨b1, b2⟩, hb_adj⟩
  have hval : (a1, a2) ≠ (b1, b2) := fun h => hne (Subtype.ext h)
  dsimp only [triHasArc] at ha hb
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · exact absurd (ha.trans hb.symm) hval
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    exact Or.inl ⟨hrp, rfl, Or.inr (Or.inr rfl)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    exact Or.inr ⟨hqr, rfl, Or.inr (Or.inl rfl)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    exact Or.inr ⟨hrp, rfl, Or.inr (Or.inr rfl)⟩
  · exact absurd (ha.trans hb.symm) hval
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    exact Or.inl ⟨hpq, rfl, Or.inl rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    exact Or.inl ⟨hqr, rfl, Or.inr (Or.inl rfl)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    exact Or.inr ⟨hpq, rfl, Or.inl rfl⟩
  · exact absurd (ha.trans hb.symm) hval

/-- Helper: build the canonical `DirTri D` containing any directed 3-cycle `u → v → w → u`. -/
noncomputable def mkDirTri (D : Digraph V) {u v w : V}
    (huv : D.adj u v) (hvw : D.adj v w) (hwu : D.adj w u) : DirTri D :=
  let f : V → ℕ := fun x => (Fintype.equivFin V x).1
  have huv_ne : u ≠ v := fun h => D.loopless _ (h ▸ huv)
  have hvw_ne : v ≠ w := fun h => D.loopless _ (h ▸ hvw)
  have hwu_ne : w ≠ u := fun h => D.loopless _ (h ▸ hwu)
  have hfu_fv : f u ≠ f v := fun h => huv_ne ((Fintype.equivFin V).injective (Fin.ext h))
  have hfv_fw : f v ≠ f w := fun h => hvw_ne ((Fintype.equivFin V).injective (Fin.ext h))
  have hfw_fu : f w ≠ f u := fun h => hwu_ne ((Fintype.equivFin V).injective (Fin.ext h))
  if h1 : f u < f v ∧ f u < f w then
    ⟨(u, v, w), huv, hvw, hwu, h1.1, h1.2⟩
  else if h2 : f v < f w ∧ f v < f u then
    ⟨(v, w, u), hvw, hwu, huv, h2.1, h2.2⟩
  else
    ⟨(w, u, v), hwu, huv, hvw, by dsimp only [f] at *; omega, by dsimp only [f] at *; omega⟩

omit [DecidableEq V] in
lemma mkDirTri_has_arcs (D : Digraph V) {u v w : V}
    (huv : D.adj u v) (hvw : D.adj v w) (hwu : D.adj w u) :
    triHasArc D (mkDirTri D huv hvw hwu) ⟨(u, v), huv⟩ ∧
    triHasArc D (mkDirTri D huv hvw hwu) ⟨(v, w), hvw⟩ ∧
    triHasArc D (mkDirTri D huv hvw hwu) ⟨(w, u), hwu⟩ := by
  dsimp only [mkDirTri]
  split_ifs <;> simp [triHasArc]

end Definitions

/-! ## Section 2: Theorem B.1 — Girth-`≥ 8` Incidence & Local Conflict Geometry -/

section GirthGeEight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **No 4-cycle in `B_inc(D)`:** two distinct directed triangles share at most one arc
(arbitrary multiplicity, digons allowed). -/
theorem dirC3_incidence_no_four_cycle (D : Digraph V)
    {t₁ t₂ : DirTri D} {e₁ e₂ : Arc D}
    (ht : t₁ ≠ t₂) (he : e₁ ≠ e₂)
    (h11 : triHasArc D t₁ e₁) (h12 : triHasArc D t₁ e₂)
    (h21 : triHasArc D t₂ e₁) (h22 : triHasArc D t₂ e₂) : False :=
  ht (dirTri_unique_of_two_arcs_general he h11 h12 h21 h22)

/-- **No 6-cycle in `B_inc(D)`:** three pairwise distinct directed triangles cannot pairwise share
three pairwise distinct directed arcs (arbitrary multiplicity, digons allowed). -/
theorem dirC3_incidence_no_six_cycle (D : Digraph V)
    {t₁ t₂ t₃ : DirTri D} {e₁₂ e₂₃ e₁₃ : Arc D}
    (_ht12 : t₁ ≠ t₂) (ht13 : t₁ ≠ t₃) (_ht23 : t₂ ≠ t₃)
    (he1 : e₁₂ ≠ e₁₃) (he2 : e₁₂ ≠ e₂₃) (he3 : e₁₃ ≠ e₂₃)
    (h1_12 : triHasArc D t₁ e₁₂) (h1_13 : triHasArc D t₁ e₁₃)
    (h2_12 : triHasArc D t₂ e₁₂) (h2_23 : triHasArc D t₂ e₂₃)
    (h3_13 : triHasArc D t₃ e₁₃) (h3_23 : triHasArc D t₃ e₂₃) : False := by
  have hnot_12_3 : ¬ triHasArc D t₃ e₁₂ := fun h =>
    ht13 (dirTri_unique_of_two_arcs_general he1 h1_12 h1_13 h h3_13)
  have h1 := dirTri_two_arcs_meet he1 h1_12 h1_13
  have h2 := dirTri_two_arcs_meet he2 h2_12 h2_23
  have h3 := dirTri_two_arcs_meet he3 h3_13 h3_23
  rcases h1 with ⟨_, h1eq, _⟩ | ⟨_, h1eq, _⟩ <;>
    rcases h2 with ⟨_, h2eq, _⟩ | ⟨_, h2eq, _⟩ <;>
    rcases h3 with ⟨hth, h3eq, hmem3⟩ | ⟨hth, h3eq, hmem3⟩
  · exact D.loopless _ (by have h := e₁₃.2; rw [h3eq, ← h2eq, h1eq] at h; exact h)
  · exact D.loopless _ (by have h := e₂₃.2; rw [h3eq, ← h1eq, h2eq] at h; exact h)
  · exact hnot_12_3 (by
      have heq : (⟨(e₂₃.1.2, e₁₃.1.1), hth⟩ : Arc D) = e₁₂ := Subtype.ext (Prod.ext h2eq h1eq.symm)
      exact heq ▸ hmem3)
  · exact D.loopless _ (by have h := e₁₂.2; rw [← h2eq, h3eq, ← h1eq] at h; exact h)
  · exact D.loopless _ (by have h := e₁₂.2; rw [← h1eq, h3eq, ← h2eq] at h; exact h)
  · exact hnot_12_3 (by
      have heq : (⟨(e₁₃.1.2, e₂₃.1.1), hth⟩ : Arc D) = e₁₂ := Subtype.ext (Prod.ext h1eq h2eq.symm)
      exact heq ▸ hmem3)
  · exact D.loopless _ (by have h := e₂₃.2; rw [h2eq, ← h1eq, h3eq] at h; exact h)
  · exact D.loopless _ (by have h := e₁₃.2; rw [h1eq, ← h2eq, h3eq] at h; exact h)

/-- **Theorem B.1 (`dirC3_incidence_girth_ge_eight`):**
For every finite loopless digraph `D` (arbitrary multiplicity, digons allowed), the bipartite
triangle–arc incidence graph `triArcIncGraph D` has girth `≥ 8`: it contains no simple cycle of
length `k` with `3 ≤ k < 8`. -/
theorem dirC3_incidence_girth_ge_eight (D : Digraph V)
    {k : ℕ} (hk3 : 3 ≤ k) (hk8 : k < 8)
    (f : Fin k → DirTri D ⊕ Arc D) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin k, (triArcIncGraph D).Adj (f i) (f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) :
    False := by
  have hflip : ∀ i : Fin k,
      (f i).isLeft ≠ (f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).isLeft := fun i => by
    have h := hadj i
    cases hx : f i <;> cases hy : f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ <;>
      rw [hx, hy] at h <;> simp [triArcIncGraph] at h ⊢
  have hparity : ∀ m : ℕ,
      (f ⟨m % k, Nat.mod_lt m (by omega)⟩).isLeft =
        if m % 2 = 0 then (f ⟨0, by omega⟩).isLeft else !(f ⟨0, by omega⟩).isLeft := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hne := hflip ⟨m % k, Nat.mod_lt m (by omega)⟩
      have hidx : (⟨(m % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by simp [Nat.add_mod])
      rw [hidx] at hne
      cases hcur : (f ⟨m % k, Nat.mod_lt m (by omega)⟩).isLeft <;>
        cases hnxt : (f ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩).isLeft <;>
        simp [hcur, hnxt] at hne ih ⊢ <;>
        split_ifs at ih ⊢ <;> omega
  have hcases : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · have h := hparity 3
    have hz : (⟨3 % 3, by omega⟩ : Fin 3) = ⟨0, by omega⟩ := rfl
    rw [hz] at h
    cases hf0 : f 0 <;> simp [hf0] at h
  · have h0 := hadj 0; have h1 := hadj 1; have h2 := hadj 2; have h3 := hadj 3
    change (triArcIncGraph D).Adj (f 0) (f 1) at h0
    change (triArcIncGraph D).Adj (f 1) (f 2) at h1
    change (triArcIncGraph D).Adj (f 2) (f 3) at h2
    change (triArcIncGraph D).Adj (f 3) (f 0) at h3
    cases hf0 : f 0 with
    | inl t₁ =>
      cases hf1 : f 1 with
      | inl _ => rw [hf0, hf1] at h0; exact h0
      | inr e₁ =>
        cases hf2 : f 2 with
        | inr _ => rw [hf1, hf2] at h1; exact h1
        | inl t₂ =>
          cases hf3 : f 3 with
          | inl _ => rw [hf2, hf3] at h2; exact h2
          | inr e₂ =>
            rw [hf0, hf1] at h0; rw [hf1, hf2] at h1; rw [hf2, hf3] at h2; rw [hf3, hf0] at h3
            have ht : t₁ ≠ t₂ := fun h => absurd (hinj (show f 0 = f 2 by rw [hf0, hf2, h])) (by decide)
            have he : e₁ ≠ e₂ := fun h => absurd (hinj (show f 1 = f 3 by rw [hf1, hf3, h])) (by decide)
            exact dirC3_incidence_no_four_cycle D ht he h0 h3 h1 h2
    | inr e₁ =>
      cases hf1 : f 1 with
      | inr _ => rw [hf0, hf1] at h0; exact h0
      | inl t₁ =>
        cases hf2 : f 2 with
        | inl _ => rw [hf1, hf2] at h1; exact h1
        | inr e₂ =>
          cases hf3 : f 3 with
          | inr _ => rw [hf2, hf3] at h2; exact h2
          | inl t₂ =>
            rw [hf0, hf1] at h0; rw [hf1, hf2] at h1; rw [hf2, hf3] at h2; rw [hf3, hf0] at h3
            have ht : t₁ ≠ t₂ := fun h => absurd (hinj (show f 1 = f 3 by rw [hf1, hf3, h])) (by decide)
            have he : e₁ ≠ e₂ := fun h => absurd (hinj (show f 0 = f 2 by rw [hf0, hf2, h])) (by decide)
            exact dirC3_incidence_no_four_cycle D ht he h0 h1 h3 h2
  · have h := hparity 5
    have hz : (⟨5 % 5, by omega⟩ : Fin 5) = ⟨0, by omega⟩ := rfl
    rw [hz] at h
    cases hf0 : f 0 <;> simp [hf0] at h
  · have h0 := hadj 0; have h1 := hadj 1; have h2 := hadj 2
    have h3 := hadj 3; have h4 := hadj 4; have h5 := hadj 5
    change (triArcIncGraph D).Adj (f 0) (f 1) at h0
    change (triArcIncGraph D).Adj (f 1) (f 2) at h1
    change (triArcIncGraph D).Adj (f 2) (f 3) at h2
    change (triArcIncGraph D).Adj (f 3) (f 4) at h3
    change (triArcIncGraph D).Adj (f 4) (f 5) at h4
    change (triArcIncGraph D).Adj (f 5) (f 0) at h5
    cases hf0 : f 0 with
    | inl t₁ =>
      cases hf1 : f 1 with
      | inl _ => rw [hf0, hf1] at h0; exact h0
      | inr e₁₂ =>
        cases hf2 : f 2 with
        | inr _ => rw [hf1, hf2] at h1; exact h1
        | inl t₂ =>
          cases hf3 : f 3 with
          | inl _ => rw [hf2, hf3] at h2; exact h2
          | inr e₂₃ =>
            cases hf4 : f 4 with
            | inr _ => rw [hf3, hf4] at h3; exact h3
            | inl t₃ =>
              cases hf5 : f 5 with
              | inl _ => rw [hf4, hf5] at h4; exact h4
              | inr e₁₃ =>
                rw [hf0, hf1] at h0; rw [hf1, hf2] at h1; rw [hf2, hf3] at h2
                rw [hf3, hf4] at h3; rw [hf4, hf5] at h4; rw [hf5, hf0] at h5
                have ht12 : t₁ ≠ t₂ := fun h => absurd (hinj (show f 0 = f 2 by rw [hf0, hf2, h])) (by decide)
                have ht13 : t₁ ≠ t₃ := fun h => absurd (hinj (show f 0 = f 4 by rw [hf0, hf4, h])) (by decide)
                have ht23 : t₂ ≠ t₃ := fun h => absurd (hinj (show f 2 = f 4 by rw [hf2, hf4, h])) (by decide)
                have he1 : e₁₂ ≠ e₁₃ := fun h => absurd (hinj (show f 1 = f 5 by rw [hf1, hf5, h])) (by decide)
                have he2 : e₁₂ ≠ e₂₃ := fun h => absurd (hinj (show f 1 = f 3 by rw [hf1, hf3, h])) (by decide)
                have he3 : e₁₃ ≠ e₂₃ := fun h => absurd (hinj (show f 5 = f 3 by rw [hf5, hf3, h])) (by decide)
                exact dirC3_incidence_no_six_cycle D ht12 ht13 ht23 he1 he2 he3 h0 h5 h1 h2 h4 h3
    | inr e₁₃ =>
      cases hf1 : f 1 with
      | inr _ => rw [hf0, hf1] at h0; exact h0
      | inl t₁ =>
        cases hf2 : f 2 with
        | inl _ => rw [hf1, hf2] at h1; exact h1
        | inr e₁₂ =>
          cases hf3 : f 3 with
          | inr _ => rw [hf2, hf3] at h2; exact h2
          | inl t₂ =>
            cases hf4 : f 4 with
            | inl _ => rw [hf3, hf4] at h3; exact h3
            | inr e₂₃ =>
              cases hf5 : f 5 with
              | inr _ => rw [hf4, hf5] at h4; exact h4
              | inl t₃ =>
                rw [hf0, hf1] at h0; rw [hf1, hf2] at h1; rw [hf2, hf3] at h2
                rw [hf3, hf4] at h3; rw [hf4, hf5] at h4; rw [hf5, hf0] at h5
                have ht12 : t₁ ≠ t₂ := fun h => absurd (hinj (show f 1 = f 3 by rw [hf1, hf3, h])) (by decide)
                have ht13 : t₁ ≠ t₃ := fun h => absurd (hinj (show f 1 = f 5 by rw [hf1, hf5, h])) (by decide)
                have ht23 : t₂ ≠ t₃ := fun h => absurd (hinj (show f 3 = f 5 by rw [hf3, hf5, h])) (by decide)
                have he1 : e₁₂ ≠ e₁₃ := fun h => absurd (hinj (show f 2 = f 0 by rw [hf2, hf0, h])) (by decide)
                have he2 : e₁₂ ≠ e₂₃ := fun h => absurd (hinj (show f 2 = f 4 by rw [hf2, hf4, h])) (by decide)
                have he3 : e₁₃ ≠ e₂₃ := fun h => absurd (hinj (show f 0 = f 4 by rw [hf0, hf4, h])) (by decide)
                exact dirC3_incidence_no_six_cycle D ht12 ht13 ht23 he1 he2 he3 h1 h0 h2 h3 h5 h4
  · have h := hparity 7
    have hz : (⟨7 % 7, by omega⟩ : Fin 7) = ⟨0, by omega⟩ := rfl
    rw [hz] at h
    cases hf0 : f 0 <;> simp [hf0] at h

/-- **Single-Spine Clique Rigidity (arbitrary multiplicity, digons allowed):**
Every clique `K` of size `≥ 3` in the triangle-conflict graph `triangleAdjGraph D` is a book
sharing a single common spine arc `e₀`. -/
theorem clique_common_spine_of_card_ge_three (D : Digraph V) (K : Finset (DirTri D))
    (hK : (triangleAdjGraph D).IsClique (K : Set (DirTri D))) (hcard : 3 ≤ K.card) :
    ∃ e₀ : Arc D, ∀ t ∈ K, triHasArc D t e₀ := by
  obtain ⟨S, hSK, hScard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, hSeq⟩ := Finset.card_eq_three.mp hScard
  have ht1 : t₁ ∈ K := hSK (hSeq ▸ by simp)
  have ht2 : t₂ ∈ K := hSK (hSeq ▸ by simp)
  have ht3 : t₃ ∈ K := hSK (hSeq ▸ by simp)
  obtain ⟨_, e₁₂, h1_12, h2_12⟩ := hK ht1 ht2 h12
  obtain ⟨_, e₁₃, h1_13, h3_13⟩ := hK ht1 ht3 h13
  obtain ⟨_, e₂₃, h2_23, h3_23⟩ := hK ht2 ht3 h23
  -- At least two of `e₁₂, e₁₃, e₂₃` coincide by `dirC3_incidence_no_six_cycle`.
  have hspine3 : ∃ e₀ : Arc D, triHasArc D t₁ e₀ ∧ triHasArc D t₂ e₀ ∧ triHasArc D t₃ e₀ := by
    by_cases h1 : e₁₂ = e₁₃
    · exact ⟨e₁₂, h1_12, h2_12, h1 ▸ h3_13⟩
    · by_cases h2 : e₁₂ = e₂₃
      · exact ⟨e₁₂, h1_12, h2_12, h2 ▸ h3_23⟩
      · by_cases h3 : e₁₃ = e₂₃
        · exact ⟨e₁₃, h1_13, h3 ▸ h2_23, h3_13⟩
        · exact False.elim (dirC3_incidence_no_six_cycle D h12 h13 h23 h1 h2 h3
            h1_12 h1_13 h2_12 h2_23 h3_13 h3_23)
  obtain ⟨e₀, he1, he2, _⟩ := hspine3
  refine ⟨e₀, fun t ht => ?_⟩
  by_cases hte1 : t = t₁
  · exact hte1 ▸ he1
  · by_cases hte2 : t = t₂
    · exact hte2 ▸ he2
    · obtain ⟨_, a₁, ht_a1, h1_a1⟩ := hK ht ht1 hte1
      obtain ⟨_, a₂, ht_a2, h2_a2⟩ := hK ht ht2 hte2
      by_cases ha1 : a₁ = e₀
      · exact ha1 ▸ ht_a1
      · by_cases ha2 : a₂ = e₀
        · exact ha2 ▸ ht_a2
        · have ha12 : a₁ ≠ a₂ := fun heq =>
            dirC3_incidence_no_four_cycle D h12 (Ne.symm ha1) he1 h1_a1 he2 (heq ▸ h2_a2)
          exact False.elim (dirC3_incidence_no_six_cycle D h12 (Ne.symm hte1) (Ne.symm hte2)
            (Ne.symm ha1) (Ne.symm ha2) ha12 he1 h1_a1 he2 h2_a2 ht_a1 ht_a2)

/-- **Full-Book Cross-Matching Lemma (arbitrary multiplicity, digons allowed):**
For any two distinct arcs `e₁ ≠ e₂`, every triangle `t₁ ∈ B(e₁) \ B(e₂)` is adjacent in
`triangleAdjGraph D` to at most one triangle `t₂ ∈ B(e₂) \ B(e₁)`. Hence cross-edges between
disjoint full books form a matching. -/
theorem disjoint_full_books_cross_matching (D : Digraph V) {e₁ e₂ : Arc D} (_he : e₁ ≠ e₂)
    {t₁ t₂ t₂' : DirTri D}
    (_ht1_e1 : triHasArc D t₁ e₁) (ht1_ne2 : ¬ triHasArc D t₁ e₂)
    (ht2_e2 : triHasArc D t₂ e₂) (ht2'_e2 : triHasArc D t₂' e₂)
    (hadj : (triangleAdjGraph D).Adj t₁ t₂) (hadj' : (triangleAdjGraph D).Adj t₁ t₂') :
    t₂ = t₂' := by
  obtain ⟨_, a, ht1_a, ht2_a⟩ := hadj
  obtain ⟨_, b, ht1_b, ht2'_b⟩ := hadj'
  have ha_ne2 : a ≠ e₂ := fun h => ht1_ne2 (h ▸ ht1_a)
  have hb_ne2 : b ≠ e₂ := fun h => ht1_ne2 (h ▸ ht1_b)
  by_cases hab : a = b
  · exact dirTri_unique_of_two_arcs_general ha_ne2 ht2_a ht2_e2 (hab ▸ ht2'_b) ht2'_e2
  · exfalso
    have h1 := dirTri_two_arcs_meet hab ht1_a ht1_b
    have h2 := dirTri_two_arcs_meet ha_ne2 ht2_a ht2_e2
    have h3 := dirTri_two_arcs_meet hb_ne2 ht2'_b ht2'_e2
    rcases h1 with ⟨hth1, h1eq, hmem1⟩ | ⟨hth1, h1eq, hmem1⟩ <;>
      rcases h2 with ⟨_, h2eq, _⟩ | ⟨_, h2eq, _⟩ <;>
      rcases h3 with ⟨_, h3eq, _⟩ | ⟨_, h3eq, _⟩
    · -- a.2 = b.1, a.2 = e₂.1, b.2 = e₂.1 => b.2 = b.1
      exact D.loopless _ (by have h := b.2; rw [h3eq, ← h2eq, h1eq] at h; exact h)
    · -- a.2 = b.1, a.2 = e₂.1, e₂.2 = b.1 => e₂.2 = e₂.1
      exact D.loopless _ (by have h := e₂.2; rw [h3eq, ← h1eq, h2eq] at h; exact h)
    · -- a.2 = b.1, e₂.2 = a.1, b.2 = e₂.1 => e₂ = (b.2, a.1) ∈ t₁!
      have heq_e2 : (⟨(b.1.2, a.1.1), hth1⟩ : Arc D) = e₂ := Subtype.ext (Prod.ext h3eq h2eq.symm)
      exact ht1_ne2 (heq_e2 ▸ hmem1)
    · -- a.2 = b.1, e₂.2 = a.1, e₂.2 = b.1 => a.1 = a.2
      exact D.loopless _ (by have h := a.2; rw [h1eq, ← h3eq, h2eq] at h; exact h)
    · -- b.2 = a.1, a.2 = e₂.1, b.2 = e₂.1 => a.2 = a.1
      exact D.loopless _ (by have h := a.2; rw [h2eq, ← h3eq, h1eq] at h; exact h)
    · -- b.2 = a.1, a.2 = e₂.1, e₂.2 = b.1 => e₂ = (a.2, b.1) ∈ t₁!
      have heq_e2 : (⟨(a.1.2, b.1.1), hth1⟩ : Arc D) = e₂ := Subtype.ext (Prod.ext h2eq h3eq.symm)
      exact ht1_ne2 (heq_e2 ▸ hmem1)
    · -- b.2 = a.1, e₂.2 = a.1, b.2 = e₂.1 => e₂.1 = e₂.2
      exact D.loopless _ (by have h := e₂.2; rw [← h3eq, h1eq, ← h2eq] at h; exact h)
    · -- b.2 = a.1, e₂.2 = a.1, e₂.2 = b.1 => b.2 = b.1
      exact D.loopless _ (by have h := b.2; rw [h1eq, ← h2eq, h3eq] at h; exact h)

/-- **Local Conflict Geometry under `MultLeThree D`:**
`Δ(H(D)) ≤ 6`, `H(D)` is `K₄`-free, diamond-free, and every open neighborhood `N_H(t)` has
maximum degree `≤ 1` (each neighbor of `t` is adjacent to at most one other neighbor of `t`). -/
theorem multLeThree_conflict_structure (D : Digraph V) (hmult : MultLeThree D) :
    (∀ t : DirTri D, (triangleAdjGraph D).degree t ≤ 6) ∧
    (triangleAdjGraph D).CliqueFree 4 ∧
    (∀ t u v₁ v₂ : DirTri D,
      (triangleAdjGraph D).Adj t u →
      (triangleAdjGraph D).Adj t v₁ → (triangleAdjGraph D).Adj t v₂ →
      (triangleAdjGraph D).Adj u v₁ → (triangleAdjGraph D).Adj u v₂ → v₁ = v₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (triangleAdjGraph D).neighborFinset t ⊆
        (triArcs D t).biUnion (fun e => (trisContaining D e).erase t) := fun t' ht' => by
      obtain ⟨hne, e, h1, h2⟩ := (SimpleGraph.mem_neighborFinset (triangleAdjGraph D) t t').mp ht'
      exact Finset.mem_biUnion.mpr ⟨e, mem_triArcs.mpr h1, Finset.mem_erase.mpr ⟨hne.symm, mem_trisContaining.mpr h2⟩⟩
    calc ((triangleAdjGraph D).neighborFinset t).card
        ≤ ((triArcs D t).biUnion (fun e => (trisContaining D e).erase t)).card := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ triArcs D t, ((trisContaining D e).erase t).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ triArcs D t, 2 := Finset.sum_le_sum fun e he => by
          rw [Finset.card_erase_of_mem (mem_trisContaining.mpr (mem_triArcs.mp he))]
          have := hmult e; omega
      _ = 6 := by simp [triArcs_card]
  · intro s hs
    have hcard : 3 ≤ s.card := by rw [hs.2]; omega
    obtain ⟨e₀, he₀⟩ := clique_common_spine_of_card_ge_three D s hs.1 hcard
    have hsub : s ⊆ trisContaining D e₀ := fun t ht => mem_trisContaining.mpr (he₀ t ht)
    have hle := (Finset.card_le_card hsub).trans (hmult e₀)
    rw [hs.2] at hle; omega
  · intro t u v₁ v₂ htu htv1 htv2 huv1 huv2
    by_contra hne
    have htu_ne : t ≠ u := htu.1
    have htv1_ne : t ≠ v₁ := htv1.1
    have htv2_ne : t ≠ v₂ := htv2.1
    have huv1_ne : u ≠ v₁ := huv1.1
    have huv2_ne : u ≠ v₂ := huv2.1
    have hc1 : ({t, u, v₁} : Finset (DirTri D)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [htu_ne, htv1_ne]), Finset.card_pair huv1_ne]
    have hc2 : ({t, u, v₂} : Finset (DirTri D)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [htu_ne, htv2_ne]), Finset.card_pair huv2_ne]
    have hcl1 : (triangleAdjGraph D).IsClique (({t, u, v₁} : Finset (DirTri D)) : Set (DirTri D)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact htu
      · exact htv1
      · exact htu.symm
      · exact absurd rfl hxy
      · exact huv1
      · exact htv1.symm
      · exact huv1.symm
      · exact absurd rfl hxy
    have hcl2 : (triangleAdjGraph D).IsClique (({t, u, v₂} : Finset (DirTri D)) : Set (DirTri D)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact htu
      · exact htv2
      · exact htu.symm
      · exact absurd rfl hxy
      · exact huv2
      · exact htv2.symm
      · exact huv2.symm
      · exact absurd rfl hxy
    obtain ⟨e₁, he1⟩ := clique_common_spine_of_card_ge_three D {t, u, v₁} hcl1 (by omega)
    obtain ⟨e₂, he2⟩ := clique_common_spine_of_card_ge_three D {t, u, v₂} hcl2 (by omega)
    have heq : e₁ = e₂ := by
      by_contra hne_e
      exact dirC3_incidence_no_four_cycle D htu_ne hne_e
        (he1 t (by simp)) (he2 t (by simp)) (he1 u (by simp)) (he2 u (by simp))
    have hsub4 : ({t, u, v₁, v₂} : Finset (DirTri D)) ⊆ trisContaining D e₁ := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx | hx
      · rw [hx]; exact mem_trisContaining.mpr (he1 t (by simp))
      · rw [hx]; exact mem_trisContaining.mpr (he1 u (by simp))
      · rw [hx]; exact mem_trisContaining.mpr (he1 v₁ (by simp))
      · rw [hx]; exact mem_trisContaining.mpr (heq ▸ he2 v₂ (by simp))
    have h4 : ({t, u, v₁, v₂} : Finset (DirTri D)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [htu_ne, htv1_ne, htv2_ne]),
        Finset.card_insert_of_notMem (by simp [huv1_ne, huv2_ne]),
        Finset.card_pair hne]
    have hle := (Finset.card_le_card hsub4).trans (hmult e₁)
    omega

end GirthGeEight

/-! ## Section 3: Theorem B.2 — Odd-Multiplicity Mod-2 Eulerian Boundary Parity -/

section OddBoundaryParity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Double counting of incidences in a triangle family `S`:
`∑ e, |(S.filter (triHasArc D · e))| = 3 * S.card`. -/
lemma sum_arc_mult_eq_three_mul (D : Digraph V) (S : Finset (DirTri D)) :
    ∑ e : Arc D, (S.filter fun t => triHasArc D t e).card = 3 * S.card := by
  calc ∑ e : Arc D, (S.filter fun t => triHasArc D t e).card
      = ∑ e : Arc D, ∑ t ∈ S, (if triHasArc D t e then 1 else 0) :=
          Finset.sum_congr rfl fun e _ => by rw [Finset.card_filter]
    _ = ∑ t ∈ S, ∑ e : Arc D, (if triHasArc D t e then 1 else 0) := Finset.sum_comm
    _ = ∑ t ∈ S, (triArcs D t).card := Finset.sum_congr rfl fun t _ => by
          rw [triArcs, Finset.card_filter]
    _ = ∑ _t ∈ S, 3 := Finset.sum_congr rfl fun t _ => triArcs_card t
    _ = 3 * S.card := by simp [mul_comm]

/-- For each single directed triangle `t` and vertex `v`, the number of arcs of `t` leaving `v`
equals the number of arcs of `t` entering `v`. -/
private lemma tri_out_eq_in_at_vert (D : Digraph V) (t : DirTri D) (v : V) :
    (Finset.univ.filter fun e : Arc D => e.1.1 = v ∧ triHasArc D t e).card =
    (Finset.univ.filter fun e : Arc D => e.1.2 = v ∧ triHasArc D t e).card := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne t
  let e1 : Arc D := ⟨(t.1.1, t.1.2.1), t.2.1⟩
  let e2 : Arc D := ⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩
  let e3 : Arc D := ⟨(t.1.2.2, t.1.1), t.2.2.2.1⟩
  have hL : (Finset.univ.filter fun e : Arc D => e.1.1 = v ∧ triHasArc D t e) =
      ({e1, e2, e3} : Finset (Arc D)).filter (fun e => e.1.1 = v) := by
    ext e
    simp [triHasArc, Subtype.ext_iff, e1, e2, e3, and_comm]
  have hR : (Finset.univ.filter fun e : Arc D => e.1.2 = v ∧ triHasArc D t e) =
      ({e1, e2, e3} : Finset (Arc D)).filter (fun e => e.1.2 = v) := by
    ext e
    simp [triHasArc, Subtype.ext_iff, e1, e2, e3, and_comm]
  rw [hL, hR]
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  dsimp only [e1, e2, e3]
  by_cases hv1 : t.1.1 = v <;> by_cases hv2 : t.1.2.1 = v <;> by_cases hv3 : t.1.2.2 = v
  · exfalso; exact h12 (hv1.trans hv2.symm)
  · exfalso; exact h12 (hv1.trans hv2.symm)
  · exfalso; exact h31 (hv3.trans hv1.symm)
  · simp [hv1, hv2, hv3]
  · exfalso; exact h23 (hv2.trans hv3.symm)
  · simp [hv1, hv2, hv3]
  · simp [hv1, hv2, hv3]
  · simp [hv1, hv2, hv3]

/-- **Theorem B.2(1) (`odd_multiplicity_eulerian_boundary_mod2`):**
For every finite loopless digraph `D` (arbitrary multiplicity, digons allowed) and every subset
`S ⊆ DirTri D`, the odd-multiplicity boundary `oddBoundary D S` is mod-2 Eulerian at every vertex:
`deg⁺_{B_odd}(v) ≡ deg⁻_{B_odd}(v) (mod 2)`. -/
theorem odd_multiplicity_eulerian_boundary_mod2 (D : Digraph V) (S : Finset (DirTri D)) (v : V) :
    ((oddBoundary D S).filter fun e => e.1.1 = v).card % 2 =
    ((oddBoundary D S).filter fun e => e.1.2 = v).card % 2 := by
  -- Exact multiplicity balance at `v`: `∑_{out v} m_S(e) = ∑_{in v} m_S(e)`.
  have hbal :
      ∑ e ∈ Finset.univ.filter (fun e : Arc D => e.1.1 = v),
        (S.filter fun t => triHasArc D t e).card =
      ∑ e ∈ Finset.univ.filter (fun e : Arc D => e.1.2 = v),
        (S.filter fun t => triHasArc D t e).card := by
    calc ∑ e ∈ Finset.univ.filter (fun e : Arc D => e.1.1 = v),
            (S.filter fun t => triHasArc D t e).card
        = ∑ e ∈ Finset.univ.filter (fun e : Arc D => e.1.1 = v),
            ∑ t ∈ S, (if triHasArc D t e then 1 else 0) :=
            Finset.sum_congr rfl fun e _ => by rw [Finset.card_filter]
      _ = ∑ t ∈ S, ∑ e ∈ Finset.univ.filter (fun e : Arc D => e.1.1 = v),
            (if triHasArc D t e then 1 else 0) := Finset.sum_comm
      _ = ∑ t ∈ S, (Finset.univ.filter fun e : Arc D => e.1.1 = v ∧ triHasArc D t e).card :=
            Finset.sum_congr rfl fun t _ => by
              rw [← Finset.card_filter, Finset.filter_filter]
      _ = ∑ t ∈ S, (Finset.univ.filter fun e : Arc D => e.1.2 = v ∧ triHasArc D t e).card :=
            Finset.sum_congr rfl fun t _ => tri_out_eq_in_at_vert D t v
      _ = ∑ t ∈ S, ∑ e ∈ Finset.univ.filter (fun e : Arc D => e.1.2 = v),
            (if triHasArc D t e then 1 else 0) :=
            Finset.sum_congr rfl fun t _ => by
              rw [← Finset.card_filter, Finset.filter_filter]
      _ = ∑ e ∈ Finset.univ.filter (fun e : Arc D => e.1.2 = v),
            ∑ t ∈ S, (if triHasArc D t e then 1 else 0) := Finset.sum_comm
      _ = ∑ e ∈ Finset.univ.filter (fun e : Arc D => e.1.2 = v),
            (S.filter fun t => triHasArc D t e).card :=
            Finset.sum_congr rfl fun e _ => by rw [Finset.card_filter]
  have hmod : ∀ (A : Finset (Arc D)) (f : Arc D → ℕ),
      (∑ e ∈ A, f e) % 2 = (A.filter fun e => Odd (f e)).card % 2 := by
    intro A f
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A' ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      by_cases hodd : Odd (f a)
      · rw [ite_eq_left hodd, Finset.card_insert_of_notMem (by simp [ha])]
        obtain ⟨k, hk⟩ := hodd
        omega
      · rw [ite_eq_right hodd]
        have hev : Even (f a) := Nat.not_odd_iff_even.mp hodd
        obtain ⟨k, hk⟩ := hev
        omega
  have h1 := hmod (Finset.univ.filter fun e : Arc D => e.1.1 = v)
    (fun e => (S.filter fun t => triHasArc D t e).card)
  have h2 := hmod (Finset.univ.filter fun e : Arc D => e.1.2 = v)
    (fun e => (S.filter fun t => triHasArc D t e).card)
  have hf1 : ((Finset.univ.filter fun e : Arc D => e.1.1 = v).filter
      fun e => Odd (S.filter fun t => triHasArc D t e).card) =
      (oddBoundary D S).filter fun e => e.1.1 = v := by
    ext e; simp [oddBoundary, and_comm]
  have hf2 : ((Finset.univ.filter fun e : Arc D => e.1.2 = v).filter
      fun e => Odd (S.filter fun t => triHasArc D t e).card) =
      (oddBoundary D S).filter fun e => e.1.2 = v := by
    ext e; simp [oddBoundary, and_comm]
  rw [hf1] at h1; rw [hf2] at h2
  rw [← h1, ← h2, hbal]

/-- **Theorem B.2(2) (`odd_multiplicity_boundary_ne_one_two`):**
For every finite loopless digraph `D` and `S ⊆ DirTri D`:
- `|oddBoundary D S| ≠ 1` unconditionally (even with digons!), and
- if `D.IsOriented`, then `|oddBoundary D S| ≠ 2`. -/
theorem odd_multiplicity_boundary_ne_one_two (D : Digraph V) (S : Finset (DirTri D)) :
    (oddBoundary D S).card ≠ 1 ∧
    (D.IsOriented → (oddBoundary D S).card ≠ 2) := by
  constructor
  · intro h1
    obtain ⟨e, heq⟩ := Finset.card_eq_one.mp h1
    have hpar := odd_multiplicity_eulerian_boundary_mod2 D S e.1.1
    rw [heq, Finset.filter_singleton, Finset.filter_singleton] at hpar
    have hne : e.1.2 ≠ e.1.1 := fun h => D.loopless _ (h ▸ e.2)
    simp [hne] at hpar
  · intro hOr h2
    obtain ⟨e₁, e₂, hne, heq⟩ := Finset.card_eq_two.mp h2
    have h1_loop : e₁.1.2 ≠ e₁.1.1 := fun h => D.loopless _ (h ▸ e₁.2)
    have h2_loop : e₂.1.2 ≠ e₂.1.1 := fun h => D.loopless _ (h ▸ e₂.2)
    have hp1 := odd_multiplicity_eulerian_boundary_mod2 D S e₁.1.1
    have hp2 := odd_multiplicity_eulerian_boundary_mod2 D S e₁.1.2
    have hp3 := odd_multiplicity_eulerian_boundary_mod2 D S e₂.1.1
    rw [heq] at hp1 hp2 hp3
    by_cases htail : e₂.1.1 = e₁.1.1
    · -- Same tail: at `e₁.1.2`, `e₁` enters and does not leave, while `e₂` cannot leave `e₁.1.2`
      -- (since `e₂.1.1 = e₁.1.1 ≠ e₁.1.2`) and cannot enter `e₁.1.2` (else `e₂ = e₁`).
      have h2_out : e₂.1.1 ≠ e₁.1.2 := by rw [htail]; exact h1_loop.symm
      have h2_in : e₂.1.2 ≠ e₁.1.2 := fun h =>
        hne (Subtype.ext (Prod.ext htail.symm h.symm))
      rw [Finset.filter_insert, Finset.filter_singleton, Finset.filter_insert, Finset.filter_singleton] at hp2
      simp [h1_loop.symm, h2_out, h2_in] at hp2
    · -- Distinct tails: parity at `e₁.1.1` forces `e₂.1.2 = e₁.1.1`, and at `e₂.1.1` forces `e₁.1.2 = e₂.1.1`!
      rw [Finset.filter_insert, Finset.filter_singleton, Finset.filter_insert, Finset.filter_singleton] at hp1 hp3
      have h21 : e₂.1.2 = e₁.1.1 := by
        by_contra h
        simp [htail, h1_loop, h] at hp1
      have h12 : e₁.1.2 = e₂.1.1 := by
        by_contra h
        simp [Ne.symm htail, h2_loop, h] at hp3
      have ha1 : D.adj e₁.1.1 e₂.1.1 := h12 ▸ e₁.2
      have ha2 : D.adj e₂.1.1 e₁.1.1 := h21 ▸ e₂.2
      exact hOr _ _ ha1 ha2

/-- **Corollary (`multLeThree_privateArcFree_threeBooks_zero_or_ge_three`):**
In any oriented `MultLeThree` digraph, if a triangle subsystem `S` has no `S`-private arcs
(`∀ e, |S ∩ B(e)| ≠ 1`), then the number of `S`-3-books is either `0` or `≥ 3`. -/
theorem multLeThree_privateArcFree_threeBooks_zero_or_ge_three (D : Digraph V)
    (hOr : D.IsOriented) (hmult : MultLeThree D) (S : Finset (DirTri D))
    (hnopriv : ∀ e : Arc D, (S.filter fun t => triHasArc D t e).card ≠ 1) :
    (Finset.univ.filter fun e : Arc D => (S.filter fun t => triHasArc D t e).card = 3).card = 0 ∨
    3 ≤ (Finset.univ.filter fun e : Arc D => (S.filter fun t => triHasArc D t e).card = 3).card := by
  have heq : oddBoundary D S =
      Finset.univ.filter fun e : Arc D => (S.filter fun t => triHasArc D t e).card = 3 := by
    ext e
    simp only [oddBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
    have hle : (S.filter fun t => triHasArc D t e).card ≤ 3 :=
      (Finset.card_le_card (fun t ht => mem_trisContaining.mpr (Finset.mem_filter.mp ht).2)).trans (hmult e)
    have hne1 := hnopriv e
    constructor
    · intro ⟨k, hk⟩; omega
    · intro h3; exact ⟨1, by omega⟩
  have ⟨h1, h2⟩ := odd_multiplicity_boundary_ne_one_two D S
  have h2' := h2 hOr
  rw [heq] at h1 h2'
  omega

end OddBoundaryParity

/-! ## Section 4: Theorem B.3 — `C₅`-Rigidity Forces `I(5, 2)` & `K₄`-Free `MultLeTwo` `7 / 10` Tuza -/

section C5Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper for `conflict_c5_forces_I52`: when at least 3 of the 5 step signs around the 5-cycle are
`true`, the only consistent pattern is `+++++`, which realizes `I(5, 2)` on 5 distinct vertices. -/
private lemma conflict_c5_forces_I52_of_ge_three (D : Digraph V) (hOr : D.IsOriented)
    (T : Fin 5 → DirTri D) (e : Fin 5 → Arc D)
    (hT_inj : Function.Injective T) (he_inj : Function.Injective e)
    (h1 : ∀ i : Fin 5, triHasArc D (T i) (e i))
    (h2 : ∀ i : Fin 5, triHasArc D (T i) (e (i + 1)))
    (s : Fin 5 → Bool)
    (hs : ∀ i : Fin 5,
      (s i = true ∧ (e i).1.2 = (e (i + 1)).1.1 ∧
        ∃ h : D.adj (e (i + 1)).1.2 (e i).1.1, triHasArc D (T i) ⟨((e (i + 1)).1.2, (e i).1.1), h⟩) ∨
      (s i = false ∧ (e (i + 1)).1.2 = (e i).1.1 ∧
        ∃ h : D.adj (e i).1.2 (e (i + 1)).1.1, triHasArc D (T i) ⟨((e i).1.2, (e (i + 1)).1.1), h⟩))
    (hcnt : 3 ≤ (Finset.univ.filter fun i : Fin 5 => s i = true).card) :
    ∃ v : Fin 5 → V, Function.Injective v ∧
      ∀ i : Fin 5, D.adj (v i) (v (i + 1)) ∧ D.adj (v (i + 2)) (v i) := by
  -- Helper extracting the `+` and `-` step equations cleanly.
  have hpos : ∀ i : Fin 5, s i = true →
      (e i).1.2 = (e (i + 1)).1.1 ∧
      ∃ h : D.adj (e (i + 1)).1.2 (e i).1.1, triHasArc D (T i) ⟨((e (i + 1)).1.2, (e i).1.1), h⟩ := by
    intro i hi
    rcases hs i with ⟨_, h⟩ | ⟨hf, _⟩
    · exact h
    · simp [hi] at hf
  have hneg : ∀ i : Fin 5, s i = false →
      (e (i + 1)).1.2 = (e i).1.1 ∧
      ∃ h : D.adj (e i).1.2 (e (i + 1)).1.1, triHasArc D (T i) ⟨((e i).1.2, (e (i + 1)).1.1), h⟩ := by
    intro i hi
    rcases hs i with ⟨ht, _⟩ | ⟨_, h⟩
    · simp [hi] at ht
    · exact h
  -- Eliminate the three non-all-true orbit patterns up to cyclic shift `k : Fin 5`.
  have hno_41 : ∀ k : Fin 5,
      s k = true → s (k + 1) = true → s (k + 2) = true → s (k + 3) = true → s (k + 4) = false → False := by
    intro k hk0 hk1 hk2 hk3 hk4
    have p0 := (hpos k hk0).1
    obtain ⟨p1, hth1, hmem1⟩ := hpos (k + 1) hk1
    have p2 := (hpos (k + 2) hk2).1
    have p3 := (hpos (k + 3) hk3).1
    have p4 := (hneg (k + 4) hk4).1
    have hidx1 : (k + 1) + 1 = k + 2 := add_assoc k 1 1
    have hidx2 : (k + 2) + 1 = k + 3 := add_assoc k 2 1
    have hidx3 : (k + 3) + 1 = k + 4 := add_assoc k 3 1
    have hidx4 : (k + 4) + 1 = k := by
      have : (4 + 1 : Fin 5) = 0 := by decide
      rw [add_assoc, this, add_zero]
    simp only [hidx1] at p1 hth1 hmem1
    rw [hidx2] at p2
    rw [hidx3] at p3
    rw [hidx4] at p4
    -- Now `e(k + 3) = (e(k + 2).2, e(k + 1).1)` lies in `T(k + 1)`!
    have he3_eq : (⟨((e (k + 2)).1.2, (e (k + 1)).1.1), hth1⟩ : Arc D) = e (k + 3) := by
      apply Subtype.ext
      apply Prod.ext
      · exact p2
      · exact p0.symm.trans (p4.trans p3.symm)
    have ht1_e3 : triHasArc D (T (k + 1)) (e (k + 3)) := he3_eq ▸ hmem1
    have ht1_e2 : triHasArc D (T (k + 1)) (e (k + 2)) := hidx1 ▸ h2 (k + 1)
    have ht2_e2 : triHasArc D (T (k + 2)) (e (k + 2)) := h1 (k + 2)
    have ht2_e3 : triHasArc D (T (k + 2)) (e (k + 3)) := hidx2 ▸ h2 (k + 2)
    have he23 : e (k + 2) ≠ e (k + 3) := fun h => by
      have := he_inj h
      have : (2 : Fin 5) = 3 := add_left_cancel this
      exact absurd this (by decide)
    have ht12 := dirTri_unique_of_two_arcs_general he23 ht1_e2 ht1_e3 ht2_e2 ht2_e3
    have : k + 1 = k + 2 := hT_inj ht12
    have : (1 : Fin 5) = 2 := add_left_cancel this
    exact absurd this (by decide)
  have hno_32_adj : ∀ k : Fin 5,
      s k = true → s (k + 1) = true → s (k + 2) = true → s (k + 3) = false → s (k + 4) = false → False := by
    intro k hk0 hk1 hk2 hk3 hk4
    have p0 := (hpos k hk0).1
    obtain ⟨_, hth1, _⟩ := hpos (k + 1) hk1
    have p2 := (hpos (k + 2) hk2).1
    have p3 := (hneg (k + 3) hk3).1
    have p4 := (hneg (k + 4) hk4).1
    have hidx1 : (k + 1) + 1 = k + 2 := add_assoc k 1 1
    have hidx2 : (k + 2) + 1 = k + 3 := add_assoc k 2 1
    have hidx3 : (k + 3) + 1 = k + 4 := add_assoc k 3 1
    have hidx4 : (k + 4) + 1 = k := by
      have : (4 + 1 : Fin 5) = 0 := by decide
      rw [add_assoc, this, add_zero]
    rw [hidx1] at hth1
    rw [hidx2] at p2
    rw [hidx3] at p3
    rw [hidx4] at p4
    -- `hth1 : D.adj (e (k + 2)).1.2 (e (k + 1)).1.1` = `D.adj (e (k + 4)).1.2 (e (k + 4)).1.1` = reverse of `e (k + 4)`!
    have hrev : D.adj (e (k + 4)).1.2 (e (k + 4)).1.1 := by
      rw [p3, ← p2, ← p4, p0]
      exact hth1
    exact hOr _ _ (e (k + 4)).2 hrev
  have hno_32_nonadj : ∀ k : Fin 5,
      s k = true → s (k + 1) = true → s (k + 2) = false → s (k + 3) = true → s (k + 4) = false → False := by
    intro k hk0 hk1 hk2 hk3 hk4
    have p0 := (hpos k hk0).1
    have p1 := (hpos (k + 1) hk1).1
    have p2 := (hneg (k + 2) hk2).1
    have p3 := (hpos (k + 3) hk3).1
    have p4 := (hneg (k + 4) hk4).1
    have hidx1 : (k + 1) + 1 = k + 2 := add_assoc k 1 1
    have hidx2 : (k + 2) + 1 = k + 3 := add_assoc k 2 1
    have hidx3 : (k + 3) + 1 = k + 4 := add_assoc k 3 1
    have hidx4 : (k + 4) + 1 = k := by
      have : (4 + 1 : Fin 5) = 0 := by decide
      rw [add_assoc, this, add_zero]
    rw [hidx1] at p1; rw [hidx2] at p2; rw [hidx3] at p3; rw [hidx4] at p4
    have hloop : (e (k + 1)).1.2 = (e (k + 1)).1.1 :=
      p1.trans (p2.symm.trans (p3.trans (p4.symm.trans p0)))
    exact D.loopless _ (hloop ▸ (e (k + 1)).2)
  -- Check that `∀ i, s i = true` by exhaustive case analysis on the 5 booleans `s 0..s 4`!
  have hall_true : ∀ i : Fin 5, s i = true := by
    have hcard_eq : (Finset.univ.filter fun i : Fin 5 => s i = true).card =
        (if s 0 then 1 else 0) + (if s 1 then 1 else 0) + (if s 2 then 1 else 0) +
        (if s 3 then 1 else 0) + (if s 4 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_five]
    cases hb0 : s 0 <;> cases hb1 : s 1 <;> cases hb2 : s 2 <;>
      cases hb3 : s 3 <;> cases hb4 : s 4
    all_goals
      simp only [hb0, hb1, hb2, hb3, hb4, ↓reduceIte, Bool.false_eq_true] at hcard_eq
    all_goals
      first
      | (intro i; fin_cases i <;> assumption)
      | omega
      | exact False.elim (hno_41 0 hb0 hb1 hb2 hb3 hb4)
      | exact False.elim (hno_41 1 hb1 hb2 hb3 hb4 hb0)
      | exact False.elim (hno_41 2 hb2 hb3 hb4 hb0 hb1)
      | exact False.elim (hno_41 3 hb3 hb4 hb0 hb1 hb2)
      | exact False.elim (hno_41 4 hb4 hb0 hb1 hb2 hb3)
      | exact False.elim (hno_32_adj 0 hb0 hb1 hb2 hb3 hb4)
      | exact False.elim (hno_32_adj 1 hb1 hb2 hb3 hb4 hb0)
      | exact False.elim (hno_32_adj 2 hb2 hb3 hb4 hb0 hb1)
      | exact False.elim (hno_32_adj 3 hb3 hb4 hb0 hb1 hb2)
      | exact False.elim (hno_32_adj 4 hb4 hb0 hb1 hb2 hb3)
      | exact False.elim (hno_32_nonadj 0 hb0 hb1 hb2 hb3 hb4)
      | exact False.elim (hno_32_nonadj 1 hb1 hb2 hb3 hb4 hb0)
      | exact False.elim (hno_32_nonadj 2 hb2 hb3 hb4 hb0 hb1)
      | exact False.elim (hno_32_nonadj 3 hb3 hb4 hb0 hb1 hb2)
      | exact False.elim (hno_32_nonadj 4 hb4 hb0 hb1 hb2 hb3)
  -- Pattern `+++++`: define `v i := (e i).1.1`.
  let v : Fin 5 → V := fun i => (e i).1.1
  have hadj1 : ∀ i : Fin 5, D.adj (v i) (v (i + 1)) := fun i => by
    have hp := (hpos i (hall_true i)).1
    dsimp only [v]; rw [← hp]; exact (e i).2
  have hadj2 : ∀ i : Fin 5, D.adj (v (i + 2)) (v i) := fun i => by
    obtain ⟨_, hth, _⟩ := hpos i (hall_true i)
    have hp1 := (hpos (i + 1) (hall_true (i + 1))).1
    have hidx : (i + 1) + 1 = i + 2 := add_assoc i 1 1
    dsimp only [v]; rw [← hidx, ← hp1]; exact hth
  refine ⟨v, ?_, fun i => ⟨hadj1 i, hadj2 i⟩⟩
  intro i j hij
  by_contra hne
  have hcases : j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2 := by
    fin_cases i <;> fin_cases j <;> simp at hne ⊢
  rcases hcases with rfl | rfl | rfl | rfl
  · exact D.loopless _ (hij ▸ hadj1 i)
  · exact D.loopless _ (hij ▸ hadj2 i)
  · exact D.loopless _ (hij ▸ hadj1 j)
  · exact D.loopless _ (hij ▸ hadj2 j)

/-- **Theorem B.3(1) (`conflict_c5_forces_I52`):**
In ANY oriented (digon-free) digraph `D`, if 5 distinct directed triangles `T : Fin 5 → DirTri D`
form a 5-cycle across 5 distinct shared arcs `e : Fin 5 → Arc D` (with `e i, e(i+1) ∈ T i`),
then `D` contains an isomorphic copy of the `I(5, 2)` 5-vertex tournament (and in particular a
`K₅` and `K₄` in `underlyingGraph D`). -/
theorem conflict_c5_forces_I52 (D : Digraph V) (hOr : D.IsOriented)
    (T : Fin 5 → DirTri D) (e : Fin 5 → Arc D)
    (hT_inj : Function.Injective T) (he_inj : Function.Injective e)
    (h1 : ∀ i : Fin 5, triHasArc D (T i) (e i))
    (h2 : ∀ i : Fin 5, triHasArc D (T i) (e (i + 1))) :
    ∃ v : Fin 5 → V, Function.Injective v ∧
      ∀ i : Fin 5, D.adj (v i) (v (i + 1)) ∧ D.adj (v (i + 2)) (v i) := by
  have hstep : ∀ i : Fin 5,
      ∃ b : Bool,
        (b = true ∧ (e i).1.2 = (e (i + 1)).1.1 ∧
          ∃ h : D.adj (e (i + 1)).1.2 (e i).1.1, triHasArc D (T i) ⟨((e (i + 1)).1.2, (e i).1.1), h⟩) ∨
        (b = false ∧ (e (i + 1)).1.2 = (e i).1.1 ∧
          ∃ h : D.adj (e i).1.2 (e (i + 1)).1.1, triHasArc D (T i) ⟨((e i).1.2, (e (i + 1)).1.1), h⟩) := by
    intro i
    have hne : e i ≠ e (i + 1) := fun h => by
      have : i = i + 1 := he_inj h
      fin_cases i <;> simp at this
    rcases dirTri_two_arcs_meet hne (h1 i) (h2 i) with ⟨h, heq, hm⟩ | ⟨h, heq, hm⟩
    · exact ⟨true, Or.inl ⟨rfl, heq, h, hm⟩⟩
    · exact ⟨false, Or.inr ⟨rfl, heq, h, hm⟩⟩
  let s : Fin 5 → Bool := fun i => (hstep i).choose
  have hs := fun i => (hstep i).choose_spec
  by_cases hcnt : 3 ≤ (Finset.univ.filter fun i : Fin 5 => s i = true).card
  · exact conflict_c5_forces_I52_of_ge_three D hOr T e hT_inj he_inj h1 h2 s hs hcnt
  · -- Reverse the 5-cycle indexing (`e' i = e (-i)`, `T' i = T (-(i + 1))`), flipping every sign!
    let e' : Fin 5 → Arc D := fun i => e (-i)
    let T' : Fin 5 → DirTri D := fun i => T (-(i + 1))
    let s' : Fin 5 → Bool := fun i => !(s (-(i + 1)))
    have hT'_inj : Function.Injective T' := fun i j hij => by
      have : -(i + 1) = -(j + 1) := hT_inj hij
      have : i + 1 = j + 1 := neg_inj.mp this
      exact add_right_cancel this
    have he'_inj : Function.Injective e' := fun i j hij => neg_inj.mp (he_inj hij)
    have h1' : ∀ i : Fin 5, triHasArc D (T' i) (e' i) := fun i => by
      have hidx : -(i + 1) + 1 = -i := by fin_cases i <;> decide
      dsimp only [T', e']; rw [← hidx]; exact h2 (-(i + 1))
    have h2' : ∀ i : Fin 5, triHasArc D (T' i) (e' (i + 1)) := fun i => h1 (-(i + 1))
    have hs' : ∀ i : Fin 5,
        (s' i = true ∧ (e' i).1.2 = (e' (i + 1)).1.1 ∧
          ∃ h : D.adj (e' (i + 1)).1.2 (e' i).1.1, triHasArc D (T' i) ⟨((e' (i + 1)).1.2, (e' i).1.1), h⟩) ∨
        (s' i = false ∧ (e' (i + 1)).1.2 = (e' i).1.1 ∧
          ∃ h : D.adj (e' i).1.2 (e' (i + 1)).1.1, triHasArc D (T' i) ⟨((e' i).1.2, (e' (i + 1)).1.1), h⟩) := by
      intro i
      have hidx : -(i + 1) + 1 = -i := by fin_cases i <;> decide
      rcases hs (-(i + 1)) with ⟨ht, heq, hth, hm⟩ | ⟨hf, heq, hth, hm⟩
      · right
        simp only [hidx] at heq hth hm
        have hs1 : s' i = false := by dsimp only [s', s]; rw [ht]; rfl
        exact ⟨hs1, heq, hth, hm⟩
      · left
        simp only [hidx] at heq hth hm
        have hs1 : s' i = true := by dsimp only [s', s]; rw [hf]; rfl
        exact ⟨hs1, heq, hth, hm⟩
    have hcnt' : 3 ≤ (Finset.univ.filter fun i : Fin 5 => s' i = true).card := by
      have hbij : (Finset.univ.filter fun i : Fin 5 => s' i = true).card =
          (Finset.univ.filter fun j : Fin 5 => s j = false).card :=
        Finset.card_bij (fun i _ => -(i + 1))
          (fun i hi => by
            have := (Finset.mem_filter.mp hi).2
            simp [s'] at this
            simp [this])
          (fun i _ j _ h => add_right_cancel (neg_inj.mp h))
          (fun j hj => ⟨-(j + 1), by
            have h1 := (Finset.mem_filter.mp hj).2
            have hinv : -(-(j + 1) + 1) = j := by fin_cases j <;> decide
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [s']; rw [hinv, h1]; rfl, by fin_cases j <;> decide⟩)
      have hsum : (Finset.univ.filter fun i : Fin 5 => s i = true).card +
          (Finset.univ.filter fun i : Fin 5 => s i = false).card = 5 := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
          (p := fun i => s i = true)
        simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
        exact h
      omega
    exact conflict_c5_forces_I52_of_ge_three D hOr T' e' hT'_inj he'_inj h1' h2' s' hs' hcnt'

omit [Fintype V] in
/-- Immediate `K₅`-clique extraction from `I(5, 2)` in `underlyingGraph D`. -/
lemma k5_clique_of_I52 (D : Digraph V) {v : Fin 5 → V} (hinj : Function.Injective v)
    (hI : ∀ i : Fin 5, D.adj (v i) (v (i + 1)) ∧ D.adj (v (i + 2)) (v i)) :
    (underlyingGraph D).IsNClique 5 (Finset.univ.image v) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := fun h => hxy (congrArg v h)
    have hcases : j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2 := by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Or.inl (hI i).1
    · exact Or.inr (hI i).2
    · exact Or.inr (hI j).1
    · exact Or.inl (hI j).2
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Any induced `cycleGraph5` in `triangleAdjGraph D` (for oriented `D`) forces `K₅` in
`underlyingGraph D`. -/
theorem induced_c5_forces_k5 (D : Digraph V) (hOr : D.IsOriented)
    (S : Finset (DirTri D))
    (iso : (triangleAdjGraph D).induce (S : Set (DirTri D)) ≃g cycleGraph5) :
    ¬ (underlyingGraph D).CliqueFree 5 := by
  intro hcf
  let T : Fin 5 → DirTri D := fun i => (iso.symm i).1
  have hT_inj : Function.Injective T := fun i j hij =>
    iso.symm.injective (Subtype.ext hij)
  have hc5_adj : ∀ i : Fin 5, cycleGraph5.Adj i (i + 1) := fun i => by
    fin_cases i <;> simp [cycleGraph5]
  have hc5_tf : ∀ a b c : Fin 5, cycleGraph5.Adj a b → cycleGraph5.Adj b c → ¬ cycleGraph5.Adj a c := by
    intro a b c hab hbc hac
    dsimp only [cycleGraph5] at hab hbc hac
    revert hab hbc hac
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  have hadjT : ∀ i : Fin 5, (triangleAdjGraph D).Adj (T i) (T (i + 1)) := fun i =>
    iso.symm.map_adj_iff.mpr (hc5_adj i)
  have hpick : ∀ i : Fin 5, ∃ a : Arc D, triHasArc D (T i) a ∧ triHasArc D (T (i + 1)) a := fun i => by
    obtain ⟨_, a, h1, h2⟩ := hadjT i
    exact ⟨a, h1, h2⟩
  let eRaw : Fin 5 → Arc D := fun i => (hpick i).choose
  have heRaw : ∀ i : Fin 5, triHasArc D (T i) (eRaw i) ∧ triHasArc D (T (i + 1)) (eRaw i) :=
    fun i => (hpick i).choose_spec
  -- Shift by 1: `e i := eRaw (i - 1)`, so `e i, e(i + 1) ∈ T i`.
  let e : Fin 5 → Arc D := fun i => eRaw (i - 1)
  have he_inj : Function.Injective e := by
    intro i j hij
    by_contra hne
    have hij' : i - 1 ≠ j - 1 := fun h => hne (sub_left_inj.mp h)
    -- Two distinct edges `{a, a+1}` and `{b, b+1}` of `C₅` share an arc, giving a 3-clique in `C₅`!
    let a := i - 1
    let b := j - 1
    have hab : a ≠ b := hij'
    have heq_ab : eRaw a = eRaw b := hij
    have hmem : ∀ x ∈ ({a, a + 1, b, b + 1} : Finset (Fin 5)), triHasArc D (T x) (eRaw a) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (heRaw a).1
      · exact (heRaw a).2
      · exact heq_ab ▸ (heRaw b).1
      · exact heq_ab ▸ (heRaw b).2
    have hall_adj : ∀ x ∈ ({a, a + 1, b, b + 1} : Finset (Fin 5)),
        ∀ y ∈ ({a, a + 1, b, b + 1} : Finset (Fin 5)), x ≠ y → cycleGraph5.Adj x y := by
      intro x hx y hy hxy
      exact iso.symm.map_adj_iff.mp ⟨fun h => hxy (hT_inj h), eRaw a, hmem x hx, hmem y hy⟩
    have h3_aux : ∀ u w : Fin 5, u ≠ w → ∃ x y z : Fin 5,
        x ∈ ({u, u + 1, w, w + 1} : Finset (Fin 5)) ∧
        y ∈ ({u, u + 1, w, w + 1} : Finset (Fin 5)) ∧
        z ∈ ({u, u + 1, w, w + 1} : Finset (Fin 5)) ∧
        x ≠ y ∧ y ≠ z ∧ x ≠ z := by
      intro u w huw
      have hcard_ge3 : 3 ≤ ({u, u + 1, w, w + 1} : Finset (Fin 5)).card := by
        have hu1 : u ≠ u + 1 := by fin_cases u <;> decide
        by_cases hwu1 : w = u + 1
        · have hw1_ne_u : w + 1 ≠ u := by rw [hwu1]; fin_cases u <;> decide
          have hw1_ne_u1 : w + 1 ≠ u + 1 := by rw [hwu1]; fin_cases u <;> decide
          have hsub : ({u, u + 1, w + 1} : Finset (Fin 5)) ⊆ {u, u + 1, w, w + 1} := by
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; tauto
          have h3c : ({u, u + 1, w + 1} : Finset (Fin 5)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hu1, hw1_ne_u.symm]), Finset.card_pair hw1_ne_u1.symm]
          exact h3c ▸ Finset.card_le_card hsub
        · have hsub : ({u, u + 1, w} : Finset (Fin 5)) ⊆ {u, u + 1, w, w + 1} := by
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; tauto
          have h3c : ({u, u + 1, w} : Finset (Fin 5)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hu1, huw]), Finset.card_pair (Ne.symm hwu1)]
          exact h3c ▸ Finset.card_le_card hsub
      obtain ⟨T3, hT3sub, hT3c⟩ := Finset.exists_subset_card_eq hcard_ge3
      obtain ⟨x, y, z, hxy, hxz, hyz, hT3eq⟩ := Finset.card_eq_three.mp hT3c
      exact ⟨x, y, z, hT3sub (hT3eq ▸ by simp), hT3sub (hT3eq ▸ by simp),
        hT3sub (hT3eq ▸ by simp), hxy, hyz, hxz⟩
    obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, hxz⟩ := h3_aux a b hab
    exact hc5_tf x y z (hall_adj x hx y hy hxy) (hall_adj y hy z hz hyz) (hall_adj x hx z hz hxz)
  have h1 : ∀ i : Fin 5, triHasArc D (T i) (e i) := fun i => by
    have hidx : (i - 1) + 1 = i := sub_add_cancel i 1
    have h := (heRaw (i - 1)).2
    rwa [hidx] at h
  have h2 : ∀ i : Fin 5, triHasArc D (T i) (e (i + 1)) := fun i => by
    have hidx : (i + 1) - 1 = i := add_sub_cancel_right i 1
    dsimp only [e]; rw [hidx]; exact (heRaw i).1
  obtain ⟨v, hv_inj, hI⟩ := conflict_c5_forces_I52 D hOr T e hT_inj he_inj h1 h2
  exact hcf _ (k5_clique_of_I52 D hv_inj hI)

/-- **Theorem B.3(2a) (`k5Free_multLeTwo_tuza_seven_tenths`):**
For every `K₅`-free oriented `MultLeTwo` digraph `D` (arbitrary private arcs!),
`triangleAdjGraph D` is `C₅`-free and **`7 * tauC3 D ≤ 10 * nuC3 D`**. -/
theorem k5Free_multLeTwo_tuza_seven_tenths (D : Digraph V)
    (hOr : D.IsOriented) (hmult : MultLeTwo D)
    (hk5 : (underlyingGraph D).CliqueFree 5) :
    7 * tauC3 D ≤ 10 * nuC3 D :=
  tuza_seven_tenths_of_c5Free D hmult fun S =>
    ⟨fun iso => induced_c5_forces_k5 D hOr S iso hk5⟩

/-- **Theorem B.3(2b) (`k4Free_multLeTwo_tuza_seven_tenths`):**
For every `K₄`-free oriented `MultLeTwo` digraph `D` (arbitrary private arcs!),
**`7 * tauC3 D ≤ 10 * nuC3 D`**. -/
theorem k4Free_multLeTwo_tuza_seven_tenths (D : Digraph V)
    (hOr : D.IsOriented) (hmult : MultLeTwo D)
    (hk4 : (underlyingGraph D).CliqueFree 4) :
    7 * tauC3 D ≤ 10 * nuC3 D :=
  k5Free_multLeTwo_tuza_seven_tenths D hOr hmult (hk4.mono (by omega))

end C5Rigidity

/-! ## Section 5: Theorem B.4 — Single-`T₁`-Arc Lemma, `MultLeThree` Bounds, `r`-Book Gluing & `ExactThreeReg` -/

section MultLeThreeTuza

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem B.4(1) (`single_T1_arc_lemma`, arbitrary multiplicity, digons allowed!):**
Let `I` be a maximum independent set of `triangleAdjGraph D` (`|I| = nuC3 D`), and let
`AI = ⋃_{t ∈ I} triArcs D t`. Then for every `t ∈ I`, at most ONE arc of `t` belongs to any
directed triangle hitting `AI` in exactly one arc. -/
theorem single_T1_arc_lemma (D : Digraph V) (I : Finset (DirTri D))
    (hI_ind : ∀ u ∈ I, ∀ v ∈ I, ¬ (triangleAdjGraph D).Adj u v)
    (hI_max : I.card = nuC3 D)
    {t : DirTri D} (ht : t ∈ I)
    {e₁ e₂ : Arc D} (he1 : triHasArc D t e₁) (he2 : triHasArc D t e₂)
    {t₁ t₂ : DirTri D}
    (ht1_e1 : triHasArc D t₁ e₁) (ht2_e2 : triHasArc D t₂ e₂)
    (ht1_one : (triArcs D t₁ ∩ I.biUnion (triArcs D)).card = 1)
    (ht2_one : (triArcs D t₂ ∩ I.biUnion (triArcs D)).card = 1) :
    e₁ = e₂ := by
  by_contra hne_e
  let AI : Finset (Arc D) := I.biUnion (triArcs D)
  have he1_AI : e₁ ∈ AI := Finset.mem_biUnion.mpr ⟨t, ht, mem_triArcs.mpr he1⟩
  have he2_AI : e₂ ∈ AI := Finset.mem_biUnion.mpr ⟨t, ht, mem_triArcs.mpr he2⟩
  -- Unique intersection of `t₁` (resp. `t₂`) with `AI` is `{e₁}` (resp. `{e₂}`).
  have huniq1 : triArcs D t₁ ∩ AI = {e₁} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ht1_one
    have hmem : e₁ ∈ ({a} : Finset (Arc D)) := ha ▸ Finset.mem_inter.mpr ⟨mem_triArcs.mpr ht1_e1, he1_AI⟩
    rw [← Finset.mem_singleton.mp hmem] at ha; exact ha
  have huniq2 : triArcs D t₂ ∩ AI = {e₂} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ht2_one
    have hmem : e₂ ∈ ({a} : Finset (Arc D)) := ha ▸ Finset.mem_inter.mpr ⟨mem_triArcs.mpr ht2_e2, he2_AI⟩
    rw [← Finset.mem_singleton.mp hmem] at ha; exact ha
  -- Neither `t₁` nor `t₂` lies in `I`.
  have ht1_notI : t₁ ∉ I := fun h => by
    have hsub : triArcs D t₁ ⊆ AI := Finset.subset_biUnion_of_mem _ h
    have h3 : (triArcs D t₁ ∩ AI).card = 3 := by
      rw [Finset.inter_eq_left.mpr hsub, triArcs_card]
    dsimp only [AI] at h3; omega
  have ht2_notI : t₂ ∉ I := fun h => by
    have hsub : triArcs D t₂ ⊆ AI := Finset.subset_biUnion_of_mem _ h
    have h3 : (triArcs D t₂ ∩ AI).card = 3 := by
      rw [Finset.inter_eq_left.mpr hsub, triArcs_card]
    dsimp only [AI] at h3; omega
  have ht1_ne_t2 : t₁ ≠ t₂ := fun h => by
    rw [h] at huniq1
    have : e₁ ∈ ({e₂} : Finset (Arc D)) := huniq2 ▸ huniq1 ▸ Finset.mem_singleton_self e₁
    exact hne_e (Finset.mem_singleton.mp this)
  -- `t₁` and `t₂` cannot share an arc (else 6-cycle with `t`!).
  have hno_12 : ¬ (triangleAdjGraph D).Adj t₁ t₂ := fun ⟨_, e₃, h31, h32⟩ => by
    have hne13 : e₁ ≠ e₃ := fun h => by
      have hm : e₁ ∈ triArcs D t₂ ∩ AI := Finset.mem_inter.mpr ⟨mem_triArcs.mpr (h ▸ h32), he1_AI⟩
      rw [huniq2, Finset.mem_singleton] at hm
      exact hne_e hm
    have hne23 : e₂ ≠ e₃ := fun h => by
      have hm : e₂ ∈ triArcs D t₁ ∩ AI := Finset.mem_inter.mpr ⟨mem_triArcs.mpr (h ▸ h31), he2_AI⟩
      rw [huniq1, Finset.mem_singleton] at hm
      exact hne_e hm.symm
    exact dirC3_incidence_no_six_cycle D (fun (h : t = t₁) => ht1_notI (h ▸ ht))
      (fun (h : t = t₂) => ht2_notI (h ▸ ht))
      ht1_ne_t2 hne_e hne13 hne23 he1 he2 ht1_e1 h31 ht2_e2 h32
  -- Neither `t₁` nor `t₂` is adjacent to any `u ∈ I.erase t`.
  have hno_1I : ∀ u ∈ I.erase t, ¬ (triangleAdjGraph D).Adj t₁ u := fun u hu ⟨_, a, ha1, hau⟩ => by
    obtain ⟨hut, huI⟩ := Finset.mem_erase.mp hu
    have ha_AI : a ∈ AI := Finset.mem_biUnion.mpr ⟨u, huI, mem_triArcs.mpr hau⟩
    have ha_eq : a = e₁ := Finset.mem_singleton.mp (huniq1 ▸ Finset.mem_inter.mpr ⟨mem_triArcs.mpr ha1, ha_AI⟩)
    exact hI_ind u huI t ht ⟨hut, e₁, ha_eq ▸ hau, he1⟩
  have hno_2I : ∀ u ∈ I.erase t, ¬ (triangleAdjGraph D).Adj t₂ u := fun u hu ⟨_, a, ha2, hau⟩ => by
    obtain ⟨hut, huI⟩ := Finset.mem_erase.mp hu
    have ha_AI : a ∈ AI := Finset.mem_biUnion.mpr ⟨u, huI, mem_triArcs.mpr hau⟩
    have ha_eq : a = e₂ := Finset.mem_singleton.mp (huniq2 ▸ Finset.mem_inter.mpr ⟨mem_triArcs.mpr ha2, ha_AI⟩)
    exact hI_ind u huI t ht ⟨hut, e₂, ha_eq ▸ hau, he2⟩
  -- Build larger independent set `I' = insert t₁ (insert t₂ (I.erase t))`.
  let I' : Finset (DirTri D) := insert t₁ (insert t₂ (I.erase t))
  have hI'_ind : ∀ u ∈ I', ∀ v ∈ I', ¬ (triangleAdjGraph D).Adj u v := by
    intro u hu v hv
    simp only [I', Finset.mem_insert] at hu hv
    rcases hu with rfl | rfl | hu <;> rcases hv with rfl | rfl | hv
    · exact (triangleAdjGraph D).loopless.irrefl _
    · exact hno_12
    · exact hno_1I v hv
    · exact fun h => hno_12 h.symm
    · exact (triangleAdjGraph D).loopless.irrefl _
    · exact hno_2I v hv
    · exact fun h => hno_1I u hu h.symm
    · exact fun h => hno_2I u hu h.symm
    · exact hI_ind u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
  have hI'_card : I'.card = I.card + 1 := by
    have hnot1 : t₁ ∉ insert t₂ (I.erase t) := by
      simp [ht1_ne_t2, ht1_notI]
    have hnot2 : t₂ ∉ I.erase t := fun h => ht2_notI (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_erase_of_mem ht]
    have hpos : 0 < I.card := Finset.card_pos.mpr ⟨t, ht⟩
    omega
  have hle := OrientedTuzaThreeHalves.card_le_indepNum hI'_ind
  rw [← nuC3_eq_indepNum_dual] at hle
  omega

/-- Elementary graph lemma: in a finite 2-regular simple graph on a nonempty vertex type,
there exists a simple cycle `f : Fin k → U` (`k ≥ 3`) whose vertex set is closed under adjacency. -/
private lemma exists_closed_cycle_of_two_reg {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [Nonempty U] (hreg : ∀ u : U, G.degree u = 2) :
    ∃ (k : ℕ) (hk : 3 ≤ k) (f : Fin k → U),
      Function.Injective f ∧
      (∀ i : Fin k, G.Adj (f i) (f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin k, ∀ w : U, G.Adj (f i) w → ∃ j : Fin k, f j = w) := by
  -- Step function: given adjacent `prev ~ curr`, pick the unique neighbor of `curr` ≠ `prev`.
  have hnext : ∀ prev curr : U, G.Adj prev curr →
      ∃ nxt : U, nxt ≠ prev ∧ G.Adj curr nxt ∧
        ∀ w : U, G.Adj curr w → w = prev ∨ w = nxt := by
    intro prev curr hadj
    have hcard : ((G.neighborFinset curr).erase prev).card = 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G curr prev).mpr hadj.symm),
        SimpleGraph.card_neighborFinset_eq_degree, hreg curr]
    obtain ⟨nxt, hset⟩ := Finset.card_eq_one.mp hcard
    have hmem : nxt ∈ (G.neighborFinset curr).erase prev := hset ▸ Finset.mem_singleton_self nxt
    obtain ⟨hne, hnb⟩ := Finset.mem_erase.mp hmem
    refine ⟨nxt, hne, (SimpleGraph.mem_neighborFinset G curr nxt).mp hnb, fun w hw => ?_⟩
    by_cases hwp : w = prev
    · exact Or.inl hwp
    · right
      have hw' : w ∈ (G.neighborFinset curr).erase prev :=
        Finset.mem_erase.mpr ⟨hwp, (SimpleGraph.mem_neighborFinset G curr w).mpr hw⟩
      rw [hset, Finset.mem_singleton] at hw'
      exact hw'
  -- Build an infinite non-backtracking walk `(seq n)` starting from `u₀ ~ u₁`.
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hN0 : 0 < (G.neighborFinset u₀).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u₀]; omega
  obtain ⟨u₁, hu1⟩ := Finset.card_pos.mp hN0
  have hadj01 : G.Adj u₀ u₁ := (SimpleGraph.mem_neighborFinset G u₀ u₁).mp hu1
  let walk : ℕ → {p : U × U // G.Adj p.1 p.2} :=
    Nat.rec ⟨(u₀, u₁), hadj01⟩ fun _ p =>
      ⟨(p.1.2, (hnext p.1.1 p.1.2 p.2).choose), (hnext p.1.1 p.1.2 p.2).choose_spec.2.1⟩
  let seq : ℕ → U := fun n => (walk n).1.1
  have hseq_adj : ∀ n : ℕ, G.Adj (seq n) (seq (n + 1)) := fun n => (walk n).2
  have hseq_noback : ∀ n : ℕ, seq (n + 2) ≠ seq n := fun n =>
    (hnext (walk n).1.1 (walk n).1.2 (walk n).2).choose_spec.1
  -- Pigeonhole gives a repeat `seq a = seq b` with `a < b`; pick minimal `b - a` and minimal `a`.
  have hrep : ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, seq a = seq (a + d) := by
    have hnotinj : ¬ Function.Injective (fun i : Fin (Fintype.card U + 1) => seq i.1) := by
      intro hinj
      have hle := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin] at hle; omega
    simp only [Function.Injective, not_forall] at hnotinj
    obtain ⟨i, j, heq, hne⟩ := hnotinj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j.1 - i.1, by omega, i.1, by rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq⟩
    · exact ⟨i.1 - j.1, by omega, j.1, by rw [Nat.add_sub_cancel' (le_of_lt hgt)]; exact heq.symm⟩
  -- Pick the minimal `k > 0` such that `∃ a, seq a = seq (a + k)`.
  let k := Nat.find hrep
  have hk_spec : 0 < k ∧ ∃ a : ℕ, seq a = seq (a + k) := Nat.find_spec hrep
  have hk_min : ∀ d, d < k → ¬ (0 < d ∧ ∃ a : ℕ, seq a = seq (a + d)) := fun d hd => Nat.find_min hrep hd
  obtain ⟨a, ha_eq⟩ := hk_spec.2
  -- Show `3 ≤ k`: `k ≠ 1` (loopless) and `k ≠ 2` (non-backtracking).
  have hk3 : 3 ≤ k := by
    have hk1 : k ≠ 1 := fun h => by
      rw [h] at ha_eq; exact G.loopless.irrefl _ (ha_eq ▸ hseq_adj a)
    have hk2 : k ≠ 2 := fun h => by
      rw [h] at ha_eq; exact hseq_noback a ha_eq.symm
    omega
  -- Define `f : Fin k → U := fun i => seq (a + i.1)`.
  let f : Fin k → U := fun i => seq (a + i.1)
  let nxt (i : Fin k) : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  let prv (i : Fin k) : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hnxt_prv : ∀ i : Fin k, nxt (prv i) = i := fun i => Fin.ext (by
    dsimp only [nxt, prv]
    by_cases h0 : i.1 = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k), Nat.sub_add_cancel (by omega), Nat.mod_self]
    · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.1 - 1 < k), Nat.sub_add_cancel (by omega),
        Nat.mod_eq_of_lt i.2])
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hk_min (j.1 - i.1) (by omega) ⟨by omega, a + i.1, by
        have : a + i.1 + (j.1 - i.1) = a + j.1 := by omega
        rw [this]; exact hij⟩
    · exact hk_min (i.1 - j.1) (by omega) ⟨by omega, a + j.1, by
        have : a + j.1 + (i.1 - j.1) = a + i.1 := by omega
        rw [this]; exact hij.symm⟩
  have hf_adj : ∀ i : Fin k, G.Adj (f i) (f (nxt i)) := by
    intro i
    dsimp only [f, nxt]
    by_cases hlt : i.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hlt, ← Nat.add_assoc]; exact hseq_adj (a + i.1)
    · have heq : i.1 + 1 = k := by omega
      have hak : a + i.1 + 1 = a + k := by omega
      rw [heq, Nat.mod_self, Nat.add_zero, ha_eq, ← hak]
      exact hseq_adj (a + i.1)
  have hf_closed : ∀ i : Fin k, ∀ w : U, G.Adj (f i) w → ∃ j : Fin k, f j = w := by
    intro i w hw
    have hadj_next : G.Adj (f i) (f (nxt i)) := hf_adj i
    have hadj_prev : G.Adj (f i) (f (prv i)) := by
      have h := hf_adj (prv i)
      rw [hnxt_prv] at h
      exact h.symm
    have hne_pn : f (prv i) ≠ f (nxt i) := fun h => by
      have heq := congrArg Fin.val (hf_inj h)
      dsimp only [prv, nxt] at heq
      by_cases h0 : i.1 = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
          Nat.mod_eq_of_lt (by omega : 1 < k)] at heq; omega
      · by_cases hlast : i.1 + 1 = k
        · rw [hlast, Nat.mod_self, show i.1 + k - 1 = (i.1 - 1) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < k)] at heq; omega
        · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.1 - 1 < k),
            Nat.mod_eq_of_lt (by omega : i.1 + 1 < k)] at heq; omega
    have hsub : ({f (prv i), f (nxt i)} : Finset U) ⊆ G.neighborFinset (f i) := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hadj_prev
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hadj_next
    have heq_nb : G.neighborFinset (f i) = {f (prv i), f (nxt i)} :=
      (Finset.eq_of_subset_of_card_le hsub (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg (f i), Finset.card_pair hne_pn])).symm
    have hw_in : w ∈ ({f (prv i), f (nxt i)} : Finset U) :=
      heq_nb ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with rfl | rfl
    · exact ⟨prv i, rfl⟩
    · exact ⟨nxt i, rfl⟩
  exact ⟨k, hk3, f, hf_inj, hf_adj, hf_closed⟩

/-- **Elementary `Δ ≤ 2` Girth-Sensitive Vertex-Cover Bound:**
If `G` is a finite simple graph with `∀ u, G.degree u ≤ 2` and every odd simple cycle of `G` has
length `≥ L` (`L ≥ 3`), then `G` has a vertex cover `C` with
`L * (2 * C.card) ≤ (L + 1) * Fintype.card U`. -/
private lemma vertexCover_of_maxDeg_le_two_oddGirth {L : ℕ} (_hL : 3 ≤ L) :
    ∀ (n : ℕ) {U : Type*} [Fintype U] [DecidableEq U] (G : SimpleGraph U),
      Fintype.card U = n →
      (∀ u : U, G.degree u ≤ 2) →
      (∀ (k : ℕ) (hk : 3 ≤ k) (f : Fin k → U), Odd k → Function.Injective f →
        (∀ i : Fin k, G.Adj (f i) (f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) → L ≤ k) →
      ∃ C : Finset U, (∀ u v : U, G.Adj u v → u ∈ C ∨ v ∈ C) ∧
        L * (2 * C.card) ≤ (L + 1) * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ G hcard hdeg hodd
    by_cases h0 : ∃ v : U, G.degree v = 0
    · obtain ⟨v, hv⟩ := h0
      let U' := {u : U // u ≠ v}
      let G' : SimpleGraph U' := G.induce {u : U | u ≠ v}
      have hcard' : Fintype.card U' = n - 1 := by
        have := Fintype.card_subtype_compl (fun u : U => u = v)
        simp only [Fintype.card_unique, hcard] at this
        change Fintype.card U' = n - 1 at this
        exact this
      have hdeg' : ∀ u : U', G'.degree u ≤ 2 := fun u => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        calc (G'.neighborFinset u).card
            ≤ (G.neighborFinset u.1).card := Finset.card_le_card_of_injOn Subtype.val
                (fun w hw => (SimpleGraph.mem_neighborFinset G _ _).mpr
                  ((SimpleGraph.mem_neighborFinset G' _ _).mp hw))
                (fun _ _ _ _ h => Subtype.ext h)
          _ = G.degree u.1 := SimpleGraph.card_neighborFinset_eq_degree (G := G) u.1
          _ ≤ 2 := hdeg u.1
      have hodd' : ∀ (k : ℕ) (hk : 3 ≤ k) (f : Fin k → U'), Odd k → Function.Injective f →
          (∀ i : Fin k, G'.Adj (f i) (f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) → L ≤ k :=
        fun k hk f ho hinj hadj => hodd k hk (fun i => (f i).1) ho
          (Subtype.val_injective.comp hinj) hadj
      have hpos : 0 < n := by rw [← hcard]; exact Fintype.card_pos_iff.mpr ⟨v⟩
      obtain ⟨C', hC'cov, hC'sz⟩ := ih (n - 1) (by omega) G' hcard' hdeg' hodd'
      refine ⟨C'.image Subtype.val, fun x y hxy => ?_, ?_⟩
      · have hxv : x ≠ v := fun h => by
          subst h
          have : 0 < (G.neighborFinset x).card :=
            Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset G _ _).mpr hxy⟩
          rw [SimpleGraph.card_neighborFinset_eq_degree, hv] at this; omega
        have hyv : y ≠ v := fun h => by
          subst h
          have : 0 < (G.neighborFinset y).card :=
            Finset.card_pos.mpr ⟨x, (SimpleGraph.mem_neighborFinset G _ _).mpr hxy.symm⟩
          rw [SimpleGraph.card_neighborFinset_eq_degree, hv] at this; omega
        rcases hC'cov ⟨x, hxv⟩ ⟨y, hyv⟩ hxy with hx | hy
        · exact Or.inl (Finset.mem_image.mpr ⟨⟨x, hxv⟩, hx, rfl⟩)
        · exact Or.inr (Finset.mem_image.mpr ⟨⟨y, hyv⟩, hy, rfl⟩)
      · rw [Finset.card_image_of_injective _ Subtype.val_injective]
        calc L * (2 * C'.card) ≤ (L + 1) * (n - 1) := hC'sz
          _ ≤ (L + 1) * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    · by_cases h1 : ∃ v : U, G.degree v = 1
      · obtain ⟨v, hv⟩ := h1
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), hv])
        have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (hw_eq ▸ Finset.mem_singleton_self w)
        have hvw_ne : v ≠ w := G.ne_of_adj hvw
        let U' := {u : U // u ≠ v ∧ u ≠ w}
        let G' : SimpleGraph U' := G.induce {u : U | u ≠ v ∧ u ≠ w}
        have hcard' : Fintype.card U' = n - 2 := by
          have hsub : (Finset.univ.filter fun u : U => u ≠ v ∧ u ≠ w) = (Finset.univ.erase v).erase w := by
            ext u; simp [and_comm]
          have h1' : Fintype.card U' = (Finset.univ.filter fun u : U => u ≠ v ∧ u ≠ w).card :=
            Fintype.card_subtype _
          rw [h1', hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw_ne.symm, Finset.mem_univ w⟩),
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]; omega
        have hge2 : 2 ≤ n := by
          have hsub : ({v, w} : Finset U).card ≤ Fintype.card U := Finset.card_le_univ _
          rw [Finset.card_pair hvw_ne, hcard] at hsub; exact hsub
        have hdeg' : ∀ u : U', G'.degree u ≤ 2 := fun u => by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          calc (G'.neighborFinset u).card
              ≤ (G.neighborFinset u.1).card := Finset.card_le_card_of_injOn Subtype.val
                  (fun z hz => (SimpleGraph.mem_neighborFinset G _ _).mpr
                    ((SimpleGraph.mem_neighborFinset G' _ _).mp hz))
                  (fun _ _ _ _ h => Subtype.ext h)
            _ = G.degree u.1 := SimpleGraph.card_neighborFinset_eq_degree (G := G) u.1
            _ ≤ 2 := hdeg u.1
        have hodd' : ∀ (k : ℕ) (hk : 3 ≤ k) (f : Fin k → U'), Odd k → Function.Injective f →
            (∀ i : Fin k, G'.Adj (f i) (f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) → L ≤ k :=
          fun k hk f ho hinj hadj => hodd k hk (fun i => (f i).1) ho
            (Subtype.val_injective.comp hinj) hadj
        obtain ⟨C', hC'cov, hC'sz⟩ := ih (n - 2) (by omega) G' hcard' hdeg' hodd'
        refine ⟨insert w (C'.image Subtype.val), fun x y hxy => ?_, ?_⟩
        · by_cases hxw : x = w
          · subst hxw; exact Or.inl (Finset.mem_insert_self _ _)
          · by_cases hyw : y = w
            · subst hyw; exact Or.inr (Finset.mem_insert_self _ _)
            · have hxv : x ≠ v := fun h => by
                subst h
                have : y ∈ ({w} : Finset U) := hw_eq ▸ (SimpleGraph.mem_neighborFinset G x y).mpr hxy
                exact hyw (Finset.mem_singleton.mp this)
              have hyv : y ≠ v := fun h => by
                subst h
                have : x ∈ ({w} : Finset U) := hw_eq ▸ (SimpleGraph.mem_neighborFinset G y x).mpr hxy.symm
                exact hxw (Finset.mem_singleton.mp this)
              rcases hC'cov ⟨x, hxv, hxw⟩ ⟨y, hyv, hyw⟩ hxy with hx | hy
              · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨x, hxv, hxw⟩, hx, rfl⟩))
              · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨y, hyv, hyw⟩, hy, rfl⟩))
        · have hnot : w ∉ C'.image Subtype.val := fun hm => by
            obtain ⟨⟨u, _, huw⟩, _, heq⟩ := Finset.mem_image.mp hm
            exact huw heq
          rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Subtype.val_injective]
          have hmul : (L + 1) * (n - 2) + 2 * (L + 1) = (L + 1) * n := by
            have := Nat.mul_sub_left_distrib (L + 1) n 2
            have hle2 : (L + 1) * 2 ≤ (L + 1) * n := Nat.mul_le_mul_left _ hge2
            omega
          have hstep : L * (2 * (C'.card + 1)) = L * (2 * C'.card) + 2 * L := by ring
          omega
      · -- Now `G` is 2-regular!
        by_cases hne : IsEmpty U
        · refine ⟨∅, fun u _ _ => isEmptyElim u, by simp⟩
        · have : Nonempty U := not_isEmpty_iff.mp hne
          have hreg : ∀ u : U, G.degree u = 2 := fun u => by
            have hle := hdeg u
            have hne0 : G.degree u ≠ 0 := fun h => h0 ⟨u, h⟩
            have hne1 : G.degree u ≠ 1 := fun h => h1 ⟨u, h⟩
            omega
          obtain ⟨k, hk3, f, hf_inj, hf_adj, hf_closed⟩ := exists_closed_cycle_of_two_reg G hreg
          let nxt (i : Fin k) : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
          let prv (i : Fin k) : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
          have hnxt_prv : ∀ i : Fin k, nxt (prv i) = i := fun i => Fin.ext (by
            dsimp only [nxt, prv]
            by_cases h0' : i.1 = 0
            · rw [h0', zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k), Nat.sub_add_cancel (by omega), Nat.mod_self]
            · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : i.1 - 1 < k), Nat.sub_add_cancel (by omega),
                Nat.mod_eq_of_lt i.2])
          let K : Finset U := Finset.univ.image f
          have hK_card : K.card = k := by
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
          have hk_le_n : k ≤ n := by rw [← hK_card, ← hcard]; exact Finset.card_le_univ K
          let U' := {u : U // u ∉ K}
          let G' : SimpleGraph U' := G.induce {u : U | u ∉ K}
          have hcard' : Fintype.card U' = n - k := by
            have h1' : Fintype.card U' = (Finset.univ.filter fun u : U => u ∉ K).card :=
              Fintype.card_subtype _
            have h2' : (Finset.univ.filter fun u : U => u ∉ K) = Kᶜ := by ext u; simp
            rw [h1', h2', Finset.card_compl, hK_card, hcard]
          have hdeg' : ∀ u : U', G'.degree u ≤ 2 := fun u => by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            calc (G'.neighborFinset u).card
                ≤ (G.neighborFinset u.1).card := Finset.card_le_card_of_injOn Subtype.val
                    (fun z hz => (SimpleGraph.mem_neighborFinset G _ _).mpr
                      ((SimpleGraph.mem_neighborFinset G' _ _).mp hz))
                    (fun _ _ _ _ h => Subtype.ext h)
              _ = G.degree u.1 := SimpleGraph.card_neighborFinset_eq_degree (G := G) u.1
              _ ≤ 2 := hdeg u.1
          have hodd' : ∀ (m : ℕ) (hm : 3 ≤ m) (g : Fin m → U'), Odd m → Function.Injective g →
              (∀ i : Fin m, G'.Adj (g i) (g ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)) → L ≤ m :=
            fun m hm g ho hinj hadj => hodd m hm (fun i => (g i).1) ho
              (Subtype.val_injective.comp hinj) hadj
          obtain ⟨C', hC'cov, hC'sz⟩ := ih (n - k) (by omega) G' hcard' hdeg' hodd'
          -- Cover the closed `k`-cycle `K` by even-indexed vertices `C_K = {f i | i.1 % 2 = 0}`.
          let CK : Finset U := (Finset.univ.filter fun i : Fin k => i.1 % 2 = 0).image f
          have hCK_sub : CK ⊆ K := fun x hx => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          have hCK_card : 2 * CK.card = if Odd k then k + 1 else k := by
            rw [Finset.card_image_of_injective _ hf_inj]
            have hfin : (Finset.univ.filter fun i : Fin k => i.1 % 2 = 0).card = (k + 1) / 2 := by
              have hbij : (Finset.univ.filter fun i : Fin k => i.1 % 2 = 0).card =
                  (Finset.range ((k + 1) / 2)).card :=
                Finset.card_bij (fun i _ => i.1 / 2)
                  (fun i hi => by
                    have hmod := (Finset.mem_filter.mp hi).2
                    rw [Finset.mem_range]; omega)
                  (fun i hi j hj h => by
                    have h1 := (Finset.mem_filter.mp hi).2
                    have h2 := (Finset.mem_filter.mp hj).2
                    exact Fin.ext (by omega))
                  (fun m hm => by
                    rw [Finset.mem_range] at hm
                    refine ⟨⟨2 * m, by omega⟩, ?_, by dsimp only; omega⟩
                    simp [Nat.mul_mod_right])
              rw [hbij, Finset.card_range]
            rw [hfin]
            split_ifs with ho
            · obtain ⟨m, hm⟩ := ho; omega
            · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp ho; omega
          have hCK_cov : ∀ x ∈ K, ∀ y ∈ K, G.Adj x y → x ∈ CK ∨ y ∈ CK := by
            intro x hx y hy hxy
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
            have hadj_next : G.Adj (f i) (f (nxt i)) := hf_adj i
            have hadj_prev : G.Adj (f i) (f (prv i)) := by
              have h : G.Adj (f (prv i)) (f (nxt (prv i))) := hf_adj (prv i)
              rw [hnxt_prv] at h; exact h.symm
            have hne_pn : f (prv i) ≠ f (nxt i) := fun h => by
              have heq := congrArg Fin.val (hf_inj h)
              dsimp only [prv, nxt] at heq
              by_cases h0' : i.1 = 0
              · rw [h0', zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
                  Nat.mod_eq_of_lt (by omega : 1 < k)] at heq; omega
              · by_cases hlast : i.1 + 1 = k
                · rw [hlast, Nat.mod_self, show i.1 + k - 1 = (i.1 - 1) + k by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < k)] at heq; omega
                · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : i.1 - 1 < k),
                    Nat.mod_eq_of_lt (by omega : i.1 + 1 < k)] at heq; omega
            have hsub : ({f (prv i), f (nxt i)} : Finset U) ⊆ G.neighborFinset (f i) := fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hadj_prev
              · exact (SimpleGraph.mem_neighborFinset G _ _).mpr hadj_next
            have heq_nb : G.neighborFinset (f i) = {f (prv i), f (nxt i)} :=
              (Finset.eq_of_subset_of_card_le hsub (by
                rw [SimpleGraph.card_neighborFinset_eq_degree, hreg (f i), Finset.card_pair hne_pn])).symm
            have hj_in : f j ∈ ({f (prv i), f (nxt i)} : Finset U) :=
              heq_nb ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj_in
            have hstep_cov : ∀ a : Fin k, f a ∈ CK ∨ f (nxt a) ∈ CK := fun a => by
              by_cases ha : a.1 % 2 = 0
              · exact Or.inl (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
              · right
                refine Finset.mem_image.mpr ⟨nxt a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                dsimp only [nxt]
                by_cases hlt : a.1 + 1 < k
                · rw [Nat.mod_eq_of_lt hlt]; omega
                · have : a.1 + 1 = k := by omega
                  rw [this, Nat.mod_self]
            rcases hj_in with hjm | hjp
            · have hjeq : j = prv i := hf_inj hjm
              rw [hjeq]
              have h := hstep_cov (prv i)
              rw [hnxt_prv] at h
              exact h.symm
            · have hjeq : j = nxt i := hf_inj hjp
              rw [hjeq]
              exact hstep_cov i
          refine ⟨CK ∪ C'.image Subtype.val, fun x y hxy => ?_, ?_⟩
          · by_cases hxK : x ∈ K
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxK
              obtain ⟨j, rfl⟩ := hf_closed i y hxy
              have hyK : f j ∈ K := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
              rcases hCK_cov (f i) hxK (f j) hyK hxy with h1' | h2'
              · exact Or.inl (Finset.mem_union_left _ h1')
              · exact Or.inr (Finset.mem_union_left _ h2')
            · have hyK : y ∉ K := fun hy => by
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
                obtain ⟨i, rfl⟩ := hf_closed j x hxy.symm
                exact hxK (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
              rcases hC'cov ⟨x, hxK⟩ ⟨y, hyK⟩ hxy with hx | hy
              · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨x, hxK⟩, hx, rfl⟩))
              · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨y, hyK⟩, hy, rfl⟩))
          · have hdisj : Disjoint CK (C'.image Subtype.val) :=
              Finset.disjoint_left.mpr fun u hu1 hu2 => by
                obtain ⟨⟨v, hv⟩, _, rfl⟩ := Finset.mem_image.mp hu2
                exact hv (hCK_sub hu1)
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Subtype.val_injective]
            have hmul_sub : (L + 1) * (n - k) + (L + 1) * k = (L + 1) * n := by
              have := Nat.mul_sub_left_distrib (L + 1) n k
              have hle : (L + 1) * k ≤ (L + 1) * n := Nat.mul_le_mul_left _ hk_le_n
              omega
            by_cases ho : Odd k
            · have hkL : L ≤ k := hodd k hk3 f ho hf_inj hf_adj
              rw [ite_eq_left ho] at hCK_card
              have h1' : L * (2 * (CK.card + C'.card)) = L * (2 * CK.card) + L * (2 * C'.card) := by ring
              have h2' : L * (k + 1) ≤ (L + 1) * k := by nlinarith
              nlinarith
            · rw [ite_eq_right ho] at hCK_card
              have h1' : L * (2 * (CK.card + C'.card)) = L * (2 * CK.card) + L * (2 * C'.card) := by ring
              have h2' : L * k ≤ (L + 1) * k := Nat.mul_le_mul_right k (by omega)
              nlinarith

/-- Unified residual-cycle `MultLeThree` Tuza engine: given odd-girth lower bound `L ≥ 5` on
the `Δ ≤ 2` residual arc graph `G_W` (with `L = 5` universally and `L = 7` when `D` is oriented
and `K₅`-free), yields `L * tauC3 D ≤ (2 * L + 1) * nuC3 D`. -/
private lemma multLeThree_tuza_of_oddGirth (D : Digraph V) (hmult : MultLeThree D)
    {L : ℕ} (hL : 5 ≤ L)
    (hodd_tri : ∀ (k : ℕ) (hk : 3 ≤ k) (T : Fin k → DirTri D) (e : Fin k → Arc D),
      Odd k → Function.Injective T → Function.Injective e →
      (∀ i : Fin k, triHasArc D (T i) (e i)) →
      (∀ i : Fin k, triHasArc D (T i) (e ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) → L ≤ k) :
    L * tauC3 D ≤ (2 * L + 1) * nuC3 D := by
  obtain ⟨I, hI_ind, hI_card⟩ := OrientedTuzaThreeHalves.exists_maxIndep (triangleAdjGraph D)
  have hI_nu : I.card = nuC3 D := hI_card.trans (nuC3_eq_indepNum_dual D).symm
  let AI : Finset (Arc D) := I.biUnion (triArcs D)
  -- Arcs of distinct triangles in `I` are pairwise disjoint.
  have hI_disj : Set.PairwiseDisjoint (I : Set (DirTri D)) (triArcs D) := fun t₁ ht₁ t₂ ht₂ hne =>
    Finset.disjoint_left.mpr fun e he1 he2 =>
      hI_ind t₁ ht₁ t₂ ht₂ ⟨hne, e, mem_triArcs.mp he1, mem_triArcs.mp he2⟩
  have hAI_card : AI.card = 3 * I.card := by
    rw [Finset.card_biUnion hI_disj]
    calc ∑ t ∈ I, (triArcs D t).card = ∑ _t ∈ I, 3 := Finset.sum_congr rfl fun t _ => triArcs_card t
      _ = 3 * I.card := by simp [mul_comm]
  -- Pick one `S₁`-arc per `t ∈ I`, covering its unique `T₁`-hit arc if one exists.
  have hpick_s1 : ∀ t : DirTri D, ∃ e : Arc D,
      triHasArc D t e ∧
      (t ∈ I → ∀ t' : DirTri D, (triArcs D t' ∩ AI).card = 1 →
        ∀ a : Arc D, triHasArc D t a → triHasArc D t' a → a = e) := by
    intro t
    by_cases hex : ∃ a : Arc D, triHasArc D t a ∧
        ∃ t' : DirTri D, (triArcs D t' ∩ AI).card = 1 ∧ triHasArc D t' a
    · obtain ⟨a, ha, t₀, ht0_one, ht0_a⟩ := hex
      refine ⟨a, ha, fun htI t' ht'_one b htb ht'b =>
        single_T1_arc_lemma D I hI_ind hI_nu htI htb ha ht'b ht0_a ht'_one ht0_one⟩
    · push Not at hex
      obtain ⟨a, ha⟩ := c3Matrix_row_nonempty D t
      have hta : triHasArc D t a := by dsimp only [c3Matrix] at ha; split_ifs at ha with h; exact h; cases ha
      exact ⟨a, hta, fun _ t' ht'_one b htb ht'b => False.elim (hex b htb t' ht'_one ht'b)⟩
  let s1 : DirTri D → Arc D := fun t => (hpick_s1 t).choose
  let S₁ : Finset (Arc D) := I.image s1
  have hs1_in : ∀ t : DirTri D, triHasArc D t (s1 t) := fun t => (hpick_s1 t).choose_spec.1
  have hs1_inj : Set.InjOn s1 (I : Set (DirTri D)) := fun t₁ ht₁ t₂ ht₂ heq => by
    by_contra hne
    exact hI_ind t₁ ht₁ t₂ ht₂ ⟨hne, s1 t₁, hs1_in t₁, heq ▸ hs1_in t₂⟩
  have hS1_sub : S₁ ⊆ AI := fun e he => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_biUnion.mpr ⟨t, ht, mem_triArcs.mpr (hs1_in t)⟩
  have hS1_card : S₁.card = I.card := Finset.card_image_of_injOn hs1_inj
  let W : Finset (Arc D) := AI \ S₁
  have hW_card : W.card = 2 * I.card := by
    rw [Finset.card_sdiff_of_subset hS1_sub, hAI_card, hS1_card]; omega
  -- Residual triangles `R`: triangles NOT hit by `S₁`. Every `t' ∈ R` hits `W` in ≥ 2 arcs!
  let R : Finset (DirTri D) := Finset.univ.filter fun t' => ∀ e ∈ S₁, ¬ triHasArc D t' e
  have hR_ge2 : ∀ t' ∈ R, 2 ≤ (triArcs D t' ∩ W).card := by
    intro t' ht'
    have hnoS1 : ∀ e ∈ S₁, ¬ triHasArc D t' e := (Finset.mem_filter.mp ht').2
    have ht'_notI : t' ∉ I := fun htI =>
      hnoS1 (s1 t') (Finset.mem_image.mpr ⟨t', htI, rfl⟩) (hs1_in t')
    have hAI_eq : triArcs D t' ∩ W = triArcs D t' ∩ AI := by
      ext e
      simp only [Finset.mem_inter, W, Finset.mem_sdiff, mem_triArcs]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hS => hnoS1 e hS h1⟩⟩
    rw [hAI_eq]
    have hpos : 0 < (triArcs D t' ∩ AI).card := by
      by_contra h0
      have hemp : triArcs D t' ∩ AI = ∅ := Finset.card_eq_zero.mp (by omega)
      have hno_adj : ∀ u ∈ I, ¬ (triangleAdjGraph D).Adj t' u := fun u hu ⟨_, e, he1, he2⟩ => by
        have hm : e ∈ triArcs D t' ∩ AI := Finset.mem_inter.mpr
          ⟨mem_triArcs.mpr he1, Finset.mem_biUnion.mpr ⟨u, hu, mem_triArcs.mpr he2⟩⟩
        rw [hemp] at hm; exact Finset.notMem_empty e hm
      have hI'_ind : ∀ u ∈ insert t' I, ∀ v ∈ insert t' I, ¬ (triangleAdjGraph D).Adj u v := by
        intro u hu v hv
        simp only [Finset.mem_insert] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact (triangleAdjGraph D).loopless.irrefl _
        · exact hno_adj v hv
        · exact fun h => hno_adj u hu h.symm
        · exact hI_ind u hu v hv
      have hle := OrientedTuzaThreeHalves.card_le_indepNum hI'_ind
      rw [Finset.card_insert_of_notMem ht'_notI, hI_card] at hle
      omega
    have hne1 : (triArcs D t' ∩ AI).card ≠ 1 := fun h1 => by
      obtain ⟨e, heq⟩ := Finset.card_eq_one.mp h1
      have hm : e ∈ triArcs D t' ∩ AI := heq ▸ Finset.mem_singleton_self e
      obtain ⟨ht'e, heAI⟩ := Finset.mem_inter.mp hm
      obtain ⟨t, htI, hte⟩ := Finset.mem_biUnion.mp heAI
      have ha_eq : e = s1 t := (hpick_s1 t).choose_spec.2 htI t' h1 e (mem_triArcs.mp hte) (mem_triArcs.mp ht'e)
      exact hnoS1 (s1 t) (Finset.mem_image.mpr ⟨t, htI, rfl⟩) (ha_eq ▸ mem_triArcs.mp ht'e)
    omega
  -- Choose ONE representative pair `pairOf t' = (a, b)` of distinct arcs in `triArcs D t' ∩ W` per `t' ∈ R`.
  have hpair_ex : ∀ t' ∈ R, ∃ p : {e : Arc D // e ∈ W} × {e : Arc D // e ∈ W},
      p.1 ≠ p.2 ∧ triHasArc D t' p.1.1 ∧ triHasArc D t' p.2.1 := fun t' ht' => by
    obtain ⟨S2, hS2sub, hS2card⟩ := Finset.exists_subset_card_eq (hR_ge2 t' ht')
    obtain ⟨a, b, hab, hS2eq⟩ := Finset.card_eq_two.mp hS2card
    have ha := Finset.mem_inter.mp (hS2sub (show a ∈ S2 by rw [hS2eq]; simp))
    have hb := Finset.mem_inter.mp (hS2sub (show b ∈ S2 by rw [hS2eq]; simp))
    exact ⟨(⟨a, ha.2⟩, ⟨b, hb.2⟩), fun h => hab (congrArg Subtype.val h),
      mem_triArcs.mp ha.1, mem_triArcs.mp hb.1⟩
  let pairOf (t' : DirTri D) (ht' : t' ∈ R) : {e : Arc D // e ∈ W} × {e : Arc D // e ∈ W} :=
    (hpair_ex t' ht').choose
  have hpair_spec : ∀ (t' : DirTri D) (ht' : t' ∈ R),
      (pairOf t' ht').1 ≠ (pairOf t' ht').2 ∧
      triHasArc D t' (pairOf t' ht').1.1 ∧ triHasArc D t' (pairOf t' ht').2.1 :=
    fun t' ht' => (hpair_ex t' ht').choose_spec
  -- Residual simple graph `GW` on `{e : Arc D // e ∈ W}` with one edge `pairOf t'` per `t' ∈ R`.
  let GW : SimpleGraph {e : Arc D // e ∈ W} := {
    Adj := fun u v => ∃ (t' : DirTri D) (ht' : t' ∈ R),
      (pairOf t' ht' = (u, v) ∨ pairOf t' ht' = (v, u))
    symm := ⟨fun _ _ ⟨t', ht', h⟩ => ⟨t', ht', h.symm⟩⟩
    loopless := ⟨fun u ⟨t', ht', h⟩ => by
      have hne := (hpair_spec t' ht').1
      rcases h with h | h <;> rw [h] at hne <;> exact hne rfl⟩
  }
  -- Show `Δ(GW) ≤ 2` using `MultLeThree D` (each `u ∈ W` already belongs to some `t_u ∈ I`, not in `R`!).
  have hGW_deg : ∀ u : {e : Arc D // e ∈ W}, GW.degree u ≤ 2 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hu_AI : u.1 ∈ AI := (Finset.mem_sdiff.mp u.2).1
    obtain ⟨tu, htu_I, htu_u⟩ := Finset.mem_biUnion.mp hu_AI
    have htu_notR : tu ∉ R := fun hR =>
      (Finset.mem_filter.mp hR).2 (s1 tu) (Finset.mem_image.mpr ⟨tu, htu_I, rfl⟩) (hs1_in tu)
    -- Map each neighbor `v` of `u` in `GW` injectively into `(trisContaining D u.1).erase tu`.
    have hpick_t : ∀ v ∈ GW.neighborFinset u, ∃ t' ∈ (trisContaining D u.1).erase tu,
        ∃ ht' : t' ∈ R, pairOf t' ht' = (u, v) ∨ pairOf t' ht' = (v, u) := fun v hv => by
      obtain ⟨t', ht', hp⟩ := (SimpleGraph.mem_neighborFinset GW u v).mp hv
      have hu_in : triHasArc D t' u.1 := by
        rcases hp with hp' | hp'
        · have h := (hpair_spec t' ht').2.1; rw [hp'] at h; exact h
        · have h := (hpair_spec t' ht').2.2; rw [hp'] at h; exact h
      exact ⟨t', Finset.mem_erase.mpr ⟨fun h => htu_notR (h ▸ ht'), mem_trisContaining.mpr hu_in⟩, ht', hp⟩
    let φ : {e : Arc D // e ∈ W} → DirTri D := fun v =>
      if h : v ∈ GW.neighborFinset u then (hpick_t v h).choose else tu
    have hle_er : (GW.neighborFinset u).card ≤ ((trisContaining D u.1).erase tu).card :=
      Finset.card_le_card_of_injOn φ
        (fun v hv => by
          have hv' : v ∈ GW.neighborFinset u := hv
          dsimp only [φ]; rw [dite_eq_left hv']; exact (hpick_t v hv').choose_spec.1)
        (fun v₁ hv₁ v₂ hv₂ heq => by
          have hv₁' : v₁ ∈ GW.neighborFinset u := hv₁
          have hv₂' : v₂ ∈ GW.neighborFinset u := hv₂
          dsimp only [φ] at heq; rw [dite_eq_left hv₁', dite_eq_left hv₂'] at heq
          obtain ⟨_, ht1, hp1⟩ := (hpick_t v₁ hv₁').choose_spec
          obtain ⟨_, ht2, hp2⟩ := (hpick_t v₂ hv₂').choose_spec
          have hp2' : pairOf (hpick_t v₁ hv₁').choose ht1 = (u, v₂) ∨
              pairOf (hpick_t v₁ hv₁').choose ht1 = (v₂, u) := by
            have hpc : ∀ (x y : DirTri D) (hx : x ∈ R) (hy : y ∈ R), x = y → pairOf x hx = pairOf y hy := by
              rintro x _ hx hy rfl; rfl
            rw [hpc _ _ ht1 ht2 heq]; exact hp2
          rcases hp1 with hp1 | hp1 <;> rcases hp2' with hp2' | hp2'
          · exact (Prod.mk.inj (hp1.symm.trans hp2')).2
          · exfalso
            have := (Prod.mk.inj (hp1.symm.trans hp2')).1
            exact (GW.ne_of_adj ((SimpleGraph.mem_neighborFinset GW u v₂).mp hv₂')) this
          · exfalso
            have := (Prod.mk.inj (hp1.symm.trans hp2')).1
            exact (GW.ne_of_adj ((SimpleGraph.mem_neighborFinset GW u v₁).mp hv₁')).symm this
          · exact (Prod.mk.inj (hp1.symm.trans hp2')).1)
    rw [Finset.card_erase_of_mem (mem_trisContaining.mpr (mem_triArcs.mp htu_u))] at hle_er
    have hm := hmult u.1
    omega
  -- Show every odd simple cycle of `GW` has length `≥ L` via `hodd_tri`!
  have hGW_odd : ∀ (k : ℕ) (hk : 3 ≤ k) (f : Fin k → {e : Arc D // e ∈ W}), Odd k →
      Function.Injective f →
      (∀ i : Fin k, GW.Adj (f i) (f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) → L ≤ k := by
    intro k hk f ho hinj hadj
    let nxt (i : Fin k) : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    let T : Fin k → DirTri D := fun i => (hadj i).choose
    have hT_R : ∀ i : Fin k, T i ∈ R := fun i => (hadj i).choose_spec.choose
    have hT_pair : ∀ i : Fin k, pairOf (T i) (hT_R i) = (f i, f (nxt i)) ∨
        pairOf (T i) (hT_R i) = (f (nxt i), f i) := fun i => (hadj i).choose_spec.choose_spec
    have hT_inj : Function.Injective T := by
      intro i j hij
      by_contra hne
      have hpair_eq : pairOf (T i) (hT_R i) = pairOf (T j) (hT_R j) := by
        have h1 : ∀ (x y : DirTri D) (hx : x ∈ R) (hy : y ∈ R), x = y → pairOf x hx = pairOf y hy := by
          rintro x _ hx hy rfl; rfl
        exact h1 (T i) (T j) (hT_R i) (hT_R j) hij
      have hset : ({f i, f (nxt i)} : Finset {e : Arc D // e ∈ W}) = {f j, f (nxt j)} := by
        rcases hT_pair i with hi | hi <;> rcases hT_pair j with hj | hj
        · rw [hi, hj] at hpair_eq
          obtain ⟨h1, h2⟩ := Prod.mk.inj hpair_eq; rw [h1, h2]
        · rw [hi, hj] at hpair_eq
          obtain ⟨h1, h2⟩ := Prod.mk.inj hpair_eq; rw [h1, h2, Finset.pair_comm]
        · rw [hi, hj] at hpair_eq
          obtain ⟨h1, h2⟩ := Prod.mk.inj hpair_eq; rw [h1, h2, Finset.pair_comm]
        · rw [hi, hj] at hpair_eq
          obtain ⟨h1, h2⟩ := Prod.mk.inj hpair_eq; rw [h1, h2]
      have hfi_in : f i ∈ ({f j, f (nxt j)} : Finset _) := hset ▸ by simp
      have hfi1_in : f (nxt i) ∈ ({f j, f (nxt j)} : Finset _) := hset ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfi_in hfi1_in
      rcases hfi_in with h1 | h1
      · exact hne (hinj h1)
      · rcases hfi1_in with h2 | h2
        · have hi1 : i.1 = (j.1 + 1) % k := congrArg Fin.val (hinj h1)
          have hi2 : (i.1 + 1) % k = j.1 := congrArg Fin.val (hinj h2)
          by_cases hjlt : j.1 + 1 < k
          · rw [Nat.mod_eq_of_lt hjlt] at hi1
            by_cases hilt : i.1 + 1 < k
            · rw [Nat.mod_eq_of_lt hilt] at hi2; omega
            · have : i.1 + 1 = k := by omega
              rw [this, Nat.mod_self] at hi2; omega
          · have : j.1 + 1 = k := by omega
            rw [this, Nat.mod_self] at hi1
            rw [hi1, zero_add, Nat.mod_eq_of_lt (by omega : 1 < k)] at hi2; omega
        · have heq := congrArg Fin.val (hinj h2)
          dsimp only [nxt] at heq
          apply hne; apply Fin.ext
          by_cases hilt : i.1 + 1 < k <;> by_cases hjlt : j.1 + 1 < k
          · rw [Nat.mod_eq_of_lt hilt, Nat.mod_eq_of_lt hjlt] at heq; omega
          · have hjk : j.1 + 1 = k := by omega
            rw [Nat.mod_eq_of_lt hilt, hjk, Nat.mod_self] at heq; omega
          · have hik : i.1 + 1 = k := by omega
            rw [hik, Nat.mod_self, Nat.mod_eq_of_lt hjlt] at heq; omega
          · omega
    have h1 : ∀ i : Fin k, triHasArc D (T i) (f i).1 := fun i => by
      rcases hT_pair i with hp | hp
      · have h := (hpair_spec (T i) (hT_R i)).2.1; rw [hp] at h; exact h
      · have h := (hpair_spec (T i) (hT_R i)).2.2; rw [hp] at h; exact h
    have h2 : ∀ i : Fin k, triHasArc D (T i) (f (nxt i)).1 := fun i => by
      rcases hT_pair i with hp | hp
      · have h := (hpair_spec (T i) (hT_R i)).2.2; rw [hp] at h; exact h
      · have h := (hpair_spec (T i) (hT_R i)).2.1; rw [hp] at h; exact h
    exact hodd_tri k hk T (fun i => (f i).1) ho hT_inj (Subtype.val_injective.comp hinj) h1 h2
  -- Apply the elementary `Δ ≤ 2` vertex-cover bound to `GW`!
  have hGW_card : Fintype.card {e : Arc D // e ∈ W} = 2 * I.card := by
    rw [Fintype.card_coe, hW_card]
  obtain ⟨C, hC_cov, hC_sz⟩ := vertexCover_of_maxDeg_le_two_oddGirth (by omega : 3 ≤ L)
    (2 * I.card) GW hGW_card hGW_deg hGW_odd
  -- Combine `X := S₁ ∪ C.image Subtype.val` to cover every directed triangle of `D`!
  let X : Finset (Arc D) := S₁ ∪ C.image Subtype.val
  have hX_cov : IsIntCover (c3Matrix D) (fun _ => 1) (fun a => if a ∈ X then 1 else 0) := by
    intro t'
    have hex : ∃ a ∈ X, triHasArc D t' a := by
      by_cases hhit : ∃ e ∈ S₁, triHasArc D t' e
      · obtain ⟨e, heS, hte⟩ := hhit
        exact ⟨e, Finset.mem_union_left _ heS, hte⟩
      · push Not at hhit
        have ht'R : t' ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit⟩
        let u := (pairOf t' ht'R).1
        let v := (pairOf t' ht'R).2
        have hadj : GW.Adj u v := ⟨t', ht'R, Or.inl rfl⟩
        rcases hC_cov u v hadj with hu | hv
        · exact ⟨u.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩),
            (hpair_ex t' ht'R).choose_spec.2.1⟩
        · exact ⟨v.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩),
            (hpair_ex t' ht'R).choose_spec.2.2⟩
    obtain ⟨a₀, ha₀, ht₀⟩ := hex
    calc (1 : ℤ) = c3Matrix D t' a₀ * ((if a₀ ∈ X then 1 else 0 : ℕ) : ℤ) := by
            simp [c3Matrix, ht₀, ha₀]
      _ ≤ ∑ a : Arc D, c3Matrix D t' a * ((if a ∈ X then 1 else 0 : ℕ) : ℤ) :=
            Finset.single_le_sum (fun a _ => mul_nonneg
              (by dsimp only [c3Matrix]; split_ifs <;> omega) (Int.natCast_nonneg _)) (Finset.mem_univ a₀)
  have htau_le : tauC3 D ≤ X.card := by
    have hcost : ∑ a : Arc D, 1 * (if a ∈ X then 1 else 0) = X.card := by simp
    exact Nat.sInf_le (s := {v : ℕ | ∃ x : Arc D → ℕ,
      IsIntCover (c3Matrix D) (fun _ => 1) x ∧ ∑ a, 1 * x a = v})
      ⟨fun a => if a ∈ X then 1 else 0, hX_cov, hcost⟩
  have hX_le : X.card ≤ I.card + C.card :=
    (Finset.card_union_le _ _).trans (by rw [hS1_card, Finset.card_image_of_injective _ Subtype.val_injective])
  have hC_bound : L * C.card ≤ (L + 1) * I.card := by
    have h1 : 2 * (L * C.card) = L * (2 * C.card) := by ring
    have h2 : 2 * ((L + 1) * I.card) = (L + 1) * (2 * I.card) := by ring
    omega
  rw [← hI_nu]
  calc L * tauC3 D ≤ L * (I.card + C.card) := Nat.mul_le_mul_left L (htau_le.trans hX_le)
    _ = L * I.card + L * C.card := Nat.mul_add _ _ _
    _ ≤ L * I.card + (L + 1) * I.card := Nat.add_le_add_left hC_bound _
    _ = (2 * L + 1) * I.card := by ring

/-- **Theorem B.4(2a) (`multLeThree_tuza_eleven_fifths`):**
Unconditionally on EVERY finite loopless `MultLeThree` digraph `D` (digons allowed!),
**`5 * tauC3 D ≤ 11 * nuC3 D`**. -/
theorem multLeThree_tuza_eleven_fifths (D : Digraph V) (hmult : MultLeThree D) :
    5 * tauC3 D ≤ 11 * nuC3 D := by
  refine multLeThree_tuza_of_oddGirth D hmult (L := 5) (by omega) ?_
  intro k hk T e ho hT_inj he_inj h1 h2
  by_contra hlt
  have hk3 : k = 3 := by obtain ⟨m, hm⟩ := ho; omega
  subst hk3
  have ht01 : T 0 ≠ T 1 := fun h => absurd (hT_inj h) (by decide)
  have ht02 : T 0 ≠ T 2 := fun h => absurd (hT_inj h) (by decide)
  have ht12 : T 1 ≠ T 2 := fun h => absurd (hT_inj h) (by decide)
  have he10 : e 1 ≠ e 0 := fun h => absurd (he_inj h) (by decide)
  have he12 : e 1 ≠ e 2 := fun h => absurd (he_inj h) (by decide)
  have he02 : e 0 ≠ e 2 := fun h => absurd (he_inj h) (by decide)
  exact dirC3_incidence_no_six_cycle D ht01 ht02 ht12 he10 he12 he02
    (h2 0) (h1 0) (h1 1) (h2 1) (h2 2) (h1 2)

/-- **Theorem B.4(2b) (`k5Free_multLeThree_tuza_fifteen_sevenths`):**
On EVERY `K₅`-free oriented `MultLeThree` digraph `D`,
**`7 * tauC3 D ≤ 15 * nuC3 D`**. -/
theorem k5Free_multLeThree_tuza_fifteen_sevenths (D : Digraph V)
    (hOr : D.IsOriented) (hmult : MultLeThree D)
    (hk5 : (underlyingGraph D).CliqueFree 5) :
    7 * tauC3 D ≤ 15 * nuC3 D := by
  refine multLeThree_tuza_of_oddGirth D hmult (L := 7) (by omega) ?_
  intro k hk T e ho hT_inj he_inj h1 h2
  by_contra hlt
  have hcases : k = 3 ∨ k = 5 := by obtain ⟨m, hm⟩ := ho; omega
  rcases hcases with rfl | rfl
  · have ht01 : T 0 ≠ T 1 := fun h => absurd (hT_inj h) (by decide)
    have ht02 : T 0 ≠ T 2 := fun h => absurd (hT_inj h) (by decide)
    have ht12 : T 1 ≠ T 2 := fun h => absurd (hT_inj h) (by decide)
    have he10 : e 1 ≠ e 0 := fun h => absurd (he_inj h) (by decide)
    have he12 : e 1 ≠ e 2 := fun h => absurd (he_inj h) (by decide)
    have he02 : e 0 ≠ e 2 := fun h => absurd (he_inj h) (by decide)
    exact dirC3_incidence_no_six_cycle D ht01 ht02 ht12 he10 he12 he02
      (h2 0) (h1 0) (h1 1) (h2 1) (h2 2) (h1 2)
  · have h2' : ∀ i : Fin 5, triHasArc D (T i) (e (i + 1)) := fun i => by
      have hidx : (⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i + 1 := by
        fin_cases i <;> decide
      exact hidx ▸ h2 i
    obtain ⟨v, hv_inj, hI⟩ := conflict_c5_forces_I52 D hOr T e hT_inj he_inj h1 h2'
    exact hk5 _ (k5_clique_of_I52 D hv_inj hI)

/-- **Theorem B.4(2c) (`k4Free_multLeThree_tuza_fifteen_sevenths`):**
On EVERY `K₄`-free oriented `MultLeThree` digraph `D`,
**`7 * tauC3 D ≤ 15 * nuC3 D`**. -/
theorem k4Free_multLeThree_tuza_fifteen_sevenths (D : Digraph V)
    (hOr : D.IsOriented) (hmult : MultLeThree D)
    (hk4 : (underlyingGraph D).CliqueFree 4) :
    7 * tauC3 D ≤ 15 * nuC3 D :=
  k5Free_multLeThree_tuza_fifteen_sevenths D hOr hmult (hk4.mono (by omega))

/-- **Theorem B.4(3a) (`rBook_unitCap_tau_eq_nu`):**
For ANY `r`-book `{0, 1}` incidence matrix `M : Matrix T A ℤ` (all rows share a common spine
column `e₀ : A`) and EVERY `0/1` capacity vector `c : A → ℕ` (`∀ e, c e ≤ 1`),
**`tauInt M c (fun _ => 1) = nuInt M c (fun _ => 1)`**! -/
theorem rBook_unitCap_tau_eq_nu {T A : Type*} [Fintype T] [Fintype A] [DecidableEq T] [DecidableEq A]
    (M : Matrix T A ℤ) (e₀ : A)
    (h01 : ∀ t e, M t e = 0 ∨ M t e = 1)
    (hspine : ∀ t : T, M t e₀ = 1)
    (c : A → ℕ) (hc : ∀ e, c e ≤ 1) :
    tauInt M c (fun _ => 1) = nuInt M c (fun _ => 1) := by
  have hM_nn : ∀ t e, 0 ≤ M t e := fun t e => by rcases h01 t e with h | h <;> omega
  have hbdd : BddAbove {v : ℕ | ∃ y : T → ℕ, IsIntPacking M c y ∧ ∑ t, 1 * y t = v} :=
    ⟨c e₀, by
      rintro v ⟨y, hy, rfl⟩
      have hcast : ((∑ t : T, 1 * y t : ℕ) : ℤ) ≤ (c e₀ : ℤ) := by
        simp only [one_mul, Nat.cast_sum]
        calc ∑ t : T, (y t : ℤ)
            = ∑ t : T, M t e₀ * (y t : ℤ) := Finset.sum_congr rfl fun t _ => by rw [hspine t, one_mul]
          _ ≤ (c e₀ : ℤ) := hy e₀
      exact_mod_cast hcast⟩
  -- Weak duality: `nuInt ≤ tauInt`.
  have hweak : nuInt M c (fun _ => 1) ≤ tauInt M c (fun _ => 1) := by
    refine le_csInf ?_ ?_
    · exact ⟨c e₀, fun e => if e = e₀ then 1 else 0,
        fun t => by
          rw [Finset.sum_eq_single e₀ (fun e _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ e₀) h)]
          simp [hspine t],
        by simp⟩
    · rintro u ⟨x, hx, rfl⟩
      refine csSup_le ⟨0, fun _ => 0, fun _ => by simp, by simp⟩ ?_
      rintro v ⟨y, hy, rfl⟩
      have hcast : ((∑ t : T, 1 * y t : ℕ) : ℤ) ≤ ((∑ e : A, c e * x e : ℕ) : ℤ) := by
        simp only [one_mul, Nat.cast_sum, Nat.cast_mul]
        calc ∑ t : T, (y t : ℤ)
            ≤ ∑ t : T, (∑ e : A, M t e * (x e : ℤ)) * (y t : ℤ) :=
                Finset.sum_le_sum fun t _ => by
                  have h1 : (1 : ℤ) ≤ ∑ e : A, M t e * (x e : ℤ) := hx t
                  nlinarith [Int.natCast_nonneg (y t)]
          _ = ∑ t : T, ∑ e : A, (M t e * (y t : ℤ)) * (x e : ℤ) :=
                Finset.sum_congr rfl fun t _ => by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by ring
          _ = ∑ e : A, ∑ t : T, (M t e * (y t : ℤ)) * (x e : ℤ) := Finset.sum_comm
          _ = ∑ e : A, (∑ t : T, M t e * (y t : ℤ)) * (x e : ℤ) :=
                Finset.sum_congr rfl fun e _ => (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ e : A, (c e : ℤ) * (x e : ℤ) :=
                Finset.sum_le_sum fun e _ =>
                  mul_le_mul_of_nonneg_right (hy e) (Int.natCast_nonneg _)
      exact_mod_cast hcast
  apply le_antisymm _ hweak
  by_cases hex : ∃ t₁ : T, ∀ e : A, M t₁ e = 1 → c e = 1
  · obtain ⟨t₁, ht₁⟩ := hex
    -- Packing `y(t₁) = 1` achieves `1 ≤ nuInt`, while spine cover `x(e₀) = 1` achieves `tauInt ≤ 1`.
    have hce0 : c e₀ = 1 := ht₁ e₀ (hspine t₁)
    have htau_le : tauInt M c (fun _ => 1) ≤ 1 := by
      refine Nat.sInf_le ⟨fun e => if e = e₀ then 1 else 0, fun t => ?_, ?_⟩
      · rw [Finset.sum_eq_single e₀ (fun e _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ e₀) h)]
        simp [hspine t]
      · simp [hce0]
    have hnu_ge : 1 ≤ nuInt M c (fun _ => 1) := by
      refine le_csSup hbdd ⟨fun t => if t = t₁ then 1 else 0, fun e => ?_, by simp⟩
      rw [Finset.sum_eq_single t₁ (fun t _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ t₁) h)]
      rcases h01 t₁ e with h0 | h1
      · simp [h0]
      · simp [h1, ht₁ e h1]
    omega
  · push Not at hex
    -- Every `t` has some zero-cost column `e` (`M t e = 1` and `c e = 0`), so `tauInt = 0`!
    have htau0 : tauInt M c (fun _ => 1) ≤ 0 := by
      refine Nat.sInf_le ⟨fun e => if c e = 0 then 1 else 0, fun t => ?_, ?_⟩
      · obtain ⟨e, hMe, hce⟩ := hex t
        have hc0 : c e = 0 := by have := hc e; omega
        calc (1 : ℤ) = M t e * ((if c e = 0 then 1 else 0 : ℕ) : ℤ) := by simp [hMe, hc0]
          _ ≤ ∑ a : A, M t a * ((if c a = 0 then 1 else 0 : ℕ) : ℤ) :=
              Finset.single_le_sum (fun a _ => mul_nonneg (hM_nn t a) (Int.natCast_nonneg _)) (Finset.mem_univ e)
      · exact Finset.sum_eq_zero fun e _ => by dsimp only; split_ifs with h <;> simp [h]
    omega

/-- **Theorem B.4(3b) (`rBook_sharedArc_tuza_gluing`):**
Gluing any `r`-book `M₂` (common spine `e_spine`) onto any unit-capacity `2τ ≤ 3ν` block `M₁`
across a single shared cut-arc `e₀` preserves `2 * τ ≤ 3 * ν` for all `0/1` capacities `c ≤ 1`! -/
theorem rBook_sharedArc_tuza_gluing {T₁ T₂ A : Type*}
    [Fintype T₁] [Fintype T₂] [Fintype A] [DecidableEq T₁] [DecidableEq T₂] [DecidableEq A]
    (M₁ : Matrix T₁ A ℤ) (M₂ : Matrix T₂ A ℤ) (e₀ e_spine : A)
    (h01₁ : ∀ t e, M₁ t e = 0 ∨ M₁ t e = 1)
    (h01₂ : ∀ t e, M₂ t e = 0 ∨ M₂ t e = 1)
    (hne₁ : ∀ t : T₁, ∃ e : A, M₁ t e = 1)
    (hspine₂ : ∀ t : T₂, M₂ t e_spine = 1)
    (hshare : ∀ e : A, e ≠ e₀ → (∀ t : T₁, M₁ t e = 0) ∨ (∀ t : T₂, M₂ t e = 0))
    (h₁ : ∀ c' : A → ℕ, (∀ e, c' e ≤ 1) → 2 * tauInt M₁ c' (fun _ => 1) ≤ 3 * nuInt M₁ c' (fun _ => 1))
    (c : A → ℕ) (hc : ∀ e, c e ≤ 1) :
    2 * tauInt (Sum.elim M₁ M₂) c (fun _ => 1) ≤ 3 * nuInt (Sum.elim M₁ M₂) c (fun _ => 1) :=
  unitCap_sharedArc_tuza_gluing M₁ M₂ e₀ h01₁ h01₂ hne₁ (fun t => ⟨e_spine, hspine₂ t⟩)
    hshare h₁
    (fun c' hc' => by rw [rBook_unitCap_tau_eq_nu M₂ e_spine h01₂ hspine₂ c' hc']; omega)
    c hc

/-- Double-counting identity for `ExactThreeReg D`: the number of active arcs equals the number
of directed triangles! -/
lemma activeArcs_card_eq_dirTri_card_of_exactThreeReg (D : Digraph V) (hreg : ExactThreeReg D) :
    (activeArcs D).card = Fintype.card (DirTri D) := by
  have h1 : ∑ e : Arc D, (trisContaining D e).card = 3 * Fintype.card (DirTri D) := by
    have h := sum_arc_mult_eq_three_mul D Finset.univ
    simpa [trisContaining, Finset.card_univ] using h
  have h2 : ∑ e : Arc D, (trisContaining D e).card = 3 * (activeArcs D).card := by
    calc ∑ e : Arc D, (trisContaining D e).card
        = ∑ e ∈ activeArcs D, (trisContaining D e).card := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
            have hemp : ¬ (trisContaining D e).Nonempty := fun h =>
              he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
      _ = ∑ _e ∈ activeArcs D, 3 := Finset.sum_congr rfl fun e he => by
            have hne := (Finset.mem_filter.mp he).2
            rcases hreg e with h0 | h3
            · exact absurd (Finset.card_pos.mpr hne) (by omega)
            · exact h3
      _ = 3 * (activeArcs D).card := by simp [mul_comm]
  omega

/-- **Theorem B.4(4) (`exactThreeReg_moore_and_half`):**
For EVERY nonempty finite loopless `ExactThreeReg` digraph `D` (digons allowed!):
1. **Tutte 8-Cage Moore Bound:** `15 ≤ Fintype.card (DirTri D)`;
2. **`φ`-Rounding Half-Triangle Transversal Bound:** `2 * tauC3 D ≤ Fintype.card (DirTri D)`
   (tightly implementing `τ ≤ ⌊(3 / 2) τ*⌋` at the uniform `x_e = 1 / 3` fractional cover). -/
theorem exactThreeReg_moore_and_half (D : Digraph V) (hreg : ExactThreeReg D)
    (hne : Nonempty (DirTri D)) :
    15 ≤ Fintype.card (DirTri D) ∧ 2 * tauC3 D ≤ Fintype.card (DirTri D) := by
  have hact_eq := activeArcs_card_eq_dirTri_card_of_exactThreeReg D hreg
  constructor
  · -- Part 1: Count 3 + 12 = 15 pairwise distinct active arcs at distance ≤ 3 from `t₀`!
    obtain ⟨t₀⟩ := hne
    let A₁ : Finset (Arc D) := triArcs D t₀
    have hA1_card : A₁.card = 3 := triArcs_card t₀
    have hA1_sub : A₁ ⊆ activeArcs D := fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t₀, mem_trisContaining.mpr (mem_triArcs.mp he)⟩⟩
    let L₁ : Finset (DirTri D) := A₁.biUnion (fun e => (trisContaining D e).erase t₀)
    have hL1_disj : Set.PairwiseDisjoint (A₁ : Set (Arc D)) (fun e => (trisContaining D e).erase t₀) :=
      fun e₁ he1 e₂ he2 hne_e => Finset.disjoint_left.mpr fun t ht1 ht2 => by
        obtain ⟨hnt, h1⟩ := Finset.mem_erase.mp ht1
        obtain ⟨_, h2⟩ := Finset.mem_erase.mp ht2
        exact dirC3_incidence_no_four_cycle D hnt hne_e
          (mem_trisContaining.mp h1) (mem_trisContaining.mp h2)
          (mem_triArcs.mp he1) (mem_triArcs.mp he2)
    have hL1_card : L₁.card = 6 := by
      rw [Finset.card_biUnion hL1_disj]
      calc ∑ e ∈ A₁, ((trisContaining D e).erase t₀).card
          = ∑ _e ∈ A₁, 2 := Finset.sum_congr rfl fun e he => by
              have hm : t₀ ∈ trisContaining D e := mem_trisContaining.mpr (mem_triArcs.mp he)
              rw [Finset.card_erase_of_mem hm]
              rcases hreg e with h0 | h3
              · exact absurd (Finset.card_pos.mpr ⟨t₀, hm⟩) (by omega)
              · omega
        _ = 6 := by simp [hA1_card]
    -- Each `t ∈ L₁` has a unique shared arc `p(t) ∈ A₁` with `t₀`, and 2 other arcs `O(t) = triArcs D t \ A₁`.
    let O : DirTri D → Finset (Arc D) := fun t => triArcs D t \ A₁
    have hO_card : ∀ t ∈ L₁, (O t).card = 2 := fun t ht => by
      obtain ⟨e, heA1, hter⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨hnt, hte⟩ := Finset.mem_erase.mp hter
      have hinter : triArcs D t ∩ A₁ = {e} := by
        ext a
        simp only [Finset.mem_inter, mem_triArcs, Finset.mem_singleton, A₁]
        constructor
        · intro ⟨hta, ht0a⟩
          by_contra hne_a
          exact dirC3_incidence_no_four_cycle D hnt hne_a hta (mem_trisContaining.mp hte)
            ht0a (mem_triArcs.mp heA1)
        · rintro rfl; exact ⟨mem_trisContaining.mp hte, mem_triArcs.mp heA1⟩
      have hcard_sdiff := Finset.card_sdiff_add_card_inter (triArcs D t) A₁
      rw [hinter, Finset.card_singleton, triArcs_card] at hcard_sdiff
      dsimp only [O]; omega
    have hO_disj : Set.PairwiseDisjoint (L₁ : Set (DirTri D)) O := fun t₁ ht₁ t₂ ht₂ hne_t =>
      Finset.disjoint_left.mpr fun a ha1 ha2 => by
        obtain ⟨e₁, he1, hter1⟩ := Finset.mem_biUnion.mp ht₁
        obtain ⟨e₂, he2, hter2⟩ := Finset.mem_biUnion.mp ht₂
        obtain ⟨hnt1, hte1⟩ := Finset.mem_erase.mp hter1
        obtain ⟨hnt2, hte2⟩ := Finset.mem_erase.mp hter2
        obtain ⟨ha1_t, ha_notA1⟩ := Finset.mem_sdiff.mp ha1
        obtain ⟨ha2_t, _⟩ := Finset.mem_sdiff.mp ha2
        have ha_ne1 : a ≠ e₁ := fun h => ha_notA1 (h ▸ he1)
        have ha_ne2 : a ≠ e₂ := fun h => ha_notA1 (h ▸ he2)
        by_cases he12 : e₁ = e₂
        · exact dirC3_incidence_no_four_cycle D hne_t ha_ne1
            (mem_triArcs.mp ha1_t) (mem_trisContaining.mp hte1)
            (mem_triArcs.mp ha2_t) (he12 ▸ mem_trisContaining.mp hte2)
        · exact dirC3_incidence_no_six_cycle D hnt1.symm hnt2.symm hne_t
            he12 ha_ne1.symm ha_ne2.symm
            (mem_triArcs.mp he1) (mem_triArcs.mp he2)
            (mem_trisContaining.mp hte1) (mem_triArcs.mp ha1_t)
            (mem_trisContaining.mp hte2) (mem_triArcs.mp ha2_t)
    let A₂ : Finset (Arc D) := L₁.biUnion O
    have hA2_card : A₂.card = 12 := by
      rw [Finset.card_biUnion hO_disj]
      calc ∑ t ∈ L₁, (O t).card = ∑ _t ∈ L₁, 2 := Finset.sum_congr rfl hO_card
        _ = 12 := by simp [hL1_card]
    have hA12_disj : Disjoint A₁ A₂ := Finset.disjoint_right.mpr fun a ha2 ha1 => by
      obtain ⟨t, _, hat⟩ := Finset.mem_biUnion.mp ha2
      exact (Finset.mem_sdiff.mp hat).2 ha1
    have hA2_sub : A₂ ⊆ activeArcs D := fun a ha => by
      obtain ⟨t, _, hat⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨t, mem_trisContaining.mpr (mem_triArcs.mp (Finset.mem_sdiff.mp hat).1)⟩⟩
    have h15 : 15 ≤ (activeArcs D).card := by
      calc 15 = A₁.card + A₂.card := by omega
        _ = (A₁ ∪ A₂).card := (Finset.card_union_of_disjoint hA12_disj).symm
        _ ≤ (activeArcs D).card := Finset.card_le_card (Finset.union_subset hA1_sub hA2_sub)
    omega
  · -- Part 2: Apply `Tuza.oriented_phi_rounding_corollaries` at uniform `x_e = 1 / 3` on `activeArcs D`!
    let x : Arc D → ℝ := fun e => if e ∈ activeArcs D then (1 : ℝ) / 3 else 0
    have hx_nn : ∀ e : Arc D, 0 ≤ x e := fun e => by dsimp only [x]; split_ifs <;> norm_num
    have hx_le : ∀ e : Arc D, x e ≤ 1 / 3 := fun e => by dsimp only [x]; split_ifs <;> norm_num
    have hx_cov : ∀ (u v w : V) (huv : D.adj u v) (hvw : D.adj v w) (hwu : D.adj w u),
        1 ≤ x ⟨(u, v), huv⟩ + x ⟨(v, w), hvw⟩ + x ⟨(w, u), hwu⟩ := by
      intro u v w huv hvw hwu
      let t := mkDirTri D huv hvw hwu
      obtain ⟨h1, h2, h3⟩ := mkDirTri_has_arcs D huv hvw hwu
      have hm1 : (⟨(u, v), huv⟩ : Arc D) ∈ activeArcs D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, mem_trisContaining.mpr h1⟩⟩
      have hm2 : (⟨(v, w), hvw⟩ : Arc D) ∈ activeArcs D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, mem_trisContaining.mpr h2⟩⟩
      have hm3 : (⟨(w, u), hwu⟩ : Arc D) ∈ activeArcs D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, mem_trisContaining.mpr h3⟩⟩
      simp only [x, ite_eq_left hm1, ite_eq_left hm2, ite_eq_left hm3]; norm_num
    obtain ⟨F, hF_hit, _, hF_floor⟩ :=
      oriented_phi_rounding_corollaries D.adj D.loopless (fun _ => 1) x hx_nn hx_cov
    have hF_le_half := hF_floor hx_le
    have hsum_x : ∑ a : Arc D, ((1 : ℕ) : ℝ) * x a = ((activeArcs D).card : ℝ) / 3 := by
      simp only [Nat.cast_one, one_mul, x]
      rw [← Finset.sum_filter]
      simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hF_real : (F.card : ℝ) ≤ (Fintype.card (DirTri D) : ℝ) / 2 := by
      have h1 : ((∑ a ∈ F, (1 : ℕ) : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * ∑ a : Arc D, ((1 : ℕ) : ℝ) * x a := by
        have := Int.le_floor.mp hF_le_half
        exact_mod_cast this
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
      rw [hsum_x, hact_eq] at h1
      linarith
    have hF_nat : 2 * F.card ≤ Fintype.card (DirTri D) := by
      have h2 : (2 * F.card : ℝ) ≤ (Fintype.card (DirTri D) : ℝ) := by linarith
      exact_mod_cast h2
    -- `F` covers every `DirTri D`, so `tauC3 D ≤ F.card`.
    have hF_cov : IsIntCover (c3Matrix D) (fun _ => 1) (fun a => if a ∈ F then 1 else 0) := fun t => by
      have hhit := hF_hit t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2.1
      have hex : ∃ a ∈ F, triHasArc D t a := by
        rcases hhit with h | h | h
        · exact ⟨⟨(t.1.1, t.1.2.1), t.2.1⟩, h, Or.inl rfl⟩
        · exact ⟨⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩, h, Or.inr (Or.inl rfl)⟩
        · exact ⟨⟨(t.1.2.2, t.1.1), t.2.2.2.1⟩, h, Or.inr (Or.inr rfl)⟩
      obtain ⟨a₀, ha₀, ht₀⟩ := hex
      calc (1 : ℤ) = c3Matrix D t a₀ * ((if a₀ ∈ F then 1 else 0 : ℕ) : ℤ) := by
              simp [c3Matrix, ht₀, ha₀]
        _ ≤ ∑ a : Arc D, c3Matrix D t a * ((if a ∈ F then 1 else 0 : ℕ) : ℤ) :=
              Finset.single_le_sum (fun a _ => mul_nonneg
                (by dsimp only [c3Matrix]; split_ifs <;> omega) (Int.natCast_nonneg _)) (Finset.mem_univ a₀)
    have htau_le : tauC3 D ≤ F.card := by
      have hcost : ∑ a : Arc D, 1 * (if a ∈ F then 1 else 0) = F.card := by simp
      exact Nat.sInf_le (s := {v : ℕ | ∃ y : Arc D → ℕ,
        IsIntCover (c3Matrix D) (fun _ => 1) y ∧ ∑ a, 1 * y a = v})
        ⟨fun a => if a ∈ F then 1 else 0, hF_cov, hcost⟩
    omega

end MultLeThreeTuza

end DATG.Targets.Tuza.MultLeThree
