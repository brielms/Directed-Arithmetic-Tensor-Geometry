/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.BlossomMatching
import DATG.Core.IndependentSets
import DATG.Core.TotalUnimodularity
import DATG.Core.HoleRotation
import DATG.Targets.Tuza
import Mathlib.Tactic

/-!
# DATG.Targets.Tuza.OrientedTuzaThreeHalves — Private-Arc & Multiplicity-≤2 Oriented `C₃`-Tuza

Lean 4.35 certification of:

1. **Paper 1 §6.1 (`Astra #115`) — Private-Arc Weighted `C₃`-Tuza (digons allowed):**
   - `tuza_three_halves_privateArc_weighted` & `oriented_tuza_three_halves_privateArc_weighted`:
     For every finite loopless digraph `D` in which every directed triangle contains a private arc,
     and every arc capacity `c : Arc D → ℕ`, `2 * tauC3W D c ≤ 3 * nuC3W D c` (delegating Tutte's
     capacitated `b`-matching barrier to `DATG.Core.BlossomMatching`).
   - `tuza_three_halves_privateArc` & `oriented_tuza_three_halves_privateArc`: Unweighted `2τ ≤ 3ν`.
2. **Staton's `5 / 14` Theorem (`staton_subcubic_triangleFree_indep`):**
   - Delegated to Sovereign Core Engine #28 (`DATG.Core.IndependentSets`).
3. **Helium B6 Theorem 1.1 & Boundary-Parity / Pentagon Upgrades (`MultLeTwo`):**
   - `triangleAdjGraph D`, `triangleAdjGraph_maxDeg_le_three`,
     `triangleAdjGraph_triangleFree_of_multLeTwo`, `nuC3_eq_indepNum_dual`,
     `tauC3_eq_card_sub_matchingNum_dual`, `tuza_three_halves_multLeTwo`,
     `tuza_frac_seven_fifths_multLeTwo`.
   - **Triangle-Boundary Parity (`triBoundary`, `triBoundary_card_eq`, `triBoundary_eulerian_parity`,
     `triBoundary_card_ne_one`, `triBoundary_card_ne_two_of_isOriented`):**
     For any subset `S` of directed triangles under `MultLeTwo D`, `|B(S)| = 3|S| - 2|E(H[S])|`,
     `B(S)` has even total degree at every vertex, hence `|B(S)| ≠ 1` (and `≠ 2` if `D.IsOriented`).
   - **Unconditional Exact-2-Reg `5τ ≤ 7ν` (NO bridgelessness `hnob`, NO `hOr`!):**
     `triangleAdjGraph_isBridgeless_of_exactTwoReg`, `tuza_seven_fifths_exactTwoReg`,
     `oriented_tuza_seven_fifths_exactTwoReg` (with legacy bridgeless wrapper retained).
   - **Pentagon Theorem (`7τ ≤ 10ν + t`):** `tuza_seven_tenths_add_pentagons` and
     `tuza_seven_tenths_of_c5Free` (`7 * tauC3 D ≤ 10 * nuC3 D` when `triangleAdjGraph D` has no
     induced `C₅`).
4. **Helium B6 Corollary 1.2 — Hybrid Shared-Arc Gluing** (via `DATG.Targets.Tuza.sharedArc_tuza_gluing`).
-/

namespace DATG.Targets.Tuza.OrientedTuzaThreeHalves

open DATG.Core.BlossomMatching
open DATG.Core.IndependentSets
open DATG.Core.TotalUnimodularity
open DATG.Core.HoleRotation
open DATG.Targets.Tuza
open scoped BigOperators Classical

/-! ## Section 1: Directed Triangles, Packing/Transversal Parameters & Multiplicity Predicates -/

section DirectedTriangles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical arc type of a digraph `D`. -/
abbrev Arc (D : Digraph V) : Type _ := {p : V × V // D.adj p.1 p.2}

/-- Canonical directed triangle of a digraph `D`: ordered triple `(a, b, c)` with
`a → b → c → a`, rooted at its smallest vertex under `Fintype.equivFin V` so each directed
triangle is represented exactly once. -/
abbrev DirTri (D : Digraph V) : Type _ :=
  {t : V × V × V //
    D.adj t.1 t.2.1 ∧ D.adj t.2.1 t.2.2 ∧ D.adj t.2.2 t.1 ∧
    (Fintype.equivFin V t.1).1 < (Fintype.equivFin V t.2.1).1 ∧
    (Fintype.equivFin V t.1).1 < (Fintype.equivFin V t.2.2).1}

/-- Predicate stating that directed triangle `t` contains arc `e`. -/
def triHasArc (D : Digraph V) (t : DirTri D) (e : Arc D) : Prop :=
  e.1 = (t.1.1, t.1.2.1) ∨ e.1 = (t.1.2.1, t.1.2.2) ∨ e.1 = (t.1.2.2, t.1.1)

omit [DecidableEq V] in
/-- The three vertices of a directed triangle are pairwise distinct. -/
lemma dirTri_verts_ne {D : Digraph V} (t : DirTri D) :
    t.1.1 ≠ t.1.2.1 ∧ t.1.2.1 ≠ t.1.2.2 ∧ t.1.2.2 ≠ t.1.1 :=
  ⟨fun h => D.loopless _ (h ▸ t.2.1),
   fun h => D.loopless _ (h ▸ t.2.2.1),
   fun h => D.loopless _ (h ▸ t.2.2.2.1)⟩

/-- Any two distinct arcs of a directed triangle uniquely determine the triangle
(no digon-freeness / orientation hypothesis required, since a directed triangle has three pairwise
distinct vertices and hence cannot contain two opposite arcs). -/
lemma dirTri_unique_of_two_arcs_general {D : Digraph V}
    {t₁ t₂ : DirTri D} {e₁ e₂ : Arc D}
    (hne : e₁ ≠ e₂)
    (h11 : triHasArc D t₁ e₁) (h12 : triHasArc D t₁ e₂)
    (h21 : triHasArc D t₂ e₁) (h22 : triHasArc D t₂ e₂) : t₁ = t₂ := by
  have hno_opp : ∀ (t : DirTri D), triHasArc D t e₁ → triHasArc D t e₂ →
      ¬ (e₁.1.2 = e₂.1.1 ∧ e₂.1.2 = e₁.1.1) := by
    intro t h1 h2 ⟨ha, hb⟩
    have ⟨h12, h23, h31⟩ := dirTri_verts_ne t
    have hval_ne : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
    simp only [triHasArc] at h1 h2
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    · exact hval_ne (h1.trans h2.symm)
    · rw [h1, h2] at hb; exact h31 hb
    · rw [h1, h2] at ha; exact h23 ha
    · rw [h1, h2] at ha; exact h31 ha
    · exact hval_ne (h1.trans h2.symm)
    · rw [h1, h2] at hb; exact h12 hb
    · rw [h1, h2] at hb; exact h23 hb
    · rw [h1, h2] at ha; exact h12 ha
    · exact hval_ne (h1.trans h2.symm)
  have hrot : ∀ (t : DirTri D), triHasArc D t e₁ → triHasArc D t e₂ →
      (e₁.1.2 = e₂.1.1 ∧
        ((t.1.1, t.1.2.1, t.1.2.2) = (e₁.1.1, e₁.1.2, e₂.1.2) ∨
         (t.1.2.1, t.1.2.2, t.1.1) = (e₁.1.1, e₁.1.2, e₂.1.2) ∨
         (t.1.2.2, t.1.1, t.1.2.1) = (e₁.1.1, e₁.1.2, e₂.1.2))) ∨
      (e₂.1.2 = e₁.1.1 ∧
        ((t.1.1, t.1.2.1, t.1.2.2) = (e₂.1.1, e₂.1.2, e₁.1.2) ∨
         (t.1.2.1, t.1.2.2, t.1.1) = (e₂.1.1, e₂.1.2, e₁.1.2) ∨
         (t.1.2.2, t.1.1, t.1.2.1) = (e₂.1.1, e₂.1.2, e₁.1.2))) := by
    intro ⟨⟨a, b, c⟩, _⟩ h1 h2
    have hval_ne : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
    simp only [triHasArc] at h1 h2
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hval_ne
    · left; rw [h1, h2]; exact ⟨rfl, Or.inl rfl⟩
    · right; rw [h1, h2]; exact ⟨rfl, Or.inr (Or.inr rfl)⟩
    · right; rw [h1, h2]; exact ⟨rfl, Or.inl rfl⟩
    · exact absurd (h1.trans h2.symm) hval_ne
    · left; rw [h1, h2]; exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · left; rw [h1, h2]; exact ⟨rfl, Or.inr (Or.inr rfl)⟩
    · right; rw [h1, h2]; exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact absurd (h1.trans h2.symm) hval_ne
  let f : V → ℕ := fun v => (Fintype.equivFin V v).1
  have hcanon_eq : ∀ (x y : V × V × V),
      (x = y ∨ (x.2.1, x.2.2, x.1) = y ∨ (x.2.2, x.1, x.2.1) = y) →
      f x.1 < f x.2.1 → f x.1 < f x.2.2 → f y.1 < f y.2.1 → f y.1 < f y.2.2 → x = y := by
    intro ⟨a, b, c⟩ ⟨a', b', c'⟩ h h1 h2 h1' h2'
    rcases h with heq | heq | heq
    · exact heq
    · have hb : b = a' := congrArg Prod.fst heq
      have hc : c = b' := congrArg (fun p => p.2.1) heq
      have ha : a = c' := congrArg (fun p => p.2.2) heq
      dsimp only at h1 h2 h1' h2'; rw [← hb, ← ha] at h2'; omega
    · have hc : c = a' := congrArg Prod.fst heq
      have ha : a = b' := congrArg (fun p => p.2.1) heq
      have hb : b = c' := congrArg (fun p => p.2.2) heq
      dsimp only at h1 h2 h1' h2'; rw [← hc, ← ha] at h1'; omega
  have hcyc : ∀ (x y z : V × V × V),
      (x = z ∨ (x.2.1, x.2.2, x.1) = z ∨ (x.2.2, x.1, x.2.1) = z) →
      (y = z ∨ (y.2.1, y.2.2, y.1) = z ∨ (y.2.2, y.1, y.2.1) = z) →
      (x = y ∨ (x.2.1, x.2.2, x.1) = y ∨ (x.2.2, x.1, x.2.1) = y) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨p, q, r⟩ hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    · simp only [Prod.mk.injEq] at hx hy ⊢; obtain ⟨rfl, rfl, rfl⟩ := hx; obtain ⟨rfl, rfl, rfl⟩ := hy; tauto
  apply Subtype.ext
  apply hcanon_eq t₁.1 t₂.1 _ t₁.2.2.2.2.1 t₁.2.2.2.2.2 t₂.2.2.2.2.1 t₂.2.2.2.2.2
  rcases hrot t₁ h11 h12 with ⟨hs1, h1⟩ | ⟨hs1, h1⟩ <;> rcases hrot t₂ h21 h22 with ⟨hs2, h2⟩ | ⟨hs2, h2⟩
  · exact hcyc _ _ _ h1 h2
  · exact absurd ⟨hs1, hs2⟩ (hno_opp t₁ h11 h12)
  · exact absurd ⟨hs2, hs1⟩ (hno_opp t₁ h11 h12)
  · exact hcyc _ _ _ h1 h2

/-- Any two distinct arcs of a directed triangle uniquely determine the triangle
(backward-compatible alias retaining `_hOr : D.IsOriented`). -/
lemma dirTri_unique_of_two_arcs {D : Digraph V} (_hOr : D.IsOriented)
    {t₁ t₂ : DirTri D} {e₁ e₂ : Arc D}
    (hne : e₁ ≠ e₂)
    (h11 : triHasArc D t₁ e₁) (h12 : triHasArc D t₁ e₂)
    (h21 : triHasArc D t₂ e₁) (h22 : triHasArc D t₂ e₂) : t₁ = t₂ :=
  dirTri_unique_of_two_arcs_general hne h11 h12 h21 h22

/-- The three arcs of a directed triangle `t`. -/
noncomputable def triArcs (D : Digraph V) (t : DirTri D) : Finset (Arc D) :=
  Finset.univ.filter (triHasArc D t)

omit [DecidableEq V] in
lemma mem_triArcs {D : Digraph V} {t : DirTri D} {e : Arc D} :
    e ∈ triArcs D t ↔ triHasArc D t e := by
  simp [triArcs]

lemma triArcs_card {D : Digraph V} (t : DirTri D) : (triArcs D t).card = 3 := by
  let e1 : Arc D := ⟨(t.1.1, t.1.2.1), t.2.1⟩
  let e2 : Arc D := ⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩
  let e3 : Arc D := ⟨(t.1.2.2, t.1.1), t.2.2.2.1⟩
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne t
  have hne12 : e1 ≠ e2 := fun h => h12 (congrArg (fun a : Arc D => a.1.1) h)
  have hne13 : e1 ≠ e3 := fun h => h31.symm (congrArg (fun a : Arc D => a.1.1) h)
  have hne23 : e2 ≠ e3 := fun h => h23 (congrArg (fun a : Arc D => a.1.1) h)
  have hset : triArcs D t = {e1, e2, e3} := by
    ext e; simp only [triArcs, Finset.mem_filter, Finset.mem_univ, true_and, triHasArc,
      Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, e1, e2, e3]
  rw [hset, Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]

/-- Directed triangles containing arc `e`. -/
noncomputable def trisContaining (D : Digraph V) (e : Arc D) : Finset (DirTri D) :=
  Finset.univ.filter (fun t => triHasArc D t e)

omit [DecidableEq V] in
lemma mem_trisContaining {D : Digraph V} {e : Arc D} {t : DirTri D} :
    t ∈ trisContaining D e ↔ triHasArc D t e := by
  simp [trisContaining]

/-- The `{0, 1}` directed-triangle–arc incidence matrix of `D`. -/
noncomputable def c3Matrix (D : Digraph V) : Matrix (DirTri D) (Arc D) ℤ :=
  fun t e => if triHasArc D t e then 1 else 0

omit [DecidableEq V] in
lemma c3Matrix_zero_one (D : Digraph V) (t : DirTri D) (e : Arc D) :
    c3Matrix D t e = 0 ∨ c3Matrix D t e = 1 := by
  dsimp only [c3Matrix]; split_ifs <;> simp

omit [DecidableEq V] in
lemma c3Matrix_row_nonempty (D : Digraph V) (t : DirTri D) :
    ∃ e : Arc D, c3Matrix D t e = 1 :=
  ⟨⟨(t.1.1, t.1.2.1), t.2.1⟩, by simp [c3Matrix, triHasArc]⟩

/-- Weighted arc-disjoint directed-triangle packing number `ν_{C₃}(D; c)`. -/
noncomputable def nuC3W (D : Digraph V) (c : Arc D → ℕ) : ℕ :=
  nuInt (c3Matrix D) c (fun _ => 1)

/-- Weighted directed-triangle transversal number `τ_{C₃}(D; c)`. -/
noncomputable def tauC3W (D : Digraph V) (c : Arc D → ℕ) : ℕ :=
  tauInt (c3Matrix D) c (fun _ => 1)

/-- Unweighted directed-triangle packing number `ν_{C₃}(D)`. -/
noncomputable def nuC3 (D : Digraph V) : ℕ := nuC3W D (fun _ => 1)

/-- Unweighted directed-triangle transversal number `τ_{C₃}(D)`. -/
noncomputable def tauC3 (D : Digraph V) : ℕ := tauC3W D (fun _ => 1)

/-- Fractional directed-triangle transversal number `τ*_{C₃}(D)`. -/
noncomputable def tauStarC3 (D : Digraph V) : ℝ :=
  tauStar (c3Matrix D) (fun _ => 1) (fun _ => 1)

/-- Private-arc hypothesis (`Astra #115 §6.1`): every directed triangle contains an arc lying in
no other directed triangle of `D`. -/
def HasPrivateArc (D : Digraph V) : Prop :=
  ∀ t : DirTri D, ∃ e : Arc D, triHasArc D t e ∧ ∀ t' : DirTri D, triHasArc D t' e → t' = t

/-- Multiplicity-`≤ 2` hypothesis (`Helium B6 Thm 1.1`): every arc lies in at most `2` directed
triangles (private arcs are NOT required). -/
def MultLeTwo (D : Digraph V) : Prop :=
  ∀ e : Arc D, (trisContaining D e).card ≤ 2

/-- Maximum size of an independent set of a finite simple graph `G`
(delegated to `DATG.Core.IndependentSets.indepNum`). -/
noncomputable abbrev indepNum {W : Type*} [Fintype W] (G : SimpleGraph W) : ℕ :=
  DATG.Core.IndependentSets.indepNum G

lemma card_le_indepNum {W : Type*} [Fintype W] {G : SimpleGraph W} {I : Finset W}
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) : I.card ≤ indepNum G :=
  DATG.Core.IndependentSets.card_le_indepNum hI

lemma exists_maxIndep {W : Type*} [Fintype W] (G : SimpleGraph W) :
    ∃ I : Finset W, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ I.card = indepNum G :=
  DATG.Core.IndependentSets.exists_maxIndep G

end DirectedTriangles

/-! ## Section 2: Paper 1 §6.1 — Private-Arc Weighted Oriented `C₃`-Tuza (`τ(c) ≤ (3/2) ν(c)`) -/

section PrivateArcThreeHalves

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Two arcs in a directed triangle either share a head-to-tail vertex (when distinct). -/
private lemma triHasArc_consecutive {D : Digraph V} {t : DirTri D} {e₁ e₂ : Arc D}
    (hne : e₁ ≠ e₂) (h1 : triHasArc D t e₁) (h2 : triHasArc D t e₂) :
    e₁.1.2 = e₂.1.1 ∨ e₂.1.2 = e₁.1.1 := by
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact absurd (Subtype.ext (h1.trans h2.symm)) hne
  · left; exact (congrArg Prod.snd h1).trans (congrArg Prod.fst h2).symm
  · right; exact (congrArg Prod.snd h2).trans (congrArg Prod.fst h1).symm
  · right; exact (congrArg Prod.snd h2).trans (congrArg Prod.fst h1).symm
  · exact absurd (Subtype.ext (h1.trans h2.symm)) hne
  · left; exact (congrArg Prod.snd h1).trans (congrArg Prod.fst h2).symm
  · left; exact (congrArg Prod.snd h1).trans (congrArg Prod.fst h2).symm
  · right; exact (congrArg Prod.snd h2).trans (congrArg Prod.fst h1).symm
  · exact absurd (Subtype.ext (h1.trans h2.symm)) hne

/-- Retained-arc graph `J` for Paper 1 §6.1: vertices are positive-cost arcs not selected as the
private arc of any positive-cost triangle; edges join the two retained arcs of each positive-cost
triangle. -/
private def makePrivRetGraph {D : Digraph V} (c : Arc D → ℕ) (priv : DirTri D → Arc D) :
    SimpleGraph {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e} where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ t : DirTri D,
    (∀ a ∈ triArcs D t, 0 < c a) ∧ triHasArc D t e₁.1 ∧ triHasArc D t e₂.1
  symm := ⟨fun _ _ ⟨hne, t, hpos, h1, h2⟩ => ⟨hne.symm, t, hpos, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- `J` is triangle-free (`Astra #115 §6.1`). -/
private lemma privRetGraph_cliqueFree_three {D : Digraph V} (c : Arc D → ℕ)
    (priv : DirTri D → Arc D)
    (hpriv_mem : ∀ t, triHasArc D t (priv t))
    (_hpriv_uniq : ∀ t t', triHasArc D t' (priv t) → t' = t) :
    (makePrivRetGraph c priv).CliqueFree 3 := by
  let J := makePrivRetGraph c priv
  intro s hs
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  obtain ⟨hne12, t12, hpos12, ht12_1, ht12_2⟩ := h12
  obtain ⟨hne13, t13, _, ht13_1, ht13_3⟩ := h13
  obtain ⟨hne23, t23, _, ht23_2, ht23_3⟩ := h23
  -- The third arc of `t12` must be `priv t12`.
  have hthird : ∀ e : Arc D, triHasArc D t12 e → e ≠ e₁.1 → e ≠ e₂.1 → e = priv t12 := by
    intro e he hne1 hne2
    have hcard : (triArcs D t12).card = 3 := triArcs_card t12
    have hsub : ({e₁.1, e₂.1, priv t12} : Finset (Arc D)) ⊆ triArcs D t12 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_triArcs]
      rcases hx with rfl | rfl | rfl
      · exact ht12_1
      · exact ht12_2
      · exact hpriv_mem t12
    have hnp1 : priv t12 ≠ e₁.1 := e₁.2.2 t12 hpos12
    have hnp2 : priv t12 ≠ e₂.1 := e₂.2.2 t12 hpos12
    have hne12' : e₁.1 ≠ e₂.1 := fun h => hne12 (Subtype.ext h)
    have heq_set : ({e₁.1, e₂.1, priv t12} : Finset (Arc D)) = triArcs D t12 :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [hcard, Finset.card_insert_of_notMem (by simp [hne12', hnp1.symm]),
          Finset.card_pair hnp2.symm])
    have hm : e ∈ ({e₁.1, e₂.1, priv t12} : Finset (Arc D)) := heq_set.symm ▸ mem_triArcs.mpr he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact absurd rfl hne1
    · exact absurd rfl hne2
    · rfl
  -- Two consecutive arcs in `t12`: WLOG `e₁.tgt = e₂.src`.
  have hcheck : ∀ {x y : {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e}}
      (txy : DirTri D) (hposxy : ∀ a ∈ triArcs D txy, 0 < c a)
      (hxy_x : triHasArc D txy x.1) (hxy_y : triHasArc D txy y.1)
      (hseq : x.1.1.2 = y.1.1.1)
      (hx3 : x.1.1.2 = e₃.1.1.1 ∨ e₃.1.1.2 = x.1.1.1)
      (hy3 : y.1.1.2 = e₃.1.1.1 ∨ e₃.1.1.2 = y.1.1.1), False := by
    intro x y txy hposxy hxy_x hxy_y hseq hx3 hy3
    rcases hx3 with hx3 | hx3 <;> rcases hy3 with hy3 | hy3
    · have hloop : y.1.1.1 = y.1.1.2 := hseq.symm.trans (hx3.trans hy3.symm)
      have hadj := y.1.2; rw [hloop] at hadj; exact D.loopless _ hadj
    · have hloop : e₃.1.1.1 = e₃.1.1.2 := hx3.symm.trans (hseq.trans hy3.symm)
      have hadj := e₃.1.2; rw [hloop] at hadj; exact D.loopless _ hadj
    · -- `e₃ = (y.tgt, x.src)` closes `txy`!
      have hclose : ∃ z : Arc D, triHasArc D txy z ∧ z.1 = (y.1.1.2, x.1.1.1) := by
        rcases hxy_x with hx | hx | hx <;> rcases hxy_y with hy | hy | hy
        · exfalso; rw [hx, hy] at hseq; exact (dirTri_verts_ne txy).1 hseq.symm
        · exact ⟨⟨(txy.1.2.2, txy.1.1), txy.2.2.2.1⟩, Or.inr (Or.inr rfl), by rw [hx, hy]⟩
        · exfalso; rw [hx, hy] at hseq; exact (dirTri_verts_ne txy).2.1 hseq
        · exfalso; rw [hx, hy] at hseq; exact (dirTri_verts_ne txy).2.2 hseq
        · exfalso; rw [hx, hy] at hseq; exact (dirTri_verts_ne txy).2.1 hseq.symm
        · exact ⟨⟨(txy.1.1, txy.1.2.1), txy.2.1⟩, Or.inl rfl, by rw [hx, hy]⟩
        · exact ⟨⟨(txy.1.2.1, txy.1.2.2), txy.2.2.1⟩, Or.inr (Or.inl rfl), by rw [hx, hy]⟩
        · exfalso; rw [hx, hy] at hseq; exact (dirTri_verts_ne txy).1 hseq
        · exfalso; rw [hx, hy] at hseq; exact (dirTri_verts_ne txy).2.2 hseq.symm
      obtain ⟨z, hzt, hzval⟩ := hclose
      have he3_eq : e₃.1 = z := Subtype.ext (Prod.ext
        (hy3.symm.trans (congrArg Prod.fst hzval).symm)
        (hx3.trans (congrArg Prod.snd hzval).symm))
      have hz_priv : z = priv txy := by
        have hnp1 : priv txy ≠ x.1 := x.2.2 txy hposxy
        have hnp2 : priv txy ≠ y.1 := y.2.2 txy hposxy
        have hsub : ({x.1, y.1, priv txy} : Finset (Arc D)) ⊆ triArcs D txy := fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rw [mem_triArcs]
          rcases hw with rfl | rfl | rfl; exact hxy_x; exact hxy_y; exact hpriv_mem txy
        have hne_xy : x.1 ≠ y.1 := fun h => by
          have : y.1.1.1 = y.1.1.2 := hseq.symm.trans (congrArg (fun a : Arc D => a.1.2) h)
          have hadj := y.1.2; rw [this] at hadj; exact D.loopless _ hadj
        have heq_set : ({x.1, y.1, priv txy} : Finset (Arc D)) = triArcs D txy :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [triArcs_card txy, Finset.card_insert_of_notMem (by simp [hne_xy, hnp1.symm]),
              Finset.card_pair hnp2.symm])
        have hm : z ∈ ({x.1, y.1, priv txy} : Finset (Arc D)) := heq_set.symm ▸ mem_triArcs.mpr hzt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hzx | hzy | hzp
        · exfalso
          have h := congrArg Prod.snd hzval; rw [hzx] at h
          have hadj := x.1.2; rw [h] at hadj; exact D.loopless _ hadj
        · exfalso
          have h := congrArg Prod.fst hzval; rw [hzy] at h
          have hadj := y.1.2; rw [h] at hadj; exact D.loopless _ hadj
        · exact hzp
      exact e₃.2.2 txy hposxy (hz_priv.symm.trans he3_eq.symm)
    · have hloop : x.1.1.1 = x.1.1.2 := hx3.symm.trans (hy3.trans hseq.symm)
      have hadj := x.1.2; rw [hloop] at hadj; exact D.loopless _ hadj
  have hc13 := triHasArc_consecutive (fun h => hne13 (Subtype.ext h)) ht13_1 ht13_3
  have hc23 := triHasArc_consecutive (fun h => hne23 (Subtype.ext h)) ht23_2 ht23_3
  rcases triHasArc_consecutive (fun h => hne12 (Subtype.ext h)) ht12_1 ht12_2 with h12s | h21s
  · exact hcheck t12 hpos12 ht12_1 ht12_2 h12s hc13 hc23
  · exact hcheck t12 hpos12 ht12_2 ht12_1 h21s hc23 hc13

/-- **Astra #115 §6.1 Independent-Set Estimate (Even/General Case):**
For any nonnegative integer weighting `h` on any subset `U` of vertices of `J`, there is an
independent set `I ⊆ U` with `∑ u ∈ U, h u ≤ 4 * ∑ u ∈ I, h u`. -/
private lemma indep_weight_ge_quarter {D : Digraph V} (c : Arc D → ℕ) (priv : DirTri D → Arc D)
    (U : Finset {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e})
    (h : {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e} → ℕ) :
    ∃ I ⊆ U, (∀ u ∈ I, ∀ v ∈ I, ¬ (makePrivRetGraph c priv).Adj u v) ∧
      ∑ u ∈ U, h u ≤ 4 * ∑ u ∈ I, h u := by
  let J := makePrivRetGraph c priv
  let Iof (f : V → Bool) := U.filter fun u => f u.1.1.1 = false ∧ f u.1.1.2 = true
  have hindep : ∀ f : V → Bool, ∀ u ∈ Iof f, ∀ v ∈ Iof f, ¬ J.Adj u v := by
    intro f u hu v hv ⟨hne, t, _, ht1, ht2⟩
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    rcases triHasArc_consecutive (fun h => hne (Subtype.ext h)) ht1 ht2 with h1 | h2
    · rw [h1] at hu'; rw [hu'.2] at hv'; exact Bool.noConfusion hv'.1
    · rw [h2] at hv'; rw [hv'.2] at hu'; exact Bool.noConfusion hu'.1
  have hcount : ∀ u : {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e},
      4 * (Finset.univ.filter fun f : V → Bool => f u.1.1.1 = false ∧ f u.1.1.2 = true).card =
      Fintype.card (V → Bool) := by
    intro u
    have hne : u.1.1.1 ≠ u.1.1.2 := fun heq => D.loopless _ (heq ▸ u.1.2)
    let p := u.1.1.1; let q := u.1.1.2
    let eqv : (V → Bool) ≃ Bool × Bool × ({v : V // v ≠ p ∧ v ≠ q} → Bool) :=
      { toFun := fun f => (f p, f q, fun x => f x.1)
        invFun := fun ⟨bp, bq, g⟩ v =>
          if hp : v = p then bp else if hq : v = q then bq else g ⟨v, hp, hq⟩
        left_inv := fun f => by ext v; dsimp only; split_ifs with hp hq <;> [exact hp ▸ rfl; exact hq ▸ rfl; rfl]
        right_inv := fun ⟨bp, bq, g⟩ => by
          simp only [dite_true, Prod.mk.injEq, true_and]
          refine ⟨by rw [dite_eq_right hne.symm], ?_⟩
          ext x; simp [x.2.1, x.2.2] }
    have hfilt : (Finset.univ.filter fun f : V → Bool => f p = false ∧ f q = true).card =
        Fintype.card ({v : V // v ≠ p ∧ v ≠ q} → Bool) := by
      refine Finset.card_bij (fun f _ => (fun x => f x.1 : {v : V // v ≠ p ∧ v ≠ q} → Bool))
        (fun _ _ => Finset.mem_univ _)
        (fun f₁ hf₁ f₂ hf₂ heq => by
          have h1 := (Finset.mem_filter.mp hf₁).2
          have h2 := (Finset.mem_filter.mp hf₂).2
          ext v
          by_cases hp : v = p
          · subst hp; exact h1.1.trans h2.1.symm
          · by_cases hq : v = q
            · subst hq; exact h1.2.trans h2.2.symm
            · exact congrFun heq ⟨v, hp, hq⟩)
        (fun g _ => ⟨eqv.symm (false, true, g),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [eqv],
            by change (if hp : q = p then false else if hq : q = q then true else g ⟨q, hp, hq⟩) = true
               rw [dite_eq_right hne.symm, dite_eq_left rfl]⟩,
          by ext x; simp [eqv, x.2.1, x.2.2]⟩)
    rw [hfilt, Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
    ring
  have hsum : ∑ f : V → Bool, 4 * ∑ u ∈ Iof f, h u = Fintype.card (V → Bool) * ∑ u ∈ U, h u := by
    calc ∑ f : V → Bool, 4 * ∑ u ∈ Iof f, h u
        = ∑ f : V → Bool, ∑ u ∈ U, if f u.1.1.1 = false ∧ f u.1.1.2 = true then 4 * h u else 0 :=
          Finset.sum_congr rfl fun f _ => by
            rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ u ∈ U, ∑ f : V → Bool, if f u.1.1.1 = false ∧ f u.1.1.2 = true then 4 * h u else 0 :=
          Finset.sum_comm
      _ = ∑ u ∈ U, (4 * (Finset.univ.filter fun f : V → Bool => f u.1.1.1 = false ∧ f u.1.1.2 = true).card) * h u :=
          Finset.sum_congr rfl fun u _ => by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; ring
      _ = ∑ u ∈ U, Fintype.card (V → Bool) * h u :=
          Finset.sum_congr rfl fun u _ => by rw [hcount u]
      _ = Fintype.card (V → Bool) * ∑ u ∈ U, h u := (Finset.mul_sum ..).symm
  by_contra hno
  push Not at hno
  have hne_f : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  have hlt : ∑ f : V → Bool, 4 * ∑ u ∈ Iof f, h u < ∑ _f : V → Bool, ∑ u ∈ U, h u :=
    Finset.sum_lt_sum_of_nonempty hne_f fun f _ => hno (Iof f) (Finset.filter_subset _ _) (hindep f)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  linarith

omit [Fintype V] in
/-- Prim spanning tree bipartition: for any finite nonempty arc set `C` whose undirected graph on
its endpoint set `W` is connected, there exists a subset `T ⊆ C` of size `W.card - 1` and a
`2`-coloring `col : V → Bool` separating the endpoints of every arc in `T`. -/
private lemma connected_arcs_tree_bipartition {D : Digraph V} {α : Type*} [DecidableEq α]
    (C : Finset α) (toArc : α → Arc D) (hCne : C.Nonempty)
    (W : Finset V) (hW : ∀ v, v ∈ W ↔ ∃ a ∈ C, v = (toArc a).1.1 ∨ v = (toArc a).1.2)
    (hconn : ∀ (S : Finset V), S.Nonempty → (S ⊂ W) →
      ∃ a ∈ C, ((toArc a).1.1 ∈ S ∧ (toArc a).1.2 ∉ S) ∨ ((toArc a).1.2 ∈ S ∧ (toArc a).1.1 ∉ S)) :
    ∃ (T : Finset α) (col : V → Bool),
      T ⊆ C ∧ W.card ≤ T.card + 1 ∧ ∀ a ∈ T, col (toArc a).1.1 ≠ col (toArc a).1.2 := by
  have hgrow : ∀ (k : ℕ) (S : Finset V) (T : Finset α) (col : V → Bool),
      S.Nonempty → S ⊆ W → W.card - S.card = k →
      T ⊆ C → S.card ≤ T.card + 1 →
      (∀ a ∈ T, (toArc a).1.1 ∈ S ∧ (toArc a).1.2 ∈ S ∧ col (toArc a).1.1 ≠ col (toArc a).1.2) →
      ∃ (T' : Finset α) (col' : V → Bool),
        T' ⊆ C ∧ W.card ≤ T'.card + 1 ∧ ∀ a ∈ T', col' (toArc a).1.1 ≠ col' (toArc a).1.2 := by
    intro k
    induction k with
    | zero =>
      intro S T col _ hSW hk hTC hST hcol
      have hWle : W.card ≤ S.card := by omega
      exact ⟨T, col, hTC, hWle.trans hST, fun a ha => (hcol a ha).2.2⟩
    | succ k ih =>
      intro S T col hSne hSW hk hTC hST hcol
      have hssub : S ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨hSW, fun heq => by
        rw [heq] at hk; omega⟩
      obtain ⟨a, haC, hcross⟩ := hconn S hSne hssub
      rcases hcross with ⟨h1S, h2nS⟩ | ⟨h2S, h1nS⟩
      · let y := (toArc a).1.2
        have hyW : y ∈ W := (hW y).mpr ⟨a, haC, Or.inr rfl⟩
        have ha_not_T : a ∉ T := fun haT => h2nS (hcol a haT).2.1
        let col' : V → Bool := Function.update col y (!col (toArc a).1.1)
        have hcol' : ∀ b ∈ insert a T, (toArc b).1.1 ∈ insert y S ∧ (toArc b).1.2 ∈ insert y S ∧
            col' (toArc b).1.1 ≠ col' (toArc b).1.2 := by
          intro b hb
          rcases Finset.mem_insert.mp hb with hb_eq | hbT
          · rw [hb_eq]
            have hne : (toArc a).1.1 ≠ y := fun heq => by dsimp only [y] at heq; rw [← heq] at h2nS; exact h2nS h1S
            refine ⟨Finset.mem_insert_of_mem h1S, Finset.mem_insert_self y S, ?_⟩
            dsimp only [col']
            rw [Function.update_of_ne hne, Function.update_self]
            cases col (toArc a).1.1 <;> decide
          · obtain ⟨hb1, hb2, hbne⟩ := hcol b hbT
            have h1ne : (toArc b).1.1 ≠ y := fun heq => by dsimp only [y] at heq; rw [← heq] at h2nS; exact h2nS hb1
            have h2ne : (toArc b).1.2 ≠ y := fun heq => by dsimp only [y] at heq; rw [← heq] at h2nS; exact h2nS hb2
            exact ⟨Finset.mem_insert_of_mem hb1, Finset.mem_insert_of_mem hb2, by
              simpa [col', Function.update_of_ne h1ne, Function.update_of_ne h2ne] using hbne⟩
        have hcard_S : (insert y S).card = S.card + 1 := Finset.card_insert_of_notMem h2nS
        have hcard_T : (insert a T).card = T.card + 1 := Finset.card_insert_of_notMem ha_not_T
        exact ih (insert y S) (insert a T) col' ⟨y, Finset.mem_insert_self y S⟩
          (Finset.insert_subset hyW hSW) (by omega) (Finset.insert_subset haC hTC) (by omega) hcol'
      · let y := (toArc a).1.1
        have hyW : y ∈ W := (hW y).mpr ⟨a, haC, Or.inl rfl⟩
        have ha_not_T : a ∉ T := fun haT => h1nS (hcol a haT).1
        let col' : V → Bool := Function.update col y (!col (toArc a).1.2)
        have hcol' : ∀ b ∈ insert a T, (toArc b).1.1 ∈ insert y S ∧ (toArc b).1.2 ∈ insert y S ∧
            col' (toArc b).1.1 ≠ col' (toArc b).1.2 := by
          intro b hb
          rcases Finset.mem_insert.mp hb with hb_eq | hbT
          · rw [hb_eq]
            have hne : (toArc a).1.2 ≠ y := fun heq => by dsimp only [y] at heq; rw [← heq] at h1nS; exact h1nS h2S
            refine ⟨Finset.mem_insert_self y S, Finset.mem_insert_of_mem h2S, ?_⟩
            dsimp only [col']
            rw [Function.update_self, Function.update_of_ne hne]
            cases col (toArc a).1.2 <;> decide
          · obtain ⟨hb1, hb2, hbne⟩ := hcol b hbT
            have h1ne : (toArc b).1.1 ≠ y := fun heq => by dsimp only [y] at heq; rw [← heq] at h1nS; exact h1nS hb1
            have h2ne : (toArc b).1.2 ≠ y := fun heq => by dsimp only [y] at heq; rw [← heq] at h1nS; exact h1nS hb2
            exact ⟨Finset.mem_insert_of_mem hb1, Finset.mem_insert_of_mem hb2, by
              simpa [col', Function.update_of_ne h1ne, Function.update_of_ne h2ne] using hbne⟩
        have hcard_S : (insert y S).card = S.card + 1 := Finset.card_insert_of_notMem h1nS
        have hcard_T : (insert a T).card = T.card + 1 := Finset.card_insert_of_notMem ha_not_T
        exact ih (insert y S) (insert a T) col' ⟨y, Finset.mem_insert_self y S⟩
          (Finset.insert_subset hyW hSW) (by omega) (Finset.insert_subset haC hTC) (by omega) hcol'
  obtain ⟨a₀, ha₀⟩ := hCne
  let v₀ := (toArc a₀).1.1
  have hv₀W : v₀ ∈ W := (hW v₀).mpr ⟨a₀, ha₀, Or.inl rfl⟩
  exact hgrow (W.card - 1) {v₀} ∅ (fun _ => false) ⟨v₀, Finset.mem_singleton_self v₀⟩
    (Finset.singleton_subset_iff.mpr hv₀W) (by simp) (Finset.empty_subset _) (by simp) (by simp)

/-- Balanced-split binomial identity: `r * (r - 1) * C(r - 2, k - 1) = k * (r - k) * C(r, k)`. -/
private lemma balanced_split_choose_id {r k : ℕ} (hr : 2 ≤ r) (hk1 : 1 ≤ k) (hkr : k < r) :
    r * (r - 1) * Nat.choose (r - 2) (k - 1) = k * (r - k) * Nat.choose r k := by
  have h1 : k * Nat.choose r k = r * Nat.choose (r - 1) (k - 1) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa [mul_comm] using (Nat.add_one_mul_choose_eq r' k').symm
  have h2 : (r - k) * Nat.choose (r - 1) (k - 1) = (r - 1) * Nat.choose (r - 2) (k - 1) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    obtain ⟨r'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r' ≠ 0)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hsub : r'' + 1 - k' = (r'' + 1 + 1) - (k' + 1) := by omega
    have hrec := Nat.choose_succ_right_eq (r'' + 1) k'
    -- Use `Nat.add_one_mul_choose_eq` on `r''` and `r'' - k'`.
    have hsym1 : Nat.choose (r'' + 1) k' = Nat.choose (r'' + 1) (r'' + 1 - k') :=
      (Nat.choose_symm (by omega : k' ≤ r'' + 1)).symm
    have hsym2 : Nat.choose r'' k' = Nat.choose r'' (r'' - k') :=
      (Nat.choose_symm (by omega : k' ≤ r'')).symm
    have hmul := Nat.add_one_mul_choose_eq r'' (r'' - k')
    have hadd : r'' - k' + 1 = r'' + 1 - k' := by omega
    rw [hadd] at hmul
    rw [show r'' + 1 + 1 - 1 = r'' + 1 by omega, show r'' + 1 + 1 - 2 = r'' by omega,
      show k' + 1 - 1 = k' by omega, ← hsub, hsym1, hsym2]
    linarith
  calc r * (r - 1) * Nat.choose (r - 2) (k - 1)
      = r * ((r - 1) * Nat.choose (r - 2) (k - 1)) := by ring
    _ = r * ((r - k) * Nat.choose (r - 1) (k - 1)) := by rw [h2]
    _ = (r - k) * (r * Nat.choose (r - 1) (k - 1)) := by ring
    _ = (r - k) * (k * Nat.choose r k) := by rw [← h1]
    _ = k * (r - k) * Nat.choose r k := by ring

/-- **Astra #115 §6.1 Odd-Weight Independent-Set Estimate:**
For any nonnegative integer weighting `h` on any subset `U` of `J` with `Odd (∑ u ∈ U, h u)`,
there exists an independent set `I ⊆ U` with `∑ u ∈ U, h u + 3 ≤ 4 * ∑ u ∈ I, h u`. -/
private lemma indep_weight_ge_odd {D : Digraph V} (c : Arc D → ℕ) (priv : DirTri D → Arc D)
    (hpriv_mem : ∀ t, triHasArc D t (priv t))
    (hpriv_uniq : ∀ t t', triHasArc D t' (priv t) → t' = t)
    (U : Finset {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e})
    (h : {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e} → ℕ)
    (hodd : Odd (∑ u ∈ U, h u)) :
    ∃ I ⊆ U, (∀ u ∈ I, ∀ v ∈ I, ¬ (makePrivRetGraph c priv).Adj u v) ∧
      ∑ u ∈ U, h u + 3 ≤ 4 * ∑ u ∈ I, h u := by
  let J := makePrivRetGraph c priv
  let Ret := {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e}
  -- First prove the claim on a single connected component `C` of `J[Upos]` with odd weight.
  have hcomp_odd : ∀ (C : Finset Ret),
      (∀ u ∈ C, 0 < h u) → Odd (∑ u ∈ C, h u) →
      (J.induce {u : Ret | u ∈ C}).Preconnected →
      ∃ I ⊆ C, (∀ u ∈ I, ∀ v ∈ I, ¬ J.Adj u v) ∧
        ∑ u ∈ C, h u + 3 ≤ 4 * ∑ u ∈ I, h u := by
    intro C hpos hCodd hCconn
    set B := ∑ u ∈ C, h u
    have hB1 : 1 ≤ B := by obtain ⟨k, hk⟩ := hCodd; omega
    by_cases hB_eq1 : B = 1
    · have hCne : C.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp [B, he] at hB_eq1
      obtain ⟨u₀, hu₀⟩ := hCne
      have hhu : 1 ≤ h u₀ := hpos u₀ hu₀
      exact ⟨{u₀}, Finset.singleton_subset_iff.mpr hu₀,
        fun u hu v hv => by simp at hu hv; subst hu hv; exact J.loopless.irrefl _,
        by simp; omega⟩
    · by_cases hB_eq3 : B = 3
      · by_cases hbig : ∃ u₀ ∈ C, 2 ≤ h u₀
        · obtain ⟨u₀, hu₀, hge2⟩ := hbig
          exact ⟨{u₀}, Finset.singleton_subset_iff.mpr hu₀,
            fun u hu v hv => by simp at hu hv; subst hu hv; exact J.loopless.irrefl _,
            by simp; omega⟩
        · push Not at hbig
          have h1all : ∀ u ∈ C, h u = 1 := fun u hu => by have := hpos u hu; have := hbig u hu; omega
          have hcard3 : C.card = 3 := by
            have hsum1 : ∑ u ∈ C, h u = C.card := by
              calc ∑ u ∈ C, h u = ∑ _u ∈ C, 1 := Finset.sum_congr rfl fun u hu => h1all u hu
                _ = C.card := by simp
            exact hsum1.symm.trans hB_eq3
          obtain ⟨u₁, u₂, u₃, h12, h13, h23, hCeq⟩ := Finset.card_eq_three.mp hcard3
          have hnot_cl : ¬ (J.Adj u₁ u₂ ∧ J.Adj u₁ u₃ ∧ J.Adj u₂ u₃) := by
            rintro ⟨a12, a13, a23⟩
            have hcf := privRetGraph_cliqueFree_three c priv hpriv_mem hpriv_uniq
            exact hcf C (SimpleGraph.is3Clique_iff.mpr ⟨u₁, u₂, u₃, a12, a13, a23, hCeq⟩)
          have hpair_ok : ∃ x y : Ret, x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ ¬ J.Adj x y := by
            by_cases a12 : J.Adj u₁ u₂
            · by_cases a13 : J.Adj u₁ u₃
              · have a23 : ¬ J.Adj u₂ u₃ := fun h => hnot_cl ⟨a12, a13, h⟩
                exact ⟨u₂, u₃, hCeq ▸ by simp, hCeq ▸ by simp, h23, a23⟩
              · exact ⟨u₁, u₃, hCeq ▸ by simp, hCeq ▸ by simp, h13, a13⟩
            · exact ⟨u₁, u₂, hCeq ▸ by simp, hCeq ▸ by simp, h12, a12⟩
          obtain ⟨x, y, hxC, hyC, hxy_ne, hxy_na⟩ := hpair_ok
          refine ⟨{x, y}, Finset.insert_subset hxC (Finset.singleton_subset_iff.mpr hyC),
            fun u hu v hv => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · exact J.loopless.irrefl _
              · exact hxy_na
              · exact fun h => hxy_na h.symm
              · exact J.loopless.irrefl _,
            by rw [Finset.sum_pair hxy_ne, h1all x hxC, h1all y hyC]; omega⟩
      · have hB5 : 5 ≤ B := by obtain ⟨k, hk⟩ := hCodd; omega
        let W : Finset V := C.biUnion fun u => {u.1.1.1, u.1.1.2}
        have hW_iff : ∀ v : V, v ∈ W ↔ ∃ u ∈ C, v = u.1.1.1 ∨ v = u.1.1.2 := fun v => by
          simp [W]
        have hCne : C.Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp [B, he] at hB5
        set r := W.card
        have hr_ge2 : 2 ≤ r := by
          obtain ⟨u₀, hu₀⟩ := hCne
          have hne : u₀.1.1.1 ≠ u₀.1.1.2 := fun heq => D.loopless _ (heq ▸ u₀.1.2)
          have hsub : ({u₀.1.1.1, u₀.1.1.2} : Finset V) ⊆ W :=
            Finset.subset_biUnion_of_mem (fun u : Ret => ({u.1.1.1, u.1.1.2} : Finset V)) hu₀
          calc 2 = ({u₀.1.1.1, u₀.1.1.2} : Finset V).card := (Finset.card_pair hne).symm
            _ ≤ W.card := Finset.card_le_card hsub
        by_cases hlt : r < B
        · -- Balanced random split of `W` into size `k := r / 2` and `r - k`.
          let k : ℕ := r / 2
          have hk1 : 1 ≤ k := by omega
          have hkr : k < r := by omega
          let Splits : Finset (Finset V) := W.powersetCard k
          let Iof (S : Finset V) := C.filter fun u => u.1.1.1 ∈ S ∧ u.1.1.2 ∉ S
          have hindep : ∀ S : Finset V, ∀ u ∈ Iof S, ∀ v ∈ Iof S, ¬ J.Adj u v := by
            intro S u hu v hv ⟨hne, _, _, ht1, ht2⟩
            have hu' := (Finset.mem_filter.mp hu).2
            have hv' := (Finset.mem_filter.mp hv).2
            rcases triHasArc_consecutive (fun h => hne (Subtype.ext h)) ht1 ht2 with h1 | h2
            · exact hu'.2 (h1.symm ▸ hv'.1)
            · exact hv'.2 (h2.symm ▸ hu'.1)
          have hcnt : ∀ u ∈ C,
              (Splits.filter fun S => u.1.1.1 ∈ S ∧ u.1.1.2 ∉ S).card = Nat.choose (r - 2) (k - 1) := by
            intro u hu
            let p := u.1.1.1; let q := u.1.1.2
            have hpW : p ∈ W := (hW_iff p).mpr ⟨u, hu, Or.inl rfl⟩
            have hqW : q ∈ W := (hW_iff q).mpr ⟨u, hu, Or.inr rfl⟩
            have hpq : p ≠ q := fun heq => D.loopless p (by
              have hadj := u.1.2; dsimp only [p, q] at heq; rwa [← heq] at hadj)
            let W' := (W.erase p).erase q
            have hW'_card : W'.card = r - 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hqW⟩),
                Finset.card_erase_of_mem hpW]; omega
            rw [← hW'_card, ← Finset.card_powersetCard (k - 1) W']
            refine Finset.card_bij (fun S _ => S.erase p)
              (fun S hS => by
                obtain ⟨hSp, hpS, hqS⟩ := Finset.mem_filter.mp hS
                obtain ⟨hSW, hScard⟩ := Finset.mem_powersetCard.mp hSp
                refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
                · obtain ⟨hxp, hxS⟩ := Finset.mem_erase.mp hx
                  exact Finset.mem_erase.mpr ⟨fun hxq => by rw [hxq] at hxS; exact hqS hxS,
                    Finset.mem_erase.mpr ⟨hxp, hSW hxS⟩⟩
                · rw [Finset.card_erase_of_mem hpS, hScard])
              (fun S₁ hS₁ S₂ hS₂ heq => by
                have hp1 := (Finset.mem_filter.mp hS₁).2.1
                have hp2 := (Finset.mem_filter.mp hS₂).2.1
                rw [← Finset.insert_erase hp1, ← Finset.insert_erase hp2, heq])
              (fun T hT => by
                obtain ⟨hTW', hTcard⟩ := Finset.mem_powersetCard.mp hT
                have hpT : p ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hTW' h)).2).1 rfl
                have hqT : q ∉ T := fun h => (Finset.mem_erase.mp (hTW' h)).1 rfl
                refine ⟨insert p T, Finset.mem_filter.mpr
                  ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hpW
                    (fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hTW' hx))),
                    by rw [Finset.card_insert_of_notMem hpT, hTcard]; omega⟩,
                   Finset.mem_insert_self p T,
                   fun hm => by rcases Finset.mem_insert.mp hm with h | h; exact hpq.symm h; exact hqT h⟩,
                  Finset.erase_insert hpT⟩)
          have hchoose_pos : 0 < Nat.choose r k := Nat.choose_pos (le_of_lt hkr)
          have hmul_ineq : (r + 1) * (r - 1) ≤ 4 * (k * (r - k)) := by
            rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
            · have hk_eq : k = t := by dsimp only [k]; omega
              rw [hk_eq, show r = 2 * t by omega, show 2 * t - t = t by omega]
              have ht1 : 1 ≤ t := by omega
              have h1 : (2 * t + 1) * (2 * t - 1) + 1 = 4 * (t * t) := by
                zify [show 1 ≤ 2 * t by omega]; ring
              omega
            · have hk_eq : k = t := by dsimp only [k]; omega
              rw [hk_eq, show r = 2 * t + 1 by omega, show 2 * t + 1 - 1 = 2 * t by omega,
                show 2 * t + 1 - t = t + 1 by omega]
              nlinarith
          have hsum_eq : ∑ S ∈ Splits, 4 * r * (r - 1) * (∑ u ∈ Iof S, h u) =
              4 * (k * (r - k)) * Nat.choose r k * B := by
            calc ∑ S ∈ Splits, 4 * r * (r - 1) * (∑ u ∈ Iof S, h u)
                = ∑ S ∈ Splits, ∑ u ∈ C, if u.1.1.1 ∈ S ∧ u.1.1.2 ∉ S then 4 * r * (r - 1) * h u else 0 :=
                  Finset.sum_congr rfl fun S _ => by
                    rw [Finset.mul_sum, Finset.sum_filter]
              _ = ∑ u ∈ C, ∑ S ∈ Splits, if u.1.1.1 ∈ S ∧ u.1.1.2 ∉ S then 4 * r * (r - 1) * h u else 0 :=
                  Finset.sum_comm
              _ = ∑ u ∈ C, 4 * (r * (r - 1) * Nat.choose (r - 2) (k - 1)) * h u :=
                  Finset.sum_congr rfl fun u hu => by
                    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hcnt u hu]; ring
              _ = ∑ u ∈ C, 4 * (k * (r - k) * Nat.choose r k) * h u := by
                  rw [balanced_split_choose_id hr_ge2 hk1 hkr]
              _ = 4 * (k * (r - k)) * Nat.choose r k * B := by
                  dsimp only [B]; rw [← Finset.mul_sum]; ring
          have hSplits_card : Splits.card = Nat.choose r k := Finset.card_powersetCard k W
          have hSplits_ne : Splits.Nonempty := Finset.card_pos.mp (by rw [hSplits_card]; exact hchoose_pos)
          have hex_S : ∃ S ∈ Splits, (r + 1) * (r - 1) * B ≤ 4 * r * (r - 1) * (∑ u ∈ Iof S, h u) := by
            by_contra hno; push Not at hno
            have hlt_s := Finset.sum_lt_sum_of_nonempty hSplits_ne hno
            simp only [Finset.sum_const, smul_eq_mul, hSplits_card] at hlt_s
            have hge_s : (r + 1) * (r - 1) * Nat.choose r k * B ≤
                4 * (k * (r - k)) * Nat.choose r k * B :=
              Nat.mul_le_mul_right B (Nat.mul_le_mul_right (Nat.choose r k) hmul_ineq)
            rw [hsum_eq] at hlt_s
            have hle_eq : Nat.choose r k * ((r + 1) * (r - 1) * B) =
                (r + 1) * (r - 1) * Nat.choose r k * B := by ring
            rw [hle_eq] at hlt_s
            exact absurd (lt_of_le_of_lt hge_s hlt_s) (lt_irrefl _)
          obtain ⟨S, _, hSge⟩ := hex_S
          have hr1_pos : 0 < r - 1 := by omega
          have hdiv : (r + 1) * B ≤ 4 * r * (∑ u ∈ Iof S, h u) := by
            have : (r - 1) * ((r + 1) * B) ≤ (r - 1) * (4 * r * ∑ u ∈ Iof S, h u) := by linarith
            exact Nat.le_of_mul_le_mul_left this hr1_pos
          have hgt : B + 1 < 4 * (∑ u ∈ Iof S, h u) := by nlinarith
          have hge3 : B + 3 ≤ 4 * (∑ u ∈ Iof S, h u) := by obtain ⟨m, hm⟩ := hCodd; omega
          exact ⟨Iof S, Finset.filter_subset _ _, hindep S, hge3⟩
        · -- Case `r ≥ B ≥ 5`: spanning tree bipartition on `W` gives `2 * α_h ≥ B - 1`.
          have hr_ge_B : B ≤ r := by omega
          have hconnW : ∀ (S : Finset V), S.Nonempty → S ⊂ W →
              ∃ u ∈ C, (u.1.1.1 ∈ S ∧ u.1.1.2 ∉ S) ∨ (u.1.1.2 ∈ S ∧ u.1.1.1 ∉ S) := by
            intro S ⟨s₀, hs₀⟩ hssub
            obtain ⟨t₀, ht₀W, ht₀nS⟩ := Finset.exists_of_ssubset hssub
            obtain ⟨u₁, hu₁C, hu₁⟩ := (hW_iff s₀).mp (hssub.1 hs₀)
            obtain ⟨u₂, hu₂C, hu₂⟩ := (hW_iff t₀).mp ht₀W
            have hreach : (J.induce {u : Ret | u ∈ C}).Reachable ⟨u₁, hu₁C⟩ ⟨u₂, hu₂C⟩ :=
              hCconn ⟨u₁, hu₁C⟩ ⟨u₂, hu₂C⟩
            obtain ⟨walk⟩ := hreach
            have hwalk_cross : ∀ {a b : {u : Ret | u ∈ C}},
                (J.induce {u : Ret | u ∈ C}).Walk a b →
                (a.1.1.1.1 ∈ S ∨ a.1.1.1.2 ∈ S) → (b.1.1.1.1 ∉ S ∨ b.1.1.1.2 ∉ S) →
                ∃ u ∈ C, (u.1.1.1 ∈ S ∧ u.1.1.2 ∉ S) ∨ (u.1.1.2 ∈ S ∧ u.1.1.1 ∉ S) := by
              intro a b p
              induction p with
              | @nil a =>
                intro ha hb
                rcases ha with ha | ha <;> rcases hb with hb | hb
                · exact absurd ha hb
                · exact ⟨a.1, a.2, Or.inl ⟨ha, hb⟩⟩
                · exact ⟨a.1, a.2, Or.inr ⟨ha, hb⟩⟩
                · exact absurd ha hb
              | @cons a m b ham p' ihp =>
                intro ha hb
                by_cases hcross_a : (a.1.1.1.1 ∈ S ∧ a.1.1.1.2 ∉ S) ∨ (a.1.1.1.2 ∈ S ∧ a.1.1.1.1 ∉ S)
                · exact ⟨a.1, a.2, hcross_a⟩
                · have ha_all : a.1.1.1.1 ∈ S ∧ a.1.1.1.2 ∈ S := by
                    rcases ha with ha1 | ha2
                    · refine ⟨ha1, ?_⟩; by_contra h2; exact hcross_a (Or.inl ⟨ha1, h2⟩)
                    · refine ⟨?_, ha2⟩; by_contra h1; exact hcross_a (Or.inr ⟨ha2, h1⟩)
                  obtain ⟨hne, _, _, ht1, ht2⟩ := ham
                  have hm_in : m.1.1.1.1 ∈ S ∨ m.1.1.1.2 ∈ S := by
                    rcases triHasArc_consecutive (fun h => hne (Subtype.ext h)) ht1 ht2 with h1 | h2
                    · left; have h1' : a.1.1.1.2 = m.1.1.1.1 := h1; exact h1' ▸ ha_all.2
                    · right; have h2' : m.1.1.1.2 = a.1.1.1.1 := h2; exact h2' ▸ ha_all.1
                  exact ihp hm_in hb
            exact hwalk_cross walk (by rcases hu₁ with rfl | rfl <;> simp [hs₀])
              (by rcases hu₂ with rfl | rfl <;> simp [ht₀nS])
          obtain ⟨T, col, hTC, hWT, hbip⟩ :=
            connected_arcs_tree_bipartition C Subtype.val hCne W hW_iff hconnW
          let I₀ := T.filter fun u => col u.1.1.1 = false ∧ col u.1.1.2 = true
          let I₁ := T.filter fun u => col u.1.1.1 = true ∧ col u.1.1.2 = false
          have hind : ∀ (b0 b1 : Bool), ∀ u ∈ T.filter (fun u => col u.1.1.1 = b0 ∧ col u.1.1.2 = b1),
              ∀ v ∈ T.filter (fun u => col u.1.1.1 = b0 ∧ col u.1.1.2 = b1),
              b0 ≠ b1 → ¬ J.Adj u v := by
            intro b0 b1 u hu v hv hbne ⟨hne, _, _, ht1, ht2⟩
            have hu' := (Finset.mem_filter.mp hu).2
            have hv' := (Finset.mem_filter.mp hv).2
            rcases triHasArc_consecutive (fun h => hne (Subtype.ext h)) ht1 ht2 with h1 | h2
            · rw [h1] at hu'; exact hbne (hv'.1.symm.trans hu'.2)
            · rw [h2] at hv'; exact hbne (hu'.1.symm.trans hv'.2)
          have hdisj : Disjoint I₀ I₁ := Finset.disjoint_left.mpr fun u h0 h1 => by
            have := (Finset.mem_filter.mp h0).2.1.symm.trans (Finset.mem_filter.mp h1).2.1
            exact Bool.noConfusion this
          have hunion : I₀ ∪ I₁ = T := by
            ext u; simp only [Finset.mem_union, I₀, I₁, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hu
              have hne := hbip u hu
              cases h1 : col u.1.1.1 <;> cases h2 : col u.1.1.2
              · exact absurd (h1.trans h2.symm) hne
              · exact Or.inl ⟨hu, rfl, rfl⟩
              · exact Or.inr ⟨hu, rfl, rfl⟩
              · exact absurd (h1.trans h2.symm) hne
          have hsum_T : ∑ u ∈ I₀, h u + ∑ u ∈ I₁, h u ≥ B - 1 := by
            rw [← Finset.sum_union hdisj, hunion]
            calc ∑ u ∈ T, h u ≥ ∑ _u ∈ T, 1 := Finset.sum_le_sum fun u hu => hpos u (hTC hu)
              _ = T.card := by simp
              _ ≥ B - 1 := by omega
          by_cases hcmp : ∑ u ∈ I₁, h u ≤ ∑ u ∈ I₀, h u
          · exact ⟨I₀, (Finset.filter_subset _ _).trans hTC,
              fun u hu v hv => hind false true u hu v hv (by decide), by omega⟩
          · exact ⟨I₁, (Finset.filter_subset _ _).trans hTC,
              fun u hu v hv => hind true false u hu v hv (by decide), by omega⟩
  -- Decompose `Upos := U.filter (0 < h)` into connected components of `J[Upos]`.
  let Upos : Finset Ret := U.filter fun u => 0 < h u
  have hsum_pos : ∑ u ∈ Upos, h u = ∑ u ∈ U, h u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => by split_ifs with hp; rfl; omega
  let H := J.induce {u : Ret | u ∈ Upos}
  let Cvert (K : H.ConnectedComponent) : Finset Ret :=
    (compVerts H K).image Subtype.val
  have hCvert_sub : ∀ K, Cvert K ⊆ Upos := fun K u hu => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu; exact x.2
  have hCvert_disj : ∀ K₁ K₂, K₁ ≠ K₂ → Disjoint (Cvert K₁) (Cvert K₂) := fun K₁ K₂ hne => by
    rw [Finset.disjoint_left]; intro u h1 h2
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp h2
    have hxeq : x₁ = x₂ := Subtype.ext heq.symm
    subst hxeq
    exact hne ((mem_compVerts.mp hx₁).symm.trans (mem_compVerts.mp hx₂))
  have hCvert_part : (Finset.univ : Finset H.ConnectedComponent).biUnion Cvert = Upos := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Cvert, Finset.mem_image]
    constructor
    · rintro ⟨K, x, _, rfl⟩; exact x.2
    · intro hu; exact ⟨H.connectedComponentMk ⟨u, hu⟩, ⟨u, hu⟩, mem_compVerts.mpr rfl, rfl⟩
  have hCvert_noedge : ∀ K₁ K₂, K₁ ≠ K₂ → ∀ u ∈ Cvert K₁, ∀ v ∈ Cvert K₂, ¬ J.Adj u v := by
    intro K₁ K₂ hne u hu v hv hadj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hreach : H.Reachable x y := SimpleGraph.Adj.reachable hadj
    exact hne ((mem_compVerts.mp hx).symm.trans ((SimpleGraph.ConnectedComponent.sound hreach).trans (mem_compVerts.mp hy)))
  have hsum_comps : ∑ K : H.ConnectedComponent, ∑ u ∈ Cvert K, h u = ∑ u ∈ U, h u := by
    rw [← hsum_pos]
    calc ∑ K : H.ConnectedComponent, ∑ u ∈ Cvert K, h u
        = ∑ u ∈ (Finset.univ : Finset H.ConnectedComponent).biUnion Cvert, h u :=
          (Finset.sum_biUnion (fun K₁ _ K₂ _ hne => hCvert_disj K₁ K₂ hne)).symm
      _ = ∑ u ∈ Upos, h u := by rw [hCvert_part]
  have hex_odd_comp : ∃ K₀ : H.ConnectedComponent, Odd (∑ u ∈ Cvert K₀, h u) := by
    by_contra hall
    push Not at hall
    have hev : Even (∑ K : H.ConnectedComponent, ∑ u ∈ Cvert K, h u) := by
      have hgen : ∀ (s : Finset H.ConnectedComponent), Even (∑ K ∈ s, ∑ u ∈ Cvert K, h u) := fun s => by
        induction s using Finset.induction_on with
        | empty => exact ⟨0, rfl⟩
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (Nat.not_odd_iff_even.mp (hall a)).add ih
      exact hgen Finset.univ
    rw [hsum_comps] at hev
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  obtain ⟨K₀, hK₀_odd⟩ := hex_odd_comp
  have hpick : ∀ K : H.ConnectedComponent,
      ∃ I ⊆ Cvert K, (∀ u ∈ I, ∀ v ∈ I, ¬ J.Adj u v) ∧
        (if K = K₀ then ∑ u ∈ Cvert K, h u + 3 else ∑ u ∈ Cvert K, h u) ≤ 4 * ∑ u ∈ I, h u := by
    intro K
    by_cases hK : K = K₀
    · subst hK
      have hKconn : (J.induce {u : Ret | u ∈ Cvert K}).Preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        have hreach : H.Reachable x y :=
          SimpleGraph.ConnectedComponent.exact ((mem_compVerts.mp hx).trans (mem_compVerts.mp hy).symm)
        obtain ⟨w⟩ := hreach
        have hlift : ∀ {a b : {u : Ret | u ∈ Upos}} (p : H.Walk a b)
            (ha : H.connectedComponentMk a = K) (hb : H.connectedComponentMk b = K),
            (J.induce {u : Ret | u ∈ Cvert K}).Walk
              ⟨a.1, Finset.mem_image.mpr ⟨a, mem_compVerts.mpr ha, rfl⟩⟩
              ⟨b.1, Finset.mem_image.mpr ⟨b, mem_compVerts.mpr hb, rfl⟩⟩ := by
          intro a b p; induction p with
          | nil => intro _ _; exact SimpleGraph.Walk.nil
          | @cons a m b ham p' ihp =>
            intro haK hbK
            have hmK : H.connectedComponentMk m = K :=
              (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ham)).symm.trans haK
            exact SimpleGraph.Walk.cons (show (J.induce {u : Ret | u ∈ Cvert K}).Adj
              ⟨a.1, Finset.mem_image.mpr ⟨a, mem_compVerts.mpr haK, rfl⟩⟩
              ⟨m.1, Finset.mem_image.mpr ⟨m, mem_compVerts.mpr hmK, rfl⟩⟩ from ham) (ihp hmK hbK)
        exact ⟨hlift w (mem_compVerts.mp hx) (mem_compVerts.mp hy)⟩
      obtain ⟨I, hIsub, hIind, hIwt⟩ := hcomp_odd (Cvert K)
        (fun u hu => (Finset.mem_filter.mp (hCvert_sub K hu)).2) hK₀_odd hKconn
      exact ⟨I, hIsub, hIind, by simpa using hIwt⟩
    · obtain ⟨I, hIsub, hIind, hIwt⟩ := indep_weight_ge_quarter c priv (Cvert K) h
      exact ⟨I, hIsub, hIind, by simpa [hK] using hIwt⟩
  let Ifn (K : H.ConnectedComponent) := (hpick K).choose
  let Iall : Finset Ret := Finset.univ.biUnion Ifn
  have hIall_sub : Iall ⊆ U := fun u hu => by
    obtain ⟨K, _, hKu⟩ := Finset.mem_biUnion.mp hu
    exact (Finset.mem_filter.mp (hCvert_sub K ((hpick K).choose_spec.1 hKu))).1
  have hIall_ind : ∀ u ∈ Iall, ∀ v ∈ Iall, ¬ J.Adj u v := by
    intro u hu v hv
    obtain ⟨K₁, _, hK₁⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨K₂, _, hK₂⟩ := Finset.mem_biUnion.mp hv
    by_cases hK : K₁ = K₂
    · subst hK; exact (hpick K₁).choose_spec.2.1 u hK₁ v hK₂
    · exact hCvert_noedge K₁ K₂ hK u ((hpick K₁).choose_spec.1 hK₁) v ((hpick K₂).choose_spec.1 hK₂)
  have hIall_disj : ((Finset.univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent).PairwiseDisjoint Ifn :=
    fun K₁ _ K₂ _ hne => (hCvert_disj K₁ K₂ hne).mono (hpick K₁).choose_spec.1 (hpick K₂).choose_spec.1
  refine ⟨Iall, hIall_sub, hIall_ind, ?_⟩
  calc ∑ u ∈ U, h u + 3
      = ∑ K : H.ConnectedComponent, (if K = K₀ then ∑ u ∈ Cvert K, h u + 3 else ∑ u ∈ Cvert K, h u) := by
          have : ∑ K : H.ConnectedComponent, (if K = K₀ then ∑ u ∈ Cvert K, h u + 3 else ∑ u ∈ Cvert K, h u) =
              ∑ K : H.ConnectedComponent, (∑ u ∈ Cvert K, h u + if K = K₀ then 3 else 0) :=
            Finset.sum_congr rfl fun K _ => by split_ifs <;> simp
          rw [this, Finset.sum_add_distrib, hsum_comps]; simp
    _ ≤ ∑ K : H.ConnectedComponent, 4 * ∑ u ∈ Ifn K, h u :=
          Finset.sum_le_sum fun K _ => (hpick K).choose_spec.2.2
    _ = 4 * ∑ u ∈ Iall, h u := by
          rw [← Finset.mul_sum, ← Finset.sum_biUnion hIall_disj]

/-- Helper: given `S, T` and an independent set `IK K` inside each component `K` of `J - (S ∪ T)`,
every edge `s(u1, u2)` of `J` is either incident to `S`, internal to `T`, hits `UK K \ IK K`, or is
a cut edge between `IK K` and `T`. -/
private lemma edge_hit_of_indep_explicit {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) (S T : Finset W)
    (G₀ : SimpleGraph {v : W // v ∉ S ∪ T})
    (hG₀ : G₀ = deleteVerts J (S ∪ T))
    (UK : G₀.ConnectedComponent → Finset W)
    (hUK_mem : ∀ x : {v : W // v ∉ S ∪ T}, x.1 ∈ UK (G₀.connectedComponentMk x))
    (IK : G₀.ConnectedComponent → Finset W)
    (hIK_ind : ∀ K, ∀ u ∈ IK K, ∀ v ∈ IK K, ¬ J.Adj u v)
    (u1 u2 : W) (hadj : J.Adj u1 u2) :
    u1 ∈ S ∨ u2 ∈ S ∨
    (u1 ∈ T ∧ u2 ∈ T) ∨
    (∃ K, u1 ∈ UK K ∧ u1 ∉ IK K) ∨
    (∃ K, u2 ∈ UK K ∧ u2 ∉ IK K) ∨
    (∃ K u, s(u1, u2) ∈ betweenEdges J (UK K) T ∧ u ∈ IK K ∧ u ∈ s(u1, u2)) := by
  have heJ : s(u1, u2) ∈ J.edgeFinset := mem_edgeFinset_adj.mpr hadj
  by_cases h1S : u1 ∈ S
  · exact Or.inl h1S
  · by_cases h2S : u2 ∈ S
    · exact Or.inr (Or.inl h2S)
    · by_cases h1T : u1 ∈ T
      · by_cases h2T : u2 ∈ T
        · exact Or.inr (Or.inr (Or.inl ⟨h1T, h2T⟩))
        · have h2n : u2 ∉ S ∪ T := fun hm => (Finset.mem_union.mp hm).elim h2S h2T
          let K := G₀.connectedComponentMk ⟨u2, h2n⟩
          have hu2K : u2 ∈ UK K := hUK_mem ⟨u2, h2n⟩
          by_cases hu2I : u2 ∈ IK K
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨K, u2,
              mem_betweenEdges.mpr ⟨heJ, u2, hu2K, u1, h1T, Sym2.eq_swap⟩, hu2I, Sym2.mem_mk_right u1 u2⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨K, hu2K, hu2I⟩))))
      · by_cases h2T : u2 ∈ T
        · have h1n : u1 ∉ S ∪ T := fun hm => (Finset.mem_union.mp hm).elim h1S h1T
          let K := G₀.connectedComponentMk ⟨u1, h1n⟩
          have hu1K : u1 ∈ UK K := hUK_mem ⟨u1, h1n⟩
          by_cases hu1I : u1 ∈ IK K
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨K, u1,
              mem_betweenEdges.mpr ⟨heJ, u1, hu1K, u2, h2T, rfl⟩, hu1I, Sym2.mem_mk_left u1 u2⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨K, hu1K, hu1I⟩)))
        · have h1n : u1 ∉ S ∪ T := fun hm => (Finset.mem_union.mp hm).elim h1S h1T
          have h2n : u2 ∉ S ∪ T := fun hm => (Finset.mem_union.mp hm).elim h2S h2T
          let K := G₀.connectedComponentMk ⟨u1, h1n⟩
          have hu1K : u1 ∈ UK K := hUK_mem ⟨u1, h1n⟩
          have hadj0 : G₀.Adj ⟨u1, h1n⟩ ⟨u2, h2n⟩ := hG₀ ▸ hadj
          have heqK : G₀.connectedComponentMk ⟨u2, h2n⟩ = K :=
            (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj0)).symm
          have hu2K : u2 ∈ UK K := heqK ▸ hUK_mem ⟨u2, h2n⟩
          by_cases hu1I : u1 ∈ IK K
          · have hu2nI : u2 ∉ IK K := fun h2I => hIK_ind K u1 hu1I u2 h2I hadj
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨K, hu2K, hu2nI⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨K, hu1K, hu1I⟩)))

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (g : β → ℕ) :
    ∑ a ∈ s.biUnion t, g a ≤ ∑ y ∈ s, ∑ a ∈ t y, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s' hy ihs =>
    rw [Finset.biUnion_insert, Finset.sum_insert hy]
    have hu := Finset.sum_union_inter (s₁ := t y) (s₂ := s'.biUnion t) (f := g)
    omega

/-- Given a barrier `(S, T)` of `J = makePrivRetGraph c priv` and independent sets `IK K ⊆ UK K`,
construct an explicit integral directed-triangle cover `x : Arc D → ℕ` whose cost is bounded by
`b(S) + lam(E[T]) + ∑_K (b(UK K \ IK K) + lam(cut(IK K, T)))`. -/
private lemma privArc_build_cover {D : Digraph V} (c : Arc D → ℕ)
    (priv : DirTri D → Arc D)
    (hpriv_mem : ∀ t, triHasArc D t (priv t))
    (hpriv_uniq : ∀ t t', triHasArc D t' (priv t) → t' = t)
    (triOf : Sym2 {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e} →
      Option (DirTri D))
    (htriOf : ∀ (u1 u2 : {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e}),
      u1 ≠ u2 → ∀ (t : DirTri D), (∀ a ∈ triArcs D t, 0 < c a) →
      triHasArc D t u1.1 → triHasArc D t u2.1 → triOf s(u1, u2) = some t)
    (J : SimpleGraph {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e})
    (hJ_eq : J = makePrivRetGraph c priv)
    (b : {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e} → ℕ)
    (hb_eq : ∀ u, b u = c u.1)
    (lam : Sym2 {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e} → ℕ)
    (hlam_eq : ∀ e, lam e = match triOf e with | some t => c (priv t) | none => 0)
    (S T : Finset {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e})
    (G₀ : SimpleGraph {v : {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e} // v ∉ S ∪ T})
    [Fintype G₀.ConnectedComponent]
    (hG₀ : G₀ = deleteVerts J (S ∪ T))
    (UK : G₀.ConnectedComponent → Finset {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e})
    (hUK_mem : ∀ x : {v // v ∉ S ∪ T}, x.1 ∈ UK (G₀.connectedComponentMk x))
    (FK : G₀.ConnectedComponent → Finset (Sym2 {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e}))
    (hFK_eq : ∀ K, FK K = betweenEdges J (UK K) T)
    (IK : G₀.ConnectedComponent → Finset {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e})
    (hIK_ind : ∀ K, ∀ u ∈ IK K, ∀ v ∈ IK K, ¬ J.Adj u v)
    (bound : G₀.ConnectedComponent → ℕ)
    (hbound : ∀ K : G₀.ConnectedComponent,
      4 * ((∑ v ∈ UK K \ IK K, b v) +
        ∑ e ∈ (FK K).filter (fun e => ∃ u ∈ IK K, u ∈ e), lam e) ≤ 3 * bound K) :
    ∃ x : Arc D → ℕ, IsIntCover (c3Matrix D) (fun _ => 1) x ∧
      4 * ∑ a : Arc D, c a * x a ≤
        4 * (∑ v ∈ S, b v) +
        4 * (∑ e ∈ innerEdges J T, lam e) +
        3 * ∑ K : G₀.ConnectedComponent, bound K := by
  let Ret := {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e}
  let X_S : Finset (Arc D) := S.image Subtype.val
  let X_T : Finset (Arc D) := (innerEdges J T).biUnion fun e => match triOf e with | some t => {priv t} | none => ∅
  let X_U : Finset (Arc D) := Finset.univ.biUnion fun K : G₀.ConnectedComponent => (UK K \ IK K).image Subtype.val
  let X_F : Finset (Arc D) := Finset.univ.biUnion fun K : G₀.ConnectedComponent =>
    ((FK K).filter fun e => ∃ u ∈ IK K, u ∈ e).biUnion
      fun e => match triOf e with | some t => {priv t} | none => ∅
  let X_zero : Finset (Arc D) := Finset.univ.filter fun a => c a = 0
  let X : Finset (Arc D) := X_S ∪ X_T ∪ X_U ∪ X_F ∪ X_zero
  let x : Arc D → ℕ := fun a => if a ∈ X then 1 else 0
  have hx_cov : IsIntCover (c3Matrix D) (fun _ => 1) x := by
    intro t
    by_cases htpos : ∀ a ∈ triArcs D t, 0 < c a
    · have hcard2 : ((triArcs D t).erase (priv t)).card = 2 := by
        rw [Finset.card_erase_of_mem (mem_triArcs.mpr (hpriv_mem t)), triArcs_card t]
      obtain ⟨a1, a2, hne, heq_set⟩ := Finset.card_eq_two.mp hcard2
      have hmem1 : a1 ∈ (triArcs D t).erase (priv t) := heq_set ▸ by simp
      have hmem2 : a2 ∈ (triArcs D t).erase (priv t) := heq_set ▸ by simp
      let u1 : Ret := ⟨a1, htpos a1 (Finset.mem_of_mem_erase hmem1), fun t' _ heq => by
        have ht'eq := hpriv_uniq t' t (heq ▸ mem_triArcs.mp (Finset.mem_of_mem_erase hmem1))
        exact (Finset.mem_erase.mp hmem1).1 (by rw [← heq, ht'eq])⟩
      let u2 : Ret := ⟨a2, htpos a2 (Finset.mem_of_mem_erase hmem2), fun t' _ heq => by
        have ht'eq := hpriv_uniq t' t (heq ▸ mem_triArcs.mp (Finset.mem_of_mem_erase hmem2))
        exact (Finset.mem_erase.mp hmem2).1 (by rw [← heq, ht'eq])⟩
      have hta1 : triHasArc D t u1.1 := mem_triArcs.mp (Finset.mem_of_mem_erase hmem1)
      have hta2 : triHasArc D t u2.1 := mem_triArcs.mp (Finset.mem_of_mem_erase hmem2)
      have hadj12 : J.Adj u1 u2 := hJ_eq.symm ▸ ⟨fun h => hne (congrArg Subtype.val h), t, htpos, hta1, hta2⟩
      have htri_eq : triOf s(u1, u2) = some t := htriOf u1 u2 (fun h => hne (congrArg Subtype.val h)) t htpos hta1 hta2
      have hhit : a1 ∈ X ∨ a2 ∈ X ∨ priv t ∈ X := by
        rcases edge_hit_of_indep_explicit J S T G₀ hG₀ UK hUK_mem IK hIK_ind u1 u2 hadj12 with
          h1 | h2 | ⟨h1T, h2T⟩ | ⟨K, huK, hunI⟩ | ⟨K, huK, hunI⟩ | ⟨K, u, heF, huI, hue⟩
        · left
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u1, h1, rfl⟩))))
        · right; left
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u2, h2, rfl⟩))))
        · right; right
          have hmemT : s(u1, u2) ∈ innerEdges J T := mem_innerEdges.mpr
            ⟨mem_edgeFinset_adj.mpr hadj12, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
          have h1 : priv t ∈ X_T := Finset.mem_biUnion.mpr
            ⟨s(u1, u2), hmemT, by rw [htri_eq]; exact Finset.mem_singleton_self _⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ h1)))
        · left
          have h1 : a1 ∈ X_U := Finset.mem_biUnion.mpr
            ⟨K, Finset.mem_univ _, Finset.mem_image.mpr ⟨u1, Finset.mem_sdiff.mpr ⟨huK, hunI⟩, rfl⟩⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
        · right; left
          have h1 : a2 ∈ X_U := Finset.mem_biUnion.mpr
            ⟨K, Finset.mem_univ _, Finset.mem_image.mpr ⟨u2, Finset.mem_sdiff.mpr ⟨huK, hunI⟩, rfl⟩⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
        · right; right
          have hfilt : s(u1, u2) ∈ (FK K).filter (fun e => ∃ w ∈ IK K, w ∈ e) :=
            Finset.mem_filter.mpr ⟨(hFK_eq K).symm ▸ heF, u, huI, hue⟩
          have h1 : priv t ∈ X_F := Finset.mem_biUnion.mpr
            ⟨K, Finset.mem_univ _, Finset.mem_biUnion.mpr
              ⟨s(u1, u2), hfilt, by rw [htri_eq]; exact Finset.mem_singleton_self _⟩⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
      have hshow : ∀ a : Arc D, triHasArc D t a → a ∈ X → (1 : ℤ) ≤ ∑ e : Arc D, c3Matrix D t e * (x e : ℤ) :=
        fun a hta haX => by
          calc (1 : ℤ) = c3Matrix D t a * (x a : ℤ) := by simp [c3Matrix, hta, x, haX]
            _ ≤ ∑ e : Arc D, c3Matrix D t e * (x e : ℤ) := Finset.single_le_sum
                (f := fun e : Arc D => c3Matrix D t e * (x e : ℤ))
                (fun e _ => by rcases c3Matrix_zero_one D t e with h | h <;> [simp [h]; (rw [h]; exact mul_nonneg (by norm_num) (Nat.cast_nonneg _))])
                (Finset.mem_univ a)
      rcases hhit with h1 | h2 | h3
      · exact hshow a1 hta1 h1
      · exact hshow a2 hta2 h2
      · exact hshow (priv t) (hpriv_mem t) h3
    · push Not at htpos
      obtain ⟨a, hat, ha0⟩ := htpos
      have haX : a ∈ X := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      calc (1 : ℤ) = c3Matrix D t a * (x a : ℤ) := by simp [c3Matrix, mem_triArcs.mp hat, x, haX]
        _ ≤ ∑ e : Arc D, c3Matrix D t e * (x e : ℤ) := Finset.single_le_sum
            (f := fun e : Arc D => c3Matrix D t e * (x e : ℤ))
            (fun e _ => by rcases c3Matrix_zero_one D t e with h | h <;> [simp [h]; (rw [h]; exact mul_nonneg (by norm_num) (Nat.cast_nonneg _))])
            (Finset.mem_univ a)
  have hcost_le : ∑ a : Arc D, c a * x a ≤
      (∑ v ∈ S, b v) + (∑ e ∈ innerEdges J T, lam e) +
      ∑ K : G₀.ConnectedComponent,
        ((∑ v ∈ UK K \ IK K, b v) +
          ∑ e ∈ (FK K).filter (fun e => ∃ u ∈ IK K, u ∈ e), lam e) := by
    have hsum_X : ∑ a : Arc D, c a * x a = ∑ a ∈ X, c a := by
      calc ∑ a : Arc D, c a * x a = ∑ a : Arc D, if a ∈ X then c a else 0 :=
            Finset.sum_congr rfl fun a _ => by dsimp only [x]; split_ifs <;> simp
        _ = ∑ a ∈ X, c a := by rw [← Finset.sum_filter]; simp
    have hu_le_nat : ∀ (s₁ s₂ : Finset (Arc D)), ∑ a ∈ s₁ ∪ s₂, c a ≤ ∑ a ∈ s₁, c a + ∑ a ∈ s₂, c a := by
      intro s₁ s₂; have hu := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := c); omega
    have hc_bi : ∀ (E : Finset (Sym2 Ret)),
        ∑ a ∈ E.biUnion (fun e => match triOf e with | some t => {priv t} | none => ∅), c a ≤
        ∑ e ∈ E, lam e := fun E => by
      refine (sum_biUnion_le_nat _ _ _).trans (Finset.sum_le_sum fun e _ => ?_)
      rw [hlam_eq e]; cases triOf e <;> simp
    rw [hsum_X]
    have hzero : ∑ a ∈ X_zero, c a = 0 := Finset.sum_eq_zero fun a ha => (Finset.mem_filter.mp ha).2
    have hXS : ∑ a ∈ X_S, c a ≤ ∑ v ∈ S, b v :=
      (Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans
        (le_of_eq (Finset.sum_congr rfl fun v _ => (hb_eq v).symm))
    have hXT : ∑ a ∈ X_T, c a ≤ ∑ e ∈ innerEdges J T, lam e := hc_bi _
    have hXU : ∑ a ∈ X_U, c a ≤ ∑ K : G₀.ConnectedComponent, ∑ v ∈ UK K \ IK K, b v :=
      (sum_biUnion_le_nat _ _ _).trans (Finset.sum_le_sum fun K _ =>
        (Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans
          (le_of_eq (Finset.sum_congr rfl fun v _ => (hb_eq v).symm)))
    have hXF : ∑ a ∈ X_F, c a ≤ ∑ K : G₀.ConnectedComponent,
        ∑ e ∈ (FK K).filter (fun e => ∃ u ∈ IK K, u ∈ e), lam e :=
      (sum_biUnion_le_nat _ _ _).trans (Finset.sum_le_sum fun K _ => hc_bi _)
    have hu1 := hu_le_nat (X_S ∪ X_T ∪ X_U ∪ X_F) X_zero
    have hu2 := hu_le_nat (X_S ∪ X_T ∪ X_U) X_F
    have hu3 := hu_le_nat (X_S ∪ X_T) X_U
    have hu4 := hu_le_nat X_S X_T
    rw [Finset.sum_add_distrib]
    change ∑ a ∈ X_S ∪ X_T ∪ X_U ∪ X_F ∪ X_zero, c a ≤ _
    omega
  have hKsum : 4 * ∑ K : G₀.ConnectedComponent,
      ((∑ v ∈ UK K \ IK K, b v) +
        ∑ e ∈ (FK K).filter (fun e => ∃ u ∈ IK K, u ∈ e), lam e) ≤
      3 * ∑ K : G₀.ConnectedComponent, bound K := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun K _ => hbound K
  refine ⟨x, hx_cov, ?_⟩
  omega

/-- Local component rounding lemma for Paper 1 §6.1: given `U ⊆ V(makePrivRetGraph c priv)`
nonempty and a cut edge set `F` leaving `U`, there is an independent set `I ⊆ U` such that
`4 * (b(U \ I) + lam(cut(I, F))) ≤ 3 * (b(U) + lam(F) - [Odd])`. -/
private lemma privArc_pick_IK {D : Digraph V} (c : Arc D → ℕ)
    (priv : DirTri D → Arc D)
    (hpriv_mem : ∀ t, triHasArc D t (priv t))
    (hpriv_uniq : ∀ t t', triHasArc D t' (priv t) → t' = t)
    (U : Finset {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e})
    (hU_ne : U.Nonempty)
    (F : Finset (Sym2 {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e}))
    (hF_cut : ∀ e ∈ F, ∃ a ∈ U, ∃ w, w ∉ U ∧ s(a, w) = e)
    (lam : Sym2 {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e} → ℕ) :
    let J := makePrivRetGraph c priv
    let b : {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e} → ℕ := fun u => c u.1
    ∃ I ⊆ U, (∀ u ∈ I, ∀ v ∈ I, ¬ J.Adj u v) ∧
      let BK := ∑ v ∈ U, b v
      let LK := ∑ e ∈ F, lam e
      4 * ((∑ v ∈ U \ I, b v) + ∑ e ∈ F.filter (fun e => ∃ u ∈ I, u ∈ e), lam e) ≤
        3 * (if Odd (BK + LK) then BK + LK - 1 else BK + LK) := by
  let Ret := {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e}
  let J := makePrivRetGraph c priv
  let b : Ret → ℕ := fun u => c u.1
  have hb_pos : ∀ u : Ret, 0 < b u := fun u => u.2.1
  let BK := ∑ v ∈ U, b v
  let LK := ∑ e ∈ F, lam e
  let h (v : Ret) : ℕ := b v - ∑ e ∈ F.filter (fun e => v ∈ e), lam e
  have hcost_eq : ∀ I ⊆ U,
      ∃ I' ⊆ I,
        (∑ v ∈ U \ I', b v) + ∑ e ∈ F.filter (fun e => ∃ u ∈ I', u ∈ e), lam e ≤
        BK - ∑ v ∈ I, h v := by
    intro I hI
    let I' := I.filter fun v => ∑ e ∈ F.filter (fun e => v ∈ e), lam e ≤ b v
    have hI'sub : I' ⊆ I := Finset.filter_subset _ _
    have hI'U : I' ⊆ U := hI'sub.trans hI
    refine ⟨I', hI'sub, ?_⟩
    have h1 : ∑ v ∈ U \ I', b v + ∑ v ∈ I', b v = BK := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hI'U]
    have h2 : ∑ e ∈ F.filter (fun e => ∃ u ∈ I', u ∈ e), lam e ≤
        ∑ v ∈ I', ∑ e ∈ F.filter (fun e => v ∈ e), lam e := by
      have hsub : F.filter (fun e => ∃ u ∈ I', u ∈ e) ⊆
          I'.biUnion fun v => F.filter (fun e => v ∈ e) := fun e he => by
        obtain ⟨heF, u, huI, hue⟩ := Finset.mem_filter.mp he
        exact Finset.mem_biUnion.mpr ⟨u, huI, Finset.mem_filter.mpr ⟨heF, hue⟩⟩
      exact (Finset.sum_le_sum_of_subset hsub).trans (sum_biUnion_le_nat _ _ _)
    have h3 : ∑ v ∈ I', h v + ∑ v ∈ I', ∑ e ∈ F.filter (fun e => v ∈ e), lam e = ∑ v ∈ I', b v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (Finset.mem_filter.mp hv).2
    have h4 : ∑ v ∈ I', h v = ∑ v ∈ I, h v := by
      refine Finset.sum_subset hI'sub fun v hvI hvn => ?_
      have hlt : b v < ∑ e ∈ F.filter (fun e => v ∈ e), lam e := by
        by_contra hle; push Not at hle; exact hvn (Finset.mem_filter.mpr ⟨hvI, hle⟩)
      dsimp only [h]; omega
    omega
  have hsum_deg : ∑ v ∈ U, ∑ e ∈ F.filter (fun e => v ∈ e), lam e = LK := by
    calc ∑ v ∈ U, ∑ e ∈ F.filter (fun e => v ∈ e), lam e
        = ∑ v ∈ U, ∑ e ∈ F, if v ∈ e then lam e else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
      _ = ∑ e ∈ F, ∑ v ∈ U, if v ∈ e then lam e else 0 := Finset.sum_comm
      _ = ∑ e ∈ F, lam e := Finset.sum_congr rfl fun e he => by
          obtain ⟨a, haU, w, hwN, rfl⟩ := hF_cut e he
          rw [Finset.sum_eq_single a (fun v hv hne => by
            have : v ≠ w := fun h => hwN (h ▸ hv)
            simp [Sym2.mem_iff, hne, this]) (fun h => absurd haU h)]
          simp
  have hsum_h : BK - LK ≤ ∑ v ∈ U, h v := by
    have hge : BK ≤ ∑ v ∈ U, h v + ∑ v ∈ U, ∑ e ∈ F.filter (fun e => v ∈ e), lam e := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by dsimp only [h]; omega
    omega
  by_cases hodd : Odd (BK + LK)
  · by_cases hL0 : LK = 0
    · have hBodd : Odd BK := by rwa [hL0, add_zero] at hodd
      have hsum_eq : ∑ v ∈ U, h v = BK := by
        refine Finset.sum_congr rfl fun v _ => by
          dsimp only [h]
          have : ∑ e ∈ F.filter (fun e => v ∈ e), lam e = 0 :=
            Finset.sum_eq_zero fun e he => by
              have := Finset.single_le_sum (f := lam) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mp he).1
              omega
          omega
      obtain ⟨I, hIsub, hIind, hIwt⟩ := indep_weight_ge_odd c priv hpriv_mem hpriv_uniq U h (hsum_eq ▸ hBodd)
      obtain ⟨I', hI'sub, hc⟩ := hcost_eq I hIsub
      refine ⟨I', hI'sub.trans hIsub, fun u hu v hv => hIind u (hI'sub hu) v (hI'sub hv), ?_⟩
      dsimp only; rw [ite_eq_left hodd]
      let wI := ∑ v ∈ I, h v
      have hIwt' : BK + 3 ≤ 4 * wI := by
        calc BK + 3 = ∑ u ∈ U, h u + 3 := by rw [hsum_eq]
          _ ≤ 4 * ∑ u ∈ I, h u := hIwt
          _ = 4 * wI := rfl
      have hc' : (∑ v ∈ U \ I', b v) + ∑ e ∈ F.filter (fun e => ∃ u ∈ I', u ∈ e), lam e ≤ BK - wI := hc
      change 4 * ((∑ v ∈ U \ I', b v) + ∑ e ∈ F.filter (fun e => ∃ u ∈ I', u ∈ e), lam e) ≤ 3 * (BK + LK - 1)
      omega
    · by_cases hL1 : LK = 1
      · have hsum_exact : ∑ v ∈ U, h v = BK - 1 := by
          have hle_b : ∀ v ∈ U, ∑ e ∈ F.filter (fun e => v ∈ e), lam e ≤ b v := fun v hv => by
            have h1 := Finset.single_le_sum (f := fun v' => ∑ e ∈ F.filter (fun e => v' ∈ e), lam e)
              (fun _ _ => Nat.zero_le _) hv
            have h2 := hb_pos v; omega
          have hadd := Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (hle_b v hv)
          rw [Finset.sum_add_distrib] at hadd
          have hadd' : (∑ v ∈ U, h v) + 1 = BK := by
            calc (∑ v ∈ U, h v) + 1
                = (∑ v ∈ U, h v) + ∑ v ∈ U, ∑ e ∈ F.filter (fun e => v ∈ e), lam e := by rw [hsum_deg, hL1]
              _ = BK := hadd
          omega
        have hBpos : 2 ≤ BK := by
          obtain ⟨x, hxU⟩ := hU_ne
          have h1 : 0 < b x := hb_pos x
          have h2 : b x ≤ BK := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hxU
          obtain ⟨m, hm⟩ := hodd; omega
        have hodd_h : Odd (∑ v ∈ U, h v) := by
          rw [hsum_exact]; obtain ⟨m, hm⟩ := hodd; exact ⟨m - 1, by omega⟩
        obtain ⟨I, hIsub, hIind, hIwt⟩ := indep_weight_ge_odd c priv hpriv_mem hpriv_uniq U h hodd_h
        obtain ⟨I', hI'sub, hc⟩ := hcost_eq I hIsub
        refine ⟨I', hI'sub.trans hIsub, fun u hu v hv => hIind u (hI'sub hu) v (hI'sub hv), ?_⟩
        dsimp only; rw [ite_eq_left hodd]
        let wI := ∑ v ∈ I, h v
        have hIwt' : (BK - 1) + 3 ≤ 4 * wI := by
          calc (BK - 1) + 3 = ∑ u ∈ U, h u + 3 := by rw [hsum_exact]
            _ ≤ 4 * ∑ u ∈ I, h u := hIwt
            _ = 4 * wI := rfl
        have hc' : (∑ v ∈ U \ I', b v) + ∑ e ∈ F.filter (fun e => ∃ u ∈ I', u ∈ e), lam e ≤ BK - wI := hc
        change 4 * ((∑ v ∈ U \ I', b v) + ∑ e ∈ F.filter (fun e => ∃ u ∈ I', u ∈ e), lam e) ≤ 3 * (BK + LK - 1)
        omega
      · have hL2 : 2 ≤ LK := by omega
        obtain ⟨I, hIsub, hIind, hIwt⟩ := indep_weight_ge_quarter c priv U h
        obtain ⟨I', hI'sub, hc⟩ := hcost_eq I hIsub
        refine ⟨I', hI'sub.trans hIsub, fun u hu v hv => hIind u (hI'sub hu) v (hI'sub hv), ?_⟩
        dsimp only; rw [ite_eq_left hodd]
        let wI := ∑ v ∈ I, h v
        have hIwt' : BK - LK ≤ 4 * wI := hsum_h.trans (hIwt.trans (le_of_eq rfl))
        have hc' : (∑ v ∈ U \ I', b v) + ∑ e ∈ F.filter (fun e => ∃ u ∈ I', u ∈ e), lam e ≤ BK - wI := hc
        change 4 * ((∑ v ∈ U \ I', b v) + ∑ e ∈ F.filter (fun e => ∃ u ∈ I', u ∈ e), lam e) ≤ 3 * (BK + LK - 1)
        omega
  · obtain ⟨I, hIsub, hIind, hIwt⟩ := indep_weight_ge_quarter c priv U h
    obtain ⟨I', hI'sub, hc⟩ := hcost_eq I hIsub
    refine ⟨I', hI'sub.trans hIsub, fun u hu v hv => hIind u (hI'sub hu) v (hI'sub hv), ?_⟩
    dsimp only; rw [ite_eq_right hodd]
    let wI := ∑ v ∈ I, h v
    have hIwt' : BK - LK ≤ 4 * wI := hsum_h.trans (hIwt.trans (le_of_eq rfl))
    have hc' : (∑ v ∈ U \ I', b v) + ∑ e ∈ F.filter (fun e => ∃ u ∈ I', u ∈ e), lam e ≤ BK - wI := hc
    change 4 * ((∑ v ∈ U \ I', b v) + ∑ e ∈ F.filter (fun e => ∃ u ∈ I', u ∈ e), lam e) ≤ 3 * (BK + LK)
    omega

/-- **Paper 1 Theorem §6.1 (General Digons-Allowed Weighted Private-Arc `C₃`-Tuza):**
For every finite loopless digraph `D` (digons allowed!) in which every directed triangle contains
a private arc, and every nonnegative integer arc-capacity function `c : Arc D → ℕ`:
`2 * tauC3W D c ≤ 3 * nuC3W D c`. -/
theorem tuza_three_halves_privateArc_weighted (D : Digraph V)
    (hpriv : HasPrivateArc D) (c : Arc D → ℕ) :
    2 * tauC3W D c ≤ 3 * nuC3W D c := by
  let priv : DirTri D → Arc D := fun t => (hpriv t).choose
  have hpriv_mem : ∀ t, triHasArc D t (priv t) := fun t => (hpriv t).choose_spec.1
  have hpriv_uniq : ∀ t t', triHasArc D t' (priv t) → t' = t := fun t t' h => (hpriv t).choose_spec.2 t' h
  let Ret := {e : Arc D // 0 < c e ∧ ∀ t : DirTri D, (∀ a ∈ triArcs D t, 0 < c a) → priv t ≠ e}
  let J : SimpleGraph Ret := makePrivRetGraph c priv
  let b : Ret → ℕ := fun u => c u.1
  have hb_pos : ∀ u : Ret, 0 < b u := fun u => u.2.1
  let isPosTri (t : DirTri D) : Prop := ∀ a ∈ triArcs D t, 0 < c a
  -- Bijection between positive-cost directed triangles and edges of `J`.
  have htri_of_edge : ∀ e ∈ J.edgeFinset, ∃! t : DirTri D,
      isPosTri t ∧ ∀ u : Ret, u ∈ e → triHasArc D t u.1 := by
    intro e he
    induction e using Sym2.ind with | h u v =>
    obtain ⟨hne, t, htpos, htu, htv⟩ := mem_edgeFinset_adj.mp he
    refine ⟨t, ⟨htpos, fun w hw => by
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩, fun t' ⟨_, ht'⟩ => ?_⟩
    exact dirTri_unique_of_two_arcs_general (fun h => hne (Subtype.ext h))
      (ht' u (Sym2.mem_mk_left _ _)) (ht' v (Sym2.mem_mk_right _ _)) htu htv
  let triOf (e : Sym2 Ret) : Option (DirTri D) :=
    if he : e ∈ J.edgeFinset then some (htri_of_edge e he).choose else none
  let lam : Sym2 Ret → ℕ := fun e =>
    match triOf e with
    | some t => c (priv t)
    | none => 0
  have hlam_pos : ∀ e ∈ J.edgeFinset, 0 < lam e := fun e he => by
    dsimp only [lam, triOf]; rw [dite_eq_left he]
    exact (htri_of_edge e he).choose_spec.1.1 _ (mem_triArcs.mpr (hpriv_mem _))
  -- Any integer packing `y` on `D` induces a `(b, lam)`-matching on `J` of the same value!
  have hnu_ge : ∀ f : Sym2 Ret → ℕ, IsBMatching J b lam f →
      ∑ e ∈ J.edgeFinset, f e ≤ nuC3W D c := by
    intro f hf
    let y' : DirTri D → ℕ := fun t => ∑ e ∈ J.edgeFinset, if triOf e = some t then f e else 0
    have htri_edge_uniq : ∀ t : DirTri D, isPosTri t →
        ∃! e : Sym2 Ret, e ∈ J.edgeFinset ∧ triOf e = some t := by
      intro t ht
      have hcard2 : ((triArcs D t).erase (priv t)).card = 2 := by
        rw [Finset.card_erase_of_mem (mem_triArcs.mpr (hpriv_mem t)), triArcs_card t]
      obtain ⟨a1, a2, hne, heq_set⟩ := Finset.card_eq_two.mp hcard2
      have hmem1 : a1 ∈ (triArcs D t).erase (priv t) := heq_set ▸ by simp
      have hmem2 : a2 ∈ (triArcs D t).erase (priv t) := heq_set ▸ by simp
      let u1 : Ret := ⟨a1, ht a1 (Finset.mem_of_mem_erase hmem1), fun t' _ heq => by
        have ht'eq := hpriv_uniq t' t (by rw [heq]; exact mem_triArcs.mp (Finset.mem_of_mem_erase hmem1))
        exact (Finset.mem_erase.mp hmem1).1 (by rw [← heq, ht'eq])⟩
      let u2 : Ret := ⟨a2, ht a2 (Finset.mem_of_mem_erase hmem2), fun t' _ heq => by
        have ht'eq := hpriv_uniq t' t (by rw [heq]; exact mem_triArcs.mp (Finset.mem_of_mem_erase hmem2))
        exact (Finset.mem_erase.mp hmem2).1 (by rw [← heq, ht'eq])⟩
      have heJ : s(u1, u2) ∈ J.edgeFinset := mem_edgeFinset_adj.mpr
        ⟨fun h => hne (congrArg Subtype.val h), t, ht,
         mem_triArcs.mp (Finset.mem_of_mem_erase hmem1), mem_triArcs.mp (Finset.mem_of_mem_erase hmem2)⟩
      have htri_eq : triOf s(u1, u2) = some t := by
        dsimp only [triOf]; rw [dite_eq_left heJ]; congr 1
        exact ((htri_of_edge s(u1, u2) heJ).choose_spec.2 t
          ⟨ht, fun w hw => by
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact mem_triArcs.mp (Finset.mem_of_mem_erase hmem1)
            · exact mem_triArcs.mp (Finset.mem_of_mem_erase hmem2)⟩).symm
      refine ⟨s(u1, u2), ⟨heJ, htri_eq⟩, fun e' ⟨he'J, he't⟩ => ?_⟩
      induction e' using Sym2.ind with | h w1 w2 =>
      have hw12 := (htri_of_edge s(w1, w2) he'J).choose_spec.1.2
      have ht_ch : (htri_of_edge s(w1, w2) he'J).choose = t := by
        dsimp only [triOf] at he't; rw [dite_eq_left he'J] at he't; exact Option.some.inj he't
      rw [ht_ch] at hw12
      have hw1m : w1.1 ∈ (triArcs D t).erase (priv t) :=
        Finset.mem_erase.mpr ⟨(w1.2.2 t ht).symm, mem_triArcs.mpr (hw12 w1 (Sym2.mem_mk_left _ _))⟩
      have hw2m : w2.1 ∈ (triArcs D t).erase (priv t) :=
        Finset.mem_erase.mpr ⟨(w2.2.2 t ht).symm, mem_triArcs.mpr (hw12 w2 (Sym2.mem_mk_right _ _))⟩
      have hne_w : w1.1 ≠ w2.1 := fun h => J.ne_of_adj (mem_edgeFinset_adj.mp he'J) (Subtype.ext h)
      rw [heq_set, Finset.mem_insert, Finset.mem_singleton] at hw1m hw2m
      rcases hw1m with h1 | h1 <;> rcases hw2m with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_w
      · have hw1e : w1 = u1 := Subtype.ext h1; have hw2e : w2 = u2 := Subtype.ext h2
        rw [hw1e, hw2e]
      · have hw1e : w1 = u2 := Subtype.ext h1; have hw2e : w2 = u1 := Subtype.ext h2
        rw [hw1e, hw2e, Sym2.eq_swap]
      · exact absurd (h1.trans h2.symm) hne_w
    have hy'_pak : IsIntPacking (c3Matrix D) c y' := by
      intro a
      have hsum_cast : (∑ t : DirTri D, c3Matrix D t a * (y' t : ℤ)) =
          ((∑ t : DirTri D, if triHasArc D t a then y' t else 0 : ℕ) : ℤ) := by
        rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun t _ => by dsimp only [c3Matrix]; split_ifs <;> simp
      rw [hsum_cast]; refine Nat.cast_le.mpr ?_
      by_cases ha0 : c a = 0
      · have h0 : ∀ t : DirTri D, triHasArc D t a → y' t = 0 := fun t hta =>
          Finset.sum_eq_zero fun e he => by
            split_ifs with het
            · dsimp only [triOf] at het; rw [dite_eq_left he] at het
              have := (htri_of_edge e he).choose_spec.1.1 a (mem_triArcs.mpr ((Option.some.inj het) ▸ hta))
              omega
            · rfl
        have : ∑ t : DirTri D, (if triHasArc D t a then y' t else 0) = 0 :=
          Finset.sum_eq_zero fun t _ => by split_ifs with hta; exact h0 t hta; rfl
        omega
      · have hapos : 0 < c a := Nat.pos_of_ne_zero ha0
        by_cases hpriv_a : ∃ t₀ : DirTri D, isPosTri t₀ ∧ priv t₀ = a
        · obtain ⟨t₀, ht₀pos, ht₀eq⟩ := hpriv_a
          obtain ⟨e₀, ⟨he₀J, he₀t⟩, he₀u⟩ := htri_edge_uniq t₀ ht₀pos
          have hy_t0 : y' t₀ = f e₀ := by
            dsimp only [y']
            rw [Finset.sum_eq_single e₀ (fun e he hne => by
              split_ifs with het; exact absurd (he₀u e ⟨he, het⟩) hne; rfl)
              (fun h => absurd he₀J h), ite_eq_left he₀t]
          have hsum_t0 : (∑ t : DirTri D, if triHasArc D t a then y' t else 0) = y' t₀ := by
            rw [Finset.sum_eq_single t₀ (fun t _ hne => by
              split_ifs with hta; exact absurd (hpriv_uniq t₀ t (ht₀eq ▸ hta)) hne; rfl)
              (fun h => absurd (Finset.mem_univ _) h), ite_eq_left (ht₀eq ▸ hpriv_mem t₀)]
          rw [hsum_t0, hy_t0]
          have hlam_eq : lam e₀ = c a := by
            dsimp only [lam]; rw [he₀t]; dsimp only; rw [ht₀eq]
          exact hlam_eq ▸ hf.2.1 e₀ he₀J
        · let u : Ret := ⟨a, hapos, fun t ht heq => hpriv_a ⟨t, ht, heq⟩⟩
          calc ∑ t : DirTri D, (if triHasArc D t a then y' t else 0)
              = ∑ e ∈ J.edgeFinset, ∑ t : DirTri D,
                  if triHasArc D t a ∧ triOf e = some t then f e else 0 := by
                calc ∑ t : DirTri D, (if triHasArc D t a then ∑ e ∈ J.edgeFinset, if triOf e = some t then f e else 0 else 0)
                    = ∑ t : DirTri D, ∑ e ∈ J.edgeFinset, if triHasArc D t a ∧ triOf e = some t then f e else 0 :=
                      Finset.sum_congr rfl fun t _ => by
                        split_ifs with hta
                        · exact Finset.sum_congr rfl fun e _ => by simp [hta]
                        · exact (Finset.sum_eq_zero fun e _ => by simp [hta]).symm
                  _ = ∑ e ∈ J.edgeFinset, ∑ t : DirTri D, if triHasArc D t a ∧ triOf e = some t then f e else 0 :=
                      Finset.sum_comm
            _ ≤ ∑ e ∈ incidentEdges J u, f e := by
                have hinc_sum : ∑ e ∈ incidentEdges J u, f e =
                    ∑ e ∈ J.edgeFinset, if u ∈ e then f e else 0 := Finset.sum_filter _ _
                rw [hinc_sum]
                refine Finset.sum_le_sum fun e he => ?_
                by_cases hmem : u ∈ e
                · rw [ite_eq_left hmem]
                  obtain ⟨t, ht⟩ : ∃ t, triOf e = some t := by
                    dsimp only [triOf]; rw [dite_eq_left he]; exact ⟨_, rfl⟩
                  rw [Finset.sum_eq_single t (fun t' _ hne => by
                    split_ifs with h; exact absurd (Option.some.inj (h.2.symm.trans ht)) hne; rfl)
                    (fun h => absurd (Finset.mem_univ _) h)]
                  split_ifs <;> omega
                · rw [ite_eq_right hmem]
                  have h0 : ∀ t : DirTri D, ¬ (triHasArc D t a ∧ triOf e = some t) := by
                    rintro t ⟨hta, het⟩
                    dsimp only [triOf] at het; rw [dite_eq_left he] at het
                    have hteq : (htri_of_edge e he).choose = t := Option.some.inj het
                    have htpos := (htri_of_edge e he).choose_spec.1.1
                    have hcard2 := (htri_of_edge e he).choose_spec.1.2
                    rw [hteq] at htpos hcard2
                    induction e using Sym2.ind with | h w1 w2 =>
                    have hne_w : w1 ≠ w2 := J.ne_of_adj (mem_edgeFinset_adj.mp he)
                    have hsub : ({w1.1, w2.1, priv t} : Finset (Arc D)) ⊆ triArcs D t := fun x hx => by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [mem_triArcs]
                      rcases hx with rfl | rfl | rfl
                      · exact hcard2 w1 (Sym2.mem_mk_left _ _)
                      · exact hcard2 w2 (Sym2.mem_mk_right _ _)
                      · exact hpriv_mem t
                    have heq3 : ({w1.1, w2.1, priv t} : Finset (Arc D)) = triArcs D t :=
                      Finset.eq_of_subset_of_card_le hsub (by
                        rw [triArcs_card t, Finset.card_insert_of_notMem
                          (by simp [show w1.1 ≠ w2.1 from fun h => hne_w (Subtype.ext h), (w1.2.2 t htpos).symm]),
                          Finset.card_pair (w2.2.2 t htpos).symm])
                    have hm : a ∈ ({w1.1, w2.1, priv t} : Finset (Arc D)) := heq3.symm ▸ mem_triArcs.mpr hta
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with h1 | h2 | h3
                    · exact hmem (by rw [show u = w1 from Subtype.ext h1]; exact Sym2.mem_mk_left _ _)
                    · exact hmem (by rw [show u = w2 from Subtype.ext h2]; exact Sym2.mem_mk_right _ _)
                    · exact hpriv_a ⟨t, htpos, h3.symm⟩
                  exact (Finset.sum_eq_zero fun t _ => by simp [h0 t]).le
            _ ≤ c a := hf.2.2 u
    have hval_y' : ∑ t : DirTri D, 1 * y' t = ∑ e ∈ J.edgeFinset, f e := by
      simp only [one_mul, y']; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he => ?_
      have hch : triOf e = some (htri_of_edge e he).choose := by dsimp only [triOf]; rw [dite_eq_left he]
      rw [Finset.sum_eq_single (htri_of_edge e he).choose
        (fun t _ hne => by rw [hch]; exact ite_eq_right (fun h => hne (Option.some.inj h).symm))
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [hch, ite_eq_left rfl]
    have hbdd : BddAbove {v : ℕ | ∃ y : DirTri D → ℕ, IsIntPacking (c3Matrix D) c y ∧ ∑ t, 1 * y t = v} := by
      refine ⟨Fintype.card (DirTri D) * ∑ a : Arc D, c a, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      calc ∑ t : DirTri D, 1 * y t = ∑ t, y t := by simp
        _ ≤ ∑ _t : DirTri D, ∑ a : Arc D, c a := Finset.sum_le_sum fun t _ => by
            obtain ⟨a, ha⟩ := c3Matrix_row_nonempty D t
            have h1 : (y t : ℤ) ≤ (c a : ℤ) := by
              calc (y t : ℤ) = c3Matrix D t a * (y t : ℤ) := by simp [ha]
                _ ≤ ∑ t', c3Matrix D t' a * (y t' : ℤ) := Finset.single_le_sum
                    (f := fun t' : DirTri D => c3Matrix D t' a * (y t' : ℤ))
                    (fun t' _ => by rcases c3Matrix_zero_one D t' a with h | h <;> [simp [h]; (rw [h]; positivity)])
                    (Finset.mem_univ t)
                _ ≤ (c a : ℤ) := hy a
            have h1N : y t ≤ c a := by exact_mod_cast h1
            exact h1N.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
        _ = Fintype.card (DirTri D) * ∑ a : Arc D, c a := by simp
    rw [← hval_y']
    exact le_csSup hbdd ⟨y', hy'_pak, rfl⟩
  -- Apply our Tutte–Berge `b`-matching barrier to `(J, b, lam)`!
  obtain ⟨S, T, fmax, hST_disj, hfm_def, _, hfmax_eq⟩ := tutte_bMatching_barrier J b lam hb_pos hlam_pos
  have hfmax_le_nu : fmax ≤ nuC3W D c := by
    obtain ⟨f, hf_bm, hf_ge⟩ := tutte_exists_bMatching_ge J b lam hb_pos
    exact (hfm_def.trans_le hf_ge).trans (hnu_ge f hf_bm)
  -- Construct an explicit integral cover `x : Arc D → ℕ` from `(S, T)` of cost `≤ (3/2) * fmax`!
  let : Fintype { v : Ret // v ∉ S ∪ T } := Subtype.fintype (· ∉ S ∪ T)
  let G₀ := deleteVerts J (S ∪ T)
  let UK (K : G₀.ConnectedComponent) : Finset Ret := (compVerts G₀ K).image Subtype.val
  let FK (K : G₀.ConnectedComponent) : Finset (Sym2 Ret) := betweenEdges J (UK K) T
  have hpick_IK : ∀ K : G₀.ConnectedComponent,
      ∃ I ⊆ UK K, (∀ u ∈ I, ∀ v ∈ I, ¬ J.Adj u v) ∧
        let BK := ∑ v ∈ UK K, b v
        let LK := ∑ e ∈ FK K, lam e
        4 * ((∑ v ∈ UK K \ I, b v) + ∑ e ∈ (FK K).filter (fun e => ∃ u ∈ I, u ∈ e), lam e) ≤
          3 * (if Odd (BK + LK) then BK + LK - 1 else BK + LK) := fun K => by
    obtain ⟨x, hx⟩ := K.exists_rep
    have hUne : (UK K).Nonempty := ⟨x.1, Finset.mem_image.mpr ⟨x, mem_compVerts.mpr hx, rfl⟩⟩
    have hFcut : ∀ e ∈ FK K, ∃ a ∈ UK K, ∃ w, w ∉ UK K ∧ s(a, w) = e := fun e he => by
      obtain ⟨_, a, haU, w, hwT, heq⟩ := mem_betweenEdges.mp he
      have hwN : w ∉ UK K := fun hm => by
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hm
        exact y.2 (Finset.mem_union_right S (hy ▸ hwT))
      exact ⟨a, haU, w, hwN, heq.symm⟩
    exact privArc_pick_IK c priv hpriv_mem hpriv_uniq (UK K) hUne (FK K) hFcut lam
  let IK (K : G₀.ConnectedComponent) : Finset Ret := (hpick_IK K).choose
  have htriOf : ∀ (u1 u2 : Ret), u1 ≠ u2 → ∀ (t : DirTri D), isPosTri t →
      triHasArc D t u1.1 → triHasArc D t u2.1 → triOf s(u1, u2) = some t := by
    intro u1 u2 hne t htpos h1 h2
    have heJ : s(u1, u2) ∈ J.edgeFinset := mem_edgeFinset_adj.mpr ⟨hne, t, htpos, h1, h2⟩
    dsimp only [triOf]; rw [dite_eq_left heJ]; congr 1
    exact ((htri_of_edge s(u1, u2) heJ).choose_spec.2 t
      ⟨htpos, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩).symm
  have hUK_mem : ∀ x : {v : Ret // v ∉ S ∪ T}, x.1 ∈ UK (G₀.connectedComponentMk x) :=
    fun x => Finset.mem_image.mpr ⟨x, mem_compVerts.mpr rfl, rfl⟩
  have hIK_ind : ∀ K, ∀ u ∈ IK K, ∀ v ∈ IK K, ¬ J.Adj u v :=
    fun K => (hpick_IK K).choose_spec.2.1
  let bound (K : G₀.ConnectedComponent) : ℕ :=
    let BK := ∑ v ∈ UK K, b v
    let LK := ∑ e ∈ FK K, lam e
    if Odd (BK + LK) then BK + LK - 1 else BK + LK
  obtain ⟨x, hx_cov, h4cost_raw⟩ :=
    privArc_build_cover c priv hpriv_mem hpriv_uniq triOf htriOf
      J rfl b (fun _ => rfl) lam (fun _ => rfl) S T G₀ rfl UK hUK_mem FK (fun _ => rfl) IK hIK_ind
      bound (fun K => (hpick_IK K).choose_spec.2.2)
  have h4cost : 4 * (∑ a : Arc D, c a * x a) ≤ 6 * fmax := by
    have h1 : 4 * ∑ a : Arc D, c a * x a ≤
        4 * (∑ v ∈ S, b v) + 4 * (∑ e ∈ innerEdges J T, lam e) + 3 * ∑ K : G₀.ConnectedComponent, bound K :=
      h4cost_raw
    have h2 : 2 * fmax =
        2 * (∑ v ∈ S, b v) + 2 * (∑ e ∈ innerEdges J T, lam e) + ∑ K : G₀.ConnectedComponent, bound K :=
      hfmax_eq
    omega
  have htau_le : tauC3W D c ≤ ∑ a : Arc D, c a * x a := Nat.sInf_le ⟨x, hx_cov, rfl⟩
  omega

/-- **Paper 1 Theorem §6.1 (`Astra #115`) — Weighted Private-Arc Oriented `C₃`-Tuza:**
Backward-compatible specialization of `tuza_three_halves_privateArc_weighted` to oriented graphs. -/
theorem oriented_tuza_three_halves_privateArc_weighted (D : Digraph V)
    (_hOr : D.IsOriented) (hpriv : HasPrivateArc D) (c : Arc D → ℕ) :
    2 * tauC3W D c ≤ 3 * nuC3W D c :=
  tuza_three_halves_privateArc_weighted D hpriv c

/-- Unweighted private-arc `C₃`-Tuza (`2 * τ ≤ 3 * ν`, digons allowed). -/
theorem tuza_three_halves_privateArc (D : Digraph V) (hpriv : HasPrivateArc D) :
    2 * tauC3 D ≤ 3 * nuC3 D :=
  tuza_three_halves_privateArc_weighted D hpriv (fun _ => 1)

/-- **Paper 1 §6.1 Corollary — Unweighted Private-Arc Oriented `C₃`-Tuza (`2 * τ ≤ 3 * ν`):** -/
theorem oriented_tuza_three_halves_privateArc (D : Digraph V)
    (_hOr : D.IsOriented) (hpriv : HasPrivateArc D) :
    2 * tauC3 D ≤ 3 * nuC3 D :=
  tuza_three_halves_privateArc D hpriv

end PrivateArcThreeHalves

/-! ## Section 3: Staton's `5 / 14` Theorem (Delegated to `DATG.Core.IndependentSets`) -/

section StatonFiveFourteenths

/-- **Staton's `5 / 14` Theorem (via Heckman–Thomas 2001):**
Delegated to sovereign core engine `DATG.Core.IndependentSets.staton_subcubic_triangleFree_indep`. -/
theorem staton_subcubic_triangleFree_indep {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (htf : G.CliqueFree 3) (hdeg : ∀ v : W, G.degree v ≤ 3) :
    5 * Fintype.card W ≤ 14 * indepNum G :=
  DATG.Core.IndependentSets.staton_subcubic_triangleFree_indep G htf hdeg

end StatonFiveFourteenths

/-! ## Section 4: Helium B6 Theorem 1.1 & Corollary 1.2 — Multiplicity-`≤ 2` Oriented `C₃`-Tuza -/

section MultLeTwoThreeHalves

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The triangle-adjacency simple graph `H(D)`: vertices are directed triangles of `D`, and two
distinct directed triangles are adjacent iff they share a directed arc. -/
def triangleAdjGraph (D : Digraph V) : SimpleGraph (DirTri D) where
  Adj t₁ t₂ := t₁ ≠ t₂ ∧ ∃ e : Arc D, triHasArc D t₁ e ∧ triHasArc D t₂ e
  symm := ⟨fun _ _ ⟨hne, e, h1, h2⟩ => ⟨hne.symm, e, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Under `MultLeTwo D`, every vertex of `triangleAdjGraph D` has degree at most `3`. -/
theorem triangleAdjGraph_maxDeg_le_three (D : Digraph V) (hmult : MultLeTwo D) :
    ∀ t : DirTri D, (triangleAdjGraph D).degree t ≤ 3 := fun t => by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (triangleAdjGraph D).neighborFinset t ⊆
      (triArcs D t).biUnion (fun e => (trisContaining D e).erase t) := fun t' ht' => by
    obtain ⟨hne, e, h1, h2⟩ := (SimpleGraph.mem_neighborFinset (triangleAdjGraph D) t t').mp ht'
    exact Finset.mem_biUnion.mpr ⟨e, mem_triArcs.mpr h1, Finset.mem_erase.mpr ⟨hne.symm, mem_trisContaining.mpr h2⟩⟩
  calc ((triangleAdjGraph D).neighborFinset t).card
      ≤ ((triArcs D t).biUnion (fun e => (trisContaining D e).erase t)).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ triArcs D t, ((trisContaining D e).erase t).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ triArcs D t, 1 := Finset.sum_le_sum fun e he => by
        rw [Finset.card_erase_of_mem (mem_trisContaining.mpr (mem_triArcs.mp he))]
        have := hmult e; omega
    _ = 3 := by simp [triArcs_card]

/-- Under `MultLeTwo D`, `triangleAdjGraph D` is triangle-free (no digon-freeness / orientation
hypothesis required — only looplessness and `MultLeTwo D`). -/
theorem triangleAdjGraph_triangleFree_of_multLeTwo (D : Digraph V) (hmult : MultLeTwo D) :
    (triangleAdjGraph D).CliqueFree 3 := by
  intro s hs
  obtain ⟨t₁, t₂, t₃, ⟨h12, e12, h1_12, h2_12⟩, ⟨h13, e13, h1_13, h3_13⟩, ⟨h23, e23, h2_23, h3_23⟩, _⟩ :=
    SimpleGraph.is3Clique_iff.mp hs
  have hno_three : ∀ (e : Arc D) (a b c : DirTri D), a ≠ b → a ≠ c → b ≠ c →
      triHasArc D a e → triHasArc D b e → triHasArc D c e → False := fun e a b c hab hac hbc ha hb hc => by
    have hsub : ({a, b, c} : Finset _) ⊆ trisContaining D e := fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> exact mem_trisContaining.mpr (by assumption)
    have h3 : ({a, b, c} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have := (Finset.card_le_card hsub).trans (hmult e); omega
  have he_12_13 : e12 ≠ e13 := fun h => hno_three e12 t₁ t₂ t₃ h12 h13 h23 h1_12 h2_12 (h ▸ h3_13)
  have he_12_23 : e12 ≠ e23 := fun h => hno_three e12 t₁ t₂ t₃ h12 h13 h23 h1_12 h2_12 (h ▸ h3_23)
  have he_13_23 : e13 ≠ e23 := fun h => hno_three e13 t₁ t₂ t₃ h12 h13 h23 h1_13 (h ▸ h2_23) h3_13
  have hnot_12_3 : ¬ triHasArc D t₃ e12 := fun h => hno_three e12 t₁ t₂ t₃ h12 h13 h23 h1_12 h2_12 h
  have hnot_13_2 : ¬ triHasArc D t₂ e13 := fun h => hno_three e13 t₁ t₂ t₃ h12 h13 h23 h1_13 h h3_13
  have hnot_23_1 : ¬ triHasArc D t₁ e23 := fun h => hno_three e23 t₁ t₂ t₃ h12 h13 h23 h h2_23 h3_23
  -- In any directed triangle `t`, two distinct arcs meet head-to-tail and determine the third arc.
  have hpair : ∀ (t : DirTri D) (a b : Arc D), a ≠ b → triHasArc D t a → triHasArc D t b →
      (∃ h : D.adj b.1.2 a.1.1, a.1.2 = b.1.1 ∧ triHasArc D t ⟨(b.1.2, a.1.1), h⟩) ∨
      (∃ h : D.adj a.1.2 b.1.1, b.1.2 = a.1.1 ∧ triHasArc D t ⟨(a.1.2, b.1.1), h⟩) := by
    rintro ⟨⟨p, q, r⟩, hpq, hqr, hrp, _⟩ ⟨⟨a1, a2⟩, ha_adj⟩ ⟨⟨b1, b2⟩, hb_adj⟩ hne ha hb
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
  have h1 := hpair t₁ e12 e13 he_12_13 h1_12 h1_13
  have h2 := hpair t₂ e12 e23 he_12_23 h2_12 h2_23
  have h3 := hpair t₃ e13 e23 he_13_23 h3_13 h3_23
  rcases h1 with ⟨_, h1eq, _⟩ | ⟨_, h1eq, _⟩ <;> rcases h2 with ⟨_, h2eq, _⟩ | ⟨_, h2eq, _⟩ <;>
    rcases h3 with ⟨hth, h3eq, hmem3⟩ | ⟨hth, h3eq, hmem3⟩
  · -- h1eq : e12.2 = e13.1, h2eq : e12.2 = e23.1, h3eq : e13.2 = e23.1  => e13.2 = e23.1 = e12.2 = e13.1
    exact D.loopless _ (by have h := e13.2; rw [h3eq, ← h2eq, h1eq] at h; exact h)
  · -- h1eq : e12.2 = e13.1, h2eq : e12.2 = e23.1, h3eq : e23.2 = e13.1  => e23.2 = e13.1 = e12.2 = e23.1
    exact D.loopless _ (by have h := e23.2; rw [h3eq, ← h1eq, h2eq] at h; exact h)
  · -- h1eq : e12.2 = e13.1, h2eq : e23.2 = e12.1, h3eq : e13.2 = e23.1  => arc (e23.2, e13.1) = e12 ∈ t₃!
    exact hnot_12_3 (by
      have heq_arc : (⟨(e23.1.2, e13.1.1), hth⟩ : Arc D) = e12 := Subtype.ext (Prod.ext h2eq h1eq.symm)
      exact heq_arc ▸ hmem3)
  · -- h1eq : e12.2 = e13.1, h2eq : e23.2 = e12.1, h3eq : e23.2 = e13.1  => e12.1 = e23.2 = e13.1 = e12.2
    exact D.loopless _ (by have h := e12.2; rw [← h2eq, h3eq, ← h1eq] at h; exact h)
  · -- h1eq : e13.2 = e12.1, h2eq : e12.2 = e23.1, h3eq : e13.2 = e23.1  => e12.1 = e13.2 = e23.1 = e12.2
    exact D.loopless _ (by have h := e12.2; rw [← h1eq, h3eq, ← h2eq] at h; exact h)
  · -- h1eq : e13.2 = e12.1, h2eq : e12.2 = e23.1, h3eq : e23.2 = e13.1  => arc (e13.2, e23.1) = e12 ∈ t₃!
    exact hnot_12_3 (by
      have heq_arc : (⟨(e13.1.2, e23.1.1), hth⟩ : Arc D) = e12 := Subtype.ext (Prod.ext h1eq h2eq.symm)
      exact heq_arc ▸ hmem3)
  · -- h1eq : e13.2 = e12.1, h2eq : e23.2 = e12.1, h3eq : e13.2 = e23.1  => e23.2 = e12.1 = e13.2 = e23.1
    exact D.loopless _ (by have h := e23.2; rw [h2eq, ← h1eq, h3eq] at h; exact h)
  · -- h1eq : e13.2 = e12.1, h2eq : e23.2 = e12.1, h3eq : e23.2 = e13.1  => e13.2 = e12.1 = e23.2 = e13.1
    exact D.loopless _ (by have h := e13.2; rw [h1eq, ← h2eq, h3eq] at h; exact h)

/-- Under `IsOriented` and `MultLeTwo D`, `triangleAdjGraph D` is triangle-free
(backward-compatible alias of `triangleAdjGraph_triangleFree_of_multLeTwo`). -/
theorem triangleAdjGraph_triangleFree (D : Digraph V) (_hOr : D.IsOriented) (hmult : MultLeTwo D) :
    (triangleAdjGraph D).CliqueFree 3 :=
  triangleAdjGraph_triangleFree_of_multLeTwo D hmult

/-- Exact packing duality: `ν_{C₃}(D) = α(H(D))`. -/
theorem nuC3_eq_indepNum_dual (D : Digraph V) :
    nuC3 D = indepNum (triangleAdjGraph D) := by
  apply le_antisymm
  · refine csSup_le ⟨0, fun _ => 0, fun _ => by simp, by simp⟩ ?_
    rintro v ⟨y, hy, rfl⟩
    let I : Finset (DirTri D) := Finset.univ.filter fun t => 1 ≤ y t
    have hy_le1 : ∀ t : DirTri D, y t ≤ 1 := fun t => by
      obtain ⟨e, he⟩ := c3Matrix_row_nonempty D t
      have h1 := hy e
      have hsingle : (y t : ℤ) ≤ ∑ t' : DirTri D, c3Matrix D t' e * (y t' : ℤ) := by
        calc (y t : ℤ) = c3Matrix D t e * (y t : ℤ) := by rw [he, one_mul]
          _ ≤ ∑ t' : DirTri D, c3Matrix D t' e * (y t' : ℤ) :=
              Finset.single_le_sum (fun t' _ => mul_nonneg (by dsimp only [c3Matrix]; split_ifs <;> omega) (Int.natCast_nonneg _)) (Finset.mem_univ t)
      have hle1 : (y t : ℤ) ≤ 1 := hsingle.trans (by simpa using h1)
      exact_mod_cast hle1
    have hsum_eq : ∑ t : DirTri D, 1 * y t = I.card := by
      simp only [one_mul, I, Finset.card_filter]
      refine Finset.sum_congr rfl fun t _ => by have := hy_le1 t; split_ifs <;> omega
    have hI_ind : ∀ t₁ ∈ I, ∀ t₂ ∈ I, ¬ (triangleAdjGraph D).Adj t₁ t₂ := fun t₁ h1 t₂ h2 ⟨hne, e, he1, he2⟩ => by
      have hy1 : 1 ≤ y t₁ := (Finset.mem_filter.mp h1).2
      have hy2 : 1 ≤ y t₂ := (Finset.mem_filter.mp h2).2
      have hp := hy e
      have hpair : c3Matrix D t₁ e * (y t₁ : ℤ) + c3Matrix D t₂ e * (y t₂ : ℤ) ≤
          ∑ t : DirTri D, c3Matrix D t e * (y t : ℤ) := by
        rw [← Finset.sum_pair (f := fun t => c3Matrix D t e * (y t : ℤ)) hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun t _ _ => mul_nonneg (by dsimp only [c3Matrix]; split_ifs <;> omega) (Int.natCast_nonneg _)
      have hm1 : c3Matrix D t₁ e = 1 := by simp [c3Matrix, he1]
      have hm2 : c3Matrix D t₂ e = 1 := by simp [c3Matrix, he2]
      rw [hm1, hm2, one_mul, one_mul] at hpair
      have hsum2 : (y t₁ : ℤ) + (y t₂ : ℤ) ≤ 1 := hpair.trans (by simpa using hp)
      omega
    rw [hsum_eq]; exact card_le_indepNum hI_ind
  · obtain ⟨I, hI, hcard⟩ := exists_maxIndep (triangleAdjGraph D)
    let y : DirTri D → ℕ := fun t => if t ∈ I then 1 else 0
    have hy : IsIntPacking (c3Matrix D) (fun _ => 1) y := fun e => by
      by_cases hex : ∃ t ∈ I, triHasArc D t e
      · obtain ⟨t₀, ht₀, he₀⟩ := hex
        have hzero : ∀ t : DirTri D, t ≠ t₀ → c3Matrix D t e * (y t : ℤ) = 0 := fun t hne => by
          by_cases htI : t ∈ I
          · have : ¬ triHasArc D t e := fun h => hI t htI t₀ ht₀ ⟨hne, e, h, he₀⟩
            simp [c3Matrix, this]
          · simp [y, htI]
        rw [Finset.sum_eq_single t₀ (fun t _ hne => hzero t hne) (fun h => absurd (Finset.mem_univ t₀) h)]
        simp [c3Matrix, he₀, y, ht₀]
      · push Not at hex
        have : ∑ t : DirTri D, c3Matrix D t e * (y t : ℤ) = 0 :=
          Finset.sum_eq_zero fun t _ => by
            by_cases htI : t ∈ I
            · simp [c3Matrix, hex t htI]
            · simp [y, htI]
        omega
    have hsum : ∑ t : DirTri D, 1 * y t = I.card := by simp [y]
    have hbdd : BddAbove {v : ℕ | ∃ y : DirTri D → ℕ, IsIntPacking (c3Matrix D) (fun _ => 1) y ∧ ∑ t, 1 * y t = v} :=
      ⟨Fintype.card (DirTri D), by
        rintro v ⟨y', hy', rfl⟩
        have hle1 : ∀ t : DirTri D, y' t ≤ 1 := fun t => by
          obtain ⟨e, he⟩ := c3Matrix_row_nonempty D t
          have h1 := hy' e
          have hs : (y' t : ℤ) ≤ ∑ t' : DirTri D, c3Matrix D t' e * (y' t' : ℤ) := by
            calc (y' t : ℤ) = c3Matrix D t e * (y' t : ℤ) := by rw [he, one_mul]
              _ ≤ ∑ t' : DirTri D, c3Matrix D t' e * (y' t' : ℤ) :=
                  Finset.single_le_sum (f := fun t' : DirTri D => c3Matrix D t' e * (y' t' : ℤ))
                    (fun t' _ => mul_nonneg (by dsimp only [c3Matrix]; split_ifs <;> omega) (Int.natCast_nonneg _)) (Finset.mem_univ t)
          have hleZ : (y' t : ℤ) ≤ 1 := hs.trans (by simpa using h1)
          exact_mod_cast hleZ
        calc ∑ t : DirTri D, 1 * y' t ≤ ∑ _t : DirTri D, 1 := Finset.sum_le_sum fun t _ => by have := hle1 t; omega
          _ = Fintype.card (DirTri D) := by simp⟩
    rw [← hcard, ← hsum]; exact le_csSup hbdd ⟨y, hy, rfl⟩

private lemma card_edges_le_of_multTwo {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X2 : Finset (Arc D)) (hX2 : ∀ a ∈ X2, (trisContaining D a).card = 2)
    (GF : SimpleGraph (DirTri D))
    (hGF : ∀ t₁ t₂, GF.Adj t₁ t₂ → t₁ ≠ t₂ ∧ ∃ a ∈ X2, triHasArc D t₁ a ∧ triHasArc D t₂ a) :
    GF.edgeFinset.card ≤ X2.card := by
  have hsub : GF.edgeFinset ⊆ X2.biUnion (fun a => (trisContaining D a).offDiag.image fun p => s(p.1, p.2)) := fun e he => by
    induction e using Sym2.ind with | h t₁ t₂ =>
    obtain ⟨hne', a, ha2, h1, h2⟩ := hGF t₁ t₂ (mem_edgeFinset_adj.mp he)
    exact Finset.mem_biUnion.mpr ⟨a, ha2, Finset.mem_image.mpr
      ⟨(t₁, t₂), Finset.mem_offDiag.mpr ⟨mem_trisContaining.mpr h1, mem_trisContaining.mpr h2, hne'⟩, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ a ∈ X2, ((trisContaining D a).offDiag.image fun p => s(p.1, p.2)).card
      ≤ ∑ _a ∈ X2, 1 := Finset.sum_le_sum fun a ha => by
          obtain ⟨u, w, _, hset⟩ := Finset.card_eq_two.mp (hX2 a ha)
          have hsub1 : ((trisContaining D a).offDiag.image fun p => s(p.1, p.2)) ⊆ {s(u, w)} := fun e he => by
            obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp he
            obtain ⟨hp, hq, hne'⟩ := Finset.mem_offDiag.mp hpq
            rw [hset, Finset.mem_insert, Finset.mem_singleton] at hp hq
            rw [Finset.mem_singleton]
            dsimp only at hp hq hne' ⊢
            rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
            · exact absurd rfl hne'
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hne'
          exact (Finset.card_le_card hsub1).trans (by simp)
    _ = X2.card := by simp

/-- Exact transversal duality under `MultLeTwo D`:
`τ_{C₃}(D) = |DirTri D| - μ(H(D))`. -/
theorem tauC3_eq_card_sub_matchingNum_dual (D : Digraph V) (hmult : MultLeTwo D) :
    tauC3 D = Fintype.card (DirTri D) - matchingNumber (triangleAdjGraph D) := by
  let H := triangleAdjGraph D
  have hmu_le : matchingNumber H ≤ Fintype.card (DirTri D) := by
    have hne : (H.edgeFinset.powerset.filter (IsMatching H)).Nonempty := ⟨∅, by simp [IsMatching.empty]⟩
    obtain ⟨M, hM, hcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
    have hM' := (Finset.mem_filter.mp hM).2
    have hcov : (coveredVerts M).card = 2 * M.card := hM'.card_coveredVerts
    have hle : (coveredVerts M).card ≤ Fintype.card (DirTri D) := Finset.card_le_univ _
    rw [matchingNumber, hcard]; omega
  apply le_antisymm
  · -- Pick a maximum matching `M` of `H`, cover each matched pair with its shared arc, and each unmatched triangle with 1 arc.
    have hne : (H.edgeFinset.powerset.filter (IsMatching H)).Nonempty := ⟨∅, by simp [IsMatching.empty]⟩
    obtain ⟨M, hMm, hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
    have hM : IsMatching H M := (Finset.mem_filter.mp hMm).2
    have hMcard : M.card = matchingNumber H := hsup.symm
    have hpick_e : ∀ e ∈ M, ∃ a : Arc D, ∀ t ∈ e, triHasArc D t a := fun e he => by
      have hG := hM.1 he
      induction e using Sym2.ind with | h t₁ t₂ =>
      obtain ⟨_, a, h1, h2⟩ := mem_edgeFinset_adj.mp hG
      exact ⟨a, fun t ht => by rcases Sym2.mem_iff.mp ht with rfl | rfl <;> assumption⟩
    let pickM (e : Sym2 (DirTri D)) : Finset (Arc D) :=
      if he : e ∈ M then {(hpick_e e he).choose} else ∅
    let U : Finset (DirTri D) := (coveredVerts M)ᶜ
    let pickU (t : DirTri D) : Arc D := (c3Matrix_row_nonempty D t).choose
    let X : Finset (Arc D) := (M.biUnion pickM) ∪ (U.image pickU)
    have hX_cov : IsIntCover (c3Matrix D) (fun _ => 1) (fun a => if a ∈ X then 1 else 0) := fun t => by
      have hex : ∃ a ∈ X, triHasArc D t a := by
        by_cases hcov : IsCovered M t
        · obtain ⟨e, heM, hte⟩ := hcov
          refine ⟨(hpick_e e heM).choose, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heM, ?_⟩),
            (hpick_e e heM).choose_spec t hte⟩
          dsimp only [pickM]; rw [dite_eq_left heM]; simp
        · refine ⟨pickU t, Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨t, Finset.mem_compl.mpr (by simp [coveredVerts, hcov]), rfl⟩), ?_⟩
          have := (c3Matrix_row_nonempty D t).choose_spec
          dsimp only [c3Matrix] at this; split_ifs at this with h; exact h; cases this
      obtain ⟨a₀, ha₀, ht₀⟩ := hex
      calc (1 : ℤ) = c3Matrix D t a₀ * ((if a₀ ∈ X then 1 else 0 : ℕ) : ℤ) := by simp [c3Matrix, ht₀, ha₀]
        _ ≤ ∑ a : Arc D, c3Matrix D t a * ((if a ∈ X then 1 else 0 : ℕ) : ℤ) :=
            Finset.single_le_sum (fun a _ => mul_nonneg (by dsimp only [c3Matrix]; split_ifs <;> omega) (Int.natCast_nonneg _)) (Finset.mem_univ a₀)
    have hX_card : X.card ≤ Fintype.card (DirTri D) - matchingNumber H := by
      have h1 : (M.biUnion pickM).card ≤ M.card :=
        Finset.card_biUnion_le.trans (by
          calc ∑ e ∈ M, (pickM e).card ≤ ∑ _e ∈ M, 1 := Finset.sum_le_sum fun e he => by dsimp only [pickM]; rw [dite_eq_left he]; simp
            _ = M.card := by simp)
      have h2 : (U.image pickU).card ≤ U.card := Finset.card_image_le
      have hU : U.card + 2 * M.card = Fintype.card (DirTri D) := by
        have hcov : (coveredVerts M).card = 2 * M.card := hM.card_coveredVerts
        have hle : (coveredVerts M).card ≤ Fintype.card (DirTri D) := Finset.card_le_univ _
        have hcompl := Finset.card_compl (coveredVerts M)
        change (coveredVerts M)ᶜ.card + 2 * M.card = Fintype.card (DirTri D)
        omega
      exact (Finset.card_union_le _ _).trans (by omega)
    have hcost : ∑ a : Arc D, 1 * (if a ∈ X then 1 else 0) = X.card := by simp
    exact (Nat.sInf_le (s := {v : ℕ | ∃ x : Arc D → ℕ, IsIntCover (c3Matrix D) (fun _ => 1) x ∧ ∑ a, 1 * x a = v})
      ⟨fun a => if a ∈ X then 1 else 0, hX_cov, hcost⟩).trans hX_card
  · -- Lower bound: given any arc cover `x`, build the graph `GF` on `DirTri D` with edges from arcs of `X` lying in 2 triangles!
    have hne : {v : ℕ | ∃ x : Arc D → ℕ, IsIntCover (c3Matrix D) (fun _ => 1) x ∧ ∑ a, 1 * x a = v}.Nonempty :=
      ⟨Fintype.card (Arc D), fun _ => 1, fun t => by
        obtain ⟨a₀, ha₀⟩ := c3Matrix_row_nonempty D t
        calc (1 : ℤ) = c3Matrix D t a₀ * 1 := by rw [ha₀, mul_one]
          _ ≤ ∑ a : Arc D, c3Matrix D t a * 1 :=
              Finset.single_le_sum (f := fun a : Arc D => c3Matrix D t a * (1 : ℤ))
                (fun a _ => mul_nonneg (by dsimp only [c3Matrix]; split_ifs <;> omega) (by norm_num)) (Finset.mem_univ a₀),
        by simp⟩
    obtain ⟨x, hx_cov, hopt⟩ := Nat.sInf_mem hne
    let X : Finset (Arc D) := Finset.univ.filter fun a => 1 ≤ x a
    have hX_le : X.card ≤ tauC3 D := by
      have htau_eq : tauC3 D = ∑ a : Arc D, 1 * x a := hopt.symm
      rw [htau_eq]
      calc X.card = ∑ a ∈ X, 1 := by simp
        _ ≤ ∑ a ∈ X, 1 * x a := Finset.sum_le_sum fun a ha => by have := (Finset.mem_filter.mp ha).2; omega
        _ ≤ ∑ a : Arc D, 1 * x a := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    let X1 : Finset (Arc D) := X.filter fun a => (trisContaining D a).card = 1
    let X2 : Finset (Arc D) := X.filter fun a => (trisContaining D a).card = 2
    have hX_part : X1.card + X2.card ≤ X.card := by
      have hd : Disjoint X1 X2 := Finset.disjoint_left.mpr fun a h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      rw [← Finset.card_union_of_disjoint hd]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    let GF : SimpleGraph (DirTri D) := {
      Adj := fun t₁ t₂ => t₁ ≠ t₂ ∧ ∃ a ∈ X2, triHasArc D t₁ a ∧ triHasArc D t₂ a
      symm := ⟨fun _ _ ⟨hne', a, ha, h1, h2⟩ => ⟨hne'.symm, a, ha, h2, h1⟩⟩
      loopless := ⟨fun _ ⟨hne', _⟩ => hne' rfl⟩
    }
    have hGF_le_H : ∀ t₁ t₂, GF.Adj t₁ t₂ → H.Adj t₁ t₂ := fun _ _ ⟨hne', a, _, h1, h2⟩ => ⟨hne', a, h1, h2⟩
    by_cases hemp : IsEmpty (DirTri D)
    · have : Fintype.card (DirTri D) = 0 := Fintype.card_eq_zero; omega
    have hGF_edges_le : GF.edgeFinset.card ≤ X2.card := by
      convert card_edges_le_of_multTwo D X2 (fun a ha => (Finset.mem_filter.mp ha).2) GF (fun _ _ h => h) using 2
      ext e; simp [SimpleGraph.mem_edgeFinset]
    -- Cover `X1`-triangles by `X1`, and each component `C` of `GF` of size `≥ 2` contributes `≥ 1` edge to a matching `M` and `≥ |C| - 1` edges to `GF`!
    let V1 : Finset (DirTri D) := X1.biUnion (trisContaining D)
    have hV1_le : V1.card ≤ X1.card := by
      calc V1.card ≤ ∑ a ∈ X1, (trisContaining D a).card := Finset.card_biUnion_le
        _ = ∑ _a ∈ X1, 1 := Finset.sum_congr rfl fun a ha => (Finset.mem_filter.mp ha).2
        _ = X1.card := by simp
    let C1 := Finset.univ.filter fun C : GF.ConnectedComponent => (compVerts GF C).card = 1
    let C2 := Finset.univ.filter fun C : GF.ConnectedComponent => 2 ≤ (compVerts GF C).card
    have hC1_sub : ∀ C ∈ C1, compVerts GF C ⊆ V1 := fun C hC t ht => by
      obtain ⟨t₀, ht0⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hC).2
      have hcov_t : ∃ a ∈ X, triHasArc D t a := by
        have h1 := hx_cov t
        by_contra hno; push Not at hno
        have : ∑ a : Arc D, c3Matrix D t a * (x a : ℤ) = 0 := Finset.sum_eq_zero fun a _ => by
          by_cases ha : a ∈ X
          · simp [c3Matrix, hno a ha]
          · have : x a = 0 := by have : ¬ 1 ≤ x a := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩); omega
            simp [this]
        rw [this] at h1; exact absurd h1 (by norm_num)
      obtain ⟨a, haX, hta⟩ := hcov_t
      have hcard_pos : 1 ≤ (trisContaining D a).card := Finset.card_pos.mpr ⟨t, mem_trisContaining.mpr hta⟩
      have hcard_le2 : (trisContaining D a).card ≤ 2 := hmult a
      by_cases hc1 : (trisContaining D a).card = 1
      · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨haX, hc1⟩, mem_trisContaining.mpr hta⟩
      · have hc2 : (trisContaining D a).card = 2 := by omega
        obtain ⟨u, w, huw, hset⟩ := Finset.card_eq_two.mp hc2
        have htm : t ∈ ({u, w} : Finset _) := hset ▸ mem_trisContaining.mpr hta
        have hother : ∃ t', t' ≠ t ∧ triHasArc D t' a := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at htm
          rcases htm with rfl | rfl
          · exact ⟨w, huw.symm, mem_trisContaining.mp (hset ▸ by simp)⟩
          · exact ⟨u, huw, mem_trisContaining.mp (hset ▸ by simp)⟩
        obtain ⟨t', hne', ht'a⟩ := hother
        have hadj : GF.Adj t t' := ⟨hne'.symm, a, Finset.mem_filter.mpr ⟨haX, hc2⟩, hta, ht'a⟩
        have hmemC : t' ∈ compVerts GF C := mem_compVerts.mpr ((adj_same_comp hadj).symm.trans (mem_compVerts.mp ht))
        rw [ht0, Finset.mem_singleton] at ht hmemC
        exact absurd (hmemC.trans ht.symm) hne'
    have hsum_C1 : ∑ C ∈ C1, (compVerts GF C).card ≤ X1.card := by
      rw [← Finset.card_biUnion (fun C₁ _ C₂ _ hne => compVerts_disjoint hne)]
      exact (Finset.card_le_card (Finset.biUnion_subset.mpr hC1_sub)).trans hV1_le
    -- Every component `C ∈ C2` contains an edge `e_C` of `GF` (hence of `H`) and has `|C| - 1 ≤ |innerEdges GF C|`!
    have hC2_edge : ∀ C ∈ C2, ∃ e ∈ GF.edgeFinset, ∀ t ∈ e, t ∈ compVerts GF C := fun C hC => by
      obtain ⟨t₁, ht1, t₂, ht2, hne'⟩ := Finset.one_lt_card.mp (show 1 < (compVerts GF C).card by have := (Finset.mem_filter.mp hC).2; omega)
      obtain ⟨wp⟩ := SimpleGraph.ConnectedComponent.exact ((mem_compVerts.mp ht1).trans (mem_compVerts.mp ht2).symm)
      cases wp with
      | nil => exact absurd rfl hne'
      | @cons _ m _ htm _ =>
        exact ⟨s(t₁, m), SimpleGraph.mem_edgeFinset.mpr htm, fun z hz => by
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact ht1
          · exact mem_compVerts.mpr ((adj_same_comp htm).symm.trans (mem_compVerts.mp ht1))⟩
    obtain ⟨t₀⟩ := not_isEmpty_iff.mp hemp
    let pickE (C : GF.ConnectedComponent) : Sym2 (DirTri D) :=
      if hC : C ∈ C2 then (hC2_edge C hC).choose else s(t₀, t₀)
    -- Build matching `M` directly since `DirTri D` is nonempty!
    · let M : Finset (Sym2 (DirTri D)) := C2.image pickE
      have hM_match : IsMatching H M := by
        refine ⟨fun e he => ?_, fun t => ?_⟩
        · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp he
          dsimp only [pickE]; rw [dite_eq_left hC]
          have hGFe := (hC2_edge C hC).choose_spec.1
          generalize (hC2_edge C hC).choose = e0 at hGFe ⊢
          induction e0 using Sym2.ind with | h a b =>
          exact SimpleGraph.mem_edgeFinset.mpr (hGF_le_H a b (SimpleGraph.mem_edgeFinset.mp hGFe))
        · have hsub : M.filter (fun e => t ∈ e) ⊆ {pickE (GF.connectedComponentMk t)} := fun e he => by
            obtain ⟨heM, hte⟩ := Finset.mem_filter.mp he
            obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp heM
            have hspec := (hC2_edge C hC).choose_spec.2
            have htC : t ∈ compVerts GF C := by dsimp only [pickE] at hte; rw [dite_eq_left hC] at hte; exact hspec t hte
            rw [Finset.mem_singleton, ← mem_compVerts.mp htC]
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
      have hM_card : M.card = C2.card := Finset.card_image_of_injOn fun C₁ h1 C₂ h2 heq => by
        dsimp only [pickE] at heq
        rw [dite_eq_left (Finset.mem_coe.mp h1), dite_eq_left (Finset.mem_coe.mp h2)] at heq
        have h1' := (hC2_edge C₁ (Finset.mem_coe.mp h1)).choose_spec.2
        have h2' := (hC2_edge C₂ (Finset.mem_coe.mp h2)).choose_spec.2
        generalize (hC2_edge C₁ (Finset.mem_coe.mp h1)).choose = e0 at heq h1'
        induction e0 using Sym2.ind with | h a _ =>
        exact (mem_compVerts.mp (h1' a (Sym2.mem_mk_left _ _))).symm.trans (mem_compVerts.mp (h2' a (heq ▸ Sym2.mem_mk_left _ _)))
      have hC2_le_mu : C2.card ≤ matchingNumber H := by
        rw [← hM_card]
        exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM_match.1, hM_match⟩)
      -- Connected component tree bound: `|compVerts GF C| ≤ |innerEdges GF (compVerts GF C)| + 1`!
      have hcomp_tree : ∀ C : GF.ConnectedComponent, (compVerts GF C).card ≤ (innerEdges GF (compVerts GF C)).card + 1 := fun C => by
        let K := compVerts GF C
        obtain ⟨r, hr⟩ := compVerts_nonempty GF C
        have hreach : ∀ t ∈ K, ∃ wp : GF.Walk r t, wp.IsPath := fun t ht => by
          obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact ((mem_compVerts.mp hr).trans (mem_compVerts.mp ht).symm)
          exact ⟨w.toPath.1, w.toPath.2⟩
        -- BFS-distance parent edge injection from `K.erase r` into `innerEdges GF K`!
        let dmin (z : DirTri D) : ℕ := sInf {d : ℕ | ∃ w : GF.Walk r z, w.length = d}
        have hpar' : ∀ t ∈ K.erase r, ∃ p ∈ K, GF.Adj p t ∧ dmin p < dmin t := fun t ht => by
          have htK : t ∈ K := Finset.mem_of_mem_erase ht
          have hne_r : t ≠ r := (Finset.mem_erase.mp ht).1
          have hne_s : {d : ℕ | ∃ w : GF.Walk r t, w.length = d}.Nonempty := ⟨(hreach t htK).choose.length, (hreach t htK).choose, rfl⟩
          obtain ⟨w, hwlen⟩ := Nat.sInf_mem hne_s
          cases hrev : w.reverse with
          | nil => exact absurd rfl hne_r
          | @cons _ p _ htp rest =>
            refine ⟨p, mem_compVerts.mpr ((adj_same_comp htp).symm.trans (mem_compVerts.mp htK)), htp.symm, ?_⟩
            have hle : dmin p ≤ rest.length := Nat.sInf_le ⟨rest.reverse, by simp⟩
            have hlen : rest.length + 1 = dmin t := by
              have := congrArg SimpleGraph.Walk.length hrev
              simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
              change w.length = dmin t at hwlen
              omega
            omega
        let parEdge (t : DirTri D) : Sym2 (DirTri D) :=
          if ht : t ∈ K.erase r then s((hpar' t ht).choose, t) else s(r, r)
        have hsub_e : (K.erase r).image parEdge ⊆ innerEdges GF K := fun e he => by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
          dsimp only [parEdge]; rw [dite_eq_left ht]
          obtain ⟨hpK, hpt, _⟩ := (hpar' t ht).choose_spec
          exact mem_innerEdges.mpr ⟨mem_edgeFinset_adj.mpr hpt, fun z hz => by
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> [exact hpK; exact Finset.mem_of_mem_erase ht]⟩
        have hinj : Set.InjOn parEdge (K.erase r : Set _) := fun t₁ ht1 t₂ ht2 heq => by
          have ht1' : t₁ ∈ K.erase r := Finset.mem_coe.mp ht1
          have ht2' : t₂ ∈ K.erase r := Finset.mem_coe.mp ht2
          dsimp only [parEdge] at heq; rw [dite_eq_left ht1', dite_eq_left ht2'] at heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
          · exact h
          · have d1 := (hpar' t₁ ht1').choose_spec.2.2
            have d2 := (hpar' t₂ ht2').choose_spec.2.2
            rw [h1] at d1; rw [← h2] at d2; omega
        have hc := (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub_e)
        have her := Finset.card_erase_add_one hr
        change (K.erase r).card + 1 = K.card at her
        change K.card ≤ (innerEdges GF K).card + 1
        omega
      have hsum_C2 : ∑ C ∈ C2, (compVerts GF C).card ≤ X2.card + C2.card := by
        have h1 : ∑ C ∈ C2, (compVerts GF C).card ≤ ∑ C ∈ C2, ((innerEdges GF (compVerts GF C)).card + 1) :=
          Finset.sum_le_sum fun C _ => hcomp_tree C
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
        have hd_e : Set.PairwiseDisjoint (C2 : Set _) (fun C => innerEdges GF (compVerts GF C)) :=
          fun C₁ _ C₂ _ hne' => Finset.disjoint_left.mpr fun e h1 h2 => by
            induction e using Sym2.ind with | h a _ =>
            exact Finset.disjoint_left.mp (compVerts_disjoint hne')
              ((mem_innerEdges.mp h1).2 a (Sym2.mem_mk_left _ _))
              ((mem_innerEdges.mp h2).2 a (Sym2.mem_mk_left _ _))
        have h2 : ∑ C ∈ C2, (innerEdges GF (compVerts GF C)).card ≤ GF.edgeFinset.card := by
          rw [← Finset.card_biUnion hd_e]
          refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ _ h => (mem_innerEdges.mp h).1)).trans ?_
          exact le_of_eq (congrArg Finset.card (Finset.ext fun e => by simp [SimpleGraph.mem_edgeFinset]))
        omega
      have hpart : C1 ∪ C2 = Finset.univ := by
        ext C; simp only [Finset.mem_union, C1, C2, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := (compVerts_nonempty GF C).card_pos; omega
      have hd12 : Disjoint C1 C2 := Finset.disjoint_left.mpr fun C h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have htot : Fintype.card (DirTri D) = ∑ C ∈ C1, (compVerts GF C).card + ∑ C ∈ C2, (compVerts GF C).card := by
        rw [← Finset.sum_union hd12, hpart]
        convert (sum_compVerts_card GF).symm
      change Fintype.card (DirTri D) - matchingNumber H ≤ tauC3 D
      omega

/-- **General Multiplicity-`≤ 2` `C₃`-Tuza (`2 * τ ≤ 3 * ν`, digons allowed):**
For every finite loopless digraph `D` in which every arc lies in at most `2` directed triangles,
`2 * tauC3 D ≤ 3 * nuC3 D` (delegated cleanly to
`DATG.Core.IndependentSets.triangleFree_subcubic_two_card_sub_matching_le_three_indep`). -/
theorem tuza_three_halves_multLeTwo (D : Digraph V) (hmult : MultLeTwo D) :
    2 * tauC3 D ≤ 3 * nuC3 D := by
  rw [tauC3_eq_card_sub_matchingNum_dual D hmult, nuC3_eq_indepNum_dual D]
  exact triangleFree_subcubic_two_card_sub_matching_le_three_indep (triangleAdjGraph D)
    (triangleAdjGraph_triangleFree_of_multLeTwo D hmult)
    (triangleAdjGraph_maxDeg_le_three D hmult)

/-- **Helium B6 Theorem 1.1 (Integer Oriented `C₃`-Tuza `3 / 2`):**
Backward-compatible specialization of `tuza_three_halves_multLeTwo` to oriented graphs. -/
theorem oriented_tuza_three_halves_multLeTwo (D : Digraph V)
    (_hOr : D.IsOriented) (hmult : MultLeTwo D) :
    2 * tauC3 D ≤ 3 * nuC3 D :=
  tuza_three_halves_multLeTwo D hmult

/-! ### Triangle-Boundary Parity, No Size-1 Boundary & Deficit-`≥ 3` Theorem -/

/-- Boundary arc set `B(S)` of a family `S` of directed triangles: arcs belonging to exactly `1`
triangle of `S`. -/
noncomputable def triBoundary (D : Digraph V) (S : Finset (DirTri D)) : Finset (Arc D) :=
  Finset.univ.filter fun e : Arc D => (S.filter fun t => triHasArc D t e).card = 1

/-- Internal shared arc set `I(S)` of a family `S` of directed triangles: arcs belonging to
exactly `2` triangles of `S`. -/
noncomputable def triInternal (D : Digraph V) (S : Finset (DirTri D)) : Finset (Arc D) :=
  Finset.univ.filter fun e : Arc D => (S.filter fun t => triHasArc D t e).card = 2

/-- Under `MultLeTwo D`, internal shared arcs of `S` are in exact bijection with edges of the
induced triangle-conflict graph `H[S]`. -/
theorem triInternal_card_eq_innerEdges (D : Digraph V) (hmult : MultLeTwo D)
    (S : Finset (DirTri D)) :
    (triInternal D S).card = (innerEdges (triangleAdjGraph D) S).card := by
  let H := triangleAdjGraph D
  have hpair_of_int : ∀ e ∈ triInternal D S,
      ∃ t₁ t₂ : DirTri D, t₁ ≠ t₂ ∧ S.filter (fun t => triHasArc D t e) = {t₁, t₂} := by
    intro e he
    exact Finset.card_eq_two.mp (Finset.mem_filter.mp he).2
  let toEdge : ∀ e, e ∈ triInternal D S → Sym2 (DirTri D) := fun e he =>
    s((hpair_of_int e he).choose, (hpair_of_int e he).choose_spec.choose)
  refine Finset.card_bij toEdge ?_ ?_ ?_
  · intro e he
    set t₁ := (hpair_of_int e he).choose
    set t₂ := (hpair_of_int e he).choose_spec.choose
    have hne : t₁ ≠ t₂ := (hpair_of_int e he).choose_spec.choose_spec.1
    have hset : S.filter (fun t => triHasArc D t e) = {t₁, t₂} :=
      (hpair_of_int e he).choose_spec.choose_spec.2
    have ht1 : t₁ ∈ S.filter (fun t => triHasArc D t e) := by rw [hset]; simp
    have ht2 : t₂ ∈ S.filter (fun t => triHasArc D t e) := by rw [hset]; simp
    obtain ⟨ht1S, ht1e⟩ := Finset.mem_filter.mp ht1
    obtain ⟨ht2S, ht2e⟩ := Finset.mem_filter.mp ht2
    refine mem_innerEdges.mpr ⟨mem_edgeFinset_adj.mpr ⟨hne, e, ht1e, ht2e⟩, fun z hz => ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  · intro e₁ h1 e₂ h2 heq
    set a₁ := (hpair_of_int e₁ h1).choose
    set b₁ := (hpair_of_int e₁ h1).choose_spec.choose
    set a₂ := (hpair_of_int e₂ h2).choose
    set b₂ := (hpair_of_int e₂ h2).choose_spec.choose
    have hne1 : a₁ ≠ b₁ := (hpair_of_int e₁ h1).choose_spec.choose_spec.1
    have hset1 : S.filter (fun t => triHasArc D t e₁) = {a₁, b₁} :=
      (hpair_of_int e₁ h1).choose_spec.choose_spec.2
    have hset2 : S.filter (fun t => triHasArc D t e₂) = {a₂, b₂} :=
      (hpair_of_int e₂ h2).choose_spec.choose_spec.2
    have ha1e : triHasArc D a₁ e₁ := (Finset.mem_filter.mp (by rw [hset1]; simp : a₁ ∈ S.filter (fun t => triHasArc D t e₁))).2
    have hb1e : triHasArc D b₁ e₁ := (Finset.mem_filter.mp (by rw [hset1]; simp : b₁ ∈ S.filter (fun t => triHasArc D t e₁))).2
    have ha2e : triHasArc D a₂ e₂ := (Finset.mem_filter.mp (by rw [hset2]; simp : a₂ ∈ S.filter (fun t => triHasArc D t e₂))).2
    have hb2e : triHasArc D b₂ e₂ := (Finset.mem_filter.mp (by rw [hset2]; simp : b₂ ∈ S.filter (fun t => triHasArc D t e₂))).2
    by_contra hne_e
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' : a₁ = a₂ := ha
      have hb' : b₁ = b₂ := hb
      exact hne1 (dirTri_unique_of_two_arcs_general hne_e ha1e (ha' ▸ ha2e) hb1e (hb' ▸ hb2e))
    · have ha' : a₁ = b₂ := ha
      have hb' : b₁ = a₂ := hb
      exact hne1 (dirTri_unique_of_two_arcs_general hne_e ha1e (ha' ▸ hb2e) hb1e (hb' ▸ ha2e))
  · intro f hf
    obtain ⟨hfH, hfS⟩ := mem_innerEdges.mp hf
    induction f using Sym2.ind with | h u v =>
    obtain ⟨huv, e, hue, hve⟩ := mem_edgeFinset_adj.mp hfH
    have huS : u ∈ S := hfS u (Sym2.mem_mk_left _ _)
    have hvS : v ∈ S := hfS v (Sym2.mem_mk_right _ _)
    have hsub2 : ({u, v} : Finset (DirTri D)) ⊆ S.filter (fun t => triHasArc D t e) := fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨huS, hue⟩
      · exact Finset.mem_filter.mpr ⟨hvS, hve⟩
    have hcard_le : (S.filter fun t => triHasArc D t e).card ≤ 2 :=
      (Finset.card_le_card fun t ht => mem_trisContaining.mpr (Finset.mem_filter.mp ht).2).trans (hmult e)
    have hcard_ge : 2 ≤ (S.filter fun t => triHasArc D t e).card := by
      rw [← Finset.card_pair huv]; exact Finset.card_le_card hsub2
    have hcard_eq : (S.filter fun t => triHasArc D t e).card = 2 := le_antisymm hcard_le hcard_ge
    have heI : e ∈ triInternal D S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_eq⟩
    refine ⟨e, heI, ?_⟩
    have hset := (hpair_of_int e heI).choose_spec.choose_spec.2
    have hpair_eq : ({u, v} : Finset (DirTri D)) =
        {(hpair_of_int e heI).choose, (hpair_of_int e heI).choose_spec.choose} := by
      rw [← hset]
      exact Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard_eq, Finset.card_pair huv])
    have hu_in : u ∈ ({(hpair_of_int e heI).choose, (hpair_of_int e heI).choose_spec.choose} : Finset _) :=
      hpair_eq ▸ by simp
    have hv_in : v ∈ ({(hpair_of_int e heI).choose, (hpair_of_int e heI).choose_spec.choose} : Finset _) :=
      hpair_eq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
    rcases hu_in with h1 | h1 <;> rcases hv_in with h2 | h2
    · exact absurd (h1.trans h2.symm) huv
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
    · exact absurd (h1.trans h2.symm) huv

/-- **General Triangle-Boundary Identity:**
Under `MultLeTwo D`, for every subset `S` of directed triangles,
`|B(S)| + 2 * |E(H[S])| = 3 * |S|`. -/
theorem triBoundary_card_add_two_innerEdges (D : Digraph V) (hmult : MultLeTwo D)
    (S : Finset (DirTri D)) :
    (triBoundary D S).card + 2 * (innerEdges (triangleAdjGraph D) S).card = 3 * S.card := by
  have hdouble : ∑ e : Arc D, (S.filter fun t => triHasArc D t e).card = 3 * S.card := by
    calc ∑ e : Arc D, (S.filter fun t => triHasArc D t e).card
        = ∑ e : Arc D, ∑ t ∈ S, if triHasArc D t e then 1 else 0 :=
            Finset.sum_congr rfl fun e _ => by rw [Finset.card_filter]
      _ = ∑ t ∈ S, ∑ e : Arc D, if triHasArc D t e then 1 else 0 := Finset.sum_comm
      _ = ∑ t ∈ S, (triArcs D t).card :=
            Finset.sum_congr rfl fun t _ => by rw [← Finset.card_filter]; rfl
      _ = ∑ _t ∈ S, 3 := Finset.sum_congr rfl fun t _ => triArcs_card t
      _ = 3 * S.card := by simp [mul_comm]
  have hsplit : ∑ e : Arc D, (S.filter fun t => triHasArc D t e).card =
      (triBoundary D S).card + 2 * (triInternal D S).card := by
    have hpt : ∀ e : Arc D, (S.filter fun t => triHasArc D t e).card =
        (if e ∈ triBoundary D S then 1 else 0) + (if e ∈ triInternal D S then 2 else 0) := by
      intro e
      have hle2 : (S.filter fun t => triHasArc D t e).card ≤ 2 :=
        (Finset.card_le_card fun t ht => mem_trisContaining.mpr (Finset.mem_filter.mp ht).2).trans (hmult e)
      simp only [triBoundary, triInternal, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    calc ∑ e : Arc D, (S.filter fun t => triHasArc D t e).card
        = ∑ e : Arc D, ((if e ∈ triBoundary D S then 1 else 0) +
            (if e ∈ triInternal D S then 2 else 0)) := Finset.sum_congr rfl fun e _ => hpt e
      _ = (∑ e : Arc D, if e ∈ triBoundary D S then 1 else 0) +
            (∑ e : Arc D, if e ∈ triInternal D S then 2 else 0) := Finset.sum_add_distrib
      _ = (triBoundary D S).card + 2 * (triInternal D S).card := by
            rw [← Finset.card_filter, ← Finset.sum_filter]
            simp [mul_comm]
  rw [← triInternal_card_eq_innerEdges D hmult S, ← hsplit, hdouble]

/-- **General Triangle-Boundary Cardinality Formula:** `|B(S)| = 3|S| - 2|E(H[S])|`. -/
theorem triBoundary_card_eq (D : Digraph V) (hmult : MultLeTwo D) (S : Finset (DirTri D)) :
    (triBoundary D S).card = 3 * S.card - 2 * (innerEdges (triangleAdjGraph D) S).card := by
  have h := triBoundary_card_add_two_innerEdges D hmult S
  omega

/-- **Eulerian Boundary Parity Lemma:**
For any subset `S` of directed triangles under `MultLeTwo D` and every primal vertex `v : V`,
the out-degree and in-degree of `triBoundary D S` at `v` have the same parity (since every
directed triangle is Eulerian and every internal shared arc cancels modulo `2`). -/
theorem triBoundary_eulerian_parity (D : Digraph V) (hmult : MultLeTwo D)
    (S : Finset (DirTri D)) (v : V) :
    ((triBoundary D S).filter fun e => e.1.1 = v).card % 2 =
    ((triBoundary D S).filter fun e => e.1.2 = v).card % 2 := by
  have htri_bal : ∀ t : DirTri D,
      ((triArcs D t).filter fun e => e.1.1 = v).card =
      ((triArcs D t).filter fun e => e.1.2 = v).card := by
    intro t
    let e1 : Arc D := ⟨(t.1.1, t.1.2.1), t.2.1⟩
    let e2 : Arc D := ⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩
    let e3 : Arc D := ⟨(t.1.2.2, t.1.1), t.2.2.2.1⟩
    have ⟨h12, h23, h31⟩ := dirTri_verts_ne t
    have hne12 : e1 ≠ e2 := fun h => h12 (congrArg (fun a : Arc D => a.1.1) h)
    have hne13 : e1 ≠ e3 := fun h => h31.symm (congrArg (fun a : Arc D => a.1.1) h)
    have hne23 : e2 ≠ e3 := fun h => h23 (congrArg (fun a : Arc D => a.1.1) h)
    have hset : triArcs D t = {e1, e2, e3} := by
      ext e; simp only [triArcs, Finset.mem_filter, Finset.mem_univ, true_and, triHasArc,
        Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, e1, e2, e3]
    rw [hset]
    simp only [Finset.filter_insert, Finset.filter_singleton]
    by_cases hv1 : t.1.1 = v
    · subst hv1
      simp only [e1, e2, e3, ↓reduceIte, h12.symm, h31]
      simp
    · by_cases hv2 : t.1.2.1 = v
      · subst hv2
        simp only [e1, e2, e3, ↓reduceIte, h12, h23.symm]
        simp
      · by_cases hv3 : t.1.2.2 = v
        · subst hv3
          simp only [e1, e2, e3, ↓reduceIte, h23, h31.symm]
          simp
        · simp [e1, e2, e3, hv1, hv2, hv3]
  have hsum_dir : ∀ (P : Arc D → Prop),
      ∑ t ∈ S, ((triArcs D t).filter P).card =
        ((triBoundary D S).filter P).card + 2 * ((triInternal D S).filter P).card := by
    intro P
    calc ∑ t ∈ S, ((triArcs D t).filter P).card
        = ∑ t ∈ S, ∑ e : Arc D, if triHasArc D t e ∧ P e then 1 else 0 :=
            Finset.sum_congr rfl fun t _ => by
              rw [Finset.card_filter, ← Finset.sum_filter]
              calc ∑ i ∈ (triArcs D t).filter P, 1
                  = ∑ e ∈ Finset.univ.filter (fun e => triHasArc D t e ∧ P e), 1 := by
                      congr 1; ext e; simp [mem_triArcs]
                _ = ∑ e : Arc D, if triHasArc D t e ∧ P e then 1 else 0 := Finset.sum_filter _ _
      _ = ∑ e : Arc D, ∑ t ∈ S, if triHasArc D t e ∧ P e then 1 else 0 := Finset.sum_comm
      _ = ∑ e : Arc D, if P e then (S.filter fun t => triHasArc D t e).card else 0 :=
            Finset.sum_congr rfl fun e _ => by
              by_cases hP : P e
              · simp only [hP, and_true, ↓reduceIte, Finset.card_filter]
              · simp only [hP, and_false, ↓reduceIte, Finset.sum_const_zero]
      _ = ∑ e : Arc D,
            ((if e ∈ triBoundary D S ∧ P e then 1 else 0) +
             (if e ∈ triInternal D S ∧ P e then 2 else 0)) :=
            Finset.sum_congr rfl fun e _ => by
              have hle2 : (S.filter fun t => triHasArc D t e).card ≤ 2 :=
                (Finset.card_le_card fun t ht => mem_trisContaining.mpr (Finset.mem_filter.mp ht).2).trans (hmult e)
              simp only [triBoundary, triInternal, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hP : P e
              · simp only [hP, and_true, ↓reduceIte]; split_ifs <;> omega
              · simp only [hP, and_false, ↓reduceIte]
      _ = (∑ e : Arc D, if e ∈ triBoundary D S ∧ P e then 1 else 0) +
            (∑ e : Arc D, if e ∈ triInternal D S ∧ P e then 2 else 0) := Finset.sum_add_distrib
      _ = ((triBoundary D S).filter P).card + 2 * ((triInternal D S).filter P).card := by
            congr 1
            · rw [← Finset.sum_filter, show Finset.univ.filter (fun e => e ∈ triBoundary D S ∧ P e) =
                  (triBoundary D S).filter P by ext e; simp]
              simp
            · rw [← Finset.sum_filter, show Finset.univ.filter (fun e => e ∈ triInternal D S ∧ P e) =
                  (triInternal D S).filter P by ext e; simp]
              simp [mul_comm]
  have heq : ∑ t ∈ S, ((triArcs D t).filter fun e => e.1.1 = v).card =
      ∑ t ∈ S, ((triArcs D t).filter fun e => e.1.2 = v).card :=
    Finset.sum_congr rfl fun t _ => htri_bal t
  have h1 := hsum_dir (fun e => e.1.1 = v)
  have h2 := hsum_dir (fun e => e.1.2 = v)
  have h1' : ∑ t ∈ S, ((triArcs D t).filter fun e => e.1.1 = v).card =
      ((triBoundary D S).filter fun e => e.1.1 = v).card +
      2 * ((triInternal D S).filter fun e => e.1.1 = v).card := by convert h1
  have h2' : ∑ t ∈ S, ((triArcs D t).filter fun e => e.1.2 = v).card =
      ((triBoundary D S).filter fun e => e.1.2 = v).card +
      2 * ((triInternal D S).filter fun e => e.1.2 = v).card := by convert h2
  omega

/-- **No Size-1 Triangle Boundary:**
In any finite loopless digraph `D` satisfying `MultLeTwo D` (even with digons!), NO subset `S`
of directed triangles has a boundary of size `1`. -/
theorem triBoundary_card_ne_one (D : Digraph V) (hmult : MultLeTwo D)
    (S : Finset (DirTri D)) :
    (triBoundary D S).card ≠ 1 := by
  intro h1
  obtain ⟨e, heq⟩ := Finset.card_eq_one.mp h1
  have hne : e.1.1 ≠ e.1.2 := fun h => D.loopless _ (h ▸ e.2)
  have hpar := triBoundary_eulerian_parity D hmult S e.1.1
  rw [heq] at hpar
  simp [Finset.filter_singleton, hne.symm] at hpar

/-- **No Size-2 Triangle Boundary for Oriented Graphs:**
In any finite oriented graph `D` satisfying `MultLeTwo D`, NO subset `S` of directed triangles
has a boundary of size `2` (a 2-arc Eulerian boundary must form a digon). -/
theorem triBoundary_card_ne_two_of_isOriented (D : Digraph V) (hOr : D.IsOriented)
    (hmult : MultLeTwo D) (S : Finset (DirTri D)) :
    (triBoundary D S).card ≠ 2 := by
  intro h2
  obtain ⟨e₁, e₂, hne, heq⟩ := Finset.card_eq_two.mp h2
  have hloop1 : e₁.1.1 ≠ e₁.1.2 := fun h => D.loopless _ (h ▸ e₁.2)
  have hpar1 := triBoundary_eulerian_parity D hmult S e₁.1.1
  have hpar2 := triBoundary_eulerian_parity D hmult S e₁.1.2
  rw [heq] at hpar1 hpar2
  -- At `e₁.1.1`, `e₁` contributes `1` to out-degree and `0` to in-degree, so `e₂` must enter or leave `e₁.1.1`.
  have hsrc_hit : e₂.1.1 = e₁.1.1 ∨ e₂.1.2 = e₁.1.1 := by
    by_contra hno; push Not at hno
    simp [Finset.filter_insert, Finset.filter_singleton, hloop1.symm, hno.1, hno.2] at hpar1
  have htgt_hit : e₂.1.1 = e₁.1.2 ∨ e₂.1.2 = e₁.1.2 := by
    by_contra hno; push Not at hno
    simp [Finset.filter_insert, Finset.filter_singleton, hloop1, hno.1, hno.2] at hpar2
  rcases hsrc_hit with hs | hs <;> rcases htgt_hit with ht | ht
  · exact hloop1 (hs.symm.trans ht)
  · exact hne (Subtype.ext (Prod.ext hs.symm ht.symm))
  · exact hOr e₁.1.1 e₁.1.2 e₁.2 (by have h := e₂.2; rwa [ht, hs] at h)
  · exact hloop1 (hs.symm.trans ht)

/-- **Odd-Subset Deficit-`≥ 3` Property:**
Under `MultLeTwo D` (even with digons!), every odd-sized family `S` of directed triangles has
boundary size at least `3`, hence `3 + 2 * |E(H[S])| ≤ 3 * |S|`. -/
theorem triangleAdjGraph_odd_deficit_ge_three (D : Digraph V) (hmult : MultLeTwo D)
    (S : Finset (DirTri D)) (hodd : Odd S.card) :
    3 + 2 * (innerEdges (triangleAdjGraph D) S).card ≤ 3 * S.card := by
  have hid := triBoundary_card_add_two_innerEdges D hmult S
  have hne1 := triBoundary_card_ne_one D hmult S
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Exact-`2`-regularity hypothesis (`Helium B6 Thm 1.1(2)`): every arc of `D` belongs to either
`0` or `2` directed triangles. -/
def ExactTwoReg (D : Digraph V) : Prop :=
  ∀ e : Arc D, (trisContaining D e).card = 0 ∨ (trisContaining D e).card = 2

omit [DecidableEq V] in
lemma multLeTwo_of_exactTwoReg {D : Digraph V} (hreg : ExactTwoReg D) : MultLeTwo D := fun e => by
  rcases hreg e with h0 | h2 <;> omega

/-- Under `ExactTwoReg D` (digons allowed!), `triangleAdjGraph D` is 3-regular. -/
theorem triangleAdjGraph_degree_eq_three_of_exactTwoReg_general (D : Digraph V)
    (hreg : ExactTwoReg D) :
    ∀ t : DirTri D, (triangleAdjGraph D).degree t = 3 := by
  intro t
  have hle3 : (triangleAdjGraph D).degree t ≤ 3 :=
    triangleAdjGraph_maxDeg_le_three D (multLeTwo_of_exactTwoReg hreg) t
  have hge3 : 3 ≤ (triangleAdjGraph D).degree t := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hother : ∀ e ∈ triArcs D t, ∃ t' : DirTri D, t' ≠ t ∧ triHasArc D t' e := by
      intro e he
      have ht_mem : t ∈ trisContaining D e := mem_trisContaining.mpr (mem_triArcs.mp he)
      have hcard2 : (trisContaining D e).card = 2 := by
        rcases hreg e with h0 | h2
        · exfalso
          have hpos : 0 < (trisContaining D e).card := Finset.card_pos.mpr ⟨t, ht_mem⟩
          omega
        · exact h2
      have hcard_er : ((trisContaining D e).erase t).card = 1 := by
        rw [Finset.card_erase_of_mem ht_mem, hcard2]
      obtain ⟨t', ht'⟩ := Finset.card_pos.mp (by omega : 0 < ((trisContaining D e).erase t).card)
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ht'
      exact ⟨t', hne, mem_trisContaining.mp hmem⟩
    let f : Arc D → DirTri D := fun e => if h : e ∈ triArcs D t then (hother e h).choose else t
    calc 3 = (triArcs D t).card := (triArcs_card t).symm
      _ ≤ ((triangleAdjGraph D).neighborFinset t).card := by
          refine Finset.card_le_card_of_injOn f (fun e he => ?_) (fun e₁ he₁ e₂ he₂ heq => ?_)
          · have he' : e ∈ triArcs D t := he
            dsimp only [f]; rw [dite_eq_left he']
            obtain ⟨hne, hhas⟩ := (hother e he').choose_spec
            exact (SimpleGraph.mem_neighborFinset (triangleAdjGraph D) t _).mpr
              ⟨hne.symm, e, mem_triArcs.mp he', hhas⟩
          · have he₁' : e₁ ∈ triArcs D t := he₁
            have he₂' : e₂ ∈ triArcs D t := he₂
            dsimp only [f] at heq; rw [dite_eq_left he₁', dite_eq_left he₂'] at heq
            by_contra hne_e
            obtain ⟨hne1, hhas1⟩ := (hother e₁ he₁').choose_spec
            obtain ⟨_, hhas2⟩ := (hother e₂ he₂').choose_spec
            rw [← heq] at hhas2
            exact hne1 (dirTri_unique_of_two_arcs_general hne_e hhas1 hhas2
              (mem_triArcs.mp he₁') (mem_triArcs.mp he₂'))
  omega

/-- Under `IsOriented` and `ExactTwoReg D`, `triangleAdjGraph D` is 3-regular
(backward-compatible alias of `triangleAdjGraph_degree_eq_three_of_exactTwoReg_general`). -/
theorem triangleAdjGraph_degree_eq_three_of_exactTwoReg (D : Digraph V)
    (_hOr : D.IsOriented) (hreg : ExactTwoReg D) :
    ∀ t : DirTri D, (triangleAdjGraph D).degree t = 3 :=
  triangleAdjGraph_degree_eq_three_of_exactTwoReg_general D hreg

/-- Under `ExactTwoReg D`, the cut-edge set of `S` in `triangleAdjGraph D` is in exact bijection
with `triBoundary D S`! -/
theorem cutEdges_card_eq_triBoundary_of_exactTwoReg (D : Digraph V) (hreg : ExactTwoReg D)
    (S : Finset (DirTri D)) :
    (cutEdges (triangleAdjGraph D) S).card = (triBoundary D S).card := by
  have hmult := multLeTwo_of_exactTwoReg hreg
  have hhand := sum_incident_eq_two_inner_add_cut (triangleAdjGraph D) S (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hhand
  have h3reg := triangleAdjGraph_degree_eq_three_of_exactTwoReg_general D hreg
  have hlhs : ∑ t ∈ S, (incidentEdges (triangleAdjGraph D) t).card = 3 * S.card := by
    calc ∑ t ∈ S, (incidentEdges (triangleAdjGraph D) t).card
        = ∑ _t ∈ S, 3 := Finset.sum_congr rfl fun t _ => by
            rw [incidentEdges, card_filter_eq_degree_of_edgeSet rfl t, h3reg t]
      _ = 3 * S.card := by simp [mul_comm]
  have hid := triBoundary_card_add_two_innerEdges D hmult S
  omega

/-- **Automatic Bridgelessness of `ExactTwoReg` Conflict Graphs:**
For EVERY finite loopless digraph `D` satisfying `ExactTwoReg D` (digons allowed!),
`triangleAdjGraph D` is AUTOMATICALLY bridgeless (no external `hnob` hypothesis needed!). -/
theorem triangleAdjGraph_isBridgeless_of_exactTwoReg (D : Digraph V) (hreg : ExactTwoReg D) :
    ∀ e ∈ (triangleAdjGraph D).edgeSet, ¬(triangleAdjGraph D).IsBridge e := by
  rw [isBridgeless_iff_cutEdges_card_ne_one]
  intro S
  rw [cutEdges_card_eq_triBoundary_of_exactTwoReg D hreg S]
  exact triBoundary_card_ne_one D (multLeTwo_of_exactTwoReg hreg) S

/-- **Unconditional Exact-2-Regular `C₃`-Tuza `5 * τ ≤ 7 * ν` (ZERO bridgelessness, digons allowed!):**
For every finite loopless digraph `D` in which every arc lies in `0` or `2` directed triangles,
triangle-boundary parity automatically rules out bridges in `triangleAdjGraph D`, so Petersen's
Theorem + Staton's `5 / 14` Theorem unconditionally force **`5 * tauC3 D ≤ 7 * nuC3 D`**! -/
theorem tuza_seven_fifths_exactTwoReg (D : Digraph V) (hreg : ExactTwoReg D) :
    5 * tauC3 D ≤ 7 * nuC3 D := by
  have hmult := multLeTwo_of_exactTwoReg hreg
  rw [tauC3_eq_card_sub_matchingNum_dual D hmult, nuC3_eq_indepNum_dual D]
  exact triangleFree_bridgeless_cubic_five_sub_le_seven_indep (triangleAdjGraph D)
    (triangleAdjGraph_triangleFree_of_multLeTwo D hmult)
    (triangleAdjGraph_degree_eq_three_of_exactTwoReg_general D hreg)
    (triangleAdjGraph_isBridgeless_of_exactTwoReg D hreg)

/-- **Unconditional Exact-2-Regular Oriented `C₃`-Tuza `5 * τ ≤ 7 * ν` (NO bridgelessness `hnob`!):**
Specialization of `tuza_seven_fifths_exactTwoReg` to oriented graphs. -/
theorem oriented_tuza_seven_fifths_exactTwoReg (D : Digraph V)
    (_hOr : D.IsOriented) (hreg : ExactTwoReg D) :
    5 * tauC3 D ≤ 7 * nuC3 D :=
  tuza_seven_fifths_exactTwoReg D hreg

/-- **Helium B6 Theorem 1.1(2) (Bridgeless Cubic Dual Form):**
Whenever `MultLeTwo D` holds and the triangle-adjacency graph `triangleAdjGraph D` is 3-regular
and bridgeless, combining **Petersen's Theorem (1891)** with **Staton's `5 / 14` Theorem** yields
**`5 * tauC3 D ≤ 7 * nuC3 D`**! -/
theorem oriented_tuza_seven_fifths_bridgeless_cubic_dual (D : Digraph V)
    (_hOr : D.IsOriented) (hmult : MultLeTwo D)
    (hreg : ∀ t : DirTri D, (triangleAdjGraph D).degree t = 3)
    (hnob : ∀ e ∈ (triangleAdjGraph D).edgeSet, ¬(triangleAdjGraph D).IsBridge e) :
    5 * tauC3 D ≤ 7 * nuC3 D := by
  rw [tauC3_eq_card_sub_matchingNum_dual D hmult, nuC3_eq_indepNum_dual D]
  exact triangleFree_bridgeless_cubic_five_sub_le_seven_indep (triangleAdjGraph D)
    (triangleAdjGraph_triangleFree_of_multLeTwo D hmult) hreg hnob

/-- **Helium B6 Theorem 1.1(2) (Backward-Compatible Bridgeless Exact-2-Regular Wrapper):**
Now a 1-line corollary of the unconditional `tuza_seven_fifths_exactTwoReg` (`hnob` unused). -/
theorem oriented_tuza_seven_fifths_bridgeless_exactTwoReg (D : Digraph V)
    (_hOr : D.IsOriented) (hreg : ExactTwoReg D)
    (_hnob : ∀ e ∈ (triangleAdjGraph D).edgeSet, ¬(triangleAdjGraph D).IsBridge e) :
    5 * tauC3 D ≤ 7 * nuC3 D :=
  tuza_seven_fifths_exactTwoReg D hreg

/-! ### Pentagon Theorem (`7 * τ ≤ 10 * ν + t`) & `C₅`-Free `7 / 10` Specialization -/

/-- **Pentagon Theorem (`7 * τ_{C₃} ≤ 10 * ν_{C₃} + t`):**
For EVERY finite loopless digraph `D` satisfying `MultLeTwo D` (arbitrary private arcs, digons
allowed!), there exists a family `Cs` of pairwise vertex-disjoint and pairwise nonadjacent induced
5-cycles (`C₅`) in the triangle-conflict graph `triangleAdjGraph D` such that
**`7 * tauC3 D ≤ 10 * nuC3 D + Cs.card`**!
Combining Heckman–Thomas's deficit bound (`13n ≤ 28α + 2e`) with triangle-boundary parity
(`|B(S)| ≥ 3` for odd `|S|`) isolates `C₅` as the UNIQUE odd obstruction below `10 / 7`. -/
theorem tuza_seven_tenths_add_pentagons (D : Digraph V) (hmult : MultLeTwo D) :
    ∃ Cs : Finset (Finset (DirTri D)),
      (∀ S ∈ Cs, Nonempty ((triangleAdjGraph D).induce (S : Set (DirTri D)) ≃g cycleGraph5)) ∧
      (∀ S₁ ∈ Cs, ∀ S₂ ∈ Cs, S₁ ≠ S₂ →
        Disjoint S₁ S₂ ∧ ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ (triangleAdjGraph D).Adj u v) ∧
      7 * tauC3 D ≤ 10 * nuC3 D + Cs.card := by
  rw [tauC3_eq_card_sub_matchingNum_dual D hmult, nuC3_eq_indepNum_dual D]
  exact triangleFree_subcubic_noDeficitOne_seven_sub_le_ten_indep_add_c5 (triangleAdjGraph D)
    (triangleAdjGraph_triangleFree_of_multLeTwo D hmult)
    (triangleAdjGraph_maxDeg_le_three D hmult)
    (fun S hodd _ => triangleAdjGraph_odd_deficit_ge_three D hmult S hodd)

/-- **`C₅`-Free Multiplicity-`≤ 2` `C₃`-Tuza (`7 * τ_{C₃} ≤ 10 * ν_{C₃}`):**
Whenever `MultLeTwo D` holds and the triangle-conflict graph `triangleAdjGraph D` contains no
induced `5`-cycle (arbitrary private arcs, digons allowed!), **`7 * tauC3 D ≤ 10 * nuC3 D`**. -/
theorem tuza_seven_tenths_of_c5Free (D : Digraph V) (hmult : MultLeTwo D)
    (hnoC5 : ∀ S : Finset (DirTri D),
      IsEmpty ((triangleAdjGraph D).induce (S : Set (DirTri D)) ≃g cycleGraph5)) :
    7 * tauC3 D ≤ 10 * nuC3 D := by
  rw [tauC3_eq_card_sub_matchingNum_dual D hmult, nuC3_eq_indepNum_dual D]
  exact triangleFree_subcubic_noDeficitOne_noC5_seven_sub_le_ten_indep (triangleAdjGraph D)
    (triangleAdjGraph_triangleFree_of_multLeTwo D hmult)
    (triangleAdjGraph_maxDeg_le_three D hmult)
    (fun S hodd _ => triangleAdjGraph_odd_deficit_ge_three D hmult S hodd)
    hnoC5

/-- **General Fractional `C₃`-Tuza `7 / 5` (digons allowed):**
For every finite loopless digraph `D` in which every arc lies in at most `2` directed triangles,
**`5 * tauStarC3 D ≤ 7 * nuC3 D`**. -/
theorem tuza_frac_seven_fifths_multLeTwo (D : Digraph V) (hmult : MultLeTwo D) :
    5 * tauStarC3 D ≤ 7 * (nuC3 D : ℝ) := by
  let H := triangleAdjGraph D
  have hdeg : ∀ t : DirTri D, H.degree t ≤ 3 := triangleAdjGraph_maxDeg_le_three D hmult
  have htf : H.CliqueFree 3 := triangleAdjGraph_triangleFree_of_multLeTwo D hmult
  have hduality : tauStarC3 D = nuStar (c3Matrix D) (fun _ => 1) (fun _ => 1) :=
    lp_packing_covering_duality (fun t e => by dsimp only [c3Matrix]; split_ifs <;> omega)
      (fun _ => 1) (fun _ => 1) (fun t _ => by
        obtain ⟨e, he⟩ := c3Matrix_row_nonempty D t; exact ⟨e, by omega⟩)
  rw [hduality, nuC3_eq_indepNum_dual D]
  -- Construct bipartite double cover `B` on `DirTri D ⊕ DirTri D` and apply `bipartite_konig_duality`.
  let B : SimpleGraph (DirTri D ⊕ DirTri D) := {
    Adj := fun x y => match x, y with
      | Sum.inl u, Sum.inr v => H.Adj u v
      | Sum.inr u, Sum.inl v => H.Adj u v
      | _, _ => False
    symm := ⟨fun x y h => by cases x <;> cases y <;> first | exact h.symm | exact False.elim h⟩
    loopless := ⟨fun x h => by cases x <;> exact h⟩
  }
  let side : DirTri D ⊕ DirTri D → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have hside : ∀ x y, B.Adj x y → side x ≠ side y := fun x y h => by
    cases x <;> cases y <;> simp [side, B] at h ⊢
  obtain ⟨C, M, hC_cov, hM_match, hCM_eq⟩ := bipartite_konig_duality side hside
  let C₁ : Finset (DirTri D) := Finset.univ.filter fun u => Sum.inl u ∈ C
  let C₂ : Finset (DirTri D) := Finset.univ.filter fun v => Sum.inr v ∈ C
  have hC_card : C₁.card + C₂.card = C.card := by
    have h1 : (C₁.image (Sum.inl : DirTri D → DirTri D ⊕ DirTri D)).card = C₁.card := Finset.card_image_of_injective _ Sum.inl_injective
    have h2 : (C₂.image (Sum.inr : DirTri D → DirTri D ⊕ DirTri D)).card = C₂.card := Finset.card_image_of_injective _ Sum.inr_injective
    have hd : Disjoint (C₁.image (Sum.inl : DirTri D → DirTri D ⊕ DirTri D)) (C₂.image (Sum.inr : DirTri D → DirTri D ⊕ DirTri D)) :=
      Finset.disjoint_left.mpr fun z ha hb => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hb; cases heq
    have hu : C₁.image (Sum.inl : DirTri D → DirTri D ⊕ DirTri D) ∪ C₂.image (Sum.inr : DirTri D → DirTri D ⊕ DirTri D) = C := by
      ext z; cases z with
      | inl u => simp [C₁]
      | inr v => simp [C₂]
    rw [← h1, ← h2, ← Finset.card_union_of_disjoint hd, hu]
  let I₁ : Finset (DirTri D) := C₁ᶜ ∩ C₂ᶜ
  let I₂ : Finset (DirTri D) := C₁ᶜ ∪ C₂ᶜ
  let S : Finset (DirTri D) := I₂ \ I₁
  have hI1_ind : ∀ u ∈ I₁, ∀ v ∈ I₁, ¬ H.Adj u v := fun u hu v hv hadj => by
    have he : s(Sum.inl u, Sum.inr v) ∈ B.edgeFinset := mem_edgeFinset_adj.mpr hadj
    obtain ⟨z, hzC, hze⟩ := hC_cov _ he
    rcases Sym2.mem_iff.mp hze with rfl | rfl
    · exact (Finset.mem_compl.mp (Finset.mem_inter.mp hu).1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzC⟩)
    · exact (Finset.mem_compl.mp (Finset.mem_inter.mp hv).2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzC⟩)
  have hno_I1S : ∀ u ∈ I₁, ∀ v ∈ S, ¬ H.Adj u v := fun u hu v hv hadj => by
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hv).1 with hv1 | hv2
    · have he : s(Sum.inr u, Sum.inl v) ∈ B.edgeFinset := mem_edgeFinset_adj.mpr hadj
      obtain ⟨z, hzC, hze⟩ := hC_cov _ he
      rcases Sym2.mem_iff.mp hze with rfl | rfl
      · exact (Finset.mem_compl.mp (Finset.mem_inter.mp hu).2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzC⟩)
      · exact (Finset.mem_compl.mp hv1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzC⟩)
    · have he : s(Sum.inl u, Sum.inr v) ∈ B.edgeFinset := mem_edgeFinset_adj.mpr hadj
      obtain ⟨z, hzC, hze⟩ := hC_cov _ he
      rcases Sym2.mem_iff.mp hze with rfl | rfl
      · exact (Finset.mem_compl.mp (Finset.mem_inter.mp hu).1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzC⟩)
      · exact (Finset.mem_compl.mp hv2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzC⟩)
  let HS : SimpleGraph {t : DirTri D // t ∈ S} := {
    Adj := fun a b => H.Adj a.1 b.1
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun a h => H.loopless.irrefl _ h⟩
  }
  have htfS : HS.CliqueFree 3 := fun s hs => by
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact htf {a.1, b.1, c.1} (SimpleGraph.is3Clique_iff.mpr ⟨a.1, b.1, c.1, hab, hac, hbc, rfl⟩)
  have hdegS : ∀ a, HS.degree a ≤ 3 := fun a => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree (G := HS)]
    calc (HS.neighborFinset a).card
        ≤ (H.neighborFinset a.1).card := Finset.card_le_card_of_injOn Subtype.val
            (fun b hb => (SimpleGraph.mem_neighborFinset H _ _).mpr ((SimpleGraph.mem_neighborFinset HS _ _).mp hb))
            (fun _ _ _ _ h => Subtype.ext h)
      _ = H.degree a.1 := by convert SimpleGraph.card_neighborFinset_eq_degree (G := H) a.1
      _ ≤ 3 := hdeg a.1
  have hstatS : 5 * S.card ≤ 14 * indepNum HS := by
    have := staton_subcubic_triangleFree_indep HS htfS hdegS; rwa [Fintype.card_coe] at this
  obtain ⟨JS, hJSind, hJScard⟩ := exists_maxIndep HS
  let IS : Finset (DirTri D) := JS.image Subtype.val
  have hIS_sub : IS ⊆ S := fun t ht => by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht; exact a.2
  have hIS_card : IS.card = indepNum HS := (Finset.card_image_of_injective _ Subtype.val_injective).trans hJScard
  have hd_I1IS : Disjoint I₁ IS := Finset.disjoint_left.mpr fun t h1 h2 => (Finset.mem_sdiff.mp (hIS_sub h2)).2 h1
  have hI_tot : I₁.card + indepNum HS ≤ indepNum H := by
    rw [← hIS_card, ← Finset.card_union_of_disjoint hd_I1IS]
    refine card_le_indepNum fun a ha b hb hadj => ?_
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact hI1_ind a ha b hb hadj
    · exact hno_I1S a ha b (hIS_sub hb) hadj
    · exact hno_I1S b hb a (hIS_sub ha) hadj.symm
    · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      exact hJSind a' ha' b' hb' hadj
  have h2I1S : 2 * I₁.card + S.card + C.card = 2 * Fintype.card (DirTri D) := by
    have h1 : I₂.card + I₁.card = C₁ᶜ.card + C₂ᶜ.card := Finset.card_union_add_card_inter C₁ᶜ C₂ᶜ
    have h2 : S.card + I₁.card = I₂.card := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left.trans Finset.subset_union_left)
    have hle1 : C₁.card ≤ Fintype.card (DirTri D) := Finset.card_le_univ C₁
    have hle2 : C₂.card ≤ Fintype.card (DirTri D) := Finset.card_le_univ C₂
    have hc1 := Finset.card_compl C₁
    have hc2 := Finset.card_compl C₂
    omega
  -- Now bound `5 * ∑ y ≤ 7 * indepNum H` for every feasible fractional packing `y`!
  have hbound : ∀ v : ℝ, v ∈ {v : ℝ | ∃ y : DirTri D → ℝ,
      IsFracPacking (c3Matrix D) (fun _ => 1) y ∧ ∑ t, ((1 : ℕ) : ℝ) * y t = v} →
      v ≤ (7 : ℝ) / 5 * (indepNum H : ℝ) := by
    rintro v ⟨y, hy, rfl⟩
    simp only [Nat.cast_one, one_mul]
    have hy_le1 : ∀ t : DirTri D, y t ≤ 1 := fun t => by
      obtain ⟨e, he⟩ := c3Matrix_row_nonempty D t
      have h1 : ∑ r : DirTri D, (c3Matrix D r e : ℝ) * y r ≤ 1 := by simpa using hy.2 e
      have hs : y t ≤ ∑ t' : DirTri D, (c3Matrix D t' e : ℝ) * y t' := by
        calc y t = (c3Matrix D t e : ℝ) * y t := by rw [he]; simp
          _ ≤ ∑ t' : DirTri D, (c3Matrix D t' e : ℝ) * y t' :=
              Finset.single_le_sum (f := fun t' : DirTri D => (c3Matrix D t' e : ℝ) * y t')
                (fun t' _ => mul_nonneg (by dsimp only [c3Matrix]; split_ifs <;> norm_num) (hy.1 t')) (Finset.mem_univ t)
      linarith
    have hy_edge : ∀ u v : DirTri D, H.Adj u v → y u + y v ≤ 1 := fun u v ⟨hne, e, h1, h2⟩ => by
      have hp : ∑ r : DirTri D, (c3Matrix D r e : ℝ) * y r ≤ 1 := by simpa using hy.2 e
      have hpair : (c3Matrix D u e : ℝ) * y u + (c3Matrix D v e : ℝ) * y v ≤
          ∑ t : DirTri D, (c3Matrix D t e : ℝ) * y t := by
        rw [← Finset.sum_pair (f := fun t : DirTri D => (c3Matrix D t e : ℝ) * y t) hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun t _ _ => mul_nonneg (by dsimp only [c3Matrix]; split_ifs <;> norm_num) (hy.1 t)
      have hm1 : c3Matrix D u e = 1 := by simp [c3Matrix, h1]
      have hm2 : c3Matrix D v e = 1 := by simp [c3Matrix, h2]
      rw [hm1, hm2] at hpair; norm_num at hpair; linarith
    let w : DirTri D ⊕ DirTri D → ℝ := Sum.elim y y
    have hw_le1 : ∀ x, w x ≤ 1 := fun x => by cases x <;> exact hy_le1 _
    have hw_edge : ∀ e ∈ M, ∑ x ∈ Finset.univ.filter (fun x => x ∈ e), w x ≤ 1 := fun e he => by
      have hBe := hM_match.1 he
      induction e using Sym2.ind with | h a b =>
      have hab : B.Adj a b := mem_edgeFinset_adj.mp hBe
      have hne : a ≠ b := B.ne_of_adj hab
      have hset : Finset.univ.filter (fun x => x ∈ s(a, b)) = {a, b} := by
        ext x; simp [Sym2.mem_iff]
      rw [hset, Finset.sum_pair hne]
      cases a <;> cases b <;> first | exact False.elim hab | exact hy_edge _ _ hab
    have hsum_cov : ∑ x ∈ coveredVerts M, w x ≤ (M.card : ℝ) := by
      have hpart : M.biUnion (fun e => Finset.univ.filter (fun x => x ∈ e)) = coveredVerts M := by
        ext x; simp [coveredVerts, IsCovered]
      have hd : Set.PairwiseDisjoint (M : Set (Sym2 (DirTri D ⊕ DirTri D))) (fun e => Finset.univ.filter (fun x => x ∈ e)) :=
        fun e₁ h1 e₂ h2 hne => Finset.disjoint_left.mpr fun x hx1 hx2 => by
          have h1' : e₁ ∈ M.filter (fun e => x ∈ e) := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp h1, (Finset.mem_filter.mp hx1).2⟩
          have h2' : e₂ ∈ M.filter (fun e => x ∈ e) := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp h2, (Finset.mem_filter.mp hx2).2⟩
          have hc := hM_match.2 x
          have := (Finset.card_pair hne).symm.le.trans (Finset.card_le_card (show ({e₁, e₂} : Finset _) ⊆ M.filter (fun e => x ∈ e) from fun e he => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl <;> assumption))
          omega
      rw [← hpart, Finset.sum_biUnion hd]
      calc ∑ e ∈ M, ∑ x ∈ Finset.univ.filter (fun x => x ∈ e), w x
          ≤ ∑ _e ∈ M, (1 : ℝ) := Finset.sum_le_sum hw_edge
        _ = (M.card : ℝ) := by simp
    have hsum_uncov : ∑ x ∈ (coveredVerts M)ᶜ, w x ≤ ((coveredVerts M)ᶜ.card : ℝ) := by
      calc ∑ x ∈ (coveredVerts M)ᶜ, w x ≤ ∑ _x ∈ (coveredVerts M)ᶜ, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => hw_le1 x
        _ = ((coveredVerts M)ᶜ.card : ℝ) := by simp
    have htot_w : ∑ x : DirTri D ⊕ DirTri D, w x = 2 * ∑ t : DirTri D, y t := by
      rw [Fintype.sum_sum_type]; simp [w]; ring
    have hcov_card : (coveredVerts M).card = 2 * M.card := hM_match.card_coveredVerts
    have huncov_card : (coveredVerts M)ᶜ.card + 2 * M.card = 2 * Fintype.card (DirTri D) := by
      have hle : (coveredVerts M).card ≤ 2 * Fintype.card (DirTri D) := by
        simpa [Fintype.card_sum, two_mul] using Finset.card_le_univ (coveredVerts M)
      have hcpl := Finset.card_compl (coveredVerts M)
      simp only [Fintype.card_sum] at hcpl
      omega
    have h2y_le : 2 * ∑ t : DirTri D, y t ≤ 2 * (I₁.card : ℝ) + (S.card : ℝ) := by
      have hsplit := Finset.sum_add_sum_compl (coveredVerts M) w
      have hnat : (M.card : ℝ) + ((coveredVerts M)ᶜ.card : ℝ) = 2 * (I₁.card : ℝ) + (S.card : ℝ) := by
        exact_mod_cast (by omega : M.card + (coveredVerts M)ᶜ.card = 2 * I₁.card + S.card)
      linarith
    have hstatR : (5 : ℝ) * (S.card : ℝ) ≤ 14 * (indepNum HS : ℝ) := by exact_mod_cast hstatS
    have hIR : (I₁.card : ℝ) + (indepNum HS : ℝ) ≤ (indepNum H : ℝ) := by exact_mod_cast hI_tot
    have hI1_nn : (0 : ℝ) ≤ (I₁.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hne : {v : ℝ | ∃ y : DirTri D → ℝ,
      IsFracPacking (c3Matrix D) (fun _ => 1) y ∧ ∑ t, ((1 : ℕ) : ℝ) * y t = v}.Nonempty :=
    ⟨0, fun _ => 0, ⟨fun _ => le_refl _, fun _ => by simp⟩, by simp⟩
  have hle := csSup_le hne hbound
  have hle' : nuStar (c3Matrix D) (fun _ => 1) (fun _ => 1) ≤ (7 : ℝ) / 5 * (indepNum (triangleAdjGraph D) : ℝ) := by
    refine le_trans (le_of_eq ?_) hle
    dsimp only [nuStar]
  linarith

/-- **Helium B6 Theorem 1.1 (Fractional Oriented `C₃`-Tuza `7 / 5`):**
Backward-compatible specialization of `tuza_frac_seven_fifths_multLeTwo` to oriented graphs. -/
theorem oriented_tuza_frac_seven_fifths_multLeTwo (D : Digraph V)
    (_hOr : D.IsOriented) (hmult : MultLeTwo D) :
    5 * tauStarC3 D ≤ 7 * (nuC3 D : ℝ) :=
  tuza_frac_seven_fifths_multLeTwo D hmult

/-- Capacity-`≤ 1` (`c : Arc D → ℕ` with `∀ e, c e ≤ 1`) corollary of `tuza_three_halves_multLeTwo`
(digons allowed). -/
theorem tuza_three_halves_multLeTwo_subcap (D : Digraph V)
    (hmult : MultLeTwo D) (c : Arc D → ℕ) (hc : ∀ e, c e ≤ 1) :
    2 * tauC3W D c ≤ 3 * nuC3W D c := by
  let D' : Digraph V := {
    adj := fun u v => ∃ h : D.adj u v, c ⟨(u, v), h⟩ = 1
    loopless := fun u ⟨h, _⟩ => D.loopless u h
  }
  let embT : DirTri D' → DirTri D := fun t => ⟨t.1, t.2.1.1, t.2.2.1.1, t.2.2.2.1.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  have hembT_inj : Function.Injective embT := fun _ _ h => Subtype.ext (congrArg (Subtype.val : DirTri D → V × V × V) h)
  have htri_iff : ∀ (t : DirTri D') (e : Arc D'), triHasArc D' t e ↔ triHasArc D (embT t) ⟨e.1, e.2.1⟩ :=
    fun _ _ => Iff.rfl
  have hmult' : MultLeTwo D' := fun e => by
    have hsub : (trisContaining D' e).image embT ⊆ trisContaining D ⟨e.1, e.2.1⟩ := fun t ht => by
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
      exact mem_trisContaining.mpr ((htri_iff t' e).mp (mem_trisContaining.mp ht'))
    rw [← Finset.card_image_of_injective _ hembT_inj]
    exact (Finset.card_le_card hsub).trans (hmult ⟨e.1, e.2.1⟩)
  have hmain := tuza_three_halves_multLeTwo D' hmult'
  have htau_le : tauC3W D c ≤ tauC3 D' := by
    have hne : {v : ℕ | ∃ x : Arc D' → ℕ, IsIntCover (c3Matrix D') (fun _ => 1) x ∧ ∑ e, 1 * x e = v}.Nonempty :=
      ⟨Fintype.card (Arc D'), fun _ => 1, fun t => by
        obtain ⟨e₀, he₀⟩ := c3Matrix_row_nonempty D' t
        calc (1 : ℤ) = c3Matrix D' t e₀ * 1 := by rw [he₀, mul_one]
          _ ≤ ∑ e : Arc D', c3Matrix D' t e * 1 :=
              Finset.single_le_sum (f := fun e : Arc D' => c3Matrix D' t e * (1 : ℤ))
                (fun e _ => mul_nonneg (by dsimp only [c3Matrix]; split_ifs <;> omega) (by norm_num)) (Finset.mem_univ e₀),
        by simp⟩
    obtain ⟨x', hx', hopt⟩ := Nat.sInf_mem hne
    have hopt' : ∑ e', 1 * x' e' = tauC3 D' := by
      have heq_s : sInf {v : ℕ | ∃ x : Arc D' → ℕ, IsIntCover (c3Matrix D') (fun _ => 1) x ∧ ∑ e, 1 * x e = v} = tauC3 D' := by
        dsimp only [tauC3, tauC3W, tauInt]
        congr 1; ext v; exact exists_congr fun z => and_congr
          (forall_congr' fun t => by
            exact Iff.of_eq (congrArg (fun (i : Fintype (Arc D')) => ((1 : ℕ) : ℤ) ≤ @Finset.sum (Arc D') ℤ _ (@Finset.univ (Arc D') i) fun e => c3Matrix D' t e * (z e : ℤ)) (Subsingleton.elim _ _)))
          (Iff.of_eq (congrArg (fun (i : Fintype (Arc D')) => @Finset.sum (Arc D') ℕ _ (@Finset.univ (Arc D') i) (fun e => 1 * z e) = v) (Subsingleton.elim _ _)))
      exact hopt.trans heq_s
    let x : Arc D → ℕ := fun e => if h : c e = 1 then x' ⟨e.1, e.2, h⟩ else 1
    have hx_cov : IsIntCover (c3Matrix D) (fun _ => 1) x := fun t => by
      by_cases hall : ∀ e : Arc D, triHasArc D t e → c e = 1
      · let t' : DirTri D' := ⟨t.1, ⟨t.2.1, hall ⟨(t.1.1, t.1.2.1), t.2.1⟩ (Or.inl rfl)⟩,
          ⟨t.2.2.1, hall ⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩ (Or.inr (Or.inl rfl))⟩,
          ⟨t.2.2.2.1, hall ⟨(t.1.2.2, t.1.1), t.2.2.2.1⟩ (Or.inr (Or.inr rfl))⟩,
          t.2.2.2.2.1, t.2.2.2.2.2⟩
        have h1 := hx' t'
        have heq_sum : ∑ e' : Arc D', c3Matrix D' t' e' * (x' e' : ℤ) =
            ∑ e : Arc D, c3Matrix D t e * (x e : ℤ) := by
          have hsub : ∑ e : Arc D, c3Matrix D t e * (x e : ℤ) =
              ∑ e ∈ Finset.univ.filter (fun e : Arc D => c e = 1), c3Matrix D t e * (x e : ℤ) :=
            (Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => by
              have hne : c e ≠ 1 := fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have hnt : ¬ triHasArc D t e := fun ht => hne (hall e ht)
              simp [c3Matrix, hnt]).symm
          rw [hsub]
          refine Finset.sum_nbij (fun e' => ⟨e'.1, e'.2.1⟩)
            (fun e' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e'.2.2⟩)
            (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : Arc D → V × V) h))
            (fun e he => ⟨⟨e.1, e.2, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
            (fun e' _ => by simp [c3Matrix, x, e'.2.2, triHasArc, t'])
        rw [← heq_sum]; exact h1
      · push Not at hall
        obtain ⟨e₀, he₀, hc0⟩ := hall
        calc (1 : ℤ) = c3Matrix D t e₀ * (x e₀ : ℤ) := by simp [c3Matrix, he₀, x, hc0]
          _ ≤ ∑ e : Arc D, c3Matrix D t e * (x e : ℤ) :=
              Finset.single_le_sum (f := fun e : Arc D => c3Matrix D t e * (x e : ℤ))
                (fun e _ => mul_nonneg (by dsimp only [c3Matrix]; split_ifs <;> omega) (Int.natCast_nonneg _)) (Finset.mem_univ e₀)
    have hcost : ∑ e : Arc D, c e * x e = ∑ e' : Arc D', 1 * x' e' := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Arc D => c e = 1)]
      have h0 : ∑ e ∈ Finset.univ.filter (fun e : Arc D => ¬ c e = 1), c e * x e = 0 :=
        Finset.sum_eq_zero fun e he => by
          have h1 := hc e; have h2 := (Finset.mem_filter.mp he).2
          have hc0 : c e = 0 := by omega
          simp [hc0]
      rw [h0, add_zero]
      refine Finset.sum_nbij (fun (e' : Arc D') => (⟨e'.1, e'.2.1⟩ : Arc D))
        (fun e' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e'.2.2⟩)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : Arc D → V × V) h))
        (fun e he => ⟨⟨e.1, e.2, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
        (fun e' _ => by simp [x, e'.2.2]) |>.symm
    exact Nat.sInf_le ⟨x, hx_cov, hcost.trans hopt'⟩
  have hnu_ge : nuC3 D' ≤ nuC3W D c := by
    refine csSup_le ⟨0, fun _ => 0, fun _ => by simp, by simp⟩ ?_
    rintro v ⟨y', hy', rfl⟩
    let y : DirTri D → ℕ := fun t =>
      if h : ∃ t' : DirTri D', embT t' = t then y' h.choose else 0
    have hy_neg : ∀ t : DirTri D, (¬ ∃ t' : DirTri D', embT t' = t) → y t = 0 := fun t hno => dite_eq_right hno
    have hy_emb : ∀ t' : DirTri D', y (embT t') = y' t' := fun t' => by
      have hex : ∃ s : DirTri D', embT s = embT t' := ⟨t', rfl⟩
      dsimp only [y]; rw [dite_eq_left hex, hembT_inj hex.choose_spec]
    have hy_pack : IsIntPacking (c3Matrix D) c y := fun e => by
      by_cases hc1 : c e = 1
      · let e' : Arc D' := ⟨e.1, e.2, hc1⟩
        have hle : ∑ t' : DirTri D', c3Matrix D' t' e' * (y' t' : ℤ) ≤ 1 := by
          convert hy' e' using 1
          exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
        have heq_sum : ∑ t : DirTri D, c3Matrix D t e * (y t : ℤ) =
            ∑ t' : DirTri D', c3Matrix D' t' e' * (y' t' : ℤ) := by
          have h1 : ∑ t : DirTri D, c3Matrix D t e * (y t : ℤ) =
              ∑ t ∈ Finset.univ.image embT, c3Matrix D t e * (y t : ℤ) :=
            (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => by
              have hno : ¬ ∃ t' : DirTri D', embT t' = t := fun ⟨t', ht'⟩ =>
                ht (Finset.mem_image.mpr ⟨t', Finset.mem_univ _, ht'⟩)
              rw [hy_neg t hno]; simp).symm
          rw [h1, Finset.sum_image (fun _ _ _ _ h => hembT_inj h)]
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [hy_emb t']
          simp [c3Matrix, e', embT, triHasArc]
        rw [heq_sum, hc1]; exact hle
      · have hc0 : c e = 0 := by have := hc e; omega
        have hzero : ∑ t : DirTri D, c3Matrix D t e * (y t : ℤ) = 0 :=
          Finset.sum_eq_zero fun t _ => by
            by_cases hex : ∃ t' : DirTri D', embT t' = t
            · obtain ⟨t', rfl⟩ := hex
              have hnt : ¬ triHasArc D (embT t') e := fun ht => by
                rcases ht with h | h | h
                · have heq : e = ⟨(t'.1.1, t'.1.2.1), t'.2.1.1⟩ := Subtype.ext h
                  exact hc1 (heq ▸ t'.2.1.2)
                · have heq : e = ⟨(t'.1.2.1, t'.1.2.2), t'.2.2.1.1⟩ := Subtype.ext h
                  exact hc1 (heq ▸ t'.2.2.1.2)
                · have heq : e = ⟨(t'.1.2.2, t'.1.1), t'.2.2.2.1.1⟩ := Subtype.ext h
                  exact hc1 (heq ▸ t'.2.2.2.1.2)
              simp [c3Matrix, hnt]
            · rw [hy_neg t hex]; simp
        rw [hzero, hc0]; simp
    have hsum_eq : ∑ t : DirTri D, 1 * y t = ∑ t' : DirTri D', 1 * y' t' := by
      have h1 : ∑ t : DirTri D, 1 * y t = ∑ t ∈ Finset.univ.image embT, 1 * y t :=
        (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => by
          have hno : ¬ ∃ t' : DirTri D', embT t' = t := fun ⟨t', ht'⟩ =>
            ht (Finset.mem_image.mpr ⟨t', Finset.mem_univ _, ht'⟩)
          rw [hy_neg t hno]; simp).symm
      rw [h1, Finset.sum_image (fun _ _ _ _ h => hembT_inj h)]
      exact Finset.sum_congr rfl fun t' _ => by rw [hy_emb t']
    have hbdd : BddAbove {v : ℕ | ∃ y : DirTri D → ℕ, IsIntPacking (c3Matrix D) c y ∧ ∑ t, 1 * y t = v} :=
      ⟨Fintype.card (DirTri D), by
        rintro w ⟨y₀, hy₀, rfl⟩
        calc ∑ t : DirTri D, 1 * y₀ t ≤ ∑ _t : DirTri D, 1 := Finset.sum_le_sum fun t _ => by
              obtain ⟨e, he⟩ := c3Matrix_row_nonempty D t
              have h1 := hy₀ e
              have hs : (y₀ t : ℤ) ≤ ∑ t' : DirTri D, c3Matrix D t' e * (y₀ t' : ℤ) := by
                calc (y₀ t : ℤ) = c3Matrix D t e * (y₀ t : ℤ) := by rw [he, one_mul]
                  _ ≤ ∑ t' : DirTri D, c3Matrix D t' e * (y₀ t' : ℤ) :=
                      Finset.single_le_sum (f := fun t' : DirTri D => c3Matrix D t' e * (y₀ t' : ℤ))
                        (fun t' _ => mul_nonneg (by dsimp only [c3Matrix]; split_ifs <;> omega) (Int.natCast_nonneg _)) (Finset.mem_univ t)
              have := hc e; omega
          _ = Fintype.card (DirTri D) := by simp⟩
    refine le_csSup hbdd ⟨y, hy_pack, ?_⟩
    convert hsum_eq using 1
    exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  omega

/-- Capacity-`≤ 1` (`c : Arc D → ℕ` with `∀ e, c e ≤ 1`) corollary of `oriented_tuza_three_halves_multLeTwo`
(backward-compatible alias of `tuza_three_halves_multLeTwo_subcap`). -/
theorem oriented_tuza_three_halves_multLeTwo_subcap (D : Digraph V)
    (_hOr : D.IsOriented) (hmult : MultLeTwo D) (c : Arc D → ℕ) (hc : ∀ e, c e ≤ 1) :
    2 * tauC3W D c ≤ 3 * nuC3W D c :=
  tuza_three_halves_multLeTwo_subcap D hmult c hc

/-- **Hybrid Shared-Arc Gluing (`α = 3 / 2`, arbitrary capacities `c : A → ℕ`):**
Direct specialization of `DATG.Targets.Tuza.sharedArc_tuza_gluing` to `α = 3 / 2`,
gluing any two `{0, 1}` incidence families (e.g. planar `α = 1`, private-arc `α = 3 / 2`, or
multiplicity-`≤ 2` `α = 3 / 2` blocks) along at most one shared arc `e₀`. -/
theorem hybrid_sharedArc_tuza_three_halves {T₁ T₂ A : Type*}
    [Fintype T₁] [Fintype T₂] [Fintype A] [DecidableEq T₁] [DecidableEq T₂] [DecidableEq A]
    (M₁ : Matrix T₁ A ℤ) (M₂ : Matrix T₂ A ℤ) (e₀ : A)
    (h01₁ : ∀ t e, M₁ t e = 0 ∨ M₁ t e = 1)
    (h01₂ : ∀ t e, M₂ t e = 0 ∨ M₂ t e = 1)
    (hne₁ : ∀ t : T₁, ∃ e : A, M₁ t e = 1)
    (hne₂ : ∀ t : T₂, ∃ e : A, M₂ t e = 1)
    (hshare : ∀ e : A, e ≠ e₀ → (∀ t : T₁, M₁ t e = 0) ∨ (∀ t : T₂, M₂ t e = 0))
    (h₁ : ∀ c' : A → ℕ, 2 * tauInt M₁ c' (fun _ => 1) ≤ 3 * nuInt M₁ c' (fun _ => 1))
    (h₂ : ∀ c' : A → ℕ, 2 * tauInt M₂ c' (fun _ => 1) ≤ 3 * nuInt M₂ c' (fun _ => 1))
    (c : A → ℕ) :
    2 * tauInt (Sum.elim M₁ M₂) c (fun _ => 1) ≤ 3 * nuInt (Sum.elim M₁ M₂) c (fun _ => 1) := by
  have h := sharedArc_tuza_gluing M₁ M₂ e₀ h01₁ h01₂ hne₁ hne₂ hshare (α := (3 : ℝ) / 2)
    (by norm_num)
    (fun c' => by
      have hc' : (2 : ℝ) * (tauInt M₁ c' (fun _ => 1) : ℝ) ≤ 3 * (nuInt M₁ c' (fun _ => 1) : ℝ) := by
        exact_mod_cast h₁ c'
      linarith)
    (fun c' => by
      have hc' : (2 : ℝ) * (tauInt M₂ c' (fun _ => 1) : ℝ) ≤ 3 * (nuInt M₂ c' (fun _ => 1) : ℝ) := by
        exact_mod_cast h₂ c'
      linarith)
    c
  have hR : (2 * (tauInt (Sum.elim M₁ M₂) c (fun _ => 1) : ℝ)) ≤ 3 * (nuInt (Sum.elim M₁ M₂) c (fun _ => 1) : ℝ) := by linarith
  exact_mod_cast hR

/-- For a `{0, 1}` matrix with unit demands, any minimum-cost integer cover can be clamped to `{0, 1}`. -/
private lemma exists_opt_unit_intCover {T A : Type*}
    [Fintype T] [Fintype A] [DecidableEq T] [DecidableEq A]
    (M : Matrix T A ℤ) (h01 : ∀ t e, M t e = 0 ∨ M t e = 1) (hne : ∀ t : T, ∃ e : A, M t e = 1)
    (c : A → ℕ) :
    ∃ x : A → ℕ, (∀ e, x e ≤ 1) ∧ IsIntCover M (fun _ => 1) x ∧ ∑ e : A, c e * x e = tauInt M c (fun _ => 1) := by
  have hcov_ne : {v : ℕ | ∃ x : A → ℕ, IsIntCover M (fun _ => 1) x ∧ ∑ e, c e * x e = v}.Nonempty :=
    ⟨∑ e : A, c e, fun _ => 1, fun t => by
      obtain ⟨e', he'⟩ := hne t
      calc (1 : ℤ) = M t e' * 1 := by rw [he', mul_one]
        _ ≤ ∑ e : A, M t e * (1 : ℤ) :=
            Finset.single_le_sum (f := fun e : A => M t e * (1 : ℤ))
              (fun e _ => mul_nonneg (by rcases h01 t e with h | h <;> omega) (by norm_num)) (Finset.mem_univ e'),
      by simp⟩
  obtain ⟨x, hx, hopt⟩ := Nat.sInf_mem hcov_ne
  let xc : A → ℕ := fun e => min (x e) 1
  have hxc_cov : IsIntCover M (fun _ => 1) xc := fun t => by
    by_cases hex : ∃ e : A, M t e = 1 ∧ 1 ≤ x e
    · obtain ⟨e', he', hx'⟩ := hex
      have hxc1 : xc e' = 1 := by dsimp only [xc]; omega
      calc (1 : ℤ) = M t e' * (xc e' : ℤ) := by rw [he', hxc1]; norm_num
        _ ≤ ∑ e : A, M t e * (xc e : ℤ) :=
            Finset.single_le_sum (f := fun e : A => M t e * (xc e : ℤ))
              (fun e _ => mul_nonneg (by rcases h01 t e with h | h <;> omega) (Int.natCast_nonneg _)) (Finset.mem_univ e')
    · push Not at hex
      have hzero : ∑ e : A, M t e * (x e : ℤ) = 0 := Finset.sum_eq_zero fun e _ => by
        rcases h01 t e with hm0 | hm1
        · simp [hm0]
        · have : x e = 0 := by have := hex e hm1; omega
          simp [this]
      have h1 := hx t
      simp only [hzero] at h1
      omega
  have hcost_le : ∑ e : A, c e * xc e ≤ ∑ e : A, c e * x e :=
    Finset.sum_le_sum fun e _ => Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have hcost_ge : tauInt M c (fun _ => 1) ≤ ∑ e : A, c e * xc e :=
    Nat.sInf_le ⟨xc, hxc_cov, rfl⟩
  exact ⟨xc, fun e => Nat.min_le_right _ _, hxc_cov, le_antisymm (hcost_le.trans (le_of_eq hopt)) hcost_ge⟩

private lemma bddAbove_intPacking_unit {T A : Type*} [Fintype T] [Fintype A]
    (N : Matrix T A ℤ) (h01N : ∀ t e, N t e = 0 ∨ N t e = 1) (hneN : ∀ t : T, ∃ e : A, N t e = 1)
    (c' : A → ℕ) :
    BddAbove {v : ℕ | ∃ y : T → ℕ, IsIntPacking N c' y ∧ ∑ t, 1 * y t = v} :=
  ⟨∑ e : A, c' e, by
    rintro v ⟨y, hy, rfl⟩
    have hcast : ((∑ t : T, 1 * y t : ℕ) : ℤ) ≤ ((∑ e : A, c' e : ℕ) : ℤ) := by
      simp only [one_mul, Nat.cast_sum]
      calc ∑ t : T, (y t : ℤ)
          ≤ ∑ t : T, ∑ e : A, N t e * (y t : ℤ) := Finset.sum_le_sum fun t _ => by
            obtain ⟨e', he'⟩ := hneN t
            calc (y t : ℤ) = N t e' * (y t : ℤ) := by rw [he', one_mul]
              _ ≤ ∑ e : A, N t e * (y t : ℤ) :=
                  Finset.single_le_sum (f := fun e : A => N t e * (y t : ℤ))
                    (fun e _ => mul_nonneg (by rcases h01N t e with h | h <;> omega) (Int.natCast_nonneg _)) (Finset.mem_univ e')
        _ = ∑ e : A, ∑ t : T, N t e * (y t : ℤ) := Finset.sum_comm
        _ ≤ ∑ e : A, (c' e : ℤ) := Finset.sum_le_sum fun e _ => hy e
    exact_mod_cast hcast⟩

private lemma nuInt_congr_cols {T A : Type*} [Fintype T] [Fintype A]
    (N : Matrix T A ℤ) (a b : A → ℕ)
    (hab : ∀ e : A, (∀ t : T, N t e = 0) ∨ a e = b e) :
    nuInt N a (fun _ => 1) = nuInt N b (fun _ => 1) := by
  dsimp only [nuInt]
  refine congrArg sSup (Set.ext fun v => ?_)
  constructor <;> rintro ⟨y, hy, rfl⟩
  · refine ⟨y, fun e => ?_, rfl⟩
    rcases hab e with hz | heq
    · have : ∑ t : T, N t e * (y t : ℤ) = 0 := Finset.sum_eq_zero fun t _ => by simp [hz t]
      rw [this]; exact Int.natCast_nonneg _
    · rw [← heq]; exact hy e
  · refine ⟨y, fun e => ?_, rfl⟩
    rcases hab e with hz | heq
    · have : ∑ t : T, N t e * (y t : ℤ) = 0 := Finset.sum_eq_zero fun t _ => by simp [hz t]
      rw [this]; exact Int.natCast_nonneg _
    · rw [heq]; exact hy e

/-- **Unit-Capacity Shared-Arc Tuza Gluing (`c ≤ 1`, `α = 3 / 2`):**
If two `{0, 1}` incidence matrices `M₁, M₂` share at most one column `e₀` and each satisfies
`2 * τ ≤ 3 * ν` for all `0/1` capacities `c ≤ 1`, then `Sum.elim M₁ M₂` satisfies `2 * τ ≤ 3 * ν`
for all `0/1` capacities `c ≤ 1` (requiring NO capacity-`≥ 2` assumption!). -/
theorem unitCap_sharedArc_tuza_gluing {T₁ T₂ A : Type*}
    [Fintype T₁] [Fintype T₂] [Fintype A] [DecidableEq T₁] [DecidableEq T₂] [DecidableEq A]
    (M₁ : Matrix T₁ A ℤ) (M₂ : Matrix T₂ A ℤ) (e₀ : A)
    (h01₁ : ∀ t e, M₁ t e = 0 ∨ M₁ t e = 1)
    (h01₂ : ∀ t e, M₂ t e = 0 ∨ M₂ t e = 1)
    (hne₁ : ∀ t : T₁, ∃ e : A, M₁ t e = 1)
    (hne₂ : ∀ t : T₂, ∃ e : A, M₂ t e = 1)
    (hshare : ∀ e : A, e ≠ e₀ → (∀ t : T₁, M₁ t e = 0) ∨ (∀ t : T₂, M₂ t e = 0))
    (h₁ : ∀ c' : A → ℕ, (∀ e, c' e ≤ 1) → 2 * tauInt M₁ c' (fun _ => 1) ≤ 3 * nuInt M₁ c' (fun _ => 1))
    (h₂ : ∀ c' : A → ℕ, (∀ e, c' e ≤ 1) → 2 * tauInt M₂ c' (fun _ => 1) ≤ 3 * nuInt M₂ c' (fun _ => 1))
    (c : A → ℕ) (hc : ∀ e, c e ≤ 1) :
    2 * tauInt (Sum.elim M₁ M₂) c (fun _ => 1) ≤ 3 * nuInt (Sum.elim M₁ M₂) c (fun _ => 1) := by
  let M : Matrix (T₁ ⊕ T₂) A ℤ := Sum.elim M₁ M₂
  have h01M : ∀ t e, M t e = 0 ∨ M t e = 1 := fun t e => by cases t <;> [exact h01₁ _ _; exact h01₂ _ _]
  have hneM : ∀ t, ∃ e, M t e = 1 := fun t => by cases t <;> [exact hne₁ _; exact hne₂ _]
  have hbddM := bddAbove_intPacking_unit M h01M hneM
  have hbdd₁ := bddAbove_intPacking_unit M₁ h01₁ hne₁
  have hbdd₂ := bddAbove_intPacking_unit M₂ h01₂ hne₂
  have hpack_add : ∀ c₁ c₂ : A → ℕ, (∀ e, c₁ e + c₂ e ≤ c e) →
      nuInt M₁ c₁ (fun _ => 1) + nuInt M₂ c₂ (fun _ => 1) ≤ nuInt M c (fun _ => 1) := fun c₁ c₂ hsum => by
    have hne1 : {v : ℕ | ∃ y : T₁ → ℕ, IsIntPacking M₁ c₁ y ∧ ∑ t, 1 * y t = v}.Nonempty :=
      ⟨0, fun _ => 0, fun _ => by simp, by simp⟩
    have hne2 : {v : ℕ | ∃ y : T₂ → ℕ, IsIntPacking M₂ c₂ y ∧ ∑ t, 1 * y t = v}.Nonempty :=
      ⟨0, fun _ => 0, fun _ => by simp, by simp⟩
    obtain ⟨y₁, hy1, hv1⟩ := Nat.sSup_mem hne1 (hbdd₁ c₁)
    obtain ⟨y₂, hy2, hv2⟩ := Nat.sSup_mem hne2 (hbdd₂ c₂)
    have hpack : IsIntPacking M c (Sum.elim y₁ y₂) := fun e => by
      rw [Fintype.sum_sum_type]; simp only [M, Sum.elim_inl, Sum.elim_inr]
      have h1 : ∑ t : T₁, M₁ t e * (y₁ t : ℤ) ≤ (c₁ e : ℤ) := hy1 e
      have h2 : ∑ t : T₂, M₂ t e * (y₂ t : ℤ) ≤ (c₂ e : ℤ) := hy2 e
      have hs : (c₁ e : ℤ) + (c₂ e : ℤ) ≤ (c e : ℤ) := by exact_mod_cast hsum e
      change ∑ a₁ : T₁, M₁ a₁ e * (y₁ a₁ : ℤ) + ∑ a₂ : T₂, M₂ a₂ e * (y₂ a₂ : ℤ) ≤ (c e : ℤ)
      linarith
    have hval : ∑ t : T₁ ⊕ T₂, 1 * Sum.elim y₁ y₂ t = nuInt M₁ c₁ (fun _ => 1) + nuInt M₂ c₂ (fun _ => 1) := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      change ∑ t : T₁, 1 * y₁ t + ∑ t : T₂, 1 * y₂ t =
        sSup {v : ℕ | ∃ y : T₁ → ℕ, IsIntPacking M₁ c₁ y ∧ ∑ t, 1 * y t = v} +
        sSup {v : ℕ | ∃ y : T₂ → ℕ, IsIntPacking M₂ c₂ y ∧ ∑ t, 1 * y t = v}
      rw [hv1, hv2]
    exact le_csSup (hbddM c) ⟨Sum.elim y₁ y₂, hpack, hval⟩
  have hcombine_cov : ∀ (y₁ y₂ : A → ℕ) (z : ℕ),
      IsIntCover M₁ (fun _ => 1) y₁ → IsIntCover M₂ (fun _ => 1) y₂ →
      y₁ e₀ ≤ z → y₂ e₀ ≤ z →
      IsIntCover M (fun _ => 1)
        (fun e => if e = e₀ then z else if ∀ t : T₂, M₂ t e = 0 then y₁ e else y₂ e) :=
    fun y₁ y₂ z hy1 hy2 hz1 hz2 t => by
      let x : A → ℕ := fun e => if e = e₀ then z else if ∀ t : T₂, M₂ t e = 0 then y₁ e else y₂ e
      cases t with
      | inl t₁ =>
        calc (1 : ℤ) ≤ ∑ e : A, M₁ t₁ e * (y₁ e : ℤ) := hy1 t₁
          _ ≤ ∑ e : A, M₁ t₁ e * (x e : ℤ) := Finset.sum_le_sum fun e _ => by
              by_cases he : e = e₀
              · subst he; dsimp only [x]; rw [ite_eq_left rfl]
                exact mul_le_mul_of_nonneg_left (by exact_mod_cast hz1) (by rcases h01₁ t₁ e with h | h <;> omega)
              · by_cases h2z : ∀ t : T₂, M₂ t e = 0
                · dsimp only [x]; rw [ite_eq_right he, ite_eq_left h2z]
                · rw [(hshare e he).resolve_right h2z t₁]; simp
      | inr t₂ =>
        calc (1 : ℤ) ≤ ∑ e : A, M₂ t₂ e * (y₂ e : ℤ) := hy2 t₂
          _ ≤ ∑ e : A, M₂ t₂ e * (x e : ℤ) := Finset.sum_le_sum fun e _ => by
              by_cases he : e = e₀
              · subst he; dsimp only [x]; rw [ite_eq_left rfl]
                exact mul_le_mul_of_nonneg_left (by exact_mod_cast hz2) (by rcases h01₂ t₂ e with h | h <;> omega)
              · by_cases h2z : ∀ t : T₂, M₂ t e = 0
                · rw [h2z t₂]; simp
                · dsimp only [x]; rw [ite_eq_right he, ite_eq_right h2z]
  have hcombine_cost : ∀ (y₁ y₂ : A → ℕ) (w₁ w₂ : A → ℕ) (z extra : ℕ),
      (∀ e : A, e ≠ e₀ → w₁ e = c e ∧ w₂ e = c e) →
      c e₀ * z ≤ extra + w₁ e₀ * y₁ e₀ + w₂ e₀ * y₂ e₀ →
      ∑ e : A, c e * (if e = e₀ then z else if ∀ t : T₂, M₂ t e = 0 then y₁ e else y₂ e) ≤
        extra + ∑ e : A, w₁ e * y₁ e + ∑ e : A, w₂ e * y₂ e := fun y₁ y₂ w₁ w₂ z extra hw hz => by
    rw [← Finset.add_sum_erase Finset.univ (fun e => c e * (if e = e₀ then z else if ∀ t : T₂, M₂ t e = 0 then y₁ e else y₂ e)) (Finset.mem_univ e₀),
      ← Finset.add_sum_erase Finset.univ (fun e => w₁ e * y₁ e) (Finset.mem_univ e₀),
      ← Finset.add_sum_erase Finset.univ (fun e => w₂ e * y₂ e) (Finset.mem_univ e₀),
      ite_eq_left rfl]
    have hrest : ∑ e ∈ Finset.univ.erase e₀, c e * (if e = e₀ then z else if ∀ t : T₂, M₂ t e = 0 then y₁ e else y₂ e) ≤
        ∑ e ∈ Finset.univ.erase e₀, (w₁ e * y₁ e + w₂ e * y₂ e) :=
      Finset.sum_le_sum fun e he => by
        have hne := (Finset.mem_erase.mp he).1
        obtain ⟨hw1, hw2⟩ := hw e hne
        rw [ite_eq_right hne, hw1, hw2]
        split_ifs <;> omega
    rw [Finset.sum_add_distrib] at hrest
    omega
  let c' : A → ℕ := Function.update c e₀ 0
  have hc' : ∀ e, c' e ≤ 1 := fun e => by
    by_cases h : e = e₀
    · simp [c', h]
    · simp [c', h, hc e]
  let c₁ : A → ℕ := fun e => if e = e₀ then c e₀ else if ∀ t : T₂, M₂ t e = 0 then c e else 0
  let c₂ : A → ℕ := fun e => if e = e₀ then 0 else if ∀ t : T₂, M₂ t e = 0 then 0 else c e
  let c₁' : A → ℕ := fun e => if e = e₀ then 0 else if ∀ t : T₂, M₂ t e = 0 then c e else 0
  let c₂' : A → ℕ := fun e => if e = e₀ then c e₀ else if ∀ t : T₂, M₂ t e = 0 then 0 else c e
  have hnu1_eq : nuInt M₁ c₁ (fun _ => 1) = nuInt M₁ c (fun _ => 1) :=
    nuInt_congr_cols M₁ c₁ c fun e => by
      by_cases he : e = e₀
      · exact Or.inr (by simp [c₁, he])
      · by_cases h2z : ∀ t : T₂, M₂ t e = 0
        · exact Or.inr (by simp [c₁, he, h2z])
        · exact Or.inl ((hshare e he).resolve_right h2z)
  have hnu2_eq : nuInt M₂ c₂' (fun _ => 1) = nuInt M₂ c (fun _ => 1) :=
    nuInt_congr_cols M₂ c₂' c fun e => by
      by_cases he : e = e₀
      · exact Or.inr (by simp [c₂', he])
      · by_cases h2z : ∀ t : T₂, M₂ t e = 0
        · exact Or.inl h2z
        · exact Or.inr (by simp [c₂', he, h2z])
  have hnu1'_eq : nuInt M₁ c₁' (fun _ => 1) = nuInt M₁ c' (fun _ => 1) :=
    nuInt_congr_cols M₁ c₁' c' fun e => by
      by_cases he : e = e₀
      · exact Or.inr (by simp [c₁', c', he])
      · by_cases h2z : ∀ t : T₂, M₂ t e = 0
        · exact Or.inr (by simp [c₁', c', he, h2z])
        · exact Or.inl ((hshare e he).resolve_right h2z)
  have hnu2'_eq : nuInt M₂ c₂ (fun _ => 1) = nuInt M₂ c' (fun _ => 1) :=
    nuInt_congr_cols M₂ c₂ c' fun e => by
      by_cases he : e = e₀
      · exact Or.inr (by simp [c₂, c', he])
      · by_cases h2z : ∀ t : T₂, M₂ t e = 0
        · exact Or.inl h2z
        · exact Or.inr (by simp [c₂, c', he, h2z])
  have hpack1 : nuInt M₁ c (fun _ => 1) + nuInt M₂ c' (fun _ => 1) ≤ nuInt M c (fun _ => 1) := by
    rw [← hnu1_eq, ← hnu2'_eq]; exact hpack_add c₁ c₂ fun e => by dsimp only [c₁, c₂]; split_ifs with h1 <;> (try rw [h1]) <;> omega
  have hpack2 : nuInt M₁ c' (fun _ => 1) + nuInt M₂ c (fun _ => 1) ≤ nuInt M c (fun _ => 1) := by
    rw [← hnu1'_eq, ← hnu2_eq]; exact hpack_add c₁' c₂' fun e => by dsimp only [c₁', c₂']; split_ifs with h1 <;> (try rw [h1]) <;> omega
  obtain ⟨x₁, hx1_le, hx1, ho1⟩ := exists_opt_unit_intCover M₁ h01₁ hne₁ c
  obtain ⟨x₂, hx2_le, hx2, ho2⟩ := exists_opt_unit_intCover M₂ h01₂ hne₂ c
  obtain ⟨x₁', hx1'_le, hx1', ho1'⟩ := exists_opt_unit_intCover M₁ h01₁ hne₁ c'
  obtain ⟨x₂', hx2'_le, hx2', ho2'⟩ := exists_opt_unit_intCover M₂ h01₂ hne₂ c'
  have htau_drop : tauInt M c (fun _ => 1) ≤ c e₀ + tauInt M₁ c' (fun _ => 1) + tauInt M₂ c' (fun _ => 1) := by
    have hxcov := hcombine_cov x₁' x₂' 1 hx1' hx2' (hx1'_le e₀) (hx2'_le e₀)
    have hcost := hcombine_cost x₁' x₂' c' c' 1 (c e₀) (fun e he => by simp [c', he]) (by simp [c'])
    rw [ho1', ho2'] at hcost
    exact (Nat.sInf_le (s := {v : ℕ | ∃ x : A → ℕ, IsIntCover M (fun _ => 1) x ∧ ∑ e, c e * x e = v}) ⟨_, hxcov, rfl⟩).trans hcost
  have htau_12' : x₁ e₀ = 1 → tauInt M c (fun _ => 1) ≤ tauInt M₁ c (fun _ => 1) + tauInt M₂ c' (fun _ => 1) := fun h => by
    have hxcov := hcombine_cov x₁ x₂' 1 hx1 hx2' (hx1_le e₀) (hx2'_le e₀)
    have hcost := hcombine_cost x₁ x₂' c c' 1 0 (fun e he => by simp [c', he]) (by simp [c', h])
    rw [ho1, ho2', zero_add] at hcost
    exact (Nat.sInf_le (s := {v : ℕ | ∃ x : A → ℕ, IsIntCover M (fun _ => 1) x ∧ ∑ e, c e * x e = v}) ⟨_, hxcov, rfl⟩).trans hcost
  have htau_1'2 : x₂ e₀ = 1 → tauInt M c (fun _ => 1) ≤ tauInt M₁ c' (fun _ => 1) + tauInt M₂ c (fun _ => 1) := fun h => by
    have hxcov := hcombine_cov x₁' x₂ 1 hx1' hx2 (hx1'_le e₀) (hx2_le e₀)
    have hcost := hcombine_cost x₁' x₂ c' c 1 0 (fun e he => by simp [c', he]) (by simp [c', h])
    rw [ho1', ho2, zero_add] at hcost
    exact (Nat.sInf_le (s := {v : ℕ | ∃ x : A → ℕ, IsIntCover M (fun _ => 1) x ∧ ∑ e, c e * x e = v}) ⟨_, hxcov, rfl⟩).trans hcost
  have htau_12_0 : x₁ e₀ = 0 → x₂ e₀ = 0 → tauInt M c (fun _ => 1) ≤ tauInt M₁ c (fun _ => 1) + tauInt M₂ c (fun _ => 1) :=
    fun h1 h2 => by
      have hxcov := hcombine_cov x₁ x₂ 0 hx1 hx2 (by omega) (by omega)
      have hcost := hcombine_cost x₁ x₂ c c 0 0 (fun _ _ => ⟨rfl, rfl⟩) (by simp [h1, h2])
      rw [ho1, ho2, zero_add] at hcost
      exact (Nat.sInf_le (s := {v : ℕ | ∃ x : A → ℕ, IsIntCover M (fun _ => 1) x ∧ ∑ e, c e * x e = v}) ⟨_, hxcov, rfl⟩).trans hcost
  have hle1 : nuInt M₁ c' (fun _ => 1) ≤ nuInt M₁ c (fun _ => 1) :=
    csSup_le ⟨0, fun _ => 0, fun _ => by simp, by simp⟩ fun v ⟨y, hy, hvy⟩ =>
      le_csSup (hbdd₁ c) ⟨y, fun e => (hy e).trans (by dsimp only [c']; by_cases h : e = e₀ <;> simp [h]), hvy⟩
  have hle2 : nuInt M₂ c' (fun _ => 1) ≤ nuInt M₂ c (fun _ => 1) :=
    csSup_le ⟨0, fun _ => 0, fun _ => by simp, by simp⟩ fun v ⟨y, hy, hvy⟩ =>
      le_csSup (hbdd₂ c) ⟨y, fun e => (hy e).trans (by dsimp only [c']; by_cases h : e = e₀ <;> simp [h]), hvy⟩
  have hb1 := h₁ c hc; have hb2 := h₂ c hc
  have hb1' := h₁ c' hc'; have hb2' := h₂ c' hc'
  change 2 * tauInt M c (fun _ => 1) ≤ 3 * nuInt M c (fun _ => 1)
  by_cases hc0 : c e₀ = 0
  · have heq_c : c' = c := funext fun e => by by_cases h : e = e₀ <;> simp [c', h, hc0]
    rw [heq_c] at htau_drop hpack1
    omega
  · have hc1 : c e₀ = 1 := by have := hc e₀; omega
    by_cases hdrop1 : nuInt M₁ c' (fun _ => 1) < nuInt M₁ c (fun _ => 1)
    · omega
    · by_cases hdrop2 : nuInt M₂ c' (fun _ => 1) < nuInt M₂ c (fun _ => 1)
      · omega
      · by_cases hx1_1 : x₁ e₀ = 1
        · have := htau_12' hx1_1; omega
        · by_cases hx2_1 : x₂ e₀ = 1
          · have := htau_1'2 hx2_1; omega
          · have := htau_12_0 (by have := hx1_le e₀; omega) (by have := hx2_le e₀; omega)
            omega

/-- **Helium B6 Corollary 1.2 — Three-Piece Hybrid Unit-Capacity Gluing (`τ ≤ (3 / 2) ν`):**
Combines a planar block (`τ ≤ ν`, hence `2τ ≤ 3ν`), a private-arc block (`2τ ≤ 3ν`), and a
multiplicity-`≤ 2` block (`2τ ≤ 3ν`) glued along single shared arcs `e₁` and `e₂`! -/
theorem hybrid_unitCap_three_piece_tuza_three_halves
    {T_pl T_pr T_m A : Type*}
    [Fintype T_pl] [Fintype T_pr] [Fintype T_m] [Fintype A]
    [DecidableEq T_pl] [DecidableEq T_pr] [DecidableEq T_m] [DecidableEq A]
    (M_pl : Matrix T_pl A ℤ) (M_pr : Matrix T_pr A ℤ) (M_m : Matrix T_m A ℤ)
    (e₁ e₂ : A)
    (h01_pl : ∀ t e, M_pl t e = 0 ∨ M_pl t e = 1)
    (h01_pr : ∀ t e, M_pr t e = 0 ∨ M_pr t e = 1)
    (h01_m  : ∀ t e, M_m  t e = 0 ∨ M_m  t e = 1)
    (hne_pl : ∀ t, ∃ e, M_pl t e = 1)
    (hne_pr : ∀ t, ∃ e, M_pr t e = 1)
    (hne_m  : ∀ t, ∃ e, M_m  t e = 1)
    (hshare₁ : ∀ e, e ≠ e₁ → (∀ t, M_pl t e = 0) ∨ (∀ t, M_pr t e = 0))
    (hshare₂ : ∀ e, e ≠ e₂ → (∀ t, Sum.elim M_pl M_pr t e = 0) ∨ (∀ t, M_m t e = 0))
    (h_pl : ∀ c : A → ℕ, (∀ e, c e ≤ 1) → tauInt M_pl c (fun _ => 1) ≤ nuInt M_pl c (fun _ => 1))
    (h_pr : ∀ c : A → ℕ, (∀ e, c e ≤ 1) → 2 * tauInt M_pr c (fun _ => 1) ≤ 3 * nuInt M_pr c (fun _ => 1))
    (h_m  : ∀ c : A → ℕ, (∀ e, c e ≤ 1) → 2 * tauInt M_m  c (fun _ => 1) ≤ 3 * nuInt M_m  c (fun _ => 1))
    (c : A → ℕ) (hc : ∀ e, c e ≤ 1) :
    2 * tauInt (Sum.elim (Sum.elim M_pl M_pr) M_m) c (fun _ => 1) ≤
      3 * nuInt (Sum.elim (Sum.elim M_pl M_pr) M_m) c (fun _ => 1) := by
  refine unitCap_sharedArc_tuza_gluing (Sum.elim M_pl M_pr) M_m e₂
    (fun t e => by cases t <;> [exact h01_pl _ _; exact h01_pr _ _])
    h01_m
    (fun t => by cases t <;> [exact hne_pl _; exact hne_pr _])
    hne_m hshare₂ ?_ h_m c hc
  intro c' hc'
  exact unitCap_sharedArc_tuza_gluing M_pl M_pr e₁ h01_pl h01_pr hne_pl hne_pr hshare₁
    (fun c'' hc'' => by have := h_pl c'' hc''; omega) h_pr c' hc'

end MultLeTwoThreeHalves

end DATG.Targets.Tuza.OrientedTuzaThreeHalves

