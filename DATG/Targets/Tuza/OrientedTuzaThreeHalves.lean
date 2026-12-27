/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.BlossomMatching
import DATG.Core.TotalUnimodularity
import DATG.Targets.NL.PartialFourTrees
import Mathlib.Tactic

/-!
# DATG.Targets.Tuza.OrientedTuzaThreeHalves — Private-Arc & Multiplicity-≤2 Oriented `C₃`-Tuza

Lean 4.35 certification of:

1. **Paper 1 §6.1 (`Astra #115`) — Private-Arc Weighted Oriented `C₃`-Tuza:**
   - `oriented_tuza_three_halves_privateArc_weighted`: For every finite oriented graph `D` in which
     every directed triangle contains a private arc, and every arc capacity `c : Arc D → ℕ`,
     `2 * tauC3W D c ≤ 3 * nuC3W D c` (proved purely via `DATG.Core.BlossomMatching.tutte_berge_formula`
     on Tutte's `b`-factor reduction graph `tutteGraph J b λ` plus the exact odd-weight independent-set
     estimate on `J`).
   - `oriented_tuza_three_halves_privateArc`: Unweighted corollary `2 * tauC3 D ≤ 3 * nuC3 D`.
2. **Staton's `5 / 14` Theorem (`staton_subcubic_triangleFree_indep`):**
   - Complete self-contained formalization of Heckman–Thomas (2001).
3. **Helium B6 Theorem 1.1 — Multiplicity-≤2 Oriented `C₃`-Tuza (Zero Private Arcs Required):**
   - `triangleAdjGraph D`, `triangleAdjGraph_maxDeg_le_three`, `triangleAdjGraph_triangleFree`,
     `nuC3_eq_indepNum_dual`, `tauC3_eq_card_sub_matchingNum_dual`,
     `oriented_tuza_three_halves_multLeTwo`, `oriented_tuza_frac_seven_fifths_multLeTwo`.
4. **Helium B6 Corollary 1.2 — Hybrid Shared-Arc Gluing.**
-/

namespace DATG.Targets.Tuza.OrientedTuzaThreeHalves

open DATG.Core.BlossomMatching
open DATG.Core.TotalUnimodularity
open DATG.Core.HoleRotation
open DATG.Targets.NL.PartialFourTrees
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

/-- Any two distinct arcs of a directed triangle uniquely determine the triangle. -/
lemma dirTri_unique_of_two_arcs {D : Digraph V} (hOr : D.IsOriented)
    {t₁ t₂ : DirTri D} {e₁ e₂ : Arc D}
    (hne : e₁ ≠ e₂)
    (h11 : triHasArc D t₁ e₁) (h12 : triHasArc D t₁ e₂)
    (h21 : triHasArc D t₂ e₁) (h22 : triHasArc D t₂ e₂) : t₁ = t₂ := by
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
  · exfalso; have h2' : D.adj e₁.1.2 e₁.1.1 := by rw [hs1, ← hs2]; exact e₂.2
    exact hOr _ _ e₁.2 h2'
  · exfalso; have h2' : D.adj e₁.1.2 e₁.1.1 := by rw [hs2, ← hs1]; exact e₂.2
    exact hOr _ _ e₁.2 h2'
  · exact hcyc _ _ _ h1 h2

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

/-- Maximum size of an independent set of a finite simple graph `G`. -/
noncomputable def indepNum {W : Type*} [Fintype W] (G : SimpleGraph W) : ℕ :=
  (Finset.univ.powerset.filter (fun I : Finset W => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)).sup Finset.card

lemma card_le_indepNum {W : Type*} [Fintype W] {G : SimpleGraph W} {I : Finset W}
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) : I.card ≤ indepNum G :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hI⟩)

lemma exists_maxIndep {W : Type*} [Fintype W] (G : SimpleGraph W) :
    ∃ I : Finset W, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ I.card = indepNum G := by
  have hne : (Finset.univ.powerset.filter (fun I : Finset W =>
      ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)).Nonempty := ⟨∅, by simp⟩
  obtain ⟨I, hI, hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨I, (Finset.mem_filter.mp hI).2, hsup.symm⟩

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

/-- **Tutte–Berge Characterization for `tutteGraph G b u`:**
For any finite simple graph `G` and positive capacities `b : W → ℕ`, `u : Sym2 W → ℕ`,
there exist disjoint vertex subsets `S, T ⊆ W` such that
`2 * maxBMatching(G, b, u) = 2 * b(S) + 2 * u(E[T]) + ∑_{K ∈ comps(G - (S ∪ T))} (b(K) + u(E(K, T)) - [Odd])`. -/
private lemma tutte_bMatching_barrier {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (b : W → ℕ) (u : Sym2 W → ℕ)
    (hb_pos : ∀ v : W, 0 < b v) (hu_pos : ∀ e ∈ G.edgeFinset, 0 < u e) :
    ∃ (S T : Finset W) (fmax : ℕ),
      Disjoint S T ∧
      fmax = matchingNumber (tutteGraph G b u) - ∑ e ∈ G.edgeFinset, u e ∧
      (∀ f : Sym2 W → ℕ, IsBMatching G b u f → ∑ e ∈ G.edgeFinset, f e ≤ fmax) ∧
      2 * fmax =
        2 * (∑ v ∈ S, b v) + 2 * (∑ e ∈ innerEdges G T, u e) +
        ∑ K : (deleteVerts G (S ∪ T)).ConnectedComponent,
          let UK := (compVerts (deleteVerts G (S ∪ T)) K).image Subtype.val
          let valK := ∑ v ∈ UK, b v + ∑ e ∈ betweenEdges G UK T, u e
          if Odd valK then valK - 1 else valK := by
  let H := tutteGraph G b u
  -- Exact relation `matchingNumber H = (∑ e ∈ G.edgeFinset, u e) + fmax`.
  let fmax : ℕ := matchingNumber H - ∑ e ∈ G.edgeFinset, u e
  have hsum_u_le : ∑ e ∈ G.edgeFinset, u e ≤ matchingNumber H := by
    let Mg : Finset (Sym2 (TutteVert G b u)) :=
      G.edgeFinset.attach.biUnion fun e =>
        (Finset.univ : Finset (Fin (u e.1))).image fun k =>
          s(Sum.inr ⟨e, false, k⟩, Sum.inr ⟨e, true, k⟩)
    have hMg : IsMatching H Mg := by
      refine ⟨fun g hg => ?_, fun z => ?_⟩
      · obtain ⟨e, _, hg'⟩ := Finset.mem_biUnion.mp hg
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hg'
        rw [SimpleGraph.mem_edgeFinset]
        exact ⟨rfl, rfl, by decide⟩
      · refine Finset.card_le_one.mpr fun g₁ hg₁ g₂ hg₂ => ?_
        obtain ⟨hg₁M, hz₁⟩ := Finset.mem_filter.mp hg₁
        obtain ⟨hg₂M, hz₂⟩ := Finset.mem_filter.mp hg₂
        obtain ⟨e₁, _, h1⟩ := Finset.mem_biUnion.mp hg₁M
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨e₂, _, h2⟩ := Finset.mem_biUnion.mp hg₂M
        obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp h2
        rcases Sym2.mem_iff.mp hz₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hz₂ with h | h
        · have heq := Sum.inr.inj h
          have he : e₁ = e₂ := congrArg Sigma.fst heq
          subst he
          have hk : k₁ = k₂ := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
          subst hk; rfl
        · have heq := Sum.inr.inj h; have he : e₁ = e₂ := congrArg Sigma.fst heq; subst he
          exact absurd (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).1 (by decide)
        · have heq := Sum.inr.inj h; have he : e₁ = e₂ := congrArg Sigma.fst heq; subst he
          exact absurd (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).1 (by decide)
        · have heq := Sum.inr.inj h
          have he : e₁ = e₂ := congrArg Sigma.fst heq
          subst he
          have hk : k₁ = k₂ := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
          subst hk; rfl
    have hcard_Mg : Mg.card = ∑ e ∈ G.edgeFinset, u e := by
      have hdisj : ((G.edgeFinset.attach : Finset {e : Sym2 W // e ∈ G.edgeFinset}) :
          Set {e : Sym2 W // e ∈ G.edgeFinset}).PairwiseDisjoint (fun e =>
          (Finset.univ : Finset (Fin (u e.1))).image fun k =>
            s((Sum.inr ⟨e, false, k⟩ : TutteVert G b u), Sum.inr ⟨e, true, k⟩)) := by
        intro e₁ _ e₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro g h1 h2
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp h2
        rcases Sym2.eq_iff.mp heq with ⟨hl, _⟩ | ⟨hl, _⟩
        · exact hne (congrArg Sigma.fst (Sum.inr.inj hl)).symm
        · exact hne (congrArg Sigma.fst (Sum.inr.inj hl)).symm
      rw [Finset.card_biUnion hdisj, ← Finset.sum_attach G.edgeFinset u]
      exact Finset.sum_congr rfl fun e _ =>
        (Finset.card_image_of_injective _ fun k₁ k₂ heq => by
          rcases Sym2.eq_iff.mp heq with ⟨hl, _⟩ | ⟨hl, _⟩
          · exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hl)).2)).2
          · exact absurd (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hl)).2)).1 (by decide)).trans
          (Finset.card_fin _)
    exact hcard_Mg ▸ hMg.card_le_matchingNumber
  have hbmatch_le : ∀ f : Sym2 W → ℕ, IsBMatching G b u f → ∑ e ∈ G.edgeFinset, f e ≤ fmax := by
    intro f hf
    let Used (v : W) := Σ e : {e : Sym2 W // e ∈ G.edgeFinset}, {s : Bool // edgeEnd e s = v} × Fin (f e.1)
    have hcard_used : ∀ v : W, Fintype.card (Used v) ≤ b v := fun v => by
      rw [Fintype.card_sigma]
      calc ∑ e : {e : Sym2 W // e ∈ G.edgeFinset},
              Fintype.card ({s : Bool // edgeEnd e s = v} × Fin (f e.1))
          = ∑ e ∈ G.edgeFinset.attach, if v ∈ e.1 then f e.1 else 0 := by
              refine Finset.sum_bij (fun e _ => e) (fun _ _ => Finset.mem_attach _ _)
                (fun _ _ _ _ h => h) (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) fun e _ => ?_
              rw [Fintype.card_prod, Fintype.card_fin]
              by_cases hve : v ∈ e.1
              · obtain ⟨s₀, hs₀⟩ := (mem_edge_iff_exists_side e v).mp hve
                have hc1 : Fintype.card {s : Bool // edgeEnd e s = v} = 1 :=
                  Fintype.card_eq_one_iff.mpr ⟨⟨s₀, hs₀⟩, fun s =>
                    Subtype.ext (edgeEnd_unique_side e (s.2.trans hs₀.symm))⟩
                simp [hve, hc1]
              · have hc0 : Fintype.card {s : Bool // edgeEnd e s = v} = 0 :=
                  Fintype.card_eq_zero_iff.mpr ⟨fun s => hve ((mem_edge_iff_exists_side e v).mpr ⟨s.1, s.2⟩)⟩
                simp [hve, hc0]
        _ = ∑ e ∈ incidentEdges G v, f e := by
              rw [Finset.sum_attach G.edgeFinset (fun e => if v ∈ e then f e else 0),
                ← Finset.sum_filter]; rfl
        _ ≤ b v := hf.2.2 v
    have hinj_ex : ∀ v : W, ∃ ι : Used v → Fin (b v), Function.Injective ι := fun v => by
      obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Used v) (β := Fin (b v))
        (by simpa [Fintype.card_fin] using hcard_used v)
      exact ⟨ι, ι.injective⟩
    let ι (v : W) : Used v → Fin (b v) := (hinj_ex v).choose
    have hι_inj : ∀ v : W, Function.Injective (ι v) := fun v => (hinj_ex v).choose_spec
    let Mcell (e : {e : Sym2 W // e ∈ G.edgeFinset}) (k : Fin (u e.1)) :
        Finset (Sym2 (TutteVert G b u)) :=
      if hk : k.1 < f e.1 then
        {s(Sum.inl ⟨edgeEnd e false, ι (edgeEnd e false) ⟨e, ⟨false, rfl⟩, ⟨k.1, hk⟩⟩⟩,
           Sum.inr ⟨e, false, k⟩),
         s(Sum.inl ⟨edgeEnd e true, ι (edgeEnd e true) ⟨e, ⟨true, rfl⟩, ⟨k.1, hk⟩⟩⟩,
           Sum.inr ⟨e, true, k⟩)}
      else {s(Sum.inr ⟨e, false, k⟩, Sum.inr ⟨e, true, k⟩)}
    let M : Finset (Sym2 (TutteVert G b u)) :=
      G.edgeFinset.attach.biUnion fun e => (Finset.univ : Finset (Fin (u e.1))).biUnion (Mcell e)
    have hM_sub : M ⊆ H.edgeFinset := fun g hg => by
      obtain ⟨e, _, hg'⟩ := Finset.mem_biUnion.mp hg
      obtain ⟨k, _, hg''⟩ := Finset.mem_biUnion.mp hg'
      rw [SimpleGraph.mem_edgeFinset]
      dsimp only [Mcell] at hg''
      split_ifs at hg'' with hk
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hg''
        rcases hg'' with rfl | rfl <;> exact rfl
      · simp only [Finset.mem_singleton] at hg''; subst hg''; exact ⟨rfl, rfl, by decide⟩
    have hM_deg : ∀ z : TutteVert G b u, (M.filter fun g => z ∈ g).card ≤ 1 := by
      intro z
      refine Finset.card_le_one.mpr fun g₁ hg₁ g₂ hg₂ => ?_
      obtain ⟨h1M, hz1⟩ := Finset.mem_filter.mp hg₁
      obtain ⟨h2M, hz2⟩ := Finset.mem_filter.mp hg₂
      obtain ⟨e₁, _, h1'⟩ := Finset.mem_biUnion.mp h1M
      obtain ⟨k₁, _, h1''⟩ := Finset.mem_biUnion.mp h1'
      obtain ⟨e₂, _, h2'⟩ := Finset.mem_biUnion.mp h2M
      obtain ⟨k₂, _, h2''⟩ := Finset.mem_biUnion.mp h2'
      cases z with
      | inl p =>
        rcases p with ⟨v, i⟩
        dsimp only [Mcell] at h1'' h2''
        split_ifs at h1'' with hk1 <;> split_ifs at h2'' with hk2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1'' h2''
          have hex1 : ∃ s₁ : Bool, ∃ hs₁ : edgeEnd e₁ s₁ = v,
              ι v ⟨e₁, ⟨s₁, hs₁⟩, ⟨k₁.1, hk1⟩⟩ = i ∧
              g₁ = s(Sum.inl ⟨v, i⟩, Sum.inr ⟨e₁, s₁, k₁⟩) := by
            rcases h1'' with rfl | rfl
            · rcases Sym2.mem_iff.mp hz1 with h | h
              · have hs := Sigma.mk.inj (Sum.inl.inj h)
                have hv : edgeEnd e₁ false = v := hs.1.symm; subst hv
                exact ⟨false, rfl, (eq_of_heq hs.2).symm, by rw [(eq_of_heq hs.2).symm]⟩
              · cases h
            · rcases Sym2.mem_iff.mp hz1 with h | h
              · have hs := Sigma.mk.inj (Sum.inl.inj h)
                have hv : edgeEnd e₁ true = v := hs.1.symm; subst hv
                exact ⟨true, rfl, (eq_of_heq hs.2).symm, by rw [(eq_of_heq hs.2).symm]⟩
              · cases h
          have hex2 : ∃ s₂ : Bool, ∃ hs₂ : edgeEnd e₂ s₂ = v,
              ι v ⟨e₂, ⟨s₂, hs₂⟩, ⟨k₂.1, hk2⟩⟩ = i ∧
              g₂ = s(Sum.inl ⟨v, i⟩, Sum.inr ⟨e₂, s₂, k₂⟩) := by
            rcases h2'' with rfl | rfl
            · rcases Sym2.mem_iff.mp hz2 with h | h
              · have hs := Sigma.mk.inj (Sum.inl.inj h)
                have hv : edgeEnd e₂ false = v := hs.1.symm; subst hv
                exact ⟨false, rfl, (eq_of_heq hs.2).symm, by rw [(eq_of_heq hs.2).symm]⟩
              · cases h
            · rcases Sym2.mem_iff.mp hz2 with h | h
              · have hs := Sigma.mk.inj (Sum.inl.inj h)
                have hv : edgeEnd e₂ true = v := hs.1.symm; subst hv
                exact ⟨true, rfl, (eq_of_heq hs.2).symm, by rw [(eq_of_heq hs.2).symm]⟩
              · cases h
          obtain ⟨s₁, hs₁, hi1, rfl⟩ := hex1
          obtain ⟨s₂, hs₂, hi2, rfl⟩ := hex2
          have hu_eq := hι_inj v (hi1.trans hi2.symm)
          have he_eq : e₁ = e₂ := congrArg Sigma.fst hu_eq
          subst he_eq
          have hpair_eq := eq_of_heq (Sigma.mk.inj hu_eq).2
          have hs_eq : s₁ = s₂ := congrArg (fun p => p.1.1) hpair_eq
          have hk_eq : k₁ = k₂ := Fin.ext (congrArg (fun p => p.2.1) hpair_eq)
          subst hs_eq hk_eq; rfl
        · simp only [Finset.mem_singleton] at h2''; subst h2''; simp at hz2
        · simp only [Finset.mem_singleton] at h1''; subst h1''; simp at hz1
        · simp only [Finset.mem_singleton] at h1''; subst h1''; simp at hz1
      | inr q =>
        rcases q with ⟨e, s, k⟩
        have hmem_cell : ∀ (e' : {e : Sym2 W // e ∈ G.edgeFinset}) (k' : Fin (u e'.1))
            {g : Sym2 (TutteVert G b u)}, g ∈ Mcell e' k' →
            Sum.inr ⟨e, s, k⟩ ∈ g → e' = e ∧ k'.1 = k.1 := by
          intro e' k' g hg hzg
          dsimp only [Mcell] at hg
          split_ifs at hg with hk
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hg
            rcases hg with rfl | rfl
            · rcases Sym2.mem_iff.mp hzg with h | h
              · cases h
              · have heq := Sum.inr.inj h
                have he : e = e' := congrArg Sigma.fst heq; subst he
                exact ⟨rfl, (congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2).symm⟩
            · rcases Sym2.mem_iff.mp hzg with h | h
              · cases h
              · have heq := Sum.inr.inj h
                have he : e = e' := congrArg Sigma.fst heq; subst he
                exact ⟨rfl, (congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2).symm⟩
          · simp only [Finset.mem_singleton] at hg; subst hg
            rcases Sym2.mem_iff.mp hzg with h | h <;>
              (have heq := Sum.inr.inj h
               have he : e = e' := congrArg Sigma.fst heq; subst he
               exact ⟨rfl, (congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2).symm⟩)
        obtain ⟨he1, hk1e⟩ := hmem_cell e₁ k₁ h1'' hz1
        obtain ⟨he2, hk2e⟩ := hmem_cell e₂ k₂ h2'' hz2
        subst he1 he2
        have hke : k₁ = k₂ := Fin.ext (hk1e.trans hk2e.symm)
        subst hke
        dsimp only [Mcell] at h1'' h2''
        split_ifs at h1'' h2'' with hk
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1'' h2''
          rcases h1'' with rfl | rfl <;> rcases h2'' with rfl | rfl
          · rfl
          · exfalso; rcases Sym2.mem_iff.mp hz1 with h | h; cases h
            rcases Sym2.mem_iff.mp hz2 with h' | h'; cases h'
            have hs1 := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)).1
            have hs2 := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h')).2)).1
            rw [hs1] at hs2; cases hs2
          · exfalso; rcases Sym2.mem_iff.mp hz1 with h | h; cases h
            rcases Sym2.mem_iff.mp hz2 with h' | h'; cases h'
            have hs1 := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)).1
            have hs2 := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h')).2)).1
            rw [hs1] at hs2; cases hs2
          · rfl
        · simp only [Finset.mem_singleton] at h1'' h2''; rw [h1'', h2'']
    have hM_card : M.card = ∑ e ∈ G.edgeFinset, (u e + f e) := by
      have htag : ∀ (e : {e : Sym2 W // e ∈ G.edgeFinset}) (k : Fin (u e.1))
          (g : Sym2 (TutteVert G b u)), g ∈ Mcell e k →
          (∃ q, Sum.inr q ∈ g) ∧ (∀ q, Sum.inr q ∈ g → q.1 = e ∧ q.2.2.1 = k.1) := by
        intro e k g hg
        dsimp only [Mcell] at hg
        split_ifs at hg with hk
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl
          · refine ⟨⟨⟨e, false, k⟩, Sym2.mem_mk_right _ _⟩, fun q hq => ?_⟩
            rcases Sym2.mem_iff.mp hq with h | h
            · cases h
            · have heq := Sum.inr.inj h
              rcases q with ⟨qe, qs, qk⟩
              have he : qe = e := congrArg Sigma.fst heq; subst qe
              exact ⟨rfl, congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2⟩
          · refine ⟨⟨⟨e, true, k⟩, Sym2.mem_mk_right _ _⟩, fun q hq => ?_⟩
            rcases Sym2.mem_iff.mp hq with h | h
            · cases h
            · have heq := Sum.inr.inj h
              rcases q with ⟨qe, qs, qk⟩
              have he : qe = e := congrArg Sigma.fst heq; subst qe
              exact ⟨rfl, congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2⟩
        · simp only [Finset.mem_singleton] at hg; subst hg
          refine ⟨⟨⟨e, false, k⟩, Sym2.mem_mk_left _ _⟩, fun q hq => ?_⟩
          rcases Sym2.mem_iff.mp hq with h | h <;>
            (have heq := Sum.inr.inj h
             rcases q with ⟨qe, qs, qk⟩
             have he : qe = e := congrArg Sigma.fst heq; subst qe
             exact ⟨rfl, congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2⟩)
      have hdisj_e : ((G.edgeFinset.attach : Finset {e : Sym2 W // e ∈ G.edgeFinset}) :
          Set {e : Sym2 W // e ∈ G.edgeFinset}).PairwiseDisjoint
          (fun e => (Finset.univ : Finset (Fin (u e.1))).biUnion (Mcell e)) := by
        intro e₁ _ e₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro g h1 h2
        obtain ⟨k₁, _, h1'⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨k₂, _, h2'⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨⟨q, hq⟩, hall1⟩ := htag e₁ k₁ g h1'
        have hall2 := (htag e₂ k₂ g h2').2 q hq
        exact hne ((hall1 q hq).1.symm.trans hall2.1)
      rw [Finset.card_biUnion hdisj_e, ← Finset.sum_attach G.edgeFinset (fun e => u e + f e)]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hdisj_k : ((Finset.univ : Finset (Fin (u e.1))) : Set (Fin (u e.1))).PairwiseDisjoint (Mcell e) := by
        intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro g h1 h2
        obtain ⟨⟨q, hq⟩, hall1⟩ := htag e k₁ g h1
        have hall2 := (htag e k₂ g h2).2 q hq
        exact hne (Fin.ext ((hall1 q hq).2.symm.trans hall2.2))
      rw [Finset.card_biUnion hdisj_k]
      calc ∑ k : Fin (u e.1), (Mcell e k).card
          = ∑ k : Fin (u e.1), (1 + if k.1 < f e.1 then 1 else 0) :=
            Finset.sum_congr rfl fun k _ => by
              dsimp only [Mcell]
              split_ifs with hk
              · rw [Finset.card_pair (by
                  intro heq
                  rcases Sym2.eq_iff.mp heq with ⟨_, hr⟩ | ⟨hr, _⟩
                  · exact absurd (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hr)).2)).1 (by decide)
                  · cases hr)]
              · simp
        _ = u e.1 + f e.1 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one, ← Finset.card_filter]
            have hle := hf.2.1 e.1 e.2
            have hc : (Finset.univ.filter fun k : Fin (u e.1) => k.1 < f e.1).card = f e.1 := by
              calc _ = (Finset.range (f e.1)).card := Finset.card_bij (fun k _ => k.1)
                    (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
                    (fun k₁ _ k₂ _ h => Fin.ext h)
                    (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hle⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
                _ = f e.1 := Finset.card_range _
            omega
    have hle := IsMatching.card_le_matchingNumber (⟨hM_sub, hM_deg⟩ : IsMatching H M)
    rw [hM_card, Finset.sum_add_distrib] at hle
    omega
  -- Choose a Tutte–Berge barrier `U₀` maximizing `oddComponents (H - U) - |U|` and minimizing `|U|`.
  obtain ⟨Uinit, hTB⟩ := tutte_berge_formula H
  have hdef_max : ∀ U : Finset (TutteVert G b u),
      (oddComponents (deleteVerts H U) : ℤ) - (U.card : ℤ) ≤
      (Fintype.card (TutteVert G b u) : ℤ) - 2 * (matchingNumber H : ℤ) := by
    intro U
    obtain ⟨M₀, hM₀, hM₀c⟩ := exists_isMaxMatching H
    have hw := tutte_berge_weak H M₀ U hM₀
    rw [hM₀c] at hw; omega
  let OPT : Finset (Finset (TutteVert G b u)) := Finset.univ.filter fun U =>
    (oddComponents (deleteVerts H U) : ℤ) - (U.card : ℤ) =
    (Fintype.card (TutteVert G b u) : ℤ) - 2 * (matchingNumber H : ℤ)
  have hOPT_ne : OPT.Nonempty := ⟨Uinit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  obtain ⟨U, hU_opt, hU_min⟩ := Finset.exists_min_image OPT Finset.card hOPT_ne
  have hU_eq : (oddComponents (deleteVerts H U) : ℤ) - (U.card : ℤ) =
      (Fintype.card (TutteVert G b u) : ℤ) - 2 * (matchingNumber H : ℤ) :=
    (Finset.mem_filter.mp hU_opt).2
  -- General 1-vertex removal lemma: if `x ∈ U` has neighbors in `deleteVerts H U` belonging to
  -- at most 2 connected components, then `x ∉ U` (contradicts minimality of `U.card`!).
  have herase_contra : ∀ x ∈ U,
      (∃ Cset : Finset (deleteVerts H U).ConnectedComponent, Cset.card ≤ 2 ∧
        ∀ y : {z : TutteVert G b u // z ∉ U}, H.Adj x y.1 →
          (deleteVerts H U).connectedComponentMk y ∈ Cset) → False := by
    intro x hx ⟨Cset, hCcard, hCnb⟩
    let H₀ := deleteVerts H U
    let H₁ := deleteVerts H (U.erase x)
    let x₁ : {z : TutteVert G b u // z ∉ U.erase x} := ⟨x, Finset.notMem_erase x U⟩
    let ι : H₀ →g H₁ := ⟨fun y => ⟨y.1, fun hm => y.2 (Finset.mem_of_mem_erase hm)⟩, fun h => h⟩
    let fC : H₀.ConnectedComponent → H₁.ConnectedComponent := SimpleGraph.ConnectedComponent.map ι
    have hwalk_in : ∀ {a c : {z : TutteVert G b u // z ∉ U.erase x}}, H₁.Walk a c →
        (∀ w, H₁.Reachable a w → w ≠ x₁) →
        (ha : a.1 ∉ U) → (hc : c.1 ∉ U) → H₀.Reachable ⟨a.1, ha⟩ ⟨c.1, hc⟩ := by
      intro a c p; induction p with
      | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
      | @cons a m c ham p' ihp =>
        intro hno ha hc
        have hmne : m ≠ x₁ := hno m (SimpleGraph.Adj.reachable ham)
        have hmU : m.1 ∉ U := fun hm' => m.2 (Finset.mem_erase.mpr ⟨fun heq => hmne (Subtype.ext heq), hm'⟩)
        exact SimpleGraph.Reachable.trans
          (SimpleGraph.Adj.reachable (G := H₀) (u := ⟨a.1, ha⟩) (v := ⟨m.1, hmU⟩) ham)
          (ihp (fun w hw => hno w ((SimpleGraph.Adj.reachable ham).trans hw)) hmU hc)
    -- Components outside `Cset` map bijectively to components of `H₁` not equal to `comp(x₁)`.
    have hno_x : ∀ y : {z // z ∉ U}, H₀.connectedComponentMk y ∉ Cset → ¬ H₁.Reachable x₁ (ι y) := by
      intro y hy ⟨w⟩
      have hrev : ∀ {a c : {z // z ∉ U.erase x}}, H₁.Walk a c →
          c = x₁ → (ha_ne : a ≠ x₁) →
          ∃ z : {z // z ∉ U}, H.Adj x z.1 ∧ H₀.Reachable z
            ⟨a.1, fun hm => a.2 (Finset.mem_erase.mpr ⟨fun heq => ha_ne (Subtype.ext heq), hm⟩)⟩ := by
        intro a c p; induction p with
        | nil => intro hc ha; exact absurd hc ha
        | @cons a m c ham p' ihp =>
          intro hc ha
          by_cases hm : m = x₁
          · subst hm
            exact ⟨⟨a.1, fun hm' => a.2 (Finset.mem_erase.mpr ⟨fun heq => ha (Subtype.ext heq), hm'⟩)⟩,
              ham.symm, SimpleGraph.Reachable.refl _⟩
          · obtain ⟨z, hxz, hz⟩ := ihp hc hm
            exact ⟨z, hxz, hz.trans (SimpleGraph.Adj.reachable ham.symm)⟩
      have hyne : ι y ≠ x₁ := fun heq => y.2 ((congrArg Subtype.val heq) ▸ hx)
      obtain ⟨z, hxz, hz⟩ := hrev w.reverse rfl hyne
      exact hy ((SimpleGraph.ConnectedComponent.sound hz) ▸ hCnb z hxz)
    have hpres_size : ∀ K : H₀.ConnectedComponent, (∀ y : {z // z ∉ U}, H₀.connectedComponentMk y = K → ¬ H₁.Reachable x₁ (ι y)) →
        (compVerts H₁ (fC K)).card = (compVerts H₀ K).card := fun K hnoK => by
      exact (Finset.card_bij (s := compVerts H₀ K) (t := compVerts H₁ (fC K)) (fun y _ => ι y)
        (fun y hy => mem_compVerts.mpr (by
          change fC (H₀.connectedComponentMk y) = fC K
          rw [mem_compVerts.mp hy]))
        (fun y₁ _ y₂ _ heq => Subtype.ext (show y₁.1 = y₂.1 from congrArg (fun z : {v : TutteVert G b u // v ∉ U.erase x} => z.1) heq))
        (fun z hz => by
          obtain ⟨y₀, rfl⟩ := K.exists_rep
          have hreach : H₁.Reachable (ι y₀) z :=
            SimpleGraph.ConnectedComponent.exact (mem_compVerts.mp hz).symm
          have hzne : z ≠ x₁ := fun heq => hnoK y₀ rfl (by rw [← heq]; exact hreach.symm)
          have hzU : z.1 ∉ U := fun hm => z.2 (Finset.mem_erase.mpr ⟨fun heq => hzne (Subtype.ext heq), hm⟩)
          have hreach0 : H₀.Reachable y₀ ⟨z.1, hzU⟩ :=
            hwalk_in hreach.some (fun w hw heq => hnoK y₀ rfl (by rw [← heq]; exact hw.symm)) y₀.2 hzU
          exact ⟨⟨z.1, hzU⟩, mem_compVerts.mpr (SimpleGraph.ConnectedComponent.sound hreach0).symm, rfl⟩)).symm
    -- Let `Kx := H₁.connectedComponentMk x₁`. Every vertex of `Kx` is `x₁` or lies in some `K ∈ Cset`.
    let Kx : H₁.ConnectedComponent := H₁.connectedComponentMk x₁
    have hKx_card : (compVerts H₁ Kx).card =
        1 + ∑ K ∈ Cset.filter (fun K => fC K = Kx), (compVerts H₀ K).card := by
      have hpart : compVerts H₁ Kx = {x₁} ∪
          (Cset.filter (fun K => fC K = Kx)).biUnion fun K => (compVerts H₀ K).image ι := by
        ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
          Finset.mem_filter, Finset.mem_image, mem_compVerts]
        constructor
        · intro hz
          by_cases hzx : z = x₁
          · exact Or.inl hzx
          · right
            have hzU : z.1 ∉ U := fun hm => z.2 (Finset.mem_erase.mpr ⟨fun heq => hzx (Subtype.ext heq), hm⟩)
            let K := H₀.connectedComponentMk ⟨z.1, hzU⟩
            have hKeq : fC K = Kx := hz
            have hKC : K ∈ Cset := by
              by_contra hnot
              exact hno_x ⟨z.1, hzU⟩ hnot (SimpleGraph.ConnectedComponent.exact hKeq.symm)
            exact ⟨K, ⟨hKC, hKeq⟩, ⟨z.1, hzU⟩, rfl, rfl⟩
        · rintro (rfl | ⟨K, ⟨_, hKeq⟩, y, hy, rfl⟩)
          · rfl
          · change fC (H₀.connectedComponentMk y) = Kx; rw [hy, hKeq]
      have hdisj1 : Disjoint ({x₁} : Finset _)
          ((Cset.filter (fun K => fC K = Kx)).biUnion fun K => (compVerts H₀ K).image ι) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        rw [Finset.mem_singleton] at hz1; subst hz1
        obtain ⟨K, _, hK2⟩ := Finset.mem_biUnion.mp hz2
        obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hK2
        exact y.2 ((congrArg Subtype.val heq) ▸ hx)
      have hdisj2 : ((Cset.filter (fun K => fC K = Kx)) : Set H₀.ConnectedComponent).PairwiseDisjoint
          (fun K => (compVerts H₀ K).image ι) := fun K₁ _ K₂ _ hne => by
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro z h1 h2
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp h2
        have hyeq : y₁ = y₂ := Subtype.ext (show y₁.1 = y₂.1 from congrArg (fun z : {v : TutteVert G b u // v ∉ U.erase x} => z.1) heq.symm)
        subst hyeq
        exact hne ((mem_compVerts.mp hy₁).symm.trans (mem_compVerts.mp hy₂))
      rw [hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_singleton, Finset.card_biUnion hdisj2]
      congr 1; refine Finset.sum_congr rfl fun K _ =>
        Finset.card_image_of_injective _ (fun y₁ y₂ h => Subtype.ext (show y₁.1 = y₂.1 from congrArg (fun z : {v : TutteVert G b u // v ∉ U.erase x} => z.1) h))
    -- Every component in `Cset` has `fC K = Kx` (since `x` is adjacent to a vertex of `K` if non-empty; WLOG prune `Cset`).
    let Cact : Finset H₀.ConnectedComponent := Cset.filter fun K => fC K = Kx
    let Codd := Finset.univ.filter fun K : H₀.ConnectedComponent => Odd (compVerts H₀ K).card
    have hodd_ge : oddComponents H₀ ≤ oddComponents H₁ + 1 := by
      -- Map `Codd \ Cact` injectively into `oddComponents H₁` (avoiding `Kx`).
      let Cout := Codd \ Cact
      have hmap_in : ∀ K ∈ Cout, fC K ∈ Finset.univ.filter (fun K' : H₁.ConnectedComponent =>
          Odd (compVerts H₁ K').card) ∧ fC K ≠ Kx := by
        intro K hK
        obtain ⟨hKo, hKna⟩ := Finset.mem_sdiff.mp hK
        have hneKx : fC K ≠ Kx := by
          by_cases hKC : K ∈ Cset
          · intro heq; exact hKna (Finset.mem_filter.mpr ⟨hKC, heq⟩)
          · intro heq; obtain ⟨y₀, rfl⟩ := K.exists_rep
            exact hno_x y₀ hKC (SimpleGraph.ConnectedComponent.exact heq.symm)
        have hnoK : ∀ y : {z // z ∉ U}, H₀.connectedComponentMk y = K → ¬ H₁.Reachable x₁ (ι y) :=
          fun y hy hr => hneKx (by
            rw [← hy]
            exact (SimpleGraph.ConnectedComponent.sound hr).symm)
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hpres_size K hnoK) ▸ (Finset.mem_filter.mp hKo).2⟩, hneKx⟩
      have hmap_inj : Set.InjOn fC (Cout : Set H₀.ConnectedComponent) := by
        intro K₁ h1 K₂ h2 heq
        have hne1 : fC K₁ ≠ Kx := (hmap_in K₁ h1).2
        obtain ⟨y₁, rfl⟩ := K₁.exists_rep
        obtain ⟨y₂, rfl⟩ := K₂.exists_rep
        have hreach : H₁.Reachable (ι y₁) (ι y₂) := SimpleGraph.ConnectedComponent.exact heq
        have hreach0 : H₀.Reachable y₁ y₂ := hwalk_in hreach.some
          (fun w hw heq' => hne1 (SimpleGraph.ConnectedComponent.sound (heq' ▸ hw))) y₁.2 y₂.2
        exact SimpleGraph.ConnectedComponent.sound hreach0
      let O1 := Finset.univ.filter fun K' : H₁.ConnectedComponent => Odd (compVerts H₁ K').card
      have hCout_le : Cout.card ≤ (O1.erase Kx).card :=
        Finset.card_le_card_of_injOn fC
          (fun K hK => Finset.mem_erase.mpr ⟨(hmap_in K hK).2, (hmap_in K hK).1⟩) hmap_inj
      have hCact_card : (Codd ∩ Cact).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans
          ((Finset.card_le_card (Finset.filter_subset _ _)).trans hCcard)
      have hsplit : Cout.card + (Codd ∩ Cact).card = oddComponents H₀ := by
        dsimp only [Cout, Codd]
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
        unfold oddComponents; convert rfl
      have hKx_odd : (Codd ∩ Cact).card = 0 ∨ (Codd ∩ Cact).card = 2 →
          Odd (compVerts H₁ Kx).card := by
        intro hpar
        rw [hKx_card]
        have hcap_eq : (Codd ∩ Cact).card = (Cact.filter fun K => Odd (compVerts H₀ K).card).card := by
          congr 1; ext K
          simp only [Finset.mem_inter, Codd, Finset.mem_filter, Finset.mem_univ, true_and]
          exact and_comm
        have hsum_mod : (∑ K ∈ Cact, (compVerts H₀ K).card) % 2 =
            (Cact.filter fun K => Odd (compVerts H₀ K).card).card % 2 := by
          have : ∑ K ∈ Cact, (compVerts H₀ K).card % 2 =
              ∑ K ∈ Cact, if Odd (compVerts H₀ K).card then 1 else 0 :=
            Finset.sum_congr rfl fun K _ => by
              by_cases ho : Odd (compVerts H₀ K).card
              · rw [ite_eq_left ho, Nat.odd_iff.mp ho]
              · rw [ite_eq_right ho, Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)]
          rw [Finset.sum_nat_mod, this, ← Finset.card_filter]
        rw [Nat.odd_iff, Nat.add_mod, hsum_mod, ← hcap_eq]
        rcases hpar with h0 | h2
        · rw [h0]
        · rw [h2]
      have hO1_card : O1.card = oddComponents H₁ := by unfold oddComponents; convert rfl
      have hodd_le' : oddComponents H₀ ≤ oddComponents H₁ + 1 := by
        by_cases h2 : (Codd ∩ Cact).card = 2
        · have hKxO : Kx ∈ O1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKx_odd (Or.inr h2)⟩
          have hO1_eq : (O1.erase Kx).card + 1 = oddComponents H₁ := by
            rw [Finset.card_erase_of_mem hKxO, hO1_card]; have := Finset.card_pos.mpr ⟨Kx, hKxO⟩; omega
          omega
        · by_cases h0 : (Codd ∩ Cact).card = 0
          · have hKxO : Kx ∈ O1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKx_odd (Or.inl h0)⟩
            have hO1_eq : (O1.erase Kx).card + 1 = oddComponents H₁ := by
              rw [Finset.card_erase_of_mem hKxO, hO1_card]; have := Finset.card_pos.mpr ⟨Kx, hKxO⟩; omega
            omega
          · have h1 : (Codd ∩ Cact).card = 1 := by omega
            have hle : (O1.erase Kx).card ≤ oddComponents H₁ :=
              hO1_card ▸ Finset.card_le_card (Finset.erase_subset _ _)
            omega
      exact hodd_le'
    have hcard_er : (U.erase x).card + 1 = U.card := by
      rw [Finset.card_erase_of_mem hx]; have := Finset.card_pos.mpr ⟨x, hx⟩; omega
    have hdef_er := hdef_max (U.erase x)
    have hodd_ge' : oddComponents (deleteVerts H U) ≤ oddComponents (deleteVerts H (U.erase x)) + 1 := hodd_ge
    have hopt_er : U.erase x ∈ OPT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hmin_le := hU_min (U.erase x) hopt_er
    omega
  -- Property 1: For every `v : W`, either ALL copies of `v` lie in `U`, or NONE lie in `U`.
  have hS_all_or_none : ∀ v : W, (∀ i : Fin (b v), Sum.inl ⟨v, i⟩ ∈ U) ∨ (∀ i : Fin (b v), Sum.inl ⟨v, i⟩ ∉ U) := by
    intro v
    by_contra hmix
    push Not at hmix
    obtain ⟨⟨i₂, hi₂⟩, ⟨i₁, hi₁⟩⟩ := hmix
    -- `v_i1 ∈ U` and `v_i2 ∉ U` have identical neighborhoods!
    let K := (deleteVerts H U).connectedComponentMk ⟨Sum.inl ⟨v, i₂⟩, hi₂⟩
    refine herase_contra (Sum.inl ⟨v, i₁⟩) hi₁ ⟨{K}, by simp, fun ⟨yv, hy⟩ hadj => ?_⟩
    have hadj2 : (deleteVerts H U).Adj ⟨Sum.inl ⟨v, i₂⟩, hi₂⟩ ⟨yv, hy⟩ := by
      cases yv with
      | inl _ => exact False.elim hadj
      | inr _ => exact hadj
    simp only [Finset.mem_singleton]
    exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj2)).symm
  let S : Finset W := Finset.univ.filter fun v => ∀ i : Fin (b v), Sum.inl ⟨v, i⟩ ∈ U
  let Tpred (v : W) : Prop := v ∉ S ∧
    ∀ (e : {e : Sym2 W // e ∈ G.edgeFinset}) (s : Bool) (k : Fin (u e.1)),
      edgeEnd e s = v → Sum.inr ⟨e, s, k⟩ ∈ U
  let T : Finset W := Finset.univ.filter Tpred
  have hmemT : ∀ v : W, v ∈ T ↔ Tpred v := fun v => by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have hST_disj : Disjoint S T := Finset.disjoint_left.mpr fun v hvS hvT => ((hmemT v).mp hvT).1 hvS
  have hinl_iff : ∀ (v : W) (i : Fin (b v)), Sum.inl ⟨v, i⟩ ∈ U ↔ v ∈ S := fun v i => by
    constructor
    · intro h; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (hS_all_or_none v).resolve_right (fun hall => hall i h)
    · intro h; exact (Finset.mem_filter.mp h).2 i
  -- Property 2: `Sum.inr ⟨e, s, k⟩ ∈ U ↔ edgeEnd e s ∈ T`!
  have hinr_iff : ∀ (e : {e : Sym2 W // e ∈ G.edgeFinset}) (s : Bool) (k : Fin (u e.1)),
      Sum.inr ⟨e, s, k⟩ ∈ U ↔ edgeEnd e s ∈ T := by
    intro e s k
    constructor
    · intro h
      let v := edgeEnd e s
      have hvnS : v ∉ S := by
        intro hvS
        -- `g = inr ⟨e, s, k⟩` has at most 1 neighbor outside `U` (`inr ⟨e, !s, k⟩`).
        let g' : TutteVert G b u := Sum.inr ⟨e, !s, k⟩
        by_cases hg' : g' ∈ U
        · refine herase_contra _ h ⟨∅, by simp, fun ⟨yv, hy⟩ hadj => ?_⟩
          cases yv with
          | inl p =>
            have hpv : v = p.1 := hadj
            exact False.elim (hy ((hinl_iff p.1 p.2).mpr (hpv ▸ hvS)))
          | inr q =>
            rcases q with ⟨e', s', k'⟩; obtain ⟨he, hk, hs⟩ := hadj
            subst he
            have hk' : k' = k := Fin.ext hk.symm
            have hs' : s' = !s := by cases s <;> cases s' <;> first | rfl | exact absurd rfl hs
            subst hk' hs'; exact False.elim (hy hg')
        · refine herase_contra _ h ⟨{(deleteVerts H U).connectedComponentMk ⟨g', hg'⟩}, by simp, fun ⟨yv, hy⟩ hadj => ?_⟩
          simp only [Finset.mem_singleton]
          cases yv with
          | inl p =>
            have hpv : v = p.1 := hadj
            exact False.elim (hy ((hinl_iff p.1 p.2).mpr (hpv ▸ hvS)))
          | inr q =>
            rcases q with ⟨e', s', k'⟩; obtain ⟨he, hk, hs⟩ := hadj
            subst he
            have hk' : k' = k := Fin.ext hk.symm
            have hs' : s' = !s := by cases s <;> cases s' <;> first | rfl | exact absurd rfl hs
            subst hk' hs'; rfl
      refine (hmemT v).mpr ⟨hvnS, ?_⟩
      -- If `v` had ANY surviving gadget neighbor `h0 ∉ U`, all copies of `v` would share a single
      -- component `K₁`, so `inr ⟨e, s, k⟩` would touch at most 2 components (`K₁` and `comp(g')`), contradiction!
      by_contra hnot_all
      push Not at hnot_all
      obtain ⟨e₀, s₀, k₀, h0end, h0surv⟩ := hnot_all
      let h0 : {z : TutteVert G b u // z ∉ U} := ⟨Sum.inr ⟨e₀, s₀, k₀⟩, h0surv⟩
      let K₁ := (deleteVerts H U).connectedComponentMk h0
      have hall_v_K1 : ∀ (i : Fin (b v)) (hi : Sum.inl ⟨v, i⟩ ∉ U),
          (deleteVerts H U).connectedComponentMk ⟨Sum.inl ⟨v, i⟩, hi⟩ = K₁ := fun i hi =>
        SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (G := deleteVerts H U)
          (show H.Adj (Sum.inl ⟨v, i⟩) (Sum.inr ⟨e₀, s₀, k₀⟩) from h0end))
      let g' : TutteVert G b u := Sum.inr ⟨e, !s, k⟩
      by_cases hg' : g' ∈ U
      · refine herase_contra _ h ⟨{K₁}, by simp, fun ⟨yv, hy⟩ hadj => ?_⟩
        simp only [Finset.mem_singleton]
        cases yv with
        | inl p =>
          have hpv : p.1 = v := (show edgeEnd e s = p.1 from hadj).symm
          rcases p with ⟨pv, pi⟩; dsimp only at hpv; subst hpv
          exact hall_v_K1 pi hy
        | inr q =>
          rcases q with ⟨e', s', k'⟩; obtain ⟨he, hk, hs⟩ := hadj
          subst he; have hk' : k' = k := Fin.ext hk.symm
          have hs' : s' = !s := by cases s <;> cases s' <;> first | rfl | exact absurd rfl hs
          subst hk' hs'; exact False.elim (hy hg')
      · let K₂ := (deleteVerts H U).connectedComponentMk ⟨g', hg'⟩
        refine herase_contra _ h ⟨{K₁, K₂}, Finset.card_le_two, fun ⟨yv, hy⟩ hadj => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases yv with
        | inl p =>
          left; have hpv : p.1 = v := (show edgeEnd e s = p.1 from hadj).symm
          rcases p with ⟨pv, pi⟩; dsimp only at hpv; subst hpv
          exact hall_v_K1 pi hy
        | inr q =>
          right; rcases q with ⟨e', s', k'⟩; obtain ⟨he, hk, hs⟩ := hadj
          subst he; have hk' : k' = k := Fin.ext hk.symm
          have hs' : s' = !s := by cases s <;> cases s' <;> first | rfl | exact absurd rfl hs
          subst hk' hs'; rfl
    · intro hT; exact ((hmemT (edgeEnd e s)).mp hT).2 e s k rfl
  -- Exact count of `U.card`.
  have hU_card : U.card = (∑ v ∈ S, b v) + (∑ v ∈ T, ∑ e ∈ incidentEdges G v, u e) := by
    let US : Finset (TutteVert G b u) := U.filter fun z => match z with | Sum.inl _ => True | Sum.inr _ => False
    let UT : Finset (TutteVert G b u) := U.filter fun z => match z with | Sum.inl _ => False | Sum.inr _ => True
    have hUS_disj : Disjoint US UT := Finset.disjoint_left.mpr fun z h1 h2 => by
      cases z <;> simp [US, UT] at h1 h2
    have hU_eq_u : US ∪ UT = U := by
      ext z; cases z <;> simp [US, UT]
    have hUS_card : US.card = ∑ v ∈ S, b v := by
      have hsig : (S.sigma fun v => (Finset.univ : Finset (Fin (b v)))).card = ∑ v ∈ S, b v := by simp [Finset.card_sigma]
      rw [← hsig]
      refine Finset.card_bij
        (fun z hz => match z with
          | Sum.inl p => p
          | Sum.inr _ => ⟨Classical.choice (by
              have := (Finset.mem_filter.mp hz).2; simp at this),
              ⟨0, hb_pos _⟩⟩)
        (fun z hz => by
          cases z with
          | inl p => exact Finset.mem_sigma.mpr ⟨(hinl_iff p.1 p.2).mp (Finset.mem_filter.mp hz).1, Finset.mem_univ _⟩
          | inr _ => simp [US] at hz)
        (fun z₁ hz₁ z₂ hz₂ heq => by
          cases z₁ <;> cases z₂ <;> simp only [US, Finset.mem_filter, and_false] at hz₁ hz₂
          exact congrArg Sum.inl heq)
        (fun p hp => ⟨Sum.inl p,
          Finset.mem_filter.mpr ⟨(hinl_iff p.1 p.2).mpr (Finset.mem_sigma.mp hp).1, trivial⟩, rfl⟩)
    have hUT_card : UT.card = ∑ v ∈ T, ∑ e ∈ incidentEdges G v, u e := by
      let Tot := T.sigma fun v => (incidentEdges G v).sigma fun e => (Finset.univ : Finset (Fin (u e)))
      have hTot_card : Tot.card = ∑ v ∈ T, ∑ e ∈ incidentEdges G v, u e := by
        simp [Tot, Finset.card_sigma]
      rw [← hTot_card]
      symm
      refine Finset.card_bij
        (fun p hp =>
          let hpI := (Finset.mem_sigma.mp (Finset.mem_sigma.mp hp).2).1
          let e' : {e : Sym2 W // e ∈ G.edgeFinset} := ⟨p.2.1, (mem_incidentEdges.mp hpI).1⟩
          let s : Bool := (mem_edge_iff_exists_side e' p.1).mp (mem_incidentEdges.mp hpI).2 |>.choose
          (Sum.inr ⟨e', s, p.2.2⟩ : TutteVert G b u))
        (fun p hp => by
          obtain ⟨hpT, hp2⟩ := Finset.mem_sigma.mp hp
          obtain ⟨hpI, _⟩ := Finset.mem_sigma.mp hp2
          let e' : {e : Sym2 W // e ∈ G.edgeFinset} := ⟨p.2.1, (mem_incidentEdges.mp hpI).1⟩
          have hs_spec : edgeEnd e' _ = p.1 :=
            ((mem_edge_iff_exists_side e' p.1).mp (mem_incidentEdges.mp hpI).2).choose_spec
          exact Finset.mem_filter.mpr ⟨(hinr_iff _ _ _).mpr (hs_spec.symm ▸ hpT), trivial⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          obtain ⟨_, h12⟩ := Finset.mem_sigma.mp hp₁; obtain ⟨h1I, _⟩ := Finset.mem_sigma.mp h12
          obtain ⟨_, h22⟩ := Finset.mem_sigma.mp hp₂; obtain ⟨h2I, _⟩ := Finset.mem_sigma.mp h22
          have hq := Sum.inr.inj heq
          have he : p₁.2.1 = p₂.2.1 := congrArg (fun x => x.1.1) hq
          have hs1 := ((mem_edge_iff_exists_side ⟨p₁.2.1, (mem_incidentEdges.mp h1I).1⟩ p₁.1).mp (mem_incidentEdges.mp h1I).2).choose_spec
          have hs2 := ((mem_edge_iff_exists_side ⟨p₂.2.1, (mem_incidentEdges.mp h2I).1⟩ p₂.1).mp (mem_incidentEdges.mp h2I).2).choose_spec
          rcases p₁ with ⟨v₁, e₁, k₁⟩; rcases p₂ with ⟨v₂, e₂, k₂⟩
          dsimp only at he hq hs1 hs2; subst he
          have hpair := Prod.mk.inj (eq_of_heq (Sigma.mk.inj hq).2)
          have hv : v₁ = v₂ := by rw [← hs1, ← hs2, hpair.1]
          subst hv
          have hk : k₁ = k₂ := hpair.2
          subst hk; rfl)
        (fun z hz => by
          cases z with
          | inl _ => simp only [UT, Finset.mem_filter, and_false] at hz
          | inr q =>
            rcases q with ⟨e', s, k⟩
            have hvT : edgeEnd e' s ∈ T := (hinr_iff e' s k).mp (Finset.mem_filter.mp hz).1
            have hinc : e'.1 ∈ incidentEdges G (edgeEnd e' s) :=
              mem_incidentEdges.mpr ⟨e'.2, (mem_edge_iff_exists_side e' _).mpr ⟨s, rfl⟩⟩
            refine ⟨⟨edgeEnd e' s, e'.1, k⟩,
              Finset.mem_sigma.mpr ⟨hvT, Finset.mem_sigma.mpr ⟨hinc, Finset.mem_univ _⟩⟩, ?_⟩
            have hs_eq : ((mem_edge_iff_exists_side e' (edgeEnd e' s)).mp
                ((mem_edge_iff_exists_side e' _).mpr ⟨s, rfl⟩)).choose = s :=
              edgeEnd_unique_side e' (((mem_edge_iff_exists_side e' (edgeEnd e' s)).mp
                ((mem_edge_iff_exists_side e' _).mpr ⟨s, rfl⟩)).choose_spec)
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext hs_eq rfl))))
    rw [← hU_eq_u, Finset.card_union_of_disjoint hUS_disj, hUS_card, hUT_card]
  -- Exact count of `oddComponents (deleteVerts H U)`.
  let H₀ := deleteVerts H U
  let G₀ := deleteVerts G (S ∪ T)
  have hodd_count : oddComponents H₀ =
      (∑ v ∈ T, b v) + (∑ e ∈ betweenEdges G S T, u e) +
      (Finset.univ.filter fun K : G₀.ConnectedComponent =>
        let UK := (compVerts G₀ K).image Subtype.val
        Odd (∑ v ∈ UK, b v + ∑ e ∈ betweenEdges G UK T, u e)).card := by
    let O_T := Finset.univ.filter fun K : H₀.ConnectedComponent =>
      ∃ (v : W) (_ : v ∈ T) (i : Fin (b v)) (hi : Sum.inl ⟨v, i⟩ ∉ U), K = H₀.connectedComponentMk ⟨Sum.inl ⟨v, i⟩, hi⟩
    let O_ST := Finset.univ.filter fun K : H₀.ConnectedComponent =>
      ∃ (e : {e : Sym2 W // e ∈ G.edgeFinset}) (s : Bool) (k : Fin (u e.1))
        (_ : edgeEnd e s ∈ S) (_ : edgeEnd e (!s) ∈ T) (hi : Sum.inr ⟨e, s, k⟩ ∉ U),
        K = H₀.connectedComponentMk ⟨Sum.inr ⟨e, s, k⟩, hi⟩
    let O_G := Finset.univ.filter fun K : H₀.ConnectedComponent =>
      ∃ (v : W) (hv : v ∉ S ∪ T) (i : Fin (b v)) (hi : Sum.inl ⟨v, i⟩ ∉ U),
        K = H₀.connectedComponentMk ⟨Sum.inl ⟨v, i⟩, hi⟩ ∧ Odd (compVerts H₀ K).card
    have hOT_iso : ∀ (v : W) (hvT : v ∈ T) (i : Fin (b v)) (hi : Sum.inl ⟨v, i⟩ ∉ U) (w : {x // x ∉ U}),
        H₀.Reachable ⟨Sum.inl ⟨v, i⟩, hi⟩ w → w = ⟨Sum.inl ⟨v, i⟩, hi⟩ := by
      intro v hvT i hi w hr
      obtain ⟨pw⟩ := hr
      cases pw with
      | nil => rfl
      | @cons _ m _ ham _ =>
        cases hm : m.1 with
        | inl _ => change H.Adj (Sum.inl ⟨v, i⟩) m.1 at ham; rw [hm] at ham; exact False.elim ham
        | inr q =>
          rcases q with ⟨e, s, k⟩
          have hadj_eq : edgeEnd e s = v := by change H.Adj (Sum.inl ⟨v, i⟩) m.1 at ham; rw [hm] at ham; exact ham
          exact False.elim (m.2 (hm ▸ (hinr_iff e s k).mpr (hadj_eq ▸ hvT)))
    have hOST_iso : ∀ (e : {e : Sym2 W // e ∈ G.edgeFinset}) (s : Bool) (k : Fin (u e.1))
        (hS : edgeEnd e s ∈ S) (hT : edgeEnd e (!s) ∈ T) (hi : Sum.inr ⟨e, s, k⟩ ∉ U) (w : {x // x ∉ U}),
        H₀.Reachable ⟨Sum.inr ⟨e, s, k⟩, hi⟩ w → w = ⟨Sum.inr ⟨e, s, k⟩, hi⟩ := by
      intro e s k hS hT hi w hr
      obtain ⟨pw⟩ := hr
      cases pw with
      | nil => rfl
      | @cons _ m _ ham _ =>
        cases hm : m.1 with
        | inl p =>
          have hadj_eq : edgeEnd e s = p.1 := by change H.Adj (Sum.inr ⟨e, s, k⟩) m.1 at ham; rw [hm] at ham; exact ham
          exact False.elim (m.2 (hm ▸ (hinl_iff p.1 p.2).mpr (hadj_eq ▸ hS)))
        | inr q =>
          rcases q with ⟨e', s', k'⟩
          have hrel : e = e' ∧ k.1 = k'.1 ∧ s ≠ s' := by
            change H.Adj (Sum.inr ⟨e, s, k⟩) m.1 at ham; rw [hm] at ham; exact ham
          obtain ⟨he, hk, hs⟩ := hrel; subst he
          have hk' : k' = k := Fin.ext hk.symm
          have hs' : s' = !s := by cases s <;> cases s' <;> first | rfl | exact absurd rfl hs
          rw [hk', hs'] at hm
          exact False.elim (m.2 (hm ▸ (hinr_iff e (!s) k).mpr hT))
    -- Singleton size of `O_T` and `O_ST` components, and exact parity of `O_G` components.
    have hOT_odd : ∀ K ∈ O_T, Odd (compVerts H₀ K).card := by
      intro K hK
      obtain ⟨v, hvT, i, hi, rfl⟩ := (Finset.mem_filter.mp hK).2
      have hset : compVerts H₀ (H₀.connectedComponentMk ⟨Sum.inl ⟨v, i⟩, hi⟩) = {⟨Sum.inl ⟨v, i⟩, hi⟩} := by
        ext z; rw [mem_compVerts, Finset.mem_singleton]
        exact ⟨fun hz => hOT_iso v hvT i hi z (SimpleGraph.ConnectedComponent.exact hz).symm, fun h => h ▸ rfl⟩
      rw [hset, Finset.card_singleton]; exact odd_one
    have hOST_odd : ∀ K ∈ O_ST, Odd (compVerts H₀ K).card := by
      intro K hK
      obtain ⟨e, s, k, hS, hT, hi, rfl⟩ := (Finset.mem_filter.mp hK).2
      have hset : compVerts H₀ (H₀.connectedComponentMk ⟨Sum.inr ⟨e, s, k⟩, hi⟩) = {⟨Sum.inr ⟨e, s, k⟩, hi⟩} := by
        ext z; rw [mem_compVerts, Finset.mem_singleton]
        exact ⟨fun hz => hOST_iso e s k hS hT hi z (SimpleGraph.ConnectedComponent.exact hz).symm, fun h => h ▸ rfl⟩
      rw [hset, Finset.card_singleton]; exact odd_one
    -- Every odd component of `H₀` lies in `O_T`, `O_ST`, or `O_G` (mutually disjoint).
    have hcover : (Finset.univ.filter fun K : H₀.ConnectedComponent => Odd (compVerts H₀ K).card) =
        O_T ∪ O_ST ∪ O_G := by
      ext K; simp only [O_T, O_ST, O_G, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hoddK
        obtain ⟨z, rfl⟩ := K.exists_rep
        cases hz : z.1 with
        | inl p =>
          have hpnS : p.1 ∉ S := fun h => z.2 (hz ▸ (hinl_iff p.1 p.2).mpr h)
          by_cases hpT : p.1 ∈ T
          · left; left; exact ⟨p.1, hpT, p.2, hz ▸ z.2, by congr 1; exact Subtype.ext hz⟩
          · right; exact ⟨p.1, by simp [hpnS, hpT], p.2, hz ▸ z.2, by congr 1; exact Subtype.ext hz, hoddK⟩
        | inr q =>
          rcases q with ⟨e, s, k⟩
          have h1nT : edgeEnd e s ∉ T := fun h => z.2 (hz ▸ (hinr_iff e s k).mpr h)
          by_cases h1S : edgeEnd e s ∈ S
          · by_cases h2S : edgeEnd e (!s) ∈ S
            · exfalso
              have hnotU2 : Sum.inr ⟨e, !s, k⟩ ∉ U := fun hm =>
                ((hmemT _).mp ((hinr_iff e (!s) k).mp hm)).1 h2S
              have hset : compVerts H₀ (H₀.connectedComponentMk z) =
                  {z, ⟨Sum.inr ⟨e, !s, k⟩, hnotU2⟩} := by
                ext w; rw [mem_compVerts]; simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro hw
                  have hinv : ∀ {a c : {x // x ∉ U}}, H₀.Walk a c →
                      (a.1 = Sum.inr ⟨e, s, k⟩ ∨ a.1 = Sum.inr ⟨e, !s, k⟩) →
                      (c.1 = Sum.inr ⟨e, s, k⟩ ∨ c.1 = Sum.inr ⟨e, !s, k⟩) := by
                    intro a c r; induction r with
                    | nil => exact id
                    | @cons a m c ham _ ihr =>
                      intro ha; apply ihr
                      change H.Adj a.1 m.1 at ham
                      rcases ha with ha | ha <;> cases hm : m.1 with
                      | inl p =>
                        rw [ha, hm] at ham
                        exact False.elim (m.2 (hm ▸ (hinl_iff p.1 p.2).mpr (ham ▸ (by first | exact h1S | exact h2S))))
                      | inr q' =>
                        rw [ha, hm] at ham; rcases q' with ⟨e', s', k'⟩; obtain ⟨he, hk, hs⟩ := ham; subst he
                        have hk' : k' = k := Fin.ext hk.symm; subst hk'
                        cases s <;> cases s' <;> first | (exact Or.inl rfl) | (exact Or.inr rfl)
                  rcases hinv (SimpleGraph.ConnectedComponent.exact hw).symm.some (Or.inl hz) with h | h
                  · left; exact Subtype.ext (h.trans hz.symm)
                  · right; exact Subtype.ext h
                · rintro (rfl | rfl)
                  · rfl
                  · apply SimpleGraph.ConnectedComponent.sound; refine SimpleGraph.Adj.reachable ?_
                    change H.Adj _ z.1; rw [hz]; exact ⟨rfl, rfl, by cases s <;> decide⟩
              have hne2 : z ≠ ⟨Sum.inr ⟨e, !s, k⟩, hnotU2⟩ := by
                intro heq; have hval : z.1 = Sum.inr ⟨e, !s, k⟩ := congrArg Subtype.val heq
                rw [hz] at hval
                have hs_eq := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hval)).2)).1
                cases s <;> cases hs_eq
              change Odd (compVerts H₀ (H₀.connectedComponentMk z)).card at hoddK
              rw [hset, Finset.card_pair hne2] at hoddK
              obtain ⟨m, hm⟩ := hoddK; omega
            · by_cases h2T : edgeEnd e (!s) ∈ T
              · left; right; exact ⟨e, s, k, h1S, h2T, hz ▸ z.2, by congr 1; exact Subtype.ext hz⟩
              · right
                have h2in : Sum.inl ⟨edgeEnd e (!s), ⟨0, hb_pos _⟩⟩ ∉ U := fun hm => h2S ((hinl_iff _ _).mp hm)
                have h2'in : Sum.inr ⟨e, !s, k⟩ ∉ U := fun hm => h2T ((hinr_iff e (!s) k).mp hm)
                refine ⟨edgeEnd e (!s), by simp [h2S, h2T], ⟨0, hb_pos _⟩, h2in, ?_, hoddK⟩
                apply SimpleGraph.ConnectedComponent.sound
                have h12 : H₀.Adj z ⟨Sum.inr ⟨e, !s, k⟩, h2'in⟩ := by
                  change H.Adj z.1 _; rw [hz]; exact ⟨rfl, rfl, by cases s <;> decide⟩
                have h23 : H₀.Adj ⟨Sum.inr ⟨e, !s, k⟩, h2'in⟩ ⟨Sum.inl ⟨edgeEnd e (!s), ⟨0, hb_pos _⟩⟩, h2in⟩ := rfl
                exact (SimpleGraph.Adj.reachable h12).trans (SimpleGraph.Adj.reachable h23)
          · right
            have h1in : Sum.inl ⟨edgeEnd e s, ⟨0, hb_pos _⟩⟩ ∉ U := fun hm => h1S ((hinl_iff _ _).mp hm)
            refine ⟨edgeEnd e s, by simp [h1S, h1nT], ⟨0, hb_pos _⟩, h1in, ?_, hoddK⟩
            apply SimpleGraph.ConnectedComponent.sound
            exact SimpleGraph.Adj.reachable (by change H.Adj z.1 _; rw [hz]; rfl)
      · rintro ((h | h) | h)
        · exact hOT_odd K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · exact hOST_odd K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · obtain ⟨_, _, _, _, _, hoddK⟩ := h; exact hoddK
    -- Disjointness & cardinality identities for `O_T`, `O_ST`, `O_G`.
    have hdisj_TST : Disjoint O_T O_ST := Finset.disjoint_left.mpr fun K h1 h2 => by
      obtain ⟨v, hvT, i, hi, rfl⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨e, s, k, _, _, hi', heq⟩ := (Finset.mem_filter.mp h2).2
      have := hOT_iso v hvT i hi ⟨Sum.inr ⟨e, s, k⟩, hi'⟩ (SimpleGraph.ConnectedComponent.exact heq)
      cases congrArg Subtype.val this
    have hdisj_TG : Disjoint O_T O_G := Finset.disjoint_left.mpr fun K h1 h2 => by
      obtain ⟨v, hvT, i, hi, rfl⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨v', hv', i', hi', heq, _⟩ := (Finset.mem_filter.mp h2).2
      have := hOT_iso v hvT i hi ⟨Sum.inl ⟨v', i'⟩, hi'⟩ (SimpleGraph.ConnectedComponent.exact heq)
      have hv_eq : v' = v := congrArg (fun x => match x.1 with | Sum.inl p => p.1 | Sum.inr _ => v) this
      exact hv' (hv_eq ▸ Finset.mem_union_right S hvT)
    have hdisj_STG : Disjoint O_ST O_G := Finset.disjoint_left.mpr fun K h1 h2 => by
      obtain ⟨e, s, k, hS, hT, hi, rfl⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨v', _, i', hi', heq, _⟩ := (Finset.mem_filter.mp h2).2
      have := hOST_iso e s k hS hT hi ⟨Sum.inl ⟨v', i'⟩, hi'⟩ (SimpleGraph.ConnectedComponent.exact heq)
      cases congrArg Subtype.val this
    have hOT_card : O_T.card = ∑ v ∈ T, b v := by
      have : (T.sigma fun v => (Finset.univ : Finset (Fin (b v)))).card = ∑ v ∈ T, b v := by simp [Finset.card_sigma]
      rw [← this]
      refine (Finset.card_bij
        (fun p hp => H₀.connectedComponentMk ⟨Sum.inl p, fun hm =>
          ((hmemT p.1).mp (Finset.mem_sigma.mp hp).1).1 ((hinl_iff p.1 p.2).mp hm)⟩)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, (Finset.mem_sigma.mp hp).1, p.2, _, rfl⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have := hOT_iso p₁.1 (Finset.mem_sigma.mp hp₁).1 p₁.2 _ _ (SimpleGraph.ConnectedComponent.exact heq)
          exact (Sum.inl.inj (congrArg Subtype.val this)).symm)
        (fun K hK => by
          obtain ⟨v, hvT, i, hi, rfl⟩ := (Finset.mem_filter.mp hK).2
          exact ⟨⟨v, i⟩, Finset.mem_sigma.mpr ⟨hvT, Finset.mem_univ _⟩, rfl⟩)).symm
    have hOST_card : O_ST.card = ∑ e ∈ betweenEdges G S T, u e := by
      let B := (betweenEdges G S T).sigma fun e => (Finset.univ : Finset (Fin (u e)))
      have hBcard : B.card = ∑ e ∈ betweenEdges G S T, u e := by simp [B, Finset.card_sigma]
      rw [← hBcard]
      have hside_spec : ∀ (e' : {e : Sym2 W // e ∈ G.edgeFinset}), e'.1 ∈ betweenEdges G S T →
          let s := if edgeEnd e' false ∈ S then false else true
          edgeEnd e' s ∈ S ∧ edgeEnd e' (!s) ∈ T := by
        intro e' heB
        obtain ⟨_, a, haS, c, hcT, heq⟩ := mem_betweenEdges.mp heB
        have hspec : s(a, c) = s(edgeLo e', edgeHi e') := heq ▸ (edgeLo_hi_spec e').1
        rcases Sym2.eq_iff.mp hspec with ⟨hlo, hhi⟩ | ⟨hhi, hlo⟩
        · have hloS : edgeEnd e' false ∈ S := by dsimp only [edgeEnd]; rwa [← hlo]
          have hhiT : edgeEnd e' true ∈ T := by dsimp only [edgeEnd]; rwa [← hhi]
          exact ⟨by rwa [ite_eq_left hloS], by rwa [ite_eq_left hloS]⟩
        · have hloT : edgeEnd e' false ∈ T := by dsimp only [edgeEnd]; rwa [← hlo]
          have hhiS : edgeEnd e' true ∈ S := by dsimp only [edgeEnd]; rwa [← hhi]
          have hloNS : edgeEnd e' false ∉ S := fun h => Finset.disjoint_left.mp hST_disj h hloT
          exact ⟨by rwa [ite_eq_right hloNS], by rwa [ite_eq_right hloNS]⟩
      refine (Finset.card_bij
        (fun p hp =>
          let e' : {e : Sym2 W // e ∈ G.edgeFinset} := ⟨p.1, (mem_betweenEdges.mp (Finset.mem_sigma.mp hp).1).1⟩
          let s : Bool := if edgeEnd e' false ∈ S then false else true
          H₀.connectedComponentMk ⟨Sum.inr ⟨e', s, p.2⟩, fun hm =>
            Finset.disjoint_left.mp hST_disj (hside_spec e' (Finset.mem_sigma.mp hp).1).1 ((hinr_iff e' s p.2).mp hm)⟩)
        (fun p hp => by
          obtain ⟨hpB, _⟩ := Finset.mem_sigma.mp hp
          let e' : {e : Sym2 W // e ∈ G.edgeFinset} := ⟨p.1, (mem_betweenEdges.mp hpB).1⟩
          have hs := hside_spec e' hpB
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', _, p.2, hs.1, hs.2, _, rfl⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          let e1' : {e : Sym2 W // e ∈ G.edgeFinset} := ⟨p₁.1, (mem_betweenEdges.mp (Finset.mem_sigma.mp hp₁).1).1⟩
          have hs1 := hside_spec e1' (Finset.mem_sigma.mp hp₁).1
          have hval := congrArg Subtype.val (hOST_iso e1' _ p₁.2 hs1.1 hs1.2 _ _ (SimpleGraph.ConnectedComponent.exact heq))
          have hq := Sum.inr.inj hval
          have he : p₂.1 = p₁.1 := congrArg (fun x => x.1.1) hq
          rcases p₁ with ⟨e₁, k₁⟩; rcases p₂ with ⟨e₂, k₂⟩
          dsimp only at he hq; subst he
          exact Sigma.ext rfl (heq_of_eq (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hq).2)).2.symm))
        (fun K hK => by
          obtain ⟨e', s, k, hS, hT, hi, rfl⟩ := (Finset.mem_filter.mp hK).2
          have heB : e'.1 ∈ betweenEdges G S T := mem_betweenEdges.mpr
            ⟨e'.2, edgeEnd e' s, hS, edgeEnd e' (!s), hT, by
              rw [(edgeLo_hi_spec e').1]; cases s <;> simp [edgeEnd, Sym2.eq_swap]⟩
          have hs_eq : (if edgeEnd e' false ∈ S then false else true) = s := by
            cases s
            · exact ite_eq_left hS
            · exact ite_eq_right (fun h => Finset.disjoint_left.mp hST_disj h hT)
          refine ⟨⟨e'.1, k⟩, Finset.mem_sigma.mpr ⟨heB, Finset.mem_univ _⟩, ?_⟩
          exact congrArg H₀.connectedComponentMk (Subtype.ext
            (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext hs_eq rfl))))))).symm
    -- Exact bijection between `O_G` and odd components of `G₀` (`b(UK) + u(betweenEdges UK T)` odd).
    have hOG_card : O_G.card =
        (Finset.univ.filter fun K : G₀.ConnectedComponent =>
          Odd (∑ v ∈ (compVerts G₀ K).image Subtype.val, b v +
               ∑ e ∈ betweenEdges G ((compVerts G₀ K).image Subtype.val) T, u e)).card := by
      -- Map each component `KG` of `G₀` to the component `KH` of `H₀` containing its vertex copies.
      let liftG (KG : G₀.ConnectedComponent) : H₀.ConnectedComponent :=
        let v := KG.exists_rep.choose
        H₀.connectedComponentMk ⟨Sum.inl ⟨v.1, ⟨0, hb_pos _⟩⟩, fun hm => v.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩
      have hsame_copies : ∀ (x : W) (hx : x ∉ S ∪ T) (i j : Fin (b x)),
          H₀.Reachable
            ⟨Sum.inl ⟨x, i⟩, fun hm => hx (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩
            ⟨Sum.inl ⟨x, j⟩, fun hm => hx (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩ := by
        intro x hx i j
        have hxT : x ∉ T := fun h => hx (Finset.mem_union_right S h)
        have hxnS : x ∉ S := fun h => hx (Finset.mem_union_left T h)
        have hex : ∃ (e : {e : Sym2 W // e ∈ G.edgeFinset}) (s : Bool) (k : Fin (u e.1)),
            edgeEnd e s = x ∧ Sum.inr ⟨e, s, k⟩ ∉ U := by
          by_contra hno; push Not at hno
          exact hxT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxnS, hno⟩)
        obtain ⟨e, s, k, hend, hsurv⟩ := hex
        have h1 : H₀.Adj
            ⟨Sum.inl ⟨x, i⟩, fun hm => hx (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩
            ⟨Sum.inr ⟨e, s, k⟩, hsurv⟩ := hend
        have h2 : H₀.Adj
            ⟨Sum.inr ⟨e, s, k⟩, hsurv⟩
            ⟨Sum.inl ⟨x, j⟩, fun hm => hx (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩ := hend
        exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)
      have hreach_G_to_H : ∀ {x y : {v : W // v ∉ S ∪ T}} (i : Fin (b x.1)) (j : Fin (b y.1)),
          G₀.Reachable x y →
          H₀.Reachable
            ⟨Sum.inl ⟨x.1, i⟩, fun hm => x.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩
            ⟨Sum.inl ⟨y.1, j⟩, fun hm => y.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩ := by
        intro x y i j ⟨w⟩
        induction w with
        | nil => exact hsame_copies _ _ i j
        | @cons a m c ham _ ih =>
          let e' : {e : Sym2 W // e ∈ G.edgeFinset} := ⟨s(a.1, m.1), mem_edgeFinset_adj.mpr ham⟩
          have ha_mem : a.1 ∈ e'.1 := Sym2.mem_mk_left _ _
          have hm_mem : m.1 ∈ e'.1 := Sym2.mem_mk_right _ _
          obtain ⟨sa, hsa⟩ := (mem_edge_iff_exists_side e' a.1).mp ha_mem
          obtain ⟨sm, hsm⟩ := (mem_edge_iff_exists_side e' m.1).mp hm_mem
          have hne_s : sa ≠ sm := fun heq => G.ne_of_adj ham (hsa.symm.trans (heq ▸ hsm))
          let k0 : Fin (u e'.1) := ⟨0, hu_pos e'.1 e'.2⟩
          have hga : Sum.inr ⟨e', sa, k0⟩ ∉ U := fun hm =>
            a.2 (Finset.mem_union_right S (hsa ▸ (hinr_iff e' sa k0).mp hm))
          have hgm : Sum.inr ⟨e', sm, k0⟩ ∉ U := fun hm =>
            m.2 (Finset.mem_union_right S (hsm ▸ (hinr_iff e' sm k0).mp hm))
          have h1 : H₀.Adj ⟨Sum.inl ⟨a.1, i⟩, fun hm => a.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩
              ⟨Sum.inr ⟨e', sa, k0⟩, hga⟩ := hsa
          have h2 : H₀.Adj ⟨Sum.inr ⟨e', sa, k0⟩, hga⟩ ⟨Sum.inr ⟨e', sm, k0⟩, hgm⟩ := ⟨rfl, rfl, hne_s⟩
          have h3 : H₀.Adj ⟨Sum.inr ⟨e', sm, k0⟩, hgm⟩
              ⟨Sum.inl ⟨m.1, ⟨0, hb_pos _⟩⟩, fun hm => m.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩ := hsm
          exact ((SimpleGraph.Adj.reachable h1).trans
            ((SimpleGraph.Adj.reachable h2).trans (SimpleGraph.Adj.reachable h3))).trans
            (ih ⟨0, hb_pos _⟩ j)
      have hreach_H_to_G : ∀ {x y : {v : W // v ∉ S ∪ T}} (i : Fin (b x.1)) (j : Fin (b y.1)),
          H₀.Reachable
            ⟨Sum.inl ⟨x.1, i⟩, fun hm => x.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩
            ⟨Sum.inl ⟨y.1, j⟩, fun hm => y.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩ →
          G₀.Reachable x y := by
        intro x y i j ⟨w⟩
        let KG := G₀.connectedComponentMk x
        -- Clean invariant: any vertex reachable from `x` in `H₀` satisfies `P z`.
        let P (z : TutteVert G b u) : Prop := match z with
          | Sum.inl p => ∃ hp : p.1 ∉ S ∪ T, G₀.connectedComponentMk ⟨p.1, hp⟩ = KG
          | Sum.inr ⟨e, s, _⟩ =>
              (∃ hp : edgeEnd e s ∉ S ∪ T, G₀.connectedComponentMk ⟨edgeEnd e s, hp⟩ = KG) ∨
              (edgeEnd e s ∈ S ∧ ∃ hp : edgeEnd e (!s) ∉ S ∪ T, G₀.connectedComponentMk ⟨edgeEnd e (!s), hp⟩ = KG)
        have hinv' : ∀ {a c : {z : TutteVert G b u // z ∉ U}}, H₀.Walk a c → P a.1 → P c.1 := by
          intro a c p; induction p with
          | nil => exact id
          | @cons a m c ham _ ih =>
            intro ha; apply ih
            change H.Adj a.1 m.1 at ham
            cases h1 : a.1 with
            | inl p1 =>
              rw [h1] at ha
              cases h2 : m.1 with
              | inl p2 => rw [h1, h2] at ham; exact False.elim ham
              | inr q2 =>
                rw [h1, h2] at ham; rcases q2 with ⟨e2, s2, k2⟩
                change edgeEnd e2 s2 = p1.1 at ham
                left; rw [ham]; exact ha
            | inr q1 =>
              rw [h1] at ha; rcases q1 with ⟨e1, s1, k1⟩
              cases h2 : m.1 with
              | inl p2 =>
                rw [h1, h2] at ham
                change edgeEnd e1 s1 = p2.1 at ham
                rcases ha with ha | ⟨hS, _⟩
                · rw [ham] at ha; exact ha
                · exact False.elim (m.2 (h2 ▸ (hinl_iff p2.1 p2.2).mpr (ham ▸ hS)))
              | inr q2 =>
                rw [h1, h2] at ham; rcases q2 with ⟨e2, s2, k2⟩
                obtain ⟨he, _, hs⟩ := ham; subst he
                have hs2 : s2 = !s1 := by cases s1 <;> cases s2 <;> first | rfl | exact absurd rfl hs
                subst hs2
                rcases ha with ⟨hp1, hc1⟩ | ⟨hS1, hp2, hc2⟩
                · by_cases hS2 : edgeEnd e1 (!s1) ∈ S
                  · right; exact ⟨hS2, by rw [Bool.not_not]; exact ⟨hp1, hc1⟩⟩
                  · have hT2 : edgeEnd e1 (!s1) ∉ T := fun hm => m.2 (h2 ▸ (hinr_iff e1 (!s1) k2).mpr hm)
                    have hp2 : edgeEnd e1 (!s1) ∉ S ∪ T := by simp [hS2, hT2]
                    have hadj : G₀.Adj ⟨edgeEnd e1 s1, hp1⟩ ⟨edgeEnd e1 (!s1), hp2⟩ := by
                      change G.Adj (edgeEnd e1 s1) (edgeEnd e1 (!s1))
                      have h := (edgeLo_hi_spec e1).2.1
                      cases s1 <;> [exact h; exact h.symm]
                    left; refine ⟨hp2, ?_⟩
                    exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)).symm.trans hc1
                · left; exact ⟨hp2, hc2⟩
        have hyP := hinv' w ⟨x.2, rfl⟩
        obtain ⟨hy', hceq⟩ := hyP
        exact SimpleGraph.ConnectedComponent.exact hceq.symm
      -- Exact parity of `compVerts H₀ (liftG KG)`.
      have hlift_parity : ∀ KG : G₀.ConnectedComponent,
          let UK := (compVerts G₀ KG).image Subtype.val
          (compVerts H₀ (liftG KG)).card % 2 =
            (∑ v ∈ UK, b v + ∑ e ∈ betweenEdges G UK T, u e) % 2 := by
        intro KG
        let UK := (compVerts G₀ KG).image Subtype.val
        let x₀ := KG.exists_rep.choose
        have hx₀ : G₀.connectedComponentMk x₀ = KG := KG.exists_rep.choose_spec
        let P (z : TutteVert G b u) : Prop := match z with
          | Sum.inl p => p.1 ∈ UK
          | Sum.inr ⟨e, s, _⟩ =>
              edgeEnd e s ∈ UK ∨ (edgeEnd e s ∈ S ∧ edgeEnd e (!s) ∈ UK)
        have hmem_iff : ∀ z : {w // w ∉ U}, H₀.connectedComponentMk z = liftG KG ↔ P z.1 := by
          intro z
          constructor
          · intro hz
            have hreach : H₀.Reachable
                ⟨Sum.inl ⟨x₀.1, ⟨0, hb_pos _⟩⟩, fun hm => x₀.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩ z :=
              SimpleGraph.ConnectedComponent.exact hz.symm
            have hinv : ∀ {a c : {w // w ∉ U}}, H₀.Walk a c → P a.1 → P c.1 := by
              intro a c p; induction p with
              | nil => exact id
              | @cons a m c ham _ ih =>
                intro ha; apply ih
                change H.Adj a.1 m.1 at ham
                cases h1 : a.1 with
                | inl p1 =>
                  rw [h1] at ha
                  cases h2 : m.1 with
                  | inl p2 => rw [h1, h2] at ham; exact False.elim ham
                  | inr q2 =>
                    rw [h1, h2] at ham; rcases q2 with ⟨e2, s2, k2⟩
                    change edgeEnd e2 s2 = p1.1 at ham; left; rw [ham]; exact ha
                | inr q1 =>
                  rw [h1] at ha; rcases q1 with ⟨e1, s1, k1⟩
                  cases h2 : m.1 with
                  | inl p2 =>
                    rw [h1, h2] at ham; change edgeEnd e1 s1 = p2.1 at ham
                    rcases ha with ha | ⟨hS, _⟩
                    · rw [ham] at ha; exact ha
                    · exact False.elim (m.2 (h2 ▸ (hinl_iff p2.1 p2.2).mpr (ham ▸ hS)))
                  | inr q2 =>
                    rw [h1, h2] at ham; rcases q2 with ⟨e2, s2, k2⟩
                    obtain ⟨he, _, hs⟩ := ham; subst he
                    have hs2 : s2 = !s1 := by cases s1 <;> cases s2 <;> first | rfl | exact absurd rfl hs
                    subst hs2
                    rcases ha with hUK1 | ⟨hS1, hUK2⟩
                    · by_cases hS2 : edgeEnd e1 (!s1) ∈ S
                      · right; exact ⟨hS2, by simpa [Bool.not_not] using hUK1⟩
                      · have hT2 : edgeEnd e1 (!s1) ∉ T := fun hm => m.2 (h2 ▸ (hinr_iff e1 (!s1) k2).mpr hm)
                        have hp2 : edgeEnd e1 (!s1) ∉ S ∪ T := by simp [hS2, hT2]
                        obtain ⟨v1, hv1, hv1eq⟩ := Finset.mem_image.mp hUK1
                        have hadj : G₀.Adj v1 ⟨edgeEnd e1 (!s1), hp2⟩ := by
                          have h := (edgeLo_hi_spec e1).2.1
                          change G.Adj v1.1 (edgeEnd e1 (!s1))
                          rw [hv1eq]; cases s1 <;> [exact h; exact h.symm]
                        left
                        refine Finset.mem_image.mpr ⟨⟨edgeEnd e1 (!s1), hp2⟩, mem_compVerts.mpr ?_, rfl⟩
                        exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)).symm.trans
                          (mem_compVerts.mp hv1)
                    · left; exact hUK2
            exact hinv hreach.some (Finset.mem_image.mpr ⟨x₀, mem_compVerts.mpr hx₀, rfl⟩)
          · intro hP
            cases hz : z.1 with
            | inl p =>
              rw [hz] at hP
              obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hP
              have hxy : G₀.Reachable x₀ y :=
                SimpleGraph.ConnectedComponent.exact (hx₀.trans (mem_compVerts.mp hy).symm)
              have hr := hreach_G_to_H ⟨0, hb_pos _⟩ (hyeq.symm ▸ p.2) hxy
              have hzeq : z = ⟨Sum.inl ⟨y.1, hyeq.symm ▸ p.2⟩, fun hm => y.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))⟩ := by
                rcases p with ⟨pv, pi⟩; dsimp only at hyeq; subst hyeq
                exact Subtype.ext hz
              rw [hzeq]; exact (SimpleGraph.ConnectedComponent.sound hr).symm
            | inr q =>
              rcases q with ⟨e, s, k⟩
              rw [hz] at hP
              rcases hP with hUK | ⟨hS, hUK'⟩
              · obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hUK
                have hxy : G₀.Reachable x₀ y :=
                  SimpleGraph.ConnectedComponent.exact (hx₀.trans (mem_compVerts.mp hy).symm)
                have hy_in : Sum.inl ⟨y.1, ⟨0, hb_pos _⟩⟩ ∉ U := fun hm =>
                  y.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))
                have hr1 := hreach_G_to_H ⟨0, hb_pos _⟩ ⟨0, hb_pos _⟩ hxy
                have hstep : H₀.Adj ⟨Sum.inl ⟨y.1, ⟨0, hb_pos _⟩⟩, hy_in⟩ z := by
                  change H.Adj _ z.1; rw [hz]; exact hyeq.symm
                exact (SimpleGraph.ConnectedComponent.sound (hr1.trans (SimpleGraph.Adj.reachable hstep))).symm
              · obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hUK'
                have hxy : G₀.Reachable x₀ y :=
                  SimpleGraph.ConnectedComponent.exact (hx₀.trans (mem_compVerts.mp hy).symm)
                have hy_in : Sum.inl ⟨y.1, ⟨0, hb_pos _⟩⟩ ∉ U := fun hm =>
                  y.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm))
                have hg_in : Sum.inr ⟨e, !s, k⟩ ∉ U := fun hm =>
                  y.2 (Finset.mem_union_right S (hyeq ▸ (hinr_iff e (!s) k).mp hm))
                have hr1 := hreach_G_to_H ⟨0, hb_pos _⟩ ⟨0, hb_pos _⟩ hxy
                have hstep1 : H₀.Adj ⟨Sum.inl ⟨y.1, ⟨0, hb_pos _⟩⟩, hy_in⟩ ⟨Sum.inr ⟨e, !s, k⟩, hg_in⟩ := hyeq.symm
                have hstep2 : H₀.Adj ⟨Sum.inr ⟨e, !s, k⟩, hg_in⟩ z := by
                  change H.Adj _ z.1; rw [hz]; exact ⟨rfl, rfl, by cases s <;> decide⟩
                exact (SimpleGraph.ConnectedComponent.sound
                  (hr1.trans ((SimpleGraph.Adj.reachable hstep1).trans (SimpleGraph.Adj.reachable hstep2)))).symm
        -- Partition `compVerts H₀ (liftG KG)` into 3 disjoint parts: `PV`, `Pcut`, `Ppair`.
        let PV := (compVerts H₀ (liftG KG)).filter fun z => match z.1 with | Sum.inl _ => True | Sum.inr _ => False
        let Pcut := (compVerts H₀ (liftG KG)).filter fun z => match z.1 with
          | Sum.inl _ => False | Sum.inr ⟨e, s, _⟩ => edgeEnd e s ∈ UK ∧ edgeEnd e (!s) ∈ T
        let Ppair := (compVerts H₀ (liftG KG)).filter fun z => match z.1 with
          | Sum.inl _ => False | Sum.inr ⟨e, s, _⟩ => ¬ (edgeEnd e s ∈ UK ∧ edgeEnd e (!s) ∈ T)
        have hPV_card : PV.card = ∑ v ∈ UK, b v := by
          have hsig : (UK.sigma fun v => (Finset.univ : Finset (Fin (b v)))).card = ∑ v ∈ UK, b v := by simp [Finset.card_sigma]
          rw [← hsig]
          refine Finset.card_bij
            (fun z hz => match z.1 with
              | Sum.inl p => p
              | Sum.inr _ => ⟨x₀.1, ⟨0, hb_pos _⟩⟩)
            (fun z hz => by
              obtain ⟨hzK, hzL⟩ := Finset.mem_filter.mp hz
              have hP := (hmem_iff z).mp (mem_compVerts.mp hzK)
              cases hz1 : z.1 with
              | inl p =>
                rw [hz1] at hP
                exact Finset.mem_sigma.mpr ⟨hP, Finset.mem_univ _⟩
              | inr _ => simp [hz1] at hzL)
            (fun z₁ h1 z₂ h2 heq => by
              have hl1 := (Finset.mem_filter.mp h1).2; have hl2 := (Finset.mem_filter.mp h2).2
              cases hz1 : z₁.1 <;> cases hz2 : z₂.1 <;> simp [hz1] at hl1 <;> simp [hz2] at hl2
              apply Subtype.ext; rw [hz1, hz2]
              rw [hz1, hz2] at heq; exact congrArg Sum.inl heq)
            (fun p hp => by
              obtain ⟨hpUK, _⟩ := Finset.mem_sigma.mp hp
              obtain ⟨y, _, hyeq⟩ := Finset.mem_image.mp hpUK
              have hin : Sum.inl p ∉ U := fun hm =>
                y.2 (Finset.mem_union_left T (hyeq ▸ (hinl_iff p.1 p.2).mp hm))
              exact ⟨⟨Sum.inl p, hin⟩, Finset.mem_filter.mpr
                ⟨mem_compVerts.mpr ((hmem_iff _).mpr hpUK), trivial⟩, rfl⟩)
        have hPcut_card : Pcut.card = ∑ e ∈ betweenEdges G UK T, u e := by
          let B := (betweenEdges G UK T).sigma fun e => (Finset.univ : Finset (Fin (u e)))
          have hBcard : B.card = ∑ e ∈ betweenEdges G UK T, u e := by simp [B, Finset.card_sigma]
          rw [← hBcard]
          have hsideUK : ∀ (e' : {e : Sym2 W // e ∈ G.edgeFinset}), e'.1 ∈ betweenEdges G UK T →
              let s := if edgeEnd e' false ∈ UK then false else true
              edgeEnd e' s ∈ UK ∧ edgeEnd e' (!s) ∈ T := by
            intro e' heB
            obtain ⟨_, a, haUK, c, hcT, heq⟩ := mem_betweenEdges.mp heB
            rcases Sym2.eq_iff.mp (heq ▸ (edgeLo_hi_spec e').1) with ⟨hlo, hhi⟩ | ⟨hhi, hlo⟩
            · have hloU : edgeEnd e' false ∈ UK := by dsimp only [edgeEnd]; rwa [← hlo]
              have hhiT : edgeEnd e' true ∈ T := by dsimp only [edgeEnd]; rwa [← hhi]
              exact ⟨by rwa [ite_eq_left hloU], by rwa [ite_eq_left hloU]⟩
            · have hloT : edgeEnd e' false ∈ T := by dsimp only [edgeEnd]; rwa [← hlo]
              have hhiU : edgeEnd e' true ∈ UK := by dsimp only [edgeEnd]; rwa [← hhi]
              have hloN : edgeEnd e' false ∉ UK := fun h => by
                obtain ⟨y', _, hy'⟩ := Finset.mem_image.mp h
                exact y'.2 (Finset.mem_union_right S (hy'.symm ▸ hloT))
              exact ⟨by rwa [ite_eq_right hloN], by rwa [ite_eq_right hloN]⟩
          refine (Finset.card_bij
            (fun p hp =>
              let e' : {e : Sym2 W // e ∈ G.edgeFinset} := ⟨p.1, (mem_betweenEdges.mp (Finset.mem_sigma.mp hp).1).1⟩
              let s : Bool := if edgeEnd e' false ∈ UK then false else true
              (⟨Sum.inr ⟨e', s, p.2⟩, fun hm => by
                have hT := (hinr_iff e' s p.2).mp hm
                obtain ⟨ya, _, hya⟩ := Finset.mem_image.mp (hsideUK e' (Finset.mem_sigma.mp hp).1).1
                exact ya.2 (Finset.mem_union_right S (hya ▸ hT))⟩ : {w // w ∉ U}))
            (fun p hp => by
              obtain ⟨hpB, _⟩ := Finset.mem_sigma.mp hp
              let e' : {e : Sym2 W // e ∈ G.edgeFinset} := ⟨p.1, (mem_betweenEdges.mp hpB).1⟩
              have hside := hsideUK e' hpB
              exact Finset.mem_filter.mpr ⟨mem_compVerts.mpr ((hmem_iff _).mpr (Or.inl hside.1)), hside⟩)
            (fun p₁ _ p₂ _ heq => by
              have hq := Sum.inr.inj (congrArg Subtype.val heq)
              have he : p₁.1 = p₂.1 := congrArg (fun x => x.1.1) hq
              rcases p₁ with ⟨e₁, k₁⟩; rcases p₂ with ⟨e₂, k₂⟩
              dsimp only at he hq; subst he
              exact Sigma.ext rfl (heq_of_eq (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hq).2)).2))
            (fun z hz => by
              obtain ⟨hzK, hzC⟩ := Finset.mem_filter.mp hz
              cases hz1 : z.1 with
              | inl _ => simp [hz1] at hzC
              | inr q =>
                rcases q with ⟨e', s, k⟩; rw [hz1] at hzC
                have heB : e'.1 ∈ betweenEdges G UK T := mem_betweenEdges.mpr
                  ⟨e'.2, edgeEnd e' s, hzC.1, edgeEnd e' (!s), hzC.2, by
                    rw [(edgeLo_hi_spec e').1]; cases s <;> simp [edgeEnd, Sym2.eq_swap]⟩
                have hs_eq : (if edgeEnd e' false ∈ UK then false else true) = s := by
                  cases s
                  · simp [hzC.1]
                  · have hloN : edgeEnd e' false ∉ UK := fun h => by
                      obtain ⟨y', _, hy'⟩ := Finset.mem_image.mp h
                      exact y'.2 (Finset.mem_union_right S (hy'.symm ▸ hzC.2))
                    simp [hloN]
                refine ⟨⟨e'.1, k⟩, Finset.mem_sigma.mpr ⟨heB, Finset.mem_univ _⟩, ?_⟩
                apply Subtype.ext; rw [hz1]
                exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext hs_eq rfl))))).symm
        -- `Ppair` is closed under the fixed-point-free involution `inr ⟨e, s, k⟩ ↦ inr ⟨e, !s, k⟩`, so `Even Ppair.card`!
        have hPpair_even : Even Ppair.card := by
          have hflip_in : ∀ z ∈ Ppair, ∃ z' ∈ Ppair, z' ≠ z ∧
              (match z.1, z'.1 with
                | Sum.inr ⟨e₁, s₁, k₁⟩, Sum.inr ⟨e₂, s₂, k₂⟩ => e₁ = e₂ ∧ s₂ = !s₁ ∧ k₁.1 = k₂.1
                | _, _ => False) := by
            intro z hz
            obtain ⟨hzK, hzP⟩ := Finset.mem_filter.mp hz
            have hP := (hmem_iff z).mp (mem_compVerts.mp hzK)
            cases hz1 : z.1 with
            | inl _ => simp [hz1] at hzP
            | inr q =>
              rcases q with ⟨e, s, k⟩; rw [hz1] at hP hzP
              have hnot_T : edgeEnd e (!s) ∉ T := by
                intro hT
                rcases hP with hUK | ⟨_, hUK'⟩
                · exact hzP ⟨hUK, hT⟩
                · obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hUK'
                  exact y.2 (Finset.mem_union_right S (hy ▸ hT))
              have hin' : Sum.inr ⟨e, !s, k⟩ ∉ U := fun hm => hnot_T ((hinr_iff e (!s) k).mp hm)
              let z' : {w // w ∉ U} := ⟨Sum.inr ⟨e, !s, k⟩, hin'⟩
              have hz'K : z' ∈ compVerts H₀ (liftG KG) := by
                rw [mem_compVerts]
                have hadj : H₀.Adj z z' := by change H.Adj z.1 _; rw [hz1]; exact ⟨rfl, rfl, by cases s <;> decide⟩
                exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)).symm.trans (mem_compVerts.mp hzK)
              have hz'P : ¬ (edgeEnd e (!s) ∈ UK ∧ edgeEnd e (!(!s)) ∈ T) := by
                intro ⟨h1, h2⟩
                obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h1
                rw [Bool.not_not] at h2
                rcases hP with hUK | ⟨hS, _⟩
                · obtain ⟨y', _, hy'⟩ := Finset.mem_image.mp hUK
                  exact y'.2 (Finset.mem_union_right S (hy' ▸ h2))
                · exact (Finset.mem_filter.mp h2).2.1 hS
              have hne : z' ≠ z := fun heq => by
                have := congrArg Subtype.val heq; rw [hz1] at this
                have := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj this)).2)).1
                cases s <;> cases this
              exact ⟨z', Finset.mem_filter.mpr ⟨hz'K, hz'P⟩, hne, rfl, rfl, rfl⟩
          let Pf := Ppair.filter fun z => match z.1 with | Sum.inr ⟨_, false, _⟩ => True | _ => False
          let Pt := Ppair.filter fun z => match z.1 with | Sum.inr ⟨_, true, _⟩ => True | _ => False
          have hdisj : Disjoint Pf Pt := Finset.disjoint_left.mpr fun z h1 h2 => by
            cases hz : z.1 with
            | inl _ => simp [Pf, hz] at h1
            | inr q => rcases q with ⟨_, s, _⟩; cases s <;> simp [Pf, Pt, hz] at h1 h2
          have hu : Pf ∪ Pt = Ppair := by
            ext z; simp only [Finset.mem_union, Pf, Pt, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; cases hz : z.1 with
              | inl _ => have := (Finset.mem_filter.mp h).2; simp [hz] at this
              | inr q => rcases q with ⟨_, s, _⟩; cases s <;> simp [h]
          have hbij : Pf.card = Pt.card := by
            refine Finset.card_bij
              (fun z hz => (hflip_in z (Finset.mem_filter.mp hz).1).choose)
              (fun z hz => by
                obtain ⟨hzP, hzF⟩ := Finset.mem_filter.mp hz
                obtain ⟨hz'P, _, hrel⟩ := (hflip_in z hzP).choose_spec
                refine Finset.mem_filter.mpr ⟨hz'P, ?_⟩
                generalize hw_eq : (hflip_in z hzP).choose = w at hrel ⊢
                cases hz1 : z.1 with
                | inl _ => simp [hz1] at hzF
                | inr q =>
                  rcases q with ⟨e, s, k⟩; rw [hz1] at hzF hrel
                  cases s
                  · cases hz'1 : w.1 with
                    | inl _ => simp [hz'1] at hrel
                    | inr q' =>
                      rcases q' with ⟨e', s', k'⟩; rw [hz'1] at hrel
                      obtain ⟨_, hs', _⟩ := hrel; subst hs'; trivial
                  · simp at hzF)
              (fun z₁ h1 z₂ h2 heq => by
                have hz1P := (Finset.mem_filter.mp h1).1; have hz1F := (Finset.mem_filter.mp h1).2
                have hz2P := (Finset.mem_filter.mp h2).1; have hz2F := (Finset.mem_filter.mp h2).2
                obtain ⟨_, _, hr1⟩ := (hflip_in z₁ hz1P).choose_spec
                obtain ⟨_, _, hr2⟩ := (hflip_in z₂ hz2P).choose_spec
                rw [heq] at hr1
                generalize hw_eq : (hflip_in z₂ hz2P).choose = w at hr1 hr2
                cases h1v : z₁.1 with
                | inl _ => simp [h1v] at hz1F
                | inr q1 =>
                  cases h2v : z₂.1 with
                  | inl _ => simp [h2v] at hz2F
                  | inr q2 =>
                    cases hwv : w.1 with
                    | inl _ => rw [h1v, hwv] at hr1; exact False.elim hr1
                    | inr qw =>
                      rcases q1 with ⟨e₁, s₁, k₁⟩; rcases q2 with ⟨e₂, s₂, k₂⟩; rcases qw with ⟨ew, sw, kw⟩
                      rw [h1v] at hz1F; rw [h2v] at hz2F; rw [h1v, hwv] at hr1; rw [h2v, hwv] at hr2
                      cases s₁ <;> simp at hz1F; cases s₂ <;> simp at hz2F
                      obtain ⟨he1, _, hk1⟩ := hr1; obtain ⟨he2, _, hk2⟩ := hr2
                      subst he1 he2
                      have hke : k₁ = k₂ := Fin.ext (hk1.trans hk2.symm)
                      subst hke; exact Subtype.ext (h1v.trans h2v.symm))
              (fun z' hz' => by
                obtain ⟨hz'P, hz'T⟩ := Finset.mem_filter.mp hz'
                obtain ⟨z, hzP, _, hrel⟩ := hflip_in z' hz'P
                cases hz'1 : z'.1 with
                | inl _ => simp [hz'1] at hz'T
                | inr q' =>
                  rcases q' with ⟨e', s', k'⟩; rw [hz'1] at hz'T hrel
                  cases s'
                  · simp at hz'T
                  · cases hz1 : z.1 with
                    | inl _ => rw [hz1] at hrel; exact False.elim hrel
                    | inr q =>
                      rcases q with ⟨e, s, k⟩; rw [hz1] at hrel
                      obtain ⟨he, hs, hk⟩ := hrel; subst he
                      have hs0 : s = false := by simpa using hs
                      subst hs0
                      refine ⟨z, Finset.mem_filter.mpr ⟨hzP, by simp [hz1]⟩, ?_⟩
                      obtain ⟨_, _, hrel2⟩ := (hflip_in z hzP).choose_spec
                      generalize hw_eq : (hflip_in z hzP).choose = w at hrel2 ⊢
                      cases hwv : w.1 with
                      | inl _ => rw [hz1, hwv] at hrel2; exact False.elim hrel2
                      | inr qw =>
                        rcases qw with ⟨ew, sw, kw⟩; rw [hz1, hwv] at hrel2
                        obtain ⟨hew, hsw, hkw⟩ := hrel2; subst hew
                        have hsw' : sw = true := by simpa using hsw
                        have hkw' : kw = k' := Fin.ext (hkw.symm.trans hk.symm)
                        subst hsw' hkw'; exact Subtype.ext (hwv.trans hz'1.symm))
          rw [← hu, Finset.card_union_of_disjoint hdisj, hbij]; exact ⟨Pt.card, by ring⟩
        have hpart : PV ∪ Pcut ∪ Ppair = compVerts H₀ (liftG KG) := by
          ext z; simp only [Finset.mem_union, PV, Pcut, Ppair, Finset.mem_filter]
          constructor
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          · intro h; cases hz : z.1 with
            | inl _ => left; left; exact ⟨h, trivial⟩
            | inr q =>
              rcases q with ⟨e, s, k⟩
              by_cases hc : edgeEnd e s ∈ UK ∧ edgeEnd e (!s) ∈ T
              · left; right; exact ⟨h, hc⟩
              · right; exact ⟨h, hc⟩
        have hd1 : Disjoint PV Pcut := Finset.disjoint_left.mpr fun z h1 h2 => by
          cases hz : z.1 <;> simp [PV, Pcut, hz] at h1 h2
        have hd2 : Disjoint (PV ∪ Pcut) Ppair := Finset.disjoint_left.mpr fun z h1 h2 => by
          simp only [Finset.mem_union, PV, Pcut, Ppair, Finset.mem_filter] at h1 h2
          cases hz : z.1 with
          | inl _ => simp [hz] at h2
          | inr q =>
            rcases q with ⟨e, s, k⟩
            rcases h1 with h1 | h1
            · simp [hz] at h1
            · rw [hz] at h1 h2
              exact h2.2 h1.2
        rw [← hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hPV_card, hPcut_card]
        obtain ⟨m, hm⟩ := hPpair_even
        change (∑ v ∈ UK, b v + ∑ e ∈ betweenEdges G UK T, u e + Ppair.card) % 2 =
          (∑ v ∈ UK, b v + ∑ e ∈ betweenEdges G UK T, u e) % 2
        rw [hm]; omega
      refine (Finset.card_bij (fun KG _ => liftG KG)
        (fun KG hKG => by
          let x₀ := KG.exists_rep.choose
          have hodd := (Finset.mem_filter.mp hKG).2
          have hoddH : Odd (compVerts H₀ (liftG KG)).card := by
            rw [Nat.odd_iff, hlift_parity KG, ← Nat.odd_iff]; exact hodd
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀.1, x₀.2, ⟨0, hb_pos _⟩,
            fun hm => x₀.2 (Finset.mem_union_left T ((hinl_iff _ _).mp hm)), rfl, hoddH⟩)
        (fun K₁ _ K₂ _ heq => by
          have hr := SimpleGraph.ConnectedComponent.exact heq
          have hgr := hreach_H_to_G ⟨0, hb_pos _⟩ ⟨0, hb_pos _⟩ hr
          rw [← K₁.exists_rep.choose_spec, ← K₂.exists_rep.choose_spec]
          exact SimpleGraph.ConnectedComponent.sound hgr)
        (fun KH hKH => by
          obtain ⟨v, hv, i, hi, rfl, hoddH⟩ := (Finset.mem_filter.mp hKH).2
          let KG := G₀.connectedComponentMk ⟨v, hv⟩
          have heq_KH : liftG KG = H₀.connectedComponentMk ⟨Sum.inl ⟨v, i⟩, hi⟩ := by
            let x₀ := KG.exists_rep.choose
            have hgr : G₀.Reachable x₀ ⟨v, hv⟩ :=
              SimpleGraph.ConnectedComponent.exact KG.exists_rep.choose_spec
            exact SimpleGraph.ConnectedComponent.sound (hreach_G_to_H ⟨0, hb_pos _⟩ i hgr)
          refine ⟨KG, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq_KH⟩
          rw [Nat.odd_iff, ← hlift_parity KG, heq_KH, ← Nat.odd_iff]; exact hoddH)).symm
    rw [show oddComponents H₀ = (Finset.univ.filter fun K : H₀.ConnectedComponent => Odd (compVerts H₀ K).card).card from by
          unfold oddComponents; convert rfl,
      hcover, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_TG, hdisj_STG⟩),
      Finset.card_union_of_disjoint hdisj_TST, hOT_card, hOST_card, hOG_card]
  -- Assemble the exact Tutte–Berge identity for `(S, T)`.
  have hcard_H : Fintype.card (TutteVert G b u) = (∑ v : W, b v) + 2 * (∑ e ∈ G.edgeFinset, u e) := by
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    congr 1
    rw [← Finset.sum_attach G.edgeFinset u, Finset.mul_sum]
    exact Finset.sum_bij (fun e _ => e) (fun _ _ => Finset.mem_attach _ _) (fun _ _ _ _ h => h)
      (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  -- Partition `V(G) = S ⊔ T ⊔ ⨆_K UK`.
  let UK (K : G₀.ConnectedComponent) := (compVerts G₀ K).image Subtype.val
  have hUK_disj : Set.PairwiseDisjoint (Finset.univ : Finset G₀.ConnectedComponent) UK :=
    fun K₁ _ K₂ _ hne => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v h1 h2
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp h2
      have : x₁ = x₂ := Subtype.ext heq.symm; subst this
      exact hne ((mem_compVerts.mp hx₁).symm.trans (mem_compVerts.mp hx₂))
  have hV_part : (Finset.univ : Finset G₀.ConnectedComponent).biUnion UK = Finset.univ \ (S ∪ T) := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, UK, Finset.mem_image,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨K, x, _, rfl⟩; exact x.2
    · intro hv; exact ⟨G₀.connectedComponentMk ⟨v, hv⟩, ⟨v, hv⟩, mem_compVerts.mpr rfl, rfl⟩
  have hb_part : ∑ v : W, b v = (∑ v ∈ S, b v) + (∑ v ∈ T, b v) + ∑ K : G₀.ConnectedComponent, ∑ v ∈ UK K, b v := by
    have h1 : ∑ v ∈ S ∪ T, b v + ∑ v ∈ Finset.univ \ (S ∪ T), b v = ∑ v : W, b v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    rw [← h1, Finset.sum_union hST_disj, ← hV_part, Finset.sum_biUnion hUK_disj]
  have hcut_T : cutEdges G T = betweenEdges G S T ∪ (Finset.univ : Finset G₀.ConnectedComponent).biUnion
      (fun K => betweenEdges G (UK K) T) := by
    ext e; simp only [mem_cutEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_betweenEdges]
    constructor
    · rintro ⟨he, a, haT, c, hcT, rfl⟩
      by_cases hcS : c ∈ S
      · exact Or.inl ⟨he, c, hcS, a, haT, Sym2.eq_swap⟩
      · right
        have hcn : c ∉ S ∪ T := by simp [hcS, hcT]
        exact ⟨G₀.connectedComponentMk ⟨c, hcn⟩, he, c,
          Finset.mem_image.mpr ⟨⟨c, hcn⟩, mem_compVerts.mpr rfl, rfl⟩, a, haT, Sym2.eq_swap⟩
    · rintro (⟨he, a, haS, c, hcT, rfl⟩ | ⟨K, he, a, haUK, c, hcT, rfl⟩)
      · exact ⟨he, c, hcT, a, fun hm => Finset.disjoint_left.mp hST_disj haS hm, Sym2.eq_swap⟩
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp haUK
        exact ⟨he, c, hcT, y.1, fun hm => y.2 (Finset.mem_union_right S hm), Sym2.eq_swap⟩
  have hcut_disj1 : Disjoint (betweenEdges G S T)
      ((Finset.univ : Finset G₀.ConnectedComponent).biUnion fun K => betweenEdges G (UK K) T) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨_, a1, ha1, c1, hc1, rfl⟩ := mem_betweenEdges.mp h1
    obtain ⟨K, _, h2'⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨_, a2, ha2, c2, hc2, heq⟩ := mem_betweenEdges.mp h2'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ha2
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact y.2 (Finset.mem_union_left T (h ▸ ha1))
    · exact Finset.disjoint_left.mp hST_disj ha1 (h ▸ hc2)
  have hcut_disj2 : Set.PairwiseDisjoint (Finset.univ : Finset G₀.ConnectedComponent)
      (fun K => betweenEdges G (UK K) T) := fun K₁ _ K₂ _ hne => by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨_, a1, ha1, c1, hc1, rfl⟩ := mem_betweenEdges.mp h1
    obtain ⟨_, a2, ha2, c2, hc2, heq⟩ := mem_betweenEdges.mp h2
    obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.mp ha1
    obtain ⟨y2, hy2, rfl⟩ := Finset.mem_image.mp ha2
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · have : y1 = y2 := Subtype.ext h; subst this
      exact hne ((mem_compVerts.mp hy1).symm.trans (mem_compVerts.mp hy2))
    · exact y1.2 (Finset.mem_union_right S (h ▸ hc2))
  have hU_expand : U.card = (∑ v ∈ S, b v) + 2 * (∑ e ∈ innerEdges G T, u e) +
      (∑ e ∈ betweenEdges G S T, u e) + ∑ K : G₀.ConnectedComponent, ∑ e ∈ betweenEdges G (UK K) T, u e := by
    rw [hU_card, sum_incident_eq_two_inner_add_cut G T u, smul_eq_mul,
      hcut_T, Finset.sum_union hcut_disj1, Finset.sum_biUnion hcut_disj2]
    ring
  have hsum_K : ∑ K : G₀.ConnectedComponent,
        (if Odd (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e)
         then (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e) - 1
         else ∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e) +
      (Finset.univ.filter fun K : G₀.ConnectedComponent =>
        Odd (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e)).card =
      (∑ K : G₀.ConnectedComponent, ∑ v ∈ UK K, b v) +
      (∑ K : G₀.ConnectedComponent, ∑ e ∈ betweenEdges G (UK K) T, u e) := by
    rw [← Finset.sum_add_distrib, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ => ?_
    split_ifs with ho
    · have hpos : 1 ≤ ∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e := by
        obtain ⟨m, hm⟩ := ho; omega
      omega
    · omega
  refine ⟨S, T, fmax, hST_disj, rfl, hbmatch_le, ?_⟩
  have hfm : 2 * fmax + oddComponents H₀ = Fintype.card (TutteVert G b u) + U.card - 2 * ∑ e ∈ G.edgeFinset, u e := by
    have hTB' : 2 * matchingNumber H + oddComponents (deleteVerts H U) = Fintype.card (TutteVert G b u) + U.card := by
      have h1 : (oddComponents (deleteVerts H U) : ℤ) - (U.card : ℤ) =
          (Fintype.card (TutteVert G b u) : ℤ) - 2 * (matchingNumber H : ℤ) := hU_eq
      omega
    have hsu := hsum_u_le
    dsimp only [fmax, H₀]; omega
  have hsum_KZ : (∑ K : G₀.ConnectedComponent,
        (if Odd (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e)
         then (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e) - 1
         else ∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e)) +
      (Finset.univ.filter fun K : G₀.ConnectedComponent =>
        Odd (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e)).card =
      (∑ K : G₀.ConnectedComponent, ∑ v ∈ UK K, b v) +
      (∑ K : G₀.ConnectedComponent, ∑ e ∈ betweenEdges G (UK K) T, u e) := hsum_K
  have hodd_eq_card : (Finset.univ.filter fun K : G₀.ConnectedComponent =>
        let UK := (compVerts G₀ K).image Subtype.val
        Odd (∑ v ∈ UK, b v + ∑ e ∈ betweenEdges G UK T, u e)).card =
      (Finset.univ.filter fun K : G₀.ConnectedComponent =>
        Odd (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e)).card := by
    congr 1
  rw [hcard_H, hU_expand, hodd_count, hb_part, hodd_eq_card] at hfm
  have hgoal_eq : (∑ K : G₀.ConnectedComponent,
      let UK := (compVerts (deleteVerts G (S ∪ T)) K).image Subtype.val
      let valK := (∑ v ∈ UK, b v) + (∑ e ∈ betweenEdges G UK T, u e)
      if Odd valK then valK - 1 else valK) =
      ∑ K : G₀.ConnectedComponent,
        (if Odd (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e)
         then (∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e) - 1
         else ∑ v ∈ UK K, b v + ∑ e ∈ betweenEdges G (UK K) T, u e) := rfl
  rw [hgoal_eq]
  omega

private lemma tutte_exists_bMatching_ge {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) (b : W → ℕ) (lam : Sym2 W → ℕ)
    (hb_pos : ∀ v : W, 0 < b v) :
    ∃ f : Sym2 W → ℕ, IsBMatching J b lam f ∧
      matchingNumber (tutteGraph J b lam) - ∑ e ∈ J.edgeFinset, lam e ≤ ∑ e ∈ J.edgeFinset, f e := by
  let H := tutteGraph J b lam
  obtain ⟨M, hM, hMcard⟩ := exists_isMaxMatching H
  let isUsed (e : {e : Sym2 W // e ∈ J.edgeFinset}) (k : Fin (lam e.1)) : Prop :=
    IsCovered M (Sum.inr ⟨e, false, k⟩) ∧ IsCovered M (Sum.inr ⟨e, true, k⟩) ∧
    s(Sum.inr ⟨e, false, k⟩, Sum.inr ⟨e, true, k⟩) ∉ M
  let usedSet (e : Sym2 W) : Finset (Fin (lam e)) :=
    if he : e ∈ J.edgeFinset then (Finset.univ : Finset (Fin (lam e))).filter (isUsed ⟨e, he⟩) else ∅
  let f : Sym2 W → ℕ := fun e => (usedSet e).card
  have hf_bm : IsBMatching J b lam f := by
    refine ⟨fun e he => by dsimp only [f, usedSet]; rw [dite_eq_right he]; rfl,
      fun e he => by
        dsimp only [f, usedSet]; rw [dite_eq_left he]
        exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]),
      fun v => ?_⟩
    let S_v := (incidentEdges J v).sigma usedSet
    have hSv_card : S_v.card = ∑ e ∈ incidentEdges J v, f e := Finset.card_sigma _ _
    rw [← hSv_card, ← Finset.card_fin (b v)]
    have hpartner : ∀ p ∈ S_v, ∃ i : Fin (b v),
        ∃ (he : p.1 ∈ J.edgeFinset) (s : Bool),
          s(Sum.inl ⟨v, i⟩, Sum.inr ⟨⟨p.1, he⟩, s, p.2⟩) ∈ M := by
      intro p hp
      obtain ⟨hpI, hp2⟩ := Finset.mem_sigma.mp hp
      let e' : {e : Sym2 W // e ∈ J.edgeFinset} := ⟨p.1, (mem_incidentEdges.mp hpI).1⟩
      have hs_spec : edgeEnd e' _ = v :=
        ((mem_edge_iff_exists_side e' v).mp (mem_incidentEdges.mp hpI).2).choose_spec
      let s : Bool := ((mem_edge_iff_exists_side e' v).mp (mem_incidentEdges.mp hpI).2).choose
      dsimp only [usedSet] at hp2
      rw [dite_eq_left e'.2] at hp2
      obtain ⟨hcovF, hcovT, hno_mid⟩ := (Finset.mem_filter.mp hp2).2
      have hcov : IsCovered M (Sum.inr ⟨e', s, p.2⟩) := by cases s <;> [exact hcovF; exact hcovT]
      obtain ⟨w, hwM, _⟩ := hM.exists_partner hcov
      have hadj := mem_edgeFinset_adj.mp (hM.1 hwM)
      cases w with
      | inr q =>
        rcases q with ⟨e'', s'', k''⟩
        generalize hs_val : s = sb at hadj hwM hno_mid ⊢
        obtain ⟨he, hk, hs⟩ := hadj; subst he
        have hk' : k'' = p.2 := Fin.ext hk.symm
        have hs' : s'' = !sb := by cases sb <;> cases s'' <;> first | rfl | exact absurd rfl hs
        rw [hk', hs'] at hwM
        have hnm : s(Sum.inr ⟨e', false, p.2⟩, Sum.inr ⟨e', true, p.2⟩) ∉ M := hno_mid
        cases sb
        · rw [Bool.not_false] at hwM; exact absurd hwM hnm
        · rw [Bool.not_true, Sym2.eq_swap] at hwM; exact absurd hwM hnm
      | inl q =>
        rcases q with ⟨qv, qi⟩
        have heq_v : edgeEnd e' s = qv := hadj
        have hqv : qv = v := heq_v.symm.trans hs_spec
        subst hqv
        exact ⟨qi, e'.2, s, by rwa [Sym2.eq_swap]⟩
    refine Finset.card_le_card_of_injOn
      (fun p => if hp : p ∈ S_v then (hpartner p hp).choose else ⟨0, hb_pos v⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        dsimp only at heq
        rw [dite_eq_left (Finset.mem_coe.mp hp₁), dite_eq_left (Finset.mem_coe.mp hp₂)] at heq
        obtain ⟨he1, s1, hm1⟩ := (hpartner p₁ hp₁).choose_spec
        obtain ⟨he2, s2, hm2⟩ := (hpartner p₂ hp₂).choose_spec
        rw [heq] at hm1
        have hedge := hM.edge_unique hm1 hm2 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        rcases Sym2.eq_iff.mp hedge with ⟨_, hr⟩ | ⟨hl, _⟩
        · have hq := Sum.inr.inj hr
          have he : p₁.1 = p₂.1 := congrArg (fun x => x.1.1) hq
          rcases p₁ with ⟨e₁, k₁⟩; rcases p₂ with ⟨e₂, k₂⟩
          dsimp only at he hq; subst he
          exact Sigma.ext rfl (heq_of_eq (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hq).2)).2)
        · cases hl)
  have hM_le : M.card ≤ ∑ e ∈ J.edgeFinset, (lam e + f e) := by
    let part (e : {e : Sym2 W // e ∈ J.edgeFinset}) (k : Fin (lam e.1)) : Finset (Sym2 (TutteVert J b lam)) :=
      M.filter fun g => Sum.inr ⟨e, false, k⟩ ∈ g ∨ Sum.inr ⟨e, true, k⟩ ∈ g
    have hcov_M : M = J.edgeFinset.attach.biUnion fun e =>
        (Finset.univ : Finset (Fin (lam e.1))).biUnion (part e) := by
      ext g; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_univ, part, Finset.mem_filter]
      constructor
      · intro hg
        induction g using Sym2.ind with | h a c =>
        have hadj := mem_edgeFinset_adj.mp (hM.1 hg)
        cases a with
        | inl _ => cases c with
          | inl _ => exact False.elim hadj
          | inr q => rcases q with ⟨e, s, k⟩; exact ⟨e, k, hg, by cases s <;> simp⟩
        | inr q => rcases q with ⟨e, s, k⟩; exact ⟨e, k, hg, by cases s <;> simp⟩
      · rintro ⟨_, _, hg, _⟩; exact hg
    have hpart_le : ∀ (e : {e : Sym2 W // e ∈ J.edgeFinset}) (k : Fin (lam e.1)),
        (part e k).card ≤ if isUsed e k then 2 else 1 := by
      intro e k
      by_cases hu : isUsed e k
      · rw [ite_eq_left hu]
        have hsub : part e k ⊆ M.filter (fun g => Sum.inr ⟨e, false, k⟩ ∈ g) ∪
            M.filter (fun g => Sum.inr ⟨e, true, k⟩ ∈ g) := fun g hg => by
          simp only [part, Finset.mem_filter] at hg
          rcases hg with ⟨hgM, h | h⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hgM, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hgM, h⟩)
        calc (part e k).card ≤ (M.filter (fun g => Sum.inr ⟨e, false, k⟩ ∈ g)).card +
              (M.filter (fun g => Sum.inr ⟨e, true, k⟩ ∈ g)).card :=
              (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          _ ≤ 1 + 1 := Nat.add_le_add (hM.2 _) (hM.2 _)
      · rw [ite_eq_right hu]
        dsimp only [isUsed] at hu
        by_cases hmid : s(Sum.inr ⟨e, false, k⟩, Sum.inr ⟨e, true, k⟩) ∈ M
        · have heq : part e k = {s(Sum.inr ⟨e, false, k⟩, Sum.inr ⟨e, true, k⟩)} := by
            ext g; simp only [part, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hgM, hF | hT⟩
              · exact hM.edge_unique hgM hmid hF (Sym2.mem_mk_left _ _)
              · exact hM.edge_unique hgM hmid hT (Sym2.mem_mk_right _ _)
            · rintro rfl; exact ⟨hmid, Or.inl (Sym2.mem_mk_left _ _)⟩
          rw [heq, Finset.card_singleton]
        · by_cases hF : IsCovered M (Sum.inr ⟨e, false, k⟩)
          · have hT : ¬ IsCovered M (Sum.inr ⟨e, true, k⟩) := fun hT => hu ⟨hF, hT, hmid⟩
            have hsub : part e k ⊆ M.filter (fun g => Sum.inr ⟨e, false, k⟩ ∈ g) := fun g hg => by
              simp only [part, Finset.mem_filter] at hg
              rcases hg with ⟨hgM, h1 | h2⟩
              · exact Finset.mem_filter.mpr ⟨hgM, h1⟩
              · exact absurd ⟨g, hgM, h2⟩ hT
            exact (Finset.card_le_card hsub).trans (hM.2 _)
          · have hsub : part e k ⊆ M.filter (fun g => Sum.inr ⟨e, true, k⟩ ∈ g) := fun g hg => by
              simp only [part, Finset.mem_filter] at hg
              rcases hg with ⟨hgM, h1 | h2⟩
              · exact absurd ⟨g, hgM, h1⟩ hF
              · exact Finset.mem_filter.mpr ⟨hgM, h2⟩
            exact (Finset.card_le_card hsub).trans (hM.2 _)
    calc M.card = (J.edgeFinset.attach.biUnion fun e =>
          (Finset.univ : Finset (Fin (lam e.1))).biUnion (part e)).card := by rw [← hcov_M]
      _ ≤ ∑ e ∈ J.edgeFinset.attach, ((Finset.univ : Finset (Fin (lam e.1))).biUnion (part e)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ e ∈ J.edgeFinset.attach, ∑ k : Fin (lam e.1), (part e k).card :=
          Finset.sum_le_sum fun e _ => Finset.card_biUnion_le
      _ ≤ ∑ e ∈ J.edgeFinset.attach, ∑ k : Fin (lam e.1), (if isUsed e k then 2 else 1) :=
          Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun k _ => hpart_le e k
      _ = ∑ e ∈ J.edgeFinset.attach, (lam e.1 + f e.1) :=
          Finset.sum_congr rfl fun e _ => by
            have : ∑ k : Fin (lam e.1), (if isUsed e k then 2 else 1) =
                ∑ k : Fin (lam e.1), (1 + if isUsed e k then 1 else 0) :=
              Finset.sum_congr rfl fun k _ => by split_ifs <;> omega
            rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
            congr 1
            dsimp only [f, usedSet]; rw [dite_eq_left e.2]
            convert (Finset.card_filter (isUsed e) (Finset.univ : Finset (Fin (lam e.1)))).symm
      _ = ∑ e ∈ J.edgeFinset, (lam e + f e) := Finset.sum_attach J.edgeFinset (fun e => lam e + f e)
  rw [Finset.sum_add_distrib] at hM_le
  exact ⟨f, hf_bm, by have h : M.card = matchingNumber (tutteGraph J b lam) := hMcard; omega⟩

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

/-- **Paper 1 Theorem §6.1 (`Astra #115`) — Weighted Private-Arc Oriented `C₃`-Tuza:**
For every finite oriented graph `D` in which every directed triangle contains a private arc, and
every nonnegative integer arc-capacity function `c : Arc D → ℕ`:
`2 * tauC3W D c ≤ 3 * nuC3W D c`. -/
theorem oriented_tuza_three_halves_privateArc_weighted (D : Digraph V)
    (hOr : D.IsOriented) (hpriv : HasPrivateArc D) (c : Arc D → ℕ) :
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
    exact dirTri_unique_of_two_arcs hOr (fun h => hne (Subtype.ext h))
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

/-- **Paper 1 §6.1 Corollary — Unweighted Private-Arc Oriented `C₃`-Tuza (`2 * τ ≤ 3 * ν`):** -/
theorem oriented_tuza_three_halves_privateArc (D : Digraph V)
    (hOr : D.IsOriented) (hpriv : HasPrivateArc D) :
    2 * tauC3 D ≤ 3 * nuC3 D :=
  oriented_tuza_three_halves_privateArc_weighted D hOr hpriv (fun _ => 1)

end PrivateArcThreeHalves

/-! ## Section 3: Staton's `5 / 14` Theorem (Heckman–Thomas 2001) -/

section StatonFiveFourteenths

/-- Predicate that a finset `I` is an independent set of `G`. -/
private def IsIndep {W : Type*} (G : SimpleGraph W) (I : Finset W) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

/-- Transfer `indepNum` across a graph isomorphism. -/
private lemma indepNum_congr {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) :
    indepNum G₁ = indepNum G₂ := by
  apply le_antisymm
  · obtain ⟨I, hI, hcard⟩ := exists_maxIndep G₁
    rw [← hcard]
    have hcard' : (I.image e).card = I.card := Finset.card_image_of_injective I e.injective
    rw [← hcard']
    refine card_le_indepNum fun u hu v hv hadj => ?_
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    exact hI u' hu' v' hv' (e.map_adj_iff.mp hadj)
  · obtain ⟨I, hI, hcard⟩ := exists_maxIndep G₂
    rw [← hcard]
    have hcard' : (I.image e.symm).card = I.card := Finset.card_image_of_injective I e.symm.injective
    rw [← hcard']
    refine card_le_indepNum fun u hu v hv hadj => ?_
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    exact hI u' hu' v' hv' (e.symm.map_adj_iff.mp hadj)

/-- Transfer `edgeFinset.card` across a graph isomorphism. -/
private lemma edgeFinset_card_congr {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₁] [DecidableEq W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  refine Finset.card_bij (fun f _ => f.map e)
    (fun f hf => by
      induction f using Sym2.ind with | h u v =>
      exact mem_edgeFinset_adj.mpr (e.map_adj_iff.mpr (mem_edgeFinset_adj.mp hf)))
    (fun f₁ _ f₂ _ heq => Sym2.map.injective e.injective heq)
    (fun g hg => by
      induction g using Sym2.ind with | h u v =>
      refine ⟨s(e.symm u, e.symm v),
        mem_edgeFinset_adj.mpr (e.symm.map_adj_iff.mpr (mem_edgeFinset_adj.mp hg)), ?_⟩
      simp)

/-- Transfer `degree` across a graph isomorphism. -/
private lemma degree_congr {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₁] [DecidableEq W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) (v : W₁) :
    G₂.degree (e v) = G₁.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => e.symm w)
    (fun w hw => by
      simp only [SimpleGraph.mem_neighborFinset] at hw ⊢
      have h : G₁.Adj (e.symm (e v)) (e.symm w) := e.symm.map_adj_iff.mpr hw
      simpa using h)
    (fun _ _ _ _ h => e.symm.injective h)
    (fun u hu => ⟨e u, by
      simp only [SimpleGraph.mem_neighborFinset] at hu ⊢
      exact e.map_adj_iff.mpr hu, e.symm_apply_apply u⟩)

/-- Transfer `CliqueFree 3` across a graph isomorphism. -/
private lemma cliqueFree_three_congr {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂)
    (h : G₁.CliqueFree 3) : G₂.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact h {e.symm a, e.symm b, e.symm c} (SimpleGraph.is3Clique_iff.mpr
    ⟨e.symm a, e.symm b, e.symm c,
     e.symm.map_adj_iff.mpr hab, e.symm.map_adj_iff.mpr hac, e.symm.map_adj_iff.mpr hbc, rfl⟩)

/-- Degree equals cardinality of `incidentEdges`. -/
private lemma degree_eq_card_incidentEdges {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (v : W) :
    G.degree v = (incidentEdges G v).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => s(v, w))
    (fun w hw => mem_incidentEdges.mpr
      ⟨mem_edgeFinset_adj.mpr ((SimpleGraph.mem_neighborFinset G v w).mp hw), Sym2.mem_mk_left v w⟩)
    (fun w₁ _ w₂ _ heq => by
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1)
    (fun e he => by
      obtain ⟨heG, hv⟩ := mem_incidentEdges.mp he
      induction e using Sym2.ind with | h x y =>
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨y, (SimpleGraph.mem_neighborFinset G _ y).mpr (mem_edgeFinset_adj.mp heG), rfl⟩
      · exact ⟨x, (SimpleGraph.mem_neighborFinset G _ x).mpr (mem_edgeFinset_adj.mp heG).symm, Sym2.eq_swap⟩)

/-- Exact handshaking identity on any vertex subset `U`:
`∑ v ∈ U, G.degree v = 2 * (innerEdges G U).card + (cutEdges G U).card`. -/
private lemma sum_degree_eq_two_inner_add_cut {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) :
    ∑ v ∈ U, G.degree v = 2 * (innerEdges G U).card + (cutEdges G U).card := by
  have h := sum_incident_eq_two_inner_add_cut G U (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  calc ∑ v ∈ U, G.degree v = ∑ v ∈ U, (incidentEdges G v).card :=
        Finset.sum_congr rfl fun v _ => degree_eq_card_incidentEdges G v
    _ = 2 * (innerEdges G U).card + (cutEdges G U).card := h

/-- Total degree sum of a finite simple graph: `∑ v, G.degree v = 2 * G.edgeFinset.card`. -/
private lemma sum_degree_eq_two_edges {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) :
    ∑ v : W, G.degree v = 2 * G.edgeFinset.card := by
  have h := sum_degree_eq_two_inner_add_cut G Finset.univ
  rw [innerEdges_univ, cutEdges_univ, Finset.card_empty, add_zero] at h
  exact h

/-- Deficit identity on any subset `U` of a subcubic graph `G`:
`3 * U.card = 2 * (innerEdges G U).card + (cutEdges G U).card + ∑ v ∈ U, (3 - G.degree v)`. -/
private lemma subset_deficit_eq {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (hdeg : ∀ v : W, G.degree v ≤ 3) (U : Finset W) :
    3 * U.card = 2 * (innerEdges G U).card + (cutEdges G U).card + ∑ v ∈ U, (3 - G.degree v) := by
  have h1 : ∑ v ∈ U, G.degree v + ∑ v ∈ U, (3 - G.degree v) = 3 * U.card := by
    rw [← Finset.sum_add_distrib]
    calc ∑ v ∈ U, (G.degree v + (3 - G.degree v)) = ∑ _v ∈ U, 3 :=
          Finset.sum_congr rfl fun v _ => by have := hdeg v; omega
      _ = 3 * U.card := by simp [mul_comm]
  have h2 := sum_degree_eq_two_inner_add_cut G U
  omega

/-- Partition of `G.edgeFinset` across `S` and `Sᶜ`. -/
private lemma edgeFinset_card_split {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (S : Finset W) :
    G.edgeFinset.card =
      (innerEdges G S).card + (cutEdges G S).card + (innerEdges G Sᶜ).card := by
  have hpart : G.edgeFinset = innerEdges G S ∪ cutEdges G S ∪ innerEdges G Sᶜ := by
    ext e; simp only [Finset.mem_union, mem_innerEdges, mem_cutEdges, Finset.mem_compl]
    constructor
    · intro he
      induction e using Sym2.ind with | h u v =>
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · left; left; exact ⟨he, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
      · left; right; exact ⟨he, u, hu, v, hv, rfl⟩
      · left; right; exact ⟨he, v, hv, u, hu, Sym2.eq_swap⟩
      · right; exact ⟨he, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  have hd1 : Disjoint (innerEdges G S) (cutEdges G S) := Finset.disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨_, hall⟩ := mem_innerEdges.mp h1
    obtain ⟨_, _, _, v, hvN, rfl⟩ := mem_cutEdges.mp h2
    exact hvN (hall v (Sym2.mem_mk_right _ _))
  have hd2 : Disjoint (innerEdges G S ∪ cutEdges G S) (innerEdges G Sᶜ) :=
    Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨_, hall⟩ := mem_innerEdges.mp h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · obtain ⟨_, hall1⟩ := mem_innerEdges.mp h1
        induction e using Sym2.ind with | h u _ =>
        exact (Finset.mem_compl.mp (hall u (Sym2.mem_mk_left _ _))) (hall1 u (Sym2.mem_mk_left _ _))
      · obtain ⟨_, u, hu, _, _, rfl⟩ := mem_cutEdges.mp h1
        exact (Finset.mem_compl.mp (hall u (Sym2.mem_mk_left _ _))) hu
  rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

/-- Induced subgraph of `G : SimpleGraph (Fin n)` on a subset `S : Finset (Fin n)`,
transported to `Fin S.card`. -/
private noncomputable def induceFin {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Fin S.card) where
  Adj i j := G.Adj (S.equivFin.symm i).1 (S.equivFin.symm j).1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

private lemma induceFin_edge_card {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (induceFin G S).edgeFinset.card = (innerEdges G S).card := by
  refine Finset.card_bij
    (fun e _ => e.map fun i => (S.equivFin.symm i).1)
    (fun e he => by
      induction e using Sym2.ind with | h i j =>
      have hadj : (induceFin G S).Adj i j := mem_edgeFinset_adj.mp he
      exact mem_innerEdges.mpr
        ⟨mem_edgeFinset_adj.mpr hadj,
         fun w hw => by
           rcases Sym2.mem_iff.mp hw with rfl | rfl
           · exact (S.equivFin.symm i).2
           · exact (S.equivFin.symm j).2⟩)
    (fun e₁ _ e₂ _ heq => Sym2.map.injective
      (fun _ _ h => S.equivFin.symm.injective (Subtype.ext h)) heq)
    (fun f hf => by
      obtain ⟨hfG, hsub⟩ := mem_innerEdges.mp hf
      induction f using Sym2.ind with | h u v =>
      let i := S.equivFin ⟨u, hsub u (Sym2.mem_mk_left u v)⟩
      let j := S.equivFin ⟨v, hsub v (Sym2.mem_mk_right u v)⟩
      refine ⟨s(i, j), mem_edgeFinset_adj.mpr ?_, ?_⟩
      · show G.Adj (S.equivFin.symm i).1 (S.equivFin.symm j).1
        simpa [i, j] using mem_edgeFinset_adj.mp hfG
      · simp [i, j])

private lemma induceFin_cliqueFree {n : ℕ} {G : SimpleGraph (Fin n)} (S : Finset (Fin n))
    (h : G.CliqueFree 3) : (induceFin G S).CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp ht
  exact h {(S.equivFin.symm a).1, (S.equivFin.symm b).1, (S.equivFin.symm c).1}
    (SimpleGraph.is3Clique_iff.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩)

private lemma induceFin_degree_le {n : ℕ} {G : SimpleGraph (Fin n)} (S : Finset (Fin n))
    (i : Fin S.card) : (induceFin G S).degree i ≤ G.degree (S.equivFin.symm i).1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn (fun j => (S.equivFin.symm j).1)
    (fun j hj => (SimpleGraph.mem_neighborFinset G _ _).mpr ((SimpleGraph.mem_neighborFinset (induceFin G S) i j).mp hj))
    (fun _ _ _ _ h => S.equivFin.symm.injective (Subtype.ext h))

private lemma indep_of_induceFin {n : ℕ} {G : SimpleGraph (Fin n)} (S : Finset (Fin n)) :
    ∃ I ⊆ S, IsIndep G I ∧ I.card = indepNum (induceFin G S) := by
  obtain ⟨J, hJ, hcard⟩ := exists_maxIndep (induceFin G S)
  refine ⟨J.image fun i => (S.equivFin.symm i).1,
    fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (S.equivFin.symm i).2,
    fun u hu v hv hadj => ?_,
    (Finset.card_image_of_injective J fun _ _ h => S.equivFin.symm.injective (Subtype.ext h)).trans hcard⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
  exact hJ i hi j hj hadj

/-- The 5-cycle `C₅` on `Fin 5`. -/
private def graphC5 : SimpleGraph (Fin 5) where
  Adj i j := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

private lemma graphC5_adj_iff (i j : Fin 5) :
    graphC5.Adj i j ↔ (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val := Iff.rfl

private lemma graphC5_connected : graphC5.Connected := by
  refine ⟨fun i j => ?_⟩
  have h0 : ∀ k : Fin 5, graphC5.Reachable 0 k := by
    intro k; fin_cases k
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by simp [graphC5_adj_iff])
    · exact (SimpleGraph.Adj.reachable (by simp [graphC5_adj_iff] : graphC5.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by simp [graphC5_adj_iff] : graphC5.Adj 1 2))
    · exact (SimpleGraph.Adj.reachable (by simp [graphC5_adj_iff] : graphC5.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by simp [graphC5_adj_iff] : graphC5.Adj 4 3))
    · exact SimpleGraph.Adj.reachable (by simp [graphC5_adj_iff] : graphC5.Adj 0 4)
  exact (h0 i).symm.trans (h0 j)

private lemma graphC5_cliqueFree : graphC5.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  simp only [graphC5_adj_iff] at hab hac hbc
  revert hab hac hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma graphC5_degree (v : Fin 5) : graphC5.degree v = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : graphC5.neighborFinset v = {⟨(v.val + 1) % 5, by omega⟩, ⟨(v.val + 4) % 5, by omega⟩} := by
    ext w; simp only [SimpleGraph.mem_neighborFinset, graphC5_adj_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> fin_cases w <;> decide
  rw [hset, Finset.card_pair (by fin_cases v <;> decide)]

private lemma graphC5_edge_card : graphC5.edgeFinset.card = 5 := by
  have h := sum_degree_eq_two_edges graphC5
  have hs : ∑ v : Fin 5, graphC5.degree v = 10 := by
    simp [graphC5_degree]
  omega

private lemma graphC5_indepNum : indepNum graphC5 = 2 := by
  apply le_antisymm
  · obtain ⟨I, hI, hcard⟩ := exists_maxIndep graphC5
    rw [← hcard]
    by_contra hgt; push Not at hgt
    have hcover : I.card ≤ 2 := by
      have hsub : I ⊆ Finset.univ := Finset.subset_univ _
      have h0 : ¬ (0 ∈ I ∧ 1 ∈ I) := fun ⟨h1, h2⟩ => hI 0 h1 1 h2 (by simp [graphC5_adj_iff])
      have h1 : ¬ (1 ∈ I ∧ 2 ∈ I) := fun ⟨h1, h2⟩ => hI 1 h1 2 h2 (by simp [graphC5_adj_iff])
      have h2 : ¬ (2 ∈ I ∧ 3 ∈ I) := fun ⟨h1, h2⟩ => hI 2 h1 3 h2 (by simp [graphC5_adj_iff])
      have h3 : ¬ (3 ∈ I ∧ 4 ∈ I) := fun ⟨h1, h2⟩ => hI 3 h1 4 h2 (by simp [graphC5_adj_iff])
      have h4 : ¬ (4 ∈ I ∧ 0 ∈ I) := fun ⟨h1, h2⟩ => hI 4 h1 0 h2 (by simp [graphC5_adj_iff])
      have heq : I.card = (if (0 : Fin 5) ∈ I then 1 else 0) + (if (1 : Fin 5) ∈ I then 1 else 0) +
          (if (2 : Fin 5) ∈ I then 1 else 0) + (if (3 : Fin 5) ∈ I then 1 else 0) +
          (if (4 : Fin 5) ∈ I then 1 else 0) := by
        calc I.card = (Finset.univ.filter fun v : Fin 5 => v ∈ I).card := by congr 1; ext v; simp
          _ = ∑ v : Fin 5, if v ∈ I then 1 else 0 := Finset.card_filter _ _
          _ = _ := by rw [Fin.sum_univ_five]
      have hpair_le : ∀ a b : Fin 5, ¬ (a ∈ I ∧ b ∈ I) →
          (if a ∈ I then 1 else 0) + (if b ∈ I then 1 else 0) ≤ 1 := fun a b h => by
        by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;> simp [ha, hb] at h ⊢
      by_cases h0m : (0 : Fin 5) ∈ I
      · have h1n : (1 : Fin 5) ∉ I := fun h => h0 ⟨h0m, h⟩
        have h4n : (4 : Fin 5) ∉ I := fun h => h4 ⟨h, h0m⟩
        have h23 := hpair_le 2 3 h2
        simp only [h0m, h1n, h4n, ite_true, ite_false] at heq; omega
      · have h12 := hpair_le 1 2 h1
        have h34 := hpair_le 3 4 h3
        simp only [h0m, ite_false] at heq; omega
    omega
  · have h : IsIndep graphC5 {0, 2} := fun u hu v hv => by
      simp only [graphC5_adj_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
    calc 2 = ({0, 2} : Finset (Fin 5)).card := by decide
      _ ≤ indepNum graphC5 := card_le_indepNum h

private lemma graphC5_delete_two (S : Finset (Fin 5)) (hS : S.card ≤ 2) :
    ∃ I : Finset (Fin 5), Disjoint I S ∧ IsIndep graphC5 I ∧ I.card = 2 := by
  let shift2 : Fin 5 → Fin 5 := fun x => ⟨(x.val + 2) % 5, Nat.mod_lt _ (by decide)⟩
  have hpair : ∀ x : Fin 5, IsIndep graphC5 {x, shift2 x} := by
    intro x; fin_cases x <;> intro u hu v hv <;>
      simp only [shift2, graphC5_adj_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢ <;>
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp
  have hne : ∀ x : Fin 5, x ≠ shift2 x := by
    intro x; fin_cases x <;> simp [shift2]
  by_contra hnone; push Not at hnone
  have hhit : ∀ x : Fin 5, x ∈ S ∨ shift2 x ∈ S := by
    intro x; by_contra hno; push Not at hno
    exact hnone {x, shift2 x}
      (Finset.disjoint_left.mpr fun w hw hS' => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> [exact hno.1 hS'; exact hno.2 hS'])
      (hpair x) (Finset.card_pair (hne x))
  have h0 := hhit 0; have h1 := hhit 1; have h2 := hhit 2; have h3 := hhit 3; have h4 := hhit 4
  have hcard : S.card = (if (0 : Fin 5) ∈ S then 1 else 0) + (if (1 : Fin 5) ∈ S then 1 else 0) +
      (if (2 : Fin 5) ∈ S then 1 else 0) + (if (3 : Fin 5) ∈ S then 1 else 0) +
      (if (4 : Fin 5) ∈ S then 1 else 0) := by
    calc S.card = (Finset.univ.filter fun v : Fin 5 => v ∈ S).card := by congr 1; ext v; simp
      _ = ∑ v : Fin 5, if v ∈ S then 1 else 0 := Finset.card_filter _ _
      _ = _ := by rw [Fin.sum_univ_five]
  change (0 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S at h0
  change (1 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S at h1
  change (2 : Fin 5) ∈ S ∨ (4 : Fin 5) ∈ S at h2
  change (3 : Fin 5) ∈ S ∨ (0 : Fin 5) ∈ S at h3
  change (4 : Fin 5) ∈ S ∨ (1 : Fin 5) ∈ S at h4
  have hsum_ge : ∀ a b : Fin 5, a ∈ S ∨ b ∈ S →
      1 ≤ (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) := fun a b h => by
    rcases h with h | h <;> simp [h]
  by_cases h0m : (0 : Fin 5) ∈ S
  · have h24 : (2 : Fin 5) ∈ S ∨ (4 : Fin 5) ∈ S := h2
    have h13 : (1 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S := h1
    have g1 := hsum_ge 2 4 h24
    have g2 := hsum_ge 1 3 h13
    simp only [h0m, ite_true] at hcard; omega
  · have h2m : (2 : Fin 5) ∈ S := h0.resolve_left h0m
    have h3m : (3 : Fin 5) ∈ S := h3.resolve_right h0m
    have h41 : (4 : Fin 5) ∈ S ∨ (1 : Fin 5) ∈ S := h4
    have g1 := hsum_ge 4 1 h41
    simp only [h0m, h2m, h3m, ite_true, ite_false] at hcard; omega

/-- The 8-vertex Heckman–Thomas graph `L`: `K_{2,2}` on `{0,1} × {2,3}` plus `0-4-5-1` and `2-6-7-3`. -/
private def graphL : SimpleGraph (Fin 8) where
  Adj i j :=
    (i.val, j.val) ∈ ([(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(1,3),(3,1),
      (0,4),(4,0),(4,5),(5,4),(5,1),(1,5),(2,6),(6,2),(6,7),(7,6),(7,3),(3,7)] : List (ℕ × ℕ))
  symm := ⟨fun i j => by revert i j; decide⟩
  loopless := ⟨fun i => by fin_cases i <;> decide⟩

private lemma graphL_adj_iff (i j : Fin 8) :
    graphL.Adj i j ↔
      (i.val, j.val) ∈ ([(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(1,3),(3,1),
        (0,4),(4,0),(4,5),(5,4),(5,1),(1,5),(2,6),(6,2),(6,7),(7,6),(7,3),(3,7)] : List (ℕ × ℕ)) :=
  Iff.rfl

private lemma graphL_connected : graphL.Connected := by
  refine ⟨fun i j => ?_⟩
  have h0 : ∀ k : Fin 8, graphL.Reachable 0 k := by
    intro k; fin_cases k
    · exact SimpleGraph.Reachable.refl 0
    · exact (SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 2 1))
    · exact SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 0 2)
    · exact SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 0 3)
    · exact SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 0 4)
    · exact (SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 4 5))
    · exact (SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 2 6))
    · exact (SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 0 3)).trans
        (SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 3 7))
  exact (h0 i).symm.trans (h0 j)

private lemma graphL_cliqueFree : graphL.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  simp only [graphL_adj_iff] at hab hac hbc
  revert hab hac hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma graphL_degree_two_iff (v : Fin 8) :
    (graphL.degree v = 2 ↔ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) ∧
    (graphL.degree v = 3 ↔ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) := by
  have hd : ∀ w : Fin 8, graphL.degree w = if w.val < 4 then 3 else 2 := by
    intro w; rw [← SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases w
    · change (graphL.neighborFinset 0).card = 3
      have : graphL.neighborFinset 0 = {2, 3, 4} := by ext u; simp only [SimpleGraph.mem_neighborFinset, graphL_adj_iff]; fin_cases u <;> decide
      rw [this]; decide
    · change (graphL.neighborFinset 1).card = 3
      have : graphL.neighborFinset 1 = {2, 3, 5} := by ext u; simp only [SimpleGraph.mem_neighborFinset, graphL_adj_iff]; fin_cases u <;> decide
      rw [this]; decide
    · change (graphL.neighborFinset 2).card = 3
      have : graphL.neighborFinset 2 = {0, 1, 6} := by ext u; simp only [SimpleGraph.mem_neighborFinset, graphL_adj_iff]; fin_cases u <;> decide
      rw [this]; decide
    · change (graphL.neighborFinset 3).card = 3
      have : graphL.neighborFinset 3 = {0, 1, 7} := by ext u; simp only [SimpleGraph.mem_neighborFinset, graphL_adj_iff]; fin_cases u <;> decide
      rw [this]; decide
    · change (graphL.neighborFinset 4).card = 2
      have : graphL.neighborFinset 4 = {0, 5} := by ext u; simp only [SimpleGraph.mem_neighborFinset, graphL_adj_iff]; fin_cases u <;> decide
      rw [this]; decide
    · change (graphL.neighborFinset 5).card = 2
      have : graphL.neighborFinset 5 = {4, 1} := by ext u; simp only [SimpleGraph.mem_neighborFinset, graphL_adj_iff]; fin_cases u <;> decide
      rw [this]; decide
    · change (graphL.neighborFinset 6).card = 2
      have : graphL.neighborFinset 6 = {2, 7} := by ext u; simp only [SimpleGraph.mem_neighborFinset, graphL_adj_iff]; fin_cases u <;> decide
      rw [this]; decide
    · change (graphL.neighborFinset 7).card = 2
      have : graphL.neighborFinset 7 = {6, 3} := by ext u; simp only [SimpleGraph.mem_neighborFinset, graphL_adj_iff]; fin_cases u <;> decide
      rw [this]; decide
  rw [hd v]; fin_cases v <;> decide

private lemma graphL_edge_card : graphL.edgeFinset.card = 10 := by
  have h := sum_degree_eq_two_edges graphL
  have hdeg : ∀ v : Fin 8, graphL.degree v = if v.val < 4 then 3 else 2 := by
    intro v; have ⟨h2, h3⟩ := graphL_degree_two_iff v
    fin_cases v <;> simp_all
  have hs : ∑ v : Fin 8, graphL.degree v = 20 := by
    calc ∑ v : Fin 8, graphL.degree v = ∑ v : Fin 8, (if v.val < 4 then 3 else 2) :=
          Finset.sum_congr rfl fun v _ => hdeg v
      _ = 20 := by decide
  omega

private lemma graphL_indepNum : indepNum graphL = 3 := by
  apply le_antisymm
  · obtain ⟨I, hI, hcard⟩ := exists_maxIndep graphL
    rw [← hcard]
    have hno : ∀ u v : Fin 8, graphL.Adj u v → ¬ (u ∈ I ∧ v ∈ I) := fun u v hadj ⟨hu, hv⟩ => hI u hu v hv hadj
    have h02 := hno 0 2 (by simp [graphL_adj_iff]); have h03 := hno 0 3 (by simp [graphL_adj_iff])
    have h12 := hno 1 2 (by simp [graphL_adj_iff]); have h13 := hno 1 3 (by simp [graphL_adj_iff])
    have h04 := hno 0 4 (by simp [graphL_adj_iff]); have h45 := hno 4 5 (by simp [graphL_adj_iff]); have h51 := hno 5 1 (by simp [graphL_adj_iff])
    have h26 := hno 2 6 (by simp [graphL_adj_iff]); have h67 := hno 6 7 (by simp [graphL_adj_iff]); have h73 := hno 7 3 (by simp [graphL_adj_iff])
    have hsum : I.card = (if (0 : Fin 8) ∈ I then 1 else 0) + (if (1 : Fin 8) ∈ I then 1 else 0) +
        (if (2 : Fin 8) ∈ I then 1 else 0) + (if (3 : Fin 8) ∈ I then 1 else 0) +
        (if (4 : Fin 8) ∈ I then 1 else 0) + (if (5 : Fin 8) ∈ I then 1 else 0) +
        (if (6 : Fin 8) ∈ I then 1 else 0) + (if (7 : Fin 8) ∈ I then 1 else 0) := by
      calc I.card = (Finset.univ.filter fun v : Fin 8 => v ∈ I).card := by congr 1; ext v; simp
        _ = ∑ v : Fin 8, if v ∈ I then 1 else 0 := Finset.card_filter _ _
        _ = _ := by rw [Fin.sum_univ_eight]
    have hpair_le : ∀ a b : Fin 8, ¬ (a ∈ I ∧ b ∈ I) →
        (if a ∈ I then 1 else 0) + (if b ∈ I then 1 else 0) ≤ 1 := fun a b h => by
      by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;> simp [ha, hb] at h ⊢
    have hp45 := hpair_le 4 5 h45
    have hp67 := hpair_le 6 7 h67
    by_cases h0m : (0 : Fin 8) ∈ I
    · have h2n : (2 : Fin 8) ∉ I := fun h => h02 ⟨h0m, h⟩
      have h3n : (3 : Fin 8) ∉ I := fun h => h03 ⟨h0m, h⟩
      have h4n : (4 : Fin 8) ∉ I := fun h => h04 ⟨h0m, h⟩
      have hp15 := hpair_le 1 5 (fun ⟨h1, h5⟩ => h51 ⟨h5, h1⟩)
      simp only [h0m, h2n, h3n, h4n, ite_true, ite_false] at hsum; omega
    · by_cases h1m : (1 : Fin 8) ∈ I
      · have h2n : (2 : Fin 8) ∉ I := fun h => h12 ⟨h1m, h⟩
        have h3n : (3 : Fin 8) ∉ I := fun h => h13 ⟨h1m, h⟩
        have h5n : (5 : Fin 8) ∉ I := fun h => h51 ⟨h, h1m⟩
        simp only [h0m, h1m, h2n, h3n, h5n, ite_true, ite_false] at hsum; omega
      · by_cases h2m : (2 : Fin 8) ∈ I
        · have h6n : (6 : Fin 8) ∉ I := fun h => h26 ⟨h2m, h⟩
          have hp37 := hpair_le 3 7 (fun ⟨h3, h7⟩ => h73 ⟨h7, h3⟩)
          simp only [h0m, h1m, h2m, h6n, ite_true, ite_false] at hsum; omega
        · by_cases h3m : (3 : Fin 8) ∈ I
          · have h7n : (7 : Fin 8) ∉ I := fun h => h73 ⟨h, h3m⟩
            simp only [h0m, h1m, h2m, h3m, h7n, ite_true, ite_false] at hsum; omega
          · simp only [h0m, h1m, h2m, h3m, ite_false] at hsum; omega
  · have h : IsIndep graphL {0, 1, 6} := fun u hu v hv => by
      simp only [graphL_adj_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide
    calc 3 = ({0, 1, 6} : Finset (Fin 8)).card := by decide
      _ ≤ indepNum graphL := card_le_indepNum h

private lemma graphL_delete_three_deg2 (S : Finset (Fin 8)) (hS : S.card ≤ 3)
    (hdeg2 : ∀ v ∈ S, graphL.degree v = 2) :
    ∃ I : Finset (Fin 8), Disjoint I S ∧ IsIndep graphL I ∧ I.card = 3 := by
  have hsub : S ⊆ {4, 5, 6, 7} := fun v hv => by
    have := (graphL_degree_two_iff v).1.mp (hdeg2 v hv)
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
  have hex : ∃ w : Fin 8, w ∈ ({4, 5, 6, 7} : Finset (Fin 8)) ∧ w ∉ S := by
    by_contra hall; push Not at hall
    have := Finset.card_le_card (show ({4, 5, 6, 7} : Finset (Fin 8)) ⊆ S from hall)
    have h4 : ({4, 5, 6, 7} : Finset (Fin 8)).card = 4 := by decide
    omega
  obtain ⟨w, hw, hwN⟩ := hex
  have hno01 : (0 : Fin 8) ∉ S ∧ (1 : Fin 8) ∉ S := ⟨fun h => by have := hsub h; simp at this,
    fun h => by have := hsub h; simp at this⟩
  have hno23 : (2 : Fin 8) ∉ S ∧ (3 : Fin 8) ∉ S := ⟨fun h => by have := hsub h; simp at this,
    fun h => by have := hsub h; simp at this⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · refine ⟨{2, 3, 4}, Finset.disjoint_left.mpr fun x hx hS' => ?_,
      fun u hu v hv => by simp only [graphL_adj_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide, by decide⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact hno23.1 hS'; exact hno23.2 hS'; exact hwN hS']
  · refine ⟨{2, 3, 5}, Finset.disjoint_left.mpr fun x hx hS' => ?_,
      fun u hu v hv => by simp only [graphL_adj_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide, by decide⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact hno23.1 hS'; exact hno23.2 hS'; exact hwN hS']
  · refine ⟨{0, 1, 6}, Finset.disjoint_left.mpr fun x hx hS' => ?_,
      fun u hu v hv => by simp only [graphL_adj_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide, by decide⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact hno01.1 hS'; exact hno01.2 hS'; exact hwN hS']
  · refine ⟨{0, 1, 7}, Finset.disjoint_left.mpr fun x hx hS' => ?_,
      fun u hu v hv => by simp only [graphL_adj_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide, by decide⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact hno01.1 hS'; exact hno01.2 hS'; exact hwN hS']

/-- Bridge-join of `G₁ : SimpleGraph (Fin n₁)` and `G₂ : SimpleGraph (Fin n₂)` along edge `u-v`. -/
private def bridgeFin {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
    (u : Fin n₁) (v : Fin n₂) : SimpleGraph (Fin (n₁ + n₂)) where
  Adj i j :=
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl x, Sum.inl y => G₁.Adj x y
    | Sum.inr x, Sum.inr y => G₂.Adj x y
    | Sum.inl x, Sum.inr y => x = u ∧ y = v
    | Sum.inr x, Sum.inl y => x = v ∧ y = u
  symm := ⟨fun i j => by
    cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j
    · exact fun h => h.symm
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · exact fun h => h.symm⟩
  loopless := ⟨fun i => by
    cases h : finSumFinEquiv.symm i
    · exact G₁.loopless.irrefl _
    · exact G₂.loopless.irrefl _⟩

/-- Gadget-attachment graph `G + {v, u₁, u₂}` with edges `v-u₁, v-u₂, u₁-a, u₂-b, u₂-c`
(where `0 = v, 1 = u₁, 2 = u₂` in `Fin 3`). -/
private def attachVFin {n : ℕ} (G : SimpleGraph (Fin n)) (a b c : Fin n) :
    SimpleGraph (Fin (n + 3)) where
  Adj i j :=
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inr p, Sum.inr q => (p = 0 ∧ (q = 1 ∨ q = 2)) ∨ (q = 0 ∧ (p = 1 ∨ p = 2))
    | Sum.inl x, Sum.inr p => (p = 1 ∧ x = a) ∨ (p = 2 ∧ (x = b ∨ x = c))
    | Sum.inr p, Sum.inl x => (p = 1 ∧ x = a) ∨ (p = 2 ∧ (x = b ∨ x = c))
  symm := ⟨fun i j => by
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j
    · exact fun h => h.symm
    · exact id
    · exact id
    · simp [Or.comm]⟩
  loopless := ⟨fun i => by
    cases finSumFinEquiv.symm i with
    | inl x => exact G.loopless.irrefl x
    | inr p => fin_cases p <;> simp⟩

/-- Heckman–Thomas (2001) difficult graphs on `Fin n`: `C₅`, `L`, and bridge-joins of difficult
graphs at degree-2 vertices. -/
private inductive IsDiffFin : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop
  | c5 : IsDiffFin graphC5
  | L  : IsDiffFin graphL
  | bridge {n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
      (u : Fin n₁) (v : Fin n₂) (hu : G₁.degree u = 2) (hv : G₂.degree v = 2)
      (h1 : IsDiffFin G₁) (h2 : IsDiffFin G₂) : IsDiffFin (bridgeFin G₁ G₂ u v)

/-- Isomorphism-closed difficult predicate on `SimpleGraph (Fin n)`. -/
private def IsDifficult {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (m : ℕ) (H : SimpleGraph (Fin m)), IsDiffFin H ∧ Nonempty (G ≃g H)

private lemma bridgeFin_degree_inl {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
    (u : Fin n₁) (v : Fin n₂) (x : Fin n₁) :
    (bridgeFin G₁ G₂ u v).degree (finSumFinEquiv (Sum.inl x)) =
      G₁.degree x + if x = u then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let inlE : Fin n₁ → Fin (n₁ + n₂) := fun y => finSumFinEquiv (Sum.inl y)
  let A : Finset (Fin (n₁ + n₂)) := (G₁.neighborFinset x).image inlE
  have hAcard : A.card = (G₁.neighborFinset x).card :=
    Finset.card_image_of_injective _ (fun _ _ h => Sum.inl_injective (finSumFinEquiv.injective h))
  by_cases hxu : x = u
  · subst hxu; rw [ite_eq_left rfl]
    let w : Fin (n₁ + n₂) := finSumFinEquiv (Sum.inr v)
    have hset : (bridgeFin G₁ G₂ x v).neighborFinset (finSumFinEquiv (Sum.inl x)) = insert w A := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, A, Finset.mem_image, inlE]
      constructor
      · intro hz; dsimp only [bridgeFin] at hz; simp only [Equiv.symm_apply_apply] at hz
        cases h : finSumFinEquiv.symm z with
        | inl y => rw [h] at hz; right; exact ⟨y, hz, by rw [← h, Equiv.apply_symm_apply]⟩
        | inr y => rw [h] at hz; left; apply finSumFinEquiv.symm.injective; rw [h, hz.2]; exact (Equiv.symm_apply_apply _ _).symm
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · show (bridgeFin G₁ G₂ x v).Adj _ _; simp [bridgeFin, w]
        · show (bridgeFin G₁ G₂ x v).Adj _ _; simpa [bridgeFin] using hy
    have hwN : w ∉ A := fun hm => by
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hm
      have := finSumFinEquiv.injective hy; cases this
    rw [hset, Finset.card_insert_of_notMem hwN, hAcard]
  · rw [ite_eq_right hxu, add_zero]
    have hset : (bridgeFin G₁ G₂ u v).neighborFinset (finSumFinEquiv (Sum.inl x)) = A := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, A, Finset.mem_image, inlE]
      constructor
      · intro hz; dsimp only [bridgeFin] at hz; simp only [Equiv.symm_apply_apply] at hz
        cases h : finSumFinEquiv.symm z with
        | inl y => rw [h] at hz; exact ⟨y, hz, by rw [← h, Equiv.apply_symm_apply]⟩
        | inr y => rw [h] at hz; exact absurd hz.1 hxu
      · rintro ⟨y, hy, rfl⟩; simpa [bridgeFin] using hy
    rw [hset, hAcard]

private lemma bridgeFin_degree_inr {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
    (u : Fin n₁) (v : Fin n₂) (y : Fin n₂) :
    (bridgeFin G₁ G₂ u v).degree (finSumFinEquiv (Sum.inr y)) =
      G₂.degree y + if y = v then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let inrE : Fin n₂ → Fin (n₁ + n₂) := fun z => finSumFinEquiv (Sum.inr z)
  let A : Finset (Fin (n₁ + n₂)) := (G₂.neighborFinset y).image inrE
  have hAcard : A.card = (G₂.neighborFinset y).card :=
    Finset.card_image_of_injective _ (fun _ _ h => Sum.inr_injective (finSumFinEquiv.injective h))
  by_cases hyv : y = v
  · subst hyv; rw [ite_eq_left rfl]
    let w : Fin (n₁ + n₂) := finSumFinEquiv (Sum.inl u)
    have hset : (bridgeFin G₁ G₂ u y).neighborFinset (finSumFinEquiv (Sum.inr y)) = insert w A := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, A, Finset.mem_image, inrE]
      constructor
      · intro hz; dsimp only [bridgeFin] at hz; simp only [Equiv.symm_apply_apply] at hz
        cases h : finSumFinEquiv.symm z with
        | inl x => rw [h] at hz; left; apply finSumFinEquiv.symm.injective; rw [h, hz.2]; exact (Equiv.symm_apply_apply _ _).symm
        | inr x => rw [h] at hz; right; exact ⟨x, hz, by rw [← h, Equiv.apply_symm_apply]⟩
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · show (bridgeFin G₁ G₂ u y).Adj _ _; simp [bridgeFin, w]
        · show (bridgeFin G₁ G₂ u y).Adj _ _; simpa [bridgeFin] using hx
    have hwN : w ∉ A := fun hm => by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
      have := finSumFinEquiv.injective hx; cases this
    rw [hset, Finset.card_insert_of_notMem hwN, hAcard]
  · rw [ite_eq_right hyv, add_zero]
    have hset : (bridgeFin G₁ G₂ u v).neighborFinset (finSumFinEquiv (Sum.inr y)) = A := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, A, Finset.mem_image, inrE]
      constructor
      · intro hz; dsimp only [bridgeFin] at hz; simp only [Equiv.symm_apply_apply] at hz
        cases h : finSumFinEquiv.symm z with
        | inl x => rw [h] at hz; exact absurd hz.1 hyv
        | inr x => rw [h] at hz; exact ⟨x, hz, by rw [← h, Equiv.apply_symm_apply]⟩
      · rintro ⟨x, hx, rfl⟩; simpa [bridgeFin] using hx
    rw [hset, hAcard]

private lemma bridgeFin_edge_card {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
    (u : Fin n₁) (v : Fin n₂) :
    (bridgeFin G₁ G₂ u v).edgeFinset.card = G₁.edgeFinset.card + G₂.edgeFinset.card + 1 := by
  have h1 := sum_degree_eq_two_edges (bridgeFin G₁ G₂ u v)
  have hsum : ∑ i : Fin (n₁ + n₂), (bridgeFin G₁ G₂ u v).degree i =
      ∑ x : Fin n₁, (bridgeFin G₁ G₂ u v).degree (finSumFinEquiv (Sum.inl x)) +
      ∑ y : Fin n₂, (bridgeFin G₁ G₂ u v).degree (finSumFinEquiv (Sum.inr y)) := by
    calc ∑ i : Fin (n₁ + n₂), (bridgeFin G₁ G₂ u v).degree i
        = ∑ s : Fin n₁ ⊕ Fin n₂, (bridgeFin G₁ G₂ u v).degree (finSumFinEquiv s) :=
          (Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl)).symm
      _ = _ := Fintype.sum_sum_type _
  rw [hsum] at h1
  simp_rw [bridgeFin_degree_inl, bridgeFin_degree_inr, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h1
  have h2 := sum_degree_eq_two_edges G₁
  have h3 := sum_degree_eq_two_edges G₂
  omega

private lemma IsDiffFin.basic_props {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDiffFin G) :
    0 < n ∧ G.Connected ∧ G.CliqueFree 3 ∧ (∀ v : Fin n, 2 ≤ G.degree v ∧ G.degree v ≤ 3) ∧
    4 + 2 * G.edgeFinset.card ≤ 3 * n := by
  induction h with
  | c5 =>
    refine ⟨by decide, graphC5_connected, graphC5_cliqueFree,
      fun v => by rw [graphC5_degree]; omega, by rw [graphC5_edge_card]; omega⟩
  | L =>
    refine ⟨by decide, graphL_connected, graphL_cliqueFree,
      fun v => by
        have ⟨h2, h3⟩ := graphL_degree_two_iff v
        fin_cases v
        · have := h3.mpr (by simp); omega
        · have := h3.mpr (by simp); omega
        · have := h3.mpr (by simp); omega
        · have := h3.mpr (by simp); omega
        · have := h2.mpr (by simp); omega
        · have := h2.mpr (by simp); omega
        · have := h2.mpr (by simp); omega
        · have := h2.mpr (by simp); omega,
      by rw [graphL_edge_card]⟩
  | @bridge n₁ n₂ G₁ G₂ u v hu hv _ _ ih1 ih2 =>
    obtain ⟨hp1, hc1, htf1, hd1, hf1⟩ := ih1
    obtain ⟨hp2, hc2, htf2, hd2, hf2⟩ := ih2
    have : Nonempty (Fin (n₁ + n₂)) := ⟨⟨0, by omega⟩⟩
    have hconn : (bridgeFin G₁ G₂ u v).Connected := by
      refine ⟨fun i j => ?_⟩
      have hreach_inl : ∀ x y : Fin n₁,
          (bridgeFin G₁ G₂ u v).Reachable (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inl y)) := by
        intro x y; obtain ⟨w⟩ := hc1.preconnected x y
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a m c ham _ ihw =>
          exact (SimpleGraph.Adj.reachable (show (bridgeFin G₁ G₂ u v).Adj _ _ by simpa [bridgeFin] using ham)).trans ihw
      have hreach_inr : ∀ x y : Fin n₂,
          (bridgeFin G₁ G₂ u v).Reachable (finSumFinEquiv (Sum.inr x)) (finSumFinEquiv (Sum.inr y)) := by
        intro x y; obtain ⟨w⟩ := hc2.preconnected x y
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a m c ham _ ihw =>
          exact (SimpleGraph.Adj.reachable (show (bridgeFin G₁ G₂ u v).Adj _ _ by simpa [bridgeFin] using ham)).trans ihw
      have hbr : (bridgeFin G₁ G₂ u v).Reachable (finSumFinEquiv (Sum.inl u)) (finSumFinEquiv (Sum.inr v)) :=
        SimpleGraph.Adj.reachable (by simp [bridgeFin])
      have hi := finSumFinEquiv.apply_symm_apply i
      have hj := finSumFinEquiv.apply_symm_apply j
      rw [← hi, ← hj]
      cases finSumFinEquiv.symm i with
      | inl x => cases finSumFinEquiv.symm j with
        | inl y => exact hreach_inl x y
        | inr y => exact ((hreach_inl x u).trans hbr).trans (hreach_inr v y)
      | inr x => cases finSumFinEquiv.symm j with
        | inl y => exact ((hreach_inr x v).trans hbr.symm).trans (hreach_inl u y)
        | inr y => exact hreach_inr x y
    have htf : (bridgeFin G₁ G₂ u v).CliqueFree 3 := by
      intro s hs
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
      dsimp only [bridgeFin] at hab hac hbc
      cases ha : finSumFinEquiv.symm a <;> cases hb : finSumFinEquiv.symm b <;>
        cases hc : finSumFinEquiv.symm c <;> simp only [ha, hb, hc] at hab hac hbc
      · exact htf1 {_, _, _} (SimpleGraph.is3Clique_iff.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩)
      · exact False.elim (G₁.loopless.irrefl _ (by rcases hac with ⟨rfl, _⟩; rcases hbc with ⟨rfl, _⟩; exact hab))
      · exact False.elim (G₁.loopless.irrefl _ (by rcases hab with ⟨rfl, _⟩; rcases hbc with ⟨_, rfl⟩; exact hac))
      · exact False.elim (G₂.loopless.irrefl _ (by rcases hab with ⟨_, rfl⟩; rcases hac with ⟨_, rfl⟩; exact hbc))
      · exact False.elim (G₁.loopless.irrefl _ (by rcases hab with ⟨_, rfl⟩; rcases hac with ⟨_, rfl⟩; exact hbc))
      · exact False.elim (G₂.loopless.irrefl _ (by rcases hab with ⟨rfl, _⟩; rcases hbc with ⟨_, rfl⟩; exact hac))
      · exact False.elim (G₂.loopless.irrefl _ (by rcases hac with ⟨rfl, _⟩; rcases hbc with ⟨rfl, _⟩; exact hab))
      · exact htf2 {_, _, _} (SimpleGraph.is3Clique_iff.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩)
    have hdeg : ∀ i : Fin (n₁ + n₂), 2 ≤ (bridgeFin G₁ G₂ u v).degree i ∧ (bridgeFin G₁ G₂ u v).degree i ≤ 3 := by
      intro i; rw [← finSumFinEquiv.apply_symm_apply i]
      cases finSumFinEquiv.symm i with
      | inl x =>
        rw [bridgeFin_degree_inl]; have := hd1 x
        by_cases hxu : x = u
        · rw [ite_eq_left hxu, hxu, hu]; omega
        · rw [ite_eq_right hxu]; omega
      | inr y =>
        rw [bridgeFin_degree_inr]; have := hd2 y
        by_cases hyv : y = v
        · rw [ite_eq_left hyv, hyv, hv]; omega
        · rw [ite_eq_right hyv]; omega
    exact ⟨by omega, hconn, htf, hdeg, by rw [bridgeFin_edge_card]; omega⟩

private lemma IsDiffFin.delete_two_and_alpha {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDiffFin G) :
    4 * n = 7 * indepNum G + G.edgeFinset.card + 1 ∧
    ∀ S : Finset (Fin n), S.card ≤ 2 → (∀ v ∈ S, G.degree v = 2) →
      ∃ I : Finset (Fin n), Disjoint I S ∧ IsIndep G I ∧ I.card = indepNum G := by
  induction h with
  | c5 =>
    exact ⟨by rw [graphC5_indepNum, graphC5_edge_card],
      fun S hS _ => by rw [graphC5_indepNum]; exact graphC5_delete_two S hS⟩
  | L =>
    exact ⟨by rw [graphL_indepNum, graphL_edge_card],
      fun S hS hd => by rw [graphL_indepNum]; exact graphL_delete_three_deg2 S (by omega) hd⟩
  | @bridge n₁ n₂ G₁ G₂ u v hu hv _ _ ih1 ih2 =>
    obtain ⟨heq1, hd1⟩ := ih1
    obtain ⟨heq2, hd2⟩ := ih2
    let inlE : Fin n₁ → Fin (n₁ + n₂) := fun x => finSumFinEquiv (Sum.inl x)
    let inrE : Fin n₂ → Fin (n₁ + n₂) := fun y => finSumFinEquiv (Sum.inr y)
    have hinl_inj : Function.Injective inlE := fun _ _ h => Sum.inl_injective (finSumFinEquiv.injective h)
    have hinr_inj : Function.Injective inrE := fun _ _ h => Sum.inr_injective (finSumFinEquiv.injective h)
    have halpha : indepNum (bridgeFin G₁ G₂ u v) = indepNum G₁ + indepNum G₂ := by
      apply le_antisymm
      · obtain ⟨I, hI, hcard⟩ := exists_maxIndep (bridgeFin G₁ G₂ u v)
        rw [← hcard]
        let I₁ : Finset (Fin n₁) := Finset.univ.filter fun x => inlE x ∈ I
        let I₂ : Finset (Fin n₂) := Finset.univ.filter fun y => inrE y ∈ I
        have hI1 : IsIndep G₁ I₁ := fun x hx y hy hadj =>
          hI _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2 (by simpa [bridgeFin, inlE] using hadj)
        have hI2 : IsIndep G₂ I₂ := fun x hx y hy hadj =>
          hI _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2 (by simpa [bridgeFin, inrE] using hadj)
        have hsplit : I.card = I₁.card + I₂.card := by
          have h1 : (I₁.image inlE).card = I₁.card := Finset.card_image_of_injective _ hinl_inj
          have h2 : (I₂.image inrE).card = I₂.card := Finset.card_image_of_injective _ hinr_inj
          rw [← h1, ← h2, ← Finset.card_union_of_disjoint]
          · congr 1; ext i; rw [← finSumFinEquiv.apply_symm_apply i]
            cases finSumFinEquiv.symm i with
            | inl x =>
              change inlE x ∈ I ↔ inlE x ∈ I₁.image inlE ∪ I₂.image inrE
              simp only [Finset.mem_union, Finset.mem_image, I₁, I₂, Finset.mem_filter,
                Finset.mem_univ, true_and, hinl_inj.eq_iff, exists_eq_right]
              constructor
              · intro h; exact Or.inl h
              · rintro (h | ⟨y, _, hy⟩)
                · exact h
                · cases finSumFinEquiv.injective hy
            | inr y =>
              change inrE y ∈ I ↔ inrE y ∈ I₁.image inlE ∪ I₂.image inrE
              simp only [Finset.mem_union, Finset.mem_image, I₁, I₂, Finset.mem_filter,
                Finset.mem_univ, true_and, hinr_inj.eq_iff, exists_eq_right]
              constructor
              · intro h; exact Or.inr h
              · rintro (⟨x, _, hx⟩ | h)
                · cases finSumFinEquiv.injective hx
                · exact h
          · rw [Finset.disjoint_left]; intro z hz1 hz2
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz1
            obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hz2
            cases finSumFinEquiv.injective hy
        rw [hsplit]
        exact Nat.add_le_add (card_le_indepNum hI1) (card_le_indepNum hI2)
      · obtain ⟨I₁, hdisj1, hI1, hc1⟩ := hd1 {u} (by simp) (by simpa using hu)
        obtain ⟨I₂, hI2, hc2⟩ := exists_maxIndep G₂
        let J : Finset (Fin (n₁ + n₂)) := (I₁.image inlE) ∪ (I₂.image inrE)
        have hdisj : Disjoint (I₁.image inlE) (I₂.image inrE) := Finset.disjoint_left.mpr fun z h1 h2 => by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h2
          cases finSumFinEquiv.injective hy
        have hJind : IsIndep (bridgeFin G₁ G₂ u v) J := by
          intro a ha b hb hadj
          rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
            exact hI1 x hx y hy (by simpa [bridgeFin, inlE] using hadj)
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
            have hxu : x = u := (by simpa [bridgeFin, inlE, inrE] using hadj : x = u ∧ y = v).1
            exact Finset.disjoint_left.mp hdisj1 (hxu ▸ hx) (Finset.mem_singleton_self u)
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
            have hyu : y = u := (by simpa [bridgeFin, inlE, inrE] using hadj : x = v ∧ y = u).2
            exact Finset.disjoint_left.mp hdisj1 (hyu ▸ hy) (Finset.mem_singleton_self u)
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
            exact hI2 x hx y hy (by simpa [bridgeFin, inrE] using hadj)
        have hJcard : J.card = indepNum G₁ + indepNum G₂ := by
          rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ hinl_inj,
            Finset.card_image_of_injective _ hinr_inj, hc1, hc2]
        rw [← hJcard]; exact card_le_indepNum hJind
    refine ⟨by rw [halpha, bridgeFin_edge_card]; omega, fun S hS hdeg2 => ?_⟩
    let S₁ : Finset (Fin n₁) := Finset.univ.filter fun x => inlE x ∈ S
    let S₂ : Finset (Fin n₂) := Finset.univ.filter fun y => inrE y ∈ S
    have huN : u ∉ S₁ := fun hm => by
      have := hdeg2 _ (Finset.mem_filter.mp hm).2; rw [bridgeFin_degree_inl, ite_eq_left rfl, hu] at this; omega
    have hvN : v ∉ S₂ := fun hm => by
      have := hdeg2 _ (Finset.mem_filter.mp hm).2; rw [bridgeFin_degree_inr, ite_eq_left rfl, hv] at this; omega
    have hS1d : ∀ x ∈ S₁, G₁.degree x = 2 := fun x hx => by
      have := hdeg2 _ (Finset.mem_filter.mp hx).2
      have hne : x ≠ u := fun h => huN (h ▸ hx)
      rw [bridgeFin_degree_inl, ite_eq_right hne, add_zero] at this; exact this
    have hS2d : ∀ y ∈ S₂, G₂.degree y = 2 := fun y hy => by
      have := hdeg2 _ (Finset.mem_filter.mp hy).2
      have hne : y ≠ v := fun h => hvN (h ▸ hy)
      rw [bridgeFin_degree_inr, ite_eq_right hne, add_zero] at this; exact this
    have hScard : S₁.card + S₂.card = S.card := by
      have h1 : (S₁.image inlE).card = S₁.card := Finset.card_image_of_injective _ hinl_inj
      have h2 : (S₂.image inrE).card = S₂.card := Finset.card_image_of_injective _ hinr_inj
      rw [← h1, ← h2, ← Finset.card_union_of_disjoint]
      · congr 1; ext i; rw [← finSumFinEquiv.apply_symm_apply i]
        cases finSumFinEquiv.symm i with
        | inl x =>
          change inlE x ∈ S₁.image inlE ∪ S₂.image inrE ↔ inlE x ∈ S
          simp only [Finset.mem_union, Finset.mem_image, S₁, S₂, Finset.mem_filter,
            Finset.mem_univ, true_and, hinl_inj.eq_iff, exists_eq_right]
          constructor
          · rintro (h | ⟨y, _, hy⟩)
            · exact h
            · cases finSumFinEquiv.injective hy
          · intro h; exact Or.inl h
        | inr y =>
          change inrE y ∈ S₁.image inlE ∪ S₂.image inrE ↔ inrE y ∈ S
          simp only [Finset.mem_union, Finset.mem_image, S₁, S₂, Finset.mem_filter,
            Finset.mem_univ, true_and, hinr_inj.eq_iff, exists_eq_right]
          constructor
          · rintro (⟨x, _, hx⟩ | h)
            · cases finSumFinEquiv.injective hx
            · exact h
          · intro h; exact Or.inr h
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hz2
        cases finSumFinEquiv.injective hy
    have hmk : ∀ (I₁ : Finset (Fin n₁)) (I₂ : Finset (Fin n₂)),
        Disjoint I₁ S₁ → Disjoint I₂ S₂ → IsIndep G₁ I₁ → IsIndep G₂ I₂ →
        (u ∉ I₁ ∨ v ∉ I₂) → I₁.card = indepNum G₁ → I₂.card = indepNum G₂ →
        ∃ I : Finset (Fin (n₁ + n₂)), Disjoint I S ∧ IsIndep (bridgeFin G₁ G₂ u v) I ∧
          I.card = indepNum (bridgeFin G₁ G₂ u v) := by
      intro I₁ I₂ hdi1 hdi2 hi1 hi2 huv hc1 hc2
      let J : Finset (Fin (n₁ + n₂)) := (I₁.image inlE) ∪ (I₂.image inrE)
      have hd : Disjoint (I₁.image inlE) (I₂.image inrE) := Finset.disjoint_left.mpr fun z h1 h2 => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h2
        cases finSumFinEquiv.injective hy
      refine ⟨J, Finset.disjoint_left.mpr fun z hz hS' => ?_, ?_, ?_⟩
      · rcases Finset.mem_union.mp hz with hz | hz
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.disjoint_left.mp hdi1 hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.disjoint_left.mp hdi2 hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)
      · intro a ha b hb hadj
        rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          exact hi1 x hx y hy (by simpa [bridgeFin, inlE] using hadj)
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨rfl, rfl⟩ : x = u ∧ y = v := by simpa [bridgeFin, inlE, inrE] using hadj
          rcases huv with h | h <;> [exact h hx; exact h hy]
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨rfl, rfl⟩ : x = v ∧ y = u := by simpa [bridgeFin, inlE, inrE] using hadj
          rcases huv with h | h <;> [exact h hy; exact h hx]
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          exact hi2 x hx y hy (by simpa [bridgeFin, inrE] using hadj)
      · rw [Finset.card_union_of_disjoint hd,
          Finset.card_image_of_injective _ hinl_inj,
          Finset.card_image_of_injective _ hinr_inj,
          hc1, hc2, halpha]
    by_cases h1le : S₁.card ≤ 1
    · obtain ⟨I₁, hdI1, hi1, hc1⟩ := hd1 (insert u S₁) ((Finset.card_insert_le _ _).trans (by omega))
        (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx <;> [exact hu; exact hS1d x hx])
      obtain ⟨I₂, hdI2, hi2, hc2⟩ := hd2 S₂ (by omega) hS2d
      exact hmk I₁ I₂ (hdI1.mono_right (Finset.subset_insert _ _)) hdI2 hi1 hi2
        (Or.inl (fun h => Finset.disjoint_left.mp hdI1 h (Finset.mem_insert_self u S₁))) hc1 hc2
    · obtain ⟨I₁, hdI1, hi1, hc1⟩ := hd1 S₁ (by omega) hS1d
      obtain ⟨I₂, hdI2, hi2, hc2⟩ := hd2 (insert v S₂) ((Finset.card_insert_le _ _).trans (by omega))
        (fun y hy => by rcases Finset.mem_insert.mp hy with rfl | hy <;> [exact hv; exact hS2d y hy])
      exact hmk I₁ I₂ hdI1 (hdI2.mono_right (Finset.subset_insert _ _)) hi1 hi2
        (Or.inr (fun h => Finset.disjoint_left.mp hdI2 h (Finset.mem_insert_self v S₂))) hc1 hc2

/-- Exact deficit characterization of `IsDiffFin`:
- `3n - 2m = 4` implies `G ≃g graphL`;
- `3n - 2m = 5` implies `G ≃g graphC5`;
- `3n - 2m = 6` implies `G ≃g bridgeFin graphL graphL u v` with `deg u = deg v = 2`. -/
private lemma IsDiffFin.deficit_classify {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDiffFin G) :
    (3 * n = 2 * G.edgeFinset.card + 4 → Nonempty (G ≃g graphL)) ∧
    (3 * n = 2 * G.edgeFinset.card + 5 → Nonempty (G ≃g graphC5)) ∧
    (3 * n = 2 * G.edgeFinset.card + 6 →
      ∃ (u v : Fin 8), graphL.degree u = 2 ∧ graphL.degree v = 2 ∧
        Nonempty (G ≃g bridgeFin graphL graphL u v)) := by
  induction h with
  | c5 =>
    refine ⟨fun h => by rw [graphC5_edge_card] at h; omega,
      fun _ => ⟨SimpleGraph.Iso.refl⟩,
      fun h => by rw [graphC5_edge_card] at h; omega⟩
  | L =>
    refine ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩,
      fun h => by rw [graphL_edge_card] at h; omega,
      fun h => by rw [graphL_edge_card] at h; omega⟩
  | @bridge n₁ n₂ G₁ G₂ u v hu hv h1 h2 ih1 ih2 =>
    have hf1 := h1.basic_props.2.2.2.2
    have hf2 := h2.basic_props.2.2.2.2
    have he := bridgeFin_edge_card G₁ G₂ u v
    refine ⟨fun h => by omega, fun h => by omega, fun h => ?_⟩
    have hd1 : 3 * n₁ = 2 * G₁.edgeFinset.card + 4 := by omega
    have hd2 : 3 * n₂ = 2 * G₂.edgeFinset.card + 4 := by omega
    obtain ⟨e₁⟩ := ih1.1 hd1
    obtain ⟨e₂⟩ := ih2.1 hd2
    refine ⟨e₁ u, e₂ v, (degree_congr e₁ u).trans hu, (degree_congr e₂ v).trans hv, ⟨?_⟩⟩
    exact {
      toFun := fun i => finSumFinEquiv (Sum.map e₁ e₂ (finSumFinEquiv.symm i))
      invFun := fun i => finSumFinEquiv (Sum.map e₁.symm e₂.symm (finSumFinEquiv.symm i))
      left_inv := fun i => by cases finSumFinEquiv.symm i <;> simp
      right_inv := fun i => by cases finSumFinEquiv.symm i <;> simp
      map_rel_iff' := by
        intro i j
        simp only [bridgeFin, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
        cases finSumFinEquiv.symm i with
        | inl x => cases finSumFinEquiv.symm j with
          | inl y => exact e₁.map_adj_iff
          | inr y => simp [e₁.injective.eq_iff, e₂.injective.eq_iff]
        | inr x => cases finSumFinEquiv.symm j with
          | inl y => simp [e₁.injective.eq_iff, e₂.injective.eq_iff]
          | inr y => exact e₂.map_adj_iff
    }

/-- Transport an isomorphism `e : G ≃g H` to `attachVFin G a b c ≃g attachVFin H (e a) (e b) (e c)`. -/
private def attachVFin_iso_congr {n₁ n₂ : ℕ} {G : SimpleGraph (Fin n₁)} {H : SimpleGraph (Fin n₂)}
    (e : G ≃g H) (a b c : Fin n₁) :
    attachVFin G a b c ≃g attachVFin H (e a) (e b) (e c) where
  toFun i := finSumFinEquiv (Sum.map e id (finSumFinEquiv.symm i))
  invFun i := finSumFinEquiv (Sum.map e.symm id (finSumFinEquiv.symm i))
  left_inv i := by cases finSumFinEquiv.symm i <;> simp
  right_inv i := by cases finSumFinEquiv.symm i <;> simp
  map_rel_iff' := by
    intro i j
    simp only [attachVFin, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    cases finSumFinEquiv.symm i with
    | inl x => cases finSumFinEquiv.symm j with
      | inl y => exact e.map_adj_iff
      | inr p => simp [e.injective.eq_iff]
    | inr p => cases finSumFinEquiv.symm j with
      | inl x => simp [e.injective.eq_iff]
      | inr q => rfl

private def f0C5L : Fin 5 ⊕ Fin 3 → Fin 8
  | Sum.inl 0 => 7
  | Sum.inl 1 => 6
  | Sum.inl 2 => 2
  | Sum.inl 3 => 0
  | Sum.inl 4 => 3
  | Sum.inr 0 => 5
  | Sum.inr 1 => 4
  | Sum.inr 2 => 1

private def g0C5L : Fin 8 → Fin 5 ⊕ Fin 3
  | 0 => Sum.inl 3
  | 1 => Sum.inr 2
  | 2 => Sum.inl 2
  | 3 => Sum.inl 4
  | 4 => Sum.inr 1
  | 5 => Sum.inr 0
  | 6 => Sum.inl 1
  | 7 => Sum.inl 0

private lemma f0C5L_adj_ll (u v : Fin 5) :
    graphL.Adj (f0C5L (Sum.inl u)) (f0C5L (Sum.inl v)) ↔ graphC5.Adj u v := by
  fin_cases u <;> fin_cases v <;> simp [f0C5L, graphL_adj_iff, graphC5_adj_iff]

private lemma f0C5L_adj_lr (u : Fin 5) (p : Fin 3) :
    graphL.Adj (f0C5L (Sum.inl u)) (f0C5L (Sum.inr p)) ↔
      (p = 1 ∧ u = 3) ∨ (p = 2 ∧ (u = 2 ∨ u = 4)) := by
  fin_cases u <;> fin_cases p <;> simp [f0C5L, graphL_adj_iff]

private lemma f0C5L_adj_rr (p q : Fin 3) :
    graphL.Adj (f0C5L (Sum.inr p)) (f0C5L (Sum.inr q)) ↔
      (p = 0 ∧ (q = 1 ∨ q = 2)) ∨ (q = 0 ∧ (p = 1 ∨ p = 2)) := by
  fin_cases p <;> fin_cases q <;> simp [f0C5L, graphL_adj_iff]

private def isoC5Attach0L : attachVFin graphC5 3 2 4 ≃g graphL where
  toFun i := f0C5L (finSumFinEquiv.symm i)
  invFun j := finSumFinEquiv (g0C5L j)
  left_inv i := by
    rw [← finSumFinEquiv.apply_symm_apply i]
    cases finSumFinEquiv.symm i with
    | inl w => fin_cases w <;> rfl
    | inr p => fin_cases p <;> rfl
  right_inv j := by
    simp only [Equiv.symm_apply_apply]; fin_cases j <;> rfl
  map_rel_iff' := fun {i j} => by
    conv_rhs => unfold attachVFin; dsimp only
    simp only [Equiv.coe_fn_mk]
    cases hi : finSumFinEquiv.symm i with
    | inl u => cases hj : finSumFinEquiv.symm j with
      | inl v => exact f0C5L_adj_ll u v
      | inr p => exact f0C5L_adj_lr u p
    | inr p => cases hj : finSumFinEquiv.symm j with
      | inl u =>
        have h := f0C5L_adj_lr u p
        constructor
        · intro hadj; exact h.mp hadj.symm
        · intro hr; exact (h.mpr hr).symm
      | inr q => exact f0C5L_adj_rr p q

private def rotC5 (x : Fin 5) : graphC5 ≃g graphC5 where
  toFun w := ⟨(w.val + 5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩
  invFun w := ⟨(w.val + x.val) % 5, Nat.mod_lt _ (by decide)⟩
  left_inv w := by apply Fin.ext; dsimp only; omega
  right_inv w := by apply Fin.ext; dsimp only; omega
  map_rel_iff' := by intro u v; simp only [graphC5_adj_iff, Equiv.coe_fn_mk]; omega

private def flipAttachVFin {n : ℕ} (G : SimpleGraph (Fin n)) (a b c : Fin n) :
    attachVFin G a b c ≃g attachVFin G a c b where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := fun {i j} => by
    simp only [attachVFin, Equiv.coe_fn_mk, id_eq]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> dsimp only <;> tauto

private def castAttachVFin {n : ℕ} {G : SimpleGraph (Fin n)} {a b c a' b' c' : Fin n}
    (ha : a = a') (hb : b = b') (hc : c = c') :
    attachVFin G a b c ≃g attachVFin G a' b' c' where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := fun {_ _} => by subst ha hb hc; rfl

private lemma c5_consec_step :
    ∀ x a b c : Fin 5,
      (a.val = (x.val + 2) % 5 ∨ a.val = (x.val + 3) % 5 ∨ a.val = (x.val + 4) % 5) →
      (b.val = (x.val + 2) % 5 ∨ b.val = (x.val + 3) % 5 ∨ b.val = (x.val + 4) % 5) →
      (c.val = (x.val + 2) % 5 ∨ c.val = (x.val + 3) % 5 ∨ c.val = (x.val + 4) % 5) →
      a ≠ b → a ≠ c → b ≠ c →
      ¬ ((b.val + 1) % 5 = c.val ∨ (c.val + 1) % 5 = b.val) →
      a.val = (x.val + 3) % 5 ∧
        ((b.val = (x.val + 2) % 5 ∧ c.val = (x.val + 4) % 5) ∨
         (b.val = (x.val + 4) % 5 ∧ c.val = (x.val + 2) % 5)) := by
  decide

private lemma c5_compl_step :
    ∀ x w : Fin 5,
      w.val ≠ (x.val + 2) % 5 → w.val ≠ (x.val + 3) % 5 → w.val ≠ (x.val + 4) % 5 →
      w.val = x.val ∨ w.val = (x.val + 1) % 5 := by
  decide

private lemma c5_rot_val (x : Fin 5) :
    rotC5 x ⟨(x.val + 3) % 5, by omega⟩ = 3 ∧
    rotC5 x ⟨(x.val + 2) % 5, by omega⟩ = 2 ∧
    rotC5 x ⟨(x.val + 4) % 5, by omega⟩ = 4 ∧
    rotC5 x x = 0 ∧
    rotC5 x ⟨(x.val + 1) % 5, by omega⟩ = 1 := by
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
    (simp only [rotC5, RelIso.coe_fn_mk, Equiv.coe_fn_mk]; omega)

private def attachVFin_eq_congr {n : ℕ} (G : SimpleGraph (Fin n))
    {a a' b b' c c' : Fin n} (ha : a = a') (hb : b = b') (hc : c = c') :
    attachVFin G a b c ≃g attachVFin G a' b' c' := by
  subst ha; subst hb; subst hc; exact RelIso.refl _

private lemma attachVFin_eq_congr_apply {n : ℕ} (G : SimpleGraph (Fin n))
    {a a' b b' c c' : Fin n} (ha : a = a') (hb : b = b') (hc : c = c') (z : Fin (n + 3)) :
    attachVFin_eq_congr G ha hb hc z = z := by
  subst ha; subst hb; subst hc; rfl

private def attachVFin_swap_bc {n : ℕ} (G : SimpleGraph (Fin n)) (a b c : Fin n) :
    attachVFin G a b c ≃g attachVFin G a c b where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := fun {i j} => by
    simp only [attachVFin, Equiv.coe_fn_mk, id_eq]
    cases finSumFinEquiv.symm i with
    | inl x =>
      cases finSumFinEquiv.symm j with
      | inl y => rfl
      | inr p => fin_cases p <;> simp [or_comm]
    | inr p =>
      cases finSumFinEquiv.symm j with
      | inl y => fin_cases p <;> simp [or_comm]
      | inr q => rfl

private lemma graphC5_attach_consecutive_iso_L (x : Fin 5) (a b c : Fin 5)
    (hS : ({a, b, c} : Finset (Fin 5)) =
      {⟨(x.val + 2) % 5, by omega⟩, ⟨(x.val + 3) % 5, by omega⟩, ⟨(x.val + 4) % 5, by omega⟩})
    (hnbc : ¬ graphC5.Adj b c) :
    ∃ e : attachVFin graphC5 a b c ≃g graphL,
      ∀ w : Fin 5, w ∉ ({a, b, c} : Finset (Fin 5)) →
        graphL.degree (e (finSumFinEquiv (Sum.inl w))) = 2 := by
  have hmem : ∀ z : Fin 5, z ∈ ({a, b, c} : Finset (Fin 5)) ↔
      z = ⟨(x.val + 2) % 5, by omega⟩ ∨ z = ⟨(x.val + 3) % 5, by omega⟩ ∨ z = ⟨(x.val + 4) % 5, by omega⟩ :=
    fun z => by rw [hS]; simp
  have ha_m := (hmem a).mp (by simp)
  have hb_m := (hmem b).mp (by simp)
  have hc_m := (hmem c).mp (by simp)
  have hcard : ({a, b, c} : Finset (Fin 5)).card = 3 := by
    rw [hS]
    have h12 : (⟨(x.val + 2) % 5, by omega⟩ : Fin 5) ≠ ⟨(x.val + 3) % 5, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp only; omega)
    have h13 : (⟨(x.val + 2) % 5, by omega⟩ : Fin 5) ≠ ⟨(x.val + 4) % 5, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp only; omega)
    have h23 : (⟨(x.val + 3) % 5, by omega⟩ : Fin 5) ≠ ⟨(x.val + 4) % 5, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp only; omega)
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hne_ab : a ≠ b := fun h => by
    subst h; have : ({a, c} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
    simp only [Finset.insert_idem] at hcard; omega
  have hne_ac : a ≠ c := fun h => by
    subst h
    have : ({a, b, a} : Finset (Fin 5)) = {a, b} := by ext z; simp [or_comm]
    rw [this] at hcard; have := Finset.card_le_two (a := a) (b := b); omega
  have hne_bc : b ≠ c := fun h => by
    subst h; have : ({a, b} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
    have he : ({a, b, b} : Finset (Fin 5)) = {a, b} := by ext z; simp
    rw [he] at hcard; omega
  have habc : a = ⟨(x.val + 3) % 5, by omega⟩ ∧
      ((b = ⟨(x.val + 2) % 5, by omega⟩ ∧ c = ⟨(x.val + 4) % 5, by omega⟩) ∨
       (b = ⟨(x.val + 4) % 5, by omega⟩ ∧ c = ⟨(x.val + 2) % 5, by omega⟩)) := by
    have hres := c5_consec_step x a b c
      (by simpa only [Fin.ext_iff] using ha_m)
      (by simpa only [Fin.ext_iff] using hb_m)
      (by simpa only [Fin.ext_iff] using hc_m)
      hne_ab hne_ac hne_bc hnbc
    refine ⟨Fin.ext hres.1, ?_⟩
    rcases hres.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
    · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
  obtain ⟨hrot3, hrot2, hrot4, hrot0, hrot1⟩ := c5_rot_val x
  have hrot_a : rotC5 x a = 3 := by rw [habc.1, hrot3]
  have hdeg_f0 : ∀ w : Fin 5, w ∉ ({a, b, c} : Finset (Fin 5)) →
      graphL.degree (f0C5L (Sum.inl (rotC5 x w))) = 2 := fun w hw => by
    rw [hmem] at hw; push Not at hw
    have hw_v := c5_compl_step x w
      (fun h => hw.1 (Fin.ext h)) (fun h => hw.2.1 (Fin.ext h)) (fun h => hw.2.2 (Fin.ext h))
    rcases hw_v with hw' | hw'
    · rw [Fin.ext hw', hrot0]; exact (graphL_degree_two_iff 7).1.mpr (by simp)
    · have hwe : w = ⟨(x.val + 1) % 5, by omega⟩ := Fin.ext hw'
      rw [hwe, hrot1]; exact (graphL_degree_two_iff 6).1.mpr (by simp)
  rcases habc.2 with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · have hrot_b : rotC5 x b = 2 := by rw [hb, hrot2]
    have hrot_c : rotC5 x c = 4 := by rw [hc, hrot4]
    let eMid := attachVFin_eq_congr graphC5 hrot_a hrot_b hrot_c
    refine ⟨(attachVFin_iso_congr (rotC5 x) a b c).trans (eMid.trans isoC5Attach0L), fun w hw => ?_⟩
    have hval : ((attachVFin_iso_congr (rotC5 x) a b c).trans (eMid.trans isoC5Attach0L))
        (finSumFinEquiv (Sum.inl w)) = f0C5L (Sum.inl (rotC5 x w)) := by
      have he1 : ∀ z, eMid z = z := attachVFin_eq_congr_apply graphC5 hrot_a hrot_b hrot_c
      simp only [RelIso.trans_apply, he1, attachVFin_iso_congr, isoC5Attach0L,
        RelIso.coe_fn_mk, Equiv.coe_fn_mk, Sum.map_inl, Equiv.symm_apply_apply]
    rw [hval]; exact hdeg_f0 w hw
  · have hrot_b : rotC5 x b = 4 := by rw [hb, hrot4]
    have hrot_c : rotC5 x c = 2 := by rw [hc, hrot2]
    let eMid := (attachVFin_eq_congr graphC5 hrot_a hrot_b hrot_c).trans (attachVFin_swap_bc graphC5 3 4 2)
    refine ⟨(attachVFin_iso_congr (rotC5 x) a b c).trans (eMid.trans isoC5Attach0L), fun w hw => ?_⟩
    have hval : ((attachVFin_iso_congr (rotC5 x) a b c).trans (eMid.trans isoC5Attach0L))
        (finSumFinEquiv (Sum.inl w)) = f0C5L (Sum.inl (rotC5 x w)) := by
      have he1 : ∀ z, eMid z = z := fun z => by
        dsimp only [eMid, attachVFin_swap_bc, RelIso.trans_apply, RelIso.coe_fn_mk, Equiv.coe_fn_mk, id_eq]
        exact attachVFin_eq_congr_apply graphC5 hrot_a hrot_b hrot_c z
      simp only [RelIso.trans_apply, he1, attachVFin_iso_congr, isoC5Attach0L,
        RelIso.coe_fn_mk, Equiv.coe_fn_mk, Sum.map_inl, Equiv.symm_apply_apply]
    rw [hval]; exact hdeg_f0 w hw

/-- Deleting 3 degree-2 vertices from a difficult graph either preserves `α`, or attaching
`(v, u₁, u₂)` to them produces a difficult graph preserving degree 2 on all other degree-2 vertices. -/
private lemma IsDiffFin.delete_three_deg2_or_attach {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDiffFin G) :
    ∀ (S : Finset (Fin n)), S.card = 3 → (∀ v ∈ S, G.degree v = 2) →
      (∃ I : Finset (Fin n), Disjoint I S ∧ IsIndep G I ∧ I.card = indepNum G) ∨
      ∀ (a b c : Fin n), ({a, b, c} : Finset (Fin n)) = S → ¬ G.Adj b c →
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (e : attachVFin G a b c ≃g H),
          IsDiffFin H ∧ ∀ w : Fin n, w ∉ S → G.degree w = 2 →
            H.degree (e (finSumFinEquiv (Sum.inl w))) = 2 := by
  induction h with
  | c5 =>
    intro S hS _
    have hcomp : (Sᶜ : Finset (Fin 5)).card = 2 := by
      rw [Finset.card_compl, Fintype.card_fin, hS]
    obtain ⟨p, q, hpq, hcomp_eq⟩ := Finset.card_eq_two.mp hcomp
    by_cases hadj : graphC5.Adj p q
    · right
      intro a b c habc hnbc
      have hconsec : ∃ x : Fin 5, S =
          {⟨(x.val + 2) % 5, by omega⟩, ⟨(x.val + 3) % 5, by omega⟩, ⟨(x.val + 4) % 5, by omega⟩} := by
        have hmem_S : ∀ z : Fin 5, z ∈ S ↔ z ≠ p ∧ z ≠ q := fun z => by
          have : z ∈ Sᶜ ↔ z = p ∨ z = q := by rw [hcomp_eq]; simp
          rw [Finset.mem_compl] at this; tauto
        have hpair_x : ∃ x : Fin 5, ∀ z : Fin 5, (z ≠ p ∧ z ≠ q) ↔
            z = ⟨(x.val + 2) % 5, by omega⟩ ∨ z = ⟨(x.val + 3) % 5, by omega⟩ ∨
            z = ⟨(x.val + 4) % 5, by omega⟩ := by
          by_cases h1 : (p.val + 1) % 5 = q.val
          · refine ⟨p, fun z => ?_⟩
            simp only [Fin.ext_iff]; omega
          · have h2 : (q.val + 1) % 5 = p.val := ((graphC5_adj_iff p q).mp hadj).resolve_left h1
            refine ⟨q, fun z => ?_⟩
            simp only [Fin.ext_iff]; omega
        obtain ⟨x, hx⟩ := hpair_x
        exact ⟨x, by ext z; rw [hmem_S, hx]; simp⟩
      obtain ⟨x, hx⟩ := hconsec
      obtain ⟨e, he⟩ := graphC5_attach_consecutive_iso_L x a b c (habc.trans hx) hnbc
      exact ⟨8, graphL, e, IsDiffFin.L, fun w hw _ => he w (by rwa [habc])⟩
    · left
      refine ⟨{p, q}, Finset.disjoint_left.mpr fun w hw hS' => ?_,
        fun u hu v hv => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact graphC5.loopless.irrefl _
          · exact hadj
          · exact fun h => hadj h.symm
          · exact graphC5.loopless.irrefl _,
        by rw [Finset.card_pair hpq, graphC5_indepNum]⟩
      have : w ∈ Sᶜ := hcomp_eq ▸ (by simpa using hw)
      exact (Finset.mem_compl.mp this) hS'
  | L =>
    intro S hS hd; left
    rw [graphL_indepNum]; exact graphL_delete_three_deg2 S (by omega) hd
  | @bridge n₁ n₂ G₁ G₂ u v hu hv h1 h2 ih1 ih2 =>
    intro S hS hdeg2
    have hprops1 := h1.delete_two_and_alpha
    have hprops2 := h2.delete_two_and_alpha
    have halpha : indepNum (bridgeFin G₁ G₂ u v) = indepNum G₁ + indepNum G₂ := by
      have heq := (IsDiffFin.bridge u v hu hv h1 h2).delete_two_and_alpha.1
      have h1e := hprops1.1; have h2e := hprops2.1; have hbe := bridgeFin_edge_card G₁ G₂ u v
      omega
    let inlE : Fin n₁ → Fin (n₁ + n₂) := fun x => finSumFinEquiv (Sum.inl x)
    let inrE : Fin n₂ → Fin (n₁ + n₂) := fun y => finSumFinEquiv (Sum.inr y)
    have hinl_inj : Function.Injective inlE := fun _ _ h => Sum.inl_injective (finSumFinEquiv.injective h)
    have hinr_inj : Function.Injective inrE := fun _ _ h => Sum.inr_injective (finSumFinEquiv.injective h)
    let S₁ : Finset (Fin n₁) := Finset.univ.filter fun x => inlE x ∈ S
    let S₂ : Finset (Fin n₂) := Finset.univ.filter fun y => inrE y ∈ S
    have huN : u ∉ S₁ := fun hm => by
      have := hdeg2 _ (Finset.mem_filter.mp hm).2; rw [bridgeFin_degree_inl, ite_eq_left rfl, hu] at this; omega
    have hvN : v ∉ S₂ := fun hm => by
      have := hdeg2 _ (Finset.mem_filter.mp hm).2; rw [bridgeFin_degree_inr, ite_eq_left rfl, hv] at this; omega
    have hS1d : ∀ x ∈ S₁, G₁.degree x = 2 := fun x hx => by
      have := hdeg2 _ (Finset.mem_filter.mp hx).2
      have hne : x ≠ u := fun h => huN (h ▸ hx)
      rw [bridgeFin_degree_inl, ite_eq_right hne, add_zero] at this; exact this
    have hS2d : ∀ y ∈ S₂, G₂.degree y = 2 := fun y hy => by
      have := hdeg2 _ (Finset.mem_filter.mp hy).2
      have hne : y ≠ v := fun h => hvN (h ▸ hy)
      rw [bridgeFin_degree_inr, ite_eq_right hne, add_zero] at this; exact this
    have hScard : S₁.card + S₂.card = 3 := by
      have h1c : (S₁.image inlE).card = S₁.card := Finset.card_image_of_injective _ hinl_inj
      have h2c : (S₂.image inrE).card = S₂.card := Finset.card_image_of_injective _ hinr_inj
      rw [← hS, ← h1c, ← h2c, ← Finset.card_union_of_disjoint]
      · congr 1; ext i; rw [← finSumFinEquiv.apply_symm_apply i]
        cases finSumFinEquiv.symm i with
        | inl x =>
          change inlE x ∈ S₁.image inlE ∪ S₂.image inrE ↔ inlE x ∈ S
          simp only [Finset.mem_union, Finset.mem_image, S₁, S₂, Finset.mem_filter,
            Finset.mem_univ, true_and, hinl_inj.eq_iff, exists_eq_right]
          constructor
          · rintro (h | ⟨y, _, hy⟩)
            · exact h
            · cases finSumFinEquiv.injective hy
          · intro h; exact Or.inl h
        | inr y =>
          change inrE y ∈ S₁.image inlE ∪ S₂.image inrE ↔ inrE y ∈ S
          simp only [Finset.mem_union, Finset.mem_image, S₁, S₂, Finset.mem_filter,
            Finset.mem_univ, true_and, hinr_inj.eq_iff, exists_eq_right]
          constructor
          · rintro (⟨x, _, hx⟩ | h)
            · cases finSumFinEquiv.injective hx
            · exact h
          · intro h; exact Or.inr h
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz1; obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hz2
        cases finSumFinEquiv.injective hy
    have hmk : ∀ (I₁ : Finset (Fin n₁)) (I₂ : Finset (Fin n₂)),
        Disjoint I₁ S₁ → Disjoint I₂ S₂ → IsIndep G₁ I₁ → IsIndep G₂ I₂ →
        (u ∉ I₁ ∨ v ∉ I₂) → I₁.card = indepNum G₁ → I₂.card = indepNum G₂ →
        ∃ I : Finset (Fin (n₁ + n₂)), Disjoint I S ∧ IsIndep (bridgeFin G₁ G₂ u v) I ∧
          I.card = indepNum (bridgeFin G₁ G₂ u v) := by
      intro I₁ I₂ hdi1 hdi2 hi1 hi2 huv hc1 hc2
      let J : Finset (Fin (n₁ + n₂)) := (I₁.image inlE) ∪ (I₂.image inrE)
      have hd : Disjoint (I₁.image inlE) (I₂.image inrE) := Finset.disjoint_left.mpr fun z h1 h2 => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h2
        cases finSumFinEquiv.injective hy
      refine ⟨J, Finset.disjoint_left.mpr fun z hz hS' => ?_, ?_, ?_⟩
      · rcases Finset.mem_union.mp hz with hz | hz
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.disjoint_left.mp hdi1 hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.disjoint_left.mp hdi2 hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)
      · intro a ha b hb hadj
        rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          exact hi1 x hx y hy (by simpa [bridgeFin, inlE] using hadj)
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨rfl, rfl⟩ : x = u ∧ y = v := by simpa [bridgeFin, inlE, inrE] using hadj
          rcases huv with h | h <;> [exact h hx; exact h hy]
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨rfl, rfl⟩ : x = v ∧ y = u := by simpa [bridgeFin, inlE, inrE] using hadj
          rcases huv with h | h <;> [exact h hy; exact h hx]
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          exact hi2 x hx y hy (by simpa [bridgeFin, inrE] using hadj)
      · rw [Finset.card_union_of_disjoint hd,
          Finset.card_image_of_injective _ hinl_inj,
          Finset.card_image_of_injective _ hinr_inj,
          hc1, hc2, halpha]
    by_cases hc1_3 : S₁.card = 3
    · have hS2e : S₂ = ∅ := Finset.card_eq_zero.mp (by omega)
      rcases ih1 S₁ hc1_3 hS1d with ⟨I₁, hdi1, hi1, hc1⟩ | hrep1
      · left
        obtain ⟨I₂, hdi2, hi2, hc2⟩ := hprops2.2 {v} (by simp) (by simpa using hv)
        exact hmk I₁ I₂ hdi1 (by simp [hS2e]) hi1 hi2
          (Or.inr (fun h => Finset.disjoint_left.mp hdi2 h (Finset.mem_singleton_self v))) hc1 hc2
      · right
        intro a b c habc hnbc
        have haS : a ∈ S := habc ▸ by simp
        have hbS : b ∈ S := habc ▸ by simp
        have hcS : c ∈ S := habc ▸ by simp
        have hget1 : ∀ z ∈ S, ∃ x ∈ S₁, z = finSumFinEquiv (Sum.inl x) := fun z hz => by
          have hz' : finSumFinEquiv (finSumFinEquiv.symm z) ∈ S := by rwa [Equiv.apply_symm_apply]
          cases hs : finSumFinEquiv.symm z with
          | inl x =>
            rw [hs] at hz'
            exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩, by rw [← hs, Equiv.apply_symm_apply]⟩
          | inr y =>
            rw [hs] at hz'
            have : y ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩
            simp [hS2e] at this
        obtain ⟨a1, ha1, rfl⟩ := hget1 a haS
        obtain ⟨b1, hb1, rfl⟩ := hget1 b hbS
        obtain ⟨c1, hc1, rfl⟩ := hget1 c hcS
        have hS1eq : ({a1, b1, c1} : Finset (Fin n₁)) = S₁ := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← habc]; simp only [Finset.mem_insert, Finset.mem_singleton, inlE, finSumFinEquiv.injective.eq_iff, Sum.inl.injEq]
        have hnbc1 : ¬ G₁.Adj b1 c1 := fun h => hnbc (by simpa [bridgeFin] using h)
        obtain ⟨m₁, H₁, e₁, hH₁, he₁_deg⟩ := hrep1 a1 b1 c1 hS1eq hnbc1
        have hu_deg : H₁.degree (e₁ (finSumFinEquiv (Sum.inl u))) = 2 := he₁_deg u huN hu
        let u' : Fin m₁ := e₁ (finSumFinEquiv (Sum.inl u))
        let eTot : attachVFin (bridgeFin G₁ G₂ u v) (finSumFinEquiv (Sum.inl a1))
            (finSumFinEquiv (Sum.inl b1)) (finSumFinEquiv (Sum.inl c1)) ≃g
            bridgeFin H₁ G₂ u' v :=
          { toFun := fun i => finSumFinEquiv (match finSumFinEquiv.symm i with
              | Sum.inl w => match finSumFinEquiv.symm w with
                | Sum.inl x => Sum.inl (e₁ (finSumFinEquiv (Sum.inl x)))
                | Sum.inr y => Sum.inr y
              | Sum.inr p => Sum.inl (e₁ (finSumFinEquiv (Sum.inr p))))
            invFun := fun j => finSumFinEquiv (match finSumFinEquiv.symm j with
              | Sum.inl k => match finSumFinEquiv.symm (e₁.symm k) with
                | Sum.inl x => Sum.inl (finSumFinEquiv (Sum.inl x))
                | Sum.inr p => Sum.inr p
              | Sum.inr y => Sum.inl (finSumFinEquiv (Sum.inr y)))
            left_inv := fun i => by
              rw [← finSumFinEquiv.apply_symm_apply i]
              cases finSumFinEquiv.symm i with
              | inl w =>
                rw [← finSumFinEquiv.apply_symm_apply w]
                cases finSumFinEquiv.symm w <;> simp
              | inr p => simp
            right_inv := fun j => by
              rw [← finSumFinEquiv.apply_symm_apply j]
              cases finSumFinEquiv.symm j with
              | inl k =>
                simp only [Equiv.symm_apply_apply]
                cases h : finSumFinEquiv.symm (e₁.symm k) <;> simp [← h]
              | inr y => simp
            map_rel_iff' := fun {i j} => by
              have h_ll : ∀ x₁ x₂ : Fin n₁,
                  H₁.Adj (e₁ (finSumFinEquiv (Sum.inl x₁))) (e₁ (finSumFinEquiv (Sum.inl x₂))) ↔ G₁.Adj x₁ x₂ :=
                fun x₁ x₂ => by simpa only [attachVFin, Equiv.symm_apply_apply] using
                  (e₁.map_adj_iff (v := finSumFinEquiv (Sum.inl x₁)) (w := finSumFinEquiv (Sum.inl x₂)))
              have h_lr : ∀ (x₁ : Fin n₁) (p₂ : Fin 3),
                  H₁.Adj (e₁ (finSumFinEquiv (Sum.inl x₁))) (e₁ (finSumFinEquiv (Sum.inr p₂))) ↔
                    (p₂ = 1 ∧ x₁ = a1) ∨ (p₂ = 2 ∧ (x₁ = b1 ∨ x₁ = c1)) :=
                fun x₁ p₂ => by simpa only [attachVFin, Equiv.symm_apply_apply] using
                  (e₁.map_adj_iff (v := finSumFinEquiv (Sum.inl x₁)) (w := finSumFinEquiv (Sum.inr p₂)))
              have h_rl : ∀ (p₁ : Fin 3) (x₂ : Fin n₁),
                  H₁.Adj (e₁ (finSumFinEquiv (Sum.inr p₁))) (e₁ (finSumFinEquiv (Sum.inl x₂))) ↔
                    (p₁ = 1 ∧ x₂ = a1) ∨ (p₁ = 2 ∧ (x₂ = b1 ∨ x₂ = c1)) :=
                fun p₁ x₂ => by simpa only [attachVFin, Equiv.symm_apply_apply] using
                  (e₁.map_adj_iff (v := finSumFinEquiv (Sum.inr p₁)) (w := finSumFinEquiv (Sum.inl x₂)))
              have h_rr : ∀ (p₁ p₂ : Fin 3),
                  H₁.Adj (e₁ (finSumFinEquiv (Sum.inr p₁))) (e₁ (finSumFinEquiv (Sum.inr p₂))) ↔
                    (p₁ = 0 ∧ (p₂ = 1 ∨ p₂ = 2)) ∨ (p₂ = 0 ∧ (p₁ = 1 ∨ p₁ = 2)) :=
                fun p₁ p₂ => by simpa only [attachVFin, Equiv.symm_apply_apply] using
                  (e₁.map_adj_iff (v := finSumFinEquiv (Sum.inr p₁)) (w := finSumFinEquiv (Sum.inr p₂)))
              have h_ne_u : ∀ p : Fin 3, e₁ (finSumFinEquiv (Sum.inr p)) ≠ u' :=
                fun p h => by cases finSumFinEquiv.injective (e₁.injective h)
              conv_lhs => unfold bridgeFin; dsimp only
              conv_rhs => unfold attachVFin; dsimp only
              simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply]
              cases hi : finSumFinEquiv.symm i with
              | inl w1 => cases hj : finSumFinEquiv.symm j with
                | inl w2 =>
                  conv_rhs => unfold bridgeFin; dsimp only
                  dsimp only
                  cases hw1 : finSumFinEquiv.symm w1 with
                  | inl x1 => cases hw2 : finSumFinEquiv.symm w2 with
                    | inl x2 =>
                      dsimp only; exact h_ll x1 x2
                    | inr y2 =>
                      dsimp only
                      exact ⟨fun ⟨hx, hy⟩ => ⟨Sum.inl_injective (finSumFinEquiv.injective (e₁.injective hx)), hy⟩,
                        fun ⟨hx, hy⟩ => ⟨congrArg (fun z => e₁ (finSumFinEquiv (Sum.inl z))) hx, hy⟩⟩
                  | inr y1 => cases hw2 : finSumFinEquiv.symm w2 with
                    | inl x2 =>
                      dsimp only
                      exact ⟨fun ⟨hy, hx⟩ => ⟨hy, Sum.inl_injective (finSumFinEquiv.injective (e₁.injective hx))⟩,
                        fun ⟨hy, hx⟩ => ⟨hy, congrArg (fun z => e₁ (finSumFinEquiv (Sum.inl z))) hx⟩⟩
                    | inr y2 => exact Iff.rfl
                | inr p2 =>
                  dsimp only
                  cases hw1 : finSumFinEquiv.symm w1 with
                  | inl x1 =>
                    dsimp only
                    have hw1' : w1 = finSumFinEquiv (Sum.inl x1) := by rw [← hw1, Equiv.apply_symm_apply]
                    rw [hw1']; simpa only [finSumFinEquiv.injective.eq_iff, Sum.inl.injEq] using h_lr x1 p2
                  | inr y1 =>
                    dsimp only
                    have hw1' : w1 = finSumFinEquiv (Sum.inr y1) := by rw [← hw1, Equiv.apply_symm_apply]
                    rw [hw1']
                    exact ⟨fun h => absurd h.2 (h_ne_u p2), fun h => by
                      rcases h with ⟨_, he⟩ | ⟨_, he | he⟩ <;> cases finSumFinEquiv.injective he⟩
              | inr p1 => cases hj : finSumFinEquiv.symm j with
                | inl w2 =>
                  dsimp only
                  cases hw2 : finSumFinEquiv.symm w2 with
                  | inl x2 =>
                    dsimp only
                    have hw2' : w2 = finSumFinEquiv (Sum.inl x2) := by rw [← hw2, Equiv.apply_symm_apply]
                    rw [hw2']; simpa only [finSumFinEquiv.injective.eq_iff, Sum.inl.injEq] using h_rl p1 x2
                  | inr y2 =>
                    dsimp only
                    have hw2' : w2 = finSumFinEquiv (Sum.inr y2) := by rw [← hw2, Equiv.apply_symm_apply]
                    rw [hw2']
                    exact ⟨fun h => absurd h.1 (h_ne_u p1), fun h => by
                      rcases h with ⟨_, he⟩ | ⟨_, he | he⟩ <;> cases finSumFinEquiv.injective he⟩
                | inr p2 => dsimp only; exact h_rr p1 p2 }
        refine ⟨m₁ + n₂, bridgeFin H₁ G₂ u' v, eTot,
          IsDiffFin.bridge _ _ hu_deg hv hH₁ h2, fun w hwN hwdeg => ?_⟩
        cases hw : finSumFinEquiv.symm w with
        | inl x =>
          have hw_eq : w = finSumFinEquiv (Sum.inl x) := by rw [← hw, Equiv.apply_symm_apply]
          have hxN : x ∉ S₁ := fun hm => hwN (by rw [hw_eq]; exact (Finset.mem_filter.mp hm).2)
          have hxu : x ≠ u := fun h => by
            rw [hw_eq, h, bridgeFin_degree_inl, ite_eq_left rfl, hu] at hwdeg; omega
          have hxd : G₁.degree x = 2 := by
            rw [hw_eq, bridgeFin_degree_inl, ite_eq_right hxu, add_zero] at hwdeg; exact hwdeg
          have hne_eu : e₁ (finSumFinEquiv (Sum.inl x)) ≠ u' :=
            fun h => hxu (Sum.inl_injective (finSumFinEquiv.injective (e₁.injective h)))
          have he_w : eTot (finSumFinEquiv (Sum.inl w)) = finSumFinEquiv (Sum.inl (e₁ (finSumFinEquiv (Sum.inl x)))) := by
            simp only [eTot, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hw]
          rw [he_w, bridgeFin_degree_inl, ite_eq_right hne_eu, add_zero]
          exact he₁_deg x hxN hxd
        | inr y =>
          have hw_eq : w = finSumFinEquiv (Sum.inr y) := by rw [← hw, Equiv.apply_symm_apply]
          have hyv : y ≠ v := fun h => by
            rw [hw_eq, h, bridgeFin_degree_inr, ite_eq_left rfl, hv] at hwdeg; omega
          have hyd : G₂.degree y = 2 := by
            rw [hw_eq, bridgeFin_degree_inr, ite_eq_right hyv, add_zero] at hwdeg; exact hwdeg
          have he_w : eTot (finSumFinEquiv (Sum.inl w)) = finSumFinEquiv (Sum.inr y) := by
            simp only [eTot, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hw]
          rw [he_w, bridgeFin_degree_inr, ite_eq_right hyv, add_zero]; exact hyd
    · by_cases hc2_3 : S₂.card = 3
      · have hS1e : S₁ = ∅ := Finset.card_eq_zero.mp (by omega)
        rcases ih2 S₂ hc2_3 hS2d with ⟨I₂, hdi2, hi2, hc2⟩ | hrep2
        · left
          obtain ⟨I₁, hdi1, hi1, hc1⟩ := hprops1.2 {u} (by simp) (by simpa using hu)
          exact hmk I₁ I₂ (by simp [hS1e]) hdi2 hi1 hi2
            (Or.inl (fun h => Finset.disjoint_left.mp hdi1 h (Finset.mem_singleton_self u))) hc1 hc2
        · right
          intro a b c habc hnbc
          have haS : a ∈ S := habc ▸ by simp
          have hbS : b ∈ S := habc ▸ by simp
          have hcS : c ∈ S := habc ▸ by simp
          have hget2 : ∀ z ∈ S, ∃ y ∈ S₂, z = finSumFinEquiv (Sum.inr y) := fun z hz => by
            have hz' : finSumFinEquiv (finSumFinEquiv.symm z) ∈ S := by rwa [Equiv.apply_symm_apply]
            cases hs : finSumFinEquiv.symm z with
            | inl x =>
              rw [hs] at hz'
              have : x ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩
              simp [hS1e] at this
            | inr y =>
              rw [hs] at hz'
              exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩, by rw [← hs, Equiv.apply_symm_apply]⟩
          obtain ⟨a2, ha2, rfl⟩ := hget2 a haS
          obtain ⟨b2, hb2, rfl⟩ := hget2 b hbS
          obtain ⟨c2, hc2, rfl⟩ := hget2 c hcS
          have hS2eq : ({a2, b2, c2} : Finset (Fin n₂)) = S₂ := by
            ext y; simp only [Finset.mem_insert, Finset.mem_singleton, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← habc]; simp only [Finset.mem_insert, Finset.mem_singleton, inrE, finSumFinEquiv.injective.eq_iff, Sum.inr.injEq]
          have hnbc2 : ¬ G₂.Adj b2 c2 := fun h => hnbc (by simpa [bridgeFin] using h)
          obtain ⟨m₂, H₂, e₂, hH₂, he₂_deg⟩ := hrep2 a2 b2 c2 hS2eq hnbc2
          have hv_deg : H₂.degree (e₂ (finSumFinEquiv (Sum.inl v))) = 2 := he₂_deg v hvN hv
          let v' : Fin m₂ := e₂ (finSumFinEquiv (Sum.inl v))
          let eTot : attachVFin (bridgeFin G₁ G₂ u v) (finSumFinEquiv (Sum.inr a2))
              (finSumFinEquiv (Sum.inr b2)) (finSumFinEquiv (Sum.inr c2)) ≃g
              bridgeFin G₁ H₂ u v' :=
            { toFun := fun i => finSumFinEquiv (match finSumFinEquiv.symm i with
                | Sum.inl w => match finSumFinEquiv.symm w with
                  | Sum.inl x => Sum.inl x
                  | Sum.inr y => Sum.inr (e₂ (finSumFinEquiv (Sum.inl y)))
                | Sum.inr p => Sum.inr (e₂ (finSumFinEquiv (Sum.inr p))))
              invFun := fun j => finSumFinEquiv (match finSumFinEquiv.symm j with
                | Sum.inl x => Sum.inl (finSumFinEquiv (Sum.inl x))
                | Sum.inr k => match finSumFinEquiv.symm (e₂.symm k) with
                  | Sum.inl y => Sum.inl (finSumFinEquiv (Sum.inr y))
                  | Sum.inr p => Sum.inr p)
              left_inv := fun i => by
                rw [← finSumFinEquiv.apply_symm_apply i]
                cases finSumFinEquiv.symm i with
                | inl w =>
                  rw [← finSumFinEquiv.apply_symm_apply w]
                  cases finSumFinEquiv.symm w <;> simp
                | inr p => simp
              right_inv := fun j => by
                rw [← finSumFinEquiv.apply_symm_apply j]
                cases finSumFinEquiv.symm j with
                | inl x => simp
                | inr k =>
                  simp only [Equiv.symm_apply_apply]
                  cases h : finSumFinEquiv.symm (e₂.symm k) <;> simp [← h]
              map_rel_iff' := fun {i j} => by
                have h_ll : ∀ y₁ y₂ : Fin n₂,
                    H₂.Adj (e₂ (finSumFinEquiv (Sum.inl y₁))) (e₂ (finSumFinEquiv (Sum.inl y₂))) ↔ G₂.Adj y₁ y₂ :=
                  fun y₁ y₂ => by simpa only [attachVFin, Equiv.symm_apply_apply] using
                    (e₂.map_adj_iff (v := finSumFinEquiv (Sum.inl y₁)) (w := finSumFinEquiv (Sum.inl y₂)))
                have h_lr : ∀ (y₁ : Fin n₂) (p₂ : Fin 3),
                    H₂.Adj (e₂ (finSumFinEquiv (Sum.inl y₁))) (e₂ (finSumFinEquiv (Sum.inr p₂))) ↔
                      (p₂ = 1 ∧ y₁ = a2) ∨ (p₂ = 2 ∧ (y₁ = b2 ∨ y₁ = c2)) :=
                  fun y₁ p₂ => by simpa only [attachVFin, Equiv.symm_apply_apply] using
                    (e₂.map_adj_iff (v := finSumFinEquiv (Sum.inl y₁)) (w := finSumFinEquiv (Sum.inr p₂)))
                have h_rl : ∀ (p₁ : Fin 3) (y₂ : Fin n₂),
                    H₂.Adj (e₂ (finSumFinEquiv (Sum.inr p₁))) (e₂ (finSumFinEquiv (Sum.inl y₂))) ↔
                      (p₁ = 1 ∧ y₂ = a2) ∨ (p₁ = 2 ∧ (y₂ = b2 ∨ y₂ = c2)) :=
                  fun p₁ y₂ => by simpa only [attachVFin, Equiv.symm_apply_apply] using
                    (e₂.map_adj_iff (v := finSumFinEquiv (Sum.inr p₁)) (w := finSumFinEquiv (Sum.inl y₂)))
                have h_rr : ∀ (p₁ p₂ : Fin 3),
                    H₂.Adj (e₂ (finSumFinEquiv (Sum.inr p₁))) (e₂ (finSumFinEquiv (Sum.inr p₂))) ↔
                      (p₁ = 0 ∧ (p₂ = 1 ∨ p₂ = 2)) ∨ (p₂ = 0 ∧ (p₁ = 1 ∨ p₁ = 2)) :=
                  fun p₁ p₂ => by simpa only [attachVFin, Equiv.symm_apply_apply] using
                    (e₂.map_adj_iff (v := finSumFinEquiv (Sum.inr p₁)) (w := finSumFinEquiv (Sum.inr p₂)))
                have h_ne_v : ∀ p : Fin 3, e₂ (finSumFinEquiv (Sum.inr p)) ≠ v' :=
                  fun p h => by cases finSumFinEquiv.injective (e₂.injective h)
                conv_lhs => unfold bridgeFin; dsimp only
                conv_rhs => unfold attachVFin; dsimp only
                simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply]
                cases hi : finSumFinEquiv.symm i with
                | inl w1 => cases hj : finSumFinEquiv.symm j with
                  | inl w2 =>
                    conv_rhs => unfold bridgeFin; dsimp only
                    dsimp only
                    cases hw1 : finSumFinEquiv.symm w1 with
                    | inl x1 => cases hw2 : finSumFinEquiv.symm w2 with
                      | inl x2 => exact Iff.rfl
                      | inr y2 =>
                        dsimp only
                        exact ⟨fun ⟨hx, hy⟩ => ⟨hx, Sum.inl_injective (finSumFinEquiv.injective (e₂.injective hy))⟩,
                          fun ⟨hx, hy⟩ => ⟨hx, congrArg (fun z => e₂ (finSumFinEquiv (Sum.inl z))) hy⟩⟩
                    | inr y1 => cases hw2 : finSumFinEquiv.symm w2 with
                      | inl x2 =>
                        dsimp only
                        exact ⟨fun ⟨hy, hx⟩ => ⟨Sum.inl_injective (finSumFinEquiv.injective (e₂.injective hy)), hx⟩,
                          fun ⟨hy, hx⟩ => ⟨congrArg (fun z => e₂ (finSumFinEquiv (Sum.inl z))) hy, hx⟩⟩
                      | inr y2 => dsimp only; exact h_ll y1 y2
                  | inr p2 =>
                    dsimp only
                    cases hw1 : finSumFinEquiv.symm w1 with
                    | inl x1 =>
                      dsimp only
                      have hw1' : w1 = finSumFinEquiv (Sum.inl x1) := by rw [← hw1, Equiv.apply_symm_apply]
                      rw [hw1']
                      exact ⟨fun h => absurd h.2 (h_ne_v p2), fun h => by
                        rcases h with ⟨_, he⟩ | ⟨_, he | he⟩ <;> cases finSumFinEquiv.injective he⟩
                    | inr y1 =>
                      dsimp only
                      have hw1' : w1 = finSumFinEquiv (Sum.inr y1) := by rw [← hw1, Equiv.apply_symm_apply]
                      rw [hw1']; simpa only [finSumFinEquiv.injective.eq_iff, Sum.inr.injEq] using h_lr y1 p2
                | inr p1 => cases hj : finSumFinEquiv.symm j with
                  | inl w2 =>
                    dsimp only
                    cases hw2 : finSumFinEquiv.symm w2 with
                    | inl x2 =>
                      dsimp only
                      have hw2' : w2 = finSumFinEquiv (Sum.inl x2) := by rw [← hw2, Equiv.apply_symm_apply]
                      rw [hw2']
                      exact ⟨fun h => absurd h.1 (h_ne_v p1), fun h => by
                        rcases h with ⟨_, he⟩ | ⟨_, he | he⟩ <;> cases finSumFinEquiv.injective he⟩
                    | inr y2 =>
                      dsimp only
                      have hw2' : w2 = finSumFinEquiv (Sum.inr y2) := by rw [← hw2, Equiv.apply_symm_apply]
                      rw [hw2']; simpa only [finSumFinEquiv.injective.eq_iff, Sum.inr.injEq] using h_rl p1 y2
                  | inr p2 => dsimp only; exact h_rr p1 p2 }
          refine ⟨n₁ + m₂, bridgeFin G₁ H₂ u v', eTot,
            IsDiffFin.bridge _ _ hu hv_deg h1 hH₂, fun w hwN hwdeg => ?_⟩
          cases hw : finSumFinEquiv.symm w with
          | inl x =>
            have hw_eq : w = finSumFinEquiv (Sum.inl x) := by rw [← hw, Equiv.apply_symm_apply]
            have hxu : x ≠ u := fun h => by
              rw [hw_eq, h, bridgeFin_degree_inl, ite_eq_left rfl, hu] at hwdeg; omega
            have hxd : G₁.degree x = 2 := by
              rw [hw_eq, bridgeFin_degree_inl, ite_eq_right hxu, add_zero] at hwdeg; exact hwdeg
            have he_w : eTot (finSumFinEquiv (Sum.inl w)) = finSumFinEquiv (Sum.inl x) := by
              simp only [eTot, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hw]
            rw [he_w, bridgeFin_degree_inl, ite_eq_right hxu, add_zero]; exact hxd
          | inr y =>
            have hw_eq : w = finSumFinEquiv (Sum.inr y) := by rw [← hw, Equiv.apply_symm_apply]
            have hyN : y ∉ S₂ := fun hm => hwN (by rw [hw_eq]; exact (Finset.mem_filter.mp hm).2)
            have hyv : y ≠ v := fun h => by
              rw [hw_eq, h, bridgeFin_degree_inr, ite_eq_left rfl, hv] at hwdeg; omega
            have hyd : G₂.degree y = 2 := by
              rw [hw_eq, bridgeFin_degree_inr, ite_eq_right hyv, add_zero] at hwdeg; exact hwdeg
            have hne_ev : e₂ (finSumFinEquiv (Sum.inl y)) ≠ v' :=
              fun h => hyv (Sum.inl_injective (finSumFinEquiv.injective (e₂.injective h)))
            have he_w : eTot (finSumFinEquiv (Sum.inl w)) = finSumFinEquiv (Sum.inr (e₂ (finSumFinEquiv (Sum.inl y)))) := by
              simp only [eTot, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hw]
            rw [he_w, bridgeFin_degree_inr, ite_eq_right hne_ev, add_zero]
            exact he₂_deg y hyN hyd
      · left
        -- `S₁.card + S₂.card = 3` with both `≤ 2`, so one side has size `1` and the other `≤ 2`.
        by_cases h1_1 : S₁.card ≤ 1
        · obtain ⟨I₁, hdI1, hi1, hc1⟩ := hprops1.2 (insert u S₁) ((Finset.card_insert_le _ _).trans (by omega))
            (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx <;> [exact hu; exact hS1d x hx])
          obtain ⟨I₂, hdI2, hi2, hc2⟩ := hprops2.2 S₂ (by omega) hS2d
          exact hmk I₁ I₂ (hdI1.mono_right (Finset.subset_insert _ _)) hdI2 hi1 hi2
            (Or.inl (fun h => Finset.disjoint_left.mp hdI1 h (Finset.mem_insert_self u S₁))) hc1 hc2
        · obtain ⟨I₁, hdI1, hi1, hc1⟩ := hprops1.2 S₁ (by omega) hS1d
          obtain ⟨I₂, hdI2, hi2, hc2⟩ := hprops2.2 (insert v S₂) ((Finset.card_insert_le _ _).trans (by omega))
            (fun y hy => by rcases Finset.mem_insert.mp hy with rfl | hy <;> [exact hv; exact hS2d y hy])
          exact hmk I₁ I₂ hdI1 (hdI2.mono_right (Finset.subset_insert _ _)) hi1 hi2
            (Or.inr (fun h => Finset.disjoint_left.mp hdI2 h (Finset.mem_insert_self v S₂))) hc1 hc2

/-- Number of difficult connected components of `G : SimpleGraph (Fin n)`. -/
private noncomputable def numDiffComps {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter fun K : G.ConnectedComponent => IsDifficult (induceFin G (compVerts G K))).card

private lemma IsDifficult.basic_props {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDifficult G) :
    0 < n ∧ G.Connected ∧ G.CliqueFree 3 ∧ (∀ v : Fin n, 2 ≤ G.degree v ∧ G.degree v ≤ 3) ∧
    4 * n = 7 * indepNum G + G.edgeFinset.card + 1 ∧ 4 + 2 * G.edgeFinset.card ≤ 3 * n := by
  obtain ⟨m, H, hH, ⟨e⟩⟩ := h
  obtain ⟨hpos, hconn, htf, hdeg, hdef⟩ := hH.basic_props
  have halpha := hH.delete_two_and_alpha.1
  have hmn : n = m := by simpa using Fintype.card_congr e.toEquiv
  have : Nonempty (Fin n) := ⟨⟨0, hmn ▸ hpos⟩⟩
  refine ⟨hmn ▸ hpos, ?_, cliqueFree_three_congr e.symm htf,
    fun v => by have := hdeg (e v); rwa [degree_congr e v] at this,
    by rw [indepNum_congr e, edgeFinset_card_congr e, hmn]; exact halpha,
    by rw [edgeFinset_card_congr e, hmn]; exact hdef⟩
  refine ⟨fun i j => ?_⟩
  obtain ⟨w⟩ := hconn.preconnected (e i) (e j)
  exact ⟨w.map e.symm.toHom |>.copy (e.symm_apply_apply i) (e.symm_apply_apply j)⟩

private lemma IsDifficult.delete_two_deg2 {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDifficult G)
    (S : Finset (Fin n)) (hS : S.card ≤ 2) (hdeg2 : ∀ v ∈ S, G.degree v = 2) :
    ∃ I : Finset (Fin n), Disjoint I S ∧ IsIndep G I ∧ I.card = indepNum G := by
  obtain ⟨m, H, hH, ⟨e⟩⟩ := h
  have hS' : (S.image e).card ≤ 2 := (Finset.card_image_le).trans hS
  have hd' : ∀ w ∈ S.image e, H.degree w = 2 := fun w hw => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    rw [degree_congr e v]; exact hdeg2 v hv
  obtain ⟨I, hdisj, hind, hcard⟩ := hH.delete_two_and_alpha.2 (S.image e) hS' hd'
  refine ⟨I.image e.symm, Finset.disjoint_left.mpr fun v hv hSv => ?_,
    fun u hu v hv hadj => ?_,
    (Finset.card_image_of_injective _ e.symm.injective).trans (hcard.trans (indepNum_congr e).symm)⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.disjoint_left.mp hdisj hw (Finset.mem_image.mpr ⟨e.symm w, hSv, e.apply_symm_apply w⟩)
  · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    exact hind u' hu' v' hv' (e.symm.map_adj_iff.mp hadj)

private lemma IsDifficult.delete_three_deg2_or_attach {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDifficult G)
    (S : Finset (Fin n)) (hS : S.card = 3) (hdeg2 : ∀ v ∈ S, G.degree v = 2) :
    (∃ I : Finset (Fin n), Disjoint I S ∧ IsIndep G I ∧ I.card = indepNum G) ∨
    ∀ (a b c : Fin n), ({a, b, c} : Finset (Fin n)) = S → ¬ G.Adj b c →
      IsDifficult (attachVFin G a b c) := by
  obtain ⟨m, H, hH, ⟨e⟩⟩ := h
  have hS' : (S.image e).card = 3 := (Finset.card_image_of_injective S e.injective).trans hS
  have hd' : ∀ w ∈ S.image e, H.degree w = 2 := fun w hw => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    rw [degree_congr e v]; exact hdeg2 v hv
  rcases hH.delete_three_deg2_or_attach (S.image e) hS' hd' with ⟨I, hdisj, hind, hcard⟩ | hrep
  · left
    refine ⟨I.image e.symm, Finset.disjoint_left.mpr fun v hv hSv => ?_,
      fun u hu v hv hadj => ?_,
      (Finset.card_image_of_injective _ e.symm.injective).trans (hcard.trans (indepNum_congr e).symm)⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.disjoint_left.mp hdisj hw (Finset.mem_image.mpr ⟨e.symm w, hSv, e.apply_symm_apply w⟩)
    · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
      exact hind u' hu' v' hv' (e.symm.map_adj_iff.mp hadj)
  · right
    intro a b c habc hnbc
    have hSeq : ({e a, e b, e c} : Finset (Fin m)) = S.image e := by
      rw [← habc]; simp [Finset.image_insert]
    have hnbc' : ¬ H.Adj (e b) (e c) := fun h => hnbc (e.map_adj_iff.mp h)
    obtain ⟨m', H', e', hH', _⟩ := hrep (e a) (e b) (e c) hSeq hnbc'
    exact ⟨m', H', hH', ⟨(attachVFin_iso_congr e a b c).trans e'⟩⟩

private lemma IsDifficult.connected_numDiffComps {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDifficult G) :
    numDiffComps G = 1 := by
  have hconn := h.basic_props.2.1
  have hcard1 : Fintype.card G.ConnectedComponent = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨G.connectedComponentMk ⟨0, h.basic_props.1⟩, fun K => ?_⟩
    obtain ⟨v, rfl⟩ := K.exists_rep
    exact SimpleGraph.ConnectedComponent.sound (hconn.preconnected v _)
  have huniv : ∀ K : G.ConnectedComponent, compVerts G K = Finset.univ := fun K => by
    ext v; simp only [mem_compVerts, Finset.mem_univ, iff_true]
    exact Fintype.card_le_one_iff.mp hcard1.le _ _
  have hdiff : ∀ K : G.ConnectedComponent, IsDifficult (induceFin G (compVerts G K)) := fun K => by
    obtain ⟨m, H, hH, ⟨e⟩⟩ := h
    have hcv : compVerts G K = Finset.univ := huniv K
    let e' : induceFin G (compVerts G K) ≃g G := {
      toFun := fun i => ((compVerts G K).equivFin.symm i).1
      invFun := fun v => (compVerts G K).equivFin ⟨v, by rw [hcv]; exact Finset.mem_univ v⟩
      left_inv := fun i => by simp
      right_inv := fun v => by simp
      map_rel_iff' := fun {_ _} => Iff.rfl
    }
    exact ⟨m, H, hH, ⟨e'.trans e⟩⟩
  simp only [numDiffComps]
  rw [Finset.filter_true_of_mem (fun K _ => hdiff K), Finset.card_univ, hcard1]

/-- Global deficit bound on any subcubic graph: `4 * numDiffComps G + 2 * |E(G)| ≤ 3 * n`. -/
private lemma subcubic_deficit_bound {n : ℕ} (G : SimpleGraph (Fin n)) (hdeg : ∀ v : Fin n, G.degree v ≤ 3) :
    4 * numDiffComps G + 2 * G.edgeFinset.card ≤ 3 * n := by
  have hsum_v : ∑ K : G.ConnectedComponent, (compVerts G K).card = n := by
    simpa using sum_compVerts_card G
  have hsum_e : ∑ K : G.ConnectedComponent, (innerEdges G (compVerts G K)).card = G.edgeFinset.card := by
    have hpart : (Finset.univ : Finset G.ConnectedComponent).biUnion (fun K => innerEdges G (compVerts G K)) =
        G.edgeFinset := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_innerEdges]
      constructor
      · rintro ⟨_, he, _⟩; exact he
      · intro he; induction e using Sym2.ind with | h u v =>
        refine ⟨G.connectedComponentMk u, he, fun w hw => ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact mem_compVerts.mpr rfl
        · exact mem_compVerts.mpr (adj_same_comp (mem_edgeFinset_adj.mp he)).symm
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset G.ConnectedComponent)
        (fun K => innerEdges G (compVerts G K)) := fun K₁ _ K₂ _ hne => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
      induction e using Sym2.ind with | h u _ =>
      exact Finset.disjoint_left.mp (compVerts_disjoint hne)
        ((mem_innerEdges.mp h1).2 u (Sym2.mem_mk_left _ _))
        ((mem_innerEdges.mp h2).2 u (Sym2.mem_mk_left _ _))
    rw [← hpart, Finset.card_biUnion hdisj]
  have hper : ∀ K : G.ConnectedComponent,
      (if IsDifficult (induceFin G (compVerts G K)) then 4 else 0) +
        2 * (innerEdges G (compVerts G K)).card ≤ 3 * (compVerts G K).card := fun K => by
    by_cases hD : IsDifficult (induceFin G (compVerts G K))
    · rw [ite_eq_left hD]
      have hd := hD.basic_props.2.2.2.2.2
      rwa [induceFin_edge_card] at hd
    · rw [ite_eq_right hD, zero_add]
      have hd := subset_deficit_eq G hdeg (compVerts G K)
      omega
  have htot := Finset.sum_le_sum fun K (_ : K ∈ Finset.univ) => hper K
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_v, hsum_e] at htot
  have hcard : ∑ K : G.ConnectedComponent, (if IsDifficult (induceFin G (compVerts G K)) then 4 else 0) =
      4 * numDiffComps G := by
    simp only [numDiffComps, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => by split_ifs <;> omega
  omega

/-- Helper: if `S` is a union of connected components of `G` (no edges leave `S`), then `G` decomposes
additively across `S` and `Sᶜ` for `card`, `edgeFinset.card`, `indepNum`, and `numDiffComps`. -/
private lemma union_comps_add {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hcut : cutEdges G S = ∅) :
    indepNum (induceFin G S) + indepNum (induceFin G Sᶜ) ≤ indepNum G ∧
    G.edgeFinset.card = (innerEdges G S).card + (innerEdges G Sᶜ).card ∧
    numDiffComps G = numDiffComps (induceFin G S) + numDiffComps (induceFin G Sᶜ) := by
  have hno_adj : ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v := fun u hu v hv hadj => by
    have : s(u, v) ∈ cutEdges G S := mem_cutEdges.mpr
      ⟨mem_edgeFinset_adj.mpr hadj, u, hu, v, Finset.mem_compl.mp hv, rfl⟩
    rw [hcut] at this; simp at this
  have halpha : indepNum (induceFin G S) + indepNum (induceFin G Sᶜ) ≤ indepNum G := by
    obtain ⟨I₁, hI1S, hI1i, hI1c⟩ := indep_of_induceFin (G := G) S
    obtain ⟨I₂, hI2S, hI2i, hI2c⟩ := indep_of_induceFin (G := G) Sᶜ
    have hdisj : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_compl.mp (hI2S h2)) (hI1S h1)
    have hind : IsIndep G (I₁ ∪ I₂) := fun u hu v hv hadj => by
      rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
      · exact hI1i u hu v hv hadj
      · exact hno_adj u (hI1S hu) v (hI2S hv) hadj
      · exact hno_adj v (hI1S hv) u (hI2S hu) hadj.symm
      · exact hI2i u hu v hv hadj
    rw [← hI1c, ← hI2c, ← Finset.card_union_of_disjoint hdisj]
    exact card_le_indepNum hind
  have hedges : G.edgeFinset.card = (innerEdges G S).card + (innerEdges G Sᶜ).card := by
    have h := edgeFinset_card_split G S; rw [hcut, Finset.card_empty, add_zero] at h; exact h
  have hcomp_lift : ∀ (A : Finset (Fin n)), (∀ u ∈ A, ∀ v ∈ Aᶜ, ¬ G.Adj u v) →
      ∀ (C : (induceFin G A).ConnectedComponent),
      ∃ K : G.ConnectedComponent,
        (compVerts G K = (compVerts (induceFin G A) C).image fun i => (A.equivFin.symm i).1) ∧
        (IsDifficult (induceFin G (compVerts G K)) ↔
         IsDifficult (induceFin (induceFin G A) (compVerts (induceFin G A) C))) := by
    intro A hno C
    obtain ⟨i₀, hi₀⟩ := C.exists_rep
    let v₀ : Fin n := (A.equivFin.symm i₀).1
    let K := G.connectedComponentMk v₀
    have hclosed : ∀ {a b : Fin n}, G.Walk a b → a ∈ A → b ∈ A := fun w ha => by
      induction w with
      | nil => exact ha
      | @cons a m _ ham _ ih =>
        exact ih (by by_contra hm; exact hno a ha m (Finset.mem_compl.mpr hm) ham)
    have hlift_walk : ∀ {a b : Fin n} (w : G.Walk a b) (ha : a ∈ A) (hb : b ∈ A),
        (induceFin G A).Reachable (A.equivFin ⟨a, ha⟩) (A.equivFin ⟨b, hb⟩) := fun w => by
      induction w with
      | nil => intro _ _; exact SimpleGraph.Reachable.refl _
      | @cons a m b ham p ih =>
        intro ha hb
        have hm : m ∈ A := by by_contra hm; exact hno a ha m (Finset.mem_compl.mpr hm) ham
        have hstep : (induceFin G A).Adj (A.equivFin ⟨a, ha⟩) (A.equivFin ⟨m, hm⟩) := by
          show G.Adj _ _; simpa using ham
        exact (SimpleGraph.Adj.reachable hstep).trans (ih hm hb)
    have hset : compVerts G K = (compVerts (induceFin G A) C).image fun i => (A.equivFin.symm i).1 := by
      ext v; simp only [mem_compVerts, Finset.mem_image]
      constructor
      · intro hv
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hv.symm
        have hvA : v ∈ A := hclosed w (A.equivFin.symm i₀).2
        refine ⟨A.equivFin ⟨v, hvA⟩, ?_, by simp⟩
        have hr := hlift_walk w (A.equivFin.symm i₀).2 hvA
        have hr' : (induceFin G A).Reachable i₀ (A.equivFin ⟨v, hvA⟩) := by
          have : A.equivFin ⟨(A.equivFin.symm i₀).1, (A.equivFin.symm i₀).2⟩ = i₀ := by simp
          exact this ▸ hr
        exact (SimpleGraph.ConnectedComponent.sound hr').symm.trans hi₀
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hi.trans hi₀.symm)
        have hwalk : ∀ {a b : Fin A.card}, (induceFin G A).Walk a b →
            G.Reachable (A.equivFin.symm a).1 (A.equivFin.symm b).1 := fun wp => by
          induction wp with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a m _ ham _ ih => exact (SimpleGraph.Adj.reachable (show G.Adj _ _ from ham)).trans ih
        exact SimpleGraph.ConnectedComponent.sound (hwalk w)
    refine ⟨K, hset, ?_⟩
    have hkA : ∀ k : Fin (compVerts G K).card, ((compVerts G K).equivFin.symm k).1 ∈ A := fun k => by
      let y : Fin n := ((compVerts G K).equivFin.symm k).1
      have hy : y ∈ compVerts G K := ((compVerts G K).equivFin.symm k).2
      rw [hset] at hy; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
      change y ∈ A; rw [← hi]; exact (A.equivFin.symm i).2
    have hkC : ∀ k : Fin (compVerts G K).card,
        A.equivFin ⟨((compVerts G K).equivFin.symm k).1, hkA k⟩ ∈ compVerts (induceFin G A) C := fun k => by
      let y : Fin n := ((compVerts G K).equivFin.symm k).1
      have hy : y ∈ compVerts G K := ((compVerts G K).equivFin.symm k).2
      rw [hset] at hy; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hy
      have : A.equivFin ⟨y, hkA k⟩ = i := by
        apply A.equivFin.symm.injective; exact Subtype.ext (by simpa using heq.symm)
      rw [this]; exact hi
    have hsub_iso : induceFin (induceFin G A) (compVerts (induceFin G A) C) ≃g
        induceFin G (compVerts G K) :=
      { toFun := fun j => (compVerts G K).equivFin
          ⟨(A.equivFin.symm ((compVerts (induceFin G A) C).equivFin.symm j).1).1,
           by rw [hset]; exact Finset.mem_image.mpr ⟨_, ((compVerts (induceFin G A) C).equivFin.symm j).2, rfl⟩⟩
        invFun := fun k => (compVerts (induceFin G A) C).equivFin
          ⟨A.equivFin ⟨((compVerts G K).equivFin.symm k).1, hkA k⟩, hkC k⟩
        left_inv := fun j => by
          apply (compVerts (induceFin G A) C).equivFin.symm.injective; apply Subtype.ext; simp
        right_inv := fun k => by
          apply (compVerts G K).equivFin.symm.injective; apply Subtype.ext; simp
        map_rel_iff' := by
          intro j1 j2; show G.Adj _ _ ↔ G.Adj _ _; simp }
    constructor
    · rintro ⟨m, H, hH, ⟨e⟩⟩; exact ⟨m, H, hH, ⟨hsub_iso.trans e⟩⟩
    · rintro ⟨m, H, hH, ⟨e⟩⟩; exact ⟨m, H, hH, ⟨hsub_iso.symm.trans e⟩⟩
  have hno' : ∀ u ∈ Sᶜ, ∀ v ∈ (Sᶜ)ᶜ, ¬ G.Adj u v := fun u hu v hv hadj =>
    hno_adj v (by simpa using hv) u hu hadj.symm
  have hnd : numDiffComps G = numDiffComps (induceFin G S) + numDiffComps (induceFin G Sᶜ) := by
    let D_tot := Finset.univ.filter fun K : G.ConnectedComponent => IsDifficult (induceFin G (compVerts G K))
    let D_S := D_tot.filter fun K => ∃ v ∈ compVerts G K, v ∈ S
    let D_C := D_tot.filter fun K => ∃ v ∈ compVerts G K, v ∈ Sᶜ
    have hdisj : Disjoint D_S D_C := Finset.disjoint_left.mpr fun K h1 h2 => by
      obtain ⟨_, v1, hv1, h1S⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, v2, hv2, h2C⟩ := Finset.mem_filter.mp h2
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact ((mem_compVerts.mp hv1).trans (mem_compVerts.mp hv2).symm)
      have hclosedS : ∀ {a b : Fin n}, G.Walk a b → a ∈ S → b ∈ S := fun wp ha => by
        induction wp with
        | nil => exact ha
        | @cons a m _ ham _ ih =>
          exact ih (by by_contra hm; exact hno_adj a ha m (Finset.mem_compl.mpr hm) ham)
      exact (Finset.mem_compl.mp h2C) (hclosedS w h1S)
    have hu : D_S ∪ D_C = D_tot := by
      ext K; simp only [Finset.mem_union, D_S, D_C, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; obtain ⟨v, hv⟩ := compVerts_nonempty G K
        by_cases hS : v ∈ S
        · exact Or.inl ⟨h, v, hv, hS⟩
        · exact Or.inr ⟨h, v, hv, Finset.mem_compl.mpr hS⟩
    have hDS : D_S.card = numDiffComps (induceFin G S) := by
      symm
      refine Finset.card_bij
        (fun C _ => (hcomp_lift S hno_adj C).choose)
        (fun C hC => by
          obtain ⟨hset, hiff⟩ := (hcomp_lift S hno_adj C).choose_spec
          have hD := hiff.mpr (Finset.mem_filter.mp hC).2
          obtain ⟨i, hi⟩ := compVerts_nonempty (induceFin G S) C
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩,
            (S.equivFin.symm i).1, by rw [hset]; exact Finset.mem_image.mpr ⟨i, hi, rfl⟩, (S.equivFin.symm i).2⟩)
        (fun C₁ _ C₂ _ heq => by
          obtain ⟨hset1, _⟩ := (hcomp_lift S hno_adj C₁).choose_spec
          obtain ⟨hset2, _⟩ := (hcomp_lift S hno_adj C₂).choose_spec
          obtain ⟨i₁, hi₁⟩ := compVerts_nonempty (induceFin G S) C₁
          have hm : (S.equivFin.symm i₁).1 ∈ compVerts G (hcomp_lift S hno_adj C₂).choose := by
            rw [← heq, hset1]; exact Finset.mem_image.mpr ⟨i₁, hi₁, rfl⟩
          rw [hset2] at hm; obtain ⟨i₂, hi₂, hv⟩ := Finset.mem_image.mp hm
          have : i₁ = i₂ := S.equivFin.symm.injective (Subtype.ext hv.symm)
          subst this; exact (mem_compVerts.mp hi₁).symm.trans (mem_compVerts.mp hi₂))
        (fun K hK => by
          obtain ⟨hKD, v, hvK, hvS⟩ := Finset.mem_filter.mp hK
          let C := (induceFin G S).connectedComponentMk (S.equivFin ⟨v, hvS⟩)
          obtain ⟨hset, hiff⟩ := (hcomp_lift S hno_adj C).choose_spec
          have hv_in : v ∈ compVerts G (hcomp_lift S hno_adj C).choose := by
            rw [hset]; exact Finset.mem_image.mpr ⟨S.equivFin ⟨v, hvS⟩, mem_compVerts.mpr rfl, by simp⟩
          have heqK : (hcomp_lift S hno_adj C).choose = K :=
            (mem_compVerts.mp hv_in).symm.trans (mem_compVerts.mp hvK)
          exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiff.mp (heqK ▸ (Finset.mem_filter.mp hKD).2)⟩, heqK⟩)
    have hDC : D_C.card = numDiffComps (induceFin G Sᶜ) := by
      symm
      refine Finset.card_bij
        (fun C _ => (hcomp_lift Sᶜ hno' C).choose)
        (fun C hC => by
          obtain ⟨hset, hiff⟩ := (hcomp_lift Sᶜ hno' C).choose_spec
          have hD := hiff.mpr (Finset.mem_filter.mp hC).2
          obtain ⟨i, hi⟩ := compVerts_nonempty (induceFin G Sᶜ) C
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩,
            (Sᶜ.equivFin.symm i).1, by rw [hset]; exact Finset.mem_image.mpr ⟨i, hi, rfl⟩, (Sᶜ.equivFin.symm i).2⟩)
        (fun C₁ _ C₂ _ heq => by
          obtain ⟨hset1, _⟩ := (hcomp_lift Sᶜ hno' C₁).choose_spec
          obtain ⟨hset2, _⟩ := (hcomp_lift Sᶜ hno' C₂).choose_spec
          obtain ⟨i₁, hi₁⟩ := compVerts_nonempty (induceFin G Sᶜ) C₁
          have hm : (Sᶜ.equivFin.symm i₁).1 ∈ compVerts G (hcomp_lift Sᶜ hno' C₂).choose := by
            rw [← heq, hset1]; exact Finset.mem_image.mpr ⟨i₁, hi₁, rfl⟩
          rw [hset2] at hm; obtain ⟨i₂, hi₂, hv⟩ := Finset.mem_image.mp hm
          have : i₁ = i₂ := Sᶜ.equivFin.symm.injective (Subtype.ext hv.symm)
          subst this; exact (mem_compVerts.mp hi₁).symm.trans (mem_compVerts.mp hi₂))
        (fun K hK => by
          obtain ⟨hKD, v, hvK, hvC⟩ := Finset.mem_filter.mp hK
          let C := (induceFin G Sᶜ).connectedComponentMk (Sᶜ.equivFin ⟨v, hvC⟩)
          obtain ⟨hset, hiff⟩ := (hcomp_lift Sᶜ hno' C).choose_spec
          have hv_in : v ∈ compVerts G (hcomp_lift Sᶜ hno' C).choose := by
            rw [hset]; exact Finset.mem_image.mpr ⟨Sᶜ.equivFin ⟨v, hvC⟩, mem_compVerts.mpr rfl, by simp⟩
          have heqK : (hcomp_lift Sᶜ hno' C).choose = K :=
            (mem_compVerts.mp hv_in).symm.trans (mem_compVerts.mp hvK)
          exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiff.mp (heqK ▸ (Finset.mem_filter.mp hKD).2)⟩, heqK⟩)
    change D_tot.card = _
    rw [← hu, Finset.card_union_of_disjoint hdisj, hDS, hDC]
  exact ⟨halpha, hedges, hnd⟩

/-! ### Section 3b: Heckman–Thomas (2001) Induction & Staton's `5 / 14` Theorem -/

private lemma induceFin_degree_eq_sub_cut {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (v : Fin n) (hv : v ∈ S) :
    (induceFin G S).degree (S.equivFin ⟨v, hv⟩) + (G.neighborFinset v ∩ Sᶜ).card = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hin : ((induceFin G S).neighborFinset (S.equivFin ⟨v, hv⟩)).card =
      (G.neighborFinset v ∩ S).card :=
    Finset.card_bij (fun j _ => (S.equivFin.symm j).1)
      (fun j hj => Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G v _).mpr (by
          have h := (SimpleGraph.mem_neighborFinset (induceFin G S) _ j).mp hj
          simpa [induceFin] using h),
         (S.equivFin.symm j).2⟩)
      (fun _ _ _ _ h => S.equivFin.symm.injective (Subtype.ext h))
      (fun w hw => ⟨S.equivFin ⟨w, (Finset.mem_inter.mp hw).2⟩,
        (SimpleGraph.mem_neighborFinset (induceFin G S) _ _).mpr (by
          show G.Adj _ _; simpa using (SimpleGraph.mem_neighborFinset G v w).mp (Finset.mem_inter.mp hw).1),
        by simp⟩)
  rw [hin]
  have hunion : (G.neighborFinset v ∩ S) ∪ (G.neighborFinset v ∩ Sᶜ) = G.neighborFinset v := by
    ext w; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  have hdisj : Disjoint (G.neighborFinset v ∩ S) (G.neighborFinset v ∩ Sᶜ) :=
    Finset.disjoint_left.mpr fun w h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma induceFin_degree_eq_of_no_cut {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (v : Fin n) (hv : v ∈ S) (hno : ∀ w, G.Adj v w → w ∈ S) :
    (induceFin G S).degree (S.equivFin ⟨v, hv⟩) = G.degree v := by
  have h0 : G.neighborFinset v ∩ Sᶜ = ∅ := by
    ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_compl,
      Finset.notMem_empty, iff_false]
    rintro ⟨hadj, hn⟩; exact hn (hno w hadj)
  have h := induceFin_degree_eq_sub_cut G S v hv
  rw [h0, Finset.card_empty, add_zero] at h; exact h

private lemma numDiffComps_eq_zero_of_deficit_lt_four {n : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ v : Fin n, G.degree v ≤ 3) (hlt : 3 * n < 2 * G.edgeFinset.card + 4) :
    numDiffComps G = 0 := by
  have h := subcubic_deficit_bound G hdeg; omega

private noncomputable def compSet {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (K : (induceFin G A).ConnectedComponent) : Finset (Fin n) :=
  (compVerts (induceFin G A) K).image fun i => (A.equivFin.symm i).1

private lemma compSet_subset {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (K : (induceFin G A).ConnectedComponent) : compSet G A K ⊆ A := fun v hv => by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact (A.equivFin.symm i).2

private lemma compSet_card {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (K : (induceFin G A).ConnectedComponent) :
    (compSet G A K).card = (compVerts (induceFin G A) K).card :=
  Finset.card_image_of_injective _ fun _ _ h => A.equivFin.symm.injective (Subtype.ext h)

private lemma compSet_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (K : (induceFin G A).ConnectedComponent) : (compSet G A K).Nonempty := by
  obtain ⟨i, hi⟩ := compVerts_nonempty (induceFin G A) K
  exact ⟨(A.equivFin.symm i).1, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩

private lemma compSet_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    {K₁ K₂ : (induceFin G A).ConnectedComponent} (hne : K₁ ≠ K₂) :
    Disjoint (compSet G A K₁) (compSet G A K₂) :=
  Finset.disjoint_left.mpr fun v h1 h2 => by
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_image.mp h2
    have hi : i₁ = i₂ := A.equivFin.symm.injective (Subtype.ext heq.symm)
    exact Finset.disjoint_left.mp (compVerts_disjoint hne) hi₁ (hi ▸ hi₂)

private lemma compSet_no_adj_other {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (K : (induceFin G A).ConnectedComponent) {u v : Fin n}
    (hu : u ∈ compSet G A K) (hvA : v ∈ A) (hvN : v ∉ compSet G A K) : ¬ G.Adj u v := fun hadj => by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  let j : Fin A.card := A.equivFin ⟨v, hvA⟩
  have hstep : (induceFin G A).Adj i j := by show G.Adj _ _; simpa [j] using hadj
  have hj : j ∈ compVerts (induceFin G A) K :=
    mem_compVerts.mpr ((adj_same_comp hstep).symm.trans (mem_compVerts.mp hi))
  exact hvN (Finset.mem_image.mpr ⟨j, hj, by simp [j]⟩)

private lemma induceFin_compSet_iso {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (K : (induceFin G A).ConnectedComponent) :
    Nonempty (induceFin (induceFin G A) (compVerts (induceFin G A) K) ≃g
      induceFin G (compSet G A K)) := by
  let KV := compSet G A K
  let C := compVerts (induceFin G A) K
  have hKVmem : ∀ j : Fin C.card, (A.equivFin.symm (C.equivFin.symm j).1).1 ∈ KV :=
    fun j => Finset.mem_image.mpr ⟨_, (C.equivFin.symm j).2, rfl⟩
  have hkA : ∀ k : Fin KV.card, (KV.equivFin.symm k).1 ∈ A :=
    fun k => compSet_subset G A K (KV.equivFin.symm k).2
  have hkC : ∀ k : Fin KV.card, A.equivFin ⟨(KV.equivFin.symm k).1, hkA k⟩ ∈ C := fun k => by
    let y : Fin n := (KV.equivFin.symm k).1
    have hy : y ∈ KV := (KV.equivFin.symm k).2
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hy
    have hEq : A.equivFin ⟨y, hkA k⟩ = i :=
      A.equivFin.symm.injective (Subtype.ext (by simpa using heq.symm))
    rw [hEq]; exact hi
  exact ⟨{
    toFun := fun j => KV.equivFin ⟨(A.equivFin.symm (C.equivFin.symm j).1).1, hKVmem j⟩
    invFun := fun k => C.equivFin ⟨A.equivFin ⟨(KV.equivFin.symm k).1, hkA k⟩, hkC k⟩
    left_inv := fun j => by
      apply C.equivFin.symm.injective; apply Subtype.ext; simp
    right_inv := fun k => by
      apply KV.equivFin.symm.injective; apply Subtype.ext; simp
    map_rel_iff' := fun {j₁ j₂} => by
      change G.Adj (KV.equivFin.symm (KV.equivFin ⟨_, hKVmem j₁⟩)).1
          (KV.equivFin.symm (KV.equivFin ⟨_, hKVmem j₂⟩)).1 ↔
        G.Adj (A.equivFin.symm (C.equivFin.symm j₁).1).1 (A.equivFin.symm (C.equivFin.symm j₂).1).1
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  }⟩

private lemma isDifficult_compSet {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (K : (induceFin G A).ConnectedComponent)
    (hD : IsDifficult (induceFin (induceFin G A) (compVerts (induceFin G A) K))) :
    IsDifficult (induceFin G (compSet G A K)) := by
  obtain ⟨e⟩ := induceFin_compSet_iso G A K
  obtain ⟨m, H, hH, ⟨eH⟩⟩ := hD
  exact ⟨m, H, hH, ⟨e.symm.trans eH⟩⟩

private lemma diff_comp_cut_props {n : ℕ} (G : SimpleGraph (Fin n)) (hdeg : ∀ v, G.degree v ≤ 3)
    (S : Finset (Fin n)) (K : (induceFin G Sᶜ).ConnectedComponent)
    (hD : IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))) :
    let KV := compSet G Sᶜ K
    IsDifficult (induceFin G KV) ∧
    (∀ u (hu : u ∈ KV), ∀ s ∈ S, G.Adj u s → (induceFin G KV).degree (KV.equivFin ⟨u, hu⟩) = 2) ∧
    (∀ u ∈ KV, (G.neighborFinset u ∩ KVᶜ).card ≤ 1 ∧ (G.neighborFinset u ∩ KVᶜ) ⊆ S) := by
  intro KV
  have hDKV : IsDifficult (induceFin G KV) := isDifficult_compSet G Sᶜ K hD
  have hdegKV := hDKV.basic_props.2.2.2.1
  have hsub : ∀ u ∈ KV, (G.neighborFinset u ∩ KVᶜ) ⊆ S := fun u hu w hw => by
    obtain ⟨hadj, hwN⟩ := Finset.mem_inter.mp hw
    by_contra hwS
    exact compSet_no_adj_other G Sᶜ K hu (Finset.mem_compl.mpr hwS) (Finset.mem_compl.mp hwN)
      ((SimpleGraph.mem_neighborFinset G u w).mp hadj)
  have hle1 : ∀ u ∈ KV, (G.neighborFinset u ∩ KVᶜ).card ≤ 1 := fun u hu => by
    have h1 := induceFin_degree_eq_sub_cut G KV u hu
    have h2 := (hdegKV (KV.equivFin ⟨u, hu⟩)).1
    have h3 := hdeg u
    omega
  refine ⟨hDKV, fun u hu s hs hadj => ?_, fun u hu => ⟨hle1 u hu, hsub u hu⟩⟩
  have hs_in : s ∈ G.neighborFinset u ∩ KVᶜ :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u s).mpr hadj,
      Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) hs⟩
  have hcard_ge : 1 ≤ (G.neighborFinset u ∩ KVᶜ).card := Finset.card_pos.mpr ⟨s, hs_in⟩
  have h1 := induceFin_degree_eq_sub_cut G KV u hu
  have h2 := (hdegKV (KV.equivFin ⟨u, hu⟩)).1
  have h3 := hdeg u
  omega

private lemma cutEdges_compSet_subset {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (K : (induceFin G Sᶜ).ConnectedComponent) :
    cutEdges G (compSet G Sᶜ K) ⊆ cutEdges G S := fun e he => by
  obtain ⟨heG, u, hu, w, hwN, rfl⟩ := mem_cutEdges.mp he
  have hwS : w ∈ S := by
    by_contra h
    exact compSet_no_adj_other G Sᶜ K hu (Finset.mem_compl.mpr h) hwN (mem_edgeFinset_adj.mp heG)
  exact mem_cutEdges.mpr ⟨heG, w, hwS, u, Finset.mem_compl.mp (compSet_subset G Sᶜ K hu), Sym2.eq_swap⟩

private lemma sum_diff_comp_cuts_le {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    let D := Finset.univ.filter fun K : (induceFin G Sᶜ).ConnectedComponent =>
      IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))
    ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card ≤ (cutEdges G S).card := by
  intro D
  have hdisj : Set.PairwiseDisjoint (D : Set _) (fun K => cutEdges G (compSet G Sᶜ K)) :=
    fun K₁ _ K₂ _ hne => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨_, u₁, hu₁, w₁, hw₁, rfl⟩ := mem_cutEdges.mp h1
      obtain ⟨_, u₂, hu₂, w₂, hw₂, heq⟩ := mem_cutEdges.mp h2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.disjoint_left.mp (compSet_disjoint G Sᶜ hne) hu₁ hu₂
      · exact hw₁ (by
          by_contra h; have hu₂C := compSet_subset G Sᶜ K₂ hu₂
          exact compSet_no_adj_other G Sᶜ K₁ hu₁ hu₂C hw₁ (mem_edgeFinset_adj.mp (mem_cutEdges.mp h1).1))
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun K _ => cutEdges_compSet_subset G S K)

private lemma diff_comp_cut_ge_one_of_connected {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (S : Finset (Fin n)) (hSne : S.Nonempty)
    (K : (induceFin G Sᶜ).ConnectedComponent) :
    1 ≤ (cutEdges G (compSet G Sᶜ K)).card := by
  obtain ⟨u, hu⟩ := compSet_nonempty G Sᶜ K
  obtain ⟨s, hs⟩ := hSne
  have hwalk : ∀ {a b : Fin n}, G.Walk a b → a ∈ compSet G Sᶜ K → b ∉ compSet G Sᶜ K →
      (cutEdges G (compSet G Sᶜ K)).Nonempty := fun wp => by
    induction wp with
    | nil => intro ha hb; exact absurd ha hb
    | @cons a m _ ham _ ih =>
      intro ha hb
      by_cases hm : m ∈ compSet G Sᶜ K
      · exact ih hm hb
      · exact ⟨s(a, m), mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr ham, a, ha, m, hm, rfl⟩⟩
  obtain ⟨w⟩ := hconn.preconnected u s
  exact Finset.card_pos.mpr (hwalk w hu (fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) hs))

private lemma indep_add_subset_disj {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) (hdisj : Disjoint A B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    indepNum (induceFin G A) + indepNum (induceFin G B) ≤ indepNum G := by
  obtain ⟨I₁, hI1A, hI1i, hI1c⟩ := indep_of_induceFin (G := G) A
  obtain ⟨I₂, hI2B, hI2i, hI2c⟩ := indep_of_induceFin (G := G) B
  have hd : Disjoint I₁ I₂ := hdisj.mono hI1A hI2B
  rw [← hI1c, ← hI2c, ← Finset.card_union_of_disjoint hd]
  refine card_le_indepNum fun u hu v hv hadj => ?_
  rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
  · exact hI1i u hu v hv hadj
  · exact hno u (hI1A hu) v (hI2B hv) hadj
  · exact hno v (hI1A hv) u (hI2B hu) hadj.symm
  · exact hI2i u hu v hv hadj

private lemma indep_add_finset_disj {n : ℕ} (G : SimpleGraph (Fin n))
    (I₀ B : Finset (Fin n)) (hdisj : Disjoint I₀ B) (hI₀ : IsIndep G I₀)
    (hno : ∀ a ∈ I₀, ∀ b ∈ B, ¬ G.Adj a b) :
    I₀.card + indepNum (induceFin G B) ≤ indepNum G := by
  obtain ⟨I₂, hI2B, hI2i, hI2c⟩ := indep_of_induceFin (G := G) B
  have hd : Disjoint I₀ I₂ := hdisj.mono_right hI2B
  rw [← hI2c, ← Finset.card_union_of_disjoint hd]
  refine card_le_indepNum fun u hu v hv hadj => ?_
  rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
  · exact hI₀ u hu v hv hadj
  · exact hno u hu v (hI2B hv) hadj
  · exact hno v hv u (hI2B hu) hadj.symm
  · exact hI2i u hu v hv hadj

private lemma diff_set_delete_two_deg2 {n : ℕ} (G : SimpleGraph (Fin n))
    (KV T : Finset (Fin n)) (hD : IsDifficult (induceFin G KV))
    (hTKV : T ⊆ KV) (hTle : T.card ≤ 2)
    (hdeg2 : ∀ v (hv : v ∈ T), (induceFin G KV).degree (KV.equivFin ⟨v, hTKV hv⟩) = 2) :
    ∃ I ⊆ KV, Disjoint I T ∧ IsIndep G I ∧ I.card = indepNum (induceFin G KV) := by
  let T' : Finset (Fin KV.card) := T.attach.image fun x => KV.equivFin ⟨x.1, hTKV x.2⟩
  have hT'card : T'.card ≤ 2 := Finset.card_image_le.trans (by rw [Finset.card_attach]; exact hTle)
  have hT'deg : ∀ i ∈ T', (induceFin G KV).degree i = 2 := fun i hi => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi; exact hdeg2 x.1 x.2
  obtain ⟨J, hdisj, hind, hcard⟩ := hD.delete_two_deg2 T' hT'card hT'deg
  refine ⟨J.image fun i => (KV.equivFin.symm i).1,
    fun v hv => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact (KV.equivFin.symm i).2,
    Finset.disjoint_left.mpr fun v hv hT => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.disjoint_left.mp hdisj hi (Finset.mem_image.mpr
        ⟨⟨(KV.equivFin.symm i).1, hT⟩, Finset.mem_attach _ _, by simp⟩),
    fun u hu v hv hadj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact hind i hi j hj hadj,
    (Finset.card_image_of_injective _ fun _ _ h => KV.equivFin.symm.injective (Subtype.ext h)).trans hcard⟩

/-- `indepNum` of `induceFin G KV` when `KV` is difficult and `G` is glued to `G₂` along one bridge. -/
private lemma ht_step_bridge {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (htf : G.CliqueFree 3)
    (hdeg : ∀ v : Fin n, 2 ≤ G.degree v ∧ G.degree v ≤ 3)
    (hnotD : ¬ IsDifficult G)
    (KV : Finset (Fin n)) (hDKV : IsDifficult (induceFin G KV))
    (hcut1 : (cutEdges G KV).card = 1)
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ v, H.degree v ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  obtain ⟨e0, he0_eq⟩ := Finset.card_eq_one.mp hcut1
  have he0_mem : e0 ∈ cutEdges G KV := he0_eq ▸ Finset.mem_singleton_self e0
  obtain ⟨he0G, u, huKV, w, hwN, rfl⟩ := mem_cutEdges.mp he0_mem
  have hadj_uw : G.Adj u w := mem_edgeFinset_adj.mp he0G
  have hcut_eq : ∀ a ∈ KV, ∀ b ∈ KVᶜ, G.Adj a b → a = u ∧ b = w := fun a ha b hb hadj => by
    have hm : s(a, b) ∈ cutEdges G KV := mem_cutEdges.mpr
      ⟨mem_edgeFinset_adj.mpr hadj, a, ha, b, Finset.mem_compl.mp hb, rfl⟩
    rw [he0_eq, Finset.mem_singleton] at hm
    rcases Sym2.eq_iff.mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · exact absurd (h1 ▸ ha) hwN
  have hu_deg2 : (induceFin G KV).degree (KV.equivFin ⟨u, huKV⟩) = 2 := by
    have h1 := induceFin_degree_eq_sub_cut G KV u huKV
    have h2 := (hDKV.basic_props.2.2.2.1 (KV.equivFin ⟨u, huKV⟩)).1
    have h3 := (hdeg u).2
    have hge : 1 ≤ (G.neighborFinset u ∩ KVᶜ).card :=
      Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G u w).mpr hadj_uw, Finset.mem_compl.mpr hwN⟩⟩
    omega
  have hKV_pos : 0 < KV.card := hDKV.basic_props.1
  have hcompl_lt : KVᶜ.card < n := by
    have hle : KV.card ≤ n := by simpa using Finset.card_le_univ KV
    have := Finset.card_compl KV; simp only [Fintype.card_fin] at this; omega
  have hIH := ih KVᶜ.card hcompl_lt (induceFin G KVᶜ)
    (induceFin_cliqueFree KVᶜ htf) (fun i => (induceFin_degree_le KVᶜ i).trans (hdeg _).2)
  have hlam0 : numDiffComps (induceFin G KVᶜ) = 0 := by
    by_contra hne0
    have hpos : 0 < numDiffComps (induceFin G KVᶜ) := Nat.pos_of_ne_zero hne0
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hpos
    have hDC : IsDifficult (induceFin (induceFin G KVᶜ) (compVerts (induceFin G KVᶜ) C)) :=
      (Finset.mem_filter.mp hC).2
    have hCV_sub := compSet_subset G KVᶜ C
    have hw_in : w ∈ compSet G KVᶜ C := by
      by_contra hwNC
      obtain ⟨z, hz⟩ := compSet_nonempty G KVᶜ C
      obtain ⟨wp⟩ := hconn.preconnected z w
      have hcut_z : ∀ {a b : Fin n}, G.Walk a b → a ∈ compSet G KVᶜ C → b ∉ compSet G KVᶜ C →
          ∃ x ∈ compSet G KVᶜ C, ∃ y ∉ compSet G KVᶜ C, G.Adj x y := fun wp' => by
        induction wp' with
        | nil => intro ha hb; exact absurd ha hb
        | @cons a m _ ham _ ihw =>
          intro ha hb; by_cases hm : m ∈ compSet G KVᶜ C
          · exact ihw hm hb
          · exact ⟨a, ha, m, hm, ham⟩
      obtain ⟨x, hxC, y, hyNC, hxy⟩ := hcut_z wp hz hwNC
      by_cases hyK : y ∈ KV
      · have := hcut_eq y hyK x (hCV_sub hxC) hxy.symm; exact hwNC (this.2 ▸ hxC)
      · exact compSet_no_adj_other G KVᶜ C hxC (Finset.mem_compl.mpr hyK) hyNC hxy
    have hall : compSet G KVᶜ C = KVᶜ := by
      apply Finset.Subset.antisymm hCV_sub
      intro z hz; by_contra hzNC
      obtain ⟨wp⟩ := hconn.preconnected z w
      have hcut_z : ∀ {a b : Fin n}, G.Walk a b → a ∉ compSet G KVᶜ C → b ∈ compSet G KVᶜ C →
          ∃ x ∉ compSet G KVᶜ C, ∃ y ∈ compSet G KVᶜ C, G.Adj x y := fun wp' => by
        induction wp' with
        | nil => intro ha hb; exact absurd hb ha
        | @cons a m _ ham _ ihw =>
          intro ha hb; by_cases hm : m ∈ compSet G KVᶜ C
          · exact ⟨a, ha, m, hm, ham⟩
          · exact ihw hm hb
      obtain ⟨x, hxNC, y, hyC, hxy⟩ := hcut_z wp hzNC hw_in
      by_cases hxK : x ∈ KV
      · -- Wait: `x = u, y = w`, continue from `z` avoiding `KV`!
        clear x hxNC y hyC hxy hxK
        -- Better: walk from `z` to `u`? No, walk inside `KVᶜ` via `u` can't happen if `z` is in another component!
        have hcomp_eq : (induceFin G KVᶜ).connectedComponentMk (KVᶜ.equivFin ⟨z, hz⟩) ≠ C :=
          fun heq => hzNC (Finset.mem_image.mpr ⟨KVᶜ.equivFin ⟨z, hz⟩, mem_compVerts.mpr heq, by simp⟩)
        let Cz := (induceFin G KVᶜ).connectedComponentMk (KVᶜ.equivFin ⟨z, hz⟩)
        have hcut_cz := diff_comp_cut_ge_one_of_connected G hconn KV (Finset.nonempty_of_ne_empty
          (fun h => by simp [h] at huKV)) Cz
        obtain ⟨ec, hec⟩ := Finset.card_pos.mp hcut_cz
        obtain ⟨hecG, x', hx', y', hy'N, rfl⟩ := mem_cutEdges.mp hec
        have hx'C : x' ∈ KVᶜ := compSet_subset G KVᶜ Cz hx'
        have hy'K : y' ∈ KV := by
          by_contra h
          exact compSet_no_adj_other G KVᶜ Cz hx' (Finset.mem_compl.mpr h) hy'N (mem_edgeFinset_adj.mp hecG)
        have heqw := (hcut_eq y' hy'K x' hx'C (mem_edgeFinset_adj.mp hecG).symm).2
        have : w ∈ compSet G KVᶜ Cz := heqw ▸ hx'
        exact Finset.disjoint_left.mp (compSet_disjoint G KVᶜ hcomp_eq) this hw_in
      · exact compSet_no_adj_other G KVᶜ C hyC (Finset.mem_compl.mpr hxK) hxNC hxy.symm
    have hD2 : IsDifficult (induceFin G KVᶜ) := by
      have h1 := isDifficult_compSet G KVᶜ C hDC
      obtain ⟨m, H, hH, ⟨e⟩⟩ := h1
      let CS : Finset (Fin n) := compSet G KVᶜ C
      have hhall : CS = KVᶜ := hall
      let eCast : induceFin G KVᶜ ≃g induceFin G CS := {
        toFun := fun i => CS.equivFin ⟨(KVᶜ.equivFin.symm i).1, hhall.symm ▸ (KVᶜ.equivFin.symm i).2⟩
        invFun := fun j => KVᶜ.equivFin ⟨(CS.equivFin.symm j).1, hhall ▸ (CS.equivFin.symm j).2⟩
        left_inv := fun i => by apply KVᶜ.equivFin.symm.injective; apply Subtype.ext; simp
        right_inv := fun j => by apply CS.equivFin.symm.injective; apply Subtype.ext; simp
        map_rel_iff' := fun {_ _} => by show G.Adj _ _ ↔ G.Adj _ _; simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply]
      }
      exact ⟨m, H, hH, ⟨eCast.trans e⟩⟩
    have hw_deg2 : (induceFin G KVᶜ).degree (KVᶜ.equivFin ⟨w, Finset.mem_compl.mpr hwN⟩) = 2 := by
      have h1 := induceFin_degree_eq_sub_cut G KVᶜ w (Finset.mem_compl.mpr hwN)
      have h2 := (hD2.basic_props.2.2.2.1 (KVᶜ.equivFin ⟨w, Finset.mem_compl.mpr hwN⟩)).1
      have h3 := (hdeg w).2
      have hge : 1 ≤ (G.neighborFinset w ∩ (KVᶜ)ᶜ).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G w u).mpr hadj_uw.symm, by simpa using huKV⟩⟩
      omega
    -- Glue `induceFin G KV` and `induceFin G KVᶜ` along `u-w` to show `IsDifficult G`!
    obtain ⟨m₁, H₁, hH₁, ⟨e₁⟩⟩ := hDKV
    obtain ⟨m₂, H₂, hH₂, ⟨e₂⟩⟩ := hD2
    let u₁ : Fin m₁ := e₁ (KV.equivFin ⟨u, huKV⟩)
    let w₂ : Fin m₂ := e₂ (KVᶜ.equivFin ⟨w, Finset.mem_compl.mpr hwN⟩)
    have hu₁d : H₁.degree u₁ = 2 := (degree_congr e₁ _).trans hu_deg2
    have hw₂d : H₂.degree w₂ = 2 := (degree_congr e₂ _).trans hw_deg2
    let eG : G ≃g bridgeFin H₁ H₂ u₁ w₂ := {
      toFun := fun x =>
        if hx : x ∈ KV then finSumFinEquiv (Sum.inl (e₁ (KV.equivFin ⟨x, hx⟩)))
        else finSumFinEquiv (Sum.inr (e₂ (KVᶜ.equivFin ⟨x, Finset.mem_compl.mpr hx⟩)))
      invFun := fun k =>
        match finSumFinEquiv.symm k with
        | Sum.inl i => (KV.equivFin.symm (e₁.symm i)).1
        | Sum.inr j => (KVᶜ.equivFin.symm (e₂.symm j)).1
      left_inv := fun x => by
        by_cases hx : x ∈ KV <;> simp [hx]
      right_inv := fun k => by
        rw [← finSumFinEquiv.apply_symm_apply k]
        cases h : finSumFinEquiv.symm k with
        | inl i =>
          have hmem : (KV.equivFin.symm (e₁.symm i)).1 ∈ KV := (KV.equivFin.symm _).2
          simp [hmem]
        | inr j =>
          have hnmem : (KVᶜ.equivFin.symm (e₂.symm j)).1 ∉ KV :=
            Finset.mem_compl.mp (KVᶜ.equivFin.symm _).2
          simp [hnmem]
      map_rel_iff' := fun {a b} => by
        conv_lhs => unfold bridgeFin; dsimp only
        by_cases ha : a ∈ KV <;> by_cases hb : b ∈ KV
        · simp only [ha, hb, dite_true, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
          exact (e₁.map_adj_iff (v := KV.equivFin ⟨a, ha⟩) (w := KV.equivFin ⟨b, hb⟩)).trans (by simp [induceFin])
        · simp only [ha, hb, dite_true, dite_false, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
          dsimp only [u₁, w₂]
          constructor
          · rintro ⟨h1, h2⟩
            have ha' : a = u := by
              have h := congrArg (fun k => (KV.equivFin.symm k).1) (e₁.injective h1)
              simpa using h
            have hb' : b = w := by
              have h := congrArg (fun k => (KVᶜ.equivFin.symm k).1) (e₂.injective h2)
              simpa using h
            rw [ha', hb']; exact hadj_uw
          · intro hab
            obtain ⟨rfl, rfl⟩ := hcut_eq a ha b (Finset.mem_compl.mpr hb) hab
            exact ⟨rfl, rfl⟩
        · simp only [ha, hb, dite_true, dite_false, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
          dsimp only [u₁, w₂]
          constructor
          · rintro ⟨h1, h2⟩
            have ha' : a = w := by
              have h := congrArg (fun k => (KVᶜ.equivFin.symm k).1) (e₂.injective h1)
              simpa using h
            have hb' : b = u := by
              have h := congrArg (fun k => (KV.equivFin.symm k).1) (e₁.injective h2)
              simpa using h
            rw [ha', hb']; exact hadj_uw.symm
          · intro hab
            obtain ⟨rfl, rfl⟩ := hcut_eq b hb a (Finset.mem_compl.mpr ha) hab.symm
            exact ⟨rfl, rfl⟩
        · simp only [ha, hb, dite_false, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
          exact (e₂.map_adj_iff (v := KVᶜ.equivFin ⟨a, Finset.mem_compl.mpr ha⟩)
            (w := KVᶜ.equivFin ⟨b, Finset.mem_compl.mpr hb⟩)).trans (by simp [induceFin])
    }
    exact hnotD ⟨m₁ + m₂, bridgeFin H₁ H₂ u₁ w₂, IsDiffFin.bridge u₁ w₂ hu₁d hw₂d hH₁ hH₂, ⟨eG⟩⟩
  obtain ⟨IK, hIKsub, hIKdisj, hIKind, hIKcard⟩ := diff_set_delete_two_deg2 G KV {u} hDKV
    (Finset.singleton_subset_iff.mpr huKV) (by simp) (fun v hv => by
      rcases Finset.mem_singleton.mp hv with rfl; exact hu_deg2)
  have halpha : indepNum (induceFin G KV) + indepNum (induceFin G KVᶜ) ≤ indepNum G := by
    rw [← hIKcard]
    exact indep_add_finset_disj G IK KVᶜ
      (Finset.disjoint_left.mpr fun v hv hC => (Finset.mem_compl.mp hC) (hIKsub hv))
      hIKind (fun a ha b hb hadj =>
        Finset.disjoint_left.mp hIKdisj ha
          (Finset.mem_singleton.mpr (hcut_eq a (hIKsub ha) b hb hadj).1))
  have hsplit := edgeFinset_card_split G KV
  rw [hcut1] at hsplit
  have hKeq := hDKV.basic_props.2.2.2.2.1
  have hKe := induceFin_edge_card G KV
  have hCe := induceFin_edge_card G KVᶜ
  have hcard_sum : KV.card + KVᶜ.card = n := by
    have hle : KV.card ≤ n := by simpa using Finset.card_le_univ KV
    have := Finset.card_compl KV; simp only [Fintype.card_fin] at this; omega
  rw [hlam0, hCe] at hIH; rw [hKe] at hKeq; omega

/-- Helper for Step 6a (`d(v)=d(u₁)=d(u₂)=2`): either `C₄`-type, `C₅`-type, or path contraction. -/
private lemma numDiffComps_le_one_of_connected {m : ℕ} {H : SimpleGraph (Fin m)}
    (hconn : H.Connected) (x : Fin m) : numDiffComps H ≤ 1 := by
  dsimp only [numDiffComps]
  have hsub : (Finset.univ.filter fun K : H.ConnectedComponent =>
      IsDifficult (induceFin H (compVerts H K))) ⊆ {H.connectedComponentMk x} :=
    fun K _ => Finset.mem_singleton.mpr (by
      obtain ⟨z, rfl⟩ := K.exists_rep
      exact SimpleGraph.ConnectedComponent.sound (hconn.preconnected z x))
  exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_singleton _))

private lemma ht_step_deg2_22 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (htf : G.CliqueFree 3)
    (hdeg : ∀ v : Fin n, 2 ≤ G.degree v ∧ G.degree v ≤ 3)
    (hnotD : ¬ IsDifficult G)
    (hno_bridge : ∀ KV : Finset (Fin n), IsDifficult (induceFin G KV) → 2 ≤ (cutEdges G KV).card)
    (v u₁ u₂ x y : Fin n)
    (hnu1 : u₁ ≠ u₂) (hvx : v ≠ x) (hvy : v ≠ y) (hu1y : u₁ ≠ y) (hu2x : u₂ ≠ x)
    (hNv : G.neighborFinset v = {u₁, u₂})
    (hNu1 : G.neighborFinset u₁ = {v, x})
    (hNu2 : G.neighborFinset u₂ = {v, y})
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ v, H.degree v ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  have hv_u1 : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp (hNv ▸ by simp)
  have hv_u2 : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp (hNv ▸ by simp)
  have hu1_x : G.Adj u₁ x := (SimpleGraph.mem_neighborFinset G u₁ x).mp (hNu1 ▸ by simp)
  have hu2_y : G.Adj u₂ y := (SimpleGraph.mem_neighborFinset G u₂ y).mp (hNu2 ▸ by simp)
  have hv_ne_u1 : v ≠ u₁ := G.ne_of_adj hv_u1
  have hv_ne_u2 : v ≠ u₂ := G.ne_of_adj hv_u2
  have hu1_ne_x : u₁ ≠ x := G.ne_of_adj hu1_x
  have hu2_ne_y : u₂ ≠ y := G.ne_of_adj hu2_y
  have hno_u12 : ¬ G.Adj u₁ u₂ := fun h => htf {v, u₁, u₂} (SimpleGraph.is3Clique_iff.mpr ⟨v, u₁, u₂, hv_u1, hv_u2, h, rfl⟩)
  by_cases hxy : x = y
  · subst hxy
    let S : Finset (Fin n) := {v, u₁, u₂, x}
    have hScard : S.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hv_ne_u1, hv_ne_u2, hvx]),
        Finset.card_insert_of_notMem (by simp [hnu1, hu1_ne_x]), Finset.card_pair hu2_ne_y]
    have hcut_eq : cutEdges G S = (G.neighborFinset x ∩ Sᶜ).image fun z => s(x, z) := by
      ext e; simp only [mem_cutEdges, Finset.mem_image, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_compl]
      constructor
      · rintro ⟨heG, a, ha, b, hbN, rfl⟩
        have hadj := mem_edgeFinset_adj.mp heG
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ha | ha | ha | ha
        · rw [ha] at hadj
          have hb' : b ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
          rcases hb' with hb' | hb' <;> (rw [hb'] at hbN; exact absurd (by simp [S]) hbN)
        · rw [ha] at hadj
          have hb' : b ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ b).mpr hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
          rcases hb' with hb' | hb' <;> (rw [hb'] at hbN; exact absurd (by simp [S]) hbN)
        · rw [ha] at hadj
          have hb' : b ∈ ({v, x} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ b).mpr hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
          rcases hb' with hb' | hb' <;> (rw [hb'] at hbN; exact absurd (by simp [S]) hbN)
        · rw [ha] at hadj; exact ⟨b, ⟨hadj, hbN⟩, by rw [ha]⟩
      · rintro ⟨z, ⟨hadj, hzN⟩, rfl⟩
        exact ⟨mem_edgeFinset_adj.mpr hadj, x, by simp [S], z, hzN, rfl⟩
    have hcut_card : (cutEdges G S).card = G.degree x - 2 := by
      rw [hcut_eq, Finset.card_image_of_injective _ fun a b h => by
        rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1]
      have hxS : (G.neighborFinset x ∩ S) = {u₁, u₂} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, S,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, hz | hz | hz | hz⟩
          · rw [hz] at hadj
            have hx' : x ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v x).mpr hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with h | h <;> [exact absurd h.symm hu1_ne_x; exact absurd h.symm hu2_ne_y]
          · left; exact hz
          · right; exact hz
          · rw [hz] at hadj; exact absurd hadj (G.loopless.irrefl _)
        · rintro (rfl | rfl)
          · exact ⟨hu1_x.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨hu2_y.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      have hunion : (G.neighborFinset x ∩ S) ∪ (G.neighborFinset x ∩ Sᶜ) = G.neighborFinset x := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hdisj : Disjoint (G.neighborFinset x ∩ S) (G.neighborFinset x ∩ Sᶜ) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, hxS, Finset.card_pair hnu1, SimpleGraph.card_neighborFinset_eq_degree] at htot; omega
    have hinner : (innerEdges G S).card = 4 := by
      have hsum := sum_degree_eq_two_inner_add_cut G S
      have hdv : G.degree v = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNv, Finset.card_pair hnu1]
      have hdu1 : G.degree u₁ = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu1, Finset.card_pair hvx]
      have hdu2 : G.degree u₂ = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu2, Finset.card_pair hvx]
      have hs : ∑ z ∈ S, G.degree z = 2 + 2 + 2 + G.degree x := by
        simp only [S]
        rw [Finset.sum_insert (by simp [hv_ne_u1, hv_ne_u2, hvx]),
          Finset.sum_insert (by simp [hnu1, hu1_ne_x]),
          Finset.sum_insert (by simp [hu2_ne_y]), Finset.sum_singleton, hdv, hdu1, hdu2]; ring
      have := hdeg x; omega
    have hcompl_card : Sᶜ.card = n - 4 := by
      have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
    have hsplit := edgeFinset_card_split G S
    have hlam_le : numDiffComps (induceFin G Sᶜ) ≤ (cutEdges G S).card := by
      have hsum := sum_diff_comp_cuts_le G S
      let D := Finset.univ.filter fun K : (induceFin G Sᶜ).ConnectedComponent =>
        IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))
      have h1 : D.card ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := by
        calc D.card = ∑ _K ∈ D, 1 := by simp
          _ ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := Finset.sum_le_sum fun K _ =>
              diff_comp_cut_ge_one_of_connected G hconn S ⟨v, by simp [S]⟩ K
      exact h1.trans hsum
    have hIH := ih Sᶜ.card (by omega) (induceFin G Sᶜ)
      (induceFin_cliqueFree Sᶜ htf) (fun i => (induceFin_degree_le Sᶜ i).trans (hdeg _).2)
    have halpha : 2 + indepNum (induceFin G Sᶜ) ≤ indepNum G := by
      have h2 := indep_add_finset_disj G {u₁, u₂} Sᶜ
        (Finset.disjoint_left.mpr fun z hz hC => by
          have : z ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [S]
          exact (Finset.mem_compl.mp hC) this)
        (fun a ha b hb => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact G.loopless.irrefl _
          · exact hno_u12
          · exact fun h => hno_u12 h.symm
          · exact G.loopless.irrefl _)
        (fun a ha b hb hadj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ha | ha
          · rw [ha] at hadj
            have hb' : b ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ b).mpr hadj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
            rcases hb' with hb' | hb' <;> (rw [hb'] at hb; exact (Finset.mem_compl.mp hb) (by simp [S]))
          · rw [ha] at hadj
            have hb' : b ∈ ({v, x} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ b).mpr hadj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
            rcases hb' with hb' | hb' <;> (rw [hb'] at hb; exact (Finset.mem_compl.mp hb) (by simp [S])))
      rwa [Finset.card_pair hnu1] at h2
    rw [induceFin_edge_card] at hIH
    have hdx := hdeg x; omega
  · by_cases hadj_xy : G.Adj x y
    · -- `C₅` induced on `{v, u₁, u₂, x, y}`.
      let S : Finset (Fin n) := {v, u₁, u₂, x, y}
      have hScard : S.card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hv_ne_u1, hv_ne_u2, hvx, hvy]),
          Finset.card_insert_of_notMem (by simp [hnu1, hu1_ne_x, hu1y]),
          Finset.card_insert_of_notMem (by simp [hu2x, hu2_ne_y]), Finset.card_pair hxy]
      have hx_in : (G.neighborFinset x ∩ S) = {u₁, y} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, S,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, hz | hz | hz | hz | hz⟩
          · rw [hz] at hadj
            have hx' : x ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v x).mpr hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with h | h <;> [exact absurd h.symm hu1_ne_x; exact absurd h.symm hu2x]
          · left; exact hz
          · rw [hz] at hadj
            have hx' : x ∈ ({v, y} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ x).mpr hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with h | h <;> [exact absurd h.symm hvx; exact absurd h hxy]
          · rw [hz] at hadj; exact absurd hadj (G.loopless.irrefl _)
          · right; exact hz
        · rintro (rfl | rfl)
          · exact ⟨hu1_x.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨hadj_xy, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
      have hy_in : (G.neighborFinset y ∩ S) = {u₂, x} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, S,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, hz | hz | hz | hz | hz⟩
          · rw [hz] at hadj
            have hy' : y ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v y).mpr hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
            rcases hy' with h | h <;> [exact absurd h.symm hu1y; exact absurd h.symm hu2_ne_y]
          · rw [hz] at hadj
            have hy' : y ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ y).mpr hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
            rcases hy' with h | h <;> [exact absurd h.symm hvy; exact absurd h.symm hxy]
          · left; exact hz
          · right; exact hz
          · rw [hz] at hadj; exact absurd hadj (G.loopless.irrefl _)
        · rintro (rfl | rfl)
          · exact ⟨hu2_y.symm, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨hadj_xy.symm, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      have hdeg_split : ∀ z : Fin n,
          (G.neighborFinset z ∩ S).card + (G.neighborFinset z ∩ Sᶜ).card = G.degree z := fun z => by
        have hun : (G.neighborFinset z ∩ S) ∪ (G.neighborFinset z ∩ Sᶜ) = G.neighborFinset z := by
          ext w; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hw : w ∈ S <;> [exact Or.inl ⟨h, hw⟩; exact Or.inr ⟨h, hw⟩]
        have hd : Disjoint (G.neighborFinset z ∩ S) (G.neighborFinset z ∩ Sᶜ) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
        rw [← Finset.card_union_of_disjoint hd, hun, SimpleGraph.card_neighborFinset_eq_degree]
      have hdx : G.degree x = 2 + (G.neighborFinset x ∩ Sᶜ).card := by
        have h := hdeg_split x; rw [hx_in, Finset.card_pair hu1y] at h; omega
      have hdy : G.degree y = 2 + (G.neighborFinset y ∩ Sᶜ).card := by
        have h := hdeg_split y; rw [hy_in, Finset.card_pair hu2x] at h; omega
      have hx_out : (G.neighborFinset x ∩ Sᶜ).card ≤ 1 := by have := (hdeg x).2; omega
      have hy_out : (G.neighborFinset y ∩ Sᶜ).card ≤ 1 := by have := (hdeg y).2; omega
      have hsub_cut : cutEdges G S ⊆
          ((G.neighborFinset x ∩ Sᶜ).image fun z => s(x, z)) ∪
          ((G.neighborFinset y ∩ Sᶜ).image fun z => s(y, z)) := fun e he => by
        obtain ⟨heG, a, ha, b, hbN, rfl⟩ := mem_cutEdges.mp he
        have hadj := mem_edgeFinset_adj.mp heG
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ha | ha | ha | ha | ha
        · rw [ha] at hadj
          have hb' : b ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
          rcases hb' with hb' | hb' <;> (rw [hb'] at hbN; exact absurd (by simp [S]) hbN)
        · rw [ha] at hadj
          have hb' : b ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ b).mpr hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
          rcases hb' with hb' | hb' <;> (rw [hb'] at hbN; exact absurd (by simp [S]) hbN)
        · rw [ha] at hadj
          have hb' : b ∈ ({v, y} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ b).mpr hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
          rcases hb' with hb' | hb' <;> (rw [hb'] at hbN; exact absurd (by simp [S]) hbN)
        · rw [ha] at hadj
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x b).mpr hadj, Finset.mem_compl.mpr hbN⟩, by rw [ha]⟩)
        · rw [ha] at hadj
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y b).mpr hadj, Finset.mem_compl.mpr hbN⟩, by rw [ha]⟩)
      have hcut_eq_sum : (cutEdges G S).card =
          (G.neighborFinset x ∩ Sᶜ).card + (G.neighborFinset y ∩ Sᶜ).card := by
        have hsub_eq : cutEdges G S =
            ((G.neighborFinset x ∩ Sᶜ).image fun z => s(x, z)) ∪
            ((G.neighborFinset y ∩ Sᶜ).image fun z => s(y, z)) := by
          refine Finset.Subset.antisymm hsub_cut fun e he => ?_
          rcases Finset.mem_union.mp he with h | h <;> obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h <;>
            obtain ⟨hadj, hzN⟩ := Finset.mem_inter.mp hz
          · exact mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr ((SimpleGraph.mem_neighborFinset G x z).mp hadj),
              x, by simp [S], z, Finset.mem_compl.mp hzN, rfl⟩
          · exact mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr ((SimpleGraph.mem_neighborFinset G y z).mp hadj),
              y, by simp [S], z, Finset.mem_compl.mp hzN, rfl⟩
        have hd_img : Disjoint ((G.neighborFinset x ∩ Sᶜ).image fun z => s(x, z))
            ((G.neighborFinset y ∩ Sᶜ).image fun z => s(y, z)) :=
          Finset.disjoint_left.mpr fun e h1 h2 => by
            obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨z2, hz2, heq⟩ := Finset.mem_image.mp h2
            rcases Sym2.eq_iff.mp heq with ⟨hx1, _⟩ | ⟨hx2, _⟩
            · exact hxy hx1.symm
            · exact (Finset.mem_compl.mp (Finset.mem_inter.mp hz1).2) (hx2 ▸ by simp [S])
        rw [hsub_eq, Finset.card_union_of_disjoint hd_img,
          Finset.card_image_of_injective _ fun _ _ h => by rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, h2⟩ <;> [exact h; exact h2.trans h1],
          Finset.card_image_of_injective _ fun _ _ h => by rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, h2⟩ <;> [exact h; exact h2.trans h1]]
      have hcut_le : (cutEdges G S).card ≤ 2 := by omega
      have hlam_le1 : numDiffComps (induceFin G Sᶜ) ≤ 1 := by
        have hsum := sum_diff_comp_cuts_le G S
        let D := Finset.univ.filter fun K : (induceFin G Sᶜ).ConnectedComponent =>
          IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))
        have h2 : 2 * D.card ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := by
          calc 2 * D.card = ∑ _K ∈ D, 2 := by simp [mul_comm]
            _ ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := Finset.sum_le_sum fun K hK =>
                hno_bridge (compSet G Sᶜ K) (isDifficult_compSet G Sᶜ K (Finset.mem_filter.mp hK).2)
        have hle := h2.trans (hsum.trans hcut_le); dsimp only [numDiffComps, D] at *; omega
      have hinner : (innerEdges G S).card = 5 := by
        have hsum := sum_degree_eq_two_inner_add_cut G S
        have hdv : G.degree v = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNv, Finset.card_pair hnu1]
        have hdu1 : G.degree u₁ = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu1, Finset.card_pair hvx]
        have hdu2 : G.degree u₂ = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu2, Finset.card_pair hvy]
        have hs : ∑ z ∈ S, G.degree z = 2 + 2 + 2 + G.degree x + G.degree y := by
          simp only [S]
          rw [Finset.sum_insert (by simp [hv_ne_u1, hv_ne_u2, hvx, hvy]),
            Finset.sum_insert (by simp [hnu1, hu1_ne_x, hu1y]),
            Finset.sum_insert (by simp [hu2x, hu2_ne_y]),
            Finset.sum_insert (by simp [hxy]), Finset.sum_singleton, hdv, hdu1, hdu2]; ring
        omega
      by_cases hc0 : (cutEdges G S).card = 0
      · -- `G` is `C₅` (hence difficult), contradicting `hnotD`!
        have hSu : S = Finset.univ := by
          ext z; simp only [Finset.mem_univ, iff_true]
          by_contra hzN
          obtain ⟨wp⟩ := hconn.preconnected v z
          have hstep : ∀ {a b : Fin n}, G.Walk a b → a ∈ S → b ∉ S → (cutEdges G S).Nonempty := fun wp' => by
            induction wp' with
            | nil => intro ha hb; exact absurd ha hb
            | @cons a m _ ham _ ihw =>
              intro ha hb; by_cases hm : m ∈ S
              · exact ihw hm hb
              · exact ⟨s(a, m), mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr ham, a, ha, m, hm, rfl⟩⟩
          have hne := hstep wp (by simp [S]) hzN
          rw [Finset.card_eq_zero.mp hc0] at hne; exact Finset.not_nonempty_empty hne
        have hn5 : n = 5 := by rw [← Fintype.card_fin n, ← Finset.card_univ, ← hSu, hScard]
        let f : Fin 5 → Fin n := fun | 0 => v | 1 => u₁ | 2 => x | 3 => y | 4 => u₂
        have hf_mem : ∀ z : Fin n, ∃ i : Fin 5, f i = z := fun z => by
          have : z ∈ S := hSu ▸ Finset.mem_univ z
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨4, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        have hf_inj : Function.Injective f := fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp only [f] at hij
          all_goals
            first
              | rfl | exact absurd hij hv_ne_u1 | exact absurd hij hvx | exact absurd hij hvy | exact absurd hij hv_ne_u2
              | exact absurd hij.symm hv_ne_u1 | exact absurd hij.symm hvx | exact absurd hij.symm hvy | exact absurd hij.symm hv_ne_u2
              | exact absurd hij hu1_ne_x | exact absurd hij hu1y | exact absurd hij hnu1
              | exact absurd hij.symm hu1_ne_x | exact absurd hij.symm hu1y | exact absurd hij.symm hnu1
              | exact absurd hij hxy | exact absurd hij hu2x | exact absurd hij.symm hxy | exact absurd hij.symm hu2x
              | exact absurd hij hu2_ne_y | exact absurd hij.symm hu2_ne_y
        let hfe : Fin 5 ≃ Fin n := Equiv.ofBijective f ⟨hf_inj, hf_mem⟩
        have hx_nb : ∀ z, G.Adj x z ↔ z = u₁ ∨ z = y := fun z => by
          have hz : z ∈ S := hSu ▸ Finset.mem_univ z
          constructor
          · intro h; have : z ∈ G.neighborFinset x ∩ S := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x z).mpr h, hz⟩
            rw [hx_in] at this; simpa using this
          · rintro (rfl | rfl)
            · exact hu1_x.symm
            · exact hadj_xy
        have hy_nb : ∀ z, G.Adj y z ↔ z = u₂ ∨ z = x := fun z => by
          have hz : z ∈ S := hSu ▸ Finset.mem_univ z
          constructor
          · intro h; have : z ∈ G.neighborFinset y ∩ S := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y z).mpr h, hz⟩
            rw [hy_in] at this; simpa using this
          · rintro (rfl | rfl)
            · exact hu2_y.symm
            · exact hadj_xy.symm
        have hv_nb : ∀ z, G.Adj v z ↔ z = u₁ ∨ z = u₂ := fun z => by
          rw [← SimpleGraph.mem_neighborFinset G v z, hNv]; simp
        have hu1_nb : ∀ z, G.Adj u₁ z ↔ z = v ∨ z = x := fun z => by
          rw [← SimpleGraph.mem_neighborFinset G u₁ z, hNu1]; simp
        have hu2_nb : ∀ z, G.Adj u₂ z ↔ z = v ∨ z = y := fun z => by
          rw [← SimpleGraph.mem_neighborFinset G u₂ z, hNu2]; simp
        have hC5_nb : ∀ i j : Fin 5, graphC5.Adj i j ↔
            (i = 0 ∧ (j = 1 ∨ j = 4)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
            (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 2 ∨ j = 4)) ∨
            (i = 4 ∧ (j = 3 ∨ j = 0)) := fun i j => by
          rw [graphC5_adj_iff]; fin_cases i <;> fin_cases j <;> decide
        have hno_vx : ¬ G.Adj v x := by rw [hv_nb]; rintro (h | h); exact hu1_ne_x h.symm; exact hu2x h.symm
        have hno_xv : ¬ G.Adj x v := fun h => hno_vx h.symm
        have hno_vy : ¬ G.Adj v y := by rw [hv_nb]; rintro (h | h); exact hu1y h.symm; exact hu2_ne_y h.symm
        have hno_yv : ¬ G.Adj y v := fun h => hno_vy h.symm
        have hno_u1y : ¬ G.Adj u₁ y := by rw [hu1_nb]; rintro (h | h); exact hvy h.symm; exact hxy h.symm
        have hno_yu1 : ¬ G.Adj y u₁ := fun h => hno_u1y h.symm
        have hno_u21 : ¬ G.Adj u₂ u₁ := fun h => hno_u12 h.symm
        have hno_xu2 : ¬ G.Adj x u₂ := by rw [hx_nb]; rintro (h | h); exact hnu1 h.symm; exact hu2_ne_y h
        have hno_u2x : ¬ G.Adj u₂ x := fun h => hno_xu2 h.symm
        let eC5 : graphC5 ≃g G := {
          toEquiv := hfe
          map_rel_iff' := fun {i j} => by
            have hstep : ∀ x y : Fin 5, G.Adj (f x) (f y) ↔ graphC5.Adj x y := fun x y => by
              rw [hC5_nb]
              match x, y with
              | 0, 0 => exact (iff_of_false (by decide) (G.loopless.irrefl _)).symm
              | 0, 1 => exact (iff_of_true (by decide) hv_u1).symm
              | 0, 2 => exact (iff_of_false (by decide) hno_vx).symm
              | 0, 3 => exact (iff_of_false (by decide) hno_vy).symm
              | 0, 4 => exact (iff_of_true (by decide) hv_u2).symm
              | 1, 0 => exact (iff_of_true (by decide) hv_u1.symm).symm
              | 1, 1 => exact (iff_of_false (by decide) (G.loopless.irrefl _)).symm
              | 1, 2 => exact (iff_of_true (by decide) hu1_x).symm
              | 1, 3 => exact (iff_of_false (by decide) hno_u1y).symm
              | 1, 4 => exact (iff_of_false (by decide) hno_u12).symm
              | 2, 0 => exact (iff_of_false (by decide) hno_xv).symm
              | 2, 1 => exact (iff_of_true (by decide) hu1_x.symm).symm
              | 2, 2 => exact (iff_of_false (by decide) (G.loopless.irrefl _)).symm
              | 2, 3 => exact (iff_of_true (by decide) hadj_xy).symm
              | 2, 4 => exact (iff_of_false (by decide) hno_xu2).symm
              | 3, 0 => exact (iff_of_false (by decide) hno_yv).symm
              | 3, 1 => exact (iff_of_false (by decide) hno_yu1).symm
              | 3, 2 => exact (iff_of_true (by decide) hadj_xy.symm).symm
              | 3, 3 => exact (iff_of_false (by decide) (G.loopless.irrefl _)).symm
              | 3, 4 => exact (iff_of_true (by decide) hu2_y.symm).symm
              | 4, 0 => exact (iff_of_true (by decide) hv_u2.symm).symm
              | 4, 1 => exact (iff_of_false (by decide) hno_u21).symm
              | 4, 2 => exact (iff_of_false (by decide) hno_u2x).symm
              | 4, 3 => exact (iff_of_true (by decide) hu2_y).symm
              | 4, 4 => exact (iff_of_false (by decide) (G.loopless.irrefl _)).symm
            exact hstep i j
        }
        exact False.elim (hnotD ⟨5, graphC5, IsDiffFin.c5, ⟨eC5.symm⟩⟩)
      · have hcut_ge1 : 1 ≤ (cutEdges G S).card := Nat.pos_of_ne_zero hc0
        have hcompl_card : Sᶜ.card = n - 5 := by
          have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
        have hsplit := edgeFinset_card_split G S
        have hIH := ih Sᶜ.card (by omega) (induceFin G Sᶜ)
          (induceFin_cliqueFree Sᶜ htf) (fun i => (induceFin_degree_le Sᶜ i).trans (hdeg _).2)
        rw [induceFin_edge_card] at hIH
        have halpha : 2 + indepNum (induceFin G Sᶜ) ≤ indepNum G := by
          have h2 := indep_add_finset_disj G {u₁, u₂} Sᶜ
            (Finset.disjoint_left.mpr fun z hz hC => by
              have : z ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [S]
              exact (Finset.mem_compl.mp hC) this)
            (fun a ha b hb => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact G.loopless.irrefl _
              · exact hno_u12
              · exact fun h => hno_u12 h.symm
              · exact G.loopless.irrefl _)
            (fun a ha b hb hadj => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with haE | haE
              · rw [haE] at hadj
                have hb' : b ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ b).mpr hadj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
                rcases hb' with hbE | hbE <;> exact (Finset.mem_compl.mp hb) (hbE ▸ by simp [S])
              · rw [haE] at hadj
                have hb' : b ∈ ({v, y} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ b).mpr hadj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
                rcases hb' with hbE | hbE <;> exact (Finset.mem_compl.mp hb) (hbE ▸ by simp [S]))
          rwa [Finset.card_pair hnu1] at h2
        by_cases hc1 : (cutEdges G S).card = 1
        · have hlam0 : numDiffComps (induceFin G Sᶜ) = 0 := by
            by_contra hne0
            obtain ⟨K, hK⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
            have hge := hno_bridge (compSet G Sᶜ K) (isDifficult_compSet G Sᶜ K (Finset.mem_filter.mp hK).2)
            have hle := (Finset.card_le_card (cutEdges_compSet_subset G S K)).trans (le_of_eq hc1)
            omega
          omega
        · omega
    · -- Path contraction: delete `{v, u₁}` and add edge `x - u₂`!
      let S : Finset (Fin n) := {v, u₁}
      have hScard : S.card = 2 := Finset.card_pair hv_ne_u1
      have hSC : Sᶜ.card = n - 2 := by
        have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
      have hxC : x ∈ Sᶜ := Finset.mem_compl.mpr (by simp [S, hvx.symm, hu1_ne_x.symm])
      have hu2C : u₂ ∈ Sᶜ := Finset.mem_compl.mpr (by simp [S, hv_ne_u2.symm, hnu1.symm])
      have hyC : y ∈ Sᶜ := Finset.mem_compl.mpr (by simp [S, hvy.symm, hu1y.symm])
      let x' : Fin Sᶜ.card := Sᶜ.equivFin ⟨x, hxC⟩
      let u2' : Fin Sᶜ.card := Sᶜ.equivFin ⟨u₂, hu2C⟩
      have hne_xu2 : x' ≠ u2' := fun h => hu2x (Eq.symm (by
        have := congrArg (fun i => (Sᶜ.equivFin.symm i).1) h; simpa [x', u2'] using this))
      have hno_xu2 : ¬ G.Adj x u₂ := fun h => by
        have : x ∈ ({v, y} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ x).mpr h.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact hvx h.symm
        · exact hxy h
      let G' : SimpleGraph (Fin Sᶜ.card) := {
        Adj := fun a b => (induceFin G Sᶜ).Adj a b ∨ (a = x' ∧ b = u2') ∨ (a = u2' ∧ b = x')
        symm := ⟨fun _ _ h => by
          rcases h with h | h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr h.symm)
          · exact Or.inr (Or.inl h.symm)⟩
        loopless := ⟨fun a h => by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (induceFin G Sᶜ).loopless.irrefl a h
          · exact hne_xu2 (h1.symm.trans h2)
          · exact hne_xu2 (h2.symm.trans h1)⟩
      }
      have hu2'_nb : ∀ z : Fin Sᶜ.card, (induceFin G Sᶜ).Adj u2' z → (Sᶜ.equivFin.symm z).1 = y := fun z hz => by
        have : (Sᶜ.equivFin.symm z).1 ∈ ({v, y} : Finset _) :=
          hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ _).mpr (by simpa [u2', induceFin] using hz)
        simp at this; rcases this with hv_eq | hy_eq
        · exact absurd (hv_eq ▸ (Sᶜ.equivFin.symm z).2) (by simp [S])
        · exact hy_eq
      have htf' : G'.CliqueFree 3 := by
        intro t ht
        obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp ht
        have htri_new : ∀ p q r : Fin Sᶜ.card,
            ((p = x' ∧ q = u2') ∨ (p = u2' ∧ q = x')) →
            G'.Adj p r → G'.Adj q r → False := fun p q r hpq hpr hqr => by
          have hpqr : (p = x' ∧ q = u2') ∨ (p = u2' ∧ q = x') := hpq
          rcases hpqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hxr : (induceFin G Sᶜ).Adj x' r := by
              rcases hpr with h | ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h
              · have := hqr; subst h2; exact absurd this (G'.loopless.irrefl _)
              · exact absurd h1 hne_xu2
            have hu2r : (induceFin G Sᶜ).Adj u2' r := by
              rcases hqr with h | ⟨h1, _⟩ | ⟨_, h2⟩
              · exact h
              · exact absurd h1 hne_xu2.symm
              · have := hpr; subst h2; exact absurd this (G'.loopless.irrefl _)
            have hry := hu2'_nb r hu2r
            exact hadj_xy (by simpa [x', induceFin, hry] using hxr)
          · have hxr : (induceFin G Sᶜ).Adj x' r := by
              rcases hqr with h | ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h
              · subst h2; exact absurd hpr (G'.loopless.irrefl _)
              · exact absurd h1 hne_xu2
            have hu2r : (induceFin G Sᶜ).Adj u2' r := by
              rcases hpr with h | ⟨h1, _⟩ | ⟨_, h2⟩
              · exact h
              · exact absurd h1 hne_xu2.symm
              · subst h2; exact absurd hqr (G'.loopless.irrefl _)
            have hry := hu2'_nb r hu2r
            exact hadj_xy (by simpa [x', induceFin, hry] using hxr)
        rcases hab with hab | hnew | hnew
        · rcases hac with hac | hnew | hnew
          · rcases hbc with hbc | hnew | hnew
            · exact induceFin_cliqueFree Sᶜ htf {a, b, c} (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩)
            · exact htri_new b c a (Or.inl hnew) (Or.inl hab.symm) (Or.inl hac.symm)
            · exact htri_new b c a (Or.inr hnew) (Or.inl hab.symm) (Or.inl hac.symm)
          · exact htri_new a c b (Or.inl hnew) (Or.inl hab) hbc.symm
          · exact htri_new a c b (Or.inr hnew) (Or.inl hab) hbc.symm
        · exact htri_new a b c (Or.inl hnew) hac hbc
        · exact htri_new a b c (Or.inr hnew) hac hbc
      have hdeg' : ∀ a : Fin Sᶜ.card, G'.degree a ≤ 3 := fun a => by
        by_cases hax : a = x'
        · subst hax
          have hsub : G'.neighborFinset x' ⊆ insert u2' ((induceFin G Sᶜ).neighborFinset x') := fun z hz => by
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert] at hz ⊢
            rcases hz with h | ⟨_, rfl⟩ | ⟨h1, _⟩
            · exact Or.inr h
            · exact Or.inl rfl
            · exact absurd h1 hne_xu2
          have hdx_sub := induceFin_degree_eq_sub_cut G Sᶜ x hxC
          have hge1 : 1 ≤ (G.neighborFinset x ∩ (Sᶜ)ᶜ).card :=
            Finset.card_pos.mpr ⟨u₁, Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G x u₁).mpr hu1_x.symm, by simp [S]⟩⟩
          calc G'.degree x' = (G'.neighborFinset x').card := by rw [SimpleGraph.card_neighborFinset_eq_degree]
            _ ≤ (insert u2' ((induceFin G Sᶜ).neighborFinset x')).card := Finset.card_le_card hsub
            _ ≤ ((induceFin G Sᶜ).neighborFinset x').card + 1 := Finset.card_insert_le _ _
            _ = (induceFin G Sᶜ).degree x' + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
            _ ≤ G.degree x := by dsimp only [x']; omega
            _ ≤ 3 := (hdeg x).2
        · by_cases hau : a = u2'
          · subst hau
            have hsub : G'.neighborFinset u2' ⊆ insert x' ((induceFin G Sᶜ).neighborFinset u2') := fun z hz => by
              simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert] at hz ⊢
              rcases hz with h | ⟨h1, _⟩ | ⟨_, rfl⟩
              · exact Or.inr h
              · exact absurd h1 hne_xu2.symm
              · exact Or.inl rfl
            have hdu2_sub := induceFin_degree_eq_sub_cut G Sᶜ u₂ hu2C
            have hge1 : 1 ≤ (G.neighborFinset u₂ ∩ (Sᶜ)ᶜ).card :=
              Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset G u₂ v).mpr hv_u2.symm, by simp [S]⟩⟩
            calc G'.degree u2' = (G'.neighborFinset u2').card := by rw [SimpleGraph.card_neighborFinset_eq_degree]
              _ ≤ (insert x' ((induceFin G Sᶜ).neighborFinset u2')).card := Finset.card_le_card hsub
              _ ≤ ((induceFin G Sᶜ).neighborFinset u2').card + 1 := Finset.card_insert_le _ _
              _ = (induceFin G Sᶜ).degree u2' + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
              _ ≤ G.degree u₂ := by dsimp only [u2']; omega
              _ ≤ 3 := (hdeg u₂).2
          · have heq : G'.neighborFinset a = (induceFin G Sᶜ).neighborFinset a := by
              ext z; simp only [SimpleGraph.mem_neighborFinset, G', hax, hau, false_and, or_false]
            rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, SimpleGraph.card_neighborFinset_eq_degree]
            exact (induceFin_degree_le Sᶜ a).trans (hdeg _).2
      have hconn' : G'.Connected := by
        have : Nonempty (Fin Sᶜ.card) := ⟨x'⟩
        refine ⟨fun a b => ?_⟩
        have hnb_S : ∀ s ∈ S, ∀ z ∈ Sᶜ, G.Adj s z → z = x ∨ z = u₂ := fun s hs z hz hsz => by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with hs | hs
          · rw [hs] at hsz
            have : z ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v z).mpr hsz
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with hz1 | hz2
            · exact absurd (by rw [hz1]; simp [S]) (Finset.mem_compl.mp hz)
            · exact Or.inr hz2
          · rw [hs] at hsz
            have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hsz
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with hz1 | hz2
            · exact absurd (by rw [hz1]; simp [S]) (Finset.mem_compl.mp hz)
            · exact Or.inl hz2
        have hfirst_exit : ∀ {s q : Fin n} (w : G.Walk s q), s ∈ S → q ∈ Sᶜ →
            ∃ (r : Fin n) (hr : r ∈ Sᶜ) (w' : G.Walk r q), (r = x ∨ r = u₂) ∧ w'.length ≤ w.length :=
          fun w => by
            induction w with
            | nil => intro hs hq; exact absurd hs (Finset.mem_compl.mp hq)
            | @cons s t q hst rest ihf =>
              intro hs hq
              by_cases ht : t ∈ Sᶜ
              · exact ⟨t, ht, rest, hnb_S s hs t ht hst, Nat.le_succ _⟩
              · have htS : t ∈ S := by simpa using ht
                obtain ⟨r, hr, w', hreq, hle⟩ := ihf htS hq
                exact ⟨r, hr, w', hreq, hle.trans (Nat.le_succ _)⟩
        have hbr : G'.Adj x' u2' := Or.inr (Or.inl ⟨rfl, rfl⟩)
        have hstep_walk : ∀ (l : ℕ) {p q : Fin n} (wp : G.Walk p q), wp.length ≤ l →
            (hp : p ∈ Sᶜ) → (hq : q ∈ Sᶜ) →
            G'.Reachable (Sᶜ.equivFin ⟨p, hp⟩) (Sᶜ.equivFin ⟨q, hq⟩) := by
          intro l
          induction l with
          | zero =>
            intro p q wp hlen hp hq
            cases wp with
            | nil => exact SimpleGraph.Reachable.refl _
            | cons _ _ => simp at hlen
          | succ l ihl =>
            intro p q wp hlen hp hq
            cases wp with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons p m q hpm rest =>
              have hrest_le : rest.length ≤ l := Nat.le_of_succ_le_succ hlen
              by_cases hm : m ∈ Sᶜ
              · exact (SimpleGraph.Adj.reachable (Or.inl (show G.Adj _ _ by simpa [induceFin] using hpm))).trans
                  (ihl rest hrest_le hm hq)
              · have hmS : m ∈ S := by simpa using hm
                have hp_xu := hnb_S m hmS p hp hpm.symm
                obtain ⟨r, hr, w', hr_xu, hw'_le⟩ := hfirst_exit rest hmS hq
                have hreach_pr : G'.Reachable (Sᶜ.equivFin ⟨p, hp⟩) (Sᶜ.equivFin ⟨r, hr⟩) := by
                  rcases hp_xu with hpE | hpE <;> rcases hr_xu with hrE | hrE
                  · have h1 : Sᶜ.equivFin ⟨p, hp⟩ = x' := by simp [x', hpE]
                    have h2 : Sᶜ.equivFin ⟨r, hr⟩ = x' := by simp [x', hrE]
                    rw [h1, h2]
                  · have h1 : Sᶜ.equivFin ⟨p, hp⟩ = x' := by simp [x', hpE]
                    have h2 : Sᶜ.equivFin ⟨r, hr⟩ = u2' := by simp [u2', hrE]
                    rw [h1, h2]; exact SimpleGraph.Adj.reachable hbr
                  · have h1 : Sᶜ.equivFin ⟨p, hp⟩ = u2' := by simp [u2', hpE]
                    have h2 : Sᶜ.equivFin ⟨r, hr⟩ = x' := by simp [x', hrE]
                    rw [h1, h2]; exact SimpleGraph.Adj.reachable hbr.symm
                  · have h1 : Sᶜ.equivFin ⟨p, hp⟩ = u2' := by simp [u2', hpE]
                    have h2 : Sᶜ.equivFin ⟨r, hr⟩ = u2' := by simp [u2', hrE]
                    rw [h1, h2]
                exact hreach_pr.trans (ihl w' (hw'_le.trans hrest_le) hr hq)
        obtain ⟨wp⟩ := hconn.preconnected (Sᶜ.equivFin.symm a).1 (Sᶜ.equivFin.symm b).1
        have hr := hstep_walk wp.length wp le_rfl (Sᶜ.equivFin.symm a).2 (Sᶜ.equivFin.symm b).2
        simpa using hr
      have hlam_le1 : numDiffComps G' ≤ 1 := numDiffComps_le_one_of_connected hconn' x'
      have hedges_G' : G'.edgeFinset.card = (innerEdges G Sᶜ).card + 1 := by
        have hnot_in : s(x', u2') ∉ (induceFin G Sᶜ).edgeFinset := fun hm =>
          hno_xu2 (by simpa [x', u2', induceFin] using mem_edgeFinset_adj.mp hm)
        have hset : G'.edgeFinset = insert s(x', u2') (induceFin G Sᶜ).edgeFinset := by
          ext e; simp only [Finset.mem_insert]
          induction e using Sym2.ind with | h a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset, Sym2.eq_iff]
          show (induceFin G Sᶜ).Adj a b ∨ (a = x' ∧ b = u2') ∨ (a = u2' ∧ b = x') ↔
            ((a = x' ∧ b = u2') ∨ (a = u2' ∧ b = x')) ∨ (induceFin G Sᶜ).Adj a b
          exact ⟨fun h => by rcases h with h | h | h; exact Or.inr h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h),
                 fun h => by rcases h with (h | h) | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩
        rw [hset, Finset.card_insert_of_notMem hnot_in, induceFin_edge_card]
      have hS_edges : (innerEdges G S).card + (cutEdges G S).card = 3 := by
        have h1 := sum_degree_eq_two_inner_add_cut G S
        have hdv : G.degree v = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNv, Finset.card_pair hnu1]
        have hdu1 : G.degree u₁ = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu1, Finset.card_pair hvx]
        have hs : ∑ z ∈ S, G.degree z = 4 := by simp [S, hv_ne_u1, hdv, hdu1]
        have hcut_in : (cutEdges G S).card = 2 := by
          have heq : cutEdges G S = {s(v, u₂), s(u₁, x)} := by
            ext e; simp only [mem_cutEdges, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨heG, a, ha, b, hbN, rfl⟩
              have hadj := mem_edgeFinset_adj.mp heG
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with haE | haE
              · rw [haE] at hadj
                have hb' : b ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
                rcases hb' with hbE | hbE
                · exact absurd (by rw [hbE]; simp [S]) hbN
                · left; rw [haE, hbE]
              · rw [haE] at hadj
                have hb' : b ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ b).mpr hadj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
                rcases hb' with hbE | hbE
                · exact absurd (by rw [hbE]; simp [S]) hbN
                · right; rw [haE, hbE]
            · rintro (rfl | rfl)
              · exact ⟨mem_edgeFinset_adj.mpr hv_u2, v, by simp [S], u₂, Finset.mem_compl.mp hu2C, rfl⟩
              · exact ⟨mem_edgeFinset_adj.mpr hu1_x, u₁, by simp [S], x, Finset.mem_compl.mp hxC, rfl⟩
          rw [heq, Finset.card_pair (fun h => by
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hv_ne_u1 h1
            · exact hnu1 h2.symm)]
        omega
      have hsplit := edgeFinset_card_split G S
      have halpha : indepNum G' + 1 ≤ indepNum G := by
        obtain ⟨J, hJ, hJc⟩ := exists_maxIndep G'
        let I' : Finset (Fin n) := J.image fun i => (Sᶜ.equivFin.symm i).1
        have hI'sub : I' ⊆ Sᶜ := fun z hz => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact (Sᶜ.equivFin.symm i).2
        have hI'ind : IsIndep G I' := fun a ha b hb hadj => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
          exact hJ i hi j hj (Or.inl hadj)
        have hI'c : I'.card = indepNum G' :=
          (Finset.card_image_of_injective _ fun _ _ h => Sᶜ.equivFin.symm.injective (Subtype.ext h)).trans hJc
        by_cases hxI : x ∈ I'
        · have hu2N : u₂ ∉ I' := fun hu2I => by
            obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hxI
            obtain ⟨j, hj, hju⟩ := Finset.mem_image.mp hu2I
            have hi' : i = x' := Sᶜ.equivFin.symm.injective (Subtype.ext (by simpa [x'] using hix))
            have hj' : j = u2' := Sᶜ.equivFin.symm.injective (Subtype.ext (by simpa [u2'] using hju))
            exact hJ i hi j hj (by rw [hi', hj']; exact Or.inr (Or.inl ⟨rfl, rfl⟩))
          have hvN : v ∉ I' := fun hm => (Finset.mem_compl.mp (hI'sub hm)) (by simp [S])
          have hcard_ins : (insert v I').card = indepNum G' + 1 := by rw [Finset.card_insert_of_notMem hvN, hI'c]
          rw [← hcard_ins]
          refine card_le_indepNum fun a ha b hb hadj => ?_
          simp only [Finset.mem_insert] at ha hb
          rcases ha with haE | ha <;> rcases hb with hbE | hb
          · rw [haE, hbE] at hadj; exact G.loopless.irrefl _ hadj
          · rw [haE] at hadj
            have hb' : b ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
            rcases hb' with hbE | hbE
            · exact (Finset.mem_compl.mp (hI'sub hb)) (by rw [hbE]; simp [S])
            · exact hu2N (hbE ▸ hb)
          · rw [hbE] at hadj
            have ha' : a ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v a).mpr hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
            rcases ha' with haE | haE
            · exact (Finset.mem_compl.mp (hI'sub ha)) (by rw [haE]; simp [S])
            · exact hu2N (haE ▸ ha)
          · exact hI'ind a ha b hb hadj
        · have hu1N : u₁ ∉ I' := fun hm => (Finset.mem_compl.mp (hI'sub hm)) (by simp [S])
          have hcard_ins : (insert u₁ I').card = indepNum G' + 1 := by rw [Finset.card_insert_of_notMem hu1N, hI'c]
          rw [← hcard_ins]
          refine card_le_indepNum fun a ha b hb hadj => ?_
          simp only [Finset.mem_insert] at ha hb
          rcases ha with haE | ha <;> rcases hb with hbE | hb
          · rw [haE, hbE] at hadj; exact G.loopless.irrefl _ hadj
          · rw [haE] at hadj
            have hb' : b ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ b).mpr hadj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
            rcases hb' with hbE | hbE
            · exact (Finset.mem_compl.mp (hI'sub hb)) (by rw [hbE]; simp [S])
            · exact hxI (hbE ▸ hb)
          · rw [hbE] at hadj
            have ha' : a ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ a).mpr hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
            rcases ha' with haE | haE
            · exact (Finset.mem_compl.mp (hI'sub ha)) (by rw [haE]; simp [S])
            · exact hxI (haE ▸ ha)
          · exact hI'ind a ha b hb hadj
      have hIH := ih Sᶜ.card (by omega) G' htf' (fun a => by convert hdeg' a)
      have hIH' : 4 * Sᶜ.card ≤ 7 * indepNum G' + G'.edgeFinset.card + numDiffComps G' := by
        convert hIH
      omega

/-- Helper for Step 6b (`d(v)=2, d(u₁)=2, d(u₂)=3`). -/
private noncomputable def attachVFin_iso_of_three_cut {n : ℕ} (G : SimpleGraph (Fin n))
    (KV : Finset (Fin n)) (v u₁ u₂ x y₁ y₂ : Fin n)
    (hxK : x ∈ KV) (hy1K : y₁ ∈ KV) (hy2K : y₂ ∈ KV)
    (hvN : v ∉ KV) (hu1N : u₁ ∉ KV) (hu2N : u₂ ∉ KV)
    (hcover : ∀ z : Fin n, z ∈ KV ∨ z = v ∨ z = u₁ ∨ z = u₂)
    (hv_ne_u1 : v ≠ u₁) (hv_ne_u2 : v ≠ u₂) (hnu1 : u₁ ≠ u₂)
    (hv_u1 : G.Adj v u₁) (hv_u2 : G.Adj v u₂) (hno_u12 : ¬ G.Adj u₁ u₂)
    (hNv : G.neighborFinset v = {u₁, u₂})
    (hNu1 : G.neighborFinset u₁ = {v, x})
    (hNu2 : G.neighborFinset u₂ = {v, y₁, y₂}) :
    G ≃g attachVFin (induceFin G KV)
      (KV.equivFin ⟨x, hxK⟩) (KV.equivFin ⟨y₁, hy1K⟩) (KV.equivFin ⟨y₂, hy2K⟩) where
  toFun z :=
    if hz : z ∈ KV then finSumFinEquiv (Sum.inl (KV.equivFin ⟨z, hz⟩))
    else if z = v then finSumFinEquiv (Sum.inr 0)
    else if z = u₁ then finSumFinEquiv (Sum.inr 1)
    else finSumFinEquiv (Sum.inr 2)
  invFun k :=
    match finSumFinEquiv.symm k with
    | Sum.inl i => (KV.equivFin.symm i).1
    | Sum.inr 0 => v
    | Sum.inr 1 => u₁
    | Sum.inr 2 => u₂
  left_inv z := by
    rcases hcover z with hz | rfl | rfl | rfl
    · simp [hz]
    · simp [hvN]
    · simp [hu1N, hv_ne_u1.symm]
    · simp [hu2N, hv_ne_u2.symm, hnu1.symm]
  right_inv k := by
    rw [← finSumFinEquiv.apply_symm_apply k]
    cases finSumFinEquiv.symm k with
    | inl i => simp [(KV.equivFin.symm i).2]
    | inr p => fin_cases p <;> simp [hvN, hu1N, hu2N, hv_ne_u1.symm, hv_ne_u2.symm, hnu1.symm]
  map_rel_iff' := fun {a b} => by
    have hu1_x : G.Adj u₁ x := (SimpleGraph.mem_neighborFinset G u₁ x).mp (hNu1 ▸ by simp)
    have hu2_y1 : G.Adj u₂ y₁ := (SimpleGraph.mem_neighborFinset G u₂ y₁).mp (hNu2 ▸ by simp)
    have hu2_y2 : G.Adj u₂ y₂ := (SimpleGraph.mem_neighborFinset G u₂ y₂).mp (hNu2 ▸ by simp)
    have hnb_v : ∀ z ∈ KV, ¬ G.Adj z v := fun z hz h => by
      have : z ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v z).mpr h.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hzE | hzE <;> [exact hu1N (hzE ▸ hz); exact hu2N (hzE ▸ hz)]
    have hnb_u1 : ∀ z ∈ KV, G.Adj z u₁ ↔ z = x := fun z hz =>
      ⟨fun h => by
        have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr h.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with hzE | hzE <;> [exact absurd (hzE ▸ hz) hvN; exact hzE],
       fun h => h ▸ hu1_x.symm⟩
    have hnb_u2 : ∀ z ∈ KV, G.Adj z u₂ ↔ z = y₁ ∨ z = y₂ := fun z hz =>
      ⟨fun h => by
        have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr h.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with hzE | hzE | hzE <;>
          [exact absurd (hzE ▸ hz) hvN; exact Or.inl hzE; exact Or.inr hzE],
       fun h => by rcases h with h | h <;> [exact h ▸ hu2_y1.symm; exact h ▸ hu2_y2.symm]⟩
    show (attachVFin (induceFin G KV) _ _ _).Adj
        (if ha : a ∈ KV then finSumFinEquiv (Sum.inl (KV.equivFin ⟨a, ha⟩))
         else if a = v then finSumFinEquiv (Sum.inr 0)
         else if a = u₁ then finSumFinEquiv (Sum.inr 1)
         else finSumFinEquiv (Sum.inr 2))
        (if hb : b ∈ KV then finSumFinEquiv (Sum.inl (KV.equivFin ⟨b, hb⟩))
         else if b = v then finSumFinEquiv (Sum.inr 0)
         else if b = u₁ then finSumFinEquiv (Sum.inr 1)
         else finSumFinEquiv (Sum.inr 2)) ↔ G.Adj a b
    dsimp only [attachVFin]
    rcases hcover a with ha | haE | haE | haE <;> rcases hcover b with hb | hbE | hbE | hbE
    · rw [dite_eq_left ha, dite_eq_left hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      show G.Adj (KV.equivFin.symm (KV.equivFin ⟨a, ha⟩)).1
          (KV.equivFin.symm (KV.equivFin ⟨b, hb⟩)).1 ↔ G.Adj a b
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    · rw [hbE, dite_eq_left ha, dite_eq_right hvN, ite_eq_left rfl,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [Fin.isValue, Fin.reduceEq, false_and, or_self]
      exact ⟨False.elim, hnb_v a ha⟩
    · rw [hbE, dite_eq_left ha, dite_eq_right hu1N, ite_eq_right hv_ne_u1.symm, ite_eq_left rfl,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [Fin.isValue, Fin.reduceEq, false_and, true_and, or_false,
        KV.equivFin.injective.eq_iff, Subtype.ext_iff]
      exact (hnb_u1 a ha).symm
    · rw [hbE, dite_eq_left ha, dite_eq_right hu2N, ite_eq_right hv_ne_u2.symm, ite_eq_right hnu1.symm,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [Fin.isValue, Fin.reduceEq, false_and, true_and, false_or,
        KV.equivFin.injective.eq_iff, Subtype.ext_iff]
      exact (hnb_u2 a ha).symm
    · rw [haE, dite_eq_right hvN, ite_eq_left rfl, dite_eq_left hb,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [Fin.isValue, Fin.reduceEq, false_and, or_self]
      exact ⟨False.elim, fun h => hnb_v b hb h.symm⟩
    · rw [haE, hbE]; simp [hvN]
    · rw [haE, hbE]; simp [hvN, hu1N, hv_ne_u1.symm, hv_u1]
    · rw [haE, hbE]; simp [hvN, hu2N, hv_ne_u2.symm, hnu1.symm, hv_u2]
    · rw [haE, dite_eq_right hu1N, ite_eq_right hv_ne_u1.symm, ite_eq_left rfl, dite_eq_left hb,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [Fin.isValue, Fin.reduceEq, false_and, true_and, or_false,
        KV.equivFin.injective.eq_iff, Subtype.ext_iff]
      exact ⟨fun h => ((hnb_u1 b hb).mpr h).symm, fun h => (hnb_u1 b hb).mp h.symm⟩
    · rw [haE, hbE]; simp [hvN, hu1N, hv_ne_u1.symm, hv_u1.symm]
    · rw [haE, hbE]; simp [hu1N, hv_ne_u1.symm]
    · rw [haE, hbE]; simp [hu1N, hu2N, hv_ne_u1.symm, hv_ne_u2.symm, hnu1.symm, hno_u12]
    · rw [haE, dite_eq_right hu2N, ite_eq_right hv_ne_u2.symm, ite_eq_right hnu1.symm, dite_eq_left hb,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [Fin.isValue, Fin.reduceEq, false_and, true_and, false_or,
        KV.equivFin.injective.eq_iff, Subtype.ext_iff]
      exact ⟨fun h => ((hnb_u2 b hb).mpr h).symm, fun h => (hnb_u2 b hb).mp h.symm⟩
    · rw [haE, hbE]; simp [hvN, hu2N, hv_ne_u2.symm, hnu1.symm, hv_u2.symm]
    · rw [haE, hbE]; simp [hu1N, hu2N, hv_ne_u1.symm, hv_ne_u2.symm, hnu1.symm, show ¬ G.Adj u₂ u₁ from fun h => hno_u12 h.symm]
    · rw [haE, hbE]; simp [hu2N, hv_ne_u2.symm, hnu1.symm]

private lemma ht_deg2_23_g2_case {n : ℕ} {G : SimpleGraph (Fin n)}
    (htf : G.CliqueFree 3) (hdeg : ∀ v : Fin n, 2 ≤ G.degree v ∧ G.degree v ≤ 3)
    (v u₁ u₂ x y₁ y₂ : Fin n) (S : Finset (Fin n)) (hS : S = {v, u₁, u₂}) (hScard : S.card = 3)
    (_hv_ne_u1 : v ≠ u₁) (hv_ne_u2 : v ≠ u₂) (hnu1 : u₁ ≠ u₂)
    (hv_u1 : G.Adj v u₁) (hv_u2 : G.Adj v u₂) (hno_u12 : ¬ G.Adj u₁ u₂)
    (K : (induceFin G Sᶜ).ConnectedComponent)
    (hDKV : IsDifficult (induceFin G (compSet G Sᶜ K)))
    (hcut2 : (cutEdges G (compSet G Sᶜ K)).card = 2)
    (hK_deg2 : ∀ w (hw : w ∈ compSet G Sᶜ K), w = x ∨ w = y₁ ∨ w = y₂ →
      (induceFin G (compSet G Sᶜ K)).degree ((compSet G Sᶜ K).equivFin ⟨w, hw⟩) = 2)
    (hlam_R_zero : ∀ (u_keep u_del w_out : Fin n) (R : Finset (Fin n)),
      R = (Sᶜ \ compSet G Sᶜ K) ∪ {u_keep} → u_keep ∈ S → u_del ∈ S → u_keep ≠ u_del →
      (∀ z ∈ R, z ≠ u_keep → G.Adj u_keep z → z = w_out) →
      w_out ∈ Sᶜ \ compSet G Sᶜ K →
      (∀ z ∈ Sᶜ \ compSet G Sᶜ K, ∀ s ∈ S, G.Adj z s → s = u_keep ∧ z = w_out) →
      numDiffComps (induceFin G R) = 0)
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ v, H.degree v ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H)
    (u_ind u_keep w_out : Fin n) (T_K : Finset (Fin n))
    (huI : u_ind ∈ S) (huK : u_keep ∈ S) (hne_IK : u_ind ≠ u_keep)
    (huIv : u_ind ≠ v) (huKv : u_keep ≠ v)
    (hTKsub : T_K ⊆ compSet G Sᶜ K) (hTKcard : T_K.card ≤ 2)
    (hTKm : ∀ t ∈ T_K, t = x ∨ t = y₁ ∨ t = y₂)
    (hN_IK : ∀ z ∈ compSet G Sᶜ K, G.Adj u_ind z → z ∈ T_K)
    (hno_I : ∀ z ∈ Sᶜ \ compSet G Sᶜ K, ¬ G.Adj u_ind z)
    (hno_K : ∀ z ∈ Sᶜ \ compSet G Sᶜ K, z ≠ w_out → ¬ G.Adj u_keep z)
    (hw_in : w_out ∈ Sᶜ \ compSet G Sᶜ K)
    (hcutR : ∀ z ∈ Sᶜ \ compSet G Sᶜ K, ∀ s ∈ S, G.Adj z s → s = u_keep ∧ z = w_out)
    (hN_keep : ∀ z ∈ compSet G Sᶜ K, G.Adj u_keep z → z ∈ T_K) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  let KV := compSet G Sᶜ K
  let R : Finset (Fin n) := (Sᶜ \ KV) ∪ {u_keep}
  have hlamR := hlam_R_zero u_keep u_ind w_out R rfl huK huI hne_IK.symm
    (fun z hz hne hadj => by
      have hz' : z ∈ Sᶜ \ KV := by
        rcases Finset.mem_union.mp hz with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.mp h) hne
      by_contra hne_w; exact hno_K z hz' hne_w hadj)
    hw_in hcutR
  have hRcard_lt : R.card < n := by
    have : v ∉ R := fun hm => by
      rcases Finset.mem_union.mp hm with h | h
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp h).1) (hS ▸ by simp)
      · exact huKv (Finset.mem_singleton.mp h).symm
    have hsub_e : R ⊆ Finset.univ.erase v := fun z hz => Finset.mem_erase.mpr ⟨fun h => this (h ▸ hz), Finset.mem_univ _⟩
    exact (Finset.card_le_card hsub_e).trans_lt (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; have := (hdeg v).1; omega)
  have hIH_R := ih R.card hRcard_lt (induceFin G R)
    (induceFin_cliqueFree R htf) (fun i => (induceFin_degree_le R i).trans (hdeg _).2)
  rw [hlamR, induceFin_edge_card] at hIH_R
  obtain ⟨IK, hIKsub, hIKdisj, hIKind, hIKcard⟩ := diff_set_delete_two_deg2 G KV T_K hDKV hTKsub hTKcard
    (fun t ht => hK_deg2 t (hTKsub ht) (hTKm t ht))
  obtain ⟨IR, hIRsub, hIRind, hIRcard⟩ := indep_of_induceFin (G := G) R
  have hdisj_KR : Disjoint IK IR := Finset.disjoint_left.mpr fun z h1 h2 => by
    have hzK := hIKsub h1; have hzR := hIRsub h2
    rcases Finset.mem_union.mp hzR with h | h
    · exact (Finset.mem_sdiff.mp h).2 hzK
    · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K hzK)) ((Finset.mem_singleton.mp h) ▸ huK)
  have huI_not : u_ind ∉ IK ∪ IR := fun hm => by
    rcases Finset.mem_union.mp hm with h | h
    · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K (hIKsub h))) huI
    · rcases Finset.mem_union.mp (hIRsub h) with h' | h'
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp h').1) huI
      · exact hne_IK (Finset.mem_singleton.mp h')
  have hI_ind : IsIndep G (insert u_ind (IK ∪ IR)) := fun a ha b hb hadj => by
    have hno_edge_IK : ∀ z ∈ IK, ¬ G.Adj u_ind z := fun z hz h =>
      Finset.disjoint_left.mp hIKdisj hz (hN_IK z (hIKsub hz) h)
    have hno_edge_IR : ∀ z ∈ IR, ¬ G.Adj u_ind z := fun z hz h => by
      have hzR := hIRsub hz
      rcases Finset.mem_union.mp hzR with h' | h'
      · exact hno_I z h' h
      · rw [Finset.mem_singleton.mp h'] at h
        have : (u_ind = u₁ ∧ u_keep = u₂) ∨ (u_ind = u₂ ∧ u_keep = u₁) := by
          have h1 : u_ind ∈ S := huI; have h2 : u_keep ∈ S := huK
          rw [hS] at h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 | h1
          · exact absurd h1 huIv
          · rcases h2 with h2 | h2 | h2
            · exact absurd h2 huKv
            · exact absurd (h1.trans h2.symm) hne_IK
            · exact Or.inl ⟨h1, h2⟩
          · rcases h2 with h2 | h2 | h2
            · exact absurd h2 huKv
            · exact Or.inr ⟨h1, h2⟩
            · exact absurd (h1.trans h2.symm) hne_IK
        rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at h; exact hno_u12 h
        · rw [h1, h2] at h; exact hno_u12 h.symm
    have hno_KR : ∀ x1 ∈ IK, ∀ x2 ∈ IR, ¬ G.Adj x1 x2 := fun x1 hx1 x2 hx2 h => by
      have hx2R := hIRsub hx2
      rcases Finset.mem_union.mp hx2R with h' | h'
      · exact compSet_no_adj_other G Sᶜ K (hIKsub hx1) (Finset.mem_sdiff.mp h').1 (Finset.mem_sdiff.mp h').2 h
      · rw [Finset.mem_singleton.mp h'] at h
        exact Finset.disjoint_left.mp hIKdisj hx1 (hN_keep x1 (hIKsub hx1) h.symm)
    simp only [Finset.mem_insert] at ha hb
    rcases ha with haE | ha <;> rcases hb with hbE | hb
    · rw [haE, hbE] at hadj; exact G.loopless.irrefl _ hadj
    · rw [haE] at hadj
      rcases Finset.mem_union.mp hb with hb | hb
      · exact hno_edge_IK b hb hadj
      · exact hno_edge_IR b hb hadj
    · rw [hbE] at hadj
      rcases Finset.mem_union.mp ha with ha | ha
      · exact hno_edge_IK a ha hadj.symm
      · exact hno_edge_IR a ha hadj.symm
    · rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · exact hIKind a ha b hb hadj
      · exact hno_KR a ha b hb hadj
      · exact hno_KR b hb a ha hadj.symm
      · exact hIRind a ha b hb hadj
  have halpha : 1 + indepNum (induceFin G KV) + indepNum (induceFin G R) ≤ indepNum G := by
    have hc : (insert u_ind (IK ∪ IR)).card = 1 + indepNum (induceFin G KV) + indepNum (induceFin G R) := by
      rw [Finset.card_insert_of_notMem huI_not, Finset.card_union_of_disjoint hdisj_KR, hIKcard, hIRcard]; omega
    rw [← hc]; exact card_le_indepNum hI_ind
  have hn_eq : KV.card + R.card + 2 = n := by
    have hdisj_RS : Disjoint (Sᶜ \ KV) {u_keep} := Finset.disjoint_left.mpr fun z h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_sdiff.mp h1).1) ((Finset.mem_singleton.mp h2) ▸ huK)
    have hRc : R.card = (Sᶜ \ KV).card + 1 := by
      show ((Sᶜ \ KV) ∪ {u_keep}).card = _; rw [Finset.card_union_of_disjoint hdisj_RS, Finset.card_singleton]
    have hsplit_c : KV.card + (Sᶜ \ KV).card = Sᶜ.card := by
      have h := Finset.card_sdiff_add_card_eq_card (compSet_subset G Sᶜ K)
      change (Sᶜ \ KV).card + KV.card = Sᶜ.card at h; omega
    have hSC : Sᶜ.card + 3 = n := by
      have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
    omega
  have hm_ge : (innerEdges G KV).card + (innerEdges G R).card + 4 ≤ G.edgeFinset.card := by
    have hd_KR : Disjoint (innerEdges G KV) (innerEdges G R) := Finset.disjoint_left.mpr fun e h1 h2 => by
      induction e using Sym2.ind with | h a _ =>
      have haK := (mem_innerEdges.mp h1).2 a (Sym2.mem_mk_left _ _)
      have haR := (mem_innerEdges.mp h2).2 a (Sym2.mem_mk_left _ _)
      rcases Finset.mem_union.mp haR with h | h
      · exact (Finset.mem_sdiff.mp h).2 haK
      · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K haK)) ((Finset.mem_singleton.mp h) ▸ huK)
    have hd_KC : Disjoint (innerEdges G KV ∪ innerEdges G R) (cutEdges G KV) :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨_, a, haK, b, hbN, rfl⟩ := mem_cutEdges.mp h2
        rcases Finset.mem_union.mp h1 with h | h
        · exact hbN ((mem_innerEdges.mp h).2 b (Sym2.mem_mk_right _ _))
        · have haR := (mem_innerEdges.mp h).2 a (Sym2.mem_mk_left _ _)
          rcases Finset.mem_union.mp haR with hr | hr
          · exact (Finset.mem_sdiff.mp hr).2 haK
          · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K haK)) ((Finset.mem_singleton.mp hr) ▸ huK)
    have hVsub : ({s(v, u₁), s(v, u₂)} : Finset (Sym2 (Fin n))) ⊆ G.edgeFinset := fun e he => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> [exact mem_edgeFinset_adj.mpr hv_u1; exact mem_edgeFinset_adj.mpr hv_u2]
    have hd_V : Disjoint (innerEdges G KV ∪ innerEdges G R ∪ cutEdges G KV) {s(v, u₁), s(v, u₂)} :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have hv_in : v ∈ e := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl <;> exact Sym2.mem_mk_left _ _
        rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_union.mp h1 with h | h
          · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K ((mem_innerEdges.mp h).2 v hv_in))) (hS ▸ by simp)
          · have hvR := (mem_innerEdges.mp h).2 v hv_in
            rcases Finset.mem_union.mp hvR with hr | hr
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hr).1) (hS ▸ by simp)
            · exact huKv (Finset.mem_singleton.mp hr).symm
        · obtain ⟨_, a, haK, b, _, heq⟩ := mem_cutEdges.mp h1
          have : v = a ∨ v = b := Sym2.mem_iff.mp (heq ▸ hv_in)
          rcases this with hvE | hvE
          · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K (hvE ▸ haK))) (hS ▸ by simp)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h2 | h2
            · rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K haK)) (ha1 ▸ hS ▸ by simp)
            · rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K haK)) (ha1 ▸ hS ▸ by simp)
    have hsub_all : innerEdges G KV ∪ innerEdges G R ∪ cutEdges G KV ∪ {s(v, u₁), s(v, u₂)} ⊆ G.edgeFinset :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset
        (fun _ h => (mem_innerEdges.mp h).1) (fun _ h => (mem_innerEdges.mp h).1))
        (fun _ h => (mem_cutEdges.mp h).1)) hVsub
    have hne_vu : s(v, u₁) ≠ s(v, u₂) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hnu1 h2
      · exact hv_ne_u2 h1
    have hcard := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint hd_V, Finset.card_union_of_disjoint hd_KC,
      Finset.card_union_of_disjoint hd_KR, hcut2, Finset.card_pair hne_vu] at hcard
    omega
  have hKeq := hDKV.basic_props.2.2.2.2.1; rw [induceFin_edge_card] at hKeq
  change 4 * KV.card = 7 * indepNum (induceFin G KV) + (innerEdges G KV).card + 1 at hKeq
  have : 4 * n = 4 * KV.card + 4 * R.card + 8 := by omega
  omega

private lemma ht_step_deg2_23 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (htf : G.CliqueFree 3)
    (hdeg : ∀ v : Fin n, 2 ≤ G.degree v ∧ G.degree v ≤ 3)
    (hnotD : ¬ IsDifficult G)
    (hno_bridge : ∀ KV : Finset (Fin n), IsDifficult (induceFin G KV) → 2 ≤ (cutEdges G KV).card)
    (v u₁ u₂ x y₁ y₂ : Fin n)
    (hnu1 : u₁ ≠ u₂) (hy12 : y₁ ≠ y₂) (hdu2 : G.degree u₂ = 3)
    (hNv : G.neighborFinset v = {u₁, u₂})
    (hNu1 : G.neighborFinset u₁ = {v, x})
    (hNu2 : G.neighborFinset u₂ = {v, y₁, y₂})
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ v, H.degree v ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  have hv_u1 : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp (hNv ▸ by simp)
  have hv_u2 : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp (hNv ▸ by simp)
  have hu1_x : G.Adj u₁ x := (SimpleGraph.mem_neighborFinset G u₁ x).mp (hNu1 ▸ by simp)
  have hu2_y1 : G.Adj u₂ y₁ := (SimpleGraph.mem_neighborFinset G u₂ y₁).mp (hNu2 ▸ by simp)
  have hu2_y2 : G.Adj u₂ y₂ := (SimpleGraph.mem_neighborFinset G u₂ y₂).mp (hNu2 ▸ by simp)
  have hv_ne_u1 := G.ne_of_adj hv_u1
  have hv_ne_u2 := G.ne_of_adj hv_u2
  have hu1_ne_x := G.ne_of_adj hu1_x
  have hu2_ne_y1 := G.ne_of_adj hu2_y1
  have hu2_ne_y2 := G.ne_of_adj hu2_y2
  have hno_u12 : ¬ G.Adj u₁ u₂ := fun h => htf {v, u₁, u₂} (SimpleGraph.is3Clique_iff.mpr ⟨v, u₁, u₂, hv_u1, hv_u2, h, rfl⟩)
  have hno_y12 : ¬ G.Adj y₁ y₂ := fun h => htf {u₂, y₁, y₂} (SimpleGraph.is3Clique_iff.mpr ⟨u₂, y₁, y₂, hu2_y1, hu2_y2, h, rfl⟩)
  have hvx : v ≠ x := by
    intro h; subst h; have h2 : G.degree u₁ = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu1]; simp
    have := (hdeg u₁).1; omega
  have hvy1 : v ≠ y₁ := by
    intro h; subst h; have h2 : G.degree u₂ ≤ 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu2]
      have : ({v, v, y₂} : Finset _) = {v, y₂} := by ext z; simp
      rw [this]; exact Finset.card_le_two
    omega
  have hvy2 : v ≠ y₂ := by
    intro h; subst h; have h2 : G.degree u₂ ≤ 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu2]
      have : ({v, y₁, v} : Finset _) = {v, y₁} := by ext z; simp; tauto
      rw [this]; exact Finset.card_le_two
    omega
  let S : Finset (Fin n) := {v, u₁, u₂}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hv_ne_u1, hv_ne_u2]), Finset.card_pair hnu1]
  have hSC : Sᶜ.card = n - 3 := by
    have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
  have hu2_ne_x : u₂ ≠ x := fun h => hno_u12 (h ▸ hu1_x)
  have hu1_ne_y1 : u₁ ≠ y₁ := fun h => hno_u12 (h ▸ hu2_y1.symm)
  have hu1_ne_y2 : u₁ ≠ y₂ := fun h => hno_u12 (h ▸ hu2_y2.symm)
  have hSC_x : x ∈ Sᶜ := Finset.mem_compl.mpr (by simp [S, hvx.symm, hu1_ne_x.symm, hu2_ne_x.symm])
  have hSC_y1 : y₁ ∈ Sᶜ := Finset.mem_compl.mpr (by simp [S, hvy1.symm, hu1_ne_y1.symm, hu2_ne_y1.symm])
  have hSC_y2 : y₂ ∈ Sᶜ := Finset.mem_compl.mpr (by simp [S, hvy2.symm, hu1_ne_y2.symm, hu2_ne_y2.symm])
  have hcut_eq : cutEdges G S = {s(u₁, x), s(u₂, y₁), s(u₂, y₂)} := by
    ext e; simp only [mem_cutEdges, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨heG, a, ha, b, hbN, rfl⟩
      have hadj := mem_edgeFinset_adj.mp heG
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ha | ha | ha
      · rw [ha] at hadj
        have hb' : b ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
        rcases hb' with hb' | hb' <;> (rw [hb'] at hbN; exact absurd (by simp [S]) hbN)
      · rw [ha] at hadj
        have hb' : b ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ b).mpr hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
        rcases hb' with hb' | hb'
        · rw [hb'] at hbN; exact absurd (by simp [S]) hbN
        · left; rw [ha, hb']
      · rw [ha] at hadj
        have hb' : b ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ b).mpr hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
        rcases hb' with hb' | hb' | hb'
        · rw [hb'] at hbN; exact absurd (by simp [S]) hbN
        · right; left; rw [ha, hb']
        · right; right; rw [ha, hb']
    · rintro (rfl | rfl | rfl)
      · exact ⟨mem_edgeFinset_adj.mpr hu1_x, u₁, by simp [S], x, Finset.mem_compl.mp hSC_x, rfl⟩
      · exact ⟨mem_edgeFinset_adj.mpr hu2_y1, u₂, by simp [S], y₁, Finset.mem_compl.mp hSC_y1, rfl⟩
      · exact ⟨mem_edgeFinset_adj.mpr hu2_y2, u₂, by simp [S], y₂, Finset.mem_compl.mp hSC_y2, rfl⟩
  have hcut_card : (cutEdges G S).card = 3 := by
    rw [hcut_eq]
    have h12 : s(u₁, x) ≠ s(u₂, y₁) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hnu1 h1; exact hu1_ne_y1 h1]
    have h13 : s(u₁, x) ≠ s(u₂, y₂) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hnu1 h1; exact hu1_ne_y2 h1]
    have h23 : s(u₂, y₁) ≠ s(u₂, y₂) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hy12 h2; exact hu2_ne_y2 h1]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hinner : (innerEdges G S).card = 2 := by
    have hsum := sum_degree_eq_two_inner_add_cut G S
    have hdv : G.degree v = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNv, Finset.card_pair hnu1]
    have hdu1 : G.degree u₁ = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu1, Finset.card_pair hvx]
    have hs : ∑ z ∈ S, G.degree z = 7 := by
      change ∑ z ∈ ({v, u₁, u₂} : Finset _), G.degree z = 7
      rw [Finset.sum_insert (by simp [hv_ne_u1, hv_ne_u2]),
        Finset.sum_insert (by simp [hnu1]), Finset.sum_singleton, hdv, hdu1, hdu2]
      norm_num
    omega
  have hsplit := edgeFinset_card_split G S
  have hadd_v : 1 + indepNum (induceFin G Sᶜ) ≤ indepNum G := by
    have := indep_add_finset_disj G {v} Sᶜ
      (Finset.disjoint_left.mpr fun z hz hC => by
        rw [Finset.mem_singleton.mp hz] at hC; exact (Finset.mem_compl.mp hC) (by simp [S]))
      (fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact G.loopless.irrefl _)
      (fun a ha b hb hadj => by
        rw [Finset.mem_singleton.mp ha] at hadj
        have : b ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj
        exact (Finset.mem_compl.mp hb) (by simp [S]; simp at this; tauto))
    simpa using this
  have hIH := ih Sᶜ.card (by omega) (induceFin G Sᶜ)
    (induceFin_cliqueFree Sᶜ htf) (fun i => (induceFin_degree_le Sᶜ i).trans (hdeg _).2)
  rw [induceFin_edge_card] at hIH
  by_cases hlam0 : numDiffComps (induceFin G Sᶜ) = 0
  · rw [hlam0] at hIH; omega
  · have hlam_le1 : numDiffComps (induceFin G Sᶜ) ≤ 1 := by
      have hsum := sum_diff_comp_cuts_le G S
      let D := Finset.univ.filter fun K : (induceFin G Sᶜ).ConnectedComponent =>
        IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))
      have h2 : 2 * D.card ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := by
        calc 2 * D.card = ∑ _K ∈ D, 2 := by simp [mul_comm]
          _ ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := Finset.sum_le_sum fun K hK =>
              hno_bridge (compSet G Sᶜ K) (isDifficult_compSet G Sᶜ K (Finset.mem_filter.mp hK).2)
      have := h2.trans (hsum.trans (le_of_eq hcut_card))
      dsimp only [numDiffComps, D] at *; omega
    have hlam1 : numDiffComps (induceFin G Sᶜ) = 1 := by omega
    obtain ⟨K, hK⟩ := Finset.card_pos.mp (show 0 < numDiffComps (induceFin G Sᶜ) by omega)
    have hDK : IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K)) :=
      (Finset.mem_filter.mp hK).2
    let KV := compSet G Sᶜ K
    have hDKV : IsDifficult (induceFin G KV) := isDifficult_compSet G Sᶜ K hDK
    have hK_cut_ge2 := hno_bridge KV hDKV
    have hK_cut_le3 : (cutEdges G KV).card ≤ 3 :=
      (Finset.card_le_card (cutEdges_compSet_subset G S K)).trans (le_of_eq hcut_card)
    -- Neither `x = y₁` nor `x = y₂` is possible when `hlam1` holds (since `deg_{G'}(x) ≤ 1`)!
    have hnot_xy1 : x ≠ y₁ := fun heq => by
      subst heq
      have hx_not_KV : x ∉ KV := fun hxK => by
        have h1 := induceFin_degree_eq_sub_cut G KV x hxK
        have h2 := (hDKV.basic_props.2.2.2.1 (KV.equivFin ⟨x, hxK⟩)).1
        have h3 := (hdeg x).2
        have hge2 : 2 ≤ (G.neighborFinset x ∩ KVᶜ).card := by
          have : ({u₁, u₂} : Finset _) ⊆ G.neighborFinset x ∩ KVᶜ := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz
            · rw [hz]
              exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x u₁).mpr hu1_x.symm,
                Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])⟩
            · rw [hz]
              exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x u₂).mpr hu2_y1.symm,
                Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])⟩
          exact (Finset.card_pair hnu1).symm.le.trans (Finset.card_le_card this)
        omega
      have hsub1 : cutEdges G KV ⊆ {s(u₂, y₂)} := fun e he => by
        have hm := cutEdges_compSet_subset G S K he
        rw [hcut_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        obtain ⟨_, a, ha, b, _, rfl⟩ := mem_cutEdges.mp he
        rcases hm with heq | heq | heq
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (h1 ▸ ha) (fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]))
          · exact absurd (h1 ▸ ha) hx_not_KV
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (h1 ▸ ha) (fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]))
          · exact absurd (h1 ▸ ha) hx_not_KV
        · exact heq
      have := (Finset.card_le_card hsub1).trans (by rw [Finset.card_singleton]); omega
    have hnot_xy2 : x ≠ y₂ := fun heq => by
      subst heq
      have hx_not_KV : x ∉ KV := fun hxK => by
        have h1 := induceFin_degree_eq_sub_cut G KV x hxK
        have h2 := (hDKV.basic_props.2.2.2.1 (KV.equivFin ⟨x, hxK⟩)).1
        have h3 := (hdeg x).2
        have hge2 : 2 ≤ (G.neighborFinset x ∩ KVᶜ).card := by
          have : ({u₁, u₂} : Finset _) ⊆ G.neighborFinset x ∩ KVᶜ := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz
            · rw [hz]
              exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x u₁).mpr hu1_x.symm,
                Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])⟩
            · rw [hz]
              exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x u₂).mpr hu2_y2.symm,
                Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])⟩
          exact (Finset.card_pair hnu1).symm.le.trans (Finset.card_le_card this)
        omega
      have hsub1 : cutEdges G KV ⊆ {s(u₂, y₁)} := fun e he => by
        have hm := cutEdges_compSet_subset G S K he
        rw [hcut_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        obtain ⟨_, a, ha, b, _, rfl⟩ := mem_cutEdges.mp he
        rcases hm with heq | heq | heq
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (h1 ▸ ha) (fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]))
          · exact absurd (h1 ▸ ha) hx_not_KV
        · exact heq
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (h1 ▸ ha) (fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]))
          · exact absurd (h1 ▸ ha) hx_not_KV
      have := (Finset.card_le_card hsub1).trans (by rw [Finset.card_singleton]); omega
    -- Now `x, y₁, y₂` are pairwise distinct and `cutEdges G KV ⊆ {s(u₁, x), s(u₂, y₁), s(u₂, y₂)}` has size `2` or `3`.
    have hK_deg2 : ∀ w (hw : w ∈ KV), w = x ∨ w = y₁ ∨ w = y₂ →
        (induceFin G KV).degree (KV.equivFin ⟨w, hw⟩) = 2 := fun w hw hwm => by
      have h1 := induceFin_degree_eq_sub_cut G KV w hw
      have h2 := (hDKV.basic_props.2.2.2.1 (KV.equivFin ⟨w, hw⟩)).1
      have h3 := (hdeg w).2
      have hge1 : 1 ≤ (G.neighborFinset w ∩ KVᶜ).card := by
        rcases hwm with hw_e | hw_e | hw_e
        · rw [hw_e]; exact Finset.card_pos.mpr ⟨u₁, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x u₁).mpr hu1_x.symm,
            Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])⟩⟩
        · rw [hw_e]; exact Finset.card_pos.mpr ⟨u₂, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y₁ u₂).mpr hu2_y1.symm,
            Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])⟩⟩
        · rw [hw_e]; exact Finset.card_pos.mpr ⟨u₂, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y₂ u₂).mpr hu2_y2.symm,
            Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])⟩⟩
      omega
    have hmem_KV_of_edge : ∀ (a : Fin n) (ha : a ∈ S) (b : Fin n) (hb : b ∈ Sᶜ),
        s(a, b) ∈ cutEdges G KV → b ∈ KV := fun a ha b _ hm => by
      obtain ⟨_, p, hp, q, _, heq⟩ := mem_cutEdges.mp hm
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
      · exact absurd (compSet_subset G Sᶜ K hp) (by simp [ha])
      · exact hp
    by_cases hcut3 : (cutEdges G KV).card = 3
    · -- All 3 cut edges enter `KV`, so `KV = Sᶜ` and `G ≃g attachVFin (induceFin G KV) x y₁ y₂`!
      have hcut_all : cutEdges G KV = {s(u₁, x), s(u₂, y₁), s(u₂, y₂)} :=
        Finset.eq_of_subset_of_card_le (by rw [← hcut_eq]; exact cutEdges_compSet_subset G S K)
          (by rw [← hcut_eq, hcut_card, hcut3])
      have hxK : x ∈ KV := hmem_KV_of_edge u₁ (by simp [S]) x hSC_x (hcut_all ▸ by simp)
      have hy1K : y₁ ∈ KV := hmem_KV_of_edge u₂ (by simp [S]) y₁ hSC_y1 (hcut_all ▸ by simp)
      have hy2K : y₂ ∈ KV := hmem_KV_of_edge u₂ (by simp [S]) y₂ hSC_y2 (hcut_all ▸ by simp)
      have hKV_eq_SC : KV = Sᶜ := by
        apply Finset.Subset.antisymm (compSet_subset G Sᶜ K)
        intro z hz; by_contra hzNK
        obtain ⟨wp⟩ := hconn.preconnected z v
        have hstep : ∀ {a b : Fin n}, G.Walk a b → a ∈ Sᶜ → a ∉ KV → b ∈ S → False := fun wp' => by
          induction wp' with
          | nil => intro ha _ hb; exact (Finset.mem_compl.mp ha) hb
          | @cons a m _ ham _ ihw =>
            intro ha haNK hb
            by_cases hmS : m ∈ S
            · have hm : s(m, a) ∈ cutEdges G S := mem_cutEdges.mpr
                ⟨mem_edgeFinset_adj.mpr ham.symm, m, hmS, a, Finset.mem_compl.mp ha, rfl⟩
              rw [hcut_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with heq | heq | heq <;> rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact haNK (h2 ▸ hxK)
              · exact (Finset.mem_compl.mp ha) (by rw [h2]; simp [S])
              · exact haNK (h2 ▸ hy1K)
              · exact (Finset.mem_compl.mp ha) (by rw [h2]; simp [S])
              · exact haNK (h2 ▸ hy2K)
              · exact (Finset.mem_compl.mp ha) (by rw [h2]; simp [S])
            · exact ihw (Finset.mem_compl.mpr hmS)
                (fun hmK => compSet_no_adj_other G Sᶜ K hmK ha haNK ham.symm) hb
        exact hstep wp hz hzNK (by simp [S])
      let T : Finset (Fin KV.card) := {KV.equivFin ⟨x, hxK⟩, KV.equivFin ⟨y₁, hy1K⟩, KV.equivFin ⟨y₂, hy2K⟩}
      have hne_1 : KV.equivFin ⟨x, hxK⟩ ≠ KV.equivFin ⟨y₁, hy1K⟩ := fun h => hnot_xy1 (congrArg Subtype.val (KV.equivFin.injective h))
      have hne_2 : KV.equivFin ⟨x, hxK⟩ ≠ KV.equivFin ⟨y₂, hy2K⟩ := fun h => hnot_xy2 (congrArg Subtype.val (KV.equivFin.injective h))
      have hne_3 : KV.equivFin ⟨y₁, hy1K⟩ ≠ KV.equivFin ⟨y₂, hy2K⟩ := fun h => hy12 (congrArg Subtype.val (KV.equivFin.injective h))
      have hTcard : T.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_1, hne_2]), Finset.card_pair hne_3]
      have hTdeg : ∀ i ∈ T, (induceFin G KV).degree i = 2 := fun i hi => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact hK_deg2 x hxK (Or.inl rfl)
        · exact hK_deg2 y₁ hy1K (Or.inr (Or.inl rfl))
        · exact hK_deg2 y₂ hy2K (Or.inr (Or.inr rfl))
      rcases hDKV.delete_three_deg2_or_attach T hTcard hTdeg with ⟨J, hdisj, hind, hJc⟩ | hrep
      · let IK : Finset (Fin n) := J.image fun i => (KV.equivFin.symm i).1
        have hIKsub : IK ⊆ KV := fun z hz => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact (KV.equivFin.symm i).2
        have hIKind : IsIndep G IK := fun a ha b hb hadj => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
          exact hind i hi j hj hadj
        have hno_u : ∀ a ∈ ({u₁, u₂} : Finset (Fin n)), ∀ b ∈ IK, ¬ G.Adj a b := fun a ha b hb hadj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
          rcases ha with haE | haE
          · rw [haE] at hadj
            have : (KV.equivFin.symm i).1 ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ _).mpr hadj
            simp at this; rcases this with hv_e | hx_e
            · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K (KV.equivFin.symm i).2)) (hv_e ▸ by simp [S])
            · have hi_eq : i = KV.equivFin ⟨x, hxK⟩ := KV.equivFin.symm.injective (Subtype.ext (by simpa using hx_e))
              exact Finset.disjoint_left.mp hdisj hi (hi_eq ▸ by simp [T])
          · rw [haE] at hadj
            have : (KV.equivFin.symm i).1 ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ _).mpr hadj
            simp at this; rcases this with hv_e | h1_e | h2_e
            · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K (KV.equivFin.symm i).2)) (hv_e ▸ by simp [S])
            · have hi_eq : i = KV.equivFin ⟨y₁, hy1K⟩ := KV.equivFin.symm.injective (Subtype.ext (by simpa using h1_e))
              exact Finset.disjoint_left.mp hdisj hi (hi_eq ▸ by simp [T])
            · have hi_eq : i = KV.equivFin ⟨y₂, hy2K⟩ := KV.equivFin.symm.injective (Subtype.ext (by simpa using h2_e))
              exact Finset.disjoint_left.mp hdisj hi (hi_eq ▸ by simp [T])
        have halpha : 2 + indepNum (induceFin G KV) ≤ indepNum G := by
          have hd : Disjoint ({u₁, u₂} : Finset _) IK := Finset.disjoint_left.mpr fun z hz hIK => by
            have := compSet_subset G Sᶜ K (hIKsub hIK)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact (Finset.mem_compl.mp this) (by simp [S])
          have hindU : IsIndep G ({u₁, u₂} ∪ IK) := fun a ha b hb hadj => by
            rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
            · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact G.loopless.irrefl _ hadj
              · exact hno_u12 hadj
              · exact hno_u12 hadj.symm
              · exact G.loopless.irrefl _ hadj
            · exact hno_u a ha b hb hadj
            · exact hno_u b hb a ha hadj.symm
            · exact hIKind a ha b hb hadj
          have hcardU : ({u₁, u₂} ∪ IK).card = 2 + indepNum (induceFin G KV) := by
            rw [Finset.card_union_of_disjoint hd, Finset.card_pair hnu1,
              Finset.card_image_of_injective _ fun _ _ h => KV.equivFin.symm.injective (Subtype.ext h), hJc]
          rw [← hcardU]; exact card_le_indepNum hindU
        have hKeq := hDKV.basic_props.2.2.2.2.1
        rw [induceFin_edge_card] at hKeq
        have hinner_eq : (innerEdges G KV).card = (innerEdges G Sᶜ).card := by rw [hKV_eq_SC]
        have hcard_eq : KV.card = Sᶜ.card := by rw [hKV_eq_SC]
        omega
      · have hDA := hrep (KV.equivFin ⟨x, hxK⟩) (KV.equivFin ⟨y₁, hy1K⟩) (KV.equivFin ⟨y₂, hy2K⟩) rfl
          (by simpa [induceFin] using hno_y12)
        obtain ⟨m, H, hH, ⟨eH⟩⟩ := hDA
        let eG := attachVFin_iso_of_three_cut G KV v u₁ u₂ x y₁ y₂ hxK hy1K hy2K
          (fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]))
          (fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]))
          (fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]))
          (fun z => by
            by_cases hz : z ∈ KV
            · exact Or.inl hz
            · have : z ∈ S := by by_contra h; exact hz (hKV_eq_SC.symm ▸ Finset.mem_compl.mpr h)
              exact Or.inr (by simpa [S] using this))
          hv_ne_u1 hv_ne_u2 hnu1 hv_u1 hv_u2 hno_u12 hNv hNu1 hNu2
        exact False.elim (hnotD ⟨m, H, hH, ⟨eG.trans eH⟩⟩)
    · -- `(cutEdges G KV).card = 2`: keep the `u_a` that sends 1 edge to `KV` and 1 to `G₂` on `G₂`'s side!
      have hcut2 : (cutEdges G KV).card = 2 := by omega
      have hsub_cut : cutEdges G KV ⊆ {s(u₁, x), s(u₂, y₁), s(u₂, y₂)} := by
        rw [← hcut_eq]; exact cutEdges_compSet_subset G S K
      have hcases : (x ∉ KV ∧ y₁ ∈ KV ∧ y₂ ∈ KV) ∨ (x ∈ KV ∧ y₁ ∉ KV ∧ y₂ ∈ KV) ∨
          (x ∈ KV ∧ y₁ ∈ KV ∧ y₂ ∉ KV) := by
        by_contra hnone; push Not at hnone
        have h1 : x ∈ KV → (s(u₁, x) : Sym2 (Fin n)) ∈ cutEdges G KV := fun hxK =>
          mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr hu1_x, x, hxK, u₁,
            fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]), Sym2.eq_swap⟩
        have h2 : y₁ ∈ KV → (s(u₂, y₁) : Sym2 (Fin n)) ∈ cutEdges G KV := fun hK' =>
          mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr hu2_y1, y₁, hK', u₂,
            fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]), Sym2.eq_swap⟩
        have h3 : y₂ ∈ KV → (s(u₂, y₂) : Sym2 (Fin n)) ∈ cutEdges G KV := fun hK' =>
          mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr hu2_y2, y₂, hK', u₂,
            fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]), Sym2.eq_swap⟩
        have hm1 : s(u₁, x) ∈ cutEdges G KV → x ∈ KV := fun hm => hmem_KV_of_edge u₁ (by simp [S]) x hSC_x hm
        have hm2 : s(u₂, y₁) ∈ cutEdges G KV → y₁ ∈ KV := fun hm => hmem_KV_of_edge u₂ (by simp [S]) y₁ hSC_y1 hm
        have hm3 : s(u₂, y₂) ∈ cutEdges G KV → y₂ ∈ KV := fun hm => hmem_KV_of_edge u₂ (by simp [S]) y₂ hSC_y2 hm
        by_cases hxK : x ∈ KV <;> by_cases h1K : y₁ ∈ KV <;> by_cases h2K : y₂ ∈ KV
        · have : cutEdges G KV = {s(u₁, x), s(u₂, y₁), s(u₂, y₂)} :=
            Finset.Subset.antisymm hsub_cut (fun e he => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl <;> [exact h1 hxK; exact h2 h1K; exact h3 h2K])
          rw [this, ← hcut_eq, hcut_card] at hcut2; omega
        · exact h2K (hnone.2.2 hxK h1K)
        · exact (hnone.2.1 hxK h1K) h2K
        · have hs1 : cutEdges G KV ⊆ {s(u₁, x)} := fun e he => by
            have := hsub_cut he; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl
            · rfl
            · exact absurd (hm2 he) h1K
            · exact absurd (hm3 he) h2K
          have := (Finset.card_le_card hs1).trans (by rw [Finset.card_singleton]); omega
        · exact absurd h1K (fun h => hnone.1 hxK h h2K)
        · have hs1 : cutEdges G KV ⊆ {s(u₂, y₁)} := fun e he => by
            have := hsub_cut he; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl
            · exact absurd (hm1 he) hxK
            · rfl
            · exact absurd (hm3 he) h2K
          have := (Finset.card_le_card hs1).trans (by rw [Finset.card_singleton]); omega
        · have hs1 : cutEdges G KV ⊆ {s(u₂, y₂)} := fun e he => by
            have := hsub_cut he; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl
            · exact absurd (hm1 he) hxK
            · exact absurd (hm2 he) h1K
            · rfl
          have := (Finset.card_le_card hs1).trans (by rw [Finset.card_singleton]); omega
        · have hs1 : cutEdges G KV = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
            have := hsub_cut he; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · exact hxK (hm1 he)
            · exact h1K (hm2 he)
            · exact h2K (hm3 he)
          rw [hs1, Finset.card_empty] at hcut2; omega
      have hlam_R_zero : ∀ (u_keep u_del w_out : Fin n) (R : Finset (Fin n)),
          R = (Sᶜ \ KV) ∪ {u_keep} → u_keep ∈ S → u_del ∈ S → u_keep ≠ u_del →
          (∀ z ∈ R, z ≠ u_keep → G.Adj u_keep z → z = w_out) →
          w_out ∈ Sᶜ \ KV →
          (∀ z ∈ Sᶜ \ KV, ∀ s ∈ S, G.Adj z s → s = u_keep ∧ z = w_out) →
          numDiffComps (induceFin G R) = 0 := by
        intro u_keep u_del w_out R hReq huK huD hne_ud hnb_uK hw_in hcutR
        by_contra hne0
        obtain ⟨C, hC⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
        have hDC : IsDifficult (induceFin (induceFin G R) (compVerts (induceFin G R) C)) :=
          (Finset.mem_filter.mp hC).2
        have hDCV := isDifficult_compSet G R C hDC
        have hCV_sub := compSet_subset G R C
        have huK_not : u_keep ∉ compSet G R C := fun hm => by
          have hdeg_le : (induceFin G R).degree (R.equivFin ⟨u_keep, hReq ▸ by simp⟩) ≤ 1 := by
            have hsub : (induceFin G R).neighborFinset (R.equivFin ⟨u_keep, hReq ▸ by simp⟩) ⊆
                {R.equivFin ⟨w_out, hReq ▸ Finset.mem_union_left _ hw_in⟩} := fun z hz => by
              have hadj : G.Adj u_keep (R.equivFin.symm z).1 := by
                have := (SimpleGraph.mem_neighborFinset (induceFin G R) _ z).mp hz
                show G.Adj _ _; simpa [induceFin] using this
              have hne : (R.equivFin.symm z).1 ≠ u_keep := (G.ne_of_adj hadj).symm
              have hz_eq := hnb_uK (R.equivFin.symm z).1 (R.equivFin.symm z).2 hne hadj
              simp only [Finset.mem_singleton]
              exact R.equivFin.symm.injective (Subtype.ext (by simpa using hz_eq))
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact (Finset.card_le_card hsub).trans (by simp)
          have h2 := (hDCV.basic_props.2.2.2.1 ((compSet G R C).equivFin ⟨u_keep, hm⟩)).1
          have hle : (induceFin G (compSet G R C)).degree ((compSet G R C).equivFin ⟨u_keep, hm⟩) ≤
              (induceFin G R).degree (R.equivFin ⟨u_keep, hReq ▸ by simp⟩) := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_le_card_of_injOn (fun j => R.equivFin ⟨((compSet G R C).equivFin.symm j).1,
              hCV_sub ((compSet G R C).equivFin.symm j).2⟩) (fun j hj => ?_) (fun j₁ _ j₂ _ heq => ?_)
            · exact (SimpleGraph.mem_neighborFinset (induceFin G R) _ _).mpr (by
                have := (SimpleGraph.mem_neighborFinset (induceFin G (compSet G R C)) _ j).mp hj
                show G.Adj _ _; simpa [induceFin] using this)
            · apply (compSet G R C).equivFin.symm.injective; apply Subtype.ext
              have := congrArg (fun k => (R.equivFin.symm k).1) heq; simpa using this
          omega
        have hcut_le1 : (cutEdges G (compSet G R C)).card ≤ 1 := by
          have hsub1 : cutEdges G (compSet G R C) ⊆ {s(w_out, u_keep)} := fun e he => by
            obtain ⟨heG, a, ha, b, hbN, rfl⟩ := mem_cutEdges.mp he
            have hadj := mem_edgeFinset_adj.mp heG
            have haR : a ∈ R := hCV_sub ha
            have ha_in : a ∈ Sᶜ \ KV := by
              rw [hReq] at haR; rcases Finset.mem_union.mp haR with h | h
              · exact h
              · exact absurd (Finset.mem_singleton.mp h ▸ ha) huK_not
            have hbR : b ∉ R := fun hbR => compSet_no_adj_other G R C ha hbR hbN hadj
            have hbS : b ∈ S := by
              by_contra hbNS
              have hbSC : b ∈ Sᶜ := Finset.mem_compl.mpr hbNS
              by_cases hbK : b ∈ KV
              · exact compSet_no_adj_other G Sᶜ K hbK (Finset.mem_sdiff.mp ha_in).1 (Finset.mem_sdiff.mp ha_in).2 hadj.symm
              · exact hbR (hReq ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hbSC, hbK⟩))
            obtain ⟨rfl, rfl⟩ := hcutR a ha_in b hbS hadj
            simp
          exact (Finset.card_le_card hsub1).trans (by simp)
        have := hno_bridge (compSet G R C) hDCV; omega
      let hG2_helper := ht_deg2_23_g2_case htf hdeg v u₁ u₂ x y₁ y₂ S rfl hScard
        hv_ne_u1 hv_ne_u2 hnu1 hv_u1 hv_u2 hno_u12 K hDKV hcut2 hK_deg2 hlam_R_zero ih
      rcases hcases with ⟨hxN, hy1K, hy2K⟩ | ⟨hxK, hy1N, hy2K⟩ | ⟨hxK, hy1K, hy2N⟩
      · exact hG2_helper u₂ u₁ x {y₁, y₂} (by simp [S]) (by simp [S]) hnu1.symm hv_ne_u2.symm hv_ne_u1.symm
          (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption) Finset.card_le_two
          (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> simp)
          (fun z hz hadj => by
            have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj
            simp at this; rcases this with rfl | rfl | rfl
            · exact absurd (compSet_subset G Sᶜ K hz) (by simp [S])
            · simp
            · simp)
          (fun z hz hadj => by
            have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj
            simp at this; rcases this with rfl | rfl | rfl
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by simp [S])
            · exact (Finset.mem_sdiff.mp hz).2 hy1K
            · exact (Finset.mem_sdiff.mp hz).2 hy2K)
          (fun z hz hne hadj => by
            have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj
            simp at this; rcases this with rfl | rfl
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by simp [S])
            · exact hne rfl)
          (Finset.mem_sdiff.mpr ⟨hSC_x, hxN⟩)
          (fun z hz s hs hadj => by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with hsE | hsE | hsE
            · rw [hsE] at hadj
              have : z ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz2]; simp [S])
            · rw [hsE] at hadj
              have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact ⟨hsE, hz2⟩
            · rw [hsE] at hadj
              have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2 | hz3
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact absurd (hz2 ▸ hy1K) (Finset.mem_sdiff.mp hz).2
              · exact absurd (hz3 ▸ hy2K) (Finset.mem_sdiff.mp hz).2)
          (fun z hz hadj => by
            have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj
            simp at this; rcases this with rfl | rfl
            · exact absurd (compSet_subset G Sᶜ K hz) (by simp [S])
            · exact absurd hz hxN)
      · exact hG2_helper u₁ u₂ y₁ {x, y₂} (by simp [S]) (by simp [S]) hnu1 hv_ne_u1.symm hv_ne_u2.symm
          (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption) Finset.card_le_two
          (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> simp)
          (fun z hz hadj => by
            have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj
            simp at this; rcases this with rfl | rfl
            · exact absurd (compSet_subset G Sᶜ K hz) (by simp [S])
            · simp)
          (fun z hz hadj => by
            have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj
            simp at this; rcases this with rfl | rfl
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by simp [S])
            · exact (Finset.mem_sdiff.mp hz).2 hxK)
          (fun z hz hne hadj => by
            have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj
            simp at this; rcases this with rfl | rfl | rfl
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by simp [S])
            · exact hne rfl
            · exact (Finset.mem_sdiff.mp hz).2 hy2K)
          (Finset.mem_sdiff.mpr ⟨hSC_y1, hy1N⟩)
          (fun z hz s hs hadj => by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with hsE | hsE | hsE
            · rw [hsE] at hadj
              have : z ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz2]; simp [S])
            · rw [hsE] at hadj
              have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact absurd (hz2 ▸ hxK) (Finset.mem_sdiff.mp hz).2
            · rw [hsE] at hadj
              have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2 | hz3
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact ⟨hsE, hz2⟩
              · exact absurd (hz3 ▸ hy2K) (Finset.mem_sdiff.mp hz).2)
          (fun z hz hadj => by
            have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj
            simp at this; rcases this with rfl | rfl | rfl
            · exact absurd (compSet_subset G Sᶜ K hz) (by simp [S])
            · exact absurd hz hy1N
            · simp)
      · exact hG2_helper u₁ u₂ y₂ {x, y₁} (by simp [S]) (by simp [S]) hnu1 hv_ne_u1.symm hv_ne_u2.symm
          (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption) Finset.card_le_two
          (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> simp)
          (fun z hz hadj => by
            have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj
            simp at this; rcases this with rfl | rfl
            · exact absurd (compSet_subset G Sᶜ K hz) (by simp [S])
            · simp)
          (fun z hz hadj => by
            have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj
            simp at this; rcases this with rfl | rfl
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by simp [S])
            · exact (Finset.mem_sdiff.mp hz).2 hxK)
          (fun z hz hne hadj => by
            have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj
            simp at this; rcases this with rfl | rfl | rfl
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by simp [S])
            · exact (Finset.mem_sdiff.mp hz).2 hy1K
            · exact hne rfl)
          (Finset.mem_sdiff.mpr ⟨hSC_y2, hy2N⟩)
          (fun z hz s hs hadj => by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with hsE | hsE | hsE
            · rw [hsE] at hadj
              have : z ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz2]; simp [S])
            · rw [hsE] at hadj
              have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact absurd (hz2 ▸ hxK) (Finset.mem_sdiff.mp hz).2
            · rw [hsE] at hadj
              have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2 | hz3
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact absurd (hz2 ▸ hy1K) (Finset.mem_sdiff.mp hz).2
              · exact ⟨hsE, hz3⟩)
          (fun z hz hadj => by
            have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj
            simp at this; rcases this with rfl | rfl | rfl
            · exact absurd (compSet_subset G Sᶜ K hz) (by simp [S])
            · simp
            · exact absurd hz hy2N)

/-- Helper for Step 6c (`d(v)=2, d(u₁)=3, d(u₂)=3`). -/
private lemma ht_step_deg2_33 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (htf : G.CliqueFree 3)
    (hdeg : ∀ v : Fin n, 2 ≤ G.degree v ∧ G.degree v ≤ 3)
    (hno_bridge : ∀ KV : Finset (Fin n), IsDifficult (induceFin G KV) → 2 ≤ (cutEdges G KV).card)
    (v u₁ u₂ : Fin n) (hnu1 : u₁ ≠ u₂)
    (hNv : G.neighborFinset v = {u₁, u₂})
    (hdu1 : G.degree u₁ = 3) (hdu2 : G.degree u₂ = 3)
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ v, H.degree v ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  have hv_u1 : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp (hNv ▸ by simp)
  have hv_u2 : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp (hNv ▸ by simp)
  have hv_ne_u1 := G.ne_of_adj hv_u1
  have hv_ne_u2 := G.ne_of_adj hv_u2
  have hno_u12 : ¬ G.Adj u₁ u₂ := fun h => htf {v, u₁, u₂} (SimpleGraph.is3Clique_iff.mpr ⟨v, u₁, u₂, hv_u1, hv_u2, h, rfl⟩)
  let S : Finset (Fin n) := {v, u₁, u₂}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hv_ne_u1, hv_ne_u2]), Finset.card_pair hnu1]
  have hSC : Sᶜ.card = n - 3 := by
    have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
  have hinner : (innerEdges G S).card = 2 := by
    have hset : innerEdges G S = {s(v, u₁), s(v, u₂)} := by
      ext e; simp only [mem_innerEdges, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨heG, hall⟩
        induction e using Sym2.ind with | h a b =>
        have ha : a ∈ S := hall a (Sym2.mem_mk_left _ _)
        have hb : b ∈ S := hall b (Sym2.mem_mk_right _ _)
        have hadj := mem_edgeFinset_adj.mp heG
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd hadj (G.loopless.irrefl _)
        · left; rfl
        · right; rfl
        · left; exact Sym2.eq_swap
        · exact absurd hadj (G.loopless.irrefl _)
        · exact absurd hadj hno_u12
        · right; exact Sym2.eq_swap
        · exact absurd hadj.symm hno_u12
        · exact absurd hadj (G.loopless.irrefl _)
      · rintro (rfl | rfl)
        · exact ⟨mem_edgeFinset_adj.mpr hv_u1, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]⟩
        · exact ⟨mem_edgeFinset_adj.mpr hv_u2, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]⟩
    rw [hset, Finset.card_pair fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hnu1 h2; exact hv_ne_u2 h1]]
  have hcut_card : (cutEdges G S).card = 4 := by
    have hsum := sum_degree_eq_two_inner_add_cut G S
    have hdv : G.degree v = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNv, Finset.card_pair hnu1]
    have hs : ∑ z ∈ S, G.degree z = 8 := by
      simp only [S]
      rw [Finset.sum_insert (by simp [hv_ne_u1, hv_ne_u2]),
        Finset.sum_insert (by simp [hnu1]), Finset.sum_singleton, hdv, hdu1, hdu2]
      norm_num
    omega
  have hsplit := edgeFinset_card_split G S
  have hIH := ih Sᶜ.card (by omega) (induceFin G Sᶜ)
    (induceFin_cliqueFree Sᶜ htf) (fun i => (induceFin_degree_le Sᶜ i).trans (hdeg _).2)
  rw [induceFin_edge_card] at hIH
  have hlam_le2 : numDiffComps (induceFin G Sᶜ) ≤ 2 := by
    have hsum := sum_diff_comp_cuts_le G S
    let D := Finset.univ.filter fun K : (induceFin G Sᶜ).ConnectedComponent =>
      IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))
    have h2 : 2 * D.card ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := by
      calc 2 * D.card = ∑ _K ∈ D, 2 := by simp [mul_comm]
        _ ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := Finset.sum_le_sum fun K hK =>
            hno_bridge (compSet G Sᶜ K) (isDifficult_compSet G Sᶜ K (Finset.mem_filter.mp hK).2)
    have := h2.trans (hsum.trans (le_of_eq hcut_card))
    dsimp only [numDiffComps, D] at *; omega
  by_cases hlam_le1 : numDiffComps (induceFin G Sᶜ) ≤ 1
  · have hadd_v : 1 + indepNum (induceFin G Sᶜ) ≤ indepNum G := by
      have h := indep_add_finset_disj G {v} Sᶜ
        (Finset.disjoint_left.mpr fun z hz hC => by
          rw [Finset.mem_singleton.mp hz] at hC; exact (Finset.mem_compl.mp hC) (by simp [S]))
        (fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact G.loopless.irrefl _)
        (fun a ha b hb hadj => by
          rw [Finset.mem_singleton.mp ha] at hadj
          have hb' : b ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
          rcases hb' with hb' | hb' <;> (rw [hb'] at hb; exact (Finset.mem_compl.mp hb) (by simp [S])))
      rw [Finset.card_singleton] at h; exact h
    omega
  · -- `λ' = 2`: `Sᶜ = K₁ ∪ K₂`, each difficult with `|cut| = 2`; take `{u₁, u₂} ∪ I₁ ∪ I₂` (gain `+6`)!
    have hlam2 : numDiffComps (induceFin G Sᶜ) = 2 := by omega
    let D := Finset.univ.filter fun K : (induceFin G Sᶜ).ConnectedComponent =>
      IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))
    obtain ⟨K₁, K₂, hK12, hDeq⟩ := Finset.card_eq_two.mp hlam2
    have hD1 : IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K₁)) :=
      (Finset.mem_filter.mp (show K₁ ∈ D by dsimp only [D]; rw [hDeq]; simp)).2
    have hD2 : IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K₂)) :=
      (Finset.mem_filter.mp (show K₂ ∈ D by dsimp only [D]; rw [hDeq]; simp)).2
    let KV₁ := compSet G Sᶜ K₁
    let KV₂ := compSet G Sᶜ K₂
    obtain ⟨hDK1, hd1_2, _⟩ := diff_comp_cut_props G (fun z => (hdeg z).2) S K₁ hD1
    obtain ⟨hDK2, hd2_2, _⟩ := diff_comp_cut_props G (fun z => (hdeg z).2) S K₂ hD2
    have hsum := sum_diff_comp_cuts_le G S
    have hsum2 : (cutEdges G KV₁).card + (cutEdges G KV₂).card ≤ 4 := by
      change ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card ≤ (cutEdges G S).card at hsum
      have hsp : ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card =
          (cutEdges G KV₁).card + (cutEdges G KV₂).card := by
        rw [show D = {K₁, K₂} from hDeq, Finset.sum_pair hK12]
      rw [hsp, hcut_card] at hsum; exact hsum
    have hc1_ge := hno_bridge KV₁ hDK1
    have hc2_ge := hno_bridge KV₂ hDK2
    have hc1_eq : (cutEdges G KV₁).card = 2 := by omega
    have hc2_eq : (cutEdges G KV₂).card = 2 := by omega
    have hdisj_cuts : ∀ (C₁ C₂ : (induceFin G Sᶜ).ConnectedComponent), C₁ ≠ C₂ →
        Disjoint (cutEdges G (compSet G Sᶜ C₁)) (cutEdges G (compSet G Sᶜ C₂)) :=
      fun C₁ C₂ hne => Finset.disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨_, a₁, ha₁, w₁, _, rfl⟩ := mem_cutEdges.mp h1
        obtain ⟨_, a₂, ha₂, _, _, heq⟩ := mem_cutEdges.mp h2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · exact Finset.disjoint_left.mp (compSet_disjoint G Sᶜ hne) ha₁ ha₂
        · have heS := cutEdges_compSet_subset G S C₁ h1
          obtain ⟨_, p, hpS, q, _, heq'⟩ := mem_cutEdges.mp heS
          rcases Sym2.eq_iff.mp heq' with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ C₁ ha₁)) hpS
          · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ C₂ ha₂)) hpS
    have hno_other : ∀ z ∈ Sᶜ, z ∈ KV₁ ∨ z ∈ KV₂ := fun z hz => by
      by_contra hnone; push Not at hnone
      let Cz := (induceFin G Sᶜ).connectedComponentMk (Sᶜ.equivFin ⟨z, hz⟩)
      have hne1 : Cz ≠ K₁ := fun h => hnone.1 (Finset.mem_image.mpr ⟨Sᶜ.equivFin ⟨z, hz⟩, mem_compVerts.mpr h, by simp⟩)
      have hne2 : Cz ≠ K₂ := fun h => hnone.2 (Finset.mem_image.mpr ⟨Sᶜ.equivFin ⟨z, hz⟩, mem_compVerts.mpr h, by simp⟩)
      have hcut_cz := diff_comp_cut_ge_one_of_connected G hconn S ⟨v, by simp [S]⟩ Cz
      have htot := Finset.card_le_card (Finset.union_subset (cutEdges_compSet_subset G S Cz)
        (Finset.union_subset (cutEdges_compSet_subset G S K₁) (cutEdges_compSet_subset G S K₂)))
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_cuts Cz K₁ hne1, hdisj_cuts Cz K₂ hne2⟩),
        Finset.card_union_of_disjoint (hdisj_cuts K₁ K₂ hK12)] at htot
      dsimp only [KV₁, KV₂] at hc1_eq hc2_eq; omega
    let T₁ : Finset (Fin n) := (G.neighborFinset u₁ ∪ G.neighborFinset u₂) ∩ KV₁
    let T₂ : Finset (Fin n) := (G.neighborFinset u₁ ∪ G.neighborFinset u₂) ∩ KV₂
    have hT_card : ∀ (K : (induceFin G Sᶜ).ConnectedComponent), (cutEdges G (compSet G Sᶜ K)).card = 2 →
        ((G.neighborFinset u₁ ∪ G.neighborFinset u₂) ∩ compSet G Sᶜ K).card ≤ 2 := fun K hKc => by
      let TK := (G.neighborFinset u₁ ∪ G.neighborFinset u₂) ∩ compSet G Sᶜ K
      have hu1N : u₁ ∉ compSet G Sᶜ K := fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])
      have hu2N : u₂ ∉ compSet G Sᶜ K := fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])
      have hsub : TK.image (fun z => if G.Adj u₁ z then s(u₁, z) else s(u₂, z)) ⊆ cutEdges G (compSet G Sᶜ K) := fun e he => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hnb, hzK⟩ := Finset.mem_inter.mp hz
        by_cases h1 : G.Adj u₁ z
        · rw [ite_eq_left h1]
          exact mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr h1, z, hzK, u₁, hu1N, Sym2.eq_swap⟩
        · rw [ite_eq_right h1]
          have h2 : G.Adj u₂ z := by
            rcases Finset.mem_union.mp hnb with h | h
            · exact absurd ((SimpleGraph.mem_neighborFinset G u₁ z).mp h) h1
            · exact (SimpleGraph.mem_neighborFinset G u₂ z).mp h
          exact mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr h2, z, hzK, u₂, hu2N, Sym2.eq_swap⟩
      have hinj : Set.InjOn (fun z => if G.Adj u₁ z then s(u₁, z) else s(u₂, z)) (TK : Set (Fin n)) :=
        fun z₁ hz₁ z₂ hz₂ heq => by
          have hz2K := (Finset.mem_inter.mp (Finset.mem_coe.mp hz₂)).2
          by_cases h1 : G.Adj u₁ z₁ <;> by_cases h2 : G.Adj u₁ z₂ <;> simp only [h1, h2, ite_true, ite_false] at heq
          · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h; exact absurd (h ▸ hz2K) hu1N]
          · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact absurd h hnu1; exact absurd (h ▸ hz2K) hu1N]
          · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact absurd h.symm hnu1; exact absurd (h ▸ hz2K) hu2N]
          · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h; exact absurd (h ▸ hz2K) hu2N]
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (le_of_eq hKc)
    have hT1_card : T₁.card ≤ 2 := hT_card K₁ hc1_eq
    have hT2_card : T₂.card ≤ 2 := hT_card K₂ hc2_eq
    obtain ⟨I₁, hI1sub, hI1d, hI1ind, hI1c⟩ := diff_set_delete_two_deg2 G KV₁ T₁ hDK1 Finset.inter_subset_right hT1_card
      (fun z hz => by
        obtain ⟨hnb, hzK⟩ := Finset.mem_inter.mp hz
        rcases Finset.mem_union.mp hnb with h | h
        · exact hd1_2 z hzK u₁ (by simp [S]) ((SimpleGraph.mem_neighborFinset G u₁ z).mp h).symm
        · exact hd1_2 z hzK u₂ (by simp [S]) ((SimpleGraph.mem_neighborFinset G u₂ z).mp h).symm)
    obtain ⟨I₂, hI2sub, hI2d, hI2ind, hI2c⟩ := diff_set_delete_two_deg2 G KV₂ T₂ hDK2 Finset.inter_subset_right hT2_card
      (fun z hz => by
        obtain ⟨hnb, hzK⟩ := Finset.mem_inter.mp hz
        rcases Finset.mem_union.mp hnb with h | h
        · exact hd2_2 z hzK u₁ (by simp [S]) ((SimpleGraph.mem_neighborFinset G u₁ z).mp h).symm
        · exact hd2_2 z hzK u₂ (by simp [S]) ((SimpleGraph.mem_neighborFinset G u₂ z).mp h).symm)
    have hdisj12 : Disjoint I₁ I₂ := (compSet_disjoint G Sᶜ hK12).mono hI1sub hI2sub
    have hdisjU : Disjoint ({u₁, u₂} : Finset _) (I₁ ∪ I₂) := Finset.disjoint_left.mpr fun z hz hI => by
      have hzS : z ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [S]
      rcases Finset.mem_union.mp hI with h | h
      · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K₁ (hI1sub h))) hzS
      · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K₂ (hI2sub h))) hzS
    have halpha : 2 + indepNum (induceFin G KV₁) + indepNum (induceFin G KV₂) ≤ indepNum G := by
      have hc : ({u₁, u₂} ∪ (I₁ ∪ I₂)).card = 2 + indepNum (induceFin G KV₁) + indepNum (induceFin G KV₂) := by
        rw [Finset.card_union_of_disjoint hdisjU, Finset.card_pair hnu1,
          Finset.card_union_of_disjoint hdisj12, hI1c, hI2c]; omega
      rw [← hc]
      refine card_le_indepNum fun a ha b hb hadj => ?_
      have hnoU1 : ∀ z ∈ I₁ ∪ I₂, ¬ G.Adj u₁ z := fun z hz h => by
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact Finset.disjoint_left.mp hI1d h1 (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset G u₁ z).mpr h), hI1sub h1⟩)
        · exact Finset.disjoint_left.mp hI2d h2 (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset G u₁ z).mpr h), hI2sub h2⟩)
      have hnoU2 : ∀ z ∈ I₁ ∪ I₂, ¬ G.Adj u₂ z := fun z hz h => by
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact Finset.disjoint_left.mp hI1d h1 (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset G u₂ z).mpr h), hI1sub h1⟩)
        · exact Finset.disjoint_left.mp hI2d h2 (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset G u₂ z).mpr h), hI2sub h2⟩)
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact G.loopless.irrefl _ hadj
        · exact hno_u12 hadj
        · exact hno_u12 hadj.symm
        · exact G.loopless.irrefl _ hadj
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with haE | haE <;> (rw [haE] at hadj; first | exact hnoU1 b hb hadj | exact hnoU2 b hb hadj)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with hbE | hbE <;> (rw [hbE] at hadj; first | exact hnoU1 a ha hadj.symm | exact hnoU2 a ha hadj.symm)
      · rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
        · exact hI1ind a ha b hb hadj
        · exact compSet_no_adj_other G Sᶜ K₁ (hI1sub ha) (compSet_subset G Sᶜ K₂ (hI2sub hb))
            (Finset.disjoint_left.mp (compSet_disjoint G Sᶜ hK12.symm) (hI2sub hb)) hadj
        · exact compSet_no_adj_other G Sᶜ K₁ (hI1sub hb) (compSet_subset G Sᶜ K₂ (hI2sub ha))
            (Finset.disjoint_left.mp (compSet_disjoint G Sᶜ hK12.symm) (hI2sub ha)) hadj.symm
        · exact hI2ind a ha b hb hadj
    have hK1eq := hDK1.basic_props.2.2.2.2.1; rw [induceFin_edge_card] at hK1eq
    have hK2eq := hDK2.basic_props.2.2.2.2.1; rw [induceFin_edge_card] at hK2eq
    have hSC_eq : KV₁ ∪ KV₂ = Sᶜ := Finset.Subset.antisymm
      (Finset.union_subset (compSet_subset G Sᶜ K₁) (compSet_subset G Sᶜ K₂))
      (fun z hz => by rcases hno_other z hz with h | h <;> [exact Finset.mem_union_left _ h; exact Finset.mem_union_right _ h])
    have hn_sum : KV₁.card + KV₂.card = Sᶜ.card := by
      rw [← Finset.card_union_of_disjoint (compSet_disjoint G Sᶜ hK12), hSC_eq]
    have hm_sum : (innerEdges G KV₁).card + (innerEdges G KV₂).card ≤ (innerEdges G Sᶜ).card := by
      have hd : Disjoint (innerEdges G KV₁) (innerEdges G KV₂) := Finset.disjoint_left.mpr fun e h1 h2 => by
        induction e using Sym2.ind with | h a _ =>
        exact Finset.disjoint_left.mp (compSet_disjoint G Sᶜ hK12)
          ((mem_innerEdges.mp h1).2 a (Sym2.mem_mk_left _ _))
          ((mem_innerEdges.mp h2).2 a (Sym2.mem_mk_left _ _))
      rw [← Finset.card_union_of_disjoint hd]
      exact Finset.card_le_card (Finset.union_subset
        (fun e he => mem_innerEdges.mpr ⟨(mem_innerEdges.mp he).1, fun z hz => compSet_subset G Sᶜ K₁ ((mem_innerEdges.mp he).2 z hz)⟩)
        (fun e he => mem_innerEdges.mpr ⟨(mem_innerEdges.mp he).1, fun z hz => compSet_subset G Sᶜ K₂ ((mem_innerEdges.mp he).2 z hz)⟩))
    dsimp only [KV₁, KV₂] at halpha hK1eq hK2eq hn_sum hm_sum; omega

private lemma IsDifficult.deficit_classify {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDifficult G) :
    (3 * n = 2 * G.edgeFinset.card + 4 → Nonempty (G ≃g graphL)) ∧
    (3 * n = 2 * G.edgeFinset.card + 5 → Nonempty (G ≃g graphC5)) ∧
    (3 * n = 2 * G.edgeFinset.card + 6 →
      ∃ (u v : Fin 8), graphL.degree u = 2 ∧ graphL.degree v = 2 ∧
        Nonempty (G ≃g bridgeFin graphL graphL u v)) := by
  obtain ⟨m, H, hH, ⟨e⟩⟩ := h
  have hmn : n = m := by simpa using Fintype.card_congr e.toEquiv
  have he : G.edgeFinset.card = H.edgeFinset.card := edgeFinset_card_congr e
  have hc := hH.deficit_classify
  refine ⟨fun h4 => ?_, fun h5 => ?_, fun h6 => ?_⟩
  · obtain ⟨f⟩ := hc.1 (by omega); exact ⟨e.trans f⟩
  · obtain ⟨f⟩ := hc.2.1 (by omega); exact ⟨e.trans f⟩
  · obtain ⟨u, v, hu, hv, ⟨f⟩⟩ := hc.2.2 (by omega); exact ⟨u, v, hu, hv, ⟨e.trans f⟩⟩

private lemma cut_card_eq_deficit_of_3reg {n : ℕ} (G : SimpleGraph (Fin n))
    (h3 : ∀ v : Fin n, G.degree v = 3) (U : Finset (Fin n)) :
    3 * U.card = 2 * (innerEdges G U).card + (cutEdges G U).card := by
  have h := subset_deficit_eq G (fun v => (h3 v).le) U
  have h0 : ∑ v ∈ U, (3 - G.degree v) = 0 := Finset.sum_eq_zero fun v _ => by rw [h3 v]; rfl
  omega

private lemma cut_card_eq_sum_nb {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) (hdisj : Disjoint A B)
    (hcut_sub : ∀ a ∈ A, ∀ b, G.Adj a b → b ∉ A → b ∈ B) :
    (cutEdges G A).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have hpart : cutEdges G A = B.biUnion (fun b => (G.neighborFinset b ∩ A).image fun a => s(a, b)) := by
    ext e; simp only [mem_cutEdges, Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨heG, a, ha, b, hbN, rfl⟩
      have hadj := mem_edgeFinset_adj.mp heG
      exact ⟨b, hcut_sub a ha b hadj hbN, a, ⟨hadj.symm, ha⟩, rfl⟩
    · rintro ⟨b, hbB, a, ⟨hadj, haA⟩, rfl⟩
      exact ⟨mem_edgeFinset_adj.mpr hadj.symm, a, haA, b, Finset.disjoint_left.mp hdisj.symm hbB, rfl⟩
  have hdisj_bi : Set.PairwiseDisjoint (B : Set _) (fun b => (G.neighborFinset b ∩ A).image fun a => s(a, b)) :=
    fun b₁ hb1 b₂ hb2 hne => Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨a₁, ha1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨a₂, ha2, heq⟩ := Finset.mem_image.mp h2
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hne h.symm
      · exact Finset.disjoint_left.mp hdisj (h ▸ (Finset.mem_inter.mp ha2).2) hb1
  rw [hpart, Finset.card_biUnion hdisj_bi]
  refine Finset.sum_congr rfl fun b hb => ?_
  refine Finset.card_image_of_injOn fun a₁ ha1 a₂ ha2 heq => ?_
  rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h1, _⟩
  · exact h
  · exact False.elim (Finset.disjoint_left.mp hdisj (h1 ▸ (Finset.mem_inter.mp ha1).2) hb)

private lemma nb_inter_card_split {n : ℕ} (G : SimpleGraph (Fin n)) (z : Fin n)
    (A B : Finset (Fin n)) (hd : Disjoint A B) (hsub : G.neighborFinset z ⊆ A ∪ B) :
    (G.neighborFinset z ∩ A).card + (G.neighborFinset z ∩ B).card = G.degree z := by
  have hun : (G.neighborFinset z ∩ A) ∪ (G.neighborFinset z ∩ B) = G.neighborFinset z := by
    ext w; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases Finset.mem_union.mp (hsub h) with ha | hb
      · exact Or.inl ⟨h, ha⟩
      · exact Or.inr ⟨h, hb⟩
  have hdi : Disjoint (G.neighborFinset z ∩ A) (G.neighborFinset z ∩ B) :=
    hd.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_union_of_disjoint hdi, hun, SimpleGraph.card_neighborFinset_eq_degree]

private lemma edges_disj_union_ge {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) (hd : Disjoint A B) :
    (innerEdges G A).card + (innerEdges G B).card + (cutEdges G A).card ≤ G.edgeFinset.card := by
  have h1 := edgeFinset_card_split G A
  have hsub : innerEdges G B ⊆ innerEdges G Aᶜ := fun e he =>
    mem_innerEdges.mpr ⟨(mem_innerEdges.mp he).1,
      fun z hz => Finset.mem_compl.mpr (Finset.disjoint_left.mp hd.symm ((mem_innerEdges.mp he).2 z hz))⟩
  have hle := Finset.card_le_card hsub
  omega

private lemma ht_step_3reg_cut4_220 {n : ℕ} {G : SimpleGraph (Fin n)}
    (htf : G.CliqueFree 3) (h3 : ∀ z : Fin n, G.degree z = 3)
    (v u_a u_b u_c : Fin n) (S : Finset (Fin n)) (hS : S = {v, u_a, u_b, u_c})
    (hnab : u_a ≠ u_b) (hnac : u_a ≠ u_c) (hnbc : u_b ≠ u_c)
    (hv_ua : G.Adj v u_a) (hv_ub : G.Adj v u_b) (hv_uc : G.Adj v u_c)
    (hNv : G.neighborFinset v = {u_a, u_b, u_c})
    (KV : Finset (Fin n)) (hKV_sub : KV ⊆ Sᶜ)
    (hno_KG2 : ∀ z ∈ KV, ∀ w ∈ Sᶜ \ KV, ¬ G.Adj z w)
    (hDKV : IsDifficult (induceFin G KV)) (hcut4 : (cutEdges G KV).card = 4)
    (hca : (G.neighborFinset u_a ∩ KV).card = 2)
    (hcb : (G.neighborFinset u_b ∩ KV).card = 2)
    (hcc : (G.neighborFinset u_c ∩ KV).card = 0)
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ z, H.degree z ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  have hne_v_ua := G.ne_of_adj hv_ua
  have hne_v_ub := G.ne_of_adj hv_ub
  have hne_v_uc := G.ne_of_adj hv_uc
  have hno_ab : ¬ G.Adj u_a u_b := fun h => htf {v, u_a, u_b} (SimpleGraph.is3Clique_iff.mpr ⟨v, u_a, u_b, hv_ua, hv_ub, h, rfl⟩)
  have hno_ac : ¬ G.Adj u_a u_c := fun h => htf {v, u_a, u_c} (SimpleGraph.is3Clique_iff.mpr ⟨v, u_a, u_c, hv_ua, hv_uc, h, rfl⟩)
  have hno_bc : ¬ G.Adj u_b u_c := fun h => htf {v, u_b, u_c} (SimpleGraph.is3Clique_iff.mpr ⟨v, u_b, u_c, hv_ub, hv_uc, h, rfl⟩)
  have hKdef := cut_card_eq_deficit_of_3reg G h3 KV
  have hK_eq_L : Nonempty (induceFin G KV ≃g graphL) :=
    hDKV.deficit_classify.1 (by rw [induceFin_edge_card]; omega)
  obtain ⟨eL⟩ := hK_eq_L
  have hKV_card : KV.card = 8 := by simpa using Fintype.card_congr eL.toEquiv
  have hmK : (innerEdges G KV).card = 10 := by
    rw [← induceFin_edge_card, edgeFinset_card_congr eL, graphL_edge_card]
  have hno_G2 : ∀ u ∈ ({u_a, u_b} : Finset (Fin n)), ∀ w ∈ Sᶜ \ KV, ¬ G.Adj u w := by
    intro u hu w hw hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with huE | huE
    · rw [huE] at hadj
      have hsub : insert v (insert w (G.neighborFinset u_a ∩ KV)) ⊆ G.neighborFinset u_a := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz ⊢
        rcases hz with rfl | rfl | ⟨h, _⟩; exact hv_ua.symm; exact hadj; exact h
      have hvN : v ∉ insert w (G.neighborFinset u_a ∩ KV) := fun hm => by
        rcases Finset.mem_insert.mp hm with heq | hm'
        · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hw).1) (heq ▸ hS ▸ by simp)
        · exact (Finset.mem_compl.mp (hKV_sub (Finset.mem_inter.mp hm').2)) (hS ▸ by simp)
      have hwN : w ∉ G.neighborFinset u_a ∩ KV := fun hm => (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp hm).2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hvN, Finset.card_insert_of_notMem hwN, hca,
        SimpleGraph.card_neighborFinset_eq_degree, h3 u_a] at hcard; omega
    · rw [huE] at hadj
      have hsub : insert v (insert w (G.neighborFinset u_b ∩ KV)) ⊆ G.neighborFinset u_b := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz ⊢
        rcases hz with rfl | rfl | ⟨h, _⟩; exact hv_ub.symm; exact hadj; exact h
      have hvN : v ∉ insert w (G.neighborFinset u_b ∩ KV) := fun hm => by
        rcases Finset.mem_insert.mp hm with heq | hm'
        · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hw).1) (heq ▸ hS ▸ by simp)
        · exact (Finset.mem_compl.mp (hKV_sub (Finset.mem_inter.mp hm').2)) (hS ▸ by simp)
      have hwN : w ∉ G.neighborFinset u_b ∩ KV := fun hm => (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp hm).2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hvN, Finset.card_insert_of_notMem hwN, hcb,
        SimpleGraph.card_neighborFinset_eq_degree, h3 u_b] at hcard; omega
  have hno_uc_K : ∀ z ∈ KV, ¬ G.Adj u_c z := fun z hz hadj => by
    have : z ∈ G.neighborFinset u_c ∩ KV := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u_c z).mpr hadj, hz⟩
    rw [Finset.card_eq_zero.mp hcc] at this; exact Finset.notMem_empty _ this
  let R : Finset (Fin n) := (Sᶜ \ KV) ∪ {u_c}
  have hdisj_KR : Disjoint KV R := Finset.disjoint_left.mpr fun z hz hR => by
    rcases Finset.mem_union.mp hR with h | h
    · exact (Finset.mem_sdiff.mp h).2 hz
    · exact (Finset.mem_compl.mp (hKV_sub hz)) (Finset.mem_singleton.mp h ▸ hS ▸ by simp)
  have hR_cut_le1 : (cutEdges G R).card ≤ 1 := by
    have hsub : cutEdges G R ⊆ {s(u_c, v)} := fun e he => by
      obtain ⟨heG, a, haR, b, hbN, rfl⟩ := mem_cutEdges.mp he
      have hadj := mem_edgeFinset_adj.mp heG
      rcases Finset.mem_union.mp haR with haG2 | haC
      · by_cases hbS : b ∈ S
        · rw [hS] at hbS; simp only [Finset.mem_insert, Finset.mem_singleton] at hbS
          rcases hbS with hbE | hbE | hbE | hbE
          · rw [hbE] at hadj
            have ha' : a ∈ ({u_a, u_b, u_c} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v a).mpr hadj.symm
            rw [hS] at haG2; exact absurd (by simp only [Finset.mem_insert, Finset.mem_singleton] at ha' ⊢; rcases ha' with h | h | h <;> simp [h]) (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1)
          · exact absurd hadj.symm (hno_G2 b (hbE ▸ by simp) a haG2)
          · exact absurd hadj.symm (hno_G2 b (hbE ▸ by simp) a haG2)
          · exact absurd (hbE ▸ Finset.mem_union_right _ (Finset.mem_singleton_self u_c)) hbN
        · by_cases hbK : b ∈ KV
          · exact absurd hadj.symm (hno_KG2 b hbK a haG2)
          · exact absurd (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hbS, hbK⟩)) hbN
      · have haE : a = u_c := Finset.mem_singleton.mp haC
        rw [haE] at hadj
        by_cases hbS : b ∈ S
        · rw [hS] at hbS; simp only [Finset.mem_insert, Finset.mem_singleton] at hbS
          rcases hbS with hbE | hbE | hbE | hbE
          · simp [haE, hbE]
          · exact absurd (hbE ▸ hadj.symm) hno_ac
          · exact absurd (hbE ▸ hadj.symm) hno_bc
          · exact absurd (hbE ▸ hadj) (G.loopless.irrefl _)
        · by_cases hbK : b ∈ KV
          · exact absurd hadj (hno_uc_K b hbK)
          · exact absurd (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hbS, hbK⟩)) hbN
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
  have hlamR : numDiffComps (induceFin G R) = 0 :=
    numDiffComps_eq_zero_of_deficit_lt_four (induceFin G R) (fun i => (induceFin_degree_le R i).trans (h3 _).le)
      (by have h := cut_card_eq_deficit_of_3reg G h3 R; rw [induceFin_edge_card]; omega)
  have hScard : S.card = 4 := by
    rw [hS, Finset.card_insert_of_notMem (by simp [hne_v_ua, hne_v_ub, hne_v_uc]),
      Finset.card_insert_of_notMem (by simp [hnab, hnac]), Finset.card_pair hnbc]
  have hn_eq : R.card + 11 = n := by
    have hd_uc : Disjoint (Sᶜ \ KV) {u_c} := Finset.disjoint_left.mpr fun z h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_sdiff.mp h1).1) (Finset.mem_singleton.mp h2 ▸ hS ▸ by simp)
    have hRc : R.card = (Sᶜ \ KV).card + 1 := by
      show ((Sᶜ \ KV) ∪ {u_c}).card = _; rw [Finset.card_union_of_disjoint hd_uc, Finset.card_singleton]
    have hsp := Finset.card_sdiff_add_card_eq_card hKV_sub
    have hSC : Sᶜ.card + 4 = n := by
      have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
    omega
  have hIH_R := ih R.card (by omega) (induceFin G R)
    (induceFin_cliqueFree R htf) (fun i => (induceFin_degree_le R i).trans (h3 _).le)
  rw [hlamR, induceFin_edge_card] at hIH_R
  let p0 : Fin n := (KV.equivFin.symm (eL.symm 0)).1
  let p1 : Fin n := (KV.equivFin.symm (eL.symm 1)).1
  have hp0K : p0 ∈ KV := (KV.equivFin.symm (eL.symm 0)).2
  have hp1K : p1 ∈ KV := (KV.equivFin.symm (eL.symm 1)).2
  have hp01_ne : p0 ≠ p1 := fun h => by
    have := eL.symm.injective (KV.equivFin.symm.injective (Subtype.ext h)); exact absurd this (by decide)
  have hno_p01 : ¬ G.Adj p0 p1 := fun h => by
    have h' : graphL.Adj 0 1 := by
      have h1 : (induceFin G KV).Adj (eL.symm 0) (eL.symm 1) := h
      simpa using eL.map_adj_iff.mpr h1
    simp [graphL_adj_iff] at h'
  have hp_deg3 : ∀ (i : Fin 8), i = 0 ∨ i = 1 →
      ∀ s ∈ S, ¬ G.Adj (KV.equivFin.symm (eL.symm i)).1 s := fun i hi s hs hadj => by
    let p := (KV.equivFin.symm (eL.symm i)).1
    have hpK : p ∈ KV := (KV.equivFin.symm (eL.symm i)).2
    have hsub := induceFin_degree_eq_sub_cut G KV p hpK
    have hd_eq : (induceFin G KV).degree (KV.equivFin ⟨p, hpK⟩) = 3 := by
      have heq : KV.equivFin ⟨p, hpK⟩ = eL.symm i := by simp [p]
      rw [heq, ← degree_congr eL (eL.symm i), eL.apply_symm_apply]
      exact (graphL_degree_two_iff i).2.mpr (by rcases hi with rfl | rfl <;> simp)
    have hge1 : 1 ≤ (G.neighborFinset p ∩ KVᶜ).card :=
      Finset.card_pos.mpr ⟨s, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G p s).mpr hadj, Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (hKV_sub hm)) hs⟩⟩
    have := h3 p; omega
  obtain ⟨IR, hIRsub, hIRind, hIRcard⟩ := indep_of_induceFin (G := G) R
  let I₀ : Finset (Fin n) := {u_a, u_b, p0, p1}
  have hI₀_card : I₀.card = 4 := by
    have h1 : u_a ≠ p0 := fun h => (Finset.mem_compl.mp (hKV_sub (h ▸ hp0K))) (hS ▸ by simp)
    have h2 : u_a ≠ p1 := fun h => (Finset.mem_compl.mp (hKV_sub (h ▸ hp1K))) (hS ▸ by simp)
    have h3' : u_b ≠ p0 := fun h => (Finset.mem_compl.mp (hKV_sub (h ▸ hp0K))) (hS ▸ by simp)
    have h4 : u_b ≠ p1 := fun h => (Finset.mem_compl.mp (hKV_sub (h ▸ hp1K))) (hS ▸ by simp)
    rw [Finset.card_insert_of_notMem (by simp [hnab, h1, h2]),
      Finset.card_insert_of_notMem (by simp [h3', h4]), Finset.card_pair hp01_ne]
  have hI₀_ind : IsIndep G I₀ := fun x hx y hy hadj => by
    simp only [I₀, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hxE | hxE | hxE | hxE <;> rcases hy with hyE | hyE | hyE | hyE
    · rw [hxE, hyE] at hadj; exact G.loopless.irrefl _ hadj
    · rw [hxE, hyE] at hadj; exact hno_ab hadj
    · rw [hxE, hyE] at hadj; exact hp_deg3 0 (Or.inl rfl) u_a (hS ▸ by simp) hadj.symm
    · rw [hxE, hyE] at hadj; exact hp_deg3 1 (Or.inr rfl) u_a (hS ▸ by simp) hadj.symm
    · rw [hxE, hyE] at hadj; exact hno_ab hadj.symm
    · rw [hxE, hyE] at hadj; exact G.loopless.irrefl _ hadj
    · rw [hxE, hyE] at hadj; exact hp_deg3 0 (Or.inl rfl) u_b (hS ▸ by simp) hadj.symm
    · rw [hxE, hyE] at hadj; exact hp_deg3 1 (Or.inr rfl) u_b (hS ▸ by simp) hadj.symm
    · rw [hxE, hyE] at hadj; exact hp_deg3 0 (Or.inl rfl) u_a (hS ▸ by simp) hadj
    · rw [hxE, hyE] at hadj; exact hp_deg3 0 (Or.inl rfl) u_b (hS ▸ by simp) hadj
    · rw [hxE, hyE] at hadj; exact G.loopless.irrefl _ hadj
    · rw [hxE, hyE] at hadj; exact hno_p01 hadj
    · rw [hxE, hyE] at hadj; exact hp_deg3 1 (Or.inr rfl) u_a (hS ▸ by simp) hadj
    · rw [hxE, hyE] at hadj; exact hp_deg3 1 (Or.inr rfl) u_b (hS ▸ by simp) hadj
    · rw [hxE, hyE] at hadj; exact hno_p01 hadj.symm
    · rw [hxE, hyE] at hadj; exact G.loopless.irrefl _ hadj
  have hdisj_I0R : Disjoint I₀ R := Finset.disjoint_left.mpr fun z hz hR => by
    simp only [I₀, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rcases Finset.mem_union.mp hR with h | h
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp h).1) (hS ▸ by simp)
      · exact hnac (Finset.mem_singleton.mp h)
    · rcases Finset.mem_union.mp hR with h | h
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp h).1) (hS ▸ by simp)
      · exact hnbc (Finset.mem_singleton.mp h)
    · exact Finset.disjoint_left.mp hdisj_KR hp0K hR
    · exact Finset.disjoint_left.mp hdisj_KR hp1K hR
  have halpha : 4 + indepNum (induceFin G R) ≤ indepNum G := by
    have h := indep_add_finset_disj G I₀ R hdisj_I0R hI₀_ind fun x hx y hy hadj => by
      simp only [I₀, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxE | hxE | hxE | hxE
      · rw [hxE] at hadj; rcases Finset.mem_union.mp hy with h | h
        · exact hno_G2 u_a (by simp) y h hadj
        · exact hno_ac (Finset.mem_singleton.mp h ▸ hadj)
      · rw [hxE] at hadj; rcases Finset.mem_union.mp hy with h | h
        · exact hno_G2 u_b (by simp) y h hadj
        · exact hno_bc (Finset.mem_singleton.mp h ▸ hadj)
      · rw [hxE] at hadj; rcases Finset.mem_union.mp hy with h | h
        · exact hno_KG2 p0 hp0K y h hadj
        · exact hno_uc_K p0 hp0K (Finset.mem_singleton.mp h ▸ hadj.symm)
      · rw [hxE] at hadj; rcases Finset.mem_union.mp hy with h | h
        · exact hno_KG2 p1 hp1K y h hadj
        · exact hno_uc_K p1 hp1K (Finset.mem_singleton.mp h ▸ hadj.symm)
    omega
  have hm_ge : (innerEdges G KV).card + (innerEdges G R).card + 7 ≤ G.edgeFinset.card := by
    have hVedges : ({s(v, u_a), s(v, u_b), s(v, u_c)} : Finset (Sym2 (Fin n))) ⊆ G.edgeFinset := fun e he => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact mem_edgeFinset_adj.mpr (by assumption)
    have hVcard : ({s(v, u_a), s(v, u_b), s(v, u_c)} : Finset (Sym2 (Fin n))).card = 3 := by
      have h1 : s(v, u_a) ≠ s(v, u_b) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnab h2; exact hne_v_ub h1
      have h2 : s(v, u_a) ≠ s(v, u_c) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnac h2; exact hne_v_uc h1
      have h3' : s(v, u_b) ≠ s(v, u_c) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnbc h2; exact hne_v_uc h1
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3']
    have hsub : innerEdges G KV ∪ innerEdges G R ∪ cutEdges G KV ∪ {s(v, u_a), s(v, u_b), s(v, u_c)} ⊆ G.edgeFinset :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset
        (fun _ h => (mem_innerEdges.mp h).1) (fun _ h => (mem_innerEdges.mp h).1))
        (fun _ h => (mem_cutEdges.mp h).1)) hVedges
    have hd_KR : Disjoint (innerEdges G KV) (innerEdges G R) := Finset.disjoint_left.mpr fun e h1 h2 => by
      induction e using Sym2.ind with | h a _ =>
      exact Finset.disjoint_left.mp hdisj_KR ((mem_innerEdges.mp h1).2 a (Sym2.mem_mk_left _ _)) ((mem_innerEdges.mp h2).2 a (Sym2.mem_mk_left _ _))
    have hd_KC : Disjoint (innerEdges G KV ∪ innerEdges G R) (cutEdges G KV) := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨_, a, haK, b, hbN, rfl⟩ := mem_cutEdges.mp h2
      rcases Finset.mem_union.mp h1 with h | h
      · exact hbN ((mem_innerEdges.mp h).2 b (Sym2.mem_mk_right _ _))
      · exact Finset.disjoint_left.mp hdisj_KR haK ((mem_innerEdges.mp h).2 a (Sym2.mem_mk_left _ _))
    have hd_V : Disjoint (innerEdges G KV ∪ innerEdges G R ∪ cutEdges G KV) {s(v, u_a), s(v, u_b), s(v, u_c)} :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have hv_in : v ∈ e := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl <;> exact Sym2.mem_mk_left _ _
        rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_union.mp h1 with h | h
          · exact (Finset.mem_compl.mp (hKV_sub ((mem_innerEdges.mp h).2 v hv_in))) (hS ▸ by simp)
          · rcases Finset.mem_union.mp ((mem_innerEdges.mp h).2 v hv_in) with hr | hr
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hr).1) (hS ▸ by simp)
            · exact hne_v_uc (Finset.mem_singleton.mp hr)
        · obtain ⟨_, a, haK, b, _, heq⟩ := mem_cutEdges.mp h1
          rcases Sym2.mem_iff.mp (heq ▸ hv_in) with hvE | hvE
          · exact (Finset.mem_compl.mp (hKV_sub (hvE ▸ haK))) (hS ▸ by simp)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h2 | h2 | h2
            · rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
            · rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
            · rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd_V, Finset.card_union_of_disjoint hd_KC,
      Finset.card_union_of_disjoint hd_KR, hcut4, hVcard] at hcard
    omega
  omega

private lemma ht_step_3reg_cut4_211 {n : ℕ} {G : SimpleGraph (Fin n)}
    (htf : G.CliqueFree 3) (h3 : ∀ z : Fin n, G.degree z = 3)
    (v u_a u_b u_c : Fin n) (S : Finset (Fin n)) (hS : S = {v, u_a, u_b, u_c})
    (hnab : u_a ≠ u_b) (hnac : u_a ≠ u_c) (hnbc : u_b ≠ u_c)
    (hv_ua : G.Adj v u_a) (hv_ub : G.Adj v u_b) (hv_uc : G.Adj v u_c)
    (hNv : G.neighborFinset v = {u_a, u_b, u_c})
    (KV : Finset (Fin n)) (hKV_sub : KV ⊆ Sᶜ)
    (hno_KG2 : ∀ z ∈ KV, ∀ w ∈ Sᶜ \ KV, ¬ G.Adj z w)
    (hDKV : IsDifficult (induceFin G KV)) (hcut4 : (cutEdges G KV).card = 4)
    (hd2_K : ∀ z (hz : z ∈ KV), ∀ s ∈ S, G.Adj z s → (induceFin G KV).degree (KV.equivFin ⟨z, hz⟩) = 2)
    (hca : (G.neighborFinset u_a ∩ KV).card = 2)
    (hcb : (G.neighborFinset u_b ∩ KV).card = 1)
    (hcc : (G.neighborFinset u_c ∩ KV).card = 1)
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ z, H.degree z ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  have hne_v_ua := G.ne_of_adj hv_ua
  have hne_v_ub := G.ne_of_adj hv_ub
  have hne_v_uc := G.ne_of_adj hv_uc
  have hno_ab : ¬ G.Adj u_a u_b := fun h => htf {v, u_a, u_b} (SimpleGraph.is3Clique_iff.mpr ⟨v, u_a, u_b, hv_ua, hv_ub, h, rfl⟩)
  have hKdef := cut_card_eq_deficit_of_3reg G h3 KV
  obtain ⟨eL⟩ := hDKV.deficit_classify.1 (by rw [induceFin_edge_card]; omega)
  have hKV_card : KV.card = 8 := by simpa using Fintype.card_congr eL.toEquiv
  have hmK : (innerEdges G KV).card = 10 := by
    rw [← induceFin_edge_card, edgeFinset_card_congr eL, graphL_edge_card]
  let G₂ : Finset (Fin n) := Sᶜ \ KV
  have hG2_cut_eq : (cutEdges G G₂).card = 2 := by
    have hnb_S_split : ∀ u ∈ ({u_a, u_b, u_c} : Finset (Fin n)),
        (G.neighborFinset u ∩ KV).card + (G.neighborFinset u ∩ G₂).card = 2 := fun u hu => by
      have hno_u : ∀ s ∈ ({u_a, u_b, u_c} : Finset _), ¬ G.Adj u s := fun s hs hadj => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hs
        have huv : G.Adj v u := by rcases hu with rfl | rfl | rfl <;> assumption
        have hsv : G.Adj v s := by rcases hs with rfl | rfl | rfl <;> assumption
        exact htf {v, u, s} (SimpleGraph.is3Clique_iff.mpr ⟨v, u, s, huv, hsv, hadj, rfl⟩)
      have hsub : G.neighborFinset u ⊆ {v} ∪ (KV ∪ G₂) := fun w hw => by
        by_cases hwS : w ∈ S
        · rw [hS] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          rcases hwS with rfl | rfl | rfl | rfl
          · simp
          · exact absurd ((SimpleGraph.mem_neighborFinset G u _).mp hw) (hno_u _ (by simp))
          · exact absurd ((SimpleGraph.mem_neighborFinset G u _).mp hw) (hno_u _ (by simp))
          · exact absurd ((SimpleGraph.mem_neighborFinset G u _).mp hw) (hno_u _ (by simp))
        · by_cases hwK : w ∈ KV
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hwK)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hwS, hwK⟩))
      have hd1 : Disjoint ({v} : Finset _) (KV ∪ G₂) := Finset.disjoint_left.mpr fun z hz h => by
        have hzE := Finset.mem_singleton.mp hz; rw [hzE] at h
        rcases Finset.mem_union.mp h with h' | h'
        · exact (Finset.mem_compl.mp (hKV_sub h')) (hS ▸ by simp)
        · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp h').1) (hS ▸ by simp)
      have hsp := nb_inter_card_split G u {v} (KV ∪ G₂) hd1 hsub
      have hv_in : G.neighborFinset u ∩ {v} = {v} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        rw [h]; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> exact (by assumption : G.Adj v _).symm
      have hd_KG2 : Disjoint KV G₂ := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
      have hun_KG2 : G.neighborFinset u ∩ (KV ∪ G₂) = (G.neighborFinset u ∩ KV) ∪ (G.neighborFinset u ∩ G₂) := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]; tauto
      rw [hv_in, Finset.card_singleton, hun_KG2,
        Finset.card_union_of_disjoint (hd_KG2.mono Finset.inter_subset_right Finset.inter_subset_right), h3 u] at hsp
      omega
    have hG2_sum := cut_card_eq_sum_nb G G₂ {u_a, u_b, u_c}
      (Finset.disjoint_left.mpr fun z hz h => (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1)
        (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; exact Or.inr h))
      (fun a ha b hadj hbN => by
        by_contra hbU
        by_cases hbS : b ∈ S
        · rw [hS] at hbS; simp only [Finset.mem_insert, Finset.mem_singleton] at hbS
          rcases hbS with hbE | hbE | hbE | hbE
          · rw [hbE] at hadj
            have ha' : a ∈ ({u_a, u_b, u_c} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v a).mpr hadj.symm
            exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp ha).1)
              (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at ha' ⊢; exact Or.inr ha')
          · exact hbU (by simp [hbE])
          · exact hbU (by simp [hbE])
          · exact hbU (by simp [hbE])
        · by_cases hbK : b ∈ KV
          · exact hno_KG2 b hbK a ha hadj.symm
          · exact hbN (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hbS, hbK⟩))
    rw [hG2_sum, Finset.sum_insert (by simp [hnab, hnac]), Finset.sum_insert (by simp [hnbc]), Finset.sum_singleton]
    have ha2 := hnb_S_split u_a (by simp)
    have hb2 := hnb_S_split u_b (by simp)
    have hc2 := hnb_S_split u_c (by simp)
    omega
  have hub_G2_card : (G.neighborFinset u_b ∩ G₂).card = 1 := by
    have hno_u : ∀ s ∈ ({u_a, u_b, u_c} : Finset _), ¬ G.Adj u_b s := fun s hs hadj => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      have hsv : G.Adj v s := by rcases hs with rfl | rfl | rfl <;> assumption
      exact htf {v, u_b, s} (SimpleGraph.is3Clique_iff.mpr ⟨v, u_b, s, hv_ub, hsv, hadj, rfl⟩)
    have hsub : G.neighborFinset u_b ⊆ {v} ∪ (KV ∪ G₂) := fun w hw => by
      by_cases hwS : w ∈ S
      · rw [hS] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
        rcases hwS with hwE | hwE | hwE | hwE
        · simp [hwE]
        · exact absurd (hwE ▸ (SimpleGraph.mem_neighborFinset G u_b w).mp hw) (hno_u _ (by simp))
        · exact absurd (hwE ▸ (SimpleGraph.mem_neighborFinset G u_b w).mp hw) (hno_u _ (by simp))
        · exact absurd (hwE ▸ (SimpleGraph.mem_neighborFinset G u_b w).mp hw) (hno_u _ (by simp))
      · by_cases hwK : w ∈ KV
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hwK)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hwS, hwK⟩))
    have hd1 : Disjoint ({v} : Finset _) (KV ∪ G₂) := Finset.disjoint_left.mpr fun z hz h => by
      rw [Finset.mem_singleton.mp hz] at h
      rcases Finset.mem_union.mp h with h' | h'
      · exact (Finset.mem_compl.mp (hKV_sub h')) (hS ▸ by simp)
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp h').1) (hS ▸ by simp)
    have hsp := nb_inter_card_split G u_b {v} (KV ∪ G₂) hd1 hsub
    have hv_in : G.neighborFinset u_b ∩ {v} = {v} := by
      ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hv_ub.symm, h⟩⟩
    have hd_KG2 : Disjoint KV G₂ := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    have hun_KG2 : G.neighborFinset u_b ∩ (KV ∪ G₂) = (G.neighborFinset u_b ∩ KV) ∪ (G.neighborFinset u_b ∩ G₂) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    rw [hv_in, Finset.card_singleton, hun_KG2,
      Finset.card_union_of_disjoint (hd_KG2.mono Finset.inter_subset_right Finset.inter_subset_right), h3 u_b] at hsp
    omega
  obtain ⟨w₁, hw1_eq⟩ := Finset.card_eq_one.mp hub_G2_card
  have hw1_mem : w₁ ∈ G.neighborFinset u_b ∩ G₂ := hw1_eq ▸ Finset.mem_singleton_self w₁
  have hw1_G2 : w₁ ∈ G₂ := (Finset.mem_inter.mp hw1_mem).2
  have hw1_adj : G.Adj u_b w₁ := (SimpleGraph.mem_neighborFinset G u_b w₁).mp (Finset.mem_inter.mp hw1_mem).1
  let R : Finset (Fin n) := G₂.erase w₁
  have hR_cut_le3 : (cutEdges G R).card ≤ 3 := by
    have hsub : cutEdges G R ⊆ (cutEdges G G₂).erase s(w₁, u_b) ∪ (G.neighborFinset w₁ ∩ R).image (fun z => s(w₁, z)) := fun e he => by
      obtain ⟨heG, a, haR, b, hbN, rfl⟩ := mem_cutEdges.mp he
      have hadj := mem_edgeFinset_adj.mp heG
      have haG2 : a ∈ G₂ := Finset.mem_of_mem_erase haR
      by_cases hb_w : b = w₁
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨a, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w₁ a).mpr (hb_w ▸ hadj.symm), haR⟩, by rw [hb_w, Sym2.eq_swap]⟩)
      · have hbG2 : b ∉ G₂ := fun h => hbN (Finset.mem_erase.mpr ⟨hb_w, h⟩)
        refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun heq => ?_, mem_cutEdges.mpr ⟨heG, a, haG2, b, hbG2, rfl⟩⟩)
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (Finset.mem_erase.mp haR).1 h1
        · exact hb_w h2
    have hcut_in : s(w₁, u_b) ∈ cutEdges G G₂ :=
      mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr hw1_adj.symm, w₁, hw1_G2, u_b,
        fun hm => (Finset.mem_compl.mp (Finset.mem_sdiff.mp hm).1) (hS ▸ by simp), rfl⟩
    have hw1_R_le2 : (G.neighborFinset w₁ ∩ R).card ≤ 2 := by
      have hins : insert u_b (G.neighborFinset w₁ ∩ R) ⊆ G.neighborFinset w₁ := fun z hz => by
        rcases Finset.mem_insert.mp hz with hzE | h
        · rw [hzE]; exact (SimpleGraph.mem_neighborFinset G w₁ u_b).mpr hw1_adj.symm
        · exact (Finset.mem_inter.mp h).1
      have hubN : u_b ∉ G.neighborFinset w₁ ∩ R := fun hm =>
        (Finset.mem_compl.mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp hm).2)).1) (hS ▸ by simp)
      have hc := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hubN, SimpleGraph.card_neighborFinset_eq_degree, h3 w₁] at hc; omega
    calc (cutEdges G R).card
        ≤ ((cutEdges G G₂).erase s(w₁, u_b)).card + ((G.neighborFinset w₁ ∩ R).image (fun z => s(w₁, z))).card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ 1 + 2 := Nat.add_le_add (by rw [Finset.card_erase_of_mem hcut_in, hG2_cut_eq]) (Finset.card_image_le.trans hw1_R_le2)
      _ = 3 := rfl
  have hlamR : numDiffComps (induceFin G R) = 0 :=
    numDiffComps_eq_zero_of_deficit_lt_four (induceFin G R) (fun i => (induceFin_degree_le R i).trans (h3 _).le)
      (by have h := cut_card_eq_deficit_of_3reg G h3 R; rw [induceFin_edge_card]; omega)
  have hScard : S.card = 4 := by
    rw [hS, Finset.card_insert_of_notMem (by simp [hne_v_ua, hne_v_ub, hne_v_uc]),
      Finset.card_insert_of_notMem (by simp [hnab, hnac]), Finset.card_pair hnbc]
  have hn_eq : R.card + 13 = n := by
    have hRc : R.card + 1 = G₂.card := Finset.card_erase_add_one hw1_G2
    have hsp := Finset.card_sdiff_add_card_eq_card hKV_sub
    have hSC : Sᶜ.card + 4 = n := by
      have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
    change G₂.card + KV.card = Sᶜ.card at hsp; omega
  have hIH_R := ih R.card (by omega) (induceFin G R)
    (induceFin_cliqueFree R htf) (fun i => (induceFin_degree_le R i).trans (h3 _).le)
  rw [hlamR, induceFin_edge_card] at hIH_R
  let T : Finset (Fin n) := (G.neighborFinset u_a ∪ G.neighborFinset u_b) ∩ KV
  have hT_le3 : T.card ≤ 3 := by
    have hsub : T ⊆ (G.neighborFinset u_a ∩ KV) ∪ (G.neighborFinset u_b ∩ KV) := fun z hz => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
      rcases Finset.mem_union.mp h1 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, h2⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  let T' : Finset (Fin 8) := T.attach.image fun z => eL (KV.equivFin ⟨z.1, (Finset.mem_inter.mp z.2).2⟩)
  have hT'_le3 : T'.card ≤ 3 := Finset.card_image_le.trans (by rw [Finset.card_attach]; exact hT_le3)
  have hT'_deg2 : ∀ i ∈ T', graphL.degree i = 2 := fun i hi => by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hi
    rw [degree_congr eL]
    obtain ⟨hnb, hzK⟩ := Finset.mem_inter.mp z.2
    rcases Finset.mem_union.mp hnb with h | h
    · exact hd2_K z.1 hzK u_a (hS ▸ by simp) ((SimpleGraph.mem_neighborFinset G u_a z.1).mp h).symm
    · exact hd2_K z.1 hzK u_b (hS ▸ by simp) ((SimpleGraph.mem_neighborFinset G u_b z.1).mp h).symm
  obtain ⟨JL, hJLdisj, hJLind, hJLcard⟩ := graphL_delete_three_deg2 T' hT'_le3 hT'_deg2
  let IK : Finset (Fin n) := JL.image fun i => (KV.equivFin.symm (eL.symm i)).1
  have hIK_sub : IK ⊆ KV := fun z hz => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact (KV.equivFin.symm (eL.symm i)).2
  have hIK_disj_T : Disjoint IK T := Finset.disjoint_left.mpr fun z hz hT => by
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hz
    have heq' : eL (KV.equivFin ⟨z, (Finset.mem_inter.mp hT).2⟩) = i := by
      have : KV.equivFin ⟨z, (Finset.mem_inter.mp hT).2⟩ = eL.symm i :=
        KV.equivFin.symm.injective (Subtype.ext (by simpa using heq.symm))
      rw [this, eL.apply_symm_apply]
    exact Finset.disjoint_left.mp hJLdisj hi (heq' ▸ Finset.mem_image.mpr ⟨⟨z, hT⟩, Finset.mem_attach _ _, rfl⟩)
  have hIK_ind : IsIndep G IK := fun x hx y hy hadj => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact hJLind i hi j hj (eL.symm.map_adj_iff.mp hadj)
  have hIK_card : IK.card = 3 :=
    (Finset.card_image_of_injective _ fun _ _ h => eL.symm.injective (KV.equivFin.symm.injective (Subtype.ext h))).trans hJLcard
  have hno_ua_R : ∀ w ∈ R, ¬ G.Adj u_a w := fun w hw hadj => by
    have hwG2 : w ∈ G₂ := Finset.mem_of_mem_erase hw
    have hsub : insert v (insert w (G.neighborFinset u_a ∩ KV)) ⊆ G.neighborFinset u_a := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz ⊢
      rcases hz with rfl | rfl | ⟨h, _⟩; exact hv_ua.symm; exact hadj; exact h
    have hvN : v ∉ insert w (G.neighborFinset u_a ∩ KV) := fun hm => by
      rcases Finset.mem_insert.mp hm with heq | hm'
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hwG2).1) (heq ▸ hS ▸ by simp)
      · exact (Finset.mem_compl.mp (hKV_sub (Finset.mem_inter.mp hm').2)) (hS ▸ by simp)
    have hwN : w ∉ G.neighborFinset u_a ∩ KV := fun hm => (Finset.mem_sdiff.mp hwG2).2 (Finset.mem_inter.mp hm).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hvN, Finset.card_insert_of_notMem hwN, hca,
      SimpleGraph.card_neighborFinset_eq_degree, h3 u_a] at hcard; omega
  have hno_ub_R : ∀ w ∈ R, ¬ G.Adj u_b w := fun w hw hadj => by
    have hw' : w ∈ G.neighborFinset u_b ∩ G₂ := Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G u_b w).mpr hadj, Finset.mem_of_mem_erase hw⟩
    rw [hw1_eq, Finset.mem_singleton] at hw'
    exact (Finset.mem_erase.mp hw).1 hw'
  let I₀ : Finset (Fin n) := {u_a, u_b} ∪ IK
  have hdisj_uIK : Disjoint ({u_a, u_b} : Finset _) IK := Finset.disjoint_left.mpr fun z hz hIK => by
    have := hKV_sub (hIK_sub hIK)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact (Finset.mem_compl.mp this) (hS ▸ by simp)
  have hI₀_card : I₀.card = 5 := by
    rw [Finset.card_union_of_disjoint hdisj_uIK, Finset.card_pair hnab, hIK_card]
  have hI₀_ind : IsIndep G I₀ := fun x hx y hy hadj => by
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hno_ab hadj
      · exact hno_ab hadj.symm
      · exact G.loopless.irrefl _ hadj
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxE | hxE
      · exact Finset.disjoint_left.mp hIK_disj_T hy (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset G u_a y).mpr (hxE ▸ hadj)), hIK_sub hy⟩)
      · exact Finset.disjoint_left.mp hIK_disj_T hy (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset G u_b y).mpr (hxE ▸ hadj)), hIK_sub hy⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hyE | hyE
      · exact Finset.disjoint_left.mp hIK_disj_T hx (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset G u_a x).mpr (hyE ▸ hadj.symm)), hIK_sub hx⟩)
      · exact Finset.disjoint_left.mp hIK_disj_T hx (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset G u_b x).mpr (hyE ▸ hadj.symm)), hIK_sub hx⟩)
    · exact hIK_ind x hx y hy hadj
  have hdisj_I0R : Disjoint I₀ R := Finset.disjoint_left.mpr fun z hz hR => by
    have hzG2 : z ∈ G₂ := Finset.mem_of_mem_erase hR
    rcases Finset.mem_union.mp hz with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hzG2).1) (hS ▸ by simp)
    · exact (Finset.mem_sdiff.mp hzG2).2 (hIK_sub h)
  have halpha : 5 + indepNum (induceFin G R) ≤ indepNum G := by
    have h := indep_add_finset_disj G I₀ R hdisj_I0R hI₀_ind fun x hx y hy hadj => by
      rcases Finset.mem_union.mp hx with hx | hx
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxE | hxE
        · exact hno_ua_R y hy (hxE ▸ hadj)
        · exact hno_ub_R y hy (hxE ▸ hadj)
      · exact hno_KG2 x (hIK_sub hx) y (Finset.mem_of_mem_erase hy) hadj
    omega
  have hm_ge : (innerEdges G KV).card + (innerEdges G R).card + 9 ≤ G.edgeFinset.card := by
    have hdisj_KG2 : Disjoint KV G₂ := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    have hsub_RK : innerEdges G R ⊆ innerEdges G G₂ := fun e he =>
      mem_innerEdges.mpr ⟨(mem_innerEdges.mp he).1, fun z hz => Finset.mem_of_mem_erase ((mem_innerEdges.mp he).2 z hz)⟩
    have hm_G2_ge := Finset.card_le_card hsub_RK
    have hVedges : ({s(v, u_a), s(v, u_b), s(v, u_c)} : Finset (Sym2 (Fin n))) ⊆ G.edgeFinset := fun e he => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact mem_edgeFinset_adj.mpr (by assumption)
    have hVcard : ({s(v, u_a), s(v, u_b), s(v, u_c)} : Finset (Sym2 (Fin n))).card = 3 := by
      have h1 : s(v, u_a) ≠ s(v, u_b) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnab h2; exact hne_v_ub h1
      have h2 : s(v, u_a) ≠ s(v, u_c) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnac h2; exact hne_v_uc h1
      have h3' : s(v, u_b) ≠ s(v, u_c) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnbc h2; exact hne_v_uc h1
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3']
    have hd_KG2 : Disjoint (innerEdges G KV) (innerEdges G G₂) := Finset.disjoint_left.mpr fun e h1 h2 => by
      induction e using Sym2.ind with | h a _ =>
      exact Finset.disjoint_left.mp hdisj_KG2 ((mem_innerEdges.mp h1).2 a (Sym2.mem_mk_left _ _)) ((mem_innerEdges.mp h2).2 a (Sym2.mem_mk_left _ _))
    have hd_C1 : Disjoint (innerEdges G KV ∪ innerEdges G G₂) (cutEdges G KV) := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨_, a, haK, b, hbN, rfl⟩ := mem_cutEdges.mp h2
      rcases Finset.mem_union.mp h1 with h | h
      · exact hbN ((mem_innerEdges.mp h).2 b (Sym2.mem_mk_right _ _))
      · exact Finset.disjoint_left.mp hdisj_KG2 haK ((mem_innerEdges.mp h).2 a (Sym2.mem_mk_left _ _))
    have hd_C2 : Disjoint (innerEdges G KV ∪ innerEdges G G₂ ∪ cutEdges G KV) (cutEdges G G₂) := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨_, a, haG2, b, hbN, rfl⟩ := mem_cutEdges.mp h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h1 with h | h
        · exact Finset.disjoint_left.mp hdisj_KG2 ((mem_innerEdges.mp h).2 a (Sym2.mem_mk_left _ _)) haG2
        · exact hbN ((mem_innerEdges.mp h).2 b (Sym2.mem_mk_right _ _))
      · obtain ⟨he_pq, p, hpK, q, _, heq⟩ := mem_cutEdges.mp h1
        rcases Sym2.eq_iff.mp heq with ⟨hpE, _⟩ | ⟨hpE, _⟩
        · exact Finset.disjoint_left.mp hdisj_KG2 (hpE ▸ hpK) haG2
        · have hadj_pq : G.Adj p q := mem_edgeFinset_adj.mp (heq ▸ he_pq)
          have hqE : a = q ∧ b = p := (Sym2.eq_iff.mp heq).resolve_left (fun h => Finset.disjoint_left.mp hdisj_KG2 (h.1 ▸ hpK) haG2)
          exact hno_KG2 p hpK a haG2 (hqE.1 ▸ hadj_pq)
    have hd_V : Disjoint (innerEdges G KV ∪ innerEdges G G₂ ∪ cutEdges G KV ∪ cutEdges G G₂) {s(v, u_a), s(v, u_b), s(v, u_c)} :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have hv_in : v ∈ e := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl <;> exact Sym2.mem_mk_left _ _
        rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_union.mp h1 with h1 | h1
          · rcases Finset.mem_union.mp h1 with h | h
            · exact (Finset.mem_compl.mp (hKV_sub ((mem_innerEdges.mp h).2 v hv_in))) (hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp ((mem_innerEdges.mp h).2 v hv_in)).1) (hS ▸ by simp)
          · obtain ⟨_, a, haK, _, _, heq⟩ := mem_cutEdges.mp h1
            rcases Sym2.mem_iff.mp (heq ▸ hv_in) with hvE | hvE
            · exact (Finset.mem_compl.mp (hKV_sub (hvE ▸ haK))) (hS ▸ by simp)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with h2 | h2 | h2 <;> rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
        · obtain ⟨_, a, haG2, _, _, heq⟩ := mem_cutEdges.mp h1
          rcases Sym2.mem_iff.mp (heq ▸ hv_in) with hvE | hvE
          · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp (hvE ▸ haG2)).1) (hS ▸ by simp)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h2 | h2 | h2 <;> rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
    have hsub : innerEdges G KV ∪ innerEdges G G₂ ∪ cutEdges G KV ∪ cutEdges G G₂ ∪ {s(v, u_a), s(v, u_b), s(v, u_c)} ⊆ G.edgeFinset :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
        (fun _ h => (mem_innerEdges.mp h).1) (fun _ h => (mem_innerEdges.mp h).1))
        (fun _ h => (mem_cutEdges.mp h).1)) (fun _ h => (mem_cutEdges.mp h).1)) hVedges
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd_V, Finset.card_union_of_disjoint hd_C2,
      Finset.card_union_of_disjoint hd_C1, Finset.card_union_of_disjoint hd_KG2,
      hcut4, hG2_cut_eq, hVcard] at hcard
    omega
  omega

private lemma ht_step_3reg_cut5_221 {n : ℕ} {G : SimpleGraph (Fin n)}
    (htf : G.CliqueFree 3) (h3 : ∀ z : Fin n, G.degree z = 3)
    (v u_a u_b u_c : Fin n) (S : Finset (Fin n)) (hS : S = {v, u_a, u_b, u_c})
    (hnab : u_a ≠ u_b) (hnac : u_a ≠ u_c) (hnbc : u_b ≠ u_c)
    (hv_ua : G.Adj v u_a) (hv_ub : G.Adj v u_b) (hv_uc : G.Adj v u_c)
    (hNv : G.neighborFinset v = {u_a, u_b, u_c})
    (KV : Finset (Fin n)) (hKV_sub : KV ⊆ Sᶜ)
    (hno_KG2 : ∀ z ∈ KV, ∀ w ∈ Sᶜ \ KV, ¬ G.Adj z w)
    (hK_nb_le1 : ∀ z ∈ KV, (G.neighborFinset z ∩ KVᶜ).card ≤ 1)
    (hDKV : IsDifficult (induceFin G KV)) (hcut5 : (cutEdges G KV).card = 5)
    (hca : (G.neighborFinset u_a ∩ KV).card = 2)
    (hcb : (G.neighborFinset u_b ∩ KV).card = 2)
    (hcc : (G.neighborFinset u_c ∩ KV).card = 1)
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ z, H.degree z ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  have hne_v_ua := G.ne_of_adj hv_ua
  have hne_v_ub := G.ne_of_adj hv_ub
  have hne_v_uc := G.ne_of_adj hv_uc
  have hno_ac : ¬ G.Adj u_a u_c := fun h => htf {v, u_a, u_c} (SimpleGraph.is3Clique_iff.mpr ⟨v, u_a, u_c, hv_ua, hv_uc, h, rfl⟩)
  have hKdef := cut_card_eq_deficit_of_3reg G h3 KV
  obtain ⟨eC⟩ := hDKV.deficit_classify.2.1 (by rw [induceFin_edge_card]; omega)
  have hKV_card : KV.card = 5 := by simpa using Fintype.card_congr eC.toEquiv
  have hmK : (innerEdges G KV).card = 5 := by
    rw [← induceFin_edge_card, edgeFinset_card_congr eC, graphC5_edge_card]
  let G₂ : Finset (Fin n) := Sᶜ \ KV
  have hdisj_KG2 : Disjoint KV G₂ := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
  have hnb_S_split : ∀ u ∈ ({u_a, u_b, u_c} : Finset (Fin n)),
      (G.neighborFinset u ∩ KV).card + (G.neighborFinset u ∩ G₂).card = 2 := fun u hu => by
    have hno_u : ∀ s ∈ ({u_a, u_b, u_c} : Finset _), ¬ G.Adj u s := fun s hs hadj => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hs
      have huv : G.Adj v u := by rcases hu with rfl | rfl | rfl <;> assumption
      have hsv : G.Adj v s := by rcases hs with rfl | rfl | rfl <;> assumption
      exact htf {v, u, s} (SimpleGraph.is3Clique_iff.mpr ⟨v, u, s, huv, hsv, hadj, rfl⟩)
    have hsub : G.neighborFinset u ⊆ {v} ∪ (KV ∪ G₂) := fun w hw => by
      by_cases hwS : w ∈ S
      · rw [hS] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
        rcases hwS with rfl | rfl | rfl | rfl
        · simp
        · exact absurd ((SimpleGraph.mem_neighborFinset G u _).mp hw) (hno_u _ (by simp))
        · exact absurd ((SimpleGraph.mem_neighborFinset G u _).mp hw) (hno_u _ (by simp))
        · exact absurd ((SimpleGraph.mem_neighborFinset G u _).mp hw) (hno_u _ (by simp))
      · by_cases hwK : w ∈ KV
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hwK)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hwS, hwK⟩))
    have hd1 : Disjoint ({v} : Finset _) (KV ∪ G₂) := Finset.disjoint_left.mpr fun z hz h => by
      rw [Finset.mem_singleton.mp hz] at h
      rcases Finset.mem_union.mp h with h' | h'
      · exact (Finset.mem_compl.mp (hKV_sub h')) (hS ▸ by simp)
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp h').1) (hS ▸ by simp)
    have hsp := nb_inter_card_split G u {v} (KV ∪ G₂) hd1 hsub
    have hv_in : G.neighborFinset u ∩ {v} = {v} := by
      ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rw [h]; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact (by assumption : G.Adj v _).symm
    have hun_KG2 : G.neighborFinset u ∩ (KV ∪ G₂) = (G.neighborFinset u ∩ KV) ∪ (G.neighborFinset u ∩ G₂) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    rw [hv_in, Finset.card_singleton, hun_KG2,
      Finset.card_union_of_disjoint (hdisj_KG2.mono Finset.inter_subset_right Finset.inter_subset_right), h3 u] at hsp
    omega
  have hG2_cut_eq : (cutEdges G G₂).card = 1 := by
    have hG2_sum := cut_card_eq_sum_nb G G₂ {u_a, u_b, u_c}
      (Finset.disjoint_left.mpr fun z hz h => (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1)
        (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; exact Or.inr h))
      (fun a ha b hadj hbN => by
        by_contra hbU
        by_cases hbS : b ∈ S
        · rw [hS] at hbS; simp only [Finset.mem_insert, Finset.mem_singleton] at hbS
          rcases hbS with hbE | hbE | hbE | hbE
          · rw [hbE] at hadj
            have ha' : a ∈ ({u_a, u_b, u_c} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v a).mpr hadj.symm
            exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp ha).1)
              (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at ha' ⊢; exact Or.inr ha')
          · exact hbU (by simp [hbE])
          · exact hbU (by simp [hbE])
          · exact hbU (by simp [hbE])
        · by_cases hbK : b ∈ KV
          · exact hno_KG2 b hbK a ha hadj.symm
          · exact hbN (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hbS, hbK⟩))
    rw [hG2_sum, Finset.sum_insert (by simp [hnab, hnac]), Finset.sum_insert (by simp [hnbc]), Finset.sum_singleton]
    have ha2 := hnb_S_split u_a (by simp)
    have hb2 := hnb_S_split u_b (by simp)
    have hc2 := hnb_S_split u_c (by simp)
    omega
  have huc_G2_card : (G.neighborFinset u_c ∩ G₂).card = 1 := by have := hnb_S_split u_c (by simp); omega
  have hua_G2_0 : (G.neighborFinset u_a ∩ G₂).card = 0 := by have := hnb_S_split u_a (by simp); omega
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp huc_G2_card
  have hw_mem : w ∈ G.neighborFinset u_c ∩ G₂ := hw_eq ▸ Finset.mem_singleton_self w
  have hw_G2 : w ∈ G₂ := (Finset.mem_inter.mp hw_mem).2
  have hw_adj : G.Adj u_c w := (SimpleGraph.mem_neighborFinset G u_c w).mp (Finset.mem_inter.mp hw_mem).1
  let R : Finset (Fin n) := G₂.erase w
  have hR_cut_le2 : (cutEdges G R).card ≤ 2 := by
    have hsub : cutEdges G R ⊆ (G.neighborFinset w ∩ R).image (fun z => s(w, z)) := fun e he => by
      obtain ⟨heG, a, haR, b, hbN, rfl⟩ := mem_cutEdges.mp he
      have hadj := mem_edgeFinset_adj.mp heG
      have haG2 : a ∈ G₂ := Finset.mem_of_mem_erase haR
      by_cases hb_w : b = w
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w a).mpr (hb_w ▸ hadj.symm), haR⟩, by rw [hb_w, Sym2.eq_swap]⟩
      · have hbG2 : b ∉ G₂ := fun h => hbN (Finset.mem_erase.mpr ⟨hb_w, h⟩)
        have hcut_in : s(a, b) ∈ cutEdges G G₂ := mem_cutEdges.mpr ⟨heG, a, haG2, b, hbG2, rfl⟩
        have hwu : s(w, u_c) ∈ cutEdges G G₂ := mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr hw_adj.symm, w, hw_G2, u_c,
          fun hm => (Finset.mem_compl.mp (Finset.mem_sdiff.mp hm).1) (hS ▸ by simp), rfl⟩
        obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hG2_cut_eq
        have heq : s(a, b) = s(w, u_c) := by rw [he0, Finset.mem_singleton] at hcut_in hwu; exact hcut_in.trans hwu.symm
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 (Finset.mem_erase.mp haR).1
        · exact absurd (h2 ▸ hw_G2) hbG2
    have hw_R_le2 : (G.neighborFinset w ∩ R).card ≤ 2 := by
      have hins : insert u_c (G.neighborFinset w ∩ R) ⊆ G.neighborFinset w := fun z hz => by
        rcases Finset.mem_insert.mp hz with hzE | h
        · rw [hzE]; exact (SimpleGraph.mem_neighborFinset G w u_c).mpr hw_adj.symm
        · exact (Finset.mem_inter.mp h).1
      have hucN : u_c ∉ G.neighborFinset w ∩ R := fun hm =>
        (Finset.mem_compl.mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp hm).2)).1) (hS ▸ by simp)
      have hc := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hucN, SimpleGraph.card_neighborFinset_eq_degree, h3 w] at hc; omega
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hw_R_le2)
  have hlamR : numDiffComps (induceFin G R) = 0 :=
    numDiffComps_eq_zero_of_deficit_lt_four (induceFin G R) (fun i => (induceFin_degree_le R i).trans (h3 _).le)
      (by have h := cut_card_eq_deficit_of_3reg G h3 R; rw [induceFin_edge_card]; omega)
  have hScard : S.card = 4 := by
    rw [hS, Finset.card_insert_of_notMem (by simp [hne_v_ua, hne_v_ub, hne_v_uc]),
      Finset.card_insert_of_notMem (by simp [hnab, hnac]), Finset.card_pair hnbc]
  have hn_eq : R.card + 10 = n := by
    have hRc : R.card + 1 = G₂.card := Finset.card_erase_add_one hw_G2
    have hsp := Finset.card_sdiff_add_card_eq_card hKV_sub
    have hSC : Sᶜ.card + 4 = n := by
      have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
    change G₂.card + KV.card = Sᶜ.card at hsp; omega
  have hIH_R := ih R.card (by omega) (induceFin G R)
    (induceFin_cliqueFree R htf) (fun i => (induceFin_degree_le R i).trans (h3 _).le)
  rw [hlamR, induceFin_edge_card] at hIH_R
  let IK : Finset (Fin n) := G.neighborFinset u_b ∩ KV
  have hIK_ind : IsIndep G IK := fun x hx y hy hadj => by
    have hbx := (SimpleGraph.mem_neighborFinset G u_b x).mp (Finset.mem_inter.mp hx).1
    have hby := (SimpleGraph.mem_neighborFinset G u_b y).mp (Finset.mem_inter.mp hy).1
    exact htf {u_b, x, y} (SimpleGraph.is3Clique_iff.mpr ⟨u_b, x, y, hbx, hby, hadj, rfl⟩)
  have hno_s_IK : ∀ s ∈ ({u_a, u_c} : Finset (Fin n)), ∀ z ∈ IK, ¬ G.Adj s z := fun s hs z hz hadj => by
    have hzK : z ∈ KV := (Finset.mem_inter.mp hz).2
    have hbz := (SimpleGraph.mem_neighborFinset G u_b z).mp (Finset.mem_inter.mp hz).1
    have hne_sb : s ≠ u_b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl; exact hnab; exact hnbc.symm
    have hsub : ({s, u_b} : Finset _) ⊆ G.neighborFinset z ∩ KVᶜ := fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with htE | htE
      · rw [htE]; refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z s).mpr hadj.symm, Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (hKV_sub hm)) ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with hsE | hsE <;> (rw [hS, hsE]; simp)
      · rw [htE]; exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z u_b).mpr hbz.symm, Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (hKV_sub hm)) (hS ▸ by simp)⟩
    have hc := (Finset.card_pair hne_sb).symm.le.trans ((Finset.card_le_card hsub).trans (hK_nb_le1 z hzK))
    omega
  let I₀ : Finset (Fin n) := {u_a, u_c} ∪ IK
  have hd_uIK : Disjoint ({u_a, u_c} : Finset _) IK := Finset.disjoint_left.mpr fun z hz hIK => by
    have := hKV_sub (Finset.mem_inter.mp hIK).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact (Finset.mem_compl.mp this) (hS ▸ by simp)
  have hI₀_card : I₀.card = 4 := by
    rw [Finset.card_union_of_disjoint hd_uIK, Finset.card_pair hnac, hcb]
  have hI₀_ind : IsIndep G I₀ := fun x hx y hy hadj => by
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hno_ac hadj
      · exact hno_ac hadj.symm
      · exact G.loopless.irrefl _ hadj
    · exact hno_s_IK x hx y hy hadj
    · exact hno_s_IK y hy x hx hadj.symm
    · exact hIK_ind x hx y hy hadj
  have hdisj_I0R : Disjoint I₀ R := Finset.disjoint_left.mpr fun z hz hR => by
    have hzG2 : z ∈ G₂ := Finset.mem_of_mem_erase hR
    rcases Finset.mem_union.mp hz with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hzG2).1) (hS ▸ by simp)
    · exact (Finset.mem_sdiff.mp hzG2).2 (Finset.mem_inter.mp h).2
  have halpha : 4 + indepNum (induceFin G R) ≤ indepNum G := by
    have h := indep_add_finset_disj G I₀ R hdisj_I0R hI₀_ind fun x hx y hy hadj => by
      have hyG2 : y ∈ G₂ := Finset.mem_of_mem_erase hy
      rcases Finset.mem_union.mp hx with hx | hx
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxE | hxE
        · have : y ∈ G.neighborFinset u_a ∩ G₂ := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u_a y).mpr (hxE ▸ hadj), hyG2⟩
          rw [Finset.card_eq_zero.mp hua_G2_0] at this; exact Finset.notMem_empty _ this
        · have : y ∈ G.neighborFinset u_c ∩ G₂ := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u_c y).mpr (hxE ▸ hadj), hyG2⟩
          rw [hw_eq, Finset.mem_singleton] at this; exact (Finset.mem_erase.mp hy).1 this
      · exact hno_KG2 x (Finset.mem_inter.mp hx).2 y hyG2 hadj
    omega
  have hm_ge : (innerEdges G KV).card + (innerEdges G R).card + 9 ≤ G.edgeFinset.card := by
    have hsub_RK : innerEdges G R ⊆ innerEdges G G₂ := fun e he =>
      mem_innerEdges.mpr ⟨(mem_innerEdges.mp he).1, fun z hz => Finset.mem_of_mem_erase ((mem_innerEdges.mp he).2 z hz)⟩
    have hm_G2_ge := Finset.card_le_card hsub_RK
    have hVedges : ({s(v, u_a), s(v, u_b), s(v, u_c)} : Finset (Sym2 (Fin n))) ⊆ G.edgeFinset := fun e he => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact mem_edgeFinset_adj.mpr (by assumption)
    have hVcard : ({s(v, u_a), s(v, u_b), s(v, u_c)} : Finset (Sym2 (Fin n))).card = 3 := by
      have h1 : s(v, u_a) ≠ s(v, u_b) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnab h2; exact hne_v_ub h1
      have h2 : s(v, u_a) ≠ s(v, u_c) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnac h2; exact hne_v_uc h1
      have h3' : s(v, u_b) ≠ s(v, u_c) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnbc h2; exact hne_v_uc h1
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3']
    have hd_KG2 : Disjoint (innerEdges G KV) (innerEdges G G₂) := Finset.disjoint_left.mpr fun e h1 h2 => by
      induction e using Sym2.ind with | h a _ =>
      exact Finset.disjoint_left.mp hdisj_KG2 ((mem_innerEdges.mp h1).2 a (Sym2.mem_mk_left _ _)) ((mem_innerEdges.mp h2).2 a (Sym2.mem_mk_left _ _))
    have hd_C1 : Disjoint (innerEdges G KV ∪ innerEdges G G₂) (cutEdges G KV) := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨_, a, haK, b, hbN, rfl⟩ := mem_cutEdges.mp h2
      rcases Finset.mem_union.mp h1 with h | h
      · exact hbN ((mem_innerEdges.mp h).2 b (Sym2.mem_mk_right _ _))
      · exact Finset.disjoint_left.mp hdisj_KG2 haK ((mem_innerEdges.mp h).2 a (Sym2.mem_mk_left _ _))
    have hd_C2 : Disjoint (innerEdges G KV ∪ innerEdges G G₂ ∪ cutEdges G KV) (cutEdges G G₂) := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨_, a, haG2, b, hbN, rfl⟩ := mem_cutEdges.mp h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h1 with h | h
        · exact Finset.disjoint_left.mp hdisj_KG2 ((mem_innerEdges.mp h).2 a (Sym2.mem_mk_left _ _)) haG2
        · exact hbN ((mem_innerEdges.mp h).2 b (Sym2.mem_mk_right _ _))
      · obtain ⟨he_pq, p, hpK, q, _, heq⟩ := mem_cutEdges.mp h1
        rcases Sym2.eq_iff.mp heq with ⟨hpE, _⟩ | ⟨hpE, _⟩
        · exact Finset.disjoint_left.mp hdisj_KG2 (hpE ▸ hpK) haG2
        · have hadj_pq : G.Adj p q := mem_edgeFinset_adj.mp (heq ▸ he_pq)
          have hqE : a = q ∧ b = p := (Sym2.eq_iff.mp heq).resolve_left (fun h => Finset.disjoint_left.mp hdisj_KG2 (h.1 ▸ hpK) haG2)
          exact hno_KG2 p hpK a haG2 (hqE.1 ▸ hadj_pq)
    have hd_V : Disjoint (innerEdges G KV ∪ innerEdges G G₂ ∪ cutEdges G KV ∪ cutEdges G G₂) {s(v, u_a), s(v, u_b), s(v, u_c)} :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have hv_in : v ∈ e := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl <;> exact Sym2.mem_mk_left _ _
        rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_union.mp h1 with h1 | h1
          · rcases Finset.mem_union.mp h1 with h | h
            · exact (Finset.mem_compl.mp (hKV_sub ((mem_innerEdges.mp h).2 v hv_in))) (hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp ((mem_innerEdges.mp h).2 v hv_in)).1) (hS ▸ by simp)
          · obtain ⟨_, a, haK, _, _, heq⟩ := mem_cutEdges.mp h1
            rcases Sym2.mem_iff.mp (heq ▸ hv_in) with hvE | hvE
            · exact (Finset.mem_compl.mp (hKV_sub (hvE ▸ haK))) (hS ▸ by simp)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with h2 | h2 | h2 <;> rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
        · obtain ⟨_, a, haG2, _, _, heq⟩ := mem_cutEdges.mp h1
          rcases Sym2.mem_iff.mp (heq ▸ hv_in) with hvE | hvE
          · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp (hvE ▸ haG2)).1) (hS ▸ by simp)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h2 | h2 | h2 <;> rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
    have hsub : innerEdges G KV ∪ innerEdges G G₂ ∪ cutEdges G KV ∪ cutEdges G G₂ ∪ {s(v, u_a), s(v, u_b), s(v, u_c)} ⊆ G.edgeFinset :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
        (fun _ h => (mem_innerEdges.mp h).1) (fun _ h => (mem_innerEdges.mp h).1))
        (fun _ h => (mem_cutEdges.mp h).1)) (fun _ h => (mem_cutEdges.mp h).1)) hVedges
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd_V, Finset.card_union_of_disjoint hd_C2,
      Finset.card_union_of_disjoint hd_C1, Finset.card_union_of_disjoint hd_KG2,
      hcut5, hG2_cut_eq, hVcard] at hcard
    omega
  omega

private lemma ht_3reg_cut6_eq_compl {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (h3 : ∀ z : Fin n, G.degree z = 3)
    (v u₀ u₁ u₂ : Fin n) (S : Finset (Fin n)) (hS : S = {v, u₀, u₁, u₂})
    (hv0 : G.Adj v u₀) (hv1 : G.Adj v u₁) (hv2 : G.Adj v u₂)
    (hNv : G.neighborFinset v = {u₀, u₁, u₂})
    (KV : Finset (Fin n)) (hKV_sub : KV ⊆ Sᶜ)
    (hno_KG2 : ∀ z ∈ KV, ∀ w ∈ Sᶜ \ KV, ¬ G.Adj z w)
    (hc_eq2 : ∀ u ∈ ({u₀, u₁, u₂} : Finset (Fin n)), (G.neighborFinset u ∩ KV).card = 2) :
    KV = Sᶜ := by
  apply Finset.Subset.antisymm hKV_sub
  intro z hz; by_contra hzNK
  have hno_u : ∀ (u : Fin n), u ∈ ({u₀, u₁, u₂} : Finset (Fin n)) → G.Adj v u →
      ∀ a ∈ Sᶜ \ KV, G.Adj a u → False := fun u hu hvu a ha ham => by
    have hsub : insert v (insert a (G.neighborFinset u ∩ KV)) ⊆ G.neighborFinset u := fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ht ⊢
      rcases ht with htE | htE | ⟨h, _⟩
      · rw [htE]; exact hvu.symm
      · rw [htE]; exact ham.symm
      · exact h
    have hvN : v ∉ insert a (G.neighborFinset u ∩ KV) := fun hm => by
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp ha).1) (h1 ▸ hS ▸ by simp)
      · exact (Finset.mem_compl.mp (hKV_sub (Finset.mem_inter.mp h2).2)) (hS ▸ by simp)
    have haN : a ∉ G.neighborFinset u ∩ KV := fun hm => (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hm).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hvN, Finset.card_insert_of_notMem haN, hc_eq2 u hu,
      SimpleGraph.card_neighborFinset_eq_degree, h3 u] at hcard; omega
  have hstep : ∀ {a b : Fin n}, G.Walk a b → a ∈ Sᶜ \ KV → b ∈ S → False := fun wp => by
    induction wp with
    | nil => intro ha hb; exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp ha).1) hb
    | @cons a m _ ham _ ihw =>
      intro ha hb
      by_cases hmS : m ∈ S
      · rw [hS] at hmS; simp only [Finset.mem_insert, Finset.mem_singleton] at hmS
        rcases hmS with hmE | hmE | hmE | hmE
        · rw [hmE] at ham
          have : a ∈ ({u₀, u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v a).mpr ham.symm
          exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp ha).1) (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; exact Or.inr this)
        · rw [hmE] at ham; exact hno_u u₀ (by simp) hv0 a ha ham
        · rw [hmE] at ham; exact hno_u u₁ (by simp) hv1 a ha ham
        · rw [hmE] at ham; exact hno_u u₂ (by simp) hv2 a ha ham
      · by_cases hmK : m ∈ KV
        · exact hno_KG2 m hmK a ha ham.symm
        · exact ihw (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hmS, hmK⟩) hb
  obtain ⟨wp⟩ := hconn.preconnected z v
  exact hstep wp (Finset.mem_sdiff.mpr ⟨hz, hzNK⟩) (hS ▸ by simp)

private lemma ht_step_3reg_cut6 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (htf : G.CliqueFree 3) (h3 : ∀ z : Fin n, G.degree z = 3)
    (v u₀ u₁ u₂ : Fin n) (S : Finset (Fin n)) (hS : S = {v, u₀, u₁, u₂})
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hv0 : G.Adj v u₀) (hv1 : G.Adj v u₁) (hv2 : G.Adj v u₂)
    (hNv : G.neighborFinset v = {u₀, u₁, u₂})
    (KV : Finset (Fin n)) (hKV_sub : KV ⊆ Sᶜ)
    (hno_KG2 : ∀ z ∈ KV, ∀ w ∈ Sᶜ \ KV, ¬ G.Adj z w)
    (hDKV : IsDifficult (induceFin G KV)) (hcut6 : (cutEdges G KV).card = 6)
    (hd2_K : ∀ z (hz : z ∈ KV), ∀ s ∈ S, G.Adj z s → (induceFin G KV).degree (KV.equivFin ⟨z, hz⟩) = 2)
    (hK_nb_le1 : ∀ z ∈ KV, (G.neighborFinset z ∩ KVᶜ).card ≤ 1)
    (hc_eq2 : ∀ u ∈ ({u₀, u₁, u₂} : Finset (Fin n)), (G.neighborFinset u ∩ KV).card = 2) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  have hKdef := cut_card_eq_deficit_of_3reg G h3 KV
  obtain ⟨p, q, hp, hq, ⟨eB⟩⟩ := hDKV.deficit_classify.2.2 (by rw [induceFin_edge_card]; omega)
  have hKV_card : KV.card = 16 := by simpa using Fintype.card_congr eB.toEquiv
  have hmK : (innerEdges G KV).card = 21 := by
    rw [← induceFin_edge_card, edgeFinset_card_congr eB, bridgeFin_edge_card, graphL_edge_card]
  have hKV_eq : KV = Sᶜ := ht_3reg_cut6_eq_compl hconn h3 v u₀ u₁ u₂ S hS hv0 hv1 hv2 hNv KV hKV_sub hno_KG2 hc_eq2
  have hScard : S.card = 4 := by
    rw [hS, Finset.card_insert_of_notMem (by simp [G.ne_of_adj hv0, G.ne_of_adj hv1, G.ne_of_adj hv2]),
      Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hn20 : n = 20 := by
    have := Finset.card_compl S; simp only [Fintype.card_fin] at this
    rw [← hKV_eq, hKV_card] at this; omega
  have hm30 : G.edgeFinset.card = 30 := by
    have h := sum_degree_eq_two_edges G
    have hs : ∑ z : Fin n, G.degree z = 60 := by simp [h3, hn20]
    omega
  let toL1 : Fin 8 → Fin n := fun i => (KV.equivFin.symm (eB.symm (finSumFinEquiv (Sum.inl i)))).1
  let toL2 : Fin 8 → Fin n := fun j => (KV.equivFin.symm (eB.symm (finSumFinEquiv (Sum.inr j)))).1
  let L₁ : Finset (Fin n) := Finset.univ.image toL1
  let L₂ : Finset (Fin n) := Finset.univ.image toL2
  have htoL1_inj : Function.Injective toL1 := fun _ _ h =>
    Sum.inl_injective (finSumFinEquiv.injective (eB.symm.injective (KV.equivFin.symm.injective (Subtype.ext h))))
  have htoL2_inj : Function.Injective toL2 := fun _ _ h =>
    Sum.inr_injective (finSumFinEquiv.injective (eB.symm.injective (KV.equivFin.symm.injective (Subtype.ext h))))
  have hL12_disj : Disjoint L₁ L₂ := Finset.disjoint_left.mpr fun z h1 h2 => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
    have := finSumFinEquiv.injective (eB.symm.injective (KV.equivFin.symm.injective (Subtype.ext heq)))
    cases this
  have hL12_union : L₁ ∪ L₂ = KV := by
    have hback : ∀ z (hz : z ∈ KV), ∃ i : Fin 8, toL1 i = z ∨ toL2 i = z := fun z hz => by
      let y := eB (KV.equivFin ⟨z, hz⟩)
      have hy : finSumFinEquiv (finSumFinEquiv.symm y) = y := finSumFinEquiv.apply_symm_apply y
      have heq_y : (KV.equivFin.symm (eB.symm (finSumFinEquiv (finSumFinEquiv.symm y)))).1 = z := by
        rw [hy, eB.symm_apply_apply, Equiv.symm_apply_apply]
      cases hs : finSumFinEquiv.symm y with
      | inl i => exact ⟨i, Or.inl (by dsimp only [toL1]; rw [← hs]; exact heq_y)⟩
      | inr j => exact ⟨j, Or.inr (by dsimp only [toL2]; rw [← hs]; exact heq_y)⟩
    ext z; constructor
    · intro hz; rcases Finset.mem_union.mp hz with h | h <;> obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h <;> exact (KV.equivFin.symm _).2
    · intro hz; obtain ⟨i, hi | hi⟩ := hback z hz
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have hL1_deg2_le3 : ∀ (u : Fin n), u ∈ ({u₀, u₁, u₂} : Finset _) →
      (G.neighborFinset u ∩ L₁).card + (G.neighborFinset u ∩ L₂).card = 2 := fun u hu => by
    have hKV_u := hc_eq2 u hu
    rw [← hL12_union, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint (hL12_disj.mono Finset.inter_subset_right Finset.inter_subset_right)] at hKV_u
    exact hKV_u
  have hdeg2_L1 : ∀ i : Fin 8, (∃ s ∈ S, G.Adj (toL1 i) s) → i ≠ p ∧ graphL.degree i = 2 := fun i ⟨s, hs, hadj⟩ => by
    have hmemK : toL1 i ∈ KV := (KV.equivFin.symm _).2
    have h2 := hd2_K (toL1 i) hmemK s hs hadj
    have hbr : (bridgeFin graphL graphL p q).degree (finSumFinEquiv (Sum.inl i)) = 2 := by
      have heq_idx : eB (KV.equivFin ⟨toL1 i, hmemK⟩) = finSumFinEquiv (Sum.inl i) := by
        dsimp only [toL1]
        rw [Equiv.apply_symm_apply, eB.apply_symm_apply]
      rw [← h2, ← degree_congr eB, heq_idx]
    rw [bridgeFin_degree_inl] at hbr
    by_cases hip : i = p
    · rw [hip, ite_eq_left rfl, hp] at hbr; omega
    · rw [ite_eq_right hip, add_zero] at hbr; exact ⟨hip, hbr⟩
  have hdeg2_L2 : ∀ j : Fin 8, (∃ s ∈ S, G.Adj (toL2 j) s) → j ≠ q ∧ graphL.degree j = 2 := fun j ⟨s, hs, hadj⟩ => by
    have hmemK : toL2 j ∈ KV := (KV.equivFin.symm _).2
    have h2 := hd2_K (toL2 j) hmemK s hs hadj
    have hbr : (bridgeFin graphL graphL p q).degree (finSumFinEquiv (Sum.inr j)) = 2 := by
      have heq_idx : eB (KV.equivFin ⟨toL2 j, hmemK⟩) = finSumFinEquiv (Sum.inr j) := by
        dsimp only [toL2]
        rw [Equiv.apply_symm_apply, eB.apply_symm_apply]
      rw [← h2, ← degree_congr eB, heq_idx]
    rw [bridgeFin_degree_inr] at hbr
    by_cases hjq : j = q
    · rw [hjq, ite_eq_left rfl, hq] at hbr; omega
    · rw [ite_eq_right hjq, add_zero] at hbr; exact ⟨hjq, hbr⟩
  have hsum_L1_le3 : (G.neighborFinset u₀ ∩ L₁).card + (G.neighborFinset u₁ ∩ L₁).card + (G.neighborFinset u₂ ∩ L₁).card ≤ 3 := by
    have hdisj_u : ∀ a b : Fin n, a ≠ b → a ∈ ({u₀, u₁, u₂} : Finset _) → b ∈ ({u₀, u₁, u₂} : Finset _) →
        Disjoint (G.neighborFinset a ∩ L₁) (G.neighborFinset b ∩ L₁) := fun a b hne ha hb =>
      Finset.disjoint_left.mpr fun z h1 h2 => by
        have hzK : z ∈ KV := hL12_union ▸ Finset.mem_union_left _ (Finset.mem_inter.mp h1).2
        have hsub : ({a, b} : Finset _) ⊆ G.neighborFinset z ∩ KVᶜ := fun t ht => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with htE | htE
          · rw [htE]
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z a).mpr ((SimpleGraph.mem_neighborFinset G a z).mp (Finset.mem_inter.mp h1).1).symm,
              Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (hKV_sub hm)) (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; exact Or.inr ha)⟩
          · rw [htE]
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z b).mpr ((SimpleGraph.mem_neighborFinset G b z).mp (Finset.mem_inter.mp h2).1).symm,
              Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (hKV_sub hm)) (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢; exact Or.inr hb)⟩
        have := (Finset.card_pair hne).symm.le.trans ((Finset.card_le_card hsub).trans (hK_nb_le1 z hzK)); omega
    let U₁ := (G.neighborFinset u₀ ∩ L₁) ∪ (G.neighborFinset u₁ ∩ L₁) ∪ (G.neighborFinset u₂ ∩ L₁)
    have hU₁_sub : U₁ ⊆ (({4, 5, 6, 7} : Finset (Fin 8)).erase p).image toL1 := fun z hz => by
      have hzL : z ∈ L₁ := by
        rcases Finset.mem_union.mp hz with h | h
        · rcases Finset.mem_union.mp h with h' | h' <;> exact (Finset.mem_inter.mp h').2
        · exact (Finset.mem_inter.mp h).2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzL
      have hex : ∃ s ∈ S, G.Adj (toL1 i) s := by
        rcases Finset.mem_union.mp hz with h | h
        · rcases Finset.mem_union.mp h with h' | h'
          · exact ⟨u₀, hS ▸ by simp, ((SimpleGraph.mem_neighborFinset G u₀ _).mp (Finset.mem_inter.mp h').1).symm⟩
          · exact ⟨u₁, hS ▸ by simp, ((SimpleGraph.mem_neighborFinset G u₁ _).mp (Finset.mem_inter.mp h').1).symm⟩
        · exact ⟨u₂, hS ▸ by simp, ((SimpleGraph.mem_neighborFinset G u₂ _).mp (Finset.mem_inter.mp h).1).symm⟩
      obtain ⟨hne_p, hd2⟩ := hdeg2_L1 i hex
      exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hne_p, by
        have := (graphL_degree_two_iff i).1.mp hd2
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact this⟩, rfl⟩
    have hp4 : p ∈ ({4, 5, 6, 7} : Finset (Fin 8)) := by
      have := (graphL_degree_two_iff p).1.mp hp
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
    have hcard_le : U₁.card ≤ 3 :=
      (Finset.card_le_card hU₁_sub).trans (Finset.card_image_le.trans (by
        rw [Finset.card_erase_of_mem hp4]; decide))
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hdisj_u u₀ u₂ h02 (by simp) (by simp), hdisj_u u₁ u₂ h12 (by simp) (by simp)⟩),
      Finset.card_union_of_disjoint (hdisj_u u₀ u₁ h01 (by simp) (by simp))] at hcard_le
    exact hcard_le
  have hsum_L2_le3 : (G.neighborFinset u₀ ∩ L₂).card + (G.neighborFinset u₁ ∩ L₂).card + (G.neighborFinset u₂ ∩ L₂).card ≤ 3 := by
    have hdisj_u : ∀ a b : Fin n, a ≠ b → a ∈ ({u₀, u₁, u₂} : Finset _) → b ∈ ({u₀, u₁, u₂} : Finset _) →
        Disjoint (G.neighborFinset a ∩ L₂) (G.neighborFinset b ∩ L₂) := fun a b hne ha hb =>
      Finset.disjoint_left.mpr fun z h1 h2 => by
        have hzK : z ∈ KV := hL12_union ▸ Finset.mem_union_right _ (Finset.mem_inter.mp h1).2
        have hsub : ({a, b} : Finset _) ⊆ G.neighborFinset z ∩ KVᶜ := fun t ht => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with htE | htE
          · rw [htE]
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z a).mpr ((SimpleGraph.mem_neighborFinset G a z).mp (Finset.mem_inter.mp h1).1).symm,
              Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (hKV_sub hm)) (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; exact Or.inr ha)⟩
          · rw [htE]
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z b).mpr ((SimpleGraph.mem_neighborFinset G b z).mp (Finset.mem_inter.mp h2).1).symm,
              Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (hKV_sub hm)) (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢; exact Or.inr hb)⟩
        have := (Finset.card_pair hne).symm.le.trans ((Finset.card_le_card hsub).trans (hK_nb_le1 z hzK)); omega
    let U₂ := (G.neighborFinset u₀ ∩ L₂) ∪ (G.neighborFinset u₁ ∩ L₂) ∪ (G.neighborFinset u₂ ∩ L₂)
    have hU₂_sub : U₂ ⊆ (({4, 5, 6, 7} : Finset (Fin 8)).erase q).image toL2 := fun z hz => by
      have hzL : z ∈ L₂ := by
        rcases Finset.mem_union.mp hz with h | h
        · rcases Finset.mem_union.mp h with h' | h' <;> exact (Finset.mem_inter.mp h').2
        · exact (Finset.mem_inter.mp h).2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzL
      have hex : ∃ s ∈ S, G.Adj (toL2 j) s := by
        rcases Finset.mem_union.mp hz with h | h
        · rcases Finset.mem_union.mp h with h' | h'
          · exact ⟨u₀, hS ▸ by simp, ((SimpleGraph.mem_neighborFinset G u₀ _).mp (Finset.mem_inter.mp h').1).symm⟩
          · exact ⟨u₁, hS ▸ by simp, ((SimpleGraph.mem_neighborFinset G u₁ _).mp (Finset.mem_inter.mp h').1).symm⟩
        · exact ⟨u₂, hS ▸ by simp, ((SimpleGraph.mem_neighborFinset G u₂ _).mp (Finset.mem_inter.mp h).1).symm⟩
      obtain ⟨hne_q, hd2⟩ := hdeg2_L2 j hex
      exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hne_q, by
        have := (graphL_degree_two_iff j).1.mp hd2
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact this⟩, rfl⟩
    have hq4 : q ∈ ({4, 5, 6, 7} : Finset (Fin 8)) := by
      have := (graphL_degree_two_iff q).1.mp hq
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
    have hcard_le : U₂.card ≤ 3 :=
      (Finset.card_le_card hU₂_sub).trans (Finset.card_image_le.trans (by
        rw [Finset.card_erase_of_mem hq4]; decide))
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hdisj_u u₀ u₂ h02 (by simp) (by simp), hdisj_u u₁ u₂ h12 (by simp) (by simp)⟩),
      Finset.card_union_of_disjoint (hdisj_u u₀ u₁ h01 (by simp) (by simp))] at hcard_le
    exact hcard_le
  have hpick_pair : ∃ (a b : Fin n), a ≠ b ∧ a ∈ ({u₀, u₁, u₂} : Finset _) ∧ b ∈ ({u₀, u₁, u₂} : Finset _) ∧
      (G.neighborFinset a ∩ L₁).card + (G.neighborFinset b ∩ L₁).card ≤ 2 ∧
      (G.neighborFinset a ∩ L₂).card + (G.neighborFinset b ∩ L₂).card ≤ 2 := by
    have s0 := hL1_deg2_le3 u₀ (by simp)
    have s1 := hL1_deg2_le3 u₁ (by simp)
    have s2 := hL1_deg2_le3 u₂ (by simp)
    by_cases h : (G.neighborFinset u₀ ∩ L₁).card + (G.neighborFinset u₁ ∩ L₁).card ≤ 2 ∧
        (G.neighborFinset u₀ ∩ L₂).card + (G.neighborFinset u₁ ∩ L₂).card ≤ 2
    · exact ⟨u₀, u₁, h01, by simp, by simp, h.1, h.2⟩
    · by_cases h' : (G.neighborFinset u₀ ∩ L₁).card + (G.neighborFinset u₂ ∩ L₁).card ≤ 2 ∧
          (G.neighborFinset u₀ ∩ L₂).card + (G.neighborFinset u₂ ∩ L₂).card ≤ 2
      · exact ⟨u₀, u₂, h02, by simp, by simp, h'.1, h'.2⟩
      · exact ⟨u₁, u₂, h12, by simp, by simp, by omega, by omega⟩
  obtain ⟨u_x, u_y, hxy_ne, hxS, hyS, hsum1, hsum2⟩ := hpick_pair
  have hxS' : u_x ∈ S := by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at hxS ⊢; exact Or.inr hxS
  have hyS' : u_y ∈ S := by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at hyS ⊢; exact Or.inr hyS
  have hno_xy : ¬ G.Adj u_x u_y := fun h => by
    have hvx : G.Adj v u_x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hxS; rcases hxS with rfl | rfl | rfl <;> assumption
    have hvy : G.Adj v u_y := by simp only [Finset.mem_insert, Finset.mem_singleton] at hyS; rcases hyS with rfl | rfl | rfl <;> assumption
    exact htf {v, u_x, u_y} (SimpleGraph.is3Clique_iff.mpr ⟨v, u_x, u_y, hvx, hvy, h, rfl⟩)
  let T₁ : Finset (Fin 8) := insert p (Finset.univ.filter fun i : Fin 8 => G.Adj u_x (toL1 i) ∨ G.Adj u_y (toL1 i))
  let T₂ : Finset (Fin 8) := Finset.univ.filter fun j : Fin 8 => G.Adj u_x (toL2 j) ∨ G.Adj u_y (toL2 j)
  have hT1_le3 : T₁.card ≤ 3 := by
    let F₁ := Finset.univ.filter fun i : Fin 8 => G.Adj u_x (toL1 i) ∨ G.Adj u_y (toL1 i)
    have hsub : F₁.image toL1 ⊆ (G.neighborFinset u_x ∩ L₁) ∪ (G.neighborFinset u_y ∩ L₁) := fun z hz => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      rcases (Finset.mem_filter.mp hi).2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u_x _).mpr h, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u_y _).mpr h, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    have hF1 : F₁.card ≤ 2 := by
      rw [← Finset.card_image_of_injective F₁ htoL1_inj]
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans hsum1)
    exact (Finset.card_insert_le p F₁).trans (by omega)
  have hT2_le3 : T₂.card ≤ 3 := by
    have hsub : T₂.image toL2 ⊆ (G.neighborFinset u_x ∩ L₂) ∪ (G.neighborFinset u_y ∩ L₂) := fun z hz => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      rcases (Finset.mem_filter.mp hj).2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u_x _).mpr h, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u_y _).mpr h, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
    have hT2 : T₂.card ≤ 2 := by
      rw [← Finset.card_image_of_injective T₂ htoL2_inj]
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans hsum2)
    omega
  have hT1_deg : ∀ i ∈ T₁, graphL.degree i = 2 := fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hp
    · rcases (Finset.mem_filter.mp hi').2 with h | h
      · exact (hdeg2_L1 i ⟨u_x, hxS', h.symm⟩).2
      · exact (hdeg2_L1 i ⟨u_y, hyS', h.symm⟩).2
  have hT2_deg : ∀ j ∈ T₂, graphL.degree j = 2 := fun j hj => by
    rcases (Finset.mem_filter.mp hj).2 with h | h
    · exact (hdeg2_L2 j ⟨u_x, hxS', h.symm⟩).2
    · exact (hdeg2_L2 j ⟨u_y, hyS', h.symm⟩).2
  obtain ⟨J₁, hJ1d, hJ1i, hJ1c⟩ := graphL_delete_three_deg2 T₁ hT1_le3 hT1_deg
  obtain ⟨J₂, hJ2d, hJ2i, hJ2c⟩ := graphL_delete_three_deg2 T₂ hT2_le3 hT2_deg
  let I₁ := J₁.image toL1
  let I₂ := J₂.image toL2
  let I : Finset (Fin n) := {u_x, u_y} ∪ (I₁ ∪ I₂)
  have hd12 : Disjoint I₁ I₂ := hL12_disj.mono (Finset.image_subset_image (Finset.subset_univ _)) (Finset.image_subset_image (Finset.subset_univ _))
  have hdUI : Disjoint ({u_x, u_y} : Finset _) (I₁ ∪ I₂) := Finset.disjoint_left.mpr fun z hz hI => by
    have hzS : z ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have hzK : z ∈ KV := by
      rw [← hL12_union]
      rcases Finset.mem_union.mp hI with h | h <;> obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    exact (Finset.mem_compl.mp (hKV_sub hzK)) hzS
  have hI_card : I.card = 8 := by
    rw [Finset.card_union_of_disjoint hdUI, Finset.card_pair hxy_ne,
      Finset.card_union_of_disjoint hd12,
      Finset.card_image_of_injective _ htoL1_inj, Finset.card_image_of_injective _ htoL2_inj, hJ1c, hJ2c]
  have hI_ind : IsIndep G I := fun a ha b hb hadj => by
    have hno_u : ∀ u, (u = u_x ∨ u = u_y) → ∀ z ∈ I₁ ∪ I₂, ¬ G.Adj u z := fun u hu z hz h => by
      rcases Finset.mem_union.mp hz with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
        exact Finset.disjoint_left.mp hJ1d hi (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases hu with rfl | rfl <;> [exact Or.inl h; exact Or.inr h]⟩))
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.disjoint_left.mp hJ2d hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases hu with rfl | rfl <;> [exact Or.inl h; exact Or.inr h]⟩)
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hno_xy hadj
      · exact hno_xy hadj.symm
      · exact G.loopless.irrefl _ hadj
    · exact hno_u a (by simpa using ha) b hb hadj
    · exact hno_u b (by simpa using hb) a ha hadj.symm
    · rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have hbr : (bridgeFin graphL graphL p q).Adj (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) := by
          have : (induceFin G KV).Adj (KV.equivFin ⟨toL1 i, (KV.equivFin.symm _).2⟩) (KV.equivFin ⟨toL1 j, (KV.equivFin.symm _).2⟩) := by
            change G.Adj (KV.equivFin.symm (KV.equivFin _)).1 (KV.equivFin.symm (KV.equivFin _)).1
            rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hadj
          simpa [toL1] using eB.map_adj_iff.mpr this
        exact hJ1i i hi j hj (by simpa [bridgeFin] using hbr)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        have hbr : (bridgeFin graphL graphL p q).Adj (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) := by
          have : (induceFin G KV).Adj (KV.equivFin ⟨toL1 i, (KV.equivFin.symm _).2⟩) (KV.equivFin ⟨toL2 j, (KV.equivFin.symm _).2⟩) := by
            change G.Adj (KV.equivFin.symm (KV.equivFin _)).1 (KV.equivFin.symm (KV.equivFin _)).1
            rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hadj
          simpa [toL1, toL2] using eB.map_adj_iff.mpr this
        have hip : i = p := (by simpa [bridgeFin] using hbr : i = p ∧ j = q).1
        exact Finset.disjoint_left.mp hJ1d hi (hip ▸ Finset.mem_insert_self p _)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have hbr : (bridgeFin graphL graphL p q).Adj (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) := by
          have : (induceFin G KV).Adj (KV.equivFin ⟨toL2 i, (KV.equivFin.symm _).2⟩) (KV.equivFin ⟨toL1 j, (KV.equivFin.symm _).2⟩) := by
            change G.Adj (KV.equivFin.symm (KV.equivFin _)).1 (KV.equivFin.symm (KV.equivFin _)).1
            rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hadj
          simpa [toL1, toL2] using eB.map_adj_iff.mpr this
        have hjp : j = p := (by simpa [bridgeFin] using hbr : i = q ∧ j = p).2
        exact Finset.disjoint_left.mp hJ1d hj (hjp ▸ Finset.mem_insert_self p _)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have hbr : (bridgeFin graphL graphL p q).Adj (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) := by
          have : (induceFin G KV).Adj (KV.equivFin ⟨toL2 i, (KV.equivFin.symm _).2⟩) (KV.equivFin ⟨toL2 j, (KV.equivFin.symm _).2⟩) := by
            change G.Adj (KV.equivFin.symm (KV.equivFin _)).1 (KV.equivFin.symm (KV.equivFin _)).1
            rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hadj
          simpa [toL2] using eB.map_adj_iff.mpr this
        exact hJ2i i hi j hj (by simpa [bridgeFin] using hbr)
  have halpha : 8 ≤ indepNum G := hI_card ▸ card_le_indepNum hI_ind
  omega

private lemma ht_step_3reg {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (htf : G.CliqueFree 3) (h3 : ∀ z : Fin n, G.degree z = 3)
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ z, H.degree z ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  have : Nonempty (Fin n) := hconn.nonempty
  obtain ⟨v⟩ := this
  have hNv_card : (G.neighborFinset v).card = 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), h3 v]
  obtain ⟨u₀, u₁, u₂, h01, h02, h12, hNv⟩ := Finset.card_eq_three.mp hNv_card
  have hv0 : G.Adj v u₀ := (SimpleGraph.mem_neighborFinset G v u₀).mp (hNv ▸ by simp)
  have hv1 : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp (hNv ▸ by simp)
  have hv2 : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp (hNv ▸ by simp)
  let S : Finset (Fin n) := {v, u₀, u₁, u₂}
  have hScard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hv0, G.ne_of_adj hv1, G.ne_of_adj hv2]),
      Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hSC_card : Sᶜ.card + 4 = n := by
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
  have hinner : (innerEdges G S).card = 3 := by
    have hset : innerEdges G S = {s(v, u₀), s(v, u₁), s(v, u₂)} := by
      ext e; simp only [mem_innerEdges, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨heG, hall⟩
        induction e using Sym2.ind with | h a b =>
        have hadj := mem_edgeFinset_adj.mp heG
        have ha : a ∈ S := hall a (Sym2.mem_mk_left _ _)
        have hb : b ∈ S := hall b (Sym2.mem_mk_right _ _)
        have hno_u : ∀ x y, G.Adj v x → G.Adj v y → ¬ G.Adj x y := fun x y hx hy h =>
          htf {v, x, y} (SimpleGraph.is3Clique_iff.mpr ⟨v, x, y, hx, hy, h, rfl⟩)
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        · exact absurd hadj (G.loopless.irrefl _)
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · left; exact Sym2.eq_swap
        · exact absurd hadj (G.loopless.irrefl _)
        · exact absurd hadj (hno_u _ _ hv0 hv1)
        · exact absurd hadj (hno_u _ _ hv0 hv2)
        · right; left; exact Sym2.eq_swap
        · exact absurd hadj (hno_u _ _ hv1 hv0)
        · exact absurd hadj (G.loopless.irrefl _)
        · exact absurd hadj (hno_u _ _ hv1 hv2)
        · right; right; exact Sym2.eq_swap
        · exact absurd hadj (hno_u _ _ hv2 hv0)
        · exact absurd hadj (hno_u _ _ hv2 hv1)
        · exact absurd hadj (G.loopless.irrefl _)
      · rintro (rfl | rfl | rfl)
        · exact ⟨mem_edgeFinset_adj.mpr hv0, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]⟩
        · exact ⟨mem_edgeFinset_adj.mpr hv1, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]⟩
        · exact ⟨mem_edgeFinset_adj.mpr hv2, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]⟩
    have h1 : s(v, u₀) ≠ s(v, u₁) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact h01 h2; exact G.ne_of_adj hv1 h1
    have h2 : s(v, u₀) ≠ s(v, u₂) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact h02 h2; exact G.ne_of_adj hv2 h1
    have h3' : s(v, u₁) ≠ s(v, u₂) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact h12 h2; exact G.ne_of_adj hv2 h1
    rw [hset, Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3']
  have hcut_card : (cutEdges G S).card = 6 := by
    have := cut_card_eq_deficit_of_3reg G h3 S; omega
  have hsplit := edgeFinset_card_split G S
  have hlam_le1 : numDiffComps (induceFin G Sᶜ) ≤ 1 := by
    have hsum := sum_diff_comp_cuts_le G S
    let D := Finset.univ.filter fun K : (induceFin G Sᶜ).ConnectedComponent =>
      IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))
    have h4 : 4 * D.card ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := by
      calc 4 * D.card = ∑ _K ∈ D, 4 := by simp [mul_comm]
        _ ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := Finset.sum_le_sum fun K hK => by
            have hDK := isDifficult_compSet G Sᶜ K (Finset.mem_filter.mp hK).2
            have hdef := hDK.basic_props.2.2.2.2.2; rw [induceFin_edge_card] at hdef
            have hc := cut_card_eq_deficit_of_3reg G h3 (compSet G Sᶜ K); omega
    have hle := h4.trans (hsum.trans (le_of_eq hcut_card))
    dsimp only [numDiffComps, D] at *; omega
  by_cases hlam0 : numDiffComps (induceFin G Sᶜ) = 0
  · have hIH := ih Sᶜ.card (by omega) (induceFin G Sᶜ)
      (induceFin_cliqueFree Sᶜ htf) (fun i => (induceFin_degree_le Sᶜ i).trans (h3 _).le)
    rw [hlam0, induceFin_edge_card] at hIH
    have hadd_v : 1 + indepNum (induceFin G Sᶜ) ≤ indepNum G := by
      have h := indep_add_finset_disj G {v} Sᶜ
        (Finset.disjoint_left.mpr fun z hz hC => by rw [Finset.mem_singleton.mp hz] at hC; exact (Finset.mem_compl.mp hC) (by simp [S]))
        (fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact G.loopless.irrefl _)
        (fun a ha b hb hadj => by
          rw [Finset.mem_singleton.mp ha] at hadj
          have hb' : b ∈ ({u₀, u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj
          exact (Finset.mem_compl.mp hb) (by simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb' ⊢; exact Or.inr hb'))
      simpa using h
    omega
  · obtain ⟨K, hK⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hlam0)
    have hDK := (Finset.mem_filter.mp hK).2
    let KV := compSet G Sᶜ K
    obtain ⟨hDKV, hd2_K, hnb_K⟩ := diff_comp_cut_props G (fun z => (h3 z).le) S K hDK
    have hKV_sub : KV ⊆ Sᶜ := compSet_subset G Sᶜ K
    have hno_KG2 : ∀ z ∈ KV, ∀ w ∈ Sᶜ \ KV, ¬ G.Adj z w := fun z hz w hw hadj =>
      compSet_no_adj_other G Sᶜ K hz (Finset.mem_sdiff.mp hw).1 (Finset.mem_sdiff.mp hw).2 hadj
    have hcut_ge4 : 4 ≤ (cutEdges G KV).card := by
      have hdef := hDKV.basic_props.2.2.2.2.2; rw [induceFin_edge_card] at hdef
      change 4 + 2 * (innerEdges G KV).card ≤ 3 * KV.card at hdef
      have hc := cut_card_eq_deficit_of_3reg G h3 KV; omega
    have hcut_le6 : (cutEdges G KV).card ≤ 6 :=
      (Finset.card_le_card (cutEdges_compSet_subset G S K)).trans (le_of_eq hcut_card)
    have hci_le2 : ∀ u ∈ ({u₀, u₁, u₂} : Finset (Fin n)), (G.neighborFinset u ∩ KV).card ≤ 2 := fun u hu => by
      have huv : G.Adj v u := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with huE | huE | huE
        · rw [huE]; exact hv0
        · rw [huE]; exact hv1
        · rw [huE]; exact hv2
      have hins : insert v (G.neighborFinset u ∩ KV) ⊆ G.neighborFinset u := fun z hz => by
        rcases Finset.mem_insert.mp hz with hzE | h
        · rw [hzE]; exact (SimpleGraph.mem_neighborFinset G u v).mpr huv.symm
        · exact (Finset.mem_inter.mp h).1
      have hvN : v ∉ G.neighborFinset u ∩ KV := fun hm => (Finset.mem_compl.mp (hKV_sub (Finset.mem_inter.mp hm).2)) (by simp [S])
      have hc := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hvN, SimpleGraph.card_neighborFinset_eq_degree, h3 u] at hc; omega
    have hcut_sum : (cutEdges G KV).card =
        (G.neighborFinset u₀ ∩ KV).card + (G.neighborFinset u₁ ∩ KV).card + (G.neighborFinset u₂ ∩ KV).card := by
      have h := cut_card_eq_sum_nb G KV {u₀, u₁, u₂}
        (Finset.disjoint_left.mpr fun z hz hU => (Finset.mem_compl.mp (hKV_sub hz))
          (by simp only [S, Finset.mem_insert, Finset.mem_singleton] at hU ⊢; exact Or.inr hU))
        (fun a ha b hadj hbN => by
          have hbS : b ∈ S := (hnb_K a ha).2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a b).mpr hadj, Finset.mem_compl.mpr hbN⟩)
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hbS ⊢
          rcases hbS with hbE | hbE | hbE | hbE
          · rw [hbE] at hadj
            have : a ∈ ({u₀, u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v a).mpr hadj.symm
            exact absurd (by simp only [S, Finset.mem_insert, Finset.mem_singleton] at this ⊢; exact Or.inr this) (Finset.mem_compl.mp (hKV_sub ha))
          · exact Or.inl hbE
          · exact Or.inr (Or.inl hbE)
          · exact Or.inr (Or.inr hbE))
      rw [h, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]), Finset.sum_singleton]; omega
    have hc0 := hci_le2 u₀ (by simp)
    have hc1 := hci_le2 u₁ (by simp)
    have hc2 := hci_le2 u₂ (by simp)
    have hS012 : S = {v, u₀, u₁, u₂} := rfl
    have hS021 : S = {v, u₀, u₂, u₁} := Finset.ext fun _ => by simp only [S, Finset.mem_insert, Finset.mem_singleton, or_comm]
    have hS102 : S = {v, u₁, u₀, u₂} := Finset.ext fun _ => by simp only [S, Finset.mem_insert, Finset.mem_singleton, or_left_comm]
    have hS120 : S = {v, u₁, u₂, u₀} := Finset.ext fun _ => by simp only [S, Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
    have hS201 : S = {v, u₂, u₀, u₁} := Finset.ext fun _ => by simp only [S, Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
    have hS210 : S = {v, u₂, u₁, u₀} := Finset.ext fun _ => by simp only [S, Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
    have hNv021 : G.neighborFinset v = {u₀, u₂, u₁} := by rw [hNv]; exact Finset.ext fun _ => by simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
    have hNv102 : G.neighborFinset v = {u₁, u₀, u₂} := by rw [hNv]; exact Finset.ext fun _ => by simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm]
    have hNv120 : G.neighborFinset v = {u₁, u₂, u₀} := by rw [hNv]; exact Finset.ext fun _ => by simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
    have hNv201 : G.neighborFinset v = {u₂, u₀, u₁} := by rw [hNv]; exact Finset.ext fun _ => by simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
    have hNv210 : G.neighborFinset v = {u₂, u₁, u₀} := by rw [hNv]; exact Finset.ext fun _ => by simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
    by_cases h4 : (cutEdges G KV).card = 4
    · by_cases h220 : (G.neighborFinset u₀ ∩ KV).card = 2 ∧ (G.neighborFinset u₁ ∩ KV).card = 2
      · exact ht_step_3reg_cut4_220 htf h3 v u₀ u₁ u₂ S hS012 h01 h02 h12 hv0 hv1 hv2 hNv KV hKV_sub hno_KG2 hDKV h4 h220.1 h220.2 (by omega) ih
      · by_cases h202 : (G.neighborFinset u₀ ∩ KV).card = 2 ∧ (G.neighborFinset u₂ ∩ KV).card = 2
        · exact ht_step_3reg_cut4_220 htf h3 v u₀ u₂ u₁ S hS021 h02 h01 h12.symm hv0 hv2 hv1 hNv021 KV hKV_sub hno_KG2 hDKV h4 h202.1 h202.2 (by omega) ih
        · by_cases h022 : (G.neighborFinset u₁ ∩ KV).card = 2 ∧ (G.neighborFinset u₂ ∩ KV).card = 2
          · exact ht_step_3reg_cut4_220 htf h3 v u₁ u₂ u₀ S hS120 h12 h01.symm h02.symm hv1 hv2 hv0 hNv120 KV hKV_sub hno_KG2 hDKV h4 h022.1 h022.2 (by omega) ih
          · by_cases h0_2 : (G.neighborFinset u₀ ∩ KV).card = 2
            · exact ht_step_3reg_cut4_211 htf h3 v u₀ u₁ u₂ S hS012 h01 h02 h12 hv0 hv1 hv2 hNv KV hKV_sub hno_KG2 hDKV h4 hd2_K h0_2 (by omega) (by omega) ih
            · by_cases h1_2 : (G.neighborFinset u₁ ∩ KV).card = 2
              · exact ht_step_3reg_cut4_211 htf h3 v u₁ u₀ u₂ S hS102 h01.symm h12 h02 hv1 hv0 hv2 hNv102 KV hKV_sub hno_KG2 hDKV h4 hd2_K h1_2 (by omega) (by omega) ih
              · exact ht_step_3reg_cut4_211 htf h3 v u₂ u₀ u₁ S hS201 h02.symm h12.symm h01 hv2 hv0 hv1 hNv201 KV hKV_sub hno_KG2 hDKV h4 hd2_K (by omega) (by omega) (by omega) ih
    · by_cases h5 : (cutEdges G KV).card = 5
      · by_cases h0_1 : (G.neighborFinset u₀ ∩ KV).card = 1
        · exact ht_step_3reg_cut5_221 htf h3 v u₁ u₂ u₀ S hS120 h12 h01.symm h02.symm hv1 hv2 hv0 hNv120 KV hKV_sub hno_KG2 (fun z hz => (hnb_K z hz).1) hDKV h5 (by omega) (by omega) h0_1 ih
        · by_cases h1_1 : (G.neighborFinset u₁ ∩ KV).card = 1
          · exact ht_step_3reg_cut5_221 htf h3 v u₀ u₂ u₁ S hS021 h02 h01 h12.symm hv0 hv2 hv1 hNv021 KV hKV_sub hno_KG2 (fun z hz => (hnb_K z hz).1) hDKV h5 (by omega) (by omega) h1_1 ih
          · exact ht_step_3reg_cut5_221 htf h3 v u₀ u₁ u₂ S hS012 h01 h02 h12 hv0 hv1 hv2 hNv KV hKV_sub hno_KG2 (fun z hz => (hnb_K z hz).1) hDKV h5 (by omega) (by omega) (by omega) ih
      · have h6 : (cutEdges G KV).card = 6 := by omega
        exact ht_step_3reg_cut6 hconn htf h3 v u₀ u₁ u₂ S hS012 h01 h02 h12 hv0 hv1 hv2 hNv KV hKV_sub hno_KG2 hDKV h6 hd2_K (fun z hz => (hnb_K z hz).1)
          (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> omega)

/-- **Heckman–Thomas (2001) Main Theorem on `Fin n`:**
Every triangle-free subcubic graph `G : SimpleGraph (Fin n)` satisfies
`4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G`. -/
private lemma heckman_thomas_bound_fin : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.CliqueFree 3 → (∀ v : Fin n, G.degree v ≤ 3) →
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G htf hdeg
    by_cases h0 : n = 0
    · subst h0; omega
    have hpos : 0 < n := Nat.pos_of_ne_zero h0
    have hne_fin : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    by_cases hconn : G.Connected
    · by_cases hD : IsDifficult G
      · have hlam1 : numDiffComps G = 1 := hD.connected_numDiffComps
        have heq := hD.basic_props.2.2.2.2.1; omega
      · by_cases hdeg0 : ∃ v : Fin n, G.degree v = 0
        · obtain ⟨v, hv⟩ := hdeg0
          have hn1 : n = 1 := by
            by_contra hne
            have : ∃ w : Fin n, w ≠ v := ⟨if v = ⟨0, hpos⟩ then ⟨1, by omega⟩ else ⟨0, hpos⟩,
              by split_ifs with h
                 · intro he; have := congrArg Fin.val he; simp [h] at this
                 · exact fun he => h he.symm⟩
            obtain ⟨w, hw⟩ := this
            obtain ⟨wp⟩ := hconn.preconnected v w
            cases wp with
            | nil => exact hw rfl
            | @cons _ m _ hvm _ =>
              have hmem : m ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v m).mpr hvm
              have hempty : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), hv])
              rw [hempty] at hmem
              exact Finset.notMem_empty _ hmem
          have h1 : 1 ≤ indepNum G := by
            have := card_le_indepNum (G := G) (I := {v}) (fun a ha b hb h => by
              rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at h; exact G.loopless.irrefl _ h)
            simpa using this
          omega
        · push Not at hdeg0
          by_cases hdeg1 : ∃ v : Fin n, G.degree v = 1
          · obtain ⟨v, hv⟩ := hdeg1
            obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), hv])
            have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp (hu_eq ▸ Finset.mem_singleton_self u)
            let S : Finset (Fin n) := {v, u}
            have hScard : S.card = 2 := Finset.card_pair (G.ne_of_adj hvu)
            have hSC : Sᶜ.card + 2 = n := by
              have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
              have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
            have hIH := ih Sᶜ.card (by omega) (induceFin G Sᶜ)
              (induceFin_cliqueFree Sᶜ htf) (fun i => (induceFin_degree_le Sᶜ i).trans (hdeg _))
            rw [induceFin_edge_card] at hIH
            have hadd_v : 1 + indepNum (induceFin G Sᶜ) ≤ indepNum G := by
              have h := indep_add_finset_disj G {v} Sᶜ
                (Finset.disjoint_left.mpr fun z hz hC => by rw [Finset.mem_singleton.mp hz] at hC; exact (Finset.mem_compl.mp hC) (by simp [S]))
                (fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact G.loopless.irrefl _)
                (fun a ha b hb hadj => by
                  rw [Finset.mem_singleton.mp ha] at hadj
                  have : b = u := Finset.mem_singleton.mp (hu_eq ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj)
                  exact (Finset.mem_compl.mp hb) (this ▸ by simp [S]))
              simpa using h
            have hsplit := edgeFinset_card_split G S
            have hinner_ge1 : 1 ≤ (innerEdges G S).card :=
              Finset.card_pos.mpr ⟨s(v, u), mem_innerEdges.mpr ⟨mem_edgeFinset_adj.mpr hvu, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]⟩⟩
            have hcut_sub : ∀ K : (induceFin G Sᶜ).ConnectedComponent,
                IsDifficult (induceFin G (compSet G Sᶜ K)) → (cutEdges G S).card ≥ 1 := fun K _ =>
              diff_comp_cut_ge_one_of_connected G hconn S ⟨v, by simp [S]⟩ K |>.trans (Finset.card_le_card (cutEdges_compSet_subset G S K))
            have hcut_le2 : (cutEdges G S).card ≤ 2 := by
              have hsum := sum_degree_eq_two_inner_add_cut G S
              have hs : ∑ z ∈ S, G.degree z = G.degree v + G.degree u := by
                rw [Finset.sum_pair (G.ne_of_adj hvu)]
              have := hdeg u; omega
            have hlam_le_cut : numDiffComps (induceFin G Sᶜ) ≤ (cutEdges G S).card := by
              have hsum := sum_diff_comp_cuts_le G S
              let D := Finset.univ.filter fun K : (induceFin G Sᶜ).ConnectedComponent =>
                IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))
              have h1 : D.card ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := by
                calc D.card = ∑ _K ∈ D, 1 := by simp
                  _ ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := Finset.sum_le_sum fun K _ =>
                      diff_comp_cut_ge_one_of_connected G hconn S ⟨v, by simp [S]⟩ K
              have hle := h1.trans hsum
              dsimp only [numDiffComps, D] at *; omega
            omega
          · have hdeg23 : ∀ v : Fin n, 2 ≤ G.degree v ∧ G.degree v ≤ 3 := fun v => by
              have h0' := hdeg0 v
              have h1' : G.degree v ≠ 1 := fun h => hdeg1 ⟨v, h⟩
              have := hdeg v; omega
            by_cases hbr : ∃ KV : Finset (Fin n), IsDifficult (induceFin G KV) ∧ (cutEdges G KV).card = 1
            · obtain ⟨KV, hDKV, hcut1⟩ := hbr
              exact ht_step_bridge hconn htf hdeg23 hD KV hDKV hcut1 ih
            · have hno_bridge : ∀ KV : Finset (Fin n), IsDifficult (induceFin G KV) → 2 ≤ (cutEdges G KV).card := fun KV hDKV => by
                have hne1 : (cutEdges G KV).card ≠ 1 := fun h1 => hbr ⟨KV, hDKV, h1⟩
                have hne0 : (cutEdges G KV).card ≠ 0 := fun h0' => by
                  have hKV_ne : KV.Nonempty := by
                    have hp := hDKV.basic_props.1
                    exact Finset.card_pos.mp hp
                  have hKV_univ : KV = Finset.univ := by
                    ext z; simp only [Finset.mem_univ, iff_true]; by_contra hzN
                    obtain ⟨x, hx⟩ := hKV_ne
                    obtain ⟨wp⟩ := hconn.preconnected x z
                    have hs : ∀ {a b : Fin n}, G.Walk a b → a ∈ KV → b ∉ KV → (cutEdges G KV).Nonempty := fun w => by
                      induction w with
                      | nil => intro ha hb; exact absurd ha hb
                      | @cons a m _ ham _ ihw =>
                        intro ha hb; by_cases hm : m ∈ KV
                        · exact ihw hm hb
                        · exact ⟨s(a, m), mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr ham, a, ha, m, hm, rfl⟩⟩
                    have hne := hs wp hx hzN
                    rw [Finset.card_eq_zero.mp h0'] at hne; exact Finset.not_nonempty_empty hne
                  have heqG : G ≃g induceFin G KV := {
                    toFun := fun x => KV.equivFin ⟨x, hKV_univ ▸ Finset.mem_univ x⟩
                    invFun := fun i => (KV.equivFin.symm i).1
                    left_inv := fun _ => by simp
                    right_inv := fun _ => by simp
                    map_rel_iff' := fun {_ _} => by show G.Adj _ _ ↔ _; simp
                  }
                  obtain ⟨m, H, hH, ⟨eH⟩⟩ := hDKV
                  exact hD ⟨m, H, hH, ⟨heqG.trans eH⟩⟩
                omega
              by_cases hex2 : ∃ v : Fin n, G.degree v = 2
              · obtain ⟨v, hv⟩ := hex2
                obtain ⟨u₁, u₂, hnu1, hNv⟩ := Finset.card_eq_two.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), hv])
                have hv1 : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp (hNv ▸ by simp)
                have hv2 : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp (hNv ▸ by simp)
                rcases (show G.degree u₁ = 2 ∨ G.degree u₁ = 3 by have := hdeg23 u₁; omega) with hd1 | hd1 <;>
                  rcases (show G.degree u₂ = 2 ∨ G.degree u₂ = 3 by have := hdeg23 u₂; omega) with hd2 | hd2
                · obtain ⟨a, b, hab, hNu1⟩ := Finset.card_eq_two.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), hd1])
                  have hv_in1 : v ∈ ({a, b} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ v).mpr hv1.symm
                  have hex_x : ∃ x, v ≠ x ∧ G.neighborFinset u₁ = {v, x} := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in1
                    rcases hv_in1 with rfl | rfl
                    · exact ⟨b, hab, hNu1⟩
                    · exact ⟨a, hab.symm, by rw [hNu1, Finset.pair_comm]⟩
                  obtain ⟨x, hvx, hNu1'⟩ := hex_x
                  obtain ⟨c, d, hcd, hNu2⟩ := Finset.card_eq_two.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), hd2])
                  have hv_in2 : v ∈ ({c, d} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ v).mpr hv2.symm
                  have hex_y : ∃ y, v ≠ y ∧ G.neighborFinset u₂ = {v, y} := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in2
                    rcases hv_in2 with rfl | rfl
                    · exact ⟨d, hcd, hNu2⟩
                    · exact ⟨c, hcd.symm, by rw [hNu2, Finset.pair_comm]⟩
                  obtain ⟨y, hvy, hNu2'⟩ := hex_y
                  have hu1y : u₁ ≠ y := fun h => by
                    have hy : G.Adj u₂ y := (SimpleGraph.mem_neighborFinset G u₂ y).mp (hNu2' ▸ by simp)
                    exact htf {v, u₁, u₂} (SimpleGraph.is3Clique_iff.mpr ⟨v, u₁, u₂, hv1, hv2, h ▸ hy.symm, rfl⟩)
                  have hu2x : u₂ ≠ x := fun h => by
                    have hx : G.Adj u₁ x := (SimpleGraph.mem_neighborFinset G u₁ x).mp (hNu1' ▸ by simp)
                    exact htf {v, u₁, u₂} (SimpleGraph.is3Clique_iff.mpr ⟨v, u₁, u₂, hv1, hv2, h ▸ hx, rfl⟩)
                  exact ht_step_deg2_22 hconn htf hdeg23 hD hno_bridge v u₁ u₂ x y hnu1 hvx hvy hu1y hu2x hNv hNu1' hNu2' ih
                · obtain ⟨a, b, hab, hNu1⟩ := Finset.card_eq_two.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), hd1])
                  have hv_in1 : v ∈ ({a, b} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ v).mpr hv1.symm
                  have hex_x : ∃ x, G.neighborFinset u₁ = {v, x} := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in1
                    rcases hv_in1 with rfl | rfl
                    · exact ⟨b, hNu1⟩
                    · exact ⟨a, by rw [hNu1, Finset.pair_comm]⟩
                  obtain ⟨x, hNu1'⟩ := hex_x
                  have hcard_er : ((G.neighborFinset u₂).erase v).card = 2 := by
                    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u₂ v).mpr hv2.symm),
                      SimpleGraph.card_neighborFinset_eq_degree, hd2]
                  obtain ⟨y₁, y₂, hy12, hNu2e⟩ := Finset.card_eq_two.mp hcard_er
                  have hNu2' : G.neighborFinset u₂ = {v, y₁, y₂} := by
                    rw [← Finset.insert_erase ((SimpleGraph.mem_neighborFinset G u₂ v).mpr hv2.symm), hNu2e]
                  exact ht_step_deg2_23 hconn htf hdeg23 hD hno_bridge v u₁ u₂ x y₁ y₂ hnu1 hy12 hd2 hNv hNu1' hNu2' ih
                · obtain ⟨a, b, hab, hNu2⟩ := Finset.card_eq_two.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), hd2])
                  have hv_in2 : v ∈ ({a, b} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ v).mpr hv2.symm
                  have hex_x : ∃ x, G.neighborFinset u₂ = {v, x} := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in2
                    rcases hv_in2 with rfl | rfl
                    · exact ⟨b, hNu2⟩
                    · exact ⟨a, by rw [hNu2, Finset.pair_comm]⟩
                  obtain ⟨x, hNu2'⟩ := hex_x
                  have hcard_er : ((G.neighborFinset u₁).erase v).card = 2 := by
                    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u₁ v).mpr hv1.symm),
                      SimpleGraph.card_neighborFinset_eq_degree, hd1]
                  obtain ⟨y₁, y₂, hy12, hNu1e⟩ := Finset.card_eq_two.mp hcard_er
                  have hNu1' : G.neighborFinset u₁ = {v, y₁, y₂} := by
                    rw [← Finset.insert_erase ((SimpleGraph.mem_neighborFinset G u₁ v).mpr hv1.symm), hNu1e]
                  have hNv' : G.neighborFinset v = {u₂, u₁} := by rw [hNv, Finset.pair_comm]
                  exact ht_step_deg2_23 hconn htf hdeg23 hD hno_bridge v u₂ u₁ x y₁ y₂ hnu1.symm hy12 hd1 hNv' hNu2' hNu1' ih
                · exact ht_step_deg2_33 hconn htf hdeg23 hno_bridge v u₁ u₂ hnu1 hNv hd1 hd2 ih
              · push Not at hex2
                have h3 : ∀ v : Fin n, G.degree v = 3 := fun v => by have := hdeg23 v; have := hex2 v; omega
                exact ht_step_3reg hconn htf h3 ih
    · -- Disconnected: split into one component `K` and its complement!
      have hne_fin' : Nonempty (Fin n) := hne_fin
      obtain ⟨v₀⟩ := hne_fin'
      let S : Finset (Fin n) := compVerts G (G.connectedComponentMk v₀)
      have hSne : S.Nonempty := ⟨v₀, mem_compVerts.mpr rfl⟩
      have hScne : Sᶜ.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hall : ∀ z : Fin n, z ∈ S := fun z => by
          by_contra hz; exact Finset.notMem_empty z (hempty ▸ Finset.mem_compl.mpr hz)
        exact hconn ⟨fun a b => SimpleGraph.ConnectedComponent.exact ((mem_compVerts.mp (hall a)).trans (mem_compVerts.mp (hall b)).symm)⟩
      have hcut0 : cutEdges G S = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
        obtain ⟨heG, a, ha, b, hbN, rfl⟩ := mem_cutEdges.mp he
        exact hbN (mem_compVerts.mpr ((adj_same_comp (mem_edgeFinset_adj.mp heG)).symm.trans (mem_compVerts.mp ha)))
      have hSc_pos := hScne.card_pos
      have hS_pos := hSne.card_pos
      have hsum_c : S.card + Sᶜ.card = n := by have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
      have hIH1 := ih S.card (by omega) (induceFin G S)
        (induceFin_cliqueFree S htf) (fun i => (induceFin_degree_le S i).trans (hdeg _))
      have hIH2 := ih Sᶜ.card (by omega) (induceFin G Sᶜ)
        (induceFin_cliqueFree Sᶜ htf) (fun i => (induceFin_degree_le Sᶜ i).trans (hdeg _))
      rw [induceFin_edge_card] at hIH1 hIH2
      obtain ⟨ha, he, hnd⟩ := union_comps_add G S hcut0
      omega

/-- **Staton's `5 / 14` Theorem (via Heckman–Thomas 2001):**
Every finite triangle-free graph `G` with maximum degree `≤ 3` satisfies
`5 * |V(G)| ≤ 14 * α(G)`. -/
theorem staton_subcubic_triangleFree_indep {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (htf : G.CliqueFree 3) (hdeg : ∀ v : W, G.degree v ≤ 3) :
    5 * Fintype.card W ≤ 14 * indepNum G := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let G' : SimpleGraph (Fin (Fintype.card W)) := {
    Adj := fun i j => G.Adj (e.symm i) (e.symm j)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun i h => G.loopless.irrefl _ h⟩
  }
  let eIso : G ≃g G' := {
    toEquiv := e
    map_rel_iff' := fun {_ _} => by change G.Adj (e.symm (e _)) (e.symm (e _)) ↔ _; simp
  }
  have htf' : G'.CliqueFree 3 := cliqueFree_three_congr eIso htf
  have hdeg' : ∀ i : Fin (Fintype.card W), G'.degree i ≤ 3 := fun i => by
    have := hdeg (e.symm i)
    rwa [← degree_congr eIso (e.symm i), show eIso (e.symm i) = i from e.apply_symm_apply i] at this
  have hHT := heckman_thomas_bound_fin (Fintype.card W) G' htf' hdeg'
  have hdef := subcubic_deficit_bound G' hdeg'
  rw [← indepNum_congr eIso] at hHT
  omega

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

/-- Under `IsOriented` and `MultLeTwo D`, `triangleAdjGraph D` is triangle-free! -/
theorem triangleAdjGraph_triangleFree (D : Digraph V) (hOr : D.IsOriented) (hmult : MultLeTwo D) :
    (triangleAdjGraph D).CliqueFree 3 := by
  have _ := hOr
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

/-- **Helium B6 Theorem 1.1 (Integer Oriented `C₃`-Tuza `3 / 2`):**
For every finite oriented graph `D` in which every arc lies in at most `2` directed triangles
(zero private-arc hypothesis!), **`2 * tauC3 D ≤ 3 * nuC3 D`**.
Directly powered by `DATG.Core.BlossomMatching.tutte_berge_formula` and Staton's `5 / 14` theorem! -/
theorem oriented_tuza_three_halves_multLeTwo (D : Digraph V)
    (hOr : D.IsOriented) (hmult : MultLeTwo D) :
    2 * tauC3 D ≤ 3 * nuC3 D := by
  let H := triangleAdjGraph D
  have hdeg : ∀ t : DirTri D, H.degree t ≤ 3 := triangleAdjGraph_maxDeg_le_three D hmult
  have htf : H.CliqueFree 3 := triangleAdjGraph_triangleFree D hOr hmult
  rw [tauC3_eq_card_sub_matchingNum_dual D hmult, nuC3_eq_indepNum_dual D]
  obtain ⟨U, hTB⟩ := tutte_berge_formula H
  let HU := deleteVerts H U
  have h2tau : 2 * (Fintype.card (DirTri D) - matchingNumber H) =
      ∑ C : HU.ConnectedComponent,
        (if Odd (compVerts HU C).card then (compVerts HU C).card + 1 else (compVerts HU C).card) := by
    have hcard_U : Fintype.card {t : DirTri D // t ∉ U} + U.card = Fintype.card (DirTri D) := by
      have hle : U.card ≤ Fintype.card (DirTri D) := Finset.card_le_univ U
      have h := Finset.card_compl U; simp only [Fintype.card_subtype_compl]; rw [Fintype.card_coe]; omega
    have hsum_v : ∑ C : HU.ConnectedComponent, (compVerts HU C).card = Fintype.card {t : DirTri D // t ∉ U} :=
      sum_compVerts_card HU
    have hsum_odd : oddComponents HU = ∑ C : HU.ConnectedComponent, (if Odd (compVerts HU C).card then 1 else 0) := by
      dsimp only [oddComponents]; rw [Finset.card_filter]
    have hsplit : ∑ C : HU.ConnectedComponent,
        (if Odd (compVerts HU C).card then (compVerts HU C).card + 1 else (compVerts HU C).card) =
        (∑ C : HU.ConnectedComponent, (compVerts HU C).card) +
        (∑ C : HU.ConnectedComponent, (if Odd (compVerts HU C).card then 1 else 0)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun C _ => by split_ifs <;> omega
    rw [hsplit, hsum_v, ← hsum_odd]
    change 2 * (Fintype.card (DirTri D) - matchingNumber H) = Fintype.card {t : DirTri D // t ∉ U} + oddComponents HU
    have h2m : 2 * matchingNumber H + oddComponents HU = Fintype.card (DirTri D) + U.card := hTB
    omega
  have harith : ∀ m a : ℕ, 5 * m ≤ 14 * a → (if Odd m then m + 1 else m) ≤ 3 * a := fun m a h => by
    by_cases ho : Odd m
    · rw [ite_eq_left ho]
      by_cases hlt : m < 14
      · interval_cases m
        all_goals
          first
          | omega
          | (obtain ⟨k, hk⟩ := ho; omega)
      · omega
    · rw [ite_eq_right ho]; omega
  have hcomp_bound : ∀ C : HU.ConnectedComponent,
      ∃ I : Finset (DirTri D),
        (∀ t ∈ I, ∃ hn : t ∉ U, HU.connectedComponentMk ⟨t, hn⟩ = C) ∧
        (∀ t₁ ∈ I, ∀ t₂ ∈ I, ¬ H.Adj t₁ t₂) ∧
        (if Odd (compVerts HU C).card then (compVerts HU C).card + 1 else (compVerts HU C).card) ≤ 3 * I.card := fun C => by
    let K := compVerts HU C
    let HK : SimpleGraph {x : {t : DirTri D // t ∉ U} // x ∈ K} := {
      Adj := fun a b => H.Adj a.1.1 b.1.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => H.loopless.irrefl _ h⟩
    }
    have htfK : HK.CliqueFree 3 := fun s hs => by
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
      exact htf {a.1.1, b.1.1, c.1.1} (SimpleGraph.is3Clique_iff.mpr ⟨a.1.1, b.1.1, c.1.1, hab, hac, hbc, rfl⟩)
    have hdegK : ∀ a, HK.degree a ≤ 3 := fun a => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree (G := HK)]
      calc (HK.neighborFinset a).card
          ≤ (H.neighborFinset a.1.1).card := Finset.card_le_card_of_injOn (fun b => b.1.1)
              (fun b hb => (SimpleGraph.mem_neighborFinset H _ _).mpr ((SimpleGraph.mem_neighborFinset HK _ _).mp hb))
              (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
        _ = H.degree a.1.1 := by convert SimpleGraph.card_neighborFinset_eq_degree (G := H) a.1.1
        _ ≤ 3 := hdeg a.1.1
    have hstat := staton_subcubic_triangleFree_indep HK htfK hdegK
    rw [Fintype.card_coe] at hstat
    obtain ⟨J, hJind, hJcard⟩ := exists_maxIndep HK
    let I : Finset (DirTri D) := J.image fun a => a.1.1
    have hIcard : I.card = indepNum HK :=
      (Finset.card_image_of_injective _ fun _ _ h => Subtype.ext (Subtype.ext h)).trans hJcard
    refine ⟨I, fun t ht => ?_, fun t₁ ht1 t₂ ht2 hadj => ?_, hIcard ▸ harith K.card (indepNum HK) hstat⟩
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨a.1.2, mem_compVerts.mp a.2⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht1
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht2
      exact hJind a ha b hb hadj
  let IC (C : HU.ConnectedComponent) := (hcomp_bound C).choose
  have hIC_disj : Set.PairwiseDisjoint ((Finset.univ : Finset HU.ConnectedComponent) : Set HU.ConnectedComponent) IC := fun C₁ _ C₂ _ hne =>
    Finset.disjoint_left.mpr fun t h1 h2 => by
      have ⟨_, hc1⟩ := (hcomp_bound C₁).choose_spec.1 t h1
      have ⟨_, hc2⟩ := (hcomp_bound C₂).choose_spec.1 t h2
      exact hne (hc1.symm.trans hc2)
  let Iall : Finset (DirTri D) := Finset.univ.biUnion IC
  have hIall_ind : ∀ t₁ ∈ Iall, ∀ t₂ ∈ Iall, ¬ H.Adj t₁ t₂ := fun t₁ h1 t₂ h2 hadj => by
    obtain ⟨C₁, _, ht1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨C₂, _, ht2⟩ := Finset.mem_biUnion.mp h2
    have ⟨hn1, hc1⟩ := (hcomp_bound C₁).choose_spec.1 t₁ ht1
    have ⟨hn2, hc2⟩ := (hcomp_bound C₂).choose_spec.1 t₂ ht2
    by_cases hC : C₁ = C₂
    · subst hC; exact (hcomp_bound C₁).choose_spec.2.1 t₁ ht1 t₂ ht2 hadj
    · have hsame : HU.connectedComponentMk ⟨t₁, hn1⟩ = HU.connectedComponentMk ⟨t₂, hn2⟩ :=
        adj_same_comp (show HU.Adj ⟨t₁, hn1⟩ ⟨t₂, hn2⟩ from hadj)
      exact hC (hc1.symm.trans (hsame.trans hc2))
  calc 2 * (Fintype.card (DirTri D) - matchingNumber H)
      = ∑ C : HU.ConnectedComponent,
          (if Odd (compVerts HU C).card then (compVerts HU C).card + 1 else (compVerts HU C).card) := h2tau
    _ ≤ ∑ C : HU.ConnectedComponent, 3 * (IC C).card :=
        Finset.sum_le_sum fun C _ => (hcomp_bound C).choose_spec.2.2
    _ = 3 * ∑ C : HU.ConnectedComponent, (IC C).card := by rw [← Finset.mul_sum]
    _ = 3 * Iall.card := by rw [Finset.card_biUnion hIC_disj]
    _ ≤ 3 * indepNum H := Nat.mul_le_mul_left 3 (card_le_indepNum hIall_ind)

/-- **Helium B6 Theorem 1.1 (Fractional Oriented `C₃`-Tuza `7 / 5`):**
For every finite oriented graph `D` in which every arc lies in at most `2` directed triangles,
**`5 * tauStarC3 D ≤ 7 * nuC3 D`**.
Directly powered by `TotalUnimodularity.lp_packing_covering_duality`,
`BlossomMatching.bipartite_konig_duality` on the bipartite double cover of `H(D)`,
and Staton's `5 / 14` theorem! -/
theorem oriented_tuza_frac_seven_fifths_multLeTwo (D : Digraph V)
    (hOr : D.IsOriented) (hmult : MultLeTwo D) :
    5 * tauStarC3 D ≤ 7 * (nuC3 D : ℝ) := by
  let H := triangleAdjGraph D
  have hdeg : ∀ t : DirTri D, H.degree t ≤ 3 := triangleAdjGraph_maxDeg_le_three D hmult
  have htf : H.CliqueFree 3 := triangleAdjGraph_triangleFree D hOr hmult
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

/-- Capacity-`≤ 1` (`c : Arc D → ℕ` with `∀ e, c e ≤ 1`) corollary of `oriented_tuza_three_halves_multLeTwo`. -/
theorem oriented_tuza_three_halves_multLeTwo_subcap (D : Digraph V)
    (hOr : D.IsOriented) (hmult : MultLeTwo D) (c : Arc D → ℕ) (hc : ∀ e, c e ≤ 1) :
    2 * tauC3W D c ≤ 3 * nuC3W D c := by
  let D' : Digraph V := {
    adj := fun u v => ∃ h : D.adj u v, c ⟨(u, v), h⟩ = 1
    loopless := fun u ⟨h, _⟩ => D.loopless u h
  }
  have hOr' : D'.IsOriented := fun u v ⟨h1, _⟩ ⟨h2, _⟩ => hOr u v h1 h2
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
  have hmain := oriented_tuza_three_halves_multLeTwo D' hOr' hmult'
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

/-- **Hybrid Shared-Arc Gluing (`α = 3 / 2`, arbitrary capacities `c : A → ℕ`):**
Direct specialization of `DATG.Targets.NL.PartialFourTrees.sharedArc_tuza_gluing` to `α = 3 / 2`,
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

