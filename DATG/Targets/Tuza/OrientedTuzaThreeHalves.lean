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

1. **Paper 1 §6.1 (`Astra #115`) — Private-Arc Weighted Oriented `C₃`-Tuza:**
   - `oriented_tuza_three_halves_privateArc_weighted`: For every finite oriented graph `D` in which
     every directed triangle contains a private arc, and every arc capacity `c : Arc D → ℕ`,
     `2 * tauC3W D c ≤ 3 * nuC3W D c` (proved purely via `DATG.Core.BlossomMatching.tutte_berge_formula`
     on Tutte's `b`-factor reduction graph `tutteGraph J b λ` plus the exact odd-weight independent-set
     estimate on `J`).
   - `oriented_tuza_three_halves_privateArc`: Unweighted corollary `2 * tauC3 D ≤ 3 * nuC3 D`.
2. **Staton's `5 / 14` Theorem (`staton_subcubic_triangleFree_indep`):**
   - Delegated to Sovereign Core Engine #28 (`DATG.Core.IndependentSets`).
3. **Helium B6 Theorem 1.1 — Multiplicity-≤2 Oriented `C₃`-Tuza (Zero Private Arcs Required):**
   - `triangleAdjGraph D`, `triangleAdjGraph_maxDeg_le_three`, `triangleAdjGraph_triangleFree`,
     `nuC3_eq_indepNum_dual`, `tauC3_eq_card_sub_matchingNum_dual`,
     `oriented_tuza_three_halves_multLeTwo`, `oriented_tuza_frac_seven_fifths_multLeTwo`,
     and **Theorem 1.1(2)** `oriented_tuza_seven_fifths_bridgeless_cubic_dual` /
     `oriented_tuza_seven_fifths_bridgeless_exactTwoReg` (`5 * tauC3 D ≤ 7 * nuC3 D` via
     Petersen's Theorem + Staton `5/14`).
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

/-- Exact-`2`-regularity hypothesis (`Helium B6 Thm 1.1(2)`): every arc of `D` belongs to either
`0` or `2` directed triangles. -/
def ExactTwoReg (D : Digraph V) : Prop :=
  ∀ e : Arc D, (trisContaining D e).card = 0 ∨ (trisContaining D e).card = 2

omit [DecidableEq V] in
lemma multLeTwo_of_exactTwoReg {D : Digraph V} (hreg : ExactTwoReg D) : MultLeTwo D := fun e => by
  rcases hreg e with h0 | h2 <;> omega

/-- Under `IsOriented` and `ExactTwoReg D`, `triangleAdjGraph D` is 3-regular. -/
theorem triangleAdjGraph_degree_eq_three_of_exactTwoReg (D : Digraph V)
    (hOr : D.IsOriented) (hreg : ExactTwoReg D) :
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
            exact hne1 (dirTri_unique_of_two_arcs hOr hne_e hhas1 hhas2
              (mem_triArcs.mp he₁') (mem_triArcs.mp he₂'))
  omega

/-- **Helium B6 Theorem 1.1(2) (Bridgeless Cubic Dual Form):**
Whenever `MultLeTwo D` holds and the triangle-adjacency graph `triangleAdjGraph D` is 3-regular
and bridgeless, combining **Petersen's Theorem (1891)** (`bridgeless_cubic_hasPerfectMatching`)
with **Staton's `5 / 14` Theorem** (`staton_subcubic_triangleFree_indep`) breaks the `3 / 2`
barrier to **`5 * tauC3 D ≤ 7 * nuC3 D`** (`τ_{C₃} ≤ (7/5) ν_{C₃} < (3/2) ν_{C₃}`)! -/
theorem oriented_tuza_seven_fifths_bridgeless_cubic_dual (D : Digraph V)
    (hOr : D.IsOriented) (hmult : MultLeTwo D)
    (hreg : ∀ t : DirTri D, (triangleAdjGraph D).degree t = 3)
    (hnob : ∀ e ∈ (triangleAdjGraph D).edgeSet, ¬(triangleAdjGraph D).IsBridge e) :
    5 * tauC3 D ≤ 7 * nuC3 D := by
  let H := triangleAdjGraph D
  have htf : H.CliqueFree 3 := triangleAdjGraph_triangleFree D hOr hmult
  have hpm : HasPerfectMatching H := bridgeless_cubic_hasPerfectMatching H hreg hnob
  obtain ⟨M, hM⟩ := hpm
  have h2M : 2 * M.card = Fintype.card (DirTri D) :=
    (isPerfectMatching_iff_two_mul_card_eq.mp hM).2
  have hM_le : M.card ≤ matchingNumber H := hM.1.card_le_matchingNumber
  have hstat : 5 * Fintype.card (DirTri D) ≤ 14 * indepNum H :=
    staton_subcubic_triangleFree_indep H htf (fun t => le_of_eq (hreg t))
  rw [tauC3_eq_card_sub_matchingNum_dual D hmult, nuC3_eq_indepNum_dual D]
  change 5 * (Fintype.card (DirTri D) - matchingNumber H) ≤ 7 * indepNum H
  omega

/-- **Helium B6 Theorem 1.1(2) (Bridgeless Exact-2-Regular Oriented `C₃`-Tuza):**
For every finite oriented graph `D` in which every arc lies in `0` or `2` directed triangles
(`ExactTwoReg D`) and whose triangle-adjacency graph `triangleAdjGraph D` is bridgeless,
**`5 * tauC3 D ≤ 7 * nuC3 D`** (`τ_{C₃}(D) ≤ (7/5) ν_{C₃}(D)`)! -/
theorem oriented_tuza_seven_fifths_bridgeless_exactTwoReg (D : Digraph V)
    (hOr : D.IsOriented) (hreg : ExactTwoReg D)
    (hnob : ∀ e ∈ (triangleAdjGraph D).edgeSet, ¬(triangleAdjGraph D).IsBridge e) :
    5 * tauC3 D ≤ 7 * nuC3 D :=
  oriented_tuza_seven_fifths_bridgeless_cubic_dual D hOr (multLeTwo_of_exactTwoReg hreg)
    (triangleAdjGraph_degree_eq_three_of_exactTwoReg D hOr hreg) hnob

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

