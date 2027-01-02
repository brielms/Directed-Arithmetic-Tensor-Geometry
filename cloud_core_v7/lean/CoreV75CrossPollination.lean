/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Relation
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# DATG Core v7.5 — Strengthening & Cross-Pollination (`S7-CORE-STRENGTHEN-XPOLL`)

Standalone, pure-`Mathlib.*` Lean 4.35.0 formalization of all headline Core v7.5 theorems across
all four tracks:

1. **Section 1 — Track 4 Headline (`33/14` Directed Tuza Record & All-`r` Linear `ncRank`):**
   - `conflictGraph_is_matching_of_localOpt3`
   - `oriented_subpacking_thirtythree_fourteenths_cover`
   - `universal_all_r_nonuniform_linear_hypergraph_ncRank`
   - `all_r_alt_transversal_ncRank_sandwich`
2. **Section 2 — Track 1 (Pillar 1 Crossing-Submodular Upgrades & Non-Integral Peeling):**
   - `dominated_core_crossing_signedCut_idp`
   - `edmonds_lovasz_intersecting_dicut_nonintegral_peel_idp`
   - `oneSided_excess_budget_nonintegral_peel_idp`
3. **Section 3 — Track 2 (Gallai Prime `ES-QK`, `τ_kp ≤ 1` `HasHalfCovGe(1/2)`, & `dtw ≤ 2` `BT`):**
   - `q2_gallai_lexProduct_upper_and_prime_reduction`
   - `oneVertex_kp_deletion_hasHalfCovGe_half`
   - `dtw2_caseII_and_nonBiEscaping_bt`
4. **Section 4 — Track 3 (Matroid-Base Swap-Pipage, Harary Signed-Cut Frustration, & `ES-QK`):**
   - `matroid_base_swap_pipage_deterministic`
   - `harary_signed_cut_frustration_iff_no_allDicut_orientation`
   - `matching_seeded_pipage_odd_cycle_es_qk`
-/

namespace DATG.Core.V75CrossPollination

open Finset
open scoped BigOperators Matrix

/-! ## Shared Digraph Primitives -/

/-- A loopless directed graph on vertex type `V` (digons `u → v` and `v → u` are allowed). -/
structure Digraph (V : Type*) where
  /-- Directed adjacency relation (`adj u v` means `u → v`). -/
  adj : V → V → Prop
  /-- No self-loops. -/
  loopless : ∀ v : V, ¬ adj v v

namespace Digraph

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

end Digraph

/-! ## Section 1: Track 4 — Universal `33/14` Directed Tuza & All-`r` Linear-Hypergraph `ncRank` -/

section DirectedTuza33Fourteenths

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical directed cyclic triangle `a → b → c → a`, rooted at its unique vertex minimizing
`(Fintype.equivFin V v).1`. -/
abbrev DirTri (D : Digraph V) : Type _ :=
  {t : V × V × V //
    D.adj t.1 t.2.1 ∧ D.adj t.2.1 t.2.2 ∧ D.adj t.2.2 t.1 ∧
    (Fintype.equivFin V t.1).1 < (Fintype.equivFin V t.2.1).1 ∧
    (Fintype.equivFin V t.1).1 < (Fintype.equivFin V t.2.2).1}

/-- The 3-element finset of directed arcs of a directed triangle `t`. -/
def triArcs {D : Digraph V} (t : DirTri D) : Finset (V × V) :=
  {(t.1.1, t.1.2.1), (t.1.2.1, t.1.2.2), (t.1.2.2, t.1.1)}

omit [DecidableEq V] in
private lemma dirTri_verts_ne {D : Digraph V} (t : DirTri D) :
    t.1.1 ≠ t.1.2.1 ∧ t.1.2.1 ≠ t.1.2.2 ∧ t.1.2.2 ≠ t.1.1 :=
  ⟨fun h => D.loopless _ (h ▸ t.2.1),
   fun h => D.loopless _ (h ▸ t.2.2.1),
   fun h => D.loopless _ (h ▸ t.2.2.2.1)⟩

private lemma adj_of_mem_triArcs {D : Digraph V} {t : DirTri D} {e : V × V}
    (he : e ∈ triArcs t) : D.adj e.1 e.2 := by
  simp only [triArcs, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact t.2.1
  · exact t.2.2.1
  · exact t.2.2.2.1

private lemma triArcs_card {D : Digraph V} (t : DirTri D) : (triArcs t).card = 3 := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne t
  have hne12 : (t.1.1, t.1.2.1) ≠ (t.1.2.1, t.1.2.2) := fun h => h12 (Prod.mk.inj h).1
  have hne13 : (t.1.1, t.1.2.1) ≠ (t.1.2.2, t.1.1) := fun h => h31.symm (Prod.mk.inj h).1
  have hne23 : (t.1.2.1, t.1.2.2) ≠ (t.1.2.2, t.1.1) := fun h => h23 (Prod.mk.inj h).1
  rw [triArcs, Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]

private lemma triArcs_nonempty {D : Digraph V} (t : DirTri D) : (triArcs t).Nonempty := by
  rw [triArcs]; exact Finset.insert_nonempty _ _

private lemma dirTri_unique_of_two_arcs {D : Digraph V} {t₁ t₂ : DirTri D} {e₁ e₂ : V × V}
    (hne : e₁ ≠ e₂) (h11 : e₁ ∈ triArcs t₁) (h12 : e₂ ∈ triArcs t₁)
    (h21 : e₁ ∈ triArcs t₂) (h22 : e₂ ∈ triArcs t₂) : t₁ = t₂ := by
  have hno_opp : ∀ t : DirTri D, e₁ ∈ triArcs t → e₂ ∈ triArcs t →
      ¬ (e₁.2 = e₂.1 ∧ e₂.2 = e₁.1) := by
    intro t h1 h2 ⟨ha, hb⟩
    obtain ⟨h12', h23', h31'⟩ := dirTri_verts_ne t
    simp only [triArcs, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    · exact hne (h1.trans h2.symm)
    · rw [h1, h2] at hb; exact h31' hb
    · rw [h1, h2] at ha; exact h23' ha
    · rw [h1, h2] at ha; exact h31' ha
    · exact hne (h1.trans h2.symm)
    · rw [h1, h2] at hb; exact h12' hb
    · rw [h1, h2] at hb; exact h23' hb
    · rw [h1, h2] at ha; exact h12' ha
    · exact hne (h1.trans h2.symm)
  have hrot : ∀ t : DirTri D, e₁ ∈ triArcs t → e₂ ∈ triArcs t →
      (e₁.2 = e₂.1 ∧
        ((t.1.1, t.1.2.1, t.1.2.2) = (e₁.1, e₁.2, e₂.2) ∨
         (t.1.2.1, t.1.2.2, t.1.1) = (e₁.1, e₁.2, e₂.2) ∨
         (t.1.2.2, t.1.1, t.1.2.1) = (e₁.1, e₁.2, e₂.2))) ∨
      (e₂.2 = e₁.1 ∧
        ((t.1.1, t.1.2.1, t.1.2.2) = (e₂.1, e₂.2, e₁.2) ∨
         (t.1.2.1, t.1.2.2, t.1.1) = (e₂.1, e₂.2, e₁.2) ∨
         (t.1.2.2, t.1.1, t.1.2.1) = (e₂.1, e₂.2, e₁.2))) := by
    intro ⟨⟨a, b, c⟩, _⟩ h1 h2
    simp only [triArcs, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · left; rw [h1, h2]; exact ⟨rfl, Or.inl rfl⟩
    · right; rw [h1, h2]; exact ⟨rfl, Or.inr (Or.inr rfl)⟩
    · right; rw [h1, h2]; exact ⟨rfl, Or.inl rfl⟩
    · exact absurd (h1.trans h2.symm) hne
    · left; rw [h1, h2]; exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · left; rw [h1, h2]; exact ⟨rfl, Or.inr (Or.inr rfl)⟩
    · right; rw [h1, h2]; exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact absurd (h1.trans h2.symm) hne
  let f : V → ℕ := fun v => (Fintype.equivFin V v).1
  have hcanon_eq : ∀ x y : V × V × V,
      (x = y ∨ (x.2.1, x.2.2, x.1) = y ∨ (x.2.2, x.1, x.2.1) = y) →
      f x.1 < f x.2.1 → f x.1 < f x.2.2 → f y.1 < f y.2.1 → f y.1 < f y.2.2 → x = y := by
    intro ⟨a, b, c⟩ ⟨a', b', c'⟩ h h1 h2 h1' h2'
    rcases h with heq | heq | heq
    · exact heq
    · have hb : b = a' := congrArg Prod.fst heq
      have ha : a = c' := congrArg (fun p => p.2.2) heq
      dsimp only at h1 h2 h1' h2'; rw [← hb, ← ha] at h2'; omega
    · have hc : c = a' := congrArg Prod.fst heq
      have ha : a = b' := congrArg (fun p => p.2.1) heq
      dsimp only at h1 h2 h1' h2'; rw [← hc, ← ha] at h1'; omega
  have hcyc : ∀ x y z : V × V × V,
      (x = z ∨ (x.2.1, x.2.2, x.1) = z ∨ (x.2.2, x.1, x.2.1) = z) →
      (y = z ∨ (y.2.1, y.2.2, y.1) = z ∨ (y.2.2, y.1, y.2.1) = z) →
      (x = y ∨ (x.2.1, x.2.2, x.1) = y ∨ (x.2.2, x.1, x.2.1) = y) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨p, q, r⟩ hx hy
    rcases hx with h | h | h <;> cases h <;> rcases hy with h2 | h2 | h2 <;> cases h2 <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  apply Subtype.ext
  apply hcanon_eq t₁.1 t₂.1 _ t₁.2.2.2.2.1 t₁.2.2.2.2.2 t₂.2.2.2.2.1 t₂.2.2.2.2.2
  rcases hrot t₁ h11 h12 with ⟨hs1, h1⟩ | ⟨hs1, h1⟩ <;>
    rcases hrot t₂ h21 h22 with ⟨hs2, h2⟩ | ⟨hs2, h2⟩
  · exact hcyc _ _ _ h1 h2
  · exact absurd ⟨hs1, hs2⟩ (hno_opp t₁ h11 h12)
  · exact absurd ⟨hs2, hs1⟩ (hno_opp t₁ h11 h12)
  · exact hcyc _ _ _ h1 h2

private lemma two_distinct_triArcs_head_to_tail {D : Digraph V} {t : DirTri D} {e₁ e₂ : V × V}
    (hne : e₁ ≠ e₂) (h1 : e₁ ∈ triArcs t) (h2 : e₂ ∈ triArcs t) :
    e₁.2 = e₂.1 ∨ e₂.2 = e₁.1 := by
  simp only [triArcs, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · left; rw [h1, h2]
  · right; rw [h1, h2]
  · right; rw [h1, h2]
  · exact absurd (h1.trans h2.symm) hne
  · left; rw [h1, h2]
  · left; rw [h1, h2]
  · right; rw [h1, h2]
  · exact absurd (h1.trans h2.symm) hne

private lemma exists_third_vert_of_mem_triArcs {D : Digraph V} {T : DirTri D} {e : V × V}
    (he : e ∈ triArcs T) :
    ∃ p : V, D.adj e.2 p ∧ D.adj p e.1 ∧ p ≠ e.1 ∧ p ≠ e.2 ∧
      triArcs T = {e, (e.2, p), (p, e.1)} := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne T
  simp only [triArcs, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · refine ⟨T.1.2.2, T.2.2.1, T.2.2.2.1, h31, h23.symm, ?_⟩
    simp [triArcs]
  · refine ⟨T.1.1, T.2.2.2.1, T.2.1, h12, h31.symm, ?_⟩
    ext f; simp only [triArcs, Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨T.1.2.1, T.2.1, T.2.2.1, h23, h12.symm, ?_⟩
    ext f; simp only [triArcs, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Arc-disjoint directed triangle packing. -/
def IsArcDisjointTriPacking {D : Digraph V} (M : Finset (DirTri D)) : Prop :=
  ∀ t₁ ∈ M, ∀ t₂ ∈ M, t₁ ≠ t₂ → Disjoint (triArcs t₁) (triArcs t₂)

/-- Depth-`L` locally optimal directed triangle packing: every arc-disjoint `Q` of size `≤ L + 1`
hits at least `Q.card` triangles of `M` (so no `Q` increases packing cardinality). -/
def IsLocallyOptTriPacking (D : Digraph V) (L : ℕ) (M : Finset (DirTri D)) : Prop :=
  IsArcDisjointTriPacking M ∧
  ∀ Q : Finset (DirTri D), IsArcDisjointTriPacking Q → Q.card ≤ L + 1 →
    Q.card ≤ (M.filter fun I => ∃ T ∈ Q, ¬ Disjoint (triArcs I) (triArcs T)).card

private lemma isLocallyOptTriPacking_mono {D : Digraph V} {L₁ L₂ : ℕ} {M : Finset (DirTri D)}
    (hle : L₁ ≤ L₂) (hM : IsLocallyOptTriPacking D L₂ M) : IsLocallyOptTriPacking D L₁ M :=
  ⟨hM.1, fun Q hQ hcard => hM.2 Q hQ (le_trans hcard (Nat.add_le_add_right hle 1))⟩

/-- Directed triangle cover: arc set `C` hitting every directed triangle in `D`. -/
def IsTriCover (D : Digraph V) (C : Finset (V × V)) : Prop :=
  ∀ T : DirTri D, ¬ Disjoint (triArcs T) C

/-- Union of all arcs belonging to triangles in `M`. -/
def packArcs (D : Digraph V) (M : Finset (DirTri D)) : Finset (V × V) :=
  M.biUnion triArcs

private lemma packArcs_card {D : Digraph V} {M : Finset (DirTri D)}
    (hM : IsArcDisjointTriPacking M) : (packArcs D M).card = 3 * M.card := by
  rw [packArcs, Finset.card_biUnion (fun t₁ h1 t₂ h2 hne => hM t₁ h1 t₂ h2 hne)]
  simp [triArcs_card]; ring

/-- Contact set `contacts D M T`: all centers `I ∈ M` sharing an arc with `T`. -/
def contacts (D : Digraph V) (M : Finset (DirTri D)) (T : DirTri D) : Finset (DirTri D) :=
  M.filter fun I => ¬ Disjoint (triArcs T) (triArcs I)

private lemma mem_contacts {D : Digraph V} {M : Finset (DirTri D)} {T I : DirTri D} :
    I ∈ contacts D M T ↔ I ∈ M ∧ ¬ Disjoint (triArcs T) (triArcs I) := by
  simp [contacts]

private lemma contacts_nonempty_of_localOpt {D : Digraph V} {M : Finset (DirTri D)} {L : ℕ}
    (hM : IsLocallyOptTriPacking D L M) (T : DirTri D) : (contacts D M T).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hQ : IsArcDisjointTriPacking ({T} : Finset (DirTri D)) := fun _ h1 _ h2 hne => by
    simp only [Finset.mem_singleton] at h1 h2; exact (hne (h1.trans h2.symm)).elim
  have hfilt : M.filter (fun I => ∃ R ∈ ({T} : Finset (DirTri D)),
      ¬ Disjoint (triArcs I) (triArcs R)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro I hIM ⟨R, hR, hnd⟩
    rw [Finset.mem_singleton] at hR
    subst hR
    have hc : I ∈ contacts D M R := mem_contacts.mpr ⟨hIM, fun hd => hnd hd.symm⟩
    rw [hemp] at hc
    exact Finset.notMem_empty I hc
  have hle : ({T} : Finset (DirTri D)).card ≤
      (M.filter fun I =>
        ∃ R ∈ ({T} : Finset (DirTri D)), ¬ Disjoint (triArcs I) (triArcs R)).card :=
    hM.2 {T} hQ (by simp)
  rw [hfilt, Finset.card_empty, Finset.card_singleton] at hle
  omega

/-- Private competitor of center `I ∈ M`: an outside triangle `P ≠ I` whose sole contact in `M`
is `{I}`. -/
def IsPrivateComp (D : Digraph V) (M : Finset (DirTri D)) (I P : DirTri D) : Prop :=
  I ∈ M ∧ P ≠ I ∧ contacts D M P = {I}

open Classical in
/-- Active (private-competitor-bearing) centers `M_priv`. -/
noncomputable def privCenters (D : Digraph V) (M : Finset (DirTri D)) : Finset (DirTri D) :=
  M.filter fun I => ∃ P : DirTri D, IsPrivateComp D M I P

/-- Free (inactive) centers `M_free = M \ M_priv`. -/
noncomputable def freeCenters (D : Digraph V) (M : Finset (DirTri D)) : Finset (DirTri D) :=
  M \ privCenters D M

open Classical in
private lemma privCenters_subset (D : Digraph V) (M : Finset (DirTri D)) :
    privCenters D M ⊆ M := Finset.filter_subset _ _

private lemma card_priv_add_free (D : Digraph V) (M : Finset (DirTri D)) :
    (privCenters D M).card + (freeCenters D M).card = M.card := by
  rw [freeCenters, add_comm, Finset.card_sdiff_add_card_eq_card (privCenters_subset D M)]

private lemma no_oriented_incidence_six_cycle {D : Digraph V} (_hOr : D.IsOriented)
    {I P₁ P₂ : DirTri D} {a₁ a₂ f : V × V}
    (hP1 : P₁ ≠ I) (hP2 : P₂ ≠ I) (ha12 : a₁ ≠ a₂)
    (ha1I : a₁ ∈ triArcs I) (ha2I : a₂ ∈ triArcs I)
    (ha1P : a₁ ∈ triArcs P₁) (ha2P : a₂ ∈ triArcs P₂)
    (hf1 : f ∈ triArcs P₁) (hf2 : f ∈ triArcs P₂) (hfI : f ∉ triArcs I) : False := by
  have hcheck : ∀ Q₁ Q₂ : DirTri D, ∀ b₁ b₂ : V × V,
      Q₁ ≠ I → Q₂ ≠ I → b₁ ∈ triArcs I → b₂ ∈ triArcs I →
      b₁.2 = b₂.1 → b₁ ∈ triArcs Q₁ → b₂ ∈ triArcs Q₂ →
      f ∈ triArcs Q₁ → f ∈ triArcs Q₂ → False := by
    intro Q₁ Q₂ b₁ b₂ hQ1 _ hb1I hb2I hht hb1Q hb2Q hfQ1 hfQ2
    obtain ⟨w, hbw1, hbw2, _, _, hI_eq⟩ := exists_third_vert_of_mem_triArcs hb1I
    have hb2_eq : b₂ = (b₁.2, w) := by
      have hb2m : b₂ ∈ ({b₁, (b₁.2, w), (w, b₁.1)} : Finset (V × V)) := hI_eq ▸ hb2I
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb2m
      rcases hb2m with rfl | h | rfl
      · exact (D.loopless _ (hht ▸ adj_of_mem_triArcs hb1I)).elim
      · exact h
      · exact (D.loopless _ (hht ▸ hbw1)).elim
    obtain ⟨p₁, hp11, hp12, _, hp1_ne2, hQ1_eq⟩ := exists_third_vert_of_mem_triArcs hb1Q
    obtain ⟨p₂, hp21, hp22, hp2_ne1, _, hQ2_eq⟩ := exists_third_vert_of_mem_triArcs hb2Q
    have hfQ1' : f = (b₁.2, p₁) ∨ f = (p₁, b₁.1) := by
      have hm : f ∈ ({b₁, (b₁.2, p₁), (p₁, b₁.1)} : Finset (V × V)) := hQ1_eq ▸ hfQ1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | h | h
      · exact (hfI hb1I).elim
      · exact Or.inl h
      · exact Or.inr h
    have hfQ2' : f = (w, p₂) ∨ f = (p₂, b₁.2) := by
      have hm : f ∈ ({b₂, (b₂.2, p₂), (p₂, b₂.1)} : Finset (V × V)) := hQ2_eq ▸ hfQ2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | h | h
      · exact (hfI hb2I).elim
      · exact Or.inl (by rw [h, hb2_eq])
      · exact Or.inr (by rw [h, hb2_eq])
    rcases hfQ1' with h1 | h1 <;> rcases hfQ2' with h2 | h2
    · exact D.loopless _ ((Prod.mk.inj (h1.symm.trans h2)).1 ▸ hbw1)
    · exact hp1_ne2 (Prod.mk.inj (h1.symm.trans h2)).2
    · have hpw : p₁ = w := (Prod.mk.inj (h1.symm.trans h2)).1
      have hne_b : b₁ ≠ (w, b₁.1) := fun h => D.loopless _ ((Prod.mk.inj h).1 ▸ hbw2)
      have hf_in_I : (w, b₁.1) ∈ triArcs I := by rw [hI_eq]; simp
      have hf_in_Q1 : (w, b₁.1) ∈ triArcs Q₁ := by rw [hQ1_eq, ← hpw]; simp
      exact hQ1 (dirTri_unique_of_two_arcs hne_b hb1Q hf_in_Q1 hb1I hf_in_I)
    · exact D.loopless _ ((Prod.mk.inj (h1.symm.trans h2)).2 ▸ adj_of_mem_triArcs hb1I)
  rcases two_distinct_triArcs_head_to_tail ha12 ha1I ha2I with h12 | h21
  · exact hcheck P₁ P₂ a₁ a₂ hP1 hP2 ha1I ha2I h12 ha1P ha2P hf1 hf2
  · exact hcheck P₂ P₁ a₂ a₁ hP2 hP1 ha2I ha1I h21 ha2P ha1P hf2 hf1

private lemma private_comp_unique_arc_of_localOpt1 {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsLocallyOptTriPacking D 1 M) {I P₁ P₂ : DirTri D}
    (h1 : IsPrivateComp D M I P₁) (h2 : IsPrivateComp D M I P₂)
    {a₁ a₂ : V × V} (ha1I : a₁ ∈ triArcs I) (ha1P : a₁ ∈ triArcs P₁)
    (ha2I : a₂ ∈ triArcs I) (ha2P : a₂ ∈ triArcs P₂) : a₁ = a₂ := by
  by_contra hne
  by_cases hdisj : Disjoint (triArcs P₁) (triArcs P₂)
  · have hP12_ne : P₁ ≠ P₂ := fun heq => by
      subst heq; obtain ⟨e, he⟩ := triArcs_nonempty P₁
      exact Finset.disjoint_left.mp hdisj he he
    let Q : Finset (DirTri D) := {P₁, P₂}
    have hQ_pack : IsArcDisjointTriPacking Q := by
      intro t₁ ht1 t₂ ht2 htne
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
      rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl
      · exact (htne rfl).elim
      · exact hdisj
      · exact hdisj.symm
      · exact (htne rfl).elim
    have hQ_card : Q.card ≤ 1 + 1 := by rw [Finset.card_pair hP12_ne]
    have hfilt_sub : M.filter (fun J => ∃ T ∈ Q, ¬ Disjoint (triArcs J) (triArcs T)) ⊆ {I} := by
      intro J hJ
      rcases Finset.mem_filter.mp hJ with ⟨hJM, T, hTQ, hnd⟩
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hTQ
      rcases hTQ with rfl | rfl
      · have hc : J ∈ contacts D M T := mem_contacts.mpr ⟨hJM, fun hd => hnd hd.symm⟩
        rwa [h1.2.2] at hc
      · have hc : J ∈ contacts D M T := mem_contacts.mpr ⟨hJM, fun hd => hnd hd.symm⟩
        rwa [h2.2.2] at hc
    have hcard_le_Q := hM.2 Q hQ_pack hQ_card
    have hcard_le : (M.filter fun J => ∃ T ∈ Q, ¬ Disjoint (triArcs J) (triArcs T)).card ≤ 1 :=
      (Finset.card_le_card hfilt_sub).trans (by simp)
    have hQ_eq : Q.card = 2 := Finset.card_pair hP12_ne
    rw [hQ_eq] at hcard_le_Q
    omega
  · obtain ⟨f, hf1, hf2⟩ := Finset.not_disjoint_iff.mp hdisj
    have hfI : f ∉ triArcs I := fun hfI' => by
      by_cases hfa1 : f = a₁
      · exact h2.2.1 (dirTri_unique_of_two_arcs hne (hfa1 ▸ hf2) ha2P ha1I ha2I)
      · exact h1.2.1 (dirTri_unique_of_two_arcs hfa1 hf1 ha1P hfI' ha1I)
    exact no_oriented_incidence_six_cycle hOr h1.2.1 h2.2.1 hne ha1I ha2I ha1P ha2P hf1 hf2 hfI

/-- Canonical cyclic successor arc `e⁺` following `a` around `I`. -/
def nextTriArc {D : Digraph V} (I : DirTri D) (a : V × V) : V × V :=
  if a = (I.1.1, I.1.2.1) then (I.1.2.1, I.1.2.2)
  else if a = (I.1.2.1, I.1.2.2) then (I.1.2.2, I.1.1)
  else (I.1.1, I.1.2.1)

/-- Canonical cyclic predecessor arc `e⁻` preceding `a` around `I`. -/
def prevTriArc {D : Digraph V} (I : DirTri D) (a : V × V) : V × V :=
  if a = (I.1.1, I.1.2.1) then (I.1.2.2, I.1.1)
  else if a = (I.1.2.1, I.1.2.2) then (I.1.1, I.1.2.1)
  else (I.1.2.1, I.1.2.2)

private lemma nextTriArc_mem {D : Digraph V} {I : DirTri D} (a : V × V) :
    nextTriArc I a ∈ triArcs I := by
  unfold nextTriArc; split_ifs <;> simp [triArcs]

private lemma prevTriArc_mem {D : Digraph V} {I : DirTri D} (a : V × V) :
    prevTriArc I a ∈ triArcs I := by
  unfold prevTriArc; split_ifs <;> simp [triArcs]

private lemma triArcs_decomp_of_mem {D : Digraph V} {I : DirTri D} {a : V × V}
    (ha : a ∈ triArcs I) :
    (nextTriArc I a).1 = a.2 ∧ (prevTriArc I a).2 = a.1 ∧
    (nextTriArc I a).2 = (prevTriArc I a).1 ∧
    nextTriArc I a ≠ a ∧ prevTriArc I a ≠ a ∧ nextTriArc I a ≠ prevTriArc I a ∧
    triArcs I = {a, nextTriArc I a, prevTriArc I a} := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne I
  simp only [triArcs, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · have hne : (I.1.1, I.1.2.1) ≠ (I.1.2.1, I.1.2.2) := fun h => h12 (Prod.mk.inj h).1
    simp only [nextTriArc, prevTriArc, ↓reduceIte, ne_eq, Prod.mk.injEq]
    refine ⟨trivial, trivial, trivial, fun hc => h12 hc.1.symm, fun hc => h31 hc.1,
      fun hc => h23 hc.1, ?_⟩
    simp [triArcs]
  · have hne1 : (I.1.2.1, I.1.2.2) ≠ (I.1.1, I.1.2.1) := fun h => h12 (Prod.mk.inj h).1.symm
    simp only [nextTriArc, prevTriArc, hne1, ↓reduceIte, ne_eq, Prod.mk.injEq]
    refine ⟨trivial, trivial, trivial, fun hc => h23 hc.1.symm, fun hc => h12 hc.1,
      fun hc => h31 hc.1, ?_⟩
    ext e; simp only [triArcs, Finset.mem_insert, Finset.mem_singleton]; tauto
  · have hne1 : (I.1.2.2, I.1.1) ≠ (I.1.1, I.1.2.1) := fun h => h31 (Prod.mk.inj h).1
    have hne2 : (I.1.2.2, I.1.1) ≠ (I.1.2.1, I.1.2.2) := fun h => h23 (Prod.mk.inj h).1.symm
    simp only [nextTriArc, prevTriArc, hne1, hne2, ↓reduceIte, ne_eq, Prod.mk.injEq]
    refine ⟨trivial, trivial, trivial, fun hc => h31 hc.1.symm, fun hc => h23 hc.1,
      fun hc => h12 hc.1, ?_⟩
    ext e; simp only [triArcs, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Canonical private arc `a(I)` of `I ∈ M_priv`. -/
noncomputable def privArc (D : Digraph V) (M : Finset (DirTri D)) (I : DirTri D) : V × V := by
  classical
  exact if h : ∃ P : DirTri D, IsPrivateComp D M I P then
    (Finset.not_disjoint_iff.mp (by
      have hc : I ∈ contacts D M h.choose := by
        rw [h.choose_spec.2.2]; exact Finset.mem_singleton_self I
      exact (mem_contacts.mp hc).2)).choose
  else (I.1.1, I.1.2.1)

private lemma privArc_mem (D : Digraph V) (M : Finset (DirTri D)) (I : DirTri D) :
    privArc D M I ∈ triArcs I := by
  classical
  unfold privArc
  split_ifs with h
  · exact (Finset.not_disjoint_iff.mp (by
      have hc : I ∈ contacts D M h.choose := by
        rw [h.choose_spec.2.2]; exact Finset.mem_singleton_self I
      exact (mem_contacts.mp hc).2)).choose_spec.2
  · simp [triArcs]

private lemma private_comp_mem_privArc {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsLocallyOptTriPacking D 1 M) {I P : DirTri D}
    (hP : IsPrivateComp D M I P) :
    privArc D M I ∈ triArcs P ∧ ∀ e ∈ triArcs P, e ∈ triArcs I → e = privArc D M I := by
  classical
  have hex : ∃ Q : DirTri D, IsPrivateComp D M I Q := ⟨P, hP⟩
  have hspec := (Finset.not_disjoint_iff.mp (by
    have hc : I ∈ contacts D M hex.choose := by
      rw [hex.choose_spec.2.2]; exact Finset.mem_singleton_self I
    exact (mem_contacts.mp hc).2)).choose_spec
  have ha_eq : privArc D M I = (Finset.not_disjoint_iff.mp (by
      have hc : I ∈ contacts D M hex.choose := by
        rw [hex.choose_spec.2.2]; exact Finset.mem_singleton_self I
      exact (mem_contacts.mp hc).2)).choose := by
    simp [privArc, hex]
  have hI_in_c : I ∈ contacts D M P := by rw [hP.2.2]; exact Finset.mem_singleton_self I
  obtain ⟨e₀, he₀P, he₀I⟩ := Finset.not_disjoint_iff.mp (mem_contacts.mp hI_in_c).2
  have heq0 : e₀ = privArc D M I := by
    rw [ha_eq]
    exact private_comp_unique_arc_of_localOpt1 hOr hM hP hex.choose_spec he₀I he₀P hspec.2 hspec.1
  refine ⟨heq0 ▸ he₀P, fun e heP heI => ?_⟩
  rw [ha_eq]
  exact private_comp_unique_arc_of_localOpt1 hOr hM hP hex.choose_spec heI heP hspec.2 hspec.1

/-- Canonical post-private arc `e⁺(I)`. -/
noncomputable def postPrivArc (D : Digraph V) (M : Finset (DirTri D)) (I : DirTri D) : V × V :=
  nextTriArc I (privArc D M I)

/-- Canonical pre-private arc `e⁻(I)`. -/
noncomputable def prePrivArc (D : Digraph V) (M : Finset (DirTri D)) (I : DirTri D) : V × V :=
  prevTriArc I (privArc D M I)

private lemma postPrivArc_mem (D : Digraph V) (M : Finset (DirTri D)) (I : DirTri D) :
    postPrivArc D M I ∈ triArcs I :=
  nextTriArc_mem _

private lemma prePrivArc_mem (D : Digraph V) (M : Finset (DirTri D)) (I : DirTri D) :
    prePrivArc D M I ∈ triArcs I :=
  prevTriArc_mem _

/-- Post-private drop set `S⁺ = {e⁺(I) : I ∈ M_priv}`. -/
noncomputable def postPrivDropSet (D : Digraph V) (M : Finset (DirTri D)) : Finset (V × V) :=
  (privCenters D M).image (postPrivArc D M)

/-- Pre-private drop set `S⁻ = {e⁻(I) : I ∈ M_priv}`. -/
noncomputable def prePrivDropSet (D : Digraph V) (M : Finset (DirTri D)) : Finset (V × V) :=
  (privCenters D M).image (prePrivArc D M)

/-- Double-drop arc set `C_both = A(M) \ (S⁺ ∪ S⁻)`. -/
noncomputable def doubleDropCover (D : Digraph V) (M : Finset (DirTri D)) : Finset (V × V) :=
  packArcs D M \ (postPrivDropSet D M ∪ prePrivDropSet D M)

/-- Non-private packing arcs eligible for bipartite cut dropping: `A(M) \ {a(I) : I ∈ M_priv}`. -/
noncomputable def eligibleDropArcs (D : Digraph V) (M : Finset (DirTri D)) : Finset (V × V) :=
  packArcs D M \ (privCenters D M).image (privArc D M)

/-- Bipartite cut drop set `S(b)` for a vertex 2-coloring `b : V → Bool`. -/
noncomputable def cutDropSet (D : Digraph V) (M : Finset (DirTri D)) (b : V → Bool) :
    Finset (V × V) :=
  (eligibleDropArcs D M).filter fun e => b e.1 = false ∧ b e.2 = true

/-- Bipartite cut drop cover `C(b) = A(M) \ S(b)`. -/
noncomputable def cutDropCover (D : Digraph V) (M : Finset (DirTri D)) (b : V → Bool) :
    Finset (V × V) :=
  packArcs D M \ cutDropSet D M b

/-- Pairwise vertex-disjointness of a set of directed arcs (an arc matching). -/
def IsVertexDisjointArcs (E : Finset (V × V)) : Prop :=
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

open Classical in
private lemma cutDropCover_isTriCover {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsLocallyOptTriPacking D 1 M) (b : V → Bool) :
    IsTriCover D (cutDropCover D M b) := by
  classical
  intro T hdisj
  have hT_sub_S : ∀ e ∈ triArcs T, e ∈ packArcs D M → e ∈ cutDropSet D M b := fun e heT heM => by
    by_contra hnot
    exact Finset.disjoint_left.mp hdisj heT (Finset.mem_sdiff.mpr ⟨heM, hnot⟩)
  have huniq : ∀ e₁ ∈ triArcs T, e₁ ∈ packArcs D M →
      ∀ e₂ ∈ triArcs T, e₂ ∈ packArcs D M → e₁ = e₂ := by
    intro e₁ he1T he1M e₂ he2T he2M
    by_contra hne
    have hs1 := (Finset.mem_filter.mp (hT_sub_S e₁ he1T he1M)).2
    have hs2 := (Finset.mem_filter.mp (hT_sub_S e₂ he2T he2M)).2
    rcases two_distinct_triArcs_head_to_tail hne he1T he2T with h12 | h21
    · have hEq : b e₁.2 = b e₂.1 := congrArg b h12
      rw [hs1.2, hs2.1] at hEq; exact Bool.noConfusion hEq
    · have hEq : b e₂.2 = b e₁.1 := congrArg b h21
      rw [hs2.2, hs1.1] at hEq; exact Bool.noConfusion hEq
  obtain ⟨I, hIC⟩ := contacts_nonempty_of_localOpt hM T
  rcases mem_contacts.mp hIC with ⟨hIM, hnd⟩
  obtain ⟨e₀, he₀T, he₀I⟩ := Finset.not_disjoint_iff.mp hnd
  have he₀M : e₀ ∈ packArcs D M := Finset.mem_biUnion.mpr ⟨I, hIM, he₀I⟩
  have hTI_ne : T ≠ I := fun heq => by
    subst heq
    have hcard : (triArcs T).card = 3 := triArcs_card T
    have hsub : triArcs T ⊆ {e₀} := fun e he =>
      Finset.mem_singleton.mpr (huniq e he (Finset.mem_biUnion.mpr ⟨T, hIM, he⟩) e₀ he₀T he₀M)
    have hle := Finset.card_le_card hsub
    simp at hle; omega
  have hcontacts_eq : contacts D M T = {I} := by
    ext J
    simp only [mem_contacts, Finset.mem_singleton]
    constructor
    · rintro ⟨hJM, hndJ⟩
      obtain ⟨e, heT, heJ⟩ := Finset.not_disjoint_iff.mp hndJ
      have hee0 : e = e₀ := huniq e heT (Finset.mem_biUnion.mpr ⟨J, hJM, heJ⟩) e₀ he₀T he₀M
      by_contra hne
      exact Finset.disjoint_left.mp (hM.1 J hJM I hIM hne) heJ (hee0 ▸ he₀I)
    · rintro rfl; exact ⟨hIM, hnd⟩
  have hP : IsPrivateComp D M I T := ⟨hIM, hTI_ne, hcontacts_eq⟩
  have hI_priv : I ∈ privCenters D M :=
    Finset.mem_filter.mpr ⟨hIM, T, hP⟩
  have he₀_priv : e₀ = privArc D M I := (private_comp_mem_privArc hOr hM hP).2 e₀ he₀T he₀I
  have he₀_elig := (Finset.mem_filter.mp (hT_sub_S e₀ he₀T he₀M)).1
  exact (Finset.mem_sdiff.mp he₀_elig).2
    (Finset.mem_image.mpr ⟨I, hI_priv, he₀_priv.symm⟩)

private lemma shared_arc_private_comps_outside {D : Digraph V} {M : Finset (DirTri D)}
    {I₁ I₂ P₁ P₂ : DirTri D} (hne : I₁ ≠ I₂)
    (h1 : IsPrivateComp D M I₁ P₁) (h2 : IsPrivateComp D M I₂ P₂)
    {g : V × V} (hg1 : g ∈ triArcs P₁) (hg2 : g ∈ triArcs P₂) :
    g ∉ triArcs I₁ ∧ g ∉ triArcs I₂ := by
  constructor
  · intro hgI1
    have hc : I₁ ∈ contacts D M P₂ :=
      mem_contacts.mpr ⟨h1.1, Finset.not_disjoint_iff.mpr ⟨g, hg2, hgI1⟩⟩
    rw [h2.2.2, Finset.mem_singleton] at hc
    exact hne hc
  · intro hgI2
    have hc : I₂ ∈ contacts D M P₁ :=
      mem_contacts.mpr ⟨h2.1, Finset.not_disjoint_iff.mpr ⟨g, hg1, hgI2⟩⟩
    rw [h1.2.2, Finset.mem_singleton] at hc
    exact hne.symm hc

private lemma pentagon_rigidity_post_post {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsLocallyOptTriPacking D 1 M)
    {I₁ I₂ P₁ P₂ : DirTri D} (hne : I₁ ≠ I₂)
    (h1 : IsPrivateComp D M I₁ P₁) (h2 : IsPrivateComp D M I₂ P₂)
    (hht : (postPrivArc D M I₁).2 = (postPrivArc D M I₂).1) :
    Disjoint (triArcs P₁) (triArcs P₂) := by
  rw [Finset.disjoint_left]
  intro g hg1 hg2
  obtain ⟨hgI1, hgI2⟩ := shared_arc_private_comps_outside hne h1 h2 hg1 hg2
  have hd1 := triArcs_decomp_of_mem (privArc_mem D M I₁)
  have hd2 := triArcs_decomp_of_mem (privArc_mem D M I₂)
  obtain ⟨p₁, _, _, _, _, hP1_eq⟩ :=
    exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hOr hM h1).1
  obtain ⟨p₂, hp21, _, _, _, hP2_eq⟩ :=
    exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hOr hM h2).1
  set a₁ := privArc D M I₁
  set a₂ := privArc D M I₂
  set e₁ := postPrivArc D M I₁
  set f₁ := prePrivArc D M I₁
  set e₂ := postPrivArc D M I₂
  have he1_adj : D.adj e₁.1 e₁.2 := adj_of_mem_triArcs (nextTriArc_mem _)
  have hf1_adj : D.adj f₁.1 f₁.2 := adj_of_mem_triArcs (prevTriArc_mem _)
  have ha2_adj : D.adj a₂.1 a₂.2 := adj_of_mem_triArcs (privArc_mem D M I₂)
  have hx : e₁.1 = a₁.2 := hd1.1
  have hy : e₂.1 = a₂.2 := hd2.1
  have hyw1 : f₁.1 = a₂.2 := hd1.2.2.1.symm.trans (hht.trans hy)
  have hw1 : f₁.2 = a₁.1 := hd1.2.1
  have hg1' : g = (a₁.2, p₁) ∨ g = (p₁, a₁.1) := by
    have hm : g ∈ ({a₁, (a₁.2, p₁), (p₁, a₁.1)} : Finset (V × V)) := hP1_eq ▸ hg1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · exact (hgI1 (privArc_mem D M I₁)).elim
    · exact Or.inl h
    · exact Or.inr h
  have hg2' : g = (a₂.2, p₂) ∨ g = (p₂, a₂.1) := by
    have hm : g ∈ ({a₂, (a₂.2, p₂), (p₂, a₂.1)} : Finset (V × V)) := hP2_eq ▸ hg2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · exact (hgI2 (privArc_mem D M I₂)).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hg1' with hA | hA <;> rcases hg2' with hB | hB
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    exact D.loopless _ ((hx.trans (hEq.1.trans (hy.symm.trans hht.symm))) ▸ he1_adj)
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hrev : D.adj e₁.2 e₁.1 := by rw [hht, hy, hx, hEq.1]; exact hp21
    exact hOr _ _ he1_adj hrev
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hgf1 : g = f₁ := by rw [hA, hEq.1, ← hyw1, ← hw1]
    exact hgI1 (hgf1 ▸ prevTriArc_mem _)
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hrev : D.adj a₂.2 a₂.1 := by rw [← hyw1, ← hEq.2, ← hw1]; exact hf1_adj
    exact hOr _ _ ha2_adj hrev

private lemma pentagon_rigidity_pre_pre {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsLocallyOptTriPacking D 1 M)
    {I₁ I₂ P₁ P₂ : DirTri D} (hne : I₁ ≠ I₂)
    (h1 : IsPrivateComp D M I₁ P₁) (h2 : IsPrivateComp D M I₂ P₂)
    (hht : (prePrivArc D M I₁).2 = (prePrivArc D M I₂).1) :
    Disjoint (triArcs P₁) (triArcs P₂) := by
  rw [Finset.disjoint_left]
  intro g hg1 hg2
  obtain ⟨hgI1, hgI2⟩ := shared_arc_private_comps_outside hne h1 h2 hg1 hg2
  have hd1 := triArcs_decomp_of_mem (privArc_mem D M I₁)
  have hd2 := triArcs_decomp_of_mem (privArc_mem D M I₂)
  obtain ⟨p₁, _, hp12, _, _, hP1_eq⟩ :=
    exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hOr hM h1).1
  obtain ⟨p₂, _, _, _, _, hP2_eq⟩ :=
    exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hOr hM h2).1
  set a₁ := privArc D M I₁
  set a₂ := privArc D M I₂
  set f₁ := prePrivArc D M I₁
  set e₂ := postPrivArc D M I₂
  set f₂ := prePrivArc D M I₂
  have ha1_adj : D.adj a₁.1 a₁.2 := adj_of_mem_triArcs (privArc_mem D M I₁)
  have he2_adj : D.adj e₂.1 e₂.2 := adj_of_mem_triArcs (nextTriArc_mem _)
  have hf2_adj : D.adj f₂.1 f₂.2 := adj_of_mem_triArcs (prevTriArc_mem _)
  have hy1 : f₁.2 = a₁.1 := hd1.2.1
  have hz2 : f₂.2 = a₂.1 := hd2.2.1
  have he2_1 : e₂.1 = a₂.2 := hd2.1
  have he2_2 : e₂.2 = a₁.1 := hd2.2.2.1.trans (hht.symm.trans hy1)
  have hg1' : g = (a₁.2, p₁) ∨ g = (p₁, a₁.1) := by
    have hm : g ∈ ({a₁, (a₁.2, p₁), (p₁, a₁.1)} : Finset (V × V)) := hP1_eq ▸ hg1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · exact (hgI1 (privArc_mem D M I₁)).elim
    · exact Or.inl h
    · exact Or.inr h
  have hg2' : g = (a₂.2, p₂) ∨ g = (p₂, a₂.1) := by
    have hm : g ∈ ({a₂, (a₂.2, p₂), (p₂, a₂.1)} : Finset (V × V)) := hP2_eq ▸ hg2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · exact (hgI2 (privArc_mem D M I₂)).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hg1' with hA | hA <;> rcases hg2' with hB | hB
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hrev : D.adj a₁.2 a₁.1 := by rw [hEq.1, ← he2_1, ← he2_2]; exact he2_adj
    exact hOr _ _ ha1_adj hrev
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hrev : D.adj f₂.2 f₂.1 := by rw [hz2, ← hEq.2, ← hht, hy1]; exact hp12
    exact hOr _ _ hf2_adj hrev
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hge2 : g = e₂ := by rw [hB, ← hEq.2, ← he2_1, ← he2_2]
    exact hgI2 (hge2 ▸ nextTriArc_mem _)
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    exact D.loopless _ ((hht.symm.trans (hy1.trans (hEq.2.trans hz2.symm))) ▸ hf2_adj)

private lemma pentagon_rigidity_pre_post {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsLocallyOptTriPacking D 1 M)
    {I₁ I₂ P₁ P₂ : DirTri D} (hne : I₁ ≠ I₂)
    (h1 : IsPrivateComp D M I₁ P₁) (h2 : IsPrivateComp D M I₂ P₂)
    (hht : (prePrivArc D M I₁).2 = (postPrivArc D M I₂).1) :
    Disjoint (triArcs P₁) (triArcs P₂) := by
  rw [Finset.disjoint_left]
  intro g hg1 hg2
  obtain ⟨hgI1, hgI2⟩ := shared_arc_private_comps_outside hne h1 h2 hg1 hg2
  have hd1 := triArcs_decomp_of_mem (privArc_mem D M I₁)
  have hd2 := triArcs_decomp_of_mem (privArc_mem D M I₂)
  obtain ⟨p₁, _, hp12, _, _, hP1_eq⟩ :=
    exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hOr hM h1).1
  obtain ⟨p₂, _, _, _, _, hP2_eq⟩ :=
    exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hOr hM h2).1
  set a₁ := privArc D M I₁
  set a₂ := privArc D M I₂
  have ha1_adj : D.adj a₁.1 a₁.2 := adj_of_mem_triArcs (privArc_mem D M I₁)
  have ha2_adj : D.adj a₂.1 a₂.2 := adj_of_mem_triArcs (privArc_mem D M I₂)
  have hy_eq : a₁.1 = a₂.2 := hd1.2.1.symm.trans (hht.trans hd2.1)
  have hg1' : g = (a₁.2, p₁) ∨ g = (p₁, a₁.1) := by
    have hm : g ∈ ({a₁, (a₁.2, p₁), (p₁, a₁.1)} : Finset (V × V)) := hP1_eq ▸ hg1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · exact (hgI1 (privArc_mem D M I₁)).elim
    · exact Or.inl h
    · exact Or.inr h
  have hg2' : g = (a₂.2, p₂) ∨ g = (p₂, a₂.1) := by
    have hm : g ∈ ({a₂, (a₂.2, p₂), (p₂, a₂.1)} : Finset (V × V)) := hP2_eq ▸ hg2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · exact (hgI2 (privArc_mem D M I₂)).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hg1' with hA | hA <;> rcases hg2' with hB | hB
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    exact D.loopless _ ((hEq.1.trans hy_eq.symm) ▸ ha1_adj)
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have ha2_P1 : a₂ ∈ triArcs P₁ := by
      have hm : (p₁, a₁.1) ∈ triArcs P₁ := by rw [hP1_eq]; simp
      have hEqA : (p₁, a₁.1) = a₂ := Prod.ext hEq.2 hy_eq
      rwa [hEqA] at hm
    have hc : I₂ ∈ contacts D M P₁ :=
      mem_contacts.mpr ⟨h2.1, Finset.not_disjoint_iff.mpr ⟨a₂, ha2_P1, privArc_mem D M I₂⟩⟩
    rw [h1.2.2, Finset.mem_singleton] at hc
    exact hne.symm hc
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    exact D.loopless _ ((hEq.1.trans hy_eq.symm) ▸ hp12)
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    exact D.loopless _ ((hEq.2.symm.trans hy_eq) ▸ ha2_adj)

/-- Core conflict-rigidity lemma: when an outside triangle `T` contains `(e⁺(I₁), e⁻(I₂))`
head-to-tail and private competitors `P₁, P₂` share an arc, it pins `p₁ = a(I₂).2` and
`p₂ = a(I₁).1` and forces the cross-arcs of `K₅^reg`. -/
private lemma pentagon_rigidity_post_pre_forces_vertices {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsLocallyOptTriPacking D 1 M)
    {I₁ I₂ P₁ P₂ T : DirTri D} (hne : I₁ ≠ I₂)
    (h1 : IsPrivateComp D M I₁ P₁) (h2 : IsPrivateComp D M I₂ P₂)
    (hT1 : postPrivArc D M I₁ ∈ triArcs T) (hT2 : prePrivArc D M I₂ ∈ triArcs T)
    (hht : (postPrivArc D M I₁).2 = (prePrivArc D M I₂).1)
    (hnd : ¬ Disjoint (triArcs P₁) (triArcs P₂)) :
    D.adj (privArc D M I₁).2 (privArc D M I₂).2 ∧
    D.adj (privArc D M I₂).2 (privArc D M I₁).1 ∧
    D.adj (privArc D M I₁).1 (privArc D M I₂).1 := by
  obtain ⟨g, hg1, hg2⟩ := Finset.not_disjoint_iff.mp hnd
  obtain ⟨hgI1, hgI2⟩ := shared_arc_private_comps_outside hne h1 h2 hg1 hg2
  have hd1 := triArcs_decomp_of_mem (privArc_mem D M I₁)
  have hd2 := triArcs_decomp_of_mem (privArc_mem D M I₂)
  obtain ⟨p₁, hp11, hp12, _, _, hP1_eq⟩ :=
    exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hOr hM h1).1
  obtain ⟨p₂, _, hp22, _, _, hP2_eq⟩ :=
    exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hOr hM h2).1
  set a₁ := privArc D M I₁
  set e₁ := postPrivArc D M I₁
  set f₁ := prePrivArc D M I₁
  set a₂ := privArc D M I₂
  set e₂ := postPrivArc D M I₂
  set f₂ := prePrivArc D M I₂
  have he1_1 : e₁.1 = a₁.2 := hd1.1
  have hf1_2 : f₁.2 = a₁.1 := hd1.2.1
  have he1_2 : e₁.2 = f₁.1 := hd1.2.2.1
  have he2_1 : e₂.1 = a₂.2 := hd2.1
  have hf2_2 : f₂.2 = a₂.1 := hd2.2.1
  have he2_2 : e₂.2 = f₂.1 := hd2.2.2.1
  have hT_close : D.adj f₂.2 e₁.1 := by
    obtain ⟨q, hq1, _, _, _, hT_eq⟩ := exists_third_vert_of_mem_triArcs hT1
    have hf2_m : f₂ ∈ ({e₁, (e₁.2, q), (q, e₁.1)} : Finset (V × V)) := hT_eq ▸ hT2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf2_m
    rcases hf2_m with h | h | h
    · have h12 : postPrivArc D M I₁ = prePrivArc D M I₂ := h.symm
      exact (Finset.disjoint_left.mp (hM.1 I₁ h1.1 I₂ h2.1 hne)
        (postPrivArc_mem D M I₁) (h12 ▸ prePrivArc_mem D M I₂)).elim
    · have hq : f₂.2 = q := (Prod.mk.inj h).2
      rwa [hq]
    · have hloop : f₂.1 = e₁.2 := hht.symm
      rw [h] at hloop; exact (D.loopless _ (hloop ▸ hq1)).elim
  have hg1' : g = (a₁.2, p₁) ∨ g = (p₁, a₁.1) := by
    have hm : g ∈ ({a₁, (a₁.2, p₁), (p₁, a₁.1)} : Finset (V × V)) := hP1_eq ▸ hg1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · exact (hgI1 (privArc_mem D M I₁)).elim
    · exact Or.inl h
    · exact Or.inr h
  have hg2' : g = (a₂.2, p₂) ∨ g = (p₂, a₂.1) := by
    have hm : g ∈ ({a₂, (a₂.2, p₂), (p₂, a₂.1)} : Finset (V × V)) := hP2_eq ▸ hg2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · exact (hgI2 (privArc_mem D M I₂)).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hg1' with hA | hA <;> rcases hg2' with hB | hB
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have he12 : postPrivArc D M I₁ = postPrivArc D M I₂ :=
      Prod.ext (he1_1.trans (hEq.1.trans he2_1.symm)) (hht.trans he2_2.symm)
    exact (Finset.disjoint_left.mp (hM.1 I₁ h1.1 I₂ h2.1 hne)
      (postPrivArc_mem D M I₁) (he12 ▸ postPrivArc_mem D M I₂)).elim
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hfwd : D.adj e₁.1 f₂.2 := by rw [he1_1, hf2_2, ← hEq.2]; exact hp11
    exact (hOr _ _ hfwd hT_close).elim
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    refine ⟨?_, ?_, ?_⟩
    · rw [← hEq.1]; exact hp11
    · rw [← hEq.1]; exact hp12
    · rw [hEq.2]; exact hp22
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hf12 : prePrivArc D M I₁ = prePrivArc D M I₂ :=
      Prod.ext (he1_2.symm.trans hht) (hf1_2.trans (hEq.2.trans hf2_2.symm))
    exact (Finset.disjoint_left.mp (hM.1 I₁ h1.1 I₂ h2.1 hne)
      (prePrivArc_mem D M I₁) (hf12 ▸ prePrivArc_mem D M I₂)).elim

/-- `K₅^reg`-conflict digraph `G_conf` on `privCenters D M`. -/
def ConflictAdj (D : Digraph V) (M : Finset (DirTri D)) (I₁ I₂ : DirTri D) : Prop :=
  I₁ ∈ privCenters D M ∧ I₂ ∈ privCenters D M ∧ I₁ ≠ I₂ ∧
  ∃ T : DirTri D,
    Disjoint (triArcs T) (doubleDropCover D M) ∧
    postPrivArc D M I₁ ∈ triArcs T ∧ prePrivArc D M I₂ ∈ triArcs T ∧
    (postPrivArc D M I₁).2 = (prePrivArc D M I₂).1 ∧
    ∀ P₁ P₂, IsPrivateComp D M I₁ P₁ → IsPrivateComp D M I₂ P₂ →
      ¬ Disjoint (triArcs P₁) (triArcs P₂)

private lemma missed_doubleDrop_forces_conflict {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsLocallyOptTriPacking D 3 M)
    {T : DirTri D} (hdisj : Disjoint (triArcs T) (doubleDropCover D M)) :
    ∃ I₁ I₂ : DirTri D,
      ConflictAdj D M I₁ I₂ ∧ postPrivArc D M I₁ ∈ triArcs T ∧ prePrivArc D M I₂ ∈ triArcs T := by
  classical
  have hM1 : IsLocallyOptTriPacking D 1 M := isLocallyOptTriPacking_mono (by omega) hM
  let S : Finset (V × V) := postPrivDropSet D M ∪ prePrivDropSet D M
  have hT_sub_S : ∀ e ∈ triArcs T, e ∈ packArcs D M → e ∈ S := fun e heT heM => by
    by_contra hnot
    exact Finset.disjoint_left.mp hdisj heT (Finset.mem_sdiff.mpr ⟨heM, hnot⟩)
  have hC_prop : ∀ I ∈ contacts D M T,
      I ∈ privCenters D M ∧ T ≠ I ∧
      ∃ d : V × V, d ∈ triArcs T ∧ d ∈ triArcs I ∧
        (d = postPrivArc D M I ∨ d = prePrivArc D M I) ∧
        ∀ e ∈ triArcs T, e ∈ triArcs I → e = d := by
    intro I hIC
    rcases mem_contacts.mp hIC with ⟨hIM, hnd⟩
    obtain ⟨e₀, he₀T, he₀I⟩ := Finset.not_disjoint_iff.mp hnd
    have hArc_classify : ∀ e ∈ triArcs T, e ∈ triArcs I →
        I ∈ privCenters D M ∧ (e = postPrivArc D M I ∨ e = prePrivArc D M I) := by
      intro e heT heI
      have heS : e ∈ S := hT_sub_S e heT (Finset.mem_biUnion.mpr ⟨I, hIM, heI⟩)
      rcases Finset.mem_union.mp heS with hpost | hpre
      · obtain ⟨J, hJpriv, hJe⟩ := Finset.mem_image.mp hpost
        have hIJ : I = J := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (hM.1 I hIM J (privCenters_subset D M hJpriv) hne) heI (hJe ▸ nextTriArc_mem _)
        exact ⟨hIJ ▸ hJpriv, Or.inl (hIJ ▸ hJe.symm)⟩
      · obtain ⟨J, hJpriv, hJe⟩ := Finset.mem_image.mp hpre
        have hIJ : I = J := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (hM.1 I hIM J (privCenters_subset D M hJpriv) hne) heI (hJe ▸ prevTriArc_mem _)
        exact ⟨hIJ ▸ hJpriv, Or.inr (hIJ ▸ hJe.symm)⟩
    have h0 := hArc_classify e₀ he₀T he₀I
    have hTI_ne : T ≠ I := fun heq => by
      subst heq
      have hd := triArcs_decomp_of_mem (privArc_mem D M T)
      rcases (hArc_classify (privArc D M T) (privArc_mem D M T) (privArc_mem D M T)).2 with h | h
      · exact hd.2.2.2.1 h.symm
      · exact hd.2.2.2.2.1 h.symm
    refine ⟨h0.1, hTI_ne, e₀, he₀T, he₀I, h0.2, fun e heT heI => ?_⟩
    by_contra hne
    exact hTI_ne (dirTri_unique_of_two_arcs hne heT he₀T heI he₀I)
  let C := contacts D M T
  have hexD : ∀ I : {I // I ∈ C}, ∃ d : V × V,
      d ∈ triArcs T ∧ d ∈ triArcs I.1 ∧
      (d = postPrivArc D M I.1 ∨ d = prePrivArc D M I.1) ∧
      ∀ e ∈ triArcs T, e ∈ triArcs I.1 → e = d := fun I => (hC_prop I.1 I.2).2.2
  choose d hdT hdI hdOr hdUniq using hexD
  have hd_inj : Function.Injective d := fun I₁ I₂ heq => by
    by_contra hne_sub
    have hne : I₁.1 ≠ I₂.1 := fun h => hne_sub (Subtype.ext h)
    exact Finset.disjoint_left.mp
      (hM.1 I₁.1 (mem_contacts.mp I₁.2).1 I₂.1 (mem_contacts.mp I₂.2).1 hne)
      (hdI I₁) (heq ▸ hdI I₂)
  have hC_card_le3 : C.card ≤ 3 := by
    calc C.card = Fintype.card {I // I ∈ C} := (Fintype.card_coe C).symm
      _ = ((Finset.univ : Finset {I // I ∈ C}).image d).card :=
          (Finset.card_image_of_injective _ hd_inj).symm
      _ ≤ (triArcs T).card := Finset.card_le_card fun e he => by
          obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp he; exact hdT I
      _ = 3 := triArcs_card T
  let IsConflictPair (A B : {I // I ∈ C}) : Prop :=
    A ≠ B ∧ d A = postPrivArc D M A.1 ∧ d B = prePrivArc D M B.1 ∧ (d A).2 = (d B).1
  have huniq_pair : ∀ A₁ B₁ A₂ B₂ : {I // I ∈ C},
      IsConflictPair A₁ B₁ → IsConflictPair A₂ B₂ → A₁ = A₂ ∧ B₁ = B₂ := by
    intro A₁ B₁ A₂ B₂ ⟨hAB1, hA1p, hB1p, hht1⟩ ⟨hAB2, hA2p, hB2p, hht2⟩
    have hne_post_pre : ∀ X : {I // I ∈ C}, postPrivArc D M X.1 ≠ prePrivArc D M X.1 :=
      fun X => (triArcs_decomp_of_mem (privArc_mem D M X.1)).2.2.2.2.2.1
    have hnot_B1A2 : B₁ ≠ A₂ := fun h => by
      subst h; exact hne_post_pre B₁ (hA2p.symm.trans hB1p)
    have hnot_A1B2 : A₁ ≠ B₂ := fun h => by
      subst h; exact hne_post_pre A₁ (hA1p.symm.trans hB2p)
    have hc_univ : ((Finset.univ : Finset {I // I ∈ C}).image d) ⊆ triArcs T := fun e he => by
      obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp he; exact hdT I
    -- In a 3-cycle `T`, two distinct arcs sharing head or tail must be the SAME arc!
    have hsame_tail : ∀ X Y : {I // I ∈ C}, (d X).1 = (d Y).1 → X = Y := fun X Y h => by
      apply hd_inj
      obtain ⟨p, _, hp2, _, _, hT_eq⟩ := exists_third_vert_of_mem_triArcs (hdT X)
      have hm : d Y ∈ ({d X, ((d X).2, p), (p, (d X).1)} : Finset (V × V)) := hT_eq ▸ hdT Y
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1
      · exact h1.symm
      · exfalso; rw [h1] at h; exact D.loopless _ (h.symm ▸ adj_of_mem_triArcs (hdT X))
      · exfalso; rw [h1] at h; exact D.loopless _ (h ▸ hp2)
    have hsame_head : ∀ X Y : {I // I ∈ C}, (d X).2 = (d Y).2 → X = Y := fun X Y h => by
      apply hd_inj
      obtain ⟨p, hp1, hp2, _, _, hT_eq⟩ := exists_third_vert_of_mem_triArcs (hdT X)
      have hm : d Y ∈ ({d X, ((d X).2, p), (p, (d X).1)} : Finset (V × V)) := hT_eq ▸ hdT Y
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1
      · exact h1.symm
      · exfalso; rw [h1] at h; exact D.loopless _ (h ▸ hp1)
      · exfalso; rw [h1] at h; exact D.loopless _ (h.symm ▸ adj_of_mem_triArcs (hdT X))
    -- Because `|C| ≤ 3` and `A₁, B₁, A₂, B₂` cannot satisfy `B₁ = A₂` or `A₁ = B₂`,
    -- either `A₁ = A₂` (forcing `B₁ = B₂` by `hsame_tail`) or `B₁ = B₂`
    -- (forcing `A₁ = A₂` by `hsame_head`)!
    by_cases hA : A₁ = A₂
    · refine ⟨hA, hsame_tail B₁ B₂ (hht1.symm.trans (by rw [hA]; exact hht2))⟩
    · by_cases hB : B₁ = B₂
      · exact ⟨hsame_head A₁ A₂ (hht1.trans (by rw [hB]; exact hht2.symm)), hB⟩
      · exfalso
        have h4 : ({A₁, B₁, A₂, B₂} : Finset {I // I ∈ C}).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hAB1, hA, hnot_A1B2]),
              Finset.card_insert_of_notMem (by simp [hnot_B1A2, hB]),
              Finset.card_pair (fun h => hAB2 h)]
        have hle := Finset.card_le_univ ({A₁, B₁, A₂, B₂} : Finset {I // I ∈ C})
        rw [h4, Fintype.card_coe] at hle
        omega
  by_contra hno_conf
  push Not at hno_conf
  -- For EVERY pair `(I₁, I₂)` in `C`, find `P₁, P₂`? Even simpler:
  -- Choose `P₀ I` for every `I ∈ C`. If there exists a conflict pair `(A, B)`, pick a disjoint
  -- pair `(PA, PB)` for `(A, B)` (guaranteed since `ConflictAdj D M A.1 B.1` fails!) and
  -- override `P` at `A` and `B` with `PA, PB`!
  have hexP_base : ∀ I : {I // I ∈ C}, ∃ P : DirTri D, IsPrivateComp D M I.1 P := fun I => by
    have hpriv := (hC_prop I.1 I.2).1
    unfold privCenters at hpriv
    exact (Finset.mem_filter.mp hpriv).2
  choose P₀ hP₀ using hexP_base
  have hex_good : ∃ P : {I // I ∈ C} → DirTri D,
      (∀ I, IsPrivateComp D M I.1 (P I)) ∧
      ∀ I₁ I₂ : {I // I ∈ C}, I₁ ≠ I₂ → Disjoint (triArcs (P I₁)) (triArcs (P I₂)) := by
    by_cases hexC : ∃ A B : {I // I ∈ C}, IsConflictPair A B
    · obtain ⟨A, B, hAB_conf⟩ := hexC
      have hnot_conf := hno_conf A.1 B.1
      have hAB_ne : A.1 ≠ B.1 := fun h => hAB_conf.1 (Subtype.ext h)
      have hA_priv : A.1 ∈ privCenters D M := (hC_prop A.1 A.2).1
      have hB_priv : B.1 ∈ privCenters D M := (hC_prop B.1 B.2).1
      have hA_T : postPrivArc D M A.1 ∈ triArcs T := hAB_conf.2.1 ▸ hdT A
      have hB_T : prePrivArc D M B.1 ∈ triArcs T := hAB_conf.2.2.1 ▸ hdT B
      have hht_AB : (postPrivArc D M A.1).2 = (prePrivArc D M B.1).1 :=
        hAB_conf.2.1 ▸ hAB_conf.2.2.1 ▸ hAB_conf.2.2.2
      have hnot_all : ¬ (∀ P₁ P₂, IsPrivateComp D M A.1 P₁ → IsPrivateComp D M B.1 P₂ →
          ¬ Disjoint (triArcs P₁) (triArcs P₂)) := by
        intro hall
        exact hnot_conf ⟨hA_priv, hB_priv, hAB_ne, T, hdisj, hA_T, hB_T, hht_AB, hall⟩ hA_T hB_T
      push Not at hnot_all
      obtain ⟨PA, PB, hPA, hPB, hPA_PB⟩ := hnot_all
      let P : {I // I ∈ C} → DirTri D := fun I =>
        if I = A then PA else if I = B then PB else P₀ I
      refine ⟨P, fun I => ?_, fun I₁ I₂ hne_sub => ?_⟩
      · dsimp only [P]
        split_ifs with h1 h2
        · exact h1 ▸ hPA
        · exact h2 ▸ hPB
        · exact hP₀ I
      · have hne : I₁.1 ≠ I₂.1 := fun h => hne_sub (Subtype.ext h)
        by_cases h12_AB : (I₁ = A ∧ I₂ = B) ∨ (I₁ = B ∧ I₂ = A)
        · have hne_AB : A ≠ B := hAB_conf.1
          rcases h12_AB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [P, hne_AB.symm] using hPA_PB
          · simpa [P, hne_AB.symm] using hPA_PB.symm
        · have hnot_cp : ¬ IsConflictPair I₁ I₂ ∧ ¬ IsConflictPair I₂ I₁ := by
            constructor <;> intro hcp
            · have ⟨h1, h2⟩ := huniq_pair I₁ I₂ A B hcp hAB_conf
              exact h12_AB (Or.inl ⟨h1, h2⟩)
            · have ⟨h1, h2⟩ := huniq_pair I₂ I₁ A B hcp hAB_conf
              exact h12_AB (Or.inr ⟨h2, h1⟩)
          have hP1 : IsPrivateComp D M I₁.1 (P I₁) := by
            dsimp only [P]; split_ifs with h1 h2 <;> [exact h1 ▸ hPA; exact h2 ▸ hPB; exact hP₀ I₁]
          have hP2 : IsPrivateComp D M I₂.1 (P I₂) := by
            dsimp only [P]; split_ifs with h1 h2 <;> [exact h1 ▸ hPA; exact h2 ▸ hPB; exact hP₀ I₂]
          have hd_ne : d I₁ ≠ d I₂ := fun h => hne_sub (hd_inj h)
          rcases two_distinct_triArcs_head_to_tail hd_ne (hdT I₁) (hdT I₂) with h12 | h21
          · rcases hdOr I₁ with hI1 | hI1 <;> rcases hdOr I₂ with hI2 | hI2
            · exact pentagon_rigidity_post_post hOr hM1 hne hP1 hP2 (hI1 ▸ hI2 ▸ h12)
            · exact (hnot_cp.1 ⟨hne_sub, hI1, hI2, h12⟩).elim
            · exact pentagon_rigidity_pre_post hOr hM1 hne hP1 hP2 (hI1 ▸ hI2 ▸ h12)
            · exact pentagon_rigidity_pre_pre hOr hM1 hne hP1 hP2 (hI1 ▸ hI2 ▸ h12)
          · rcases hdOr I₂ with hI2 | hI2 <;> rcases hdOr I₁ with hI1 | hI1
            · exact (pentagon_rigidity_post_post hOr hM1 hne.symm hP2 hP1 (hI2 ▸ hI1 ▸ h21)).symm
            · exact (hnot_cp.2 ⟨hne_sub.symm, hI2, hI1, h21⟩).elim
            · exact (pentagon_rigidity_pre_post hOr hM1 hne.symm hP2 hP1 (hI2 ▸ hI1 ▸ h21)).symm
            · exact (pentagon_rigidity_pre_pre hOr hM1 hne.symm hP2 hP1 (hI2 ▸ hI1 ▸ h21)).symm
    · refine ⟨P₀, hP₀, fun I₁ I₂ hne_sub => ?_⟩
      have hne : I₁.1 ≠ I₂.1 := fun h => hne_sub (Subtype.ext h)
      have hd_ne : d I₁ ≠ d I₂ := fun h => hne_sub (hd_inj h)
      rcases two_distinct_triArcs_head_to_tail hd_ne (hdT I₁) (hdT I₂) with h12 | h21
      · rcases hdOr I₁ with hI1 | hI1 <;> rcases hdOr I₂ with hI2 | hI2
        · exact pentagon_rigidity_post_post hOr hM1 hne (hP₀ I₁) (hP₀ I₂) (hI1 ▸ hI2 ▸ h12)
        · exact (hexC ⟨I₁, I₂, hne_sub, hI1, hI2, h12⟩).elim
        · exact pentagon_rigidity_pre_post hOr hM1 hne (hP₀ I₁) (hP₀ I₂) (hI1 ▸ hI2 ▸ h12)
        · exact pentagon_rigidity_pre_pre hOr hM1 hne (hP₀ I₁) (hP₀ I₂) (hI1 ▸ hI2 ▸ h12)
      · rcases hdOr I₂ with hI2 | hI2 <;> rcases hdOr I₁ with hI1 | hI1
        · exact (pentagon_rigidity_post_post hOr hM1 hne.symm
            (hP₀ I₂) (hP₀ I₁) (hI2 ▸ hI1 ▸ h21)).symm
        · exact (hexC ⟨I₂, I₁, hne_sub.symm, hI2, hI1, h21⟩).elim
        · exact (pentagon_rigidity_pre_post hOr hM1 hne.symm
            (hP₀ I₂) (hP₀ I₁) (hI2 ▸ hI1 ▸ h21)).symm
        · exact (pentagon_rigidity_pre_pre hOr hM1 hne.symm
            (hP₀ I₂) (hP₀ I₁) (hI2 ▸ hI1 ▸ h21)).symm
  obtain ⟨P, hP, hP_disj_P⟩ := hex_good
  have hP_disj_T : ∀ I : {I // I ∈ C}, Disjoint (triArcs (P I)) (triArcs T) := by
    intro I
    rw [Finset.disjoint_left]
    intro f hfP hfT
    have hd := triArcs_decomp_of_mem (privArc_mem D M I.1)
    have hne_ad : privArc D M I.1 ≠ d I := by
      rcases hdOr I with h | h
      · rw [h]; exact hd.2.2.2.1.symm
      · rw [h]; exact hd.2.2.2.2.1.symm
    have hf_not_I : f ∉ triArcs I.1 := fun hfI => by
      have h1 : f = privArc D M I.1 := (private_comp_mem_privArc hOr hM1 (hP I)).2 f hfP hfI
      have h2 : f = d I := hdUniq I f hfT hfI
      exact hne_ad (h1.symm.trans h2)
    exact no_oriented_incidence_six_cycle hOr (hP I).2.1 (hC_prop I.1 I.2).2.1 hne_ad
      (privArc_mem D M I.1) (hdI I) (private_comp_mem_privArc hOr hM1 (hP I)).1 (hdT I)
      hfP hfT hf_not_I
  let Ps : Finset (DirTri D) := (Finset.univ : Finset {I // I ∈ C}).image P
  have hP_inj : Function.Injective P := fun I₁ I₂ heq => by
    by_contra hne
    obtain ⟨e, he⟩ := triArcs_nonempty (P I₁)
    exact Finset.disjoint_left.mp (hP_disj_P I₁ I₂ hne) he (heq ▸ he)
  have hPs_card : Ps.card = C.card := by
    rw [Finset.card_image_of_injective _ hP_inj, Finset.card_univ, Fintype.card_coe]
  have hT_not_Ps : T ∉ Ps := fun hm => by
    obtain ⟨I, _, hPI⟩ := Finset.mem_image.mp hm
    obtain ⟨e, he⟩ := triArcs_nonempty T
    exact Finset.disjoint_left.mp (hP_disj_T I) (hPI ▸ he) he
  let Q : Finset (DirTri D) := insert T Ps
  have hQ_pack : IsArcDisjointTriPacking Q := by
    intro t₁ ht1 t₂ ht2 htne
    simp only [Q, Finset.mem_insert] at ht1 ht2
    rcases ht1 with rfl | h1P <;> rcases ht2 with rfl | h2P
    · exact (htne rfl).elim
    · obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp h2P; exact (hP_disj_T I).symm
    · obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp h1P; exact hP_disj_T I
    · obtain ⟨I₁, _, rfl⟩ := Finset.mem_image.mp h1P
      obtain ⟨I₂, _, rfl⟩ := Finset.mem_image.mp h2P
      exact hP_disj_P I₁ I₂ (fun heq => htne (congrArg P heq))
  have hQ_card : Q.card = C.card + 1 := by
    rw [Finset.card_insert_of_notMem hT_not_Ps, hPs_card]
  have hfilt_sub : M.filter (fun J => ∃ R ∈ Q, ¬ Disjoint (triArcs J) (triArcs R)) ⊆ C := by
    intro J hJ
    rcases Finset.mem_filter.mp hJ with ⟨hJM, R, hRQ, hnd⟩
    rcases Finset.mem_insert.mp hRQ with rfl | hRPs
    · exact mem_contacts.mpr ⟨hJM, fun hd => hnd hd.symm⟩
    · obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hRPs
      have hc : J ∈ contacts D M (P I) := mem_contacts.mpr ⟨hJM, fun hd => hnd hd.symm⟩
      rw [(hP I).2.2, Finset.mem_singleton] at hc
      exact hc ▸ I.2
  have hfilt_le :
      (M.filter (fun J => ∃ R ∈ Q, ¬ Disjoint (triArcs J) (triArcs R))).card ≤ C.card :=
    Finset.card_le_card hfilt_sub
  have hle_Q := hM.2 Q hQ_pack (by omega)
  rw [hQ_card] at hle_Q
  omega

/-- **Theorem 4.2a (`conflictGraph_is_matching_of_localOpt3`):**
6-line structural theorem: under `IsLocallyOptTriPacking D 3 M` in any finite loopless oriented
graph `D`, the `K₅^reg`-conflict digraph `ConflictAdj D M` on `privCenters D M` has:
1. `out-degree ≤ 1` (`I₁ → I₂` and `I₁ → I₂'` forces `I₂ = I₂'`),
2. `in-degree ≤ 1` (`I₁ → I₂` and `I₁' → I₂` forces `I₁ = I₁'`), and
3. ZERO length-2 directed paths (`I₁ → I₂` rules out `I₂ → I₃`),
so `G_conf` is a vertex-disjoint matching of isolated directed arcs! -/
theorem conflictGraph_is_matching_of_localOpt3 {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsLocallyOptTriPacking D 3 M) :
    (∀ I₁ I₂ I₂' : DirTri D,
      ConflictAdj D M I₁ I₂ → ConflictAdj D M I₁ I₂' → I₂ = I₂') ∧
    (∀ I₁ I₁' I₂ : DirTri D,
      ConflictAdj D M I₁ I₂ → ConflictAdj D M I₁' I₂ → I₁ = I₁') ∧
    (∀ I₁ I₂ I₃ : DirTri D,
      ConflictAdj D M I₁ I₂ → ¬ ConflictAdj D M I₂ I₃) := by
  classical
  have hM1 : IsLocallyOptTriPacking D 1 M := isLocallyOptTriPacking_mono (by omega) hM
  have hpin_verts : ∀ {I₁ I₂ : DirTri D}, ConflictAdj D M I₁ I₂ →
      ∀ {P₁ P₂ : DirTri D}, IsPrivateComp D M I₁ P₁ → IsPrivateComp D M I₂ P₂ →
        ∃ p₁ p₂ : V,
          triArcs P₁ = {privArc D M I₁, ((privArc D M I₁).2, p₁), (p₁, (privArc D M I₁).1)} ∧
          triArcs P₂ = {privArc D M I₂, ((privArc D M I₂).2, p₂), (p₂, (privArc D M I₂).1)} ∧
          p₁ = (privArc D M I₂).2 ∧ p₂ = (privArc D M I₁).1 ∧
          (postPrivArc D M I₁).2 = (prePrivArc D M I₂).1 := by
    intro I₁ I₂ ⟨_, _, hne, T, _, hT1, hT2, hht, hall⟩ P₁ P₂ hP1 hP2
    obtain ⟨g, hg1, hg2⟩ := Finset.not_disjoint_iff.mp (hall P₁ P₂ hP1 hP2)
    obtain ⟨hgI1, hgI2⟩ := shared_arc_private_comps_outside hne hP1 hP2 hg1 hg2
    have hd1 := triArcs_decomp_of_mem (privArc_mem D M I₁)
    have hd2 := triArcs_decomp_of_mem (privArc_mem D M I₂)
    obtain ⟨p₁, hp11, _, _, _, hP1_eq⟩ :=
      exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hOr hM1 hP1).1
    obtain ⟨p₂, _, _, _, _, hP2_eq⟩ :=
      exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hOr hM1 hP2).1
    set a₁ := privArc D M I₁
    set e₁ := postPrivArc D M I₁
    set f₁ := prePrivArc D M I₁
    set a₂ := privArc D M I₂
    set e₂ := postPrivArc D M I₂
    set f₂ := prePrivArc D M I₂
    have hT_close : D.adj f₂.2 e₁.1 := by
      obtain ⟨q, hq1, _, _, _, hT_eq⟩ := exists_third_vert_of_mem_triArcs hT1
      have hf2_m : f₂ ∈ ({e₁, (e₁.2, q), (q, e₁.1)} : Finset (V × V)) := hT_eq ▸ hT2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf2_m
      rcases hf2_m with h | h | h
      · have h12 : postPrivArc D M I₁ = prePrivArc D M I₂ := h.symm
        exact (Finset.disjoint_left.mp (hM.1 I₁ hP1.1 I₂ hP2.1 hne)
          (postPrivArc_mem D M I₁) (h12 ▸ prePrivArc_mem D M I₂)).elim
      · have hq : f₂.2 = q := congrArg Prod.snd h
        rwa [hq]
      · have hloop : f₂.1 = e₁.2 := hht.symm
        rw [h] at hloop; exact (D.loopless _ (hloop ▸ hq1)).elim
    have hg1' : g = (a₁.2, p₁) ∨ g = (p₁, a₁.1) := by
      have hm : g ∈ ({a₁, (a₁.2, p₁), (p₁, a₁.1)} : Finset (V × V)) := hP1_eq ▸ hg1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | h | h
      · exact (hgI1 (privArc_mem D M I₁)).elim
      · exact Or.inl h
      · exact Or.inr h
    have hg2' : g = (a₂.2, p₂) ∨ g = (p₂, a₂.1) := by
      have hm : g ∈ ({a₂, (a₂.2, p₂), (p₂, a₂.1)} : Finset (V × V)) := hP2_eq ▸ hg2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | h | h
      · exact (hgI2 (privArc_mem D M I₂)).elim
      · exact Or.inl h
      · exact Or.inr h
    rcases hg1' with hA | hA <;> rcases hg2' with hB | hB
    · have hEq := Prod.mk.inj (hA.symm.trans hB)
      have he12 : postPrivArc D M I₁ = postPrivArc D M I₂ :=
        Prod.ext (hd1.1.trans (hEq.1.trans hd2.1.symm)) (hht.trans hd2.2.2.1.symm)
      exact (Finset.disjoint_left.mp (hM.1 I₁ hP1.1 I₂ hP2.1 hne)
        (postPrivArc_mem D M I₁) (he12 ▸ postPrivArc_mem D M I₂)).elim
    · have hEq := Prod.mk.inj (hA.symm.trans hB)
      have hfwd : D.adj e₁.1 f₂.2 := by
        rw [show e₁.1 = a₁.2 from hd1.1, show f₂.2 = a₂.1 from hd2.2.1, ← hEq.2]
        exact hp11
      exact (hOr _ _ hfwd hT_close).elim
    · have hEq := Prod.mk.inj (hA.symm.trans hB)
      exact ⟨p₁, p₂, hP1_eq, hP2_eq, hEq.1, hEq.2.symm, hht⟩
    · have hEq := Prod.mk.inj (hA.symm.trans hB)
      have hf12 : prePrivArc D M I₁ = prePrivArc D M I₂ :=
        Prod.ext (hd1.2.2.1.symm.trans hht) (hd1.2.1.trans (hEq.2.trans hd2.2.1.symm))
      exact (Finset.disjoint_left.mp (hM.1 I₁ hP1.1 I₂ hP2.1 hne)
        (prePrivArc_mem D M I₁) (hf12 ▸ prePrivArc_mem D M I₂)).elim
  refine ⟨?_, ?_, ?_⟩
  · intro I₁ I₂ I₂' h12 h12'
    obtain ⟨P₁, hP1⟩ := (Finset.mem_filter.mp h12.1).2
    obtain ⟨P₂, hP2⟩ := (Finset.mem_filter.mp h12.2.1).2
    obtain ⟨P₂', hP2'⟩ := (Finset.mem_filter.mp h12'.2.1).2
    obtain ⟨p₁, _, hP1_eq, _, hp1_2, _, hht2⟩ := hpin_verts h12 hP1 hP2
    obtain ⟨p₁', _, hP1'_eq, _, hp1_2', _, hht2'⟩ := hpin_verts h12' hP1 hP2'
    have hp1_eq : p₁ = p₁' := by
      have hmem : ((privArc D M I₁).2, p₁') ∈
          ({privArc D M I₁, ((privArc D M I₁).2, p₁), (p₁, (privArc D M I₁).1)} :
            Finset (V × V)) := by
        rw [← hP1_eq, hP1'_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exfalso
        have hfst : (privArc D M I₁).2 = (privArc D M I₁).1 := congrArg Prod.fst h
        exact D.loopless _ (hfst ▸ adj_of_mem_triArcs (privArc_mem D M I₁))
      · exact (Prod.mk.inj h).2.symm
      · exfalso
        have hloop : (privArc D M I₁).2 = p₁ := (Prod.mk.inj h).1
        have h_in1 : ((privArc D M I₁).2, p₁) ∈ triArcs P₁ := by rw [hP1_eq]; simp
        exact D.loopless _ (hloop ▸ adj_of_mem_triArcs h_in1)
    have heq_post : postPrivArc D M I₂ = postPrivArc D M I₂' := by
      have hd2 := triArcs_decomp_of_mem (privArc_mem D M I₂)
      have hd2' := triArcs_decomp_of_mem (privArc_mem D M I₂')
      exact Prod.ext (hd2.1.trans (hp1_2.symm.trans (hp1_eq.trans (hp1_2'.trans hd2'.1.symm))))
        (hd2.2.2.1.trans (hht2.symm.trans (hht2'.trans hd2'.2.2.1.symm)))
    by_contra hne
    exact Finset.disjoint_left.mp (hM.1 I₂ hP2.1 I₂' hP2'.1 hne)
      (postPrivArc_mem D M I₂) (heq_post ▸ postPrivArc_mem D M I₂')
  · intro I₁ I₁' I₂ h12 h12'
    obtain ⟨P₁, hP1⟩ := (Finset.mem_filter.mp h12.1).2
    obtain ⟨P₁', hP1'⟩ := (Finset.mem_filter.mp h12'.1).2
    obtain ⟨P₂, hP2⟩ := (Finset.mem_filter.mp h12.2.1).2
    obtain ⟨_, p₂, _, hP2_eq, _, hp2_1, hht1⟩ := hpin_verts h12 hP1 hP2
    obtain ⟨_, p₂', _, hP2'_eq, _, hp2_1', hht1'⟩ := hpin_verts h12' hP1' hP2
    have hp2_eq : p₂ = p₂' := by
      have hmem : (p₂', (privArc D M I₂).1) ∈
          ({privArc D M I₂, ((privArc D M I₂).2, p₂), (p₂, (privArc D M I₂).1)} :
            Finset (V × V)) := by
        rw [← hP2_eq, hP2'_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exfalso
        have hsnd : (privArc D M I₂).1 = (privArc D M I₂).2 := congrArg Prod.snd h
        exact D.loopless _ (hsnd ▸ adj_of_mem_triArcs (privArc_mem D M I₂))
      · exfalso
        have hloop : (privArc D M I₂).1 = p₂ := (Prod.mk.inj h).2
        have h_in2 : (p₂, (privArc D M I₂).1) ∈ triArcs P₂ := by rw [hP2_eq]; simp
        exact D.loopless _ (hloop ▸ adj_of_mem_triArcs h_in2)
      · exact (Prod.mk.inj h).1.symm
    have heq_pre : prePrivArc D M I₁ = prePrivArc D M I₁' := by
      have hd1 := triArcs_decomp_of_mem (privArc_mem D M I₁)
      have hd1' := triArcs_decomp_of_mem (privArc_mem D M I₁')
      exact Prod.ext
        (hd1.2.2.1.symm.trans (hht1.trans (hht1'.symm.trans hd1'.2.2.1)))
        (hd1.2.1.trans (hp2_1.symm.trans (hp2_eq.trans (hp2_1'.trans hd1'.2.1.symm))))
    by_contra hne
    exact Finset.disjoint_left.mp (hM.1 I₁ hP1.1 I₁' hP1'.1 hne)
      (prePrivArc_mem D M I₁) (heq_pre ▸ prePrivArc_mem D M I₁')
  · intro I₁ I₂ I₃ h12 h23
    obtain ⟨P₁, hP1⟩ := (Finset.mem_filter.mp h12.1).2
    obtain ⟨P₂, hP2⟩ := (Finset.mem_filter.mp h12.2.1).2
    obtain ⟨P₃, hP3⟩ := (Finset.mem_filter.mp h23.2.1).2
    obtain ⟨_, p₂, _, hP2_eq, _, hp2_1, hht12⟩ := hpin_verts h12 hP1 hP2
    obtain ⟨p₂', _, hP2'_eq, _, hp2_3, _, hht23⟩ := hpin_verts h23 hP2 hP3
    have hp2_eq : p₂ = p₂' := by
      have hmem : ((privArc D M I₂).2, p₂') ∈
          ({privArc D M I₂, ((privArc D M I₂).2, p₂), (p₂, (privArc D M I₂).1)} :
            Finset (V × V)) := by
        rw [← hP2_eq, hP2'_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exfalso
        have hfst : (privArc D M I₂).2 = (privArc D M I₂).1 := congrArg Prod.fst h
        exact D.loopless _ (hfst ▸ adj_of_mem_triArcs (privArc_mem D M I₂))
      · exact (Prod.mk.inj h).2.symm
      · exfalso
        have hloop : (privArc D M I₂).2 = p₂ := (Prod.mk.inj h).1
        have h_in2 : ((privArc D M I₂).2, p₂) ∈ triArcs P₂ := by rw [hP2_eq]; simp
        exact D.loopless _ (hloop ▸ adj_of_mem_triArcs h_in2)
    have hq_eq : (prePrivArc D M I₁).1 = (postPrivArc D M I₃).2 := by
      have hd1 := triArcs_decomp_of_mem (privArc_mem D M I₁)
      have hd2 := triArcs_decomp_of_mem (privArc_mem D M I₂)
      have hd3 := triArcs_decomp_of_mem (privArc_mem D M I₃)
      exact hd1.2.2.1.symm.trans (hht12.trans (hd2.2.2.1.symm.trans (hht23.trans hd3.2.2.1.symm)))
    have hpre1_raw : D.adj (prePrivArc D M I₁).1 (prePrivArc D M I₁).2 :=
      adj_of_mem_triArcs (prePrivArc_mem D M I₁)
    have hpre1 : D.adj (prePrivArc D M I₁).1 (privArc D M I₁).1 :=
      (triArcs_decomp_of_mem (privArc_mem D M I₁)).2.1 ▸ hpre1_raw
    have hpost3_raw : D.adj (postPrivArc D M I₃).1 (postPrivArc D M I₃).2 :=
      adj_of_mem_triArcs (postPrivArc_mem D M I₃)
    have hpost3 : D.adj (privArc D M I₃).2 (postPrivArc D M I₃).2 :=
      (triArcs_decomp_of_mem (privArc_mem D M I₃)).1 ▸ hpost3_raw
    rw [← hp2_1, hp2_eq, hp2_3, hq_eq] at hpre1
    exact hOr _ _ hpre1 hpost3

/--
info: 'DATG.Core.V75CrossPollination.conflictGraph_is_matching_of_localOpt3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conflictGraph_is_matching_of_localOpt3

private def cutPhi (E : Finset (V × V)) (x : V → ℚ) : ℚ :=
  ∑ e ∈ E, (1 - x e.1) * x e.2

omit [Fintype V] in
private lemma pipage_pair_step {D : Digraph V} (hOr : D.IsOriented) {E : Finset (V × V)}
    (hE : ∀ e ∈ E, D.adj e.1 e.2) {u v : V} (huvE : (u, v) ∈ E)
    (x : V → ℚ) (hxu : x u = 1 / 2) (hxv : x v = 1 / 2) :
    let x₁ : V → ℚ := fun w => if w = u then 0 else if w = v then 1 else x w
    let x₂ : V → ℚ := fun w => if w = u then 1 else if w = v then 0 else x w
    cutPhi E x₁ + cutPhi E x₂ = 2 * cutPhi E x + 1 / 2 := by
  intro x₁ x₂
  have huv_adj : D.adj u v := hE (u, v) huvE
  have hvu_not : (v, u) ∉ E := fun h => hOr u v huv_adj (hE (v, u) h)
  have hdiff : cutPhi E x₁ + cutPhi E x₂ - 2 * cutPhi E x =
      ∑ e ∈ E, if e = (u, v) then (1 / 2 : ℚ) else 0 := by
    simp only [cutPhi, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rcases e with ⟨p, q⟩
    have hpq : p ≠ q := fun h => D.loopless _ (h ▸ hE (p, q) he)
    by_cases hpu : p = u
    · subst hpu
      by_cases hqv : q = v
      · subst hqv
        have hqp : q ≠ p := Ne.symm hpq
        simp only [x₁, x₂, ↓reduceIte, hqp, hxu, hxv]
        norm_num
      · have hqu : q ≠ p := Ne.symm hpq
        have hne_pair : (p, q) ≠ (p, v) := fun h => hqv (Prod.mk.inj h).2
        simp only [x₁, x₂, ↓reduceIte, hqu, hqv, hne_pair, hxu]
        ring
    · by_cases hpv : p = v
      · subst hpv
        by_cases hqu : q = u
        · subst hqu; exact (hvu_not he).elim
        · have hqv : q ≠ p := Ne.symm hpq
          have hne_pair : (p, q) ≠ (u, p) := fun h => hpu (Prod.mk.inj h).1
          simp only [x₁, x₂, ↓reduceIte, hpu, hqu, hqv, hne_pair, hxv]
          ring
      · have hne_pair : (p, q) ≠ (u, v) := fun h => hpu (Prod.mk.inj h).1
        by_cases hqu : q = u
        · subst hqu
          simp only [x₁, x₂, ↓reduceIte, hpu, hpv, hne_pair, hxu]
          ring
        · by_cases hqv : q = v
          · subst hqv
            simp only [x₁, x₂, ↓reduceIte, hpu, hpv, hqu, hne_pair, hxv]
            ring
          · simp only [x₁, x₂, ↓reduceIte, hpu, hpv, hqu, hqv, hne_pair]
            ring
  rw [Finset.sum_ite_eq'] at hdiff
  simp [huvE] at hdiff
  linarith

omit [Fintype V] [DecidableEq V] in
private lemma pipage_phase1 {D : Digraph V} (hOr : D.IsOriented) {E : Finset (V × V)}
    (hE : ∀ e ∈ E, D.adj e.1 e.2) :
    ∀ L : List (V × V), L.Nodup → (∀ e ∈ L, e ∈ E) →
      (∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ →
        e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) →
      ∀ x : V → ℚ, (∀ e ∈ L, x e.1 = 1 / 2 ∧ x e.2 = 1 / 2) →
      ∃ x' : V → ℚ,
        cutPhi E x + (L.length : ℚ) / 4 ≤ cutPhi E x' ∧
        (∀ v : V, (∃ e ∈ L, v = e.1 ∨ v = e.2) → x' v = 0 ∨ x' v = 1) ∧
        (∀ v : V, (∀ e ∈ L, v ≠ e.1 ∧ v ≠ e.2) → x' v = x v) := by
  classical
  intro L
  induction L with
  | nil =>
    intro _ _ _ x _
    exact ⟨x, by simp, fun _ ⟨_, h, _⟩ => (List.not_mem_nil h).elim, fun _ _ => rfl⟩
  | cons a rest ih =>
    intro hnd hsub hvd x hx
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hrest_nd⟩
    rcases a with ⟨u, v⟩
    have huvE : (u, v) ∈ E := hsub (u, v) (List.mem_cons_self ..)
    have huv_ne : u ≠ v := fun h => D.loopless _ (h ▸ hE (u, v) huvE)
    have hxy := hx (u, v) (List.mem_cons_self ..)
    let x₁ : V → ℚ := fun w => if w = u then 0 else if w = v then 1 else x w
    let x₂ : V → ℚ := fun w => if w = u then 1 else if w = v then 0 else x w
    have hstep := pipage_pair_step hOr hE huvE x hxy.1 hxy.2
    have hpick : ∃ y : V → ℚ,
        cutPhi E x + 1 / 4 ≤ cutPhi E y ∧
        (y u = 0 ∨ y u = 1) ∧ (y v = 0 ∨ y v = 1) ∧
        (∀ w : V, w ≠ u → w ≠ v → y w = x w) := by
      by_cases h12 : cutPhi E x₁ ≥ cutPhi E x₂
      · refine ⟨x₁, by linarith, Or.inl (by simp [x₁]),
          Or.inr (by dsimp only [x₁]; split_ifs <;> first | rfl | simp_all),
          fun w hwu hwv => by dsimp only [x₁]; split_ifs <;> first | rfl | contradiction⟩
      · refine ⟨x₂, by linarith, Or.inr (by simp [x₂]),
          Or.inl (by dsimp only [x₂]; split_ifs <;> first | rfl | simp_all),
          fun w hwu hwv => by dsimp only [x₂]; split_ifs <;> first | rfl | contradiction⟩
    obtain ⟨y, hy_phi, hy_u, hy_v, hy_rest⟩ := hpick
    have hy_on_rest : ∀ e ∈ rest, y e.1 = 1 / 2 ∧ y e.2 = 1 / 2 := by
      intro e he
      have hne : (u, v) ≠ e := fun h => ha_not (h ▸ he)
      have hdisj := hvd (u, v) (List.mem_cons_self ..) e (List.mem_cons_of_mem _ he) hne
      have hxe := hx e (List.mem_cons_of_mem _ he)
      exact ⟨(hy_rest e.1 hdisj.1.symm hdisj.2.2.1.symm).trans hxe.1,
        (hy_rest e.2 hdisj.2.1.symm hdisj.2.2.2.symm).trans hxe.2⟩
    obtain ⟨x', hx'_phi, hx'_bin, hx'_fix⟩ := ih hrest_nd
      (fun e he => hsub e (List.mem_cons_of_mem _ he))
      (fun e₁ h1 e₂ h2 hne =>
        hvd e₁ (List.mem_cons_of_mem _ h1) e₂ (List.mem_cons_of_mem _ h2) hne)
      y hy_on_rest
    refine ⟨x', ?_, ?_, ?_⟩
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · intro w hw
      rcases hw with ⟨e, heL, hwe⟩
      rcases List.mem_cons.mp heL with rfl | heR
      · have hnot_in_rest : ∀ e' ∈ rest, w ≠ e'.1 ∧ w ≠ e'.2 := by
          intro e' he'
          have hne : (u, v) ≠ e' := fun h => ha_not (h ▸ he')
          have hd := hvd (u, v) (List.mem_cons_self ..) e' (List.mem_cons_of_mem _ he') hne
          rcases hwe with rfl | rfl
          · exact ⟨hd.1, hd.2.1⟩
          · exact ⟨hd.2.2.1, hd.2.2.2⟩
        rw [hx'_fix w hnot_in_rest]
        rcases hwe with rfl | rfl
        · exact hy_u
        · exact hy_v
      · exact hx'_bin w ⟨e, heR, hwe⟩
    · intro w hw
      have hwu : w ≠ u := (hw (u, v) (List.mem_cons_self ..)).1
      have hwv : w ≠ v := (hw (u, v) (List.mem_cons_self ..)).2
      have hrest_w : ∀ e ∈ rest, w ≠ e.1 ∧ w ≠ e.2 :=
        fun e he => hw e (List.mem_cons_of_mem _ he)
      exact (hx'_fix w hrest_w).trans (hy_rest w hwu hwv)

omit [Fintype V] in
private lemma pipage_single_step {D : Digraph V} {E : Finset (V × V)}
    (hE : ∀ e ∈ E, D.adj e.1 e.2) (u : V) (x : V → ℚ) (hxu : x u = 1 / 2) :
    let x₀ : V → ℚ := fun w => if w = u then 0 else x w
    let x₁ : V → ℚ := fun w => if w = u then 1 else x w
    cutPhi E x₀ + cutPhi E x₁ = 2 * cutPhi E x := by
  intro x₀ x₁
  simp only [cutPhi, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rcases e with ⟨p, q⟩
  have hpq : p ≠ q := fun h => D.loopless _ (h ▸ hE (p, q) he)
  by_cases hpu : p = u
  · subst hpu
    have hqu : q ≠ p := Ne.symm hpq
    simp only [x₀, x₁, ↓reduceIte, hqu, hxu]
    ring
  · by_cases hqu : q = u
    · subst hqu
      simp only [x₀, x₁, ↓reduceIte, hpu, hxu]
      ring
    · simp only [x₀, x₁, ↓reduceIte, hpu, hqu]
      ring

omit [Fintype V] [DecidableEq V] in
private lemma pipage_phase2 {D : Digraph V} {E : Finset (V × V)}
    (hE : ∀ e ∈ E, D.adj e.1 e.2) :
    ∀ S : Finset V, ∀ x : V → ℚ,
      (∀ v ∈ S, x v = 1 / 2) → (∀ v ∉ S, x v = 0 ∨ x v = 1) →
      ∃ x' : V → ℚ, cutPhi E x ≤ cutPhi E x' ∧ ∀ v : V, x' v = 0 ∨ x' v = 1 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x _ hbin
    exact ⟨x, le_rfl, fun v => hbin v (Finset.notMem_empty v)⟩
  | @insert u s hu ih =>
    intro x hhalf hbin
    have hxu : x u = 1 / 2 := hhalf u (Finset.mem_insert_self u s)
    let x₀ : V → ℚ := fun w => if w = u then 0 else x w
    let x₁ : V → ℚ := fun w => if w = u then 1 else x w
    have hstep := pipage_single_step hE u x hxu
    have hpick : ∃ y : V → ℚ,
        cutPhi E x ≤ cutPhi E y ∧ (y u = 0 ∨ y u = 1) ∧ ∀ w : V, w ≠ u → y w = x w := by
      by_cases h01 : cutPhi E x₀ ≥ cutPhi E x₁
      · exact ⟨x₀, by linarith, Or.inl (by simp [x₀]),
          fun w hw => ite_eq_right_iff.mpr (fun h => absurd h hw)⟩
      · exact ⟨x₁, by linarith, Or.inr (by simp [x₁]),
          fun w hw => ite_eq_right_iff.mpr (fun h => absurd h hw)⟩
    obtain ⟨y, hy_phi, hy_u, hy_rest⟩ := hpick
    have hy_half : ∀ v ∈ s, y v = 1 / 2 := fun v hv => by
      have hvu : v ≠ u := fun h => hu (h ▸ hv)
      exact (hy_rest v hvu).trans (hhalf v (Finset.mem_insert_of_mem hv))
    have hy_bin : ∀ v ∉ s, y v = 0 ∨ y v = 1 := fun v hv => by
      by_cases hvu : v = u
      · exact hvu ▸ hy_u
      · rw [hy_rest v hvu]
        exact hbin v (fun hm => by
          rcases Finset.mem_insert.mp hm with h | h
          · exact hvu h
          · exact hv h)
    obtain ⟨x', hx'_phi, hx'_bin⟩ := ih y hy_half hy_bin
    exact ⟨x', hy_phi.trans hx'_phi, hx'_bin⟩

private lemma matching_seeded_pipage_cutDrop_bound
    {D : Digraph V} (hOr : D.IsOriented)
    (M : Finset (DirTri D)) (hM : IsLocallyOptTriPacking D 1 M)
    (M_arc : Finset (V × V)) (hsub : M_arc ⊆ eligibleDropArcs D M)
    (hmatch : IsVertexDisjointArcs M_arc) :
    ∃ b : V → Bool, cutDropCover D M b ⊆ packArcs D M ∧ IsTriCover D (cutDropCover D M b) ∧
      4 * (cutDropCover D M b).card ≤
        10 * (privCenters D M).card + 9 * (freeCenters D M).card - M_arc.card := by
  classical
  let E : Finset (V × V) := eligibleDropArcs D M
  have hE_adj : ∀ e ∈ E, D.adj e.1 e.2 := fun e he => by
    have heM := (Finset.mem_sdiff.mp he).1
    obtain ⟨I, _, heI⟩ := Finset.mem_biUnion.mp heM
    exact adj_of_mem_triArcs heI
  have hE_card : E.card = 2 * (privCenters D M).card + 3 * (freeCenters D M).card := by
    have hsub_priv : (privCenters D M).image (privArc D M) ⊆ packArcs D M := by
      intro e he
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_biUnion.mpr ⟨I, privCenters_subset D M hI, privArc_mem D M I⟩
    have hcard_priv : ((privCenters D M).image (privArc D M)).card = (privCenters D M).card := by
      refine Finset.card_image_of_injOn fun I₁ h1 I₂ h2 heq => ?_
      by_contra hne
      exact Finset.disjoint_left.mp
        (hM.1 I₁ (privCenters_subset D M h1) I₂ (privCenters_subset D M h2) hne)
        (privArc_mem D M I₁) (heq ▸ privArc_mem D M I₂)
    rw [show E = eligibleDropArcs D M from rfl, eligibleDropArcs,
      Finset.card_sdiff_of_subset hsub_priv, packArcs_card hM.1, hcard_priv,
      ← card_priv_add_free D M]
    omega
  let x₀ : V → ℚ := fun _ => 1 / 2
  have hx₀_phi : cutPhi E x₀ = (E.card : ℚ) / 4 := by
    simp only [cutPhi, x₀]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  let L : List (V × V) := M_arc.toList
  have hL_len : L.length = M_arc.card := Finset.length_toList M_arc
  obtain ⟨x₁, hx1_phi, hx1_bin, hx1_fix⟩ := pipage_phase1 hOr hE_adj L (Finset.nodup_toList M_arc)
    (fun e he => hsub (Finset.mem_toList.mp he))
    (fun e₁ h1 e₂ h2 hne => hmatch e₁ (Finset.mem_toList.mp h1) e₂ (Finset.mem_toList.mp h2) hne)
    x₀ (fun _ _ => ⟨rfl, rfl⟩)
  let S : Finset V := Finset.univ.filter fun v => ∀ e ∈ L, v ≠ e.1 ∧ v ≠ e.2
  have hx1_half : ∀ v ∈ S, x₁ v = 1 / 2 := fun v hv =>
    hx1_fix v (Finset.mem_filter.mp hv).2
  have hx1_out_bin : ∀ v ∉ S, x₁ v = 0 ∨ x₁ v = 1 := fun v hv => by
    have hnot : ¬ ∀ e ∈ L, v ≠ e.1 ∧ v ≠ e.2 :=
      fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    push Not at hnot
    obtain ⟨e, heL, hve⟩ := hnot
    refine hx1_bin v ⟨e, heL, ?_⟩
    by_cases h1 : v = e.1
    · exact Or.inl h1
    · exact Or.inr (hve h1)
  obtain ⟨x₂, hx2_phi, hx2_bin⟩ := pipage_phase2 hE_adj S x₁ hx1_half hx1_out_bin
  let b : V → Bool := fun v => decide (x₂ v = 1)
  have hphi_eq_card : cutPhi E x₂ = ((cutDropSet D M b).card : ℚ) := by
    have hterm : ∀ e ∈ E, (1 - x₂ e.1) * x₂ e.2 =
        if b e.1 = false ∧ b e.2 = true then (1 : ℚ) else 0 := by
      intro e _
      rcases hx2_bin e.1 with h1 | h1 <;> rcases hx2_bin e.2 with h2 | h2
      · simp [b, h1, h2]
      · simp [b, h1, h2]
      · simp [b, h1, h2]
      · simp [b, h1, h2]
    rw [cutPhi, Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    rfl
  have hboundQ : ((E.card + M_arc.card : ℕ) : ℚ) ≤ ((4 * (cutDropSet D M b).card : ℕ) : ℚ) := by
    push_cast
    rw [hx₀_phi, hL_len] at hx1_phi
    rw [hphi_eq_card] at hx2_phi
    linarith
  have hboundN : E.card + M_arc.card ≤ 4 * (cutDropSet D M b).card := Nat.cast_le.mp hboundQ
  refine ⟨b, Finset.sdiff_subset, cutDropCover_isTriCover hOr hM b, ?_⟩
  have hsub_cut : cutDropSet D M b ⊆ packArcs D M :=
    (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hcov_card : (cutDropCover D M b).card + (cutDropSet D M b).card = (packArcs D M).card :=
    Finset.card_sdiff_add_card_eq_card hsub_cut
  have hpack_card : (packArcs D M).card =
      3 * (privCenters D M).card + 3 * (freeCenters D M).card := by
    rw [packArcs_card hM.1, ← card_priv_add_free D M]; omega
  omega

open Classical in
/-- Conflict-in-degree-1 centers `S_in`. -/
noncomputable def conflictInCenters (D : Digraph V) (M : Finset (DirTri D)) :
    Finset (DirTri D) :=
  (privCenters D M).filter fun I₂ => ∃ I₁ : DirTri D, ConflictAdj D M I₁ I₂

open Classical in
/-- Conflict-out-degree-1 centers `S_out`. -/
noncomputable def conflictOutCenters (D : Digraph V) (M : Finset (DirTri D)) :
    Finset (DirTri D) :=
  (privCenters D M).filter fun I₁ => ∃ I₂ : DirTri D, ConflictAdj D M I₁ I₂

/-- Exact matching-conflict sub-packing cover `C_A* = A(M) \ (S⁺ ∪ {e⁻(I) : I ∈ M_priv \ S_in})`. -/
noncomputable def conflictMatchCoverA (D : Digraph V) (M : Finset (DirTri D)) :
    Finset (V × V) :=
  packArcs D M \
    (postPrivDropSet D M ∪ (privCenters D M \ conflictInCenters D M).image (prePrivArc D M))

/-- Dual matching-conflict sub-packing cover `C_B* = A(M) \ (S⁻ ∪ {e⁺(I) : I ∈ M_priv \ S_out})`. -/
noncomputable def conflictMatchCoverB (D : Digraph V) (M : Finset (DirTri D)) :
    Finset (V × V) :=
  packArcs D M \
    (prePrivDropSet D M ∪ (privCenters D M \ conflictOutCenters D M).image (postPrivArc D M))

/-- **Theorem 4.2b (`oriented_subpacking_thirtythree_fourteenths_cover` — NEW UNIVERSAL RECORD!):**
For EVERY finite loopless oriented graph `D` (allowing arbitrary `K₅^reg` subtournaments and
unbounded multiplicity), EVERY depth-`3` locally optimal directed triangle packing `M`, and
EVERY vertex-disjoint matching `M_arc ⊆ eligibleDropArcs D M`:
1. Both `C_A*` and `C_B*` are valid triangle covers inside `packArcs D M` of exact cardinality
   `|M_priv| + m_conf + 3 |M_free| ≤ (3/2) |M_priv| + 3 |M_free|` (`m_conf = |S_in| = |S_out|`);
2. Whenever `2 |M_priv| - m_conf ≥ |M|` (in particular `3 |M_priv| ≥ 2 |M|`), `|C_A*| ≤ 2 |M|`;
3. Blending `C_A*` with matching-seeded cut-drop Pipage gives a sub-packing cover `C ⊆ packArcs D M`
   with **`14 * C.card ≤ 33 * M.card - 3 * M_arc.card`** (`33/14 ≈ 2.3571 < 12/5 = 2.4`). -/
theorem oriented_subpacking_thirtythree_fourteenths_cover
    {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsLocallyOptTriPacking D 3 M)
    (M_arc : Finset (V × V)) (hsub : M_arc ⊆ eligibleDropArcs D M)
    (hmatch : IsVertexDisjointArcs M_arc) :
    let m_conf := (conflictInCenters D M).card
    (conflictMatchCoverA D M ⊆ packArcs D M ∧
     conflictMatchCoverB D M ⊆ packArcs D M ∧
     IsTriCover D (conflictMatchCoverA D M) ∧
     IsTriCover D (conflictMatchCoverB D M) ∧
     (conflictMatchCoverA D M).card =
       (privCenters D M).card + m_conf + 3 * (freeCenters D M).card ∧
     (conflictMatchCoverB D M).card =
       (privCenters D M).card + m_conf + 3 * (freeCenters D M).card ∧
     2 * m_conf ≤ (privCenters D M).card) ∧
    (M.card + m_conf ≤ 2 * (privCenters D M).card →
      (conflictMatchCoverA D M).card ≤ 2 * M.card) ∧
    (∃ C ⊆ packArcs D M, IsTriCover D C ∧ 14 * C.card ≤ 33 * M.card - 3 * M_arc.card) := by
  classical
  have hM1 : IsLocallyOptTriPacking D 1 M := isLocallyOptTriPacking_mono (by omega) hM
  obtain ⟨hout1, hin1, hno2⟩ := conflictGraph_is_matching_of_localOpt3 hOr hM
  have hSin_eq_Sout : (conflictInCenters D M).card = (conflictOutCenters D M).card := by
    have hexOut : ∀ I₂ : {I // I ∈ conflictInCenters D M},
        ∃ I₁ : DirTri D, ConflictAdj D M I₁ I₂.1 := fun I₂ =>
      (Finset.mem_filter.mp I₂.2).2
    choose f hf using hexOut
    have hfinj : Function.Injective f := fun a b heq =>
      Subtype.ext (hout1 _ _ _ (hf a) (heq ▸ hf b))
    have himg_sub : (Finset.univ : Finset {I // I ∈ conflictInCenters D M}).image f ⊆
        conflictOutCenters D M := by
      intro I₁ hI1
      obtain ⟨I₂, _, rfl⟩ := Finset.mem_image.mp hI1
      exact Finset.mem_filter.mpr ⟨(hf I₂).1, ⟨I₂.1, hf I₂⟩⟩
    have hle1 : (conflictInCenters D M).card ≤ (conflictOutCenters D M).card := by
      calc (conflictInCenters D M).card
          = Fintype.card {I // I ∈ conflictInCenters D M} := (Fintype.card_coe _).symm
        _ = ((Finset.univ : Finset {I // I ∈ conflictInCenters D M}).image f).card :=
            (Finset.card_image_of_injective _ hfinj).symm
        _ ≤ (conflictOutCenters D M).card := Finset.card_le_card himg_sub
    have hexIn : ∀ I₁ : {I // I ∈ conflictOutCenters D M},
        ∃ I₂ : DirTri D, ConflictAdj D M I₁.1 I₂ := fun I₁ =>
      (Finset.mem_filter.mp I₁.2).2
    choose g hg using hexIn
    have hginj : Function.Injective g := fun a b heq => Subtype.ext (hin1 _ _ _ (hg a) (heq ▸ hg b))
    have himg_sub2 : (Finset.univ : Finset {I // I ∈ conflictOutCenters D M}).image g ⊆
        conflictInCenters D M := by
      intro I₂ hI2
      obtain ⟨I₁, _, rfl⟩ := Finset.mem_image.mp hI2
      exact Finset.mem_filter.mpr ⟨(hg I₁).2.1, ⟨I₁.1, hg I₁⟩⟩
    have hle2 : (conflictOutCenters D M).card ≤ (conflictInCenters D M).card := by
      calc (conflictOutCenters D M).card
          = Fintype.card {I // I ∈ conflictOutCenters D M} := (Fintype.card_coe _).symm
        _ = ((Finset.univ : Finset {I // I ∈ conflictOutCenters D M}).image g).card :=
            (Finset.card_image_of_injective _ hginj).symm
        _ ≤ (conflictInCenters D M).card := Finset.card_le_card himg_sub2
    exact le_antisymm hle1 hle2
  have hdisj_in_out : Disjoint (conflictInCenters D M) (conflictOutCenters D M) := by
    rw [Finset.disjoint_left]
    intro I hI_in hI_out
    obtain ⟨I₁, h1⟩ := (Finset.mem_filter.mp hI_in).2
    obtain ⟨I₃, h3⟩ := (Finset.mem_filter.mp hI_out).2
    exact hno2 I₁ I I₃ h1 h3
  have hm_bound : 2 * (conflictInCenters D M).card ≤ (privCenters D M).card := by
    have hunion : conflictInCenters D M ∪ conflictOutCenters D M ⊆ privCenters D M :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj_in_out, ← hSin_eq_Sout] at hle
    omega
  have hcovA : IsTriCover D (conflictMatchCoverA D M) := by
    intro T hdisj
    have hsub_both : doubleDropCover D M ⊆ conflictMatchCoverA D M := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heM, he_not⟩
      refine Finset.mem_sdiff.mpr ⟨heM, fun hdrop => he_not ?_⟩
      rcases Finset.mem_union.mp hdrop with hp | hm
      · exact Finset.mem_union_left _ hp
      · obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨I, (Finset.mem_sdiff.mp hI).1, rfl⟩)
    have hdisj_both : Disjoint (triArcs T) (doubleDropCover D M) := hdisj.mono_right hsub_both
    obtain ⟨I₁, I₂, hconf, _, hT2⟩ := missed_doubleDrop_forces_conflict hOr hM hdisj_both
    have hI2_in : I₂ ∈ conflictInCenters D M := Finset.mem_filter.mpr ⟨hconf.2.1, ⟨I₁, hconf⟩⟩
    have he_in_CA : prePrivArc D M I₂ ∈ conflictMatchCoverA D M := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
        ⟨I₂, privCenters_subset D M hconf.2.1, prePrivArc_mem D M I₂⟩, ?_⟩
      intro hdrop
      rcases Finset.mem_union.mp hdrop with hp | hm
      · obtain ⟨J, hJ, hJe⟩ := Finset.mem_image.mp hp
        have hIJ : I₂ = J := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (hM.1 I₂ (privCenters_subset D M hconf.2.1) J (privCenters_subset D M hJ) hne)
            (prePrivArc_mem D M I₂) (hJe ▸ postPrivArc_mem D M J)
        subst hIJ
        exact (triArcs_decomp_of_mem (privArc_mem D M I₂)).2.2.2.2.2.1 hJe
      · obtain ⟨J, hJ, hJe⟩ := Finset.mem_image.mp hm
        have hIJ : I₂ = J := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (hM.1 I₂ (privCenters_subset D M hconf.2.1) J
              (privCenters_subset D M (Finset.mem_sdiff.mp hJ).1) hne)
            (prePrivArc_mem D M I₂) (hJe ▸ prePrivArc_mem D M J)
        subst hIJ
        exact (Finset.mem_sdiff.mp hJ).2 hI2_in
    exact Finset.disjoint_left.mp hdisj hT2 he_in_CA
  have hcovB : IsTriCover D (conflictMatchCoverB D M) := by
    intro T hdisj
    have hsub_both : doubleDropCover D M ⊆ conflictMatchCoverB D M := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heM, he_not⟩
      refine Finset.mem_sdiff.mpr ⟨heM, fun hdrop => he_not ?_⟩
      rcases Finset.mem_union.mp hdrop with hm | hp
      · exact Finset.mem_union_right _ hm
      · obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨I, (Finset.mem_sdiff.mp hI).1, rfl⟩)
    have hdisj_both : Disjoint (triArcs T) (doubleDropCover D M) := hdisj.mono_right hsub_both
    obtain ⟨I₁, I₂, hconf, hT1, _⟩ := missed_doubleDrop_forces_conflict hOr hM hdisj_both
    have hI1_out : I₁ ∈ conflictOutCenters D M := Finset.mem_filter.mpr ⟨hconf.1, ⟨I₂, hconf⟩⟩
    have he_in_CB : postPrivArc D M I₁ ∈ conflictMatchCoverB D M := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
        ⟨I₁, privCenters_subset D M hconf.1, postPrivArc_mem D M I₁⟩, ?_⟩
      intro hdrop
      rcases Finset.mem_union.mp hdrop with hm | hp
      · obtain ⟨J, hJ, hJe⟩ := Finset.mem_image.mp hm
        have hIJ : I₁ = J := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (hM.1 I₁ (privCenters_subset D M hconf.1) J (privCenters_subset D M hJ) hne)
            (postPrivArc_mem D M I₁) (hJe ▸ prePrivArc_mem D M J)
        subst hIJ
        exact (triArcs_decomp_of_mem (privArc_mem D M I₁)).2.2.2.2.2.1 hJe.symm
      · obtain ⟨J, hJ, hJe⟩ := Finset.mem_image.mp hp
        have hIJ : I₁ = J := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (hM.1 I₁ (privCenters_subset D M hconf.1) J
              (privCenters_subset D M (Finset.mem_sdiff.mp hJ).1) hne)
            (postPrivArc_mem D M I₁) (hJe ▸ postPrivArc_mem D M J)
        subst hIJ
        exact (Finset.mem_sdiff.mp hJ).2 hI1_out
    exact Finset.disjoint_left.mp hdisj hT1 he_in_CB
  have hcard_drop : ∀ (S_sub : Finset (DirTri D)) (_ : S_sub ⊆ privCenters D M)
      (arcFn : DirTri D → V × V) (hmem : ∀ I, arcFn I ∈ triArcs I),
      (S_sub.image arcFn).card = S_sub.card := by
    intro S_sub hS_sub arcFn hmem
    refine Finset.card_image_of_injOn fun I₁ h1 I₂ h2 heq => ?_
    by_contra hne
    exact Finset.disjoint_left.mp
      (hM.1 I₁ (privCenters_subset D M (hS_sub h1)) I₂ (privCenters_subset D M (hS_sub h2)) hne)
      (hmem I₁) (heq ▸ hmem I₂)
  have hcardA : (conflictMatchCoverA D M).card =
      (privCenters D M).card + (conflictInCenters D M).card + 3 * (freeCenters D M).card := by
    let S₁ := postPrivDropSet D M
    let S₂ := (privCenters D M \ conflictInCenters D M).image (prePrivArc D M)
    have hsub1 : S₁ ⊆ packArcs D M := fun e he => by
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_biUnion.mpr ⟨I, privCenters_subset D M hI, postPrivArc_mem D M I⟩
    have hsub2 : S₂ ⊆ packArcs D M := fun e he => by
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_biUnion.mpr
        ⟨I, privCenters_subset D M (Finset.mem_sdiff.mp hI).1, prePrivArc_mem D M I⟩
    have hdisj12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨I₁, hI1, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨I₂, hI2, heq⟩ := Finset.mem_image.mp he2
      have hIJ : I₁ = I₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (hM.1 I₁ (privCenters_subset D M hI1) I₂
            (privCenters_subset D M (Finset.mem_sdiff.mp hI2).1) hne)
          (postPrivArc_mem D M I₁) (heq ▸ prePrivArc_mem D M I₂)
      subst hIJ
      exact (triArcs_decomp_of_mem (privArc_mem D M I₁)).2.2.2.2.2.1 heq.symm
    have hS1_c : S₁.card = (privCenters D M).card :=
      hcard_drop (privCenters D M) Subset.rfl (postPrivArc D M) (postPrivArc_mem D M)
    have hS2_c : S₂.card = (privCenters D M).card - (conflictInCenters D M).card := by
      have hsub_in : conflictInCenters D M ⊆ privCenters D M := Finset.filter_subset _ _
      rw [hcard_drop _ Finset.sdiff_subset (prePrivArc D M) (prePrivArc_mem D M),
        Finset.card_sdiff_of_subset hsub_in]
    have hle_in : (conflictInCenters D M).card ≤ (privCenters D M).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [conflictMatchCoverA, Finset.card_sdiff_of_subset (Finset.union_subset hsub1 hsub2),
      Finset.card_union_of_disjoint hdisj12, packArcs_card hM.1, hS1_c, hS2_c,
      ← card_priv_add_free D M]
    omega
  have hcardB : (conflictMatchCoverB D M).card =
      (privCenters D M).card + (conflictInCenters D M).card + 3 * (freeCenters D M).card := by
    let S₁ := prePrivDropSet D M
    let S₂ := (privCenters D M \ conflictOutCenters D M).image (postPrivArc D M)
    have hsub1 : S₁ ⊆ packArcs D M := fun e he => by
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_biUnion.mpr ⟨I, privCenters_subset D M hI, prePrivArc_mem D M I⟩
    have hsub2 : S₂ ⊆ packArcs D M := fun e he => by
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_biUnion.mpr
        ⟨I, privCenters_subset D M (Finset.mem_sdiff.mp hI).1, postPrivArc_mem D M I⟩
    have hdisj12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨I₁, hI1, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨I₂, hI2, heq⟩ := Finset.mem_image.mp he2
      have hIJ : I₁ = I₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (hM.1 I₁ (privCenters_subset D M hI1) I₂
            (privCenters_subset D M (Finset.mem_sdiff.mp hI2).1) hne)
          (prePrivArc_mem D M I₁) (heq ▸ postPrivArc_mem D M I₂)
      subst hIJ
      exact (triArcs_decomp_of_mem (privArc_mem D M I₁)).2.2.2.2.2.1 heq
    have hS1_c : S₁.card = (privCenters D M).card :=
      hcard_drop (privCenters D M) Subset.rfl (prePrivArc D M) (prePrivArc_mem D M)
    have hS2_c : S₂.card = (privCenters D M).card - (conflictOutCenters D M).card := by
      have hsub_out : conflictOutCenters D M ⊆ privCenters D M := Finset.filter_subset _ _
      rw [hcard_drop _ Finset.sdiff_subset (postPrivArc D M) (postPrivArc_mem D M),
        Finset.card_sdiff_of_subset hsub_out]
    have hle_out : (conflictOutCenters D M).card ≤ (privCenters D M).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [conflictMatchCoverB, Finset.card_sdiff_of_subset (Finset.union_subset hsub1 hsub2),
      Finset.card_union_of_disjoint hdisj12, packArcs_card hM.1, hS1_c, hS2_c, hSin_eq_Sout,
      ← card_priv_add_free D M]
    omega
  obtain ⟨b, hb_sub, hb_cov, hb_card⟩ :=
    matching_seeded_pipage_cutDrop_bound hOr M hM1 M_arc hsub hmatch
  have hsum : (privCenters D M).card + (freeCenters D M).card = M.card := card_priv_add_free D M
  refine ⟨⟨Finset.sdiff_subset, Finset.sdiff_subset, hcovA, hcovB, hcardA, hcardB, hm_bound⟩,
    fun hrich => by omega, ?_⟩
  by_cases hle : (conflictMatchCoverA D M).card ≤ (cutDropCover D M b).card
  · refine ⟨conflictMatchCoverA D M, Finset.sdiff_subset, hcovA, ?_⟩
    omega
  · refine ⟨cutDropCover D M b, hb_sub, hb_cov, ?_⟩
    omega

/--
info: 'DATG.Core.V75CrossPollination.oriented_subpacking_thirtythree_fourteenths_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oriented_subpacking_thirtythree_fourteenths_cover

end DirectedTuza33Fourteenths

section LinearHypergraphNCRank

variable {K : Type*} [Field K]

/-- Image of a subspace `V ≤ E` under an operator space `L ≤ Hom_K(E, F)`:
`L · V = ⨆ f ∈ L, f(V)`. -/
def spaceImg {E F : Type*} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (L : Submodule K (E →ₗ[K] F)) (V : Submodule K E) : Submodule K F :=
  ⨆ f ∈ L, V.map f

private lemma mem_spaceImg_of_mem {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] {L : Submodule K (E →ₗ[K] F)} {V : Submodule K E}
    {f : E →ₗ[K] F} (hf : f ∈ L) {v : E} (hv : v ∈ V) :
    f v ∈ spaceImg L V :=
  Submodule.mem_iSup_of_mem f (Submodule.mem_iSup_of_mem hf (Submodule.mem_map_of_mem hv))

private lemma spaceImg_span {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (s : Set (E →ₗ[K] F)) (V : Submodule K E) :
    spaceImg (Submodule.span K s) V = ⨆ f ∈ s, V.map f := by
  apply le_antisymm
  · refine iSup₂_le fun f hf => ?_
    rintro _ ⟨v, hv, rfl⟩
    refine Submodule.span_induction (p := fun g _ => g v ∈ ⨆ h ∈ s, V.map h) ?_ ?_ ?_ ?_ hf
    · intro g hg
      exact Submodule.mem_iSup_of_mem g (Submodule.mem_iSup_of_mem hg (Submodule.mem_map_of_mem hv))
    · simp
    · intro g₁ g₂ _ _ h₁ h₂
      simpa using Submodule.add_mem _ h₁ h₂
    · intro c g _ hg
      simpa using Submodule.smul_mem _ c hg
  · exact iSup₂_le fun f hf => le_iSup₂_of_le f (Submodule.subset_span hf) le_rfl

/-- Shrunk-subspace score `dim E - dim V + dim(L · V)`. -/
noncomputable def shrunkScore {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) (V : Submodule K E) : ℕ :=
  Module.finrank K E - Module.finrank K V + Module.finrank K (spaceImg L V)

/-- Noncommutative rank `ncRank L = min_{V ≤ E} (dim E - dim V + dim(L · V))`. -/
noncomputable def ncRank {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) : ℕ :=
  sInf (Set.range (shrunkScore L))

private lemma ncRank_le_shrunkScore {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) (V : Submodule K E) :
    ncRank L ≤ shrunkScore L V :=
  Nat.sInf_le ⟨V, rfl⟩

private lemma exists_optimalShrunk {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) :
    ∃ V : Submodule K E, shrunkScore L V = ncRank L := by
  have hne : (Set.range (shrunkScore L)).Nonempty := ⟨shrunkScore L ⊥, ⊥, rfl⟩
  exact Nat.sInf_mem hne

/-- Coordinate subspace `K^S ≤ K^U` supported on `S : Finset U`. -/
def coordSub {U : Type*} (S : Finset U) : Submodule K (U → K) where
  carrier := { v | ∀ i : U, i ∉ S → v i = 0 }
  zero_mem' _ _ := rfl
  add_mem' h₁ h₂ i hi := by simp [h₁ i hi, h₂ i hi]
  smul_mem' c _ h i hi := by simp [h i hi]

private lemma finrank_coordSub {U : Type*} (S : Finset U) :
    Module.finrank K (coordSub (K := K) S) = S.card := by
  classical
  let e : coordSub (K := K) S ≃ₗ[K] ({ i : U // i ∈ S } → K) :=
    { toFun := fun v i => v.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun i => if hi : i ∈ S then f ⟨i, hi⟩ else 0, fun i hi => by simp [hi]⟩
      left_inv := fun v => by
        ext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, v.2 i hi]
      right_inv := fun f => by
        ext ⟨i, hi⟩
        simp [hi] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

section OrderedGurvits

variable [LinearOrder K] [IsStrictOrderedRing K]

private def dotOrth {n : Type*} [Fintype n] (U : Submodule K (n → K)) :
    Submodule K (n → K) where
  carrier := { v | ∀ u ∈ U, dotProduct u v = 0 }
  zero_mem' u _ := dotProduct_zero u
  add_mem' {v₁ v₂} h₁ h₂ u hu := by rw [dotProduct_add, h₁ u hu, h₂ u hu, add_zero]
  smul_mem' c {v} hv u hu := by rw [dotProduct_smul, hv u hu, smul_zero]

private def IsOrthProj {n : Type*} [Fintype n] (P : Matrix n n K)
    (V : Submodule K (n → K)) : Prop :=
  Pᵀ = P ∧ P * P = P ∧ LinearMap.range P.mulVecLin = V ∧ P.trace = (Module.finrank K V : K)

private def frobSq {P Q : Type*} [Fintype P] [Fintype Q] (B : Matrix P Q K) : K :=
  ∑ i : P, ∑ j : Q, B i j * B i j

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma trace_mul_transpose_eq_frobSq {P Q : Type*} [Fintype P] [Fintype Q]
    (B : Matrix P Q K) :
    (B * Bᵀ).trace = frobSq B := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, frobSq]

private lemma frobSq_nonneg {P Q : Type*} [Fintype P] [Fintype Q] (B : Matrix P Q K) :
    0 ≤ frobSq B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma dotProduct_self_pos {n : Type*} [Fintype n] {v : n → K} (hv : v ≠ 0) :
    0 < dotProduct v v := by
  have hex : ∃ i : n, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
    ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (mul_self_nonneg (v i₀))
      (Ne.symm (mul_ne_zero hi₀ hi₀))⟩

private lemma exists_orthProj_orderedField {n : Type*} [Fintype n] (V : Submodule K (n → K)) :
    ∃ P : Matrix n n K, IsOrthProj P V := by
  suffices h : ∀ d : ℕ, ∀ W : Submodule K (n → K), Module.finrank K W = d →
      ∃ P : Matrix n n K, IsOrthProj P W from h (Module.finrank K V) V rfl
  intro d
  induction d with
  | zero =>
    intro W hW
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW
    refine ⟨0, by simp, by simp, ?_, by simp [hW]⟩
    rw [hbot, Matrix.mulVecLin_zero, LinearMap.range_zero]
  | succ m ih =>
    intro W hW
    have hne : W ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hW
      exact Nat.zero_ne_add_one m hW
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hvv_pos : 0 < dotProduct v v := dotProduct_self_pos hv0
    have hvv_ne : dotProduct v v ≠ 0 := ne_of_gt hvv_pos
    let Lv : Submodule K (n → K) := Submodule.span K ({v} : Set (n → K))
    let W' : Submodule K (n → K) := W ⊓ dotOrth Lv
    have hsup : Lv ⊔ W' = W := by
      apply le_antisymm
      · exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW)) inf_le_left
      · intro x hxW
        let c : K := dotProduct v x / dotProduct v v
        let y : n → K := x - c • v
        have hyW : y ∈ W := W.sub_mem hxW (W.smul_mem c hvW)
        have hyOrth : y ∈ dotOrth Lv := by
          intro u hu
          rw [Submodule.mem_span_singleton] at hu
          rcases hu with ⟨a, rfl⟩
          rw [smul_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          dsimp only [c]
          rw [div_mul_cancel₀ _ hvv_ne, sub_self, mul_zero]
        have hx_eq : x = c • v + y := by simp [y]
        rw [hx_eq]
        exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) ⟨hyW, hyOrth⟩
    have hinf : Lv ⊓ W' = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u ⟨huL, huW'⟩
      change u ∈ Submodule.span K ({v} : Set (n → K)) at huL
      rw [Submodule.mem_span_singleton] at huL
      rcases huL with ⟨a, rfl⟩
      have hdot : dotProduct v (a • v) = 0 := huW'.2 v (Submodule.subset_span rfl)
      rw [dotProduct_smul, smul_eq_mul] at hdot
      have ha : a = 0 := (mul_eq_zero.mp hdot).resolve_right hvv_ne
      simp [ha]
    have hfin_Lv : Module.finrank K Lv = 1 := finrank_span_singleton hv0
    have hfin_W' : Module.finrank K W' = m := by
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq Lv W'
      rw [hsup, hinf, hW, hfin_Lv, finrank_bot] at hgr
      omega
    obtain ⟨P', hP'T, hP'idem, hP'rng, hP'tr⟩ := ih W' hfin_W'
    let Q : Matrix n n K := Matrix.of fun i j => (dotProduct v v)⁻¹ * (v i * v j)
    have hQT : Qᵀ = Q := by
      ext i j
      simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
      ring
    have hQ_mulVec : ∀ x : n → K, Q *ᵥ x = ((dotProduct v v)⁻¹ * dotProduct v x) • v := by
      intro x
      ext i
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hQ_v : Q *ᵥ v = v := by
      rw [hQ_mulVec, inv_mul_cancel₀ hvv_ne, one_smul]
    have hQ_idem : Q * Q = Q := by
      ext i j
      simp only [Matrix.mul_apply, Q, Matrix.of_apply]
      have hsum : (∑ k : n, (dotProduct v v)⁻¹ * (v i * v k) *
          ((dotProduct v v)⁻¹ * (v k * v j))) =
          (dotProduct v v)⁻¹ * (v i * v j) * ((dotProduct v v)⁻¹ * dotProduct v v) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum, inv_mul_cancel₀ hvv_ne, mul_one]
    have hQ_tr : Q.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Q, Matrix.of_apply, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hvv_ne
    have hQP' : Q * P' = 0 := by
      classical
      ext i j
      have hcol : P' *ᵥ Pi.single j (1 : K) ∈ W' := by
        rw [← hP'rng]
        exact ⟨Pi.single j 1, rfl⟩
      have hdot0 : dotProduct v (P' *ᵥ Pi.single j 1) = 0 :=
        hcol.2 v (Submodule.subset_span rfl)
      have hmv : (Q * P') *ᵥ Pi.single j (1 : K) = 0 := by
        rw [← Matrix.mulVec_mulVec, hQ_mulVec, hdot0, mul_zero, zero_smul]
      have hpt := congrFun hmv i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hpt
    have hP'Q : P' * Q = 0 := by
      have h := congrArg Matrix.transpose hQP'
      rw [Matrix.transpose_mul, hP'T, hQT, Matrix.transpose_zero] at h
      exact h
    let P : Matrix n n K := Q + P'
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · simp [P, hQT, hP'T]
    · simp [P, Matrix.add_mul, Matrix.mul_add, hQ_idem, hQP', hP'Q, hP'idem]
    · apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        rw [← hsup]
        change (Q + P') *ᵥ x ∈ Lv ⊔ W'
        rw [Matrix.add_mulVec, hQ_mulVec]
        refine Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩) ?_
        rw [← hP'rng]
        exact ⟨x, rfl⟩
      · intro x hxW
        rw [← hsup] at hxW
        rcases Submodule.mem_sup.mp hxW with ⟨u, huL, y, hyW', rfl⟩
        rw [Submodule.mem_span_singleton] at huL
        rcases huL with ⟨a, rfl⟩
        rw [← hP'rng] at hyW'
        rcases hyW' with ⟨z, rfl⟩
        refine ⟨a • v + P' *ᵥ z, ?_⟩
        change (Q + P') *ᵥ (a • v + P' *ᵥ z) = a • v + P' *ᵥ z
        rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hQ_v, Matrix.mulVec_mulVec, hQP', Matrix.zero_mulVec,
          Matrix.mulVec_mulVec, hP'idem]
        have hP'v : P' *ᵥ v = 0 := by
          rw [← hQ_v, Matrix.mulVec_mulVec, hP'Q, Matrix.zero_mulVec]
        rw [hP'v, smul_zero, add_zero, zero_add]
    · rw [Matrix.trace_add, hQ_tr, hP'tr, hfin_W', hW]
      push_cast
      ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma orthProj_apply_mem {n : Type*} [Fintype n] {P : Matrix n n K}
    {V : Submodule K (n → K)} (hP : IsOrthProj P V) {v : n → K} (hv : v ∈ V) :
    P *ᵥ v = v := by
  rw [← hP.2.2.1] at hv
  rcases hv with ⟨x, rfl⟩
  change P *ᵥ (P *ᵥ x) = P *ᵥ x
  rw [Matrix.mulVec_mulVec, hP.2.1]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma orthProj_mul_eq_of_map_le {P Q : Type*} [Fintype P] [Fintype Q]
    {PV : Matrix Q Q K} {PW : Matrix P P K}
    {V : Submodule K (Q → K)} {W : Submodule K (P → K)}
    (hPV : IsOrthProj PV V) (hPW : IsOrthProj PW W) (A : Matrix P Q K)
    (hmap : V.map A.mulVecLin ≤ W) :
    PW * A * PV = A * PV := by
  classical
  ext p q
  have h1 : (PW * A * PV) *ᵥ Pi.single q (1 : K) = (A * PV) *ᵥ Pi.single q 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hPVx : PV *ᵥ Pi.single q (1 : K) ∈ V := by
      rw [← hPV.2.2.1]
      exact ⟨Pi.single q 1, rfl⟩
    have hAx : A *ᵥ (PV *ᵥ Pi.single q 1) ∈ W := hmap ⟨_, hPVx, rfl⟩
    rw [orthProj_apply_mem hPW hAx, Matrix.mulVec_mulVec]
  have h2 := congrFun h1 p
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2

private lemma trace_symm_mul_diagonal_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n K) (hPT : Pᵀ = P) (c : n → K) (hc : ∀ j, 0 ≤ c j) :
    0 ≤ (P * Matrix.diagonal c * P).trace := by
  have heq : (P * Matrix.diagonal c * P).trace =
      ∑ i : n, ∑ j : n, c j * (P i j * P i j) := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal]
    have hji : P j i = P i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hPT i) j
    rw [hji]
    ring
  rw [heq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hc j) (mul_self_nonneg _)

private lemma trace_proj_mul_diag_le_trace {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n K) (hPT : Pᵀ = P) (hPidem : P * P = P) (d : n → K) (hd1 : ∀ j, d j ≤ 1) :
    (P * Matrix.diagonal d * P).trace ≤ P.trace := by
  have hsub : P.trace - (P * Matrix.diagonal d * P).trace =
      (P * Matrix.diagonal (fun j => 1 - d j) * P).trace := by
    have h1sub : (1 : Matrix n n K) - Matrix.diagonal d = Matrix.diagonal (fun j => 1 - d j) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    calc P.trace - (P * Matrix.diagonal d * P).trace
        = (P * P).trace - (P * Matrix.diagonal d * P).trace := by rw [hPidem]
      _ = (P * 1 * P - P * Matrix.diagonal d * P).trace := by rw [Matrix.mul_one, Matrix.trace_sub]
      _ = (P * (1 - Matrix.diagonal d) * P).trace := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = (P * Matrix.diagonal (fun j => 1 - d j) * P).trace := by rw [h1sub]
  have hnn : 0 ≤ P.trace - (P * Matrix.diagonal d * P).trace := by
    rw [hsub]
    exact trace_symm_mul_diagonal_nonneg P hPT (fun j => 1 - d j) fun j => sub_nonneg.mpr (hd1 j)
  linarith

private lemma gurvits_weighted_diagonal_ncRank_bound
    {U ι : Type*} [Fintype U] [DecidableEq U] [Fintype ι]
    (L : Submodule K ((U → K) →ₗ[K] (U → K)))
    (A : ι → Matrix U U K) (hAL : ∀ t, (A t).mulVecLin ∈ L)
    (wt : ι → K) (hwt : ∀ t, 0 ≤ wt t)
    (d : U → K) (hd1 : ∀ i, d i ≤ 1)
    (hL_eq : ∑ t : ι, wt t • (A t * (A t)ᵀ) = Matrix.diagonal d)
    (hR_eq : ∑ t : ι, wt t • ((A t)ᵀ * A t) = Matrix.diagonal d) :
    (∑ i : U, d i) ≤ (ncRank L : K) := by
  obtain ⟨V, hV⟩ := exists_optimalShrunk L
  let W : Submodule K (U → K) := spaceImg L V
  obtain ⟨PV, hPV⟩ := exists_orthProj_orderedField (K := K) V
  obtain ⟨PW, hPW⟩ := exists_orthProj_orderedField (K := K) W
  let D : Matrix U U K := Matrix.diagonal d
  let Q : Matrix U U K := 1 - PV
  have hQT : Qᵀ = Q := by simp [Q, Matrix.transpose_sub, hPV.1]
  have hQidem : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPV.2.1,
      sub_self, sub_zero]
  have hD_tr : D.trace = ∑ i : U, d i := by simp [D, Matrix.trace_diagonal]
  have hD_split : D.trace = (PV * D * PV).trace + (Q * D * Q).trace := by
    have h1 : (PV * D * PV).trace = (D * PV).trace := by
      calc (PV * D * PV).trace = (PV * (D * PV)).trace := by rw [Matrix.mul_assoc]
        _ = ((D * PV) * PV).trace := Matrix.trace_mul_comm _ _
        _ = (D * (PV * PV)).trace := by rw [Matrix.mul_assoc]
        _ = (D * PV).trace := by rw [hPV.2.1]
    have h2 : (Q * D * Q).trace = (D * Q).trace := by
      calc (Q * D * Q).trace = (Q * (D * Q)).trace := by rw [Matrix.mul_assoc]
        _ = ((D * Q) * Q).trace := Matrix.trace_mul_comm _ _
        _ = (D * (Q * Q)).trace := by rw [Matrix.mul_assoc]
        _ = (D * Q).trace := by rw [hQidem]
    rw [h1, h2, ← Matrix.trace_add, ← Matrix.mul_add]
    have hsum1 : PV + Q = 1 := by simp [Q]
    rw [hsum1, Matrix.mul_one]
  have hQ_le : (Q * D * Q).trace ≤ Q.trace :=
    trace_proj_mul_diag_le_trace Q hQT hQidem d hd1
  have hPW_le : (PW * D * PW).trace ≤ PW.trace :=
    trace_proj_mul_diag_le_trace PW hPW.1 hPW.2.1 d hd1
  have hPV_le_PW : (PV * D * PV).trace ≤ (PW * D * PW).trace := by
    have hPW_exp : (PW * D * PW).trace = ∑ t : ι, wt t * (PW * A t * (A t)ᵀ * PW).trace := by
      calc (PW * D * PW).trace
          = (PW * (∑ t : ι, wt t • (A t * (A t)ᵀ)) * PW).trace := by dsimp only [D]; rw [← hL_eq]
        _ = (∑ t : ι, wt t • (PW * A t * (A t)ᵀ * PW)).trace := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc]
        _ = ∑ t : ι, wt t * (PW * A t * (A t)ᵀ * PW).trace := by
            rw [Matrix.trace_sum]
            exact Finset.sum_congr rfl fun t _ => by rw [Matrix.trace_smul, smul_eq_mul]
    have hPV_exp : (PV * D * PV).trace = ∑ t : ι, wt t * (PW * A t * PV * (A t)ᵀ * PW).trace := by
      calc (PV * D * PV).trace
          = (PV * (∑ t : ι, wt t • ((A t)ᵀ * A t)) * PV).trace := by dsimp only [D]; rw [← hR_eq]
        _ = (∑ t : ι, wt t • (PV * (A t)ᵀ * A t * PV)).trace := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc]
        _ = ∑ t : ι, wt t * (PV * (A t)ᵀ * A t * PV).trace := by
            rw [Matrix.trace_sum]
            exact Finset.sum_congr rfl fun t _ => by rw [Matrix.trace_smul, smul_eq_mul]
        _ = ∑ t : ι, wt t * (PW * A t * PV * (A t)ᵀ * PW).trace := by
            refine Finset.sum_congr rfl fun t _ => ?_
            congr 1
            have hmap : V.map (A t).mulVecLin ≤ W :=
              le_iSup₂_of_le (A t).mulVecLin (hAL t) le_rfl
            have hPA : PW * A t * PV = A t * PV := orthProj_mul_eq_of_map_le hPV hPW (A t) hmap
            have hAP : PV * (A t)ᵀ * PW = PV * (A t)ᵀ := by
              have h := congrArg Matrix.transpose hPA
              simpa [Matrix.transpose_mul, hPV.1, hPW.1, Matrix.mul_assoc] using h
            calc (PV * (A t)ᵀ * A t * PV).trace
                = (PV * (A t)ᵀ * (A t * PV)).trace := by simp only [Matrix.mul_assoc]
              _ = (PV * (A t)ᵀ * (PW * A t * PV)).trace := by rw [hPA]
              _ = ((PV * (A t)ᵀ * PW) * (PW * A t * PV)).trace := by rw [hAP]
              _ = ((PW * A t * PV) * (PV * (A t)ᵀ * PW)).trace := Matrix.trace_mul_comm _ _
              _ = (PW * A t * (PV * PV) * (A t)ᵀ * PW).trace := by simp only [Matrix.mul_assoc]
              _ = (PW * A t * PV * (A t)ᵀ * PW).trace := by rw [hPV.2.1]
    rw [hPW_exp, hPV_exp]
    refine Finset.sum_le_sum fun t _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hwt t)
    have hdiff : (PW * A t * (A t)ᵀ * PW).trace - (PW * A t * PV * (A t)ᵀ * PW).trace =
        frobSq (PW * A t * Q) := by
      rw [← trace_mul_transpose_eq_frobSq, ← Matrix.trace_sub]
      congr 1
      have hBT : (PW * A t * Q)ᵀ = Q * (A t)ᵀ * PW := by
        simp [Matrix.transpose_mul, hQT, hPW.1, Matrix.mul_assoc]
      rw [hBT]
      calc PW * A t * (A t)ᵀ * PW - PW * A t * PV * (A t)ᵀ * PW
          = PW * A t * Q * (A t)ᵀ * PW := by
            simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        _ = PW * A t * (Q * Q) * (A t)ᵀ * PW := by rw [hQidem]
        _ = PW * A t * Q * (Q * (A t)ᵀ * PW) := by simp only [Matrix.mul_assoc]
    have hnn := frobSq_nonneg (PW * A t * Q)
    linarith
  have hQ_tr : Q.trace = (Fintype.card U : K) - (Module.finrank K V : K) := by
    rw [Matrix.trace_sub, Matrix.trace_one, hPV.2.2.2]
  have hPW_tr : PW.trace = (Module.finrank K W : K) := hPW.2.2.2
  have hV_le : Module.finrank K V ≤ Fintype.card U := by
    simpa [Module.finrank_pi] using Submodule.finrank_le V
  have hnc_cast : (ncRank L : K) =
      (Fintype.card U : K) - (Module.finrank K V : K) + (Module.finrank K W : K) := by
    rw [← hV, shrunkScore]
    have hdimU : Module.finrank K (U → K) = Fintype.card U := Module.finrank_pi K
    rw [hdimU, Nat.cast_add, Nat.cast_sub hV_le]
  linarith

end OrderedGurvits

/-- Cyclic successor inside the sorted list of a finite set `s` (fixed point outside `s`). -/
def cycNext {U : Type*} [LinearOrder U] [DecidableEq U] (s : Finset U) (x : U) : U :=
  let l := s.sort (· ≤ ·)
  if h : x ∈ l then
    l[(l.idxOf x + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_mem h))
  else x

private lemma cycNext_mem {U : Type*} [LinearOrder U] [DecidableEq U] {s : Finset U} {x : U}
    (hx : x ∈ s) : cycNext s x ∈ s := by
  dsimp only [cycNext]
  have hmem : x ∈ s.sort (· ≤ ·) := (Finset.mem_sort (r := (· ≤ ·))).mpr hx
  simp only [hmem, ↓reduceDIte]
  exact (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _)

private lemma cycNext_injOn {U : Type*} [LinearOrder U] [DecidableEq U] (s : Finset U) :
    Set.InjOn (cycNext s) s := by
  intro x hx y hy heq
  dsimp only [cycNext] at heq
  let l := s.sort (· ≤ ·)
  have hnd : l.Nodup := s.sort_nodup (· ≤ ·)
  have hxL : x ∈ l := (Finset.mem_sort (r := (· ≤ ·))).mpr hx
  have hyL : y ∈ l := (Finset.mem_sort (r := (· ≤ ·))).mpr hy
  simp only [l, hxL, hyL, ↓reduceDIte] at heq
  have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
  have hx_lt : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hxL
  have hy_lt : l.idxOf y < l.length := List.idxOf_lt_length_of_mem hyL
  have hmod : l.idxOf x = l.idxOf y := by
    have h1 : (l.idxOf x + 1) % l.length = (l.idxOf y + 1) % l.length := hidx
    by_cases hx_top : l.idxOf x + 1 = l.length <;> by_cases hy_top : l.idxOf y + 1 = l.length
    · omega
    · have hlt : l.idxOf y + 1 < l.length := by omega
      rw [hx_top, Nat.mod_self, Nat.mod_eq_of_lt hlt] at h1
      omega
    · have hlt : l.idxOf x + 1 < l.length := by omega
      rw [hy_top, Nat.mod_self, Nat.mod_eq_of_lt hlt] at h1
      omega
    · have hlx : l.idxOf x + 1 < l.length := by omega
      have hly : l.idxOf y + 1 < l.length := by omega
      rw [Nat.mod_eq_of_lt hlx, Nat.mod_eq_of_lt hly] at h1
      omega
  have hget : l[l.idxOf x]'hx_lt = l[l.idxOf y]'hy_lt := by
    congr 1
  simpa [List.getElem_idxOf] using hget

private lemma cycNext_surjOn {U : Type*} [LinearOrder U] [DecidableEq U] (s : Finset U) :
    ∀ y ∈ s, ∃ x ∈ s, cycNext s x = y := by
  intro y hy
  let l := s.sort (· ≤ ·)
  have hnd : l.Nodup := s.sort_nodup (· ≤ ·)
  have hyL : y ∈ l := (Finset.mem_sort (r := (· ≤ ·))).mpr hy
  have hpos : 0 < l.length := List.length_pos_of_mem hyL
  let idx := (l.idxOf y + l.length - 1) % l.length
  have hidx_lt : idx < l.length := Nat.mod_lt _ hpos
  let x := l[idx]'hidx_lt
  have hxL : x ∈ l := List.getElem_mem hidx_lt
  have hx : x ∈ s := (Finset.mem_sort (r := (· ≤ ·))).mp hxL
  refine ⟨x, hx, ?_⟩
  dsimp only [cycNext]
  change (if h : x ∈ l then
    l[(l.idxOf x + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_mem h))
    else x) = y
  simp only [hxL, ↓reduceDIte]
  have hx_idx : l.idxOf x = idx := List.Nodup.idxOf_getElem hnd idx hidx_lt
  have hmod : (idx + 1) % l.length = l.idxOf y := by
    have hy_lt : l.idxOf y < l.length := List.idxOf_lt_length_of_mem hyL
    rw [show idx = (l.idxOf y + l.length - 1) % l.length from rfl, Nat.mod_add_mod]
    have heq : l.idxOf y + l.length - 1 + 1 = l.idxOf y + l.length := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hy_lt]
  have heq_get : l[(l.idxOf x + 1) % l.length]'(Nat.mod_lt _ hpos) =
      l[l.idxOf y]'(List.idxOf_lt_length_of_mem hyL) := by
    congr 1; rw [hx_idx, hmod]
  simpa [List.getElem_idxOf] using heq_get

/-- Vertex-sliced cyclic-permutation matrix `A_k(w)` for arbitrary non-uniform linear hypergraphs
(`|e| ≥ 2`). -/
def linCyclicSlice {U : Type*} [LinearOrder U] [DecidableEq U]
    (ℰ : Finset (Finset U)) (w : Finset U → K) (k : U) : Matrix U U K :=
  Matrix.of fun i j =>
    ∑ e ∈ ℰ.filter (fun e => k ∈ e ∧ i ∈ e.erase k ∧ cycNext (e.erase k) i = j), w e

/-- Vertex-sliced cyclic-permutation operator space `ℒ_lin(ℋ, w; S)`. -/
def linCyclicSpace {U : Type*} [LinearOrder U] [Fintype U]
    (ℰ : Finset (Finset U)) (w : Finset U → K) (S : Finset U) :
    Submodule K ((U → K) →ₗ[K] (U → K)) :=
  Submodule.span K { f | ∃ k ∈ S, f = (linCyclicSlice ℰ w k).mulVecLin }

private lemma linCyclicSlice_gram_diagonal {U : Type*} [LinearOrder U] [Fintype U]
    (ℰ : Finset (Finset U))
    (hlin : ∀ e₁ ∈ ℰ, ∀ e₂ ∈ ℰ, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1)
    (w : Finset U → K) (k i i' : U) :
    (linCyclicSlice ℰ w k * (linCyclicSlice ℰ w k)ᵀ) i i' =
      (if i = i' ∧ i ≠ k then ∑ e ∈ ℰ.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 else 0) ∧
    ((linCyclicSlice ℰ w k)ᵀ * linCyclicSlice ℰ w k) i i' =
      (if i = i' ∧ i ≠ k then ∑ e ∈ ℰ.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 else 0) := by
  have huniq_ik : ∀ x : U, x ≠ k → ∀ e₁ ∈ ℰ, ∀ e₂ ∈ ℰ,
      k ∈ e₁ → x ∈ e₁ → k ∈ e₂ → x ∈ e₂ → e₁ = e₂ := by
    intro x hxk e₁ he1 e₂ he2 hk1 hx1 hk2 hx2
    by_contra hne
    have hsub : ({x, k} : Finset U) ⊆ e₁ ∩ e₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
    have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hxk).symm.le.trans (Finset.card_le_card hsub)
    have h1 := hlin e₁ he1 e₂ he2 hne
    omega
  have hentry_eq : ∀ u v : U,
      linCyclicSlice ℰ w k u v =
        if u ≠ k ∧ v ≠ k then
          ∑ e ∈ ℰ.filter (fun e => k ∈ e ∧ u ∈ e.erase k ∧ cycNext (e.erase k) u = v), w e
        else 0 := by
    intro u v
    by_cases hcond : u ≠ k ∧ v ≠ k
    · simp [linCyclicSlice, hcond]
    · simp only [hcond, ↓reduceIte, linCyclicSlice, Matrix.of_apply]
      refine Finset.sum_eq_zero fun e he => ?_
      rcases Finset.mem_filter.mp he with ⟨_, _, hue, huv⟩
      exfalso
      apply hcond
      refine ⟨(Finset.mem_erase.mp hue).1, ?_⟩
      have hv_in := huv ▸ cycNext_mem hue
      exact (Finset.mem_erase.mp hv_in).1
  have hterm_single : ∀ u v : U, ∀ e ∈ ℰ, k ∈ e → u ∈ e.erase k → cycNext (e.erase k) u = v →
      linCyclicSlice ℰ w k u v = w e := by
    intro u v e he hke hue huv
    simp only [linCyclicSlice, Matrix.of_apply]
    refine Finset.sum_eq_single e (fun e' he' hne => ?_) (fun hnot => ?_)
    · rcases Finset.mem_filter.mp he' with ⟨he'E, hke', hue', _⟩
      exact (hne (huniq_ik u (Finset.mem_erase.mp hue).1 e' he'E e he hke'
        (Finset.mem_erase.mp hue').2 hke (Finset.mem_erase.mp hue).2)).elim
    · exfalso; exact hnot (Finset.mem_filter.mpr ⟨he, hke, hue, huv⟩)
  constructor
  · simp only [Matrix.mul_apply, Matrix.transpose_apply]
    by_cases hcond : i = i' ∧ i ≠ k
    · rcases hcond with ⟨rfl, hik⟩
      simp only [true_and, hik, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases hex : ∃ e ∈ ℰ, i ∈ e ∧ k ∈ e
      · obtain ⟨e₀, he₀E, hi0, hk0⟩ := hex
        have he₀_er : i ∈ e₀.erase k := Finset.mem_erase.mpr ⟨hik, hi0⟩
        let j₀ := cycNext (e₀.erase k) i
        have hsum_L :
            (∑ j : U, linCyclicSlice ℰ w k i j * linCyclicSlice ℰ w k i j) = (w e₀) ^ 2 := by
          rw [Finset.sum_eq_single j₀ (fun j _ hj => ?_) (fun h => (h (Finset.mem_univ _)).elim)]
          · rw [hterm_single i j₀ e₀ he₀E hk0 he₀_er rfl]; ring
          · have hzero : linCyclicSlice ℰ w k i j = 0 := by
              simp only [linCyclicSlice, Matrix.of_apply]
              refine Finset.sum_eq_zero fun e he => ?_
              rcases Finset.mem_filter.mp he with ⟨heE, hke, hie, hij⟩
              have hee0 : e = e₀ :=
                huniq_ik i hik e heE e₀ he₀E hke (Finset.mem_erase.mp hie).2 hk0 hi0
              subst hee0
              exact (hj hij.symm).elim
            simp [hzero]
        have hsum_R : ∑ e ∈ ℰ.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 = (w e₀) ^ 2 := by
          refine Finset.sum_eq_single e₀ (fun e he hne => ?_) (fun h => ?_)
          · rcases Finset.mem_filter.mp he with ⟨heE, hie, hke⟩
            exact (hne (huniq_ik i hik e heE e₀ he₀E hke hie hk0 hi0)).elim
          · exfalso; exact h (Finset.mem_filter.mpr ⟨he₀E, hi0, hk0⟩)
        rw [hsum_L, hsum_R]
      · push Not at hex
        have hL0 : ∑ j : U, linCyclicSlice ℰ w k i j * linCyclicSlice ℰ w k i j = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have h0 : linCyclicSlice ℰ w k i j = 0 := by
            simp only [linCyclicSlice, Matrix.of_apply]
            refine Finset.sum_eq_zero fun e he => ?_
            rcases Finset.mem_filter.mp he with ⟨heE, hke, hie, _⟩
            exact (hex e heE (Finset.mem_erase.mp hie).2 hke).elim
          simp [h0]
        have hR0 : ∑ e ∈ ℰ.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          rcases Finset.mem_filter.mp he with ⟨heE, hie, hke⟩
          exact (hex e heE hie hke).elim
        rw [hL0, hR0]
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hik : i = k
      · have h0 : linCyclicSlice ℰ w k i j = 0 := by
          rw [hentry_eq]; simp [hik]
        rw [h0, zero_mul]
      · have hii' : i ≠ i' := fun h => hcond ⟨h, hik⟩
        by_cases hjk : j = k
        · have h0 : linCyclicSlice ℰ w k i j = 0 := by
            rw [hentry_eq]; simp [hjk]
          rw [h0, zero_mul]
        · by_cases hex1 : ∃ e₁ ∈ ℰ, k ∈ e₁ ∧ i ∈ e₁.erase k ∧ cycNext (e₁.erase k) i = j
          · by_cases hex2 : ∃ e₂ ∈ ℰ, k ∈ e₂ ∧ i' ∈ e₂.erase k ∧ cycNext (e₂.erase k) i' = j
            · obtain ⟨e₁, he1E, hk1, hi1, hj1⟩ := hex1
              obtain ⟨e₂, he2E, hk2, hi2, hj2⟩ := hex2
              have hj_in1 : j ∈ e₁ := (Finset.mem_erase.mp (hj1 ▸ cycNext_mem hi1)).2
              have hj_in2 : j ∈ e₂ := (Finset.mem_erase.mp (hj2 ▸ cycNext_mem hi2)).2
              have he12 : e₁ = e₂ := huniq_ik j hjk e₁ he1E e₂ he2E hk1 hj_in1 hk2 hj_in2
              subst he12
              exact (hii' (cycNext_injOn (e₁.erase k) hi1 hi2 (hj1.trans hj2.symm))).elim
            · have h0 : linCyclicSlice ℰ w k i' j = 0 := by
                simp only [linCyclicSlice, Matrix.of_apply]
                exact Finset.sum_eq_zero fun e he => (hex2 ⟨e, Finset.mem_filter.mp he⟩).elim
              rw [h0, mul_zero]
          · have h0 : linCyclicSlice ℰ w k i j = 0 := by
              simp only [linCyclicSlice, Matrix.of_apply]
              exact Finset.sum_eq_zero fun e he => (hex1 ⟨e, Finset.mem_filter.mp he⟩).elim
            rw [h0, zero_mul]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply]
    by_cases hcond : i = i' ∧ i ≠ k
    · rcases hcond with ⟨rfl, hik⟩
      simp only [true_and, hik, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases hex : ∃ e ∈ ℰ, i ∈ e ∧ k ∈ e
      · obtain ⟨e₀, he₀E, hi0, hk0⟩ := hex
        have he₀_er : i ∈ e₀.erase k := Finset.mem_erase.mpr ⟨hik, hi0⟩
        obtain ⟨j₀, hj₀_er, hj₀_eq⟩ := cycNext_surjOn (e₀.erase k) i he₀_er
        have hsum_L :
            (∑ j : U, linCyclicSlice ℰ w k j i * linCyclicSlice ℰ w k j i) = (w e₀) ^ 2 := by
          rw [Finset.sum_eq_single j₀ (fun j _ hj => ?_) (fun h => (h (Finset.mem_univ _)).elim)]
          · rw [hterm_single j₀ i e₀ he₀E hk0 hj₀_er hj₀_eq]; ring
          · have hzero : linCyclicSlice ℰ w k j i = 0 := by
              simp only [linCyclicSlice, Matrix.of_apply]
              refine Finset.sum_eq_zero fun e he => ?_
              rcases Finset.mem_filter.mp he with ⟨heE, hke, hje, hji⟩
              have hi_in : i ∈ e.erase k := hji ▸ cycNext_mem hje
              have hee0 : e = e₀ :=
                huniq_ik i hik e heE e₀ he₀E hke (Finset.mem_erase.mp hi_in).2 hk0 hi0
              subst hee0
              exact (hj (cycNext_injOn (e.erase k) hje hj₀_er (hji.trans hj₀_eq.symm))).elim
            simp [hzero]
        have hsum_R : ∑ e ∈ ℰ.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 = (w e₀) ^ 2 := by
          refine Finset.sum_eq_single e₀ (fun e he hne => ?_) (fun h => ?_)
          · rcases Finset.mem_filter.mp he with ⟨heE, hie, hke⟩
            exact (hne (huniq_ik i hik e heE e₀ he₀E hke hie hk0 hi0)).elim
          · exfalso; exact h (Finset.mem_filter.mpr ⟨he₀E, hi0, hk0⟩)
        rw [hsum_L, hsum_R]
      · push Not at hex
        have hL0 : ∑ j : U, linCyclicSlice ℰ w k j i * linCyclicSlice ℰ w k j i = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have h0 : linCyclicSlice ℰ w k j i = 0 := by
            simp only [linCyclicSlice, Matrix.of_apply]
            refine Finset.sum_eq_zero fun e he => ?_
            rcases Finset.mem_filter.mp he with ⟨heE, hke, hje, hji⟩
            have hi_in : i ∈ e.erase k := hji ▸ cycNext_mem hje
            exact (hex e heE (Finset.mem_erase.mp hi_in).2 hke).elim
          simp [h0]
        have hR0 : ∑ e ∈ ℰ.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          rcases Finset.mem_filter.mp he with ⟨heE, hie, hke⟩
          exact (hex e heE hie hke).elim
        rw [hL0, hR0]
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hik : i = k
      · have h0 : linCyclicSlice ℰ w k j i = 0 := by
          rw [hentry_eq]; simp [hik]
        rw [h0, zero_mul]
      · have hii' : i ≠ i' := fun h => hcond ⟨h, hik⟩
        by_cases hjk : j = k
        · have h0 : linCyclicSlice ℰ w k j i = 0 := by
            rw [hentry_eq]; simp [hjk]
          rw [h0, zero_mul]
        · by_cases hex1 : ∃ e₁ ∈ ℰ, k ∈ e₁ ∧ j ∈ e₁.erase k ∧ cycNext (e₁.erase k) j = i
          · by_cases hex2 : ∃ e₂ ∈ ℰ, k ∈ e₂ ∧ j ∈ e₂.erase k ∧ cycNext (e₂.erase k) j = i'
            · obtain ⟨e₁, he1E, hk1, hj1, hi1⟩ := hex1
              obtain ⟨e₂, he2E, hk2, hj2, hi2⟩ := hex2
              have he12 : e₁ = e₂ :=
                huniq_ik j hjk e₁ he1E e₂ he2E hk1 (Finset.mem_erase.mp hj1).2 hk2
                  (Finset.mem_erase.mp hj2).2
              subst he12
              exact (hii' (hi1.symm.trans hi2)).elim
            · have h0 : linCyclicSlice ℰ w k j i' = 0 := by
                simp only [linCyclicSlice, Matrix.of_apply]
                exact Finset.sum_eq_zero fun e he => (hex2 ⟨e, Finset.mem_filter.mp he⟩).elim
              rw [h0, mul_zero]
          · have h0 : linCyclicSlice ℰ w k j i = 0 := by
              simp only [linCyclicSlice, Matrix.of_apply]
              exact Finset.sum_eq_zero fun e he => (hex1 ⟨e, Finset.mem_filter.mp he⟩).elim
            rw [h0, zero_mul]

/-- **Theorem 4.1A (`universal_all_r_nonuniform_linear_hypergraph_ncRank`):**
Universal all-`r ≥ 2` and arbitrary non-uniform linear-hypergraph Gurvits `ncRank` engine over
ANY linearly ordered field `K` (zero `Real.sqrt`!):
1. Every cyclic-permutation slice `A_k(w)` has strictly diagonal Gram matrices
   `A_k A_kᵀ = A_kᵀ A_k = diag(∑_{e ⊇ {i, k}, i ≠ k} (w e)^2)`.
2. Non-uniform trace bound: whenever `∑_{e ∋ i} (|e| - 1) (w e)^2 ≤ Δ_eff` (`0 < Δ_eff`),
   `∑_{e ∈ ℰ} |e ∩ S| (|e| - 1) (w e)^2 ≤ Δ_eff * ncRank_K(ℒ_lin(ℋ, w; S))`.
3. Normalized / uniform bound: whenever EITHER `∀ i, ∑_{e ∋ i} (|e| - 1) (w e)^2 ≤ 1`, OR
   `ℋ` is `r`-uniform (`2 ≤ r`) with `∀ i, ∑_{e ∋ i} (w e)^2 ≤ 1`, we have
   `∑_{e ∈ ℰ} |e ∩ S| (w e)^2 ≤ ncRank_K(ℒ_lin(ℋ, w; S))`! -/
theorem universal_all_r_nonuniform_linear_hypergraph_ncRank
    {U : Type*} [LinearOrder U] [Fintype U]
    [LinearOrder K] [IsStrictOrderedRing K]
    (ℰ : Finset (Finset U))
    (hsize : ∀ e ∈ ℰ, 2 ≤ e.card)
    (hlin : ∀ e₁ ∈ ℰ, ∀ e₂ ∈ ℰ, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1)
    (w : Finset U → K) (S : Finset U) :
    (∀ k i i' : U,
      (linCyclicSlice ℰ w k * (linCyclicSlice ℰ w k)ᵀ) i i' =
        (if i = i' ∧ i ≠ k then ∑ e ∈ ℰ.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 else 0) ∧
      ((linCyclicSlice ℰ w k)ᵀ * linCyclicSlice ℰ w k) i i' =
        (if i = i' ∧ i ≠ k then ∑ e ∈ ℰ.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 else 0)) ∧
    (∀ Δ_eff : K, 0 < Δ_eff →
      (∀ i : U, ∑ e ∈ ℰ.filter (fun e => i ∈ e), ((e.card - 1 : ℕ) : K) * (w e) ^ 2 ≤ Δ_eff) →
      (∑ e ∈ ℰ, (((e ∩ S).card * (e.card - 1) : ℕ) : K) * (w e) ^ 2) ≤
        Δ_eff * (ncRank (linCyclicSpace ℰ w S) : K)) ∧
    (((∀ i : U, ∑ e ∈ ℰ.filter (fun e => i ∈ e), ((e.card - 1 : ℕ) : K) * (w e) ^ 2 ≤ 1) ∨
      (∃ r : ℕ, 2 ≤ r ∧ (∀ e ∈ ℰ, e.card = r) ∧
        ∀ i : U, ∑ e ∈ ℰ.filter (fun e => i ∈ e), (w e) ^ 2 ≤ 1)) →
      (∑ e ∈ ℰ, ((e ∩ S).card : K) * (w e) ^ 2) ≤ (ncRank (linCyclicSpace ℰ w S) : K)) := by
  have hgram : ∀ k i i' : U,
      (linCyclicSlice ℰ w k * (linCyclicSlice ℰ w k)ᵀ) i i' =
        (if i = i' ∧ i ≠ k then ∑ e ∈ ℰ.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 else 0) ∧
      ((linCyclicSlice ℰ w k)ᵀ * linCyclicSlice ℰ w k) i i' =
        (if i = i' ∧ i ≠ k then ∑ e ∈ ℰ.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 else 0) :=
    fun k i i' => linCyclicSlice_gram_diagonal ℰ hlin w k i i'
  have hmain : ∀ Δ_eff : K, 0 < Δ_eff →
      (∀ i : U, ∑ e ∈ ℰ.filter (fun e => i ∈ e), ((e.card - 1 : ℕ) : K) * (w e) ^ 2 ≤ Δ_eff) →
      (∑ e ∈ ℰ, (((e ∩ S).card * (e.card - 1) : ℕ) : K) * (w e) ^ 2) ≤
        Δ_eff * (ncRank (linCyclicSpace ℰ w S) : K) := by
    intro Δ_eff hΔ hdeg
    let ι := ↥S
    let A : ι → Matrix U U K := fun k => linCyclicSlice ℰ w k.1
    let wt : ι → K := fun _ => Δ_eff⁻¹
    have hΔ_ne : Δ_eff ≠ 0 := ne_of_gt hΔ
    have hwt_nn : ∀ t : ι, 0 ≤ wt t := fun _ => inv_nonneg.mpr (le_of_lt hΔ)
    let d : U → K := fun i =>
      Δ_eff⁻¹ * ∑ e ∈ ℰ.filter (fun e => i ∈ e), (((e ∩ S).erase i).card : K) * (w e) ^ 2
    have hAL : ∀ t : ι, (A t).mulVecLin ∈ linCyclicSpace ℰ w S := fun t =>
      Submodule.subset_span ⟨t.1, t.2, rfl⟩
    have hsum_diag_eq : ∀ i : U,
        (∑ t : ι, wt t * (if i ≠ t.1 then
            ∑ e ∈ ℰ.filter (fun e => i ∈ e ∧ t.1 ∈ e), (w e) ^ 2 else 0)) = d i := by
      intro i
      dsimp only [wt, d]
      rw [← Finset.mul_sum]
      congr 1
      have hsub : (∑ t : ↥S, if i ≠ t.1 then
            ∑ e ∈ ℰ.filter (fun e => i ∈ e ∧ t.1 ∈ e), (w e) ^ 2 else 0) =
          ∑ k ∈ S, if i ≠ k then
            ∑ e ∈ ℰ.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 else 0 :=
        Finset.sum_coe_sort S (fun k => if i ≠ k then
          ∑ e ∈ ℰ.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 else 0)
      rw [hsub]
      have hswap : (∑ k ∈ S, if i ≠ k then
            ∑ e ∈ ℰ.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 else 0) =
          ∑ k ∈ S, ∑ e ∈ ℰ.filter (fun e => i ∈ e),
            if k ∈ e ∧ k ≠ i then (w e) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hik : i = k
        · subst hik; simp
        · have hki : k ≠ i := Ne.symm hik
          simp only [hik, ne_eq, not_false_eq_true, ↓reduceIte, hki, and_true]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext e; simp [and_assoc]
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfeq : S.filter (fun k => k ∈ e ∧ k ≠ i) = (e ∩ S).erase i := by
        ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]; tauto
      rw [hfeq]
    have hL_eq : ∑ t : ι, wt t • (A t * (A t)ᵀ) = Matrix.diagonal d := by
      ext i i'
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, A,
        (hgram _ i i').1, Matrix.diagonal_apply]
      by_cases hii' : i = i'
      · subst hii'; simpa using hsum_diag_eq i
      · simp [hii']
    have hR_eq : ∑ t : ι, wt t • ((A t)ᵀ * A t) = Matrix.diagonal d := by
      ext i i'
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, A,
        (hgram _ i i').2, Matrix.diagonal_apply]
      by_cases hii' : i = i'
      · subst hii'; simpa using hsum_diag_eq i
      · simp [hii']
    have hd1 : ∀ i : U, d i ≤ 1 := by
      intro i
      dsimp only [d]
      have hsum_le : (∑ e ∈ ℰ.filter (fun e => i ∈ e),
          (((e ∩ S).erase i).card : K) * (w e) ^ 2) ≤ Δ_eff := by
        calc ∑ e ∈ ℰ.filter (fun e => i ∈ e), (((e ∩ S).erase i).card : K) * (w e) ^ 2
            ≤ ∑ e ∈ ℰ.filter (fun e => i ∈ e), ((e.card - 1 : ℕ) : K) * (w e) ^ 2 := by
              refine Finset.sum_le_sum fun e he => ?_
              have hi_e : i ∈ e := (Finset.mem_filter.mp he).2
              have hcard_le : ((e ∩ S).erase i).card ≤ e.card - 1 := by
                have h1 : ((e ∩ S).erase i).card ≤ (e.erase i).card :=
                  Finset.card_le_card (Finset.erase_subset_erase i Finset.inter_subset_left)
                rwa [Finset.card_erase_of_mem hi_e] at h1
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (sq_nonneg (w e))
          _ ≤ Δ_eff := hdeg i
      calc Δ_eff⁻¹ * ∑ e ∈ ℰ.filter (fun e => i ∈ e),
            (((e ∩ S).erase i).card : K) * (w e) ^ 2
          ≤ Δ_eff⁻¹ * Δ_eff := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hΔ))
        _ = 1 := inv_mul_cancel₀ hΔ_ne
    have hgurv := gurvits_weighted_diagonal_ncRank_bound
      (linCyclicSpace ℰ w S) A hAL wt hwt_nn d hd1 hL_eq hR_eq
    have htrace : (∑ i : U, d i) =
        Δ_eff⁻¹ * ∑ e ∈ ℰ, (((e ∩ S).card * (e.card - 1) : ℕ) : K) * (w e) ^ 2 := by
      simp only [d, ← Finset.mul_sum]
      congr 1
      have h1 : (∑ i : U, ∑ e ∈ ℰ.filter (fun e => i ∈ e),
          (((e ∩ S).erase i).card : K) * (w e) ^ 2) =
          ∑ i : U, ∑ e ∈ ℰ, if i ∈ e then (((e ∩ S).erase i).card : K) * (w e) ^ 2 else 0 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he => ?_
      have hfilt : (∑ i : U,
          if i ∈ e then (((e ∩ S).erase i).card : K) * (w e) ^ 2 else 0) =
          (∑ i ∈ e, (((e ∩ S).erase i).card : K)) * (w e) ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i; simp
      rw [hfilt]
      have hcnt : ∑ i ∈ e, ((e ∩ S).erase i).card = (e ∩ S).card * (e.card - 1) := by
        have hstep : ∀ i ∈ e, ((e ∩ S).erase i).card = ∑ k ∈ e ∩ S, if k ≠ i then 1 else 0 := by
          intro i _
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext k; simp [Finset.mem_erase, and_comm]
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        have hinner : ∀ k ∈ e ∩ S, (∑ i ∈ e, if k ≠ i then 1 else 0) = e.card - 1 := by
          intro k hk
          have hke : k ∈ e := (Finset.mem_inter.mp hk).1
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have hfeq : e.filter (fun i => k ≠ i) = e.erase k := by
            ext i; simp [Finset.mem_erase, ne_comm, and_comm]
          rw [hfeq, Finset.card_erase_of_mem hke]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
      have hcntK : (∑ i ∈ e, (((e ∩ S).erase i).card : K)) =
          (((e ∩ S).card * (e.card - 1) : ℕ) : K) := by
        exact_mod_cast hcnt
      rw [hcntK]
    rw [htrace] at hgurv
    have hmul := mul_le_mul_of_nonneg_left hgurv (le_of_lt hΔ)
    rwa [← mul_assoc, mul_inv_cancel₀ hΔ_ne, one_mul] at hmul
  refine ⟨hgram, hmain, ?_⟩
  rintro (hnorm | ⟨r, hr2, hrunif, hpack⟩)
  · have hb := hmain 1 zero_lt_one hnorm
    rw [one_mul] at hb
    refine le_trans ?_ hb
    refine Finset.sum_le_sum fun e he => ?_
    have he1 : 1 ≤ e.card - 1 := by have := hsize e he; omega
    have hle : ((e ∩ S).card : K) ≤ (((e ∩ S).card * (e.card - 1) : ℕ) : K) := by
      exact_mod_cast Nat.le_mul_of_pos_right _ he1
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg (w e))
  · have hr1_pos : (0 : K) < ((r - 1 : ℕ) : K) := by exact_mod_cast (by omega : 0 < r - 1)
    have hdeg : ∀ i : U,
        ∑ e ∈ ℰ.filter (fun e => i ∈ e), ((e.card - 1 : ℕ) : K) * (w e) ^ 2 ≤
          ((r - 1 : ℕ) : K) := by
      intro i
      calc ∑ e ∈ ℰ.filter (fun e => i ∈ e), ((e.card - 1 : ℕ) : K) * (w e) ^ 2
          = ∑ e ∈ ℰ.filter (fun e => i ∈ e), ((r - 1 : ℕ) : K) * (w e) ^ 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [hrunif e (Finset.mem_filter.mp he).1]
        _ = ((r - 1 : ℕ) : K) * ∑ e ∈ ℰ.filter (fun e => i ∈ e), (w e) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ ((r - 1 : ℕ) : K) * 1 := mul_le_mul_of_nonneg_left (hpack i) (le_of_lt hr1_pos)
        _ = ((r - 1 : ℕ) : K) := mul_one _
    have hb := hmain ((r - 1 : ℕ) : K) hr1_pos hdeg
    have hrew : (∑ e ∈ ℰ, (((e ∩ S).card * (e.card - 1) : ℕ) : K) * (w e) ^ 2) =
        ((r - 1 : ℕ) : K) * ∑ e ∈ ℰ, ((e ∩ S).card : K) * (w e) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [hrunif e he, Nat.cast_mul]
      ring
    rw [hrew] at hb
    exact le_of_mul_le_mul_left hb hr1_pos

/--
info: 'DATG.Core.V75CrossPollination.universal_all_r_nonuniform_linear_hypergraph_ncRank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms universal_all_r_nonuniform_linear_hypergraph_ncRank

/-- Alternating `(r - 2)`-tuple contraction slice `A_T(w)` for `r`-uniform linear hypergraphs
(`r ≥ 3`). -/
def altRMinus2Slice {U : Type*} [LinearOrder U] [DecidableEq U]
    (ℰ : Finset (Finset U)) (w : Finset U → K) (T : Finset U) : Matrix U U K :=
  Matrix.of fun i j =>
    ∑ e ∈ ℰ.filter (fun e => T ⊆ e ∧ i ∈ e \ T ∧ j ∈ e \ T ∧ i ≠ j),
      w e * (if i < j then 1 else -1)

/-- Alternating `(r - 2)`-tuple contraction space `ℒ_∧^{(r)}(ℋ, w; S)`. -/
def altRMinus2Space {U : Type*} [LinearOrder U] [Fintype U]
    (ℰ : Finset (Finset U)) (r : ℕ) (w : Finset U → K) (S : Finset U) :
    Submodule K ((U → K) →ₗ[K] (U → K)) :=
  Submodule.span K { f | ∃ T ∈ S.powersetCard (r - 2), f = (altRMinus2Slice ℰ w T).mulVecLin }

private lemma altRMinus2Slice_transpose {U : Type*} [LinearOrder U] [DecidableEq U]
    (ℰ : Finset (Finset U)) (w : Finset U → K) (T : Finset U) :
    (altRMinus2Slice ℰ w T)ᵀ = -altRMinus2Slice ℰ w T := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, altRMinus2Slice, Matrix.of_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr (by ext e; simp only [Finset.mem_filter]; tauto) fun e he => ?_
  by_cases hij_eq : i = j
  · exact ((Finset.mem_filter.mp he).2.2.2.2 hij_eq).elim
  · by_cases hji : j < i
    · have hij : ¬ i < j := not_lt.mpr (le_of_lt hji)
      simp [hji, hij]
    · have hij : i < j := lt_of_le_of_ne (not_lt.mp hji) hij_eq
      simp [hji, hij]

private lemma altRMinus2Slice_gram_diagonal {U : Type*} [LinearOrder U] [Fintype U]
    (ℰ : Finset (Finset U)) (r : ℕ) (hr : 3 ≤ r) (hrunif : ∀ e ∈ ℰ, e.card = r)
    (hlin : ∀ e₁ ∈ ℰ, ∀ e₂ ∈ ℰ, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1)
    (w : Finset U → K) {T : Finset U} (hT : T.card = r - 2) (i i' : U) :
    (altRMinus2Slice ℰ w T * (altRMinus2Slice ℰ w T)ᵀ) i i' =
      (if i = i' ∧ i ∉ T then ∑ e ∈ ℰ.filter (fun e => T ⊆ e ∧ i ∈ e), (w e) ^ 2 else 0) := by
  have huniq : ∀ x : U, x ∉ T → ∀ e₁ ∈ ℰ, ∀ e₂ ∈ ℰ,
      T ⊆ e₁ → x ∈ e₁ → T ⊆ e₂ → x ∈ e₂ → e₁ = e₂ := by
    intro x hxT e₁ he1 e₂ he2 hT1 hx1 hT2 hx2
    by_contra hne
    have hsub : insert x T ⊆ e₁ ∩ e₂ := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_inter.mpr ⟨hx1, hx2⟩, Finset.subset_inter hT1 hT2⟩
    have h2 : 2 ≤ (e₁ ∩ e₂).card := by
      have hcard : (insert x T).card = T.card + 1 := Finset.card_insert_of_notMem hxT
      have hle := Finset.card_le_card hsub
      omega
    have h1 := hlin e₁ he1 e₂ he2 hne
    omega
  have hother : ∀ e ∈ ℰ, T ⊆ e → ∀ x ∈ e \ T,
      ∃! y : U, y ∈ e \ T ∧ y ≠ x := by
    intro e he hTe x hx
    have hc2 : (e \ T).card = 2 := by
      rw [Finset.card_sdiff_of_subset hTe, hrunif e he, hT]; omega
    have hc1 : ((e \ T).erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hx, hc2]
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hc1
    have hy_mem : y ∈ (e \ T).erase x := hy_eq ▸ Finset.mem_singleton_self y
    refine ⟨y, ⟨(Finset.mem_erase.mp hy_mem).2, (Finset.mem_erase.mp hy_mem).1⟩, ?_⟩
    intro z ⟨hz1, hz2⟩
    have hz_mem : z ∈ (e \ T).erase x := Finset.mem_erase.mpr ⟨hz2, hz1⟩
    rw [hy_eq, Finset.mem_singleton] at hz_mem
    exact hz_mem
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  by_cases hcond : i = i' ∧ i ∉ T
  · rcases hcond with ⟨rfl, hiT⟩
    simp only [true_and, hiT, not_false_eq_true, ↓reduceIte]
    by_cases hex : ∃ e ∈ ℰ, T ⊆ e ∧ i ∈ e
    · obtain ⟨e₀, he₀E, hTe0, hi0⟩ := hex
      have hi0_sdiff : i ∈ e₀ \ T := Finset.mem_sdiff.mpr ⟨hi0, hiT⟩
      obtain ⟨j₀, ⟨hj0_sdiff, hj0_ne⟩, hj0_uniq⟩ := hother e₀ he₀E hTe0 i hi0_sdiff
      have hL : (∑ j : U, altRMinus2Slice ℰ w T i j * altRMinus2Slice ℰ w T i j) = (w e₀) ^ 2 := by
        rw [Finset.sum_eq_single j₀ (fun j _ hj => ?_) (fun h => (h (Finset.mem_univ _)).elim)]
        · have hval : altRMinus2Slice ℰ w T i j₀ = w e₀ * (if i < j₀ then 1 else -1) := by
            simp only [altRMinus2Slice, Matrix.of_apply]
            refine Finset.sum_eq_single e₀ (fun e he hne => ?_) (fun h => ?_)
            · rcases Finset.mem_filter.mp he with ⟨heE, hTe, hie, _⟩
              exact (hne (huniq i hiT e heE e₀ he₀E hTe (Finset.mem_sdiff.mp hie).1 hTe0 hi0)).elim
            · exact (h (Finset.mem_filter.mpr ⟨he₀E, hTe0, hi0_sdiff, hj0_sdiff, hj0_ne.symm⟩)).elim
          rw [hval]
          by_cases hij : i < j₀ <;> simp [hij, sq]
        · have h0 : altRMinus2Slice ℰ w T i j = 0 := by
            simp only [altRMinus2Slice, Matrix.of_apply]
            refine Finset.sum_eq_zero fun e he => ?_
            rcases Finset.mem_filter.mp he with ⟨heE, hTe, hie, hje, hne_ij⟩
            have hee0 : e = e₀ :=
              huniq i hiT e heE e₀ he₀E hTe (Finset.mem_sdiff.mp hie).1 hTe0 hi0
            subst hee0
            exact (hj (hj0_uniq j ⟨hje, hne_ij.symm⟩)).elim
          simp [h0]
      have hR : ∑ e ∈ ℰ.filter (fun e => T ⊆ e ∧ i ∈ e), (w e) ^ 2 = (w e₀) ^ 2 := by
        refine Finset.sum_eq_single e₀ (fun e he hne => ?_) (fun h => ?_)
        · rcases Finset.mem_filter.mp he with ⟨heE, hTe, hie⟩
          exact (hne (huniq i hiT e heE e₀ he₀E hTe hie hTe0 hi0)).elim
        · exact (h (Finset.mem_filter.mpr ⟨he₀E, hTe0, hi0⟩)).elim
      rw [hL, hR]
    · push Not at hex
      have hL0 : ∑ j : U, altRMinus2Slice ℰ w T i j * altRMinus2Slice ℰ w T i j = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have h0 : altRMinus2Slice ℰ w T i j = 0 := by
          simp only [altRMinus2Slice, Matrix.of_apply]
          refine Finset.sum_eq_zero fun e he => ?_
          rcases Finset.mem_filter.mp he with ⟨heE, hTe, hie, _⟩
          exact (hex e heE hTe (Finset.mem_sdiff.mp hie).1).elim
        simp [h0]
      have hR0 : ∑ e ∈ ℰ.filter (fun e => T ⊆ e ∧ i ∈ e), (w e) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        rcases Finset.mem_filter.mp he with ⟨heE, hTe, hie⟩
        exact (hex e heE hTe hie).elim
      rw [hL0, hR0]
  · simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hiT : i ∈ T
    · have h0 : altRMinus2Slice ℰ w T i j = 0 := by
        simp only [altRMinus2Slice, Matrix.of_apply]
        exact Finset.sum_eq_zero fun e he =>
          ((Finset.mem_sdiff.mp (Finset.mem_filter.mp he).2.2.1).2 hiT).elim
      simp [h0]
    · have hii' : i ≠ i' := fun h => hcond ⟨h, hiT⟩
      by_cases hjT : j ∈ T
      · have h0 : altRMinus2Slice ℰ w T i j = 0 := by
          simp only [altRMinus2Slice, Matrix.of_apply]
          exact Finset.sum_eq_zero fun e he =>
            ((Finset.mem_sdiff.mp (Finset.mem_filter.mp he).2.2.2.1).2 hjT).elim
        simp [h0]
      · by_cases hex1 : ∃ e₁ ∈ ℰ, T ⊆ e₁ ∧ i ∈ e₁ \ T ∧ j ∈ e₁ \ T ∧ i ≠ j
        · by_cases hex2 : ∃ e₂ ∈ ℰ, T ⊆ e₂ ∧ i' ∈ e₂ \ T ∧ j ∈ e₂ \ T ∧ i' ≠ j
          · obtain ⟨e₁, he1E, hTe1, hi1, hj1, hij1⟩ := hex1
            obtain ⟨e₂, he2E, hTe2, hi2, hj2, hij2⟩ := hex2
            have he12 : e₁ = e₂ :=
              huniq j hjT e₁ he1E e₂ he2E hTe1 (Finset.mem_sdiff.mp hj1).1
                hTe2 (Finset.mem_sdiff.mp hj2).1
            subst he12
            obtain ⟨y, _, hy_uniq⟩ := hother e₁ he1E hTe1 j hj1
            exact (hii' ((hy_uniq i ⟨hi1, hij1⟩).trans (hy_uniq i' ⟨hi2, hij2⟩).symm)).elim
          · have h0 : altRMinus2Slice ℰ w T i' j = 0 := by
              simp only [altRMinus2Slice, Matrix.of_apply]
              exact Finset.sum_eq_zero fun e he => (hex2 ⟨e, Finset.mem_filter.mp he⟩).elim
            simp [h0]
        · have h0 : altRMinus2Slice ℰ w T i j = 0 := by
            simp only [altRMinus2Slice, Matrix.of_apply]
            exact Finset.sum_eq_zero fun e he => (hex1 ⟨e, Finset.mem_filter.mp he⟩).elim
          simp [h0]

/-- **Theorem 4.1B (`all_r_alt_transversal_ncRank_sandwich`):**
For ANY `r ≥ 3`, ANY `r`-uniform linear hypergraph `ℋ = (U, ℰ)`, ANY linearly ordered field `K`,
ANY 1-transversal `C ⊆ U`, and ANY weight vector `w` with `∑_{e ∋ i} (w e)^2 ≤ 1`:
`2 / (r - 1) * ∑_{e ∈ ℰ} C(r - |e ∩ C|, r - 2) * (w e)^2 ≤`
`ncRank_K(ℒ_∧^{(r)}(ℋ, w; U \ C)) ≤ 2 |C|`. -/
theorem all_r_alt_transversal_ncRank_sandwich
    {U : Type*} [LinearOrder U] [Fintype U]
    [LinearOrder K] [IsStrictOrderedRing K]
    (ℰ : Finset (Finset U)) (r : ℕ) (hr : 3 ≤ r)
    (hrunif : ∀ e ∈ ℰ, e.card = r)
    (hlin : ∀ e₁ ∈ ℰ, ∀ e₂ ∈ ℰ, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1)
    (w : Finset U → K) (C : Finset U)
    (hC : ∀ e ∈ ℰ, (e ∩ C).Nonempty)
    (hpack : ∀ i : U, ∑ e ∈ ℰ.filter (fun e => i ∈ e), (w e) ^ 2 ≤ 1) :
    (2 : K) * (∑ e ∈ ℰ, ((Nat.choose (r - (e ∩ C).card) (r - 2) : ℕ) : K) * (w e) ^ 2) ≤
      ((r - 1 : ℕ) : K) * (ncRank (altRMinus2Space ℰ r w (Finset.univ \ C)) : K) ∧
    ncRank (altRMinus2Space ℰ r w (Finset.univ \ C)) ≤ 2 * C.card := by
  let S : Finset U := Finset.univ \ C
  let L := altRMinus2Space ℰ r w S
  have hupper : ncRank L ≤ 2 * C.card := by
    let V : Submodule K (U → K) := coordSub S
    have himg : spaceImg L V ≤ coordSub C := by
      dsimp only [L, altRMinus2Space]
      rw [spaceImg_span]
      refine iSup₂_le fun f hf => ?_
      rintro _ ⟨v, hv, rfl⟩
      rcases hf with ⟨T, hT, rfl⟩
      have hTS : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
      have hTcard : T.card = r - 2 := (Finset.mem_powersetCard.mp hT).2
      intro i hiC
      have hiS : i ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiC⟩
      change ∑ j : U, altRMinus2Slice ℰ w T i j * v j = 0
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hjC : j ∈ C
      · have hjS : j ∉ S := fun h => (Finset.mem_sdiff.mp h).2 hjC
        simp [hv j hjS]
      · have hjS : j ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjC⟩
        have h0 : altRMinus2Slice ℰ w T i j = 0 := by
          simp only [altRMinus2Slice, Matrix.of_apply]
          refine Finset.sum_eq_zero fun e he => ?_
          rcases Finset.mem_filter.mp he with ⟨heE, hTe, hie, hje, hij⟩
          have hc2 : (e \ T).card = 2 := by
            rw [Finset.card_sdiff_of_subset hTe, hrunif e heE, hTcard]; omega
          have he_eq : e = T ∪ {i, j} := by
            have hsub : {i, j} ⊆ e \ T := fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have heq_ij : ({i, j} : Finset U) = e \ T :=
              Finset.eq_of_subset_of_card_le hsub (by rw [hc2, Finset.card_pair hij])
            rw [heq_ij, Finset.union_sdiff_of_subset hTe]
          obtain ⟨c, hc⟩ := hC e heE
          rcases Finset.mem_inter.mp hc with ⟨hce, hcC⟩
          rw [he_eq] at hce
          rcases Finset.mem_union.mp hce with hcT | hc_ij
          · exact ((Finset.mem_sdiff.mp (hTS hcT)).2 hcC).elim
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hc_ij
            rcases hc_ij with rfl | rfl <;> [exact (hiC hcC).elim; exact (hjC hcC).elim]
        simp [h0]
    have hfinV : Module.finrank K V = S.card := finrank_coordSub S
    have hfinC : Module.finrank K (coordSub (K := K) C) = C.card := finrank_coordSub C
    have hdimU : Module.finrank K (U → K) = Fintype.card U := Module.finrank_pi K
    have hS_add_C : S.card + C.card = Fintype.card U := by
      dsimp only [S]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]
      have hle := Finset.card_le_univ C
      omega
    have himg_le : Module.finrank K (spaceImg L V) ≤ C.card :=
      (Submodule.finrank_mono himg).trans_eq hfinC
    calc ncRank L ≤ shrunkScore L V := ncRank_le_shrunkScore L V
      _ = Module.finrank K (U → K) - Module.finrank K V + Module.finrank K (spaceImg L V) := rfl
      _ ≤ 2 * C.card := by omega
  refine ⟨?_, hupper⟩
  let ι := ↥(S.powersetCard (r - 2))
  let A : ι → Matrix U U K := fun T => altRMinus2Slice ℰ w T.1
  have hr1_pos : (0 : K) < ((r - 1 : ℕ) : K) := by exact_mod_cast (by omega : 0 < r - 1)
  have hr1_ne : ((r - 1 : ℕ) : K) ≠ 0 := ne_of_gt hr1_pos
  let wt : ι → K := fun _ => ((r - 1 : ℕ) : K)⁻¹
  have hwt_nn : ∀ t : ι, 0 ≤ wt t := fun _ => inv_nonneg.mpr (le_of_lt hr1_pos)
  let d : U → K := fun i =>
    ((r - 1 : ℕ) : K)⁻¹ *
      ∑ e ∈ ℰ.filter (fun e => i ∈ e), (((e ∩ S).erase i).powersetCard (r - 2)).card * (w e) ^ 2
  have hAL : ∀ t : ι, (A t).mulVecLin ∈ L := fun t => Submodule.subset_span ⟨t.1, t.2, rfl⟩
  have hsum_diag : ∀ i : U,
      (∑ t : ι, wt t * (if i ∉ t.1 then
          ∑ e ∈ ℰ.filter (fun e => t.1 ⊆ e ∧ i ∈ e), (w e) ^ 2 else 0)) = d i := by
    intro i
    dsimp only [wt, d]
    rw [← Finset.mul_sum]
    congr 1
    have hsub : (∑ t : ↥(S.powersetCard (r - 2)), if i ∉ t.1 then
          ∑ e ∈ ℰ.filter (fun e => t.1 ⊆ e ∧ i ∈ e), (w e) ^ 2 else 0) =
        ∑ T ∈ S.powersetCard (r - 2), if i ∉ T then
          ∑ e ∈ ℰ.filter (fun e => T ⊆ e ∧ i ∈ e), (w e) ^ 2 else 0 :=
      Finset.sum_coe_sort (S.powersetCard (r - 2)) (fun T => if i ∉ T then
        ∑ e ∈ ℰ.filter (fun e => T ⊆ e ∧ i ∈ e), (w e) ^ 2 else 0)
    rw [hsub]
    have hswap : (∑ T ∈ S.powersetCard (r - 2), if i ∉ T then
          ∑ e ∈ ℰ.filter (fun e => T ⊆ e ∧ i ∈ e), (w e) ^ 2 else 0) =
        ∑ T ∈ S.powersetCard (r - 2), ∑ e ∈ ℰ.filter (fun e => i ∈ e),
          if T ⊆ e ∧ i ∉ T then (w e) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hiT : i ∉ T
      · simp only [hiT]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext e; simp only [Finset.mem_filter]; tauto
      · simp [hiT]
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfeq : (S.powersetCard (r - 2)).filter (fun T => T ⊆ e ∧ i ∉ T) =
        ((e ∩ S).erase i).powersetCard (r - 2) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
        Finset.mem_erase, Finset.mem_inter]
      constructor
      · rintro ⟨⟨hTS, hTc⟩, hTe, hiT⟩
        exact ⟨fun x hxT => ⟨fun hxi => hiT (hxi ▸ hxT), hTe hxT, hTS hxT⟩, hTc⟩
      · rintro ⟨hTsub, hTc⟩
        refine ⟨⟨fun x hxT => (hTsub hxT).2.2, hTc⟩,
          fun x hxT => (hTsub hxT).2.1, fun hiT => (hTsub hiT).1 rfl⟩
    rw [hfeq]
  have hL_eq : ∑ t : ι, wt t • (A t * (A t)ᵀ) = Matrix.diagonal d := by
    ext i i'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, A, Matrix.diagonal_apply]
    have hdiag_t : ∀ t : ι,
        (altRMinus2Slice ℰ w t.1 * (altRMinus2Slice ℰ w t.1)ᵀ) i i' =
          (if i = i' ∧ i ∉ t.1 then ∑ e ∈ ℰ.filter (fun e => t.1 ⊆ e ∧ i ∈ e), (w e) ^ 2 else 0) :=
      fun t => altRMinus2Slice_gram_diagonal ℰ r hr hrunif hlin w
        (Finset.mem_powersetCard.mp t.2).2 i i'
    simp_rw [hdiag_t]
    by_cases hii' : i = i'
    · subst hii'; simpa using hsum_diag i
    · simp [hii']
  have hR_eq : ∑ t : ι, wt t • ((A t)ᵀ * A t) = Matrix.diagonal d := by
    rw [← hL_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    dsimp only [A]
    rw [altRMinus2Slice_transpose]
    simp
  have hd1 : ∀ i : U, d i ≤ 1 := by
    intro i
    dsimp only [d]
    have hsum_le : (∑ e ∈ ℰ.filter (fun e => i ∈ e),
        (((e ∩ S).erase i).powersetCard (r - 2)).card * (w e) ^ 2) ≤ ((r - 1 : ℕ) : K) := by
      calc ∑ e ∈ ℰ.filter (fun e => i ∈ e),
            (((e ∩ S).erase i).powersetCard (r - 2)).card * (w e) ^ 2
          ≤ ∑ e ∈ ℰ.filter (fun e => i ∈ e), ((r - 1 : ℕ) : K) * (w e) ^ 2 := by
            refine Finset.sum_le_sum fun e he => ?_
            rcases Finset.mem_filter.mp he with ⟨heE, hie⟩
            have hsub : (e ∩ S).erase i ⊆ e.erase i :=
              Finset.erase_subset_erase i Finset.inter_subset_left
            have hcard_le : (((e ∩ S).erase i).powersetCard (r - 2)).card ≤ r - 1 := by
              calc (((e ∩ S).erase i).powersetCard (r - 2)).card
                  = Nat.choose ((e ∩ S).erase i).card (r - 2) := Finset.card_powersetCard _ _
                _ ≤ Nat.choose (e.erase i).card (r - 2) :=
                    Nat.choose_le_choose _ (Finset.card_le_card hsub)
                _ = Nat.choose (r - 1) (r - 2) := by
                    rw [Finset.card_erase_of_mem hie, hrunif e heE]
                _ = r - 1 := by
                    rw [show r - 1 = (r - 2) + 1 by omega, Nat.choose_succ_self_right]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (sq_nonneg (w e))
        _ = ((r - 1 : ℕ) : K) * ∑ e ∈ ℰ.filter (fun e => i ∈ e), (w e) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ ((r - 1 : ℕ) : K) * 1 := mul_le_mul_of_nonneg_left (hpack i) (le_of_lt hr1_pos)
        _ = ((r - 1 : ℕ) : K) := mul_one _
    calc ((r - 1 : ℕ) : K)⁻¹ * ∑ e ∈ ℰ.filter (fun e => i ∈ e),
          (((e ∩ S).erase i).powersetCard (r - 2)).card * (w e) ^ 2
        ≤ ((r - 1 : ℕ) : K)⁻¹ * ((r - 1 : ℕ) : K) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hr1_pos))
      _ = 1 := inv_mul_cancel₀ hr1_ne
  have hgurv := gurvits_weighted_diagonal_ncRank_bound L A hAL wt hwt_nn d hd1 hL_eq hR_eq
  have htrace : (∑ i : U, d i) =
      ((r - 1 : ℕ) : K)⁻¹ *
        ((2 : K) * ∑ e ∈ ℰ, ((Nat.choose (r - (e ∩ C).card) (r - 2) : ℕ) : K) * (w e) ^ 2) := by
    simp only [d, ← Finset.mul_sum]
    congr 1
    have h1 : (∑ i : U, ∑ e ∈ ℰ.filter (fun e => i ∈ e),
        (((e ∩ S).erase i).powersetCard (r - 2)).card * (w e) ^ 2) =
        ∑ i : U, ∑ e ∈ ℰ,
          if i ∈ e then (((e ∩ S).erase i).powersetCard (r - 2)).card * (w e) ^ 2 else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hfilt : (∑ i : U,
        if i ∈ e then (((e ∩ S).erase i).powersetCard (r - 2)).card * (w e) ^ 2 else 0) =
        (∑ i ∈ e, ((((e ∩ S).erase i).powersetCard (r - 2)).card : K)) * (w e) ^ 2 := by
      rw [← Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp
    rw [hfilt]
    have hcnt : ∑ i ∈ e, (((e ∩ S).erase i).powersetCard (r - 2)).card =
        2 * Nat.choose (r - (e ∩ C).card) (r - 2) := by
      have heS_card : (e ∩ S).card = r - (e ∩ C).card := by
        have hdisj : Disjoint (e ∩ S) (e ∩ C) := Finset.disjoint_left.mpr fun x hx1 hx2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).2 (Finset.mem_inter.mp hx2).2
        have hunion : (e ∩ S) ∪ (e ∩ C) = e := by
          ext x
          simp only [S, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
            Finset.mem_univ, true_and]
          tauto
        have hu := Finset.card_union_of_disjoint hdisj
        rw [hunion, hrunif e he] at hu
        omega
      have hstep : ∀ i ∈ e, (((e ∩ S).erase i).powersetCard (r - 2)).card =
          ∑ T ∈ (e ∩ S).powersetCard (r - 2), if i ∉ T then 1 else 0 := by
        intro i _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1
        ext T
        simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff, Finset.mem_erase]
        constructor
        · rintro ⟨hT, hTc⟩
          exact ⟨⟨fun x hx => (hT hx).2, hTc⟩, fun hi => (hT hi).1 rfl⟩
        · rintro ⟨⟨hT, hTc⟩, hi⟩
          exact ⟨fun x hx => ⟨fun hxi => hi (hxi ▸ hx), hT hx⟩, hTc⟩
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      have hinner : ∀ T ∈ (e ∩ S).powersetCard (r - 2),
          (∑ i ∈ e, if i ∉ T then 1 else 0) = 2 := by
        intro T hT
        rcases Finset.mem_powersetCard.mp hT with ⟨hTS, hTc⟩
        have hTe : T ⊆ e := hTS.trans Finset.inter_subset_left
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have hfeq : e.filter (fun i => i ∉ T) = e \ T := by
          ext i; simp [Finset.mem_sdiff]
        rw [hfeq, Finset.card_sdiff_of_subset hTe, hrunif e he, hTc]
        omega
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
        Finset.card_powersetCard, heS_card, mul_comm]
    have hcntK : (∑ i ∈ e, ((((e ∩ S).erase i).powersetCard (r - 2)).card : K)) =
        (2 : K) * ((Nat.choose (r - (e ∩ C).card) (r - 2) : ℕ) : K) := by
      exact_mod_cast hcnt
    rw [hcntK]
    ring
  rw [htrace] at hgurv
  have hmul := mul_le_mul_of_nonneg_left hgurv (le_of_lt hr1_pos)
  rwa [← mul_assoc, mul_inv_cancel₀ hr1_ne, one_mul] at hmul

/--
info: 'DATG.Core.V75CrossPollination.all_r_alt_transversal_ncRank_sandwich' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms all_r_alt_transversal_ncRank_sandwich

end LinearHypergraphNCRank

/-! ## Section 2: Track 1 — Crossing-Submodular Core Upgrades & Non-Integral Polytope Peeling -/

section CrossingSubmodularUpgrades

section StandaloneBoxTU

/-- Bounded-variable integer-RHS box polyhedron `{x : C → ℝ | l ≤ x ≤ u ∧ L ≤ M *ᵥ x ≤ U}`. -/
def BoxPoly {R C : Type*} [Fintype C] (M : Matrix R C ℤ) (l u : C → ℤ) (L U : R → ℤ) :
    Set (C → ℝ) :=
  {x | (∀ c : C, (l c : ℝ) ≤ x c ∧ x c ≤ (u c : ℝ)) ∧
       (∀ r : R, (L r : ℝ) ≤ ∑ c : C, (M r c : ℝ) * x c ∧
                 ∑ c : C, (M r c : ℝ) * x c ≤ (U r : ℝ))}

private lemma isCompact_boxPoly {R C : Type*} [Fintype C]
    (M : Matrix R C ℤ) (l u : C → ℤ) (L U : R → ℤ) :
    IsCompact (BoxPoly M l u L U) := by
  have hbox : IsCompact (Set.pi Set.univ fun c : C => Set.Icc (l c : ℝ) (u c : ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed {x : C → ℝ | ∀ r : R,
      (L r : ℝ) ≤ ∑ c : C, (M r c : ℝ) * x c ∧
      ∑ c : C, (M r c : ℝ) * x c ≤ (U r : ℝ)} := by
    have heq_inter : {x : C → ℝ | ∀ r : R,
        (L r : ℝ) ≤ ∑ c : C, (M r c : ℝ) * x c ∧
        ∑ c : C, (M r c : ℝ) * x c ≤ (U r : ℝ)} =
        ⋂ r : R, {x : C → ℝ | (L r : ℝ) ≤ ∑ c : C, (M r c : ℝ) * x c ∧
          ∑ c : C, (M r c : ℝ) * x c ≤ (U r : ℝ)} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq_inter]
    refine isClosed_iInter fun r => ?_
    have hcont : Continuous (fun x : C → ℝ => ∑ c : C, (M r c : ℝ) * x c) :=
      continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_apply c)
    exact IsClosed.inter (isClosed_le continuous_const hcont) (isClosed_le hcont continuous_const)
  have heq : BoxPoly M l u L U =
      (Set.pi Set.univ fun c : C => Set.Icc (l c : ℝ) (u c : ℝ)) ∩
      {x : C → ℝ | ∀ r : R, (L r : ℝ) ≤ ∑ c : C, (M r c : ℝ) * x c ∧
        ∑ c : C, (M r c : ℝ) * x c ≤ (U r : ℝ)} := by
    ext x
    simp only [BoxPoly, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Icc, Set.mem_ofPred_eq]
  rw [heq]
  exact hbox.inter_right hclosed

private lemma boxPoly_exists_min_trivial_tight_kernel {R C : Type*} [Finite R] [Fintype C]
    (M : Matrix R C ℤ) (l u : C → ℤ) (L U : R → ℤ) (w : C → ℝ)
    (hne : (BoxPoly M l u L U).Nonempty) :
    ∃ xStar ∈ BoxPoly M l u L U,
      (∀ x ∈ BoxPoly M l u L U, ∑ c : C, w c * xStar c ≤ ∑ c : C, w c * x c) ∧
      (∀ d : C → ℝ,
        (∀ c : C, xStar c = (l c : ℝ) ∨ xStar c = (u c : ℝ) → d c = 0) →
        (∀ r : R, ∑ c : C, (M r c : ℝ) * xStar c = (L r : ℝ) ∨
                 ∑ c : C, (M r c : ℝ) * xStar c = (U r : ℝ) →
                 ∑ c : C, (M r c : ℝ) * d c = 0) →
        d = 0) := by
  classical
  let _instFinR : Fintype R := Fintype.ofFinite R
  let P := BoxPoly M l u L U
  let obj : (C → ℝ) → ℝ := fun x => ∑ c : C, w c * x c
  have hobj_cont : Continuous obj :=
    continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_apply c)
  have hP_comp : IsCompact P := isCompact_boxPoly M l u L U
  obtain ⟨x₀, hx₀P, hx₀min⟩ := hP_comp.exists_isMinOn hne hobj_cont.continuousOn
  let m : ℝ := obj x₀
  let Pmin : Set (C → ℝ) := {x | x ∈ P ∧ obj x = m}
  let val : ((C ⊕ C) ⊕ (R ⊕ R)) → (C → ℝ) → ℝ
    | Sum.inl (Sum.inl c), x => -x c
    | Sum.inl (Sum.inr c), x => x c
    | Sum.inr (Sum.inl r), x => -(∑ c : C, (M r c : ℝ) * x c)
    | Sum.inr (Sum.inr r), x => ∑ c : C, (M r c : ℝ) * x c
  let rhs : ((C ⊕ C) ⊕ (R ⊕ R)) → ℝ
    | Sum.inl (Sum.inl c) => -(l c : ℝ)
    | Sum.inl (Sum.inr c) => (u c : ℝ)
    | Sum.inr (Sum.inl r) => -(L r : ℝ)
    | Sum.inr (Sum.inr r) => (U r : ℝ)
  have hval_add : ∀ α x y, val α (fun c => x c + y c) = val α x + val α y := by
    rintro ((c | c) | (r | r)) x y
    · simp only [val]; ring
    · simp only [val]
    · simp only [val, mul_add, Finset.sum_add_distrib]; ring
    · simp only [val, mul_add, Finset.sum_add_distrib]
  have hval_smul : ∀ α s y, val α (fun c => s * y c) = s * val α y := by
    rintro ((c | c) | (r | r)) s y
    · simp only [val]; ring
    · simp only [val]
    · simp only [val]
      rw [← neg_mul_eq_mul_neg]
      simp only [Finset.mul_sum, mul_left_comm]
    · simp only [val, Finset.mul_sum, mul_left_comm]
  have hmem_P_iff : ∀ x : C → ℝ, x ∈ P ↔ ∀ α, val α x ≤ rhs α := by
    intro x
    constructor
    · intro ⟨hbox, hrow⟩ α
      rcases α with (c | c) | (r | r)
      · exact neg_le_neg (hbox c).1
      · exact (hbox c).2
      · exact neg_le_neg (hrow r).1
      · exact (hrow r).2
    · intro hall
      refine ⟨fun c => ⟨neg_le_neg_iff.mp (hall (Sum.inl (Sum.inl c))),
          hall (Sum.inl (Sum.inr c))⟩,
        fun r => ⟨neg_le_neg_iff.mp (hall (Sum.inr (Sum.inl r))),
          hall (Sum.inr (Sum.inr r))⟩⟩
  let tight : (C → ℝ) → Finset ((C ⊕ C) ⊕ (R ⊕ R)) := fun x =>
    Finset.univ.filter fun α => val α x = rhs α
  let S_cards : Set ℕ := { n : ℕ | ∃ x ∈ Pmin, (tight x).card = n }
  have hS_ne : S_cards.Nonempty := ⟨(tight x₀).card, x₀, ⟨hx₀P, rfl⟩, rfl⟩
  have hS_bdd : BddAbove S_cards :=
    ⟨Fintype.card ((C ⊕ C) ⊕ (R ⊕ R)), fun _ ⟨x, _, hx⟩ => hx ▸ Finset.card_le_univ (tight x)⟩
  obtain ⟨xStar, hxStar_min, hxStar_max_eq⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hxStar_max : ∀ x ∈ Pmin, (tight x).card ≤ (tight xStar).card := fun x hx => by
    rw [hxStar_max_eq]
    exact le_csSup hS_bdd ⟨x, hx, rfl⟩
  have hker_tight : ∀ d : C → ℝ, (∀ α ∈ tight xStar, val α d = 0) → d = 0 := by
    intro d hd_tight
    by_contra hd_ne
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : C, d c₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hd_ne (funext h)
    let d₁ : C → ℝ := if 0 < d c₀ then d else fun c => -d c
    have hd₁_pos : 0 < d₁ c₀ := by
      dsimp only [d₁]
      split_ifs with h
      · exact h
      · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hc₀)
    have hd₁_tight : ∀ α ∈ tight xStar, val α d₁ = 0 := by
      intro α hα
      dsimp only [d₁]
      split_ifs
      · exact hd_tight α hα
      · have hneg := hval_smul α (-1) d
        simp only [neg_one_mul] at hneg
        rw [hneg, hd_tight α hα, neg_zero]
    have hobj_d₁ : obj d₁ = 0 := by
      let nonTight := Finset.univ.filter fun α => α ∉ tight xStar
      let ε : ℝ := if h : nonTight.Nonempty then
          nonTight.inf' h (fun α => (rhs α - val α xStar) / (|val α d₁| + 1)) else 1
      have hε_pos : 0 < ε := by
        dsimp only [ε]
        split_ifs with hnt
        · rw [Finset.lt_inf'_iff]
          intro α hα
          have hnot : α ∉ tight xStar := (Finset.mem_filter.mp hα).2
          have hle := (hmem_P_iff xStar).mp hxStar_min.1 α
          have hne : val α xStar ≠ rhs α := fun heq =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          exact div_pos (sub_pos.mpr (lt_of_le_of_ne hle hne)) (by positivity)
        · exact one_pos
      have hpm_mem : ∀ s : ℝ, |s| ≤ ε → (fun c => xStar c + s * d₁ c) ∈ P := by
        intro s hs
        rw [hmem_P_iff]
        intro α
        rw [hval_add, hval_smul]
        by_cases hα : α ∈ tight xStar
        · rw [hd₁_tight α hα, mul_zero, add_zero]
          exact le_of_eq (Finset.mem_filter.mp hα).2
        · have hα_nt : α ∈ nonTight := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩
          have hnt : nonTight.Nonempty := ⟨α, hα_nt⟩
          have hε_le : ε ≤ (rhs α - val α xStar) / (|val α d₁| + 1) := by
            dsimp only [ε]
            simp only [hnt, ↓reduceDIte]
            exact Finset.inf'_le _ hα_nt
          have hden : 0 < |val α d₁| + 1 := by positivity
          have h1 : |s| * (|val α d₁| + 1) ≤ rhs α - val α xStar :=
            (le_div_iff₀ hden).mp (hs.trans hε_le)
          have h2 : s * val α d₁ ≤ |s| * |val α d₁| :=
            (le_abs_self _).trans_eq (abs_mul _ _)
          nlinarith [abs_nonneg s]
      have hplus : m ≤ obj (fun c => xStar c + ε * d₁ c) :=
        hx₀min (hpm_mem ε (by rw [abs_of_pos hε_pos]))
      have hminus : m ≤ obj (fun c => xStar c + (-ε) * d₁ c) :=
        hx₀min (hpm_mem (-ε) (by rw [abs_neg, abs_of_pos hε_pos]))
      have hlin_obj : ∀ s : ℝ, obj (fun c => xStar c + s * d₁ c) = m + s * obj d₁ := by
        intro s
        have hxStar_m : ∑ c : C, w c * xStar c = m := hxStar_min.2
        dsimp only [obj]
        calc ∑ c, w c * (xStar c + s * d₁ c)
            = (∑ c, w c * xStar c) + s * (∑ c, w c * d₁ c) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun c _ => by ring
          _ = m + s * ∑ c, w c * d₁ c := by rw [hxStar_m]
      rw [hlin_obj ε] at hplus
      rw [hlin_obj (-ε)] at hminus
      nlinarith
    let appr := Finset.univ.filter fun α => α ∉ tight xStar ∧ 0 < val α d₁
    have happr_ne : appr.Nonempty := by
      refine ⟨Sum.inl (Sum.inr c₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hd₁_pos⟩⟩
      intro ht
      have := hd₁_tight (Sum.inl (Sum.inr c₀)) ht
      dsimp only [val] at this
      linarith
    let ratio : ((C ⊕ C) ⊕ (R ⊕ R)) → ℝ := fun α => (rhs α - val α xStar) / val α d₁
    obtain ⟨αStar, hαStar_mem, hαStar_min⟩ := appr.exists_min_image ratio happr_ne
    let tStar : ℝ := ratio αStar
    have htStar_nonneg : 0 ≤ tStar := by
      have hpos : 0 < val αStar d₁ := (Finset.mem_filter.mp hαStar_mem).2.2
      have hle : val αStar xStar ≤ rhs αStar := (hmem_P_iff xStar).mp hxStar_min.1 αStar
      exact div_nonneg (sub_nonneg.mpr hle) (le_of_lt hpos)
    let x' : C → ℝ := fun c => xStar c + tStar * d₁ c
    have hx'_P : x' ∈ P := by
      rw [hmem_P_iff]
      intro α
      rw [hval_add, hval_smul]
      by_cases hα : α ∈ tight xStar
      · rw [hd₁_tight α hα, mul_zero, add_zero]
        exact le_of_eq (Finset.mem_filter.mp hα).2
      · by_cases hpos : 0 < val α d₁
        · have hmem : α ∈ appr := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα, hpos⟩
          have hle_t : tStar ≤ ratio α := hαStar_min α hmem
          have := (le_div_iff₀ hpos).mp hle_t
          linarith
        · have hle0 : val α d₁ ≤ 0 := not_lt.mp hpos
          have hbase := (hmem_P_iff xStar).mp hxStar_min.1 α
          nlinarith [htStar_nonneg]
    have hx'_min : x' ∈ Pmin := by
      refine ⟨hx'_P, ?_⟩
      have hxStar_m : ∑ c : C, w c * xStar c = m := hxStar_min.2
      have hd₁_0 : ∑ c : C, w c * d₁ c = 0 := hobj_d₁
      dsimp only [obj, x']
      calc ∑ c, w c * (xStar c + tStar * d₁ c)
          = (∑ c, w c * xStar c) + tStar * (∑ c, w c * d₁ c) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ => by ring
        _ = m + tStar * 0 := by rw [hxStar_m, hd₁_0]
        _ = m := by ring
    have htight_sub : tight xStar ⊆ tight x' := by
      intro α hα; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hval_add, hval_smul, hd₁_tight α hα, mul_zero, add_zero]
      exact (Finset.mem_filter.mp hα).2
    have hαStar_tight : αStar ∈ tight x' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hval_add, hval_smul]
      have hpos : 0 < val αStar d₁ := (Finset.mem_filter.mp hαStar_mem).2.2
      dsimp only [tStar, ratio]; rw [div_mul_cancel₀ _ (ne_of_gt hpos)]; ring
    have hcard_lt : (tight xStar).card < (tight x').card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨htight_sub, fun heq => (Finset.mem_filter.mp hαStar_mem).2.1 (heq ▸ hαStar_tight)⟩)
    exact absurd (hxStar_max x' hx'_min) (not_le.mpr hcard_lt)
  refine ⟨xStar, hxStar_min.1, fun x hx => ?_, fun d hd_box hd_row => ?_⟩
  · change obj xStar ≤ obj x; rw [hxStar_min.2]; exact hx₀min hx
  · apply hker_tight
    intro α hα
    have heq : val α xStar = rhs α := (Finset.mem_filter.mp hα).2
    rcases α with (c | c) | (r | r)
    · have hc : xStar c = (l c : ℝ) := by dsimp only [val, rhs] at heq; linarith
      simp [val, hd_box c (Or.inl hc)]
    · have hc : xStar c = (u c : ℝ) := by dsimp only [val, rhs] at heq; exact heq
      simp [val, hd_box c (Or.inr hc)]
    · have hr : ∑ c : C, (M r c : ℝ) * xStar c = (L r : ℝ) := by
        dsimp only [val, rhs] at heq; linarith
      simp [val, hd_row r (Or.inl hr)]
    · have hr : ∑ c : C, (M r c : ℝ) * xStar c = (U r : ℝ) := by
        dsimp only [val, rhs] at heq; exact heq
      simp [val, hd_row r (Or.inr hr)]

/-- Total unimodularity of an integer matrix `M : Matrix R C ℤ`: every finite square submatrix
has determinant in `{-1, 0, 1}`. -/
def IsTotallyUnimodular {R C : Type*} (M : Matrix R C ℤ) : Prop :=
  ∀ (k : ℕ) (r : Fin k → R) (c : Fin k → C), (M.submatrix r c).det ∈ ({-1, 0, 1} : Set ℤ)

/-- Equitable row-signing (Ghouila-Houri) property for an integer matrix `M`. -/
def HasEquitableRowSigning {R C : Type*} (M : Matrix R C ℤ) : Prop :=
  ∀ S : Finset R, ∃ ε : R → ℤ,
    (∀ r ∈ S, ε r = 1 ∨ ε r = -1) ∧
    ∀ c : C, (∑ r ∈ S, ε r * M r c) ∈ ({-1, 0, 1} : Set ℤ)

private lemma mem_pm_one_zero_iff (z : ℤ) :
    z ∈ ({-1, 0, 1} : Set ℤ) ↔ z = -1 ∨ z = 0 ∨ z = 1 := by
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma equitableRowSigning_submatrix {R C R' C' : Type*}
    {M : Matrix R C ℤ} (hM : HasEquitableRowSigning M)
    (r : R' → R) (c : C' → C) (hr : Function.Injective r) :
    HasEquitableRowSigning (M.submatrix r c) := by
  classical
  intro S'
  obtain ⟨ε, hε, hsum⟩ := hM (S'.image r)
  refine ⟨fun i => ε (r i), fun i hi => hε (r i) (Finset.mem_image_of_mem r hi), fun j => ?_⟩
  have hrew : (∑ i ∈ S', ε (r i) * (M.submatrix r c) i j) =
      ∑ x ∈ S'.image r, ε x * M x (c j) := by
    rw [Finset.sum_image (fun a _ b _ h => hr h)]
    rfl
  rw [hrew]
  exact hsum (c j)

private lemma isTotallyUnimodular_of_equitableRowSigning_square :
    ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℤ),
      HasEquitableRowSigning B → B.det ∈ ({-1, 0, 1} : Set ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro B hB
    cases k with
    | zero => simp
    | succ n =>
      by_cases hdet0 : B.det = 0
      · simp [hdet0]
      · have hodd_y : ∃ y : Fin (n + 1) → ℤ, ∃ m : ℤ, m ≠ 0 ∧
            (∀ j : Fin (n + 1), ∑ i : Fin (n + 1), y i * B i j = if j = 0 then m else 0) ∧
            ∃ i₀ : Fin (n + 1), y i₀ % 2 ≠ 0 := by
          let y₀ : Fin (n + 1) → ℤ := fun i => B.adjugate 0 i
          have hy₀_mul : ∀ j : Fin (n + 1),
              ∑ i : Fin (n + 1), y₀ i * B i j = if j = 0 then B.det else 0 := by
            intro j
            have h := congrFun (congrFun (Matrix.adjugate_mul B) 0) j
            simpa [y₀, Matrix.mul_apply, Matrix.one_apply, eq_comm] using h
          suffices hrec : ∀ (N : ℕ) (y : Fin (n + 1) → ℤ) (m : ℤ),
              (∑ i : Fin (n + 1), (y i).natAbs) = N → m ≠ 0 →
              (∀ j, ∑ i, y i * B i j = if j = 0 then m else 0) →
              ∃ y' : Fin (n + 1) → ℤ, ∃ m' : ℤ, m' ≠ 0 ∧
                (∀ j, ∑ i, y' i * B i j = if j = 0 then m' else 0) ∧
                ∃ i₀, y' i₀ % 2 ≠ 0 from
            hrec _ y₀ B.det rfl hdet0 hy₀_mul
          intro N
          induction N using Nat.strong_induction_on with
          | h N ihN =>
            intro y m hN hm_ne hy_eq
            by_cases hex : ∃ i₀ : Fin (n + 1), y i₀ % 2 ≠ 0
            · exact ⟨y, m, hm_ne, hy_eq, hex⟩
            · push Not at hex
              have hy_ne0 : ∃ i : Fin (n + 1), y i ≠ 0 := by
                by_contra h0
                push Not at h0
                have h0' := hy_eq 0
                simp only [h0, zero_mul, Finset.sum_const_zero, ↓reduceIte] at h0'
                exact hm_ne h0'.symm
              obtain ⟨i₁, hi1⟩ := hy_ne0
              have hm_even : m % 2 = 0 := by
                have h0 := hy_eq 0
                simp only [↓reduceIte] at h0
                have hdvd : (2 : ℤ) ∣ ∑ i, y i * B i 0 :=
                  Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero (hex i)) _
                rw [h0] at hdvd
                exact Int.emod_eq_zero_of_dvd hdvd
              let y' : Fin (n + 1) → ℤ := fun i => y i / 2
              let m' : ℤ := m / 2
              have hy_eq2 : ∀ i : Fin (n + 1), 2 * y' i = y i := fun i => by
                have := hex i; dsimp only [y']; omega
              have hm'_ne : m' ≠ 0 := by dsimp only [m']; omega
              have hy'_eq : ∀ j, ∑ i, y' i * B i j = if j = 0 then m' else 0 := by
                intro j
                have hj := hy_eq j
                have h2 : 2 * ∑ i, y' i * B i j = ∑ i, y i * B i j := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [← hy_eq2 i, mul_assoc]
                rw [hj] at h2
                split_ifs at h2 ⊢ <;> omega
              have hN_lt : (∑ i : Fin (n + 1), (y' i).natAbs) < N := by
                rw [← hN]
                refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₁, Finset.mem_univ i₁, ?_⟩
                · have := hy_eq2 i; omega
                · have := hy_eq2 i₁; omega
              exact ihN _ hN_lt y' m' rfl hm'_ne hy'_eq
        obtain ⟨y, m, hm_ne, hy_eq, ⟨i_odd, hi_odd⟩⟩ := hodd_y
        classical
        let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i => y i % 2 ≠ 0
        obtain ⟨ε, hε_pm, hε_sum⟩ := hB S
        have hmod2 : ∀ j : Fin (n + 1),
            (∑ i ∈ S, ε i * B i j) % 2 = (∑ i : Fin (n + 1), y i * B i j) % 2 := by
          intro j
          have hsub : (∑ i : Fin (n + 1), y i * B i j) - ∑ i ∈ S, ε i * B i j =
              ∑ i : Fin (n + 1), (y i - if i ∈ S then ε i else 0) * B i j := by
            have hS_rew : ∑ i ∈ S, ε i * B i j =
                ∑ i : Fin (n + 1), (if i ∈ S then ε i else 0) * B i j := by
              simp_rw [ite_mul, zero_mul]
              rw [Finset.sum_ite_mem, Finset.univ_inter]
            rw [hS_rew, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          have hdvd : (2 : ℤ) ∣ (∑ i : Fin (n + 1), y i * B i j) - ∑ i ∈ S, ε i * B i j := by
            rw [hsub]
            refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left ?_ _
            by_cases hiS : i ∈ S
            · have hodd_yi : y i % 2 ≠ 0 := (Finset.mem_filter.mp hiS).2
              have hpm := hε_pm i hiS
              simp only [hiS, ↓reduceIte]
              rcases hpm with h1 | h1 <;> rw [h1] <;> omega
            · have hev_yi : y i % 2 = 0 := by
                by_contra h
                exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp only [hiS, ↓reduceIte, sub_zero]
              exact Int.dvd_of_emod_eq_zero hev_yi
          obtain ⟨q, hq⟩ := hdvd
          omega
        have hsum_j_pos : ∀ j : Fin (n + 1), j ≠ 0 → ∑ i ∈ S, ε i * B i j = 0 := by
          intro j hj
          have hm2 := hmod2 j
          rw [hy_eq j, ite_eq_right_iff.mpr (fun h => absurd h hj)] at hm2
          have hpm := (mem_pm_one_zero_iff _).mp (hε_sum j)
          omega
        have hsum_0_ne : ∑ i ∈ S, ε i * B i 0 ≠ 0 := by
          intro h0
          let v : Fin (n + 1) → ℚ := fun i => if i ∈ S then (ε i : ℚ) else 0
          have hv_ne : v ≠ 0 := by
            intro hv0
            have := congrFun hv0 i_odd
            have hiS : i_odd ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_odd⟩
            have hpm := hε_pm i_odd hiS
            simp only [v, hiS, ↓reduceIte] at this
            rcases hpm with h1 | h1 <;> rw [h1] at this <;> norm_num at this
          have hmul0 : (B.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ v = 0 := by
            ext j
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
              Pi.zero_apply, v]
            have hsumZ : ∑ i ∈ S, ε i * B i j = 0 := by
              by_cases hj : j = 0
              · exact hj ▸ h0
              · exact hsum_j_pos j hj
            have hrew : (∑ x : Fin (n + 1), (B x j : ℚ) * if x ∈ S then (ε x : ℚ) else 0) =
                ((∑ i ∈ S, ε i * B i j : ℤ) : ℚ) := by
              simp_rw [mul_ite, mul_zero]
              rw [Finset.sum_ite_mem, Finset.univ_inter]
              push_cast
              exact Finset.sum_congr rfl fun i _ => mul_comm _ _
            rw [hrew, hsumZ, Int.cast_zero]
          have hdetQ : (B.map (Int.cast : ℤ → ℚ))ᵀ.det ≠ 0 := by
            rw [Matrix.det_transpose]
            change ((Int.castRingHom ℚ).mapMatrix B).det ≠ 0
            rw [← RingHom.map_det]
            exact Int.cast_ne_zero.mpr hdet0
          have hdetU : IsUnit ((B.map (Int.cast : ℤ → ℚ))ᵀ.det) := isUnit_iff_ne_zero.mpr hdetQ
          have hv0 : v = 0 := by
            calc v = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) *ᵥ v := (Matrix.one_mulVec v).symm
              _ = ((B.map (Int.cast : ℤ → ℚ))ᵀ⁻¹ * (B.map (Int.cast : ℤ → ℚ))ᵀ) *ᵥ v := by
                    rw [Matrix.nonsing_inv_mul _ hdetU]
              _ = (B.map (Int.cast : ℤ → ℚ))ᵀ⁻¹ *ᵥ ((B.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ v) :=
                    (Matrix.mulVec_mulVec _ _ _).symm
              _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
          exact hv_ne hv0
        have hsum_0_pm : ∑ i ∈ S, ε i * B i 0 = 1 ∨ ∑ i ∈ S, ε i * B i 0 = -1 := by
          have hpm := (mem_pm_one_zero_iff _).mp (hε_sum 0)
          tauto
        let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun r c =>
          if r = i_odd then (if c ∈ S then ε c else 0) else (if r = c then 1 else 0)
        have hi_odd_S : i_odd ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_odd⟩
        have hE_det : E.det = ε i_odd := by
          rw [Matrix.det_apply]
          have huniq : ∀ σ : Equiv.Perm (Fin (n + 1)), σ ≠ 1 →
              Equiv.Perm.sign σ • ∏ i, E (σ i) i = 0 := by
            intro σ hσ
            have hex_ne : ∃ r ≠ i_odd, σ r ≠ r := by
              by_contra hall
              push Not at hall
              apply hσ
              refine Equiv.Perm.ext fun x => ?_
              simp only [Equiv.Perm.coe_one, id_eq]
              by_cases hxi : x = i_odd
              · by_contra hne
                have hne' : σ x ≠ i_odd := fun h => hne (h.trans hxi.symm)
                have himg : σ (σ x) = σ x := hall (σ x) hne'
                exact hne (σ.injective himg)
              · exact hall x hxi
            obtain ⟨r, hr_ne, hsr⟩ := hex_ne
            have hprod0 : ∏ i : Fin (n + 1), E (σ i) i = 0 := by
              have hinv : σ⁻¹ r ≠ r := fun h => hsr (by simpa using congrArg σ h.symm)
              have h_mem : σ (σ⁻¹ r) = r := σ.apply_symm_apply r
              refine Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ r)) ?_
              simp only [E, Matrix.of_apply, h_mem, hr_ne, ↓reduceIte]
              exact ite_eq_right_iff.mpr (fun h => absurd h.symm hinv)
            simp [hprod0]
          rw [Finset.sum_eq_single 1 (fun σ _ hσ => huniq σ hσ)
            (fun h => (h (Finset.mem_univ _)).elim)]
          simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
          rw [Finset.prod_eq_single i_odd (fun r _ hr => by simp [E, hr])
            (fun h => (h (Finset.mem_univ _)).elim)]
          simp [E, hi_odd_S]
        let P_row := Equiv.swap (0 : Fin (n + 1)) i_odd
        let B' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := (E * B).submatrix P_row id
        have hB'_det : B'.det = (P_row.sign : ℤ) * (E.det * B.det) := by
          rw [← Matrix.det_transpose B', show B'ᵀ = (E * B)ᵀ.submatrix id P_row from rfl,
            Matrix.det_permute', Matrix.det_transpose, Matrix.det_mul]
          simp
        have hB'_row0 : ∀ c : Fin (n + 1), B' 0 c =
            if c = 0 then (∑ i ∈ S, ε i * B i 0) else 0 := by
          intro c
          simp only [B', Matrix.submatrix_apply, id_eq, P_row, Equiv.swap_apply_left,
            Matrix.mul_apply, E, Matrix.of_apply, ↓reduceIte]
          have hrew : (∑ k : Fin (n + 1), (if k ∈ S then ε k else 0) * B k c) =
              ∑ k ∈ S, ε k * B k c := by
            simp_rw [ite_mul, zero_mul]
            rw [Finset.sum_ite_mem, Finset.univ_inter]
          rw [hrew]
          by_cases hc0 : c = 0
          · subst hc0; simp
          · simp [hc0, hsum_j_pos c hc0]
        have hB'_expand : B'.det = (∑ i ∈ S, ε i * B i 0) *
            ((B'.submatrix Fin.succ Fin.succ).det) := by
          rw [Matrix.det_succ_row_zero]
          rw [Finset.sum_eq_single 0 (fun j _ hj => by
              rw [hB'_row0 j, ite_eq_right_iff.mpr (fun h => absurd h hj), mul_zero, zero_mul])
            (fun h => (h (Finset.mem_univ _)).elim)]
          simp [hB'_row0 0]
        have hminor_sub : B'.submatrix Fin.succ Fin.succ =
            B.submatrix (fun r => P_row r.succ) Fin.succ := by
          ext r c
          have hne_i : P_row r.succ ≠ i_odd := by
            intro h
            have heq : P_row r.succ = P_row 0 := by simpa [P_row] using h
            exact Fin.succ_ne_zero r (P_row.injective heq)
          simp only [B', Matrix.submatrix_apply, id_eq, Matrix.mul_apply, E, Matrix.of_apply,
            hne_i, ↓reduceIte]
          rw [Finset.sum_eq_single (P_row r.succ) (fun k _ hk => by simp [Ne.symm hk])
            (fun h => (h (Finset.mem_univ _)).elim)]
          simp
        have hminor_eq : HasEquitableRowSigning (B'.submatrix Fin.succ Fin.succ) := by
          rw [hminor_sub]
          exact equitableRowSigning_submatrix hB _ _ (P_row.injective.comp (Fin.succ_injective n))
        have hminor_det := ih n (Nat.lt_succ_self n) (B'.submatrix Fin.succ Fin.succ) hminor_eq
        have hpm_minor := (mem_pm_one_zero_iff _).mp hminor_det
        have hpm_E : E.det = 1 ∨ E.det = -1 := by rw [hE_det]; exact hε_pm i_odd hi_odd_S
        have hpm_sign : (P_row.sign : ℤ) = 1 ∨ (P_row.sign : ℤ) = -1 := by
          rcases Int.units_eq_one_or P_row.sign with h | h <;> simp [h]
        rw [mem_pm_one_zero_iff]
        rcases hpm_sign with hs | hs <;> rcases hpm_E with hE1 | hE1 <;>
          rcases hsum_0_pm with h01 | h01 <;> rcases hpm_minor with hm1 | hm1 | hm1
        all_goals
          (have hEq : (P_row.sign : ℤ) * (E.det * B.det) =
              (∑ i ∈ S, ε i * B i 0) * (B'.submatrix Fin.succ Fin.succ).det :=
            hB'_det.symm.trans hB'_expand
           rw [hs, hE1, h01, hm1] at hEq
           omega)

private lemma isTotallyUnimodular_of_equitableRowSigning {R C : Type*}
    {M : Matrix R C ℤ} (hM : HasEquitableRowSigning M) : IsTotallyUnimodular M := by
  intro k r c
  by_cases hr : Function.Injective r
  · exact isTotallyUnimodular_of_equitableRowSigning_square k (M.submatrix r c)
      (equitableRowSigning_submatrix hM r c hr)
  · rw [Function.Injective] at hr
    push Not at hr
    obtain ⟨i₁, i₂, heq, hne⟩ := hr
    have hrow : (M.submatrix r c) i₁ = (M.submatrix r c) i₂ := by
      ext j; simp [Matrix.submatrix_apply, heq]
    have h0 := Matrix.det_zero_of_row_eq hne hrow
    simp [h0]

/-- Row-augmented matrix `[M; I_C] : Matrix (R ⊕ C) C ℤ`. -/
def augmentId {R C : Type*} [DecidableEq C] (M : Matrix R C ℤ) : Matrix (R ⊕ C) C ℤ :=
  Matrix.of fun r c => match r with
    | Sum.inl r₀ => M r₀ c
    | Sum.inr c₀ => if c₀ = c then 1 else 0

private lemma isTotallyUnimodular_augmentId {R C : Type*} [DecidableEq C]
    {M : Matrix R C ℤ} (hM : IsTotallyUnimodular M) :
    IsTotallyUnimodular (augmentId M) := by
  intro k
  induction k with
  | zero => intro r c; simp
  | succ n ih =>
    intro r c
    by_cases hex : ∃ i : Fin (n + 1), ∃ c₀ : C, r i = Sum.inr c₀
    · obtain ⟨i₀, c₀, hi₀⟩ := hex
      by_cases hex_col : ∃ j₀ : Fin (n + 1), c j₀ = c₀
      · obtain ⟨j₀, hj₀⟩ := hex_col
        let P_row := Equiv.swap (0 : Fin (n + 1)) i₀
        let P_col := Equiv.swap (0 : Fin (n + 1)) j₀
        let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
          ((augmentId M).submatrix r c).submatrix P_row P_col
        have hB_det : B.det = (P_row.sign : ℤ) * (P_col.sign : ℤ) *
            ((augmentId M).submatrix r c).det := by
          rw [← Matrix.det_transpose B,
            show Bᵀ =
              (((augmentId M).submatrix r c).submatrix id P_col)ᵀ.submatrix id P_row from rfl,
            Matrix.det_permute', Matrix.det_transpose, Matrix.det_permute']
          simp [mul_assoc]
        by_cases hdup : ∃ j₁ : Fin (n + 1), j₁ ≠ j₀ ∧ c j₁ = c₀
        · obtain ⟨j₁, hj₁_ne, hj₁_eq⟩ := hdup
          have hcol_eq : ∀ k : Fin (n + 1),
              ((augmentId M).submatrix r c) k j₀ = ((augmentId M).submatrix r c) k j₁ := by
            intro k; simp [Matrix.submatrix_apply, hj₀, hj₁_eq]
          have h0 := Matrix.det_zero_of_column_eq hj₁_ne.symm hcol_eq
          simp [h0]
        · push Not at hdup
          have hB_row0 : ∀ j : Fin (n + 1), B 0 j = if j = 0 then 1 else 0 := by
            intro j
            simp only [B, Matrix.submatrix_apply, P_row, Equiv.swap_apply_left, hi₀, augmentId,
              Matrix.of_apply]
            by_cases hj : j = 0
            · subst hj; simp [P_col, hj₀]
            · have hne_j0 : P_col j ≠ j₀ := fun h => hj (P_col.injective (by simpa [P_col] using h))
              have hne_c0 : c (P_col j) ≠ c₀ := fun h => hdup (P_col j) hne_j0 h
              simp [hj, Ne.symm hne_c0]
          have hB_exp : B.det = (B.submatrix Fin.succ Fin.succ).det := by
            rw [Matrix.det_succ_row_zero]
            rw [Finset.sum_eq_single 0 (fun j _ hj => by
                rw [hB_row0 j, ite_eq_right_iff.mpr (fun h => absurd h hj), mul_zero, zero_mul])
              (fun h => (h (Finset.mem_univ _)).elim)]
            simp [hB_row0 0]
          have hminor_det : (B.submatrix Fin.succ Fin.succ).det ∈ ({-1, 0, 1} : Set ℤ) := by
            have hsub : B.submatrix Fin.succ Fin.succ =
                (augmentId M).submatrix
                  (fun i => r (P_row i.succ)) (fun j => c (P_col j.succ)) := by
              ext a b; rfl
            rw [hsub]
            exact ih _ _
          have hs1 : (P_row.sign : ℤ) = 1 ∨ (P_row.sign : ℤ) = -1 := by
            rcases Int.units_eq_one_or P_row.sign with h | h <;> simp [h]
          have hs2 : (P_col.sign : ℤ) = 1 ∨ (P_col.sign : ℤ) = -1 := by
            rcases Int.units_eq_one_or P_col.sign with h | h <;> simp [h]
          have hpm := (mem_pm_one_zero_iff _).mp hminor_det
          rw [mem_pm_one_zero_iff]
          rcases hs1 with hs1 | hs1 <;> rcases hs2 with hs2 | hs2 <;> rcases hpm with hm | hm | hm
          all_goals
            (rw [hB_exp] at hB_det
             rw [hs1, hs2, hm] at hB_det
             omega)
      · push Not at hex_col
        have hrow0 : ((augmentId M).submatrix r c) i₀ = 0 := by
          ext j
          simp only [Matrix.submatrix_apply, hi₀, augmentId, Matrix.of_apply, Pi.zero_apply]
          exact ite_eq_right_iff.mpr (fun h => absurd h.symm (hex_col j))
        have h0 := Matrix.det_eq_zero_of_row_eq_zero i₀ (fun j => congrFun hrow0 j)
        simp [h0]
    · push Not at hex
      have hexL : ∀ i : Fin (n + 1), ∃ r₀ : R, r i = Sum.inl r₀ := fun i => by
        cases hri : r i with
        | inl r₀ => exact ⟨r₀, rfl⟩
        | inr c₀ => exact (hex i c₀ hri).elim
      choose rL hrL using hexL
      have hsub : (augmentId M).submatrix r c = M.submatrix rL c := by
        ext i j; simp [Matrix.submatrix_apply, hrL i, augmentId]
      rw [hsub]
      exact hM (n + 1) rL c

private lemma exists_nonsingular_row_subset_box {ι C : Type*} [Finite ι] [Fintype C]
    (row : ι → C → ℝ)
    (hker : ∀ d : C → ℝ, (∀ i : ι, ∑ c : C, row i c * d c = 0) → d = 0) :
    ∃ f : Fin (Fintype.card C) → ι,
      (Matrix.of fun k j => row (f k) ((Fintype.equivFin C).symm j)).det ≠ 0 := by
  classical
  let _instFinI : Fintype ι := Fintype.ofFinite ι
  let W : Submodule ℝ (C → ℝ) := Submodule.span ℝ (Set.range row)
  have hspan : W = ⊤ := by
    by_contra hne
    have hv_ex : ∃ v₀ : C → ℝ, v₀ ∉ W := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨v₀, hv₀⟩ := hv_ex
    have : Nontrivial ((C → ℝ) ⧸ W) :=
      ⟨⟨0, Submodule.Quotient.mk v₀, fun h => hv₀ ((Submodule.Quotient.mk_eq_zero W).mp h.symm)⟩⟩
    let bQ := Module.Basis.ofVectorSpace ℝ ((C → ℝ) ⧸ W)
    have hb_ne : Nonempty (Module.Basis.ofVectorSpaceIndex ℝ ((C → ℝ) ⧸ W)) := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      obtain ⟨x, y, hxy⟩ := exists_pair_ne ((C → ℝ) ⧸ W)
      have h0 : ∀ z : (C → ℝ) ⧸ W, z = 0 := fun z => by
        rw [← bQ.sum_repr z]
        simp
      exact hxy ((h0 x).trans (h0 y).symm)
    obtain ⟨idx₀⟩ := hb_ne
    let φ : ((C → ℝ) ⧸ W) →ₗ[ℝ] ℝ := bQ.coord idx₀
    let ψ : (C → ℝ) →ₗ[ℝ] ℝ := φ.comp W.mkQ
    let d : C → ℝ := fun c => ψ (Pi.single c 1)
    have hψ_eq : ∀ v : C → ℝ, ψ v = ∑ c : C, v c * d c := by
      intro v
      have hv : v = ∑ c : C, v c • Pi.single c (1 : ℝ) := by
        ext c'; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => by simp [d]
    have hd0 : d = 0 := by
      apply hker
      intro i
      rw [← hψ_eq (row i)]
      have hmem : row i ∈ W := Submodule.subset_span ⟨i, rfl⟩
      simp [ψ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hmem]
    have hψ0 : ψ = 0 := LinearMap.ext fun v => by rw [hψ_eq, hd0]; simp
    let q₀ : (C → ℝ) ⧸ W := bQ idx₀
    have hb_one : ψ (Quotient.out q₀) = 1 := by
      have hmk : W.mkQ (Quotient.out q₀) = q₀ := Quotient.out_eq q₀
      simp [ψ, φ, hmk, q₀]
    rw [hψ0, LinearMap.zero_apply] at hb_one
    norm_num at hb_one
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ (Set.range row)
  have ht_top : Submodule.span ℝ (Set.range ((↑) : t → C → ℝ)) = ⊤ := by
    rw [Subtype.range_coe, ht_span]; exact hspan
  let b : Module.Basis t ℝ (C → ℝ) := Module.Basis.mk ht_li (le_of_eq ht_top.symm)
  have ht_fin : Set.Finite t := (Set.finite_range row).subset ht_sub
  let _instFin : Fintype t := ht_fin.fintype
  have hcard : Fintype.card t = Fintype.card C := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 : Module.finrank ℝ (C → ℝ) = Fintype.card C := Module.finrank_pi ℝ
    linarith
  let et : Fin (Fintype.card C) ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ k : Fin (Fintype.card C), ∃ i : ι, row i = (et k).1 := fun k => ht_sub (et k).2
  choose f hf using hpre
  refine ⟨f, ?_⟩
  let e := (Fintype.equivFin C).symm
  let B : Matrix (Fin (Fintype.card C)) (Fin (Fintype.card C)) ℝ :=
    Matrix.of fun k j => row (f k) (e j)
  intro hdet0
  let C_inv : Matrix (Fin (Fintype.card C)) (Fin (Fintype.card C)) ℝ :=
    Matrix.of fun j k => (b.repr (Pi.single (e j) (1 : ℝ))) (et k)
  have hCB : C_inv * B = 1 := by
    ext j l
    simp only [Matrix.mul_apply, C_inv, B, Matrix.of_apply, Matrix.one_apply]
    have hsum_single : ∑ k : Fin (Fintype.card C),
        (b.repr (Pi.single (e j) (1 : ℝ)) (et k)) • (et k).1 = Pi.single (e j) (1 : ℝ) := by
      calc ∑ k : Fin (Fintype.card C), (b.repr (Pi.single (e j) (1 : ℝ)) (et k)) • (et k).1
          = ∑ x : t, (b.repr (Pi.single (e j) (1 : ℝ)) x) • (x : C → ℝ) :=
              Equiv.sum_comp et (fun x : t => (b.repr (Pi.single (e j) (1 : ℝ)) x) • (x : C → ℝ))
        _ = ∑ x : t, (b.repr (Pi.single (e j) (1 : ℝ)) x) • b x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              simp [b, Module.Basis.coe_mk]
        _ = Pi.single (e j) (1 : ℝ) := b.sum_repr _
    have hval := congrFun hsum_single (e l)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      e.injective.eq_iff] at hval
    calc ∑ k : Fin (Fintype.card C), b.repr (Pi.single (e j) 1) (et k) * row (f k) (e l)
        = ∑ k : Fin (Fintype.card C), b.repr (Pi.single (e j) 1) (et k) * (et k).1 (e l) := by
            refine Finset.sum_congr rfl fun k _ => by rw [hf k]
      _ = (if l = j then (1 : ℝ) else 0) := hval
      _ = (if j = l then (1 : ℝ) else 0) := by simp [eq_comm]
  have hmul_det : C_inv.det * B.det = 1 := by
    rw [← Matrix.det_mul, hCB, Matrix.det_one]
  rw [hdet0, mul_zero] at hmul_det
  norm_num at hmul_det

private lemma tu_box_polytope_exists_int_min {R C : Type*} [Finite R] [Fintype C]
    {M : Matrix R C ℤ} (hM : IsTotallyUnimodular M) (l u : C → ℤ) (L U : R → ℤ)
    (w : C → ℝ) (hne : (BoxPoly M l u L U).Nonempty) :
    ∃ z : C → ℤ,
      (fun c => (z c : ℝ)) ∈ BoxPoly M l u L U ∧
      ∀ x ∈ BoxPoly M l u L U, ∑ c : C, w c * (z c : ℝ) ≤ ∑ c : C, w c * x c := by
  classical
  let _instFinR : Fintype R := Fintype.ofFinite R
  obtain ⟨xStar, hxStarP, hxStar_min, hker_tight⟩ :=
    boxPoly_exists_min_trivial_tight_kernel M l u L U w hne
  let tightBox := Finset.univ.filter fun c : C => xStar c = (l c : ℝ) ∨ xStar c = (u c : ℝ)
  let tightRow := Finset.univ.filter fun r : R =>
    ∑ c : C, (M r c : ℝ) * xStar c = (L r : ℝ) ∨
    ∑ c : C, (M r c : ℝ) * xStar c = (U r : ℝ)
  let tightIdx := ((C ⊕ C) ⊕ (R ⊕ R))
  let tight : Finset tightIdx := Finset.univ.filter fun α => match α with
    | Sum.inl (Sum.inl c) => xStar c = (l c : ℝ)
    | Sum.inl (Sum.inr c) => xStar c = (u c : ℝ)
    | Sum.inr (Sum.inl r) => ∑ c : C, (M r c : ℝ) * xStar c = (L r : ℝ)
    | Sum.inr (Sum.inr r) => ∑ c : C, (M r c : ℝ) * xStar c = (U r : ℝ)
  let tSub := { α : tightIdx // α ∈ tight }
  let rowMap : tSub → R ⊕ C
    | ⟨Sum.inl (Sum.inl c), _⟩ => Sum.inr c
    | ⟨Sum.inl (Sum.inr c), _⟩ => Sum.inr c
    | ⟨Sum.inr (Sum.inl r), _⟩ => Sum.inl r
    | ⟨Sum.inr (Sum.inr r), _⟩ => Sum.inl r
  let rhsInt : tSub → ℤ
    | ⟨Sum.inl (Sum.inl c), _⟩ => l c
    | ⟨Sum.inl (Sum.inr c), _⟩ => u c
    | ⟨Sum.inr (Sum.inl r), _⟩ => L r
    | ⟨Sum.inr (Sum.inr r), _⟩ => U r
  have htight_eq : ∀ i : tSub,
      ∑ c : C, ((augmentId M (rowMap i) c : ℤ) : ℝ) * xStar c = (rhsInt i : ℝ) := by
    rintro ⟨((c₀ | c₀) | (r₀ | r₀)), hi⟩
    · have h : xStar c₀ = (l c₀ : ℝ) := by simpa [tight] using hi
      simp [rowMap, rhsInt, augmentId, Finset.sum_ite_eq, h]
    · have h : xStar c₀ = (u c₀ : ℝ) := by simpa [tight] using hi
      simp [rowMap, rhsInt, augmentId, Finset.sum_ite_eq, h]
    · have h : ∑ c : C, (M r₀ c : ℝ) * xStar c = (L r₀ : ℝ) := by simpa [tight] using hi
      simpa [rowMap, rhsInt, augmentId] using h
    · have h : ∑ c : C, (M r₀ c : ℝ) * xStar c = (U r₀ : ℝ) := by simpa [tight] using hi
      simpa [rowMap, rhsInt, augmentId] using h
  have hrow_ker : ∀ d : C → ℝ,
      (∀ i : tSub, ∑ c : C, ((augmentId M (rowMap i) c : ℤ) : ℝ) * d c = 0) → d = 0 := by
    intro d hd
    apply hker_tight
    · intro c hc
      rcases hc with hl | hu
      · have hi := hd ⟨Sum.inl (Sum.inl c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
        simpa [rowMap, augmentId] using hi
      · have hi := hd ⟨Sum.inl (Sum.inr c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
        simpa [rowMap, augmentId] using hi
    · intro r hr
      rcases hr with hL | hU
      · have hi := hd ⟨Sum.inr (Sum.inl r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩
        simpa [rowMap, augmentId] using hi
      · have hi := hd ⟨Sum.inr (Sum.inr r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩⟩
        simpa [rowMap, augmentId] using hi
  obtain ⟨f, hdet_real_ne⟩ := exists_nonsingular_row_subset_box
    (fun (i : tSub) (c : C) => ((augmentId M (rowMap i) c : ℤ) : ℝ)) hrow_ker
  let e : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  let B_int : Matrix (Fin (Fintype.card C)) (Fin (Fintype.card C)) ℤ :=
    (augmentId M).submatrix (rowMap ∘ f) e
  have hB_map : B_int.map (Int.cast : ℤ → ℝ) =
      Matrix.of (fun k j => ((augmentId M (rowMap (f k)) (e j) : ℤ) : ℝ)) := by
    ext k j; simp [B_int]
  have hdet_int_ne : B_int.det ≠ 0 := by
    intro h0
    apply hdet_real_ne
    rw [← hB_map]
    change ((Int.castRingHom ℝ).mapMatrix B_int).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  have hdet_tu : B_int.det ∈ ({-1, 0, 1} : Set ℤ) := isTotallyUnimodular_augmentId hM _ _ _
  have hdet_pm : B_int.det = -1 ∨ B_int.det = 1 := by
    have := (mem_pm_one_zero_iff B_int.det).mp hdet_tu
    tauto
  let b_int : Fin (Fintype.card C) → ℤ := fun k => rhsInt (f k)
  let z_fin : Fin (Fintype.card C) → ℤ := fun j =>
    B_int.det * ∑ k : Fin (Fintype.card C), B_int.adjugate j k * b_int k
  have hxStar_eq_z : ∀ j : Fin (Fintype.card C), xStar (e j) = (z_fin j : ℝ) := by
    intro j
    have hBx : ∀ k : Fin (Fintype.card C),
        ∑ l : Fin (Fintype.card C), (B_int k l : ℝ) * xStar (e l) = (b_int k : ℝ) := by
      intro k
      have h1 := htight_eq (f k)
      rw [← Equiv.sum_comp e] at h1
      simpa [B_int, b_int] using h1
    have hmul : (B_int.det : ℝ) * xStar (e j) =
        ∑ k : Fin (Fintype.card C), (B_int.adjugate j k : ℝ) * (b_int k : ℝ) := by
      have hadjR : ∀ l, ∑ k, (B_int.adjugate j k : ℝ) * (B_int k l : ℝ) =
          if j = l then (B_int.det : ℝ) else 0 := fun l => by
        have hadj := congrFun (congrFun (Matrix.adjugate_mul B_int) j) l
        have hcast := congrArg (Int.cast : ℤ → ℝ) hadj
        simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using hcast
      calc (B_int.det : ℝ) * xStar (e j)
          = ∑ l : Fin (Fintype.card C), (if j = l then (B_int.det : ℝ) else 0) * xStar (e l) := by
              rw [Finset.sum_eq_single j (fun l _ hl => by simp [Ne.symm hl])
                (fun h => absurd (Finset.mem_univ j) h)]
              simp
        _ = ∑ l : Fin (Fintype.card C),
              (∑ k : Fin (Fintype.card C),
                (B_int.adjugate j k : ℝ) * (B_int k l : ℝ)) * xStar (e l) := by
              refine Finset.sum_congr rfl fun l _ => by rw [hadjR l]
        _ = ∑ k : Fin (Fintype.card C), (B_int.adjugate j k : ℝ) *
              (∑ l : Fin (Fintype.card C), (B_int k l : ℝ) * xStar (e l)) := by
              simp_rw [Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
        _ = ∑ k : Fin (Fintype.card C), (B_int.adjugate j k : ℝ) * (b_int k : ℝ) := by
              refine Finset.sum_congr rfl fun k _ => by rw [hBx k]
    have hsq : (B_int.det : ℝ) * (B_int.det : ℝ) = 1 := by
      rcases hdet_pm with h | h <;> rw [h] <;> norm_num
    calc xStar (e j)
        = (B_int.det : ℝ) * ((B_int.det : ℝ) * xStar (e j)) := by
            rw [← mul_assoc, hsq, one_mul]
      _ = (B_int.det : ℝ) * ∑ k, (B_int.adjugate j k : ℝ) * (b_int k : ℝ) := by rw [hmul]
      _ = (z_fin j : ℝ) := by simp [z_fin]
  let z : C → ℤ := fun c => z_fin (e.symm c)
  have hfun_eq : (fun c => (z c : ℝ)) = xStar := by
    funext c; simpa [z] using (hxStar_eq_z (e.symm c)).symm
  refine ⟨z, hfun_eq ▸ hxStarP, fun x hx => ?_⟩
  simp_rw [congrFun hfun_eq]
  exact hxStar_min x hx

end StandaloneBoxTU

section CrossingSignedCut

/-- Two subsets `X, Y : Finset V` cross if all four regions `X ∩ Y`, `X \ Y`, `Y \ X`, and
`V \ (X ∪ Y)` are nonempty. -/
def Crosses {V : Type*} [Fintype V] [DecidableEq V] (X Y : Finset V) : Prop :=
  (X ∩ Y).Nonempty ∧ (X \ Y).Nonempty ∧ (Y \ X).Nonempty ∧ (Finset.univ \ (X ∪ Y)).Nonempty

/-- A family `ℱ` is crossing-closed if whenever `X, Y ∈ ℱ` cross, both `X ∩ Y` and `X ∪ Y`
belong to `ℱ`. -/
def IsCrossingFamily {V : Type*} [Fintype V] [DecidableEq V] (ℱ : Finset (Finset V)) : Prop :=
  ∀ X ∈ ℱ, ∀ Y ∈ ℱ, Crosses X Y → X ∩ Y ∈ ℱ ∧ X ∪ Y ∈ ℱ

/-- A family `ℒ` is cross-free (laminar up to complementation) if no two members cross. -/
def IsCrossFree {V : Type*} [Fintype V] [DecidableEq V] (ℒ : Finset (Finset V)) : Prop :=
  ∀ X ∈ ℒ, ∀ Y ∈ ℒ, ¬ Crosses X Y

/-- Signed cut incidence row of vertex subset `X` on arc `a`
(`+1` out, `-1` in, `0` internal/external). -/
def signedCut {V A : Type*} [DecidableEq V] (arc : A → V × V) (X : Finset V) (a : A) : ℤ :=
  (if (arc a).1 ∈ X then 1 else 0) - (if (arc a).2 ∈ X then 1 else 0)

/-- Signed-cut matrix for a family `ℱ : Finset (Finset V)`. -/
def signedCutMatrix {V A : Type*} [DecidableEq V] (ℱ : Finset (Finset V))
    (arc : A → V × V) : Matrix ↥ℱ A ℤ :=
  Matrix.of fun X a => signedCut arc X.1 a

private lemma signedCut_add_inter_union {V A : Type*} [DecidableEq V]
    (arc : A → V × V) (X Y : Finset V) (a : A) :
    signedCut arc X a + signedCut arc Y a =
      signedCut arc (X ∩ Y) a + signedCut arc (X ∪ Y) a := by
  simp only [signedCut, Finset.mem_inter, Finset.mem_union]
  by_cases h1 : (arc a).1 ∈ X <;> by_cases h2 : (arc a).1 ∈ Y <;>
    by_cases h3 : (arc a).2 ∈ X <;> by_cases h4 : (arc a).2 ∈ Y <;>
    simp [h1, h2, h3, h4]

private lemma signedCut_compl {V A : Type*} [Fintype V] [DecidableEq V]
    (arc : A → V × V) (X : Finset V) (a : A) :
    signedCut arc (Finset.univ \ X) a = -signedCut arc X a := by
  simp only [signedCut, Finset.mem_sdiff, Finset.mem_univ, true_and]
  by_cases h1 : (arc a).1 ∈ X <;> by_cases h2 : (arc a).2 ∈ X <;> simp [h1, h2]

private lemma crosses_symm {V : Type*} [Fintype V] [DecidableEq V] {X Y : Finset V}
    (h : Crosses X Y) : Crosses Y X := by
  refine ⟨?_, h.2.2.1, h.2.1, ?_⟩
  · simpa [Finset.inter_comm] using h.1
  · simpa [Finset.union_comm] using h.2.2.2

private lemma crosses_inter_imp {V : Type*} [Fintype V] [DecidableEq V] {T Z X : Finset V}
    (hZX : Crosses Z X) (hnoTX : ¬ Crosses T X) (hT : Crosses T (Z ∩ X)) :
    Crosses T Z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hT.1
    simp only [Finset.mem_inter] at hv
    exact ⟨v, Finset.mem_inter.mpr ⟨hv.1, hv.2.1⟩⟩
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    apply hnoTX
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hT.1
      simp only [Finset.mem_inter] at hv
      exact ⟨v, Finset.mem_inter.mpr ⟨hv.1, hv.2.2⟩⟩
    · obtain ⟨v, hv⟩ := hT.2.1
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hv
      exact ⟨v, Finset.mem_sdiff.mpr ⟨hv.1, fun hvX => hv.2 ⟨hemp hv.1, hvX⟩⟩⟩
    · obtain ⟨v, hv⟩ := hT.2.2.1
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hv
      exact ⟨v, Finset.mem_sdiff.mpr ⟨hv.1.2, hv.2⟩⟩
    · obtain ⟨v, hv⟩ := hZX.2.2.2
      simp only [Finset.mem_sdiff, Finset.mem_union] at hv
      exact ⟨v, Finset.mem_sdiff.mpr ⟨hv.1, fun huv => hv.2 (by
        rcases Finset.mem_union.mp huv with hvT | hvX
        · exact Or.inl (hemp hvT)
        · exact Or.inr hvX)⟩⟩
  · obtain ⟨v, hv⟩ := hT.2.2.1
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hv
    exact ⟨v, Finset.mem_sdiff.mpr ⟨hv.1.1, hv.2⟩⟩
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hTZ_univ : ∀ v : V, v ∈ T ∨ v ∈ Z := fun v =>
      Finset.mem_union.mp (hemp (Finset.mem_univ v))
    apply hnoTX
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hT.1
      simp only [Finset.mem_inter] at hv
      exact ⟨v, Finset.mem_inter.mpr ⟨hv.1, hv.2.2⟩⟩
    · by_contra hemp_TX
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp_TX
      obtain ⟨v, hv⟩ := hZX.2.2.2
      simp only [Finset.mem_sdiff, Finset.mem_union] at hv
      rcases hTZ_univ v with hvT | hvZ
      · exact hv.2 (Or.inr (hemp_TX hvT))
      · exact hv.2 (Or.inl hvZ)
    · obtain ⟨v, hv⟩ := hT.2.2.1
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hv
      exact ⟨v, Finset.mem_sdiff.mpr ⟨hv.1.2, hv.2⟩⟩
    · obtain ⟨v, hv⟩ := hT.2.2.2
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hv
      refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun huv => hv.2 ?_⟩⟩
      rcases Finset.mem_union.mp huv with hvT | hvX
      · exact Or.inl hvT
      · have hvZ : v ∈ Z := (hTZ_univ v).resolve_left fun hT' => hv.2 (Or.inl hT')
        exact Or.inr ⟨hvZ, hvX⟩

private lemma crosses_compl_left_iff {V : Type*} [Fintype V] [DecidableEq V] (X Y : Finset V) :
    Crosses (Finset.univ \ X) Y ↔ Crosses X Y := by
  have h1 : (Finset.univ \ X) ∩ Y = Y \ X := by
    ext v; simp [Finset.mem_inter, Finset.mem_sdiff]; tauto
  have h2 : (Finset.univ \ X) \ Y = Finset.univ \ (X ∪ Y) := by
    ext v; simp [Finset.mem_sdiff, Finset.mem_union]
  have h3 : Y \ (Finset.univ \ X) = X ∩ Y := by
    ext v; simp [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have h4 : Finset.univ \ ((Finset.univ \ X) ∪ Y) = X \ Y := by
    ext v; simp [Finset.mem_sdiff, Finset.mem_union]
  simp only [Crosses, h1, h2, h3, h4]
  tauto

private lemma crosses_compl_right_iff {V : Type*} [Fintype V] [DecidableEq V] (X Y : Finset V) :
    Crosses X (Finset.univ \ Y) ↔ Crosses X Y := by
  exact ⟨fun h => crosses_symm ((crosses_compl_left_iff Y X).mp (crosses_symm h)),
    fun h => crosses_symm ((crosses_compl_left_iff Y X).mpr (crosses_symm h))⟩

private lemma crosses_compl_iff {V : Type*} [Fintype V] [DecidableEq V] (X Y : Finset V) :
    Crosses (Finset.univ \ X) (Finset.univ \ Y) ↔ Crosses X Y := by
  have h1 : (Finset.univ \ X) ∩ (Finset.univ \ Y) = Finset.univ \ (X ∪ Y) := by
    ext v; simp [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
  have h2 : (Finset.univ \ X) \ (Finset.univ \ Y) = Y \ X := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]; tauto
  have h3 : (Finset.univ \ Y) \ (Finset.univ \ X) = X \ Y := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]; tauto
  have h4 : Finset.univ \ ((Finset.univ \ X) ∪ (Finset.univ \ Y)) = X ∩ Y := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_inter, not_or, not_not]
  simp only [Crosses, h1, h2, h3, h4]
  tauto

private lemma crosses_union_imp {V : Type*} [Fintype V] [DecidableEq V] {T Z X : Finset V}
    (hZX : Crosses Z X) (hnoTX : ¬ Crosses T X) (hT : Crosses T (Z ∪ X)) :
    Crosses T Z := by
  have hZX' : Crosses (Finset.univ \ Z) (Finset.univ \ X) := (crosses_compl_iff Z X).mpr hZX
  have hnoTX' : ¬ Crosses (Finset.univ \ T) (Finset.univ \ X) := by
    rwa [crosses_compl_iff]
  have hT_eq : (Finset.univ \ Z) ∩ (Finset.univ \ X) = Finset.univ \ (Z ∪ X) := by
    ext v; simp [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
  have hT' : Crosses (Finset.univ \ T) ((Finset.univ \ Z) ∩ (Finset.univ \ X)) := by
    rw [hT_eq]
    exact (crosses_compl_iff T (Z ∪ X)).mpr hT
  exact (crosses_compl_iff T Z).mp (crosses_inter_imp hZX' hnoTX' hT')

private lemma crosses_irrefl {V : Type*} [Fintype V] [DecidableEq V] (X : Finset V) :
    ¬ Crosses X X := fun h => by
  obtain ⟨_, hv⟩ := h.2.1
  simp at hv

private lemma exists_crossFree_span_basis {V A : Type*} [Fintype V] [DecidableEq V] [Finite A]
    (arc : A → V × V) (ℱ : Finset (Finset V)) (hℱ : IsCrossingFamily ℱ) :
    ∃ ℒ : Finset (Finset V), ℒ ⊆ ℱ ∧ IsCrossFree ℒ ∧
      ∀ Z ∈ ℱ, (fun a => (signedCut arc Z a : ℝ)) ∈
        Submodule.span ℝ ((fun X a => (signedCut arc X a : ℝ)) '' (ℒ : Set (Finset V))) := by
  classical
  let _instFinA : Fintype A := Fintype.ofFinite A
  let row : Finset V → A → ℝ := fun X a => (signedCut arc X a : ℝ)
  let cands : Finset (Finset (Finset V)) := ℱ.powerset.filter IsCrossFree
  have hcands_ne : cands.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro X hX; exact (Finset.notMem_empty X hX).elim
  obtain ⟨ℒ, hℒ_mem, hℒ_max⟩ := cands.exists_max_image Finset.card hcands_ne
  rcases Finset.mem_filter.mp hℒ_mem with ⟨hℒ_pow, hℒ_cf⟩
  have hℒ_sub : ℒ ⊆ ℱ := Finset.mem_powerset.mp hℒ_pow
  refine ⟨ℒ, hℒ_sub, hℒ_cf, fun Z hZ => ?_⟩
  by_contra hnot
  let bads : Finset (Finset V) :=
    ℱ.filter fun W => row W ∉ Submodule.span ℝ (row '' (ℒ : Set (Finset V)))
  have hbads_ne : bads.Nonempty := ⟨Z, Finset.mem_filter.mpr ⟨hZ, hnot⟩⟩
  let crossNum : Finset V → ℕ := fun W => (ℒ.filter fun T => Crosses W T).card
  obtain ⟨W, hW_mem, hW_min⟩ := bads.exists_min_image crossNum hbads_ne
  rcases Finset.mem_filter.mp hW_mem with ⟨hWF, hW_not⟩
  have hW_not_L : W ∉ ℒ := fun hm =>
    hW_not (Submodule.subset_span (Set.mem_image_of_mem row hm))
  by_cases hcross : ∃ X ∈ ℒ, Crosses W X
  · obtain ⟨X, hXL, hWX⟩ := hcross
    have hX_in : row X ∈ Submodule.span ℝ (row '' (ℒ : Set (Finset V))) :=
      Submodule.subset_span (Set.mem_image_of_mem row hXL)
    have hXF : X ∈ ℱ := hℒ_sub hXL
    obtain ⟨hinter_F, hunion_F⟩ := hℱ W hWF X hXF hWX
    have hsum_row : row W + row X = row (W ∩ X) + row (W ∪ X) := by
      ext a
      simp only [Pi.add_apply, row]
      exact_mod_cast signedCut_add_inter_union arc W X a
    have hW_eq : row W = row (W ∩ X) + row (W ∪ X) - row X := eq_sub_of_add_eq hsum_row
    have hone_not : row (W ∩ X) ∉ Submodule.span ℝ (row '' (ℒ : Set (Finset V))) ∨
        row (W ∪ X) ∉ Submodule.span ℝ (row '' (ℒ : Set (Finset V))) := by
      by_contra hboth
      push Not at hboth
      apply hW_not
      rw [hW_eq]
      exact Submodule.sub_mem _ (Submodule.add_mem _ hboth.1 hboth.2) hX_in
    have hsub_inter : (ℒ.filter fun T => Crosses (W ∩ X) T) ⊂ (ℒ.filter fun T => Crosses W T) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨X, Finset.mem_filter.mpr ⟨hXL, hWX⟩, fun hm => ?_⟩
        have h1 : Crosses X (W ∩ X) := crosses_symm (Finset.mem_filter.mp hm).2
        obtain ⟨_, hv⟩ := h1.2.2.1
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hv
        exact hv.2 hv.1.2
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTL, hT_cr⟩
        refine Finset.mem_filter.mpr ⟨hTL, ?_⟩
        have hnoTX : ¬ Crosses T X := hℒ_cf T hTL X hXL
        exact crosses_symm (crosses_inter_imp hWX hnoTX (crosses_symm hT_cr))
    have hsub_union : (ℒ.filter fun T => Crosses (W ∪ X) T) ⊂ (ℒ.filter fun T => Crosses W T) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨X, Finset.mem_filter.mpr ⟨hXL, hWX⟩, fun hm => ?_⟩
        have h1 : Crosses (W ∪ X) X := (Finset.mem_filter.mp hm).2
        obtain ⟨_, hv⟩ := h1.2.2.1
        simp only [Finset.mem_sdiff, Finset.mem_union] at hv
        exact hv.2 (Or.inr hv.1)
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTL, hT_cr⟩
        refine Finset.mem_filter.mpr ⟨hTL, ?_⟩
        have hnoTX : ¬ Crosses T X := hℒ_cf T hTL X hXL
        exact crosses_symm (crosses_union_imp hWX hnoTX (crosses_symm hT_cr))
    rcases hone_not with hbad1 | hbad2
    · have hle := hW_min (W ∩ X) (Finset.mem_filter.mpr ⟨hinter_F, hbad1⟩)
      have hlt : crossNum (W ∩ X) < crossNum W := Finset.card_lt_card hsub_inter
      omega
    · have hle := hW_min (W ∪ X) (Finset.mem_filter.mpr ⟨hunion_F, hbad2⟩)
      have hlt : crossNum (W ∪ X) < crossNum W := Finset.card_lt_card hsub_union
      omega
  · push Not at hcross
    let ℒ' := insert W ℒ
    have hℒ'_cf : IsCrossFree ℒ' := by
      intro X hX Y hY
      simp only [ℒ', Finset.mem_insert] at hX hY
      rcases hX with rfl | hX <;> rcases hY with rfl | hY
      · exact crosses_irrefl _
      · exact hcross Y hY
      · exact fun h => hcross X hX (crosses_symm h)
      · exact hℒ_cf X hX Y hY
    have hℒ'_cand : ℒ' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hWF hℒ_sub), hℒ'_cf⟩
    have hle := hℒ_max ℒ' hℒ'_cand
    rw [Finset.card_insert_of_notMem hW_not_L] at hle
    omega

private lemma crossFree_signedCut_equitableRowSigning {V A : Type*} [Fintype V] [DecidableEq V]
    (ℒ : Finset (Finset V)) (hℒ : IsCrossFree ℒ) (arc : A → V × V) :
    HasEquitableRowSigning (signedCutMatrix ℒ arc) := by
  classical
  intro S
  by_cases hempV : IsEmpty V
  · refine ⟨fun _ => 1, fun _ _ => Or.inl rfl, fun a => ?_⟩
    exact (hempV.false (arc a).1).elim
  rw [not_isEmpty_iff] at hempV
  obtain ⟨r₀⟩ := hempV
  let S_sets : Finset (Finset V) := S.image Subtype.val
  let S_pair : Finset (Finset V) := S_sets.filter fun X => Finset.univ \ X ∈ S_sets
  let S_rem : Finset (Finset V) := S_sets \ S_pair
  let rep : Finset V → Finset V := fun X => if r₀ ∈ X then Finset.univ \ X else X
  let sgn : Finset V → ℤ := fun X => if r₀ ∈ X then -1 else 1
  have hrep_r0 : ∀ X, r₀ ∉ rep X := fun X => by
    dsimp only [rep]
    split_ifs with hr <;> simp [hr]
  have hcut_rep : ∀ X a, signedCut arc X a = sgn X * signedCut arc (rep X) a := fun X a => by
    dsimp only [rep, sgn]
    split_ifs
    · rw [signedCut_compl]; ring
    · ring
  have hrep_inj : Set.InjOn rep (S_rem : Set (Finset V)) := by
    intro X hX Y hY heq
    have hXS : X ∈ S_sets := (Finset.mem_sdiff.mp hX).1
    have hYS : Y ∈ S_sets := (Finset.mem_sdiff.mp hY).1
    have hXc : Finset.univ \ X ∉ S_sets := fun hm =>
      (Finset.mem_sdiff.mp hX).2 (Finset.mem_filter.mpr ⟨hXS, hm⟩)
    dsimp only [rep] at heq
    split_ifs at heq with hrx hry
    · ext v
      have := congrArg (fun Z : Finset V => v ∈ Z) heq
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
      tauto
    · exfalso
      rw [← heq] at hYS
      exact hXc hYS
    · exfalso
      have hYc : Finset.univ \ Y ∉ S_sets := fun hm =>
        (Finset.mem_sdiff.mp hY).2 (Finset.mem_filter.mpr ⟨hYS, hm⟩)
      have heq' : Finset.univ \ Y = X := by
        rw [← heq]
      rw [heq'] at hYc
      exact hYc hXS
    · exact heq
  let 𝒯 : Finset (Finset V) := S_rem.image rep
  have h𝒯_lam : ∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, T₁ ⊆ T₂ ∨ T₂ ⊆ T₁ ∨ Disjoint T₁ T₂ := by
    intro T₁ h1 T₂ h2
    obtain ⟨X, hXS, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨Y, hYS, rfl⟩ := Finset.mem_image.mp h2
    have hXL : X ∈ ℒ := by
      have h1' := (Finset.mem_sdiff.mp hXS).1
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1'
      exact x.2
    have hYL : Y ∈ ℒ := by
      have h2' := (Finset.mem_sdiff.mp hYS).1
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h2'
      exact y.2
    have hno_cr : ¬ Crosses (rep X) (rep Y) := by
      intro hcr
      apply hℒ X hXL Y hYL
      dsimp only [rep] at hcr
      split_ifs at hcr
      · exact (crosses_compl_iff X Y).mp hcr
      · exact (crosses_compl_left_iff X Y).mp hcr
      · exact (crosses_compl_right_iff X Y).mp hcr
      · exact hcr
    by_cases h12 : (rep X ∩ rep Y).Nonempty
    · by_cases hXY : (rep X \ rep Y).Nonempty
      · by_cases hYX : (rep Y \ rep X).Nonempty
        · exfalso
          apply hno_cr
          refine ⟨h12, hXY, hYX, ⟨r₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r₀, ?_⟩⟩⟩
          simp [hrep_r0 X, hrep_r0 Y]
        · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hYX
          exact Or.inr (Or.inl hYX)
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hXY
        exact Or.inl hXY
    · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at h12
      exact Or.inr (Or.inr h12)
  let depth : Finset V → ℕ := fun T => (𝒯.filter fun U => T ⊂ U).card
  let σ : Finset V → ℤ := fun T => if depth T % 2 = 0 then 1 else -1
  let εFun : Finset V → ℤ := fun X => if X ∈ S_pair then 1 else sgn X * σ (rep X)
  refine ⟨fun X => εFun X.1, fun X _ => ?_, fun a => ?_⟩
  · dsimp only [εFun]
    split_ifs
    · exact Or.inl rfl
    · have hs : sgn X.1 = 1 ∨ sgn X.1 = -1 := by dsimp only [sgn]; split_ifs <;> simp
      have hσ : σ (rep X.1) = 1 ∨ σ (rep X.1) = -1 := by dsimp only [σ]; split_ifs <;> simp
      rcases hs with h1 | h1 <;> rcases hσ with h2 | h2 <;> rw [h1, h2] <;> simp
  · have hrew : (∑ X ∈ S, εFun X.1 * signedCutMatrix ℒ arc X a) =
        ∑ X ∈ S_sets, εFun X * signedCut arc X a := by
      have hinj : Function.Injective (Subtype.val : ↥ℒ → Finset V) := Subtype.val_injective
      change (∑ X ∈ S, εFun X.1 * signedCut arc X.1 a) = _
      rw [← Finset.sum_image (f := fun X => εFun X * signedCut arc X a)
        (fun x _ y _ h => hinj h)]
    rw [hrew, ← Finset.sum_sdiff (show S_pair ⊆ S_sets from Finset.filter_subset _ _)]
    have hpair_0 : ∑ X ∈ S_pair, εFun X * signedCut arc X a = 0 := by
      have h1 : ∑ X ∈ S_pair, εFun X * signedCut arc X a =
          ∑ X ∈ S_pair, signedCut arc X a := by
        refine Finset.sum_congr rfl fun X hX => ?_
        simp [εFun, hX]
      rw [h1]
      have hinvol : ∀ X ∈ S_pair, Finset.univ \ X ∈ S_pair := fun X hX => by
        rcases Finset.mem_filter.mp hX with ⟨hXS, hXcS⟩
        refine Finset.mem_filter.mpr ⟨hXcS, ?_⟩
        rwa [show Finset.univ \ (Finset.univ \ X) = X from by ext v; simp]
      have hsum_neg : ∑ X ∈ S_pair, signedCut arc X a =
          ∑ X ∈ S_pair, signedCut arc (Finset.univ \ X) a := by
        refine Finset.sum_bij (fun X _ => Finset.univ \ X) hinvol
          (fun X₁ _ X₂ _ heq => by
            ext v
            have := congrArg (fun Z : Finset V => v ∈ Z) heq
            simp at this; tauto)
          (fun X hX => ⟨Finset.univ \ X, hinvol X hX, by ext v; simp⟩)
          (fun X _ => by rw [show Finset.univ \ (Finset.univ \ X) = X from by ext v; simp])
      have hsum_eq_neg : ∑ X ∈ S_pair, signedCut arc X a =
          -∑ X ∈ S_pair, signedCut arc X a := by
        conv_lhs => rw [hsum_neg]
        simp_rw [signedCut_compl, Finset.sum_neg_distrib]
      omega
    have hrem_sum : ∑ X ∈ S_rem, εFun X * signedCut arc X a =
        ∑ T ∈ 𝒯, σ T * signedCut arc T a := by
      have hstep : ∀ X ∈ S_rem,
          εFun X * signedCut arc X a = σ (rep X) * signedCut arc (rep X) a := by
        intro X hX
        have hnot : X ∉ S_pair := (Finset.mem_sdiff.mp hX).2
        simp only [εFun, hnot, ↓reduceIte]
        rw [hcut_rep X a]
        have hsq : sgn X * sgn X = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
        calc (sgn X * σ (rep X)) * (sgn X * signedCut arc (rep X) a)
            = (sgn X * sgn X) * (σ (rep X) * signedCut arc (rep X) a) := by ring
          _ = σ (rep X) * signedCut arc (rep X) a := by rw [hsq, one_mul]
      rw [Finset.sum_congr rfl hstep]
      dsimp only [𝒯]
      exact (Finset.sum_image (f := fun T => σ T * signedCut arc T a)
        (fun x hx y hy heq => hrep_inj hx hy heq)).symm
    have hlam_bound : ∀ v : V,
        (∑ T ∈ 𝒯.filter (fun T => v ∈ T), σ T) = 0 ∨
        (∑ T ∈ 𝒯.filter (fun T => v ∈ T), σ T) = 1 := by
      intro v
      let 𝒞 := 𝒯.filter (fun T => v ∈ T)
      have h𝒞_chain : ∀ T₁ ∈ 𝒞, ∀ T₂ ∈ 𝒞, T₁ ⊂ T₂ ∨ T₁ = T₂ ∨ T₂ ⊂ T₁ := by
        intro T₁ h1 T₂ h2
        rcases Finset.mem_filter.mp h1 with ⟨hT1, hv1⟩
        rcases Finset.mem_filter.mp h2 with ⟨hT2, hv2⟩
        rcases h𝒯_lam T₁ hT1 T₂ hT2 with hsub | hsub | hdisj
        · by_cases heq : T₁ = T₂
          · exact Or.inr (Or.inl heq)
          · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)
        · by_cases heq : T₁ = T₂
          · exact Or.inr (Or.inl heq)
          · exact Or.inr (Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm heq⟩))
        · exact ((Finset.disjoint_left.mp hdisj hv1) hv2).elim
      have hdepth_𝒞 : ∀ T ∈ 𝒞, depth T = (𝒞.filter fun U => T ⊂ U).card := by
        intro T hT
        have hvT : v ∈ T := (Finset.mem_filter.mp hT).2
        dsimp only [depth]
        congr 1
        ext U
        simp only [𝒞, Finset.mem_filter, Finset.ssubset_iff_subset_ne]
        constructor
        · rintro ⟨hUT, hTU, hne⟩
          exact ⟨⟨hUT, hTU hvT⟩, hTU, hne⟩
        · rintro ⟨⟨hUT, _⟩, hTU, hne⟩
          exact ⟨hUT, hTU, hne⟩
      -- Every chain of `m` elements has depths `{0, 1, ..., m - 1}`!
      have halt_sum : ∀ 𝒜 : Finset (Finset V),
          (∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, T₁ ⊂ T₂ ∨ T₁ = T₂ ∨ T₂ ⊂ T₁) →
          (∑ T ∈ 𝒜, if (𝒜.filter fun U => T ⊂ U).card % 2 = 0 then (1 : ℤ) else -1) = 0 ∨
          (∑ T ∈ 𝒜, if (𝒜.filter fun U => T ⊂ U).card % 2 = 0 then (1 : ℤ) else -1) = 1 := by
        intro 𝒜
        induction 𝒜 using Finset.strongInduction with
        | H 𝒜 ih =>
          intro hch
          by_cases hemp : 𝒜 = ∅
          · subst hemp; simp
          · obtain ⟨T_max, hTm, hTm_max⟩ := 𝒜.exists_max_image Finset.card
              (Finset.nonempty_iff_ne_empty.mpr hemp)
            have hTm_top : (𝒜.filter fun U => T_max ⊂ U) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro U hU hlt
              have hcard_lt : T_max.card < U.card := Finset.card_lt_card hlt
              have hle := hTm_max U hU
              omega
            have hTm_term :
                (if (𝒜.filter fun U => T_max ⊂ U).card % 2 = 0 then (1 : ℤ) else -1) = 1 := by
              simp [hTm_top]
            let 𝒜' := 𝒜.erase T_max
            have hsub_ss : 𝒜' ⊂ 𝒜 := Finset.erase_ssubset hTm
            have hch' : ∀ T₁ ∈ 𝒜', ∀ T₂ ∈ 𝒜', T₁ ⊂ T₂ ∨ T₁ = T₂ ∨ T₂ ⊂ T₁ :=
              fun T₁ h1 T₂ h2 => hch T₁ (Finset.erase_subset _ _ h1) T₂ (Finset.erase_subset _ _ h2)
            have hshift : ∀ T ∈ 𝒜',
                (𝒜.filter fun U => T ⊂ U).card = (𝒜'.filter fun U => T ⊂ U).card + 1 := by
              intro T hT
              have hT_mem : T ∈ 𝒜 := Finset.erase_subset _ _ hT
              have hT_ne : T ≠ T_max := (Finset.mem_erase.mp hT).1
              have hT_sub : T ⊂ T_max := by
                rcases hch T hT_mem T_max hTm with h1 | h1 | h1
                · exact h1
                · exact (hT_ne h1).elim
                · have := Finset.card_lt_card h1
                  have := hTm_max T hT_mem
                  omega
              have heq_f : 𝒜.filter (fun U => T ⊂ U) =
                  insert T_max (𝒜'.filter fun U => T ⊂ U) := by
                ext U
                simp only [𝒜', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro ⟨hUA, hTU⟩
                  by_cases hUTm : U = T_max
                  · exact Or.inl hUTm
                  · exact Or.inr ⟨⟨hUTm, hUA⟩, hTU⟩
                · rintro (rfl | ⟨⟨_, hUA⟩, hTU⟩)
                  · exact ⟨hTm, hT_sub⟩
                  · exact ⟨hUA, hTU⟩
              rw [heq_f, Finset.card_insert_of_notMem]
              intro hm
              exact (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl
            have hsplit_max :
                (∑ T ∈ 𝒜, if (𝒜.filter fun U => T ⊂ U).card % 2 = 0 then (1 : ℤ) else -1) =
                (if (𝒜.filter fun U => T_max ⊂ U).card % 2 = 0 then (1 : ℤ) else -1) +
                (∑ T ∈ 𝒜', if (𝒜.filter fun U => T ⊂ U).card % 2 = 0 then (1 : ℤ) else -1) := by
              rw [← Finset.add_sum_erase 𝒜 _ hTm]
            rw [hsplit_max]
            have hsum_rest :
                (∑ T ∈ 𝒜', if (𝒜.filter fun U => T ⊂ U).card % 2 = 0 then (1 : ℤ) else -1) =
                -(∑ T ∈ 𝒜', if (𝒜'.filter fun U => T ⊂ U).card % 2 = 0 then (1 : ℤ) else -1) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun T hT => ?_
              rw [hshift T hT]
              split_ifs <;> omega
            rw [hTm_term, hsum_rest]
            rcases ih 𝒜' hsub_ss hch' with h0 | h1
            · rw [h0]; simp
            · rw [h1]; simp
      have hcongr : (∑ T ∈ 𝒞, σ T) =
          ∑ T ∈ 𝒞, if (𝒞.filter fun U => T ⊂ U).card % 2 = 0 then (1 : ℤ) else -1 := by
        refine Finset.sum_congr rfl fun T hT => ?_
        dsimp only [σ]
        rw [hdepth_𝒞 T hT]
      rw [hcongr]
      exact halt_sum 𝒞 h𝒞_chain
    have hsplit_a : ∑ T ∈ 𝒯, σ T * signedCut arc T a =
        (∑ T ∈ 𝒯.filter (fun T => (arc a).1 ∈ T), σ T) -
        (∑ T ∈ 𝒯.filter (fun T => (arc a).2 ∈ T), σ T) := by
      have hterm : ∀ T ∈ 𝒯, σ T * signedCut arc T a =
          (if (arc a).1 ∈ T then σ T else 0) - (if (arc a).2 ∈ T then σ T else 0) := by
        intro T _
        simp only [signedCut]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter]
    rw [hpair_0, add_zero, hrem_sum, hsplit_a]
    rcases hlam_bound (arc a).1 with h1 | h1 <;> rcases hlam_bound (arc a).2 with h2 | h2 <;>
      rw [h1, h2] <;> simp

/-- Generalized Edmonds–Giles integer minimizer theorem: if for EVERY `x ∈ P` the tight subset
`Tight(x)` of `ℱ` is crossing-closed (i.e., `X, Y ∈ Tight(x)` crossing implies
`X ∩ Y, X ∪ Y ∈ Tight(x)`), then `BoxPoly (signedCutMatrix ℱ arc) l u L U` attains its
minimum on an INTEGER vector `z : A → ℤ`! -/
private lemma crossing_closed_tight_boxPoly_exists_int_min {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A]
    (ℱ : Finset (Finset V)) (arc : A → V × V) (l u : A → ℤ)
    (L U : ↥ℱ → ℤ) (w : A → ℝ)
    (hne : (BoxPoly (signedCutMatrix ℱ arc) l u L U).Nonempty)
    (htight_closed : ∀ x ∈ BoxPoly (signedCutMatrix ℱ arc) l u L U,
      IsCrossingFamily (ℱ.filter fun X => ∃ hX : X ∈ ℱ,
        (∑ a : A, (signedCut arc X a : ℝ) * x a = (L ⟨X, hX⟩ : ℝ)) ∨
        (∑ a : A, (signedCut arc X a : ℝ) * x a = (U ⟨X, hX⟩ : ℝ)))) :
    ∃ z : A → ℤ,
      (fun a => (z a : ℝ)) ∈ BoxPoly (signedCutMatrix ℱ arc) l u L U ∧
      ∀ x ∈ BoxPoly (signedCutMatrix ℱ arc) l u L U,
        ∑ a : A, w a * (z a : ℝ) ≤ ∑ a : A, w a * x a := by
  classical
  let M := signedCutMatrix ℱ arc
  obtain ⟨xStar, hxStarP, hxStar_min, hker_tight⟩ :=
    boxPoly_exists_min_trivial_tight_kernel M l u L U w hne
  let 𝒯 : Finset (Finset V) := ℱ.filter fun X => ∃ hX : X ∈ ℱ,
    (∑ a : A, (signedCut arc X a : ℝ) * xStar a = (L ⟨X, hX⟩ : ℝ)) ∨
    (∑ a : A, (signedCut arc X a : ℝ) * xStar a = (U ⟨X, hX⟩ : ℝ))
  have h𝒯_cross : IsCrossingFamily 𝒯 := htight_closed xStar hxStarP
  obtain ⟨ℒ, hℒ_sub, hℒ_cf, hℒ_span⟩ := exists_crossFree_span_basis arc 𝒯 h𝒯_cross
  have hℒ_sub_ℱ : ℒ ⊆ ℱ := hℒ_sub.trans (Finset.filter_subset _ _)
  let L_sub : ↥ℒ → ℤ := fun X => L ⟨X.1, hℒ_sub_ℱ X.2⟩
  let U_sub : ↥ℒ → ℤ := fun X => U ⟨X.1, hℒ_sub_ℱ X.2⟩
  let l' : A → ℤ := fun a => if xStar a = (u a : ℝ) then u a else l a
  let u' : A → ℤ := fun a => if xStar a = (l a : ℝ) then l a else u a
  let rhsL : ↥ℒ → ℤ := fun X =>
    if ∑ a : A, (signedCut arc X.1 a : ℝ) * xStar a = (L_sub X : ℝ) then L_sub X else U_sub X
  let P_tight := BoxPoly (signedCutMatrix ℒ arc) l' u' rhsL rhsL
  have hxStar_tight : xStar ∈ P_tight := by
    refine ⟨fun a => ?_, fun X => ?_⟩
    · have hbox := hxStarP.1 a
      constructor
      · dsimp only [l']; split_ifs with hu
        · exact le_of_eq hu.symm
        · exact hbox.1
      · dsimp only [u']; split_ifs with hl
        · exact le_of_eq hl
        · exact hbox.2
    · have hX_mem : X.1 ∈ 𝒯 := hℒ_sub X.2
      rcases (Finset.mem_filter.mp hX_mem).2 with ⟨hXF, htight⟩
      have hLU : ∑ a : A, (signedCut arc X.1 a : ℝ) * xStar a = (L_sub X : ℝ) ∨
          ∑ a : A, (signedCut arc X.1 a : ℝ) * xStar a = (U_sub X : ℝ) := by
        simpa [L_sub, U_sub] using htight
      dsimp only [rhsL, signedCutMatrix, Matrix.of_apply]
      split_ifs with hL
      · exact ⟨le_of_eq hL.symm, le_of_eq hL⟩
      · have hU := hLU.resolve_left hL
        exact ⟨le_of_eq hU.symm, le_of_eq hU⟩
  have hM_sub_tu : IsTotallyUnimodular (signedCutMatrix ℒ arc) :=
    isTotallyUnimodular_of_equitableRowSigning (crossFree_signedCut_equitableRowSigning ℒ hℒ_cf arc)
  obtain ⟨z, hz_tight, _⟩ := tu_box_polytope_exists_int_min hM_sub_tu l' u' rhsL rhsL
    (fun _ => 0) ⟨xStar, hxStar_tight⟩
  have hz_eq : (fun a => (z a : ℝ)) = xStar := by
    have hd0 : (fun a => (z a : ℝ) - xStar a) = 0 := by
      apply hker_tight
      · intro a ha
        have hbox := hz_tight.1 a
        rcases ha with hl | hu
        · have hl' : l' a = l a := by
            dsimp only [l']; split_ifs with h
            · exact @Int.cast_injective ℝ _ _ _ _ (h.symm.trans hl)
            · rfl
          have hu' : u' a = l a := by simp [u', hl]
          have hlo : (l a : ℝ) ≤ (z a : ℝ) := by simpa [hl'] using hbox.1
          have hhi : (z a : ℝ) ≤ (l a : ℝ) := by simpa [hu'] using hbox.2
          linarith
        · have hl' : l' a = u a := by simp [l', hu]
          have hu' : u' a = u a := by
            dsimp only [u']; split_ifs with h
            · exact (@Int.cast_injective ℝ _ _ _ _ (hu.symm.trans h)).symm
            · rfl
          have hlo : (u a : ℝ) ≤ (z a : ℝ) := by simpa [hl'] using hbox.1
          have hhi : (z a : ℝ) ≤ (u a : ℝ) := by simpa [hu'] using hbox.2
          linarith
      · intro X hX_tight
        have hX_T : X.1 ∈ 𝒯 := Finset.mem_filter.mpr ⟨X.2, X.2, hX_tight⟩
        have hspan := hℒ_span X.1 hX_T
        let φ : (A → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun row => ∑ a : A, row a * ((z a : ℝ) - xStar a)
            map_add' := fun r₁ r₂ => by
              simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c r => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring }
        have hφ_ker : Submodule.span ℝ
            ((fun Y a => (signedCut arc Y a : ℝ)) '' (ℒ : Set (Finset V))) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]
          rintro _ ⟨Y, hYL, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          have hzY := hz_tight.2 ⟨Y, hYL⟩
          have hxY := hxStar_tight.2 ⟨Y, hYL⟩
          have hz_eqY : ∑ a : A, (signedCut arc Y a : ℝ) * (z a : ℝ) = (rhsL ⟨Y, hYL⟩ : ℝ) :=
            le_antisymm hzY.2 hzY.1
          have hx_eqY : ∑ a : A, (signedCut arc Y a : ℝ) * xStar a = (rhsL ⟨Y, hYL⟩ : ℝ) :=
            le_antisymm hxY.2 hxY.1
          change ∑ a : A, (signedCut arc Y a : ℝ) * ((z a : ℝ) - xStar a) = 0
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          linarith
        exact hφ_ker hspan
    funext a
    have ha := congrFun hd0 a
    simp only [Pi.zero_apply] at ha
    linarith
  refine ⟨z, hz_eq.symm ▸ hxStarP, fun x hx => ?_⟩
  simp_rw [congrFun hz_eq]
  exact hxStar_min x hx

/-- **Theorem 1.1 (`dominated_core_crossing_signedCut_idp`):**
Strengthened Dominated-Core all-`k` Integer Decomposition Property:
- `ℱ_t` is a crossing family with equality bounds `L = U` (`x₀(s_X) = k · L(X)`);
- `ℱ_nt` is pairwise cross-free with two-sided bounds `L ≤ s_Y ≤ U`;
- `ℱ_t × ℱ_nt` crossings ARE ALLOWED (`X ∩ Y, X ∪ Y ∈ ℱ_t ∪ ℱ_nt`, with `L` supermodular and
  `U` submodular across `ℱ_t × (ℱ_t ∪ ℱ_nt)` crossings);
- arbitrary dominated super-family `𝒰` satisfies `p U ≤ L M` and `⟨s_M, z⟩ ≤ ⟨s_U, z⟩`.
Every `x₀ ∈ k · P(ℱ_t ∪ ℱ_nt, L, U, l, u)` decomposes into `k` integral vectors
`z₁ + ... + z_k = x₀` each satisfying ALL bounds on `ℱ_t ∪ ℱ_nt` AND ALL lower bounds `p` on `𝒰`! -/
theorem dominated_core_crossing_signedCut_idp
    {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    (arc : A → V × V)
    (ℱ_t ℱ_nt 𝒰 : Finset (Finset V))
    (hℱ_t_cross : IsCrossingFamily ℱ_t)
    (hℱ_nt_cf : IsCrossFree ℱ_nt)
    (hcross_mix : ∀ X ∈ ℱ_t, ∀ Y ∈ ℱ_nt, Crosses X Y →
      X ∩ Y ∈ ℱ_t ∪ ℱ_nt ∧ X ∪ Y ∈ ℱ_t ∪ ℱ_nt)
    (l u : A → ℤ) (L U p : Finset V → ℤ)
    (htight : ∀ X ∈ ℱ_t, L X = U X)
    (hL_super : ∀ X ∈ ℱ_t, ∀ Y ∈ ℱ_t ∪ ℱ_nt, Crosses X Y →
      L X + L Y ≤ L (X ∩ Y) + L (X ∪ Y))
    (hU_sub : ∀ X ∈ ℱ_t, ∀ Y ∈ ℱ_t ∪ ℱ_nt, Crosses X Y →
      U (X ∩ Y) + U (X ∪ Y) ≤ U X + U Y)
    (hdom : ∀ U_set ∈ 𝒰, ∃ M ∈ ℱ_t ∪ ℱ_nt, p U_set ≤ L M ∧
      ∀ z : A → ℤ, (∀ a : A, l a ≤ z a ∧ z a ≤ u a) →
        ∑ a : A, signedCut arc M a * z a ≤ ∑ a : A, signedCut arc U_set a * z a) :
    ∀ k : ℕ, 1 ≤ k → ∀ x₀ : A → ℤ,
      (∀ a : A, (k : ℤ) * l a ≤ x₀ a ∧ x₀ a ≤ (k : ℤ) * u a) →
      (∀ X ∈ ℱ_t ∪ ℱ_nt, (k : ℤ) * L X ≤ ∑ a : A, signedCut arc X a * x₀ a ∧
                          ∑ a : A, signedCut arc X a * x₀ a ≤ (k : ℤ) * U X) →
      ∃ z : Fin k → A → ℤ,
        (∀ i a, l a ≤ z i a ∧ z i a ≤ u a) ∧
        (∀ i, ∀ X ∈ ℱ_t ∪ ℱ_nt, L X ≤ ∑ a : A, signedCut arc X a * z i a ∧
                                ∑ a : A, signedCut arc X a * z i a ≤ U X) ∧
        (∀ i, ∀ U_set ∈ 𝒰, p U_set ≤ ∑ a : A, signedCut arc U_set a * z i a) ∧
        (∀ a : A, ∑ i : Fin k, z i a = x₀ a) := by
  classical
  let ℱ := ℱ_t ∪ ℱ_nt
  have hdom_apply : ∀ (z : A → ℤ),
      (∀ a, l a ≤ z a ∧ z a ≤ u a) →
      (∀ X ∈ ℱ, L X ≤ ∑ a, signedCut arc X a * z a ∧ ∑ a, signedCut arc X a * z a ≤ U X) →
      ∀ U_set ∈ 𝒰, p U_set ≤ ∑ a, signedCut arc U_set a * z a := by
    intro z hz_box hz_core U_set hU
    obtain ⟨M, hMF, hpM, hle_M⟩ := hdom U_set hU
    exact le_trans hpM (le_trans (hz_core M hMF).1 (hle_M z hz_box))
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk x₀ hx₀_box hx₀_core
    by_cases hk1 : k = 1
    · subst hk1
      have hz_box : ∀ a, l a ≤ x₀ a ∧ x₀ a ≤ u a := fun a => by simpa using hx₀_box a
      have hz_core : ∀ X ∈ ℱ, L X ≤ ∑ a, signedCut arc X a * x₀ a ∧
          ∑ a, signedCut arc X a * x₀ a ≤ U X := fun X hX => by simpa using hx₀_core X hX
      refine ⟨fun _ => x₀, fun _ => hz_box, fun _ => hz_core,
        fun _ => hdom_apply x₀ hz_box hz_core, fun a => by simp⟩
    · have hm_pos : 1 ≤ k - 1 := by omega
      let m : ℕ := k - 1
      have hk_eq : k = m + 1 := by omega
      let l' : A → ℤ := fun a => max (l a) (x₀ a - (m : ℤ) * u a)
      let u' : A → ℤ := fun a => min (u a) (x₀ a - (m : ℤ) * l a)
      let L' : ↥ℱ → ℤ := fun X =>
        max (L X.1) ((∑ a : A, signedCut arc X.1 a * x₀ a) - (m : ℤ) * U X.1)
      let U' : ↥ℱ → ℤ := fun X =>
        min (U X.1) ((∑ a : A, signedCut arc X.1 a * x₀ a) - (m : ℤ) * L X.1)
      let P_peel := BoxPoly (signedCutMatrix ℱ arc) l' u' L' U'
      have hx_frac : (fun a => (x₀ a : ℝ) / (k : ℝ)) ∈ P_peel := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hm_real : (m : ℝ) = (k : ℝ) - 1 := by
          have : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk_eq.symm
          linarith
        refine ⟨fun a => ?_, fun X => ?_⟩
        · obtain ⟨hlo, hhi⟩ := hx₀_box a
          have hloR : (k : ℝ) * (l a : ℝ) ≤ (x₀ a : ℝ) := by exact_mod_cast hlo
          have hhiR : (x₀ a : ℝ) ≤ (k : ℝ) * (u a : ℝ) := by exact_mod_cast hhi
          have hl1 : (l a : ℝ) ≤ (x₀ a : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr (by linarith)
          have hu1 : (x₀ a : ℝ) / (k : ℝ) ≤ (u a : ℝ) := (div_le_iff₀ hk_pos).mpr (by linarith)
          have hl2 : ((x₀ a - (m : ℤ) * u a : ℤ) : ℝ) ≤ (x₀ a : ℝ) / (k : ℝ) := by
            push_cast
            rw [le_div_iff₀ hk_pos, hm_real]
            nlinarith
          have hu2 : (x₀ a : ℝ) / (k : ℝ) ≤ ((x₀ a - (m : ℤ) * l a : ℤ) : ℝ) := by
            push_cast
            rw [div_le_iff₀ hk_pos, hm_real]
            nlinarith
          simp only [l', u', Int.cast_max, Int.cast_min, le_min_iff, max_le_iff]
          exact ⟨⟨hl1, hl2⟩, hu1, hu2⟩
        · obtain ⟨hlo, hhi⟩ := hx₀_core X.1 X.2
          have hsum_eq : (∑ a : A, (signedCutMatrix ℱ arc X a : ℝ) * ((x₀ a : ℝ) / (k : ℝ))) =
              ((∑ a : A, signedCut arc X.1 a * x₀ a : ℤ) : ℝ) / (k : ℝ) := by
            simp only [signedCutMatrix, Matrix.of_apply, mul_div_assoc', ← Finset.sum_div]
            push_cast; rfl
          rw [hsum_eq]
          have hloR : (k : ℝ) * (L X.1 : ℝ) ≤ ((∑ a, signedCut arc X.1 a * x₀ a : ℤ) : ℝ) := by
            exact_mod_cast hlo
          have hhiR : ((∑ a, signedCut arc X.1 a * x₀ a : ℤ) : ℝ) ≤ (k : ℝ) * (U X.1 : ℝ) := by
            exact_mod_cast hhi
          simp only [L', U', Int.cast_max, Int.cast_min, Int.cast_sub, Int.cast_mul,
            Int.cast_natCast, max_le_iff, le_min_iff]
          refine ⟨⟨(le_div_iff₀ hk_pos).mpr (by linarith), ?_⟩,
            ⟨(div_le_iff₀ hk_pos).mpr (by linarith), ?_⟩⟩
          · rw [le_div_iff₀ hk_pos, hm_real]; nlinarith
          · rw [div_le_iff₀ hk_pos, hm_real]; nlinarith
      have hFt_eq : ∀ X ∈ ℱ_t, ∀ hXF : X ∈ ℱ,
          L' ⟨X, hXF⟩ = L X ∧ U' ⟨X, hXF⟩ = L X ∧
          ∑ a : A, signedCut arc X a * x₀ a = (k : ℤ) * L X := by
        intro X hXt hXF
        have hLU := htight X hXt
        obtain ⟨h1, h2⟩ := hx₀_core X hXF
        rw [← hLU] at h2
        have hx0_eq : ∑ a : A, signedCut arc X a * x₀ a = (k : ℤ) * L X := le_antisymm h2 h1
        have hm_int : (k : ℤ) - (m : ℤ) = 1 := by omega
        dsimp only [L', U']
        rw [hx0_eq, ← hLU]
        have h1' : (k : ℤ) * L X - (m : ℤ) * L X = L X := by
          have : ((k : ℤ) - (m : ℤ)) * L X = 1 * L X := by rw [hm_int]
          linarith
        rw [h1', max_self, min_self]
        exact ⟨rfl, rfl, rfl⟩
      have htight_closed : ∀ x ∈ P_peel,
          IsCrossingFamily (ℱ.filter fun X => ∃ hX : X ∈ ℱ,
            (∑ a : A, (signedCut arc X a : ℝ) * x a = (L' ⟨X, hX⟩ : ℝ)) ∨
            (∑ a : A, (signedCut arc X a : ℝ) * x a = (U' ⟨X, hX⟩ : ℝ))) := by
        intro x hxP X hXT Y hYT hXY
        rcases Finset.mem_filter.mp hXT with ⟨hXF, _, hXt_eq⟩
        rcases Finset.mem_filter.mp hYT with ⟨hYF, _, hYt_eq⟩
        have hone_Ft : ∀ (X₀ Y₀ : Finset V) (hAFt : X₀ ∈ ℱ_t) (hBF : Y₀ ∈ ℱ), Crosses X₀ Y₀ →
            (∑ a : A, (signedCut arc X₀ a : ℝ) * x a =
               (L' ⟨X₀, Finset.mem_union_left _ hAFt⟩ : ℝ) ∨
             ∑ a : A, (signedCut arc X₀ a : ℝ) * x a =
               (U' ⟨X₀, Finset.mem_union_left _ hAFt⟩ : ℝ)) →
            (∑ a : A, (signedCut arc Y₀ a : ℝ) * x a = (L' ⟨Y₀, hBF⟩ : ℝ) ∨
             ∑ a : A, (signedCut arc Y₀ a : ℝ) * x a = (U' ⟨Y₀, hBF⟩ : ℝ)) →
            ∃ (hI : X₀ ∩ Y₀ ∈ ℱ) (hU : X₀ ∪ Y₀ ∈ ℱ),
              ((∑ a : A, (signedCut arc (X₀ ∩ Y₀) a : ℝ) * x a = (L' ⟨X₀ ∩ Y₀, hI⟩ : ℝ) ∨
                ∑ a : A, (signedCut arc (X₀ ∩ Y₀) a : ℝ) * x a = (U' ⟨X₀ ∩ Y₀, hI⟩ : ℝ)) ∧
               (∑ a : A, (signedCut arc (X₀ ∪ Y₀) a : ℝ) * x a = (L' ⟨X₀ ∪ Y₀, hU⟩ : ℝ) ∨
                ∑ a : A, (signedCut arc (X₀ ∪ Y₀) a : ℝ) * x a = (U' ⟨X₀ ∪ Y₀, hU⟩ : ℝ))) := by
          intro X₀ Y₀ hAFt hBF hAB hAt hBt
          have hAF : X₀ ∈ ℱ := Finset.mem_union_left _ hAFt
          have ⟨hI_mem, hU_mem⟩ : X₀ ∩ Y₀ ∈ ℱ ∧ X₀ ∪ Y₀ ∈ ℱ := by
            rcases Finset.mem_union.mp hBF with hBFt | hBFnt
            · obtain ⟨h1, h2⟩ := hℱ_t_cross X₀ hAFt Y₀ hBFt hAB
              exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
            · exact hcross_mix X₀ hAFt Y₀ hBFnt hAB
          refine ⟨hI_mem, hU_mem, ?_⟩
          obtain ⟨hLA, hUA, hxA_eq⟩ := hFt_eq X₀ hAFt hAF
          have hAx_eq : ∑ a : A, (signedCut arc X₀ a : ℝ) * x a = (L X₀ : ℝ) := by
            rcases hAt with h | h <;> rw [h]
            · exact_mod_cast hLA
            · exact_mod_cast hUA
          have hmod_x : ∑ a : A, (signedCut arc X₀ a : ℝ) * x a +
              ∑ a : A, (signedCut arc Y₀ a : ℝ) * x a =
              ∑ a : A, (signedCut arc (X₀ ∩ Y₀) a : ℝ) * x a +
              ∑ a : A, (signedCut arc (X₀ ∪ Y₀) a : ℝ) * x a := by
            simp only [← Finset.sum_add_distrib, ← add_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            have := congrArg (Int.cast (R := ℝ)) (signedCut_add_inter_union arc X₀ Y₀ a)
            push_cast at this
            rw [this]
          have hmod_x0 : ∑ a : A, signedCut arc X₀ a * x₀ a +
              ∑ a : A, signedCut arc Y₀ a * x₀ a =
              ∑ a : A, signedCut arc (X₀ ∩ Y₀) a * x₀ a +
              ∑ a : A, signedCut arc (X₀ ∪ Y₀) a * x₀ a := by
            simp only [← Finset.sum_add_distrib, ← add_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [signedCut_add_inter_union arc X₀ Y₀ a]
          have hL_I := (hxP.2 ⟨X₀ ∩ Y₀, hI_mem⟩).1
          have hU_I := (hxP.2 ⟨X₀ ∩ Y₀, hI_mem⟩).2
          have hL_U := (hxP.2 ⟨X₀ ∪ Y₀, hU_mem⟩).1
          have hU_U := (hxP.2 ⟨X₀ ∪ Y₀, hU_mem⟩).2
          simp only [signedCutMatrix, Matrix.of_apply] at hL_I hU_I hL_U hU_U
          have hLs := hL_super X₀ hAFt Y₀ hBF hAB
          have hUs := hU_sub X₀ hAFt Y₀ hBF hAB
          have hk_eqZ : (k : ℤ) = (m : ℤ) + 1 := by exact_mod_cast hk_eq
          have hL'_sum :
              L' ⟨X₀, hAF⟩ + L' ⟨Y₀, hBF⟩ ≤ L' ⟨X₀ ∩ Y₀, hI_mem⟩ + L' ⟨X₀ ∪ Y₀, hU_mem⟩ := by
            rw [hLA]
            have hb1 : L X₀ + L Y₀ ≤ L' ⟨X₀ ∩ Y₀, hI_mem⟩ + L' ⟨X₀ ∪ Y₀, hU_mem⟩ :=
              le_trans hLs (add_le_add (le_max_left _ _) (le_max_left _ _))
            have hb2 : L X₀ + ((∑ a, signedCut arc Y₀ a * x₀ a) - (m : ℤ) * U Y₀) ≤
                L' ⟨X₀ ∩ Y₀, hI_mem⟩ + L' ⟨X₀ ∪ Y₀, hU_mem⟩ := by
              have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
              have hUs_m : (m : ℤ) * (U (X₀ ∩ Y₀) + U (X₀ ∪ Y₀)) ≤ (m : ℤ) * (U X₀ + U Y₀) :=
                Int.mul_le_mul_of_nonneg_left hUs hm_nonneg
              simp only [mul_add] at hUs_m
              have hUA_eq : U X₀ = L X₀ := (htight X₀ hAFt).symm
              have hxA_eq' : ∑ a, signedCut arc X₀ a * x₀ a = (m : ℤ) * L X₀ + L X₀ := by
                rw [hxA_eq, hk_eqZ]; ring
              rw [hUA_eq] at hUs_m
              have hkey : L X₀ + ((∑ a, signedCut arc Y₀ a * x₀ a) - (m : ℤ) * U Y₀) ≤
                  ((∑ a, signedCut arc (X₀ ∩ Y₀) a * x₀ a) - (m : ℤ) * U (X₀ ∩ Y₀)) +
                  ((∑ a, signedCut arc (X₀ ∪ Y₀) a * x₀ a) - (m : ℤ) * U (X₀ ∪ Y₀)) := by
                linarith [hmod_x0, hUs_m, hxA_eq']
              exact le_trans hkey (add_le_add (le_max_right _ _) (le_max_right _ _))
            dsimp only [L']
            rcases max_choice (L Y₀)
                ((∑ a, signedCut arc Y₀ a * x₀ a) - (m : ℤ) * U Y₀) with h | h <;>
              rw [h]
            · exact hb1
            · exact hb2
          have hU'_sum :
              U' ⟨X₀ ∩ Y₀, hI_mem⟩ + U' ⟨X₀ ∪ Y₀, hU_mem⟩ ≤ U' ⟨X₀, hAF⟩ + U' ⟨Y₀, hBF⟩ := by
            rw [hUA]
            have hb1 : U' ⟨X₀ ∩ Y₀, hI_mem⟩ + U' ⟨X₀ ∪ Y₀, hU_mem⟩ ≤ U X₀ + U Y₀ := by
              rw [htight X₀ hAFt] at *
              exact le_trans (add_le_add (min_le_left _ _) (min_le_left _ _)) hUs
            have hb2 : U' ⟨X₀ ∩ Y₀, hI_mem⟩ + U' ⟨X₀ ∪ Y₀, hU_mem⟩ ≤
                L X₀ + ((∑ a, signedCut arc Y₀ a * x₀ a) - (m : ℤ) * L Y₀) := by
              have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
              have hLs_m : (m : ℤ) * (L X₀ + L Y₀) ≤ (m : ℤ) * (L (X₀ ∩ Y₀) + L (X₀ ∪ Y₀)) :=
                Int.mul_le_mul_of_nonneg_left hLs hm_nonneg
              simp only [mul_add] at hLs_m
              have hxA_eq' : ∑ a, signedCut arc X₀ a * x₀ a = (m : ℤ) * L X₀ + L X₀ := by
                rw [hxA_eq, hk_eqZ]; ring
              have hkey : ((∑ a, signedCut arc (X₀ ∩ Y₀) a * x₀ a) - (m : ℤ) * L (X₀ ∩ Y₀)) +
                  ((∑ a : A, signedCut arc (X₀ ∪ Y₀) a * x₀ a) - (m : ℤ) * L (X₀ ∪ Y₀)) ≤
                  L X₀ + ((∑ a, signedCut arc Y₀ a * x₀ a) - (m : ℤ) * L Y₀) := by
                linarith [hmod_x0, hLs_m, hxA_eq']
              exact le_trans (add_le_add (min_le_right _ _) (min_le_right _ _)) hkey
            dsimp only [U']
            rcases min_choice (U Y₀)
                ((∑ a, signedCut arc Y₀ a * x₀ a) - (m : ℤ) * L Y₀) with h | h <;>
              rw [h]
            · simpa [htight X₀ hAFt] using hb1
            · exact hb2
          rcases hBt with hBL | hBU
          · have hL'_sumR : (L' ⟨X₀, hAF⟩ : ℝ) + (L' ⟨Y₀, hBF⟩ : ℝ) ≤
                (L' ⟨X₀ ∩ Y₀, hI_mem⟩ : ℝ) + (L' ⟨X₀ ∪ Y₀, hU_mem⟩ : ℝ) := by
              exact_mod_cast hL'_sum
            have hLA_eq : (L' ⟨X₀, hAF⟩ : ℝ) = (L X₀ : ℝ) := by exact_mod_cast hLA
            have hI_eq : ∑ a, (signedCut arc (X₀ ∩ Y₀) a : ℝ) * x a =
                (L' ⟨X₀ ∩ Y₀, hI_mem⟩ : ℝ) := by
              linarith
            have hU_eq : ∑ a, (signedCut arc (X₀ ∪ Y₀) a : ℝ) * x a =
                (L' ⟨X₀ ∪ Y₀, hU_mem⟩ : ℝ) := by
              linarith
            exact ⟨Or.inl hI_eq, Or.inl hU_eq⟩
          · have hU'_sumR : (U' ⟨X₀ ∩ Y₀, hI_mem⟩ : ℝ) + (U' ⟨X₀ ∪ Y₀, hU_mem⟩ : ℝ) ≤
                (U' ⟨X₀, hAF⟩ : ℝ) + (U' ⟨Y₀, hBF⟩ : ℝ) := by exact_mod_cast hU'_sum
            have hUA_eq : (U' ⟨X₀, hAF⟩ : ℝ) = (L X₀ : ℝ) := by exact_mod_cast hUA
            have hI_eq : ∑ a, (signedCut arc (X₀ ∩ Y₀) a : ℝ) * x a =
                (U' ⟨X₀ ∩ Y₀, hI_mem⟩ : ℝ) := by
              linarith
            have hU_eq : ∑ a, (signedCut arc (X₀ ∪ Y₀) a : ℝ) * x a =
                (U' ⟨X₀ ∪ Y₀, hU_mem⟩ : ℝ) := by
              linarith
            exact ⟨Or.inr hI_eq, Or.inr hU_eq⟩
        rcases Finset.mem_union.mp hXF with hXFt | hXFnt
        · obtain ⟨hI, hU, ht1, ht2⟩ := hone_Ft X Y hXFt hYF hXY hXt_eq hYt_eq
          exact ⟨Finset.mem_filter.mpr ⟨hI, hI, ht1⟩, Finset.mem_filter.mpr ⟨hU, hU, ht2⟩⟩
        · rcases Finset.mem_union.mp hYF with hYFt | hYFnt
          · obtain ⟨hI, hU, ht1, ht2⟩ := hone_Ft Y X hYFt hXF (crosses_symm hXY) hYt_eq hXt_eq
            have hI' : X ∩ Y ∈ ℱ := by rwa [Finset.inter_comm]
            have hU' : X ∪ Y ∈ ℱ := by rwa [Finset.union_comm]
            have ht1' : ∑ a : A, (signedCut arc (X ∩ Y) a : ℝ) * x a = (L' ⟨X ∩ Y, hI'⟩ : ℝ) ∨
                ∑ a : A, (signedCut arc (X ∩ Y) a : ℝ) * x a = (U' ⟨X ∩ Y, hI'⟩ : ℝ) := by
              simpa [Finset.inter_comm] using ht1
            have ht2' : ∑ a : A, (signedCut arc (X ∪ Y) a : ℝ) * x a = (L' ⟨X ∪ Y, hU'⟩ : ℝ) ∨
                ∑ a : A, (signedCut arc (X ∪ Y) a : ℝ) * x a = (U' ⟨X ∪ Y, hU'⟩ : ℝ) := by
              simpa [Finset.union_comm] using ht2
            exact ⟨Finset.mem_filter.mpr ⟨hI', hI', ht1'⟩, Finset.mem_filter.mpr ⟨hU', hU', ht2'⟩⟩
          · exact ((hℱ_nt_cf X hXFnt Y hYFnt) hXY).elim
      obtain ⟨z₁, hz1_P, _⟩ := crossing_closed_tight_boxPoly_exists_int_min
        ℱ arc l' u' L' U' (fun _ => 0) ⟨_, hx_frac⟩ htight_closed
      have hz1_box : ∀ a, l a ≤ z₁ a ∧ z₁ a ≤ u a := fun a => by
        have hb := hz1_P.1 a
        have hlo : (l' a : ℝ) ≤ (z₁ a : ℝ) := hb.1
        have hhi : (z₁ a : ℝ) ≤ (u' a : ℝ) := hb.2
        have hloZ : l' a ≤ z₁ a := by exact_mod_cast hlo
        have hhiZ : z₁ a ≤ u' a := by exact_mod_cast hhi
        dsimp only [l', u'] at hloZ hhiZ
        exact ⟨le_trans (le_max_left _ _) hloZ, le_trans hhiZ (min_le_left _ _)⟩
      have hz1_core : ∀ X ∈ ℱ, L X ≤ ∑ a, signedCut arc X a * z₁ a ∧
          ∑ a, signedCut arc X a * z₁ a ≤ U X := fun X hX => by
        have hr := hz1_P.2 ⟨X, hX⟩
        have hlo : (L' ⟨X, hX⟩ : ℝ) ≤ ((∑ a, signedCut arc X a * z₁ a : ℤ) : ℝ) := by
          simpa [signedCutMatrix] using hr.1
        have hhi : ((∑ a, signedCut arc X a * z₁ a : ℤ) : ℝ) ≤ (U' ⟨X, hX⟩ : ℝ) := by
          simpa [signedCutMatrix] using hr.2
        have hloZ : L' ⟨X, hX⟩ ≤ ∑ a, signedCut arc X a * z₁ a := by exact_mod_cast hlo
        have hhiZ : ∑ a, signedCut arc X a * z₁ a ≤ U' ⟨X, hX⟩ := by exact_mod_cast hhi
        dsimp only [L', U'] at hloZ hhiZ
        exact ⟨le_trans (le_max_left _ _) hloZ, le_trans hhiZ (min_le_left _ _)⟩
      let x' : A → ℤ := fun a => x₀ a - z₁ a
      have hx'_box : ∀ a, (m : ℤ) * l a ≤ x' a ∧ x' a ≤ (m : ℤ) * u a := fun a => by
        have hb := hz1_P.1 a
        have hlo : (l' a : ℝ) ≤ (z₁ a : ℝ) := hb.1
        have hhi : (z₁ a : ℝ) ≤ (u' a : ℝ) := hb.2
        have hloZ : l' a ≤ z₁ a := by exact_mod_cast hlo
        have hhiZ : z₁ a ≤ u' a := by exact_mod_cast hhi
        have h1 : x₀ a - (m : ℤ) * u a ≤ z₁ a := le_trans (le_max_right _ _) hloZ
        have h2 : z₁ a ≤ x₀ a - (m : ℤ) * l a := le_trans hhiZ (min_le_right _ _)
        dsimp only [x']; omega
      have hx'_core : ∀ X ∈ ℱ, (m : ℤ) * L X ≤ ∑ a, signedCut arc X a * x' a ∧
          ∑ a, signedCut arc X a * x' a ≤ (m : ℤ) * U X := fun X hX => by
        have hr := hz1_P.2 ⟨X, hX⟩
        have hloZ : L' ⟨X, hX⟩ ≤ ∑ a, signedCut arc X a * z₁ a := by
          exact_mod_cast (by simpa [signedCutMatrix] using hr.1 :
            (L' ⟨X, hX⟩ : ℝ) ≤ ((∑ a, signedCut arc X a * z₁ a : ℤ) : ℝ))
        have hhiZ : ∑ a, signedCut arc X a * z₁ a ≤ U' ⟨X, hX⟩ := by
          exact_mod_cast (by simpa [signedCutMatrix] using hr.2 :
            ((∑ a, signedCut arc X a * z₁ a : ℤ) : ℝ) ≤ (U' ⟨X, hX⟩ : ℝ))
        have h1 : (∑ a, signedCut arc X a * x₀ a) - (m : ℤ) * U X ≤
            ∑ a, signedCut arc X a * z₁ a := le_trans (le_max_right _ _) hloZ
        have h2 : ∑ a, signedCut arc X a * z₁ a ≤
            (∑ a, signedCut arc X a * x₀ a) - (m : ℤ) * L X := le_trans hhiZ (min_le_right _ _)
        have hdiff : ∑ a, signedCut arc X a * x' a =
            (∑ a, signedCut arc X a * x₀ a) - ∑ a, signedCut arc X a * z₁ a := by
          simp only [x', mul_sub, Finset.sum_sub_distrib]
        omega
      obtain ⟨z', hz'_box, hz'_core, hz'_dom, hz'_sum⟩ :=
        ih m (by omega) hm_pos x' hx'_box hx'_core
      let eFin : Fin k ≃ Fin (m + 1) := finCongr hk_eq
      let z : Fin k → A → ℤ := fun i => Fin.cons (α := fun _ => A → ℤ) z₁ z' (eFin i)
      refine ⟨z, fun i => ?_, fun i => ?_, fun i => ?_, fun a => ?_⟩
      · dsimp only [z]; exact Fin.cases hz1_box hz'_box (eFin i)
      · dsimp only [z]; exact Fin.cases hz1_core hz'_core (eFin i)
      · dsimp only [z]; exact Fin.cases (hdom_apply z₁ hz1_box hz1_core) hz'_dom (eFin i)
      · calc ∑ i : Fin k, z i a
            = ∑ j : Fin (m + 1), Fin.cons (α := fun _ => A → ℤ) z₁ z' j a :=
                Equiv.sum_comp eFin (fun j => Fin.cons (α := fun _ => A → ℤ) z₁ z' j a)
          _ = z₁ a + ∑ j : Fin m, z' j a := Fin.sum_univ_succ _
          _ = x₀ a := by rw [hz'_sum a]; simp [x']

/--
info: 'DATG.Core.V75CrossPollination.dominated_core_crossing_signedCut_idp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dominated_core_crossing_signedCut_idp

/-- Finite directed multigraph `(V, A)` with source and target maps. -/
structure MultiDigraph (V A : Type*) where
  src : A → V
  tgt : A → V

/-- Arc reversal `D.rev` swapping `src` and `tgt`. -/
def MultiDigraph.rev {V A : Type*} (D : MultiDigraph V A) : MultiDigraph V A :=
  ⟨D.tgt, D.src⟩

/-- Outgoing arcs `δ⁺(U)` of vertex subset `U`. -/
def outArcs {V A : Type*} [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (U : Finset V) : Finset A :=
  Finset.univ.filter fun a => D.src a ∈ U ∧ D.tgt a ∉ U

/-- Incoming arcs `δ⁻(U)` of vertex subset `U`. -/
def inArcs {V A : Type*} [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (U : Finset V) : Finset A :=
  Finset.univ.filter fun a => D.src a ∉ U ∧ D.tgt a ∈ U

/-- Directed cut shores `𝒰(D)`: proper nonempty subsets `U` with `δ⁻(U) = ∅`. -/
def dicutShores {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) : Finset (Finset V) :=
  Finset.univ.filter fun U => U.Nonempty ∧ U ≠ Finset.univ ∧ inArcs D U = ∅

private lemma inArcs_submodular {V E : Type*} [DecidableEq V] [Fintype E]
    (src dst : E → V) (c : E → ℕ) (X W : Finset V) :
    (∑ e ∈ Finset.univ.filter (fun e => src e ∉ X ∩ W ∧ dst e ∈ X ∩ W), c e) +
    (∑ e ∈ Finset.univ.filter (fun e => src e ∉ X ∪ W ∧ dst e ∈ X ∪ W), c e) ≤
    (∑ e ∈ Finset.univ.filter (fun e => src e ∉ X ∧ dst e ∈ X), c e) +
    (∑ e ∈ Finset.univ.filter (fun e => src e ∉ W ∧ dst e ∈ W), c e) := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases h1 : src e ∈ X <;> by_cases h2 : src e ∈ W <;>
    by_cases h3 : dst e ∈ X <;> by_cases h4 : dst e ∈ W <;>
    simp [h1, h2, h3, h4]

/-- **Theorem 1.2a (`edmonds_lovasz_arborescence_peeling`):**
6-line Lovász minimal-tight-set `R`-growth peeling: if every nonempty `Y ⊆ V \ {r}` has
`cap(δ⁻(Y)) ≥ m + 1`, then there exists an integral sub-capacity `t ≤ cap` hitting every
`Y ⊆ V \ {r}` (`t(δ⁻(Y)) ≥ 1`) while preserving `(cap - t)(δ⁻(Y)) ≥ m` for all `Y`! -/
theorem edmonds_lovasz_arborescence_peeling
    {V E : Type*} [Finite V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (r : V) (cap : E → ℕ) (m : ℕ)
    (hcut : ∀ Y : Finset V, Y.Nonempty → r ∉ Y →
      m + 1 ≤ ∑ e ∈ Finset.univ.filter (fun e => src e ∉ Y ∧ dst e ∈ Y), cap e) :
    ∃ t : E → ℕ, (∀ e : E, t e ≤ cap e) ∧
      (∀ Y : Finset V, Y.Nonempty → r ∉ Y →
        1 ≤ ∑ e ∈ Finset.univ.filter (fun e => src e ∉ Y ∧ dst e ∈ Y), t e) ∧
      (∀ Y : Finset V, Y.Nonempty → r ∉ Y →
        m ≤ ∑ e ∈ Finset.univ.filter (fun e => src e ∉ Y ∧ dst e ∈ Y), (cap e - t e)) := by
  classical
  let _instFin : Fintype V := Fintype.ofFinite V
  let d_in : (E → ℕ) → Finset V → ℕ := fun w Y =>
    ∑ e ∈ Finset.univ.filter (fun e => src e ∉ Y ∧ dst e ∈ Y), w e
  suffices hrec : ∀ (n : ℕ) (R : Finset V) (t : E → ℕ),
      (Finset.univ \ R).card = n → r ∈ R →
      (∀ e : E, t e ≤ cap e) →
      (∀ e : E, 0 < t e → src e ∈ R ∧ dst e ∈ R) →
      (∀ Y : Finset V, Y.Nonempty → r ∉ Y → Y ⊆ R → ∃ e : E, 0 < t e ∧ src e ∉ Y ∧ dst e ∈ Y) →
      (∀ Y : Finset V, Y.Nonempty → r ∉ Y → m ≤ d_in (fun e => cap e - t e) Y) →
      ∃ t' : E → ℕ, (∀ e, t' e ≤ cap e) ∧ (∀ Y, Y.Nonempty → r ∉ Y → 1 ≤ d_in t' Y) ∧
        (∀ Y, Y.Nonempty → r ∉ Y → m ≤ d_in (fun e => cap e - t' e) Y) by
    refine hrec (Finset.univ \ ({r} : Finset V)).card {r} (fun _ => 0) rfl
      (Finset.mem_singleton_self r) (fun _ => Nat.zero_le _) (fun _ h => absurd h (Nat.lt_irrefl 0))
      (fun Y hY hrY hYR => by
        obtain ⟨y, hy⟩ := hY
        have := Finset.mem_singleton.mp (hYR hy)
        exact (hrY (this ▸ hy)).elim)
      (fun Y hY hrY => Nat.le_trans (Nat.le_succ m) (by simpa [d_in] using hcut Y hY hrY))
  intro n
  induction n with
  | zero =>
    intro R t hn_zero hrR hle _ hcov hm
    have hR_univ : R = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn_zero
      exact Finset.Subset.antisymm (Finset.subset_univ R) hn_zero
    refine ⟨t, hle, fun Y hY hrY => ?_, hm⟩
    obtain ⟨e, hte, hsrc, hdst⟩ := hcov Y hY hrY (hR_univ ▸ Finset.subset_univ Y)
    exact Nat.le_trans hte (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hsrc, hdst⟩))
  | succ k ih =>
    intro R t hn hrR hle hsupp hcov hm
    let c₁ : E → ℕ := fun e => cap e - t e
    have hc₁_out : ∀ Y : Finset V, Y.Nonempty → r ∉ Y → Disjoint Y R →
        m + 1 ≤ d_in c₁ Y := by
      intro Y hY hrY hdisj
      have heq : d_in c₁ Y = d_in cap Y := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hdst : dst e ∈ Y := (Finset.mem_filter.mp he).2.2
        have hte0 : t e = 0 := by
          by_contra hne
          exact Finset.disjoint_left.mp hdisj hdst (hsupp e (Nat.pos_of_ne_zero hne)).2
        simp [c₁, hte0]
      rw [heq]
      exact hcut Y hY hrY
    let Tight : Finset (Finset V) :=
      Finset.univ.filter fun X => r ∉ X ∧ (X \ R).Nonempty ∧ d_in c₁ X = m
    have hex_arc : ∃ e₀ : E, src e₀ ∈ R ∧ dst e₀ ∉ R ∧ t e₀ < cap e₀ ∧
        ∀ W : Finset V, W.Nonempty → r ∉ W →
          m ≤ d_in (fun e => cap e - Function.update t e₀ (t e₀ + 1) e) W := by
      by_cases hTight : Tight = ∅
      · let Y := Finset.univ \ R
        have hY_ne : Y.Nonempty := by
          rw [← Finset.card_pos, hn]; exact Nat.succ_pos k
        have hrY : r ∉ Y := fun hm' => (Finset.mem_sdiff.mp hm').2 hrR
        have hdisj : Disjoint Y R := disjoint_sdiff_self_left
        have hpos : 1 ≤ d_in c₁ Y := Nat.le_trans (by omega) (hc₁_out Y hY_ne hrY hdisj)
        have hex0 : ∃ e₀ ∈ Finset.univ.filter (fun e => src e ∉ Y ∧ dst e ∈ Y), 0 < c₁ e₀ := by
          by_contra hall
          push Not at hall
          have h0 : d_in c₁ Y = 0 :=
            Finset.sum_eq_zero fun e he => Nat.eq_zero_of_le_zero (hall e he)
          omega
        obtain ⟨e₀, he₀, hc0⟩ := hex0
        rcases Finset.mem_filter.mp he₀ with ⟨_, hsrc, hdst⟩
        have hsrcR : src e₀ ∈ R := by
          by_contra hnot
          exact hsrc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
        have hdstR : dst e₀ ∉ R := (Finset.mem_sdiff.mp hdst).2
        have hlt_cap : t e₀ < cap e₀ := by dsimp only [c₁] at hc0; omega
        refine ⟨e₀, hsrcR, hdstR, hlt_cap, fun W hW hrW => ?_⟩
        by_contra hlt_m
        push Not at hlt_m
        let t' := Function.update t e₀ (t e₀ + 1)
        have hdrop : d_in c₁ W ≤ d_in (fun e => cap e - t' e) W + 1 := by
          simp only [d_in]
          have hle_sum : ∑ e ∈ Finset.univ.filter (fun e => src e ∉ W ∧ dst e ∈ W), c₁ e ≤
              ∑ e ∈ Finset.univ.filter (fun e => src e ∉ W ∧ dst e ∈ W),
                ((cap e - t' e) + (if e = e₀ then 1 else 0)) := by
            refine Finset.sum_le_sum fun e _ => ?_
            by_cases he : e = e₀
            · subst he
              have := hlt_cap
              simp only [c₁, t', Function.update_self, ↓reduceIte]
              omega
            · simp only [c₁, t', Function.update_of_ne he,
                ite_eq_right_iff.mpr (fun h => absurd h he)]
              omega
          rw [Finset.sum_add_distrib] at hle_sum
          have h1 : ∑ e ∈ Finset.univ.filter (fun e => src e ∉ W ∧ dst e ∈ W),
              (if e = e₀ then 1 else 0) ≤ 1 := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            exact Finset.card_le_one.mpr fun a ha b hb =>
              (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
          omega
        have hmW : m ≤ d_in c₁ W := hm W hW hrW
        have hlt_m' : d_in (fun e => cap e - t' e) W < m := hlt_m
        have hW_eq : d_in c₁ W = m := by omega
        have he₀_in : src e₀ ∉ W ∧ dst e₀ ∈ W := by
          by_contra hnot
          have heq_w : d_in (fun e => cap e - t' e) W = d_in c₁ W := by
            refine Finset.sum_congr rfl fun e he => ?_
            have hne : e ≠ e₀ := fun heq => hnot (heq ▸ (Finset.mem_filter.mp he).2)
            simp [t', c₁, Function.update_of_ne hne]
          omega
        have hW_tight : W ∈ Tight := Finset.mem_filter.mpr
          ⟨Finset.mem_univ W, hrW, ⟨dst e₀, Finset.mem_sdiff.mpr ⟨he₀_in.2, hdstR⟩⟩, hW_eq⟩
        rw [hTight] at hW_tight
        exact Finset.notMem_empty W hW_tight
      · have hTight_ne : Tight.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTight
        obtain ⟨X, hXT, hX_min⟩ := Tight.exists_min_image Finset.card hTight_ne
        rcases Finset.mem_filter.mp hXT with ⟨_, hrX, hXR_ne, hX_eq⟩
        have hrXR : r ∉ X \ R := fun hm' => hrX (Finset.mem_sdiff.mp hm').1
        have hdisj : Disjoint (X \ R) R := disjoint_sdiff_self_left
        have hXR_cut : m + 1 ≤ d_in c₁ (X \ R) := hc₁_out (X \ R) hXR_ne hrXR hdisj
        have hdiff_le : d_in c₁ (X \ R) ≤ d_in c₁ X +
            ∑ e ∈ Finset.univ.filter (fun e => src e ∈ X ∩ R ∧ dst e ∈ X \ R), c₁ e := by
          simp only [d_in, Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases hsX : src e ∈ X <;> by_cases hsR : src e ∈ R <;>
            by_cases hdX : dst e ∈ X <;> by_cases hdR : dst e ∈ R <;>
            simp [hsX, hsR, hdX, hdR]
        have hex0 : ∃ e₀ ∈ Finset.univ.filter (fun e => src e ∈ X ∩ R ∧ dst e ∈ X \ R),
            0 < c₁ e₀ := by
          by_contra hall
          push Not at hall
          have h0 : ∑ e ∈ Finset.univ.filter (fun e => src e ∈ X ∩ R ∧ dst e ∈ X \ R), c₁ e = 0 :=
            Finset.sum_eq_zero fun e he => Nat.eq_zero_of_le_zero (hall e he)
          omega
        obtain ⟨e₀, he₀, hc0⟩ := hex0
        rcases Finset.mem_filter.mp he₀ with ⟨_, hsrc_XR, hdst_XR⟩
        have hsrcR : src e₀ ∈ R := (Finset.mem_inter.mp hsrc_XR).2
        have hsrcX : src e₀ ∈ X := (Finset.mem_inter.mp hsrc_XR).1
        have hdstX : dst e₀ ∈ X := (Finset.mem_sdiff.mp hdst_XR).1
        have hdstR : dst e₀ ∉ R := (Finset.mem_sdiff.mp hdst_XR).2
        have hlt_cap : t e₀ < cap e₀ := by dsimp only [c₁] at hc0; omega
        refine ⟨e₀, hsrcR, hdstR, hlt_cap, fun W hW hrW => ?_⟩
        by_contra hlt_m
        push Not at hlt_m
        let t' := Function.update t e₀ (t e₀ + 1)
        have hdrop : d_in c₁ W ≤ d_in (fun e => cap e - t' e) W + 1 := by
          simp only [d_in]
          have hle_sum : ∑ e ∈ Finset.univ.filter (fun e => src e ∉ W ∧ dst e ∈ W), c₁ e ≤
              ∑ e ∈ Finset.univ.filter (fun e => src e ∉ W ∧ dst e ∈ W),
                ((cap e - t' e) + (if e = e₀ then 1 else 0)) := by
            refine Finset.sum_le_sum fun e _ => ?_
            by_cases he : e = e₀
            · subst he
              have := hlt_cap
              simp only [c₁, t', Function.update_self, ↓reduceIte]
              omega
            · simp only [c₁, t', Function.update_of_ne he,
                ite_eq_right_iff.mpr (fun h => absurd h he)]
              omega
          rw [Finset.sum_add_distrib] at hle_sum
          have h1 : ∑ e ∈ Finset.univ.filter (fun e => src e ∉ W ∧ dst e ∈ W),
              (if e = e₀ then 1 else 0) ≤ 1 := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            exact Finset.card_le_one.mpr fun a ha b hb =>
              (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
          omega
        have hmW : m ≤ d_in c₁ W := hm W hW hrW
        have hlt_m' : d_in (fun e => cap e - t' e) W < m := hlt_m
        have hW_eq : d_in c₁ W = m := by omega
        have he₀_in : src e₀ ∉ W ∧ dst e₀ ∈ W := by
          by_contra hnot
          have heq_w : d_in (fun e => cap e - t' e) W = d_in c₁ W := by
            refine Finset.sum_congr rfl fun e he => ?_
            have hne : e ≠ e₀ := fun heq => hnot (heq ▸ (Finset.mem_filter.mp he).2)
            simp [t', c₁, Function.update_of_ne hne]
          omega
        have hsubmod := inArcs_submodular src dst c₁ X W
        have hXW_ne : (X ∩ W).Nonempty := ⟨dst e₀, Finset.mem_inter.mpr ⟨hdstX, he₀_in.2⟩⟩
        have hrXW : r ∉ X ∩ W := fun hm' => hrX (Finset.mem_inter.mp hm').1
        have hXUW_ne : (X ∪ W).Nonempty := ⟨src e₀, Finset.mem_union_left W hsrcX⟩
        have hrXUW : r ∉ X ∪ W := fun hm' => by
          rcases Finset.mem_union.mp hm' with h | h
          · exact hrX h
          · exact hrW h
        have hm_I : m ≤ d_in c₁ (X ∩ W) := hm (X ∩ W) hXW_ne hrXW
        have hm_U : m ≤ d_in c₁ (X ∪ W) := hm (X ∪ W) hXUW_ne hrXUW
        have hI_eq : d_in c₁ (X ∩ W) = m := by
          dsimp only [d_in] at hX_eq hW_eq hm_I hm_U ⊢
          omega
        have hXW_tight : X ∩ W ∈ Tight := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrXW,
          ⟨dst e₀, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hdstX, he₀_in.2⟩, hdstR⟩⟩, hI_eq⟩
        have hcard_lt : (X ∩ W).card < X.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
            fun heq => he₀_in.1 (Finset.mem_inter.mp (heq.symm ▸ hsrcX)).2⟩)
        have hle_min := hX_min (X ∩ W) hXW_tight
        omega
    obtain ⟨e₀, hsrcR, hdstR, hlt_cap, hm'⟩ := hex_arc
    let t' := Function.update t e₀ (t e₀ + 1)
    let R' := insert (dst e₀) R
    have hn' : (Finset.univ \ R').card = k := by
      have hsub : (Finset.univ \ R : Finset V) = insert (dst e₀) (Finset.univ \ R') := by
        ext v
        simp only [R', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases h : v = dst e₀
        · subst h; simp [hdstR]
        · simp [h]
      have hnot : dst e₀ ∉ Finset.univ \ R' := fun h =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
      rw [hsub, Finset.card_insert_of_notMem hnot] at hn
      omega
    refine ih R' t' hn' (Finset.mem_insert_of_mem hrR) ?_ ?_ ?_ hm'
    · intro e
      by_cases he : e = e₀
      · subst he; simp only [t', Function.update_self]; omega
      · simp only [t', Function.update_of_ne he]; exact hle e
    · intro e hte
      by_cases he : e = e₀
      · subst he; exact ⟨Finset.mem_insert_of_mem hsrcR, Finset.mem_insert_self _ _⟩
      · simp only [t', Function.update_of_ne he] at hte
        have hs := hsupp e hte
        exact ⟨Finset.mem_insert_of_mem hs.1, Finset.mem_insert_of_mem hs.2⟩
    · intro Y hY hrY hYR'
      by_cases hYR_ne : (Y ∩ R).Nonempty
      · have hrYR : r ∉ Y ∩ R := fun hm' => hrY (Finset.mem_inter.mp hm').1
        obtain ⟨e, hte, hsrc, hdst⟩ := hcov (Y ∩ R) hYR_ne hrYR Finset.inter_subset_right
        refine ⟨e, ?_, fun hsrcY => hsrc (Finset.mem_inter.mpr ⟨hsrcY, (hsupp e hte).1⟩),
          Finset.mem_inter.mp hdst |>.1⟩
        by_cases he : e = e₀
        · subst he; simp only [t', Function.update_self]; omega
        · simp only [t', Function.update_of_ne he]; exact hte
      · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hYR_ne
        have hY_eq : Y = {dst e₀} := by
          ext v
          constructor
          · intro hv
            have hvr := hYR' hv
            rcases Finset.mem_insert.mp hvr with rfl | hvR
            · exact Finset.mem_singleton_self _
            · exact (Finset.disjoint_left.mp hYR_ne hv hvR).elim
          · intro hv
            rw [Finset.mem_singleton.mp hv]
            obtain ⟨y, hy⟩ := hY
            have hyr := hYR' hy
            rcases Finset.mem_insert.mp hyr with rfl | hyR
            · exact hy
            · exact (Finset.disjoint_left.mp hYR_ne hy hyR).elim
        refine ⟨e₀, ?_, ?_, hY_eq ▸ Finset.mem_singleton_self _⟩
        · simp [t']
        · rw [hY_eq, Finset.mem_singleton]
          intro h; exact hdstR (h ▸ hsrcR)

/--
info: 'DATG.Core.V75CrossPollination.edmonds_lovasz_arborescence_peeling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms edmonds_lovasz_arborescence_peeling

/-- **Theorem 1.2b (`edmonds_lovasz_intersecting_dicut_nonintegral_peel_idp`):**
All-`k` Integer Decomposition Property for ALL intersecting (`∃ s*, ∀ U ∈ 𝒰(D), s* ∈ U`)
and co-intersecting (single-sink: `∃ t*, ∀ U ∈ 𝒰(D), t* ∉ U`) capacitated multidigraphs `D`,
straight through possibly non-integral `P_peel` via Reverse-Arc Arborescence Lift! -/
theorem edmonds_lovasz_intersecting_dicut_nonintegral_peel_idp
    {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A)
    (hroot : (∃ sStar : V, ∀ U ∈ dicutShores D, sStar ∈ U) ∨
             (∃ tStar : V, ∀ U ∈ dicutShores D, tStar ∉ U))
    (k : ℕ) (hk : 1 ≤ k) (w₀ : A → ℕ)
    (hpack : ∀ U ∈ dicutShores D, k ≤ ∑ a ∈ outArcs D U, w₀ a) :
    ∃ d : Fin k → A → ℕ,
      (∀ i a, d i a ≤ 1) ∧
      (∀ i, ∀ U ∈ dicutShores D, 1 ≤ ∑ a ∈ outArcs D U, d i a) ∧
      (∀ a, ∑ i : Fin k, d i a ≤ w₀ a) := by
  have hsingle_src : ∀ (D' : MultiDigraph V A) (sStar : V),
      (∀ U ∈ dicutShores D', sStar ∈ U) →
      ∀ (m : ℕ), 1 ≤ m → ∀ w : A → ℕ,
        (∀ U ∈ dicutShores D', m ≤ ∑ a ∈ outArcs D' U, w a) →
        ∃ d : Fin m → A → ℕ,
          (∀ i a, d i a ≤ 1) ∧
          (∀ i, ∀ U ∈ dicutShores D', 1 ≤ ∑ a ∈ outArcs D' U, d i a) ∧
          (∀ a, ∑ i : Fin m, d i a ≤ w a) := by
    intro D' sStar hsStar m
    induction m with
    | zero => intro h0; omega
    | succ m' ih =>
      intro _ w hw
      by_cases hm0 : m' = 0
      · subst hm0
        refine ⟨fun _ a => min (w a) 1, fun _ _ => Nat.min_le_right _ _, fun _ U hU => ?_,
          fun a => by simp⟩
        by_cases hex : ∃ a ∈ outArcs D' U, 1 ≤ w a
        · obtain ⟨a, haU, hwa⟩ := hex
          have hle : min (w a) 1 ≤ ∑ a ∈ outArcs D' U, min (w a) 1 :=
            Finset.single_le_sum (f := fun a => min (w a) 1) (fun _ _ => Nat.zero_le _) haU
          exact le_trans (by omega : 1 ≤ min (w a) 1) hle
        · push Not at hex
          have h0 : ∑ a ∈ outArcs D' U, w a = 0 := Finset.sum_eq_zero fun a ha => by
            have := hex a ha; omega
          have := hw U hU
          omega
      · have hm'_pos : 1 ≤ m' := Nat.pos_of_ne_zero hm0
        let srcH : A ⊕ A → V
          | Sum.inl a => D'.src a
          | Sum.inr a => D'.tgt a
        let dstH : A ⊕ A → V
          | Sum.inl a => D'.tgt a
          | Sum.inr a => D'.src a
        let capH : A ⊕ A → ℕ
          | Sum.inl a => min (w a) (m' + 1)
          | Sum.inr _ => m' + 1
        have hcutH : ∀ Y : Finset V, Y.Nonempty → sStar ∉ Y →
            m' + 1 ≤ ∑ e ∈ Finset.univ.filter (fun e => srcH e ∉ Y ∧ dstH e ∈ Y), capH e := by
          intro Y hY hrsY
          by_cases hrev_ex : ∃ a : A, D'.src a ∈ Y ∧ D'.tgt a ∉ Y
          · obtain ⟨a, ha_src, ha_tgt⟩ := hrev_ex
            have ha_in : srcH (Sum.inr a) ∉ Y ∧ dstH (Sum.inr a) ∈ Y := ⟨ha_tgt, ha_src⟩
            have hle : capH (Sum.inr a) ≤
                ∑ e ∈ Finset.univ.filter (fun e => srcH e ∉ Y ∧ dstH e ∈ Y), capH e :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_in⟩)
            simpa [capH] using hle
          · push Not at hrev_ex
            have hV_sub : Finset.univ \ Y ∈ dicutShores D' := by
              dsimp only [dicutShores]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨sStar, Finset.mem_sdiff.mpr
                ⟨Finset.mem_univ sStar, hrsY⟩⟩, ?_, ?_⟩
              · intro heq
                obtain ⟨y, hy⟩ := hY
                have h1 : y ∈ Finset.univ \ Y := by rw [heq]; exact Finset.mem_univ y
                exact (Finset.mem_sdiff.mp h1).2 hy
              · rw [inArcs, Finset.filter_eq_empty_iff]
                intro a _ ⟨hns, hdt⟩
                have hsY : D'.src a ∈ Y := by
                  by_contra hnot
                  exact hns (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
                have htY : D'.tgt a ∉ Y := (Finset.mem_sdiff.mp hdt).2
                exact htY (hrev_ex a hsY)
            have hw_bound := hw (Finset.univ \ Y) hV_sub
            have hout_eq : outArcs D' (Finset.univ \ Y) =
                Finset.univ.filter (fun a : A => D'.src a ∉ Y ∧ D'.tgt a ∈ Y) := by
              ext a
              simp [outArcs, Finset.mem_sdiff]
            rw [hout_eq] at hw_bound
            have hmin_le : m' + 1 ≤
                ∑ a ∈ Finset.univ.filter (fun a : A => D'.src a ∉ Y ∧ D'.tgt a ∈ Y),
                  min (w a) (m' + 1) := by
              by_cases hbig : ∃ a ∈ Finset.univ.filter (fun a : A => D'.src a ∉ Y ∧ D'.tgt a ∈ Y),
                  m' + 1 ≤ w a
              · obtain ⟨a, ha, hwa⟩ := hbig
                have hle : min (w a) (m' + 1) ≤
                    ∑ a ∈ Finset.univ.filter (fun a : A => D'.src a ∉ Y ∧ D'.tgt a ∈ Y),
                      min (w a) (m' + 1) :=
                  Finset.single_le_sum (f := fun a => min (w a) (m' + 1))
                    (fun _ _ => Nat.zero_le _) ha
                exact le_trans (by omega : m' + 1 ≤ min (w a) (m' + 1)) hle
              · push Not at hbig
                have heq : (∑ a ∈ Finset.univ.filter (fun a : A => D'.src a ∉ Y ∧ D'.tgt a ∈ Y),
                    min (w a) (m' + 1)) =
                    ∑ a ∈ Finset.univ.filter (fun a : A => D'.src a ∉ Y ∧ D'.tgt a ∈ Y), w a :=
                  Finset.sum_congr rfl fun a ha => min_eq_left (Nat.le_of_lt (hbig a ha))
                rw [heq]
                exact hw_bound
            refine le_trans hmin_le ?_
            have himg :
                (Finset.univ.filter (fun a : A => D'.src a ∉ Y ∧ D'.tgt a ∈ Y)).image Sum.inl ⊆
                  Finset.univ.filter (fun e => srcH e ∉ Y ∧ dstH e ∈ Y) := by
              intro e he
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
              rcases Finset.mem_filter.mp ha with ⟨_, h1, h2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
            calc ∑ a ∈ Finset.univ.filter (fun a : A => D'.src a ∉ Y ∧ D'.tgt a ∈ Y),
                  min (w a) (m' + 1)
                = ∑ e ∈ (Finset.univ.filter
                      (fun a : A => D'.src a ∉ Y ∧ D'.tgt a ∈ Y)).image Sum.inl,
                    capH e := by
                  rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
              _ ≤ ∑ e ∈ Finset.univ.filter (fun e => srcH e ∉ Y ∧ dstH e ∈ Y), capH e :=
                  Finset.sum_le_sum_of_subset himg
        obtain ⟨t, ht_le, ht_cov, ht_rem⟩ :=
          edmonds_lovasz_arborescence_peeling srcH dstH sStar capH m' hcutH
        let z : A → ℕ := fun a => if 1 ≤ t (Sum.inl a) then 1 else 0
        have hz_le1 : ∀ a, z a ≤ 1 := fun a => by dsimp only [z]; split_ifs <;> omega
        have hz_le_w : ∀ a, z a ≤ w a := fun a => by
          dsimp only [z]
          split_ifs with h
          · have h1 := ht_le (Sum.inl a)
            dsimp only [capH] at h1
            omega
          · exact Nat.zero_le _
        have hz_cov : ∀ U ∈ dicutShores D', 1 ≤ ∑ a ∈ outArcs D' U, z a := by
          intro U hU
          dsimp only [dicutShores] at hU
          have hU_mem := Finset.mem_filter.mp hU
          let Y := Finset.univ \ U
          have hY_ne : Y.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            exact hU_mem.2.2.1 (Finset.Subset.antisymm (Finset.subset_univ U) hemp)
          have hrsY : sStar ∉ Y := fun hm => (Finset.mem_sdiff.mp hm).2 (hsStar U hU)
          have htc := ht_cov Y hY_ne hrsY
          have hex_t : ∃ e ∈ Finset.univ.filter (fun e => srcH e ∉ Y ∧ dstH e ∈ Y), 1 ≤ t e := by
            by_contra hall
            push Not at hall
            have h0 : ∑ e ∈ Finset.univ.filter (fun e => srcH e ∉ Y ∧ dstH e ∈ Y), t e = 0 :=
              Finset.sum_eq_zero fun e he => Nat.eq_zero_of_le_zero (by have := hall e he; omega)
            omega
          obtain ⟨e, he, hte⟩ := hex_t
          rcases Finset.mem_filter.mp he with ⟨_, hsrc, hdst⟩
          rcases e with a | a
          · have ha_out : a ∈ outArcs D' U := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_, (Finset.mem_sdiff.mp hdst).2⟩
              by_contra hnot
              exact hsrc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
            have hz1 : z a = 1 := by simp [z, hte]
            have hle : z a ≤ ∑ a ∈ outArcs D' U, z a :=
              Finset.single_le_sum (f := z) (fun _ _ => Nat.zero_le _) ha_out
            omega
          · exfalso
            have ha_in : a ∈ inArcs D' U := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_, ?_⟩
              · exact (Finset.mem_sdiff.mp hdst).2
              · by_contra hnot
                exact hsrc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
            rw [hU_mem.2.2.2] at ha_in
            exact Finset.notMem_empty a ha_in
        let w' : A → ℕ := fun a => w a - z a
        have hw'_cov : ∀ U ∈ dicutShores D', m' ≤ ∑ a ∈ outArcs D' U, w' a := by
          intro U hU
          dsimp only [dicutShores] at hU
          have hU_mem := Finset.mem_filter.mp hU
          let Y := Finset.univ \ U
          have hY_ne : Y.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            exact hU_mem.2.2.1 (Finset.Subset.antisymm (Finset.subset_univ U) hemp)
          have hrsY : sStar ∉ Y := fun hm => (Finset.mem_sdiff.mp hm).2 (hsStar U hU)
          have hrem := ht_rem Y hY_ne hrsY
          have hfilt_eq : Finset.univ.filter (fun e : A ⊕ A => srcH e ∉ Y ∧ dstH e ∈ Y) =
              (outArcs D' U).image Sum.inl := by
            ext e
            rcases e with a | a
            · simp [srcH, dstH, Y, outArcs, Finset.mem_sdiff]
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, srcH, dstH, Y,
                Finset.mem_sdiff, Finset.mem_image, reduceCtorEq, and_false, exists_false,
                iff_false, not_and]
              intro ht hns
              have ha_in : a ∈ inArcs D' U := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, hns, ?_⟩
                by_contra hnot; exact ht hnot
              rw [hU_mem.2.2.2] at ha_in
              exact Finset.notMem_empty a ha_in
          rw [hfilt_eq, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)] at hrem
          refine le_trans hrem (Finset.sum_le_sum fun a _ => ?_)
          dsimp only [capH, w', z]
          split_ifs with h
          · omega
          · omega
        obtain ⟨d', hd'_1, hd'_cov, hd'_w⟩ := ih hm'_pos w' hw'_cov
        refine ⟨Fin.cons z d', fun i a => Fin.cases (hz_le1 a) (fun j => hd'_1 j a) i,
          fun i => Fin.cases hz_cov hd'_cov i, fun a => ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have h1 := hd'_w a
        have h2 := hz_le_w a
        dsimp only [w'] at h1
        omega
  rcases hroot with ⟨sStar, hs⟩ | ⟨tStar, ht⟩
  · exact hsingle_src D sStar hs k hk w₀ hpack
  · have hrev_shores : ∀ W ∈ dicutShores D.rev, tStar ∈ W ∧ Finset.univ \ W ∈ dicutShores D := by
      intro W hW
      dsimp only [dicutShores] at hW ⊢
      rcases Finset.mem_filter.mp hW with ⟨_, hW_ne, hW_nu, hW_in⟩
      have hW_compl_ne : (Finset.univ \ W).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hW_nu (Finset.Subset.antisymm (Finset.subset_univ W) hemp)
      have hW_compl_nu : Finset.univ \ W ≠ Finset.univ := by
        intro heq
        obtain ⟨w, hw⟩ := hW_ne
        have h1 : w ∈ Finset.univ \ W := by rw [heq]; exact Finset.mem_univ w
        exact (Finset.mem_sdiff.mp h1).2 hw
      have hW_compl_in : inArcs D (Finset.univ \ W) = ∅ := by
        rw [inArcs, Finset.filter_eq_empty_iff]
        intro a _ ⟨h1, h2⟩
        have ha_rev : a ∈ inArcs D.rev W := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_sdiff.mp h2).2, ?_⟩
          by_contra hnot; exact h1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
        rw [hW_in] at ha_rev
        exact Finset.notMem_empty a ha_rev
      have hcompl_in_D : Finset.univ \ W ∈ dicutShores D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_compl_ne, hW_compl_nu, hW_compl_in⟩
      refine ⟨?_, hcompl_in_D⟩
      by_contra hnot
      exact ht (Finset.univ \ W) hcompl_in_D (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
    have hout_rev : ∀ W : Finset V, outArcs D.rev W = outArcs D (Finset.univ \ W) := fun W => by
      ext a
      simp [outArcs, MultiDigraph.rev, Finset.mem_sdiff, and_comm]
    have hpack_rev : ∀ W ∈ dicutShores D.rev, k ≤ ∑ a ∈ outArcs D.rev W, w₀ a := fun W hW => by
      rw [hout_rev W]
      exact hpack _ (hrev_shores W hW).2
    obtain ⟨d, hd1, hd_cov, hd_w⟩ :=
      hsingle_src D.rev tStar (fun W hW => (hrev_shores W hW).1) k hk w₀ hpack_rev
    refine ⟨d, hd1, fun i U hU => ?_, hd_w⟩
    have hcompl_rev : Finset.univ \ U ∈ dicutShores D.rev := by
      dsimp only [dicutShores] at hU ⊢
      rcases Finset.mem_filter.mp hU with ⟨_, hU_ne, hU_nu, hU_in⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hU_nu (Finset.Subset.antisymm (Finset.subset_univ U) hemp)
      · intro heq
        obtain ⟨u, hu⟩ := hU_ne
        have h1 : u ∈ Finset.univ \ U := by rw [heq]; exact Finset.mem_univ u
        exact (Finset.mem_sdiff.mp h1).2 hu
      · rw [inArcs, Finset.filter_eq_empty_iff]
        intro a _ ⟨h1, h2⟩
        have ha_in : a ∈ inArcs D U := by
          simp only [inArcs, MultiDigraph.rev] at h1 h2 ⊢
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · exact (Finset.mem_sdiff.mp h2).2
          · by_contra hnot; exact h1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
        rw [hU_in] at ha_in
        exact Finset.notMem_empty a ha_in
    have hcov := hd_cov i (Finset.univ \ U) hcompl_rev
    rwa [hout_rev, show Finset.univ \ (Finset.univ \ U) = U from by ext v; simp] at hcov

/--
info: 'DATG.Core.V75CrossPollination.edmonds_lovasz_intersecting_dicut_nonintegral_peel_idp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms edmonds_lovasz_intersecting_dicut_nonintegral_peel_idp

/-- One-sided Lucchesi–Younger dijoin polytope `P_one(D, w₀)`:
`{z : A → ℝ | 0 ≤ z ≤ min(w₀, 1) ∧ ∀ U ∈ 𝒰(D), 1 ≤ z(δ⁺ U)}`. -/
def OneSidedDijoinPoly {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (w₀ : A → ℕ) : Set (A → ℝ) :=
  BoxPoly (signedCutMatrix (dicutShores D) (fun a => (D.src a, D.tgt a)))
    (fun _ => 0) (fun a => min (w₀ a : ℤ) 1) (fun _ => 1)
    (fun _ => (Fintype.card A : ℤ) + 1)

/-- Normalized excess `s_Y = w₀(δ⁺ Y) - k` for `Y ∈ dicutShores D`. -/
def dicutExcess {V A : Type*} [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (w₀ : A → ℕ) (k : ℕ) (Y : Finset V) : ℕ :=
  (∑ a ∈ outArcs D Y, w₀ a) - k

private lemma dicutShores_isCrossingFamily {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) : IsCrossingFamily (dicutShores D) := by
  intro X hX Y hY hXY
  dsimp only [dicutShores] at hX hY ⊢
  rcases Finset.mem_filter.mp hX with ⟨_, _, _, hXin⟩
  rcases Finset.mem_filter.mp hY with ⟨_, _, _, hYin⟩
  have hnot_univ : ∀ Z : Finset V, Z ⊆ X ∪ Y → Z ≠ Finset.univ := fun Z hZ heq => by
    obtain ⟨v, hv⟩ := hXY.2.2.2
    have hmem : v ∈ Z := heq ▸ Finset.mem_univ v
    exact (Finset.mem_sdiff.mp hv).2 (hZ hmem)
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXY.1,
      hnot_univ (X ∩ Y) (Finset.inter_subset_left.trans Finset.subset_union_left), ?_⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXY.1.mono Finset.inter_subset_union,
      hnot_univ (X ∪ Y) Subset.rfl, ?_⟩⟩
  · rw [inArcs, Finset.filter_eq_empty_iff]
    intro a _ ⟨hns, hdt⟩
    rcases Finset.mem_inter.mp hdt with ⟨hdX, hdY⟩
    by_cases hsX : D.src a ∈ X
    · have hsY : D.src a ∉ Y := fun h => hns (Finset.mem_inter.mpr ⟨hsX, h⟩)
      have haY : a ∈ inArcs D Y := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hsY, hdY⟩
      rw [hYin] at haY; exact Finset.notMem_empty a haY
    · have haX : a ∈ inArcs D X := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hsX, hdX⟩
      rw [hXin] at haX; exact Finset.notMem_empty a haX
  · rw [inArcs, Finset.filter_eq_empty_iff]
    intro a _ ⟨hns, hdt⟩
    have hsX : D.src a ∉ X := fun h => hns (Finset.mem_union_left Y h)
    have hsY : D.src a ∉ Y := fun h => hns (Finset.mem_union_right X h)
    rcases Finset.mem_union.mp hdt with hdX | hdY
    · have haX : a ∈ inArcs D X := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hsX, hdX⟩
      rw [hXin] at haX; exact Finset.notMem_empty a haX
    · have haY : a ∈ inArcs D Y := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hsY, hdY⟩
      rw [hYin] at haY; exact Finset.notMem_empty a haY

private lemma signedCut_dicut_eq_sum_outArcs {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) {U : Finset V} (hU : U ∈ dicutShores D) (x : A → ℝ) :
    ∑ a : A, (signedCut (fun a => (D.src a, D.tgt a)) U a : ℝ) * x a = ∑ a ∈ outArcs D U, x a := by
  dsimp only [dicutShores] at hU
  have hU_in : inArcs D U = ∅ := (Finset.mem_filter.mp hU).2.2.2
  have hterm : ∀ a : A, (signedCut (fun a => (D.src a, D.tgt a)) U a : ℝ) * x a =
      if a ∈ outArcs D U then x a else 0 := by
    intro a
    by_cases hs : D.src a ∈ U <;> by_cases ht : D.tgt a ∈ U
    · simp [signedCut, outArcs, hs, ht]
    · simp [signedCut, outArcs, hs, ht]
    · exfalso
      have ha_in : a ∈ inArcs D U := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hs, ht⟩
      rw [hU_in] at ha_in
      exact Finset.notMem_empty a ha_in
    · simp [signedCut, outArcs, hs, ht]
  rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_filter]
  simp

/-- **Theorem 1.3 (`oneSided_excess_budget_nonintegral_peel_idp`):**
Universal integrality of the one-sided polytope `P_one(D, w₀)` + violation potential `Φ_viol`:
1. `P_one(D, w₀)` ALWAYS attains its minimum at an integral dijoin `z : A → ℕ` for every `c`.
2. For `k ≥ 2`, if non-singleton excess budget satisfies `∑_{Y ∈ ℳ_bad} s_Y / (s_Y + 1) < 2`,
   minimizing `Φ_viol` over `P_one(D, w₀)` extracts an integral dijoin `z` inside the (possibly
   non-integral!) peeling polytope `1 ≤ z(δ⁺ U) ≤ w₀(δ⁺ U) - (k - 1)`, and the `(k - 1)`-truncated
   residual `w'(a) = min(w₀(a) - z(a), k - 1)` preserves `s'_Y ≤ s_Y` and `∑ s'_Y / (s'_Y + 1) < 2`.
3. Inductively all the way `k → k - 1 → ... → 1`, `w₀` admits a full `k`-dijoin packing! -/
theorem oneSided_excess_budget_nonintegral_peel_idp
    {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A)
    (ℳ_bad : Finset (Finset V)) (hbad_sub : ℳ_bad ⊆ dicutShores D) :
    (∀ (w₀ : A → ℕ) (c : A → ℝ), (OneSidedDijoinPoly D w₀).Nonempty →
      ∃ z : A → ℕ, (fun a => (z a : ℝ)) ∈ OneSidedDijoinPoly D w₀ ∧
        ∀ x ∈ OneSidedDijoinPoly D w₀, ∑ a : A, c a * (z a : ℝ) ≤ ∑ a : A, c a * x a) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (w₀ : A → ℕ),
      (∀ a, w₀ a ≤ k) →
      (∀ U ∈ dicutShores D, k ≤ ∑ a ∈ outArcs D U, w₀ a) →
      (∀ U ∈ dicutShores D, (∃ Y ∈ ℳ_bad, outArcs D U = outArcs D Y) ∨
        ((outArcs D U).filter (fun a => 0 < w₀ a)).card ≤ 1) →
      (∑ Y ∈ ℳ_bad, ((dicutExcess D w₀ k Y : ℚ) / ((dicutExcess D w₀ k Y : ℚ) + 1))) < 2 →
      (2 ≤ k → ∃ z : A → ℕ, (∀ a, z a ≤ min (w₀ a) 1) ∧
        (∀ U ∈ dicutShores D, 1 ≤ ∑ a ∈ outArcs D U, z a ∧
          ∑ a ∈ outArcs D U, z a ≤ (∑ a ∈ outArcs D U, w₀ a) - (k - 1)) ∧
        let w' := fun a => min (w₀ a - z a) (k - 1)
        (∀ a, w' a ≤ k - 1) ∧
        (∀ U ∈ dicutShores D, k - 1 ≤ ∑ a ∈ outArcs D U, w' a) ∧
        (∀ Y ∈ ℳ_bad, dicutExcess D w' (k - 1) Y ≤ dicutExcess D w₀ k Y) ∧
        (∑ Y ∈ ℳ_bad, ((dicutExcess D w' (k - 1) Y : ℚ) / ((dicutExcess D w' (k - 1) Y : ℚ) + 1))) ≤
          (∑ Y ∈ ℳ_bad, ((dicutExcess D w₀ k Y : ℚ) / ((dicutExcess D w₀ k Y : ℚ) + 1)))) ∧
      ∃ d : Fin k → A → ℕ,
        (∀ i a, d i a ≤ 1) ∧
        (∀ i, ∀ U ∈ dicutShores D, 1 ≤ ∑ a ∈ outArcs D U, d i a) ∧
        (∀ a, ∑ i : Fin k, d i a ≤ w₀ a)) := by
  classical
  let arc : A → V × V := fun a => (D.src a, D.tgt a)
  have hone_int : ∀ (w₀ : A → ℕ) (c : A → ℝ), (OneSidedDijoinPoly D w₀).Nonempty →
      ∃ z : A → ℕ, (fun a => (z a : ℝ)) ∈ OneSidedDijoinPoly D w₀ ∧
        ∀ x ∈ OneSidedDijoinPoly D w₀, ∑ a : A, c a * (z a : ℝ) ≤ ∑ a : A, c a * x a := by
    intro w₀ c hne
    have htight_cl : ∀ x ∈ OneSidedDijoinPoly D w₀,
        IsCrossingFamily ((dicutShores D).filter fun X => ∃ hX : X ∈ dicutShores D,
          (∑ a : A, (signedCut arc X a : ℝ) * x a = ((1 : ℤ) : ℝ)) ∨
          (∑ a : A, (signedCut arc X a : ℝ) * x a = (((Fintype.card A + 1 : ℕ) : ℤ) : ℝ))) := by
      intro x hxP X hXT Y hYT hXY
      rcases Finset.mem_filter.mp hXT with ⟨hXD, _, hXt⟩
      rcases Finset.mem_filter.mp hYT with ⟨hYD, _, hYt⟩
      have hx_le1 : ∀ a : A, x a ≤ 1 := fun a => by
        have hb := (hxP.1 a).2
        have hm : (min (w₀ a : ℤ) 1 : ℝ) ≤ 1 := by exact_mod_cast min_le_right (w₀ a : ℤ) 1
        exact le_trans (by simpa using hb) hm
      have hstrict_lt : ∀ Z ∈ dicutShores D,
          ∑ a : A, (signedCut arc Z a : ℝ) * x a < ((Fintype.card A + 1 : ℕ) : ℝ) := by
        intro Z hZD
        rw [signedCut_dicut_eq_sum_outArcs D hZD x]
        calc ∑ a ∈ outArcs D Z, x a
            ≤ ∑ _a ∈ outArcs D Z, (1 : ℝ) := Finset.sum_le_sum fun a _ => hx_le1 a
          _ = ((outArcs D Z).card : ℝ) := by simp
          _ ≤ (Fintype.card A : ℝ) := by exact_mod_cast Finset.card_le_univ (outArcs D Z)
          _ < ((Fintype.card A + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hx_eq1 : ∑ a : A, (signedCut arc X a : ℝ) * x a = 1 := by
        rcases hXt with h | h
        · simpa using h
        · exfalso; have hlt := hstrict_lt X hXD; push_cast at h hlt; linarith
      have hy_eq1 : ∑ a : A, (signedCut arc Y a : ℝ) * x a = 1 := by
        rcases hYt with h | h
        · simpa using h
        · exfalso; have hlt := hstrict_lt Y hYD; push_cast at h hlt; linarith
      obtain ⟨hI_mem, hU_mem⟩ := dicutShores_isCrossingFamily D X hXD Y hYD hXY
      have hI_ge : (1 : ℝ) ≤ ∑ a : A, (signedCut arc (X ∩ Y) a : ℝ) * x a := by
        simpa [signedCutMatrix] using (hxP.2 ⟨X ∩ Y, hI_mem⟩).1
      have hU_ge : (1 : ℝ) ≤ ∑ a : A, (signedCut arc (X ∪ Y) a : ℝ) * x a := by
        simpa [signedCutMatrix] using (hxP.2 ⟨X ∪ Y, hU_mem⟩).1
      have hmod : ∑ a : A, (signedCut arc X a : ℝ) * x a +
          ∑ a : A, (signedCut arc Y a : ℝ) * x a =
          ∑ a : A, (signedCut arc (X ∩ Y) a : ℝ) * x a +
          ∑ a : A, (signedCut arc (X ∪ Y) a : ℝ) * x a := by
        simp only [← Finset.sum_add_distrib, ← add_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        have := congrArg (Int.cast (R := ℝ)) (signedCut_add_inter_union arc X Y a)
        push_cast at this; rw [this]
      exact ⟨Finset.mem_filter.mpr ⟨hI_mem, hI_mem, Or.inl (by norm_num; linarith)⟩,
        Finset.mem_filter.mpr ⟨hU_mem, hU_mem, Or.inl (by norm_num; linarith)⟩⟩
    obtain ⟨zZ, hzZ_P, hzZ_min⟩ := crossing_closed_tight_boxPoly_exists_int_min
      (dicutShores D) arc (fun _ => 0) (fun a => min (w₀ a : ℤ) 1)
      (fun _ => 1) (fun _ => (Fintype.card A : ℤ) + 1) c hne htight_cl
    let z : A → ℕ := fun a => (zZ a).toNat
    have hz_eq : ∀ a : A, (z a : ℤ) = zZ a := fun a => by
      have h0 : (0 : ℝ) ≤ (zZ a : ℝ) := by simpa using (hzZ_P.1 a).1
      have h0Z : 0 ≤ zZ a := by exact_mod_cast h0
      exact Int.toNat_of_nonneg h0Z
    have hfun_eq : (fun a => (z a : ℝ)) = fun a => (zZ a : ℝ) := by
      funext a; exact_mod_cast hz_eq a
    refine ⟨z, hfun_eq ▸ hzZ_P, fun x hx => ?_⟩
    simp_rw [congrFun hfun_eq]
    exact hzZ_min x hx
  have hstep : ∀ (k : ℕ), 2 ≤ k → ∀ (w₀ : A → ℕ),
      (∀ a, w₀ a ≤ k) →
      (∀ U ∈ dicutShores D, k ≤ ∑ a ∈ outArcs D U, w₀ a) →
      (∀ U ∈ dicutShores D, (∃ Y ∈ ℳ_bad, outArcs D U = outArcs D Y) ∨
        ((outArcs D U).filter (fun a => 0 < w₀ a)).card ≤ 1) →
      (∑ Y ∈ ℳ_bad, ((dicutExcess D w₀ k Y : ℚ) / ((dicutExcess D w₀ k Y : ℚ) + 1))) < 2 →
      ∃ z : A → ℕ, (∀ a, z a ≤ min (w₀ a) 1) ∧
        (∀ U ∈ dicutShores D, 1 ≤ ∑ a ∈ outArcs D U, z a ∧
          ∑ a ∈ outArcs D U, z a ≤ (∑ a ∈ outArcs D U, w₀ a) - (k - 1)) ∧
        let w' := fun a => min (w₀ a - z a) (k - 1)
        (∀ a, w' a ≤ k - 1) ∧
        (∀ U ∈ dicutShores D, k - 1 ≤ ∑ a ∈ outArcs D U, w' a) ∧
        (∀ Y ∈ ℳ_bad, dicutExcess D w' (k - 1) Y ≤ dicutExcess D w₀ k Y) ∧
        (∑ Y ∈ ℳ_bad, ((dicutExcess D w' (k - 1) Y : ℚ) / ((dicutExcess D w' (k - 1) Y : ℚ) + 1))) ≤
          (∑ Y ∈ ℳ_bad, ((dicutExcess D w₀ k Y : ℚ) / ((dicutExcess D w₀ k Y : ℚ) + 1))) := by
    intro k hk2 w₀ hw₀_le hpack hbad_cov hbudget
    let x₀ : A → ℝ := fun a => (w₀ a : ℝ) / (k : ℝ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hx₀_mem : x₀ ∈ OneSidedDijoinPoly D w₀ := by
      refine ⟨fun a => ?_, fun U => ?_⟩
      · have h0 : (0 : ℝ) ≤ x₀ a := div_nonneg (Nat.cast_nonneg _) (le_of_lt hk_pos)
        have hle_w : x₀ a ≤ (w₀ a : ℝ) :=
          div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ k))
        have hle_1 : x₀ a ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hw₀_le a)
        simp only [Int.cast_zero, Int.cast_min, Int.cast_natCast, Int.cast_one, le_min_iff]
        exact ⟨h0, hle_w, hle_1⟩
      · simp only [signedCutMatrix, Matrix.of_apply]
        rw [signedCut_dicut_eq_sum_outArcs D U.2 x₀]
        have hlo : (1 : ℝ) ≤ ∑ a ∈ outArcs D U.1, x₀ a := by
          simp only [x₀, ← Finset.sum_div, one_le_div hk_pos]
          exact_mod_cast hpack U.1 U.2
        have hhi : ∑ a ∈ outArcs D U.1, x₀ a ≤ ((Fintype.card A + 1 : ℕ) : ℝ) := by
          calc ∑ a ∈ outArcs D U.1, x₀ a
              ≤ ∑ _a ∈ outArcs D U.1, (1 : ℝ) :=
                Finset.sum_le_sum fun a _ => (div_le_one hk_pos).mpr (by exact_mod_cast hw₀_le a)
            _ = ((outArcs D U.1).card : ℝ) := by simp
            _ ≤ ((Fintype.card A + 1 : ℕ) : ℝ) := by
                exact_mod_cast (Finset.card_le_univ (outArcs D U.1)).trans (Nat.le_succ _)
        exact ⟨by simpa using hlo, by simpa using hhi⟩
    let c : A → ℝ := fun a => ∑ Y ∈ ℳ_bad,
      if a ∈ outArcs D Y then (1 : ℝ) / ((dicutExcess D w₀ k Y : ℝ) + 1) else 0
    obtain ⟨z, hz_mem, hz_min⟩ := hone_int w₀ c ⟨x₀, hx₀_mem⟩
    have hz_box : ∀ a, z a ≤ min (w₀ a) 1 := fun a => by
      have hb : (z a : ℝ) ≤ (min (w₀ a : ℤ) 1 : ℝ) := by simpa using (hz_mem.1 a).2
      have h1 : (z a : ℝ) ≤ (w₀ a : ℝ) := le_trans hb (by exact_mod_cast min_le_left (w₀ a : ℤ) 1)
      have h2 : (z a : ℝ) ≤ (1 : ℝ) := le_trans hb (by exact_mod_cast min_le_right (w₀ a : ℤ) 1)
      have h1N : z a ≤ w₀ a := by exact_mod_cast h1
      have h2N : z a ≤ 1 := by exact_mod_cast h2
      exact le_min h1N h2N
    have hz_cov : ∀ U ∈ dicutShores D, 1 ≤ ∑ a ∈ outArcs D U, z a := fun U hU => by
      have hr := (hz_mem.2 ⟨U, hU⟩).1
      simp only [signedCutMatrix, Matrix.of_apply] at hr
      have hsum : (1 : ℝ) ≤ ∑ a ∈ outArcs D U, (z a : ℝ) := by
        simpa [signedCut_dicut_eq_sum_outArcs D hU (fun a => (z a : ℝ))] using hr
      exact_mod_cast hsum
    have hphi_eq : ∀ x : A → ℝ,
        ∑ a : A, c a * x a =
          ∑ Y ∈ ℳ_bad, (∑ a ∈ outArcs D Y, x a) / ((dicutExcess D w₀ k Y : ℝ) + 1) := by
      intro x
      simp only [c, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Y _ => ?_
      have hrew : (∑ a : A,
            (if a ∈ outArcs D Y then (1 : ℝ) / ((dicutExcess D w₀ k Y : ℝ) + 1) else 0) * x a) =
          ∑ a ∈ outArcs D Y, x a / ((dicutExcess D w₀ k Y : ℝ) + 1) := by
        simp_rw [ite_mul, zero_mul]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [one_div_mul_eq_div]
      rw [hrew, Finset.sum_div]
    have hphi_x0 : ∑ Y ∈ ℳ_bad, ((∑ a ∈ outArcs D Y, x₀ a - 1) / ((dicutExcess D w₀ k Y : ℝ) + 1)) =
        (1 / (k : ℝ)) * ∑ Y ∈ ℳ_bad,
          ((dicutExcess D w₀ k Y : ℝ) / ((dicutExcess D w₀ k Y : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y hY => ?_
      have hYD := hbad_sub hY
      have hpk := hpack Y hYD
      have hsum_w0 : ∑ a ∈ outArcs D Y, w₀ a = k + dicutExcess D w₀ k Y := by
        dsimp only [dicutExcess]; omega
      have hx0_Y : ∑ a ∈ outArcs D Y, x₀ a - 1 = (dicutExcess D w₀ k Y : ℝ) / (k : ℝ) := by
        have hcast : (∑ i ∈ outArcs D Y, (w₀ i : ℝ)) = (k : ℝ) + (dicutExcess D w₀ k Y : ℝ) := by
          exact_mod_cast hsum_w0
        simp only [x₀, ← Finset.sum_div, hcast]
        field_simp [ne_of_gt hk_pos]
        ring
      rw [hx0_Y]
      ring
    have hphi_le : ∑ Y ∈ ℳ_bad,
        ((∑ a ∈ outArcs D Y, (z a : ℝ) - 1) / ((dicutExcess D w₀ k Y : ℝ) + 1)) < 1 := by
      have hmin_c := hz_min x₀ hx₀_mem
      rw [hphi_eq, hphi_eq] at hmin_c
      have hsub_c : ∑ Y ∈ ℳ_bad,
          ((∑ a ∈ outArcs D Y, (z a : ℝ) - 1) / ((dicutExcess D w₀ k Y : ℝ) + 1)) ≤
          ∑ Y ∈ ℳ_bad, ((∑ a ∈ outArcs D Y, x₀ a - 1) / ((dicutExcess D w₀ k Y : ℝ) + 1)) := by
        simp only [sub_div, Finset.sum_sub_distrib]
        linarith
      have hbudR :
          ∑ Y ∈ ℳ_bad, ((dicutExcess D w₀ k Y : ℝ) / ((dicutExcess D w₀ k Y : ℝ) + 1)) < 2 := by
        have hlt := Rat.cast_lt (K := ℝ) |>.mpr hbudget
        simpa [Rat.cast_sum, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using hlt
      have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      rw [hphi_x0] at hsub_c
      have hlt2k : (1 / (k : ℝ)) * ∑ Y ∈ ℳ_bad,
          ((dicutExcess D w₀ k Y : ℝ) / ((dicutExcess D w₀ k Y : ℝ) + 1)) < 2 / (k : ℝ) := by
        simpa [mul_comm, div_eq_mul_inv] using mul_lt_mul_of_pos_left hbudR (one_div_pos.mpr hk_pos)
      have hle1 : (2 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk2R
      linarith
    have hz_bad_peel : ∀ Y ∈ ℳ_bad,
        ∑ a ∈ outArcs D Y, z a ≤ (∑ a ∈ outArcs D Y, w₀ a) - (k - 1) := by
      intro Y hY
      have hYD := hbad_sub hY
      have hpk := hpack Y hYD
      have hterm_nn : ∀ Y' ∈ ℳ_bad,
          0 ≤ (∑ a ∈ outArcs D Y', (z a : ℝ) - 1) / ((dicutExcess D w₀ k Y' : ℝ) + 1) := by
        intro Y' hY'
        have h1 : (1 : ℝ) ≤ ∑ a ∈ outArcs D Y', (z a : ℝ) := by
          exact_mod_cast hz_cov Y' (hbad_sub hY')
        exact div_nonneg (sub_nonneg.mpr h1) (by positivity)
      have hsingle := Finset.single_le_sum hterm_nn hY
      have hlt1 : (∑ a ∈ outArcs D Y, (z a : ℝ) - 1) / ((dicutExcess D w₀ k Y : ℝ) + 1) < 1 :=
        lt_of_le_of_lt hsingle hphi_le
      have hden : (0 : ℝ) < (dicutExcess D w₀ k Y : ℝ) + 1 := by positivity
      have hltR := (div_lt_one hden).mp hlt1
      have hltR' : ((∑ a ∈ outArcs D Y, z a : ℕ) : ℝ) < ((dicutExcess D w₀ k Y + 2 : ℕ) : ℝ) := by
        push_cast; linarith
      have hltN : ∑ a ∈ outArcs D Y, z a < dicutExcess D w₀ k Y + 2 := by exact_mod_cast hltR'
      dsimp only [dicutExcess] at hltN
      omega
    have hz_all_peel : ∀ U ∈ dicutShores D,
        ∑ a ∈ outArcs D U, z a ≤ (∑ a ∈ outArcs D U, w₀ a) - (k - 1) := by
      intro U hU
      rcases hbad_cov U hU with ⟨Y, hY, heq⟩ | hsing
      · rw [heq]; exact hz_bad_peel Y hY
      · have hpk := hpack U hU
        have hsum_z : ∑ a ∈ outArcs D U, z a ≤ ((outArcs D U).filter (fun a => 0 < w₀ a)).card := by
          calc ∑ a ∈ outArcs D U, z a
              = ∑ a ∈ (outArcs D U).filter (fun a => 0 < w₀ a), z a := by
                rw [← Finset.sum_filter_add_sum_filter_not (outArcs D U) (fun a => 0 < w₀ a)]
                have h0 : ∑ a ∈ (outArcs D U).filter (fun a => ¬ 0 < w₀ a), z a = 0 :=
                  Finset.sum_eq_zero fun a ha => by
                    have hwa0 : w₀ a = 0 :=
                      Nat.eq_zero_of_le_zero (not_lt.mp (Finset.mem_filter.mp ha).2)
                    have := hz_box a; omega
                omega
            _ ≤ ∑ _a ∈ (outArcs D U).filter (fun a => 0 < w₀ a), 1 :=
                Finset.sum_le_sum fun a _ => le_trans (hz_box a) (min_le_right _ _)
            _ = ((outArcs D U).filter (fun a => 0 < w₀ a)).card := by simp
        omega
    let w' : A → ℕ := fun a => min (w₀ a - z a) (k - 1)
    have hw'_cov : ∀ U ∈ dicutShores D, k - 1 ≤ ∑ a ∈ outArcs D U, w' a := by
      intro U hU
      by_cases hsat : ∃ a ∈ outArcs D U, k - 1 ≤ w₀ a - z a
      · obtain ⟨a, haU, hwa⟩ := hsat
        have hle : w' a ≤ ∑ a ∈ outArcs D U, w' a :=
          Finset.single_le_sum (f := w') (fun _ _ => Nat.zero_le _) haU
        exact le_trans (le_min hwa le_rfl) hle
      · push Not at hsat
        have heq : ∑ a ∈ outArcs D U, w' a = ∑ a ∈ outArcs D U, (w₀ a - z a) :=
          Finset.sum_congr rfl fun a ha => min_eq_left (Nat.le_of_lt (hsat a ha))
        rw [heq]
        have hle_sum : ∑ a ∈ outArcs D U, z a ≤ ∑ a ∈ outArcs D U, w₀ a :=
          Finset.sum_le_sum fun a _ => le_trans (hz_box a) (min_le_left _ _)
        have hdiff : ∑ a ∈ outArcs D U, (w₀ a - z a) =
            (∑ a ∈ outArcs D U, w₀ a) - ∑ a ∈ outArcs D U, z a := by
          have h1 : (∑ a ∈ outArcs D U, (w₀ a - z a)) + ∑ a ∈ outArcs D U, z a =
              ∑ a ∈ outArcs D U, w₀ a := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            have := le_trans (hz_box a) (min_le_left _ _)
            omega
          omega
        have hpeel := hz_all_peel U hU
        have hpk := hpack U hU
        rw [hdiff]
        omega
    have hexcess_le : ∀ Y ∈ ℳ_bad, dicutExcess D w' (k - 1) Y ≤ dicutExcess D w₀ k Y := by
      intro Y hY
      have hcov_Y := hz_cov Y (hbad_sub hY)
      have hpk_Y := hpack Y (hbad_sub hY)
      have hle_diff :
          ∑ a ∈ outArcs D Y, w' a ≤ (∑ a ∈ outArcs D Y, w₀ a) - ∑ a ∈ outArcs D Y, z a := by
        have h1 : (∑ a ∈ outArcs D Y, w' a) + ∑ a ∈ outArcs D Y, z a ≤ ∑ a ∈ outArcs D Y, w₀ a := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun a _ => ?_
          have := le_trans (hz_box a) (min_le_left _ _)
          dsimp only [w']
          omega
        omega
      dsimp only [dicutExcess]
      omega
    have hbudget' : (∑ Y ∈ ℳ_bad,
        ((dicutExcess D w' (k - 1) Y : ℚ) / ((dicutExcess D w' (k - 1) Y : ℚ) + 1))) ≤
        (∑ Y ∈ ℳ_bad, ((dicutExcess D w₀ k Y : ℚ) / ((dicutExcess D w₀ k Y : ℚ) + 1))) := by
      refine Finset.sum_le_sum fun Y hY => ?_
      have hleQ : (dicutExcess D w' (k - 1) Y : ℚ) ≤ (dicutExcess D w₀ k Y : ℚ) := by
        exact_mod_cast hexcess_le Y hY
      have h0a : (0 : ℚ) ≤ dicutExcess D w' (k - 1) Y := Nat.cast_nonneg _
      have h0b : (0 : ℚ) ≤ dicutExcess D w₀ k Y := Nat.cast_nonneg _
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact ⟨z, hz_box, fun U hU => ⟨hz_cov U hU, hz_all_peel U hU⟩,
      fun a => min_le_right _ _, hw'_cov, hexcess_le, hbudget'⟩
  refine ⟨hone_int, fun k hk w₀ hw₀_le hpack hbad_cov hbudget => ?_⟩
  refine ⟨fun hk2 => hstep k hk2 w₀ hw₀_le hpack hbad_cov hbudget, ?_⟩
  suffices hind : ∀ (m : ℕ), 1 ≤ m → ∀ (w : A → ℕ),
      (∀ a, w a ≤ m) →
      (∀ U ∈ dicutShores D, m ≤ ∑ a ∈ outArcs D U, w a) →
      (∀ U ∈ dicutShores D, (∃ Y ∈ ℳ_bad, outArcs D U = outArcs D Y) ∨
        ((outArcs D U).filter (fun a => 0 < w a)).card ≤ 1) →
      (∑ Y ∈ ℳ_bad, ((dicutExcess D w m Y : ℚ) / ((dicutExcess D w m Y : ℚ) + 1))) < 2 →
      ∃ d : Fin m → A → ℕ,
        (∀ i a, d i a ≤ 1) ∧
        (∀ i, ∀ U ∈ dicutShores D, 1 ≤ ∑ a ∈ outArcs D U, d i a) ∧
        (∀ a, ∑ i : Fin m, d i a ≤ w a) from
    hind k hk w₀ hw₀_le hpack hbad_cov hbudget
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ w hw_le hw_pack hw_bad hw_bud
    by_cases hm0 : m' = 0
    · subst hm0
      refine ⟨fun _ a => min (w a) 1, fun _ _ => Nat.min_le_right _ _, fun _ U hU => ?_,
        fun a => by simp⟩
      by_cases hex : ∃ a ∈ outArcs D U, 1 ≤ w a
      · obtain ⟨a, haU, hwa⟩ := hex
        have hle : min (w a) 1 ≤ ∑ a ∈ outArcs D U, min (w a) 1 :=
          Finset.single_le_sum (f := fun a => min (w a) 1) (fun _ _ => Nat.zero_le _) haU
        exact le_trans (by omega : 1 ≤ min (w a) 1) hle
      · push Not at hex
        have h0 : ∑ a ∈ outArcs D U, w a = 0 := Finset.sum_eq_zero fun a ha => by
          have := hex a ha; omega
        have := hw_pack U hU
        omega
    · have hm'_pos : 1 ≤ m' := Nat.pos_of_ne_zero hm0
      have hm_ge2 : 2 ≤ m' + 1 := by omega
      obtain ⟨z, hz_box, hz_peel, hw'_le, hw'_pack, _, hbud'⟩ :=
        hstep (m' + 1) hm_ge2 w hw_le hw_pack hw_bad hw_bud
      let w' : A → ℕ := fun a => min (w a - z a) m'
      have hw'_bad : ∀ U ∈ dicutShores D, (∃ Y ∈ ℳ_bad, outArcs D U = outArcs D Y) ∨
          ((outArcs D U).filter (fun a => 0 < w' a)).card ≤ 1 := by
        intro U hU
        rcases hw_bad U hU with h | hsing
        · exact Or.inl h
        · refine Or.inr (le_trans (Finset.card_le_card ?_) hsing)
          intro a ha
          rcases Finset.mem_filter.mp ha with ⟨haU, hapos⟩
          refine Finset.mem_filter.mpr ⟨haU, ?_⟩
          dsimp only [w'] at hapos
          omega
      have hbud'' : (∑ Y ∈ ℳ_bad,
          ((dicutExcess D w' m' Y : ℚ) / ((dicutExcess D w' m' Y : ℚ) + 1))) ≤
          (∑ Y ∈ ℳ_bad, ((dicutExcess D w (m' + 1) Y : ℚ) /
            ((dicutExcess D w (m' + 1) Y : ℚ) + 1))) := by
        simpa only [Nat.add_sub_cancel] using hbud'
      have hw'_bud : (∑ Y ∈ ℳ_bad,
          ((dicutExcess D w' m' Y : ℚ) / ((dicutExcess D w' m' Y : ℚ) + 1))) < 2 :=
        lt_of_le_of_lt hbud'' hw_bud
      obtain ⟨d', hd'_1, hd'_cov, hd'_w⟩ := ih hm'_pos w' hw'_le hw'_pack hw'_bad hw'_bud
      refine ⟨Fin.cons z d',
        fun i a => Fin.cases (le_trans (hz_box a) (min_le_right _ _)) (fun j => hd'_1 j a) i,
        fun i U hU => Fin.cases (by
          have hr := (hz_peel U hU).1
          exact hr) (fun j => hd'_cov j U hU) i,
        fun a => ?_⟩
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have h1 := hd'_w a
        have h2 := le_trans (hz_box a) (min_le_left _ _)
        dsimp only [w'] at h1
        omega

/--
info: 'DATG.Core.V75CrossPollination.oneSided_excess_budget_nonintegral_peel_idp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oneSided_excess_budget_nonintegral_peel_idp

end CrossingSignedCut

end CrossingSubmodularUpgrades

/-! ## Section 3: Track 2 — Gallai `ES-QK`, `τ_kp ≤ 1` `HasHalfCovGe(1/2)`, & `dtw ≤ 2` `BT` -/

namespace Digraph

section CoverageAndTreewidth

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In-neighborhood of `S` in `D`: `{u | ∃ s ∈ S, D.adj u s}`. -/
noncomputable def inN (D : Digraph V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => ∃ s ∈ S, D.adj u s

/-- Out-neighborhood of `S` in `D`: `{v | ∃ u ∈ S, D.adj u v}`. -/
noncomputable def outN (D : Digraph V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∃ u ∈ S, D.adj u v

/-- Undirected exterior neighborhood of `S` in `D`: `{u ∉ S | ∃ s ∈ S, u → s ∨ s → u}`. -/
noncomputable def undirN (D : Digraph V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => u ∉ S ∧ ∃ s ∈ S, D.adj u s ∨ D.adj s u

/-- Closed in-neighborhood `N⁻[S] = S ∪ inN S`. -/
noncomputable def closedIn (D : Digraph V) (S : Finset V) : Finset V := S ∪ D.inN S

/-- Closed in-neighborhood of `X` restricted to `W`. -/
noncomputable def closedInOn (D : Digraph V) (W X : Finset V) : Finset V := W ∩ D.closedIn X

/-- Every vertex in `D` has at least one out-neighbor. -/
def IsSinkFree (D : Digraph V) : Prop := ∀ v : V, ∃ w : V, D.adj v w

/-- Independent vertex subset: no directed arc between elements of `S`. -/
def IsIndep {α : Type*} (D : Digraph α) (S : Finset α) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ D.adj u v

/-- Kernel: independent and 1-step absorbing (`N⁻[K] = V`). -/
def IsKernel (D : Digraph V) (K : Finset V) : Prop :=
  D.IsIndep K ∧ D.closedIn K = Finset.univ

/-- 2-Quasi-kernel: independent and 2-step absorbing (`N⁻[N⁻[Q]] = V`). -/
def IsQuasiKernel (D : Digraph V) (Q : Finset V) : Prop :=
  D.IsIndep Q ∧ D.closedIn (D.closedIn Q) = Finset.univ

/-- Induced kernel on `W`: `K ⊆ W`, independent, and `W ⊆ closedIn K`. -/
def IsKernelOn (D : Digraph V) (W K : Finset V) : Prop :=
  K ⊆ W ∧ D.IsIndep K ∧ W ⊆ D.closedIn K

/-- Induced 2-quasi-kernel on `W`: `Q ⊆ W`, independent, and `W ⊆ closedInOn W (closedInOn W Q)`. -/
def IsQuasiKernelOn (D : Digraph V) (W Q : Finset V) : Prop :=
  Q ⊆ W ∧ D.IsIndep Q ∧ W ⊆ D.closedInOn W (D.closedInOn W Q)

/-- Kernel-perfectness of `H`: every subset `S ⊆ H` has an induced kernel. -/
def IsKernelPerfect (D : Digraph V) (H : Finset V) : Prop :=
  ∀ S ⊆ H, ∃ K : Finset V, D.IsKernelOn S K

/-- Single-vertex-deletion kernel-perfectness (`τ_kp(D) ≤ 1`). -/
def TauKPLeOne (D : Digraph V) : Prop :=
  ∃ B : Finset V, B.card ≤ 1 ∧ D.IsKernelPerfect (Finset.univ \ B)

/-- Half-credit weighted coverage `w(inN Q) + (1/2) w(Q)`. -/
noncomputable def halfWeight (D : Digraph V) (f : V → ℝ) (Q : Finset V) : ℝ :=
  (∑ v ∈ D.inN Q, f v) + (1 / 2 : ℝ) * ∑ v ∈ Q, f v

/-- Weighted `1`-step coverage lower bound `HasCovGe θ`. -/
def HasCovGe (D : Digraph V) (θ : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ θ * ∑ v : V, f v ≤ ∑ v ∈ D.closedIn Q, f v

/-- Weighted half-credit coverage lower bound `HasHalfCovGe θ`. -/
def HasHalfCovGe (D : Digraph V) (θ : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ θ * ∑ v : V, f v ≤ D.halfWeight f Q

/-- Weighted quasi-kernel load upper bound `HasQKLoadLe θ`. -/
def HasQKLoadLe (D : Digraph V) (θ : ℝ) : Prop :=
  ∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ ∑ v ∈ Q, w v ≤ θ * ∑ v : V, w v

omit [DecidableEq V] in
@[simp]
lemma mem_inN {D : Digraph V} {X : Finset V} {u : V} :
    u ∈ D.inN X ↔ ∃ x ∈ X, D.adj u x := by
  classical
  simp [inN]

omit [DecidableEq V] in
@[simp]
lemma mem_outN {D : Digraph V} {X : Finset V} {u : V} :
    u ∈ D.outN X ↔ ∃ x ∈ X, D.adj x u := by
  classical
  simp [outN]

@[simp]
lemma mem_undirN {D : Digraph V} {X : Finset V} {u : V} :
    u ∈ D.undirN X ↔ u ∉ X ∧ ∃ x ∈ X, D.adj u x ∨ D.adj x u := by
  classical
  simp [undirN]

@[simp]
lemma mem_closedIn {D : Digraph V} {X : Finset V} {u : V} :
    u ∈ D.closedIn X ↔ u ∈ X ∨ ∃ x ∈ X, D.adj u x := by
  simp [closedIn, mem_inN]

@[simp]
lemma mem_closedInOn {D : Digraph V} {W X : Finset V} {u : V} :
    u ∈ D.closedInOn W X ↔ u ∈ W ∧ (u ∈ X ∨ ∃ x ∈ X, D.adj u x) := by
  simp [closedInOn, mem_closedIn]

lemma subset_closedIn (D : Digraph V) (X : Finset V) : X ⊆ D.closedIn X :=
  Finset.subset_union_left

lemma inN_subset_closedIn (D : Digraph V) (X : Finset V) : D.inN X ⊆ D.closedIn X :=
  Finset.subset_union_right

omit [DecidableEq V] in
lemma inN_mono (D : Digraph V) {X Y : Finset V} (h : X ⊆ Y) : D.inN X ⊆ D.inN Y := by
  intro u hu
  rcases (D.mem_inN).1 hu with ⟨x, hx, hadj⟩
  exact (D.mem_inN).2 ⟨x, h hx, hadj⟩

lemma closedIn_mono (D : Digraph V) {X Y : Finset V} (h : X ⊆ Y) :
    D.closedIn X ⊆ D.closedIn Y :=
  Finset.union_subset_union h (D.inN_mono h)

omit [Fintype V] [DecidableEq V] in
lemma isIndep_empty (D : Digraph V) : D.IsIndep ∅ := fun _ hu => (Finset.notMem_empty _ hu).elim

omit [Fintype V] [DecidableEq V] in
lemma isIndep_subset {α : Type*} (D : Digraph α) {S T : Finset α} (hT : D.IsIndep T)
    (hST : S ⊆ T) : D.IsIndep S :=
  fun u hu v hv => hT u (hST hu) v (hST hv)

omit [DecidableEq V] in
lemma disjoint_inN_of_isIndep (D : Digraph V) {S : Finset V} (hS : D.IsIndep S) :
    Disjoint S (D.inN S) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  rcases (D.mem_inN).1 hu' with ⟨x, hx, hadj⟩
  exact hS u hu x hx hadj

lemma sum_closedIn_of_isIndep (D : Digraph V) {S : Finset V} (hS : D.IsIndep S) (f : V → ℝ) :
    ∑ v ∈ D.closedIn S, f v = (∑ v ∈ S, f v) + ∑ v ∈ D.inN S, f v :=
  Finset.sum_union (D.disjoint_inN_of_isIndep hS)

lemma halfWeight_le_closedIn (D : Digraph V) {S : Finset V} (hS : D.IsIndep S) {f : V → ℝ}
    (hf : ∀ v : V, 0 ≤ f v) :
    D.halfWeight f S ≤ ∑ v ∈ D.closedIn S, f v := by
  rw [halfWeight, D.sum_closedIn_of_isIndep hS]
  have hnonneg : 0 ≤ ∑ v ∈ S, f v := Finset.sum_nonneg fun v _ => hf v
  linarith

lemma hasCovGe_of_hasHalfCovGe (D : Digraph V) {θ : ℝ} (h : D.HasHalfCovGe θ) :
    D.HasCovGe θ := by
  intro f hf
  obtain ⟨Q, hQ, hcov⟩ := h f hf
  exact ⟨Q, hQ, hcov.trans (D.halfWeight_le_closedIn hQ.1 hf)⟩

lemma isQuasiKernel_of_isKernel (D : Digraph V) {K : Finset V} (hK : D.IsKernel K) :
    D.IsQuasiKernel K := by
  refine ⟨hK.1, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
  exact D.subset_closedIn (D.closedIn K) (hK.2 ▸ Finset.mem_univ v)

lemma isQuasiKernel_iff_on_univ (D : Digraph V) {Q : Finset V} :
    D.IsQuasiKernel Q ↔ D.IsQuasiKernelOn Finset.univ Q := by
  constructor
  · intro ⟨hI, hC⟩
    refine ⟨Finset.subset_univ Q, hI, fun v _ => ?_⟩
    have hv : v ∈ D.closedIn (D.closedIn Q) := hC ▸ Finset.mem_univ v
    simpa [closedInOn] using hv
  · intro ⟨_, hI, hC⟩
    refine ⟨hI, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
    have hv := hC (Finset.mem_univ v)
    simpa [closedInOn] using hv

lemma nonempty_of_isQuasiKernel (D : Digraph V) [Nonempty V] {Q : Finset V}
    (hQ : D.IsQuasiKernel Q) : Q.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : v ∈ D.closedIn (D.closedIn ∅) := hQ.2 ▸ Finset.mem_univ v
  simp [mem_closedIn] at hv

/-- **Chvátal–Lovász Theorem (1974):** Every finite subset `W` has a 2-quasi-kernel in `D[W]`. -/
lemma exists_quasiKernelOn (D : Digraph V) (W : Finset V) :
    ∃ Q : Finset V, D.IsQuasiKernelOn W Q := by
  classical
  induction hcard : W.card using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    by_cases hW : W = ∅
    · subst hW
      exact ⟨∅, Finset.Subset.refl _, D.isIndep_empty, Finset.empty_subset _⟩
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hW
      let W' : Finset V := W \ D.closedIn {v}
      have hW'_sub : W' ⊆ W := Finset.sdiff_subset
      have hv_not : v ∉ W' := by simp [W', mem_closedIn]
      have hcard_lt : W'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hW'_sub, fun heq => hv_not (heq ▸ hv)⟩)
      obtain ⟨R, hRW', hRI, hRC⟩ := ih W'.card hcard_lt W' rfl
      by_cases hv_in : v ∈ D.inN R
      · refine ⟨R, hRW'.trans hW'_sub, hRI, fun u hu => ?_⟩
        by_cases huW' : u ∈ W'
        · have huR := hRC huW'
          rw [mem_closedInOn] at huR ⊢
          refine ⟨hu, ?_⟩
          rcases huR.2 with h1 | ⟨y, hy, hadj⟩
          · rw [mem_closedInOn] at h1
            left; rw [mem_closedInOn]; exact ⟨hu, h1.2⟩
          · rw [mem_closedInOn] at hy
            right; exact ⟨y, (D.mem_closedInOn).2 ⟨hW'_sub hy.1, hy.2⟩, hadj⟩
        · have hu_cl : u ∈ D.closedIn {v} := by
            by_contra hnc; exact huW' (Finset.mem_sdiff.2 ⟨hu, hnc⟩)
          rw [mem_closedIn] at hu_cl
          rw [mem_closedInOn]
          rcases hu_cl with huv | ⟨x, hx, hadj⟩
          · rw [Finset.mem_singleton] at huv; subst huv
            exact ⟨hu, Or.inl ((D.mem_closedInOn).2 ⟨hu, Or.inr ((D.mem_inN).1 hv_in)⟩)⟩
          · rw [Finset.mem_singleton] at hx; rw [hx] at hadj
            exact ⟨hu, Or.inr ⟨v, (D.mem_closedInOn).2 ⟨hv, Or.inr ((D.mem_inN).1 hv_in)⟩, hadj⟩⟩
      · refine ⟨insert v R, Finset.insert_subset_iff.2 ⟨hv, hRW'.trans hW'_sub⟩, ?_, ?_⟩
        · intro x hx y hy hadj
          rcases Finset.mem_insert.1 hx with rfl | hxR
          · rcases Finset.mem_insert.1 hy with rfl | hyR
            · exact D.loopless _ hadj
            · exact hv_in ((D.mem_inN).2 ⟨y, hyR, hadj⟩)
          · rcases Finset.mem_insert.1 hy with rfl | hyR
            · exact (Finset.mem_sdiff.1 (hRW' hxR)).2
                ((D.mem_closedIn).2 (Or.inr ⟨y, Finset.mem_singleton_self y, hadj⟩))
            · exact hRI x hxR y hyR hadj
        · intro u hu
          by_cases huW' : u ∈ W'
          · have huR := hRC huW'
            rw [mem_closedInOn] at huR ⊢
            refine ⟨hu, ?_⟩
            have hsub : R ⊆ insert v R := Finset.subset_insert v R
            rcases huR.2 with h1 | ⟨y, hy, hadj⟩
            · rw [mem_closedInOn] at h1
              left; rw [mem_closedInOn]; refine ⟨hu, ?_⟩
              rcases h1.2 with hr | ⟨z, hz, hadj'⟩
              · exact Or.inl (hsub hr)
              · exact Or.inr ⟨z, hsub hz, hadj'⟩
            · rw [mem_closedInOn] at hy
              right; refine ⟨y, (D.mem_closedInOn).2 ⟨hW'_sub hy.1, ?_⟩, hadj⟩
              rcases hy.2 with hr | ⟨z, hz, hadj'⟩
              · exact Or.inl (hsub hr)
              · exact Or.inr ⟨z, hsub hz, hadj'⟩
          · have hu_cl : u ∈ D.closedIn {v} := by
              by_contra hnc; exact huW' (Finset.mem_sdiff.2 ⟨hu, hnc⟩)
            rw [mem_closedIn] at hu_cl
            rw [mem_closedInOn]
            refine ⟨hu, Or.inl ((D.mem_closedInOn).2 ⟨hu, ?_⟩)⟩
            rcases hu_cl with huv | ⟨x, hx, hadj⟩
            · rw [Finset.mem_singleton] at huv
              exact Or.inl (huv ▸ Finset.mem_insert_self v R)
            · rw [Finset.mem_singleton] at hx
              exact Or.inr ⟨v, Finset.mem_insert_self v R, hx ▸ hadj⟩

lemma exists_isQuasiKernel (D : Digraph V) : ∃ Q : Finset V, D.IsQuasiKernel Q := by
  obtain ⟨Q, hQ⟩ := D.exists_quasiKernelOn Finset.univ
  exact ⟨Q, (D.isQuasiKernel_iff_on_univ).2 hQ⟩

lemma exists_isQuasiKernel_card (D : Digraph V) :
    ∃ k : ℕ, ∃ Q : Finset V, D.IsQuasiKernel Q ∧ Q.card = k := by
  obtain ⟨Q, hQ⟩ := D.exists_isQuasiKernel
  exact ⟨Q.card, Q, hQ, rfl⟩

/-- Minimum size `q₂(D)` of a 2-quasi-kernel in `D`. -/
noncomputable def q2 (D : Digraph V) : ℕ := by
  classical
  exact Nat.find D.exists_isQuasiKernel_card

lemma exists_isQuasiKernel_card_eq_q2 (D : Digraph V) :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ Q.card = D.q2 := by
  classical
  exact Nat.find_spec D.exists_isQuasiKernel_card

lemma q2_le_of_isQuasiKernel (D : Digraph V) {Q : Finset V} (hQ : D.IsQuasiKernel Q) :
    D.q2 ≤ Q.card := by
  classical
  exact Nat.find_min' D.exists_isQuasiKernel_card ⟨Q, hQ, rfl⟩

lemma hasQKLoadLe_one (D : Digraph V) : D.HasQKLoadLe 1 := by
  intro w hw
  obtain ⟨Q, hQ⟩ := D.exists_isQuasiKernel
  exact ⟨Q, hQ, by rw [one_mul]; exact Finset.sum_le_univ_sum_of_nonneg hw⟩

/-- Localized Hall-matching trimming lemma: decomposes `V = S ⊔ C ⊔ H` and trims any 2-QK `Q`
to a 2-QK `P ⊆ Q` satisfying the `HasCovGe (1/2)` → `2 q_2 ≤ |V|` cardinality bridge. -/
private lemma localized_trimming (D : Digraph V) :
    ∃ S C H G L J : Finset V,
      D.IsIndep S ∧ C = D.undirN S ∧ H = Finset.univ \ (S ∪ C) ∧
      G ⊆ C ∧ L = C \ G ∧ J ⊆ S ∧
      (∀ I : Finset V, I ⊆ H → D.IsIndep I → 2 * I.card ≤ H.card) ∧
      Fintype.card V + J.card = H.card + 2 * S.card ∧
      (∀ Q : Finset V, D.IsQuasiKernel Q →
        ∃ P J_hit : Finset V, P ⊆ Q ∧ D.IsQuasiKernel P ∧
          (∀ j, j ∈ J_hit ↔ j ∈ J ∧ ∃ c ∈ D.closedIn Q, D.adj j c) ∧
          P.card + J_hit.card + (L \ D.closedIn Q).card ≤ (Q ∩ H).card + S.card) := by
  classical
  let indeps : Finset (Finset V) := Finset.univ.filter D.IsIndep
  have hindeps_ne : indeps.Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, D.isIndep_empty⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ :=
    indeps.exists_max_image (fun T : Finset V => (T.card : ℤ) - ((D.undirN T).card : ℤ))
      hindeps_ne
  have hS_ind : D.IsIndep S := (Finset.mem_filter.1 hS_mem).2
  let C : Finset V := D.undirN S
  let H : Finset V := Finset.univ \ (S ∪ C)
  have hdisj_SC : Disjoint S C := by
    rw [Finset.disjoint_left]
    intro v hvS hvC
    exact (D.mem_undirN.1 hvC).1 hvS
  have hH_ind : ∀ I : Finset V, I ⊆ H → D.IsIndep I → 2 * I.card ≤ H.card := by
    intro I hIH hII
    have hdisj_SI : Disjoint S I := by
      rw [Finset.disjoint_left]
      intro v hvS hvI
      exact (Finset.mem_sdiff.1 (hIH hvI)).2 (Finset.mem_union_left _ hvS)
    have hSI_ind : D.IsIndep (S ∪ I) := by
      intro x hx y hy hadj
      rcases Finset.mem_union.1 hx with hxS | hxI
      · rcases Finset.mem_union.1 hy with hyS | hyI
        · exact hS_ind x hxS y hyS hadj
        · have hyH : y ∈ H := hIH hyI
          have hyC : y ∈ C := D.mem_undirN.2
            ⟨fun hyS => Finset.disjoint_left.1 hdisj_SI hyS hyI, x, hxS, Or.inr hadj⟩
          exact (Finset.mem_sdiff.1 hyH).2 (Finset.mem_union_right _ hyC)
      · rcases Finset.mem_union.1 hy with hyS | hyI
        · have hxH : x ∈ H := hIH hxI
          have hxC : x ∈ C := D.mem_undirN.2
            ⟨fun hxS => Finset.disjoint_left.1 hdisj_SI hxS hxI, y, hyS, Or.inl hadj⟩
          exact (Finset.mem_sdiff.1 hxH).2 (Finset.mem_union_right _ hxC)
        · exact hII x hxI y hyI hadj
    have hN_sub : D.undirN (S ∪ I) ⊆ C ∪ (H \ I) := by
      intro u hu
      rcases D.mem_undirN.1 hu with ⟨hunot, x, hxSI, hadj⟩
      have huS : u ∉ S := fun h => hunot (Finset.mem_union_left _ h)
      have huI : u ∉ I := fun h => hunot (Finset.mem_union_right _ h)
      by_cases huC : u ∈ C
      · exact Finset.mem_union_left _ huC
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨?_, huI⟩)
        exact Finset.mem_sdiff.2 ⟨Finset.mem_univ u, by simp [huS, huC]⟩
    have hdisj_CH : Disjoint C (H \ I) := by
      rw [Finset.disjoint_left]
      intro u huC huHI
      exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 huHI).1).2 (Finset.mem_union_right _ huC)
    have hN_le : (D.undirN (S ∪ I)).card ≤ C.card + (H.card - I.card) := by
      calc (D.undirN (S ∪ I)).card
          ≤ (C ∪ (H \ I)).card := Finset.card_le_card hN_sub
        _ = C.card + (H \ I).card := Finset.card_union_of_disjoint hdisj_CH
        _ = C.card + (H.card - I.card) := by rw [Finset.card_sdiff_of_subset hIH]
    have hSI_le := hS_max (S ∪ I) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hSI_ind⟩)
    rw [Finset.card_union_of_disjoint hdisj_SI] at hSI_le
    have hIH_card : I.card ≤ H.card := Finset.card_le_card hIH
    dsimp only [C] at hN_le
    omega
  let nbrS : {c : V // c ∈ C} → Finset V :=
    fun c => S.filter fun s => D.adj c.1 s ∨ D.adj s c.1
  have hHall : ∀ X : Finset {c : V // c ∈ C}, X.card ≤ (X.biUnion nbrS).card := by
    intro X
    let N : Finset V := X.biUnion nbrS
    have hNS : N ⊆ S := fun s hs => by
      rcases Finset.mem_biUnion.1 hs with ⟨c, _, hsc⟩
      exact (Finset.mem_filter.1 hsc).1
    let S' : Finset V := S \ N
    have hS'_ind : D.IsIndep S' := D.isIndep_subset hS_ind Finset.sdiff_subset
    let Xv : Finset V := X.map ⟨Subtype.val, Subtype.val_injective⟩
    have hXv_sub : Xv ⊆ C := fun u hu => by
      rcases Finset.mem_map.1 hu with ⟨c, _, rfl⟩; exact c.2
    have hN'_sub : D.undirN S' ⊆ C \ Xv := by
      intro u hu
      rcases D.mem_undirN.1 hu with ⟨huS', s, hsS', hadj⟩
      have hsS : s ∈ S := (Finset.mem_sdiff.1 hsS').1
      have hsN : s ∉ N := (Finset.mem_sdiff.1 hsS').2
      have huS : u ∉ S := fun huS_mem => by
        rcases hadj with h1 | h2
        · exact hS_ind u huS_mem s hsS h1
        · exact hS_ind s hsS u huS_mem h2
      have huC : u ∈ C := D.mem_undirN.2 ⟨huS, s, hsS, hadj⟩
      refine Finset.mem_sdiff.2 ⟨huC, fun huXv => ?_⟩
      rcases Finset.mem_map.1 huXv with ⟨c, hcX, hce⟩
      apply hsN
      refine Finset.mem_biUnion.2 ⟨c, hcX, Finset.mem_filter.2 ⟨hsS, ?_⟩⟩
      have hcu : c.1 = u := hce
      rwa [hcu]
    have hN'_le : (D.undirN S').card ≤ C.card - X.card := by
      calc (D.undirN S').card
          ≤ (C \ Xv).card := Finset.card_le_card hN'_sub
        _ = C.card - Xv.card := Finset.card_sdiff_of_subset hXv_sub
        _ = C.card - X.card := by rw [Finset.card_map]
    have hS'_card : S'.card = S.card - N.card := Finset.card_sdiff_of_subset hNS
    have hle := hS_max S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS'_ind⟩)
    have hNS_card : N.card ≤ S.card := Finset.card_le_card hNS
    have hXC_card : X.card ≤ C.card := by
      calc X.card = Xv.card := (Finset.card_map _).symm
        _ ≤ C.card := Finset.card_le_card hXv_sub
    dsimp only [C, N] at hN'_le hS'_card hNS_card hXC_card
    omega
  obtain ⟨m, hm_inj, hm_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' nbrS).1 hHall
  have hm_S : ∀ c : {c : V // c ∈ C}, m c ∈ S := fun c => (Finset.mem_filter.1 (hm_mem c)).1
  have hm_adj : ∀ c : {c : V // c ∈ C}, D.adj c.1 (m c) ∨ D.adj (m c) c.1 :=
    fun c => (Finset.mem_filter.1 (hm_mem c)).2
  let mC : Finset V := Finset.univ.image m
  have hmC_sub : mC ⊆ S := fun s hs => by
    rcases Finset.mem_image.1 hs with ⟨c, _, rfl⟩; exact hm_S c
  have hmC_card : mC.card = C.card := by
    rw [Finset.card_image_of_injective _ hm_inj, Finset.card_univ, Fintype.card_coe]
  let G_sub : Finset {c : V // c ∈ C} := Finset.univ.filter fun c => D.adj (m c) c.1
  let G : Finset V := G_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  let L : Finset V := C \ G
  let J : Finset V := S \ mC
  have hGC : G ⊆ C := fun u hu => by
    rcases Finset.mem_map.1 hu with ⟨c, _, rfl⟩; exact c.2
  have hJS : J ⊆ S := Finset.sdiff_subset
  have hcard_V : Fintype.card V + J.card = H.card + 2 * S.card := by
    have hdisj_SCH : Disjoint (S ∪ C) H := Finset.disjoint_sdiff
    have hunion_SCH : (S ∪ C) ∪ H = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hV_eq : Fintype.card V = S.card + C.card + H.card := by
      rw [← Finset.card_univ, ← hunion_SCH, Finset.card_union_of_disjoint hdisj_SCH,
        Finset.card_union_of_disjoint hdisj_SC]
    have hJ_card : J.card = S.card - C.card := by
      rw [Finset.card_sdiff_of_subset hmC_sub, hmC_card]
    have hCS_le : C.card ≤ S.card := by
      rw [← hmC_card]; exact Finset.card_le_card hmC_sub
    omega
  refine ⟨S, C, H, G, L, J, hS_ind, rfl, rfl, hGC, rfl, hJS, hH_ind, hcard_V, ?_⟩
  intro Q hQ
  let L_sub : Finset {c : V // c ∈ C} := Finset.univ.filter fun c => ¬ D.adj (m c) c.1
  have hL_eq : L = L_sub.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext u
    simp only [L, G, G_sub, L_sub, Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨huC, huG⟩
      refine ⟨⟨u, huC⟩, fun hadj => huG ⟨⟨u, huC⟩, hadj, rfl⟩, rfl⟩
    · rintro ⟨⟨u, huC⟩, hnadj, rfl⟩
      refine ⟨huC, ?_⟩
      rintro ⟨c, hadj, hce⟩
      have : c = ⟨u, huC⟩ := Subtype.ext hce
      exact hnadj (this ▸ hadj)
  let mL : Finset V := L_sub.image m
  have hmL_sub : mL ⊆ S := fun s hs => by
    rcases Finset.mem_image.1 hs with ⟨c, _, rfl⟩; exact hm_S c
  let Q₀ : Finset V := (Q \ S) ∪ (Q ∩ mL)
  let candY : Finset (Finset V) :=
    (Q ∩ (S \ mL)).powerset.filter fun Y => D.inN (Q₀ ∪ Y) = D.inN Q
  have hcandY_ne : candY.Nonempty := by
    refine ⟨Q ∩ (S \ mL), Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.Subset.refl _), ?_⟩⟩
    congr 1
    ext v
    simp only [Q₀, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    by_cases hvS : v ∈ S <;> by_cases hvmL : v ∈ mL
    · simp [hvS, hvmL]
    · simp [hvS, hvmL]
    · exact (hvS (hmL_sub hvmL)).elim
    · simp [hvS, hvmL]
  obtain ⟨Y, hY_mem, hY_min⟩ := candY.exists_min_image Finset.card hcandY_ne
  have hY_sub : Y ⊆ Q ∩ (S \ mL) := Finset.mem_powerset.1 (Finset.mem_filter.1 hY_mem).1
  have hY_inN : D.inN (Q₀ ∪ Y) = D.inN Q := (Finset.mem_filter.1 hY_mem).2
  let R : Finset V := Q₀ ∪ Y
  have hRQ : R ⊆ Q := fun v hv => by
    rcases Finset.mem_union.1 hv with hv0 | hvY
    · rcases Finset.mem_union.1 hv0 with hv1 | hv2
      · exact (Finset.mem_sdiff.1 hv1).1
      · exact (Finset.mem_inter.1 hv2).1
    · exact (Finset.mem_inter.1 (hY_sub hvY)).1
  have hQ₀_disj_Y : Disjoint Q₀ Y := by
    rw [Finset.disjoint_left]
    intro v hv0 hvY
    have hvS : v ∈ S := (Finset.mem_sdiff.1 (Finset.mem_inter.1 (hY_sub hvY)).2).1
    have hvmL : v ∉ mL := (Finset.mem_sdiff.1 (Finset.mem_inter.1 (hY_sub hvY)).2).2
    rcases Finset.mem_union.1 hv0 with hv1 | hv2
    · exact (Finset.mem_sdiff.1 hv1).2 hvS
    · exact hvmL (Finset.mem_inter.1 hv2).2
  have hpriv : ∀ y ∈ Y, ∃ p : V, D.adj p y ∧ p ∉ D.inN (R.erase y) := by
    intro y hyY
    by_contra hno
    push Not at hno
    have hin_eq : D.inN (Q₀ ∪ Y.erase y) = D.inN Q := by
      apply Finset.Subset.antisymm
      · exact (D.inN_mono (Finset.union_subset_union_right (Finset.erase_subset y Y))).trans
          hY_inN.le
      · rw [← hY_inN]
        intro u hu
        rcases (D.mem_inN).1 hu with ⟨x, hxR, hux⟩
        by_cases hxy : x = y
        · subst hxy
          have h1 : u ∈ D.inN (R.erase x) := hno u hux
          have herase : R.erase x = Q₀ ∪ Y.erase x := by
            ext z
            simp only [R, Finset.mem_erase, Finset.mem_union]
            constructor
            · rintro ⟨hzx, hz0 | hzY⟩
              · exact Or.inl hz0
              · exact Or.inr ⟨hzx, hzY⟩
            · rintro (hz0 | ⟨hzx, hzY⟩)
              · refine ⟨fun h => Finset.disjoint_left.1 hQ₀_disj_Y (h ▸ hz0) hyY, Or.inl hz0⟩
              · exact ⟨hzx, Or.inr hzY⟩
          exact herase ▸ h1
        · refine (D.mem_inN).2 ⟨x, ?_, hux⟩
          rcases Finset.mem_union.1 hxR with hx0 | hxY
          · exact Finset.mem_union_left _ hx0
          · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hxy, hxY⟩)
    have hmem_er : Y.erase y ∈ candY := Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 ((Finset.erase_subset y Y).trans hY_sub), hin_eq⟩
    have hle := hY_min (Y.erase y) hmem_er
    have hlt : (Y.erase y).card < Y.card := Finset.card_erase_lt_of_mem hyY
    omega
  choose p hp_adj hp_priv using hpriv
  let pY : Finset V := Y.attach.image fun y => p y.1 y.2
  have hp_inj :
      Set.InjOn (fun y : {y : V // y ∈ Y} => p y.1 y.2) (Set.univ : Set {y // y ∈ Y}) := by
    intro y₁ _ y₂ _ heq
    dsimp only at heq
    by_contra hne
    have hy12 : y₁.1 ≠ y₂.1 := fun h => hne (Subtype.ext h)
    have hy₂_in : y₂.1 ∈ R.erase y₁.1 :=
      Finset.mem_erase.2 ⟨Ne.symm hy12, Finset.mem_union_right _ y₂.2⟩
    have : p y₁.1 y₁.2 ∈ D.inN (R.erase y₁.1) :=
      (D.mem_inN).2 ⟨y₂.1, hy₂_in, heq ▸ hp_adj y₂.1 y₂.2⟩
    exact hp_priv y₁.1 y₁.2 this
  have hpY_card : pY.card = Y.card := by
    rw [Finset.card_image_of_injOn
        (by intro a _ b _ h; exact hp_inj (Set.mem_univ a) (Set.mem_univ b) h),
      Finset.card_attach]
  let L_Q : Finset V := (L_sub.filter fun c => m c ∈ Q).map ⟨Subtype.val, Subtype.val_injective⟩
  have hLQ_card : L_Q.card = (Q ∩ mL).card := by
    rw [Finset.card_map]
    have himg : (L_sub.filter fun c => m c ∈ Q).image m = Q ∩ mL := by
      ext s
      simp only [mL, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨c, ⟨hcL, hmcQ⟩, rfl⟩; exact ⟨hmcQ, c, hcL, rfl⟩
      · rintro ⟨hsQ, c, hcL, rfl⟩; exact ⟨c, ⟨hcL, hsQ⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hm_inj]
  have hpY_sub : pY ⊆ C ∩ D.closedIn Q := by
    intro u hu
    rcases Finset.mem_image.1 hu with ⟨⟨y, hyY⟩, _, rfl⟩
    have hyQ : y ∈ Q := (Finset.mem_inter.1 (hY_sub hyY)).1
    have hyS : y ∈ S := (Finset.mem_sdiff.1 (Finset.mem_inter.1 (hY_sub hyY)).2).1
    have huS : p y hyY ∉ S := fun h => hS_ind (p y hyY) h y hyS (hp_adj y hyY)
    have huC : p y hyY ∈ C := D.mem_undirN.2 ⟨huS, y, hyS, Or.inl (hp_adj y hyY)⟩
    have hucl : p y hyY ∈ D.closedIn Q := (D.mem_closedIn).2 (Or.inr ⟨y, hyQ, hp_adj y hyY⟩)
    exact Finset.mem_inter.2 ⟨huC, hucl⟩
  have hLQ_sub : L_Q ⊆ C ∩ D.closedIn Q := by
    intro u hu
    rcases Finset.mem_map.1 hu with ⟨c, hc, rfl⟩
    rcases Finset.mem_filter.1 hc with ⟨hcL, hmcQ⟩
    have hnot : ¬ D.adj (m c) c.1 := (Finset.mem_filter.1 hcL).2
    have hcm : D.adj c.1 (m c) := (hm_adj c).resolve_right hnot
    exact Finset.mem_inter.2 ⟨c.2, (D.mem_closedIn).2 (Or.inr ⟨m c, hmcQ, hcm⟩)⟩
  have hQC_sub : Q ∩ C ⊆ C ∩ D.closedIn Q := fun u hu =>
    Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hu).2, D.subset_closedIn Q (Finset.mem_inter.1 hu).1⟩
  have hdisj_QC_LQ : Disjoint (Q ∩ C) L_Q := by
    rw [Finset.disjoint_left]
    intro u huQC huLQ
    rcases Finset.mem_map.1 huLQ with ⟨c, hc, rfl⟩
    rcases Finset.mem_filter.1 hc with ⟨hcL, hmcQ⟩
    have hcm : D.adj c.1 (m c) := (hm_adj c).resolve_right (Finset.mem_filter.1 hcL).2
    exact hQ.1 c.1 (Finset.mem_inter.1 huQC).1 (m c) hmcQ hcm
  have hdisj_QC_pY : Disjoint (Q ∩ C) pY := by
    rw [Finset.disjoint_left]
    intro u huQC hupY
    rcases Finset.mem_image.1 hupY with ⟨⟨y, hyY⟩, _, rfl⟩
    exact hQ.1 (p y hyY) (Finset.mem_inter.1 huQC).1 y
      (Finset.mem_inter.1 (hY_sub hyY)).1 (hp_adj y hyY)
  have hdisj_LQ_pY : Disjoint L_Q pY := by
    rw [Finset.disjoint_left]
    intro u huLQ hupY
    rcases Finset.mem_map.1 huLQ with ⟨c, hc, rfl⟩
    rcases Finset.mem_filter.1 hc with ⟨hcL, hmcQ⟩
    rcases Finset.mem_image.1 hupY with ⟨⟨y, hyY⟩, _, hpy⟩
    have hcm : D.adj c.1 (m c) := (hm_adj c).resolve_right (Finset.mem_filter.1 hcL).2
    have hmc_mL : m c ∈ mL := Finset.mem_image.2 ⟨c, hcL, rfl⟩
    have hmc_ne_y : m c ≠ y := fun heq =>
      (Finset.mem_sdiff.1 (Finset.mem_inter.1 (hY_sub hyY)).2).2 (heq ▸ hmc_mL)
    have hmc_R : m c ∈ R.erase y := Finset.mem_erase.2
      ⟨hmc_ne_y, Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hmcQ, hmc_mL⟩))⟩
    exact hp_priv y hyY ((D.mem_inN).2 ⟨m c, hmc_R, hpy.symm ▸ hcm⟩)
  have hsum_three : (Q ∩ C).card + (Q ∩ mL).card + Y.card ≤ (C ∩ D.closedIn Q).card := by
    rw [← hLQ_card, ← hpY_card, ← Finset.card_union_of_disjoint hdisj_QC_LQ,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdisj_QC_pY, hdisj_LQ_pY⟩)]
    exact Finset.card_le_card (Finset.union_subset (Finset.union_subset hQC_sub hLQ_sub) hpY_sub)
  have hQ_sdiff_S : Q \ S = (Q ∩ H) ∪ (Q ∩ C) := by
    ext v
    simp only [H, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_univ, true_and]
    by_cases hvS : v ∈ S <;> by_cases hvC : v ∈ C
    · exact ((Finset.disjoint_left.1 hdisj_SC) hvS hvC).elim
    · simp [hvS, hvC]
    · simp [hvS, hvC]
    · simp [hvS, hvC]
  have hdisj_QH_QC : Disjoint (Q ∩ H) (Q ∩ C) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hv1).2).2
      (Finset.mem_union_right _ (Finset.mem_inter.1 hv2).2)
  have hdisj_QsS_QmL : Disjoint (Q \ S) (Q ∩ mL) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.1 hv1).2 (hmL_sub (Finset.mem_inter.1 hv2).2)
  have hR_card : R.card ≤ (Q ∩ H).card + (C ∩ D.closedIn Q).card := by
    have h1 : R.card = (Q ∩ H).card + (Q ∩ C).card + (Q ∩ mL).card + Y.card := by
      rw [Finset.card_union_of_disjoint hQ₀_disj_Y, Finset.card_union_of_disjoint hdisj_QsS_QmL,
        hQ_sdiff_S, Finset.card_union_of_disjoint hdisj_QH_QC]
    omega
  let Z : Finset V := Q \ D.closedIn (D.closedIn R)
  let P : Finset V := R ∪ Z
  have hPQ : P ⊆ Q := Finset.union_subset hRQ Finset.sdiff_subset
  have hP_qk : D.IsQuasiKernel P := by
    refine ⟨D.isIndep_subset hQ.1 hPQ, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
    by_cases hvQ : v ∈ Q
    · by_cases hvR2 : v ∈ D.closedIn (D.closedIn R)
      · exact D.closedIn_mono (D.closedIn_mono Finset.subset_union_left) hvR2
      · exact D.subset_closedIn _ (D.subset_closedIn _
          (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hvQ, hvR2⟩)))
    · have hvQ2 : v ∈ D.closedIn (D.closedIn Q) := hQ.2 ▸ Finset.mem_univ v
      have hvR2 : v ∈ D.closedIn (D.closedIn R) := by
        rcases (D.mem_closedIn).1 hvQ2 with hv1 | ⟨u, hu1, hvu⟩
        · rcases (D.mem_closedIn).1 hv1 with h | h
          · exact (hvQ h).elim
          · exact D.subset_closedIn _ (D.inN_subset_closedIn R (hY_inN.symm ▸ (D.mem_inN).2 h))
        · rcases (D.mem_closedIn).1 hu1 with huQ | huin
          · exact D.subset_closedIn _
              (D.inN_subset_closedIn R (hY_inN.symm ▸ (D.mem_inN).2 ⟨u, huQ, hvu⟩))
          · exact (D.mem_closedIn).2
              (Or.inr ⟨u, D.inN_subset_closedIn R (hY_inN.symm ▸ (D.mem_inN).2 huin), hvu⟩)
      exact D.closedIn_mono (D.closedIn_mono Finset.subset_union_left) hvR2
  let G_hit_sub : Finset {c : V // c ∈ C} := G_sub.filter fun c => c.1 ∈ D.closedIn Q
  let mG_hit : Finset V := G_hit_sub.image m
  let J_hit : Finset V := J.filter fun j => ∃ c ∈ D.closedIn Q, D.adj j c
  have hZ_sub_S : Z ⊆ S := fun z hz => by
    have hzQ : z ∈ Q := (Finset.mem_sdiff.1 hz).1
    have hzR2 : z ∉ D.closedIn (D.closedIn R) := (Finset.mem_sdiff.1 hz).2
    by_contra hzS
    have hzR : z ∈ R :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hzQ, hzS⟩))
    exact hzR2 (D.subset_closedIn _ (D.subset_closedIn _ hzR))
  have hZ_disj_mL : Disjoint Z mL := by
    rw [Finset.disjoint_left]
    intro z hzZ hzmL
    have hzQ : z ∈ Q := (Finset.mem_sdiff.1 hzZ).1
    have hzR : z ∈ R :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hzQ, hzmL⟩))
    exact (Finset.mem_sdiff.1 hzZ).2 (D.subset_closedIn _ (D.subset_closedIn _ hzR))
  have hZ_disj_mG : Disjoint Z mG_hit := by
    rw [Finset.disjoint_left]
    intro z hzZ hzmG
    rcases Finset.mem_image.1 hzmG with ⟨c, hc, rfl⟩
    rcases Finset.mem_filter.1 hc with ⟨hcG, hccl⟩
    have hmc_adj : D.adj (m c) c.1 := (Finset.mem_filter.1 hcG).2
    have hcR : c.1 ∈ D.closedIn R := by
      rcases (D.mem_closedIn).1 hccl with hcQ | hcin
      · have hcS : c.1 ∉ S := (D.mem_undirN.1 c.2).1
        exact D.subset_closedIn R
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hcQ, hcS⟩)))
      · exact D.inN_subset_closedIn R (hY_inN.symm ▸ (D.mem_inN).2 hcin)
    exact (Finset.mem_sdiff.1 hzZ).2 ((D.mem_closedIn).2 (Or.inr ⟨c.1, hcR, hmc_adj⟩))
  have hZ_disj_Jhit : Disjoint Z J_hit := by
    rw [Finset.disjoint_left]
    intro z hzZ hzJ
    rcases Finset.mem_filter.1 hzJ with ⟨hzJ_mem, c, hccl, hzc⟩
    have hcR : c ∈ D.closedIn R := by
      rcases (D.mem_closedIn).1 hccl with hcQ | hcin
      · have hcS : c ∉ S := fun hcS_mem => hS_ind z (hJS hzJ_mem) c hcS_mem hzc
        exact D.subset_closedIn R
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hcQ, hcS⟩)))
      · exact D.inN_subset_closedIn R (hY_inN.symm ▸ (D.mem_inN).2 hcin)
    exact (Finset.mem_sdiff.1 hzZ).2 ((D.mem_closedIn).2 (Or.inr ⟨c, hcR, hzc⟩))
  have hdisj_mL_mG : Disjoint mL mG_hit := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.1 hs1 with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.1 hs2 with ⟨c₂, hc₂, heq⟩
    have hc12 : c₁ = c₂ := hm_inj heq.symm
    subst hc12
    exact (Finset.mem_filter.1 hc₁).2 (Finset.mem_filter.1 (Finset.mem_filter.1 hc₂).1).2
  have hdisj_mLmG_J : Disjoint (mL ∪ mG_hit) J_hit := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    have hsmC : s ∉ mC := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hs2).1).2
    rcases Finset.mem_union.1 hs1 with h | h
    · rcases Finset.mem_image.1 h with ⟨c, _, rfl⟩
      exact hsmC (Finset.mem_image.2 ⟨c, Finset.mem_univ c, rfl⟩)
    · rcases Finset.mem_image.1 h with ⟨c, _, rfl⟩
      exact hsmC (Finset.mem_image.2 ⟨c, Finset.mem_univ c, rfl⟩)
  have hsub_S : Z ∪ ((mL ∪ mG_hit) ∪ J_hit) ⊆ S := by
    refine Finset.union_subset hZ_sub_S (Finset.union_subset (Finset.union_subset hmL_sub ?_) ?_)
    · intro s hs; rcases Finset.mem_image.1 hs with ⟨c, _, rfl⟩; exact hm_S c
    · exact (Finset.filter_subset _ J).trans hJS
  have hdisj_Z_rest : Disjoint Z ((mL ∪ mG_hit) ∪ J_hit) :=
    Finset.disjoint_union_right.2
      ⟨Finset.disjoint_union_right.2 ⟨hZ_disj_mL, hZ_disj_mG⟩, hZ_disj_Jhit⟩
  have hZ_bound : Z.card + mL.card + mG_hit.card + J_hit.card ≤ S.card := by
    have h1 := Finset.card_le_card hsub_S
    rw [Finset.card_union_of_disjoint hdisj_Z_rest,
      Finset.card_union_of_disjoint hdisj_mLmG_J,
      Finset.card_union_of_disjoint hdisj_mL_mG] at h1
    omega
  have hmL_card : mL.card = L.card := by
    rw [Finset.card_image_of_injective _ hm_inj, hL_eq, Finset.card_map]
  have hmG_card : mG_hit.card = (G ∩ D.closedIn Q).card := by
    rw [Finset.card_image_of_injective _ hm_inj]
    have hmap : G_hit_sub.map ⟨Subtype.val, Subtype.val_injective⟩ = G ∩ D.closedIn Q := by
      ext u
      simp only [G_hit_sub, G, Finset.mem_map, Finset.mem_filter, Finset.mem_inter,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨c, ⟨hcG, hccl⟩, rfl⟩; exact ⟨⟨c, hcG, rfl⟩, hccl⟩
      · rintro ⟨⟨c, hcG, rfl⟩, hccl⟩; exact ⟨c, ⟨hcG, hccl⟩, rfl⟩
    rw [← hmap, Finset.card_map]
  have hC_split : (C ∩ D.closedIn Q).card = (G ∩ D.closedIn Q).card + (L ∩ D.closedIn Q).card := by
    have hunion : (G ∩ D.closedIn Q) ∪ (L ∩ D.closedIn Q) = C ∩ D.closedIn Q := by
      rw [← Finset.union_inter_distrib_right, Finset.union_sdiff_of_subset hGC]
    have hdisj : Disjoint (G ∩ D.closedIn Q) (L ∩ D.closedIn Q) :=
      Finset.disjoint_sdiff.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hL_split : L.card = (L ∩ D.closedIn Q).card + (L \ D.closedIn Q).card := by
    have hunion : (L ∩ D.closedIn Q) ∪ (L \ D.closedIn Q) = L := by
      ext u; by_cases h : u ∈ D.closedIn Q <;> simp [h]
    have hdisj : Disjoint (L ∩ D.closedIn Q) (L \ D.closedIn Q) :=
      Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
    exact (congrArg Finset.card hunion).symm.trans (Finset.card_union_of_disjoint hdisj)
  have hP_le : P.card ≤ R.card + Z.card := Finset.card_union_le R Z
  refine ⟨P, J_hit, hPQ, hP_qk, fun j => Finset.mem_filter, ?_⟩
  omega

/-- Coverage-to-cardinality bridge on sink-free digraphs:
`D.IsSinkFree → D.HasCovGe (1 / 2) → 2 * D.q2 ≤ Fintype.card V`. -/
lemma sinkFree_q2_le_half_of_hasCovGe_half (D : Digraph V) (hSF : D.IsSinkFree)
    (hcov : D.HasCovGe (1 / 2 : ℝ)) : 2 * D.q2 ≤ Fintype.card V := by
  classical
  obtain ⟨S, C, H, G, L, J, _, _, _, _, _, _, hH_ind, hcard_V, htrim⟩ := D.localized_trimming
  have hexit : ∀ j : V, ∃ u : V, D.adj j u := hSF
  choose t ht using hexit
  let f : V → ℝ := fun v => ((J.filter fun j => t j = v).card : ℝ)
  have hf : ∀ v : V, 0 ≤ f v := fun v => Nat.cast_nonneg _
  obtain ⟨Q, hQ, hQcov⟩ := hcov f hf
  obtain ⟨P, J_hit, _, hP_qk, hJhit_iff, hP_bound⟩ := htrim Q hQ
  have hsum_f : ∑ v : V, f v = (J.card : ℝ) := by
    have h1 : ∀ v : V, f v = ∑ j ∈ J, if t j = v then (1 : ℝ) else 0 := fun v => by simp [f]
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
    have h2 : ∀ j ∈ J, ∑ v : V, (if t j = v then (1 : ℝ) else 0) = 1 := fun j _ => by simp
    rw [Finset.sum_congr rfl h2]
    simp
  have hsum_cl : ∑ v ∈ D.closedIn Q, f v = ((J.filter fun j => t j ∈ D.closedIn Q).card : ℝ) := by
    have h1 : ∀ v ∈ D.closedIn Q, f v = ∑ j ∈ J, if t j = v then (1 : ℝ) else 0 := fun v _ => by
      simp [f]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ j ∈ J, (∑ v ∈ D.closedIn Q, if t j = v then (1 : ℝ) else 0) =
        if t j ∈ D.closedIn Q then (1 : ℝ) else 0 := fun j _ => by
      by_cases h : t j ∈ D.closedIn Q <;> simp [h]
    rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
    simp
  have hJ_sub : J.filter (fun j => t j ∈ D.closedIn Q) ⊆ J_hit := fun j hj => by
    rcases Finset.mem_filter.1 hj with ⟨hjJ, htj⟩
    exact (hJhit_iff j).2 ⟨hjJ, t j, htj, ht j⟩
  have hJ_hit : J.card ≤ 2 * J_hit.card := by
    rw [hsum_f, hsum_cl] at hQcov
    have hle1 : (J.card : ℝ) ≤ 2 * ((J.filter fun j => t j ∈ D.closedIn Q).card : ℝ) := by
      linarith
    have hle2 : J.card ≤ 2 * (J.filter fun j => t j ∈ D.closedIn Q).card := by
      exact_mod_cast hle1
    have hle3 := Finset.card_le_card hJ_sub
    omega
  have hQH_le : 2 * (Q ∩ H).card ≤ H.card :=
    hH_ind (Q ∩ H) Finset.inter_subset_right (D.isIndep_subset hQ.1 Finset.inter_subset_left)
  have h2P : 2 * P.card ≤ Fintype.card V := by omega
  exact (Nat.mul_le_mul_left 2 (D.q2_le_of_isQuasiKernel hP_qk)).trans h2P

end CoverageAndTreewidth

end Digraph

section Track2GallaiAndOneVertexKP

/-! ### Theorem 2.1: Gallai Lexicographic Product, Multiplicative `vQK`, & Prime Reduction -/

/-- **Theorem 2.1 (`q2_gallai_lexProduct_upper_and_prime_reduction`):**
For any quotient digraph `B : Digraph ι` and nonempty finite modules `M i : Digraph (α i)`:
1. **Gallai Lexicographic Upper Bound:** for every 2-QK `I` of `B`,
   `q₂(B[M]) ≤ ∑ i ∈ I, (if ∃ j k, k ∈ I ∧ B.adj i j ∧ B.adj j k then 1 else q₂(M i))`.
2. **Multiplicative `vQK` Preservation:** `B.HasQKLoadLe θ → (∀ i, (M i).HasQKLoadLe η) →`
   `(B.lex M).HasQKLoadLe (θ * η)` (`0 ≤ η`), giving unconditional prime reduction for
   `2 * q₂(B[M]) ≤ |V|` whenever `θ * η ≤ 1 / 2`.
3. **Exact Degenerate Quotients:** Parallel (`B` edgeless) gives `q₂(B[M]) = ∑ q₂(M i)`;
   Complete Bidirected (`|ι| ≥ 2`) gives `q₂(B[M]) = 1`;
   Transitive Tournament gives `q₂(B[M]) = q₂(M t*)`. -/
theorem q2_gallai_lexProduct_upper_and_prime_reduction
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Digraph ι)
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (M : ∀ i, Digraph (α i)) :
    (∀ I : Finset ι, B.IsQuasiKernel I →
      (B.lex M).q2 ≤ ∑ i ∈ I,
        @ite _ (∃ j k : ι, k ∈ I ∧ B.adj i j ∧ B.adj j k)
          (Classical.dec _) 1 (M i).q2) ∧
    (∀ θ η : ℝ, 0 ≤ η → B.HasQKLoadLe θ → (∀ i, (M i).HasQKLoadLe η) →
      (B.lex M).HasQKLoadLe (θ * η)) ∧
    ((∀ i j : ι, ¬ B.adj i j) → (B.lex M).q2 = ∑ i : ι, (M i).q2) ∧
    ((2 ≤ Fintype.card ι ∧ ∀ i j : ι, i ≠ j → B.adj i j) → (B.lex M).q2 = 1) ∧
    ((Nonempty ι ∧ B.IsOriented ∧ (∀ i j : ι, i ≠ j → B.adj i j ∨ B.adj j i) ∧
        (∀ x y z : ι, B.adj x y → B.adj y z → B.adj x z)) →
      ∃ tStar : ι, (∀ j : ι, ¬ B.adj tStar j) ∧ (B.lex M).q2 = (M tStar).q2) ∧
    ((∃ θ η : ℝ, 0 ≤ η ∧ θ * η ≤ 1 / 2 ∧ B.HasQKLoadLe θ ∧ (∀ i, (M i).HasQKLoadLe η)) →
      2 * (B.lex M).q2 ≤ Fintype.card (Σ i, α i)) := by
  classical
  let L := B.lex M
  have hfiber_qk : ∀ (I : Finset ι) (hI : B.IsQuasiKernel I)
      (S : ∀ i, Finset (α i)),
      (∀ i ∈ I, (M i).IsIndep (S i)) →
      (∀ i ∈ I, (S i).Nonempty) →
      (∀ i ∈ I, (∃ j k : ι, k ∈ I ∧ B.adj i j ∧ B.adj j k) ∨ (M i).IsQuasiKernel (S i)) →
      L.IsQuasiKernel (Finset.univ.filter fun p : Σ i, α i => p.1 ∈ I ∧ p.2 ∈ S p.1) := by
    intro I hI S hS_ind hS_ne hS_cov
    let tildeS := Finset.univ.filter fun p : Σ i, α i => p.1 ∈ I ∧ p.2 ∈ S p.1
    refine ⟨?_, Finset.eq_univ_iff_forall.mpr fun p => ?_⟩
    · rintro ⟨i, x⟩ hp ⟨j, y⟩ hq hadj
      rcases Finset.mem_filter.mp hp with ⟨_, hpI, hpS⟩
      rcases Finset.mem_filter.mp hq with ⟨_, hqI, hqS⟩
      rcases hadj with hB | ⟨hij, hM⟩
      · exact hI.1 i hpI j hqI hB
      · dsimp only at hij; subst hij
        exact hS_ind i hpI x hpS y hqS hM
    · rcases p with ⟨i, x⟩
      have hi_cov : i ∈ B.closedIn (B.closedIn I) := hI.2 ▸ Finset.mem_univ i
      rcases (B.mem_closedIn).1 hi_cov with hi1 | ⟨j, hj1, hij⟩
      · rcases (B.mem_closedIn).1 hi1 with hiI | ⟨j, hjI, hij⟩
        · rcases hS_cov i hiI with ⟨j, k, hkI, hij, hjk⟩ | hSQK
          · obtain ⟨s, hs⟩ := hS_ne k hkI
            have h1 : L.adj ⟨i, x⟩ ⟨j, Classical.arbitrary (α j)⟩ := Or.inl hij
            have h2 : L.adj ⟨j, Classical.arbitrary (α j)⟩ ⟨k, s⟩ := Or.inl hjk
            exact (L.mem_closedIn).2 (Or.inr ⟨⟨j, Classical.arbitrary (α j)⟩,
              (L.mem_closedIn).2 (Or.inr ⟨⟨k, s⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkI, hs⟩, h2⟩), h1⟩)
          · have hx_cov : x ∈ (M i).closedIn ((M i).closedIn (S i)) :=
              hSQK.2 ▸ Finset.mem_univ x
            rcases (M i).mem_closedIn.1 hx_cov with hx1 | ⟨y, hy1, hxy⟩
            · rcases (M i).mem_closedIn.1 hx1 with hxS | ⟨s, hsS, hxs⟩
              · exact L.subset_closedIn _ (L.subset_closedIn _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiI, hxS⟩))
              · exact L.subset_closedIn _ ((L.mem_closedIn).2 (Or.inr ⟨⟨i, s⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiI, hsS⟩, Or.inr ⟨rfl, hxs⟩⟩))
            · rcases (M i).mem_closedIn.1 hy1 with hyS | ⟨s, hsS, hys⟩
              · exact L.subset_closedIn _ ((L.mem_closedIn).2 (Or.inr ⟨⟨i, y⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiI, hyS⟩, Or.inr ⟨rfl, hxy⟩⟩))
              · exact (L.mem_closedIn).2 (Or.inr ⟨⟨i, y⟩, (L.mem_closedIn).2
                  (Or.inr ⟨⟨i, s⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiI, hsS⟩,
                    Or.inr ⟨rfl, hys⟩⟩), Or.inr ⟨rfl, hxy⟩⟩)
        · obtain ⟨s, hs⟩ := hS_ne j hjI
          exact L.subset_closedIn _ ((L.mem_closedIn).2 (Or.inr ⟨⟨j, s⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjI, hs⟩, Or.inl hij⟩))
      · rcases (B.mem_closedIn).1 hj1 with hjI | ⟨k, hkI, hjk⟩
        · obtain ⟨s, hs⟩ := hS_ne j hjI
          exact L.subset_closedIn _ ((L.mem_closedIn).2 (Or.inr ⟨⟨j, s⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjI, hs⟩, Or.inl hij⟩))
        · obtain ⟨s, hs⟩ := hS_ne k hkI
          exact (L.mem_closedIn).2 (Or.inr ⟨⟨j, Classical.arbitrary (α j)⟩,
            (L.mem_closedIn).2 (Or.inr ⟨⟨k, s⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkI, hs⟩, Or.inl hjk⟩), Or.inl hij⟩)
  have hcard_tilde : ∀ (I : Finset ι) (S : ∀ i, Finset (α i)),
      (Finset.univ.filter fun p : Σ i, α i => p.1 ∈ I ∧ p.2 ∈ S p.1).card =
        ∑ i ∈ I, (S i).card := by
    intro I S
    let tildeS := Finset.univ.filter fun p : Σ i, α i => p.1 ∈ I ∧ p.2 ∈ S p.1
    have hsum : ∑ p ∈ tildeS, (1 : ℕ) = ∑ i ∈ I, ∑ x ∈ S i, (1 : ℕ) := by
      have heq : tildeS = I.sigma S := by
        ext ⟨i, x⟩
        simp [tildeS]
      rw [heq, Finset.sum_sigma']
    simpa using hsum
  have hupper : ∀ I : Finset ι, B.IsQuasiKernel I →
      L.q2 ≤ ∑ i ∈ I,
        @ite _ (∃ j k : ι, k ∈ I ∧ B.adj i j ∧ B.adj j k) (Classical.dec _) 1 (M i).q2 := by
    intro I hI
    have hex_S : ∀ i : ι, ∃ S : Finset (α i),
        (M i).IsIndep S ∧ S.Nonempty ∧
        ((∃ j k : ι, k ∈ I ∧ B.adj i j ∧ B.adj j k) ∨ (M i).IsQuasiKernel S) ∧
        S.card = @ite _ (∃ j k : ι, k ∈ I ∧ B.adj i j ∧ B.adj j k)
          (Classical.dec _) 1 (M i).q2 := by
      intro i
      by_cases h2 : ∃ j k : ι, k ∈ I ∧ B.adj i j ∧ B.adj j k
      · let x₀ := Classical.arbitrary (α i)
        refine ⟨{x₀}, fun u hu v hv => ?_, ⟨x₀, Finset.mem_singleton_self _⟩, Or.inl h2, ?_⟩
        · simp only [Finset.mem_singleton] at hu hv; rw [hu, hv]; exact (M i).loopless x₀
        · simp [h2]
      · obtain ⟨S, hSQK, hScard⟩ := (M i).exists_isQuasiKernel_card_eq_q2
        refine ⟨S, hSQK.1, (M i).nonempty_of_isQuasiKernel hSQK, Or.inr hSQK, ?_⟩
        simp [h2, hScard]
    choose S hS_ind hS_ne hS_cov hS_card using hex_S
    have hQK := hfiber_qk I hI S (fun i _ => hS_ind i) (fun i _ => hS_ne i)
      (fun i _ => hS_cov i)
    refine (L.q2_le_of_isQuasiKernel hQK).trans ?_
    rw [hcard_tilde I S]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => hS_card i)
  have hload : ∀ θ η : ℝ, 0 ≤ η → B.HasQKLoadLe θ → (∀ i, (M i).HasQKLoadLe η) →
      L.HasQKLoadLe (θ * η) := by
    intro θ η hη hB hM w hw
    let wB : ι → ℝ := fun i => ∑ x : α i, w ⟨i, x⟩
    have hwB : ∀ i, 0 ≤ wB i := fun i => Finset.sum_nonneg fun x _ => hw ⟨i, x⟩
    obtain ⟨I, hI, hIw⟩ := hB wB hwB
    have hchoose : ∀ i : ι, ∃ S : Finset (α i),
        (M i).IsQuasiKernel S ∧ ∑ x ∈ S, w ⟨i, x⟩ ≤ η * wB i := fun i =>
      hM i (fun x => w ⟨i, x⟩) (fun x => hw ⟨i, x⟩)
    choose S hSQK hSw using hchoose
    have hQK := hfiber_qk I hI S (fun i _ => (hSQK i).1)
      (fun i _ => (M i).nonempty_of_isQuasiKernel (hSQK i)) (fun i _ => Or.inr (hSQK i))
    let tildeS := Finset.univ.filter fun p : Σ i, α i => p.1 ∈ I ∧ p.2 ∈ S p.1
    have hsum_tilde : ∑ p ∈ tildeS, w p = ∑ i ∈ I, ∑ x ∈ S i, w ⟨i, x⟩ := by
      have heq : tildeS = I.sigma S := by ext ⟨i, x⟩; simp [tildeS]
      rw [heq, Finset.sum_sigma']
    have hsum_univ : ∑ p : Σ i, α i, w p = ∑ i : ι, wB i := by
      exact Fintype.sum_sigma w
    refine ⟨tildeS, hQK, ?_⟩
    rw [hsum_tilde, hsum_univ]
    calc ∑ i ∈ I, ∑ x ∈ S i, w ⟨i, x⟩
        ≤ ∑ i ∈ I, η * wB i := Finset.sum_le_sum fun i _ => hSw i
      _ = η * ∑ i ∈ I, wB i := (Finset.mul_sum ..).symm
      _ ≤ η * (θ * ∑ i : ι, wB i) := mul_le_mul_of_nonneg_left hIw hη
      _ = θ * η * ∑ i : ι, wB i := by ring
  refine ⟨hupper, hload, ?_, ?_, ?_, ?_⟩
  · intro hno
    have hI_univ : B.IsQuasiKernel Finset.univ := ⟨fun i _ j _ => hno i j, by
      ext i; simp [Digraph.mem_closedIn]⟩
    have hle : L.q2 ≤ ∑ i : ι, (M i).q2 := by
      have h1 := hupper Finset.univ hI_univ
      refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
      have hno2 : ¬ ∃ j k : ι, k ∈ (Finset.univ : Finset ι) ∧ B.adj i j ∧ B.adj j k := by
        rintro ⟨j, _, _, hij, _⟩; exact hno i j hij
      split_ifs
      exact le_rfl
    obtain ⟨Q, hQ, hQcard⟩ := L.exists_isQuasiKernel_card_eq_q2
    have hQ_fiber : ∀ i : ι, (M i).IsQuasiKernel
        (Finset.univ.filter fun x : α i => (⟨i, x⟩ : Σ j, α j) ∈ Q) := by
      intro i
      let Qi := Finset.univ.filter fun x : α i => (⟨i, x⟩ : Σ j, α j) ∈ Q
      refine ⟨fun x hx y hy hadj => ?_, Finset.eq_univ_iff_forall.mpr fun x => ?_⟩
      · exact hQ.1 ⟨i, x⟩ (Finset.mem_filter.mp hx).2 ⟨i, y⟩ (Finset.mem_filter.mp hy).2
          (Or.inr ⟨rfl, hadj⟩)
      · have hxcov : (⟨i, x⟩ : Σ j, α j) ∈ L.closedIn (L.closedIn Q) :=
          hQ.2 ▸ Finset.mem_univ _
        rcases (L.mem_closedIn).1 hxcov with h1 | ⟨⟨j, y⟩, hy1, hij⟩
        · rcases (L.mem_closedIn).1 h1 with hq | ⟨⟨j, y⟩, hyQ, hij⟩
          · exact (M i).subset_closedIn _ ((M i).subset_closedIn _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩))
          · rcases hij with hB | ⟨hij', hM⟩
            · exact (hno i j hB).elim
            · dsimp only at hij'; subst hij'
              exact (M i).subset_closedIn _ ((M i).mem_closedIn.2
                (Or.inr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyQ⟩, hM⟩))
        · rcases hij with hB | ⟨hij', hMxy⟩
          · exact (hno i j hB).elim
          · dsimp only at hij'; subst hij'
            rcases (L.mem_closedIn).1 hy1 with hyQ | ⟨⟨k, z⟩, hzQ, hjk⟩
            · exact (M i).subset_closedIn _ ((M i).mem_closedIn.2
                (Or.inr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyQ⟩, hMxy⟩))
            · rcases hjk with hB | ⟨hjk', hMyz⟩
              · exact (hno i k hB).elim
              · dsimp only at hjk'; subst hjk'
                exact (M i).mem_closedIn.2 (Or.inr ⟨y, (M i).mem_closedIn.2
                  (Or.inr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzQ⟩, hMyz⟩), hMxy⟩)
    have hge : ∑ i : ι, (M i).q2 ≤ L.q2 := by
      rw [← hQcard]
      have hcard_Q : Q.card = ∑ i : ι,
          (Finset.univ.filter fun x : α i => (⟨i, x⟩ : Σ j, α j) ∈ Q).card := by
        have heq : Q = (Finset.univ : Finset ι).sigma
            (fun i => Finset.univ.filter fun x : α i => (⟨i, x⟩ : Σ j, α j) ∈ Q) := by
          ext ⟨i, x⟩; simp
        conv_lhs => rw [heq]
        simp [Finset.card_sigma]
      rw [hcard_Q]
      exact Finset.sum_le_sum fun i _ => (M i).q2_le_of_isQuasiKernel (hQ_fiber i)
    exact le_antisymm hle hge
  · rintro ⟨hcard2, hcomp⟩
    have hne : (Finset.univ : Finset ι).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    obtain ⟨i₀, _⟩ := hne
    have hex_j : ∃ j : ι, j ≠ i₀ := by
      by_contra hno
      push Not at hno
      have h1 : (Finset.univ : Finset ι).card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ =>
        (hno a).trans (hno b).symm
      rw [Finset.card_univ] at h1
      omega
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hI0 : B.IsQuasiKernel {i₀} := by
      refine ⟨fun u hu v hv hadj => ?_, Finset.eq_univ_iff_forall.mpr fun i => ?_⟩
      · simp only [Finset.mem_singleton] at hu hv; rw [hu, hv] at hadj; exact B.loopless i₀ hadj
      · by_cases hi : i = i₀
        · subst hi
          exact (B.mem_closedIn).2 (Or.inr ⟨j₀, (B.mem_closedIn).2
            (Or.inr ⟨i, Finset.mem_singleton_self _, hcomp j₀ i hj₀⟩), hcomp i j₀ hj₀.symm⟩)
        · exact B.subset_closedIn _ ((B.mem_closedIn).2
            (Or.inr ⟨i₀, Finset.mem_singleton_self _, hcomp i i₀ hi⟩))
    have hle1 : L.q2 ≤ 1 := by
      have h1 := hupper {i₀} hI0
      have hcyc : ∃ j k : ι, k ∈ ({i₀} : Finset ι) ∧ B.adj i₀ j ∧ B.adj j k :=
        ⟨j₀, i₀, Finset.mem_singleton_self _, hcomp i₀ j₀ hj₀.symm, hcomp j₀ i₀ hj₀⟩
      rw [Finset.sum_singleton] at h1
      split_ifs at h1
      exact h1
    have hne_L : Nonempty (Σ i, α i) := ⟨⟨i₀, Classical.arbitrary (α i₀)⟩⟩
    obtain ⟨Q, hQ, hQcard⟩ := L.exists_isQuasiKernel_card_eq_q2
    have hpos : 1 ≤ L.q2 := by
      rw [← hQcard]
      exact Finset.card_pos.mpr (L.nonempty_of_isQuasiKernel hQ)
    exact le_antisymm hle1 hpos
  · rintro ⟨hne, hOr, htour, htrans⟩
    have hex_sink : ∃ tStar : ι, ∀ j : ι, ¬ B.adj tStar j := by
      obtain ⟨tStar, _, hmin⟩ := Finset.univ.exists_min_image
        (fun i : ι => (B.outN {i}).card) Finset.univ_nonempty
      refine ⟨tStar, fun j htj => ?_⟩
      have hsub : B.outN {j} ⊆ (B.outN {tStar}).erase j := fun w hw => by
        rcases (B.mem_outN).1 hw with ⟨u, hu, huw⟩
        rw [Finset.mem_singleton] at hu; subst hu
        refine Finset.mem_erase.mpr ⟨fun heq => B.loopless u (heq ▸ huw), ?_⟩
        exact (B.mem_outN).2 ⟨tStar, Finset.mem_singleton_self _, htrans tStar u w htj huw⟩
      have hj_in : j ∈ B.outN {tStar} := (B.mem_outN).2 ⟨tStar, Finset.mem_singleton_self _, htj⟩
      have hlt : (B.outN {j}).card < (B.outN {tStar}).card :=
        lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hj_in)
      have := hmin j (Finset.mem_univ j)
      omega
    obtain ⟨tStar, htsink⟩ := hex_sink
    have hIt : B.IsQuasiKernel {tStar} := by
      refine ⟨fun u hu v hv hadj => ?_, Finset.eq_univ_iff_forall.mpr fun i => ?_⟩
      · simp only [Finset.mem_singleton] at hu hv; rw [hu, hv] at hadj; exact B.loopless tStar hadj
      · by_cases hi : i = tStar
        · exact B.subset_closedIn _ (B.subset_closedIn _ (hi ▸ Finset.mem_singleton_self _))
        · have hadj : B.adj i tStar := (htour i tStar hi).resolve_right (htsink i)
          exact B.subset_closedIn _ ((B.mem_closedIn).2
            (Or.inr ⟨tStar, Finset.mem_singleton_self _, hadj⟩))
    have hle : L.q2 ≤ (M tStar).q2 := by
      have h1 := hupper {tStar} hIt
      have hno2 : ¬ ∃ j k : ι, k ∈ ({tStar} : Finset ι) ∧ B.adj tStar j ∧ B.adj j k := by
        rintro ⟨j, _, _, htj, _⟩; exact htsink j htj
      rw [Finset.sum_singleton] at h1
      split_ifs at h1
      exact h1
    obtain ⟨Q, hQ, hQcard⟩ := L.exists_isQuasiKernel_card_eq_q2
    let Qt : Finset (α tStar) := Finset.univ.filter fun x => (⟨tStar, x⟩ : Σ i, α i) ∈ Q
    have hQt_qk : (M tStar).IsQuasiKernel Qt := by
      refine ⟨fun x hx y hy hadj => ?_, Finset.eq_univ_iff_forall.mpr fun x => ?_⟩
      · exact hQ.1 ⟨tStar, x⟩ (Finset.mem_filter.mp hx).2 ⟨tStar, y⟩ (Finset.mem_filter.mp hy).2
          (Or.inr ⟨rfl, hadj⟩)
      · have hxcov : (⟨tStar, x⟩ : Σ i, α i) ∈ L.closedIn (L.closedIn Q) :=
          hQ.2 ▸ Finset.mem_univ _
        rcases (L.mem_closedIn).1 hxcov with h1 | ⟨⟨j, y⟩, hy1, hij⟩
        · rcases (L.mem_closedIn).1 h1 with hq | ⟨⟨j, y⟩, hyQ, hij⟩
          · exact (M tStar).subset_closedIn _ ((M tStar).subset_closedIn _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩))
          · rcases hij with hB | ⟨hij', hM⟩
            · exact (htsink j hB).elim
            · dsimp only at hij'; subst hij'
              exact (M tStar).subset_closedIn _ ((M tStar).mem_closedIn.2
                (Or.inr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyQ⟩, hM⟩))
        · rcases hij with hB | ⟨hij', hMxy⟩
          · exact (htsink j hB).elim
          · dsimp only at hij'; subst hij'
            rcases (L.mem_closedIn).1 hy1 with hyQ | ⟨⟨k, z⟩, hzQ, hjk⟩
            · exact (M tStar).subset_closedIn _ ((M tStar).mem_closedIn.2
                (Or.inr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyQ⟩, hMxy⟩))
            · rcases hjk with hB | ⟨hjk', hMyz⟩
              · exact (htsink k hB).elim
              · dsimp only at hjk'; subst hjk'
                exact (M tStar).mem_closedIn.2 (Or.inr ⟨y, (M tStar).mem_closedIn.2
                  (Or.inr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzQ⟩, hMyz⟩), hMxy⟩)
    have hcard_le : Qt.card ≤ Q.card := by
      let f : α tStar → Σ i, α i := fun x => ⟨tStar, x⟩
      have hinj : Function.Injective f := fun x y h => by simpa [f] using h
      calc Qt.card = (Qt.image f).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ Q.card := Finset.card_le_card fun p hp => by
            rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
            exact (Finset.mem_filter.mp hx).2
    have hge : (M tStar).q2 ≤ L.q2 := by
      rw [← hQcard]
      exact ((M tStar).q2_le_of_isQuasiKernel hQt_qk).trans hcard_le
    exact ⟨tStar, htsink, le_antisymm hle hge⟩
  · rintro ⟨θ, η, hη, hle_half, hB, hM⟩
    obtain ⟨Q, hQ, hQw⟩ := hload θ η hη hB hM (fun _ => 1) (fun _ => zero_le_one)
    have hsum1 : ∑ _p : Σ i, α i, (1 : ℝ) = (Fintype.card (Σ i, α i) : ℝ) := by simp
    have hsumQ : ∑ _p ∈ Q, (1 : ℝ) = (Q.card : ℝ) := by simp
    rw [hsum1, hsumQ] at hQw
    have hcard_nn : (0 : ℝ) ≤ (Fintype.card (Σ i, α i) : ℝ) := Nat.cast_nonneg _
    have hle : (Q.card : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card (Σ i, α i) : ℝ) :=
      hle_half_mul hQw hle_half hcard_nn
    have h2Q : 2 * Q.card ≤ Fintype.card (Σ i, α i) := by
      have hR : (2 : ℝ) * (Q.card : ℝ) ≤ (Fintype.card (Σ i, α i) : ℝ) := by linarith
      exact_mod_cast hR
    exact (Nat.mul_le_mul_left 2 (L.q2_le_of_isQuasiKernel hQ)).trans h2Q
where
  hle_half_mul {a b c d : ℝ} (hab : a ≤ b * d) (hbc : b ≤ c) (hd : 0 ≤ d) : a ≤ c * d :=
    hab.trans (mul_le_mul_of_nonneg_right hbc hd)

/--
info: 'DATG.Core.V75CrossPollination.q2_gallai_lexProduct_upper_and_prime_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms q2_gallai_lexProduct_upper_and_prime_reduction

/-! ### Theorem 2.2: Exact `τ_kp ≤ 1` Full `HasHalfCovGe (1 / 2)` via 4-Region 3-QK Proof -/

/-- **Theorem 2.2 (`oneVertex_kp_deletion_hasHalfCovGe_half`):**
For EVERY finite loopless digraph `D` with `τ_kp(D) ≤ 1` (single-vertex deletion kernel-perfect;
arbitrary digons, even cycles, sinks, and unbounded degrees `Δ⁻, Δ⁺, ω` allowed), the 4-region
3-QK proof yields full `D.HasHalfCovGe (1 / 2)` (hence `D.HasCovGe (1 / 2)` and, when sink-free,
`2 * D.q2 ≤ |V|`). -/
theorem oneVertex_kp_deletion_hasHalfCovGe_half
    {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (htau : D.TauKPLeOne) :
    D.HasHalfCovGe (1 / 2 : ℝ) ∧ D.HasCovGe (1 / 2 : ℝ) ∧
    (D.IsSinkFree → 2 * D.q2 ≤ Fintype.card V) := by
  classical
  have hhalf : D.HasHalfCovGe (1 / 2 : ℝ) := by
    obtain ⟨B, hBcard, hBkp⟩ := htau
    by_cases hBemp : B = ∅
    · subst hBemp
      have huniv : Finset.univ \ (∅ : Finset V) = Finset.univ := by simp
      rw [huniv] at hBkp
      obtain ⟨K, hKsub, hKind, hKabs⟩ := hBkp Finset.univ Subset.rfl
      have hK_kern : D.IsKernel K := ⟨hKind, Finset.eq_univ_iff_forall.mpr fun v =>
        hKabs (Finset.mem_univ v)⟩
      intro f hf
      refine ⟨K, D.isQuasiKernel_of_isKernel hK_kern, ?_⟩
      have hsum : ∑ v : V, f v = (∑ v ∈ K, f v) + ∑ v ∈ D.inN K, f v := by
        rw [← D.sum_closedIn_of_isIndep hK_kern.1, hK_kern.2]
      have hnn : 0 ≤ ∑ v ∈ D.inN K, f v := Finset.sum_nonneg fun v _ => hf v
      rw [Digraph.halfWeight, hsum]
      linarith
    · obtain ⟨b, hbB⟩ := Finset.nonempty_iff_ne_empty.mpr hBemp
      have hBeq : B = {b} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hbB, fun x hx => Finset.card_le_one.mp hBcard x hx b hbB⟩
      subst hBeq
      have hErase_eq : Finset.univ \ ({b} : Finset V) = Finset.univ.erase b := by
        ext v; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
      rw [hErase_eq] at hBkp
      obtain ⟨K, hKsub, hKind, hKabs⟩ := hBkp (Finset.univ.erase b) Subset.rfl
      by_cases hbK : b ∈ D.inN K
      · have hK_kern : D.IsKernel K := by
          refine ⟨hKind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
          by_cases hvb : v = b
          · exact hvb ▸ D.inN_subset_closedIn K hbK
          · exact hKabs (Finset.mem_erase.mpr ⟨hvb, Finset.mem_univ v⟩)
        intro f hf
        refine ⟨K, D.isQuasiKernel_of_isKernel hK_kern, ?_⟩
        have hsum : ∑ v : V, f v = (∑ v ∈ K, f v) + ∑ v ∈ D.inN K, f v := by
          rw [← D.sum_closedIn_of_isIndep hK_kern.1, hK_kern.2]
        have hnn : 0 ≤ ∑ v ∈ D.inN K, f v := Finset.sum_nonneg fun v _ => hf v
        rw [Digraph.halfWeight, hsum]
        linarith
      · let U : Finset V := Finset.univ \ D.closedIn {b}
        have hU_sub : U ⊆ Finset.univ.erase b := fun v hv => by
          refine Finset.mem_erase.mpr ⟨fun hvb => ?_, Finset.mem_univ v⟩
          exact (Finset.mem_sdiff.mp hv).2
            (D.subset_closedIn {b} (hvb ▸ Finset.mem_singleton_self b))
        obtain ⟨K_U, hKU_sub, hKU_ind, hKU_abs⟩ := hBkp U hU_sub
        by_cases hbKU : b ∈ D.inN K_U
        · let F : Finset V := D.outN {b} \ D.closedIn {b}
          let W : Finset V := U \ F
          have hW_sub : W ⊆ Finset.univ.erase b := Finset.sdiff_subset.trans hU_sub
          obtain ⟨K_W, hKW_sub, hKW_ind, hKW_abs⟩ := hBkp W hW_sub
          have hb_not_K : b ∉ K := fun h => (Finset.mem_erase.mp (hKsub h)).1 rfl
          have hK_qk : D.IsQuasiKernel K := by
            refine ⟨hKind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
            by_cases hvb : v = b
            · subst hvb
              rcases (D.mem_inN).1 hbKU with ⟨u, huKU, hbu⟩
              have hu_ne : u ≠ v := fun h => (Finset.mem_erase.mp (hU_sub (hKU_sub huKU))).1 h
              have hu_cl : u ∈ D.closedIn K :=
                hKabs (Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ u⟩)
              exact (D.mem_closedIn).2 (Or.inr ⟨u, hu_cl, hbu⟩)
            · exact D.subset_closedIn _ (hKabs (Finset.mem_erase.mpr ⟨hvb, Finset.mem_univ v⟩))
          have hKU_qk : D.IsQuasiKernel K_U := by
            refine ⟨hKU_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
            by_cases hvU : v ∈ U
            · exact D.subset_closedIn _ (hKU_abs hvU)
            · have hv_cl : v ∈ D.closedIn {b} := by
                by_contra hnot; exact hvU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
              rcases (D.mem_closedIn).1 hv_cl with hvb | ⟨x, hx, hvx⟩
              · rw [Finset.mem_singleton] at hvb
                exact D.subset_closedIn _ (D.inN_subset_closedIn _ (hvb ▸ hbKU))
              · rw [Finset.mem_singleton] at hx; rw [hx] at hvx
                exact (D.mem_closedIn).2 (Or.inr ⟨b, D.inN_subset_closedIn _ hbKU, hvx⟩)
          let Q₃ : Finset V := insert b K_W
          have hQ₃_ind : D.IsIndep Q₃ := by
            intro x hx y hy hadj
            rcases Finset.mem_insert.mp hx with hxb | hxW
            · rw [hxb] at hadj
              rcases Finset.mem_insert.mp hy with hyb | hyW
              · rw [hyb] at hadj; exact D.loopless _ hadj
              · have hyU : y ∈ U := Finset.sdiff_subset (hKW_sub hyW)
                have hy_cl : y ∉ D.closedIn {b} := (Finset.mem_sdiff.mp hyU).2
                have hyF : y ∉ F := (Finset.mem_sdiff.mp (hKW_sub hyW)).2
                exact hyF (Finset.mem_sdiff.mpr ⟨(D.mem_outN).2
                  ⟨b, Finset.mem_singleton_self b, hadj⟩, hy_cl⟩)
            · rcases Finset.mem_insert.mp hy with hyb | hyW
              · rw [hyb] at hadj
                have hxU : x ∈ U := Finset.sdiff_subset (hKW_sub hxW)
                exact (Finset.mem_sdiff.mp hxU).2 ((D.mem_closedIn).2
                  (Or.inr ⟨b, Finset.mem_singleton_self b, hadj⟩))
              · exact hKW_ind x hxW y hyW hadj
          have hQ₃_qk : D.IsQuasiKernel Q₃ := by
            refine ⟨hQ₃_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
            by_cases hv_cl : v ∈ D.closedIn {b}
            · exact D.subset_closedIn _ (D.closedIn_mono (Finset.singleton_subset_iff.mpr
                (Finset.mem_insert_self b K_W)) hv_cl)
            · have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_cl⟩
              by_cases hvW : v ∈ W
              · exact D.subset_closedIn _
                  (D.closedIn_mono (Finset.subset_insert b K_W) (hKW_abs hvW))
              · have hvF : v ∈ F := by
                  by_contra hnot; exact hvW (Finset.mem_sdiff.mpr ⟨hvU, hnot⟩)
                have hbv : D.adj b v := by
                  rcases (D.mem_outN).1 (Finset.mem_sdiff.mp hvF).1 with ⟨x, hx, hxv⟩
                  rw [Finset.mem_singleton] at hx; exact hx ▸ hxv
                have hv_notK : v ∉ K := fun hvK => hbK ((D.mem_inN).2 ⟨v, hvK, hbv⟩)
                have hv_ne : v ≠ b := fun h => hv_cl (D.subset_closedIn {b}
                  (h ▸ Finset.mem_singleton_self b))
                have hv_inK : v ∈ D.inN K := by
                  have h1 := hKabs (Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_univ v⟩)
                  rcases (D.mem_closedIn).1 h1 with hmem | hin
                  · exact (hv_notK hmem).elim
                  · exact (D.mem_inN).2 hin
                rcases (D.mem_inN).1 hv_inK with ⟨k, hkK, hvk⟩
                have hk_ne : k ≠ b := (Finset.mem_erase.mp (hKsub hkK)).1
                have hk_clQ₃ : k ∈ D.closedIn Q₃ := by
                  by_cases hk_bcl : k ∈ D.closedIn {b}
                  · exact D.closedIn_mono (Finset.singleton_subset_iff.mpr
                      (Finset.mem_insert_self b K_W)) hk_bcl
                  · have hkU : k ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk_bcl⟩
                    have hk_nF : k ∉ F := fun hkF => by
                      rcases (D.mem_outN).1 (Finset.mem_sdiff.mp hkF).1 with ⟨x, hx, hxk⟩
                      rw [Finset.mem_singleton] at hx; rw [hx] at hxk
                      exact hbK ((D.mem_inN).2 ⟨k, hkK, hxk⟩)
                    exact D.closedIn_mono (Finset.subset_insert b K_W)
                      (hKW_abs (Finset.mem_sdiff.mpr ⟨hkU, hk_nF⟩))
                exact (D.mem_closedIn).2 (Or.inr ⟨k, hk_clQ₃, hvk⟩)
          intro f hf
          have hsum_3 : (3 / 2 : ℝ) * ∑ v : V, f v ≤
              D.halfWeight f K + D.halfWeight f K_U + D.halfWeight f Q₃ := by
            let c : Finset V → V → ℝ := fun Q v =>
              if v ∈ D.inN Q then (1 : ℝ) else if v ∈ Q then (1 / 2 : ℝ) else 0
            have hhalf_eq : ∀ Q : Finset V, D.IsIndep Q →
                D.halfWeight f Q = ∑ v : V, c Q v * f v := by
              intro Q hQ
              rw [Digraph.halfWeight]
              have h1 : ∑ v ∈ D.inN Q, f v =
                  ∑ v : V, (if v ∈ D.inN Q then (1 : ℝ) else 0) * f v := by
                simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
              have h2 : (1 / 2 : ℝ) * ∑ v ∈ Q, f v =
                  ∑ v : V, (if v ∈ Q then (1 / 2 : ℝ) else 0) * f v := by
                rw [Finset.mul_sum]
                simp_rw [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
              rw [h1, h2, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => ?_
              have hdisj := Finset.disjoint_left.mp (D.disjoint_inN_of_isIndep hQ)
              dsimp only [c]
              by_cases hin : v ∈ D.inN Q <;> by_cases hq : v ∈ Q
              · exact (hdisj hq hin).elim
              · simp [hin, hq]
              · simp [hin, hq]
              · simp [hin, hq]
            rw [hhalf_eq K hKind, hhalf_eq K_U hKU_ind, hhalf_eq Q₃ hQ₃_ind,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_le_sum fun v _ => ?_
            have hc_ge : (3 / 2 : ℝ) ≤ c K v + c K_U v + c Q₃ v := by
              have hnonneg : ∀ Q v, 0 ≤ c Q v := fun Q v => by
                dsimp only [c]; split_ifs <;> norm_num
              have hc_cl : ∀ Q, v ∈ D.closedIn Q → (1 / 2 : ℝ) ≤ c Q v := fun Q hv => by
                dsimp only [c]
                rcases (D.mem_closedIn).1 hv with hvQ | hvIn
                · split_ifs <;> norm_num
                · simp [(D.mem_inN).2 hvIn]; norm_num
              by_cases hvb : v = b
              · subst hvb
                have h2 : c K_U v = 1 := by dsimp only [c]; simp [hbKU]
                have h3 : c Q₃ v = 1 / 2 := by
                  have hnot : v ∉ D.inN Q₃ := Finset.disjoint_left.mp
                    (D.disjoint_inN_of_isIndep hQ₃_ind) (Finset.mem_insert_self v K_W)
                  dsimp only [c]; simp [hnot, Q₃]
                have h1 := hnonneg K v
                linarith
              · have hvK_cl : v ∈ D.closedIn K :=
                  hKabs (Finset.mem_erase.mpr ⟨hvb, Finset.mem_univ v⟩)
                have h1_half : (1 / 2 : ℝ) ≤ c K v := hc_cl K hvK_cl
                by_cases hv_bcl : v ∈ D.closedIn {b}
                · have hv_inb : v ∈ D.inN {b} := by
                    rcases (D.mem_closedIn).1 hv_bcl with h | h
                    · exact (hvb (Finset.mem_singleton.mp h)).elim
                    · exact (D.mem_inN).2 h
                  have hv_inQ₃ : v ∈ D.inN Q₃ :=
                    D.inN_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self b K_W))
                      hv_inb
                  have h3 : c Q₃ v = 1 := by dsimp only [c]; simp [hv_inQ₃]
                  have h2 := hnonneg K_U v
                  linarith
                · have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_bcl⟩
                  have h2_half : (1 / 2 : ℝ) ≤ c K_U v := hc_cl K_U (hKU_abs hvU)
                  by_cases hvW : v ∈ W
                  · have h3_half : (1 / 2 : ℝ) ≤ c Q₃ v :=
                      hc_cl Q₃ (D.closedIn_mono (Finset.subset_insert b K_W) (hKW_abs hvW))
                    linarith
                  · have hvF : v ∈ F := by
                      by_contra hnot; exact hvW (Finset.mem_sdiff.mpr ⟨hvU, hnot⟩)
                    have hbv : D.adj b v := by
                      rcases (D.mem_outN).1 (Finset.mem_sdiff.mp hvF).1 with ⟨x, hx, hxv⟩
                      rw [Finset.mem_singleton] at hx; exact hx ▸ hxv
                    have hv_notK : v ∉ K := fun hvK => hbK ((D.mem_inN).2 ⟨v, hvK, hbv⟩)
                    have hv_inK : v ∈ D.inN K := by
                      rcases (D.mem_closedIn).1 hvK_cl with h | h
                      · exact (hv_notK h).elim
                      · exact (D.mem_inN).2 h
                    have h1 : c K v = 1 := by dsimp only [c]; simp [hv_inK]
                    have h3 := hnonneg Q₃ v
                    linarith
            have hfv := hf v
            nlinarith
          have hmax : (1 / 2 : ℝ) * ∑ v : V, f v ≤
              max (D.halfWeight f K) (max (D.halfWeight f K_U) (D.halfWeight f Q₃)) := by
            have h3 : (3 / 2 : ℝ) * ∑ v : V, f v ≤
                3 * max (D.halfWeight f K) (max (D.halfWeight f K_U) (D.halfWeight f Q₃)) := by
              have ha := le_max_left (D.halfWeight f K)
                (max (D.halfWeight f K_U) (D.halfWeight f Q₃))
              have hb := (le_max_left (D.halfWeight f K_U) (D.halfWeight f Q₃)).trans
                (le_max_right (D.halfWeight f K) _)
              have hc := (le_max_right (D.halfWeight f K_U) (D.halfWeight f Q₃)).trans
                (le_max_right (D.halfWeight f K) _)
              linarith
            linarith
          rcases le_total (D.halfWeight f K)
              (max (D.halfWeight f K_U) (D.halfWeight f Q₃)) with hle1 | hle1
          · rw [max_eq_right hle1] at hmax
            rcases le_total (D.halfWeight f K_U) (D.halfWeight f Q₃) with hle2 | hle2
            · rw [max_eq_right hle2] at hmax; exact ⟨Q₃, hQ₃_qk, hmax⟩
            · rw [max_eq_left hle2] at hmax; exact ⟨K_U, hKU_qk, hmax⟩
          · rw [max_eq_left hle1] at hmax; exact ⟨K, hK_qk, hmax⟩
        · let K_full : Finset V := insert b K_U
          have hK_kern : D.IsKernel K_full := by
            refine ⟨fun x hx y hy hadj => ?_, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
            · rcases Finset.mem_insert.mp hx with hxb | hxU
              · rw [hxb] at hadj
                rcases Finset.mem_insert.mp hy with hyb | hyU
                · rw [hyb] at hadj; exact D.loopless _ hadj
                · exact hbKU ((D.mem_inN).2 ⟨y, hyU, hadj⟩)
              · rcases Finset.mem_insert.mp hy with hyb | hyU
                · rw [hyb] at hadj
                  exact (Finset.mem_sdiff.mp (hKU_sub hxU)).2 ((D.mem_closedIn).2
                    (Or.inr ⟨b, Finset.mem_singleton_self b, hadj⟩))
                · exact hKU_ind x hxU y hyU hadj
            · by_cases hv_bcl : v ∈ D.closedIn {b}
              · exact D.closedIn_mono (Finset.singleton_subset_iff.mpr
                  (Finset.mem_insert_self b K_U)) hv_bcl
              · exact D.closedIn_mono (Finset.subset_insert b K_U)
                  (hKU_abs (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_bcl⟩))
          intro f hf
          refine ⟨K_full, D.isQuasiKernel_of_isKernel hK_kern, ?_⟩
          have hsum : ∑ v : V, f v = (∑ v ∈ K_full, f v) + ∑ v ∈ D.inN K_full, f v := by
            rw [← D.sum_closedIn_of_isIndep hK_kern.1, hK_kern.2]
          have hnn : 0 ≤ ∑ v ∈ D.inN K_full, f v := Finset.sum_nonneg fun v _ => hf v
          rw [Digraph.halfWeight, hsum]
          linarith
  have hcov : D.HasCovGe (1 / 2 : ℝ) := D.hasCovGe_of_hasHalfCovGe hhalf
  exact ⟨hhalf, hcov, fun hsf => D.sinkFree_q2_le_half_of_hasCovGe_half hsf hcov⟩

/--
info: 'DATG.Core.V75CrossPollination.oneVertex_kp_deletion_hasHalfCovGe_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oneVertex_kp_deletion_hasHalfCovGe_half

/-! ### Theorem 2.3: Width-2 Directed Treewidth (`dtw ≤ 2`) & Non-Bi-Escaping BT -/

section WidthTwoArbTreeAndBT

/-- Simple directed cycle of length `≥ 2` in `D`. -/
structure DirCycle {V : Type*} (D : Digraph V) where
  seq : List V
  two_le_length : 2 ≤ seq.length
  nodup : seq.Nodup
  adj_cyclic : ∀ (i : ℕ) (hi : i < seq.length),
    D.adj (seq[i]'hi) (seq[(i + 1) % seq.length]'(Nat.mod_lt _ (by omega)))

def DirCycle.verts {V : Type*} [DecidableEq V] {D : Digraph V} (C : DirCycle D) : Finset V :=
  C.seq.toFinset

/-- Directed reachability inside `S`. -/
def ReachesIn {V : Type*} (D : Digraph V) (S : Finset V) (u v : V) : Prop :=
  u ∈ S ∧ v ∈ S ∧ Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y) u v

/-- Positive-length directed walk inside `S`. -/
def PosReachesIn {V : Type*} (D : Digraph V) (S : Finset V) (u v : V) : Prop :=
  Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y) u v

/-- Acyclicity of `D[S]`. -/
def IsAcyclicOn {V : Type*} (D : Digraph V) (S : Finset V) : Prop :=
  ∀ u : V, ¬ PosReachesIn D S u u

/-- Feedback vertex set `F` (`D[V \ F]` is acyclic). -/
def Digraph.IsFVS {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (F : Finset V) : Prop :=
  IsAcyclicOn D (Finset.univ \ F)

/-- `Z`-normality of `S`: no directed walk in `V \ Z` leaves `S` and returns to `S`. -/
def Digraph.IsZNormal {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (S Z : Finset V) : Prop :=
  ∀ a ∈ S \ Z, ∀ b ∈ (Finset.univ \ Z) \ S, ∀ c ∈ S \ Z,
    ¬ (ReachesIn D (Finset.univ \ Z) a b ∧ ReachesIn D (Finset.univ \ Z) b c)

/-- Existence of `k` pairwise vertex-disjoint directed cycles in `D`. -/
def Digraph.HasDisjointCycles {V : Type*} [DecidableEq V] (D : Digraph V) (k : ℕ) : Prop :=
  ∃ Cs : Fin k → DirCycle D, ∀ i j : Fin k, i ≠ j → Disjoint (Cs i).verts (Cs j).verts

private lemma reachesIn_refl {V : Type*} {D : Digraph V} {S : Finset V} {u : V} (hu : u ∈ S) :
    ReachesIn D S u u :=
  ⟨hu, hu, Relation.ReflTransGen.refl⟩

private lemma reachesIn_single {V : Type*} {D : Digraph V} {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (huv : D.adj u v) : ReachesIn D S u v :=
  ⟨hu, hv, Relation.ReflTransGen.single ⟨hu, hv, huv⟩⟩

private lemma reachesIn_trans {V : Type*} {D : Digraph V} {S : Finset V} {u v w : V}
    (h1 : ReachesIn D S u v) (h2 : ReachesIn D S v w) : ReachesIn D S u w :=
  ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

private lemma reachesIn_mono {V : Type*} {D : Digraph V} {S T : Finset V} (hST : S ⊆ T)
    {u v : V} (h : ReachesIn D S u v) : ReachesIn D T u v :=
  ⟨hST h.1, hST h.2.1, h.2.2.lift id (fun _ _ hstep => ⟨hST hstep.1, hST hstep.2.1, hstep.2.2⟩)⟩

private lemma posReachesIn_mono {V : Type*} {D : Digraph V} {S T : Finset V} (hST : S ⊆ T)
    {u v : V} (h : PosReachesIn D S u v) : PosReachesIn D T u v :=
  h.lift id (fun _ _ hstep => ⟨hST hstep.1, hST hstep.2.1, hstep.2.2⟩)

private lemma isAcyclicOn_mono {V : Type*} {D : Digraph V} {S T : Finset V} (hST : S ⊆ T)
    (hT : IsAcyclicOn D T) : IsAcyclicOn D S :=
  fun u hu => hT u (posReachesIn_mono hST hu)

private lemma dirCycle_verts_stronglyConnected {V : Type*} [DecidableEq V]
    {D : Digraph V} (C : DirCycle D) :
    C.verts.Nonempty ∧ ∀ u ∈ C.verts, ∀ v ∈ C.verts, ReachesIn D C.verts u v := by
  have hlen := C.two_le_length
  refine ⟨⟨C.seq[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩, ?_⟩
  intro u hu v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
  have hwalk : ∀ d : ℕ, ReachesIn D C.verts (C.seq[i]'hi)
      (C.seq[(i + d) % C.seq.length]'(Nat.mod_lt _ (by omega))) := by
    intro d
    induction d with
    | zero =>
      have heq : (i + 0) % C.seq.length = i := by rw [Nat.add_zero, Nat.mod_eq_of_lt hi]
      have hC : C.seq[(i + 0) % C.seq.length]'(Nat.mod_lt _ (by omega)) = C.seq[i]'hi := by
        congr 1
      rw [hC]
      exact reachesIn_refl (List.mem_toFinset.mpr (List.getElem_mem _))
    | succ d ih =>
      have hstep := C.adj_cyclic ((i + d) % C.seq.length) (Nat.mod_lt _ (by omega))
      have hmod : ((i + d) % C.seq.length + 1) % C.seq.length =
          (i + (d + 1)) % C.seq.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hC : C.seq[((i + d) % C.seq.length + 1) % C.seq.length]'(Nat.mod_lt _ (by omega)) =
          C.seq[(i + (d + 1)) % C.seq.length]'(Nat.mod_lt _ (by omega)) := by congr 1
      rw [hC] at hstep
      exact reachesIn_trans ih (reachesIn_single (List.mem_toFinset.mpr (List.getElem_mem _))
        (List.mem_toFinset.mpr (List.getElem_mem _)) hstep)
  let d := (j + C.seq.length - i) % C.seq.length
  have hij : (i + d) % C.seq.length = j := by
    dsimp only [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : i + (j + C.seq.length - i) = j + C.seq.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hw := hwalk d
  have hC : C.seq[(i + d) % C.seq.length]'(Nat.mod_lt _ (by omega)) = C.seq[j]'hj := by congr 1
  rwa [hC] at hw

private lemma not_isAcyclicOn_of_dirCycle_sub {V : Type*} [DecidableEq V]
    {D : Digraph V} {S : Finset V} (C : DirCycle D) (hsub : C.verts ⊆ S) :
    ¬ IsAcyclicOn D S := by
  intro hacyc
  have hlen := C.two_le_length
  let v0 := C.seq[0]'(by omega)
  let v1 := C.seq[1 % C.seq.length]'(Nat.mod_lt _ (by omega))
  have hv0 : v0 ∈ C.verts := List.mem_toFinset.mpr (List.getElem_mem _)
  have hv1 : v1 ∈ C.verts := List.mem_toFinset.mpr (List.getElem_mem _)
  have h01 : D.adj v0 v1 := C.adj_cyclic 0 (by omega)
  have hback := (dirCycle_verts_stronglyConnected C).2 v1 hv1 v0 hv0
  have hpos : PosReachesIn D C.verts v0 v0 :=
    Relation.TransGen.head' ⟨hv0, hv1, h01⟩ hback.2.2
  exact hacyc v0 (posReachesIn_mono hsub hpos)

private lemma exists_dup_indices_of_not_nodup {α : Type*} {L : List α} (h : ¬ L.Nodup) :
    ∃ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j ∧ L[i]'hi = L[j]'hj := by
  induction L with
  | nil => exact (h List.nodup_nil).elim
  | cons a t ih =>
    rw [List.nodup_cons] at h
    by_cases ha : a ∈ t
    · obtain ⟨j, hj, hja⟩ := List.getElem_of_mem ha
      refine ⟨0, j + 1, by simp, by simp [hj], Nat.zero_lt_succ _, ?_⟩
      simpa using hja.symm
    · have hnt : ¬ t.Nodup := fun ht => h ⟨ha, ht⟩
      obtain ⟨i, j, hi, hj, hij, heq⟩ := ih hnt
      refine ⟨i + 1, j + 1, by simp [hi], by simp [hj], Nat.succ_lt_succ hij, ?_⟩
      simpa using heq

private lemma exists_simpleCycle_of_closed_walk {V : Type*} [DecidableEq V]
    {D : Digraph V} {S : Finset V} :
    ∀ (n : ℕ) (M : List V), M.length = n → 2 ≤ M.length → (∀ v ∈ M, v ∈ S) →
      (∀ (i : ℕ) (hi : i < M.length),
        D.adj (M[i]'hi) (M[(i + 1) % M.length]'(Nat.mod_lt _ (by omega)))) →
      ∃ C : DirCycle D, C.verts ⊆ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M rfl hM2 hMS hMadj
    by_cases hnd : M.Nodup
    · refine ⟨⟨M, hM2, hnd, hMadj⟩, fun v hv => hMS v (List.mem_toFinset.mp hv)⟩
    · obtain ⟨i, j, hi, hj, hij, heq⟩ := exists_dup_indices_of_not_nodup hnd
      have hji2 : 2 ≤ j - i := by
        by_contra hlt
        have hji1 : j = i + 1 := by omega
        have hmod : (i + 1) % M.length = j := by rw [← hji1]; exact Nat.mod_eq_of_lt hj
        have hadj := hMadj i hi
        have heq_step : M[(i + 1) % M.length]'(Nat.mod_lt _ (by omega)) = M[j]'hj := by
          congr 1
        rw [heq_step, ← heq] at hadj
        exact D.loopless _ hadj
      let M' : List V := (M.drop i).take (j - i)
      have hdrop_len : j - i ≤ (M.drop i).length := by simp; omega
      have hM'len : M'.length = j - i := by
        dsimp only [M']; rw [List.length_take, Nat.min_eq_left hdrop_len]
      have hM'lt : M'.length < M.length := by omega
      have hM'2 : 2 ≤ M'.length := by omega
      have hM'S : ∀ v ∈ M', v ∈ S := fun v hv =>
        hMS v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
      have hM'get : ∀ (k : ℕ) (hk : k < M'.length),
          (M'[k]'hk) = (M[i + k]'(by omega)) := by
        intro k hk
        dsimp only [M']
        rw [List.getElem_take, List.getElem_drop]
      have hM'adj : ∀ (k : ℕ) (hk : k < M'.length),
          D.adj (M'[k]'hk) (M'[(k + 1) % M'.length]'(Nat.mod_lt _ (by omega))) := by
        intro k hk
        have hlt_ji : k < j - i := by omega
        rw [hM'get k hk, hM'get ((k + 1) % M'.length) (Nat.mod_lt _ (by omega))]
        have hstep := hMadj (i + k) (by omega)
        have hmod1 : (i + k + 1) % M.length = i + k + 1 := Nat.mod_eq_of_lt (by omega)
        have hstep' : D.adj (M[i + k]'(by omega)) (M[i + k + 1]'(by omega)) := by
          have hC : M[(i + k + 1) % M.length]'(Nat.mod_lt _ (by omega)) =
              M[i + k + 1]'(by omega) := by congr 1
          rwa [← hC]
        by_cases hlast : k + 1 < j - i
        · have hmod' : (k + 1) % M'.length = k + 1 := Nat.mod_eq_of_lt (by omega)
          have hC : M[i + (k + 1) % M'.length]'(by omega) = M[i + k + 1]'(by omega) := by
            congr 1; omega
          rwa [hC]
        · have hk1 : k + 1 = j - i := by omega
          have hmod' : (k + 1) % M'.length = 0 := by rw [hk1, ← hM'len, Nat.mod_self]
          have hC : M[i + (k + 1) % M'.length]'(by omega) = M[i]'hi := by congr 1; omega
          have hC2 : M[i + k + 1]'(by omega) = M[j]'hj := by congr 1; omega
          rw [hC, heq, ← hC2]
          exact hstep'
      exact ih M'.length hM'lt M' rfl hM'2 hM'S hM'adj

private lemma exists_simpleCycle_of_posReachesIn {V : Type*} [DecidableEq V]
    {D : Digraph V} {S : Finset V} {u : V} (hpos : PosReachesIn D S u u) :
    ∃ C : DirCycle D, C.verts ⊆ S := by
  have hclosed_walk : ∀ a b : V, Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y) a b →
      ∃ L : List V, ∃ _ : 2 ≤ L.length, L[0]'(by omega) = a ∧ L[L.length - 1]'(by omega) = b ∧
        (∀ v ∈ L, v ∈ S) ∧
        ∀ (i : ℕ) (hi : i + 1 < L.length), D.adj (L[i]'(by omega)) (L[i + 1]'hi) := by
    intro a b htr
    induction htr with
    | single hstep =>
      refine ⟨[a, _], by simp, rfl, rfl, fun v hv => ?_, fun i hi => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> tauto
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hstep.2.2
    | @tail b c _ hbc ih =>
      obtain ⟨L, hlen, h0, hlast, hLS, hadj⟩ := ih
      refine ⟨L ++ [c], by simp; omega, ?_, ?_, fun v hv => ?_, fun i hi => ?_⟩
      · rw [List.getElem_append_left (by omega)]; exact h0
      · have hl : (L ++ [c]).length - 1 = L.length := by simp
        simp only [hl, List.getElem_append_right (le_refl L.length), Nat.sub_self,
          List.getElem_singleton]
      · rcases List.mem_append.mp hv with h1 | h2
        · exact hLS v h1
        · rw [List.mem_singleton.mp h2]; exact hbc.2.1
      · by_cases hiL : i + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hiL]
          exact hadj i hiL
        · have hi_eq : i = L.length - 1 := by simp at hi; omega
          have hi_lt : i < L.length := by omega
          rw [List.getElem_append_left hi_lt]
          have heq1 : L[i]'hi_lt = b := by
            have : L[i]'hi_lt = L[L.length - 1]'(by omega) := by congr 1
            rw [this, hlast]
          have heq2 : (L ++ [c])[i + 1]'hi = c := by
            have hge : L.length ≤ i + 1 := by omega
            simp only [List.getElem_append_right hge]
            have hidx : i + 1 - L.length = 0 := by omega
            simp [hidx]
          rw [heq1, heq2]
          exact hbc.2.2
  obtain ⟨L, hlen, h0, hlast, hLS, hadj⟩ := hclosed_walk u u hpos
  have hL3 : 3 ≤ L.length := by
    by_contra hlt
    have hl2 : L.length = 2 := by omega
    have hadj0 := hadj 0 (by omega)
    have h1 : (L[1]'(by omega)) = (L[L.length - 1]'(by omega)) := by congr 1; omega
    rw [h0, h1, hlast] at hadj0
    exact D.loopless u hadj0
  let M : List V := L.dropLast
  have hMlen : M.length = L.length - 1 := by simp [M]
  have hM2 : 2 ≤ M.length := by omega
  have hMS : ∀ v ∈ M, v ∈ S := fun v hv => hLS v (List.mem_of_mem_dropLast hv)
  have hMget : ∀ (i : ℕ) (hi : i < M.length), (M[i]'hi) = (L[i]'(by omega)) := by
    intro i hi; dsimp only [M]; exact List.getElem_dropLast hi
  have hMadj : ∀ (i : ℕ) (hi : i < M.length),
      D.adj (M[i]'hi) (M[(i + 1) % M.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    rw [hMget i hi, hMget ((i + 1) % M.length) (Nat.mod_lt _ (by omega))]
    have hstep := hadj i (by omega)
    by_cases hlt : i + 1 < M.length
    · have hmod : (i + 1) % M.length = i + 1 := Nat.mod_eq_of_lt hlt
      have hC : (L[(i + 1) % M.length]'(by omega)) = (L[i + 1]'(by omega)) := by congr 1
      rwa [hC]
    · have hi1 : i + 1 = M.length := by omega
      have hmod : (i + 1) % M.length = 0 := by rw [hi1, Nat.mod_self]
      have hC : (L[(i + 1) % M.length]'(by omega)) = (L[0]'(by omega)) := by congr 1
      have hC2 : (L[i + 1]'(by omega)) = (L[L.length - 1]'(by omega)) := by congr 1; omega
      rw [hC, h0]; rw [hC2, hlast] at hstep; exact hstep
  exact exists_simpleCycle_of_closed_walk M.length M rfl hM2 hMS hMadj

private lemma isZNormal_cycle_subset {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S Z : Finset V} (hZ : D.IsZNormal S Z)
    {C : DirCycle D} (hdisj : Disjoint C.verts Z) (hmeet : ¬ Disjoint C.verts S) :
    C.verts ⊆ S := by
  intro b hb
  by_contra hbS
  rw [Finset.not_disjoint_iff] at hmeet
  obtain ⟨a, haC, haS⟩ := hmeet
  have hCZ : C.verts ⊆ Finset.univ \ Z := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj hx⟩
  have hsc := (dirCycle_verts_stronglyConnected C).2
  have hab := reachesIn_mono hCZ (hsc a haC b hb)
  have hba := reachesIn_mono hCZ (hsc b hb a haC)
  have haSZ : a ∈ S \ Z := Finset.mem_sdiff.mpr ⟨haS, Finset.disjoint_left.mp hdisj haC⟩
  have hbVS : b ∈ (Finset.univ \ Z) \ S := Finset.mem_sdiff.mpr ⟨hCZ hb, hbS⟩
  exact hZ a haSZ b hbVS a haSZ ⟨hab, hba⟩

private lemma exists_sink_in_acyclic {V : Type*} {D : Digraph V} {T : Finset V}
    (hacyc : IsAcyclicOn D T) (hne : T.Nonempty) :
    ∃ u ∈ T, ∀ v ∈ T, ¬ D.adj u v := by
  by_contra hno
  push Not at hno
  choose nxt hnxt_mem hnxt_adj using hno
  let step : {x : V // x ∈ T} → {x : V // x ∈ T} := fun x => ⟨nxt x.1 x.2, hnxt_mem x.1 x.2⟩
  obtain ⟨u₀, hu₀⟩ := hne
  let f : ℕ → {x : V // x ∈ T} := fun n => Nat.rec ⟨u₀, hu₀⟩ (fun _ x => step x) n
  have hreach : ∀ d i : ℕ, PosReachesIn D T (f i).1 (f (i + d + 1)).1 := by
    intro d
    induction d with
    | zero =>
      intro i
      exact Relation.TransGen.single ⟨(f i).2, (f (i + 1)).2, hnxt_adj (f i).1 (f i).2⟩
    | succ d ih =>
      intro i
      exact Relation.TransGen.tail (ih i)
        ⟨(f (i + d + 1)).2, (f (i + d + 2)).2, hnxt_adj (f (i + d + 1)).1 (f (i + d + 1)).2⟩
  have hlt : Fintype.card {x : V // x ∈ T} < Fintype.card (Fin (T.card + 1)) := by
    simp [Fintype.card_coe]
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (T.card + 1) => f k.1)
    hlt
  rcases Nat.lt_trichotomy i.1 j.1 with hlt_ij | h_eq | hlt_ji
  · have hpos := hreach (j.1 - i.1 - 1) i.1
    have hidx : i.1 + (j.1 - i.1 - 1) + 1 = j.1 := by omega
    rw [hidx, ← congrArg Subtype.val heq] at hpos
    exact hacyc (f i.1).1 hpos
  · exact hij (Fin.ext h_eq)
  · have hpos := hreach (i.1 - j.1 - 1) j.1
    have hidx : j.1 + (i.1 - j.1 - 1) + 1 = i.1 := by omega
    rw [hidx, congrArg Subtype.val heq] at hpos
    exact hacyc (f j.1).1 hpos

private lemma minOutDeg_le_fvs {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {d : ℕ} (hd : ∀ v : V, d ≤ (D.outN {v}).card)
    {F : Finset V} (hF : D.IsFVS F) : d ≤ F.card := by
  let T : Finset V := Finset.univ \ F
  by_cases hT : T.Nonempty
  · obtain ⟨u, huT, huSink⟩ := exists_sink_in_acyclic hF hT
    have hsub : D.outN {u} ⊆ F := fun v hv => by
      rcases (D.mem_outN).1 hv with ⟨x, hx, hxv⟩
      rw [Finset.mem_singleton] at hx; subst hx
      by_contra hvF
      exact huSink v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvF⟩) hxv
    exact (hd u).trans (Finset.card_le_card hsub)
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    have hFuniv : F = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v => by
      by_contra hv
      have : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      rw [hT] at this; exact Finset.notMem_empty v this
    obtain ⟨v₀⟩ := ‹Nonempty V›
    calc d ≤ (D.outN {v₀}).card := hd v₀
      _ ≤ Fintype.card V := Finset.card_le_univ _
      _ = F.card := by rw [hFuniv, Finset.card_univ]

/-- Arborescence tree decomposition for directed treewidth `dtw(D)`. -/
inductive ArbTree (V : Type*) : Type _
  | node (bag : Finset V) (children : List (Finset V × ArbTree V)) : ArbTree V

def ArbTree.bag {V : Type*} : ArbTree V → Finset V
  | .node b _ => b

def ArbTree.children {V : Type*} : ArbTree V → List (Finset V × ArbTree V)
  | .node _ cs => cs

mutual
def ArbTree.verts {V : Type*} [DecidableEq V] : ArbTree V → Finset V
  | .node b cs => b ∪ ArbTree.vertsList cs

def ArbTree.vertsList {V : Type*} [DecidableEq V] : List (Finset V × ArbTree V) → Finset V
  | [] => ∅
  | (_, d) :: ps => d.verts ∪ ArbTree.vertsList ps
end

def ArbTree.outGuards {V : Type*} [DecidableEq V] : ArbTree V → Finset V
  | .node _ cs => cs.foldr (fun p acc => p.1 ∪ acc) ∅

def ArbTree.gamma {V : Type*} [DecidableEq V] (T : ArbTree V) (gIn : Finset V) : Finset V :=
  T.bag ∪ T.outGuards ∪ gIn

mutual
def ArbTree.maxGamma {V : Type*} [DecidableEq V] : ArbTree V → Finset V → ℕ
  | .node b cs, gIn =>
    max (b ∪ cs.foldr (fun p acc => p.1 ∪ acc) ∅ ∪ gIn).card (ArbTree.maxGammaList cs)

def ArbTree.maxGammaList {V : Type*} [DecidableEq V] : List (Finset V × ArbTree V) → ℕ
  | [] => 0
  | (gd, d) :: ps => max (d.maxGamma gd) (ArbTree.maxGammaList ps)
end

mutual
def ArbTree.IsPartition {V : Type*} [DecidableEq V] : ArbTree V → Prop
  | .node b cs =>
    (∀ p ∈ cs, Disjoint b p.2.verts) ∧ ArbTree.IsPartitionList cs ∧
    cs.Pairwise (fun p q => Disjoint p.2.verts q.2.verts)

def ArbTree.IsPartitionList {V : Type*} [DecidableEq V] : List (Finset V × ArbTree V) → Prop
  | [] => True
  | (_, d) :: ps => d.IsPartition ∧ ArbTree.IsPartitionList ps
end

mutual
def ArbTree.IsNormal {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) : ArbTree V → Prop
  | .node _ cs =>
    (∀ p ∈ cs, Disjoint p.1 p.2.verts ∧ D.IsZNormal p.2.verts p.1) ∧
    ArbTree.IsNormalList D cs

def ArbTree.IsNormalList {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    List (Finset V × ArbTree V) → Prop
  | [] => True
  | (_, d) :: ps => d.IsNormal D ∧ ArbTree.IsNormalList D ps
end

def ArbTree.IsDirTreeDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (T : ArbTree V) (D : Digraph V) (w : ℕ) : Prop :=
  T.verts = Finset.univ ∧ T.IsPartition ∧ T.IsNormal D ∧ T.maxGamma ∅ ≤ w + 1

def Digraph.dtwLe {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (w : ℕ) : Prop :=
  ∃ T : ArbTree V, T.IsDirTreeDecomp D w

mutual
def ArbTree.IsStrictDesc {V : Type*} : ArbTree V → Finset V → ArbTree V → Prop
  | .node _ cs, gd, d => ArbTree.IsStrictDescList cs gd d

def ArbTree.IsStrictDescList {V : Type*} :
    List (Finset V × ArbTree V) → Finset V → ArbTree V → Prop
  | [], _, _ => False
  | (gp, dp) :: ps, gd, d =>
    (gp = gd ∧ dp = d) ∨ dp.IsStrictDesc gd d ∨ ArbTree.IsStrictDescList ps gd d
end

mutual
def ArbTree.induce {V : Type*} [DecidableEq V] (U : Finset V) :
    ArbTree V → ArbTree {x : V // x ∈ U}
  | .node b cs => .node (b.subtype (· ∈ U)) (ArbTree.induceList U cs)

def ArbTree.induceList {V : Type*} [DecidableEq V] (U : Finset V) :
    List (Finset V × ArbTree V) → List (Finset {x : V // x ∈ U} × ArbTree {x : V // x ∈ U})
  | [] => []
  | (gd, d) :: ps => (gd.subtype (· ∈ U), d.induce U) :: ArbTree.induceList U ps
end

/-- Non-bi-escaping at `(D, T)`: at most one vertex of `gd` escapes into `d.verts \ gd`. -/
def IsNonBiEscapingAt {V : Type*} [DecidableEq V] (D : Digraph V) (T : ArbTree V) : Prop :=
  ∀ (gd : Finset V) (d : ArbTree V), T.IsStrictDesc gd d →
    ∃ v : V, ∀ u ∈ gd, u ≠ v → ∀ C : DirCycle D, u ∈ C.verts → Disjoint C.verts (d.verts \ gd)

/-- Hereditary non-bi-escaping across all induced subtrees `T.induce U` of `D.induce U`. -/
def IsHereditarilyNonBiEscaping {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (T : ArbTree V) : Prop :=
  ∀ U : Finset V, IsNonBiEscapingAt (D.induce U) (T.induce U)

private lemma arbTree_rec {V : Type*} {P : ArbTree V → Prop}
    (h : ∀ b cs, (∀ p ∈ cs, P p.2) → P (.node b cs)) : ∀ T : ArbTree V, P T
  | .node b cs => h b cs fun p _hp => arbTree_rec h p.2
termination_by T => sizeOf T
decreasing_by
  have h1 : sizeOf p < sizeOf cs := List.sizeOf_lt_of_mem _hp
  have h2 : sizeOf p.2 < sizeOf p := by cases p; simp
  simp only [ArbTree.node.sizeOf_spec]
  omega

private lemma mem_vertsList {V : Type*} [DecidableEq V] {x : V} :
    ∀ cs : List (Finset V × ArbTree V),
      x ∈ ArbTree.vertsList cs ↔ ∃ p ∈ cs, x ∈ p.2.verts := by
  intro cs
  induction cs with
  | nil => simp [ArbTree.vertsList]
  | cons p ps ih =>
    rcases p with ⟨gd, d⟩
    simp only [ArbTree.vertsList, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (hx | hx)
      · exact Or.inl hx
      · exact Or.inr (ih.mp hx)
    · rintro (hx | hx)
      · exact Or.inl hx
      · exact Or.inr (ih.mpr hx)

private lemma mem_foldr_outGuards {V : Type*} [DecidableEq V] {x : V} :
    ∀ cs : List (Finset V × ArbTree V),
      x ∈ cs.foldr (fun p acc => p.1 ∪ acc) ∅ ↔ ∃ p ∈ cs, x ∈ p.1 := by
  intro cs
  induction cs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (hx | hx)
      · exact Or.inl hx
      · exact Or.inr (ih.mp hx)
    · rintro (hx | hx)
      · exact Or.inl hx
      · exact Or.inr (ih.mpr hx)

private lemma isPartitionList_iff {V : Type*} [DecidableEq V] :
    ∀ cs : List (Finset V × ArbTree V),
      ArbTree.IsPartitionList cs ↔ ∀ p ∈ cs, p.2.IsPartition := by
  intro cs
  induction cs with
  | nil => simp [ArbTree.IsPartitionList]
  | cons p ps ih =>
    rcases p with ⟨gd, d⟩
    simp only [ArbTree.IsPartitionList, List.mem_cons, forall_eq_or_imp, ih]

private lemma isNormalList_iff {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    ∀ cs : List (Finset V × ArbTree V),
      ArbTree.IsNormalList D cs ↔ ∀ p ∈ cs, p.2.IsNormal D := by
  intro cs
  induction cs with
  | nil => simp [ArbTree.IsNormalList]
  | cons p ps ih =>
    rcases p with ⟨gd, d⟩
    simp only [ArbTree.IsNormalList, List.mem_cons, forall_eq_or_imp, ih]

private lemma isNormal_child {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {T : ArbTree V} (h : T.IsNormal D) {p : Finset V × ArbTree V} (hp : p ∈ T.children) :
    Disjoint p.1 p.2.verts ∧ D.IsZNormal p.2.verts p.1 ∧ p.2.IsNormal D := by
  cases T with
  | node _ cs => exact ⟨(h.1 p hp).1, (h.1 p hp).2, (isNormalList_iff D cs).1 h.2 p hp⟩

private lemma isStrictDescList_iff {V : Type*} (gd : Finset V) (d : ArbTree V) :
    ∀ cs : List (Finset V × ArbTree V),
      ArbTree.IsStrictDescList cs gd d ↔
        ∃ p ∈ cs, (p.1 = gd ∧ p.2 = d) ∨ p.2.IsStrictDesc gd d := by
  intro cs
  induction cs with
  | nil => simp [ArbTree.IsStrictDescList]
  | cons p ps ih =>
    rcases p with ⟨gp, dp⟩
    simp only [ArbTree.IsStrictDescList, List.mem_cons, exists_eq_or_imp, ih, or_assoc]

private lemma isStrictDesc_iff {V : Type*} (T : ArbTree V) (gd : Finset V) (d : ArbTree V) :
    T.IsStrictDesc gd d ↔
      ∃ p ∈ T.children, (p.1 = gd ∧ p.2 = d) ∨ p.2.IsStrictDesc gd d := by
  cases T with
  | node _ cs => exact isStrictDescList_iff gd d cs

private lemma maxGammaList_mem_le {V : Type*} [DecidableEq V] {w : ℕ} :
    ∀ cs : List (Finset V × ArbTree V),
      ArbTree.maxGammaList cs ≤ w → ∀ p ∈ cs, p.2.maxGamma p.1 ≤ w := by
  intro cs
  induction cs with
  | nil => intro _ p hp; simp at hp
  | cons q qs ih =>
    rcases q with ⟨gq, dq⟩
    simp only [ArbTree.maxGammaList, max_le_iff, List.mem_cons, forall_eq_or_imp]
    rintro ⟨hq, hqs⟩
    exact ⟨hq, ih hqs⟩

private lemma maxGammaList_le_of_forall {V : Type*} [DecidableEq V] {w : ℕ} :
    ∀ cs : List (Finset V × ArbTree V),
      (∀ p ∈ cs, p.2.maxGamma p.1 ≤ w) → ArbTree.maxGammaList cs ≤ w := by
  intro cs
  induction cs with
  | nil => intro _; simp [ArbTree.maxGammaList]
  | cons q qs ih =>
    rcases q with ⟨gq, dq⟩
    simp only [ArbTree.maxGammaList, max_le_iff, List.mem_cons, forall_eq_or_imp]
    rintro ⟨hq, hqs⟩
    exact ⟨hq, ih hqs⟩

private lemma induceList_eq_map {V : Type*} [DecidableEq V] (U : Finset V) :
    ∀ cs : List (Finset V × ArbTree V),
      ArbTree.induceList U cs = cs.map fun p => (p.1.subtype (· ∈ U), p.2.induce U) := by
  intro cs
  induction cs with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨gd, d⟩
    simp [ArbTree.induceList, ih]

private lemma arbTree_verts_eq {V : Type*} [DecidableEq V] (T : ArbTree V) (x : V) :
    x ∈ T.verts ↔ x ∈ T.bag ∨ ∃ p ∈ T.children, x ∈ p.2.verts := by
  cases T with
  | node b cs =>
    simp only [ArbTree.verts, ArbTree.bag, ArbTree.children, Finset.mem_union, mem_vertsList]

private lemma arbTree_outGuards_eq {V : Type*} [DecidableEq V] (T : ArbTree V) (x : V) :
    x ∈ T.outGuards ↔ ∃ p ∈ T.children, x ∈ p.1 := by
  cases T with
  | node b cs =>
    simp only [ArbTree.outGuards, ArbTree.children, mem_foldr_outGuards]

private lemma arbTree_cycle_hits_bag_or_outGuards {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {T : ArbTree V} (hnorm : T.IsNormal D)
    (hch : ∀ p ∈ T.children, IsAcyclicOn D p.2.verts)
    {C : DirCycle D} (hCsub : C.verts ⊆ T.verts) :
    ¬ Disjoint C.verts (T.bag ∪ T.outGuards) := by
  intro hdisj
  have hdisj_b : Disjoint C.verts T.bag := hdisj.mono_right Finset.subset_union_left
  have hdisj_g : Disjoint C.verts T.outGuards := hdisj.mono_right Finset.subset_union_right
  obtain ⟨u, huC⟩ := (dirCycle_verts_stronglyConnected C).1
  have huV : u ∈ T.verts := hCsub huC
  rcases (arbTree_verts_eq T u).1 huV with hub | ⟨p, hp, hup⟩
  · exact Finset.disjoint_left.mp hdisj_b huC hub
  · have hnorm_p := isNormal_child hnorm hp
    have hCp_sub : C.verts ⊆ p.2.verts := by
      refine isZNormal_cycle_subset hnorm_p.2.1 ?_ (Finset.not_disjoint_iff.mpr ⟨u, huC, hup⟩)
      refine Finset.disjoint_left.mpr fun x hxC hxp => Finset.disjoint_left.mp hdisj_g hxC ?_
      exact (arbTree_outGuards_eq T x).2 ⟨p, hp, hxp⟩
    exact not_isAcyclicOn_of_dirCycle_sub C hCp_sub (hch p hp)

private lemma arbTree_isStrictDesc_props {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} :
    ∀ (T : ArbTree V), T.IsNormal D → T.IsPartition → ∀ (w : ℕ) (gIn : Finset V),
      T.maxGamma gIn ≤ w + 1 →
      ∀ (gd : Finset V) (d : ArbTree V), T.IsStrictDesc gd d →
        Disjoint gd d.verts ∧ D.IsZNormal d.verts gd ∧ d.IsNormal D ∧ d.IsPartition ∧
        d.maxGamma gd ≤ w + 1 := by
  intro T
  induction T using arbTree_rec with
  | h b cs ih =>
    intro hnorm hpart w gIn hmax gd d hdesc
    simp only [ArbTree.maxGamma, max_le_iff] at hmax
    obtain ⟨p, hp, hp_case⟩ := (isStrictDesc_iff (.node b cs) gd d).1 hdesc
    have hnorm_p := hnorm.1 p hp
    have hnorm_dp := (isNormalList_iff D cs).1 hnorm.2 p hp
    have hpart_dp := (isPartitionList_iff cs).1 hpart.2.1 p hp
    have hmax_p : p.2.maxGamma p.1 ≤ w + 1 := maxGammaList_mem_le cs hmax.2 p hp
    rcases hp_case with ⟨rfl, rfl⟩ | hsub
    · exact ⟨hnorm_p.1, hnorm_p.2, hnorm_dp, hpart_dp, hmax_p⟩
    · exact ih p hp hnorm_dp hpart_dp w p.1 hmax_p gd d hsub

private lemma exists_deepest_cyclic_subtree {V : Type*} [DecidableEq V]
    {D : Digraph V} (T_root : ArbTree V) (hcyc : ¬ IsAcyclicOn D T_root.verts) :
    ∃ (gIn : Finset V) (T : ArbTree V),
      ((gIn = ∅ ∧ T = T_root) ∨ T_root.IsStrictDesc gIn T) ∧
      ¬ IsAcyclicOn D T.verts ∧
      ∀ p ∈ T.children, IsAcyclicOn D p.2.verts := by
  induction T_root using arbTree_rec with
  | h b cs ih =>
    by_cases hch : ∀ p ∈ cs, IsAcyclicOn D p.2.verts
    · exact ⟨∅, .node b cs, Or.inl ⟨rfl, rfl⟩, hcyc, hch⟩
    · push Not at hch
      obtain ⟨p, hp, hnp⟩ := hch
      obtain ⟨gIn, T, hdesc, hTcyc, hTch⟩ := ih p hp hnp
      rcases hdesc with ⟨_, rfl⟩ | hsub
      · exact ⟨p.1, p.2, Or.inr ((isStrictDesc_iff (.node b cs) p.1 p.2).2
          ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩), hTcyc, hTch⟩
      · exact ⟨gIn, T, Or.inr ((isStrictDesc_iff (.node b cs) gIn T).2
          ⟨p, hp, Or.inr hsub⟩), hTcyc, hTch⟩

private lemma arbTree_strictDesc_trans {V : Type*} {T₁ T₂ T₃ : ArbTree V}
    {g₂ g₃ : Finset V} (h12 : T₁.IsStrictDesc g₂ T₂) (h23 : T₂.IsStrictDesc g₃ T₃) :
    T₁.IsStrictDesc g₃ T₃ := by
  induction T₁ using arbTree_rec with
  | h b cs ih =>
    obtain ⟨p, hp, hcase⟩ := (isStrictDesc_iff (.node b cs) g₂ T₂).1 h12
    refine (isStrictDesc_iff (.node b cs) g₃ T₃).2 ⟨p, hp, Or.inr ?_⟩
    rcases hcase with ⟨rfl, rfl⟩ | hsub
    · exact h23
    · exact ih p hp hsub

private lemma arbTree_induce_verts {V : Type*} [DecidableEq V] (U : Finset V) :
    ∀ (T : ArbTree V) (x : {v : V // v ∈ U}),
      x ∈ (T.induce U).verts ↔ x.1 ∈ T.verts := by
  intro T
  induction T using arbTree_rec with
  | h b cs ih =>
    intro x
    rw [arbTree_verts_eq, arbTree_verts_eq]
    unfold ArbTree.induce
    simp only [ArbTree.bag, ArbTree.children, induceList_eq_map, Finset.mem_subtype, List.mem_map]
    constructor
    · rintro (hb | ⟨q, ⟨p, hp, rfl⟩, hxp⟩)
      · exact Or.inl hb
      · exact Or.inr ⟨p, hp, (ih p hp x).mp hxp⟩
    · rintro (hb | ⟨p, hp, hxp⟩)
      · exact Or.inl hb
      · exact Or.inr ⟨(p.1.subtype (· ∈ U), p.2.induce U), ⟨p, hp, rfl⟩, (ih p hp x).mpr hxp⟩

private lemma arbTree_induce_isPartition {V : Type*} [DecidableEq V] (U : Finset V) :
    ∀ (T : ArbTree V), T.IsPartition → (T.induce U).IsPartition := by
  intro T
  induction T using arbTree_rec with
  | h b cs ih =>
    intro hpart
    unfold ArbTree.induce
    rw [induceList_eq_map]
    refine ⟨fun q hq => ?_, (isPartitionList_iff _).2 fun q hq => ?_, ?_⟩
    · rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      refine Finset.disjoint_left.mpr fun x hxb hxp => ?_
      rw [Finset.mem_subtype] at hxb
      rw [arbTree_induce_verts] at hxp
      exact Finset.disjoint_left.mp (hpart.1 p hp) hxb hxp
    · rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact ih p hp ((isPartitionList_iff cs).1 hpart.2.1 p hp)
    · rw [List.pairwise_map]
      exact hpart.2.2.imp fun {p q} hdisj => Finset.disjoint_left.mpr fun x hxp hxq =>
        Finset.disjoint_left.mp hdisj ((arbTree_induce_verts U p.2 x).mp hxp)
          ((arbTree_induce_verts U q.2 x).mp hxq)

private lemma isZNormal_induce {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {U S Z : Finset V} (hZ : D.IsZNormal S Z) :
    (D.induce U).IsZNormal (S.subtype (· ∈ U)) (Z.subtype (· ∈ U)) := by
  intro a ha b hb c hc ⟨hab, hbc⟩
  have liftReach : ∀ {x y : {v : V // v ∈ U}},
      ReachesIn (D.induce U) (Finset.univ \ Z.subtype (· ∈ U)) x y →
      ReachesIn D (Finset.univ \ Z) x.1 y.1 := by
    intro x y hr
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxZ =>
      (Finset.mem_sdiff.mp hr.1).2 (Finset.mem_subtype.mpr hxZ)⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hyZ =>
      (Finset.mem_sdiff.mp hr.2.1).2 (Finset.mem_subtype.mpr hyZ)⟩, ?_⟩
    refine hr.2.2.lift (f := Subtype.val) fun u v huv => ?_
    exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun huZ =>
      (Finset.mem_sdiff.mp huv.1).2 (Finset.mem_subtype.mpr huZ)⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvZ =>
      (Finset.mem_sdiff.mp huv.2.1).2 (Finset.mem_subtype.mpr hvZ)⟩, huv.2.2⟩
  have ha' : a.1 ∈ S \ Z := Finset.mem_sdiff.mpr
    ⟨Finset.mem_subtype.mp (Finset.mem_sdiff.mp ha).1,
      fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_subtype.mpr h)⟩
  have hb' : b.1 ∈ (Finset.univ \ Z) \ S := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2 (Finset.mem_subtype.mpr h)⟩,
      fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_subtype.mpr h)⟩
  have hc' : c.1 ∈ S \ Z := Finset.mem_sdiff.mpr
    ⟨Finset.mem_subtype.mp (Finset.mem_sdiff.mp hc).1,
      fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_subtype.mpr h)⟩
  exact hZ a.1 ha' b.1 hb' c.1 hc' ⟨liftReach hab, liftReach hbc⟩

private lemma arbTree_induce_isNormal {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (U : Finset V) :
    ∀ (T : ArbTree V), T.IsNormal D → (T.induce U).IsNormal (D.induce U) := by
  intro T
  induction T using arbTree_rec with
  | h b cs ih =>
    intro hnorm
    unfold ArbTree.induce
    rw [induceList_eq_map]
    refine ⟨fun q hq => ?_, (isNormalList_iff (D.induce U) _).2 fun q hq => ?_⟩
    · rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      refine ⟨Finset.disjoint_left.mpr fun x hxg hxp => ?_, ?_⟩
      · rw [Finset.mem_subtype] at hxg
        rw [arbTree_induce_verts] at hxp
        exact Finset.disjoint_left.mp (hnorm.1 p hp).1 hxg hxp
      · have hiseq : (p.2.induce U).verts = p.2.verts.subtype (· ∈ U) := by
          ext x; rw [arbTree_induce_verts, Finset.mem_subtype]
        rw [hiseq]
        exact isZNormal_induce (hnorm.1 p hp).2
    · rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact ih p hp ((isNormalList_iff D cs).1 hnorm.2 p hp)

private lemma arbTree_induce_maxGamma {V : Type*} [DecidableEq V] (U : Finset V) :
    ∀ (T : ArbTree V) (gIn : Finset V),
      (T.induce U).maxGamma (gIn.subtype (· ∈ U)) ≤ T.maxGamma gIn := by
  intro T
  induction T using arbTree_rec with
  | h b cs ih =>
    intro gIn
    unfold ArbTree.induce ArbTree.maxGamma
    rw [induceList_eq_map, max_le_iff]
    constructor
    · refine le_trans ?_ (le_max_left _ _)
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_subtype] at hx
      rcases hx with (hx | hx) | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · rw [mem_foldr_outGuards] at hx
        obtain ⟨q, hq, hxq⟩ := hx
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        rw [Finset.mem_subtype] at hxq
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          ((mem_foldr_outGuards cs).2 ⟨p, hp, hxq⟩))
      · exact Finset.mem_union_right _ hx
    · refine le_trans ?_ (le_max_right _ _)
      refine maxGammaList_le_of_forall _ fun q hq => ?_
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact (ih p hp p.1).trans (maxGammaList_mem_le cs (le_refl _) p hp)

private lemma arbTree_induce_isDirTreeDecomp {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {w : ℕ} {T : ArbTree V} (U : Finset V)
    (hT : T.IsDirTreeDecomp D w) :
    (T.induce U).IsDirTreeDecomp (D.induce U) w := by
  refine ⟨Finset.eq_univ_iff_forall.mpr fun x => ?_,
    arbTree_induce_isPartition U T hT.2.1,
    arbTree_induce_isNormal U T hT.2.2.1, ?_⟩
  · rw [arbTree_induce_verts, hT.1]; exact Finset.mem_univ _
  · have hemp : (∅ : Finset V).subtype (· ∈ U) = ∅ := by ext x; simp
    have hle := arbTree_induce_maxGamma U T ∅
    rw [hemp] at hle
    exact hle.trans hT.2.2.2

private def dirCycle_map_emb {V W : Type*} {D : Digraph V} {D' : Digraph W}
    (f : V ↪ W) (hf : ∀ x y, D.adj x y → D'.adj (f x) (f y))
    (C : DirCycle D) : DirCycle D' where
  seq := C.seq.map f
  two_le_length := by simpa using C.two_le_length
  nodup := C.nodup.map f.injective
  adj_cyclic i hi := by
    have hi' : i < C.seq.length := by simpa using hi
    have hlen : (C.seq.map f).length = C.seq.length := List.length_map _
    have hpos : 0 < C.seq.length := by have := C.two_le_length; omega
    have harg : (i + 1) % (C.seq.map f).length < C.seq.length := by
      rw [hlen]; exact Nat.mod_lt _ hpos
    simp only [List.getElem_map]
    have hC := C.adj_cyclic i hi'
    have hget : C.seq[(i + 1) % (C.seq.map f).length]'harg =
        C.seq[(i + 1) % C.seq.length]'(Nat.mod_lt _ hpos) := by congr 1; rw [hlen]
    rw [hget]
    exact hf _ _ hC

private lemma dirCycle_induce_lift {V : Type*} [DecidableEq V]
    {D : Digraph V} {U : Finset V} (C : DirCycle (D.induce U)) :
    ∃ C' : DirCycle D, C'.verts = C.verts.map ⟨Subtype.val, Subtype.val_injective⟩ ∧
      C'.verts ⊆ U := by
  let f : {x : V // x ∈ U} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let C' := dirCycle_map_emb f (fun _ _ h => h) C
  refine ⟨C', ?_, ?_⟩
  · ext v
    simp only [DirCycle.verts, List.mem_toFinset, Finset.mem_map, Function.Embedding.coeFn_mk,
      C', dirCycle_map_emb, f]
    constructor
    · intro hv
      rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
  · intro v hv
    simp only [DirCycle.verts, List.mem_toFinset, C', dirCycle_map_emb, f] at hv
    rcases List.mem_map.mp hv with ⟨x, _, rfl⟩
    exact x.2

private lemma dirCycle_induce_restrict {V : Type*} [DecidableEq V]
    {D : Digraph V} {U : Finset V} (C : DirCycle D) (hCU : C.verts ⊆ U) :
    ∃ C' : DirCycle (D.induce U),
      C'.verts.map ⟨Subtype.val, Subtype.val_injective⟩ = C.verts := by
  have hmem : ∀ x ∈ C.seq, x ∈ U := fun x hx => hCU (List.mem_toFinset.mpr hx)
  let seq' : List {v : V // v ∈ U} := C.seq.pmap (fun x hx => ⟨x, hx⟩) hmem
  have hlen : seq'.length = C.seq.length := List.length_pmap
  have hmap_eq : seq'.map Subtype.val = C.seq := by
    dsimp only [seq']
    rw [List.map_pmap]
    simp
  let C' : DirCycle (D.induce U) :=
    { seq := seq'
      two_le_length := by rw [hlen]; exact C.two_le_length
      nodup := List.Nodup.of_map Subtype.val (by rw [hmap_eq]; exact C.nodup)
      adj_cyclic := fun i hi => by
        have hi' : i < C.seq.length := by rw [← hlen]; exact hi
        have hstep := C.adj_cyclic i hi'
        have hC1 : (seq'[i]'hi).1 = C.seq[i]'hi' := by simp [seq']
        have hC2 : (seq'[(i + 1) % seq'.length]'(Nat.mod_lt _ (by omega))).1 =
            C.seq[(i + 1) % C.seq.length]'(Nat.mod_lt _ (by omega)) := by
          simp [seq', hlen]
        change D.adj _ _
        rw [hC1, hC2]
        exact hstep }
  refine ⟨C', ?_⟩
  ext v
  simp only [Finset.mem_map, DirCycle.verts, List.mem_toFinset, Function.Embedding.coeFn_mk,
    C', seq', List.mem_pmap]
  constructor
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩; exact hy
  · intro hv
    exact ⟨⟨v, hCU (List.mem_toFinset.mpr hv)⟩, ⟨v, hv, rfl⟩, rfl⟩

private lemma isAcyclicOn_induce_iff {V : Type*}
    {D : Digraph V} {U : Finset V} {S : Finset {v : V // v ∈ U}} :
    IsAcyclicOn (D.induce U) S ↔
      IsAcyclicOn D (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  constructor
  · intro hacyc u hpos
    obtain ⟨C, hCsub⟩ := exists_simpleCycle_of_posReachesIn hpos
    have hCU : C.verts ⊆ U := fun x hx => by
      rcases Finset.mem_map.mp (hCsub hx) with ⟨y, _, rfl⟩; exact y.2
    obtain ⟨C', hC'eq⟩ := dirCycle_induce_restrict C hCU
    have hC'sub : C'.verts ⊆ S := fun y hy => by
      have hy' : y.1 ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩ :=
        hCsub (hC'eq ▸ Finset.mem_map_of_mem _ hy)
      rcases Finset.mem_map.mp hy' with ⟨z, hz, hzx⟩
      exact Subtype.ext hzx ▸ hz
    exact not_isAcyclicOn_of_dirCycle_sub C' hC'sub hacyc
  · intro hacyc u hpos
    obtain ⟨C', hC'sub⟩ := exists_simpleCycle_of_posReachesIn hpos
    obtain ⟨C, hCeq, _⟩ := dirCycle_induce_lift C'
    have hCsub : C.verts ⊆ S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      rw [hCeq]
      exact Finset.map_subset_map.mpr hC'sub
    exact not_isAcyclicOn_of_dirCycle_sub C hCsub hacyc

private lemma arbTree_induce_isStrictDesc {V : Type*} [DecidableEq V] (U : Finset V)
    {T d : ArbTree V} {gd : Finset V} (hdesc : T.IsStrictDesc gd d) :
    (T.induce U).IsStrictDesc (gd.subtype (· ∈ U)) (d.induce U) := by
  induction T using arbTree_rec with
  | h b cs ih =>
    obtain ⟨p, hp, hcase⟩ := (isStrictDesc_iff (.node b cs) gd d).1 hdesc
    refine (isStrictDesc_iff _ _ _).2 ⟨(p.1.subtype (· ∈ U), p.2.induce U), ?_, ?_⟩
    · dsimp only [ArbTree.induce, ArbTree.children]
      rw [induceList_eq_map]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    · rcases hcase with ⟨rfl, rfl⟩ | hsub
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (ih p hp hsub)

private lemma widthTwo_nonBiEscaping_fvs_on {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (T_root : ArbTree V)
    (hT : T_root.IsDirTreeDecomp D 2) (hH : IsHereditarilyNonBiEscaping D T_root) :
    ∀ (n : ℕ) (U : Finset V) (k : ℕ),
      U.card = n → ¬ (D.induce U).HasDisjointCycles k →
      ∃ F : Finset {x : V // x ∈ U}, (D.induce U).IsFVS F ∧ F.card ≤ 2 * (k - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U k hcard hno
    cases k with
    | zero =>
      exfalso
      apply hno
      refine ⟨Fin.elim0, fun i => i.elim0⟩
    | succ k' =>
      let DU := D.induce U
      let TU := T_root.induce U
      have hTU : TU.IsDirTreeDecomp DU 2 := arbTree_induce_isDirTreeDecomp U hT
      have hnb : IsNonBiEscapingAt DU TU := hH U
      by_cases hacyc : IsAcyclicOn DU TU.verts
      · refine ⟨∅, ?_, by simp⟩
        rw [Digraph.IsFVS, Finset.sdiff_empty, ← hTU.1]
        exact hacyc
      · obtain ⟨gIn, T, hdesc_or_root, hTcyc, hTch⟩ :=
          exists_deepest_cyclic_subtree TU hacyc
        have hTprops : Disjoint gIn T.verts ∧ DU.IsZNormal T.verts gIn ∧
            T.IsNormal DU ∧ T.IsPartition ∧ T.maxGamma gIn ≤ 3 := by
          rcases hdesc_or_root with ⟨rfl, rfl⟩ | hdesc
          · refine ⟨Finset.disjoint_empty_left _, fun a ha b hb _ _ _ => ?_,
                hTU.2.2.1, hTU.2.1, hTU.2.2.2⟩
            rw [Finset.sdiff_empty, hTU.1] at hb
            exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_univ _)
          · exact arbTree_isStrictDesc_props TU hTU.2.2.1 hTU.2.1 2 ∅ hTU.2.2.2 gIn T hdesc
        have hGamma_card : (T.gamma gIn).card ≤ 3 := by
          cases T with
          | node b cs =>
            have hmax3 := hTprops.2.2.2.2
            unfold ArbTree.maxGamma at hmax3
            exact le_trans (le_max_left _ _) hmax3
        have step_reduce : ∀ (F_loc : Finset {x : V // x ∈ U}) (r : ℕ) (hr : 1 ≤ r),
            F_loc.card ≤ 2 * r →
            (∀ C : DirCycle DU, ¬ Disjoint C.verts T.verts → ¬ Disjoint C.verts F_loc) →
            (∃ Cs : Fin r → DirCycle DU,
              (∀ i, (Cs i).verts ⊆ T.verts) ∧
              (∀ i j, i ≠ j → Disjoint (Cs i).verts (Cs j).verts)) →
            ∃ F : Finset {x : V // x ∈ U}, DU.IsFVS F ∧ F.card ≤ 2 * k' := by
          intro F_loc r hr hFcard hFhit ⟨Cs_loc, hCs_sub, hCs_disj⟩
          by_cases hk'_lt : k' < r
          · have hlt_le : k' + 1 ≤ r := hk'_lt
            exfalso
            apply hno
            refine ⟨fun i => Cs_loc (Fin.castLE hlt_le i), fun i j hij =>
              hCs_disj _ _ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))⟩
          · have hr_le : r ≤ k' := by omega
            let S_V : Finset V := (T.verts ∪ F_loc).map ⟨Subtype.val, Subtype.val_injective⟩
            let U' : Finset V := U \ S_V
            have hU'_sub : U' ⊆ U := Finset.sdiff_subset
            have hT_ne : T.verts.Nonempty := by
              by_contra hTe
              rw [Finset.not_nonempty_iff_eq_empty] at hTe
              have h0 := (dirCycle_verts_stronglyConnected (Cs_loc ⟨0, hr⟩)).1
              have : (Cs_loc ⟨0, hr⟩).verts = ∅ := Finset.subset_empty.mp
                (hTe ▸ hCs_sub ⟨0, hr⟩)
              rw [this] at h0; exact h0.ne_empty rfl
            have hU'_lt : U'.card < n := by
              rw [← hcard]
              obtain ⟨u, huT⟩ := hT_ne
              refine Finset.card_lt_card ⟨hU'_sub, fun hsub => ?_⟩
              have huU' : u.1 ∈ U' := hsub u.2
              exact (Finset.mem_sdiff.mp huU').2
                (Finset.mem_map.mpr ⟨u, Finset.mem_union_left _ huT, rfl⟩)
            let emb : {y : V // y ∈ U'} ↪ {x : V // x ∈ U} :=
              ⟨fun y => ⟨y.1, hU'_sub y.2⟩,
                fun a b h => Subtype.ext (congrArg (Subtype.val : {x : V // x ∈ U} → V) h)⟩
            have hU'_no : ¬ (D.induce U').HasDisjointCycles (k' + 1 - r) := by
              rintro ⟨Cs_U', hCsU'_disj⟩
              apply hno
              let g : Fin (k' + 1) → DirCycle DU := fun i =>
                if hi : i.1 < r then Cs_loc ⟨i.1, hi⟩
                else dirCycle_map_emb (D' := DU) emb (fun _ _ hadj => hadj)
                  (Cs_U' ⟨i.1 - r, by omega⟩)
              refine ⟨g, fun i j hij => ?_⟩
              have hmap_verts : ∀ (idx : ℕ) (hidx : idx < k' + 1 - r),
                  (dirCycle_map_emb (D' := DU) emb (fun _ _ hadj => hadj)
                    (Cs_U' ⟨idx, hidx⟩)).verts = (Cs_U' ⟨idx, hidx⟩).verts.map emb := by
                intro idx hidx
                ext z
                simp only [DirCycle.verts, List.mem_toFinset, Finset.mem_map, dirCycle_map_emb]
                constructor
                · intro hz; rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
                · rintro ⟨y, hy, rfl⟩; exact List.mem_map.mpr ⟨y, hy, rfl⟩
              have hmap_disj : ∀ (idx : ℕ) (hidx : idx < k' + 1 - r),
                  Disjoint ((Cs_U' ⟨idx, hidx⟩).verts.map emb) (T.verts ∪ F_loc) := by
                intro idx hidx
                refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
                rcases Finset.mem_map.mp hz1 with ⟨y, _, rfl⟩
                exact (Finset.mem_sdiff.mp y.2).2 (Finset.mem_map.mpr ⟨emb y, hz2, rfl⟩)
              by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
              · have hgi : g i = Cs_loc ⟨i.1, hi⟩ := dite_eq_left_of_eq_true (eq_true hi)
                have hgj : g j = Cs_loc ⟨j.1, hj⟩ := dite_eq_left_of_eq_true (eq_true hj)
                rw [hgi, hgj]
                exact hCs_disj _ _ (fun h => hij (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)))
              · have hgi : g i = Cs_loc ⟨i.1, hi⟩ := dite_eq_left_of_eq_true (eq_true hi)
                have hgj : g j = dirCycle_map_emb (D' := DU) emb (fun _ _ hadj => hadj)
                    (Cs_U' ⟨j.1 - r, by omega⟩) := dite_eq_right_of_eq_false (eq_false hj)
                rw [hgi, hgj, hmap_verts]
                exact (hmap_disj (j.1 - r) (by omega)).symm.mono_left
                  ((hCs_sub ⟨i.1, hi⟩).trans Finset.subset_union_left)
              · have hgi : g i = dirCycle_map_emb (D' := DU) emb (fun _ _ hadj => hadj)
                    (Cs_U' ⟨i.1 - r, by omega⟩) := dite_eq_right_of_eq_false (eq_false hi)
                have hgj : g j = Cs_loc ⟨j.1, hj⟩ := dite_eq_left_of_eq_true (eq_true hj)
                rw [hgi, hgj, hmap_verts]
                exact (hmap_disj (i.1 - r) (by omega)).mono_right
                  ((hCs_sub ⟨j.1, hj⟩).trans Finset.subset_union_left)
              · have hgi : g i = dirCycle_map_emb (D' := DU) emb (fun _ _ hadj => hadj)
                    (Cs_U' ⟨i.1 - r, by omega⟩) := dite_eq_right_of_eq_false (eq_false hi)
                have hgj : g j = dirCycle_map_emb (D' := DU) emb (fun _ _ hadj => hadj)
                    (Cs_U' ⟨j.1 - r, by omega⟩) := dite_eq_right_of_eq_false (eq_false hj)
                rw [hgi, hgj, hmap_verts, hmap_verts, Finset.disjoint_map]
                exact hCsU'_disj _ _ (fun h => hij (Fin.ext (by
                  have := congrArg Fin.val h; dsimp at this; omega)))
            obtain ⟨FU', hFU'_fvs, hFU'_card⟩ := ih U'.card hU'_lt U' (k' + 1 - r) rfl hU'_no
            let F : Finset {x : V // x ∈ U} := F_loc ∪ FU'.map emb
            refine ⟨F, fun u hpos => ?_, ?_⟩
            · obtain ⟨C, hCsub⟩ := exists_simpleCycle_of_posReachesIn hpos
              have hC_disjF : Disjoint C.verts F := Finset.disjoint_left.mpr fun x hxC hxF =>
                (Finset.mem_sdiff.mp (hCsub hxC)).2 hxF
              have hC_disjFloc : Disjoint C.verts F_loc :=
                hC_disjF.mono_right Finset.subset_union_left
              have hC_disjT : Disjoint C.verts T.verts := by
                by_contra hmeet
                exact hFhit C hmeet hC_disjFloc
              have hmemU' : ∀ x ∈ C.seq, x.1 ∈ U' := fun x hx => by
                have hxC : x ∈ C.verts := List.mem_toFinset.mpr hx
                refine Finset.mem_sdiff.mpr ⟨x.2, fun hxS => ?_⟩
                rcases Finset.mem_map.mp hxS with ⟨z, hz, hzx⟩
                have hzx' : z = x := Subtype.ext hzx
                rw [hzx'] at hz
                rcases Finset.mem_union.mp hz with hxT | hxFloc
                · exact Finset.disjoint_left.mp hC_disjT hxC hxT
                · exact Finset.disjoint_left.mp hC_disjFloc hxC hxFloc
              let seq' : List {y : V // y ∈ U'} := C.seq.pmap (fun x hx => ⟨x.1, hx⟩) hmemU'
              have hlen' : seq'.length = C.seq.length := List.length_pmap
              have hmap_eq' : seq'.map emb = C.seq :=
                List.ext_getElem (by simp [seq']) fun i hi1 hi2 => by
                  simp only [List.getElem_map, List.getElem_pmap, emb, seq']
                  rfl
              let C' : DirCycle (D.induce U') :=
                { seq := seq'
                  two_le_length := by rw [hlen']; exact C.two_le_length
                  nodup := List.Nodup.of_map emb (by rw [hmap_eq']; exact C.nodup)
                  adj_cyclic := fun i hi => by
                    have hi' : i < C.seq.length := by rw [← hlen']; exact hi
                    have hstep := C.adj_cyclic i hi'
                    have hC1 : (seq'[i]'hi).1 = (C.seq[i]'hi').1 := by simp [seq']
                    have hC2 : (seq'[(i + 1) % seq'.length]'(Nat.mod_lt _ (by omega))).1 =
                        (C.seq[(i + 1) % C.seq.length]'(Nat.mod_lt _ (by omega))).1 := by
                      simp [seq', hlen']
                    change D.adj _ _
                    rw [hC1, hC2]
                    exact hstep }
              have hC'sub : C'.verts ⊆ Finset.univ \ FU' := fun y hy => by
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hyFU' => ?_⟩
                have hy' : emb y ∈ C.verts := by
                  simp only [DirCycle.verts, List.mem_toFinset] at hy ⊢
                  rw [← hmap_eq']
                  exact List.mem_map.mpr ⟨y, hy, rfl⟩
                exact Finset.disjoint_left.mp hC_disjF hy'
                  (Finset.mem_union_right _ (Finset.mem_map_of_mem _ hyFU'))
              exact not_isAcyclicOn_of_dirCycle_sub C' hC'sub hFU'_fvs
            · calc F.card ≤ F_loc.card + (FU'.map emb).card := Finset.card_union_le _ _
                _ = F_loc.card + FU'.card := by rw [Finset.card_map]
                _ ≤ 2 * r + 2 * (k' + 1 - r - 1) := Nat.add_le_add hFcard hFU'_card
                _ = 2 * k' := by omega
        have hdisj_two_cycles : ∀ {a b : {x : V // x ∈ U}} (hab : a ≠ b)
            {Ca Cb : DirCycle DU},
            Ca.verts ⊆ T.verts \ (T.gamma gIn \ {a}) →
            Cb.verts ⊆ T.verts \ (T.gamma gIn \ {b}) →
            Disjoint Ca.verts Cb.verts := by
          intro a b hab Ca Cb hCa hCb
          refine Finset.disjoint_left.mpr fun v hvCa hvCb => ?_
          have hvT : v ∈ T.verts := (Finset.mem_sdiff.mp (hCa hvCa)).1
          have hv_not_bag : v ∉ T.bag := by
            intro hvb
            by_cases hva : v = a
            · exact (Finset.mem_sdiff.mp (hCb hvCb)).2 (Finset.mem_sdiff.mpr
                ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hvb),
                  fun h => hab (hva ▸ Finset.mem_singleton.mp h)⟩)
            · exact (Finset.mem_sdiff.mp (hCa hvCa)).2 (Finset.mem_sdiff.mpr
                ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hvb),
                  fun h => hva (Finset.mem_singleton.mp h)⟩)
          obtain ⟨p, hp, hvp⟩ := ((arbTree_verts_eq T v).1 hvT).resolve_left hv_not_bag
          have hp_desc : TU.IsStrictDesc p.1 p.2 := by
            rcases hdesc_or_root with ⟨_, rfl⟩ | hdesc
            · exact (isStrictDesc_iff TU p.1 p.2).2 ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩
            · exact arbTree_strictDesc_trans hdesc
                ((isStrictDesc_iff T p.1 p.2).2 ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)
          have hp_norm := isNormal_child hTprops.2.2.1 hp
          have hp_sub : p.1 ⊆ T.outGuards := fun x hx => (arbTree_outGuards_eq T x).2 ⟨p, hp, hx⟩
          have ha_in : a ∈ p.1 := by
            have hmeet_p : ¬ Disjoint Ca.verts p.2.verts :=
              Finset.not_disjoint_iff.mpr ⟨v, hvCa, hvp⟩
            have hnot_sub : ¬ Ca.verts ⊆ p.2.verts := fun hs =>
              not_isAcyclicOn_of_dirCycle_sub Ca hs (hTch p hp)
            have hnot_disj : ¬ Disjoint Ca.verts p.1 := fun hd =>
              hnot_sub (isZNormal_cycle_subset hp_norm.2.1 hd hmeet_p)
            rw [Finset.not_disjoint_iff] at hnot_disj
            obtain ⟨x, hxCa, hxp⟩ := hnot_disj
            have hxG : x ∈ T.gamma gIn :=
              Finset.mem_union_left _ (Finset.mem_union_right _ (hp_sub hxp))
            have hxa : x = a := by
              by_contra hne
              exact (Finset.mem_sdiff.mp (hCa hxCa)).2
                (Finset.mem_sdiff.mpr ⟨hxG, fun h => hne (Finset.mem_singleton.mp h)⟩)
            exact hxa ▸ hxp
          have hb_in : b ∈ p.1 := by
            have hmeet_p : ¬ Disjoint Cb.verts p.2.verts :=
              Finset.not_disjoint_iff.mpr ⟨v, hvCb, hvp⟩
            have hnot_sub : ¬ Cb.verts ⊆ p.2.verts := fun hs =>
              not_isAcyclicOn_of_dirCycle_sub Cb hs (hTch p hp)
            have hnot_disj : ¬ Disjoint Cb.verts p.1 := fun hd =>
              hnot_sub (isZNormal_cycle_subset hp_norm.2.1 hd hmeet_p)
            rw [Finset.not_disjoint_iff] at hnot_disj
            obtain ⟨x, hxCb, hxp⟩ := hnot_disj
            have hxG : x ∈ T.gamma gIn :=
              Finset.mem_union_left _ (Finset.mem_union_right _ (hp_sub hxp))
            have hxb : x = b := by
              by_contra hne
              exact (Finset.mem_sdiff.mp (hCb hxCb)).2
                (Finset.mem_sdiff.mpr ⟨hxG, fun h => hne (Finset.mem_singleton.mp h)⟩)
            exact hxb ▸ hxp
          have hCa_meet : ¬ Disjoint Ca.verts (p.2.verts \ p.1) :=
            Finset.not_disjoint_iff.mpr ⟨v, hvCa, Finset.mem_sdiff.mpr
              ⟨hvp, Finset.disjoint_right.mp hp_norm.1 hvp⟩⟩
          have hCb_meet : ¬ Disjoint Cb.verts (p.2.verts \ p.1) :=
            Finset.not_disjoint_iff.mpr ⟨v, hvCb, Finset.mem_sdiff.mpr
              ⟨hvp, Finset.disjoint_right.mp hp_norm.1 hvp⟩⟩
          have ha_Ca : a ∈ Ca.verts := by
            have hmeet_p : ¬ Disjoint Ca.verts p.2.verts :=
              Finset.not_disjoint_iff.mpr ⟨v, hvCa, hvp⟩
            have hnot_sub : ¬ Ca.verts ⊆ p.2.verts := fun hs =>
              not_isAcyclicOn_of_dirCycle_sub Ca hs (hTch p hp)
            have hnot_disj : ¬ Disjoint Ca.verts p.1 := fun hd =>
              hnot_sub (isZNormal_cycle_subset hp_norm.2.1 hd hmeet_p)
            obtain ⟨x, hxCa, hxp⟩ := Finset.not_disjoint_iff.mp hnot_disj
            have hxG : x ∈ T.gamma gIn :=
              Finset.mem_union_left _ (Finset.mem_union_right _ (hp_sub hxp))
            have hxa : x = a := by
              by_contra hne
              exact (Finset.mem_sdiff.mp (hCa hxCa)).2
                (Finset.mem_sdiff.mpr ⟨hxG, fun h => hne (Finset.mem_singleton.mp h)⟩)
            exact hxa ▸ hxCa
          have hb_Cb : b ∈ Cb.verts := by
            have hmeet_p : ¬ Disjoint Cb.verts p.2.verts :=
              Finset.not_disjoint_iff.mpr ⟨v, hvCb, hvp⟩
            have hnot_sub : ¬ Cb.verts ⊆ p.2.verts := fun hs =>
              not_isAcyclicOn_of_dirCycle_sub Cb hs (hTch p hp)
            have hnot_disj : ¬ Disjoint Cb.verts p.1 := fun hd =>
              hnot_sub (isZNormal_cycle_subset hp_norm.2.1 hd hmeet_p)
            obtain ⟨x, hxCb, hxp⟩ := Finset.not_disjoint_iff.mp hnot_disj
            have hxG : x ∈ T.gamma gIn :=
              Finset.mem_union_left _ (Finset.mem_union_right _ (hp_sub hxp))
            have hxb : x = b := by
              by_contra hne
              exact (Finset.mem_sdiff.mp (hCb hxCb)).2
                (Finset.mem_sdiff.mpr ⟨hxG, fun h => hne (Finset.mem_singleton.mp h)⟩)
            exact hxb ▸ hxCb
          obtain ⟨v_esc, hv_esc⟩ := hnb p.1 p.2 hp_desc
          by_cases ha_eq : a = v_esc
          · exact hCb_meet (hv_esc b hb_in (ha_eq ▸ hab.symm) Cb hb_Cb)
          · exact hCa_meet (hv_esc a ha_in ha_eq Ca ha_Ca)
        have hC0_exists : ∃ C₀ : DirCycle DU, C₀.verts ⊆ T.verts := by
          unfold IsAcyclicOn at hTcyc
          push Not at hTcyc
          obtain ⟨u, hu⟩ := hTcyc
          exact exists_simpleCycle_of_posReachesIn hu
        obtain ⟨C₀, hC₀⟩ := hC0_exists
        by_cases hg0 : gIn = ∅
        · have hG_eq : T.gamma gIn = T.bag ∪ T.outGuards := by simp [ArbTree.gamma, hg0]
          by_cases hhit2 : ∃ F_loc : Finset {x : V // x ∈ U},
              F_loc ⊆ T.gamma gIn ∧ F_loc.card ≤ 2 ∧ IsAcyclicOn DU (T.verts \ F_loc)
          · obtain ⟨F_loc, _, hFl_card, hFl_acyc⟩ := hhit2
            refine step_reduce F_loc 1 (le_refl 1) (by omega) (fun C hmeet hdisjF => ?_)
              ⟨fun _ => C₀, fun _ => hC₀, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
            have hCT : C.verts ⊆ T.verts := by
              refine isZNormal_cycle_subset hTprops.2.1 ?_ hmeet
              rw [hg0]; exact Finset.disjoint_empty_right _
            have hCT_sdiff : C.verts ⊆ T.verts \ F_loc :=
              Finset.subset_sdiff.mpr ⟨hCT, hdisjF⟩
            exact not_isAcyclicOn_of_dirCycle_sub C hCT_sdiff hFl_acyc
          · push Not at hhit2
            have hAcyc_G : IsAcyclicOn DU (T.verts \ T.gamma gIn) := fun u hu => by
              obtain ⟨C, hCsub⟩ := exists_simpleCycle_of_posReachesIn hu
              have hCT : C.verts ⊆ T.verts := hCsub.trans Finset.sdiff_subset
              have hdisj : Disjoint C.verts (T.bag ∪ T.outGuards) :=
                Finset.disjoint_left.mpr fun x hxC hxg =>
                  (Finset.mem_sdiff.mp (hCsub hxC)).2 (hG_eq ▸ hxg)
              exact arbTree_cycle_hits_bag_or_outGuards hTprops.2.2.1 hTch hCT hdisj
            have hG3 : (T.gamma gIn).card = 3 := by
              by_contra hne3
              have hle2 : (T.gamma gIn).card ≤ 2 := by omega
              exact hhit2 (T.gamma gIn) Subset.rfl hle2 hAcyc_G
            obtain ⟨a, b, c, hab, _, _, hGabc⟩ := Finset.card_eq_three.mp hG3
            have haG : a ∈ T.gamma gIn := by rw [hGabc]; simp
            have hbG : b ∈ T.gamma gIn := by rw [hGabc]; simp
            have hcard_ea : (T.gamma gIn \ {a}).card = 2 := by
              have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr haG)
              rw [Finset.card_singleton] at h1; omega
            have hcard_eb : (T.gamma gIn \ {b}).card = 2 := by
              have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hbG)
              rw [Finset.card_singleton] at h1; omega
            have hna : ¬ IsAcyclicOn DU (T.verts \ (T.gamma gIn \ {a})) :=
              hhit2 _ Finset.sdiff_subset (by omega)
            have hnb' : ¬ IsAcyclicOn DU (T.verts \ (T.gamma gIn \ {b})) :=
              hhit2 _ Finset.sdiff_subset (by omega)
            unfold IsAcyclicOn at hna hnb'; push Not at hna hnb'
            obtain ⟨ua, hua⟩ := hna; obtain ⟨Ca, hCa⟩ := exists_simpleCycle_of_posReachesIn hua
            obtain ⟨ub, hub⟩ := hnb'; obtain ⟨Cb, hCb⟩ := exists_simpleCycle_of_posReachesIn hub
            have hCaCb := hdisj_two_cycles hab hCa hCb
            refine step_reduce (T.gamma gIn) 2 (by omega) (by omega)
              (fun C hmeet hdisjG => ?_) ⟨fun i : Fin 2 => if i = 0 then Ca else Cb,
                fun i => by
                  fin_cases i
                  · exact hCa.trans Finset.sdiff_subset
                  · exact hCb.trans Finset.sdiff_subset,
                fun i j hij => by
                  fin_cases i <;> fin_cases j
                  · exact (hij rfl).elim
                  · exact hCaCb
                  · exact hCaCb.symm
                  · exact (hij rfl).elim⟩
            have hCT : C.verts ⊆ T.verts := by
              refine isZNormal_cycle_subset hTprops.2.1 ?_ hmeet
              rw [hg0]; exact Finset.disjoint_empty_right _
            exact not_isAcyclicOn_of_dirCycle_sub C (Finset.subset_sdiff.mpr ⟨hCT, hdisjG⟩)
              hAcyc_G
        · have hgIn_ne : gIn.Nonempty := Finset.nonempty_iff_ne_empty.mpr hg0
          have hgIn_desc : TU.IsStrictDesc gIn T := by
            rcases hdesc_or_root with ⟨rfl, _⟩ | hdesc
            · exact (hg0 rfl).elim
            · exact hdesc
          by_cases hg1 : gIn.card = 1
          · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hg1
            let B : Finset {x : V // x ∈ U} := (T.bag ∪ T.outGuards) \ gIn
            have hB_eq : B = T.gamma gIn \ gIn := by
              ext x
              simp only [B, ArbTree.gamma, Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
              · rintro ⟨h1 | h1, h2⟩
                · exact ⟨h1, h2⟩
                · exact (h2 h1).elim
            have hB_acyc : IsAcyclicOn DU (T.verts \ B) := fun x hx => by
              obtain ⟨C, hCsub⟩ := exists_simpleCycle_of_posReachesIn hx
              have hCT : C.verts ⊆ T.verts := hCsub.trans Finset.sdiff_subset
              have hdisj : Disjoint C.verts (T.bag ∪ T.outGuards) :=
                Finset.disjoint_left.mpr fun v hvC hvbg => by
                  have hv_not_g : v ∉ gIn := Finset.disjoint_right.mp hTprops.1 (hCT hvC)
                  exact (Finset.mem_sdiff.mp (hCsub hvC)).2 (Finset.mem_sdiff.mpr ⟨hvbg, hv_not_g⟩)
              exact arbTree_cycle_hits_bag_or_outGuards hTprops.2.2.1 hTch hCT hdisj
            have hB_card : B.card ≤ 2 := by
              have hsub : gIn ⊆ T.gamma gIn := Finset.subset_union_right
              have hcard_sum : (T.gamma gIn \ gIn).card + gIn.card = (T.gamma gIn).card :=
                Finset.card_sdiff_add_card_eq_card hsub
              rw [← hB_eq] at hcard_sum
              omega
            by_cases hB_le1 : B.card ≤ 1
            · refine step_reduce (T.gamma gIn) 1 (le_refl 1) (by
                have hcard_sum : (T.gamma gIn \ gIn).card + gIn.card = (T.gamma gIn).card :=
                  Finset.card_sdiff_add_card_eq_card Finset.subset_union_right
                rw [← hB_eq] at hcard_sum
                omega) (fun C hmeet hdisjG => ?_)
                ⟨fun _ => C₀, fun _ => hC₀, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
              have hdisj_g : Disjoint C.verts gIn :=
                hdisjG.mono_right Finset.subset_union_right
              have hCT : C.verts ⊆ T.verts := isZNormal_cycle_subset hTprops.2.1 hdisj_g hmeet
              have hdisj_B : Disjoint C.verts B := hdisjG.mono_right (hB_eq ▸ Finset.sdiff_subset)
              exact not_isAcyclicOn_of_dirCycle_sub C (Finset.subset_sdiff.mpr ⟨hCT, hdisj_B⟩)
                hB_acyc
            · have hB2 : B.card = 2 := by omega
              obtain ⟨a, b, hab, hBab⟩ := Finset.card_eq_two.mp hB2
              have haB : a ∈ B := hBab ▸ Finset.mem_insert_self a {b}
              have hbB : b ∈ B := hBab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
              have haG : a ∈ T.gamma gIn := (Finset.mem_sdiff.mp (hB_eq ▸ haB)).1
              have hbG : b ∈ T.gamma gIn := (Finset.mem_sdiff.mp (hB_eq ▸ hbB)).1
              have ha_not_g : a ∉ gIn := (Finset.mem_sdiff.mp (hB_eq ▸ haB)).2
              have hb_not_g : b ∉ gIn := (Finset.mem_sdiff.mp (hB_eq ▸ hbB)).2
              have hxG_iff : ∀ x, x ∈ T.gamma gIn ↔ x ∈ gIn ∨ x = a ∨ x = b := by
                intro x
                have hsub : gIn ⊆ T.gamma gIn := Finset.subset_union_right
                constructor
                · intro hx
                  by_cases hxg : x ∈ gIn
                  · exact Or.inl hxg
                  · have : x ∈ B := hB_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hxg⟩
                    rw [hBab, Finset.mem_insert, Finset.mem_singleton] at this
                    exact Or.inr this
                · rintro (hx | rfl | rfl)
                  · exact hsub hx
                  · exact haG
                  · exact hbG
              have hGa : T.gamma gIn \ {b} = insert a gIn := by
                ext x
                simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, hxG_iff]
                constructor
                · rintro ⟨(hx | rfl | rfl), hxb⟩
                  · exact Or.inr hx
                  · exact Or.inl rfl
                  · exact (hxb rfl).elim
                · rintro (rfl | hx)
                  · exact ⟨Or.inr (Or.inl rfl), hab⟩
                  · exact ⟨Or.inl hx, fun h => hb_not_g (h ▸ hx)⟩
              have hGb : T.gamma gIn \ {a} = insert b gIn := by
                ext x
                simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, hxG_iff]
                constructor
                · rintro ⟨(hx | rfl | rfl), hxa⟩
                  · exact Or.inr hx
                  · exact (hxa rfl).elim
                  · exact Or.inl rfl
                · rintro (rfl | hx)
                  · exact ⟨Or.inr (Or.inr rfl), hab.symm⟩
                  · exact ⟨Or.inl hx, fun h => ha_not_g (h ▸ hx)⟩
              by_cases ha_fvs : IsAcyclicOn DU (T.verts \ {a})
              · refine step_reduce {u, a} 1 (le_refl 1)
                  ((Finset.card_insert_le _ _).trans (by simp))
                  (fun C hmeet hdisjF => ?_)
                  ⟨fun _ => C₀, fun _ => hC₀, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
                have hdisj_g : Disjoint C.verts gIn := by
                  rw [hu_eq]
                  exact hdisjF.mono_right
                    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
                have hCT : C.verts ⊆ T.verts := isZNormal_cycle_subset hTprops.2.1 hdisj_g hmeet
                have hdisj_a : Disjoint C.verts {a} := hdisjF.mono_right
                  (Finset.singleton_subset_iff.mpr
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                exact not_isAcyclicOn_of_dirCycle_sub C (Finset.subset_sdiff.mpr ⟨hCT, hdisj_a⟩)
                  ha_fvs
              · by_cases hb_fvs : IsAcyclicOn DU (T.verts \ {b})
                · refine step_reduce {u, b} 1 (le_refl 1)
                    ((Finset.card_insert_le _ _).trans (by simp))
                    (fun C hmeet hdisjF => ?_)
                    ⟨fun _ => C₀, fun _ => hC₀, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
                  have hdisj_g : Disjoint C.verts gIn := by
                    rw [hu_eq]
                    exact hdisjF.mono_right
                      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
                  have hCT : C.verts ⊆ T.verts := isZNormal_cycle_subset hTprops.2.1 hdisj_g hmeet
                  have hdisj_b : Disjoint C.verts {b} := hdisjF.mono_right
                    (Finset.singleton_subset_iff.mpr
                      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                  exact not_isAcyclicOn_of_dirCycle_sub C (Finset.subset_sdiff.mpr ⟨hCT, hdisj_b⟩)
                    hb_fvs
                · unfold IsAcyclicOn at ha_fvs hb_fvs; push Not at ha_fvs hb_fvs
                  obtain ⟨xa, hxa⟩ := ha_fvs
                  obtain ⟨Cb, hCb_sub⟩ := exists_simpleCycle_of_posReachesIn hxa
                  obtain ⟨xb, hxb⟩ := hb_fvs
                  obtain ⟨Ca, hCa_sub⟩ := exists_simpleCycle_of_posReachesIn hxb
                  have hCa_sdiff : Ca.verts ⊆ T.verts \ (T.gamma gIn \ {a}) := fun v hv => by
                    have hvT := (Finset.mem_sdiff.mp (hCa_sub hv)).1
                    have hvb := (Finset.mem_sdiff.mp (hCa_sub hv)).2
                    refine Finset.mem_sdiff.mpr ⟨hvT, fun hvG => ?_⟩
                    rw [hGb, Finset.mem_insert] at hvG
                    rcases hvG with rfl | hvg
                    · exact hvb (Finset.mem_singleton_self _)
                    · exact Finset.disjoint_right.mp hTprops.1 hvT hvg
                  have hCb_sdiff : Cb.verts ⊆ T.verts \ (T.gamma gIn \ {b}) := fun v hv => by
                    have hvT := (Finset.mem_sdiff.mp (hCb_sub hv)).1
                    have hva := (Finset.mem_sdiff.mp (hCb_sub hv)).2
                    refine Finset.mem_sdiff.mpr ⟨hvT, fun hvG => ?_⟩
                    rw [hGa, Finset.mem_insert] at hvG
                    rcases hvG with rfl | hvg
                    · exact hva (Finset.mem_singleton_self _)
                    · exact Finset.disjoint_right.mp hTprops.1 hvT hvg
                  have hCaCb := hdisj_two_cycles hab hCa_sdiff hCb_sdiff
                  refine step_reduce (T.gamma gIn) 2 (by omega) (by omega)
                    (fun C hmeet hdisjG => ?_) ⟨fun i : Fin 2 => if i = 0 then Ca else Cb,
                      fun i => by
                        fin_cases i
                        · exact hCa_sub.trans Finset.sdiff_subset
                        · exact hCb_sub.trans Finset.sdiff_subset,
                      fun i j hij => by
                        fin_cases i <;> fin_cases j
                        · exact (hij rfl).elim
                        · exact hCaCb
                        · exact hCaCb.symm
                        · exact (hij rfl).elim⟩
                  have hdisj_g : Disjoint C.verts gIn := hdisjG.mono_right Finset.subset_union_right
                  have hCT : C.verts ⊆ T.verts := isZNormal_cycle_subset hTprops.2.1 hdisj_g hmeet
                  have hdisj_B : Disjoint C.verts B :=
                    hdisjG.mono_right (hB_eq ▸ Finset.sdiff_subset)
                  exact not_isAcyclicOn_of_dirCycle_sub C (Finset.subset_sdiff.mpr ⟨hCT, hdisj_B⟩)
                    hB_acyc
          · have hg2 : 2 ≤ gIn.card := by
              have : gIn.card ≠ 0 := fun h => hg0 (Finset.card_eq_zero.mp h)
              omega
            obtain ⟨v_esc, hv_esc⟩ := hnb gIn T hgIn_desc
            let v' : {x : V // x ∈ U} := if v_esc ∈ gIn then v_esc else Classical.choose hgIn_ne
            let B : Finset {x : V // x ∈ U} := (T.bag ∪ T.outGuards) \ gIn
            let F_loc : Finset {x : V // x ∈ U} := insert v' B
            have hB_eq : B = T.gamma gIn \ gIn := by
              ext x
              simp only [B, ArbTree.gamma, Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
              · rintro ⟨h1 | h1, h2⟩
                · exact ⟨h1, h2⟩
                · exact (h2 h1).elim
            have hFloc_card : F_loc.card ≤ 2 := by
              have hcard_sum : B.card + gIn.card = (T.gamma gIn).card := by
                rw [hB_eq]; exact Finset.card_sdiff_add_card_eq_card Finset.subset_union_right
              exact (Finset.card_insert_le _ _).trans (by omega)
            refine step_reduce F_loc 1 (le_refl 1) (by omega) (fun C hmeet hdisjF => ?_)
              ⟨fun _ => C₀, fun _ => hC₀, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
            have hdisj_v' : Disjoint C.verts {v'} :=
              hdisjF.mono_right (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
            have hdisj_B : Disjoint C.verts B :=
              hdisjF.mono_right (Finset.subset_insert _ _)
            have hdisj_g : Disjoint C.verts gIn := Finset.disjoint_left.mpr fun x hxC hxg => by
              by_cases hxv : x = v_esc
              · have hv'_eq : v' = x := by
                  dsimp only [v']
                  split_ifs with h
                  · exact hxv.symm
                  · exact (h (hxv ▸ hxg)).elim
                exact Finset.disjoint_left.mp hdisj_v' hxC
                  (hv'_eq ▸ Finset.mem_singleton_self _)
              · have hdisj_rem := hv_esc x hxg hxv C hxC
                rw [Finset.not_disjoint_iff] at hmeet
                obtain ⟨y, hyC, hyT⟩ := hmeet
                exact Finset.disjoint_left.mp hdisj_rem hyC
                  (Finset.mem_sdiff.mpr ⟨hyT, Finset.disjoint_right.mp hTprops.1 hyT⟩)
            have hCT : C.verts ⊆ T.verts := isZNormal_cycle_subset hTprops.2.1 hdisj_g hmeet
            have hdisj_bg : Disjoint C.verts (T.bag ∪ T.outGuards) :=
              Finset.disjoint_left.mpr fun x hxC hxbg =>
                Finset.disjoint_left.mp hdisj_B hxC
                  (Finset.mem_sdiff.mpr ⟨hxbg, Finset.disjoint_left.mp hdisj_g hxC⟩)
            exact arbTree_cycle_hits_bag_or_outGuards hTprops.2.2.1 hTch hCT hdisj_bg

private lemma widthTwo_nonBiEscaping_fvs_le_two_nu {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {T : ArbTree V} (k : ℕ)
    (hT : T.IsDirTreeDecomp D 2) (hH : IsHereditarilyNonBiEscaping D T)
    (hno : ¬ D.HasDisjointCycles k) :
    ∃ F : Finset V, D.IsFVS F ∧ F.card ≤ 2 * (k - 1) := by
  have hno_U : ¬ (D.induce Finset.univ).HasDisjointCycles k := by
    rintro ⟨Cs, hCs⟩
    apply hno
    let f : Fin k → DirCycle D := fun i =>
      dirCycle_map_emb ⟨Subtype.val, Subtype.val_injective⟩ (fun _ _ hadj => hadj) (Cs i)
    refine ⟨f, fun i j hij => ?_⟩
    have hv : ∀ i : Fin k, (f i).verts = (Cs i).verts.map ⟨Subtype.val, Subtype.val_injective⟩ :=
      fun i => (Classical.choose_spec (dirCycle_induce_lift (Cs i))).1 |> fun _ => by
        ext x
        simp only [DirCycle.verts, List.mem_toFinset, Finset.mem_map, Function.Embedding.coeFn_mk,
          f, dirCycle_map_emb]
        constructor
        · intro hx; rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact List.mem_map.mpr ⟨y, hy, rfl⟩
    rw [hv i, hv j, Finset.disjoint_map]
    exact hCs i j hij
  obtain ⟨FU, hFU_fvs, hFU_card⟩ :=
    widthTwo_nonBiEscaping_fvs_on D T hT hH (Finset.univ : Finset V).card Finset.univ k rfl hno_U
  let F : Finset V := FU.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨F, fun u hpos => ?_, by simpa [F] using hFU_card⟩
  obtain ⟨C, hCsub⟩ := exists_simpleCycle_of_posReachesIn hpos
  have hCU : C.verts ⊆ Finset.univ := fun _ _ => Finset.mem_univ _
  obtain ⟨C', hC'eq⟩ := dirCycle_induce_restrict C hCU
  have hC'sub : C'.verts ⊆ Finset.univ \ FU := fun y hy => by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hyFU => ?_⟩
    have hy' : y.1 ∈ C.verts := hC'eq ▸ Finset.mem_map_of_mem _ hy
    exact (Finset.mem_sdiff.mp (hCsub hy')).2 (Finset.mem_map_of_mem _ hyFU)
  exact not_isAcyclicOn_of_dirCycle_sub C' hC'sub hFU_fvs

/-- **Theorem 2.3 (`dtw2_caseII_and_nonBiEscaping_bt`):**
Complete Case II (`|gIn| = 1`) trichotomy and unconditional all-`k` Erdős–Pósa /
Bermond–Thomassen closure (`τ_fvs ≤ 2 ν_cyc`, hence `δ⁺ ≥ 2k - 1 → ν_cyc ≥ k`) for
hereditarily non-bi-escaping width-2 directed tree decompositions (`dtw(D) ≤ 2`). -/
theorem dtw2_caseII_and_nonBiEscaping_bt
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    (∀ (gIn : Finset V) (T : ArbTree V),
      D.IsZNormal T.verts gIn → Disjoint gIn T.verts → gIn.card = 1 →
      (T.gamma gIn).card ≤ 3 → ¬ IsAcyclicOn D T.verts →
      T.IsPartition → T.IsNormal D →
      (∀ p ∈ T.children, IsAcyclicOn D p.2.verts) →
      (∃ v ∈ T.gamma gIn \ gIn, IsAcyclicOn D (T.verts \ {v})) ∨
      (∃ C₁ C₂ : DirCycle D, C₁.verts ⊆ T.verts ∧ C₂.verts ⊆ T.verts ∧
        Disjoint C₁.verts C₂.verts) ∨
      ((T.gamma gIn \ gIn).card = 2 ∧
        (∀ v ∈ T.gamma gIn \ gIn, ¬ IsAcyclicOn D (T.verts \ {v})) ∧
        (∃ p ∈ T.children, ∃ a b : V, a ∈ p.1 ∧ b ∈ p.1 ∧ a ≠ b ∧
          (∃ C₁ : DirCycle D, a ∈ C₁.verts ∧ ¬ Disjoint C₁.verts p.2.verts) ∧
          (∃ C₂ : DirCycle D, b ∈ C₂.verts ∧ ¬ Disjoint C₂.verts p.2.verts)))) ∧
    (∀ (T : ArbTree V) (k : ℕ),
      T.IsDirTreeDecomp D 2 → IsHereditarilyNonBiEscaping D T →
      ¬ D.HasDisjointCycles k →
      ∃ F : Finset V, D.IsFVS F ∧ F.card ≤ 2 * (k - 1)) ∧
    (∀ [Nonempty V] (T : ArbTree V) (k : ℕ), 1 ≤ k →
      T.IsDirTreeDecomp D 2 → IsHereditarilyNonBiEscaping D T →
      (∀ v : V, 2 * k - 1 ≤ (D.outN {v}).card) →
      D.HasDisjointCycles k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro gIn T _ hdisj hg1 hG3 hTcyc _ hnorm hTch
    let B : Finset V := T.gamma gIn \ gIn
    have hB_eq : B = (T.bag ∪ T.outGuards) \ gIn := by
      ext x
      simp only [B, ArbTree.gamma, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact ⟨h1, h2⟩
        · exact (h2 h1).elim
      · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
    have hB_acyc : IsAcyclicOn D (T.verts \ B) := fun x hx => by
      obtain ⟨C, hCsub⟩ := exists_simpleCycle_of_posReachesIn hx
      have hCT : C.verts ⊆ T.verts := hCsub.trans Finset.sdiff_subset
      have hdisj_bg : Disjoint C.verts (T.bag ∪ T.outGuards) :=
        Finset.disjoint_left.mpr fun v hvC hvbg =>
          (Finset.mem_sdiff.mp (hCsub hvC)).2
            (hB_eq ▸ Finset.mem_sdiff.mpr ⟨hvbg, Finset.disjoint_right.mp hdisj (hCT hvC)⟩)
      exact arbTree_cycle_hits_bag_or_outGuards hnorm hTch hCT hdisj_bg
    have hB_ne : B.Nonempty := by
      by_contra hBe
      rw [Finset.not_nonempty_iff_eq_empty] at hBe
      rw [hBe, Finset.sdiff_empty] at hB_acyc
      exact hTcyc hB_acyc
    have hB_le2 : B.card ≤ 2 := by
      have hcard_sum : B.card + gIn.card = (T.gamma gIn).card :=
        Finset.card_sdiff_add_card_eq_card Finset.subset_union_right
      omega
    by_cases hB1 : B.card = 1
    · obtain ⟨v, hvB⟩ := Finset.card_eq_one.mp hB1
      refine Or.inl ⟨v, ?_, ?_⟩
      · change v ∈ B; rw [hvB]; exact Finset.mem_singleton_self v
      · rwa [← hvB]
    · have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hB_ne
      have hB2 : B.card = 2 := by omega
      obtain ⟨a, b, hab, hBab⟩ := Finset.card_eq_two.mp hB2
      by_cases ha : IsAcyclicOn D (T.verts \ {a})
      · refine Or.inl ⟨a, ?_, ha⟩
        change a ∈ B; rw [hBab]; exact Finset.mem_insert_self a {b}
      · by_cases hb : IsAcyclicOn D (T.verts \ {b})
        · refine Or.inl ⟨b, ?_, hb⟩
          change b ∈ B; rw [hBab]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        · have ha' := ha; have hb' := hb
          unfold IsAcyclicOn at ha' hb'; push Not at ha' hb'
          obtain ⟨xa, hxa⟩ := ha'; obtain ⟨Cb, hCb_sub⟩ := exists_simpleCycle_of_posReachesIn hxa
          obtain ⟨xb, hxb⟩ := hb'; obtain ⟨Ca, hCa_sub⟩ := exists_simpleCycle_of_posReachesIn hxb
          by_cases hdisjC : Disjoint Ca.verts Cb.verts
          · exact Or.inr (Or.inl ⟨Ca, Cb, hCa_sub.trans Finset.sdiff_subset,
              hCb_sub.trans Finset.sdiff_subset, hdisjC⟩)
          · rw [Finset.not_disjoint_iff] at hdisjC
            obtain ⟨v, hvCa, hvCb⟩ := hdisjC
            have hvT : v ∈ T.verts := (Finset.mem_sdiff.mp (hCa_sub hvCa)).1
            have hvb_ne : v ≠ b := fun h => (Finset.mem_sdiff.mp (hCa_sub hvCa)).2
              (h ▸ Finset.mem_singleton_self b)
            have hva_ne : v ≠ a := fun h => (Finset.mem_sdiff.mp (hCb_sub hvCb)).2
              (h ▸ Finset.mem_singleton_self a)
            have hv_not_B : v ∉ B := fun hvB => by
              rw [hBab, Finset.mem_insert, Finset.mem_singleton] at hvB
              rcases hvB with rfl | rfl <;> contradiction
            have hv_not_g : v ∉ gIn := Finset.disjoint_right.mp hdisj hvT
            have hv_not_bag : v ∉ T.bag := fun hvb =>
              hv_not_B (hB_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hvb, hv_not_g⟩)
            obtain ⟨p, hp, hvp⟩ := ((arbTree_verts_eq T v).1 hvT).resolve_left hv_not_bag
            have hp_norm := isNormal_child hnorm hp
            have hp_sub : p.1 ⊆ T.outGuards := fun x hx =>
              (arbTree_outGuards_eq T x).2 ⟨p, hp, hx⟩
            have hCa_hits : ∃ x ∈ Ca.verts, x ∈ p.1 := by
              have hnot_sub : ¬ Ca.verts ⊆ p.2.verts := fun hs =>
                not_isAcyclicOn_of_dirCycle_sub Ca hs (hTch p hp)
              have hnot_disj : ¬ Disjoint Ca.verts p.1 := fun hd =>
                hnot_sub (isZNormal_cycle_subset hp_norm.2.1 hd
                  (Finset.not_disjoint_iff.mpr ⟨v, hvCa, hvp⟩))
              exact Finset.not_disjoint_iff.mp hnot_disj
            have hCb_hits : ∃ x ∈ Cb.verts, x ∈ p.1 := by
              have hnot_sub : ¬ Cb.verts ⊆ p.2.verts := fun hs =>
                not_isAcyclicOn_of_dirCycle_sub Cb hs (hTch p hp)
              have hnot_disj : ¬ Disjoint Cb.verts p.1 := fun hd =>
                hnot_sub (isZNormal_cycle_subset hp_norm.2.1 hd
                  (Finset.not_disjoint_iff.mpr ⟨v, hvCb, hvp⟩))
              exact Finset.not_disjoint_iff.mp hnot_disj
            obtain ⟨x₁, hx₁C, hx₁p⟩ := hCa_hits
            obtain ⟨x₂, hx₂C, hx₂p⟩ := hCb_hits
            have hx₁_eq : x₁ = a := by
              have hx₁T := (Finset.mem_sdiff.mp (hCa_sub hx₁C)).1
              have hx₁_not_g : x₁ ∉ gIn := Finset.disjoint_right.mp hdisj hx₁T
              have hx₁B : x₁ ∈ B := hB_eq ▸ Finset.mem_sdiff.mpr
                ⟨Finset.mem_union_right _ (hp_sub hx₁p), hx₁_not_g⟩
              rw [hBab, Finset.mem_insert, Finset.mem_singleton] at hx₁B
              exact hx₁B.resolve_right fun h => (Finset.mem_sdiff.mp (hCa_sub hx₁C)).2
                (h ▸ Finset.mem_singleton_self b)
            have hx₂_eq : x₂ = b := by
              have hx₂T := (Finset.mem_sdiff.mp (hCb_sub hx₂C)).1
              have hx₂_not_g : x₂ ∉ gIn := Finset.disjoint_right.mp hdisj hx₂T
              have hx₂B : x₂ ∈ B := hB_eq ▸ Finset.mem_sdiff.mpr
                ⟨Finset.mem_union_right _ (hp_sub hx₂p), hx₂_not_g⟩
              rw [hBab, Finset.mem_insert, Finset.mem_singleton] at hx₂B
              exact hx₂B.resolve_left fun h => (Finset.mem_sdiff.mp (hCb_sub hx₂C)).2
                (h ▸ Finset.mem_singleton_self a)
            refine Or.inr (Or.inr ⟨hB2, fun w hw => ?_, p, hp, a, b,
              hx₁_eq ▸ hx₁p, hx₂_eq ▸ hx₂p, hab,
              ⟨Ca, hx₁_eq ▸ hx₁C, Finset.not_disjoint_iff.mpr ⟨v, hvCa, hvp⟩⟩,
              ⟨Cb, hx₂_eq ▸ hx₂C, Finset.not_disjoint_iff.mpr ⟨v, hvCb, hvp⟩⟩⟩)
            change w ∈ B at hw
            rw [hBab, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · intro hc; exact ha hc
            · intro hc; exact hb hc
  · intro T k hT hH hno
    exact widthTwo_nonBiEscaping_fvs_le_two_nu k hT hH hno
  · intro _ T k hk hT hH hd
    by_contra hno
    obtain ⟨F, hF_fvs, hF_card⟩ :=
      widthTwo_nonBiEscaping_fvs_le_two_nu k hT hH hno
    have hle := minOutDeg_le_fvs hd hF_fvs
    omega

/--
info: 'DATG.Core.V75CrossPollination.dtw2_caseII_and_nonBiEscaping_bt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dtw2_caseII_and_nonBiEscaping_bt

end WidthTwoArbTreeAndBT

end Track2GallaiAndOneVertexKP

/-!
## Section 4 — Track 3: Matroid-Base Swap-Pipage, Harary Signed-Cut Frustration, & `ES-QK`

Three unified Track 3 theorems:
1. `matroid_base_swap_pipage_deterministic`: deterministic `≤ |E|`-step `finrank`-monotone
   exchange pipage on any finite matroid base polytope `B(M)` via tight-set uncrossing.
2. `harary_signed_cut_frustration_iff_no_allDicut_orientation`: exact Harary negative-cycle
   characterization of signed cut frustration (`Σ(G; K)` negative cycle ↔ zero all-dicut
   orientations), plus odd-ring frustration and the universal cubic 2-cycle 2-factor
   all-`2^{|E|}`-orientations Eulerian dijoin corollary (zero 4CT).
3. `matching_seeded_pipage_odd_cycle_es_qk`: Pair-Base Pipage seeded on a matching `M`,
   Richardson's theorem, `exists_quasiKernelOn_absorbing_kp`, and `HasCovGe (1 / 2)` +
   `2 * q₂ ≤ |V|` from uncovered odd-cycle Kraft sum `< 1`.
-/
section Track3MatroidPipageHararyAndES

section MatroidBaseSwapPipage

/-- Finite matroid specified via its normalized nondecreasing submodular rank function `rk`. -/
structure FiniteMatroid (E : Type*) [Fintype E] [DecidableEq E] where
  rk : Finset E → ℕ
  rk_empty : rk ∅ = 0
  rk_le_card : ∀ S : Finset E, rk S ≤ S.card
  rk_mono : ∀ ⦃S T : Finset E⦄, S ⊆ T → rk S ≤ rk T
  rk_submod : ∀ S T : Finset E, rk (S ∩ T) + rk (S ∪ T) ≤ rk S + rk T

namespace FiniteMatroid

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Membership in the matroid base polytope `B(M)`. -/
def InBasePoly (M : FiniteMatroid E) (x : E → ℝ) : Prop :=
  (∀ e : E, 0 ≤ x e) ∧
  (∀ S : Finset E, ∑ e ∈ S, x e ≤ (M.rk S : ℝ)) ∧
  (∑ e : E, x e = (M.rk Finset.univ : ℝ))

/-- A subset `B` is a basis of `M` when it has rank-size `rk(E)` and every subset is
independent (`|S| ≤ rk(S)`). -/
def IsMatroidBase (M : FiniteMatroid E) (B : Finset E) : Prop :=
  B.card = M.rk Finset.univ ∧ ∀ S : Finset E, S ⊆ B → S.card ≤ M.rk S

/-- Tightness of a rank inequality `∑_{e ∈ S} x_e = rk(S)`. -/
def IsTight (M : FiniteMatroid E) (x : E → ℝ) (S : Finset E) : Prop :=
  ∑ e ∈ S, x e = (M.rk S : ℝ)

end FiniteMatroid

/-- Integral real vector `x : E → ℝ`. -/
def IsIntegralVec {E : Type*} (x : E → ℝ) : Prop :=
  ∀ e : E, ∃ k : ℤ, x e = (k : ℝ)

/-- Characteristic `0/1` indicator vector of a finite set `S : Finset E`. -/
def indVec {E : Type*} [DecidableEq E] (S : Finset E) : E → ℝ :=
  fun e => if e ∈ S then 1 else 0

/-- Single-pair basis exchange perturbation `x + δ (1_{e₁} - 1_{e₂})`. -/
def swapVec {E : Type*} [DecidableEq E] (x : E → ℝ) (e₁ e₂ : E) (δ : ℝ) : E → ℝ :=
  fun e => if e = e₁ then x e₁ + δ else if e = e₂ then x e₂ - δ else x e

/-- Pair-concavity (convexity along every single-pair exchange segment inside `B(M)`):
every point on a valid exchange segment `[ -tm, tp ]` is dominated by at least one endpoint. -/
def IsPairConcaveOn {E : Type*} [Fintype E] [DecidableEq E]
    (M : FiniteMatroid E) (W : (E → ℝ) → ℝ) : Prop :=
  ∀ (x : E → ℝ) (e₁ e₂ : E), e₁ ≠ e₂ → ∀ (tp tm : ℝ), 0 ≤ tp → 0 ≤ tm →
    M.InBasePoly (swapVec x e₁ e₂ tp) →
    M.InBasePoly (swapVec x e₁ e₂ (-tm)) →
    W x ≤ max (W (swapVec x e₁ e₂ tp)) (W (swapVec x e₁ e₂ (-tm)))

/-- Active linear constraint subspace spanned by indicator vectors of tight rank sets and zero
coordinates at `x`. -/
noncomputable def constraintSpan {E : Type*} [Fintype E] [DecidableEq E]
    (M : FiniteMatroid E) (x : E → ℝ) : Submodule ℝ (E → ℝ) :=
  Submodule.span ℝ
    ({v | ∃ S : Finset E, M.IsTight x S ∧ v = indVec S} ∪
     {v | ∃ e : E, x e = 0 ∧ v = indVec ({e} : Finset E)})

private lemma sum_swapVec {E : Type*} [DecidableEq E]
    (x : E → ℝ) {e₁ e₂ : E} (hne : e₁ ≠ e₂) (δ : ℝ) (S : Finset E) :
    ∑ e ∈ S, swapVec x e₁ e₂ δ e =
      (∑ e ∈ S, x e) + (if e₁ ∈ S then δ else 0) - (if e₂ ∈ S then δ else 0) := by
  have hpt : ∀ e : E,
      swapVec x e₁ e₂ δ e = x e + (if e = e₁ then δ else 0) - (if e = e₂ then δ else 0) := by
    intro e
    by_cases h1 : e = e₁
    · subst h1
      simp [swapVec, hne]
    · by_cases h2 : e = e₂
      · subst h2
        simp [swapVec, h1]
      · simp [swapVec, h1, h2]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have s1 : (∑ e ∈ S, if e = e₁ then δ else 0) = if e₁ ∈ S then δ else 0 := by
    simp [Finset.sum_ite_eq']
  have s2 : (∑ e ∈ S, if e = e₂ then δ else 0) = if e₂ ∈ S then δ else 0 := by
    simp [Finset.sum_ite_eq']
  rw [s1, s2]

private lemma tight_inter_union {E : Type*} [Fintype E] [DecidableEq E]
    {M : FiniteMatroid E} {x : E → ℝ} (hx : M.InBasePoly x)
    {S T : Finset E} (hS : M.IsTight x S) (hT : M.IsTight x T) :
    M.IsTight x (S ∩ T) ∧ M.IsTight x (S ∪ T) := by
  classical
  have hs : ∀ A : Finset E, ∑ e ∈ A, x e = ∑ e : E, if e ∈ A then x e else 0 := fun A => by
    simp [Finset.sum_ite_mem]
  have hsum : ∑ e ∈ S ∩ T, x e + ∑ e ∈ S ∪ T, x e = ∑ e ∈ S, x e + ∑ e ∈ T, x e := by
    rw [hs (S ∩ T), hs (S ∪ T), hs S, hs T, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h1 : e ∈ S <;> by_cases h2 : e ∈ T <;> simp [h1, h2]
  have hsub : (M.rk (S ∩ T) : ℝ) + (M.rk (S ∪ T) : ℝ) ≤ (M.rk S : ℝ) + (M.rk T : ℝ) := by
    exact_mod_cast M.rk_submod S T
  have hle1 : ∑ e ∈ S ∩ T, x e ≤ (M.rk (S ∩ T) : ℝ) := hx.2.1 (S ∩ T)
  have hle2 : ∑ e ∈ S ∪ T, x e ≤ (M.rk (S ∪ T) : ℝ) := hx.2.1 (S ∪ T)
  have hS' : ∑ e ∈ S, x e = (M.rk S : ℝ) := hS
  have hT' : ∑ e ∈ T, x e = (M.rk T : ℝ) := hT
  constructor <;> dsimp only [FiniteMatroid.IsTight] <;> linarith

private lemma exists_two_frac_in_min_tight {E : Type*} [Fintype E] [DecidableEq E]
    {M : FiniteMatroid E} {x : E → ℝ} (hx : M.InBasePoly x) (hnot : ¬ IsIntegralVec x) :
    ∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ 0 < x e₁ ∧ 0 < x e₂ ∧
      (∀ S : Finset E, M.IsTight x S → (e₁ ∈ S ↔ e₂ ∈ S)) := by
  classical
  have hf_ex : ∃ f : E, ¬ ∃ k : ℤ, x f = (k : ℝ) := by
    unfold IsIntegralVec at hnot
    push Not at hnot
    rcases hnot with ⟨f, hf⟩
    exact ⟨f, fun ⟨k, hk⟩ => hf k hk⟩
  obtain ⟨f₀, hf₀⟩ := hf_ex
  let cand : Finset (Finset E) :=
    Finset.univ.filter fun S => M.IsTight x S ∧ ∃ f ∈ S, ¬ ∃ k : ℤ, x f = (k : ℝ)
  have huniv : Finset.univ ∈ cand := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, f₀, Finset.mem_univ _, hf₀⟩
    simpa [FiniteMatroid.IsTight] using hx.2.2
  obtain ⟨Tstar, hTstar_mem, hTstar_min⟩ :=
    cand.exists_min_image Finset.card ⟨Finset.univ, huniv⟩
  have hTstar := Finset.mem_filter.mp hTstar_mem
  have hTtight : M.IsTight x Tstar := hTstar.2.1
  obtain ⟨e₁, he₁T, he₁_nint⟩ := hTstar.2.2
  have he₂_ex : ∃ e₂ ∈ Tstar, e₂ ≠ e₁ ∧ ¬ ∃ k : ℤ, x e₂ = (k : ℝ) := by
    by_contra hno
    push Not at hno
    have hall : ∀ e ∈ Tstar.erase e₁, ∃ k : ℤ, x e = (k : ℝ) := fun e he =>
      hno e (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he)
    choose k hk using fun e (he : e ∈ Tstar.erase e₁) => hall e he
    have hsum_er :
        ∑ e ∈ Tstar.erase e₁, x e =
          ∑ e : {e // e ∈ Tstar.erase e₁}, (k e.1 e.2 : ℝ) := by
      rw [← Finset.sum_coe_sort (Tstar.erase e₁)]
      exact Finset.sum_congr rfl fun e _ => hk e.1 e.2
    have hsplit := Finset.add_sum_erase Tstar x he₁T
    have hTtight' : ∑ e ∈ Tstar, x e = (M.rk Tstar : ℝ) := hTtight
    refine he₁_nint ⟨(M.rk Tstar : ℤ) - ∑ e : {e // e ∈ Tstar.erase e₁}, k e.1 e.2, ?_⟩
    push_cast
    linarith
  obtain ⟨e₂, he₂T, he₂_ne, he₂_nint⟩ := he₂_ex
  have hx1_pos : 0 < x e₁ :=
    lt_of_le_of_ne (hx.1 e₁) fun h => he₁_nint ⟨0, by simp [← h]⟩
  have hx2_pos : 0 < x e₂ :=
    lt_of_le_of_ne (hx.1 e₂) fun h => he₂_nint ⟨0, by simp [← h]⟩
  have hno_sep : ∀ S : Finset E, M.IsTight x S → (e₁ ∈ S ↔ e₂ ∈ S) := by
    intro S hS
    have hinter := (tight_inter_union hx hS hTtight).1
    constructor
    · intro h1S
      by_contra h2S
      have hmem : S ∩ Tstar ∈ cand :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hinter, e₁, Finset.mem_inter.mpr ⟨h1S, he₁T⟩, he₁_nint⟩
      have hlt : (S ∩ Tstar).card < Tstar.card :=
        Finset.card_lt_card
          ⟨Finset.inter_subset_right, Finset.not_subset.mpr
            ⟨e₂, he₂T, fun h => h2S (Finset.mem_inter.mp h).1⟩⟩
      have := hTstar_min (S ∩ Tstar) hmem
      omega
    · intro h2S
      by_contra h1S
      have hmem : S ∩ Tstar ∈ cand :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hinter, e₂, Finset.mem_inter.mpr ⟨h2S, he₂T⟩, he₂_nint⟩
      have hlt : (S ∩ Tstar).card < Tstar.card :=
        Finset.card_lt_card
          ⟨Finset.inter_subset_right, Finset.not_subset.mpr
            ⟨e₁, he₁T, fun h => h1S (Finset.mem_inter.mp h).1⟩⟩
      have := hTstar_min (S ∩ Tstar) hmem
      omega
  exact ⟨e₁, e₂, he₂_ne.symm, hx1_pos, hx2_pos, hno_sep⟩

private lemma swap_step_finrank_progress {E : Type*} [Fintype E] [DecidableEq E]
    (M : FiniteMatroid E) {x : E → ℝ} (hx : M.InBasePoly x)
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) (hx1 : 0 < x e₁) (hx2 : 0 < x e₂)
    (hsep : ∀ S : Finset E, M.IsTight x S → (e₁ ∈ S ↔ e₂ ∈ S)) :
    ∃ tp tm : ℝ, 0 < tp ∧ 0 < tm ∧
      M.InBasePoly (swapVec x e₁ e₂ tp) ∧
      M.InBasePoly (swapVec x e₁ e₂ (-tm)) ∧
      constraintSpan M x < constraintSpan M (swapVec x e₁ e₂ tp) ∧
      constraintSpan M x < constraintSpan M (swapVec x e₁ e₂ (-tm)) := by
  classical
  let 𝒮p : Finset (Finset E) := Finset.univ.filter fun S => e₁ ∈ S ∧ e₂ ∉ S
  have h𝒮p_ne : 𝒮p.Nonempty := ⟨{e₁}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_singleton_self _, fun h => hne (Finset.mem_singleton.mp h).symm⟩⟩
  obtain ⟨S₁, hS₁_mem, hS₁_min⟩ :=
    𝒮p.exists_min_image (fun S => (M.rk S : ℝ) - ∑ e ∈ S, x e) h𝒮p_ne
  have hS₁ := Finset.mem_filter.mp hS₁_mem
  have hS₁_nt : ¬ M.IsTight x S₁ := fun ht => hS₁.2.2 ((hsep S₁ ht).1 hS₁.2.1)
  have hslack1_pos : 0 < (M.rk S₁ : ℝ) - ∑ e ∈ S₁, x e :=
    lt_of_le_of_ne (sub_nonneg.mpr (hx.2.1 S₁))
      (fun h => hS₁_nt (by dsimp [FiniteMatroid.IsTight]; linarith))
  let tp : ℝ := min (x e₂) ((M.rk S₁ : ℝ) - ∑ e ∈ S₁, x e)
  have htp_pos : 0 < tp := lt_min hx2 hslack1_pos
  let 𝒮m : Finset (Finset E) := Finset.univ.filter fun S => e₂ ∈ S ∧ e₁ ∉ S
  have h𝒮m_ne : 𝒮m.Nonempty := ⟨{e₂}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_singleton_self _, fun h => hne (Finset.mem_singleton.mp h)⟩⟩
  obtain ⟨S₂, hS₂_mem, hS₂_min⟩ :=
    𝒮m.exists_min_image (fun S => (M.rk S : ℝ) - ∑ e ∈ S, x e) h𝒮m_ne
  have hS₂ := Finset.mem_filter.mp hS₂_mem
  have hS₂_nt : ¬ M.IsTight x S₂ := fun ht => hS₂.2.2 ((hsep S₂ ht).2 hS₂.2.1)
  have hslack2_pos : 0 < (M.rk S₂ : ℝ) - ∑ e ∈ S₂, x e :=
    lt_of_le_of_ne (sub_nonneg.mpr (hx.2.1 S₂))
      (fun h => hS₂_nt (by dsimp [FiniteMatroid.IsTight]; linarith))
  let tm : ℝ := min (x e₁) ((M.rk S₂ : ℝ) - ∑ e ∈ S₂, x e)
  have htm_pos : 0 < tm := lt_min hx1 hslack2_pos
  let xp := swapVec x e₁ e₂ tp
  let xm := swapVec x e₁ e₂ (-tm)
  have hxp_poly : M.InBasePoly xp := by
    refine ⟨fun e => ?_, fun S => ?_, ?_⟩
    · by_cases h1 : e = e₁
      · subst h1; simp [xp, swapVec]; linarith [hx.1 e]
      · by_cases h2 : e = e₂
        · subst h2
          dsimp only [xp, swapVec]
          rw [ite_eq_right h1, ite_eq_left rfl, sub_nonneg]
          exact min_le_left _ _
        · simp [xp, swapVec, h1, h2, hx.1 e]
    · rw [sum_swapVec x hne tp S]
      by_cases h1 : e₁ ∈ S <;> by_cases h2 : e₂ ∈ S
      · simp [h1, h2, hx.2.1 S]
      · have hmem : S ∈ 𝒮p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
        have hle : tp ≤ (M.rk S : ℝ) - ∑ e ∈ S, x e :=
          (min_le_right _ _).trans (hS₁_min S hmem)
        simp [h1, h2]; linarith
      · simp [h1, h2]; linarith [hx.2.1 S]
      · simp [h1, h2, hx.2.1 S]
    · have h := sum_swapVec x hne tp Finset.univ
      simp only [Finset.mem_univ, ↓reduceIte] at h
      calc ∑ e : E, xp e = ∑ e ∈ Finset.univ, xp e := rfl
        _ = (∑ e : E, x e) + tp - tp := by simpa using h
        _ = (M.rk Finset.univ : ℝ) := by linarith [hx.2.2]
  have hxm_poly : M.InBasePoly xm := by
    refine ⟨fun e => ?_, fun S => ?_, ?_⟩
    · by_cases h1 : e = e₁
      · subst h1; simp [xm, swapVec]
        have := min_le_left (x e) ((M.rk S₂ : ℝ) - ∑ u ∈ S₂, x u)
        linarith
      · by_cases h2 : e = e₂
        · subst h2; simp [xm, swapVec, h1]; linarith [hx.1 e]
        · simp [xm, swapVec, h1, h2, hx.1 e]
    · rw [sum_swapVec x hne (-tm) S]
      by_cases h1 : e₁ ∈ S <;> by_cases h2 : e₂ ∈ S
      · simp [h1, h2, hx.2.1 S]
      · simp [h1, h2]; linarith [hx.2.1 S]
      · have hmem : S ∈ 𝒮m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩
        have hle : tm ≤ (M.rk S : ℝ) - ∑ e ∈ S, x e :=
          (min_le_right _ _).trans (hS₂_min S hmem)
        simp [h1, h2]; linarith
      · simp [h1, h2, hx.2.1 S]
    · have h := sum_swapVec x hne (-tm) Finset.univ
      simp only [Finset.mem_univ, ↓reduceIte] at h
      calc ∑ e : E, xm e = ∑ e ∈ Finset.univ, xm e := rfl
        _ = (∑ e : E, x e) + (-tm) - (-tm) := by simpa using h
        _ = (M.rk Finset.univ : ℝ) := by linarith [hx.2.2]
  let φ : (E → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v e₁ - v e₂
      map_add' := fun u v => by simp [Pi.add_apply]; ring
      map_smul' := fun c v => by simp [Pi.smul_apply, smul_eq_mul]; ring }
  have hker : constraintSpan M x ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro v (⟨S, hS, rfl⟩ | ⟨e, he0, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have heq := hsep S hS
      by_cases h1 : e₁ ∈ S
      · have h2 : e₂ ∈ S := heq.1 h1
        simp [φ, indVec, h1, h2]
      · have h2 : e₂ ∉ S := fun h => h1 (heq.2 h)
        simp [φ, indVec, h1, h2]
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hne1 : e ≠ e₁ := fun h => by subst h; linarith
      have hne2 : e ≠ e₂ := fun h => by subst h; linarith
      simp [φ, indVec, hne1.symm, hne2.symm]
  have hle_xp : constraintSpan M x ≤ constraintSpan M xp := by
    refine Submodule.span_le.mpr ?_
    rintro v (⟨S, hS, rfl⟩ | ⟨e, he0, rfl⟩)
    · refine Submodule.subset_span (Or.inl ⟨S, ?_, rfl⟩)
      dsimp only [FiniteMatroid.IsTight] at hS ⊢
      rw [sum_swapVec x hne tp S]
      have heq := hsep S hS
      by_cases h1 : e₁ ∈ S
      · have h2 : e₂ ∈ S := heq.1 h1; simp [h1, h2, hS]
      · have h2 : e₂ ∉ S := fun h => h1 (heq.2 h); simp [h1, h2, hS]
    · refine Submodule.subset_span (Or.inr ⟨e, ?_, rfl⟩)
      have hne1 : e ≠ e₁ := fun h => by subst h; linarith
      have hne2 : e ≠ e₂ := fun h => by subst h; linarith
      dsimp [xp, swapVec]
      simp [hne1, hne2, he0]
  have hle_xm : constraintSpan M x ≤ constraintSpan M xm := by
    refine Submodule.span_le.mpr ?_
    rintro v (⟨S, hS, rfl⟩ | ⟨e, he0, rfl⟩)
    · refine Submodule.subset_span (Or.inl ⟨S, ?_, rfl⟩)
      dsimp only [FiniteMatroid.IsTight] at hS ⊢
      rw [sum_swapVec x hne (-tm) S]
      have heq := hsep S hS
      by_cases h1 : e₁ ∈ S
      · have h2 : e₂ ∈ S := heq.1 h1; simp [h1, h2, hS]
      · have h2 : e₂ ∉ S := fun h => h1 (heq.2 h); simp [h1, h2, hS]
    · refine Submodule.subset_span (Or.inr ⟨e, ?_, rfl⟩)
      have hne1 : e ≠ e₁ := fun h => by subst h; linarith
      have hne2 : e ≠ e₂ := fun h => by subst h; linarith
      dsimp [xm, swapVec]
      simp [hne1, hne2, he0]
  have hlt_xp : constraintSpan M x < constraintSpan M xp := by
    refine lt_of_le_not_ge hle_xp fun hge => ?_
    by_cases hcmp : x e₂ ≤ (M.rk S₁ : ℝ) - ∑ e ∈ S₁, x e
    · have htp_eq : tp = x e₂ := min_eq_left hcmp
      have hxpe2 : xp e₂ = 0 := by
        dsimp [xp, swapVec]; simp [hne.symm, htp_eq]
      have hmem : indVec ({e₂} : Finset E) ∈ constraintSpan M xp :=
        Submodule.subset_span (Or.inr ⟨e₂, hxpe2, rfl⟩)
      have hker0 := LinearMap.mem_ker.mp (hker (hge hmem))
      simp [φ, indVec, hne] at hker0
    · have htp_eq : tp = (M.rk S₁ : ℝ) - ∑ e ∈ S₁, x e := min_eq_right (le_of_not_ge hcmp)
      have htight1 : M.IsTight xp S₁ := by
        dsimp only [FiniteMatroid.IsTight]
        rw [sum_swapVec x hne tp S₁]
        simp [hS₁.2.1, hS₁.2.2, htp_eq]
      have hmem : indVec S₁ ∈ constraintSpan M xp :=
        Submodule.subset_span (Or.inl ⟨S₁, htight1, rfl⟩)
      have hker0 := LinearMap.mem_ker.mp (hker (hge hmem))
      simp [φ, indVec, hS₁.2.1, hS₁.2.2] at hker0
  have hlt_xm : constraintSpan M x < constraintSpan M xm := by
    refine lt_of_le_not_ge hle_xm fun hge => ?_
    by_cases hcmp : x e₁ ≤ (M.rk S₂ : ℝ) - ∑ e ∈ S₂, x e
    · have htm_eq : tm = x e₁ := min_eq_left hcmp
      have hxme1 : xm e₁ = 0 := by
        dsimp [xm, swapVec]; simp [htm_eq]
      have hmem : indVec ({e₁} : Finset E) ∈ constraintSpan M xm :=
        Submodule.subset_span (Or.inr ⟨e₁, hxme1, rfl⟩)
      have hker0 := LinearMap.mem_ker.mp (hker (hge hmem))
      simp [φ, indVec, hne.symm] at hker0
    · have htm_eq : tm = (M.rk S₂ : ℝ) - ∑ e ∈ S₂, x e := min_eq_right (le_of_not_ge hcmp)
      have htight2 : M.IsTight xm S₂ := by
        dsimp only [FiniteMatroid.IsTight]
        rw [sum_swapVec x hne (-tm) S₂]
        simp [hS₂.2.1, hS₂.2.2, htm_eq]
      have hmem : indVec S₂ ∈ constraintSpan M xm :=
        Submodule.subset_span (Or.inl ⟨S₂, htight2, rfl⟩)
      have hker0 := LinearMap.mem_ker.mp (hker (hge hmem))
      simp [φ, indVec, hS₂.2.1, hS₂.2.2] at hker0
  exact ⟨tp, tm, htp_pos, htm_pos, hxp_poly, hxm_poly, hlt_xp, hlt_xm⟩

private lemma integral_inBasePoly_isBase {E : Type*} [Fintype E] [DecidableEq E]
    {M : FiniteMatroid E} {z : E → ℝ} (hz : M.InBasePoly z) (hint : IsIntegralVec z) :
    ∃ B : Finset E, M.IsMatroidBase B ∧ z = indVec B := by
  classical
  have hz01 : ∀ e : E, z e = 0 ∨ z e = 1 := fun e => by
    obtain ⟨k, hk⟩ := hint e
    have hge0 : (0 : ℝ) ≤ (k : ℝ) := hk ▸ hz.1 e
    have hle1 : (k : ℝ) ≤ 1 := by
      have hsum := hz.2.1 ({e} : Finset E)
      have hcard : (M.rk ({e} : Finset E) : ℝ) ≤ 1 := by
        exact_mod_cast (M.rk_le_card ({e} : Finset E)).trans_eq (Finset.card_singleton e)
      rw [Finset.sum_singleton, hk] at hsum
      linarith
    have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast hge0
    have hk1 : k ≤ 1 := by exact_mod_cast hle1
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl
    · exact Or.inl (by simpa using hk)
    · exact Or.inr (by simpa using hk)
  let B : Finset E := Finset.univ.filter fun e => z e = 1
  have hz_ind : z = indVec B := by
    ext e
    rcases hz01 e with h0 | h1
    · have hnot : e ∉ B := by simp [B, h0]
      simp [indVec, hnot, h0]
    · have hmem : e ∈ B := by simp [B, h1]
      simp [indVec, hmem, h1]
  refine ⟨B, ⟨?_, ?_⟩, hz_ind⟩
  · have hsumB : (B.card : ℝ) = (M.rk Finset.univ : ℝ) := by
      calc (B.card : ℝ) = ∑ e ∈ B, (1 : ℝ) := by simp
        _ = ∑ e : E, z e := by
          rw [hz_ind]
          simp [indVec]
        _ = (M.rk Finset.univ : ℝ) := hz.2.2
    exact_mod_cast hsumB
  · intro S hSB
    have hle : (S.card : ℝ) ≤ (M.rk S : ℝ) := by
      calc (S.card : ℝ) = ∑ e ∈ S, (1 : ℝ) := by simp
        _ = ∑ e ∈ S, z e := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [hz_ind]
          simp [indVec, hSB he]
        _ ≤ (M.rk S : ℝ) := hz.2.1 S
    exact_mod_cast hle

private lemma matroid_pipage_ind {E : Type*} [Fintype E] [DecidableEq E]
    (M : FiniteMatroid E) (W : (E → ℝ) → ℝ) (hW : IsPairConcaveOn M W) :
    ∀ (m : ℕ) (x : E → ℝ),
      M.InBasePoly x →
      Fintype.card E - Module.finrank ℝ (constraintSpan M x) ≤ m →
      ∃ z : E → ℝ, ∃ steps : ℕ,
        steps ≤ m ∧ M.InBasePoly z ∧ IsIntegralVec z ∧ W x ≤ W z
  | 0, x, hx, hm => by
    have hfin_le : Module.finrank ℝ (constraintSpan M x) ≤ Fintype.card E :=
      (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le
    by_cases hint : IsIntegralVec x
    · exact ⟨x, 0, le_rfl, hx, hint, le_rfl⟩
    · obtain ⟨e₁, e₂, hne, hx1, hx2, hsep⟩ := exists_two_frac_in_min_tight hx hint
      obtain ⟨tp, _, _, _, _, _, hlt_xp, _⟩ :=
        swap_step_finrank_progress M hx hne hx1 hx2 hsep
      have hlt : Module.finrank ℝ (constraintSpan M x) <
          Module.finrank ℝ (constraintSpan M (swapVec x e₁ e₂ tp)) :=
        Submodule.finrank_lt_finrank_of_lt hlt_xp
      have hxp_le : Module.finrank ℝ (constraintSpan M (swapVec x e₁ e₂ tp)) ≤ Fintype.card E :=
        (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le
      omega
  | m + 1, x, hx, hm => by
    by_cases hint : IsIntegralVec x
    · exact ⟨x, 0, Nat.zero_le _, hx, hint, le_rfl⟩
    · obtain ⟨e₁, e₂, hne, hx1, hx2, hsep⟩ := exists_two_frac_in_min_tight hx hint
      obtain ⟨tp, tm, htp, htm, hxp, hxm, hlt_xp, hlt_xm⟩ :=
        swap_step_finrank_progress M hx hne hx1 hx2 hsep
      have hconc := hW x e₁ e₂ hne tp tm htp.le htm.le hxp hxm
      rcases le_max_iff.mp hconc with hp | hmW
      · have hlt : Module.finrank ℝ (constraintSpan M x) <
            Module.finrank ℝ (constraintSpan M (swapVec x e₁ e₂ tp)) :=
          Submodule.finrank_lt_finrank_of_lt hlt_xp
        have hxp_le :
            Module.finrank ℝ (constraintSpan M (swapVec x e₁ e₂ tp)) ≤ Fintype.card E :=
          (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le
        have hrem :
            Fintype.card E - Module.finrank ℝ (constraintSpan M (swapVec x e₁ e₂ tp)) ≤ m := by
          omega
        obtain ⟨z, s, hs, hz, hzi, hzW⟩ :=
          matroid_pipage_ind M W hW m (swapVec x e₁ e₂ tp) hxp hrem
        exact ⟨z, s + 1, Nat.succ_le_succ hs, hz, hzi, hp.trans hzW⟩
      · have hlt : Module.finrank ℝ (constraintSpan M x) <
            Module.finrank ℝ (constraintSpan M (swapVec x e₁ e₂ (-tm))) :=
          Submodule.finrank_lt_finrank_of_lt hlt_xm
        have hxm_le :
            Module.finrank ℝ (constraintSpan M (swapVec x e₁ e₂ (-tm))) ≤ Fintype.card E :=
          (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le
        have hrem :
            Fintype.card E -
              Module.finrank ℝ (constraintSpan M (swapVec x e₁ e₂ (-tm))) ≤ m := by
          omega
        obtain ⟨z, s, hs, hz, hzi, hzW⟩ :=
          matroid_pipage_ind M W hW m (swapVec x e₁ e₂ (-tm)) hxm hrem
        exact ⟨z, s + 1, Nat.succ_le_succ hs, hz, hzi, hmW.trans hzW⟩

/-- **Theorem 3.1 (`matroid_base_swap_pipage_deterministic`):**
For every finite matroid `M` on `E`, every fractional point `x₀ ∈ B(M)` in the base polytope,
and every pair-concave objective `W : (E → ℝ) → ℝ`, deterministic exchange-pipage using minimal
tight-set uncrossing terminates in at most `|E| - finrank(constraintSpan M x₀) ≤ |E|` steps at
an integral basis indicator `z = indVec B ∈ B(M)` with `W x₀ ≤ W z`. -/
theorem matroid_base_swap_pipage_deterministic
    {E : Type*} [Fintype E] [DecidableEq E]
    (M : FiniteMatroid E) (W : (E → ℝ) → ℝ) (hW : IsPairConcaveOn M W)
    {x₀ : E → ℝ} (hx₀ : M.InBasePoly x₀) :
    ∃ z : E → ℝ, ∃ steps : ℕ,
      steps ≤ Fintype.card E - Module.finrank ℝ (constraintSpan M x₀) ∧
      steps ≤ Fintype.card E ∧
      M.InBasePoly z ∧
      IsIntegralVec z ∧
      (∃ B : Finset E, M.IsMatroidBase B ∧ z = indVec B) ∧
      W x₀ ≤ W z := by
  obtain ⟨z, steps, hsteps, hz, hzi, hzW⟩ :=
    matroid_pipage_ind M W hW
      (Fintype.card E - Module.finrank ℝ (constraintSpan M x₀)) x₀ hx₀ le_rfl
  exact ⟨z, steps, hsteps, hsteps.trans (Nat.sub_le _ _), hz, hzi,
    integral_inBasePoly_isBase hz hzi, hzW⟩

/--
info: 'DATG.Core.V75CrossPollination.matroid_base_swap_pipage_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matroid_base_swap_pipage_deterministic

end MatroidBaseSwapPipage

section HararySignedCutFrustration

/-- Finite loopless multigraph on vertices `V` and edge indices `E`. -/
structure MultiGraph (V E : Type*) where
  src : E → V
  dst : E → V
  loopless : ∀ e : E, src e ≠ dst e

namespace MultiGraph

variable {V E : Type*} (G : MultiGraph V E)

/-- Tail of edge `e` under orientation `σ : E → Bool`
(`false`: `src → dst`, `true`: `dst → src`). -/
def tail (σ : E → Bool) (e : E) : V :=
  if σ e then G.dst e else G.src e

/-- Head of edge `e` under orientation `σ : E → Bool`. -/
def head (σ : E → Bool) (e : E) : V :=
  if σ e then G.src e else G.dst e

/-- Edge `e` crosses vertex cut `A`. -/
def Crosses (A : Finset V) (e : E) : Prop :=
  (G.src e ∈ A) ≠ (G.dst e ∈ A)

/-- Under orientation `σ`, cut `A` is a directed cut in direction `dir : Bool`
(`true`: all crossing edges exit `A`; `false`: all crossing edges enter `A`). -/
def IsDicutDir [DecidableEq V] (σ : E → Bool) (A : Finset V) (dir : Bool) : Prop :=
  ∀ e : E, G.Crosses A e → decide (G.tail σ e ∈ A) = dir

/-- Under orientation `σ`, cut `A` is a directed cut (in either direction). -/
def IsDicut [DecidableEq V] (σ : E → Bool) (A : Finset V) : Prop :=
  ∃ dir : Bool, G.IsDicutDir σ A dir

/-- Signed-cut edge label on `Σ(G; S)` (`false` = `+1`, `true` = `-1`): positive iff `src e` lies
in `S i` and `S j` with the same membership parity. -/
def edgeSign [DecidableEq V] {m : ℕ}
    (S : Fin m → Finset V) (e : E) (i j : Fin m) : Bool :=
  xor (decide (G.src e ∈ S i)) (decide (G.src e ∈ S j))

/-- A `2`-cycle `2`-factor decomposition `(M, P)` where `M` is a perfect matching, `P` picks one
edge per `2`-cycle disjoint from `M`, and every extra edge shares endpoints with an edge in `P`. -/
def IsTwoCycleFactor [Fintype E] [DecidableEq V] [DecidableEq E]
    (M P : Finset E) : Prop :=
  Disjoint M P ∧
  (∀ v : V, (M.filter fun e => G.src e = v ∨ G.dst e = v).card = 1) ∧
  (∀ v : V, (P.filter fun e => G.src e = v ∨ G.dst e = v).card = 1) ∧
  (∀ e : E, e ∉ M → e ∉ P → ∃ e' ∈ P,
    ({G.src e, G.dst e} : Finset V) = {G.src e', G.dst e'})

end MultiGraph

/-- Walks in the signed cut-intersection graph `Σ(G; S)`. -/
inductive SignedWalk {V E : Type*} {m : ℕ}
    (G : MultiGraph V E) (S : Fin m → Finset V) : Fin m → Fin m → Type _ where
  | nil (i : Fin m) : SignedWalk G S i i
  | cons {i j k : Fin m} (e : E)
      (hi : G.Crosses (S i) e) (hj : G.Crosses (S j) e)
      (w : SignedWalk G S j k) : SignedWalk G S i k

namespace SignedWalk

variable {V E : Type*} {m : ℕ} {G : MultiGraph V E} {S : Fin m → Finset V}

/-- Total Boolean sign parity of a `SignedWalk`
(`true` = negative `-1`, `false` = positive `+1`). -/
def sign [DecidableEq V] : ∀ {i j : Fin m}, SignedWalk G S i j → Bool
  | _, _, .nil _ => false
  | i, _, .cons (j := j) e _ _ w => xor (G.edgeSign S e i j) w.sign

/-- Number of edges in a `SignedWalk`. -/
def len : ∀ {i j : Fin m}, SignedWalk G S i j → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ w => w.len + 1

/-- List of start vertices visited along each step of a `SignedWalk`. -/
def verts : ∀ {i j : Fin m}, SignedWalk G S i j → List (Fin m)
  | _, _, .nil _ => []
  | i, _, .cons _ _ _ w => i :: w.verts

/-- Concatenation of two `SignedWalk`s. -/
def append : ∀ {i j k : Fin m}, SignedWalk G S i j → SignedWalk G S j k → SignedWalk G S i k
  | _, _, _, .nil _, w₂ => w₂
  | _, _, _, .cons e hi hj w₁, w₂ => .cons e hi hj (w₁.append w₂)

/-- Reversal of a `SignedWalk`. -/
def reverse : ∀ {i j : Fin m}, SignedWalk G S i j → SignedWalk G S j i
  | _, _, .nil i => .nil i
  | _, _, .cons e hi hj w => w.reverse.append (.cons e hj hi (.nil _))

private lemma edgeSign_symm [DecidableEq V] (e : E) (i j : Fin m) :
    G.edgeSign S e j i = G.edgeSign S e i j := by
  simp [MultiGraph.edgeSign, Bool.xor_comm]

private lemma sign_append [DecidableEq V] :
    ∀ {i j k : Fin m} (w₁ : SignedWalk G S i j) (w₂ : SignedWalk G S j k),
      (w₁.append w₂).sign = xor w₁.sign w₂.sign
  | _, _, _, .nil _, w₂ => by simp [append, sign]
  | _, _, _, .cons e hi hj w₁, w₂ => by
    simp [append, sign, sign_append w₁ w₂]

private lemma sign_reverse [DecidableEq V] :
    ∀ {i j : Fin m} (w : SignedWalk G S i j), w.reverse.sign = w.sign
  | _, _, .nil _ => rfl
  | i, _, .cons (j := j) e hi hj w => by
    simp [reverse, sign_append, sign, sign_reverse w, edgeSign_symm, Bool.xor_comm]

private lemma split_at_mem [DecidableEq V] :
    ∀ {i k : Fin m} (w : SignedWalk G S i k) {v : Fin m},
      v ∈ w.verts →
      ∃ (w₁ : SignedWalk G S i v) (w₂ : SignedWalk G S v k),
        1 ≤ w₂.len ∧ w₁.len + w₂.len = w.len ∧ w.sign = xor w₁.sign w₂.sign
  | _, _, .nil _, _, hv => by simp [verts] at hv
  | i, _, .cons (j := j) e hi hj w', v, hv => by
    simp only [verts, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact ⟨.nil v, .cons e hi hj w', by simp [len], by simp [len], by simp [sign]⟩
    · obtain ⟨w₁, w₂, hw₂, hlen, hsign⟩ := split_at_mem w' hv'
      refine ⟨.cons e hi hj w₁, w₂, hw₂, ?_, ?_⟩
      · simp [len]; omega
      · simp [sign, hsign]

private lemma extract_dup_cycle [DecidableEq V] :
    ∀ {i k : Fin m} (w : SignedWalk G S i k),
      ¬ w.verts.Nodup →
      ∃ v : Fin m, ∃ (wc : SignedWalk G S v v) (wr : SignedWalk G S i k),
        1 ≤ wc.len ∧ wc.len < w.len ∧ wr.len < w.len ∧ w.sign = xor wc.sign wr.sign
  | _, _, .nil _, hnd => (hnd List.nodup_nil).elim
  | i, _, .cons (j := j) e hi hj w', hnd => by
    simp only [verts, List.nodup_cons] at hnd
    by_cases him : i ∈ w'.verts
    · obtain ⟨w₁, w₂, hw₂, hlen, hsign⟩ := split_at_mem w' him
      refine ⟨i, .cons e hi hj w₁, w₂, by simp [len], ?_, ?_, ?_⟩
      · simp [len]; omega
      · simp [len]; omega
      · simp [sign, hsign]
    · have hnd' : ¬ w'.verts.Nodup := fun h => hnd ⟨him, h⟩
      obtain ⟨v, wc, wr, hwc1, hwcl, hwrl, hsign⟩ := extract_dup_cycle w' hnd'
      refine ⟨v, wc, .cons e hi hj wr, hwc1, ?_, ?_, ?_⟩
      · simp [len]; omega
      · simp [len]; omega
      · simp [sign, hsign]
        cases G.edgeSign S e i j <;> cases wc.sign <;> cases wr.sign <;> rfl

end SignedWalk

/-- `Σ(G; S)` has a negative closed walk. -/
def HasNegativeClosedWalk {V E : Type*} [DecidableEq V] {m : ℕ}
    (G : MultiGraph V E) (S : Fin m → Finset V) : Prop :=
  ∃ i : Fin m, ∃ w : SignedWalk G S i i, w.sign = true

/-- `Σ(G; S)` has a negative simple cycle (nonempty `Nodup` visited-vertex list). -/
def HasNegativeSimpleCycle {V E : Type*} [DecidableEq V] {m : ℕ}
    (G : MultiGraph V E) (S : Fin m → Finset V) : Prop :=
  ∃ i : Fin m, ∃ w : SignedWalk G S i i,
    w.sign = true ∧ w.verts ≠ [] ∧ w.verts.Nodup

private lemma hasNegativeClosedWalk_iff_simple {V E : Type*} [DecidableEq V] {m : ℕ}
    (G : MultiGraph V E) (S : Fin m → Finset V) :
    HasNegativeClosedWalk G S ↔ HasNegativeSimpleCycle G S := by
  constructor
  · rintro ⟨i, w, hsign⟩
    have hstrong : ∀ (n : ℕ) (i₀ : Fin m) (w₀ : SignedWalk G S i₀ i₀),
        w₀.len = n → w₀.sign = true → HasNegativeSimpleCycle G S := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i₀ w₀ hlen hsg
        by_cases hnd : w₀.verts.Nodup
        · refine ⟨i₀, w₀, hsg, fun he => ?_, hnd⟩
          cases w₀
          · simp [SignedWalk.sign] at hsg
          · simp [SignedWalk.verts] at he
        · obtain ⟨v, wc, wr, _, hwcl, hwrl, hsplit⟩ := SignedWalk.extract_dup_cycle w₀ hnd
          cases hcs : wc.sign
          · have hwr_true : wr.sign = true := by
              rw [hsplit, hcs, Bool.false_xor] at hsg
              exact hsg
            exact ih wr.len (hwrl.trans_eq hlen) i₀ wr rfl hwr_true
          · exact ih wc.len (hwcl.trans_eq hlen) v wc rfl hcs
    exact hstrong w.len i w rfl hsign
  · rintro ⟨i, w, hsign, _, _⟩
    exact ⟨i, w, hsign⟩

private lemma crosses_flip_tail {V E : Type*} [DecidableEq V]
    (G : MultiGraph V E) (σ : E → Bool) (A : Finset V) (e : E) (hc : G.Crosses A e) :
    decide (G.tail σ e ∈ A) = xor (σ e) (decide (G.src e ∈ A)) := by
  dsimp [MultiGraph.tail]
  have hdiff : decide (G.dst e ∈ A) = !(decide (G.src e ∈ A)) := by
    by_cases hs : G.src e ∈ A <;> by_cases hd : G.dst e ∈ A
    · exact (hc (propext (iff_of_true hs hd))).elim
    · simp [hs, hd]
    · simp [hs, hd]
    · exact (hc (propext (iff_of_false hs hd))).elim
  by_cases hσ : σ e <;> simp [hσ, hdiff]

private lemma signedWalk_sign_eq_xor {V E : Type*} [DecidableEq V] {m : ℕ}
    (G : MultiGraph V E) (S : Fin m → Finset V) (σ : E → Bool) (dir : Fin m → Bool)
    (hdir : ∀ i : Fin m, G.IsDicutDir σ (S i) (dir i)) :
    ∀ {i j : Fin m} (w : SignedWalk G S i j), w.sign = xor (dir i) (dir j)
  | i, _, .nil _ => by simp [SignedWalk.sign]
  | i, _, .cons (j := j) e hi hj w' => by
    have ih := signedWalk_sign_eq_xor G S σ dir hdir w'
    have h1 := hdir i e hi
    have h2 := hdir j e hj
    rw [crosses_flip_tail G σ (S i) e hi] at h1
    rw [crosses_flip_tail G σ (S j) e hj] at h2
    have hedges : G.edgeSign S e i j = xor (dir i) (dir j) := by
      rw [← h1, ← h2]
      dsimp [MultiGraph.edgeSign]
      cases σ e <;> cases decide (G.src e ∈ S i) <;> cases decide (G.src e ∈ S j) <;> rfl
    simp only [SignedWalk.sign, hedges, ih]
    cases dir i <;> cases dir j <;> cases dir _ <;> rfl

private lemma harary_allDicut_iff_not_negClosedWalk {V E : Type*} [DecidableEq V] {m : ℕ}
    (G : MultiGraph V E) (S : Fin m → Finset V) :
    (∃ σ : E → Bool, ∀ i : Fin m, G.IsDicut σ (S i)) ↔ ¬ HasNegativeClosedWalk G S := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩ ⟨i, w, hw⟩
    let dir : Fin m → Bool := fun j => Classical.choose (hσ j)
    have hdir : ∀ j : Fin m, G.IsDicutDir σ (S j) (dir j) := fun j => Classical.choose_spec (hσ j)
    have heq := signedWalk_sign_eq_xor G S σ dir hdir w
    rw [hw] at heq
    simp at heq
  · intro hno
    let R : Fin m → Finset (Fin m) := fun i =>
      Finset.univ.filter fun r => Nonempty (SignedWalk G S i r)
    have hR_ne : ∀ i : Fin m, (R i).Nonempty := fun i =>
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨SignedWalk.nil i⟩⟩⟩
    let rep : Fin m → Fin m := fun i => (R i).min' (hR_ne i)
    have hrep_walk : ∀ i : Fin m, Nonempty (SignedWalk G S (rep i) i) := fun i => by
      have hm : rep i ∈ R i := Finset.min'_mem (R i) (hR_ne i)
      obtain ⟨w⟩ := (Finset.mem_filter.mp hm).2
      exact ⟨w.reverse⟩
    have hrep_eq : ∀ {i j : Fin m}, Nonempty (SignedWalk G S i j) → rep i = rep j := by
      intro i j ⟨wij⟩
      have hReq : R i = R j := by
        ext r
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨wir⟩ => ⟨wij.reverse.append wir⟩, fun ⟨wjr⟩ => ⟨wij.append wjr⟩⟩
      dsimp [rep]
      simp_rw [hReq]
    let walkRep : ∀ i : Fin m, SignedWalk G S (rep i) i := fun i =>
      Classical.choice (hrep_walk i)
    let dir : Fin m → Bool := fun i => (walkRep i).sign
    have hcompat : ∀ {i j : Fin m} {e : E},
        G.Crosses (S i) e → G.Crosses (S j) e →
        xor (dir i) (dir j) = G.edgeSign S e i j := by
      intro i j e hi hj
      let wij : SignedWalk G S i j := .cons e hi hj (.nil j)
      have heq : rep i = rep j := hrep_eq ⟨wij⟩
      let wj' : SignedWalk G S j (rep i) := heq ▸ (walkRep j).reverse
      let wclosed : SignedWalk G S (rep i) (rep i) := (walkRep i).append (wij.append wj')
      have hnot : wclosed.sign ≠ true := fun ht => hno ⟨rep i, wclosed, ht⟩
      have hfalse : wclosed.sign = false := Bool.eq_false_iff.mpr hnot
      have hsign_cast : ∀ {a b b' : Fin m} (h : b = b') (w : SignedWalk G S a b),
          (h ▸ w).sign = w.sign := fun h w => by subst h; rfl
      have hwj' : wj'.sign = dir j := by
        dsimp [wj', dir]
        rw [hsign_cast heq.symm, SignedWalk.sign_reverse]
      have hwij : wij.sign = G.edgeSign S e i j := by
        simp [wij, SignedWalk.sign]
      have hcalc : wclosed.sign = xor (dir i) (xor (G.edgeSign S e i j) (dir j)) := by
        dsimp [wclosed, dir]
        rw [SignedWalk.sign_append, SignedWalk.sign_append, hwij, hwj']
      rw [hcalc] at hfalse
      cases ha : dir i <;> cases hb : dir j <;> cases hc : G.edgeSign S e i j <;>
        simp_all
    let σ : E → Bool := fun e =>
      if h : ∃ i : Fin m, G.Crosses (S i) e then
        xor (dir (Classical.choose h)) (decide (G.src e ∈ S (Classical.choose h)))
      else false
    refine ⟨σ, fun j => ⟨dir j, fun e hje => ?_⟩⟩
    have hex : ∃ i : Fin m, G.Crosses (S i) e := ⟨j, hje⟩
    let i₀ := Classical.choose hex
    have hi₀ : G.Crosses (S i₀) e := Classical.choose_spec hex
    have hσ_eq : σ e = xor (dir i₀) (decide (G.src e ∈ S i₀)) := dite_eq_left hex
    rw [crosses_flip_tail G σ (S j) e hje, hσ_eq]
    have hcc := hcompat hi₀ hje
    dsimp [MultiGraph.edgeSign] at hcc
    cases hdi0 : dir i₀ <;> cases hdj : dir j <;>
      cases hsi0 : decide (G.src e ∈ S i₀) <;> cases hsj : decide (G.src e ∈ S j) <;>
      simp_all

private lemma ringWalk_build {V E : Type*} [DecidableEq V]
    (G : MultiGraph V E) {r : ℕ} (C : Fin (2 * r + 1) → Finset V) (e : Fin (2 * r + 1) → E)
    (hdisj : ∀ i : Fin (2 * r + 1), Disjoint (C i) (C (i + 1)))
    (hcross : ∀ i : Fin (2 * r + 1), G.Crosses (C i) (e i) ∧ G.Crosses (C (i + 1)) (e i)) :
    ∀ k : ℕ, k ≤ 2 * r + 1 → ∀ endIdx : Fin (2 * r + 1),
      endIdx.1 = k % (2 * r + 1) →
      ∃ w : SignedWalk G C ⟨0, Nat.succ_pos _⟩ endIdx, w.sign = decide (k % 2 = 1)
  | 0, _, endIdx, hend => by
    have h0 : (⟨0, Nat.succ_pos _⟩ : Fin (2 * r + 1)) = endIdx :=
      Fin.ext (by simpa using hend.symm)
    subst h0
    exact ⟨.nil _, rfl⟩
  | k + 1, hk, endIdx, hend => by
    let i : Fin (2 * r + 1) := ⟨k % (2 * r + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    obtain ⟨w, hw⟩ := ringWalk_build G C e hdisj hcross k (Nat.le_of_succ_le hk) i rfl
    have hk_lt : k < 2 * r + 1 := Nat.lt_of_succ_le hk
    have hi1 : i + 1 = endIdx := by
      ext
      rw [hend]
      simp [Fin.val_add, i, Nat.mod_eq_of_lt hk_lt]
    have hstep_sign : G.edgeSign C (e i) i (i + 1) = true := by
      have hc1 := (hcross i).1
      have hc2 := (hcross i).2
      have hd := hdisj i
      by_cases h1 : G.src (e i) ∈ C i <;> by_cases h2 : G.src (e i) ∈ C (i + 1)
      · exact (Finset.disjoint_left.mp hd h1 h2).elim
      · simp [MultiGraph.edgeSign, h1, h2]
      · simp [MultiGraph.edgeSign, h1, h2]
      · have hd1 : G.dst (e i) ∈ C i := by
          by_contra h
          exact hc1 (propext (iff_of_false h1 h))
        have hd2 : G.dst (e i) ∈ C (i + 1) := by
          by_contra h
          exact hc2 (propext (iff_of_false h2 h))
        exact (Finset.disjoint_left.mp hd hd1 hd2).elim
    subst hi1
    let wstep : SignedWalk G C i (i + 1) := .cons (e i) (hcross i).1 (hcross i).2 (.nil (i + 1))
    have hwstep_sign : wstep.sign = true := by simpa [wstep, SignedWalk.sign] using hstep_sign
    refine ⟨w.append wstep, ?_⟩
    rw [SignedWalk.sign_append, hw, hwstep_sign]
    have hmod : (k + 1) % 2 = 1 ↔ k % 2 ≠ 1 := by omega
    cases hk2 : decide (k % 2 = 1)
    · have hk_ne : k % 2 ≠ 1 := by simpa using hk2
      have : (k + 1) % 2 = 1 := hmod.mpr hk_ne
      simp [this]
    · have hk_eq : k % 2 = 1 := by simpa using hk2
      have : (k + 1) % 2 ≠ 1 := fun h => (hmod.mp h) hk_eq
      simp [this]

/-- **Theorem 3.2 (`harary_signed_cut_frustration_iff_no_allDicut_orientation`):**
1. **Harary Signed-Cut Frustration Iff:** `Σ(G; S)` has a negative simple cycle iff `Σ(G; S)` has
   a negative closed walk iff **zero** of the `2^{|E|}` orientations make every cut `S i` a dicut.
2. **Odd-Ring Frustration Specialization:** any odd ring `C : Fin (2r + 1) → Finset V` of adjacent
   disjoint cuts joined by crossing edges is signed-frustrated, so every orientation fails
   some `C i`.
3. **Universal Cubic `2`-Cycle `2`-Factor All-`2^{|E|}`-Orientations Eulerian Dijoin:** in any
   multigraph with a `2`-cycle `2`-factor `(M, P)`, `J = M ∪ P` is a `2`-regular Eulerian subgraph
   that crosses every nonempty proper dicut under **every** orientation `σ` (zero 4CT). -/
theorem harary_signed_cut_frustration_iff_no_allDicut_orientation
    {V E : Type*} [DecidableEq V] (G : MultiGraph V E) :
    (∀ {m : ℕ} (S : Fin m → Finset V),
      ((∃ σ : E → Bool, ∀ i : Fin m, G.IsDicut σ (S i)) ↔ ¬ HasNegativeSimpleCycle G S) ∧
      (HasNegativeClosedWalk G S ↔ HasNegativeSimpleCycle G S)) ∧
    (∀ (r : ℕ) (C : Fin (2 * r + 1) → Finset V) (e : Fin (2 * r + 1) → E),
      (∀ i : Fin (2 * r + 1), Disjoint (C i) (C (i + 1))) →
      (∀ i : Fin (2 * r + 1), G.Crosses (C i) (e i) ∧ G.Crosses (C (i + 1)) (e i)) →
      HasNegativeSimpleCycle G C ∧ ∀ σ : E → Bool, ∃ i : Fin (2 * r + 1), ¬ G.IsDicut σ (C i)) ∧
    (∀ [Fintype E] [DecidableEq E] (M P : Finset E),
      G.IsTwoCycleFactor M P →
      let J := M ∪ P
      (∀ v : V, (J.filter fun e => G.src e = v ∨ G.dst e = v).card = 2) ∧
      ∀ (σ : E → Bool) (A : Finset V),
        G.IsDicut σ A → (∃ e : E, G.Crosses A e) → ∃ e ∈ J, G.Crosses A e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m S
    have h1 := harary_allDicut_iff_not_negClosedWalk G S
    have h2 := hasNegativeClosedWalk_iff_simple G S
    exact ⟨h1.trans (not_congr h2), h2⟩
  · intro r C e hdisj hcross
    obtain ⟨w, hw⟩ := ringWalk_build G C e hdisj hcross (2 * r + 1) le_rfl
      ⟨0, Nat.succ_pos _⟩ (Nat.mod_self _).symm
    have hodd : (2 * r + 1) % 2 = 1 := by omega
    have hw₀ : w.sign = true := by simpa [hodd] using hw
    have hneg : HasNegativeSimpleCycle G C :=
      (hasNegativeClosedWalk_iff_simple G C).mp ⟨⟨0, Nat.succ_pos _⟩, w, hw₀⟩
    refine ⟨hneg, fun σ => ?_⟩
    by_contra hno
    push Not at hno
    exact ((harary_allDicut_iff_not_negClosedWalk G C).mp ⟨σ, hno⟩)
      ((hasNegativeClosedWalk_iff_simple G C).mpr hneg)
  · intro _ _ M P ⟨hdisj, hM, hP, hpair⟩
    dsimp only
    constructor
    · intro v
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hM v, hP v]
    · intro σ A _ ⟨e₀, he₀⟩
      by_cases hm : e₀ ∈ M
      · exact ⟨e₀, Finset.mem_union_left _ hm, he₀⟩
      · by_cases hp : e₀ ∈ P
        · exact ⟨e₀, Finset.mem_union_right _ hp, he₀⟩
        · obtain ⟨e', he'P, heq⟩ := hpair e₀ hm hp
          refine ⟨e', Finset.mem_union_right _ he'P, ?_⟩
          have hsub1 : ({G.src e₀, G.dst e₀} : Finset V) ⊆ {G.src e', G.dst e'} :=
            heq.subset
          have hsub2 : ({G.src e', G.dst e'} : Finset V) ⊆ {G.src e₀, G.dst e₀} :=
            heq.symm.subset
          have hs0 : G.src e₀ ∈ ({G.src e', G.dst e'} : Finset V) :=
            hsub1 (Finset.mem_insert_self _ _)
          have hd0 : G.dst e₀ ∈ ({G.src e', G.dst e'} : Finset V) :=
            hsub1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs0 hd0
          rcases hs0 with hs | hs <;> rcases hd0 with hd | hd
          · exact (G.loopless e₀ (hs.trans hd.symm)).elim
          · dsimp [MultiGraph.Crosses] at he₀ ⊢
            rwa [← hs, ← hd]
          · dsimp [MultiGraph.Crosses] at he₀ ⊢
            intro heq'
            exact he₀ (by rw [hs, hd]; exact heq'.symm)
          · exact (G.loopless e₀ (hs.trans hd.symm)).elim

/--
info: 'DATG.Core.V75CrossPollination.harary_signed_cut_frustration_iff_no_allDicut_orientation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms harary_signed_cut_frustration_iff_no_allDicut_orientation

end HararySignedCutFrustration

section MatchingSeededESQK

/-- Pairwise vertex-disjoint pair matching `M` inside `H : Finset V`. -/
def IsPairMatching {V : Type*} [DecidableEq V] (H : Finset V) (M : Finset (V × V)) : Prop :=
  (∀ p ∈ M, p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ p.2) ∧
  ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint ({p.1, p.2} : Finset V) ({q.1, q.2} : Finset V)

open Classical in
/-- Finite set of vertex sets of odd simple directed cycles inside `H` not containing both endpoints
of any matching pair in `M`. -/
noncomputable def uncoveredOddCycles {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (H : Finset V) (M : Finset (V × V)) : Finset (Finset V) :=
  H.powerset.filter fun S =>
    S.card % 2 = 1 ∧ (∃ C : DirCycle D, C.verts = S) ∧ ¬ ∃ p ∈ M, p.1 ∈ S ∧ p.2 ∈ S

private lemma exists_dup_of_not_nodup {V : Type*} :
    ∀ {L : List V}, ¬ L.Nodup →
      ∃ i j : ℕ, i < j ∧ ∃ (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj
  | [], h => (h List.nodup_nil).elim
  | a :: t, h => by
    rw [List.nodup_cons] at h
    by_cases ha : a ∈ t
    · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ha
      refine ⟨0, j + 1, Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.succ_lt_succ hj, ?_⟩
      simpa using hget.symm
    · have ht : ¬ t.Nodup := fun hnd => h ⟨ha, hnd⟩
      obtain ⟨i, j, hij, hi, hj, hget⟩ := exists_dup_of_not_nodup ht
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, hget⟩

private inductive WalkIn {V : Type*} (D : Digraph V) (T : Finset V) : V → V → ℕ → Prop where
  | nil {u : V} : u ∈ T → WalkIn D T u u 0
  | cons {u w v : V} {l : ℕ} : u ∈ T → D.adj u w → WalkIn D T w v l → WalkIn D T u v (l + 1)

private lemma walkIn_append {V : Type*} {D : Digraph V} {T : Finset V} :
    ∀ {u w v : V} {l₁ l₂ : ℕ},
      WalkIn D T u w l₁ → WalkIn D T w v l₂ → WalkIn D T u v (l₁ + l₂)
  | _, _, _, 0, _, .nil _, h₂ => by simpa using h₂
  | _, _, _, l₁ + 1, l₂, .cons hu hadj h₁, h₂ => by
    have := walkIn_append h₁ h₂
    simpa [Nat.add_right_comm, Nat.add_assoc] using WalkIn.cons hu hadj this

private lemma walkIn_mem_left {V : Type*} {D : Digraph V} {T : Finset V} :
    ∀ {u v : V} {l : ℕ}, WalkIn D T u v l → u ∈ T
  | _, _, _, .nil hu => hu
  | _, _, _, .cons hu _ _ => hu

private lemma walkIn_mem_right {V : Type*} {D : Digraph V} {T : Finset V} :
    ∀ {u v : V} {l : ℕ}, WalkIn D T u v l → v ∈ T
  | _, _, _, .nil hb => hb
  | _, _, _, .cons _ _ h => walkIn_mem_right h

private lemma walkIn_to_list {V : Type*} {D : Digraph V} {T : Finset V} :
    ∀ {u v : V} {l : ℕ}, 1 ≤ l → WalkIn D T u v l →
      ∃ L : List V, L.length = l ∧ (∀ x ∈ L, x ∈ T) ∧
        (∃ h0 : 0 < L.length, L[0]'h0 = u) ∧
        (∀ i : ℕ, (hi : i + 1 < L.length) → D.adj (L[i]'(by omega)) L[i + 1]) ∧
        (∃ hl : L.length - 1 < L.length, D.adj (L[L.length - 1]'hl) v)
  | u, v, 1, _, .cons hu hadj (.nil _) =>
    ⟨[u], rfl, fun x hx => by simp only [List.mem_singleton] at hx; exact hx ▸ hu,
      ⟨Nat.zero_lt_one, rfl⟩, fun i hi => by simp at hi, ⟨Nat.zero_lt_one, hadj⟩⟩
  | u, v, l + 2, _, .cons hu hadj h => by
    obtain ⟨L, hlen, hmem, ⟨h0, hL0⟩, hadjL, ⟨hl, hlast⟩⟩ := walkIn_to_list (by omega) h
    refine ⟨u :: L, by simp [hlen], fun x hx => ?_, ⟨Nat.zero_lt_succ _, rfl⟩, ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxL
      · exact hu
      · exact hmem x hxL
    · intro i hi
      cases i with
      | zero => simpa [← hL0] using hadj
      | succ i' =>
        simp only [List.getElem_cons_succ]
        exact hadjL i' (by simpa using hi)
    · refine ⟨by simp [hlen], ?_⟩
      have hidx : (u :: L).length - 1 = (L.length - 1) + 1 := by simp [hlen]
      simp only [hidx, List.getElem_cons_succ]
      exact hlast

private lemma walkIn_of_list {V : Type*} {D : Digraph V} {T : Finset V} :
    ∀ (L : List V) (v : V), L ≠ [] →
      (∀ x ∈ L, x ∈ T) →
      v ∈ T →
      (∀ i : ℕ, (hi : i + 1 < L.length) → D.adj (L[i]'(by omega)) L[i + 1]) →
      (∀ hl : L.length - 1 < L.length, D.adj (L[L.length - 1]'hl) v) →
      ∀ h0 : 0 < L.length, WalkIn D T (L[0]'h0) v L.length
  | [], _, hne, _, _, _, _, _ => (hne rfl).elim
  | [a], v, _, hmem, hv, _, hlast, _ =>
    WalkIn.cons (hmem a (by simp)) (hlast Nat.zero_lt_one) (WalkIn.nil hv)
  | a :: b :: t, v, _, hmem, hv, hadj, hlast, _ => by
    have ha : a ∈ T := hmem a (by simp)
    have hab : D.adj a b := hadj 0 (by simp)
    have ih := walkIn_of_list (b :: t) v (by simp) (fun x hx => hmem x (by simp [hx])) hv
      (fun i hi => hadj (i + 1) (by simp [Nat.add_comm] at hi ⊢; omega))
      (fun hl => hlast (by simp [Nat.add_comm] at hl ⊢)) (Nat.zero_lt_succ _)
    exact WalkIn.cons ha hab ih

private lemma no_odd_closed_walk_of_no_odd_cycle {V : Type*} [DecidableEq V]
    {D : Digraph V} {T : Finset V} (hno : ∀ C : DirCycle D, C.verts ⊆ T → C.verts.card % 2 = 0) :
    ∀ (l : ℕ) (u : V), WalkIn D T u u l → l % 2 = 0 := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro u hw
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · rfl
    · obtain ⟨L, hlen, hmem, ⟨h0, hL0⟩, hadjL, ⟨hl, hlast⟩⟩ := walkIn_to_list hlpos hw
      by_cases hnd : L.Nodup
      · by_cases hl1 : l = 1
        · subst hl1
          have hl0 : L.length - 1 = 0 := by omega
          have := hlast
          simp only [hl0, hL0] at this
          exact (D.loopless u this).elim
        · have h2le : 2 ≤ L.length := by omega
          let C : DirCycle D :=
            { seq := L
              two_le_length := h2le
              nodup := hnd
              adj_cyclic := fun i hi => by
                by_cases hlast_i : i + 1 < L.length
                · simp only [Nat.mod_eq_of_lt hlast_i]
                  exact hadjL i hlast_i
                · have hieq : i = L.length - 1 := by omega
                  have hmod : (i + 1) % L.length = 0 := by
                    rw [hieq, Nat.sub_add_cancel (by omega), Nat.mod_self]
                  simp only [hmod, hL0]
                  have hLi : L[i]'hi = L[L.length - 1]'hl := by congr 1
                  rw [hLi]
                  exact hlast }
          have hCsub : C.verts ⊆ T := fun x hx => hmem x (List.mem_toFinset.mp hx)
          have hCeven := hno C hCsub
          have hcard : C.verts.card = L.length := List.toFinset_card_of_nodup hnd
          omega
      · obtain ⟨i, j, hij, hi, hj, hLij⟩ := exists_dup_of_not_nodup hnd
        have h1_lt : j - i < l := by omega
        let Lmid : List V := (L.drop i).take (j - i)
        have hLmid_len : Lmid.length = j - i := by
          simp [Lmid, List.length_take, List.length_drop]; omega
        have hLmid_ne : Lmid ≠ [] := by intro h; simp [h] at hLmid_len; omega
        have hLmid_get : ∀ t (ht : t < Lmid.length), Lmid[t]'ht = L[i + t]'(by omega) := by
          intro t ht
          simp [Lmid, List.getElem_take, List.getElem_drop]
        have hLmid_mem : ∀ x ∈ Lmid, x ∈ T := fun x hx =>
          hmem x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
        have hLmid_walk : WalkIn D T (L[i]'hi) (L[i]'hi) (j - i) := by
          have hw' := walkIn_of_list Lmid (L[i]'hi) hLmid_ne hLmid_mem
            (hmem _ (List.getElem_mem hi))
            (fun t ht => by
              rw [hLmid_get t (by omega), hLmid_get (t + 1) ht]
              exact hadjL (i + t) (by omega))
            (fun hl' => by
              rw [hLmid_get (Lmid.length - 1) hl']
              have heq : i + (Lmid.length - 1) = j - 1 := by omega
              have hstep := hadjL (j - 1) (by omega)
              have hj_eq : j - 1 + 1 = j := by omega
              simp only [heq]
              simpa [hj_eq, hLij] using hstep)
            (by omega)
          have h0mid : Lmid[0]'(by omega) = L[i]'hi := by
            rw [hLmid_get 0 (by omega)]
            simp
          rwa [h0mid, hLmid_len] at hw'
        have heven_mid := ih (j - i) h1_lt (L[i]'hi) hLmid_walk
        let Lout : List V := L.take i ++ L.drop j
        have hLout_len : Lout.length = l - (j - i) := by
          simp [Lout, List.length_take, List.length_drop, hlen]; omega
        have h2_lt : l - (j - i) < l := by omega
        have hLout_ne : Lout ≠ [] := by intro h; simp [h] at hLout_len; omega
        have hLout_mem : ∀ x ∈ Lout, x ∈ T := fun x hx => by
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact hmem x (List.mem_of_mem_take hx1)
          · exact hmem x (List.mem_of_mem_drop hx2)
        have hLout_get_lt : ∀ t (ht : t < i) (ht' : t < Lout.length),
            Lout[t]'ht' = L[t]'(by omega) := by
          intro t ht ht'
          have htake_len : (L.take i).length = i := by simp [hlen]; omega
          simp only [Lout, List.getElem_append_left (htake_len ▸ ht), List.getElem_take]
        have hLout_get_ge : ∀ t (ht : i ≤ t) (ht' : t < Lout.length),
            Lout[t]'ht' = L[j + (t - i)]'(by omega) := by
          intro t ht ht'
          have htake_len : (L.take i).length = i := by simp [hlen]; omega
          rw [List.getElem_append_right (by omega), List.getElem_drop]
          congr 1; rw [htake_len]
        have hu_mem : u ∈ T := walkIn_mem_left hw
        have hLout_walk : WalkIn D T u u (l - (j - i)) := by
          have hw' := walkIn_of_list Lout u hLout_ne hLout_mem hu_mem
            (fun t ht => by
              by_cases hti1 : t + 1 < i
              · rw [hLout_get_lt t (by omega) (by omega), hLout_get_lt (t + 1) hti1 ht]
                exact hadjL t (by omega)
              · by_cases hti : t < i
                · have hteq : t + 1 = i := by omega
                  rw [hLout_get_lt t hti (by omega), hLout_get_ge (t + 1) (by omega) ht]
                  have hidx : j + (t + 1 - i) = j := by omega
                  simp only [hidx, ← hLij]
                  simpa [hteq] using hadjL t (by omega)
                · rw [hLout_get_ge t (by omega) (by omega),
                    hLout_get_ge (t + 1) (by omega) ht]
                  have hidx : j + (t + 1 - i) = j + (t - i) + 1 := by omega
                  simp only [hidx]
                  exact hadjL (j + (t - i)) (by omega))
            (fun hl' => by
              rw [hLout_get_ge (Lout.length - 1) (by omega) hl']
              have heq : j + (Lout.length - 1 - i) = L.length - 1 := by omega
              simp only [heq]
              exact hlast)
            (by omega)
          have h0out : Lout[0]'(by omega) = u := by
            by_cases hi0 : 0 < i
            · rw [hLout_get_lt 0 hi0 (by omega), hL0]
            · have : i = 0 := by omega
              subst this
              rw [hLout_get_ge 0 le_rfl (by omega)]
              simpa [← hLij] using hL0
          rwa [h0out, hLout_len] at hw'
        have heven_out := ih (l - (j - i)) h2_lt u hLout_walk
        omega

private lemma isKernelPerfect_of_no_oddDirectedCycle {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (H : Finset V)
    (hno : ∀ C : DirCycle D, C.verts ⊆ H → C.verts.card % 2 = 0) :
    D.IsKernelPerfect H := by
  classical
  have hstrong : ∀ (n : ℕ) (S : Finset V), S.card = n → S ⊆ H →
      ∃ K : Finset V, D.IsKernelOn S K := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hcard hSH
      by_cases hSe : S = ∅
      · subst hSe
        exact ⟨∅, Finset.empty_subset _, fun _ hx => (Finset.notMem_empty _ hx).elim,
          Finset.empty_subset _⟩
      · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
        let outClosed : Finset (Finset V) :=
          S.powerset.filter fun T => T.Nonempty ∧ ∀ u ∈ T, ∀ v ∈ S, D.adj u v → v ∈ T
        have hSmem : S ∈ outClosed := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr Subset.rfl, hSne, fun _ _ v hv _ => hv⟩
        obtain ⟨T, hTmem, hTmin⟩ := outClosed.exists_min_image Finset.card ⟨S, hSmem⟩
        have hT := Finset.mem_filter.mp hTmem
        have hTS : T ⊆ S := Finset.mem_powerset.mp hT.1
        have hTne : T.Nonempty := hT.2.1
        have hTout : ∀ u ∈ T, ∀ v ∈ S, D.adj u v → v ∈ T := hT.2.2
        by_cases hsink : ∃ s ∈ T, ∀ v ∈ S, ¬ D.adj s v
        · obtain ⟨s, hsT, hs_no⟩ := hsink
          let K₀ : Finset V := {s}
          let S' : Finset V := S \ D.closedIn K₀
          have hsS : s ∈ S := hTS hsT
          have hs_cl : s ∈ D.closedIn K₀ := D.subset_closedIn K₀ (Finset.mem_singleton_self s)
          have hlt : S'.card < n := by
            rw [← hcard]
            exact Finset.card_lt_card
              ⟨Finset.sdiff_subset, Finset.not_subset.mpr
                ⟨s, hsS, fun h => (Finset.mem_sdiff.mp h).2 hs_cl⟩⟩
          obtain ⟨K₁, hK₁S', hK₁ind, hK₁cov⟩ :=
            ih S'.card hlt S' rfl (Finset.sdiff_subset.trans hSH)
          refine ⟨K₀ ∪ K₁, Finset.union_subset (Finset.singleton_subset_iff.mpr hsS)
            (hK₁S'.trans Finset.sdiff_subset), fun u hu v hv hadj => ?_, fun u hu => ?_⟩
          · rcases Finset.mem_union.mp hu with hu0 | hu1 <;>
              rcases Finset.mem_union.mp hv with hv0 | hv1
            · simp only [K₀, Finset.mem_singleton] at hu0 hv0
              rw [hu0, hv0] at hadj; exact D.loopless s hadj
            · simp only [K₀, Finset.mem_singleton] at hu0
              rw [hu0] at hadj
              exact hs_no v (Finset.sdiff_subset (hK₁S' hv1)) hadj
            · exact (Finset.mem_sdiff.mp (hK₁S' hu1)).2
                ((D.mem_closedIn).2 (Or.inr ⟨v, hv0, hadj⟩))
            · exact hK₁ind u hu1 v hv1 hadj
          · by_cases hcl : u ∈ D.closedIn K₀
            · exact D.closedIn_mono Finset.subset_union_left hcl
            · exact D.closedIn_mono Finset.subset_union_right
                (hK₁cov (Finset.mem_sdiff.mpr ⟨hu, hcl⟩))
        · push Not at hsink
          obtain ⟨r, hrT⟩ := hTne
          have hreach_from : ∀ v ∈ T, ∃ l : ℕ, WalkIn D T r v l := by
            let R : Finset V := T.filter fun v => ∃ l : ℕ, WalkIn D T r v l
            have hR_ne : R.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hrT, 0, WalkIn.nil hrT⟩⟩
            have hR_mem : R ∈ outClosed := by
              refine Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hTS), hR_ne,
                  fun u hu v hvS hadj => ?_⟩
              have huF := Finset.mem_filter.mp hu
              obtain ⟨l, hw⟩ := huF.2
              have hvT : v ∈ T := hTout u huF.1 v hvS hadj
              exact Finset.mem_filter.mpr ⟨hvT, l + 1,
                walkIn_append hw (WalkIn.cons huF.1 hadj (WalkIn.nil hvT))⟩
            have hR_eq : R = T := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
              (hTmin R hR_mem)
            intro v hv
            have : v ∈ R := hR_eq ▸ hv
            exact (Finset.mem_filter.mp this).2
          have hreach_to : ∀ u ∈ T, ∃ l : ℕ, WalkIn D T u r l := by
            let B : Finset V := T.filter fun u => ¬ ∃ l : ℕ, WalkIn D T u r l
            by_contra hnoB
            push Not at hnoB
            obtain ⟨u₀, hu₀T, hu₀no⟩ := hnoB
            have hB_ne : B.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨hu₀T, fun ⟨l, hw⟩ => hu₀no l hw⟩⟩
            have hB_mem : B ∈ outClosed := by
              refine Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hTS), hB_ne,
                  fun u hu v hvS hadj => ?_⟩
              have huF := Finset.mem_filter.mp hu
              have hvT : v ∈ T := hTout u huF.1 v hvS hadj
              refine Finset.mem_filter.mpr ⟨hvT, fun ⟨l, hw⟩ => huF.2 ?_⟩
              exact ⟨l + 1, WalkIn.cons huF.1 hadj hw⟩
            have hB_lt : B.card < T.card := Finset.card_lt_card
              ⟨Finset.filter_subset _ _, Finset.not_subset.mpr
                ⟨r, hrT, fun hrB => (Finset.mem_filter.mp hrB).2 ⟨0, WalkIn.nil hrT⟩⟩⟩
            have := hTmin B hB_mem
            omega
          have hnoT : ∀ C : DirCycle D, C.verts ⊆ T → C.verts.card % 2 = 0 := fun C hCT =>
            hno C (hCT.trans (hTS.trans hSH))
          let evenVert : V → Prop := fun v => ∃ l : ℕ, l % 2 = 0 ∧ WalkIn D T r v l
          let K₀ : Finset V := T.filter evenVert
          have hr_K₀ : r ∈ K₀ := Finset.mem_filter.mpr ⟨hrT, 0, rfl, WalkIn.nil hrT⟩
          have hparity_unique : ∀ {v : V} {l₁ l₂ : ℕ},
              WalkIn D T r v l₁ → WalkIn D T r v l₂ → l₁ % 2 = l₂ % 2 := by
            intro v l₁ l₂ hw₁ hw₂
            have hvT : v ∈ T := walkIn_mem_right hw₁
            obtain ⟨lback, hback⟩ := hreach_to v hvT
            have h1 := no_odd_closed_walk_of_no_odd_cycle hnoT (l₁ + lback) r
              (walkIn_append hw₁ hback)
            have h2 := no_odd_closed_walk_of_no_odd_cycle hnoT (l₂ + lback) r
              (walkIn_append hw₂ hback)
            omega
          have hK₀_ind : D.IsIndep K₀ := by
            intro u hu v hv hadj
            have huF := Finset.mem_filter.mp hu
            have hvF := Finset.mem_filter.mp hv
            obtain ⟨l₁, hev1, hw1⟩ := huF.2
            obtain ⟨l₂, hev2, hw2⟩ := hvF.2
            have hpeq := hparity_unique
              (walkIn_append hw1 (WalkIn.cons huF.1 hadj (WalkIn.nil hvF.1))) hw2
            omega
          have hT_cov : T ⊆ D.closedIn K₀ := by
            intro u huT
            by_cases hu0 : evenVert u
            · exact D.subset_closedIn K₀ (Finset.mem_filter.mpr ⟨huT, hu0⟩)
            · obtain ⟨v, hvS, hadj⟩ := hsink u huT
              have hvT : v ∈ T := hTout u huT v hvS hadj
              obtain ⟨lu, hwu⟩ := hreach_from u huT
              have hu_odd : lu % 2 = 1 := by
                by_contra h
                exact hu0 ⟨lu, by omega, hwu⟩
              have hvK₀ : v ∈ K₀ := Finset.mem_filter.mpr
                ⟨hvT, lu + 1, by omega, walkIn_append hwu (WalkIn.cons huT hadj (WalkIn.nil hvT))⟩
              exact (D.mem_closedIn).2 (Or.inr ⟨v, hvK₀, hadj⟩)
          let S' : Finset V := S \ D.closedIn K₀
          have hlt : S'.card < n := by
            rw [← hcard]
            exact Finset.card_lt_card
              ⟨Finset.sdiff_subset, Finset.not_subset.mpr
                ⟨r, hTS hrT, fun h => (Finset.mem_sdiff.mp h).2 (D.subset_closedIn K₀ hr_K₀)⟩⟩
          obtain ⟨K₁, hK₁S', hK₁ind, hK₁cov⟩ :=
            ih S'.card hlt S' rfl (Finset.sdiff_subset.trans hSH)
          refine ⟨K₀ ∪ K₁, Finset.union_subset ((Finset.filter_subset _ _).trans hTS)
            (hK₁S'.trans Finset.sdiff_subset), fun u hu v hv hadj => ?_, fun u hu => ?_⟩
          · rcases Finset.mem_union.mp hu with hu0 | hu1 <;>
              rcases Finset.mem_union.mp hv with hv0 | hv1
            · exact hK₀_ind u hu0 v hv0 hadj
            · have hvS : v ∈ S := Finset.sdiff_subset (hK₁S' hv1)
              have hvT : v ∈ T := hTout u ((Finset.filter_subset _ _) hu0) v hvS hadj
              exact (Finset.mem_sdiff.mp (hK₁S' hv1)).2 (hT_cov hvT)
            · exact (Finset.mem_sdiff.mp (hK₁S' hu1)).2
                ((D.mem_closedIn).2 (Or.inr ⟨v, hv0, hadj⟩))
            · exact hK₁ind u hu1 v hv1 hadj
          · by_cases hcl : u ∈ D.closedIn K₀
            · exact D.closedIn_mono Finset.subset_union_left hcl
            · exact D.closedIn_mono Finset.subset_union_right
                (hK₁cov (Finset.mem_sdiff.mpr ⟨hu, hcl⟩))
  exact fun W hWH => hstrong W.card W rfl hWH

private lemma exists_quasiKernelOn_absorbing_kp {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {W H : Finset V} (hHW : H ⊆ W) (hH : D.IsKernelPerfect H) :
    ∃ Q : Finset V, D.IsQuasiKernelOn W Q ∧ H ⊆ D.closedIn Q := by
  let W₀ : Finset V := W \ D.closedIn H
  obtain ⟨R, hRsub, hRind, hRcov⟩ := D.exists_quasiKernelOn W₀
  let H' : Finset V := H \ D.closedIn R
  obtain ⟨K', hK'sub, hK'ind, hK'cov⟩ := hH H' Finset.sdiff_subset
  let Q : Finset V := K' ∪ R
  have hK'H : K' ⊆ H := hK'sub.trans Finset.sdiff_subset
  have hQsub : Q ⊆ W := Finset.union_subset (hK'H.trans hHW) (hRsub.trans Finset.sdiff_subset)
  have hQind : D.IsIndep Q := fun u hu v hv hadj => by
    rcases Finset.mem_union.mp hu with huK | huR <;>
      rcases Finset.mem_union.mp hv with hvK | hvR
    · exact hK'ind u huK v hvK hadj
    · exact (Finset.mem_sdiff.mp (hK'sub huK)).2 ((D.mem_closedIn).2 (Or.inr ⟨v, hvR, hadj⟩))
    · exact (Finset.mem_sdiff.mp (hRsub huR)).2 ((D.mem_closedIn).2 (Or.inr ⟨v, hK'H hvK, hadj⟩))
    · exact hRind u huR v hvR hadj
  have hHQ : H ⊆ D.closedIn Q := fun h hh => by
    by_cases hR : h ∈ D.closedIn R
    · exact D.closedIn_mono Finset.subset_union_right hR
    · exact D.closedIn_mono Finset.subset_union_left (hK'cov (Finset.mem_sdiff.mpr ⟨hh, hR⟩))
  refine ⟨Q, ⟨hQsub, hQind, fun w hw => ?_⟩, hHQ⟩
  by_cases hwH : w ∈ D.closedIn H
  · rcases (D.mem_closedIn).1 hwH with hw_in | ⟨h, hh, hwh⟩
    · have hwclQ : w ∈ D.closedInOn W Q := Finset.mem_inter.mpr ⟨hw, hHQ hw_in⟩
      exact Finset.mem_inter.mpr ⟨hw, D.subset_closedIn _ hwclQ⟩
    · have hhclQ : h ∈ D.closedInOn W Q := Finset.mem_inter.mpr ⟨hHW hh, hHQ hh⟩
      exact Finset.mem_inter.mpr ⟨hw, (D.mem_closedIn).2 (Or.inr ⟨h, hhclQ, hwh⟩)⟩
  · have hw0 : w ∈ W₀ := Finset.mem_sdiff.mpr ⟨hw, hwH⟩
    have hw2 := hRcov hw0
    have hsub : D.closedInOn W₀ R ⊆ D.closedInOn W Q := fun x hx =>
      Finset.mem_inter.mpr ⟨Finset.sdiff_subset (Finset.mem_inter.mp hx).1,
        D.closedIn_mono Finset.subset_union_right (Finset.mem_inter.mp hx).2⟩
    have hsub2 : D.closedInOn W₀ (D.closedInOn W₀ R) ⊆ D.closedInOn W (D.closedInOn W Q) :=
      fun x hx => Finset.mem_inter.mpr ⟨Finset.sdiff_subset (Finset.mem_inter.mp hx).1,
        D.closedIn_mono hsub (Finset.mem_inter.mp hx).2⟩
    exact hsub2 hw2

private lemma isKernelPerfect_union_oneWay {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {A B : Finset V}
    (hA : D.IsKernelPerfect A) (hB : D.IsKernelPerfect B)
    (hway : (∀ b ∈ B, ∀ a ∈ A, ¬ D.adj b a) ∨ (∀ a ∈ A, ∀ b ∈ B, ¬ D.adj a b)) :
    D.IsKernelPerfect (A ∪ B) := by
  intro S hS
  rcases hway with hBA | hAB
  · obtain ⟨KB, hKBsub, hKBind, hKBcov⟩ := hB (S ∩ B) Finset.inter_subset_right
    let SA := (S ∩ A) \ D.closedIn KB
    obtain ⟨KA, hKAsub, hKAind, hKAcov⟩ :=
      hA SA (Finset.sdiff_subset.trans Finset.inter_subset_right)
    refine ⟨KA ∪ KB, Finset.union_subset
      ((hKAsub.trans Finset.sdiff_subset).trans Finset.inter_subset_left)
      (hKBsub.trans Finset.inter_subset_left), fun u hu v hv hadj => ?_, fun u hu => ?_⟩
    · rcases Finset.mem_union.mp hu with huA | huB <;>
        rcases Finset.mem_union.mp hv with hvA | hvB
      · exact hKAind u huA v hvA hadj
      · exact (Finset.mem_sdiff.mp (hKAsub huA)).2 ((D.mem_closedIn).2 (Or.inr ⟨v, hvB, hadj⟩))
      · exact hBA u (Finset.inter_subset_right (hKBsub huB)) v
          (Finset.inter_subset_right (Finset.sdiff_subset (hKAsub hvA))) hadj
      · exact hKBind u huB v hvB hadj
    · rcases Finset.mem_union.mp (hS hu) with huA | huB
      · by_cases hcl : u ∈ D.closedIn KB
        · exact D.closedIn_mono Finset.subset_union_right hcl
        · exact D.closedIn_mono Finset.subset_union_left
            (hKAcov (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hu, huA⟩, hcl⟩))
      · exact D.closedIn_mono Finset.subset_union_right (hKBcov (Finset.mem_inter.mpr ⟨hu, huB⟩))
  · obtain ⟨KA, hKAsub, hKAind, hKAcov⟩ := hA (S ∩ A) Finset.inter_subset_right
    let SB := (S ∩ B) \ D.closedIn KA
    obtain ⟨KB, hKBsub, hKBind, hKBcov⟩ :=
      hB SB (Finset.sdiff_subset.trans Finset.inter_subset_right)
    refine ⟨KA ∪ KB, Finset.union_subset (hKAsub.trans Finset.inter_subset_left)
      ((hKBsub.trans Finset.sdiff_subset).trans Finset.inter_subset_left),
      fun u hu v hv hadj => ?_, fun u hu => ?_⟩
    · rcases Finset.mem_union.mp hu with huA | huB <;>
        rcases Finset.mem_union.mp hv with hvA | hvB
      · exact hKAind u huA v hvA hadj
      · exact hAB u (Finset.inter_subset_right (hKAsub huA)) v
          (Finset.inter_subset_right (Finset.sdiff_subset (hKBsub hvB))) hadj
      · exact (Finset.mem_sdiff.mp (hKBsub huB)).2 ((D.mem_closedIn).2 (Or.inr ⟨v, hvA, hadj⟩))
      · exact hKBind u huB v hvB hadj
    · rcases Finset.mem_union.mp (hS hu) with huA | huB
      · exact D.closedIn_mono Finset.subset_union_left (hKAcov (Finset.mem_inter.mpr ⟨hu, huA⟩))
      · by_cases hcl : u ∈ D.closedIn KA
        · exact D.closedIn_mono Finset.subset_union_left hcl
        · exact D.closedIn_mono Finset.subset_union_right
            (hKBcov (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hu, huB⟩, hcl⟩))

private lemma two_kp_hasCovGe_half {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K₁ K₂ : Finset V}
    (hcov : K₁ ∪ K₂ = Finset.univ) (hK₁ : D.IsKernelPerfect K₁) (hK₂ : D.IsKernelPerfect K₂) :
    D.HasCovGe (1 / 2 : ℝ) := by
  intro w hw
  obtain ⟨Q₁, hQ₁_on, hK₁Q₁⟩ := exists_quasiKernelOn_absorbing_kp (Finset.subset_univ K₁) hK₁
  obtain ⟨Q₂, hQ₂_on, hK₂Q₂⟩ := exists_quasiKernelOn_absorbing_kp (Finset.subset_univ K₂) hK₂
  have hQ₁ : D.IsQuasiKernel Q₁ := (D.isQuasiKernel_iff_on_univ).mpr hQ₁_on
  have hQ₂ : D.IsQuasiKernel Q₂ := (D.isQuasiKernel_iff_on_univ).mpr hQ₂_on
  have hsum_ge : ∑ v : V, w v ≤
      ∑ v ∈ D.closedIn Q₁, w v + ∑ v ∈ D.closedIn Q₂, w v := by
    have h1 : ∑ v ∈ K₁, w v ≤ ∑ v ∈ D.closedIn Q₁, w v :=
      Finset.sum_le_sum_of_subset_of_nonneg hK₁Q₁ fun v _ _ => hw v
    have h2 : ∑ v ∈ K₂, w v ≤ ∑ v ∈ D.closedIn Q₂, w v :=
      Finset.sum_le_sum_of_subset_of_nonneg hK₂Q₂ fun v _ _ => hw v
    have hK2' : ∑ v ∈ K₂ \ K₁, w v ≤ ∑ v ∈ K₂, w v :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ => hw v
    have hu : ∑ v : V, w v ≤ ∑ v ∈ K₁, w v + ∑ v ∈ K₂, w v := by
      calc ∑ v : V, w v = ∑ v ∈ K₁ ∪ K₂, w v := by rw [hcov]
        _ = ∑ v ∈ K₁ ∪ (K₂ \ K₁), w v := by rw [Finset.union_sdiff_self_eq_union]
        _ = ∑ v ∈ K₁, w v + ∑ v ∈ K₂ \ K₁, w v :=
          Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1)
        _ ≤ ∑ v ∈ K₁, w v + ∑ v ∈ K₂, w v := by linarith
    linarith
  by_cases hcmp : ∑ v ∈ D.closedIn Q₁, w v ≤ ∑ v ∈ D.closedIn Q₂, w v
  · exact ⟨Q₂, hQ₂, by linarith⟩
  · exact ⟨Q₁, hQ₁, by linarith⟩

private lemma pairUpdate_prod_linear {V : Type*} [DecidableEq V]
    (x : V → ℝ) (t : ℝ) (va vb : V) (hne : va ≠ vb) (S : Finset V)
    (hnot : ¬ (va ∈ S ∧ vb ∈ S)) :
    let x1 : V → ℝ := fun u => if u = va then 1 else if u = vb then 0 else x u
    let x0 : V → ℝ := fun u => if u = va then 0 else if u = vb then 1 else x u
    let xt : V → ℝ := fun u => if u = va then t else if u = vb then 1 - t else x u
    (∏ u ∈ S, xt u = t * ∏ u ∈ S, x1 u + (1 - t) * ∏ u ∈ S, x0 u) ∧
    (∏ u ∈ S, (1 - xt u) = t * ∏ u ∈ S, (1 - x1 u) + (1 - t) * ∏ u ∈ S, (1 - x0 u)) := by
  intro x1 x0 xt
  constructor
  · by_cases haS : va ∈ S
    · have hbS : vb ∉ S := fun hb => hnot ⟨haS, hb⟩
      have hcongr : ∀ (g : V → ℝ), (∀ u ∈ S.erase va, g u = x u) →
          ∏ u ∈ S, g u = g va * ∏ u ∈ S.erase va, x u := fun g hg => by
        rw [← Finset.mul_prod_erase S g haS]
        congr 1
        exact Finset.prod_congr rfl hg
      rw [hcongr xt fun u hu => by
          have hne_a := Finset.ne_of_mem_erase hu
          have hne_b : u ≠ vb := fun h => hbS (h ▸ Finset.mem_of_mem_erase hu)
          simp [xt, hne_a, hne_b]]
      rw [hcongr x1 fun u hu => by
          have hne_a := Finset.ne_of_mem_erase hu
          have hne_b : u ≠ vb := fun h => hbS (h ▸ Finset.mem_of_mem_erase hu)
          simp [x1, hne_a, hne_b]]
      rw [hcongr x0 fun u hu => by
          have hne_a := Finset.ne_of_mem_erase hu
          have hne_b : u ≠ vb := fun h => hbS (h ▸ Finset.mem_of_mem_erase hu)
          simp [x0, hne_a, hne_b]]
      simp [xt, x1, x0]
    · by_cases hbS : vb ∈ S
      · have hcongr : ∀ (g : V → ℝ), (∀ u ∈ S.erase vb, g u = x u) →
            ∏ u ∈ S, g u = g vb * ∏ u ∈ S.erase vb, x u := fun g hg => by
          rw [← Finset.mul_prod_erase S g hbS]
          congr 1
          exact Finset.prod_congr rfl hg
        rw [hcongr xt fun u hu => by
            have hne_b := Finset.ne_of_mem_erase hu
            have hne_a : u ≠ va := fun h => haS (h ▸ Finset.mem_of_mem_erase hu)
            simp [xt, hne_a, hne_b]]
        rw [hcongr x1 fun u hu => by
            have hne_b := Finset.ne_of_mem_erase hu
            have hne_a : u ≠ va := fun h => haS (h ▸ Finset.mem_of_mem_erase hu)
            simp [x1, hne_a, hne_b]]
        rw [hcongr x0 fun u hu => by
            have hne_b := Finset.ne_of_mem_erase hu
            have hne_a : u ≠ va := fun h => haS (h ▸ Finset.mem_of_mem_erase hu)
            simp [x0, hne_a, hne_b]]
        simp [xt, x1, x0, hne.symm]
      · have heq : ∀ (g : V → ℝ), (∀ u ∈ S, g u = x u) → ∏ u ∈ S, g u = ∏ u ∈ S, x u :=
          fun g hg => Finset.prod_congr rfl hg
        rw [heq xt fun u hu => by
            have h1 : u ≠ va := fun h => haS (h ▸ hu)
            have h2 : u ≠ vb := fun h => hbS (h ▸ hu)
            simp [xt, h1, h2]]
        rw [heq x1 fun u hu => by
            have h1 : u ≠ va := fun h => haS (h ▸ hu)
            have h2 : u ≠ vb := fun h => hbS (h ▸ hu)
            simp [x1, h1, h2]]
        rw [heq x0 fun u hu => by
            have h1 : u ≠ va := fun h => haS (h ▸ hu)
            have h2 : u ≠ vb := fun h => hbS (h ▸ hu)
            simp [x0, h1, h2]]
        ring
  · by_cases haS : va ∈ S
    · have hbS : vb ∉ S := fun hb => hnot ⟨haS, hb⟩
      have hcongr : ∀ (g : V → ℝ), (∀ u ∈ S.erase va, 1 - g u = 1 - x u) →
          ∏ u ∈ S, (1 - g u) = (1 - g va) * ∏ u ∈ S.erase va, (1 - x u) := fun g hg => by
        rw [← Finset.mul_prod_erase S (fun u => 1 - g u) haS]
        congr 1
        exact Finset.prod_congr rfl hg
      rw [hcongr xt fun u hu => by
          have hne_a := Finset.ne_of_mem_erase hu
          have hne_b : u ≠ vb := fun h => hbS (h ▸ Finset.mem_of_mem_erase hu)
          simp [xt, hne_a, hne_b]]
      rw [hcongr x1 fun u hu => by
          have hne_a := Finset.ne_of_mem_erase hu
          have hne_b : u ≠ vb := fun h => hbS (h ▸ Finset.mem_of_mem_erase hu)
          simp [x1, hne_a, hne_b]]
      rw [hcongr x0 fun u hu => by
          have hne_a := Finset.ne_of_mem_erase hu
          have hne_b : u ≠ vb := fun h => hbS (h ▸ Finset.mem_of_mem_erase hu)
          simp [x0, hne_a, hne_b]]
      simp [xt, x1, x0]
    · by_cases hbS : vb ∈ S
      · have hcongr : ∀ (g : V → ℝ), (∀ u ∈ S.erase vb, 1 - g u = 1 - x u) →
            ∏ u ∈ S, (1 - g u) = (1 - g vb) * ∏ u ∈ S.erase vb, (1 - x u) := fun g hg => by
          rw [← Finset.mul_prod_erase S (fun u => 1 - g u) hbS]
          congr 1
          exact Finset.prod_congr rfl hg
        rw [hcongr xt fun u hu => by
            have hne_b := Finset.ne_of_mem_erase hu
            have hne_a : u ≠ va := fun h => haS (h ▸ Finset.mem_of_mem_erase hu)
            simp [xt, hne_a, hne_b]]
        rw [hcongr x1 fun u hu => by
            have hne_b := Finset.ne_of_mem_erase hu
            have hne_a : u ≠ va := fun h => haS (h ▸ Finset.mem_of_mem_erase hu)
            simp [x1, hne_a, hne_b]]
        rw [hcongr x0 fun u hu => by
            have hne_b := Finset.ne_of_mem_erase hu
            have hne_a : u ≠ va := fun h => haS (h ▸ Finset.mem_of_mem_erase hu)
            simp [x0, hne_a, hne_b]]
        simp [xt, x1, x0, hne.symm]
      · have heq : ∀ (g : V → ℝ), (∀ u ∈ S, 1 - g u = 1 - x u) →
            ∏ u ∈ S, (1 - g u) = ∏ u ∈ S, (1 - x u) :=
          fun g hg => Finset.prod_congr rfl hg
        rw [heq xt fun u hu => by
            have h1 : u ≠ va := fun h => haS (h ▸ hu)
            have h2 : u ≠ vb := fun h => hbS (h ▸ hu)
            simp [xt, h1, h2]]
        rw [heq x1 fun u hu => by
            have h1 : u ≠ va := fun h => haS (h ▸ hu)
            have h2 : u ≠ vb := fun h => hbS (h ▸ hu)
            simp [x1, h1, h2]]
        rw [heq x0 fun u hu => by
            have h1 : u ≠ va := fun h => haS (h ▸ hu)
            have h2 : u ≠ vb := fun h => hbS (h ▸ hu)
            simp [x0, h1, h2]]
        ring

private lemma singleUpdate_prod_linear {V : Type*} [DecidableEq V]
    (x : V → ℝ) (t : ℝ) (v : V) (S : Finset V) :
    let x1 : V → ℝ := fun u => if u = v then 1 else x u
    let x0 : V → ℝ := fun u => if u = v then 0 else x u
    let xt : V → ℝ := fun u => if u = v then t else x u
    (∏ u ∈ S, xt u = t * ∏ u ∈ S, x1 u + (1 - t) * ∏ u ∈ S, x0 u) ∧
    (∏ u ∈ S, (1 - xt u) = t * ∏ u ∈ S, (1 - x1 u) + (1 - t) * ∏ u ∈ S, (1 - x0 u)) := by
  intro x1 x0 xt
  constructor
  · by_cases hvS : v ∈ S
    · have hcongr : ∀ (g : V → ℝ), (∀ u ∈ S.erase v, g u = x u) →
          ∏ u ∈ S, g u = g v * ∏ u ∈ S.erase v, x u := fun g hg => by
        rw [← Finset.mul_prod_erase S g hvS]
        congr 1
        exact Finset.prod_congr rfl hg
      rw [hcongr xt fun u hu => by simp [xt, Finset.ne_of_mem_erase hu]]
      rw [hcongr x1 fun u hu => by simp [x1, Finset.ne_of_mem_erase hu]]
      rw [hcongr x0 fun u hu => by simp [x0, Finset.ne_of_mem_erase hu]]
      simp [xt, x1, x0]
    · have heq : ∀ (g : V → ℝ), (∀ u ∈ S, g u = x u) → ∏ u ∈ S, g u = ∏ u ∈ S, x u :=
        fun g hg => Finset.prod_congr rfl hg
      rw [heq xt fun u hu => by have hne : u ≠ v := fun h => hvS (h ▸ hu); simp [xt, hne]]
      rw [heq x1 fun u hu => by have hne : u ≠ v := fun h => hvS (h ▸ hu); simp [x1, hne]]
      rw [heq x0 fun u hu => by have hne : u ≠ v := fun h => hvS (h ▸ hu); simp [x0, hne]]
      ring
  · by_cases hvS : v ∈ S
    · have hcongr : ∀ (g : V → ℝ), (∀ u ∈ S.erase v, 1 - g u = 1 - x u) →
          ∏ u ∈ S, (1 - g u) = (1 - g v) * ∏ u ∈ S.erase v, (1 - x u) := fun g hg => by
        rw [← Finset.mul_prod_erase S (fun u => 1 - g u) hvS]
        congr 1
        exact Finset.prod_congr rfl hg
      rw [hcongr xt fun u hu => by simp [xt, Finset.ne_of_mem_erase hu]]
      rw [hcongr x1 fun u hu => by simp [x1, Finset.ne_of_mem_erase hu]]
      rw [hcongr x0 fun u hu => by simp [x0, Finset.ne_of_mem_erase hu]]
      simp [xt, x1, x0]
    · have heq : ∀ (g : V → ℝ), (∀ u ∈ S, 1 - g u = 1 - x u) →
          ∏ u ∈ S, (1 - g u) = ∏ u ∈ S, (1 - x u) :=
        fun g hg => Finset.prod_congr rfl hg
      rw [heq xt fun u hu => by have hne : u ≠ v := fun h => hvS (h ▸ hu); simp [xt, hne]]
      rw [heq x1 fun u hu => by have hne : u ≠ v := fun h => hvS (h ▸ hu); simp [x1, hne]]
      rw [heq x0 fun u hu => by have hne : u ≠ v := fun h => hvS (h ▸ hu); simp [x0, hne]]
      ring

private lemma pairBase_pipage_partition {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (H : Finset V) (M : Finset (V × V)) (hM : IsPairMatching H M)
    (hkraft : (∑ S ∈ uncoveredOddCycles D H M, ((1 / 2 : ℝ) ^ (S.card - 1))) < 1) :
    ∃ K₁ K₂ : Finset V, Disjoint K₁ K₂ ∧ K₁ ∪ K₂ = H ∧
      D.IsKernelPerfect K₁ ∧ D.IsKernelPerfect K₂ := by
  classical
  let 𝒰 := uncoveredOddCycles D H M
  let Φ : (V → ℝ) → ℝ := fun x =>
    ∑ S ∈ 𝒰, (∏ u ∈ S, x u + ∏ u ∈ S, (1 - x u))
  have hΦ_init : Φ (fun _ => (1 / 2 : ℝ)) < 1 := by
    refine lt_of_le_of_lt (le_of_eq ?_) hkraft
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSodd : S.card % 2 = 1 := (Finset.mem_filter.mp hS).2.1
    have hpos : 1 ≤ S.card := by omega
    have heq : (∏ _u ∈ S, (1 / 2 : ℝ)) + (∏ _u ∈ S, (1 - (1 / 2 : ℝ))) =
        (1 / 2 : ℝ) ^ (S.card - 1) := by
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      simp only [Finset.prod_const, h12]
      calc (1 / 2 : ℝ) ^ S.card + (1 / 2 : ℝ) ^ S.card
          = 2 * ((1 / 2 : ℝ) ^ (S.card - 1 + 1)) := by
            rw [Nat.sub_add_cancel hpos]; ring
        _ = (1 / 2 : ℝ) ^ (S.card - 1) := by rw [pow_succ']; ring
    simpa using heq
  have hround : ∀ (n : ℕ) (x : V → ℝ),
      (∀ v ∈ H, 0 ≤ x v ∧ x v ≤ 1) →
      (∀ p ∈ M, x p.1 + x p.2 = 1) →
      Φ x < 1 →
      (H.filter fun v => x v ≠ 0 ∧ x v ≠ 1).card ≤ n →
      ∃ z : V → ℝ, (∀ v ∈ H, z v = 0 ∨ z v = 1) ∧
        (∀ p ∈ M, z p.1 + z p.2 = 1) ∧ Φ z < 1 := by
    intro n
    induction n with
    | zero =>
      intro x hx01 hxp hΦx hcard
      have hemp : (H.filter fun v => x v ≠ 0 ∧ x v ≠ 1) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      refine ⟨x, fun v hv => ?_, hxp, hΦx⟩
      by_contra hno
      have hmem : v ∈ H.filter fun v => x v ≠ 0 ∧ x v ≠ 1 :=
        Finset.mem_filter.mpr ⟨hv, fun h0 => hno (Or.inl h0), fun h1 => hno (Or.inr h1)⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    | succ n ih =>
      intro x hx01 hxp hΦx hcard
      let frac := H.filter fun v => x v ≠ 0 ∧ x v ≠ 1
      by_cases hfe : frac = ∅
      · refine ⟨x, fun v hv => ?_, hxp, hΦx⟩
        by_contra hno
        have hmem : v ∈ frac :=
          Finset.mem_filter.mpr ⟨hv, fun h0 => hno (Or.inl h0), fun h1 => hno (Or.inr h1)⟩
        rw [hfe] at hmem
        exact Finset.notMem_empty _ hmem
      · obtain ⟨v, hv_frac⟩ := Finset.nonempty_iff_ne_empty.mpr hfe
        have hvF := Finset.mem_filter.mp hv_frac
        have hvH := hvF.1
        have hv01 := hvF.2
        by_cases hmatch : ∃ p ∈ M, v = p.1 ∨ v = p.2
        · obtain ⟨p, hpM, hvp⟩ := hmatch
          have hpa := (hM.1 p hpM).1
          have hpb := (hM.1 p hpM).2.1
          have hpne := (hM.1 p hpM).2.2
          have hsum1 := hxp p hpM
          let x1 : V → ℝ := fun u => if u = p.1 then 1 else if u = p.2 then 0 else x u
          let x0 : V → ℝ := fun u => if u = p.1 then 0 else if u = p.2 then 1 else x u
          have hx_eq : x = fun u =>
              if u = p.1 then x p.1 else if u = p.2 then 1 - x p.1 else x u := by
            ext u
            by_cases h1 : u = p.1
            · subst h1; simp
            · by_cases h2 : u = p.2
              · subst h2; simp [h1]; linarith
              · simp [h1, h2]
          have haff : Φ x = x p.1 * Φ x1 + (1 - x p.1) * Φ x0 := by
            have hconv : ∀ S ∈ 𝒰,
                (∏ u ∈ S, x u + ∏ u ∈ S, (1 - x u)) =
                  x p.1 * (∏ u ∈ S, x1 u + ∏ u ∈ S, (1 - x1 u)) +
                  (1 - x p.1) * (∏ u ∈ S, x0 u + ∏ u ∈ S, (1 - x0 u)) := by
              intro S hS
              have hnot : ¬ (p.1 ∈ S ∧ p.2 ∈ S) :=
                fun h => (Finset.mem_filter.mp hS).2.2.2 ⟨p, hpM, h⟩
              have hlin := pairUpdate_prod_linear x (x p.1) p.1 p.2 hpne S hnot
              dsimp only at hlin
              have h1 := hlin.1
              have h2 := hlin.2
              have hxt1 :
                  (∏ u ∈ S,
                    (if u = p.1 then x p.1 else if u = p.2 then 1 - x p.1 else x u)) =
                  ∏ u ∈ S, x u := Finset.prod_congr rfl fun u _ => by
                conv_rhs => rw [hx_eq]
              have hxt2 :
                  (∏ u ∈ S,
                    (1 - if u = p.1 then x p.1 else if u = p.2 then 1 - x p.1 else x u)) =
                  ∏ u ∈ S, (1 - x u) := Finset.prod_congr rfl fun u _ => by
                conv_rhs => rw [hx_eq]
              rw [hxt1] at h1
              rw [hxt2] at h2
              linarith
            calc Φ x = ∑ S ∈ 𝒰, (x p.1 * (∏ u ∈ S, x1 u + ∏ u ∈ S, (1 - x1 u)) +
                    (1 - x p.1) * (∏ u ∈ S, x0 u + ∏ u ∈ S, (1 - x0 u))) :=
                  Finset.sum_congr rfl hconv
              _ = x p.1 * Φ x1 + (1 - x p.1) * Φ x0 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have hmin : min (Φ x1) (Φ x0) ≤ Φ x := by
            have ht0 : 0 ≤ x p.1 := (hx01 p.1 hpa).1
            have ht1 : x p.1 ≤ 1 := (hx01 p.1 hpa).2
            rw [haff]
            have h1 : x p.1 * min (Φ x1) (Φ x0) ≤ x p.1 * Φ x1 :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) ht0
            have h2 : (1 - x p.1) * min (Φ x1) (Φ x0) ≤ (1 - x p.1) * Φ x0 :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
            linarith
          have hp1_frac : x p.1 ≠ 0 ∧ x p.1 ≠ 1 := by
            rcases hvp with rfl | rfl
            · exact hv01
            · exact ⟨fun h => hv01.2 (by linarith), fun h => hv01.1 (by linarith)⟩
          have hp1_mem : p.1 ∈ frac := Finset.mem_filter.mpr ⟨hpa, hp1_frac⟩
          have hstep_ok : ∀ (y : V → ℝ), (y = x1 ∨ y = x0) →
              (∀ u ∈ H, 0 ≤ y u ∧ y u ≤ 1) ∧
              (∀ q ∈ M, y q.1 + y q.2 = 1) ∧
              (H.filter fun u => y u ≠ 0 ∧ y u ≠ 1).card ≤ n := by
            intro y hy
            refine ⟨fun u hu => ?_, fun q hq => ?_, ?_⟩
            · rcases hy with rfl | rfl <;> by_cases h1 : u = p.1 <;> by_cases h2 : u = p.2 <;>
                simp [x1, x0, h1, h2, hpne.symm, hx01 u hu]
            · by_cases hqp : q = p
              · subst hqp; rcases hy with rfl | rfl <;> simp [x1, x0, hpne.symm]
              · have hdisj := hM.2 q hq p hpM hqp
                have hq1_ne : q.1 ≠ p.1 ∧ q.1 ≠ p.2 := ⟨
                  fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _)
                    (by rw [h]; exact Finset.mem_insert_self _ _),
                  fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _)
                    (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
                have hq2_ne : q.2 ≠ p.1 ∧ q.2 ≠ p.2 := ⟨
                  fun h => Finset.disjoint_left.mp hdisj
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                    (by rw [h]; exact Finset.mem_insert_self _ _),
                  fun h => Finset.disjoint_left.mp hdisj
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                    (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
                rcases hy with rfl | rfl <;>
                  simp [x1, x0, hq1_ne.1, hq1_ne.2, hq2_ne.1, hq2_ne.2, hxp q hq]
            · have hsub : (H.filter fun u => y u ≠ 0 ∧ y u ≠ 1) ⊆ frac.erase p.1 := by
                intro u hu
                have huF := Finset.mem_filter.mp hu
                refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_filter.mpr ⟨huF.1, ?_⟩⟩
                · subst heq
                  rcases hy with rfl | rfl <;> simp [x1, x0] at huF
                · by_cases h1 : u = p.1
                  · subst h1; rcases hy with rfl | rfl <;> simp [x1, x0] at huF
                  · by_cases h2 : u = p.2
                    · subst h2; rcases hy with rfl | rfl <;> simp [x1, x0, hpne.symm] at huF
                    · rcases hy with rfl | rfl <;> simpa [x1, x0, h1, h2] using huF.2
              have hlt1 : (H.filter fun u => y u ≠ 0 ∧ y u ≠ 1).card ≤ frac.card - 1 :=
                (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hp1_mem)
              have hpos_frac : 1 ≤ frac.card := Finset.card_pos.mpr ⟨v, hv_frac⟩
              have hfr_le : frac.card ≤ n + 1 := hcard
              omega
          by_cases hcmp : Φ x1 ≤ Φ x0
          · have hΦ1 : Φ x1 < 1 := (min_eq_left hcmp ▸ hmin).trans_lt hΦx
            obtain ⟨hy1, hy2, hy3⟩ := hstep_ok x1 (Or.inl rfl)
            exact ih x1 hy1 hy2 hΦ1 hy3
          · have hΦ0 : Φ x0 < 1 := (min_eq_right (le_of_not_ge hcmp) ▸ hmin).trans_lt hΦx
            obtain ⟨hy1, hy2, hy3⟩ := hstep_ok x0 (Or.inr rfl)
            exact ih x0 hy1 hy2 hΦ0 hy3
        · push Not at hmatch
          let x1 : V → ℝ := fun u => if u = v then 1 else x u
          let x0 : V → ℝ := fun u => if u = v then 0 else x u
          have hx_eq : x = fun u => if u = v then x v else x u := by
            ext u; by_cases h : u = v <;> simp [h]
          have haff : Φ x = x v * Φ x1 + (1 - x v) * Φ x0 := by
            have hconv : ∀ S ∈ 𝒰,
                (∏ u ∈ S, x u + ∏ u ∈ S, (1 - x u)) =
                  x v * (∏ u ∈ S, x1 u + ∏ u ∈ S, (1 - x1 u)) +
                  (1 - x v) * (∏ u ∈ S, x0 u + ∏ u ∈ S, (1 - x0 u)) := by
              intro S _
              have hlin := singleUpdate_prod_linear x (x v) v S
              dsimp only at hlin
              have h1 := hlin.1
              have h2 := hlin.2
              have hxt1 : (∏ u ∈ S, (if u = v then x v else x u)) = ∏ u ∈ S, x u :=
                Finset.prod_congr rfl fun u _ => by conv_rhs => rw [hx_eq]
              have hxt2 : (∏ u ∈ S, (1 - if u = v then x v else x u)) = ∏ u ∈ S, (1 - x u) :=
                Finset.prod_congr rfl fun u _ => by conv_rhs => rw [hx_eq]
              rw [hxt1] at h1
              rw [hxt2] at h2
              linarith
            calc Φ x = ∑ S ∈ 𝒰, (x v * (∏ u ∈ S, x1 u + ∏ u ∈ S, (1 - x1 u)) +
                    (1 - x v) * (∏ u ∈ S, x0 u + ∏ u ∈ S, (1 - x0 u))) := Finset.sum_congr rfl hconv
              _ = x v * Φ x1 + (1 - x v) * Φ x0 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have hmin : min (Φ x1) (Φ x0) ≤ Φ x := by
            have ht0 : 0 ≤ x v := (hx01 v hvH).1
            have ht1 : x v ≤ 1 := (hx01 v hvH).2
            rw [haff]
            have h1 : x v * min (Φ x1) (Φ x0) ≤ x v * Φ x1 :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) ht0
            have h2 : (1 - x v) * min (Φ x1) (Φ x0) ≤ (1 - x v) * Φ x0 :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
            linarith
          have hstep_ok : ∀ (y : V → ℝ), (y = x1 ∨ y = x0) →
              (∀ u ∈ H, 0 ≤ y u ∧ y u ≤ 1) ∧
              (∀ q ∈ M, y q.1 + y q.2 = 1) ∧
              (H.filter fun u => y u ≠ 0 ∧ y u ≠ 1).card ≤ n := by
            intro y hy
            refine ⟨fun u hu => ?_, fun q hq => ?_, ?_⟩
            · rcases hy with rfl | rfl <;> by_cases h : u = v <;> simp [x1, x0, h, hx01 u hu]
            · have hq1 := (hmatch q hq).1
              have hq2 := (hmatch q hq).2
              rcases hy with rfl | rfl <;> simp [x1, x0, hq1.symm, hq2.symm, hxp q hq]
            · have hsub : (H.filter fun u => y u ≠ 0 ∧ y u ≠ 1) ⊆ frac.erase v := by
                intro u hu
                have huF := Finset.mem_filter.mp hu
                refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_filter.mpr ⟨huF.1, ?_⟩⟩
                · subst heq; rcases hy with rfl | rfl <;> simp [x1, x0] at huF
                · by_cases h : u = v
                  · subst h; rcases hy with rfl | rfl <;> simp [x1, x0] at huF
                  · rcases hy with rfl | rfl <;> simpa [x1, x0, h] using huF.2
              have hlt1 : (H.filter fun u => y u ≠ 0 ∧ y u ≠ 1).card ≤ frac.card - 1 :=
                (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hv_frac)
              have hpos_frac : 1 ≤ frac.card := Finset.card_pos.mpr ⟨v, hv_frac⟩
              have hfr_le : frac.card ≤ n + 1 := hcard
              omega
          by_cases hcmp : Φ x1 ≤ Φ x0
          · have hΦ1 : Φ x1 < 1 := (min_eq_left hcmp ▸ hmin).trans_lt hΦx
            obtain ⟨hy1, hy2, hy3⟩ := hstep_ok x1 (Or.inl rfl)
            exact ih x1 hy1 hy2 hΦ1 hy3
          · have hΦ0 : Φ x0 < 1 := (min_eq_right (le_of_not_ge hcmp) ▸ hmin).trans_lt hΦx
            obtain ⟨hy1, hy2, hy3⟩ := hstep_ok x0 (Or.inr rfl)
            exact ih x0 hy1 hy2 hΦ0 hy3
  obtain ⟨z, hz01, hzp, hzΦ⟩ := hround H.card (fun _ => (1 / 2 : ℝ))
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) hΦ_init (Finset.card_filter_le _ _)
  let K₁ : Finset V := H.filter fun v => z v = 1
  let K₂ : Finset V := H.filter fun v => z v = 0
  have hdisj : Disjoint K₁ K₂ := Finset.disjoint_left.mpr fun v h1 h2 => by
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    linarith
  have hunion : K₁ ∪ K₂ = H := by
    ext v
    simp only [K₁, K₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases hz01 v hv with h0 | h1
      · exact Or.inr ⟨hv, h0⟩
      · exact Or.inl ⟨hv, h1⟩
  have hno_odd_in : ∀ K : Finset V, (K = K₁ ∨ K = K₂) →
      ∀ C : DirCycle D, C.verts ⊆ K → C.verts.card % 2 = 0 := by
    intro K hK C hCK
    by_contra hodd
    have hCodd : C.verts.card % 2 = 1 := by omega
    have hCH : C.verts ⊆ H :=
      hCK.trans (by rcases hK with rfl | rfl <;> exact Finset.filter_subset _ _)
    have hnot_cov : ¬ ∃ p ∈ M, p.1 ∈ C.verts ∧ p.2 ∈ C.verts := by
      rintro ⟨p, hpM, h1, h2⟩
      have hsum := hzp p hpM
      rcases hK with rfl | rfl
      · have z1 := (Finset.mem_filter.mp (hCK h1)).2
        have z2 := (Finset.mem_filter.mp (hCK h2)).2
        linarith
      · have z1 := (Finset.mem_filter.mp (hCK h1)).2
        have z2 := (Finset.mem_filter.mp (hCK h2)).2
        linarith
    have hCmem : C.verts ∈ 𝒰 :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCH, hCodd, ⟨C, rfl⟩, hnot_cov⟩
    have hterm_one : 1 ≤ ∏ u ∈ C.verts, z u + ∏ u ∈ C.verts, (1 - z u) := by
      rcases hK with rfl | rfl
      · have hprod : ∏ u ∈ C.verts, z u = 1 :=
          Finset.prod_eq_one fun u hu => (Finset.mem_filter.mp (hCK hu)).2
        have hnonneg : 0 ≤ ∏ u ∈ C.verts, (1 - z u) :=
          Finset.prod_nonneg fun u hu => by
            rw [(Finset.mem_filter.mp (hCK hu)).2]; norm_num
        linarith
      · have hprod : ∏ u ∈ C.verts, (1 - z u) = 1 :=
          Finset.prod_eq_one fun u hu => by
            rw [(Finset.mem_filter.mp (hCK hu)).2]; norm_num
        have hnonneg : 0 ≤ ∏ u ∈ C.verts, z u :=
          Finset.prod_nonneg fun u hu => by
            rw [(Finset.mem_filter.mp (hCK hu)).2]
        linarith
    have hnonneg_all : ∀ S ∈ 𝒰, 0 ≤ ∏ u ∈ S, z u + ∏ u ∈ S, (1 - z u) := fun S hS => by
      have hSH : S ⊆ H := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      refine add_nonneg (Finset.prod_nonneg fun u hu => ?_)
        (Finset.prod_nonneg fun u hu => ?_)
      · rcases hz01 u (hSH hu) with h0 | h1 <;> linarith
      · rcases hz01 u (hSH hu) with h0 | h1 <;> linarith
    have hle : 1 ≤ Φ z := hterm_one.trans
      (Finset.single_le_sum (f := fun S => ∏ u ∈ S, z u + ∏ u ∈ S, (1 - z u)) hnonneg_all hCmem)
    linarith
  exact ⟨K₁, K₂, hdisj, hunion,
    isKernelPerfect_of_no_oddDirectedCycle D K₁ (hno_odd_in K₁ (Or.inl rfl)),
    isKernelPerfect_of_no_oddDirectedCycle D K₂ (hno_odd_in K₂ (Or.inr rfl))⟩

/-- **Theorem 3.3 (`matching_seeded_pipage_odd_cycle_es_qk`):**
Pair-Base Pipage seeded on a vertex-disjoint pair matching `M` inside `H`:
1. **Uncovered Odd-Cycle Kraft Split:** `∑_{C ∈ O_uncov(H, M)} 2^{1 - |C|} < 1` partitions `H`
   into two kernel-perfect sets `K₁ ⊔ K₂ = H` via Richardson's theorem.
2. **Global `ES-QK` (`H = V`):** `∑_{C ∈ O_uncov(V, M)} 2^{1 - |C|} < 1` implies
   `D.HasCovGe (1 / 2)` and, when sink-free, `2 * q₂(D) ≤ |V|`.
3. **Scarf / Kernel-Peeled Core `ES-QK`:** if `V \ H` is kernel-perfect with one-way arcs to or
   from `H`, then `∑_{C ∈ O_uncov(H, M)} 2^{1 - |C|} < 1` implies `D.HasCovGe (1 / 2)` and
   `D.IsSinkFree → 2 * q₂(D) ≤ |V|`. -/
theorem matching_seeded_pipage_odd_cycle_es_qk
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    (∀ (H : Finset V) (M : Finset (V × V)), IsPairMatching H M →
      (∑ S ∈ uncoveredOddCycles D H M, ((1 / 2 : ℝ) ^ (S.card - 1))) < 1 →
      ∃ K₁ K₂ : Finset V, Disjoint K₁ K₂ ∧ K₁ ∪ K₂ = H ∧
        D.IsKernelPerfect K₁ ∧ D.IsKernelPerfect K₂) ∧
    (∀ (M : Finset (V × V)), IsPairMatching Finset.univ M →
      (∑ S ∈ uncoveredOddCycles D Finset.univ M, ((1 / 2 : ℝ) ^ (S.card - 1))) < 1 →
      D.HasCovGe (1 / 2 : ℝ) ∧ (D.IsSinkFree → 2 * D.q2 ≤ Fintype.card V)) ∧
    (∀ (H : Finset V) (M : Finset (V × V)), IsPairMatching H M →
      D.IsKernelPerfect (Finset.univ \ H) →
      ((∀ r ∉ H, ∀ h ∈ H, ¬ D.adj r h) ∨ (∀ h ∈ H, ∀ r ∉ H, ¬ D.adj h r)) →
      (∑ S ∈ uncoveredOddCycles D H M, ((1 / 2 : ℝ) ^ (S.card - 1))) < 1 →
      D.HasCovGe (1 / 2 : ℝ) ∧ (D.IsSinkFree → 2 * D.q2 ≤ Fintype.card V)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H M hM hkraft
    exact pairBase_pipage_partition D H M hM hkraft
  · intro M hM hkraft
    obtain ⟨K₁, K₂, _, hunion, hK₁, hK₂⟩ := pairBase_pipage_partition D Finset.univ M hM hkraft
    have hcov : D.HasCovGe (1 / 2 : ℝ) := two_kp_hasCovGe_half hunion hK₁ hK₂
    exact ⟨hcov, fun hs => D.sinkFree_q2_le_half_of_hasCovGe_half hs hcov⟩
  · intro H M hM hR hway hkraft
    obtain ⟨K₁, K₂, _, hunion, hK₁, hK₂⟩ := pairBase_pipage_partition D H M hM hkraft
    let R : Finset V := Finset.univ \ H
    have hsubH₁ : K₁ ⊆ H := by rw [← hunion]; exact Finset.subset_union_left
    have hsubH₂ : K₂ ⊆ H := by rw [← hunion]; exact Finset.subset_union_right
    have hway1 : (∀ r ∈ R, ∀ k ∈ K₁, ¬ D.adj r k) ∨ (∀ k ∈ K₁, ∀ r ∈ R, ¬ D.adj k r) := by
      rcases hway with hRH | hHR
      · exact Or.inl fun r hr k hk => hRH r (Finset.mem_sdiff.mp hr).2 k (hsubH₁ hk)
      · exact Or.inr fun k hk r hr => hHR k (hsubH₁ hk) r (Finset.mem_sdiff.mp hr).2
    have hway2 : (∀ r ∈ R, ∀ k ∈ K₂, ¬ D.adj r k) ∨ (∀ k ∈ K₂, ∀ r ∈ R, ¬ D.adj k r) := by
      rcases hway with hRH | hHR
      · exact Or.inl fun r hr k hk => hRH r (Finset.mem_sdiff.mp hr).2 k (hsubH₂ hk)
      · exact Or.inr fun k hk r hr => hHR k (hsubH₂ hk) r (Finset.mem_sdiff.mp hr).2
    have hKR1 := isKernelPerfect_union_oneWay hK₁ hR hway1
    have hKR2 := isKernelPerfect_union_oneWay hK₂ hR hway2
    have huniv : (K₁ ∪ R) ∪ (K₂ ∪ R) = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hv : v ∈ H
      · rw [← hunion] at hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h2)
      · exact Or.inl (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩))
    have hcov : D.HasCovGe (1 / 2 : ℝ) := two_kp_hasCovGe_half huniv hKR1 hKR2
    exact ⟨hcov, fun hs => D.sinkFree_q2_le_half_of_hasCovGe_half hs hcov⟩

/--
info: 'DATG.Core.V75CrossPollination.matching_seeded_pipage_odd_cycle_es_qk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matching_seeded_pipage_odd_cycle_es_qk

end MatchingSeededESQK

end Track3MatroidPipageHararyAndES

end DATG.Core.V75CrossPollination

