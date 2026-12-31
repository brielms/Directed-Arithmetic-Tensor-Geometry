/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage

/-!
# DATG.Core.OrientedPackingDrops — Oriented Triangle-Packing Monotone Drops, Pentagon Rigidity & Bipartite Cut Covers

Sovereign Core Engine `#76` on `DATG.Core.Coverage.Digraph V` for directed cyclic triangle packings
and covers in arbitrary finite loopless oriented graphs (zero multiplicity or density restrictions):

1. **Canonical Directed Triangles, Packings, Covers & Private-Competitor Structure (`Section 1`):**
   - `Arc`, `DirTri`, `mkTri`, `triHasArc`, `triArcs`, `triVerts`, `allDirTris`,
     `IsTriPacking`, `IsMaxTriPacking`, `IsTriCover`, `packArcs`, `contacts`,
     `IsPrivateComp`, `privCenters` (`M_priv`), `freeCenters` (`M_free`).
   - `no_oriented_incidence_six_cycle` and `private_comp_unique_arc`: every center `I ∈ M_priv`
     in a maximum packing carries all of its private competitors on a **unique** private arc
     `privArc D M I`, canonically decomposing `triArcs D I` into `{privArc, postPrivArc, prePrivArc}`
     (`a(I), e⁺(I), e⁻(I)`).
2. **4-Case Directed Pentagon Rigidity Theorem (`Section 2`):**
   - `HasRegFiveTour`: exact induced embedding of the regular 5-tournament `K₅^reg`.
   - `pentagon_rigidity_post_post`, `pentagon_rigidity_pre_pre`, `pentagon_rigidity_pre_post`:
     for distinct `I₁, I₂ ∈ M_priv`, head-to-tail arcs `(e⁺, e⁺)`, `(e⁻, e⁻)`, and `(e⁻, e⁺)`
     force every pair of private competitors `P₁, P₂` to be arc-disjoint.
   - `pentagon_rigidity_post_pre_forces_K5reg`: the unique remaining head-to-tail configuration
     `(e⁺(I₁), e⁻(I₂))` inside a triangle `T` with `P₁, P₂` sharing an arc forces an induced
     `K₅^reg` on the 5 vertices.
   - `directed_pentagon_rigidity_four_cases`: unified 4-case classification.
3. **Oriented Monotone Drop Covers (`Section 3`):**
   - `oriented_monotone_drop_post_cover` (`C⁺ = A(M) \ S⁺`) and
     `oriented_monotone_drop_pre_cover` (`C⁻ = A(M) \ S⁻`): both drop one canonical arc per
     center in `M_priv`, miss zero 1-, 2-, or 3-contact triangles anywhere in `D`, and have
     exact size `2 |M_priv| + 3 |M_free|`.
4. **Universal Bipartite Cut Drop Cover & Unbounded-Multiplicity `2 |M|` Closure (`Section 4`):**
   - `cutDropSet D M b` and `cutDropCover D M b`: drops every non-private `L → R` cut arc of `M`.
   - `cutDropCover_isTriCover`: valid triangle cover of `allDirTris D` for **every** bipartition `b`.
   - `sum_card_cutDropSet_eq`: exact double-counting identity over all `2^|V|` bipartitions.
   - `oriented_bipartite_cut_drop_cover`: existence of `C ⊆ packArcs D M` covering `allDirTris D`
     with `4 * C.card ≤ 10 * |M_priv| + 9 * |M_free|` (i.e., `|C| ≤ (5/2)|M_priv| + (9/4)|M_free|`).
   - `oriented_twoColorable_free_exact_two_cover`: exact `|C| = 2 |M|` inside `packArcs D M`
     whenever `M_priv = ∅` and `M` is 2-colorable (at arbitrary unbounded arc multiplicity).
   - `oriented_subpacking_twelve_fifths_cover`: universal `5 * C.card ≤ 12 * M.card` sub-packing
     cover combining `C⁺` and `cutDropCover`.
-/

namespace DATG.Core.OrientedPackingDrops

open scoped BigOperators Classical
open DATG.Core.Coverage

/-! ## Section 1: Directed Triangles, Packings, Covers & Unique Private Arcs -/

section TrianglePrimitives

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical directed arc of a `Coverage.Digraph V`. -/
abbrev Arc (D : Digraph V) : Type _ :=
  {p : V × V // D.adj p.1 p.2}

/-- Canonical directed cyclic triangle `a → b → c → a`, rooted at its unique vertex minimizing
`(Fintype.equivFin V v).1`. -/
abbrev DirTri (D : Digraph V) : Type _ :=
  {t : V × V × V //
    D.adj t.1 t.2.1 ∧ D.adj t.2.1 t.2.2 ∧ D.adj t.2.2 t.1 ∧
    (Fintype.equivFin V t.1).1 < (Fintype.equivFin V t.2.1).1 ∧
    (Fintype.equivFin V t.1).1 < (Fintype.equivFin V t.2.2).1}

/-- Incidence predicate: directed triangle `t` contains arc `e`. -/
def triHasArc (D : Digraph V) (t : DirTri D) (e : Arc D) : Prop :=
  e.1 = (t.1.1, t.1.2.1) ∨ e.1 = (t.1.2.1, t.1.2.2) ∨ e.1 = (t.1.2.2, t.1.1)

/-- The 3-element finset of arcs of a directed triangle `t`. -/
noncomputable def triArcs (D : Digraph V) (t : DirTri D) : Finset (Arc D) :=
  Finset.univ.filter (triHasArc D t)

/-- The 3-element finset of vertices of a directed triangle `t`. -/
def triVerts (D : Digraph V) (t : DirTri D) : Finset V :=
  {t.1.1, t.1.2.1, t.1.2.2}

/-- The finset of all directed cyclic triangles of `D`. -/
noncomputable def allDirTris (D : Digraph V) : Finset (DirTri D) :=
  Finset.univ

omit [DecidableEq V] in
lemma dirTri_verts_ne {D : Digraph V} (t : DirTri D) :
    t.1.1 ≠ t.1.2.1 ∧ t.1.2.1 ≠ t.1.2.2 ∧ t.1.2.2 ≠ t.1.1 :=
  ⟨fun h => D.loopless _ (h ▸ t.2.1),
   fun h => D.loopless _ (h ▸ t.2.2.1),
   fun h => D.loopless _ (h ▸ t.2.2.2.1)⟩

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

lemma triArcs_nonempty {D : Digraph V} (t : DirTri D) : (triArcs D t).Nonempty :=
  Finset.card_pos.mp (by rw [triArcs_card]; omega)

/-- Any two distinct arcs of a directed triangle uniquely determine the triangle. -/
lemma dirTri_unique_of_two_arcs {D : Digraph V} {t₁ t₂ : DirTri D} {e₁ e₂ : Arc D}
    (hne : e₁ ≠ e₂)
    (h11 : triHasArc D t₁ e₁) (h12 : triHasArc D t₁ e₂)
    (h21 : triHasArc D t₂ e₁) (h22 : triHasArc D t₂ e₂) : t₁ = t₂ := by
  have hno_opp : ∀ (t : DirTri D), triHasArc D t e₁ → triHasArc D t e₂ →
      ¬ (e₁.1.2 = e₂.1.1 ∧ e₂.1.2 = e₁.1.1) := by
    intro t h1 h2 ⟨ha, hb⟩
    have ⟨h12', h23', h31'⟩ := dirTri_verts_ne t
    have hval_ne : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
    simp only [triHasArc] at h1 h2
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    · exact hval_ne (h1.trans h2.symm)
    · rw [h1, h2] at hb; exact h31' hb
    · rw [h1, h2] at ha; exact h23' ha
    · rw [h1, h2] at ha; exact h31' ha
    · exact hval_ne (h1.trans h2.symm)
    · rw [h1, h2] at hb; exact h12' hb
    · rw [h1, h2] at hb; exact h23' hb
    · rw [h1, h2] at ha; exact h12' ha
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
      have ha : a = c' := congrArg (fun p => p.2.2) heq
      dsimp only at h1 h2 h1' h2'; rw [← hb, ← ha] at h2'; omega
    · have hc : c = a' := congrArg Prod.fst heq
      have ha : a = b' := congrArg (fun p => p.2.1) heq
      dsimp only at h1 h2 h1' h2'; rw [← hc, ← ha] at h1'; omega
  have hcyc : ∀ (x y z : V × V × V),
      (x = z ∨ (x.2.1, x.2.2, x.1) = z ∨ (x.2.2, x.1, x.2.1) = z) →
      (y = z ∨ (y.2.1, y.2.2, y.1) = z ∨ (y.2.2, y.1, y.2.1) = z) →
      (x = y ∨ (x.2.1, x.2.2, x.1) = y ∨ (x.2.2, x.1, x.2.1) = y) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨p, q, r⟩ hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    · simp only [Prod.mk.injEq] at hx hy ⊢
      obtain ⟨rfl, rfl, rfl⟩ := hx; obtain ⟨rfl, rfl, rfl⟩ := hy; tauto
  apply Subtype.ext
  apply hcanon_eq t₁.1 t₂.1 _ t₁.2.2.2.2.1 t₁.2.2.2.2.2 t₂.2.2.2.2.1 t₂.2.2.2.2.2
  rcases hrot t₁ h11 h12 with ⟨hs1, h1⟩ | ⟨hs1, h1⟩ <;>
    rcases hrot t₂ h21 h22 with ⟨hs2, h2⟩ | ⟨hs2, h2⟩
  · exact hcyc _ _ _ h1 h2
  · exact absurd ⟨hs1, hs2⟩ (hno_opp t₁ h11 h12)
  · exact absurd ⟨hs2, hs1⟩ (hno_opp t₁ h11 h12)
  · exact hcyc _ _ _ h1 h2

omit [DecidableEq V] in
/-- Any two distinct arcs of a directed triangle meet head-to-tail in one of the two orders. -/
lemma two_distinct_triArcs_head_to_tail {D : Digraph V} {t : DirTri D} {e₁ e₂ : Arc D}
    (hne : e₁ ≠ e₂) (h1 : e₁ ∈ triArcs D t) (h2 : e₂ ∈ triArcs D t) :
    e₁.1.2 = e₂.1.1 ∨ e₂.1.2 = e₁.1.1 := by
  have hval_ne : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
  rw [mem_triArcs] at h1 h2
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact absurd (h1.trans h2.symm) hval_ne
  · left; rw [h1, h2]
  · right; rw [h1, h2]
  · right; rw [h1, h2]
  · exact absurd (h1.trans h2.symm) hval_ne
  · left; rw [h1, h2]
  · left; rw [h1, h2]
  · right; rw [h1, h2]
  · exact absurd (h1.trans h2.symm) hval_ne

/-- Extract the third vertex `p` of a directed triangle `T` containing an arc `e = (u, v)`,
such that `triArcs D T = {e, (v, p), (p, u)}`. -/
lemma exists_third_vert_of_mem_triArcs {D : Digraph V} {T : DirTri D} {e : Arc D}
    (he : e ∈ triArcs D T) :
    ∃ (p : V) (h1 : D.adj e.1.2 p) (h2 : D.adj p e.1.1),
      p ≠ e.1.1 ∧ p ≠ e.1.2 ∧
      triArcs D T = {e, ⟨(e.1.2, p), h1⟩, ⟨(p, e.1.1), h2⟩} := by
  rw [mem_triArcs] at he
  have ⟨hab, hbc, hca⟩ := dirTri_verts_ne T
  rcases he with h | h | h
  · have h1 : D.adj e.1.2 T.1.2.2 := by rw [h]; exact T.2.2.1
    have h2 : D.adj T.1.2.2 e.1.1 := by rw [h]; exact T.2.2.2.1
    refine ⟨T.1.2.2, h1, h2, by rw [h]; exact hca, by rw [h]; exact hbc.symm, ?_⟩
    ext f; simp only [mem_triArcs, triHasArc, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, h]
  · have h1 : D.adj e.1.2 T.1.1 := by rw [h]; exact T.2.2.2.1
    have h2 : D.adj T.1.1 e.1.1 := by rw [h]; exact T.2.1
    refine ⟨T.1.1, h1, h2, by rw [h]; exact hab, by rw [h]; exact hca.symm, ?_⟩
    ext f; simp only [mem_triArcs, triHasArc, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, h]
    tauto
  · have h1 : D.adj e.1.2 T.1.2.1 := by rw [h]; exact T.2.1
    have h2 : D.adj T.1.2.1 e.1.1 := by rw [h]; exact T.2.2.1
    refine ⟨T.1.2.1, h1, h2, by rw [h]; exact hbc, by rw [h]; exact hab.symm, ?_⟩
    ext f; simp only [mem_triArcs, triHasArc, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, h]
    tauto

/-- **Arc-Disjoint Directed Triangle Packing:** pairwise arc-disjoint finset of triangles. -/
def IsTriPacking (D : Digraph V) (M : Finset (DirTri D)) : Prop :=
  ∀ t₁ ∈ M, ∀ t₂ ∈ M, t₁ ≠ t₂ → Disjoint (triArcs D t₁) (triArcs D t₂)

/-- **Maximum Directed Triangle Packing:** attains maximum cardinality over all packings in `D`. -/
def IsMaxTriPacking (D : Digraph V) (M : Finset (DirTri D)) : Prop :=
  IsTriPacking D M ∧ ∀ M' : Finset (DirTri D), IsTriPacking D M' → M'.card ≤ M.card

/-- **Directed Triangle Cover:** arc set `C` hitting every triangle in `F`. -/
def IsTriCover (D : Digraph V) (F : Finset (DirTri D)) (C : Finset (Arc D)) : Prop :=
  ∀ T ∈ F, ¬ Disjoint (triArcs D T) C

/-- The union `A(M)` of all arcs belonging to triangles in `M`. -/
noncomputable def packArcs (D : Digraph V) (M : Finset (DirTri D)) : Finset (Arc D) :=
  M.biUnion (triArcs D)

/-- Exact arc count of a packing: `|A(M)| = 3 |M|`. -/
lemma packArcs_card {D : Digraph V} {M : Finset (DirTri D)} (hM : IsTriPacking D M) :
    (packArcs D M).card = 3 * M.card := by
  rw [packArcs, Finset.card_biUnion (fun t₁ h1 t₂ h2 hne => hM t₁ h1 t₂ h2 hne)]
  simp [triArcs_card, mul_comm]

/-- Contact set `contacts D M T`: all centers `I ∈ M` sharing an arc with `T`. -/
noncomputable def contacts (D : Digraph V) (M : Finset (DirTri D)) (T : DirTri D) :
    Finset (DirTri D) :=
  M.filter fun I => ¬ Disjoint (triArcs D T) (triArcs D I)

lemma mem_contacts {D : Digraph V} {M : Finset (DirTri D)} {T I : DirTri D} :
    I ∈ contacts D M T ↔ I ∈ M ∧ ¬ Disjoint (triArcs D T) (triArcs D I) := by
  simp [contacts]

/-- Any triangle in a maximum packing has nonempty contacts for every `T : DirTri D`. -/
lemma contacts_nonempty_of_isMax {D : Digraph V} {M : Finset (DirTri D)}
    (hM : IsMaxTriPacking D M) (T : DirTri D) :
    (contacts D M T).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hTM : T ∉ M := fun hm => by
    have hmem : T ∈ contacts D M T := mem_contacts.mpr ⟨hm, fun hd => by
      obtain ⟨e, he⟩ := triArcs_nonempty T
      exact Finset.disjoint_left.mp hd he he⟩
    rw [hemp] at hmem; exact Finset.notMem_empty T hmem
  have hP : IsTriPacking D (insert T M) := by
    intro t₁ h1 t₂ h2 hne
    rcases Finset.mem_insert.mp h1 with rfl | h1M <;> rcases Finset.mem_insert.mp h2 with rfl | h2M
    · exact absurd rfl hne
    · by_contra hnd
      have hmem : t₂ ∈ contacts D M t₁ := mem_contacts.mpr ⟨h2M, hnd⟩
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    · by_contra hnd
      have hmem : t₁ ∈ contacts D M t₂ := mem_contacts.mpr ⟨h1M, fun hd => hnd hd.symm⟩
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    · exact hM.1 t₁ h1M t₂ h2M hne
  have hle := hM.2 (insert T M) hP
  rw [Finset.card_insert_of_notMem hTM] at hle
  omega

/-- Private competitor of center `I ∈ M`: an outside triangle `P ≠ I` whose sole contact in `M`
is `{I}`. -/
def IsPrivateComp (D : Digraph V) (M : Finset (DirTri D)) (I P : DirTri D) : Prop :=
  I ∈ M ∧ P ≠ I ∧ contacts D M P = {I}

/-- Active (private-competitor-bearing) centers `M_priv`. -/
noncomputable def privCenters (D : Digraph V) (M : Finset (DirTri D)) : Finset (DirTri D) :=
  M.filter fun I => ∃ P : DirTri D, IsPrivateComp D M I P

/-- Free (inactive) centers `M_free = M \ M_priv`. -/
noncomputable def freeCenters (D : Digraph V) (M : Finset (DirTri D)) : Finset (DirTri D) :=
  M \ privCenters D M

lemma privCenters_subset (D : Digraph V) (M : Finset (DirTri D)) :
    privCenters D M ⊆ M := Finset.filter_subset _ _

lemma freeCenters_subset (D : Digraph V) (M : Finset (DirTri D)) :
    freeCenters D M ⊆ M := Finset.sdiff_subset

lemma disjoint_priv_free (D : Digraph V) (M : Finset (DirTri D)) :
    Disjoint (privCenters D M) (freeCenters D M) :=
  Finset.disjoint_sdiff

lemma card_priv_add_free (D : Digraph V) (M : Finset (DirTri D)) :
    (privCenters D M).card + (freeCenters D M).card = M.card := by
  rw [freeCenters, add_comm, Finset.card_sdiff_add_card_eq_card (privCenters_subset D M)]

/-- **No-Incidence-6-Cycle Exclusion:**
If two outside triangles `P₁ ≠ I` and `P₂ ≠ I` meet a triangle `I` on distinct arcs `a₁ ≠ a₂`,
then `P₁` and `P₂` cannot share any arc `f ∉ triArcs D I`. -/
theorem no_oriented_incidence_six_cycle {D : Digraph V} {I P₁ P₂ : DirTri D}
    {a₁ a₂ f : Arc D}
    (hP1 : P₁ ≠ I) (hP2 : P₂ ≠ I) (ha12 : a₁ ≠ a₂)
    (ha1I : a₁ ∈ triArcs D I) (ha2I : a₂ ∈ triArcs D I)
    (ha1P : a₁ ∈ triArcs D P₁) (ha2P : a₂ ∈ triArcs D P₂)
    (hf1 : f ∈ triArcs D P₁) (hf2 : f ∈ triArcs D P₂) (hfI : f ∉ triArcs D I) :
    False := by
  have hcheck : ∀ (Q₁ Q₂ : DirTri D) (b₁ b₂ : Arc D),
      Q₁ ≠ I → Q₂ ≠ I → b₁ ∈ triArcs D I → b₂ ∈ triArcs D I →
      b₁.1.2 = b₂.1.1 →
      b₁ ∈ triArcs D Q₁ → b₂ ∈ triArcs D Q₂ →
      f ∈ triArcs D Q₁ → f ∈ triArcs D Q₂ → False := by
    intro Q₁ Q₂ b₁ b₂ hQ1 _ hb1I hb2I hht hb1Q hb2Q hfQ1 hfQ2
    obtain ⟨w, hbw1, hbw2, _, _, hI_eq⟩ := exists_third_vert_of_mem_triArcs hb1I
    have hb2_eq : b₂.1 = (b₁.1.2, w) := by
      have hb2m : b₂ ∈ ({b₁, ⟨(b₁.1.2, w), hbw1⟩, ⟨(w, b₁.1.1), hbw2⟩} : Finset (Arc D)) :=
        hI_eq ▸ hb2I
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hb2m
      rcases hb2m with h | h | h
      · exfalso; rw [h] at hht; exact D.loopless _ (hht ▸ b₁.2)
      · exact h
      · exfalso; rw [h] at hht; exact D.loopless _ (hht ▸ hbw1)
    obtain ⟨p₁, hp11, hp12, _, hp1_ne2, hQ1_eq⟩ := exists_third_vert_of_mem_triArcs hb1Q
    obtain ⟨p₂, hp21, hp22, hp2_ne1, _, hQ2_eq⟩ := exists_third_vert_of_mem_triArcs hb2Q
    have hfQ1' : f.1 = (b₁.1.2, p₁) ∨ f.1 = (p₁, b₁.1.1) := by
      have hm : f ∈ ({b₁, ⟨(b₁.1.2, p₁), hp11⟩, ⟨(p₁, b₁.1.1), hp12⟩} : Finset (Arc D)) :=
        hQ1_eq ▸ hfQ1
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hm
      rcases hm with h | h | h
      · exfalso; exact hfI (Subtype.ext h ▸ hb1I)
      · exact Or.inl h
      · exact Or.inr h
    have hfQ2' : f.1 = (w, p₂) ∨ f.1 = (p₂, b₁.1.2) := by
      have hm : f ∈ ({b₂, ⟨(b₂.1.2, p₂), hp21⟩, ⟨(p₂, b₂.1.1), hp22⟩} : Finset (Arc D)) :=
        hQ2_eq ▸ hfQ2
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hm
      rcases hm with h | h | h
      · exfalso; exact hfI (Subtype.ext h ▸ hb2I)
      · exact Or.inl (by rw [h, hb2_eq])
      · exact Or.inr (by rw [h, hb2_eq])
    rcases hfQ1' with h1 | h1 <;> rcases hfQ2' with h2 | h2
    · have hEq := Prod.mk.inj (h1.symm.trans h2)
      exact D.loopless _ (hEq.1 ▸ hbw1)
    · have hEq := Prod.mk.inj (h1.symm.trans h2)
      exact hp1_ne2 hEq.2
    · have hEq := Prod.mk.inj (h1.symm.trans h2)
      have hpw : p₁ = w := hEq.1
      have hne_b : b₁ ≠ ⟨(w, b₁.1.1), hbw2⟩ := fun h => by
        have := (Prod.mk.inj (congrArg Subtype.val h)).1
        exact D.loopless _ (this ▸ hbw2)
      have hf_in_I : (⟨(w, b₁.1.1), hbw2⟩ : Arc D) ∈ triArcs D I := by rw [hI_eq]; simp
      have hf_in_Q1 : (⟨(w, b₁.1.1), hbw2⟩ : Arc D) ∈ triArcs D Q₁ := by
        rw [hQ1_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton.mpr (Subtype.ext (Prod.ext hpw.symm rfl))))
      exact hQ1 (dirTri_unique_of_two_arcs hne_b (mem_triArcs.mp hb1Q) (mem_triArcs.mp hf_in_Q1)
        (mem_triArcs.mp hb1I) (mem_triArcs.mp hf_in_I))
    · have hEq := Prod.mk.inj (h1.symm.trans h2)
      exact D.loopless _ (hEq.2 ▸ b₁.2)
  rcases two_distinct_triArcs_head_to_tail ha12 ha1I ha2I with h12 | h21
  · exact hcheck P₁ P₂ a₁ a₂ hP1 hP2 ha1I ha2I h12 ha1P ha2P hf1 hf2
  · exact hcheck P₂ P₁ a₂ a₁ hP2 hP1 ha2I ha1I h21 ha2P ha1P hf2 hf1

/-- **Unique Private Arc Theorem (`private_comp_unique_arc`):**
In any maximum triangle packing `M`, if `P₁` and `P₂` are private competitors of `I ∈ M`,
then the unique arcs `a₁ ∈ triArcs D P₁ ∩ triArcs D I` and `a₂ ∈ triArcs D P₂ ∩ triArcs D I`
must be **equal**. -/
theorem private_comp_unique_arc {D : Digraph V} {M : Finset (DirTri D)}
    (hM : IsMaxTriPacking D M) {I P₁ P₂ : DirTri D}
    (h1 : IsPrivateComp D M I P₁) (h2 : IsPrivateComp D M I P₂)
    {a₁ a₂ : Arc D}
    (ha1I : a₁ ∈ triArcs D I) (ha1P : a₁ ∈ triArcs D P₁)
    (ha2I : a₂ ∈ triArcs D I) (ha2P : a₂ ∈ triArcs D P₂) :
    a₁ = a₂ := by
  by_contra hne
  by_cases hdisj : Disjoint (triArcs D P₁) (triArcs D P₂)
  · -- Replace `I` by `{P₁, P₂}` to build a packing of size `M.card + 1`!
    have hP1_not_M : P₁ ∉ M := fun hm => by
      have hc : P₁ ∈ contacts D M P₁ := mem_contacts.mpr ⟨hm, fun hd => by
        obtain ⟨e, he⟩ := triArcs_nonempty P₁; exact Finset.disjoint_left.mp hd he he⟩
      rw [h1.2.2, Finset.mem_singleton] at hc
      exact h1.2.1 hc
    have hP2_not_M : P₂ ∉ M := fun hm => by
      have hc : P₂ ∈ contacts D M P₂ := mem_contacts.mpr ⟨hm, fun hd => by
        obtain ⟨e, he⟩ := triArcs_nonempty P₂; exact Finset.disjoint_left.mp hd he he⟩
      rw [h2.2.2, Finset.mem_singleton] at hc
      exact h2.2.1 hc
    have hP12_ne : P₁ ≠ P₂ := fun heq => by
      subst heq; obtain ⟨e, he⟩ := triArcs_nonempty P₁
      exact Finset.disjoint_left.mp hdisj he he
    have hP_disj_M : ∀ (P : DirTri D), contacts D M P = {I} →
        ∀ J ∈ M.erase I, Disjoint (triArcs D P) (triArcs D J) := fun P hPc J hJ => by
      by_contra hnd
      have hm : J ∈ contacts D M P := mem_contacts.mpr ⟨Finset.mem_of_mem_erase hJ, hnd⟩
      rw [hPc, Finset.mem_singleton] at hm
      exact (Finset.mem_erase.mp hJ).1 hm
    let M' : Finset (DirTri D) := insert P₁ (insert P₂ (M.erase I))
    have hM'_pack : IsTriPacking D M' := by
      intro t₁ ht1 t₂ ht2 htne
      simp only [M', Finset.mem_insert] at ht1 ht2
      rcases ht1 with h1' | h1' | ht1 <;> rcases ht2 with h2' | h2' | ht2
      · exact absurd (h1'.trans h2'.symm) htne
      · rw [h1', h2']; exact hdisj
      · rw [h1']; exact hP_disj_M P₁ h1.2.2 t₂ ht2
      · rw [h1', h2']; exact hdisj.symm
      · exact absurd (h1'.trans h2'.symm) htne
      · rw [h1']; exact hP_disj_M P₂ h2.2.2 t₂ ht2
      · rw [h2']; exact (hP_disj_M P₁ h1.2.2 t₁ ht1).symm
      · rw [h2']; exact (hP_disj_M P₂ h2.2.2 t₁ ht1).symm
      · exact hM.1 t₁ (Finset.mem_of_mem_erase ht1) t₂ (Finset.mem_of_mem_erase ht2) htne
    have hcard : M'.card = M.card + 1 := by
      dsimp only [M']
      rw [Finset.card_insert_of_notMem (by simp [hP12_ne, hP1_not_M]),
        Finset.card_insert_of_notMem (fun h => hP2_not_M (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem h1.1]
      have hpos : 0 < M.card := Finset.card_pos.mpr ⟨I, h1.1⟩
      omega
    have hle := hM.2 M' hM'_pack
    omega
  · obtain ⟨f, hf1, hf2⟩ := Finset.not_disjoint_iff.mp hdisj
    have hfI : f ∉ triArcs D I := fun hfI' => by
      by_cases hfa1 : f = a₁
      · exact h2.2.1 (dirTri_unique_of_two_arcs hne
          (mem_triArcs.mp (hfa1 ▸ hf2)) (mem_triArcs.mp ha2P)
          (mem_triArcs.mp ha1I) (mem_triArcs.mp ha2I))
      · exact h1.2.1 (dirTri_unique_of_two_arcs hfa1
          (mem_triArcs.mp hf1) (mem_triArcs.mp ha1P)
          (mem_triArcs.mp hfI') (mem_triArcs.mp ha1I))
    exact no_oriented_incidence_six_cycle h1.2.1 h2.2.1 hne ha1I ha2I ha1P ha2P hf1 hf2 hfI

/-- Canonical cyclic successor arc `e⁺` immediately following `a` around directed triangle `I`. -/
def nextTriArc (D : Digraph V) (I : DirTri D) (a : Arc D) : Arc D :=
  if a.1 = (I.1.1, I.1.2.1) then ⟨(I.1.2.1, I.1.2.2), I.2.2.1⟩
  else if a.1 = (I.1.2.1, I.1.2.2) then ⟨(I.1.2.2, I.1.1), I.2.2.2.1⟩
  else ⟨(I.1.1, I.1.2.1), I.2.1⟩

/-- Canonical cyclic predecessor arc `e⁻` immediately preceding `a` around directed triangle `I`. -/
def prevTriArc (D : Digraph V) (I : DirTri D) (a : Arc D) : Arc D :=
  if a.1 = (I.1.1, I.1.2.1) then ⟨(I.1.2.2, I.1.1), I.2.2.2.1⟩
  else if a.1 = (I.1.2.1, I.1.2.2) then ⟨(I.1.1, I.1.2.1), I.2.1⟩
  else ⟨(I.1.2.1, I.1.2.2), I.2.2.1⟩

lemma nextTriArc_mem {D : Digraph V} {I : DirTri D} (a : Arc D) :
    nextTriArc D I a ∈ triArcs D I := by
  unfold nextTriArc; split_ifs <;> simp [mem_triArcs, triHasArc]

lemma prevTriArc_mem {D : Digraph V} {I : DirTri D} (a : Arc D) :
    prevTriArc D I a ∈ triArcs D I := by
  unfold prevTriArc; split_ifs <;> simp [mem_triArcs, triHasArc]

lemma triArcs_decomp_of_mem {D : Digraph V} {I : DirTri D} {a : Arc D} (ha : a ∈ triArcs D I) :
    (nextTriArc D I a).1.1 = a.1.2 ∧
    (prevTriArc D I a).1.2 = a.1.1 ∧
    (nextTriArc D I a).1.2 = (prevTriArc D I a).1.1 ∧
    nextTriArc D I a ≠ a ∧
    prevTriArc D I a ≠ a ∧
    nextTriArc D I a ≠ prevTriArc D I a ∧
    triArcs D I = {a, nextTriArc D I a, prevTriArc D I a} := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne I
  rw [mem_triArcs] at ha
  rcases ha with h | h | h
  · have hne_ab : (I.1.1, I.1.2.1) ≠ (I.1.2.1, I.1.2.2) := fun heq => h12 (Prod.mk.inj heq).1
    simp only [nextTriArc, prevTriArc, h, ↓reduceIte, ne_eq, Subtype.ext_iff, Prod.mk.injEq]
    refine ⟨trivial, trivial, trivial, fun hc => h12 hc.1.symm, fun hc => h31 hc.1, fun hc => h23 hc.1, ?_⟩
    ext e; simp only [mem_triArcs, triHasArc, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, h]
  · have hne1 : (I.1.2.1, I.1.2.2) ≠ (I.1.1, I.1.2.1) := fun heq => h12 (Prod.mk.inj heq).1.symm
    simp only [nextTriArc, prevTriArc, h, hne1, ↓reduceIte, ne_eq, Subtype.ext_iff, Prod.mk.injEq]
    refine ⟨trivial, trivial, trivial, fun hc => h23 hc.1.symm, fun hc => h12 hc.1, fun hc => h31 hc.1, ?_⟩
    ext e; simp only [mem_triArcs, triHasArc, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, h]
    tauto
  · have hne1 : (I.1.2.2, I.1.1) ≠ (I.1.1, I.1.2.1) := fun heq => h31 (Prod.mk.inj heq).1
    have hne2 : (I.1.2.2, I.1.1) ≠ (I.1.2.1, I.1.2.2) := fun heq => h23 (Prod.mk.inj heq).1.symm
    simp only [nextTriArc, prevTriArc, h, hne1, hne2, ↓reduceIte, ne_eq, Subtype.ext_iff, Prod.mk.injEq]
    refine ⟨trivial, trivial, trivial, fun hc => h31 hc.1.symm, fun hc => h23 hc.1, fun hc => h12 hc.1, ?_⟩
    ext e; simp only [mem_triArcs, triHasArc, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, h]
    tauto

/-- Canonical private arc `a(I)` of `I ∈ M_priv` (carrying all private competitors of `I`),
defaulting to the first arc of `I` outside `M_priv`. -/
noncomputable def privArc (D : Digraph V) (M : Finset (DirTri D)) (I : DirTri D) : Arc D :=
  if h : ∃ P : DirTri D, IsPrivateComp D M I P then
    (Finset.not_disjoint_iff.mp (by
      have hc : I ∈ contacts D M h.choose := by rw [h.choose_spec.2.2]; exact Finset.mem_singleton_self I
      exact (mem_contacts.mp hc).2)).choose
  else
    ⟨(I.1.1, I.1.2.1), I.2.1⟩

lemma privArc_mem (D : Digraph V) (M : Finset (DirTri D)) (I : DirTri D) :
    privArc D M I ∈ triArcs D I := by
  unfold privArc
  split_ifs with h
  · exact (Finset.not_disjoint_iff.mp (by
      have hc : I ∈ contacts D M h.choose := by rw [h.choose_spec.2.2]; exact Finset.mem_singleton_self I
      exact (mem_contacts.mp hc).2)).choose_spec.2
  · simp [mem_triArcs, triHasArc]

lemma private_comp_mem_privArc {D : Digraph V} {M : Finset (DirTri D)}
    (hM : IsMaxTriPacking D M) {I P : DirTri D} (hP : IsPrivateComp D M I P) :
    privArc D M I ∈ triArcs D P ∧
    ∀ e ∈ triArcs D P, e ∈ triArcs D I → e = privArc D M I := by
  have hex : ∃ Q : DirTri D, IsPrivateComp D M I Q := ⟨P, hP⟩
  have hspec := (Finset.not_disjoint_iff.mp (by
    have hc : I ∈ contacts D M hex.choose := by rw [hex.choose_spec.2.2]; exact Finset.mem_singleton_self I
    exact (mem_contacts.mp hc).2)).choose_spec
  have ha_eq : privArc D M I =
      (Finset.not_disjoint_iff.mp (by
        have hc : I ∈ contacts D M hex.choose := by rw [hex.choose_spec.2.2]; exact Finset.mem_singleton_self I
        exact (mem_contacts.mp hc).2)).choose := by
    simp [privArc, hex]
  have hI_in_c : I ∈ contacts D M P := by rw [hP.2.2]; exact Finset.mem_singleton_self I
  obtain ⟨e₀, he₀P, he₀I⟩ := Finset.not_disjoint_iff.mp (mem_contacts.mp hI_in_c).2
  have heq0 : e₀ = privArc D M I := by
    rw [ha_eq]
    exact private_comp_unique_arc hM hP hex.choose_spec he₀I he₀P hspec.2 hspec.1
  refine ⟨heq0 ▸ he₀P, fun e heP heI => ?_⟩
  rw [ha_eq]
  exact private_comp_unique_arc hM hP hex.choose_spec heI heP hspec.2 hspec.1

/-- Canonical post-private arc `e⁺(I)` immediately following `privArc D M I` around `I`. -/
noncomputable def postPrivArc (D : Digraph V) (M : Finset (DirTri D)) (I : DirTri D) : Arc D :=
  nextTriArc D I (privArc D M I)

/-- Canonical pre-private arc `e⁻(I)` immediately preceding `privArc D M I` around `I`. -/
noncomputable def prePrivArc (D : Digraph V) (M : Finset (DirTri D)) (I : DirTri D) : Arc D :=
  prevTriArc D I (privArc D M I)

/-- Monotone post-private drop set `S⁺ = {e⁺(I) : I ∈ M_priv}`. -/
noncomputable def postPrivDropSet (D : Digraph V) (M : Finset (DirTri D)) : Finset (Arc D) :=
  (privCenters D M).image (postPrivArc D M)

/-- Monotone pre-private drop set `S⁻ = {e⁻(I) : I ∈ M_priv}`. -/
noncomputable def prePrivDropSet (D : Digraph V) (M : Finset (DirTri D)) : Finset (Arc D) :=
  (privCenters D M).image (prePrivArc D M)

lemma postPrivArc_mem (D : Digraph V) (M : Finset (DirTri D)) (I : DirTri D) :
    postPrivArc D M I ∈ triArcs D I :=
  nextTriArc_mem _

lemma prePrivArc_mem (D : Digraph V) (M : Finset (DirTri D)) (I : DirTri D) :
    prePrivArc D M I ∈ triArcs D I :=
  prevTriArc_mem _

lemma postPrivDropSet_subset_packArcs (D : Digraph V) (M : Finset (DirTri D)) :
    postPrivDropSet D M ⊆ packArcs D M := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨I, hI, rfl⟩
  exact Finset.mem_biUnion.mpr ⟨I, privCenters_subset D M hI, postPrivArc_mem D M I⟩

lemma prePrivDropSet_subset_packArcs (D : Digraph V) (M : Finset (DirTri D)) :
    prePrivDropSet D M ⊆ packArcs D M := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨I, hI, rfl⟩
  exact Finset.mem_biUnion.mpr ⟨I, privCenters_subset D M hI, prePrivArc_mem D M I⟩

lemma postPrivDropSet_card {D : Digraph V} {M : Finset (DirTri D)} (hM : IsTriPacking D M) :
    (postPrivDropSet D M).card = (privCenters D M).card := by
  refine Finset.card_image_of_injOn fun I₁ h1 I₂ h2 heq => ?_
  by_contra hne
  exact Finset.disjoint_left.mp (hM I₁ (privCenters_subset D M h1) I₂ (privCenters_subset D M h2) hne)
    (postPrivArc_mem D M I₁) (heq ▸ postPrivArc_mem D M I₂)

lemma prePrivDropSet_card {D : Digraph V} {M : Finset (DirTri D)} (hM : IsTriPacking D M) :
    (prePrivDropSet D M).card = (privCenters D M).card := by
  refine Finset.card_image_of_injOn fun I₁ h1 I₂ h2 heq => ?_
  by_contra hne
  exact Finset.disjoint_left.mp (hM I₁ (privCenters_subset D M h1) I₂ (privCenters_subset D M h2) hne)
    (prePrivArc_mem D M I₁) (heq ▸ prePrivArc_mem D M I₂)

end TrianglePrimitives

/-! ## Section 2: 4-Case Directed Pentagon Rigidity Theorem -/

section PentagonRigidity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact induced embedding of the regular 5-tournament `K₅^reg` (`i → i+1`, `i → i+2` mod 5). -/
def HasRegFiveTour (D : Digraph V) : Prop :=
  ∃ φ : Fin 5 ↪ V, ∀ i j : Fin 5, D.adj (φ i) (φ j) ↔ j = i + 1 ∨ j = i + 2

/-- Helper: decompose a private competitor `P` of `I` into its private arc `a = privArc D M I`
and its two outside arcs `(a.1.2, p)` and `(p, a.1.1)`. -/
private lemma private_comp_outside_arcs {D : Digraph V} {M : Finset (DirTri D)}
    (hM : IsMaxTriPacking D M) {I P : DirTri D} (hP : IsPrivateComp D M I P) :
    ∃ (p : V) (h1 : D.adj (privArc D M I).1.2 p) (h2 : D.adj p (privArc D M I).1.1),
      p ≠ (privArc D M I).1.1 ∧ p ≠ (privArc D M I).1.2 ∧
      triArcs D P = {privArc D M I, ⟨((privArc D M I).1.2, p), h1⟩, ⟨(p, (privArc D M I).1.1), h2⟩} :=
  exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hM hP).1

/-- Any arc shared by private competitors `P₁, P₂` of distinct centers `I₁ ≠ I₂` lies outside
both `triArcs D I₁` and `triArcs D I₂`. -/
private lemma shared_arc_private_comps_outside {D : Digraph V} {M : Finset (DirTri D)}
    {I₁ I₂ P₁ P₂ : DirTri D} (hne : I₁ ≠ I₂)
    (h1 : IsPrivateComp D M I₁ P₁) (h2 : IsPrivateComp D M I₂ P₂)
    {g : Arc D} (hg1 : g ∈ triArcs D P₁) (hg2 : g ∈ triArcs D P₂) :
    g ∉ triArcs D I₁ ∧ g ∉ triArcs D I₂ := by
  constructor
  · intro hgI1
    have hc : I₁ ∈ contacts D M P₂ := mem_contacts.mpr ⟨h1.1, Finset.not_disjoint_iff.mpr ⟨g, hg2, hgI1⟩⟩
    rw [h2.2.2, Finset.mem_singleton] at hc
    exact hne hc
  · intro hgI2
    have hc : I₂ ∈ contacts D M P₁ := mem_contacts.mpr ⟨h2.1, Finset.not_disjoint_iff.mpr ⟨g, hg1, hgI2⟩⟩
    rw [h1.2.2, Finset.mem_singleton] at hc
    exact hne.symm hc

/-- **Case 1 of Directed Pentagon Rigidity — `(e⁺(I₁), e⁺(I₂))` Exclusion:**
If `e⁺(I₁)` and `e⁺(I₂)` meet head-to-tail (`(e⁺(I₁)).head = (e⁺(I₂)).tail`) for distinct
`I₁ ≠ I₂`, then EVERY private competitor `P₁` of `I₁` is arc-disjoint from EVERY private
competitor `P₂` of `I₂`! -/
theorem pentagon_rigidity_post_post {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsMaxTriPacking D M)
    {I₁ I₂ P₁ P₂ : DirTri D} (hne : I₁ ≠ I₂)
    (h1 : IsPrivateComp D M I₁ P₁) (h2 : IsPrivateComp D M I₂ P₂)
    (hht : (postPrivArc D M I₁).1.2 = (postPrivArc D M I₂).1.1) :
    Disjoint (triArcs D P₁) (triArcs D P₂) := by
  rw [Finset.disjoint_left]
  intro g hg1 hg2
  have ⟨hgI1, hgI2⟩ := shared_arc_private_comps_outside hne h1 h2 hg1 hg2
  have hd1 := triArcs_decomp_of_mem (privArc_mem D M I₁)
  have hd2 := triArcs_decomp_of_mem (privArc_mem D M I₂)
  obtain ⟨p₁, hp11, hp12, _, _, hP1_eq⟩ := private_comp_outside_arcs hM h1
  obtain ⟨p₂, hp21, hp22, _, _, hP2_eq⟩ := private_comp_outside_arcs hM h2
  set a₁ := privArc D M I₁
  set a₂ := privArc D M I₂
  set e₁ := postPrivArc D M I₁
  set f₁ := prePrivArc D M I₁
  set e₂ := postPrivArc D M I₂
  have hx : e₁.1.1 = a₁.1.2 := hd1.1
  have hy : e₂.1.1 = a₂.1.2 := hd2.1
  have hyw1 : f₁.1.1 = a₂.1.2 := hd1.2.2.1.symm.trans (hht.trans hy)
  have hw1 : f₁.1.2 = a₁.1.1 := hd1.2.1
  have hg1' : g.1 = (a₁.1.2, p₁) ∨ g.1 = (p₁, a₁.1.1) := by
    have hm : g ∈ ({a₁, ⟨(a₁.1.2, p₁), hp11⟩, ⟨(p₁, a₁.1.1), hp12⟩} : Finset (Arc D)) := hP1_eq ▸ hg1
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hm
    rcases hm with h | h | h
    · exact absurd (Subtype.ext h ▸ privArc_mem D M I₁) hgI1
    · exact Or.inl h
    · exact Or.inr h
  have hg2' : g.1 = (a₂.1.2, p₂) ∨ g.1 = (p₂, a₂.1.1) := by
    have hm : g ∈ ({a₂, ⟨(a₂.1.2, p₂), hp21⟩, ⟨(p₂, a₂.1.1), hp22⟩} : Finset (Arc D)) := hP2_eq ▸ hg2
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hm
    rcases hm with h | h | h
    · exact absurd (Subtype.ext h ▸ privArc_mem D M I₂) hgI2
    · exact Or.inl h
    · exact Or.inr h
  rcases hg1' with hA | hA <;> rcases hg2' with hB | hB
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hxy : e₁.1.1 = e₁.1.2 := hx.trans (hEq.1.trans (hy.symm.trans hht.symm))
    exact D.loopless _ (hxy ▸ e₁.2)
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    -- `p₂ = a₁.1.2 = e₁.1.1`, so `hp21 : D.adj a₂.1.2 p₂` gives `D.adj e₁.1.2 e₁.1.1`!
    have hrev : D.adj e₁.1.2 e₁.1.1 := by
      rw [hht, hy, hx, hEq.1]; exact hp21
    exact hOr _ _ e₁.2 hrev
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    -- `p₁ = a₂.1.2 = f₁.1.1` and `a₁.1.1 = f₁.1.2`, so `g = f₁ ∈ triArcs D I₁`!
    have hgf1 : g = f₁ := Subtype.ext (by
      rw [hA, hEq.1, ← hyw1, ← hw1])
    exact hgI1 (hgf1 ▸ prePrivArc_mem D M I₁)
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    -- `a₁.1.1 = a₂.1.1`, so `f₁ : (a₂.1.2, a₁.1.1)` and `a₂ : (a₂.1.1, a₂.1.2)` form a digon!
    have hfwd : D.adj a₂.1.2 a₂.1.1 := by rw [← hyw1, ← hEq.2, ← hw1]; exact f₁.2
    exact hOr _ _ a₂.2 hfwd

/-- **Case 2 of Directed Pentagon Rigidity — `(e⁻(I₁), e⁻(I₂))` Exclusion:**
If `e⁻(I₁)` and `e⁻(I₂)` meet head-to-tail for distinct `I₁ ≠ I₂`, then EVERY private competitor
`P₁` of `I₁` is arc-disjoint from EVERY private competitor `P₂` of `I₂`! -/
theorem pentagon_rigidity_pre_pre {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsMaxTriPacking D M)
    {I₁ I₂ P₁ P₂ : DirTri D} (hne : I₁ ≠ I₂)
    (h1 : IsPrivateComp D M I₁ P₁) (h2 : IsPrivateComp D M I₂ P₂)
    (hht : (prePrivArc D M I₁).1.2 = (prePrivArc D M I₂).1.1) :
    Disjoint (triArcs D P₁) (triArcs D P₂) := by
  rw [Finset.disjoint_left]
  intro g hg1 hg2
  have ⟨hgI1, hgI2⟩ := shared_arc_private_comps_outside hne h1 h2 hg1 hg2
  have hd1 := triArcs_decomp_of_mem (privArc_mem D M I₁)
  have hd2 := triArcs_decomp_of_mem (privArc_mem D M I₂)
  obtain ⟨p₁, hp11, hp12, _, _, hP1_eq⟩ := private_comp_outside_arcs hM h1
  obtain ⟨p₂, hp21, hp22, _, _, hP2_eq⟩ := private_comp_outside_arcs hM h2
  set a₁ := privArc D M I₁
  set a₂ := privArc D M I₂
  set f₁ := prePrivArc D M I₁
  set e₂ := postPrivArc D M I₂
  set f₂ := prePrivArc D M I₂
  have hy1 : f₁.1.2 = a₁.1.1 := hd1.2.1
  have hz2 : f₂.1.2 = a₂.1.1 := hd2.2.1
  have he2_1 : e₂.1.1 = a₂.1.2 := hd2.1
  have he2_2 : e₂.1.2 = a₁.1.1 := hd2.2.2.1.trans (hht.symm.trans hy1)
  have hg1' : g.1 = (a₁.1.2, p₁) ∨ g.1 = (p₁, a₁.1.1) := by
    have hm : g ∈ ({a₁, ⟨(a₁.1.2, p₁), hp11⟩, ⟨(p₁, a₁.1.1), hp12⟩} : Finset (Arc D)) := hP1_eq ▸ hg1
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hm
    rcases hm with h | h | h
    · exact absurd (Subtype.ext h ▸ privArc_mem D M I₁) hgI1
    · exact Or.inl h
    · exact Or.inr h
  have hg2' : g.1 = (a₂.1.2, p₂) ∨ g.1 = (p₂, a₂.1.1) := by
    have hm : g ∈ ({a₂, ⟨(a₂.1.2, p₂), hp21⟩, ⟨(p₂, a₂.1.1), hp22⟩} : Finset (Arc D)) := hP2_eq ▸ hg2
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hm
    rcases hm with h | h | h
    · exact absurd (Subtype.ext h ▸ privArc_mem D M I₂) hgI2
    · exact Or.inl h
    · exact Or.inr h
  rcases hg1' with hA | hA <;> rcases hg2' with hB | hB
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    -- `a₁.1.2 = a₂.1.2 = e₂.1.1`, while `e₂.1.2 = a₁.1.1`, digon with `a₁ : (a₁.1.1, a₁.1.2)`!
    have hrev : D.adj a₁.1.2 a₁.1.1 := by rw [hEq.1, ← he2_1, ← he2_2]; exact e₂.2
    exact hOr _ _ a₁.2 hrev
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    -- `p₁ = a₂.1.1 = f₂.1.2`, so `hp12 : D.adj p₁ a₁.1.1` gives `D.adj f₂.1.2 f₂.1.1`!
    have hrev : D.adj f₂.1.2 f₂.1.1 := by
      rw [hz2, ← hEq.2, ← hht, hy1]; exact hp12
    exact hOr _ _ f₂.2 hrev
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    -- `p₂ = a₁.1.1 = e₂.1.2`, so `g = (a₂.1.2, a₁.1.1) = e₂ ∈ triArcs D I₂`!
    have hge2 : g = e₂ := Subtype.ext (by rw [hB, ← hEq.2, ← he2_1, ← he2_2])
    exact hgI2 (hge2 ▸ postPrivArc_mem D M I₂)
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    -- `a₁.1.1 = a₂.1.1`, so `f₂.1.1 = f₁.1.2 = a₁.1.1 = a₂.1.1 = f₂.1.2`, loop!
    have hloop : f₂.1.1 = f₂.1.2 := hht.symm.trans (hy1.trans (hEq.2.trans hz2.symm))
    exact D.loopless _ (hloop ▸ f₂.2)

/-- **Case 3 of Directed Pentagon Rigidity — `(e⁻(I₁), e⁺(I₂))` Exclusion:**
If `e⁻(I₁)` and `e⁺(I₂)` meet head-to-tail for distinct `I₁ ≠ I₂`, then EVERY private competitor
`P₁` of `I₁` is arc-disjoint from EVERY private competitor `P₂` of `I₂`! -/
theorem pentagon_rigidity_pre_post {D : Digraph V}
    {M : Finset (DirTri D)} (hM : IsMaxTriPacking D M)
    {I₁ I₂ P₁ P₂ : DirTri D} (hne : I₁ ≠ I₂)
    (h1 : IsPrivateComp D M I₁ P₁) (h2 : IsPrivateComp D M I₂ P₂)
    (hht : (prePrivArc D M I₁).1.2 = (postPrivArc D M I₂).1.1) :
    Disjoint (triArcs D P₁) (triArcs D P₂) := by
  rw [Finset.disjoint_left]
  intro g hg1 hg2
  have ⟨hgI1, hgI2⟩ := shared_arc_private_comps_outside hne h1 h2 hg1 hg2
  have hd1 := triArcs_decomp_of_mem (privArc_mem D M I₁)
  have hd2 := triArcs_decomp_of_mem (privArc_mem D M I₂)
  obtain ⟨p₁, hp11, hp12, _, _, hP1_eq⟩ := private_comp_outside_arcs hM h1
  obtain ⟨p₂, hp21, hp22, _, _, hP2_eq⟩ := private_comp_outside_arcs hM h2
  set a₁ := privArc D M I₁
  set a₂ := privArc D M I₂
  have hy_eq : a₁.1.1 = a₂.1.2 := hd1.2.1.symm.trans (hht.trans hd2.1)
  have hg1' : g.1 = (a₁.1.2, p₁) ∨ g.1 = (p₁, a₁.1.1) := by
    have hm : g ∈ ({a₁, ⟨(a₁.1.2, p₁), hp11⟩, ⟨(p₁, a₁.1.1), hp12⟩} : Finset (Arc D)) := hP1_eq ▸ hg1
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hm
    rcases hm with h | h | h
    · exact absurd (Subtype.ext h ▸ privArc_mem D M I₁) hgI1
    · exact Or.inl h
    · exact Or.inr h
  have hg2' : g.1 = (a₂.1.2, p₂) ∨ g.1 = (p₂, a₂.1.1) := by
    have hm : g ∈ ({a₂, ⟨(a₂.1.2, p₂), hp21⟩, ⟨(p₂, a₂.1.1), hp22⟩} : Finset (Arc D)) := hP2_eq ▸ hg2
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hm
    rcases hm with h | h | h
    · exact absurd (Subtype.ext h ▸ privArc_mem D M I₂) hgI2
    · exact Or.inl h
    · exact Or.inr h
  rcases hg1' with hA | hA <;> rcases hg2' with hB | hB
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    exact D.loopless _ ((hEq.1.trans hy_eq.symm) ▸ a₁.2)
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    -- `p₁ = a₂.1.1`, so `P₁` contains `(p₁, a₁.1.1) = (a₂.1.1, a₂.1.2) = a₂ ∈ triArcs D I₂`!
    have ha2_P1 : a₂ ∈ triArcs D P₁ := by
      have hm : (⟨(p₁, a₁.1.1), hp12⟩ : Arc D) ∈ triArcs D P₁ := by
        rw [hP1_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hEqA : (⟨(p₁, a₁.1.1), hp12⟩ : Arc D) = a₂ := Subtype.ext (Prod.ext hEq.2 hy_eq)
      rwa [hEqA] at hm
    have hc : I₂ ∈ contacts D M P₁ :=
      mem_contacts.mpr ⟨h2.1, Finset.not_disjoint_iff.mpr ⟨a₂, ha2_P1, privArc_mem D M I₂⟩⟩
    rw [h1.2.2, Finset.mem_singleton] at hc
    exact hne.symm hc
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    exact D.loopless _ ((hEq.1.trans hy_eq.symm) ▸ hp12)
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    exact D.loopless _ ((hEq.2.symm.trans hy_eq) ▸ a₂.2)

omit [Fintype V] [DecidableEq V] in
/-- Standalone fast constructor for an induced regular 5-tournament `K₅^reg` from 5 vertices
and its 10 arcs. -/
private lemma hasRegFiveTour_of_ten_arcs {D : Digraph V} (hOr : D.IsOriented)
    {x u₂ y w₁ z : V}
    (h01 : D.adj x u₂) (h02 : D.adj x y) (h12 : D.adj u₂ y) (h13 : D.adj u₂ w₁)
    (h23 : D.adj y w₁) (h24 : D.adj y z) (h34 : D.adj w₁ z) (h30 : D.adj w₁ x)
    (h40 : D.adj z x) (h41 : D.adj z u₂) : HasRegFiveTour D := by
  let v : Fin 5 → V := ![x, u₂, y, w₁, z]
  have hfwd : ∀ i j : Fin 5, (j = i + 1 ∨ j = i + 2) → D.adj (v i) (v j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
    all_goals assumption
  have hinj : Function.Injective v := by
    intro i j heq
    by_contra hne_ij
    have htot : (j = i + 1 ∨ j = i + 2) ∨ (i = j + 1 ∨ i = j + 2) := by
      fin_cases i <;> fin_cases j <;> simp at hne_ij ⊢
    rcases htot with h | h
    · exact D.loopless _ (heq ▸ hfwd i j h)
    · exact D.loopless _ (heq ▸ hfwd j i h)
  refine ⟨⟨v, hinj⟩, fun i j => ⟨fun hadj => ?_, hfwd i j⟩⟩
  by_contra hnot
  have hor : i = j ∨ (i = j + 1 ∨ i = j + 2) := by
    fin_cases i <;> fin_cases j <;> simp at hnot ⊢
  rcases hor with rfl | hrev
  · exact D.loopless _ hadj
  · exact hOr _ _ hadj (hfwd j i hrev)

/-- **Case 4 of Directed Pentagon Rigidity — Unique `(e⁺(I₁), e⁻(I₂))` Contact Forces `K₅^reg`:**
If an outside triangle `T` contains `e⁺(I₁)` and `e⁻(I₂)` meeting head-to-tail for distinct
`I₁ ≠ I₂`, and private competitors `P₁, P₂` share an arc, then `D` contains an induced regular
5-tournament `K₅^reg` (`HasRegFiveTour D`)! -/
theorem pentagon_rigidity_post_pre_forces_K5reg {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsMaxTriPacking D M)
    {I₁ I₂ P₁ P₂ T : DirTri D} (hne : I₁ ≠ I₂)
    (h1 : IsPrivateComp D M I₁ P₁) (h2 : IsPrivateComp D M I₂ P₂)
    (hT1 : postPrivArc D M I₁ ∈ triArcs D T) (hT2 : prePrivArc D M I₂ ∈ triArcs D T)
    (hht : (postPrivArc D M I₁).1.2 = (prePrivArc D M I₂).1.1)
    (hnd : ¬ Disjoint (triArcs D P₁) (triArcs D P₂)) :
    HasRegFiveTour D := by
  obtain ⟨g, hg1, hg2⟩ := Finset.not_disjoint_iff.mp hnd
  have ⟨hgI1, hgI2⟩ := shared_arc_private_comps_outside hne h1 h2 hg1 hg2
  have hd1 := triArcs_decomp_of_mem (privArc_mem D M I₁)
  have hd2 := triArcs_decomp_of_mem (privArc_mem D M I₂)
  obtain ⟨p₁, hp11, hp12, _, _, hP1_eq⟩ := private_comp_outside_arcs hM h1
  obtain ⟨p₂, hp21, hp22, _, _, hP2_eq⟩ := private_comp_outside_arcs hM h2
  set a₁ := privArc D M I₁
  set e₁ := postPrivArc D M I₁
  set f₁ := prePrivArc D M I₁
  set a₂ := privArc D M I₂
  set e₂ := postPrivArc D M I₂
  set f₂ := prePrivArc D M I₂
  have he1_1 : e₁.1.1 = a₁.1.2 := hd1.1
  have hf1_2 : f₁.1.2 = a₁.1.1 := hd1.2.1
  have he1_2 : e₁.1.2 = f₁.1.1 := hd1.2.2.1
  have he2_1 : e₂.1.1 = a₂.1.2 := hd2.1
  have hf2_2 : f₂.1.2 = a₂.1.1 := hd2.2.1
  have he2_2 : e₂.1.2 = f₂.1.1 := hd2.2.2.1
  -- Third arc of `T` closes `(f₂.1.2 → e₁.1.1)`, i.e. `D.adj a₂.1.1 a₁.1.2`!
  have hT_close : D.adj f₂.1.2 e₁.1.1 := by
    obtain ⟨q, hq1, hq2, _, _, hT_eq⟩ := exists_third_vert_of_mem_triArcs hT1
    have hf2_m : f₂ ∈ ({e₁, ⟨(e₁.1.2, q), hq1⟩, ⟨(q, e₁.1.1), hq2⟩} : Finset (Arc D)) := hT_eq ▸ hT2
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hf2_m
    rcases hf2_m with h | h | h
    · exfalso
      have heq_fe : f₂ = e₁ := Subtype.ext h
      have he1_in_I2 : e₁ ∈ triArcs D I₂ := heq_fe ▸ prePrivArc_mem D M I₂
      exact Finset.disjoint_left.mp (hM.1 I₁ h1.1 I₂ h2.1 hne) (postPrivArc_mem D M I₁) he1_in_I2
    · have hq : f₂.1.2 = q := (Prod.mk.inj h).2
      rwa [hq]
    · exfalso; have hloop : f₂.1.1 = e₁.1.2 := hht.symm
      rw [h] at hloop; exact D.loopless _ (hloop ▸ hq1)
  have hg1' : g.1 = (a₁.1.2, p₁) ∨ g.1 = (p₁, a₁.1.1) := by
    have hm : g ∈ ({a₁, ⟨(a₁.1.2, p₁), hp11⟩, ⟨(p₁, a₁.1.1), hp12⟩} : Finset (Arc D)) := hP1_eq ▸ hg1
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hm
    rcases hm with h | h | h
    · exact absurd (Subtype.ext h ▸ privArc_mem D M I₁) hgI1
    · exact Or.inl h
    · exact Or.inr h
  have hg2' : g.1 = (a₂.1.2, p₂) ∨ g.1 = (p₂, a₂.1.1) := by
    have hm : g ∈ ({a₂, ⟨(a₂.1.2, p₂), hp21⟩, ⟨(p₂, a₂.1.1), hp22⟩} : Finset (Arc D)) := hP2_eq ▸ hg2
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hm
    rcases hm with h | h | h
    · exact absurd (Subtype.ext h ▸ privArc_mem D M I₂) hgI2
    · exact Or.inl h
    · exact Or.inr h
  rcases hg1' with hA | hA <;> rcases hg2' with hB | hB
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have he12 : e₁ = e₂ := Subtype.ext (Prod.ext
      (he1_1.trans (hEq.1.trans he2_1.symm)) (hht.trans he2_2.symm))
    have he1_in_I2 : e₁ ∈ triArcs D I₂ := he12.symm ▸ postPrivArc_mem D M I₂
    exact (Finset.disjoint_left.mp (hM.1 I₁ h1.1 I₂ h2.1 hne)
      (postPrivArc_mem D M I₁) he1_in_I2).elim
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hfwd : D.adj e₁.1.1 f₂.1.2 := by
      rw [he1_1, hf2_2, ← hEq.2]; exact hp11
    exact (hOr _ _ hfwd hT_close).elim
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have h01 : D.adj a₁.1.2 a₂.1.2 := by rw [← hEq.1]; exact hp11
    have h02 : D.adj a₁.1.2 e₁.1.2 := by rw [← he1_1]; exact e₁.2
    have h12 : D.adj a₂.1.2 e₁.1.2 := by rw [← he2_1, hht, ← he2_2]; exact e₂.2
    have h13 : D.adj a₂.1.2 a₁.1.1 := by rw [← hEq.1]; exact hp12
    have h23 : D.adj e₁.1.2 a₁.1.1 := by rw [he1_2, ← hf1_2]; exact f₁.2
    have h24 : D.adj e₁.1.2 a₂.1.1 := by rw [hht, ← hf2_2]; exact f₂.2
    have h34 : D.adj a₁.1.1 a₂.1.1 := by rw [hEq.2]; exact hp22
    have h30 : D.adj a₁.1.1 a₁.1.2 := a₁.2
    have h40 : D.adj a₂.1.1 a₁.1.2 := by rw [← hf2_2, ← he1_1]; exact hT_close
    have h41 : D.adj a₂.1.1 a₂.1.2 := a₂.2
    exact hasRegFiveTour_of_ten_arcs hOr h01 h02 h12 h13 h23 h24 h34 h30 h40 h41
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hf12 : f₁ = f₂ := Subtype.ext (Prod.ext
      (he1_2.symm.trans hht) (hf1_2.trans (hEq.2.trans hf2_2.symm)))
    have hf1_in_I2 : f₁ ∈ triArcs D I₂ := hf12.symm ▸ prePrivArc_mem D M I₂
    exact (Finset.disjoint_left.mp (hM.1 I₁ h1.1 I₂ h2.1 hne)
      (prePrivArc_mem D M I₁) hf1_in_I2).elim

/-- **Unified 4-Case Directed Pentagon Rigidity Theorem:**
Packages all four head-to-tail configurations on `{e⁺, e⁻} × {e⁺, e⁻}`:
`(e⁺, e⁺)`, `(e⁻, e⁻)`, and `(e⁻, e⁺)` prohibit shared arcs between private competitors, while
`(e⁺, e⁻)` inside a triangle forces an induced regular 5-tournament `K₅^reg`. -/
theorem directed_pentagon_rigidity_four_cases {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsMaxTriPacking D M)
    {I₁ I₂ P₁ P₂ : DirTri D} (hne : I₁ ≠ I₂)
    (h1 : IsPrivateComp D M I₁ P₁) (h2 : IsPrivateComp D M I₂ P₂) :
    ((postPrivArc D M I₁).1.2 = (postPrivArc D M I₂).1.1 →
      Disjoint (triArcs D P₁) (triArcs D P₂)) ∧
    ((prePrivArc D M I₁).1.2 = (prePrivArc D M I₂).1.1 →
      Disjoint (triArcs D P₁) (triArcs D P₂)) ∧
    ((prePrivArc D M I₁).1.2 = (postPrivArc D M I₂).1.1 →
      Disjoint (triArcs D P₁) (triArcs D P₂)) ∧
    (∀ T : DirTri D, postPrivArc D M I₁ ∈ triArcs D T → prePrivArc D M I₂ ∈ triArcs D T →
      (postPrivArc D M I₁).1.2 = (prePrivArc D M I₂).1.1 →
      ¬ Disjoint (triArcs D P₁) (triArcs D P₂) → HasRegFiveTour D) :=
  ⟨pentagon_rigidity_post_post hOr hM hne h1 h2,
   pentagon_rigidity_pre_pre hOr hM hne h1 h2,
   pentagon_rigidity_pre_post hM hne h1 h2,
   fun _ hT1 hT2 hht hnd => pentagon_rigidity_post_pre_forces_K5reg hOr hM hne h1 h2 hT1 hT2 hht hnd⟩

end PentagonRigidity

/-! ## Section 3: Oriented Monotone Drop Covers (`C⁺` and `C⁻`) -/

section MonotoneDrop

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Common monotone-drop validity proof parameterized by a canonical choice `drop : DirTri D → Arc D`
picking a non-private arc of each `I ∈ M_priv` whose head-to-tail pairs keep private competitors
disjoint. -/
private lemma monotone_drop_isTriCover {D : Digraph V} {M : Finset (DirTri D)}
    (hM : IsMaxTriPacking D M)
    (drop : DirTri D → Arc D)
    (hdrop_mem : ∀ I ∈ privCenters D M, drop I ∈ triArcs D I)
    (hdrop_ne_priv : ∀ I ∈ privCenters D M, drop I ≠ privArc D M I)
    (hdrop_rigid : ∀ {I₁ I₂ P₁ P₂ : DirTri D}, I₁ ≠ I₂ →
      IsPrivateComp D M I₁ P₁ → IsPrivateComp D M I₂ P₂ →
      (drop I₁).1.2 = (drop I₂).1.1 → Disjoint (triArcs D P₁) (triArcs D P₂)) :
    IsTriCover D (allDirTris D) (packArcs D M \ (privCenters D M).image drop) := by
  let S : Finset (Arc D) := (privCenters D M).image drop
  intro T _ hdisj
  have hT_sub_S : ∀ e ∈ triArcs D T, e ∈ packArcs D M → e ∈ S := fun e heT heM => by
    by_contra hnotS
    exact Finset.disjoint_left.mp hdisj heT (Finset.mem_sdiff.mpr ⟨heM, hnotS⟩)
  -- Every contact `I ∈ contacts D M T` lies in `M_priv` and meets `T` solely at `drop I`!
  have hC_prop : ∀ I ∈ contacts D M T,
      I ∈ privCenters D M ∧ drop I ∈ triArcs D T ∧
      ∀ e ∈ triArcs D T, e ∈ triArcs D I → e = drop I := by
    intro I hI
    rcases mem_contacts.mp hI with ⟨hIM, hnd⟩
    obtain ⟨e₀, he₀T, he₀I⟩ := Finset.not_disjoint_iff.mp hnd
    have he₀S : e₀ ∈ S := hT_sub_S e₀ he₀T (Finset.mem_biUnion.mpr ⟨I, hIM, he₀I⟩)
    obtain ⟨J, hJpriv, hJe₀⟩ := Finset.mem_image.mp he₀S
    have hIJ : I = J := by
      by_contra hne
      exact Finset.disjoint_left.mp (hM.1 I hIM J (privCenters_subset D M hJpriv) hne)
        he₀I (hJe₀ ▸ hdrop_mem J hJpriv)
    subst hIJ
    refine ⟨hJpriv, hJe₀ ▸ he₀T, fun e heT heI => ?_⟩
    have heS : e ∈ S := hT_sub_S e heT (Finset.mem_biUnion.mpr ⟨I, hIM, heI⟩)
    obtain ⟨K, hKpriv, hKe⟩ := Finset.mem_image.mp heS
    have hIK : I = K := by
      by_contra hne
      exact Finset.disjoint_left.mp (hM.1 I hIM K (privCenters_subset D M hKpriv) hne)
        heI (hKe ▸ hdrop_mem K hKpriv)
    exact (hIK ▸ hKe).symm
  have hT_not_M : T ∉ M := fun hTM => by
    have hTc : T ∈ contacts D M T := mem_contacts.mpr ⟨hTM, fun hd => by
      obtain ⟨e, he⟩ := triArcs_nonempty T; exact Finset.disjoint_left.mp hd he he⟩
    have hTp := hC_prop T hTc
    have hpriv_eq := hTp.2.2 (privArc D M T) (privArc_mem D M T) (privArc_mem D M T)
    exact hdrop_ne_priv T hTp.1 hpriv_eq.symm
  -- Choose a private competitor `P(I)` for every contact `I ∈ contacts D M T`.
  let C := contacts D M T
  have hC_ne : C.Nonempty := contacts_nonempty_of_isMax hM T
  have hexP : ∀ I : {I // I ∈ C}, ∃ P : DirTri D, IsPrivateComp D M I.1 P := fun I =>
    (Finset.mem_filter.mp (hC_prop I.1 I.2).1).2
  choose P hP using hexP
  -- 1. Every `P I` is arc-disjoint from `T` (by no-incidence-6-cycle!).
  have hP_disj_T : ∀ I : {I // I ∈ C}, Disjoint (triArcs D (P I)) (triArcs D T) := by
    intro I
    rw [Finset.disjoint_left]
    intro f hfP hfT
    have hTI_ne : T ≠ I.1 := fun h => hT_not_M (h ▸ (hP I).1)
    have hpriv_P : privArc D M I.1 ∈ triArcs D (P I) := (private_comp_mem_privArc hM (hP I)).1
    have hdrop_T : drop I.1 ∈ triArcs D T := (hC_prop I.1 I.2).2.1
    have hne_ad : privArc D M I.1 ≠ drop I.1 := (hdrop_ne_priv I.1 (hC_prop I.1 I.2).1).symm
    have hf_not_I : f ∉ triArcs D I.1 := fun hfI => by
      have h1 : f = privArc D M I.1 := (private_comp_mem_privArc hM (hP I)).2 f hfP hfI
      have h2 : f = drop I.1 := (hC_prop I.1 I.2).2.2 f hfT hfI
      exact hne_ad (h1.symm.trans h2)
    exact no_oriented_incidence_six_cycle (hP I).2.1 hTI_ne hne_ad
      (privArc_mem D M I.1) (hdrop_mem I.1 (hC_prop I.1 I.2).1)
      hpriv_P hdrop_T hfP hfT hf_not_I
  -- 2. For distinct contacts `I₁ ≠ I₂`, `P I₁` and `P I₂` are arc-disjoint (by rigidity!).
  have hP_disj_P : ∀ I₁ I₂ : {I // I ∈ C}, I₁ ≠ I₂ →
      Disjoint (triArcs D (P I₁)) (triArcs D (P I₂)) := by
    intro I₁ I₂ hne_sub
    have hne : I₁.1 ≠ I₂.1 := fun h => hne_sub (Subtype.ext h)
    have hd_ne : drop I₁.1 ≠ drop I₂.1 := fun h =>
      Finset.disjoint_left.mp (hM.1 I₁.1 (hP I₁).1 I₂.1 (hP I₂).1 hne)
        (hdrop_mem I₁.1 (hC_prop I₁.1 I₁.2).1) (h ▸ hdrop_mem I₂.1 (hC_prop I₂.1 I₂.2).1)
    rcases two_distinct_triArcs_head_to_tail hd_ne
        (hC_prop I₁.1 I₁.2).2.1 (hC_prop I₂.1 I₂.2).2.1 with h12 | h21
    · exact hdrop_rigid hne (hP I₁) (hP I₂) h12
    · exact (hdrop_rigid hne.symm (hP I₂) (hP I₁) h21).symm
  -- 3. Replace `C` in `M` by `insert T (image P)` to obtain a packing of size `M.card + 1`!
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
  have hPs_disj_M : Disjoint Ps (M \ C) := by
    rw [Finset.disjoint_left]
    intro Q hQPs hQM
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hQPs
    have hP_in_M : P I ∈ M := (Finset.mem_sdiff.mp hQM).1
    have hc : P I ∈ contacts D M (P I) := mem_contacts.mpr ⟨hP_in_M, fun hd => by
      obtain ⟨e, he⟩ := triArcs_nonempty (P I); exact Finset.disjoint_left.mp hd he he⟩
    rw [(hP I).2.2, Finset.mem_singleton] at hc
    exact (hP I).2.1 hc
  have hT_not_Msdiff : T ∉ M \ C := fun h => hT_not_M (Finset.mem_sdiff.mp h).1
  let M' : Finset (DirTri D) := insert T (Ps ∪ (M \ C))
  have hM'_pack : IsTriPacking D M' := by
    intro t₁ ht1 t₂ ht2 htne
    have hP_disj_rest : ∀ (I : {I // I ∈ C}) (J : DirTri D), J ∈ M \ C →
        Disjoint (triArcs D (P I)) (triArcs D J) := fun I J hJ => by
      by_contra hnd
      have hc : J ∈ contacts D M (P I) := mem_contacts.mpr ⟨(Finset.mem_sdiff.mp hJ).1, hnd⟩
      rw [(hP I).2.2, Finset.mem_singleton] at hc
      exact (Finset.mem_sdiff.mp hJ).2 (hc ▸ I.2)
    have hT_disj_rest : ∀ J ∈ M \ C, Disjoint (triArcs D T) (triArcs D J) := fun J hJ => by
      by_contra hnd
      exact (Finset.mem_sdiff.mp hJ).2 (mem_contacts.mpr ⟨(Finset.mem_sdiff.mp hJ).1, hnd⟩)
    simp only [M', Finset.mem_insert, Finset.mem_union] at ht1 ht2
    rcases ht1 with rfl | h1P | h1R <;> rcases ht2 with rfl | h2P | h2R
    · exact absurd rfl htne
    · obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp h2P; exact (hP_disj_T I).symm
    · exact hT_disj_rest t₂ h2R
    · obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp h1P; exact hP_disj_T I
    · obtain ⟨I₁, _, rfl⟩ := Finset.mem_image.mp h1P
      obtain ⟨I₂, _, rfl⟩ := Finset.mem_image.mp h2P
      exact hP_disj_P I₁ I₂ (fun heq => htne (congrArg P heq))
    · obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp h1P; exact hP_disj_rest I t₂ h2R
    · exact (hT_disj_rest t₁ h1R).symm
    · obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp h2P; exact (hP_disj_rest I t₁ h1R).symm
    · exact hM.1 t₁ (Finset.mem_sdiff.mp h1R).1 t₂ (Finset.mem_sdiff.mp h2R).1 htne
  have hC_sub_M : C ⊆ M := Finset.filter_subset _ M
  have hM'_card : M'.card = M.card + 1 := by
    dsimp only [M']
    rw [Finset.card_insert_of_notMem (by simp [hT_not_Ps, hT_not_Msdiff]),
      Finset.card_union_of_disjoint hPs_disj_M, hPs_card,
      Finset.card_sdiff_of_subset hC_sub_M]
    have hle : C.card ≤ M.card := Finset.card_le_card hC_sub_M
    omega
  have hle := hM.2 M' hM'_pack
  omega

/-- **Oriented Monotone Post-Private Drop Cover (`oriented_monotone_drop_post_cover`):**
Dropping the canonical post-private arc `e⁺(I)` from every active center `I ∈ M_priv` yields
a valid triangle cover `C⁺ = A(M) \ S⁺` of ALL directed triangles in `D`, of exact cardinality
`2 |M_priv| + 3 |M_free|`. -/
theorem oriented_monotone_drop_post_cover {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsMaxTriPacking D M) :
    IsTriCover D (allDirTris D) (packArcs D M \ postPrivDropSet D M) ∧
    (packArcs D M \ postPrivDropSet D M).card =
      2 * (privCenters D M).card + 3 * (freeCenters D M).card := by
  refine ⟨monotone_drop_isTriCover hM (postPrivArc D M)
    (fun I _ => postPrivArc_mem D M I)
    (fun I _ => (triArcs_decomp_of_mem (privArc_mem D M I)).2.2.2.1)
    (fun hne h1 h2 hht => pentagon_rigidity_post_post hOr hM hne h1 h2 hht), ?_⟩
  rw [Finset.card_sdiff_of_subset (postPrivDropSet_subset_packArcs D M),
    packArcs_card hM.1, postPrivDropSet_card hM.1, ← card_priv_add_free D M]
  omega

/-- Short alias for the post-private monotone drop cover (`oriented_monotone_drop_priv_cover`). -/
theorem oriented_monotone_drop_priv_cover {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsMaxTriPacking D M) :
    IsTriCover D (allDirTris D) (packArcs D M \ postPrivDropSet D M) :=
  (oriented_monotone_drop_post_cover hOr hM).1

/-- **Oriented Monotone Pre-Private Drop Cover (`oriented_monotone_drop_pre_cover`):**
Symmetrically, dropping the canonical pre-private arc `e⁻(I)` from every active center
`I ∈ M_priv` yields a valid triangle cover `C⁻ = A(M) \ S⁻` of ALL directed triangles in `D`,
of exact cardinality `2 |M_priv| + 3 |M_free|`. -/
theorem oriented_monotone_drop_pre_cover {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsMaxTriPacking D M) :
    IsTriCover D (allDirTris D) (packArcs D M \ prePrivDropSet D M) ∧
    (packArcs D M \ prePrivDropSet D M).card =
      2 * (privCenters D M).card + 3 * (freeCenters D M).card := by
  refine ⟨monotone_drop_isTriCover hM (prePrivArc D M)
    (fun I _ => prePrivArc_mem D M I)
    (fun I _ => (triArcs_decomp_of_mem (privArc_mem D M I)).2.2.2.2.1)
    (fun hne h1 h2 hht => pentagon_rigidity_pre_pre hOr hM hne h1 h2 hht), ?_⟩
  rw [Finset.card_sdiff_of_subset (prePrivDropSet_subset_packArcs D M),
    packArcs_card hM.1, prePrivDropSet_card hM.1, ← card_priv_add_free D M]
  omega

end MonotoneDrop

/-! ## Section 4: Universal Bipartite Cut Drop Cover & Unbounded-Multiplicity `2 |M|` Closure -/

section BipartiteCutDrop

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Non-private packing arcs eligible for bipartite cut dropping: `A(M) \ {a(I) : I ∈ M_priv}`. -/
noncomputable def eligibleDropArcs (D : Digraph V) (M : Finset (DirTri D)) : Finset (Arc D) :=
  packArcs D M \ (privCenters D M).image (privArc D M)

lemma eligibleDropArcs_card {D : Digraph V} {M : Finset (DirTri D)} (hM : IsTriPacking D M) :
    (eligibleDropArcs D M).card = 2 * (privCenters D M).card + 3 * (freeCenters D M).card := by
  have hsub : (privCenters D M).image (privArc D M) ⊆ packArcs D M := by
    intro e he; rcases Finset.mem_image.mp he with ⟨I, hI, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨I, privCenters_subset D M hI, privArc_mem D M I⟩
  have hcard_img : ((privCenters D M).image (privArc D M)).card = (privCenters D M).card := by
    refine Finset.card_image_of_injOn fun I₁ h1 I₂ h2 heq => ?_
    by_contra hne
    exact Finset.disjoint_left.mp (hM I₁ (privCenters_subset D M h1) I₂ (privCenters_subset D M h2) hne)
      (privArc_mem D M I₁) (heq ▸ privArc_mem D M I₂)
  rw [eligibleDropArcs, Finset.card_sdiff_of_subset hsub, packArcs_card hM, hcard_img,
    ← card_priv_add_free D M]
  omega

/-- The bipartite cut drop set `S(b)` for a vertex 2-coloring `b : V → Bool` (`L = b⁻¹(false)`,
`R = b⁻¹(true)`): all eligible non-private packing arcs directed from `L` to `R`. -/
noncomputable def cutDropSet (D : Digraph V) (M : Finset (DirTri D)) (b : V → Bool) :
    Finset (Arc D) :=
  (eligibleDropArcs D M).filter fun e => b e.1.1 = false ∧ b e.1.2 = true

/-- The bipartite cut drop cover `C(b) := A(M) \ S(b)`. -/
noncomputable def cutDropCover (D : Digraph V) (M : Finset (DirTri D)) (b : V → Bool) :
    Finset (Arc D) :=
  packArcs D M \ cutDropSet D M b

lemma cutDropSet_subset_packArcs (D : Digraph V) (M : Finset (DirTri D)) (b : V → Bool) :
    cutDropSet D M b ⊆ packArcs D M :=
  (Finset.filter_subset _ _).trans Finset.sdiff_subset

/-- **Universal Bipartite Cut Drop Validity (`cutDropCover_isTriCover`):**
For EVERY vertex bipartition `b : V → Bool`, `C(b) = A(M) \ S(b)` is a valid triangle cover
of ALL directed triangles of `D`. -/
theorem cutDropCover_isTriCover {D : Digraph V} {M : Finset (DirTri D)}
    (hM : IsMaxTriPacking D M) (b : V → Bool) :
    IsTriCover D (allDirTris D) (cutDropCover D M b) := by
  intro T _ hdisj
  have hT_sub_S : ∀ e ∈ triArcs D T, e ∈ packArcs D M → e ∈ cutDropSet D M b := fun e heT heM => by
    by_contra hnot
    exact Finset.disjoint_left.mp hdisj heT (Finset.mem_sdiff.mpr ⟨heM, hnot⟩)
  -- No two distinct arcs of `T` can both lie in `cutDropSet D M b` (no directed 2-paths!).
  have huniq : ∀ e₁ ∈ triArcs D T, e₁ ∈ packArcs D M →
      ∀ e₂ ∈ triArcs D T, e₂ ∈ packArcs D M → e₁ = e₂ := by
    intro e₁ he1T he1M e₂ he2T he2M
    by_contra hne
    have hs1 := (Finset.mem_filter.mp (hT_sub_S e₁ he1T he1M)).2
    have hs2 := (Finset.mem_filter.mp (hT_sub_S e₂ he2T he2M)).2
    rcases two_distinct_triArcs_head_to_tail hne he1T he2T with h12 | h21
    · have hEq : b e₁.1.2 = b e₂.1.1 := congrArg b h12
      rw [hs1.2, hs2.1] at hEq; exact Bool.noConfusion hEq
    · have hEq : b e₂.1.2 = b e₁.1.1 := congrArg b h21
      rw [hs2.2, hs1.1] at hEq; exact Bool.noConfusion hEq
  obtain ⟨I, hIC⟩ := contacts_nonempty_of_isMax hM T
  rcases mem_contacts.mp hIC with ⟨hIM, hnd⟩
  obtain ⟨e₀, he₀T, he₀I⟩ := Finset.not_disjoint_iff.mp hnd
  have he₀M : e₀ ∈ packArcs D M := Finset.mem_biUnion.mpr ⟨I, hIM, he₀I⟩
  have hTI_ne : T ≠ I := fun heq => by
    subst heq
    have hcard : (triArcs D T).card = 3 := triArcs_card T
    have hsub : triArcs D T ⊆ {e₀} := fun e he =>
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
  have hI_priv : I ∈ privCenters D M := Finset.mem_filter.mpr ⟨hIM, ⟨T, hP⟩⟩
  have he₀_priv : e₀ = privArc D M I := (private_comp_mem_privArc hM hP).2 e₀ he₀T he₀I
  have he₀_in_S := hT_sub_S e₀ he₀T he₀M
  have he₀_elig := (Finset.mem_filter.mp he₀_in_S).1
  exact (Finset.mem_sdiff.mp he₀_elig).2
    (Finset.mem_image.mpr ⟨I, hI_priv, he₀_priv.symm⟩)

/-- Exact fiber count: for any pair of distinct vertices `u ≠ v`, exactly `1/4` of all vertex
2-colorings `b : V → Bool` satisfy `b u = false ∧ b v = true`. -/
lemma four_mul_card_cut_bipartitions {u v : V} (huv : u ≠ v) :
    4 * (Finset.univ.filter fun b : V → Bool => b u = false ∧ b v = true).card =
      Fintype.card (V → Bool) := by
  let fiber (p : Bool × Bool) : Finset (V → Bool) :=
    Finset.univ.filter fun b => b u = p.1 ∧ b v = p.2
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Bool × Bool)) : Set (Bool × Bool)) fiber := by
    intro p₁ _ p₂ _ hne
    exact Finset.disjoint_filter.mpr fun b _ h1 h2 =>
      hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hcov : (Finset.univ : Finset (Bool × Bool)).biUnion fiber = Finset.univ := by
    ext b
    simp only [fiber, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]
    exact ⟨(b u, b v), rfl, rfl⟩
  have hcard_eq : ∀ p : Bool × Bool, (fiber p).card = (fiber (false, true)).card := by
    intro ⟨a, c⟩
    let flip : (V → Bool) → (V → Bool) := fun b x =>
      if x = u then (if a = false then b x else !b x)
      else if x = v then (if c = true then b x else !b x)
      else b x
    have hinv : ∀ b : V → Bool, flip (flip b) = b := by
      intro b; funext x; dsimp only [flip]
      by_cases hxu : x = u
      · subst hxu; cases a <;> simp
      · by_cases hxv : x = v
        · subst hxv; cases c <;> simp [hxu]
        · simp [hxu, hxv]
    refine Finset.card_bij (fun b _ => flip b) ?_ ?_ ?_
    · intro b hb
      rcases (Finset.mem_filter.mp hb).2 with ⟨hbu, hbv⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp only [flip]; simp only [↓reduceIte, hbu]; cases a <;> rfl
      · dsimp only [flip]; simp only [huv.symm, ↓reduceIte, hbv]; cases c <;> rfl
    · intro b₁ _ b₂ _ hEq
      have := congrArg flip hEq
      rwa [hinv, hinv] at this
    · intro b hb
      rcases (Finset.mem_filter.mp hb).2 with ⟨hbu, hbv⟩
      refine ⟨flip b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hinv b⟩
      · dsimp only [flip]; simp only [↓reduceIte, hbu]; cases a <;> rfl
      · dsimp only [flip]; simp only [huv.symm, ↓reduceIte, hbv]; cases c <;> rfl
  have htot : Fintype.card (V → Bool) = ∑ p : Bool × Bool, (fiber p).card := by
    rw [← Finset.card_univ, ← hcov, Finset.card_biUnion hdisj]
  rw [htot, Finset.sum_congr rfl fun p _ => hcard_eq p, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, smul_eq_mul]

/-- **Exact Double-Counting Identity for `cutDropSet`:**
`4 * ∑ b, |S(b)| = (2 |M_priv| + 3 |M_free|) * 2^|V|`. -/
theorem sum_card_cutDropSet_eq {D : Digraph V} {M : Finset (DirTri D)} (hM : IsTriPacking D M) :
    4 * ∑ b : V → Bool, (cutDropSet D M b).card =
      (2 * (privCenters D M).card + 3 * (freeCenters D M).card) * Fintype.card (V → Bool) := by
  have hswap : ∑ b : V → Bool, (cutDropSet D M b).card =
      ∑ e ∈ eligibleDropArcs D M,
        (Finset.univ.filter fun b : V → Bool => b e.1.1 = false ∧ b e.1.2 = true).card := by
    simp only [cutDropSet, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, Finset.mul_sum]
  have hterm : ∀ e ∈ eligibleDropArcs D M,
      4 * (Finset.univ.filter fun b : V → Bool => b e.1.1 = false ∧ b e.1.2 = true).card =
        Fintype.card (V → Bool) := fun e _ =>
    four_mul_card_cut_bipartitions (fun heq => D.loopless _ (heq ▸ e.2))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, eligibleDropArcs_card hM]

/-- **Universal Bipartite Cut Drop Cover (`oriented_bipartite_cut_drop_cover`):**
For EVERY finite loopless oriented graph `D` and EVERY maximum directed triangle packing `M`,
there exists a triangle cover `C ⊆ packArcs D M` satisfying
`4 * C.card ≤ 10 * |M_priv| + 9 * |M_free|` (i.e., `|C| ≤ (5/2) |M_priv| + (9/4) |M_free|`). -/
theorem oriented_bipartite_cut_drop_cover {D : Digraph V} (_hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsMaxTriPacking D M) :
    ∃ C ⊆ packArcs D M, IsTriCover D (allDirTris D) C ∧
      4 * C.card ≤ 10 * (privCenters D M).card + 9 * (freeCenters D M).card := by
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨b₀, _, hb₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (V → Bool))
    (fun b => (cutDropSet D M b).card) hne
  have hcard_pos : 0 < Fintype.card (V → Bool) := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  have hmul : (2 * (privCenters D M).card + 3 * (freeCenters D M).card) * Fintype.card (V → Bool) ≤
      (4 * (cutDropSet D M b₀).card) * Fintype.card (V → Bool) := by
    rw [← sum_card_cutDropSet_eq hM.1]
    calc 4 * ∑ b : V → Bool, (cutDropSet D M b).card
        ≤ 4 * ∑ _b : V → Bool, (cutDropSet D M b₀).card :=
          Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun b _ => hb₀_max b (Finset.mem_univ b))
      _ = 4 * (Fintype.card (V → Bool) * (cutDropSet D M b₀).card) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = (4 * (cutDropSet D M b₀).card) * Fintype.card (V → Bool) := by ring
  have hdrop_ge : 2 * (privCenters D M).card + 3 * (freeCenters D M).card ≤
      4 * (cutDropSet D M b₀).card := Nat.le_of_mul_le_mul_right hmul hcard_pos
  refine ⟨cutDropCover D M b₀, Finset.sdiff_subset, cutDropCover_isTriCover hM b₀, ?_⟩
  have hsub := cutDropSet_subset_packArcs D M b₀
  have hcov_card : (cutDropCover D M b₀).card + (cutDropSet D M b₀).card = (packArcs D M).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hpack_card : (packArcs D M).card = 3 * (privCenters D M).card + 3 * (freeCenters D M).card := by
    rw [packArcs_card hM.1, ← card_priv_add_free D M]; omega
  omega

/-- **Exact `2 |M|` Sub-Packing Closure on 2-Colorable Free Packings (Unbounded Multiplicity!):**
Whenever `M_priv = ∅` and `M` admits a proper 2-coloring `b : V → Bool` (no triangle of `M` is
monochromatic under `b`), `cutDropCover D M b ⊆ packArcs D M` is a valid triangle cover of ALL
directed triangles in `D` of exact cardinality `2 * M.card`! -/
theorem oriented_twoColorable_free_exact_two_cover {D : Digraph V}
    {M : Finset (DirTri D)} (hM : IsMaxTriPacking D M)
    (hpriv : privCenters D M = ∅)
    (b : V → Bool) (h2col : ∀ I ∈ M, ∃ u ∈ triVerts D I, ∃ v ∈ triVerts D I, b u ≠ b v) :
    cutDropCover D M b ⊆ packArcs D M ∧
    IsTriCover D (allDirTris D) (cutDropCover D M b) ∧
    (cutDropCover D M b).card = 2 * M.card := by
  have helig : eligibleDropArcs D M = packArcs D M := by
    simp [eligibleDropArcs, hpriv]
  -- Every non-monochromatic directed triangle `I ∈ M` has EXACTLY ONE `L → R` cut arc!
  have hcard_one : ∀ I ∈ M,
      ((triArcs D I).filter fun e => b e.1.1 = false ∧ b e.1.2 = true).card = 1 := by
    intro I hIM
    let e1 : Arc D := ⟨(I.1.1, I.1.2.1), I.2.1⟩
    let e2 : Arc D := ⟨(I.1.2.1, I.1.2.2), I.2.2.1⟩
    let e3 : Arc D := ⟨(I.1.2.2, I.1.1), I.2.2.2.1⟩
    have ⟨h12, h23, h31⟩ := dirTri_verts_ne I
    have hne12 : e1 ≠ e2 := fun h => h12 (congrArg (fun a : Arc D => a.1.1) h)
    have hne13 : e1 ≠ e3 := fun h => h31.symm (congrArg (fun a : Arc D => a.1.1) h)
    have hne23 : e2 ≠ e3 := fun h => h23 (congrArg (fun a : Arc D => a.1.1) h)
    have hset : triArcs D I = {e1, e2, e3} := by
      ext e; simp only [triArcs, Finset.mem_filter, Finset.mem_univ, true_and, triHasArc,
        Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, e1, e2, e3]
    have hnot_mono : ¬ (b I.1.1 = b I.1.2.1 ∧ b I.1.2.1 = b I.1.2.2) := by
      rintro ⟨hba, hbc⟩
      obtain ⟨u, hu, v, hv, hne⟩ := h2col I hIM
      simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all
    rw [hset, Finset.card_filter,
      Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_insert (by simp [hne23]),
      Finset.sum_singleton]
    dsimp only [e1, e2, e3]
    cases hb1 : b I.1.1 <;> cases hb2 : b I.1.2.1 <;> cases hb3 : b I.1.2.2
    · exact absurd ⟨hb1.trans hb2.symm, hb2.trans hb3.symm⟩ hnot_mono
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd ⟨hb1.trans hb2.symm, hb2.trans hb3.symm⟩ hnot_mono
  have hS_decomp : cutDropSet D M b =
      M.biUnion (fun I => (triArcs D I).filter fun e => b e.1.1 = false ∧ b e.1.2 = true) := by
    ext e
    simp only [cutDropSet, helig, packArcs, Finset.mem_filter, Finset.mem_biUnion]
    tauto
  have hS_card : (cutDropSet D M b).card = M.card := by
    rw [hS_decomp, Finset.card_biUnion (fun I₁ h1 I₂ h2 hne =>
      (hM.1 I₁ h1 I₂ h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.sum_congr rfl hcard_one, Finset.sum_const, smul_eq_mul, mul_one]
  refine ⟨Finset.sdiff_subset, cutDropCover_isTriCover hM b, ?_⟩
  rw [cutDropCover, Finset.card_sdiff_of_subset (cutDropSet_subset_packArcs D M b),
    packArcs_card hM.1, hS_card]
  omega

/-- **Universal Sub-Packing `12 / 5` Cover Corollary (`oriented_subpacking_twelve_fifths_cover`):**
Blending `oriented_monotone_drop_post_cover` (`2 |M_priv| + 3 |M_free|`) and
`oriented_bipartite_cut_drop_cover` (`(5/2) |M_priv| + (9/4) |M_free|`) yields, for EVERY
finite loopless oriented graph `D` and maximum packing `M` (arbitrary multiplicity & density),
a sub-packing triangle cover `C ⊆ packArcs D M` satisfying `5 * C.card ≤ 12 * M.card`. -/
theorem oriented_subpacking_twelve_fifths_cover {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsMaxTriPacking D M) :
    ∃ C ⊆ packArcs D M, IsTriCover D (allDirTris D) C ∧ 5 * C.card ≤ 12 * M.card := by
  obtain ⟨hC1_cov, hC1_card⟩ := oriented_monotone_drop_post_cover hOr hM
  obtain ⟨C₂, hC2_sub, hC2_cov, hC2_card⟩ := oriented_bipartite_cut_drop_cover hOr hM
  have hsum : (privCenters D M).card + (freeCenters D M).card = M.card := card_priv_add_free D M
  by_cases hle : (packArcs D M \ postPrivDropSet D M).card ≤ C₂.card
  · refine ⟨packArcs D M \ postPrivDropSet D M, Finset.sdiff_subset, hC1_cov, ?_⟩
    omega
  · refine ⟨C₂, hC2_sub, hC2_cov, ?_⟩
    omega

end BipartiteCutDrop

end DATG.Core.OrientedPackingDrops
