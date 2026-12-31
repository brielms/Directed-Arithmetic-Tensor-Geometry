/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.InCyclePacking
import Mathlib.Tactic

/-!
# DATG.Core.IntersectingTriangles — Universal Two-Vertex Transversals for Intersecting Orientations

Pure hypergraph and directed-graph theory engine establishing that every finite loopless oriented
digraph whose directed triangles are pairwise intersecting admits a `2`-vertex transversal hitting
every directed triangle, together with the exact `4`-way structural classification at transversal
number `2` and the Paley-`7` Fano-subfamily sharpness control:

1. **Section 1 — `3`-Uniform Hypergraph `7`-Vertex Kernel Lemma:**
   - `IsThreeUniform`, `IsIntersecting`, `IsHyperTransversal`, `HasNoTwoTransversal`.
   - `intersecting_threeUniform_tau_three_kernel_le_seven`: every finite intersecting `3`-uniform
     hypergraph with no `2`-element transversal contains an intersecting subhypergraph with no
     `2`-element transversal supported on at most `7` vertices.
2. **Section 2 — Pure-Kernel `Fin 7` Orientation Refutation Certificate:**
   - `49`-bit arc-mask semantics on `Fin 7`, structural-recursion refutation tree verifier
     (`RefuteTree`, `RefuteList`, `checkTree`, `checkConfig`) certified by pure-kernel reduction
     across the four canonical `4`-triangle configurations.
   - `no_fin7_intersecting_orientation_tau_ge_three`: no oriented digraph on `Fin 7` has pairwise
     intersecting directed triangles and no `2`-element directed-triangle transversal.
3. **Section 3 — Universal Two-Vertex Triangle Transversal Theorem (All Orders):**
   - `triangleHypergraph`: the `3`-uniform hypergraph of directed-triangle vertex sets.
   - `exists_finset_card_le_two_triangle_transversal_of_intersecting` and
     `exists_two_vertex_triangle_transversal_of_intersecting`: every finite oriented digraph whose
     directed triangles pairwise intersect admits a `2`-vertex transversal hitting every directed
     triangle.
4. **Section 4 — Exact `4`-Way Classification at Transversal Number `2`:**
   - `crossIntersecting_twoUniform_four_way_classification`: exact `4`-way dichotomy for nonempty
     cross-intersecting `2`-uniform hypergraphs.
   - `avoidingTriangleSets`, `linkGraph`, and `intersecting_tau_two_four_way_classification`: exact
     `4`-way structural classification of triangle-intersecting orientations with a tight
     `2`-vertex transversal.
5. **Section 5 — Paley-`7` Fano-Subfamily Sharpness Control:**
   - `paley7`, `fanoSubfamily`, and `paley7_fano_subfamily_control`: certifies that the `7`-vertex
     Paley tournament embeds an intersecting `7`-triangle Fano subfamily with transversal number `3`,
     while ambient `paley7` contains two vertex-disjoint directed triangles `(0, 1, 3)` and
     `(2, 4, 5)`, proving that ambient pairwise intersection of all directed triangles is essential.
-/

namespace DATG.Core.IntersectingTriangles

open Finset

open DATG.Core.Coverage
open DATG.Core.InCyclePacking

/-! ## Section 1: 3-Uniform Hypergraph 7-Vertex Kernel Lemma -/

section HypergraphKernel

open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- A finite hypergraph `H` is `3`-uniform if every hyperedge has cardinality `3`. -/
def IsThreeUniform (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, e.card = 3

/-- A finite hypergraph `H` is intersecting if every two hyperedges share a vertex. -/
def IsIntersecting (H : Finset (Finset V)) : Prop :=
  ∀ e₁ ∈ H, ∀ e₂ ∈ H, ¬ Disjoint e₁ e₂

/-- A vertex set `S` is a transversal of `H` if it meets every hyperedge of `H`. -/
def IsHyperTransversal (H : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ e ∈ H, ¬ Disjoint e S

/-- Hypergraph `H` has transversal number at least `3`: every vertex set of size `≤ 2` misses
at least one hyperedge of `H`. -/
def HasNoTwoTransversal (H : Finset (Finset V)) : Prop :=
  ∀ S : Finset V, S.card ≤ 2 → ∃ e ∈ H, Disjoint e S

lemma hasNoTwoTransversal_iff_nonempty_forall_pair {H : Finset (Finset V)} :
    HasNoTwoTransversal H ↔ H.Nonempty ∧ ∀ x y : V, ∃ e ∈ H, x ∉ e ∧ y ∉ e := by
  constructor
  · intro hno2
    refine ⟨?_, ?_⟩
    · obtain ⟨e, he, _⟩ := hno2 ∅ (by simp)
      exact ⟨e, he⟩
    · intro x y
      obtain ⟨e, he, hdisj⟩ := hno2 {x, y} Finset.card_le_two
      refine ⟨e, he, ?_, ?_⟩
      · exact Finset.disjoint_left.mp hdisj |> fun h => fun hx => h hx (by simp)
      · exact Finset.disjoint_left.mp hdisj |> fun h => fun hy => h hy (by simp)
  · rintro ⟨⟨e₀, he₀⟩, hpair⟩ S hS
    by_cases h0 : S.card = 0
    · rw [Finset.card_eq_zero.mp h0]
      exact ⟨e₀, he₀, Finset.disjoint_empty_right e₀⟩
    · by_cases h1 : S.card = 1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        obtain ⟨e, he, hx, _⟩ := hpair x x
        exact ⟨e, he, Finset.disjoint_singleton_right.mpr hx⟩
      · have h2 : S.card = 2 := by omega
        obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp h2
        obtain ⟨e, he, hx, hy⟩ := hpair x y
        refine ⟨e, he, Finset.disjoint_right.mpr ?_⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption

omit [DecidableEq V] in
private lemma isIntersecting_subset {H₀ H : Finset (Finset V)}
    (hint : IsIntersecting H) (hsub : H₀ ⊆ H) : IsIntersecting H₀ :=
  fun e₁ he₁ e₂ he₂ => hint e₁ (hsub he₁) e₂ (hsub he₂)

private lemma triple_rot1 (a b c : V) : ({b, c, a} : Finset V) = {a, b, c} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl) <;> simp)

private lemma triple_rot2 (a b c : V) : ({c, a, b} : Finset V) = {a, b, c} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl) <;> simp)

private lemma triple_swap12 (a b c : V) : ({b, a, c} : Finset V) = {a, b, c} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl) <;> simp)

private lemma triple_swap23 (a b c : V) : ({a, c, b} : Finset V) = {a, b, c} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl) <;> simp)

private lemma triple_swap13 (a b c : V) : ({c, b, a} : Finset V) = {a, b, c} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl) <;> simp)

private lemma card_union_le_add_one_of_two_inter {S F : Finset V} (hF : F.card = 3)
    {u v : V} (huv : u ≠ v) (huF : u ∈ F) (hvF : v ∈ F) (huS : u ∈ S) (hvS : v ∈ S) :
    (S ∪ F).card ≤ S.card + 1 := by
  have h2 : 2 ≤ (S ∩ F).card := by
    have hsub : ({u, v} : Finset V) ⊆ S ∩ F := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨‹_›, ‹_›⟩
    calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
      _ ≤ (S ∩ F).card := Finset.card_le_card hsub
  have huni := Finset.card_union_add_card_inter S F
  omega

private lemma subset_of_three_mem {F S : Finset V} (hF : F.card = 3)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (huF : u ∈ F) (hvF : v ∈ F) (hwF : w ∈ F)
    (huS : u ∈ S) (hvS : v ∈ S) (hwS : w ∈ S) : F ⊆ S := by
  have heq : ({u, v, w} : Finset V) = F := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hF, Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
  rw [← heq]
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

private lemma eq_triple_of_two_mem_not_subset {F S : Finset V} (hF : F.card = 3)
    {u v : V} (huv : u ≠ v) (huF : u ∈ F) (hvF : v ∈ F) (huS : u ∈ S) (hvS : v ∈ S)
    (hnot : ¬ F ⊆ S) :
    ∃ w : V, w ∉ S ∧ F = {u, v, w} := by
  obtain ⟨w, hwF, hwS⟩ := Finset.not_subset.mp hnot
  have huw : u ≠ w := fun h => hwS (h ▸ huS)
  have hvw : v ≠ w := fun h => hwS (h ▸ hvS)
  refine ⟨w, hwS, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [hF, Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]

private lemma eq_triple_of_three_mem {F : Finset V} (hF : F.card = 3)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (huF : u ∈ F) (hvF : v ∈ F) (hwF : w ∈ F) : F = {u, v, w} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [hF, Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]

/-- Unified characterization of all vertex sets of size `≤ 2` hitting `T = {a, b, c}` and the
three avoiding triples `insert a Ea, insert b Eb, insert c Ec`. -/
private lemma twoTransversal_of_four_edges
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {Ea Eb Ec : Finset V}
    (hEa : Disjoint Ea {a, b, c}) (hEb : Disjoint Eb {a, b, c}) (hEc : Disjoint Ec {a, b, c})
    {S : Finset V} (hS : S.card ≤ 2)
    (hT : ¬ Disjoint ({a, b, c} : Finset V) S)
    (hTa : ¬ Disjoint (insert a Ea) S)
    (hTb : ¬ Disjoint (insert b Eb) S)
    (hTc : ¬ Disjoint (insert c Ec) S) :
    (∃ q ∈ Eb ∩ Ec, S = {a, q}) ∨
    (∃ q ∈ Ea ∩ Ec, S = {b, q}) ∨
    (∃ q ∈ Ea ∩ Eb, S = {c, q}) := by
  have haEb : a ∉ Eb := fun h => Finset.disjoint_left.mp hEb h (by simp)
  have haEc : a ∉ Ec := fun h => Finset.disjoint_left.mp hEc h (by simp)
  have hbEa : b ∉ Ea := fun h => Finset.disjoint_left.mp hEa h (by simp)
  have hbEc : b ∉ Ec := fun h => Finset.disjoint_left.mp hEc h (by simp)
  have hcEa : c ∉ Ea := fun h => Finset.disjoint_left.mp hEa h (by simp)
  have hcEb : c ∉ Eb := fun h => Finset.disjoint_left.mp hEb h (by simp)
  have h1 : ∃ p ∈ ({a, b, c} : Finset V), p ∈ S := Finset.not_disjoint_iff.mp hT
  have hS_ne_one : ∀ p ∈ ({a, b, c} : Finset V), S ≠ {p} := by
    intro p hp hEq
    subst hEq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · apply hTb
      rw [Finset.disjoint_singleton_right]
      simp [hab, haEb]
    · apply hTc
      rw [Finset.disjoint_singleton_right]
      simp [hbc, hbEc]
    · apply hTa
      rw [Finset.disjoint_singleton_right]
      simp [hac.symm, hcEa]
  obtain ⟨p, hpT, hpS⟩ := h1
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨p, hpS⟩
  have hS_ne1 : S.card ≠ 1 := by
    intro h1'
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp h1'
    have hpq : p = q := Finset.mem_singleton.mp hpS
    subst hpq
    exact hS_ne_one p hpT rfl
  have hS2 : S.card = 2 := by omega
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS2
  have hpuv : p = u ∨ p = v := by simpa using hpS
  have hpair_eq : ∃ q, q ≠ p ∧ ({u, v} : Finset V) = {p, q} := by
    rcases hpuv with hpu | hpv
    · exact ⟨v, hpu ▸ huv.symm, hpu ▸ rfl⟩
    · exact ⟨u, hpv ▸ huv, hpv ▸ Finset.pair_comm u v⟩
  obtain ⟨q, hqp, hSq⟩ := hpair_eq
  rw [hSq] at hTa hTb hTc ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpT
  rcases hpT with rfl | rfl | rfl
  · left
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hTb
    obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp hTc
    have hqb : q ≠ b := by
      intro hqb; subst hqb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
      rcases hy2 with rfl | rfl
      · rcases hy1 with rfl | hyEc
        · exact hac rfl
        · exact haEc hyEc
      · rcases hy1 with rfl | hyEc
        · exact hbc rfl
        · exact hbEc hyEc
    have hqc : q ≠ c := by
      intro hqc; subst hqc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx2 with rfl | rfl
      · rcases hx1 with rfl | hxEb
        · exact hab rfl
        · exact haEb hxEb
      · rcases hx1 with rfl | hxEb
        · exact hbc.symm rfl
        · exact hcEb hxEb
    have hqEb : q ∈ Eb := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx2 with rfl | rfl
      · rcases hx1 with rfl | hxEb
        · exact (hab rfl).elim
        · exact (haEb hxEb).elim
      · rcases hx1 with rfl | hxEb
        · exact (hqb rfl).elim
        · exact hxEb
    have hqEc : q ∈ Ec := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
      rcases hy2 with rfl | rfl
      · rcases hy1 with rfl | hyEc
        · exact (hac rfl).elim
        · exact (haEc hyEc).elim
      · rcases hy1 with rfl | hyEc
        · exact (hqc rfl).elim
        · exact hyEc
    exact ⟨q, Finset.mem_inter.mpr ⟨hqEb, hqEc⟩, rfl⟩
  · right; left
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hTa
    obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp hTc
    have hqa : q ≠ a := by
      intro hqa; subst hqa
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
      rcases hy2 with rfl | rfl
      · rcases hy1 with rfl | hyEc
        · exact hbc rfl
        · exact hbEc hyEc
      · rcases hy1 with rfl | hyEc
        · exact hac rfl
        · exact haEc hyEc
    have hqc : q ≠ c := by
      intro hqc; subst hqc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx2 with rfl | rfl
      · rcases hx1 with rfl | hxEa
        · exact hab.symm rfl
        · exact hbEa hxEa
      · rcases hx1 with rfl | hxEa
        · exact hac.symm rfl
        · exact hcEa hxEa
    have hqEa : q ∈ Ea := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx2 with rfl | rfl
      · rcases hx1 with rfl | hxEa
        · exact (hab.symm rfl).elim
        · exact (hbEa hxEa).elim
      · rcases hx1 with rfl | hxEa
        · exact (hqa rfl).elim
        · exact hxEa
    have hqEc : q ∈ Ec := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
      rcases hy2 with rfl | rfl
      · rcases hy1 with rfl | hyEc
        · exact (hbc rfl).elim
        · exact (hbEc hyEc).elim
      · rcases hy1 with rfl | hyEc
        · exact (hqc rfl).elim
        · exact hyEc
    exact ⟨q, Finset.mem_inter.mpr ⟨hqEa, hqEc⟩, rfl⟩
  · right; right
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hTa
    obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp hTb
    have hqa : q ≠ a := by
      intro hqa; subst hqa
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
      rcases hy2 with rfl | rfl
      · rcases hy1 with rfl | hyEb
        · exact hbc.symm rfl
        · exact hcEb hyEb
      · rcases hy1 with rfl | hyEb
        · exact hab rfl
        · exact haEb hyEb
    have hqb : q ≠ b := by
      intro hqb; subst hqb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx2 with rfl | rfl
      · rcases hx1 with rfl | hxEa
        · exact hac.symm rfl
        · exact hcEa hxEa
      · rcases hx1 with rfl | hxEa
        · exact hab.symm rfl
        · exact hbEa hxEa
    have hqEa : q ∈ Ea := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx2 with rfl | rfl
      · rcases hx1 with rfl | hxEa
        · exact (hac.symm rfl).elim
        · exact (hcEa hxEa).elim
      · rcases hx1 with rfl | hxEa
        · exact (hqa rfl).elim
        · exact hxEa
    have hqEb : q ∈ Eb := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
      rcases hy2 with rfl | rfl
      · rcases hy1 with rfl | hyEb
        · exact (hbc.symm rfl).elim
        · exact (hcEb hyEb).elim
      · rcases hy1 with rfl | hyEb
        · exact (hqb rfl).elim
        · exact hyEb
    exact ⟨q, Finset.mem_inter.mpr ⟨hqEa, hqEb⟩, rfl⟩

/-- Helper for Case 1: any `3`-edge avoiding `{a, z}` and meeting `{a,b,c}, {a,x,y}, {b,y,z}, {c,x,z}`
either lies inside `S₆ = {a,b,c,x,y,z}` or equals `{b,x,w}` or `{c,y,w}` for some `w ∉ S₆`. -/
private lemma case1_avoid_dichotomy {a b c x y z : V} {F : Finset V}
    (hF : F.card = 3)
    (hbc : b ≠ c) (hby : b ≠ y) (hcy : c ≠ y) (hbx : b ≠ x)
    (hdisj : Disjoint F {a, z})
    (hT : ¬ Disjoint F {a, b, c})
    (hTa : ¬ Disjoint F {a, x, y})
    (hTb : ¬ Disjoint F {b, y, z})
    (hTc : ¬ Disjoint F {c, x, z}) :
    let S₆ : Finset V := {a, b, c, x, y, z}
    F ⊆ S₆ ∨ (∃ w ∉ S₆, F = {b, x, w} ∨ F = {c, y, w}) := by
  intro S₆
  have haF : a ∉ F := fun h => Finset.disjoint_left.mp hdisj h (by simp)
  have hzF : z ∉ F := fun h => Finset.disjoint_left.mp hdisj h (by simp)
  have hbc_mem : b ∈ F ∨ c ∈ F := by
    obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (haF hvF).elim
    · exact Or.inl hvF
    · exact Or.inr hvF
  have hxy_mem : x ∈ F ∨ y ∈ F := by
    obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp hTa
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (haF hvF).elim
    · exact Or.inl hvF
    · exact Or.inr hvF
  have hby_mem : b ∈ F ∨ y ∈ F := by
    obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp hTb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inl hvF
    · exact Or.inr hvF
    · exact (hzF hvF).elim
  have hcx_mem : c ∈ F ∨ x ∈ F := by
    obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp hTc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inl hvF
    · exact Or.inr hvF
    · exact (hzF hvF).elim
  by_cases hsub : F ⊆ S₆
  · exact Or.inl hsub
  · right
    by_cases hb : b ∈ F
    · by_cases hx : x ∈ F
      · obtain ⟨w, hwS, hEq⟩ := eq_triple_of_two_mem_not_subset hF hbx hb hx (by simp [S₆])
          (by simp [S₆]) hsub
        exact ⟨w, hwS, Or.inl hEq⟩
      · have hc : c ∈ F := hcx_mem.resolve_right hx
        have hy : y ∈ F := hxy_mem.resolve_left hx
        exact (hsub (subset_of_three_mem hF hbc hby hcy hb hc hy
          (by simp [S₆]) (by simp [S₆]) (by simp [S₆]))).elim
    · have hc : c ∈ F := hbc_mem.resolve_left hb
      have hy : y ∈ F := hby_mem.resolve_left hb
      obtain ⟨w, hwS, hEq⟩ := eq_triple_of_two_mem_not_subset hF hcy hc hy (by simp [S₆])
        (by simp [S₆]) hsub
      exact ⟨w, hwS, Or.inr hEq⟩

/-- Case 1 of the `7`-vertex kernel lemma: `Ea ∩ Eb ∩ Ec = ∅`. -/
private lemma kernel_le_seven_case1 {H : Finset (Finset V)}
    (hunif : IsThreeUniform H) (hint : IsIntersecting H) (hno2 : HasNoTwoTransversal H)
    {a b c x y z : V}
    (hab : a ≠ b) (hac : a ≠ c) (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hbc : b ≠ c) (hbx : b ≠ x) (hby : b ≠ y) (hbz : b ≠ z)
    (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hT : ({a, b, c} : Finset V) ∈ H)
    (hTa : ({a, x, y} : Finset V) ∈ H)
    (hTb : ({b, y, z} : Finset V) ∈ H)
    (hTc : ({c, x, z} : Finset V) ∈ H) :
    ∃ H₀ : Finset (Finset V),
      H₀ ⊆ H ∧ IsIntersecting H₀ ∧ HasNoTwoTransversal H₀ ∧
      (H₀.biUnion id).card ≤ 7 := by
  let S₆ : Finset V := {a, b, c, x, y, z}
  obtain ⟨F₁, hF₁H, hF₁d⟩ := hno2 {a, z} Finset.card_le_two
  obtain ⟨F₂, hF₂H, hF₂d⟩ := hno2 {b, x} Finset.card_le_two
  obtain ⟨F₃, hF₃H, hF₃d⟩ := hno2 {c, y} Finset.card_le_two
  have hS₆_card : S₆.card ≤ 6 := by
    calc S₆.card ≤ ({b, c, x, y, z} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c, x, y, z} : Finset V).card + 2 := by
        have := Finset.card_insert_le b ({c, x, y, z} : Finset V); omega
      _ ≤ ({x, y, z} : Finset V).card + 3 := by
        have := Finset.card_insert_le c ({x, y, z} : Finset V); omega
      _ ≤ ({y, z} : Finset V).card + 4 := by
        have := Finset.card_insert_le x ({y, z} : Finset V); omega
      _ ≤ ({z} : Finset V).card + 5 := by
        have := Finset.card_insert_le y ({z} : Finset V); omega
      _ = 6 := by simp
  have hF₁_dich : F₁ ⊆ S₆ ∨ (∃ w ∉ S₆, F₁ = {b, x, w} ∨ F₁ = {c, y, w}) :=
    case1_avoid_dichotomy (hunif F₁ hF₁H) hbc hby hcy hbx hF₁d
      (hint F₁ hF₁H _ hT) (hint F₁ hF₁H _ hTa) (hint F₁ hF₁H _ hTb) (hint F₁ hF₁H _ hTc)
  have hF₂_dich : F₂ ⊆ S₆ ∨ (∃ w ∉ S₆, F₂ = {c, y, w} ∨ F₂ = {a, z, w}) := by
    have h := case1_avoid_dichotomy (a := b) (b := c) (c := a) (x := y) (y := z) (z := x)
      (hunif F₂ hF₂H) hac.symm hcz haz hcy hF₂d
      (by rw [triple_rot1]; exact hint F₂ hF₂H _ hT)
      (hint F₂ hF₂H _ hTb)
      (by rw [triple_swap23]; exact hint F₂ hF₂H _ hTc)
      (by rw [triple_swap23]; exact hint F₂ hF₂H _ hTa)
    have hS₆_eq : ({b, c, a, y, z, x} : Finset V) = S₆ := by
      ext v; simp only [S₆, Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
    simpa [hS₆_eq] using h
  have hF₃_dich : F₃ ⊆ S₆ ∨ (∃ w ∉ S₆, F₃ = {a, z, w} ∨ F₃ = {b, x, w}) := by
    have h := case1_avoid_dichotomy (a := c) (b := a) (c := b) (x := z) (y := x) (z := y)
      (hunif F₃ hF₃H) hab hax hbx haz hF₃d
      (by rw [triple_rot2]; exact hint F₃ hF₃H _ hT)
      (by rw [triple_swap23]; exact hint F₃ hF₃H _ hTc)
      (hint F₃ hF₃H _ hTa)
      (by rw [triple_swap23]; exact hint F₃ hF₃H _ hTb)
    have hS₆_eq : ({c, a, b, z, x, y} : Finset V) = S₆ := by
      ext v; simp only [S₆, Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
    simpa [hS₆_eq] using h
  -- Prove that F₁ ∪ F₂ ∪ F₃ has at most one element outside S₆!
  have hout_le_one : ((F₁ ∪ F₂ ∪ F₃) \ S₆).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro w₁ hw₁ w₂ hw₂
    by_contra hne
    have hw₁S : w₁ ∉ S₆ := (Finset.mem_sdiff.mp hw₁).2
    have hw₂S : w₂ ∉ S₆ := (Finset.mem_sdiff.mp hw₂).2
    -- Each F_i can contain at most one element outside S₆
    have uniq_out : ∀ {F : Finset V} {p q w : V}, w ∉ S₆ → p ∈ S₆ → q ∈ S₆ →
        F = {p, q, w} → ∀ u ∈ F, u ∉ S₆ → u = w := by
      intro F p q w _ hpS hqS hEq u hu huS
      rw [hEq] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (huS hpS).elim
      · exact (huS hqS).elim
      · rfl
    have hmem_F1 : ∀ u ∈ F₁, u ∉ S₆ → ∃ P : Finset V, (P = {b, x} ∨ P = {c, y}) ∧ F₁ = insert u P := by
      intro u hu huS
      rcases hF₁_dich with hsub | ⟨w, hwS, hEq | hEq⟩
      · exact (huS (hsub hu)).elim
      · have huw : u = w := uniq_out hwS (by simp [S₆]) (by simp [S₆]) hEq u hu huS
        subst huw; exact ⟨{b, x}, Or.inl rfl, by rw [hEq, ← triple_rot2]⟩
      · have huw : u = w := uniq_out hwS (by simp [S₆]) (by simp [S₆]) hEq u hu huS
        subst huw; exact ⟨{c, y}, Or.inr rfl, by rw [hEq, ← triple_rot2]⟩
    have hmem_F2 : ∀ u ∈ F₂, u ∉ S₆ → ∃ P : Finset V, (P = {c, y} ∨ P = {a, z}) ∧ F₂ = insert u P := by
      intro u hu huS
      rcases hF₂_dich with hsub | ⟨w, hwS, hEq | hEq⟩
      · exact (huS (hsub hu)).elim
      · have huw : u = w := uniq_out hwS (by simp [S₆]) (by simp [S₆]) hEq u hu huS
        subst huw; exact ⟨{c, y}, Or.inl rfl, by rw [hEq, ← triple_rot2]⟩
      · have huw : u = w := uniq_out hwS (by simp [S₆]) (by simp [S₆]) hEq u hu huS
        subst huw; exact ⟨{a, z}, Or.inr rfl, by rw [hEq, ← triple_rot2]⟩
    have hmem_F3 : ∀ u ∈ F₃, u ∉ S₆ → ∃ P : Finset V, (P = {a, z} ∨ P = {b, x}) ∧ F₃ = insert u P := by
      intro u hu huS
      rcases hF₃_dich with hsub | ⟨w, hwS, hEq | hEq⟩
      · exact (huS (hsub hu)).elim
      · have huw : u = w := uniq_out hwS (by simp [S₆]) (by simp [S₆]) hEq u hu huS
        subst huw; exact ⟨{a, z}, Or.inl rfl, by rw [hEq, ← triple_rot2]⟩
      · have huw : u = w := uniq_out hwS (by simp [S₆]) (by simp [S₆]) hEq u hu huS
        subst huw; exact ⟨{b, x}, Or.inr rfl, by rw [hEq, ← triple_rot2]⟩
    -- Helper: if F_i = insert u₁ P and F_j = insert u₂ P with u₁ ≠ u₂ outside S₆, and F_k avoids P,
    -- then F_k must contain both u₁ and u₂, contradicting |F_k \ S₆| ≤ 1.
    have kill_third : ∀ {Fk : Finset V} {P : Finset V} {u₁ u₂ : V},
        u₁ ≠ u₂ → u₁ ∉ S₆ → u₂ ∉ S₆ →
        (Fk ⊆ S₆ ∨ ∃ w ∉ S₆, (∃ p q : V, p ∈ S₆ ∧ q ∈ S₆ ∧ Fk = {p, q, w})) →
        Disjoint Fk P → ¬ Disjoint Fk (insert u₁ P) → ¬ Disjoint Fk (insert u₂ P) → False := by
      intro Fk P u₁ u₂ hu12 hu1S hu2S hFk_dich hFkP h1 h2
      have hu1k : u₁ ∈ Fk := by
        obtain ⟨v, hvFk, hv⟩ := Finset.not_disjoint_iff.mp h1
        rcases Finset.mem_insert.mp hv with rfl | hvP
        · exact hvFk
        · exact (Finset.disjoint_left.mp hFkP hvFk hvP).elim
      have hu2k : u₂ ∈ Fk := by
        obtain ⟨v, hvFk, hv⟩ := Finset.not_disjoint_iff.mp h2
        rcases Finset.mem_insert.mp hv with rfl | hvP
        · exact hvFk
        · exact (Finset.disjoint_left.mp hFkP hvFk hvP).elim
      rcases hFk_dich with hsub | ⟨w, hwS, p, q, hpS, hqS, hEq⟩
      · exact hu1S (hsub hu1k)
      · have e1 : u₁ = w := uniq_out hwS hpS hqS hEq u₁ hu1k hu1S
        have e2 : u₂ = w := uniq_out hwS hpS hqS hEq u₂ hu2k hu2S
        exact hu12 (e1.trans e2.symm)
    have hF1_shape : F₁ ⊆ S₆ ∨ ∃ w ∉ S₆, ∃ p q : V, p ∈ S₆ ∧ q ∈ S₆ ∧ F₁ = {p, q, w} := by
      rcases hF₁_dich with h | ⟨w, hw, h | h⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, b, x, by simp [S₆], by simp [S₆], h⟩
      · exact Or.inr ⟨w, hw, c, y, by simp [S₆], by simp [S₆], h⟩
    have hF2_shape : F₂ ⊆ S₆ ∨ ∃ w ∉ S₆, ∃ p q : V, p ∈ S₆ ∧ q ∈ S₆ ∧ F₂ = {p, q, w} := by
      rcases hF₂_dich with h | ⟨w, hw, h | h⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, c, y, by simp [S₆], by simp [S₆], h⟩
      · exact Or.inr ⟨w, hw, a, z, by simp [S₆], by simp [S₆], h⟩
    have hF3_shape : F₃ ⊆ S₆ ∨ ∃ w ∉ S₆, ∃ p q : V, p ∈ S₆ ∧ q ∈ S₆ ∧ F₃ = {p, q, w} := by
      rcases hF₃_dich with h | ⟨w, hw, h | h⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, a, z, by simp [S₆], by simp [S₆], h⟩
      · exact Or.inr ⟨w, hw, b, x, by simp [S₆], by simp [S₆], h⟩
    have h12_contra : ∀ {u₁ u₂ : V}, u₁ ≠ u₂ → u₁ ∉ S₆ → u₂ ∉ S₆ → u₁ ∈ F₁ → u₂ ∈ F₂ → False := by
      intro u₁ u₂ hu12 hu1S hu2S hu1 hu2
      obtain ⟨P₁, hP₁, hEq1⟩ := hmem_F1 u₁ hu1 hu1S
      obtain ⟨P₂, hP₂, hEq2⟩ := hmem_F2 u₂ hu2 hu2S
      have h12int := hint F₁ hF₁H F₂ hF₂H
      rw [hEq1, hEq2] at h12int
      rcases hP₁ with rfl | rfl <;> rcases hP₂ with rfl | rfl
      · -- {u₁, b, x} and {u₂, c, y} are disjoint!
        apply h12int; rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with rfl | rfl | rfl
        · exact hu12 rfl
        · exact hu1S (by simp [S₆])
        · exact hu1S (by simp [S₆])
        · exact hu2S (by simp [S₆])
        · exact hbc rfl
        · exact hby rfl
        · exact hu2S (by simp [S₆])
        · exact hcx.symm rfl
        · exact hxy rfl
      · -- {u₁, b, x} and {u₂, a, z} are disjoint!
        apply h12int; rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with rfl | rfl | rfl
        · exact hu12 rfl
        · exact hu1S (by simp [S₆])
        · exact hu1S (by simp [S₆])
        · exact hu2S (by simp [S₆])
        · exact hab.symm rfl
        · exact hbz rfl
        · exact hu2S (by simp [S₆])
        · exact hax.symm rfl
        · exact hxz rfl
      · -- Both share {c, y}; kill with F₃!
        exact kill_third hu12 hu1S hu2S hF3_shape hF₃d
          (by rw [← hEq1]; exact hint F₃ hF₃H F₁ hF₁H)
          (by rw [← hEq2]; exact hint F₃ hF₃H F₂ hF₂H)
      · -- {u₁, c, y} and {u₂, a, z} are disjoint!
        apply h12int; rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with rfl | rfl | rfl
        · exact hu12 rfl
        · exact hu1S (by simp [S₆])
        · exact hu1S (by simp [S₆])
        · exact hu2S (by simp [S₆])
        · exact hac.symm rfl
        · exact hcz rfl
        · exact hu2S (by simp [S₆])
        · exact hay.symm rfl
        · exact hyz rfl
    have h13_contra : ∀ {u₁ u₂ : V}, u₁ ≠ u₂ → u₁ ∉ S₆ → u₂ ∉ S₆ → u₁ ∈ F₁ → u₂ ∈ F₃ → False := by
      intro u₁ u₂ hu12 hu1S hu2S hu1 hu2
      obtain ⟨P₁, hP₁, hEq1⟩ := hmem_F1 u₁ hu1 hu1S
      obtain ⟨P₃, hP₃, hEq3⟩ := hmem_F3 u₂ hu2 hu2S
      have h13int := hint F₁ hF₁H F₃ hF₃H
      rw [hEq1, hEq3] at h13int
      rcases hP₁ with rfl | rfl <;> rcases hP₃ with rfl | rfl
      · apply h13int; rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with rfl | rfl | rfl
        · exact hu12 rfl
        · exact hu1S (by simp [S₆])
        · exact hu1S (by simp [S₆])
        · exact hu2S (by simp [S₆])
        · exact hab.symm rfl
        · exact hbz rfl
        · exact hu2S (by simp [S₆])
        · exact hax.symm rfl
        · exact hxz rfl
      · exact kill_third hu12 hu1S hu2S hF2_shape hF₂d
          (by rw [← hEq1]; exact hint F₂ hF₂H F₁ hF₁H)
          (by rw [← hEq3]; exact hint F₂ hF₂H F₃ hF₃H)
      · apply h13int; rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with rfl | rfl | rfl
        · exact hu12 rfl
        · exact hu1S (by simp [S₆])
        · exact hu1S (by simp [S₆])
        · exact hu2S (by simp [S₆])
        · exact hac.symm rfl
        · exact hcz rfl
        · exact hu2S (by simp [S₆])
        · exact hay.symm rfl
        · exact hyz rfl
      · apply h13int; rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with rfl | rfl | rfl
        · exact hu12 rfl
        · exact hu1S (by simp [S₆])
        · exact hu1S (by simp [S₆])
        · exact hu2S (by simp [S₆])
        · exact hbc.symm rfl
        · exact hcx rfl
        · exact hu2S (by simp [S₆])
        · exact hby.symm rfl
        · exact hxy.symm rfl
    have h23_contra : ∀ {u₁ u₂ : V}, u₁ ≠ u₂ → u₁ ∉ S₆ → u₂ ∉ S₆ → u₁ ∈ F₂ → u₂ ∈ F₃ → False := by
      intro u₁ u₂ hu12 hu1S hu2S hu1 hu2
      obtain ⟨P₂, hP₂, hEq2⟩ := hmem_F2 u₁ hu1 hu1S
      obtain ⟨P₃, hP₃, hEq3⟩ := hmem_F3 u₂ hu2 hu2S
      have h23int := hint F₂ hF₂H F₃ hF₃H
      rw [hEq2, hEq3] at h23int
      rcases hP₂ with rfl | rfl <;> rcases hP₃ with rfl | rfl
      · apply h23int; rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with rfl | rfl | rfl
        · exact hu12 rfl
        · exact hu1S (by simp [S₆])
        · exact hu1S (by simp [S₆])
        · exact hu2S (by simp [S₆])
        · exact hac.symm rfl
        · exact hcz rfl
        · exact hu2S (by simp [S₆])
        · exact hay.symm rfl
        · exact hyz rfl
      · apply h23int; rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with rfl | rfl | rfl
        · exact hu12 rfl
        · exact hu1S (by simp [S₆])
        · exact hu1S (by simp [S₆])
        · exact hu2S (by simp [S₆])
        · exact hbc.symm rfl
        · exact hcx rfl
        · exact hu2S (by simp [S₆])
        · exact hby.symm rfl
        · exact hxy.symm rfl
      · exact kill_third hu12 hu1S hu2S hF1_shape hF₁d
          (by rw [← hEq2]; exact hint F₁ hF₁H F₂ hF₂H)
          (by rw [← hEq3]; exact hint F₁ hF₁H F₃ hF₃H)
      · apply h23int; rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with rfl | rfl | rfl
        · exact hu12 rfl
        · exact hu1S (by simp [S₆])
        · exact hu1S (by simp [S₆])
        · exact hu2S (by simp [S₆])
        · exact hab rfl
        · exact hax rfl
        · exact hu2S (by simp [S₆])
        · exact hbz.symm rfl
        · exact hxz.symm rfl
    have same_F_contra : ∀ {F : Finset V},
        (F ⊆ S₆ ∨ ∃ w ∉ S₆, ∃ p q : V, p ∈ S₆ ∧ q ∈ S₆ ∧ F = {p, q, w}) →
        w₁ ∈ F → w₂ ∈ F → False := by
      intro F hsh h1 h2
      rcases hsh with hsub | ⟨w, hwS, p, q, hpS, hqS, hEq⟩
      · exact hw₁S (hsub h1)
      · exact hne ((uniq_out hwS hpS hqS hEq w₁ h1 hw₁S).trans
          (uniq_out hwS hpS hqS hEq w₂ h2 hw₂S).symm)
    have hw₁U := (Finset.mem_sdiff.mp hw₁).1
    have hw₂U := (Finset.mem_sdiff.mp hw₂).1
    simp only [Finset.mem_union] at hw₁U hw₂U
    rcases hw₁U with (h1 | h1) | h1 <;> rcases hw₂U with (h2 | h2) | h2
    · exact same_F_contra hF1_shape h1 h2
    · exact h12_contra hne hw₁S hw₂S h1 h2
    · exact h13_contra hne hw₁S hw₂S h1 h2
    · exact h12_contra (Ne.symm hne) hw₂S hw₁S h2 h1
    · exact same_F_contra hF2_shape h1 h2
    · exact h23_contra hne hw₁S hw₂S h1 h2
    · exact h13_contra (Ne.symm hne) hw₂S hw₁S h2 h1
    · exact h23_contra (Ne.symm hne) hw₂S hw₁S h2 h1
    · exact same_F_contra hF3_shape h1 h2
  let H₀ : Finset (Finset V) := {{a, b, c}, {a, x, y}, {b, y, z}, {c, x, z}, F₁, F₂, F₃}
  have hH₀sub : H₀ ⊆ H := by
    intro e he
    simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨H₀, hH₀sub, isIntersecting_subset hint hH₀sub, ?_, ?_⟩
  · intro S hS
    by_contra hall
    push Not at hall
    have h4 := twoTransversal_of_four_edges hab hac hbc
      (Ea := {x, y}) (Eb := {y, z}) (Ec := {x, z})
      (by simp [Finset.disjoint_left, hax.symm, hbx.symm, hcx.symm, hay.symm, hby.symm, hcy.symm])
      (by simp [Finset.disjoint_left, hay.symm, hby.symm, hcy.symm, haz.symm, hbz.symm, hcz.symm])
      (by simp [Finset.disjoint_left, hax.symm, hbx.symm, hcx.symm, haz.symm, hbz.symm, hcz.symm])
      hS
      (hall {a, b, c} (by simp [H₀])) (hall {a, x, y} (by simp [H₀]))
      (hall {b, y, z} (by simp [H₀])) (hall {c, x, z} (by simp [H₀]))
    rcases h4 with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hqz : q = z := by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with ⟨h1 | h1, h2 | h2⟩
        · exact (hxy (h2.symm.trans h1)).elim
        · exact h2
        · exact h1
        · exact h1
      subst hqz
      exact hall F₁ (by simp [H₀]) hF₁d
    · have hqx : q = x := by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with ⟨h1 | h1, h2 | h2⟩
        · exact h1
        · exact h1
        · exact h2
        · exact (hyz (h1.symm.trans h2)).elim
      subst hqx
      exact hall F₂ (by simp [H₀]) hF₂d
    · have hqy : q = y := by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with ⟨h1 | h1, h2 | h2⟩
        · exact (hxy (h1.symm.trans h2)).elim
        · exact (hxz (h1.symm.trans h2)).elim
        · exact h1
        · exact h1
      subst hqy
      exact hall F₃ (by simp [H₀]) hF₃d
  · have hsupp : H₀.biUnion id ⊆ S₆ ∪ ((F₁ ∪ F₂ ∪ F₃) \ S₆) := by
      rw [Finset.biUnion_subset]
      intro e he v hv
      simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · apply Finset.mem_union_left; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [S₆]
      · apply Finset.mem_union_left; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [S₆]
      · apply Finset.mem_union_left; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [S₆]
      · apply Finset.mem_union_left; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [S₆]
      · simp only [id_eq] at hv
        by_cases hvS : v ∈ S₆
        · exact Finset.mem_union_left _ hvS
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨by simp [hv], hvS⟩)
      · simp only [id_eq] at hv
        by_cases hvS : v ∈ S₆
        · exact Finset.mem_union_left _ hvS
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨by simp [hv], hvS⟩)
      · simp only [id_eq] at hv
        by_cases hvS : v ∈ S₆
        · exact Finset.mem_union_left _ hvS
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨by simp [hv], hvS⟩)
    calc (H₀.biUnion id).card
        ≤ (S₆ ∪ ((F₁ ∪ F₂ ∪ F₃) \ S₆)).card := Finset.card_le_card hsupp
      _ ≤ S₆.card + ((F₁ ∪ F₂ ∪ F₃) \ S₆).card := Finset.card_union_le _ _
      _ ≤ 6 + 1 := by omega
      _ = 7 := rfl

/-- Case 2a of the `7`-vertex kernel lemma: common `u` and pairwise distinct `x, y, z`. -/
private lemma kernel_le_seven_case2a {H : Finset (Finset V)}
    (hunif : IsThreeUniform H) (hint : IsIntersecting H) (hno2 : HasNoTwoTransversal H)
    {a b c u x y z : V}
    (hab : a ≠ b) (hac : a ≠ c) (hau : a ≠ u) (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hbc : b ≠ c) (hbu : b ≠ u) (hbx : b ≠ x) (hby : b ≠ y) (hbz : b ≠ z)
    (hcu : c ≠ u) (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z)
    (hux : u ≠ x) (huy : u ≠ y) (huz : u ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hT : ({a, b, c} : Finset V) ∈ H)
    (hTa : ({a, u, x} : Finset V) ∈ H)
    (hTb : ({b, u, y} : Finset V) ∈ H)
    (hTc : ({c, u, z} : Finset V) ∈ H) :
    ∃ H₀ : Finset (Finset V),
      H₀ ⊆ H ∧ IsIntersecting H₀ ∧ HasNoTwoTransversal H₀ ∧
      (H₀.biUnion id).card ≤ 7 := by
  let S₇ : Finset V := {a, b, c, u, x, y, z}
  obtain ⟨Fa, hFaH, hFad⟩ := hno2 {a, u} Finset.card_le_two
  obtain ⟨Fb, hFbH, hFbd⟩ := hno2 {b, u} Finset.card_le_two
  obtain ⟨Fc, hFcH, hFcd⟩ := hno2 {c, u} Finset.card_le_two
  have hit_sub : ∀ {p q r xp yp zp : V} {F : Finset V},
      F.card = 3 → Disjoint F {p, u} →
      ¬ Disjoint F {p, u, xp} → ¬ Disjoint F {q, u, yp} → ¬ Disjoint F {r, u, zp} →
      xp ≠ q → xp ≠ yp → xp ≠ r → xp ≠ zp → q ≠ r → q ≠ zp → yp ≠ r → yp ≠ zp →
      p ∈ S₇ → q ∈ S₇ → r ∈ S₇ → xp ∈ S₇ → yp ∈ S₇ → zp ∈ S₇ → F ⊆ S₇ := by
    intro p q r xp yp zp F hF hd h1 h2 h3 hxq hxyp hxr hxzp hqr hqzp hyr hyzp
      _ hqS hrS hxpS hypS hzpS
    have hpF : p ∉ F := fun h => Finset.disjoint_left.mp hd h (by simp)
    have huF : u ∉ F := fun h => Finset.disjoint_left.mp hd h (by simp)
    have hxpF : xp ∈ F := by
      obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (hpF hvF).elim
      · exact (huF hvF).elim
      · exact hvF
    have hv2 : ∃ v₂ ∈ F, (v₂ = q ∨ v₂ = yp) := by
      obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h
      · exact ⟨v, hvF, Or.inl h⟩
      · exact (huF (h ▸ hvF)).elim
      · exact ⟨v, hvF, Or.inr h⟩
    have hv3 : ∃ v₃ ∈ F, (v₃ = r ∨ v₃ = zp) := by
      obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h
      · exact ⟨v, hvF, Or.inl h⟩
      · exact (huF (h ▸ hvF)).elim
      · exact ⟨v, hvF, Or.inr h⟩
    obtain ⟨v₂, hv₂F, hv₂⟩ := hv2
    obtain ⟨v₃, hv₃F, hv₃⟩ := hv3
    rcases hv₂ with rfl | rfl <;> rcases hv₃ with rfl | rfl
    · exact subset_of_three_mem hF hxq hxr hqr hxpF hv₂F hv₃F hxpS hqS hrS
    · exact subset_of_three_mem hF hxq hxzp hqzp hxpF hv₂F hv₃F hxpS hqS hzpS
    · exact subset_of_three_mem hF hxyp hxr hyr hxpF hv₂F hv₃F hxpS hypS hrS
    · exact subset_of_three_mem hF hxyp hxzp hyzp hxpF hv₂F hv₃F hxpS hypS hzpS
  have hFa_sub : Fa ⊆ S₇ := hit_sub (hunif Fa hFaH) hFad
    (hint Fa hFaH _ hTa) (hint Fa hFaH _ hTb) (hint Fa hFaH _ hTc)
    hbx.symm hxy hcx.symm hxz hbc hbz hcy.symm hyz
    (by simp [S₇]) (by simp [S₇]) (by simp [S₇]) (by simp [S₇]) (by simp [S₇]) (by simp [S₇])
  have hFb_sub : Fb ⊆ S₇ := hit_sub (hunif Fb hFbH) hFbd
    (hint Fb hFbH _ hTb) (hint Fb hFbH _ hTa) (hint Fb hFbH _ hTc)
    hay.symm hxy.symm hcy.symm hyz hac haz hcx.symm hxz
    (by simp [S₇]) (by simp [S₇]) (by simp [S₇]) (by simp [S₇]) (by simp [S₇]) (by simp [S₇])
  have hFc_sub : Fc ⊆ S₇ := hit_sub (hunif Fc hFcH) hFcd
    (hint Fc hFcH _ hTc) (hint Fc hFcH _ hTa) (hint Fc hFcH _ hTb)
    haz.symm hxz.symm hbz.symm hyz.symm hab hay hbx.symm hxy
    (by simp [S₇]) (by simp [S₇]) (by simp [S₇]) (by simp [S₇]) (by simp [S₇]) (by simp [S₇])
  let H₀ : Finset (Finset V) := {{a, b, c}, {a, u, x}, {b, u, y}, {c, u, z}, Fa, Fb, Fc}
  have hH₀sub : H₀ ⊆ H := by
    intro e he
    simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨H₀, hH₀sub, isIntersecting_subset hint hH₀sub, ?_, ?_⟩
  · intro S hS
    by_contra hall
    push Not at hall
    have h4 := twoTransversal_of_four_edges hab hac hbc
      (Ea := {u, x}) (Eb := {u, y}) (Ec := {u, z})
      (by simp [Finset.disjoint_left, hau.symm, hbu.symm, hcu.symm, hax.symm, hbx.symm, hcx.symm])
      (by simp [Finset.disjoint_left, hau.symm, hbu.symm, hcu.symm, hay.symm, hby.symm, hcy.symm])
      (by simp [Finset.disjoint_left, hau.symm, hbu.symm, hcu.symm, haz.symm, hbz.symm, hcz.symm])
      hS
      (hall {a, b, c} (by simp [H₀])) (hall {a, u, x} (by simp [H₀]))
      (hall {b, u, y} (by simp [H₀])) (hall {c, u, z} (by simp [H₀]))
    rcases h4 with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hqu : q = u := by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with ⟨h1 | h1, h2 | h2⟩
        · exact h1
        · exact h1
        · exact h2
        · exact (hyz (h1.symm.trans h2)).elim
      subst hqu; exact hall Fa (by simp [H₀]) hFad
    · have hqu : q = u := by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with ⟨h1 | h1, h2 | h2⟩
        · exact h1
        · exact h1
        · exact h2
        · exact (hxz (h1.symm.trans h2)).elim
      subst hqu; exact hall Fb (by simp [H₀]) hFbd
    · have hqu : q = u := by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with ⟨h1 | h1, h2 | h2⟩
        · exact h1
        · exact h1
        · exact h2
        · exact (hxy (h1.symm.trans h2)).elim
      subst hqu; exact hall Fc (by simp [H₀]) hFcd
  · have hS₇_card : S₇.card ≤ 7 := by
      calc S₇.card ≤ ({b, c, u, x, y, z} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({c, u, x, y, z} : Finset V).card + 2 := by
          have := Finset.card_insert_le b ({c, u, x, y, z} : Finset V); omega
        _ ≤ ({u, x, y, z} : Finset V).card + 3 := by
          have := Finset.card_insert_le c ({u, x, y, z} : Finset V); omega
        _ ≤ ({x, y, z} : Finset V).card + 4 := by
          have := Finset.card_insert_le u ({x, y, z} : Finset V); omega
        _ ≤ ({y, z} : Finset V).card + 5 := by
          have := Finset.card_insert_le x ({y, z} : Finset V); omega
        _ ≤ ({z} : Finset V).card + 6 := by
          have := Finset.card_insert_le y ({z} : Finset V); omega
        _ = 7 := by simp
    have hsupp : H₀.biUnion id ⊆ S₇ := by
      rw [Finset.biUnion_subset]
      intro e he
      simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · intro v hv; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [S₇]
      · intro v hv; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [S₇]
      · intro v hv; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [S₇]
      · intro v hv; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [S₇]
      · exact hFa_sub
      · exact hFb_sub
      · exact hFc_sub
    exact (Finset.card_le_card hsupp).trans hS₇_card

/-- Case 2b of the `7`-vertex kernel lemma: common `u`, `Ea = Eb = {u, x}`, `Ec = {u, z}` (`x ≠ z`). -/
private lemma kernel_le_seven_case2b {H : Finset (Finset V)}
    (hunif : IsThreeUniform H) (hint : IsIntersecting H) (hno2 : HasNoTwoTransversal H)
    {a b c u x z : V}
    (hab : a ≠ b) (hac : a ≠ c) (hau : a ≠ u) (hax : a ≠ x) (haz : a ≠ z)
    (hbc : b ≠ c) (hbu : b ≠ u) (hbx : b ≠ x) (hbz : b ≠ z)
    (hcu : c ≠ u) (hcx : c ≠ x) (hcz : c ≠ z)
    (hux : u ≠ x) (huz : u ≠ z) (hxz : x ≠ z)
    (hT : ({a, b, c} : Finset V) ∈ H)
    (hTa : ({a, u, x} : Finset V) ∈ H)
    (hTb : ({b, u, x} : Finset V) ∈ H)
    (hTc : ({c, u, z} : Finset V) ∈ H) :
    ∃ H₀ : Finset (Finset V),
      H₀ ⊆ H ∧ IsIntersecting H₀ ∧ HasNoTwoTransversal H₀ ∧
      (H₀.biUnion id).card ≤ 7 := by
  let S₆ : Finset V := {a, b, c, u, x, z}
  have hS₆_card : S₆.card ≤ 6 := by
    calc S₆.card ≤ ({b, c, u, x, z} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c, u, x, z} : Finset V).card + 2 := by
        have := Finset.card_insert_le b ({c, u, x, z} : Finset V); omega
      _ ≤ ({u, x, z} : Finset V).card + 3 := by
        have := Finset.card_insert_le c ({u, x, z} : Finset V); omega
      _ ≤ ({x, z} : Finset V).card + 4 := by
        have := Finset.card_insert_le u ({x, z} : Finset V); omega
      _ ≤ ({z} : Finset V).card + 5 := by
        have := Finset.card_insert_le x ({z} : Finset V); omega
      _ = 6 := by simp
  obtain ⟨Fcu, hFcuH, hFcud⟩ := hno2 {c, u} Finset.card_le_two
  obtain ⟨Fcx, hFcxH, hFcxd⟩ := hno2 {c, x} Finset.card_le_two
  obtain ⟨Fau, hFauH, hFaud⟩ := hno2 {a, u} Finset.card_le_two
  obtain ⟨Fbu, hFbuH, hFbud⟩ := hno2 {b, u} Finset.card_le_two
  -- Fcu ⊆ S₆
  have hFcu_sub : Fcu ⊆ S₆ := by
    have hcF : c ∉ Fcu := fun h => Finset.disjoint_left.mp hFcud h (by simp)
    have huF : u ∉ Fcu := fun h => Finset.disjoint_left.mp hFcud h (by simp)
    have hzF : z ∈ Fcu := by
      obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fcu hFcuH _ hTc)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (hcF hvF).elim
      · exact (huF hvF).elim
      · exact hvF
    have habF : a ∈ Fcu ∨ b ∈ Fcu := by
      obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fcu hFcuH _ hT)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl hvF
      · exact Or.inr hvF
      · exact (hcF hvF).elim
    have haxF : a ∈ Fcu ∨ x ∈ Fcu := by
      obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fcu hFcuH _ hTa)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl hvF
      · exact (huF hvF).elim
      · exact Or.inr hvF
    have hbxF : b ∈ Fcu ∨ x ∈ Fcu := by
      obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fcu hFcuH _ hTb)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl hvF
      · exact (huF hvF).elim
      · exact Or.inr hvF
    by_cases hxF : x ∈ Fcu
    · rcases habF with haF | hbF
      · exact subset_of_three_mem (hunif Fcu hFcuH) haz hax hxz.symm haF hzF hxF
          (by simp [S₆]) (by simp [S₆]) (by simp [S₆])
      · exact subset_of_three_mem (hunif Fcu hFcuH) hbz hbx hxz.symm hbF hzF hxF
          (by simp [S₆]) (by simp [S₆]) (by simp [S₆])
    · exact subset_of_three_mem (hunif Fcu hFcuH) hab haz hbz
        (haxF.resolve_right hxF) (hbxF.resolve_right hxF) hzF
        (by simp [S₆]) (by simp [S₆]) (by simp [S₆])
  -- Fcx hits {a, b} and {u, z}
  have hFcx_two : ∃ v₁ ∈ Fcx, ∃ v₂ ∈ Fcx, v₁ ≠ v₂ ∧ v₁ ∈ S₆ ∧ v₂ ∈ S₆ := by
    have hcF : c ∉ Fcx := fun h => Finset.disjoint_left.mp hFcxd h (by simp)
    have hxF : x ∉ Fcx := fun h => Finset.disjoint_left.mp hFcxd h (by simp)
    have h1 : ∃ v₁ ∈ Fcx, v₁ = a ∨ v₁ = b := by
      obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fcx hFcxH _ hT)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h
      · exact ⟨v, hvF, Or.inl h⟩
      · exact ⟨v, hvF, Or.inr h⟩
      · exact (hcF (h ▸ hvF)).elim
    have h2 : ∃ v₂ ∈ Fcx, v₂ = u ∨ v₂ = z := by
      obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fcx hFcxH _ hTc)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h
      · exact (hcF (h ▸ hvF)).elim
      · exact ⟨v, hvF, Or.inl h⟩
      · exact ⟨v, hvF, Or.inr h⟩
    obtain ⟨v₁, hv₁F, hv₁⟩ := h1
    obtain ⟨v₂, hv₂F, hv₂⟩ := h2
    rcases hv₁ with h1' | h1' <;> rcases hv₂ with h2' | h2'
    · exact ⟨v₁, hv₁F, v₂, hv₂F, h1'.symm ▸ h2'.symm ▸ hau, by simp [S₆, h1'], by simp [S₆, h2']⟩
    · exact ⟨v₁, hv₁F, v₂, hv₂F, h1'.symm ▸ h2'.symm ▸ haz, by simp [S₆, h1'], by simp [S₆, h2']⟩
    · exact ⟨v₁, hv₁F, v₂, hv₂F, h1'.symm ▸ h2'.symm ▸ hbu, by simp [S₆, h1'], by simp [S₆, h2']⟩
    · exact ⟨v₁, hv₁F, v₂, hv₂F, h1'.symm ▸ h2'.symm ▸ hbz, by simp [S₆, h1'], by simp [S₆, h2']⟩
  -- Helper for Fau (and symmetrically Fbu): either ⊆ S₆ or = {c, x, w} with w ∉ S₆
  have hFau_or : ∀ {p q : V} {Fp : Finset V},
      Fp ∈ H → Disjoint Fp {p, u} →
      (p = a ∧ q = b ∨ p = b ∧ q = a) →
      Fp ⊆ S₆ ∨ ∃ w ∉ S₆, Fp = {c, x, w} := by
    intro p q Fp hFpH hFpd hpq
    by_cases hsub : Fp ⊆ S₆
    · exact Or.inl hsub
    · right
      have hpF : p ∉ Fp := fun h => Finset.disjoint_left.mp hFpd h (by simp)
      have huF : u ∉ Fp := fun h => Finset.disjoint_left.mp hFpd h (by simp)
      have hxF : x ∈ Fp := by
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fp hFpH _ hTa)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact (hpF hvF).elim
          · exact (huF hvF).elim
          · exact hvF
        · obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fp hFpH _ hTb)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact (hpF hvF).elim
          · exact (huF hvF).elim
          · exact hvF
      have hqcF : q ∈ Fp ∨ c ∈ Fp := by
        obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fp hFpH _ hT)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hv with rfl | rfl | rfl
          · exact (hpF hvF).elim
          · exact Or.inl hvF
          · exact Or.inr hvF
        · rcases hv with rfl | rfl | rfl
          · exact Or.inl hvF
          · exact (hpF hvF).elim
          · exact Or.inr hvF
      have hczF : c ∈ Fp ∨ z ∈ Fp := by
        obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fp hFpH _ hTc)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Or.inl hvF
        · exact (huF hvF).elim
        · exact Or.inr hvF
      by_cases hcF : c ∈ Fp
      · exact eq_triple_of_two_mem_not_subset (hunif Fp hFpH) hcx hcF hxF
          (by simp [S₆]) (by simp [S₆]) hsub
      · have hqF := hqcF.resolve_right hcF
        have hzF := hczF.resolve_left hcF
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hsub (subset_of_three_mem (hunif Fp hFpH) hbx hbz hxz hqF hxF hzF
            (by simp [S₆]) (by simp [S₆]) (by simp [S₆]))).elim
        · exact (hsub (subset_of_three_mem (hunif Fp hFpH) hax haz hxz hqF hxF hzF
            (by simp [S₆]) (by simp [S₆]) (by simp [S₆]))).elim
  -- Transversal-killing helper when H₀ contains the 4 base edges + Fcu + Fcx + E_au + E_bu
  have kill_all : ∀ {E_au E_bu : Finset V},
      Disjoint E_au {a, u} → Disjoint E_bu {b, u} →
      HasNoTwoTransversal {{a, b, c}, {a, u, x}, {b, u, x}, {c, u, z}, Fcu, Fcx, E_au, E_bu} := by
    intro E_au E_bu hEau hEbu S hS
    by_contra hall
    push Not at hall
    have h4 := twoTransversal_of_four_edges hab hac hbc
      (Ea := {u, x}) (Eb := {u, x}) (Ec := {u, z})
      (by simp [Finset.disjoint_left, hau.symm, hbu.symm, hcu.symm, hax.symm, hbx.symm, hcx.symm])
      (by simp [Finset.disjoint_left, hau.symm, hbu.symm, hcu.symm, hax.symm, hbx.symm, hcx.symm])
      (by simp [Finset.disjoint_left, hau.symm, hbu.symm, hcu.symm, haz.symm, hbz.symm, hcz.symm])
      hS
      (hall {a, b, c} (by simp)) (hall {a, u, x} (by simp))
      (hall {b, u, x} (by simp)) (hall {c, u, z} (by simp))
    rcases h4 with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hqu : q = u := by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with ⟨h1 | h1, h2 | h2⟩
        · exact h1
        · exact h1
        · exact h2
        · exact (hxz (h1.symm.trans h2)).elim
      subst hqu; exact hall E_au (by simp) hEau
    · have hqu : q = u := by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with ⟨h1 | h1, h2 | h2⟩
        · exact h1
        · exact h1
        · exact h2
        · exact (hxz (h1.symm.trans h2)).elim
      subst hqu; exact hall E_bu (by simp) hEbu
    · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with ⟨rfl | rfl, _⟩
      · exact hall Fcu (by simp) hFcud
      · exact hall Fcx (by simp) hFcxd
  -- Case split on Fau, Fbu
  have handle_cxw : ∀ {F : Finset V} {w : V},
      F ∈ H → w ∉ S₆ → F = {c, x, w} →
      ∃ H₀ : Finset (Finset V),
        H₀ ⊆ H ∧ IsIntersecting H₀ ∧ HasNoTwoTransversal H₀ ∧ (H₀.biUnion id).card ≤ 7 := by
    intro F w hFH hwS hFEq
    have hF_au : Disjoint F {a, u} := by
      rw [hFEq, Finset.disjoint_left]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl
      · simp [hac.symm, hcu]
      · simp [hax.symm, hux.symm]
      · rintro (rfl | rfl) <;> exact hwS (by simp [S₆])
    have hF_bu : Disjoint F {b, u} := by
      rw [hFEq, Finset.disjoint_left]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl
      · simp [hbc.symm, hcu]
      · simp [hbx.symm, hux.symm]
      · rintro (rfl | rfl) <;> exact hwS (by simp [S₆])
    have hwFcx : w ∈ Fcx := by
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (hint Fcx hFcxH F hFH)
      rw [hFEq] at hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
      rcases hv2 with rfl | rfl | rfl
      · exact (Finset.disjoint_left.mp hFcxd hv1 (by simp)).elim
      · exact (Finset.disjoint_left.mp hFcxd hv1 (by simp)).elim
      · exact hv1
    obtain ⟨v₁, hv₁F, v₂, hv₂F, hv12, hv₁S, hv₂S⟩ := hFcx_two
    have hFcx_sub : Fcx ⊆ insert w S₆ := by
      have hw1 : v₁ ≠ w := fun h => hwS (h ▸ hv₁S)
      have hw2 : v₂ ≠ w := fun h => hwS (h ▸ hv₂S)
      exact subset_of_three_mem (hunif Fcx hFcxH) hv12 hw1 hw2 hv₁F hv₂F hwFcx
        (Finset.mem_insert_of_mem hv₁S) (Finset.mem_insert_of_mem hv₂S) (Finset.mem_insert_self _ _)
    let H₀ : Finset (Finset V) := {{a, b, c}, {a, u, x}, {b, u, x}, {c, u, z}, Fcu, Fcx, F, F}
    have hH₀sub : H₀ ⊆ H := by
      intro e he
      simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    refine ⟨H₀, hH₀sub, isIntersecting_subset hint hH₀sub, kill_all hF_au hF_bu, ?_⟩
    have hsupp : H₀.biUnion id ⊆ insert w S₆ := by
      rw [Finset.biUnion_subset]
      intro e he
      simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · intro v hv; apply Finset.mem_insert_of_mem; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [S₆]
      · intro v hv; apply Finset.mem_insert_of_mem; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [S₆]
      · intro v hv; apply Finset.mem_insert_of_mem; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [S₆]
      · intro v hv; apply Finset.mem_insert_of_mem; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [S₆]
      · exact hFcu_sub.trans (Finset.subset_insert _ _)
      · exact hFcx_sub
      · rw [hFEq]; intro v hv; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (by simp [S₆])
        · exact Finset.mem_insert_of_mem (by simp [S₆])
        · exact Finset.mem_insert_self _ _
      · rw [hFEq]; intro v hv; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (by simp [S₆])
        · exact Finset.mem_insert_of_mem (by simp [S₆])
        · exact Finset.mem_insert_self _ _
    calc (H₀.biUnion id).card
        ≤ (insert w S₆).card := Finset.card_le_card hsupp
      _ ≤ S₆.card + 1 := Finset.card_insert_le _ _
      _ ≤ 7 := by omega
  rcases hFau_or hFauH hFaud (Or.inl ⟨rfl, rfl⟩) with hFau_sub | ⟨w, hwS, hEq⟩
  · rcases hFau_or hFbuH hFbud (Or.inr ⟨rfl, rfl⟩) with hFbu_sub | ⟨w, hwS, hEq⟩
    · -- Both Fau and Fbu lie inside S₆; only Fcx can add at most 1 vertex
      let H₀ : Finset (Finset V) := {{a, b, c}, {a, u, x}, {b, u, x}, {c, u, z}, Fcu, Fcx, Fau, Fbu}
      have hH₀sub : H₀ ⊆ H := by
        intro e he
        simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      refine ⟨H₀, hH₀sub, isIntersecting_subset hint hH₀sub, kill_all hFaud hFbud, ?_⟩
      obtain ⟨v₁, hv₁F, v₂, hv₂F, hv12, hv₁S, hv₂S⟩ := hFcx_two
      have hsupp : H₀.biUnion id ⊆ S₆ ∪ Fcx := by
        rw [Finset.biUnion_subset]
        intro e he
        simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · intro v hv; apply Finset.mem_union_left; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [S₆]
        · intro v hv; apply Finset.mem_union_left; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [S₆]
        · intro v hv; apply Finset.mem_union_left; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [S₆]
        · intro v hv; apply Finset.mem_union_left; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [S₆]
        · exact hFcu_sub.trans Finset.subset_union_left
        · exact Finset.subset_union_right
        · exact hFau_sub.trans Finset.subset_union_left
        · exact hFbu_sub.trans Finset.subset_union_left
      calc (H₀.biUnion id).card
          ≤ (S₆ ∪ Fcx).card := Finset.card_le_card hsupp
        _ ≤ S₆.card + 1 := card_union_le_add_one_of_two_inter (hunif Fcx hFcxH) hv12 hv₁F hv₂F hv₁S hv₂S
        _ ≤ 7 := by omega
    · exact handle_cxw hFbuH hwS hEq
  · exact handle_cxw hFauH hwS hEq

/-- Helper for Case 2c once we have one outside edge `E₁ = {b, x, w}` with `w ∉ {a, b, c, u, x}`. -/
private lemma kernel_le_seven_case2c_of_outside {H : Finset (Finset V)}
    (hunif : IsThreeUniform H) (hint : IsIntersecting H) (hno2 : HasNoTwoTransversal H)
    {a b c u x w : V}
    (hab : a ≠ b) (hac : a ≠ c) (hau : a ≠ u) (hax : a ≠ x)
    (hbc : b ≠ c) (hbu : b ≠ u) (hbx : b ≠ x)
    (hcu : c ≠ u) (hcx : c ≠ x) (hux : u ≠ x)
    (hwS : w ∉ ({a, b, c, u, x} : Finset V))
    (hT : ({a, b, c} : Finset V) ∈ H)
    (hTa : ({a, u, x} : Finset V) ∈ H)
    (hTb : ({b, u, x} : Finset V) ∈ H)
    (hTc : ({c, u, x} : Finset V) ∈ H)
    (hE₁ : ({b, x, w} : Finset V) ∈ H) :
    ∃ H₀ : Finset (Finset V),
      H₀ ⊆ H ∧ IsIntersecting H₀ ∧ HasNoTwoTransversal H₀ ∧
      (H₀.biUnion id).card ≤ 7 := by
  let S₅ : Finset V := {a, b, c, u, x}
  let S₆ : Finset V := insert w S₅
  have hwa : w ≠ a := fun h => hwS (by simp [h])
  have hwb : w ≠ b := fun h => hwS (by simp [h])
  have hwc : w ≠ c := fun h => hwS (by simp [h])
  have hwu : w ≠ u := fun h => hwS (by simp [h])
  have hwx : w ≠ x := fun h => hwS (by simp [h])
  have hS₅_card : S₅.card ≤ 5 := by
    calc S₅.card ≤ ({b, c, u, x} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c, u, x} : Finset V).card + 2 := by
        have := Finset.card_insert_le b ({c, u, x} : Finset V); omega
      _ ≤ ({u, x} : Finset V).card + 3 := by
        have := Finset.card_insert_le c ({u, x} : Finset V); omega
      _ ≤ ({x} : Finset V).card + 4 := by
        have := Finset.card_insert_le u ({x} : Finset V); omega
      _ = 5 := by simp
  have hS₆_card : S₆.card ≤ 6 := (Finset.card_insert_le w S₅).trans (by omega)
  -- Core step once E₂ = {a', u, w} ∈ H (for a' ∈ {a, c} with other c' ∈ {c, a}):
  have finish_with_E2 : ∀ {a' c' : V},
      ((a' = a ∧ c' = c) ∨ (a' = c ∧ c' = a)) →
      ({a', u, w} : Finset V) ∈ H →
      ∃ H₀ : Finset (Finset V),
        H₀ ⊆ H ∧ IsIntersecting H₀ ∧ HasNoTwoTransversal H₀ ∧ (H₀.biUnion id).card ≤ 7 := by
    intro a' c' hac' hE₂
    have ha'b : a' ≠ b := by rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hbc.symm]
    have ha'c' : a' ≠ c' := by rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hac; exact hac.symm]
    have ha'u : a' ≠ u := by rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hau; exact hcu]
    have ha'x : a' ≠ x := by rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hax; exact hcx]
    have hc'b : c' ≠ b := by rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hbc.symm; exact hab]
    have hc'u : c' ≠ u := by rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hcu; exact hau]
    have hc'x : c' ≠ x := by rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hcx; exact hax]
    have hwa' : w ≠ a' := by rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hwa; exact hwc]
    have hwc' : w ≠ c' := by rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hwc; exact hwa]
    have hT' : ({a', b, c'} : Finset V) ∈ H := by
      rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hT
      · rw [triple_swap13]; exact hT
    have hTa' : ({a', u, x} : Finset V) ∈ H := by
      rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hTc' : ({c', u, x} : Finset V) ∈ H := by
      rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hS₅_eq : ({a', b, c', u, x} : Finset V) = S₅ := by
      rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · ext v; simp only [S₅, Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
    obtain ⟨Fbu, hFbuH, hFbud⟩ := hno2 {b, u} Finset.card_le_two
    obtain ⟨Fa'x, hFa'xH, hFa'xd⟩ := hno2 {a', x} Finset.card_le_two
    -- Check Fbu and Fa'x membership properties
    have hbFbu : b ∉ Fbu := fun h => Finset.disjoint_left.mp hFbud h (by simp)
    have huFbu : u ∉ Fbu := fun h => Finset.disjoint_left.mp hFbud h (by simp)
    have hxFbu : x ∈ Fbu := by
      obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fbu hFbuH _ hTb)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (hbFbu hvF).elim
      · exact (huFbu hvF).elim
      · exact hvF
    have ha'c'_Fbu : a' ∈ Fbu ∨ c' ∈ Fbu := by
      obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fbu hFbuH _ hT')
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl hvF
      · exact (hbFbu hvF).elim
      · exact Or.inr hvF
    have ha'w_Fbu : a' ∈ Fbu ∨ w ∈ Fbu := by
      obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fbu hFbuH _ hE₂)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl hvF
      · exact (huFbu hvF).elim
      · exact Or.inr hvF
    have ha'Fa'x : a' ∉ Fa'x := fun h => Finset.disjoint_left.mp hFa'xd h (by simp)
    have hxFa'x : x ∉ Fa'x := fun h => Finset.disjoint_left.mp hFa'xd h (by simp)
    have huFa'x : u ∈ Fa'x := by
      obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fa'x hFa'xH _ hTa')
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (ha'Fa'x hvF).elim
      · exact hvF
      · exact (hxFa'x hvF).elim
    have hbc'_Fa'x : b ∈ Fa'x ∨ c' ∈ Fa'x := by
      obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fa'x hFa'xH _ hT')
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (ha'Fa'x hvF).elim
      · exact Or.inl hvF
      · exact Or.inr hvF
    let H₀ : Finset (Finset V) :=
      {{a', b, c'}, {a', u, x}, {b, u, x}, {c', u, x}, {b, x, w}, {a', u, w}, Fbu, Fa'x}
    have hH₀sub : H₀ ⊆ H := by
      intro e he
      simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hH₀_no2 : HasNoTwoTransversal H₀ := by
      intro S hS
      by_contra hall
      push Not at hall
      have h4 := twoTransversal_of_four_edges ha'b ha'c' hc'b.symm
        (Ea := {u, x}) (Eb := {u, x}) (Ec := {u, x})
        (by simp [Finset.disjoint_left, ha'u.symm, hbu.symm, hc'u.symm, ha'x.symm, hbx.symm, hc'x.symm])
        (by simp [Finset.disjoint_left, ha'u.symm, hbu.symm, hc'u.symm, ha'x.symm, hbx.symm, hc'x.symm])
        (by simp [Finset.disjoint_left, ha'u.symm, hbu.symm, hc'u.symm, ha'x.symm, hbx.symm, hc'x.symm])
        hS
        (hall {a', b, c'} (by simp [H₀])) (hall {a', u, x} (by simp [H₀]))
        (hall {b, u, x} (by simp [H₀])) (hall {c', u, x} (by simp [H₀]))
      rcases h4 with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, and_self] at hq
        rcases hq with rfl | rfl
        · apply hall ({b, x, w} : Finset V) (by simp [H₀])
          rw [Finset.disjoint_left]; intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl
          · simp [ha'b.symm, hbu]
          · simp [ha'x.symm, hux.symm]
          · simp [hwa', hwu]
        · exact hall Fa'x (by simp [H₀]) hFa'xd
      · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, and_self] at hq
        rcases hq with rfl | rfl
        · exact hall Fbu (by simp [H₀]) hFbud
        · apply hall ({a', u, w} : Finset V) (by simp [H₀])
          rw [Finset.disjoint_left]; intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl
          · simp [ha'b, ha'x]
          · simp [hbu.symm, hux]
          · simp [hwb, hwx]
      · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, and_self] at hq
        rcases hq with rfl | rfl
        · apply hall ({b, x, w} : Finset V) (by simp [H₀])
          rw [Finset.disjoint_left]; intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl
          · simp [hc'b.symm, hbu]
          · simp [hc'x.symm, hux.symm]
          · simp [hwc', hwu]
        · apply hall ({a', u, w} : Finset V) (by simp [H₀])
          rw [Finset.disjoint_left]; intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl
          · simp [ha'c', ha'x]
          · simp [hc'u.symm, hux]
          · simp [hwc', hwx]
    refine ⟨H₀, hH₀sub, isIntersecting_subset hint hH₀sub, hH₀_no2, ?_⟩
    have hbase_sub : ∀ e ∈ ({({a', b, c'} : Finset V), {a', u, x}, {b, u, x}, {c', u, x},
        {b, x, w}, {a', u, w}} : Finset (Finset V)), e ⊆ S₆ := by
      intro e he v hv
      have hS₆_mem : ∀ z ∈ ({a', b, c', u, x} : Finset V), z ∈ S₆ := fun z hz =>
        Finset.mem_insert_of_mem (hS₅_eq ▸ hz)
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Finset.mem_insert, Finset.mem_singleton] at hv;
         rcases hv with rfl | rfl | rfl)
      all_goals first
        | exact Finset.mem_insert_self _ _
        | exact hS₆_mem _ (by simp)
    by_cases hFbu_sub : Fbu ⊆ S₆
    · -- Fbu ⊆ S₆, and Fa'x has at least 2 elements in S₆
      have hsupp : H₀.biUnion id ⊆ S₆ ∪ Fa'x := by
        rw [Finset.biUnion_subset]
        intro e he
        simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hbase_sub _ (by simp)).trans Finset.subset_union_left
        · exact (hbase_sub _ (by simp)).trans Finset.subset_union_left
        · exact (hbase_sub _ (by simp)).trans Finset.subset_union_left
        · exact (hbase_sub _ (by simp)).trans Finset.subset_union_left
        · exact (hbase_sub _ (by simp)).trans Finset.subset_union_left
        · exact (hbase_sub _ (by simp)).trans Finset.subset_union_left
        · exact hFbu_sub.trans Finset.subset_union_left
        · exact Finset.subset_union_right
      have hS₆_mem : ∀ z ∈ ({a', b, c', u, x} : Finset V), z ∈ S₆ := fun z hz =>
        Finset.mem_insert_of_mem (hS₅_eq ▸ hz)
      rcases hbc'_Fa'x with hbF | hc'F
      · calc (H₀.biUnion id).card
            ≤ (S₆ ∪ Fa'x).card := Finset.card_le_card hsupp
          _ ≤ S₆.card + 1 := card_union_le_add_one_of_two_inter (hunif Fa'x hFa'xH) hbu.symm
              huFa'x hbF (hS₆_mem u (by simp)) (hS₆_mem b (by simp))
          _ ≤ 7 := by omega
      · calc (H₀.biUnion id).card
            ≤ (S₆ ∪ Fa'x).card := Finset.card_le_card hsupp
          _ ≤ S₆.card + 1 := card_union_le_add_one_of_two_inter (hunif Fa'x hFa'xH) hc'u.symm
              huFa'x hc'F (hS₆_mem u (by simp)) (hS₆_mem c' (by simp))
          _ ≤ 7 := by omega
    · -- Fbu ⊄ S₆ forces a' ∈ Fbu, hence Fbu = {a', x, w'} for w' ∉ S₆, and w' ∈ Fa'x so Fa'x ⊆ insert w' S₆!
      have hS₆_mem : ∀ z ∈ ({a', b, c', u, x} : Finset V), z ∈ S₆ := fun z hz =>
        Finset.mem_insert_of_mem (hS₅_eq ▸ hz)
      have ha'Fbu : a' ∈ Fbu := by
        by_contra hna'
        have hc'F := ha'c'_Fbu.resolve_left hna'
        have hwF := ha'w_Fbu.resolve_left hna'
        exact hFbu_sub (subset_of_three_mem (hunif Fbu hFbuH) hc'x.symm hwx.symm hwc'.symm
          hxFbu hc'F hwF (hS₆_mem x (by simp)) (hS₆_mem c' (by simp)) (Finset.mem_insert_self w S₅))
      obtain ⟨w', hw'S₆, hFbuEq⟩ := eq_triple_of_two_mem_not_subset (hunif Fbu hFbuH) ha'x
        ha'Fbu hxFbu (hS₆_mem a' (by simp)) (hS₆_mem x (by simp)) hFbu_sub
      have hw'Fa'x : w' ∈ Fa'x := by
        obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (hint Fa'x hFa'xH Fbu hFbuH)
        rw [hFbuEq] at hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
        rcases hv2 with rfl | rfl | rfl
        · exact (ha'Fa'x hv1).elim
        · exact (hxFa'x hv1).elim
        · exact hv1
      have hw'u : u ≠ w' := fun h => hw'S₆ (h ▸ hS₆_mem u (by simp))
      have hw'b : b ≠ w' := fun h => hw'S₆ (h ▸ hS₆_mem b (by simp))
      have hw'c' : c' ≠ w' := fun h => hw'S₆ (h ▸ hS₆_mem c' (by simp))
      have hFa'x_sub : Fa'x ⊆ insert w' S₆ := by
        rcases hbc'_Fa'x with hbF | hc'F
        · exact subset_of_three_mem (hunif Fa'x hFa'xH) hbu.symm hw'u hw'b
            huFa'x hbF hw'Fa'x
            (Finset.mem_insert_of_mem (hS₆_mem u (by simp)))
            (Finset.mem_insert_of_mem (hS₆_mem b (by simp)))
            (Finset.mem_insert_self w' S₆)
        · exact subset_of_three_mem (hunif Fa'x hFa'xH) hc'u.symm hw'u hw'c'
            huFa'x hc'F hw'Fa'x
            (Finset.mem_insert_of_mem (hS₆_mem u (by simp)))
            (Finset.mem_insert_of_mem (hS₆_mem c' (by simp)))
            (Finset.mem_insert_self w' S₆)
      have hFbu_sub' : Fbu ⊆ insert w' S₆ := by
        rw [hFbuEq]; intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (hS₆_mem v (by simp))
        · exact Finset.mem_insert_of_mem (hS₆_mem v (by simp))
        · exact Finset.mem_insert_self v S₆
      have hsupp : H₀.biUnion id ⊆ insert w' S₆ := by
        rw [Finset.biUnion_subset]
        intro e he
        simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hbase_sub _ (by simp)).trans (Finset.subset_insert _ _)
        · exact (hbase_sub _ (by simp)).trans (Finset.subset_insert _ _)
        · exact (hbase_sub _ (by simp)).trans (Finset.subset_insert _ _)
        · exact (hbase_sub _ (by simp)).trans (Finset.subset_insert _ _)
        · exact (hbase_sub _ (by simp)).trans (Finset.subset_insert _ _)
        · exact (hbase_sub _ (by simp)).trans (Finset.subset_insert _ _)
        · exact hFbu_sub'
        · exact hFa'x_sub
      calc (H₀.biUnion id).card
          ≤ (insert w' S₆).card := Finset.card_le_card hsupp
        _ ≤ S₆.card + 1 := Finset.card_insert_le _ _
        _ ≤ 7 := by omega
  -- Now pick Fbx avoiding {b, x}; it must be {a, u, w} or {c, u, w}!
  obtain ⟨Fbx, hFbxH, hFbxd⟩ := hno2 {b, x} Finset.card_le_two
  have hbF : b ∉ Fbx := fun h => Finset.disjoint_left.mp hFbxd h (by simp)
  have hxF : x ∉ Fbx := fun h => Finset.disjoint_left.mp hFbxd h (by simp)
  have huF : u ∈ Fbx := by
    obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fbx hFbxH _ hTb)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (hbF hvF).elim
    · exact hvF
    · exact (hxF hvF).elim
  have hwF : w ∈ Fbx := by
    obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fbx hFbxH _ hE₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (hbF hvF).elim
    · exact (hxF hvF).elim
    · exact hvF
  have hacF : a ∈ Fbx ∨ c ∈ Fbx := by
    obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint Fbx hFbxH _ hT)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inl hvF
    · exact (hbF hvF).elim
    · exact Or.inr hvF
  rcases hacF with haF | hcF
  · have hEq := eq_triple_of_three_mem (hunif Fbx hFbxH) hau hwa.symm hwu.symm haF huF hwF
    exact finish_with_E2 (Or.inl ⟨rfl, rfl⟩) (hEq ▸ hFbxH)
  · have hEq := eq_triple_of_three_mem (hunif Fbx hFbxH) hcu hwc.symm hwu.symm hcF huF hwF
    exact finish_with_E2 (Or.inr ⟨rfl, rfl⟩) (hEq ▸ hFbxH)

/-- Case 2c of the `7`-vertex kernel lemma: `Ea = Eb = Ec = {u, x}`. -/
private lemma kernel_le_seven_case2c {H : Finset (Finset V)}
    (hunif : IsThreeUniform H) (hint : IsIntersecting H) (hno2 : HasNoTwoTransversal H)
    {a b c u x : V}
    (hab : a ≠ b) (hac : a ≠ c) (hau : a ≠ u) (hax : a ≠ x)
    (hbc : b ≠ c) (hbu : b ≠ u) (hbx : b ≠ x)
    (hcu : c ≠ u) (hcx : c ≠ x) (hux : u ≠ x)
    (hT : ({a, b, c} : Finset V) ∈ H)
    (hTa : ({a, u, x} : Finset V) ∈ H)
    (hTb : ({b, u, x} : Finset V) ∈ H)
    (hTc : ({c, u, x} : Finset V) ∈ H) :
    ∃ H₀ : Finset (Finset V),
      H₀ ⊆ H ∧ IsIntersecting H₀ ∧ HasNoTwoTransversal H₀ ∧
      (H₀.biUnion id).card ≤ 7 := by
  let S₅ : Finset V := {a, b, c, u, x}
  obtain ⟨Fau, hFauH, hFaud⟩ := hno2 {a, u} Finset.card_le_two
  obtain ⟨Fbu, hFbuH, hFbud⟩ := hno2 {b, u} Finset.card_le_two
  obtain ⟨Fcu, hFcuH, hFcud⟩ := hno2 {c, u} Finset.card_le_two
  obtain ⟨Fax, hFaxH, hFaxd⟩ := hno2 {a, x} Finset.card_le_two
  obtain ⟨Fbx, hFbxH, hFbxd⟩ := hno2 {b, x} Finset.card_le_two
  obtain ⟨Fcx, hFcxH, hFcxd⟩ := hno2 {c, x} Finset.card_le_two
  -- Any outside edge avoiding {p, q} (p ∈ {a,b,c}, q ∈ {u,x}) triggers kernel_le_seven_case2c_of_outside!
  have dispatch_out : ∀ {p₁ p₂ p₃ q₁ q₂ : V} {F : Finset V},
      F ∈ H → ¬ F ⊆ S₅ → Disjoint F {p₁, q₁} →
      ({p₁, p₂, p₃} : Finset V) = {a, b, c} →
      ({q₁, q₂} : Finset V) = {u, x} →
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → q₁ ≠ q₂ →
      ∃ H₀ : Finset (Finset V),
        H₀ ⊆ H ∧ IsIntersecting H₀ ∧ HasNoTwoTransversal H₀ ∧ (H₀.biUnion id).card ≤ 7 := by
    intro p₁ p₂ p₃ q₁ q₂ F hFH hnot hFd hpEq hqEq hp12 hp13 hp23 hq12
    have hS₅_eq : ({p₁, p₂, p₃, q₁, q₂} : Finset V) = S₅ := by
      ext v
      have hp : v ∈ ({p₁, p₂, p₃} : Finset V) ↔ v ∈ ({a, b, c} : Finset V) := by rw [hpEq]
      have hq : v ∈ ({q₁, q₂} : Finset V) ↔ v ∈ ({u, x} : Finset V) := by rw [hqEq]
      simp only [S₅, Finset.mem_insert, Finset.mem_singleton] at hp hq ⊢
      constructor
      · rintro (h | h | h | h | h)
        · rcases hp.mp (Or.inl h) with h' | h' | h' <;> simp [h']
        · rcases hp.mp (Or.inr (Or.inl h)) with h' | h' | h' <;> simp [h']
        · rcases hp.mp (Or.inr (Or.inr h)) with h' | h' | h' <;> simp [h']
        · rcases hq.mp (Or.inl h) with h' | h' <;> simp [h']
        · rcases hq.mp (Or.inr h) with h' | h' <;> simp [h']
      · rintro (h | h | h | h | h)
        · rcases hp.mpr (Or.inl h) with h' | h' | h' <;> simp [h']
        · rcases hp.mpr (Or.inr (Or.inl h)) with h' | h' | h' <;> simp [h']
        · rcases hp.mpr (Or.inr (Or.inr h)) with h' | h' | h' <;> simp [h']
        · rcases hq.mpr (Or.inl h) with h' | h' <;> simp [h']
        · rcases hq.mpr (Or.inr h) with h' | h' <;> simp [h']
    have hT_mem : ∀ p ∈ ({p₁, p₂, p₃} : Finset V), ({p, q₁, q₂} : Finset V) ∈ H := by
      intro p hp
      have hp' : p ∈ ({a, b, c} : Finset V) := hpEq ▸ hp
      have hpair : ({p, q₁, q₂} : Finset V) = {p, u, x} := by
        ext v
        have hq : v ∈ ({q₁, q₂} : Finset V) ↔ v ∈ ({u, x} : Finset V) := by rw [hqEq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        constructor
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (hq.mp (Or.inl h))
          · exact Or.inr (hq.mp (Or.inr h))
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (hq.mpr (Or.inl h))
          · exact Or.inr (hq.mpr (Or.inr h))
      rw [hpair]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
      rcases hp' with rfl | rfl | rfl <;> assumption
    have hdisj_pq : ∀ p ∈ ({p₁, p₂, p₃} : Finset V), ∀ q ∈ ({q₁, q₂} : Finset V), p ≠ q := by
      intro p hp q hq
      have hp' : p ∈ ({a, b, c} : Finset V) := hpEq ▸ hp
      have hq' : q ∈ ({u, x} : Finset V) := hqEq ▸ hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp' hq'
      rcases hp' with rfl | rfl | rfl <;> rcases hq' with rfl | rfl <;> assumption
    have hp₁F : p₁ ∉ F := fun h => Finset.disjoint_left.mp hFd h (by simp)
    have hq₁F : q₁ ∉ F := fun h => Finset.disjoint_left.mp hFd h (by simp)
    have hq₂F : q₂ ∈ F := by
      obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint F hFH _ (hT_mem p₁ (by simp)))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (hp₁F hvF).elim
      · exact (hq₁F hvF).elim
      · exact hvF
    have hp23F : p₂ ∈ F ∨ p₃ ∈ F := by
      obtain ⟨v, hvF, hv⟩ := Finset.not_disjoint_iff.mp (hint F hFH _ (hpEq ▸ hT))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (hp₁F hvF).elim
      · exact Or.inl hvF
      · exact Or.inr hvF
    rcases hp23F with hp₂F | hp₃F
    · obtain ⟨w, hwS, hEq⟩ := eq_triple_of_two_mem_not_subset (hunif F hFH)
        (hdisj_pq p₂ (by simp) q₂ (by simp)) hp₂F hq₂F
        (hS₅_eq ▸ by simp) (hS₅_eq ▸ by simp) hnot
      exact kernel_le_seven_case2c_of_outside hunif hint hno2
        hp12 hp13 (hdisj_pq p₁ (by simp) q₁ (by simp)) (hdisj_pq p₁ (by simp) q₂ (by simp))
        hp23 (hdisj_pq p₂ (by simp) q₁ (by simp)) (hdisj_pq p₂ (by simp) q₂ (by simp))
        (hdisj_pq p₃ (by simp) q₁ (by simp)) (hdisj_pq p₃ (by simp) q₂ (by simp)) hq12
        (hS₅_eq.symm ▸ hwS) (hpEq ▸ hT)
        (hT_mem p₁ (by simp)) (hT_mem p₂ (by simp)) (hT_mem p₃ (by simp)) (hEq ▸ hFH)
    · obtain ⟨w, hwS, hEq⟩ := eq_triple_of_two_mem_not_subset (hunif F hFH)
        (hdisj_pq p₃ (by simp) q₂ (by simp)) hp₃F hq₂F
        (hS₅_eq ▸ by simp) (hS₅_eq ▸ by simp) hnot
      have hS₅_eq' : ({p₁, p₃, p₂, q₁, q₂} : Finset V) = S₅ := by
        rw [← hS₅_eq]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
      have hT' : ({p₁, p₃, p₂} : Finset V) ∈ H := by
        rw [triple_swap23]; exact hpEq ▸ hT
      exact kernel_le_seven_case2c_of_outside hunif hint hno2
        hp13 hp12 (hdisj_pq p₁ (by simp) q₁ (by simp)) (hdisj_pq p₁ (by simp) q₂ (by simp))
        hp23.symm (hdisj_pq p₃ (by simp) q₁ (by simp)) (hdisj_pq p₃ (by simp) q₂ (by simp))
        (hdisj_pq p₂ (by simp) q₁ (by simp)) (hdisj_pq p₂ (by simp) q₂ (by simp)) hq12
        (hS₅_eq'.symm ▸ hwS) hT'
        (hT_mem p₁ (by simp)) (hT_mem p₃ (by simp)) (hT_mem p₂ (by simp)) (hEq ▸ hFH)
  by_cases h1 : Fau ⊆ S₅; swap
  · exact dispatch_out hFauH h1 hFaud rfl rfl hab hac hbc hux
  by_cases h2 : Fbu ⊆ S₅; swap
  · exact dispatch_out hFbuH h2 hFbud (triple_rot1 a b c) rfl hbc hab.symm hac.symm hux
  by_cases h3 : Fcu ⊆ S₅; swap
  · exact dispatch_out hFcuH h3 hFcud (triple_rot2 a b c) rfl hac.symm hbc.symm hab hux
  by_cases h4 : Fax ⊆ S₅; swap
  · exact dispatch_out hFaxH h4 hFaxd rfl (Finset.pair_comm x u) hab hac hbc hux.symm
  by_cases h5 : Fbx ⊆ S₅; swap
  · exact dispatch_out hFbxH h5 hFbxd (triple_rot1 a b c) (Finset.pair_comm x u)
      hbc hab.symm hac.symm hux.symm
  by_cases h6 : Fcx ⊆ S₅; swap
  · exact dispatch_out hFcxH h6 hFcxd (triple_rot2 a b c) (Finset.pair_comm x u)
      hac.symm hbc.symm hab hux.symm
  -- All 6 avoiding edges lie inside S₅ (size ≤ 5 ≤ 7)!
  let H₀ : Finset (Finset V) :=
    {{a, b, c}, {a, u, x}, {b, u, x}, {c, u, x}, Fau, Fbu, Fcu, Fax, Fbx, Fcx}
  have hH₀sub : H₀ ⊆ H := by
    intro e he
    simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨H₀, hH₀sub, isIntersecting_subset hint hH₀sub, ?_, ?_⟩
  · intro S hS
    by_contra hall
    push Not at hall
    have h4 := twoTransversal_of_four_edges hab hac hbc
      (Ea := {u, x}) (Eb := {u, x}) (Ec := {u, x})
      (by simp [Finset.disjoint_left, hau.symm, hbu.symm, hcu.symm, hax.symm, hbx.symm, hcx.symm])
      (by simp [Finset.disjoint_left, hau.symm, hbu.symm, hcu.symm, hax.symm, hbx.symm, hcx.symm])
      (by simp [Finset.disjoint_left, hau.symm, hbu.symm, hcu.symm, hax.symm, hbx.symm, hcx.symm])
      hS
      (hall {a, b, c} (by simp [H₀])) (hall {a, u, x} (by simp [H₀]))
      (hall {b, u, x} (by simp [H₀])) (hall {c, u, x} (by simp [H₀]))
    rcases h4 with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, and_self] at hq
      rcases hq with rfl | rfl
      · exact hall Fau (by simp [H₀]) hFaud
      · exact hall Fax (by simp [H₀]) hFaxd
    · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, and_self] at hq
      rcases hq with rfl | rfl
      · exact hall Fbu (by simp [H₀]) hFbud
      · exact hall Fbx (by simp [H₀]) hFbxd
    · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, and_self] at hq
      rcases hq with rfl | rfl
      · exact hall Fcu (by simp [H₀]) hFcud
      · exact hall Fcx (by simp [H₀]) hFcxd
  · have hsupp : H₀.biUnion id ⊆ S₅ := by
      rw [Finset.biUnion_subset]
      intro e he
      simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · intro v hv; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [S₅]
      · intro v hv; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [S₅]
      · intro v hv; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [S₅]
      · intro v hv; simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [S₅]
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
    have hS₅_card : S₅.card ≤ 5 := by
      calc S₅.card ≤ ({b, c, u, x} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({c, u, x} : Finset V).card + 2 := by
          have := Finset.card_insert_le b ({c, u, x} : Finset V); omega
        _ ≤ ({u, x} : Finset V).card + 3 := by
          have := Finset.card_insert_le c ({u, x} : Finset V); omega
        _ ≤ ({x} : Finset V).card + 4 := by
          have := Finset.card_insert_le u ({x} : Finset V); omega
        _ = 5 := by simp
    exact (Finset.card_le_card hsupp).trans (by omega)

/-- Structure lemma for three pairwise intersecting `2`-sets `Ea, Eb, Ec` disjoint from `{a, b, c}`:
they fall into one of the four canonical intersection patterns. -/
private lemma three_intersecting_pairs_cases {a b c : V} {Ea Eb Ec : Finset V}
    (hEa2 : Ea.card = 2) (hEb2 : Eb.card = 2) (hEc2 : Ec.card = 2)
    (hEab : ¬ Disjoint Ea Eb) (hEac : ¬ Disjoint Ea Ec) (hEbc : ¬ Disjoint Eb Ec)
    (hEaT : Disjoint Ea {a, b, c}) (hEbT : Disjoint Eb {a, b, c}) (hEcT : Disjoint Ec {a, b, c}) :
    (∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x ∉ ({a, b, c} : Finset V) ∧ y ∉ ({a, b, c} : Finset V) ∧ z ∉ ({a, b, c} : Finset V) ∧
      Ea = {x, y} ∧ Eb = {y, z} ∧ Ec = {x, z}) ∨
    (∃ u x y z : V, u ∉ ({a, b, c} : Finset V) ∧
      x ∉ ({a, b, c} : Finset V) ∧ y ∉ ({a, b, c} : Finset V) ∧ z ∉ ({a, b, c} : Finset V) ∧
      u ≠ x ∧ u ≠ y ∧ u ≠ z ∧
      Ea = {u, x} ∧ Eb = {u, y} ∧ Ec = {u, z}) := by
  by_cases htri : (Ea ∩ Eb ∩ Ec).Nonempty
  · right
    obtain ⟨u, hu⟩ := htri
    have huEa : u ∈ Ea := (Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).1
    have huEb : u ∈ Eb := (Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).2
    have huEc : u ∈ Ec := (Finset.mem_inter.mp hu).2
    have extract : ∀ {E : Finset V}, E.card = 2 → u ∈ E → Disjoint E {a, b, c} →
        ∃ x : V, x ∉ ({a, b, c} : Finset V) ∧ u ≠ x ∧ E = {u, x} := by
      intro E hE2 huE hET
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hE2
      simp only [Finset.mem_insert, Finset.mem_singleton] at huE
      rcases huE with hup | huq
      · exact ⟨q, fun h => Finset.disjoint_left.mp hET (by simp) h, hup ▸ hpq, hup ▸ rfl⟩
      · exact ⟨p, fun h => Finset.disjoint_left.mp hET (by simp) h, huq ▸ hpq.symm, huq ▸ Finset.pair_comm p q⟩
    obtain ⟨x, hxT, hux, hEa⟩ := extract hEa2 huEa hEaT
    obtain ⟨y, hyT, huy, hEb⟩ := extract hEb2 huEb hEbT
    obtain ⟨z, hzT, huz, hEc⟩ := extract hEc2 huEc hEcT
    exact ⟨u, x, y, z, fun h => Finset.disjoint_left.mp hEaT huEa h,
      hxT, hyT, hzT, hux, huy, huz, hEa, hEb, hEc⟩
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at htri
    have hnot3 : ∀ v, v ∈ Ea → v ∈ Eb → v ∉ Ec := by
      intro v hva hvb hvc
      have : v ∈ Ea ∩ Eb ∩ Ec := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hva, hvb⟩, hvc⟩
      rw [htri] at this; exact Finset.notMem_empty v this
    obtain ⟨y, hyEa, hyEb⟩ := Finset.not_disjoint_iff.mp hEab
    have hyEc : y ∉ Ec := hnot3 y hyEa hyEb
    obtain ⟨x, hxEa, hxEc⟩ := Finset.not_disjoint_iff.mp hEac
    have hxy : x ≠ y := fun h => hyEc (h ▸ hxEc)
    have hxEb : x ∉ Eb := fun h => hnot3 x hxEa h hxEc
    obtain ⟨z, hzEb, hzEc⟩ := Finset.not_disjoint_iff.mp hEbc
    have hxz : x ≠ z := fun h => hxEb (h ▸ hzEb)
    have hyz : y ≠ z := fun h => hyEc (h ▸ hzEc)
    have eq_pair : ∀ {E : Finset V} {p q : V}, E.card = 2 → p ≠ q → p ∈ E → q ∈ E → E = {p, q} := by
      intro E p q hE2 hpq hpE hqE
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
      · rw [hE2, Finset.card_pair hpq]
    exact ⟨x, y, z, hxy, hxz, hyz,
      fun h => Finset.disjoint_left.mp hEaT hxEa h,
      fun h => Finset.disjoint_left.mp hEaT hyEa h,
      fun h => Finset.disjoint_left.mp hEbT hzEb h,
      eq_pair hEa2 hxy hxEa hyEa,
      eq_pair hEb2 hyz hyEb hzEb,
      eq_pair hEc2 hxz hxEc hzEc⟩

/-- **`3`-Uniform Hypergraph `7`-Vertex Kernel Lemma:**
Every finite intersecting `3`-uniform hypergraph `H` with transversal number at least `3`
(no `2`-element transversal) contains an intersecting subhypergraph `H₀ ⊆ H` with no
`2`-element transversal whose vertex support `H₀.biUnion id` has cardinality at most `7`. -/
theorem intersecting_threeUniform_tau_three_kernel_le_seven
    {H : Finset (Finset V)}
    (hunif : IsThreeUniform H) (hint : IsIntersecting H)
    (hno2 : HasNoTwoTransversal H) :
    ∃ H₀ : Finset (Finset V),
      H₀ ⊆ H ∧ IsIntersecting H₀ ∧ HasNoTwoTransversal H₀ ∧
      (H₀.biUnion id).card ≤ 7 := by
  obtain ⟨T, hTH, _⟩ := hno2 ∅ (by simp)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (hunif T hTH)
  obtain ⟨Ta, hTaH, hTad⟩ := hno2 {b, c} Finset.card_le_two
  obtain ⟨Tb, hTbH, hTbd⟩ := hno2 {a, c} Finset.card_le_two
  obtain ⟨Tc, hTcH, hTcd⟩ := hno2 {a, b} Finset.card_le_two
  have extract_link : ∀ {p q r : V} {Tp : Finset V},
      Tp ∈ H → Disjoint Tp {q, r} → ({p, q, r} : Finset V) ∈ H →
      p ∈ Tp ∧ (Tp.erase p).card = 2 ∧ Disjoint (Tp.erase p) {p, q, r} ∧
        insert p (Tp.erase p) = Tp := by
    intro p q r Tp hTpH hTpd hT'
    have hq : q ∉ Tp := fun h => Finset.disjoint_left.mp hTpd h (by simp)
    have hr : r ∉ Tp := fun h => Finset.disjoint_left.mp hTpd h (by simp)
    have hp : p ∈ Tp := by
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (hint Tp hTpH _ hT')
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
      rcases hv2 with rfl | rfl | rfl
      · exact hv1
      · exact (hq hv1).elim
      · exact (hr hv1).elim
    refine ⟨hp, ?_, ?_, Finset.insert_erase hp⟩
    · rw [Finset.card_erase_of_mem hp, hunif Tp hTpH]
    · rw [Finset.disjoint_left]
      intro v hv
      obtain ⟨hvp, hvTp⟩ := Finset.mem_erase.mp hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hvp, fun h => hq (h ▸ hvTp), fun h => hr (h ▸ hvTp)⟩
  obtain ⟨haTa, hEa2, hEaT, hEaIns⟩ := extract_link (p := a) (q := b) (r := c) hTaH hTad hTH
  obtain ⟨hbTb, hEb2, hEbT, hEbIns⟩ := extract_link (p := b) (q := a) (r := c) hTbH hTbd
    (by rw [triple_swap12]; exact hTH)
  obtain ⟨hcTc, hEc2, hEcT, hEcIns⟩ := extract_link (p := c) (q := a) (r := b) hTcH hTcd
    (by rw [triple_rot2]; exact hTH)
  let Ea := Ta.erase a
  let Eb := Tb.erase b
  let Ec := Tc.erase c
  have hEbT' : Disjoint Eb {a, b, c} := by rw [← triple_swap12 a b c]; exact hEbT
  have hEcT' : Disjoint Ec {a, b, c} := by rw [← triple_rot2 a b c]; exact hEcT
  have links_inter : ∀ {p q : V} {Ep Eq : Finset V},
      p ≠ q → Disjoint Ep {a, b, c} → Disjoint Eq {a, b, c} →
      p ∈ ({a, b, c} : Finset V) → q ∈ ({a, b, c} : Finset V) →
      ¬ Disjoint (insert p Ep) (insert q Eq) → ¬ Disjoint Ep Eq := by
    intro p q Ep Eq hpq hEpT hEqT hpT hqT hint_pq hdisj
    apply hint_pq
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_insert.mp hv1 with rfl | hv1' <;> rcases Finset.mem_insert.mp hv2 with h | hv2'
    · exact hpq h
    · exact Finset.disjoint_left.mp hEqT hv2' hpT
    · exact Finset.disjoint_left.mp hEpT hv1' (h ▸ hqT)
    · exact Finset.disjoint_left.mp hdisj hv1' hv2'
  have hEab : ¬ Disjoint Ea Eb :=
    links_inter hab hEaT hEbT' (by simp) (by simp) (by rw [hEaIns, hEbIns]; exact hint Ta hTaH Tb hTbH)
  have hEac : ¬ Disjoint Ea Ec :=
    links_inter hac hEaT hEcT' (by simp) (by simp) (by rw [hEaIns, hEcIns]; exact hint Ta hTaH Tc hTcH)
  have hEbc : ¬ Disjoint Eb Ec :=
    links_inter hbc hEbT' hEcT' (by simp) (by simp) (by rw [hEbIns, hEcIns]; exact hint Tb hTbH Tc hTcH)
  rcases three_intersecting_pairs_cases hEa2 hEb2 hEc2 hEab hEac hEbc hEaT hEbT' hEcT' with
    ⟨x, y, z, hxy, hxz, hyz, hxT, hyT, hzT, hEaEq, hEbEq, hEcEq⟩ |
    ⟨u, x, y, z, huT, hxT, hyT, hzT, hux, huy, huz, hEaEq, hEbEq, hEcEq⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxT hyT hzT
    have hTa' : ({a, x, y} : Finset V) ∈ H := by rw [← hEaEq, hEaIns]; exact hTaH
    have hTb' : ({b, y, z} : Finset V) ∈ H := by rw [← hEbEq, hEbIns]; exact hTbH
    have hTc' : ({c, x, z} : Finset V) ∈ H := by rw [← hEcEq, hEcIns]; exact hTcH
    exact kernel_le_seven_case1 hunif hint hno2
      hab hac (Ne.symm hxT.1) (Ne.symm hyT.1) (Ne.symm hzT.1)
      hbc (Ne.symm hxT.2.1) (Ne.symm hyT.2.1) (Ne.symm hzT.2.1)
      (Ne.symm hxT.2.2) (Ne.symm hyT.2.2) (Ne.symm hzT.2.2)
      hxy hxz hyz hTH hTa' hTb' hTc'
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huT hxT hyT hzT
    have hTa' : ({a, u, x} : Finset V) ∈ H := by rw [← hEaEq, hEaIns]; exact hTaH
    have hTb' : ({b, u, y} : Finset V) ∈ H := by rw [← hEbEq, hEbIns]; exact hTbH
    have hTc' : ({c, u, z} : Finset V) ∈ H := by rw [← hEcEq, hEcIns]; exact hTcH
    by_cases hxy : x = y
    · subst hxy
      by_cases hxz : x = z
      · subst hxz
        exact kernel_le_seven_case2c hunif hint hno2
          hab hac (Ne.symm huT.1) (Ne.symm hxT.1) hbc (Ne.symm huT.2.1) (Ne.symm hxT.2.1)
          (Ne.symm huT.2.2) (Ne.symm hxT.2.2) hux hTH hTa' hTb' hTc'
      · exact kernel_le_seven_case2b hunif hint hno2
          hab hac (Ne.symm huT.1) (Ne.symm hxT.1) (Ne.symm hzT.1)
          hbc (Ne.symm huT.2.1) (Ne.symm hxT.2.1) (Ne.symm hzT.2.1)
          (Ne.symm huT.2.2) (Ne.symm hxT.2.2) (Ne.symm hzT.2.2) hux huz hxz hTH hTa' hTb' hTc'
    · by_cases hxz : x = z
      · subst hxz
        exact kernel_le_seven_case2b hunif hint hno2
          hac hab (Ne.symm huT.1) (Ne.symm hxT.1) (Ne.symm hyT.1)
          hbc.symm (Ne.symm huT.2.2) (Ne.symm hxT.2.2) (Ne.symm hyT.2.2)
          (Ne.symm huT.2.1) (Ne.symm hxT.2.1) (Ne.symm hyT.2.1) hux huy hxy
          (by rw [triple_swap23]; exact hTH) hTa' hTc' hTb'
      · by_cases hyz : y = z
        · subst hyz
          exact kernel_le_seven_case2b hunif hint hno2
            hbc hab.symm (Ne.symm huT.2.1) (Ne.symm hyT.2.1) (Ne.symm hxT.2.1)
            hac.symm (Ne.symm huT.2.2) (Ne.symm hyT.2.2) (Ne.symm hxT.2.2)
            (Ne.symm huT.1) (Ne.symm hyT.1) (Ne.symm hxT.1) huy hux (Ne.symm hxy)
            (by rw [triple_rot1]; exact hTH) hTb' hTc' hTa'
        · exact kernel_le_seven_case2a hunif hint hno2
            hab hac (Ne.symm huT.1) (Ne.symm hxT.1) (Ne.symm hyT.1) (Ne.symm hzT.1)
            hbc (Ne.symm huT.2.1) (Ne.symm hxT.2.1) (Ne.symm hyT.2.1) (Ne.symm hzT.2.1)
            (Ne.symm huT.2.2) (Ne.symm hxT.2.2) (Ne.symm hyT.2.2) (Ne.symm hzT.2.2)
            hux huy huz hxy hxz hyz hTH hTa' hTb' hTc'

end HypergraphKernel

/-! ## Section 2: Pure-Kernel `Fin 7` Orientation Refutation Certificate -/

section Fin7Certificate

private def arcBit (u v : Nat) : Nat :=
  Nat.shiftLeft 1 (7 * u + v)

private def triMask (a b c : Nat) : Nat :=
  Nat.lor (arcBit a b) (Nat.lor (arcBit b c) (arcBit c a))

private def triRev (a b c : Nat) : Nat :=
  Nat.lor (arcBit b a) (Nat.lor (arcBit c b) (arcBit a c))

private def triVerts (a b c : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 c))

private structure TriEntry where
  a : Nat
  b : Nat
  c : Nat
  mask : Nat
  rev : Nat

private def canonTriData : List TriEntry := [
  ⟨0,1,2,16898,32900⟩, ⟨0,1,3,2098178,4194440⟩, ⟨0,1,4,268437506,536871056⟩,
  ⟨0,1,5,34359742466,68719476896⟩, ⟨0,1,6,4398046519298,8796093022400⟩, ⟨0,2,1,32900,16898⟩,
  ⟨0,2,3,2228228,8405000⟩, ⟨0,2,4,268697604,1073758224⟩, ⟨0,2,5,34360262660,137438969888⟩,
  ⟨0,2,6,4398047559684,17592186060864⟩, ⟨0,3,1,4194440,2098178⟩, ⟨0,3,2,8405000,2228228⟩,
  ⟨0,3,4,301989896,2149580816⟩, ⟨0,3,5,34426847240,274880004128⟩, ⟨0,3,6,4398180728840,35184374186048⟩,
  ⟨0,4,1,536871056,268437506⟩, ⟨0,4,2,1073758224,268697604⟩, ⟨0,4,3,2149580816,301989896⟩,
  ⟨0,4,5,42949672976,550024249376⟩, ⟨0,4,6,4415226380304,70369012613184⟩, ⟨0,5,1,68719476896,34359742466⟩,
  ⟨0,5,2,137438969888,34360262660⟩, ⟨0,5,3,274880004128,34426847240⟩, ⟨0,5,4,550024249376,42949672976⟩,
  ⟨0,5,6,6597069766688,140771848093760⟩, ⟨0,6,1,8796093022400,4398046519298⟩, ⟨0,6,2,17592186060864,4398047559684⟩,
  ⟨0,6,3,35184374186048,4398180728840⟩, ⟨0,6,4,70369012613184,4415226380304⟩, ⟨0,6,5,140771848093760,6597069766688⟩,
  ⟨1,2,3,4325888,8422400⟩, ⟨1,2,4,537133568,1073776640⟩, ⟨1,2,5,68720001536,137438990336⟩,
  ⟨1,2,6,8796094071296,17592186085376⟩, ⟨1,3,2,8422400,4325888⟩, ⟨1,3,4,570426368,2151680000⟩,
  ⟨1,3,5,68786586624,274882105344⟩, ⟨1,3,6,8796227240960,35184376291328⟩, ⟨1,4,2,1073776640,537133568⟩,
  ⟨1,4,3,2151680000,570426368⟩, ⟨1,4,5,77309413376,550292688896⟩, ⟨1,4,6,8813272893440,70369281056768⟩,
  ⟨1,5,2,137438990336,68720001536⟩, ⟨1,5,3,274882105344,68786586624⟩, ⟨1,5,4,550292688896,77309413376⟩,
  ⟨1,5,6,10995116281856,140806207840256⟩, ⟨1,6,2,17592186085376,8796094071296⟩, ⟨1,6,3,35184376291328,8796227240960⟩,
  ⟨1,6,4,70369281056768,8813272893440⟩, ⟨1,6,5,140806207840256,10995116281856⟩, ⟨2,3,4,1107427328,2156134400⟩,
  ⟨2,3,5,137506193408,274886819840⟩, ⟨2,3,6,17592320393216,35184381526016⟩, ⟨2,4,3,2156134400,1107427328⟩,
  ⟨2,4,5,146029150208,550830080000⟩, ⟨2,4,6,17609366175744,70369818968064⟩, ⟨2,5,3,274886819840,137506193408⟩,
  ⟨2,5,4,550830080000,146029150208⟩, ⟨2,5,6,19791209824256,140874928357376⟩, ⟨2,6,3,35184381526016,17592320393216⟩,
  ⟨2,6,4,70369818968064,17609366175744⟩, ⟨2,6,5,140874928357376,19791209824256⟩, ⟨3,4,5,283501395968,551970406400⟩,
  ⟨3,4,6,35201585512448,70371025879040⟩, ⟨3,5,4,551970406400,283501395968⟩, ⟨3,5,6,37383462453248,141012500480000⟩,
  ⟨3,6,4,70371025879040,35201585512448⟩, ⟨3,6,5,141012500480000,37383462453248⟩, ⟨4,5,6,72576357367808,141304424038400⟩,
  ⟨4,6,5,141304424038400,72576357367808⟩
]

private lemma canonTriData_valid :
    canonTriData.all (fun e =>
      decide (e.a < 7) && decide (e.b < 7) && decide (e.c < 7) &&
      Nat.beq e.mask (triMask e.a e.b e.c) &&
      Nat.beq e.rev (triRev e.a e.b e.c)) = true := by
  decide +kernel

private lemma canonTriData_complete :
    ∀ a b c : Fin 7, a < b → a < c → b ≠ c →
      canonTriData.any (fun e =>
        Nat.beq e.a a.val && Nat.beq e.b b.val && Nat.beq e.c c.val) = true := by
  decide +kernel

mutual
  private inductive RefuteTree where
    | d (a₁ b₁ c₁ a₂ b₂ c₂ : Nat) : RefuteTree
    | b (u v : Nat) (children : RefuteList) : RefuteTree

  private inductive RefuteList where
    | nil : RefuteList
    | cons (head : RefuteTree) (tail : RefuteList) : RefuteList
end

private def RefuteList.ofList : List RefuteTree → RefuteList
  | [] => .nil
  | t :: ts => .cons t (RefuteList.ofList ts)

private abbrev rD (a₁ b₁ c₁ a₂ b₂ c₂ : Nat) : RefuteTree :=
  .d a₁ b₁ c₁ a₂ b₂ c₂

private abbrev rB (u v : Nat) (cs : List RefuteTree) : RefuteTree :=
  .b u v (RefuteList.ofList cs)

private def checkDisj (m a₁ b₁ c₁ a₂ b₂ c₂ : Nat) : Bool :=
  let m1 := triMask a₁ b₁ c₁
  let m2 := triMask a₂ b₂ c₂
  decide (a₁ < 7) && decide (b₁ < 7) && decide (c₁ < 7) &&
  decide (a₂ < 7) && decide (b₂ < 7) && decide (c₂ < 7) &&
  Nat.beq (Nat.land m m1) m1 &&
  Nat.beq (Nat.land m m2) m2 &&
  Nat.beq (Nat.land (triVerts a₁ b₁ c₁) (triVerts a₂ b₂ c₂)) 0

private def compatAvoidTris (m u v : Nat) : List TriEntry :=
  canonTriData.filter fun e =>
    !(Nat.beq e.a u) && !(Nat.beq e.b u) && !(Nat.beq e.c u) &&
    !(Nat.beq e.a v) && !(Nat.beq e.b v) && !(Nat.beq e.c v) &&
    Nat.beq (Nat.land m e.rev) 0

mutual
  private def checkTree (m : Nat) : RefuteTree → Bool
    | .d a₁ b₁ c₁ a₂ b₂ c₂ => checkDisj m a₁ b₁ c₁ a₂ b₂ c₂
    | .b u v cs =>
        decide (u < 7) && decide (v < 7) &&
        checkChildren m (compatAvoidTris m u v) cs

  private def checkChildren (m : Nat) (ts : List TriEntry) : RefuteList → Bool
    | .nil => ts.isEmpty
    | .cons hd tl =>
        match ts with
        | [] => false
        | e :: rest =>
            checkTree (Nat.lor m e.mask) hd && checkChildren m rest tl
end

private def addOrient (t : Nat × Nat × Nat) (masks : List Nat) : List Nat :=
  let (a, b, c) := t
  let m1 := triMask a b c
  let r1 := triRev a b c
  let m2 := triMask a c b
  let r2 := triRev a c b
  masks.flatMap fun m =>
    (if Nat.beq (Nat.land m r1) 0 then [Nat.lor m m1] else []) ++
    (if Nat.beq (Nat.land m r2) 0 then [Nat.lor m m2] else [])

private def orientCases (t₁ t₂ t₃ : Nat × Nat × Nat) : List Nat :=
  addOrient t₃ (addOrient t₂ (addOrient t₁ [triMask 0 1 2]))

private def checkList : List Nat → List RefuteTree → Bool
  | [], [] => true
  | m :: ms, t :: ts => checkTree m t && checkList ms ts
  | _, _ => false

private def checkConfig (t₁ t₂ t₃ : Nat × Nat × Nat) (certs : List RefuteTree) : Bool :=
  checkList (orientCases t₁ t₂ t₃) certs

private def certConfigA : List RefuteTree := [
  rB 0 3 [rB 2 3 [rD 0 3 6 1 2 4, rD 0 5 4 2 3 6, rD 0 3 6 1 2 4, rD 0 6 2 1 3 4,
  rD 0 3 5 1 2 4, rB 1 3 [rD 0 5 2 1 3 4, rD 0 5 4 2 3 6, rD 0 3 6 1 2 4, rD 0 6 2 1 3 4,
  rD 0 6 2 1 3 4, rD 0 3 4 1 6 5, rD 1 6 4 2 3 5, rD 0 3 4 1 2 5, rD 0 1 2 4 5 6],
  rD 0 3 4 1 6 5, rD 0 1 2 4 5 6, rD 0 1 2 4 6 5], rD 0 3 4 1 2 5, rD 0 1 4 2 3 6,
  rD 0 1 4 2 3 6, rB 1 3 [rD 0 5 2 1 3 4, rD 0 5 4 2 3 6, rD 0 5 6 1 3 4, rD 0 6 2 1 3 4,
  rD 0 6 2 1 3 4, rD 0 3 4 1 6 5, rD 1 6 4 2 3 5, rD 0 3 4 1 2 5, rD 0 3 4 1 2 5,
  rD 0 1 2 4 5 6], rD 0 3 4 1 6 5, rB 2 3 [rD 0 1 4 2 3 5, rD 0 1 6 2 3 5, rD 0 3 6 2 4 5,
  rD 0 6 2 1 3 5, rD 0 6 2 1 3 5, rD 0 1 4 2 3 5, rD 0 1 4 2 3 5, rD 1 6 4 2 3 5,
  rD 0 3 4 1 6 5, rD 0 1 2 4 5 6], rD 1 3 5 2 4 6, rD 0 3 4 1 2 5, rD 0 3 4 1 2 5,
  rD 0 1 2 4 5 6, rD 0 1 2 4 6 5],
  rB 2 3 [rD 0 1 4 2 6 3, rB 1 3 [rB 0 3 [rD 0 5 2 1 3 4, rD 0 1 4 2 6 3, rD 0 3 2 1 6 4,
  rD 0 3 2 1 6 5, rD 0 1 6 2 4 5, rD 1 3 5 2 6 4, rD 0 3 2 1 6 5, rD 0 1 2 3 5 6,
  rD 0 1 2 3 4 6], rD 0 5 4 2 6 3, rD 0 1 2 3 5 6, rD 0 1 6 2 4 5, rD 0 1 6 2 5 4,
  rD 1 3 5 2 6 4, rD 0 3 2 1 6 5, rD 0 1 2 3 5 6, rD 0 1 2 3 4 6], rD 0 5 4 2 6 3,
  rD 0 1 2 3 5 6, rD 0 6 4 1 3 5, rB 0 3 [rD 0 3 5 1 2 4, rD 0 3 4 1 2 5, rD 0 3 4 1 2 6,
  rD 0 1 4 2 6 3, rD 0 1 2 3 4 6, rD 0 3 2 1 6 4, rD 0 3 2 1 6 5, rD 0 3 4 2 6 5,
  rD 0 3 4 1 2 5, rD 0 3 5 2 6 4, rD 0 3 4 2 6 5, rD 0 1 2 3 4 6], rD 0 1 4 2 6 3,
  rD 0 1 2 3 4 6, rD 0 3 2 1 6 4, rD 0 3 2 1 6 5, rD 0 1 2 3 5 6, rD 0 1 2 3 4 6],
  rB 1 3 [rB 0 3 [rB 2 3 [rD 0 3 6 1 2 4, rD 0 5 4 1 2 3, rD 0 3 6 1 2 4, rD 0 6 2 1 5 3,
  rD 0 5 4 1 2 3, rD 0 3 4 1 5 6, rD 0 5 2 1 6 4, rD 0 1 2 3 4 5, rD 0 1 2 3 6 5],
  rD 0 1 4 2 3 6, rD 0 5 4 1 2 3, rD 0 3 4 1 5 6, rD 0 5 2 1 6 4, rD 0 1 2 3 4 5,
  rD 1 5 3 2 4 6, rD 0 1 2 3 4 5, rD 0 1 2 3 6 5], rD 0 5 4 1 2 3, rD 0 5 6 1 2 3,
  rD 0 6 2 1 5 3, rD 0 6 2 1 5 3, rD 0 1 2 3 6 5, rD 0 1 2 3 4 5, rD 1 5 3 2 4 6,
  rB 2 3 [rD 0 1 4 2 3 6, rD 0 1 5 2 3 4, rD 0 1 6 2 3 4, rD 0 5 4 1 2 3, rD 0 3 4 2 5 6,
  rD 0 6 2 1 5 3, rD 0 1 2 3 6 5, rD 0 1 4 2 3 6, rD 1 5 4 2 3 6, rD 0 3 4 1 5 6,
  rD 1 5 4 2 3 6, rD 0 1 2 3 6 5], rD 0 3 4 2 5 6, rD 0 1 2 3 4 5, rD 0 1 2 3 6 5],
  rB 0 3 [rB 1 3 [rB 2 3 [rD 0 5 2 1 6 3, rD 0 3 2 1 5 4, rD 0 5 6 1 2 4, rD 0 6 4 1 5 3,
  rD 0 3 2 1 5 4, rD 0 3 2 1 5 6, rD 0 3 2 1 6 4, rD 0 1 2 3 4 5, rD 0 1 2 3 4 6],
  rD 0 3 2 1 5 4, rD 0 5 6 1 2 4, rD 0 6 4 1 5 3, rD 0 1 5 2 6 3, rD 0 1 2 3 4 5,
  rD 0 3 4 2 6 5, rD 0 1 2 3 4 5, rD 0 1 2 3 4 6], rD 0 3 4 1 2 6, rD 0 1 2 3 4 6,
  rD 0 3 2 1 5 4, rD 0 3 2 1 5 6, rD 0 3 2 1 6 4, rD 0 1 2 3 4 5, rB 2 3 [rD 0 1 4 2 5 3,
  rD 0 1 5 2 6 3, rD 0 1 6 2 5 3, rD 0 5 4 2 6 3, rD 0 5 4 2 6 3, rD 0 6 4 1 5 3,
  rD 0 1 5 2 6 3, rD 0 1 2 3 4 6, rD 0 3 2 1 5 4, rD 0 3 2 1 5 6, rD 0 3 2 1 5 4,
  rD 0 1 2 3 4 6], rD 1 5 3 2 6 4, rD 0 3 4 2 6 5, rD 0 1 2 3 4 5, rD 0 1 2 3 4 6],
  rB 0 3 [rB 2 3 [rB 1 3 [rD 0 4 5 2 3 6, rD 0 1 3 2 4 6, rD 0 1 6 2 3 5, rD 0 5 6 1 2 4,
  rD 0 1 3 2 4 5, rD 0 1 3 2 4 6, rD 0 1 3 2 5 6, rD 0 1 2 3 6 4, rD 0 1 2 3 5 4],
  rD 0 4 5 2 3 6, rD 0 1 3 2 4 6, rD 0 5 6 1 2 4, rD 0 6 2 1 3 5, rD 0 1 2 3 6 4,
  rD 0 4 3 1 6 5, rD 0 1 2 3 6 4, rD 0 1 2 3 5 4], rD 0 4 3 1 2 5, rD 1 4 5 2 3 6,
  rB 1 3 [rD 0 4 2 1 3 5, rD 0 4 5 1 3 6, rD 0 4 6 1 3 5, rD 0 5 2 1 3 6, rD 0 4 6 1 3 5,
  rD 0 6 2 1 3 5, rD 0 6 2 1 3 5, rD 0 1 3 2 4 5, rD 0 1 3 2 4 6, rD 0 1 2 3 5 4,
  rD 0 1 3 2 5 6, rD 0 1 2 3 5 4], rD 0 1 2 3 6 4, rD 0 4 3 1 6 5, rD 0 1 3 2 4 5,
  rD 0 1 3 2 4 6, rD 0 1 2 3 5 4, rD 0 1 3 2 5 6, rD 0 1 2 3 6 4, rD 0 1 2 3 5 4],
  rB 1 3 [rD 0 4 2 1 3 5, rD 0 4 5 2 6 3, rD 0 4 6 1 3 5, rB 2 3 [rB 0 3 [rD 0 1 6 2 4 3,
  rD 1 4 5 2 6 3, rD 0 5 2 1 6 4, rD 0 1 3 2 6 5, rD 0 1 3 2 4 5, rD 0 1 3 2 6 4,
  rD 0 1 3 2 6 5, rD 0 1 2 3 5 6, rD 0 1 2 3 5 4], rD 0 4 6 1 3 5, rD 0 1 2 3 5 6,
  rD 1 4 5 2 6 3, rD 0 4 3 1 2 6, rD 0 5 2 1 6 4, rD 0 1 3 2 6 5, rD 0 1 2 3 5 6,
  rD 0 1 2 3 5 4], rD 0 1 2 3 5 6, rB 0 3 [rD 0 6 3 1 2 4, rD 0 4 3 1 2 5, rD 0 4 3 1 2 6,
  rD 0 4 5 2 6 3, rD 0 4 3 1 2 6, rD 0 4 3 1 6 5, rD 0 4 3 1 6 5, rD 0 1 3 2 4 5,
  rD 0 1 2 3 5 4, rD 0 1 3 2 6 4, rD 0 1 3 2 6 5, rD 0 1 2 3 5 4], rD 0 1 3 2 4 5,
  rD 0 1 2 3 5 4, rD 0 1 3 2 6 4, rD 0 1 3 2 6 5, rD 0 1 2 3 5 6, rD 0 1 2 3 5 4],
  rB 2 3 [rD 0 1 5 2 3 6, rB 0 3 [rB 1 3 [rD 0 1 5 2 3 6, rD 0 4 6 1 2 3, rD 0 5 3 1 2 4,
  rD 0 5 3 1 2 4, rD 0 1 6 2 4 5, rD 0 4 6 1 2 3, rD 0 4 3 2 5 6, rD 0 1 2 3 6 4,
  rD 0 1 2 3 6 5], rD 1 5 4 2 3 6, rD 0 1 2 3 6 4, rD 0 1 6 2 4 5, rD 0 4 6 1 2 3,
  rD 0 1 6 2 5 4, rD 0 4 3 2 5 6, rD 0 1 2 3 6 4, rD 0 1 2 3 6 5], rD 0 1 5 2 3 6,
  rD 0 4 6 1 2 3, rD 0 5 6 1 2 3, rD 0 1 2 3 6 5, rB 1 3 [rD 0 4 2 1 5 3, rD 0 1 5 2 3 6,
  rD 0 4 6 1 2 3, rD 0 5 2 1 4 3, rD 0 4 3 1 5 6, rD 0 6 2 1 4 3, rD 0 1 2 3 6 5,
  rD 1 5 3 2 4 6, rD 1 5 3 2 4 6, rD 0 4 2 1 5 3, rD 0 4 3 1 5 6, rD 0 1 2 3 6 5],
  rD 1 5 4 2 3 6, rD 0 4 3 1 5 6, rD 0 1 2 3 6 4, rD 0 1 2 3 6 4, rD 0 1 2 3 6 5],
  rB 0 3 [rB 1 3 [rD 0 1 5 2 4 3, rD 0 4 6 1 5 3, rD 0 5 3 1 2 4, rD 0 5 3 1 2 4,
  rD 0 1 5 2 4 3, rB 2 3 [rD 0 1 5 2 4 3, rD 0 1 6 2 4 3, rD 0 1 5 2 4 3, rD 0 4 6 1 5 3,
  rD 0 5 3 1 2 4, rD 0 1 5 2 4 3, rD 0 4 3 1 2 6, rD 1 6 3 2 4 5, rD 0 1 2 4 5 6],
  rD 0 4 3 2 6 5, rD 0 1 2 4 5 6, rD 0 1 2 4 6 5], rD 0 4 3 1 2 6, rD 0 4 3 1 2 6,
  rD 1 5 4 2 6 3, rD 0 4 3 1 2 6, rB 1 3 [rD 0 4 2 1 5 3, rD 0 1 5 2 6 3, rD 0 5 2 1 6 3,
  rD 0 5 3 1 6 4, rD 0 1 5 2 6 3, rD 1 6 3 2 4 5, rD 0 4 2 1 5 3, rD 0 4 2 1 5 3,
  rD 0 4 3 2 6 5, rD 0 1 2 4 5 6], rB 2 3 [rD 0 1 5 2 4 3, rD 0 1 6 2 4 3, rD 0 1 5 2 4 3,
  rD 0 4 6 1 5 3, rD 0 5 6 2 4 3, rD 0 1 5 2 4 3, rD 0 4 3 1 2 6, rD 0 4 3 1 2 6,
  rD 1 6 3 2 4 5, rD 0 1 2 4 5 6], rD 0 4 2 1 5 3, rD 0 4 2 1 5 3, rD 0 4 3 2 6 5,
  rD 0 1 2 4 5 6, rD 0 1 2 4 6 5]
]

private def certConfigB1 : List RefuteTree := [
  rB 0 3 [rD 0 3 4 1 2 5, rD 0 3 4 1 2 6, rB 2 4 [rD 0 1 5 2 3 4, rD 0 1 6 2 3 4,
  rD 0 1 5 2 3 4, rD 0 3 6 1 5 4, rD 0 5 6 1 3 4, rD 0 1 5 2 3 4, rB 1 3 [rD 0 5 2 1 3 4,
  rD 0 5 4 1 3 6, rD 0 3 4 1 5 6, rD 0 6 2 1 3 4, rB 1 4 [rD 0 1 5 2 3 4, rD 0 5 2 1 3 4,
  rD 0 6 2 1 3 4, rD 0 1 5 2 3 4, rD 0 6 4 2 3 5, rD 0 6 2 1 3 4, rD 0 3 4 1 5 6,
  rD 0 3 4 1 2 6, rD 0 1 2 3 6 5], rD 0 1 5 2 3 4, rD 1 3 6 2 5 4, rD 0 3 4 1 5 6,
  rD 0 3 4 1 2 6, rD 0 3 4 1 2 6, rD 0 1 2 4 6 5], rD 0 3 4 1 5 6, rD 0 1 2 3 5 6,
  rD 0 1 2 3 6 5], rD 0 3 4 1 5 6, rB 2 4 [rD 0 1 5 2 3 4, rD 0 1 6 2 3 4, rD 0 3 5 1 6 4,
  rD 0 1 6 2 3 4, rD 0 1 6 2 3 4, rD 0 6 5 1 3 4, rB 1 3 [rD 0 5 2 1 3 4,
  rB 1 4 [rD 0 1 6 2 3 4, rD 0 5 2 1 3 4, rD 0 1 6 2 3 4, rD 0 6 2 1 3 4, rD 0 5 2 1 3 4,
  rD 0 5 4 2 3 6, rD 0 3 4 1 2 5, rD 0 3 4 1 6 5, rD 0 1 2 3 5 6], rD 0 1 6 2 3 4,
  rD 0 6 2 1 3 4, rD 0 6 4 1 3 5, rD 0 3 4 1 6 5, rD 0 3 4 1 2 5, rD 0 3 4 1 2 5,
  rD 1 3 5 2 6 4, rD 0 3 4 1 6 5, rD 0 1 2 4 5 6], rD 0 3 4 1 6 5, rD 0 1 2 3 5 6,
  rD 0 1 2 3 6 5], rD 0 3 4 1 6 5, rB 0 4 [rD 0 3 4 1 2 5, rD 0 3 4 1 2 6, rD 0 3 4 1 2 5,
  rD 1 3 6 2 5 4, rD 0 3 4 1 5 6, rD 0 3 4 1 2 5, rB 2 3 [rD 0 1 5 2 3 4, rD 0 1 6 2 3 4,
  rD 0 5 4 2 3 6, rD 0 3 4 2 5 6, rD 0 6 2 1 3 4, rD 0 6 2 1 3 4, rD 1 5 4 2 3 6,
  rD 0 3 4 1 5 6, rB 2 4 [rD 0 1 5 2 3 4, rD 0 1 6 2 3 4, rD 0 3 5 1 6 4, rD 0 1 6 2 3 4,
  rD 0 1 6 2 3 4, rD 0 6 2 1 3 4, rD 0 3 4 1 2 5, rD 0 3 4 1 2 5, rD 0 1 2 3 6 5],
  rD 0 3 4 1 2 5, rD 0 1 2 4 6 5], rD 0 3 4 2 5 6, rD 0 1 2 3 5 6, rD 0 1 2 3 6 5],
  rD 0 3 4 2 5 6, rB 0 4 [rD 0 3 4 1 2 5, rD 0 3 4 1 2 6, rD 1 3 5 2 6 4, rD 0 3 4 1 2 6,
  rD 0 3 4 1 2 6, rD 0 3 4 1 6 5, rB 2 3 [rD 0 1 5 2 3 4, rD 0 1 6 2 3 4, rD 0 5 2 1 3 4,
  rD 0 5 2 1 3 4, rD 0 6 4 2 3 5, rD 0 3 4 2 6 5, rB 2 4 [rD 0 1 5 2 3 4, rD 0 1 6 2 3 4,
  rD 0 1 5 2 3 4, rD 0 3 6 1 5 4, rD 0 5 2 1 3 4, rD 0 1 5 2 3 4, rD 0 3 4 1 2 6,
  rD 0 3 4 1 2 6, rD 0 1 2 3 5 6], rD 0 3 4 1 2 6, rD 1 6 4 2 3 5, rD 0 3 4 1 6 5,
  rD 0 1 2 4 5 6], rD 0 3 4 2 6 5, rD 0 1 2 3 5 6, rD 0 1 2 3 6 5], rD 0 3 4 2 6 5,
  rD 0 1 2 4 5 6, rD 0 1 2 4 6 5],
  rB 0 3 [rD 0 4 3 1 2 5, rD 0 4 3 1 2 6, rB 0 4 [rD 0 4 3 1 2 5, rD 0 4 3 1 2 6,
  rB 1 3 [rD 0 4 5 1 6 3, rD 0 1 6 2 4 3, rD 0 5 2 1 4 3, rD 0 1 6 2 4 3, rD 0 6 2 1 4 3,
  rD 0 4 3 1 6 5, rD 1 6 3 2 4 5, rB 1 4 [rD 0 5 2 1 4 3, rD 0 5 3 2 4 6, rD 0 1 6 2 4 3,
  rD 0 6 2 1 4 3, rD 0 6 2 1 4 3, rD 0 4 3 1 6 5, rD 0 4 3 1 2 5, rD 0 4 3 1 2 5,
  rD 0 1 2 3 5 6], rD 0 4 3 1 2 5, rD 0 4 3 1 6 5, rD 0 1 2 4 5 6], rD 0 4 3 1 6 5,
  rD 0 4 3 1 2 5, rD 0 4 3 1 2 5, rD 1 4 5 2 6 3, rD 0 4 3 2 6 5, rD 0 1 2 3 5 6,
  rD 0 1 2 3 6 5], rB 0 4 [rD 0 4 3 1 2 5, rD 0 4 3 1 2 6, rB 1 3 [rD 0 1 5 2 4 3,
  rD 0 4 6 1 5 3, rD 0 5 2 1 4 3, rD 0 4 3 1 5 6, rD 0 6 2 1 4 3, rD 0 1 5 2 4 3,
  rB 1 4 [rD 0 5 2 1 4 3, rD 0 5 2 1 4 3, rD 0 4 3 1 5 6, rD 0 6 2 1 4 3, rD 0 6 3 2 4 5,
  rD 0 1 5 2 4 3, rD 0 4 3 1 2 6, rD 0 4 3 1 2 6, rD 0 1 2 3 6 5], rD 1 5 3 2 4 6,
  rD 0 4 3 1 5 6, rD 0 4 3 1 2 6, rD 0 1 2 4 6 5], rD 0 4 3 1 5 6, rD 1 4 6 2 5 3,
  rD 0 4 3 2 5 6, rD 0 4 3 1 2 6, rD 0 4 3 1 2 6, rD 0 1 2 3 5 6, rD 0 1 2 3 6 5],
  rD 0 4 3 1 5 6, rD 0 4 3 1 6 5, rB 1 4 [rD 0 5 2 1 4 3, rD 0 5 2 1 4 3, rD 0 5 2 1 4 3,
  rD 0 6 2 1 4 3, rD 0 6 3 2 4 5, rD 0 6 5 1 4 3, rB 2 3 [rD 0 1 5 2 4 3, rD 0 1 6 2 4 3,
  rD 0 4 5 2 6 3, rB 2 4 [rD 0 1 5 2 4 3, rD 0 1 6 2 4 3, rD 0 5 2 1 4 3, rD 0 5 2 1 4 3,
  rD 0 4 6 1 5 3, rD 0 4 3 1 2 6, rD 0 1 6 2 4 3, rD 0 1 6 2 4 3, rD 0 1 2 3 5 6],
  rD 0 5 2 1 4 3, rD 0 4 3 2 6 5, rD 1 4 5 2 6 3, rD 0 4 3 1 2 6, rD 0 4 3 1 2 6,
  rD 0 4 3 1 6 5, rD 0 1 2 4 5 6], rD 0 4 3 2 6 5, rD 0 1 2 3 5 6, rD 0 1 2 3 6 5],
  rB 1 4 [rD 0 5 2 1 4 3, rD 0 5 3 2 4 6, rD 0 5 6 1 4 3, rD 0 6 2 1 4 3, rD 0 6 2 1 4 3,
  rD 0 6 2 1 4 3, rB 2 3 [rD 0 1 5 2 4 3, rD 0 1 6 2 4 3, rB 2 4 [rD 0 1 5 2 4 3,
  rD 0 1 6 2 4 3, rD 0 6 2 1 4 3, rD 0 6 2 1 4 3, rD 0 1 5 2 4 3, rD 0 1 5 2 4 3,
  rD 0 4 5 1 6 3, rD 0 4 3 1 2 5, rD 0 1 2 3 6 5], rD 0 4 6 2 5 3, rD 0 4 3 2 5 6,
  rD 0 6 2 1 4 3, rD 0 4 3 1 2 5, rD 1 4 6 2 5 3, rD 0 4 3 1 5 6, rD 0 4 3 1 2 5,
  rD 0 1 2 4 6 5], rD 0 4 3 2 5 6, rD 0 1 2 3 5 6, rD 0 1 2 3 6 5], rD 0 4 3 2 5 6,
  rD 0 4 3 2 6 5, rD 0 1 2 4 5 6, rD 0 1 2 4 6 5]
]

private def certConfigB2 : List RefuteTree := [
  rB 2 3 [rB 1 3 [rD 0 6 2 1 3 4, rD 0 6 4 2 3 5, rD 0 6 5 1 3 4, rD 0 3 5 1 2 4,
  rD 0 1 5 2 4 6, rD 0 1 5 2 3 4, rD 0 3 4 2 6 5, rD 0 1 2 4 5 6, rD 0 1 2 4 6 5],
  rD 0 1 6 2 3 5, rD 0 5 2 1 3 4, rD 0 5 2 1 3 4, rD 0 6 4 2 3 5, rD 0 6 5 1 3 4,
  rB 1 3 [rD 0 5 2 1 3 4, rD 0 5 2 1 3 4, rD 0 5 2 1 3 4, rD 0 6 2 1 3 4, rD 0 6 4 2 3 5,
  rD 0 6 5 1 3 4, rB 2 4 [rD 0 1 5 2 4 6, rD 0 1 6 2 3 5, rD 0 1 5 2 4 6, rD 0 3 6 1 2 4,
  rD 0 5 2 1 3 4, rD 0 1 2 4 6 5, rD 1 5 4 2 3 6, rD 0 3 4 1 5 6, rD 0 1 2 3 4 6],
  rB 2 4 [rD 0 1 5 2 3 4, rD 0 1 6 2 3 4, rD 0 1 5 2 3 4, rD 0 3 6 1 5 4, rD 0 5 2 1 3 4,
  rD 0 1 5 2 3 4, rD 0 3 4 1 2 6, rD 0 3 4 1 2 6, rD 0 1 2 3 5 6], rD 0 3 4 2 6 5,
  rD 0 1 2 4 6 5], rD 0 3 4 1 5 6, rD 1 6 4 2 3 5, rD 0 3 4 1 6 5, rD 0 1 2 4 5 6,
  rD 0 1 2 4 6 5],
  rB 2 3 [rB 1 3 [rD 0 6 2 1 3 4, rD 0 6 4 2 5 3, rD 0 6 5 1 3 4, rD 0 1 5 2 4 6,
  rD 0 3 2 1 5 4, rD 0 3 4 2 5 6, rD 0 1 5 2 6 4, rD 0 1 2 3 4 5, rD 0 1 2 4 6 5],
  rD 0 1 6 2 5 3, rB 2 4 [rD 0 1 6 2 5 3, rB 0 3 [rD 0 3 6 1 2 4, rD 0 3 4 1 2 5,
  rD 0 3 4 1 2 6, rD 0 3 2 1 5 4, rD 0 3 2 1 5 4, rD 0 1 6 2 5 3, rD 0 1 2 3 6 5,
  rD 0 3 6 1 2 4, rD 0 3 6 2 5 4, rD 0 3 4 2 5 6, rD 0 3 6 2 5 4, rD 0 1 2 3 6 5],
  rD 0 5 6 1 3 4, rD 0 5 4 1 3 6, rD 0 3 2 1 5 4, rD 0 3 2 1 6 5, rD 0 1 2 3 6 5],
  rD 0 5 6 1 3 4, rD 0 6 4 2 5 3, rD 0 6 5 1 3 4, rD 0 3 2 1 5 4, rD 0 3 2 1 5 6,
  rD 0 3 2 1 6 4, rD 0 3 2 1 6 5, rD 0 1 2 3 4 5, rD 0 1 2 4 6 5],
  rB 2 3 [rB 0 3 [rD 0 4 3 1 2 6, rD 1 4 6 2 3 5, rD 0 4 3 1 5 6, rD 0 4 5 1 2 3,
  rD 0 1 5 2 4 6, rD 0 1 5 2 6 4, rD 0 4 3 2 6 5, rD 0 1 2 4 5 6, rD 0 1 2 3 5 4],
  rD 0 1 6 2 3 5, rD 0 4 5 1 2 3, rD 0 4 6 1 2 3, rD 0 5 2 1 4 3, rD 0 6 5 1 2 3,
  rB 2 4 [rD 0 1 6 2 3 5, rD 0 5 2 1 4 3, rD 0 6 3 1 4 5, rD 0 4 5 1 2 3,
  rB 1 3 [rD 0 4 2 1 6 3, rD 0 4 5 1 2 3, rD 0 1 6 2 3 5, rD 0 5 2 1 4 3, rD 0 1 2 3 5 6,
  rD 0 6 2 1 4 3, rD 0 4 3 1 6 5, rD 1 6 3 2 4 5, rD 1 6 3 2 4 5, rD 0 4 2 1 6 3,
  rD 0 4 3 1 6 5, rD 0 1 2 3 5 6], rD 0 4 3 1 6 5, rD 0 1 2 3 5 6], rD 1 4 6 2 3 5,
  rD 0 4 3 1 5 6, rD 0 4 3 1 6 5, rD 0 1 2 4 5 6, rD 0 1 2 3 5 4],
  rB 2 3 [rB 0 3 [rD 0 4 3 1 2 6, rD 1 4 6 2 5 3, rD 0 4 3 1 5 6, rD 0 1 5 2 4 3,
  rD 0 4 2 1 5 3, rD 0 4 3 2 5 6, rD 0 1 5 2 6 4, rD 0 1 2 4 5 6, rD 0 1 2 4 6 5],
  rD 0 1 6 2 5 3, rB 0 3 [rD 0 4 3 1 2 5, rD 0 4 3 1 2 6, rD 0 4 3 1 2 5, rD 1 4 6 2 5 3,
  rD 0 4 3 1 5 6, rD 0 4 3 1 2 5, rB 2 4 [rD 0 1 5 2 4 3, rD 0 1 6 2 4 3, rD 0 6 2 1 4 3,
  rD 0 6 2 1 4 3, rD 0 1 5 2 4 3, rD 0 1 5 2 4 3, rD 0 4 5 1 6 3, rD 0 4 3 1 2 5,
  rD 0 1 2 3 6 5], rD 0 4 3 2 5 6, rB 2 4 [rD 0 1 5 2 6 4, rD 0 1 6 2 5 3, rD 0 4 5 2 6 3,
  rD 0 6 5 1 4 3, rD 0 1 5 2 6 4, rD 0 1 2 4 5 6, rD 0 4 2 1 6 3, rD 0 4 2 1 6 5,
  rD 0 1 2 3 6 4], rD 0 1 2 4 5 6], rD 0 4 6 2 5 3, rD 0 5 6 1 4 3, rD 0 6 5 1 4 3,
  rD 0 4 3 1 2 5, rD 1 4 6 2 5 3, rD 0 4 3 1 5 6, rD 0 4 3 1 2 5, rD 0 1 2 4 5 6,
  rD 0 1 2 4 6 5]
]

private def certConfigC : List RefuteTree := [
  rD 0 1 4 2 3 5,
  rD 0 1 2 3 4 5,
  rB 1 3 [rB 2 4 [rD 0 1 6 2 3 5, rD 0 3 6 1 5 4, rB 0 5 [rD 0 5 4 1 2 3, rD 0 5 6 1 2 4,
  rD 0 3 4 1 2 6, rD 0 5 2 1 3 4, rD 0 3 4 1 5 6, rD 0 1 2 3 5 6, rD 0 1 6 2 3 5,
  rD 0 5 6 2 3 4, rD 0 3 6 1 5 4, rD 0 5 6 1 2 4, rD 0 5 6 2 3 4, rD 0 1 2 3 4 6],
  rD 0 5 2 1 3 4, rD 0 3 4 1 5 6, rD 0 5 2 1 6 3, rD 0 1 2 3 5 6], rB 2 4 [rD 0 1 6 2 3 5,
  rD 0 3 6 1 5 4, rB 0 5 [rD 0 5 4 1 2 3, rD 0 5 6 1 2 4, rD 0 3 4 1 2 6, rD 0 5 2 1 3 4,
  rD 0 3 4 1 5 6, rD 0 1 2 3 5 6, rD 0 1 6 2 3 5, rD 0 5 6 2 3 4, rD 0 3 6 1 5 4,
  rD 0 5 6 1 2 4, rD 0 5 6 2 3 4, rD 0 1 2 3 4 6], rD 0 5 2 1 3 4, rD 0 3 4 1 5 6,
  rD 0 5 2 1 6 3, rD 0 1 2 3 5 6], rB 0 5 [rD 0 5 4 1 2 3, rD 0 5 6 1 2 4, rD 0 3 4 1 2 6,
  rD 0 5 2 1 3 4, rD 0 3 4 1 5 6, rD 0 1 2 3 5 6, rD 0 1 6 2 3 5, rD 0 5 6 2 3 4,
  rD 0 3 6 1 5 4, rD 0 5 6 1 2 4, rD 0 5 6 2 3 4, rD 0 1 2 3 4 6], rD 0 6 2 1 5 4,
  rD 0 6 4 2 3 5, rB 0 5 [rD 0 6 5 1 2 3, rD 0 3 5 1 2 4, rD 0 3 4 1 2 6, rD 0 6 5 1 3 4,
  rD 0 6 5 1 3 4, rD 0 6 5 1 2 3, rD 0 3 5 1 6 4, rD 0 1 5 2 3 4, rD 0 1 5 2 3 6,
  rD 0 1 2 4 6 5, rD 0 1 5 2 3 4, rD 0 1 2 3 4 6], rB 2 4 [rD 0 1 5 2 4 6, rD 0 1 6 2 3 5,
  rD 0 1 5 2 4 6, rD 0 3 6 1 2 4, rD 0 5 6 1 2 4, rD 0 1 2 4 6 5, rD 1 5 4 2 3 6,
  rD 0 3 4 1 5 6, rD 0 1 2 3 4 6, rD 0 1 2 3 4 6], rB 2 4 [rD 0 1 5 2 3 4, rD 0 1 6 2 3 4,
  rD 0 1 5 2 3 4, rD 0 3 6 1 5 4, rD 0 5 6 2 3 4, rD 0 1 5 2 3 4, rD 0 3 4 1 2 6,
  rD 0 3 4 1 2 6, rD 1 6 4 2 3 5, rD 0 1 2 3 5 6], rD 0 3 4 2 6 5, rD 0 1 2 4 6 5],
  rD 0 3 2 1 5 4,
  rB 0 5 [rB 2 4 [rD 0 1 6 2 3 5, rD 0 5 2 1 4 3, rD 0 6 3 1 4 5, rD 0 4 5 1 2 3,
  rB 1 3 [rD 0 4 2 1 6 3, rD 0 4 5 1 2 3, rD 0 1 6 2 3 5, rD 0 5 2 1 4 3, rD 0 1 2 3 5 6,
  rD 0 6 2 1 4 3, rD 0 4 3 1 6 5, rD 1 6 3 2 4 5, rD 1 6 3 2 4 5, rD 0 4 2 1 6 3,
  rD 0 4 3 1 6 5, rD 0 1 2 3 5 6], rD 0 4 3 1 6 5, rD 0 1 2 3 5 6], rD 0 4 3 1 2 6,
  rB 1 3 [rD 0 4 2 1 3 5, rD 0 4 5 1 3 6, rD 0 4 6 1 3 5, rD 0 5 2 1 3 6, rD 0 5 2 1 3 6,
  rD 0 6 2 1 3 5, rD 0 4 5 1 3 6, rD 0 1 3 2 4 5, rD 0 1 3 2 4 5, rD 0 1 2 3 6 4,
  rD 0 1 3 2 6 5, rD 0 1 2 3 6 4], rB 2 4 [rD 0 1 6 2 3 5, rD 0 5 2 1 4 3, rD 0 6 3 1 4 5,
  rD 0 4 5 1 2 3, rB 1 3 [rD 0 4 2 1 6 3, rD 0 4 5 1 2 3, rD 0 1 6 2 3 5, rD 0 5 2 1 4 3,
  rD 0 1 2 3 5 6, rD 0 6 2 1 4 3, rD 0 4 3 1 6 5, rD 1 6 3 2 4 5, rD 1 6 3 2 4 5,
  rD 0 4 2 1 6 3, rD 0 4 3 1 6 5, rD 0 1 2 3 5 6], rD 0 4 3 1 6 5, rD 0 1 2 3 5 6],
  rD 1 4 6 2 3 5, rB 1 3 [rD 0 4 2 1 6 3, rD 0 4 5 1 2 3, rD 0 1 6 2 3 5, rD 0 5 2 1 4 3,
  rD 0 1 2 3 5 6, rD 0 6 2 1 4 3, rD 0 4 3 1 6 5, rD 1 6 3 2 4 5, rD 1 6 3 2 4 5,
  rD 0 4 2 1 6 3, rD 0 4 3 1 6 5, rD 0 1 2 3 5 6], rD 1 4 5 2 3 6, rB 2 4 [rD 0 1 3 2 4 5,
  rD 0 1 6 2 3 5, rD 0 4 6 2 3 5, rD 0 6 2 1 4 5, rD 0 6 2 1 4 5, rD 0 1 3 2 4 5,
  rD 0 1 3 2 4 5, rD 1 6 3 2 4 5, rD 0 4 3 1 6 5, rD 0 1 2 3 5 6], rB 2 4 [rD 0 1 3 2 6 4,
  rD 0 1 6 2 3 5, rD 0 1 2 4 5 6, rD 0 6 3 1 4 5, rD 0 4 3 2 6 5, rD 0 1 3 2 6 4,
  rD 0 1 2 3 6 4, rD 0 4 2 1 6 3, rD 0 4 2 1 6 5, rD 0 1 2 3 5 6], rD 0 1 2 3 6 4],
  rD 0 4 3 1 2 5,
  rD 0 1 2 3 5 4,
  rB 0 5 [rB 1 3 [rD 0 4 6 2 5 3, rD 0 5 3 1 2 4, rD 0 6 2 1 5 4, rD 0 1 5 2 4 3,
  rB 2 4 [rD 0 1 3 2 4 6, rD 0 1 5 2 4 3, rD 0 1 6 2 4 3, rD 0 5 3 1 2 4, rD 0 4 3 2 5 6,
  rD 0 6 2 1 5 4, rD 0 1 2 4 6 5, rD 0 1 3 2 4 6, rD 1 5 3 2 4 6, rD 0 4 3 1 5 6,
  rD 1 5 3 2 4 6, rD 0 1 2 3 6 5], rD 0 4 3 2 5 6, rD 0 1 2 4 6 5], rD 0 4 3 1 2 6,
  rB 1 3 [rD 0 1 3 2 5 4, rD 0 4 6 2 5 3, rD 0 4 3 1 5 6, rD 0 6 2 1 5 4, rD 0 1 2 3 6 5,
  rD 0 1 3 2 4 6, rD 0 1 3 2 5 4, rD 0 1 3 2 5 6, rD 0 1 2 3 6 4, rD 0 1 2 3 6 5],
  rB 1 3 [rD 0 4 2 1 5 3, rD 0 1 6 2 5 3, rD 0 1 6 2 5 3, rD 0 6 2 1 5 3, rD 0 6 3 1 5 4,
  rD 1 5 3 2 4 6, rD 0 4 2 1 5 3, rD 0 4 3 2 5 6, rD 0 4 2 1 5 3, rD 0 1 2 4 6 5],
  rD 1 6 4 2 5 3, rB 1 3 [rD 0 4 6 2 5 3, rD 0 5 3 1 2 4, rD 0 6 2 1 5 4, rD 0 1 5 2 4 3,
  rB 2 4 [rD 0 1 3 2 4 6, rD 0 1 5 2 4 3, rD 0 1 6 2 4 3, rD 0 5 3 1 2 4, rD 0 4 3 2 5 6,
  rD 0 6 2 1 5 4, rD 0 1 2 4 6 5, rD 0 1 3 2 4 6, rD 1 5 3 2 4 6, rD 0 4 3 1 5 6,
  rD 1 5 3 2 4 6, rD 0 1 2 3 6 5], rD 0 4 3 2 5 6, rD 0 1 2 4 6 5], rB 2 4 [rD 0 1 3 2 4 6,
  rD 0 1 5 2 4 3, rD 0 1 6 2 4 3, rD 0 5 3 1 2 4, rD 0 4 3 2 5 6, rD 0 6 2 1 5 4,
  rD 0 1 2 4 6 5, rD 0 1 3 2 4 6, rD 1 5 3 2 4 6, rD 0 4 3 1 5 6, rD 1 5 3 2 4 6,
  rD 0 1 2 3 6 5], rD 1 5 4 2 6 3, rB 2 4 [rD 0 1 3 2 5 4, rD 0 1 5 2 6 4, rD 0 1 6 2 5 3,
  rD 0 5 3 2 6 4, rD 0 5 3 2 6 4, rD 0 6 3 1 5 4, rD 0 1 5 2 6 4, rD 0 1 2 3 6 4,
  rD 0 4 2 1 5 3, rD 0 4 2 1 5 6, rD 0 4 2 1 5 3, rD 0 1 2 3 6 4], rD 0 1 2 3 6 4]
]

private theorem certConfigA_ok :
    checkConfig (0, 3, 4) (1, 3, 5) (2, 3, 6) certConfigA = true := by
  decide +kernel

private theorem certConfigB1_ok :
    checkConfig (0, 3, 4) (1, 3, 4) (2, 3, 4) certConfigB1 = true := by
  decide +kernel

private theorem certConfigB2_ok :
    checkConfig (0, 3, 4) (1, 3, 4) (2, 3, 5) certConfigB2 = true := by
  decide +kernel

private theorem certConfigC_ok :
    checkConfig (0, 3, 4) (1, 4, 5) (2, 3, 5) certConfigC = true := by
  decide +kernel

/-! ### Bitmask Semantics & Refutation Soundness -/

private lemma testBit_shiftLeft_one (k j : ℕ) :
    (Nat.shiftLeft 1 k).testBit j = decide (j = k) := by
  rw [show (Nat.shiftLeft 1 k).testBit j = (decide (k ≤ j) && (1 : ℕ).testBit (j - k)) from by
    change (1 <<< k).testBit j = _; exact Nat.testBit_shiftLeft 1]
  by_cases hjk : j = k
  · subst hjk; simp
  · by_cases hkj : k ≤ j
    · have h1 : (1 : ℕ).testBit (j - k) = false := Nat.testBit_lt_two_pow
        (by have : 2 ^ 1 ≤ 2 ^ (j - k) := Nat.pow_le_pow_right (by omega) (by omega); omega)
      simp [hkj, h1, hjk]
    · simp [hkj, hjk]

@[simp] private lemma testBit_land_eq (a b i : ℕ) :
    (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i

@[simp] private lemma testBit_lor_eq (a b i : ℕ) :
    (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i

private lemma nat_beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  (Nat.beq_eq_true_eq a b).to_iff

private lemma nat_beq_false_iff (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, nat_beq_iff]

/-- Digraph `D` on `Fin 7` satisfies bitmask `m` if every set bit `7 * u + v` in `m` is an arc
`u → v` of `D`. -/
private def SatMask (D : Digraph (Fin 7)) (m : Nat) : Prop :=
  ∀ u v : Fin 7, m.testBit (7 * u.val + v.val) = true → D.adj u v

private lemma satMask_triMask {D : Digraph (Fin 7)} {a b c : Fin 7}
    (ht : IsDirTriangle D a b c) : SatMask D (triMask a.val b.val c.val) := by
  intro u v hbit
  simp only [triMask, arcBit, testBit_lor_eq, testBit_shiftLeft_one, Bool.or_eq_true,
    decide_eq_true_eq] at hbit
  rcases hbit with h | h | h
  · have hu : u = a := Fin.ext (by omega)
    have hv : v = b := Fin.ext (by omega)
    subst hu; subst hv; exact ht.2.2.2.1
  · have hu : u = b := Fin.ext (by omega)
    have hv : v = c := Fin.ext (by omega)
    subst hu; subst hv; exact ht.2.2.2.2.1
  · have hu : u = c := Fin.ext (by omega)
    have hv : v = a := Fin.ext (by omega)
    subst hu; subst hv; exact ht.2.2.2.2.2

private lemma satMask_lor {D : Digraph (Fin 7)} {m₁ m₂ : Nat}
    (h1 : SatMask D m₁) (h2 : SatMask D m₂) : SatMask D (Nat.lor m₁ m₂) := by
  intro u v hbit
  rw [testBit_lor_eq, Bool.or_eq_true] at hbit
  rcases hbit with h | h
  · exact h1 u v h
  · exact h2 u v h

private lemma isDirTriangle_of_land_triMask {D : Digraph (Fin 7)} {m : Nat}
    (hsat : SatMask D m) {a b c : Fin 7}
    (hsub : Nat.land m (triMask a.val b.val c.val) = triMask a.val b.val c.val) :
    IsDirTriangle D a b c := by
  have hbit : ∀ u v : Fin 7, (triMask a.val b.val c.val).testBit (7 * u.val + v.val) = true →
      D.adj u v := by
    intro u v ht
    apply hsat u v
    have heq := congrArg (fun n => n.testBit (7 * u.val + v.val)) hsub
    rw [testBit_land_eq, ht, Bool.and_true] at heq
    exact heq
  apply isDirTriangle_of_adj
  · exact hbit a b (by simp [triMask, arcBit])
  · exact hbit b c (by simp [triMask, arcBit])
  · exact hbit c a (by simp [triMask, arcBit])

private lemma land_triRev_eq_zero_of_isDirTriangle {D : Digraph (Fin 7)}
    (hori : D.IsOriented) {m : Nat} (hsat : SatMask D m)
    {a b c : Fin 7} (ht : IsDirTriangle D a b c) :
    Nat.land m (triRev a.val b.val c.val) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_land_eq, Nat.zero_testBit, Bool.and_eq_false_iff]
  by_cases hrev : (triRev a.val b.val c.val).testBit i = true
  · left
    simp only [triRev, arcBit, testBit_lor_eq, testBit_shiftLeft_one, Bool.or_eq_true,
      decide_eq_true_eq] at hrev
    rcases hrev with rfl | rfl | rfl
    · cases hm : m.testBit (7 * b.val + a.val) with
      | false => rfl
      | true => exact (hori a b ht.2.2.2.1 (hsat b a hm)).elim
    · cases hm : m.testBit (7 * c.val + b.val) with
      | false => rfl
      | true => exact (hori b c ht.2.2.2.2.1 (hsat c b hm)).elim
    · cases hm : m.testBit (7 * a.val + c.val) with
      | false => rfl
      | true => exact (hori c a ht.2.2.2.2.2 (hsat a c hm)).elim
  · right
    cases hb : (triRev a.val b.val c.val).testBit i with
    | false => rfl
    | true => exact (hrev hb).elim

private lemma disjoint_of_land_triVerts_eq_zero {a₁ b₁ c₁ a₂ b₂ c₂ : Fin 7}
    (h0 : Nat.land (triVerts a₁.val b₁.val c₁.val) (triVerts a₂.val b₂.val c₂.val) = 0) :
    Disjoint ({a₁, b₁, c₁} : Finset (Fin 7)) {a₂, b₂, c₂} := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have hb := congrArg (fun n => n.testBit x.val) h0
  rw [testBit_land_eq, Nat.zero_testBit] at hb
  have h1 : (triVerts a₁.val b₁.val c₁.val).testBit x.val = true := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with rfl | rfl | rfl <;> simp [triVerts]
  have h2 : (triVerts a₂.val b₂.val c₂.val).testBit x.val = true := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
    rcases hx2 with rfl | rfl | rfl <;> simp [triVerts]
  rw [h1, h2] at hb
  simp at hb

private lemma canonTriData_entry_props {e : TriEntry} (he : e ∈ canonTriData) :
    e.a < 7 ∧ e.b < 7 ∧ e.c < 7 ∧
    e.mask = triMask e.a e.b e.c ∧ e.rev = triRev e.a e.b e.c := by
  have hall := List.all_eq_true.mp canonTriData_valid e he
  simp only [Bool.and_eq_true, decide_eq_true_eq, nat_beq_iff] at hall
  exact ⟨hall.1.1.1.1, hall.1.1.1.2, hall.1.1.2, hall.1.2, hall.2⟩

private lemma exists_canonTriData_of_isDirTriangle {D : Digraph (Fin 7)}
    {a b c : Fin 7} (ht : IsDirTriangle D a b c) :
    ∃ e ∈ canonTriData,
      ∃ ha : e.a < 7, ∃ hb : e.b < 7, ∃ hc : e.c < 7,
        IsDirTriangle D ⟨e.a, ha⟩ ⟨e.b, hb⟩ ⟨e.c, hc⟩ ∧
        ({(⟨e.a, ha⟩ : Fin 7), ⟨e.b, hb⟩, ⟨e.c, hc⟩} : Finset (Fin 7)) = {a, b, c} := by
  have rotate_and_find : ∀ {x y z : Fin 7}, IsDirTriangle D x y z → x < y → x < z →
      ({x, y, z} : Finset (Fin 7)) = {a, b, c} →
      ∃ e ∈ canonTriData,
        ∃ ha : e.a < 7, ∃ hb : e.b < 7, ∃ hc : e.c < 7,
          IsDirTriangle D ⟨e.a, ha⟩ ⟨e.b, hb⟩ ⟨e.c, hc⟩ ∧
          ({(⟨e.a, ha⟩ : Fin 7), ⟨e.b, hb⟩, ⟨e.c, hc⟩} : Finset (Fin 7)) = {a, b, c} := by
    intro x y z hxyz hxy hxz hset
    have hany := canonTriData_complete x y z hxy hxz hxyz.2.1
    obtain ⟨e, he, hmatch⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, nat_beq_iff] at hmatch
    obtain ⟨⟨hea, heb⟩, hec⟩ := hmatch
    have ha : e.a < 7 := hea ▸ x.isLt
    have hb : e.b < 7 := heb ▸ y.isLt
    have hc : e.c < 7 := hec ▸ z.isLt
    have hfa : (⟨e.a, ha⟩ : Fin 7) = x := Fin.ext hea
    have hfb : (⟨e.b, hb⟩ : Fin 7) = y := Fin.ext heb
    have hfc : (⟨e.c, hc⟩ : Fin 7) = z := Fin.ext hec
    refine ⟨e, he, ha, hb, hc, ?_, ?_⟩
    · rw [hfa, hfb, hfc]; exact hxyz
    · rw [hfa, hfb, hfc, hset]
  rcases lt_or_gt_of_ne ht.1 with hab | hba
  · rcases lt_or_gt_of_ne ht.2.2.1.symm with hac | hca
    · exact rotate_and_find ht hab hac rfl
    · have ht' : IsDirTriangle D c a b :=
        ⟨ht.2.2.1, ht.1, ht.2.1, ht.2.2.2.2.2, ht.2.2.2.1, ht.2.2.2.2.1⟩
      exact rotate_and_find ht' hca (lt_trans hca hab) (triple_rot2 a b c)
  · rcases lt_or_gt_of_ne ht.2.1 with hbc | hcb
    · have ht' : IsDirTriangle D b c a :=
        ⟨ht.2.1, ht.2.2.1, ht.1, ht.2.2.2.2.1, ht.2.2.2.2.2, ht.2.2.2.1⟩
      exact rotate_and_find ht' hbc hba (triple_rot1 a b c)
    · have ht' : IsDirTriangle D c a b :=
        ⟨ht.2.2.1, ht.1, ht.2.1, ht.2.2.2.2.2, ht.2.2.2.1, ht.2.2.2.2.1⟩
      exact rotate_and_find ht' (lt_trans hcb hba) hcb (triple_rot2 a b c)

private def TriEntry.Holds (D : Digraph (Fin 7)) (e : TriEntry) : Prop :=
  ∃ ha : e.a < 7, ∃ hb : e.b < 7, ∃ hc : e.c < 7,
    IsDirTriangle D ⟨e.a, ha⟩ ⟨e.b, hb⟩ ⟨e.c, hc⟩ ∧ e.mask = triMask e.a e.b e.c

mutual
  private theorem checkTree_sound {D : Digraph (Fin 7)} (hori : D.IsOriented)
      (hint : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin 7,
        IsDirTriangle D a₁ b₁ c₁ → IsDirTriangle D a₂ b₂ c₂ →
        ¬ Disjoint ({a₁, b₁, c₁} : Finset (Fin 7)) {a₂, b₂, c₂})
      (hno2 : ∀ x y : Fin 7, ∃ a b c : Fin 7,
        IsDirTriangle D a b c ∧
        a ∉ ({x, y} : Finset (Fin 7)) ∧
        b ∉ ({x, y} : Finset (Fin 7)) ∧
        c ∉ ({x, y} : Finset (Fin 7)))
      (m : Nat) :
      (t : RefuteTree) → SatMask D m → checkTree m t = true → False
    | .d a₁ b₁ c₁ a₂ b₂ c₂, hsat, hok => by
        simp only [checkTree, checkDisj, Bool.and_eq_true, decide_eq_true_eq,
          nat_beq_iff] at hok
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha₁, hb₁⟩, hc₁⟩, ha₂⟩, hb₂⟩, hc₂⟩, hm1⟩, hm2⟩, hdisj⟩ := hok
        have ht1 : IsDirTriangle D ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩ ⟨c₁, hc₁⟩ :=
          isDirTriangle_of_land_triMask hsat hm1
        have ht2 : IsDirTriangle D ⟨a₂, ha₂⟩ ⟨b₂, hb₂⟩ ⟨c₂, hc₂⟩ :=
          isDirTriangle_of_land_triMask hsat hm2
        exact hint _ _ _ _ _ _ ht1 ht2 (disjoint_of_land_triVerts_eq_zero hdisj)
    | .b u v cs, hsat, hok => by
        simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hu, hv⟩, hcs⟩ := hok
        obtain ⟨a, b, c, ht, ha_av, hb_av, hc_av⟩ := hno2 ⟨u, hu⟩ ⟨v, hv⟩
        obtain ⟨e, he_mem, ha, hb, hc, het, hset⟩ := exists_canonTriData_of_isDirTriangle ht
        obtain ⟨_, _, _, hmask, hrev⟩ := canonTriData_entry_props he_mem
        have hav : ∀ w : Fin 7, w ∈ ({(⟨e.a, ha⟩ : Fin 7), ⟨e.b, hb⟩, ⟨e.c, hc⟩} : Finset (Fin 7)) →
            w ≠ ⟨u, hu⟩ ∧ w ≠ ⟨v, hv⟩ := by
          intro w hw
          rw [hset] at hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨fun h => ha_av (by simp [h]), fun h => ha_av (by simp [h])⟩
          · exact ⟨fun h => hb_av (by simp [h]), fun h => hb_av (by simp [h])⟩
          · exact ⟨fun h => hc_av (by simp [h]), fun h => hc_av (by simp [h])⟩
        have hea_u : e.a ≠ u := fun h => (hav ⟨e.a, ha⟩ (by simp)).1 (Fin.ext h)
        have heb_u : e.b ≠ u := fun h => (hav ⟨e.b, hb⟩ (by simp)).1 (Fin.ext h)
        have hec_u : e.c ≠ u := fun h => (hav ⟨e.c, hc⟩ (by simp)).1 (Fin.ext h)
        have hea_v : e.a ≠ v := fun h => (hav ⟨e.a, ha⟩ (by simp)).2 (Fin.ext h)
        have heb_v : e.b ≠ v := fun h => (hav ⟨e.b, hb⟩ (by simp)).2 (Fin.ext h)
        have hec_v : e.c ≠ v := fun h => (hav ⟨e.c, hc⟩ (by simp)).2 (Fin.ext h)
        have hrev0 : Nat.land m e.rev = 0 := by
          rw [hrev]
          exact land_triRev_eq_zero_of_isDirTriangle hori hsat het
        have he_compat : e ∈ compatAvoidTris m u v := by
          simp only [compatAvoidTris, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
            nat_beq_false_iff, nat_beq_iff]
          exact ⟨he_mem, ⟨⟨⟨⟨⟨⟨hea_u, heb_u⟩, hec_u⟩, hea_v⟩, heb_v⟩, hec_v⟩, hrev0⟩⟩
        exact checkChildren_sound hori hint hno2 m (compatAvoidTris m u v) cs hsat hcs
          ⟨e, he_compat, ha, hb, hc, het, hmask⟩

  private theorem checkChildren_sound {D : Digraph (Fin 7)} (hori : D.IsOriented)
      (hint : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin 7,
        IsDirTriangle D a₁ b₁ c₁ → IsDirTriangle D a₂ b₂ c₂ →
        ¬ Disjoint ({a₁, b₁, c₁} : Finset (Fin 7)) {a₂, b₂, c₂})
      (hno2 : ∀ x y : Fin 7, ∃ a b c : Fin 7,
        IsDirTriangle D a b c ∧
        a ∉ ({x, y} : Finset (Fin 7)) ∧
        b ∉ ({x, y} : Finset (Fin 7)) ∧
        c ∉ ({x, y} : Finset (Fin 7)))
      (m : Nat) (ts : List TriEntry) :
      (cs : RefuteList) → SatMask D m → checkChildren m ts cs = true →
      (∃ e ∈ ts, e.Holds D) → False
    | .nil, _, hok, ⟨e, he, _⟩ => by
        simp only [checkChildren] at hok
        cases ts with
        | nil => simp at he
        | cons _ _ => simp at hok
    | .cons hd tl, hsat, hok, ⟨e, he, hholds⟩ => by
        cases ts with
        | nil => simp at he
        | cons e₀ rest =>
            simp only [checkChildren, Bool.and_eq_true] at hok
            rcases List.mem_cons.mp he with rfl | hrest
            · obtain ⟨ha, hb, hc, het, hmask⟩ := hholds
              have hsat' : SatMask D (Nat.lor m e.mask) :=
                satMask_lor hsat (hmask ▸ satMask_triMask het)
              exact checkTree_sound hori hint hno2 (Nat.lor m e.mask) hd hsat' hok.1
            · exact checkChildren_sound hori hint hno2 m rest tl hsat hok.2 ⟨e, hrest, hholds⟩
end

private lemma checkList_mem {ms : List Nat} {ts : List RefuteTree}
    (h : checkList ms ts = true) {m : Nat} (hm : m ∈ ms) :
    ∃ t : RefuteTree, checkTree m t = true := by
  induction ms generalizing ts with
  | nil => simp at hm
  | cons m₀ ms ih =>
      cases ts with
      | nil => simp [checkList] at h
      | cons t₀ ts =>
          simp only [checkList, Bool.and_eq_true] at h
          rcases List.mem_cons.mp hm with rfl | hmem
          · exact ⟨t₀, h.1⟩
          · exact ih h.2 hmem

private lemma exists_mem_addOrient {D : Digraph (Fin 7)} (hori : D.IsOriented)
    {ms : List Nat} {m : Nat} (hm : m ∈ ms) (hsat : SatMask D m)
    {a b c : Fin 7} (ht : IsDirTriangle D a b c ∨ IsDirTriangle D a c b) :
    ∃ m' ∈ addOrient (a.val, b.val, c.val) ms, SatMask D m' := by
  rcases ht with ht1 | ht2
  · have hrev := land_triRev_eq_zero_of_isDirTriangle hori hsat ht1
    refine ⟨Nat.lor m (triMask a.val b.val c.val), ?_, satMask_lor hsat (satMask_triMask ht1)⟩
    simp only [addOrient, List.mem_flatMap, List.mem_append]
    refine ⟨m, hm, Or.inl ?_⟩
    simp only [(nat_beq_iff _ _).mpr hrev, ↓reduceIte, List.mem_singleton]
  · have hrev := land_triRev_eq_zero_of_isDirTriangle hori hsat ht2
    refine ⟨Nat.lor m (triMask a.val c.val b.val), ?_, satMask_lor hsat (satMask_triMask ht2)⟩
    simp only [addOrient, List.mem_flatMap, List.mem_append]
    refine ⟨m, hm, Or.inr ?_⟩
    simp only [(nat_beq_iff _ _).mpr hrev, ↓reduceIte, List.mem_singleton]

private lemma checkConfig_sound {D : Digraph (Fin 7)} (hori : D.IsOriented)
    (hint : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin 7,
      IsDirTriangle D a₁ b₁ c₁ → IsDirTriangle D a₂ b₂ c₂ →
      ¬ Disjoint ({a₁, b₁, c₁} : Finset (Fin 7)) {a₂, b₂, c₂})
    (hno2 : ∀ x y : Fin 7, ∃ a b c : Fin 7,
      IsDirTriangle D a b c ∧
      a ∉ ({x, y} : Finset (Fin 7)) ∧
      b ∉ ({x, y} : Finset (Fin 7)) ∧
      c ∉ ({x, y} : Finset (Fin 7)))
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : Fin 7} {certs : List RefuteTree}
    (h0 : IsDirTriangle D 0 1 2)
    (h1 : IsDirTriangle D a₁ b₁ c₁ ∨ IsDirTriangle D a₁ c₁ b₁)
    (h2 : IsDirTriangle D a₂ b₂ c₂ ∨ IsDirTriangle D a₂ c₂ b₂)
    (h3 : IsDirTriangle D a₃ b₃ c₃ ∨ IsDirTriangle D a₃ c₃ b₃)
    (hcert : checkConfig (a₁.val, b₁.val, c₁.val) (a₂.val, b₂.val, c₂.val)
      (a₃.val, b₃.val, c₃.val) certs = true) :
    False := by
  have hsat0 : SatMask D (triMask 0 1 2) := satMask_triMask h0
  obtain ⟨m1, hm1, hsat1⟩ := exists_mem_addOrient hori (List.mem_singleton_self _) hsat0 h1
  obtain ⟨m2, hm2, hsat2⟩ := exists_mem_addOrient hori hm1 hsat1 h2
  obtain ⟨m3, hm3, hsat3⟩ := exists_mem_addOrient hori hm2 hsat2 h3
  obtain ⟨t, ht⟩ := checkList_mem hcert hm3
  exact checkTree_sound hori hint hno2 m3 t hsat3 ht

/-! ### Canonicalization on `Fin 7` -/

private lemma isDirTriangle_of_vertexSet_eq {V : Type*} [DecidableEq V] {D : Digraph V}
    {a₁ a₂ a₃ x y z : V} (ht : IsDirTriangle D a₁ a₂ a₃)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hset : ({a₁, a₂, a₃} : Finset V) = {x, y, z}) :
    IsDirTriangle D x y z ∨ IsDirTriangle D x z y := by
  have pair_eq : ∀ {p q : V}, p ≠ q → ({p, q} : Finset V) = {y, z} →
      (p = y ∧ q = z) ∨ (p = z ∧ q = y) := by
    intro p q hpq heq
    have hp : p ∈ ({y, z} : Finset V) := heq ▸ by simp
    have hq : q ∈ ({y, z} : Finset V) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact (hpq rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hpq rfl).elim
  have hx : x ∈ ({a₁, a₂, a₃} : Finset V) := hset ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · have hrem : ({a₂, a₃} : Finset V) = {y, z} := by
      have h1 := congrArg (fun S : Finset V => S.erase x) hset
      rw [Finset.erase_insert (show x ∉ ({a₂, a₃} : Finset V) by simp [ht.1, ht.2.2.1.symm]),
        Finset.erase_insert (show x ∉ ({y, z} : Finset V) by simp [hxy, hxz])] at h1
      exact h1
    rcases pair_eq ht.2.1 hrem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ht
    · exact Or.inr ht
  · have ht' : IsDirTriangle D x a₃ a₁ :=
      ⟨ht.2.1, ht.2.2.1, ht.1, ht.2.2.2.2.1, ht.2.2.2.2.2, ht.2.2.2.1⟩
    have hset' : ({x, a₃, a₁} : Finset V) = {x, y, z} := by
      rw [triple_rot1, hset]
    have hrem : ({a₃, a₁} : Finset V) = {y, z} := by
      have h1 := congrArg (fun S : Finset V => S.erase x) hset'
      rw [Finset.erase_insert (show x ∉ ({a₃, a₁} : Finset V) by simp [ht.2.1, ht.1.symm]),
        Finset.erase_insert (show x ∉ ({y, z} : Finset V) by simp [hxy, hxz])] at h1
      exact h1
    rcases pair_eq ht.2.2.1 hrem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ht'
    · exact Or.inr ht'
  · have ht' : IsDirTriangle D x a₁ a₂ :=
      ⟨ht.2.2.1, ht.1, ht.2.1, ht.2.2.2.2.2, ht.2.2.2.1, ht.2.2.2.2.1⟩
    have hset' : ({x, a₁, a₂} : Finset V) = {x, y, z} := by
      rw [triple_rot2, hset]
    have hrem : ({a₁, a₂} : Finset V) = {y, z} := by
      have h1 := congrArg (fun S : Finset V => S.erase x) hset'
      rw [Finset.erase_insert (show x ∉ ({a₁, a₂} : Finset V) by simp [ht.2.2.1, ht.2.1.symm]),
        Finset.erase_insert (show x ∉ ({y, z} : Finset V) by simp [hxy, hxz])] at h1
      exact h1
    rcases pair_eq ht.1 hrem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ht'
    · exact Or.inr ht'

/-- Extend any injection `v : Fin k → Fin 7` (`k ≤ 7`) to a permutation `e : Fin 7 ≃ Fin 7`. -/
private lemma exists_perm_fin7_of_inj {k : ℕ} (hk : k ≤ 7) (v : Fin k → Fin 7)
    (hv : Function.Injective v) :
    ∃ e : Fin 7 ≃ Fin 7, ∀ (i : Fin 7) (hi : i.val < k), e i = v ⟨i.val, hi⟩ := by
  let S : Finset (Fin 7) := Finset.univ.image v
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  let R : Finset (Fin 7) := Finset.univ \ S
  have hRcard : R.card = 7 - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
  let eR : R ≃ Fin (7 - k) := R.equivFinOfCardEq hRcard
  let f : Fin 7 → Fin 7 := fun i =>
    if h : i.val < k then v ⟨i.val, h⟩ else (eR.symm ⟨i.val - k, by omega⟩).val
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    split_ifs at hij with hi hj hj
    · have hEq := hv hij
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hEq)
    · have h1 : v ⟨i.val, hi⟩ ∈ S := Finset.mem_image_of_mem v (Finset.mem_univ _)
      have h2 : (eR.symm ⟨j.val - k, by omega⟩).val ∈ R := (eR.symm _).2
      exact ((Finset.mem_sdiff.mp h2).2 (hij ▸ h1)).elim
    · have h1 : v ⟨j.val, hj⟩ ∈ S := Finset.mem_image_of_mem v (Finset.mem_univ _)
      have h2 : (eR.symm ⟨i.val - k, by omega⟩).val ∈ R := (eR.symm _).2
      exact ((Finset.mem_sdiff.mp h2).2 (hij.symm ▸ h1)).elim
    · have hsub : eR.symm ⟨i.val - k, by omega⟩ = eR.symm ⟨j.val - k, by omega⟩ := Subtype.ext hij
      have hidx := eR.symm.injective hsub
      have hval : i.val - k = j.val - k := congrArg Fin.val hidx
      exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), ?_⟩
  intro i hi
  simp [f, hi]

private lemma isOriented_comap {V W : Type*} {D : Digraph W} (hori : D.IsOriented) (e : V ≃ W) :
    (D.comap e).IsOriented :=
  fun u v huv hvu => hori (e u) (e v) huv hvu

private lemma isDirTriangle_comap_iff {V W : Type*} {D : Digraph W} (e : V ≃ W) {a b c : V} :
    IsDirTriangle (D.comap e) a b c ↔ IsDirTriangle D (e a) (e b) (e c) := by
  simp only [IsDirTriangle, Digraph.comap, e.injective.ne_iff]

private lemma injective_vec5 {α : Type*} {v0 v1 v2 v3 v4 : α}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4) :
    Function.Injective (![v0, v1, v2, v3, v4] : Fin 5 → α) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  all_goals first
    | exact (h01 hij).elim | exact (h01 hij.symm).elim
    | exact (h02 hij).elim | exact (h02 hij.symm).elim
    | exact (h03 hij).elim | exact (h03 hij.symm).elim
    | exact (h04 hij).elim | exact (h04 hij.symm).elim
    | exact (h12 hij).elim | exact (h12 hij.symm).elim
    | exact (h13 hij).elim | exact (h13 hij.symm).elim
    | exact (h14 hij).elim | exact (h14 hij.symm).elim
    | exact (h23 hij).elim | exact (h23 hij.symm).elim
    | exact (h24 hij).elim | exact (h24 hij.symm).elim
    | exact (h34 hij).elim | exact (h34 hij.symm).elim

private lemma injective_vec6 {α : Type*} {v0 v1 v2 v3 v4 v5 : α}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h45 : v4 ≠ v5) :
    Function.Injective (![v0, v1, v2, v3, v4, v5] : Fin 6 → α) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  all_goals first
    | exact (h01 hij).elim | exact (h01 hij.symm).elim
    | exact (h02 hij).elim | exact (h02 hij.symm).elim
    | exact (h03 hij).elim | exact (h03 hij.symm).elim
    | exact (h04 hij).elim | exact (h04 hij.symm).elim
    | exact (h05 hij).elim | exact (h05 hij.symm).elim
    | exact (h12 hij).elim | exact (h12 hij.symm).elim
    | exact (h13 hij).elim | exact (h13 hij.symm).elim
    | exact (h14 hij).elim | exact (h14 hij.symm).elim
    | exact (h15 hij).elim | exact (h15 hij.symm).elim
    | exact (h23 hij).elim | exact (h23 hij.symm).elim
    | exact (h24 hij).elim | exact (h24 hij.symm).elim
    | exact (h25 hij).elim | exact (h25 hij.symm).elim
    | exact (h34 hij).elim | exact (h34 hij.symm).elim
    | exact (h35 hij).elim | exact (h35 hij.symm).elim
    | exact (h45 hij).elim | exact (h45 hij.symm).elim

private lemma injective_vec7 {α : Type*} {v0 v1 v2 v3 v4 v5 v6 : α}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5) (h06 : v0 ≠ v6)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5) (h16 : v1 ≠ v6)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6) (h56 : v5 ≠ v6) :
    Function.Injective (![v0, v1, v2, v3, v4, v5, v6] : Fin 7 → α) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  all_goals first
    | exact (h01 hij).elim | exact (h01 hij.symm).elim
    | exact (h02 hij).elim | exact (h02 hij.symm).elim
    | exact (h03 hij).elim | exact (h03 hij.symm).elim
    | exact (h04 hij).elim | exact (h04 hij.symm).elim
    | exact (h05 hij).elim | exact (h05 hij.symm).elim
    | exact (h06 hij).elim | exact (h06 hij.symm).elim
    | exact (h12 hij).elim | exact (h12 hij.symm).elim
    | exact (h13 hij).elim | exact (h13 hij.symm).elim
    | exact (h14 hij).elim | exact (h14 hij.symm).elim
    | exact (h15 hij).elim | exact (h15 hij.symm).elim
    | exact (h16 hij).elim | exact (h16 hij.symm).elim
    | exact (h23 hij).elim | exact (h23 hij.symm).elim
    | exact (h24 hij).elim | exact (h24 hij.symm).elim
    | exact (h25 hij).elim | exact (h25 hij.symm).elim
    | exact (h26 hij).elim | exact (h26 hij.symm).elim
    | exact (h34 hij).elim | exact (h34 hij.symm).elim
    | exact (h35 hij).elim | exact (h35 hij.symm).elim
    | exact (h36 hij).elim | exact (h36 hij.symm).elim
    | exact (h45 hij).elim | exact (h45 hij.symm).elim
    | exact (h46 hij).elim | exact (h46 hij.symm).elim
    | exact (h56 hij).elim | exact (h56 hij.symm).elim

/-- **Deterministic `Fin 7` Orientation Refutation Theorem:**
No finite loopless oriented digraph on `Fin 7` has both pairwise intersecting directed triangles
and no `2`-element vertex transversal of all directed triangles. -/
theorem no_fin7_intersecting_orientation_tau_ge_three
    (D : Digraph (Fin 7)) (hori : D.IsOriented)
    (hint : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin 7,
      IsDirTriangle D a₁ b₁ c₁ → IsDirTriangle D a₂ b₂ c₂ →
      ¬ Disjoint ({a₁, b₁, c₁} : Finset (Fin 7)) {a₂, b₂, c₂})
    (hno2 : ∀ x y : Fin 7, ∃ a b c : Fin 7,
      IsDirTriangle D a b c ∧
      a ∉ ({x, y} : Finset (Fin 7)) ∧
      b ∉ ({x, y} : Finset (Fin 7)) ∧
      c ∉ ({x, y} : Finset (Fin 7))) :
    False := by
  -- Transport helper along any permutation e : Fin 7 ≃ Fin 7
  have transport_hyp : ∀ e : Fin 7 ≃ Fin 7,
      (D.comap e).IsOriented ∧
      (∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin 7,
        IsDirTriangle (D.comap e) a₁ b₁ c₁ → IsDirTriangle (D.comap e) a₂ b₂ c₂ →
        ¬ Disjoint ({a₁, b₁, c₁} : Finset (Fin 7)) {a₂, b₂, c₂}) ∧
      (∀ x y : Fin 7, ∃ a b c : Fin 7,
        IsDirTriangle (D.comap e) a b c ∧
        a ∉ ({x, y} : Finset (Fin 7)) ∧
        b ∉ ({x, y} : Finset (Fin 7)) ∧
        c ∉ ({x, y} : Finset (Fin 7))) := by
    intro e
    refine ⟨isOriented_comap hori e, ?_, ?_⟩
    · intro a₁ b₁ c₁ a₂ b₂ c₂ ht1 ht2 hdisj
      apply hint (e a₁) (e b₁) (e c₁) (e a₂) (e b₂) (e c₂)
        ((isDirTriangle_comap_iff e).mp ht1) ((isDirTriangle_comap_iff e).mp ht2)
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have h1 : e.symm w ∈ ({a₁, b₁, c₁} : Finset (Fin 7)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 ⊢
        rcases hw1 with rfl | rfl | rfl <;> simp
      have h2 : e.symm w ∈ ({a₂, b₂, c₂} : Finset (Fin 7)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw2 ⊢
        rcases hw2 with rfl | rfl | rfl <;> simp
      exact Finset.disjoint_left.mp hdisj h1 h2
    · intro x y
      obtain ⟨a, b, c, ht, ha, hb, hc⟩ := hno2 (e x) (e y)
      refine ⟨e.symm a, e.symm b, e.symm c, (isDirTriangle_comap_iff e).mpr (by simpa using ht),
        ?_, ?_, ?_⟩
      · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact ha (by rw [← e.apply_symm_apply a, h]; simp)
        · exact ha (by rw [← e.apply_symm_apply a, h]; simp)
      · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact hb (by rw [← e.apply_symm_apply b, h]; simp)
        · exact hb (by rw [← e.apply_symm_apply b, h]; simp)
      · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact hc (by rw [← e.apply_symm_apply c, h]; simp)
        · exact hc (by rw [← e.apply_symm_apply c, h]; simp)
  -- Pick a base directed triangle (a, b, c) and avoiding triangles Ta, Tb, Tc
  obtain ⟨a, b, c, hT, _, _, _⟩ := hno2 0 0
  have hab := hT.1
  have hbc := hT.2.1
  have hca := hT.2.2.1
  have hac := hca.symm
  obtain ⟨a₁, a₂, a₃, hTa, ha1, ha2, ha3⟩ := hno2 b c
  obtain ⟨b₁, b₂, b₃, hTb, hb1, hb2, hb3⟩ := hno2 a c
  obtain ⟨c₁, c₂, c₃, hTc, hc1, hc2, hc3⟩ := hno2 a b
  let Sa : Finset (Fin 7) := {a₁, a₂, a₃}
  let Sb : Finset (Fin 7) := {b₁, b₂, b₃}
  let Sc : Finset (Fin 7) := {c₁, c₂, c₃}
  have card_tri : ∀ {p q r : Fin 7}, IsDirTriangle D p q r → ({p, q, r} : Finset (Fin 7)).card = 3 := by
    intro p q r ht
    rw [Finset.card_insert_of_notMem (by simp [ht.1, ht.2.2.1.symm]), Finset.card_pair ht.2.1]
  have extract_link : ∀ {p q r x₁ x₂ x₃ : Fin 7},
      IsDirTriangle D p q r → IsDirTriangle D x₁ x₂ x₃ →
      x₁ ∉ ({q, r} : Finset (Fin 7)) → x₂ ∉ ({q, r} : Finset (Fin 7)) →
      x₃ ∉ ({q, r} : Finset (Fin 7)) →
      p ∈ ({x₁, x₂, x₃} : Finset (Fin 7)) ∧
      (({x₁, x₂, x₃} : Finset (Fin 7)).erase p).card = 2 ∧
      Disjoint (({x₁, x₂, x₃} : Finset (Fin 7)).erase p) {p, q, r} ∧
      insert p (({x₁, x₂, x₃} : Finset (Fin 7)).erase p) = {x₁, x₂, x₃} := by
    intro p q r x₁ x₂ x₃ hpqr hx hx1 hx2 hx3
    have hdisj_qr : Disjoint ({x₁, x₂, x₃} : Finset (Fin 7)) {q, r} := by
      rw [Finset.disjoint_left]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hp : p ∈ ({x₁, x₂, x₃} : Finset (Fin 7)) := by
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (hint _ _ _ _ _ _ hx hpqr)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
      rcases hv2 with rfl | rfl | rfl
      · exact hv1
      · exact (Finset.disjoint_left.mp hdisj_qr hv1 (by simp)).elim
      · exact (Finset.disjoint_left.mp hdisj_qr hv1 (by simp)).elim
    refine ⟨hp, ?_, ?_, Finset.insert_erase hp⟩
    · rw [Finset.card_erase_of_mem hp, card_tri hx]
    · rw [Finset.disjoint_left]
      intro v hv
      obtain ⟨hvp, hvx⟩ := Finset.mem_erase.mp hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hvp, fun h => Finset.disjoint_left.mp hdisj_qr hvx (by simp [h]),
        fun h => Finset.disjoint_left.mp hdisj_qr hvx (by simp [h])⟩
  have hTb_rot : IsDirTriangle D b c a :=
    ⟨hT.2.1, hT.2.2.1, hT.1, hT.2.2.2.2.1, hT.2.2.2.2.2, hT.2.2.2.1⟩
  have hTc_rot : IsDirTriangle D c a b :=
    ⟨hT.2.2.1, hT.1, hT.2.1, hT.2.2.2.2.2, hT.2.2.2.1, hT.2.2.2.2.1⟩
  obtain ⟨haSa, hEa2, hEaT, hEaIns⟩ := extract_link hT hTa ha1 ha2 ha3
  obtain ⟨hbSb, hEb2, hEbT, hEbIns⟩ := extract_link hTb_rot hTb
    (by simpa [Finset.pair_comm] using hb1)
    (by simpa [Finset.pair_comm] using hb2)
    (by simpa [Finset.pair_comm] using hb3)
  obtain ⟨hcSc, hEc2, hEcT, hEcIns⟩ := extract_link hTc_rot hTc hc1 hc2 hc3
  let Ea := Sa.erase a
  let Eb := Sb.erase b
  let Ec := Sc.erase c
  have hEbT' : Disjoint Eb {a, b, c} := by rw [← triple_rot1 a b c]; exact hEbT
  have hEcT' : Disjoint Ec {a, b, c} := by rw [← triple_rot2 a b c]; exact hEcT
  have links_inter : ∀ {p q : Fin 7} {Ep Eq : Finset (Fin 7)},
      p ≠ q → Disjoint Ep {a, b, c} → Disjoint Eq {a, b, c} →
      p ∈ ({a, b, c} : Finset (Fin 7)) → q ∈ ({a, b, c} : Finset (Fin 7)) →
      ¬ Disjoint (insert p Ep) (insert q Eq) → ¬ Disjoint Ep Eq := by
    intro p q Ep Eq hpq hEpT hEqT hpT hqT hint_pq hdisj
    apply hint_pq
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_insert.mp hv1 with rfl | hv1' <;> rcases Finset.mem_insert.mp hv2 with h | hv2'
    · exact hpq h
    · exact Finset.disjoint_left.mp hEqT hv2' hpT
    · exact Finset.disjoint_left.mp hEpT hv1' (h ▸ hqT)
    · exact Finset.disjoint_left.mp hdisj hv1' hv2'
  have hEab : ¬ Disjoint Ea Eb :=
    links_inter hab hEaT hEbT' (by simp) (by simp)
      (by rw [hEaIns, hEbIns]; exact hint _ _ _ _ _ _ hTa hTb)
  have hEac : ¬ Disjoint Ea Ec :=
    links_inter hac hEaT hEcT' (by simp) (by simp)
      (by rw [hEaIns, hEcIns]; exact hint _ _ _ _ _ _ hTa hTc)
  have hEbc : ¬ Disjoint Eb Ec :=
    links_inter hbc hEbT' hEcT' (by simp) (by simp)
      (by rw [hEbIns, hEcIns]; exact hint _ _ _ _ _ _ hTb hTc)
  -- Helper for Config_B2 up to cyclic rotation of (a, b, c)
  have kill_B2 : ∀ {p q r u₀ x₀ z₀ : Fin 7}
      {p₁ p₂ p₃ q₁ q₂ q₃ r₁ r₂ r₃ : Fin 7},
      IsDirTriangle D p q r →
      IsDirTriangle D p₁ p₂ p₃ → ({p₁, p₂, p₃} : Finset (Fin 7)) = {p, u₀, x₀} →
      IsDirTriangle D q₁ q₂ q₃ → ({q₁, q₂, q₃} : Finset (Fin 7)) = {q, u₀, x₀} →
      IsDirTriangle D r₁ r₂ r₃ → ({r₁, r₂, r₃} : Finset (Fin 7)) = {r, u₀, z₀} →
      u₀ ∉ ({p, q, r} : Finset (Fin 7)) → x₀ ∉ ({p, q, r} : Finset (Fin 7)) →
      z₀ ∉ ({p, q, r} : Finset (Fin 7)) → u₀ ≠ x₀ → u₀ ≠ z₀ → x₀ ≠ z₀ → False := by
    intro p q r u₀ x₀ z₀ p₁ p₂ p₃ q₁ q₂ q₃ r₁ r₂ r₃ hpqr hp1 hsp hq1 hsq hr1 hsr
      huT hxT hzT hux huz hxz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huT hxT hzT
    let v : Fin 6 → Fin 7 := ![p, q, r, u₀, x₀, z₀]
    have hv_inj : Function.Injective v :=
      injective_vec6 hpqr.1 hpqr.2.2.1.symm (Ne.symm huT.1) (Ne.symm hxT.1) (Ne.symm hzT.1)
        hpqr.2.1 (Ne.symm huT.2.1) (Ne.symm hxT.2.1) (Ne.symm hzT.2.1)
        (Ne.symm huT.2.2) (Ne.symm hxT.2.2) (Ne.symm hzT.2.2) hux huz hxz
    obtain ⟨e, he⟩ := exists_perm_fin7_of_inj (by omega) v hv_inj
    have he0 : e 0 = p := by simpa [v] using he 0 (by decide)
    have he1 : e 1 = q := by simpa [v] using he 1 (by decide)
    have he2 : e 2 = r := by simpa [v] using he 2 (by decide)
    have he3 : e 3 = u₀ := by simpa [v] using he 3 (by decide)
    have he4 : e 4 = x₀ := by simpa [v] using he 4 (by decide)
    have he5 : e 5 = z₀ := by simpa [v] using he 5 (by decide)
    obtain ⟨hori', hint', hno2'⟩ := transport_hyp e
    have h0' : IsDirTriangle (D.comap e) 0 1 2 :=
      (isDirTriangle_comap_iff e).mpr (by rw [he0, he1, he2]; exact hpqr)
    have h1' : IsDirTriangle (D.comap e) 0 3 4 ∨ IsDirTriangle (D.comap e) 0 4 3 := by
      have h := isDirTriangle_of_vertexSet_eq hp1 (Ne.symm huT.1) (Ne.symm hxT.1) hux hsp
      simpa [isDirTriangle_comap_iff, he0, he3, he4] using h
    have h2' : IsDirTriangle (D.comap e) 1 3 4 ∨ IsDirTriangle (D.comap e) 1 4 3 := by
      have h := isDirTriangle_of_vertexSet_eq hq1 (Ne.symm huT.2.1) (Ne.symm hxT.2.1) hux hsq
      simpa [isDirTriangle_comap_iff, he1, he3, he4] using h
    have h3' : IsDirTriangle (D.comap e) 2 3 5 ∨ IsDirTriangle (D.comap e) 2 5 3 := by
      have h := isDirTriangle_of_vertexSet_eq hr1 (Ne.symm huT.2.2) (Ne.symm hzT.2.2) huz hsr
      simpa [isDirTriangle_comap_iff, he2, he3, he5] using h
    exact checkConfig_sound hori' hint' hno2' h0' h1' h2' h3' certConfigB2_ok
  -- Dispatch the 4 canonical configurations!
  rcases three_intersecting_pairs_cases hEa2 hEb2 hEc2 hEab hEac hEbc hEaT hEbT' hEcT' with
    ⟨x, y, z, hxy, hxz, hyz, hxT, hyT, hzT, hEaEq, hEbEq, hEcEq⟩ |
    ⟨u, x, y, z, huT, hxT, hyT, hzT, hux, huy, huz, hEaEq, hEbEq, hEcEq⟩
  · -- Config_C: (0,1,2), (0,3,4), (1,4,5), (2,3,5)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxT hyT hzT
    let v : Fin 6 → Fin 7 := ![a, b, c, x, y, z]
    have hv_inj : Function.Injective v :=
      injective_vec6 hab hac (Ne.symm hxT.1) (Ne.symm hyT.1) (Ne.symm hzT.1)
        hbc (Ne.symm hxT.2.1) (Ne.symm hyT.2.1) (Ne.symm hzT.2.1)
        (Ne.symm hxT.2.2) (Ne.symm hyT.2.2) (Ne.symm hzT.2.2) hxy hxz hyz
    obtain ⟨e, he⟩ := exists_perm_fin7_of_inj (by omega) v hv_inj
    have he0 : e 0 = a := by simpa [v] using he 0 (by decide)
    have he1 : e 1 = b := by simpa [v] using he 1 (by decide)
    have he2 : e 2 = c := by simpa [v] using he 2 (by decide)
    have he3 : e 3 = x := by simpa [v] using he 3 (by decide)
    have he4 : e 4 = y := by simpa [v] using he 4 (by decide)
    have he5 : e 5 = z := by simpa [v] using he 5 (by decide)
    obtain ⟨hori', hint', hno2'⟩ := transport_hyp e
    have h0' : IsDirTriangle (D.comap e) 0 1 2 :=
      (isDirTriangle_comap_iff e).mpr (by rw [he0, he1, he2]; exact hT)
    have h1' : IsDirTriangle (D.comap e) 0 3 4 ∨ IsDirTriangle (D.comap e) 0 4 3 := by
      have h := isDirTriangle_of_vertexSet_eq hTa (Ne.symm hxT.1) (Ne.symm hyT.1) hxy (by rw [← hEaIns, hEaEq])
      simpa [isDirTriangle_comap_iff, he0, he3, he4] using h
    have h2' : IsDirTriangle (D.comap e) 1 4 5 ∨ IsDirTriangle (D.comap e) 1 5 4 := by
      have h := isDirTriangle_of_vertexSet_eq hTb (Ne.symm hyT.2.1) (Ne.symm hzT.2.1) hyz (by rw [← hEbIns, hEbEq])
      simpa [isDirTriangle_comap_iff, he1, he4, he5] using h
    have h3' : IsDirTriangle (D.comap e) 2 3 5 ∨ IsDirTriangle (D.comap e) 2 5 3 := by
      have h := isDirTriangle_of_vertexSet_eq hTc (Ne.symm hxT.2.2) (Ne.symm hzT.2.2) hxz (by rw [← hEcIns, hEcEq])
      simpa [isDirTriangle_comap_iff, he2, he3, he5] using h
    exact checkConfig_sound hori' hint' hno2' h0' h1' h2' h3' certConfigC_ok
  · by_cases hxy : x = y
    · subst hxy
      by_cases hxz : x = z
      · -- Config_B1: (0,1,2), (0,3,4), (1,3,4), (2,3,4)
        subst hxz
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huT hxT
        let v : Fin 5 → Fin 7 := ![a, b, c, u, x]
        have hv_inj : Function.Injective v :=
          injective_vec5 hab hac (Ne.symm huT.1) (Ne.symm hxT.1)
            hbc (Ne.symm huT.2.1) (Ne.symm hxT.2.1)
            (Ne.symm huT.2.2) (Ne.symm hxT.2.2) hux
        obtain ⟨e, he⟩ := exists_perm_fin7_of_inj (by omega) v hv_inj
        have he0 : e 0 = a := by simpa [v] using he 0 (by decide)
        have he1 : e 1 = b := by simpa [v] using he 1 (by decide)
        have he2 : e 2 = c := by simpa [v] using he 2 (by decide)
        have he3 : e 3 = u := by simpa [v] using he 3 (by decide)
        have he4 : e 4 = x := by simpa [v] using he 4 (by decide)
        obtain ⟨hori', hint', hno2'⟩ := transport_hyp e
        have h0' : IsDirTriangle (D.comap e) 0 1 2 :=
          (isDirTriangle_comap_iff e).mpr (by rw [he0, he1, he2]; exact hT)
        have h1' : IsDirTriangle (D.comap e) 0 3 4 ∨ IsDirTriangle (D.comap e) 0 4 3 := by
          have h := isDirTriangle_of_vertexSet_eq hTa (Ne.symm huT.1) (Ne.symm hxT.1) hux (by rw [← hEaIns, hEaEq])
          simpa [isDirTriangle_comap_iff, he0, he3, he4] using h
        have h2' : IsDirTriangle (D.comap e) 1 3 4 ∨ IsDirTriangle (D.comap e) 1 4 3 := by
          have h := isDirTriangle_of_vertexSet_eq hTb (Ne.symm huT.2.1) (Ne.symm hxT.2.1) hux (by rw [← hEbIns, hEbEq])
          simpa [isDirTriangle_comap_iff, he1, he3, he4] using h
        have h3' : IsDirTriangle (D.comap e) 2 3 4 ∨ IsDirTriangle (D.comap e) 2 4 3 := by
          have h := isDirTriangle_of_vertexSet_eq hTc (Ne.symm huT.2.2) (Ne.symm hxT.2.2) hux (by rw [← hEcIns, hEcEq])
          simpa [isDirTriangle_comap_iff, he2, he3, he4] using h
        exact checkConfig_sound hori' hint' hno2' h0' h1' h2' h3' certConfigB1_ok
      · -- Config_B2 directly (x = y ≠ z)
        exact kill_B2 hT hTa (by rw [← hEaIns, hEaEq]) hTb (by rw [← hEbIns, hEbEq])
          hTc (by rw [← hEcIns, hEcEq]) huT hxT hzT hux huz hxz
    · by_cases hxz : x = z
      · -- Config_B2 via cyclic rotation (c, a, b)
        subst hxz
        exact kill_B2 hTc_rot hTc (by rw [← hEcIns, hEcEq]) hTa (by rw [← hEaIns, hEaEq])
          hTb (by rw [← hEbIns, hEbEq])
          (by rw [triple_rot2]; exact huT)
          (by rw [triple_rot2]; exact hxT)
          (by rw [triple_rot2]; exact hyT) hux huy hxy
      · by_cases hyz : y = z
        · -- Config_B2 via cyclic rotation (b, c, a)
          subst hyz
          exact kill_B2 hTb_rot hTb (by rw [← hEbIns, hEbEq]) hTc (by rw [← hEcIns, hEcEq])
            hTa (by rw [← hEaIns, hEaEq])
            (by rw [triple_rot1]; exact huT)
            (by rw [triple_rot1]; exact hyT)
            (by rw [triple_rot1]; exact hxT) huy hux (Ne.symm hxy)
        · -- Config_A: (0,1,2), (0,3,4), (1,3,5), (2,3,6)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huT hxT hyT hzT
          let v : Fin 7 → Fin 7 := ![a, b, c, u, x, y, z]
          have hv_inj : Function.Injective v :=
            injective_vec7 hab hac (Ne.symm huT.1) (Ne.symm hxT.1) (Ne.symm hyT.1) (Ne.symm hzT.1)
              hbc (Ne.symm huT.2.1) (Ne.symm hxT.2.1) (Ne.symm hyT.2.1) (Ne.symm hzT.2.1)
              (Ne.symm huT.2.2) (Ne.symm hxT.2.2) (Ne.symm hyT.2.2) (Ne.symm hzT.2.2)
              hux huy huz hxy hxz hyz
          let e : Fin 7 ≃ Fin 7 := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv_inj)
          obtain ⟨hori', hint', hno2'⟩ := transport_hyp e
          have h0' : IsDirTriangle (D.comap e) 0 1 2 :=
            (isDirTriangle_comap_iff e).mpr (by simpa [e, v] using hT)
          have h1' : IsDirTriangle (D.comap e) 0 3 4 ∨ IsDirTriangle (D.comap e) 0 4 3 := by
            have h := isDirTriangle_of_vertexSet_eq hTa (Ne.symm huT.1) (Ne.symm hxT.1) hux (by rw [← hEaIns, hEaEq])
            simpa [isDirTriangle_comap_iff, e, v] using h
          have h2' : IsDirTriangle (D.comap e) 1 3 5 ∨ IsDirTriangle (D.comap e) 1 5 3 := by
            have h := isDirTriangle_of_vertexSet_eq hTb (Ne.symm huT.2.1) (Ne.symm hyT.2.1) huy (by rw [← hEbIns, hEbEq])
            simpa [isDirTriangle_comap_iff, e, v] using h
          have h3' : IsDirTriangle (D.comap e) 2 3 6 ∨ IsDirTriangle (D.comap e) 2 6 3 := by
            have h := isDirTriangle_of_vertexSet_eq hTc (Ne.symm huT.2.2) (Ne.symm hzT.2.2) huz (by rw [← hEcIns, hEcEq])
            simpa [isDirTriangle_comap_iff, e, v] using h
          exact checkConfig_sound hori' hint' hno2' h0' h1' h2' h3' certConfigA_ok

end Fin7Certificate

/-! ## Section 3: Universal Two-Vertex Triangle Transversal Theorem (All Orders) -/

section UniversalTransversal

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `3`-uniform hypergraph of vertex sets of directed triangles of a finite digraph `D`. -/
noncomputable def triangleHypergraph (D : Digraph V) : Finset (Finset V) :=
  Finset.univ.filter fun T => ∃ a b c : V, IsDirTriangle D a b c ∧ T = ({a, b, c} : Finset V)

lemma mem_triangleHypergraph {D : Digraph V} {T : Finset V} :
    T ∈ triangleHypergraph D ↔ ∃ a b c : V, IsDirTriangle D a b c ∧ T = ({a, b, c} : Finset V) := by
  simp [triangleHypergraph]

lemma isThreeUniform_triangleHypergraph (D : Digraph V) :
    IsThreeUniform (triangleHypergraph D) := by
  intro T hT
  obtain ⟨a, b, c, ht, rfl⟩ := mem_triangleHypergraph.mp hT
  rw [Finset.card_insert_of_notMem (by simp [ht.1, ht.2.2.1.symm]), Finset.card_pair ht.2.1]

lemma isIntersecting_triangleHypergraph_of_intersecting {D : Digraph V}
    (hint : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : V,
      IsDirTriangle D a₁ b₁ c₁ → IsDirTriangle D a₂ b₂ c₂ →
      ¬ Disjoint ({a₁, b₁, c₁} : Finset V) {a₂, b₂, c₂}) :
    IsIntersecting (triangleHypergraph D) := by
  intro T₁ hT₁ T₂ hT₂
  obtain ⟨a₁, b₁, c₁, ht₁, rfl⟩ := mem_triangleHypergraph.mp hT₁
  obtain ⟨a₂, b₂, c₂, ht₂, rfl⟩ := mem_triangleHypergraph.mp hT₂
  exact hint a₁ b₁ c₁ a₂ b₂ c₂ ht₁ ht₂

/-- **Universal Two-Vertex Triangle Transversal Theorem (`Finset` form, all finite orders):**
Every finite loopless oriented digraph `D` whose directed triangles are pairwise intersecting
admits a vertex subset `S` of cardinality at most `2` hitting every directed triangle of `D`. -/
theorem exists_finset_card_le_two_triangle_transversal_of_intersecting
    (D : Digraph V) (hori : D.IsOriented)
    (hint : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : V,
      IsDirTriangle D a₁ b₁ c₁ → IsDirTriangle D a₂ b₂ c₂ →
      ¬ Disjoint ({a₁, b₁, c₁} : Finset V) {a₂, b₂, c₂}) :
    ∃ S : Finset V, S.card ≤ 2 ∧
      ∀ a b c : V, IsDirTriangle D a b c → a ∈ S ∨ b ∈ S ∨ c ∈ S := by
  by_contra hno
  push Not at hno
  have hno2 : HasNoTwoTransversal (triangleHypergraph D) := by
    intro S hS
    obtain ⟨a, b, c, ht, ha, hb, hc⟩ := hno S hS
    refine ⟨{a, b, c}, mem_triangleHypergraph.mpr ⟨a, b, c, ht, rfl⟩, ?_⟩
    rw [Finset.disjoint_left]
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  obtain ⟨H₀, hH₀sub, _, hH₀no2, hScard⟩ :=
    intersecting_threeUniform_tau_three_kernel_le_seven
      (isThreeUniform_triangleHypergraph D)
      (isIntersecting_triangleHypergraph_of_intersecting hint) hno2
  let S : Finset V := H₀.biUnion id
  let eS : S ≃ Fin S.card := S.equivFin
  -- Embed `D[S]` into `Fin 7` by padding indices `≥ S.card` as isolated vertices
  let D₇ : Digraph (Fin 7) :=
    { adj := fun i j =>
        ∃ (hi : i.val < S.card) (hj : j.val < S.card),
          D.adj (eS.symm ⟨i.val, hi⟩).1 (eS.symm ⟨j.val, hj⟩).1
      loopless := fun i ⟨hi, _, hadj⟩ => D.loopless _ hadj }
  have hori₇ : D₇.IsOriented := by
    intro i j ⟨hi, hj, hij⟩ ⟨_, _, hji⟩
    exact hori _ _ hij hji
  have hint₇ : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin 7,
      IsDirTriangle D₇ a₁ b₁ c₁ → IsDirTriangle D₇ a₂ b₂ c₂ →
      ¬ Disjoint ({a₁, b₁, c₁} : Finset (Fin 7)) {a₂, b₂, c₂} := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ ht1 ht2 hdisj
    obtain ⟨ha1, hb1, hab1⟩ := ht1.2.2.2.1
    obtain ⟨_, hc1, hbc1⟩ := ht1.2.2.2.2.1
    obtain ⟨_, _, hca1⟩ := ht1.2.2.2.2.2
    obtain ⟨ha2, hb2, hab2⟩ := ht2.2.2.2.1
    obtain ⟨_, hc2, hbc2⟩ := ht2.2.2.2.2.1
    obtain ⟨_, _, hca2⟩ := ht2.2.2.2.2.2
    have hD1 : IsDirTriangle D (eS.symm ⟨a₁.val, ha1⟩).1
        (eS.symm ⟨b₁.val, hb1⟩).1 (eS.symm ⟨c₁.val, hc1⟩).1 :=
      isDirTriangle_of_adj hab1 hbc1 hca1
    have hD2 : IsDirTriangle D (eS.symm ⟨a₂.val, ha2⟩).1
        (eS.symm ⟨b₂.val, hb2⟩).1 (eS.symm ⟨c₂.val, hc2⟩).1 :=
      isDirTriangle_of_adj hab2 hbc2 hca2
    apply hint _ _ _ _ _ _ hD1 hD2
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have inj_eq : ∀ {i j : Fin 7} (hi : i.val < S.card) (hj : j.val < S.card),
        (eS.symm ⟨i.val, hi⟩).1 = (eS.symm ⟨j.val, hj⟩).1 → i = j := by
      intro i j hi hj hEq
      have hsub := eS.symm.injective (Subtype.ext hEq)
      exact Fin.ext (congrArg (Fin.val : Fin S.card → ℕ) hsub)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    have hd := Finset.disjoint_left.mp hdisj
    rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h | h
    · exact hd (a := a₁) (by simp) (by rw [inj_eq ha1 ha2 h]; simp)
    · exact hd (a := a₁) (by simp) (by rw [inj_eq ha1 hb2 h]; simp)
    · exact hd (a := a₁) (by simp) (by rw [inj_eq ha1 hc2 h]; simp)
    · exact hd (a := b₁) (by simp) (by rw [inj_eq hb1 ha2 h]; simp)
    · exact hd (a := b₁) (by simp) (by rw [inj_eq hb1 hb2 h]; simp)
    · exact hd (a := b₁) (by simp) (by rw [inj_eq hb1 hc2 h]; simp)
    · exact hd (a := c₁) (by simp) (by rw [inj_eq hc1 ha2 h]; simp)
    · exact hd (a := c₁) (by simp) (by rw [inj_eq hc1 hb2 h]; simp)
    · exact hd (a := c₁) (by simp) (by rw [inj_eq hc1 hc2 h]; simp)
  have hno2₇ : ∀ x y : Fin 7, ∃ a b c : Fin 7,
      IsDirTriangle D₇ a b c ∧
      a ∉ ({x, y} : Finset (Fin 7)) ∧
      b ∉ ({x, y} : Finset (Fin 7)) ∧
      c ∉ ({x, y} : Finset (Fin 7)) := by
    intro x y
    let optV : Fin 7 → Finset V := fun i =>
      if h : i.val < S.card then {(eS.symm ⟨i.val, h⟩).1} else ∅
    let Q : Finset V := optV x ∪ optV y
    have hQcard : Q.card ≤ 2 := by
      have h1 : (optV x).card ≤ 1 := by dsimp [optV]; split_ifs <;> simp
      have h2 : (optV y).card ≤ 1 := by dsimp [optV]; split_ifs <;> simp
      exact (Finset.card_union_le _ _).trans (by omega)
    obtain ⟨T, hTH₀, hTd⟩ := hH₀no2 Q hQcard
    obtain ⟨a, b, c, ht, rfl⟩ := mem_triangleHypergraph.mp (hH₀sub hTH₀)
    have haS : a ∈ S := Finset.mem_biUnion.mpr ⟨{a, b, c}, hTH₀, by simp⟩
    have hbS : b ∈ S := Finset.mem_biUnion.mpr ⟨{a, b, c}, hTH₀, by simp⟩
    have hcS : c ∈ S := Finset.mem_biUnion.mpr ⟨{a, b, c}, hTH₀, by simp⟩
    let ia : Fin 7 := ⟨(eS ⟨a, haS⟩).val, lt_of_lt_of_le (eS ⟨a, haS⟩).isLt hScard⟩
    let ib : Fin 7 := ⟨(eS ⟨b, hbS⟩).val, lt_of_lt_of_le (eS ⟨b, hbS⟩).isLt hScard⟩
    let ic : Fin 7 := ⟨(eS ⟨c, hcS⟩).val, lt_of_lt_of_le (eS ⟨c, hcS⟩).isLt hScard⟩
    have ht₇ : IsDirTriangle D₇ ia ib ic := by
      apply isDirTriangle_of_adj
      · exact ⟨(eS ⟨a, haS⟩).isLt, (eS ⟨b, hbS⟩).isLt, by simpa [ia, ib] using ht.2.2.2.1⟩
      · exact ⟨(eS ⟨b, hbS⟩).isLt, (eS ⟨c, hcS⟩).isLt, by simpa [ib, ic] using ht.2.2.2.2.1⟩
      · exact ⟨(eS ⟨c, hcS⟩).isLt, (eS ⟨a, haS⟩).isLt, by simpa [ic, ia] using ht.2.2.2.2.2⟩
    have not_in_xy : ∀ {v : V} (hvS : v ∈ S), v ∈ ({a, b, c} : Finset V) →
        (⟨(eS ⟨v, hvS⟩).val, lt_of_lt_of_le (eS ⟨v, hvS⟩).isLt hScard⟩ : Fin 7) ∉
          ({x, y} : Finset (Fin 7)) := by
      intro v hvS hvT hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hEq | hEq
      · have hxlt : x.val < S.card := by
          have : x.val = (eS ⟨v, hvS⟩).val := congrArg Fin.val hEq.symm
          rw [this]; exact (eS ⟨v, hvS⟩).isLt
        have hvQ : v ∈ Q := by
          apply Finset.mem_union_left
          simp only [optV, hxlt, ↓reduceDIte, Finset.mem_singleton]
          have hfin : (⟨x.val, hxlt⟩ : Fin S.card) = eS ⟨v, hvS⟩ :=
            Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) hEq.symm)
          rw [hfin, Equiv.symm_apply_apply]
        exact Finset.disjoint_left.mp hTd hvT hvQ
      · have hylt : y.val < S.card := by
          have : y.val = (eS ⟨v, hvS⟩).val := congrArg Fin.val hEq.symm
          rw [this]; exact (eS ⟨v, hvS⟩).isLt
        have hvQ : v ∈ Q := by
          apply Finset.mem_union_right
          simp only [optV, hylt, ↓reduceDIte, Finset.mem_singleton]
          have hfin : (⟨y.val, hylt⟩ : Fin S.card) = eS ⟨v, hvS⟩ :=
            Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) hEq.symm)
          rw [hfin, Equiv.symm_apply_apply]
        exact Finset.disjoint_left.mp hTd hvT hvQ
    exact ⟨ia, ib, ic, ht₇, not_in_xy haS (by simp), not_in_xy hbS (by simp), not_in_xy hcS (by simp)⟩
  exact no_fin7_intersecting_orientation_tau_ge_three D₇ hori₇ hint₇ hno2₇

/-- **Flagship All-`N` Universal Two-Vertex Triangle Transversal Theorem:**
For every finite nonempty loopless oriented digraph `D`, if every two directed triangles of `D`
share at least one vertex, then there exist two vertices `x y : V` hitting every directed triangle
of `D`. -/
theorem exists_two_vertex_triangle_transversal_of_intersecting [Nonempty V]
    (D : Digraph V) (hori : D.IsOriented)
    (hint : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : V,
      IsDirTriangle D a₁ b₁ c₁ → IsDirTriangle D a₂ b₂ c₂ →
      ¬ Disjoint ({a₁, b₁, c₁} : Finset V) {a₂, b₂, c₂}) :
    ∃ x y : V,
      ∀ a b c : V, IsDirTriangle D a b c →
        a ∈ ({x, y} : Finset V) ∨ b ∈ ({x, y} : Finset V) ∨ c ∈ ({x, y} : Finset V) := by
  obtain ⟨S, hScard, hShits⟩ :=
    exists_finset_card_le_two_triangle_transversal_of_intersecting D hori hint
  by_cases h0 : S.card = 0
  · obtain ⟨x₀⟩ := ‹Nonempty V›
    rw [Finset.card_eq_zero.mp h0] at hShits
    refine ⟨x₀, x₀, fun a b c ht => ?_⟩
    rcases hShits a b c ht with h | h | h <;> exact (Finset.notMem_empty _ h).elim
  · by_cases h1 : S.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      refine ⟨x, x, fun a b c ht => ?_⟩
      simpa using hShits a b c ht
    · have h2 : S.card = 2 := by omega
      obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp h2
      exact ⟨x, y, hShits⟩

end UniversalTransversal

/-! ## Section 4: Exact 4-Way Classification at Transversal Number 2 -/

section FourWayClassification

open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- **Exact `4`-Way Classification of Nonempty Cross-Intersecting `2`-Uniform Hypergraphs:**
For any two nonempty `2`-uniform families `Gx, Gy` such that every edge of `Gx` meets every edge of
`Gy`, at least one of the following four structural alternatives holds:
1. *(Shared center)* a single vertex `z` lies in every edge of `Gx ∪ Gy`;
2. *(Singleton side)* `|Gx| = 1` or `|Gy| = 1`;
3. *(`2`-edge star)* up to swapping `Gx` and `Gy`, `Gx = {{a, b}, {a, c}}` for distinct `a, b, c`
   and every edge of `Gy` contains `a` or equals `{b, c}`;
4. *(`≤ 4`-vertex core)* `|V(Gx) ∪ V(Gy)| ≤ 4`. -/
theorem crossIntersecting_twoUniform_four_way_classification
    {Gx Gy : Finset (Finset V)}
    (hGx_ne : Gx.Nonempty) (hGy_ne : Gy.Nonempty)
    (hGx2 : ∀ e ∈ Gx, e.card = 2) (hGy2 : ∀ e ∈ Gy, e.card = 2)
    (hcross : ∀ e₁ ∈ Gx, ∀ e₂ ∈ Gy, ¬ Disjoint e₁ e₂) :
    (∃ z : V, (∀ e ∈ Gx, z ∈ e) ∧ (∀ e ∈ Gy, z ∈ e)) ∨
    (Gx.card = 1 ∨ Gy.card = 1) ∨
    ((∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        Gx = {{a, b}, {a, c}} ∧ ∀ e ∈ Gy, a ∈ e ∨ e = {b, c}) ∨
     (∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        Gy = {{a, b}, {a, c}} ∧ ∀ e ∈ Gx, a ∈ e ∨ e = {b, c})) ∨
    (Gx.biUnion id ∪ Gy.biUnion id).card ≤ 4 := by
  by_cases h1 : ∃ z : V, (∀ e ∈ Gx, z ∈ e) ∧ (∀ e ∈ Gy, z ∈ e)
  · exact Or.inl h1
  by_cases h2 : Gx.card = 1 ∨ Gy.card = 1
  · exact Or.inr (Or.inl h2)
  push Not at h1 h2
  have hGx_ge2 : 2 ≤ Gx.card := by
    have := Finset.card_pos.mpr hGx_ne; omega
  have hGy_ge2 : 2 ≤ Gy.card := by
    have := Finset.card_pos.mpr hGy_ne; omega
  -- Helper when one family is a star
  have star_case : ∀ {P Q : Finset (Finset V)},
      2 ≤ P.card → (∀ e ∈ P, e.card = 2) → (∀ e ∈ Q, e.card = 2) →
      (∀ e₁ ∈ P, ∀ e₂ ∈ Q, ¬ Disjoint e₁ e₂) →
      (∃ a : V, ∀ e ∈ P, a ∈ e) →
      (∀ z : V, (∀ e ∈ P, z ∈ e) → ∃ e ∈ Q, z ∉ e) →
      ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        P = {{a, b}, {a, c}} ∧ ∀ e ∈ Q, a ∈ e ∨ e = {b, c} := by
    intro P Q hP2 hPu hQu hPQ ⟨a, haP⟩ hno_shared
    obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    have extract_other : ∀ {e : Finset V}, e.card = 2 → a ∈ e → ∃ b : V, a ≠ b ∧ e = {a, b} := by
      intro e he2 hae
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hae
      rcases hae with hau | hav
      · exact ⟨v, hau ▸ huv, hau ▸ rfl⟩
      · exact ⟨u, hav ▸ huv.symm, hav ▸ Finset.pair_comm u v⟩
    obtain ⟨b, hab, rfl⟩ := extract_other (hPu e₁ he₁) (haP e₁ he₁)
    obtain ⟨c, hac, rfl⟩ := extract_other (hPu e₂ he₂) (haP e₂ he₂)
    have hbc : b ≠ c := fun h => hne12 (by rw [h])
    obtain ⟨f, hfQ, haf⟩ := hno_shared a haP
    have hbf : b ∈ f := by
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (hPQ _ he₁ f hfQ)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
      rcases hv1 with rfl | rfl
      · exact (haf hv2).elim
      · exact hv2
    have hcf : c ∈ f := by
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (hPQ _ he₂ f hfQ)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
      rcases hv1 with rfl | rfl
      · exact (haf hv2).elim
      · exact hv2
    have hfEq : f = {b, c} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
      · rw [hQu f hfQ, Finset.card_pair hbc]
    refine ⟨a, b, c, hab, hbc, hac.symm, ?_, ?_⟩
    · ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro heP
        obtain ⟨d, had, rfl⟩ := extract_other (hPu e heP) (haP e heP)
        obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (hPQ _ heP f hfQ)
        rw [hfEq] at hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl
        · rcases hv2 with rfl | rfl
          · exact (hab rfl).elim
          · exact (hac rfl).elim
        · rcases hv2 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
      · rintro (rfl | rfl) <;> assumption
    · intro g hgQ
      by_cases hag : a ∈ g
      · exact Or.inl hag
      · right
        have hbg : b ∈ g := by
          obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (hPQ _ he₁ g hgQ)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
          rcases hv1 with rfl | rfl
          · exact (hag hv2).elim
          · exact hv2
        have hcg : c ∈ g := by
          obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (hPQ _ he₂ g hgQ)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
          rcases hv1 with rfl | rfl
          · exact (hag hv2).elim
          · exact hv2
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> assumption
        · rw [hQu g hgQ, Finset.card_pair hbc]
  by_cases hSx : ∃ a : V, ∀ e ∈ Gx, a ∈ e
  · exact Or.inr (Or.inr (Or.inl (Or.inl (star_case hGx_ge2 hGx2 hGy2 hcross hSx h1))))
  by_cases hSy : ∃ a : V, ∀ e ∈ Gy, a ∈ e
  · refine Or.inr (Or.inr (Or.inl (Or.inr (star_case hGy_ge2 hGy2 hGx2
      (fun e₁ h1' e₂ h2' => by rw [disjoint_comm]; exact hcross e₂ h2' e₁ h1') hSy ?_))))
    intro z hz
    by_contra hall
    push Not at hall
    obtain ⟨e, he, hze⟩ := h1 z hall
    exact hze (hz e he)
  -- Neither Gx nor Gy is a star -> Case 4 (|V(Gx) ∪ V(Gy)| ≤ 4)
  right; right; right
  push Not at hSx hSy
  have sub_of_two_disj : ∀ {e₁ e₂ e : Finset V}, e.card = 2 →
      Disjoint e₁ e₂ → ¬ Disjoint e e₁ → ¬ Disjoint e e₂ → e ⊆ e₁ ∪ e₂ := by
    intro e₁ e₂ e he2 hdisj h1' h2'
    obtain ⟨u, hue, hu1⟩ := Finset.not_disjoint_iff.mp h1'
    obtain ⟨v, hve, hv2⟩ := Finset.not_disjoint_iff.mp h2'
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj hu1 (h ▸ hv2)
    have heEq : ({u, v} : Finset V) = e := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      · rw [he2, Finset.card_pair huv]
    rw [← heEq]
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_union_left _ hu1
    · exact Finset.mem_union_right _ hv2
  by_cases hGy_disj : ∃ f₁ ∈ Gy, ∃ f₂ ∈ Gy, Disjoint f₁ f₂
  · -- Gy has two disjoint edges f₁, f₂ -> every edge of Gx sits in f₁ × f₂ -> Gx not a star forces
    -- two disjoint edges e₁, e₂ ∈ Gx with e₁ ∪ e₂ = f₁ ∪ f₂ -> Gy ⊆ f₁ ∪ f₂!
    obtain ⟨f₁, hf₁, f₂, hf₂, hf12⟩ := hGy_disj
    have hGx_sub : ∀ e ∈ Gx, e ⊆ f₁ ∪ f₂ := fun e he =>
      sub_of_two_disj (hGx2 e he) hf12 (hcross e he f₁ hf₁) (hcross e he f₂ hf₂)
    -- Every edge of Gx meets f₁ in 1 vertex and f₂ in 1 vertex; since Gx is not a star,
    -- Gx must contain two disjoint edges e₁, e₂!
    obtain ⟨p, q, hpq, hf1Eq⟩ := Finset.card_eq_two.mp (hGy2 f₁ hf₁)
    obtain ⟨r, s, hrs, hf2Eq⟩ := Finset.card_eq_two.mp (hGy2 f₂ hf₂)
    have hpr : p ≠ r := fun h => Finset.disjoint_left.mp hf12
      (hf1Eq.symm ▸ (by simp : p ∈ ({p, q} : Finset V)))
      (hf2Eq.symm ▸ (by simp [h] : p ∈ ({r, s} : Finset V)))
    have hps : p ≠ s := fun h => Finset.disjoint_left.mp hf12
      (hf1Eq.symm ▸ (by simp : p ∈ ({p, q} : Finset V)))
      (hf2Eq.symm ▸ (by simp [h] : p ∈ ({r, s} : Finset V)))
    have hqr : q ≠ r := fun h => Finset.disjoint_left.mp hf12
      (hf1Eq.symm ▸ (by simp : q ∈ ({p, q} : Finset V)))
      (hf2Eq.symm ▸ (by simp [h] : q ∈ ({r, s} : Finset V)))
    have hqs : q ≠ s := fun h => Finset.disjoint_left.mp hf12
      (hf1Eq.symm ▸ (by simp : q ∈ ({p, q} : Finset V)))
      (hf2Eq.symm ▸ (by simp [h] : q ∈ ({r, s} : Finset V)))
    have hGx_bip : ∀ e ∈ Gx, e = {p, r} ∨ e = {p, s} ∨ e = {q, r} ∨ e = {q, s} := by
      intro e he
      obtain ⟨u, hue, hu1⟩ := Finset.not_disjoint_iff.mp (hcross e he f₁ hf₁)
      obtain ⟨v, hve, hv2⟩ := Finset.not_disjoint_iff.mp (hcross e he f₂ hf₂)
      have huv : u ≠ v := fun h => Finset.disjoint_left.mp hf12 hu1 (h ▸ hv2)
      have heEq : e = {u, v} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        · rw [hGx2 e he, Finset.card_pair huv]
      rw [hf1Eq] at hu1; rw [hf2Eq] at hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv2
      rcases hu1 with rfl | rfl <;> rcases hv2 with rfl | rfl
      · exact Or.inl heEq
      · exact Or.inr (Or.inl heEq)
      · exact Or.inr (Or.inr (Or.inl heEq))
      · exact Or.inr (Or.inr (Or.inr heEq))
    have hGx_disj : ∃ e₁ ∈ Gx, ∃ e₂ ∈ Gx, Disjoint e₁ e₂ := by
      by_contra hnodisj
      push Not at hnodisj
      have hpr_qs : ¬ (({p, r} : Finset V) ∈ Gx ∧ ({q, s} : Finset V) ∈ Gx) := by
        rintro ⟨h1', h2'⟩
        apply hnodisj _ h1' _ h2'
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
        · exact hpq h
        · exact hps h
        · exact hqr.symm h
        · exact hrs h
      have hps_qr : ¬ (({p, s} : Finset V) ∈ Gx ∧ ({q, r} : Finset V) ∈ Gx) := by
        rintro ⟨h1', h2'⟩
        apply hnodisj _ h1' _ h2'
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
        · exact hpq h
        · exact hpr h
        · exact hqs.symm h
        · exact hrs.symm h
      by_cases hprM : ({p, r} : Finset V) ∈ Gx
      · have hqsN : ({q, s} : Finset V) ∉ Gx := fun h => hpr_qs ⟨hprM, h⟩
        by_cases hpsM : ({p, s} : Finset V) ∈ Gx
        · have hqrN : ({q, r} : Finset V) ∉ Gx := fun h => hps_qr ⟨hpsM, h⟩
          obtain ⟨e, he, hpe⟩ := hSx p
          rcases hGx_bip e he with rfl | rfl | rfl | rfl
          · exact hpe (by simp)
          · exact hpe (by simp)
          · exact hqrN he
          · exact hqsN he
        · obtain ⟨e, he, hre⟩ := hSx r
          rcases hGx_bip e he with rfl | rfl | rfl | rfl
          · exact hre (by simp)
          · exact hpsM he
          · exact hre (by simp)
          · exact hqsN he
      · by_cases hpsM : ({p, s} : Finset V) ∈ Gx
        · have hqrN : ({q, r} : Finset V) ∉ Gx := fun h => hps_qr ⟨hpsM, h⟩
          obtain ⟨e, he, hse⟩ := hSx s
          rcases hGx_bip e he with rfl | rfl | rfl | rfl
          · exact hprM he
          · exact hse (by simp)
          · exact hqrN he
          · exact hse (by simp)
        · obtain ⟨e, he, hqe⟩ := hSx q
          rcases hGx_bip e he with rfl | rfl | rfl | rfl
          · exact hprM he
          · exact hpsM he
          · exact hqe (by simp)
          · exact hqe (by simp)
    obtain ⟨e₁, he₁, e₂, he₂, he12⟩ := hGx_disj
    have hGy_sub : ∀ f ∈ Gy, f ⊆ f₁ ∪ f₂ := by
      intro f hf
      have hfsub : f ⊆ e₁ ∪ e₂ :=
        sub_of_two_disj (hGy2 f hf) he12
          (by rw [disjoint_comm]; exact hcross e₁ he₁ f hf)
          (by rw [disjoint_comm]; exact hcross e₂ he₂ f hf)
      exact hfsub.trans (Finset.union_subset (hGx_sub e₁ he₁) (hGx_sub e₂ he₂))
    have hsupp : Gx.biUnion id ∪ Gy.biUnion id ⊆ f₁ ∪ f₂ :=
      Finset.union_subset (Finset.biUnion_subset.mpr hGx_sub) (Finset.biUnion_subset.mpr hGy_sub)
    calc (Gx.biUnion id ∪ Gy.biUnion id).card
        ≤ (f₁ ∪ f₂).card := Finset.card_le_card hsupp
      _ ≤ f₁.card + f₂.card := Finset.card_union_le _ _
      _ = 4 := by rw [hGy2 f₁ hf₁, hGy2 f₂ hf₂]
  · -- Gy is pairwise intersecting and not a star -> Gy contains a triangle {{a, b}, {b, c}, {a, c}}!
    push Not at hGy_disj
    obtain ⟨f₀, hf₀⟩ := hGy_ne
    obtain ⟨a, b, hab, hf₀Eq⟩ := Finset.card_eq_two.mp (hGy2 f₀ hf₀)
    obtain ⟨f₁, hf₁, haf₁⟩ := hSy a
    have hbf₁ : b ∈ f₁ := by
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (hGy_disj f₀ hf₀ f₁ hf₁)
      rw [hf₀Eq] at hv1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
      rcases hv1 with rfl | rfl
      · exact (haf₁ hv2).elim
      · exact hv2
    obtain ⟨c, hbc, hf₁Eq⟩ : ∃ c : V, b ≠ c ∧ f₁ = {b, c} := by
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hGy2 f₁ hf₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbf₁
      rcases hbf₁ with hbu | hbv
      · exact ⟨v, hbu ▸ huv, hbu ▸ rfl⟩
      · exact ⟨u, hbv ▸ huv.symm, hbv ▸ Finset.pair_comm u v⟩
    have hac : a ≠ c := fun h => haf₁ (hf₁Eq ▸ by simp [h])
    obtain ⟨f₂, hf₂, hbf₂⟩ := hSy b
    have haf₂ : a ∈ f₂ := by
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (hGy_disj f₀ hf₀ f₂ hf₂)
      rw [hf₀Eq] at hv1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
      rcases hv1 with rfl | rfl
      · exact hv2
      · exact (hbf₂ hv2).elim
    have hcf₂ : c ∈ f₂ := by
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (hGy_disj f₁ hf₁ f₂ hf₂)
      rw [hf₁Eq] at hv1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
      rcases hv1 with rfl | rfl
      · exact (hbf₂ hv2).elim
      · exact hv2
    have hf₂Eq : f₂ = {a, c} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
      · rw [hGy2 f₂ hf₂, Finset.card_pair hac]
    -- Any 2-set hitting {a,b}, {b,c}, {a,c} lies inside {a, b, c}!
    have hit_tri : ∀ {e : Finset V}, e.card = 2 →
        ¬ Disjoint e {a, b} → ¬ Disjoint e {b, c} → ¬ Disjoint e {a, c} →
        e ⊆ ({a, b, c} : Finset V) := by
      intro e he2 h1' h2' h3'
      by_cases hae : a ∈ e
      · obtain ⟨v, hve, hvbc⟩ := Finset.not_disjoint_iff.mp h2'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvbc
        rcases hvbc with hvb | hvc
        · have hbe : b ∈ e := hvb ▸ hve
          have heq : ({a, b} : Finset V) = e :=
            Finset.eq_of_subset_of_card_le (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption)
              (by rw [he2, Finset.card_pair hab])
          rw [← heq]; intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp
        · have hce : c ∈ e := hvc ▸ hve
          have heq : ({a, c} : Finset V) = e :=
            Finset.eq_of_subset_of_card_le (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption)
              (by rw [he2, Finset.card_pair hac])
          rw [← heq]; intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp
      · have hbe : b ∈ e := by
          obtain ⟨v, hve, hvab⟩ := Finset.not_disjoint_iff.mp h1'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvab
          rcases hvab with rfl | rfl
          · exact (hae hve).elim
          · exact hve
        have hce : c ∈ e := by
          obtain ⟨v, hve, hvac⟩ := Finset.not_disjoint_iff.mp h3'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvac
          rcases hvac with rfl | rfl
          · exact (hae hve).elim
          · exact hve
        have heq : ({b, c} : Finset V) = e :=
          Finset.eq_of_subset_of_card_le (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption)
            (by rw [he2, Finset.card_pair hbc])
        rw [← heq]; intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp
    have hGx_sub : ∀ e ∈ Gx, e ⊆ ({a, b, c} : Finset V) := fun e he =>
      hit_tri (hGx2 e he)
        (hf₀Eq ▸ hcross e he f₀ hf₀)
        (hf₁Eq ▸ hcross e he f₁ hf₁)
        (hf₂Eq ▸ hcross e he f₂ hf₂)
    have hGy_sub : ∀ f ∈ Gy, f ⊆ ({a, b, c} : Finset V) := fun f hf =>
      hit_tri (hGy2 f hf)
        (hf₀Eq ▸ hGy_disj f hf f₀ hf₀)
        (hf₁Eq ▸ hGy_disj f hf f₁ hf₁)
        (hf₂Eq ▸ hGy_disj f hf f₂ hf₂)
    have hsupp : Gx.biUnion id ∪ Gy.biUnion id ⊆ {a, b, c} :=
      Finset.union_subset (Finset.biUnion_subset.mpr hGx_sub) (Finset.biUnion_subset.mpr hGy_sub)
    calc (Gx.biUnion id ∪ Gy.biUnion id).card
        ≤ ({a, b, c} : Finset V).card := Finset.card_le_card hsupp
      _ ≤ 3 := by
        have h1' := Finset.card_insert_le a ({b, c} : Finset V)
        have h2' := Finset.card_le_two (a := b) (b := c)
        omega
      _ ≤ 4 := by omega

section DigraphClassification

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed-triangle vertex sets of `D` avoiding vertex `w`. -/
noncomputable def avoidingTriangleSets (D : Digraph V) (w : V) : Finset (Finset V) :=
  (triangleHypergraph D).filter fun T => w ∉ T

/-- Link `2`-graph of directed triangles of `D` incident to `x` and avoiding `y`:
`{T \ {x} | T ∈ triangleHypergraph D, y ∉ T}`. -/
noncomputable def linkGraph (D : Digraph V) (x y : V) : Finset (Finset V) :=
  (avoidingTriangleSets D y).image fun T => T.erase x

/-- **Exact `4`-Way Classification of `ν_Δ = 1, τ_Δ = 2` Orientations:**
Let `D` be a finite loopless oriented digraph whose directed triangles are pairwise intersecting,
with a `2`-vertex transversal `{x, y}` whose avoiding triangle families `Tx = avoidingTriangleSets D y`
and `Ty = avoidingTriangleSets D x` are both nonempty. Then at least one of the four exact
structural alternatives holds:
1. *(Shared third center)* `∃ z ∉ {x, y}` such that every directed triangle of `D` meets
   `{x, y, z}` in at least `2` vertices;
2. *(Singleton side)* `|Tx| = 1` or `|Ty| = 1`;
3. *(`2`-edge star)* up to swapping `x` and `y`, `linkGraph D x y = {{a, b}, {a, c}}` for distinct
   `a, b, c` and every edge of `linkGraph D y x` contains `a` or equals `{b, c}`;
4. *(`≤ 4`-vertex core)* `|V(linkGraph D x y) ∪ V(linkGraph D y x)| ≤ 4` (so every avoiding
   triangle lies inside a `6`-vertex core `{x, y} ∪ W` with `|W| ≤ 4`). -/
theorem intersecting_tau_two_four_way_classification
    (D : Digraph V)
    (hint : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : V,
      IsDirTriangle D a₁ b₁ c₁ → IsDirTriangle D a₂ b₂ c₂ →
      ¬ Disjoint ({a₁, b₁, c₁} : Finset V) {a₂, b₂, c₂})
    {x y : V}
    (hhit : ∀ a b c : V, IsDirTriangle D a b c →
      a ∈ ({x, y} : Finset V) ∨ b ∈ ({x, y} : Finset V) ∨ c ∈ ({x, y} : Finset V))
    (hTx_ne : (avoidingTriangleSets D y).Nonempty)
    (hTy_ne : (avoidingTriangleSets D x).Nonempty) :
    (∃ z : V, z ∉ ({x, y} : Finset V) ∧
      ∀ a b c : V, IsDirTriangle D a b c → 2 ≤ (({a, b, c} : Finset V) ∩ {x, y, z}).card) ∨
    ((avoidingTriangleSets D y).card = 1 ∨ (avoidingTriangleSets D x).card = 1) ∨
    ((∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        linkGraph D x y = {{a, b}, {a, c}} ∧
        ∀ e ∈ linkGraph D y x, a ∈ e ∨ e = {b, c}) ∨
     (∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        linkGraph D y x = {{a, b}, {a, c}} ∧
        ∀ e ∈ linkGraph D x y, a ∈ e ∨ e = {b, c})) ∨
    (((linkGraph D x y).biUnion id ∪ (linkGraph D y x).biUnion id).card ≤ 4 ∧
      ∀ T ∈ avoidingTriangleSets D y ∪ avoidingTriangleSets D x,
        T ⊆ ({x, y} : Finset V) ∪ ((linkGraph D x y).biUnion id ∪ (linkGraph D y x).biUnion id)) := by
  have hit_T : ∀ T ∈ triangleHypergraph D, x ∈ T ∨ y ∈ T := by
    intro T hT
    obtain ⟨a, b, c, ht, rfl⟩ := mem_triangleHypergraph.mp hT
    rcases hhit a b c ht with h | h | h <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at h;
       rcases h with rfl | rfl)
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  have hTx_has_x : ∀ T ∈ avoidingTriangleSets D y, x ∈ T := by
    intro T hT
    obtain ⟨hTH, hyT⟩ := Finset.mem_filter.mp hT
    exact (hit_T T hTH).resolve_right hyT
  have hTy_has_y : ∀ T ∈ avoidingTriangleSets D x, y ∈ T := by
    intro T hT
    obtain ⟨hTH, hxT⟩ := Finset.mem_filter.mp hT
    exact (hit_T T hTH).resolve_left hxT
  have hxy : x ≠ y := by
    obtain ⟨T, hT⟩ := hTx_ne
    intro hEq
    exact (Finset.mem_filter.mp hT).2 (hEq ▸ hTx_has_x T hT)
  have hGx_ne : (linkGraph D x y).Nonempty := hTx_ne.image _
  have hGy_ne : (linkGraph D y x).Nonempty := hTy_ne.image _
  have hGx2 : ∀ e ∈ linkGraph D x y, e.card = 2 := by
    intro e he
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_erase_of_mem (hTx_has_x T hT),
      isThreeUniform_triangleHypergraph D T (Finset.mem_filter.mp hT).1]
  have hGy2 : ∀ e ∈ linkGraph D y x, e.card = 2 := by
    intro e he
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_erase_of_mem (hTy_has_y T hT),
      isThreeUniform_triangleHypergraph D T (Finset.mem_filter.mp hT).1]
  have hGx_card : (linkGraph D x y).card = (avoidingTriangleSets D y).card := by
    apply Finset.card_image_of_injOn
    intro T₁ hT₁ T₂ hT₂ hEq
    dsimp only at hEq
    have h1 := Finset.insert_erase (hTx_has_x T₁ hT₁)
    have h2 := Finset.insert_erase (hTx_has_x T₂ hT₂)
    rw [← h1, ← h2, hEq]
  have hGy_card : (linkGraph D y x).card = (avoidingTriangleSets D x).card := by
    apply Finset.card_image_of_injOn
    intro T₁ hT₁ T₂ hT₂ hEq
    dsimp only at hEq
    have h1 := Finset.insert_erase (hTy_has_y T₁ hT₁)
    have h2 := Finset.insert_erase (hTy_has_y T₂ hT₂)
    rw [← h1, ← h2, hEq]
  have hcross : ∀ e₁ ∈ linkGraph D x y, ∀ e₂ ∈ linkGraph D y x, ¬ Disjoint e₁ e₂ := by
    intro e₁ he₁ e₂ he₂ hdisj
    obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp he₂
    have h1 := Finset.mem_filter.mp hT₁
    have h2 := Finset.mem_filter.mp hT₂
    apply isIntersecting_triangleHypergraph_of_intersecting hint T₁ h1.1 T₂ h2.1
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hvx : v ≠ x := fun h => h2.2 (h ▸ hv2)
    have hvy : v ≠ y := fun h => h1.2 (h ▸ hv1)
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_erase.mpr ⟨hvx, hv1⟩) (Finset.mem_erase.mpr ⟨hvy, hv2⟩)
  rcases crossIntersecting_twoUniform_four_way_classification
      hGx_ne hGy_ne hGx2 hGy2 hcross with h1 | h2 | h3 | h4
  · left
    obtain ⟨z, hzGx, hzGy⟩ := h1
    obtain ⟨e₀, he₀⟩ := hGx_ne
    obtain ⟨T₀, hT₀, rfl⟩ := Finset.mem_image.mp he₀
    have hz_in_e0 : z ∈ T₀.erase x := hzGx _ (Finset.mem_image_of_mem _ hT₀)
    have hzx : z ≠ x := (Finset.mem_erase.mp hz_in_e0).1
    have hzy : z ≠ y := fun h => (Finset.mem_filter.mp hT₀).2 (h ▸ (Finset.mem_erase.mp hz_in_e0).2)
    refine ⟨z, by simp [hzx, hzy], fun a b c ht => ?_⟩
    let T : Finset V := {a, b, c}
    have hTH : T ∈ triangleHypergraph D := mem_triangleHypergraph.mpr ⟨a, b, c, ht, rfl⟩
    by_cases hxT : x ∈ T
    · by_cases hyT : y ∈ T
      · have hsub : ({x, y} : Finset V) ⊆ T ∩ {x, y, z} := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hxT, by simp⟩
          · exact Finset.mem_inter.mpr ⟨hyT, by simp⟩
        calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy).symm
          _ ≤ (T ∩ {x, y, z}).card := Finset.card_le_card hsub
      · have hT_av : T ∈ avoidingTriangleSets D y := Finset.mem_filter.mpr ⟨hTH, hyT⟩
        have hzT : z ∈ T := (Finset.mem_erase.mp (hzGx _ (Finset.mem_image_of_mem _ hT_av))).2
        have hsub : ({x, z} : Finset V) ⊆ T ∩ {x, y, z} := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hxT, by simp⟩
          · exact Finset.mem_inter.mpr ⟨hzT, by simp⟩
        calc 2 = ({x, z} : Finset V).card := (Finset.card_pair hzx.symm).symm
          _ ≤ (T ∩ {x, y, z}).card := Finset.card_le_card hsub
    · have hyT : y ∈ T := (hit_T T hTH).resolve_left hxT
      have hT_av : T ∈ avoidingTriangleSets D x := Finset.mem_filter.mpr ⟨hTH, hxT⟩
      have hzT : z ∈ T := (Finset.mem_erase.mp (hzGy _ (Finset.mem_image_of_mem _ hT_av))).2
      have hsub : ({y, z} : Finset V) ⊆ T ∩ {x, y, z} := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hyT, by simp⟩
        · exact Finset.mem_inter.mpr ⟨hzT, by simp⟩
      calc 2 = ({y, z} : Finset V).card := (Finset.card_pair hzy.symm).symm
        _ ≤ (T ∩ {x, y, z}).card := Finset.card_le_card hsub
  · right; left
    rw [← hGx_card, ← hGy_card]
    exact h2
  · exact Or.inr (Or.inr (Or.inl h3))
  · right; right; right
    refine ⟨h4, fun T hT v hv => ?_⟩
    rcases Finset.mem_union.mp hT with hTx | hTy
    · by_cases hvx : v = x
      · subst hvx; exact Finset.mem_union_left _ (by simp)
      · apply Finset.mem_union_right
        apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨T.erase x, Finset.mem_image_of_mem _ hTx,
          Finset.mem_erase.mpr ⟨hvx, hv⟩⟩
    · by_cases hvy : v = y
      · subst hvy; exact Finset.mem_union_left _ (by simp)
      · apply Finset.mem_union_right
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨T.erase y, Finset.mem_image_of_mem _ hTy,
          Finset.mem_erase.mpr ⟨hvy, hv⟩⟩

end DigraphClassification

end FourWayClassification

/-! ## Section 5: Paley-7 Fano-Subfamily Sharpness Control -/

section Paley7Control

/-- The `7`-vertex Paley tournament `QR_7`: `u → v` iff `v - u ∈ {1, 2, 4} (mod 7)`. -/
def paley7 : Digraph (Fin 7) where
  adj u v :=
    let d := (v.val + 7 - u.val) % 7
    d = 1 ∨ d = 2 ∨ d = 4
  loopless v := by
    simp

/-- The `7`-triangle Fano plane subfamily `{{i, i + 1, i + 3} | i ∈ Fin 7}` inside `paley7`. -/
def fanoSubfamily : Finset (Finset (Fin 7)) :=
  Finset.univ.image fun i : Fin 7 => ({i, i + 1, i + 3} : Finset (Fin 7))

private lemma paley7_isOriented : paley7.IsOriented := by
  unfold Digraph.IsOriented paley7
  decide +kernel

private lemma paley7_fano_directed (i : Fin 7) :
    IsDirTriangle paley7 i (i + 1) (i + 3) := by
  unfold IsDirTriangle paley7
  revert i
  decide +kernel

private lemma fanoSubfamily_card : fanoSubfamily.card = 7 := by
  decide +kernel

private lemma fanoSubfamily_threeUniform : IsThreeUniform fanoSubfamily := by
  unfold IsThreeUniform
  decide +kernel

private lemma fanoSubfamily_intersecting : IsIntersecting fanoSubfamily := by
  intro T₁ hT₁ T₂ hT₂
  rw [Finset.not_disjoint_iff]
  revert T₁ hT₁ T₂ hT₂
  decide +kernel

private lemma fanoSubfamily_noTwoTransversal : HasNoTwoTransversal fanoSubfamily := by
  rw [hasNoTwoTransversal_iff_nonempty_forall_pair]
  refine ⟨⟨{0, 1, 3}, by decide +kernel⟩, ?_⟩
  decide +kernel

private lemma paley7_disjoint_witness :
    IsDirTriangle paley7 0 1 3 ∧
    IsDirTriangle paley7 2 4 5 ∧
    Disjoint ({0, 1, 3} : Finset (Fin 7)) {2, 4, 5} := by
  unfold IsDirTriangle paley7
  rw [Finset.disjoint_left]
  decide +kernel

/-- **Sharpness Control (`paley7` Fano Subfamily):**
The `7`-vertex Paley tournament `paley7` is oriented and embeds the `7`-triangle Fano plane
`fanoSubfamily` (a `3`-uniform intersecting subfamily with transversal number `3`), while ambient
`paley7` contains the two vertex-disjoint directed triangles `(0, 1, 3)` and `(2, 4, 5)`. Thus
ambient pairwise intersection of *all* directed triangles is strictly required in
`exists_two_vertex_triangle_transversal_of_intersecting`. -/
theorem paley7_fano_subfamily_control :
    paley7.IsOriented ∧
    fanoSubfamily ⊆ triangleHypergraph paley7 ∧
    fanoSubfamily.card = 7 ∧
    IsThreeUniform fanoSubfamily ∧
    IsIntersecting fanoSubfamily ∧
    HasNoTwoTransversal fanoSubfamily ∧
    IsDirTriangle paley7 0 1 3 ∧
    IsDirTriangle paley7 2 4 5 ∧
    Disjoint ({0, 1, 3} : Finset (Fin 7)) {2, 4, 5} := by
  refine ⟨paley7_isOriented, ?_, fanoSubfamily_card, fanoSubfamily_threeUniform,
    fanoSubfamily_intersecting, fanoSubfamily_noTwoTransversal,
    paley7_disjoint_witness.1, paley7_disjoint_witness.2.1, paley7_disjoint_witness.2.2⟩
  intro T hT
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT
  exact mem_triangleHypergraph.mpr ⟨i, i + 1, i + 3, paley7_fano_directed i, rfl⟩

end Paley7Control

end DATG.Core.IntersectingTriangles
