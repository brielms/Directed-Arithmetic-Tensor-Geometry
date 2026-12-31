/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.SPaths
import DATG.Core.RepairSampling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# DATG.Core.DirectedOriginSeparation — Degree-Bounded Linkage, Origin-Bounding Separation,
# Acyclic Dual-Rule Two-Paths, Out-Regular Lift, & Concave Row Potential

Pure, maximum-generality directed-graph linkage, vertex separation, acyclic two-path exchange,
order-increasing out-regular lifting, and concave out-neighborhood row-potential engine for
Directed Arithmetic Tensor Geometry (DATG).

## Scholarly Attribution

- **Jiangdong Ai and Xiangjie Yi** (`arXiv:2612.36586v1`, Dec 2026):
  - Lemma 2.1(b) (fan form of directed vertex Menger's theorem): `directed_menger_fan`.
  - Lemma 2.2 (degree-bounded Menger linkage with a sparse incidence relation):
    `menger_degree_bounded_linkage`.
  - Lemma 2.3 (reachability specialization under bounded induced minimum out-degree):
    `menger_reachability_linkage`.
  - Lemma 2.4(a)–(c) (reciprocal-pair cycle closing, miss-bound covering, half-degree covering):
    `reciprocal_pair_cycles`, `pair_matching_of_miss_bound`, `reciprocal_pair_cover_miss_bound`,
    `pair_matching_of_half_deg`, `reciprocal_pair_cover_half_deg`.
  - Lemmas 6.1(a)–(f), 6.2, 6.3, and the harmonic-induction skeleton of Proposition 6.5
    (concave regularized out-neighborhood row potential, KKT optimality, strong curvature, and
    subset/cycle-deletion drop control): `row_potential_basic`, `row_potential_strong_convexity`,
    `row_potential_subset_delete_bound`, `row_potential_cycle_delete_bound`,
    `row_potential_harmonic_induction`.
  - Lemma 9.1 (origin-bounding separation via fans, greedy random root subsets, separators, and
    maximal one-root cycle cleanup): `origin_separation_lemma`, `origin_separation_lemma_log`.
  - Lemma 13.3 (acyclic dual-rule vertex-disjoint two-path exchange):
    `acyclic_dual_rule_two_paths`.
- **Jørgen Bang-Jensen, Guanghui Wang, and Yun Wang** (`arXiv:2610.11517v1`, Oct 2026):
  - Lemma 3.5 (order-increasing operation preserving minimum out-degree, out-regularity, strong
    connectivity, orientedness, and cycle-packing number): `expandArc`,
    `expandArc_hasDisjointDirCycles_iff`, `out_regular_lift_equiv`,
    `out_regular_lift_oriented_equiv`, `exists_large_strong_outRegular_counterexample`.

All theorems hold for arbitrary finite loopless digraphs (zero asymptotic threshold assumptions).
-/

namespace DATG.Core.DirectedOriginSeparation

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.CyclePacking
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Core.RepairSampling

/-! ## Section 1: Walk Helpers, Cycle Rotation & Fan Menger (Ai–Yi Lemma 2.1(b)) -/

section WalkAndFanHelpers

variable {V W : Type*}

lemma isDirWalk_iff_isWalk (D : Digraph V) : ∀ {p : List V}, IsDirWalk D p ↔ IsWalk D p
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | _ :: _ :: _ => and_congr_right fun _ => isDirWalk_iff_isWalk D

lemma isDirCycle_iff_isDirectedCycle (D : Digraph V) (c : List V) :
    IsDirCycle D c ↔ IsDirectedCycle D c := by
  simp only [IsDirCycle, IsDirectedCycle, isDirWalk_iff_isWalk]

lemma isWalk_mono' {D₁ D₂ : Digraph V} (h : ∀ u v, D₁.adj u v → D₂.adj u v)
    {p : List V} (hp : IsWalk D₁ p) : IsWalk D₂ p :=
  (isDirWalk_iff_isWalk D₂).mp (isDirWalk_mono h ((isDirWalk_iff_isWalk D₁).mpr hp))

lemma isWalk_map' {D₁ : Digraph V} {D₂ : Digraph W} (f : V → W)
    (h : ∀ u v, D₁.adj u v → D₂.adj (f u) (f v)) :
    ∀ {p : List V}, IsWalk D₁ p → IsWalk D₂ (p.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, hw => ⟨h _ _ hw.1, isWalk_map' f h hw.2⟩

lemma isWalk_of_tail {D : Digraph V} : ∀ {p : List V}, IsWalk D p → IsWalk D p.tail
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, hw => hw.2

lemma isWalk_of_append_left' {D : Digraph V} {l₁ l₂ : List V} (hw : IsWalk D (l₁ ++ l₂)) :
    IsWalk D l₁ :=
  (isDirWalk_iff_isWalk D).mp (isDirWalk_of_append_left ((isDirWalk_iff_isWalk D).mpr hw))

lemma isWalk_of_append_right' {D : Digraph V} {l₁ l₂ : List V} (hw : IsWalk D (l₁ ++ l₂)) :
    IsWalk D l₂ :=
  (isDirWalk_iff_isWalk D).mp (isDirWalk_of_append_right ((isDirWalk_iff_isWalk D).mpr hw))

lemma isWalk_append_arc' {D : Digraph V} {p q : List V} (hp : p ≠ []) (hq : q ≠ [])
    (hpW : IsWalk D p) (hqW : IsWalk D q) (hadj : D.adj (p.getLast hp) (q.head hq)) :
    IsWalk D (p ++ q) :=
  (isDirWalk_iff_isWalk D).mp
    (isDirWalk_append_arc hp hq ((isDirWalk_iff_isWalk D).mpr hpW)
      ((isDirWalk_iff_isWalk D).mpr hqW) hadj)

lemma isWalk_dropLast_append' {D : Digraph V} {p q : List V} (hp : p ≠ []) (hq : q ≠ [])
    (hpW : IsWalk D p) (hqW : IsWalk D q) (heq : p.getLast hp = q.head hq) :
    IsWalk D (p.dropLast ++ q) :=
  (isDirWalk_iff_isWalk D).mp
    (isDirWalk_dropLast_append hp hq ((isDirWalk_iff_isWalk D).mpr hpW)
      ((isDirWalk_iff_isWalk D).mpr hqW) heq)

lemma isWalk_append_singleton {D : Digraph V} {p : List V} (hp : p ≠ []) {x : V}
    (hpW : IsWalk D p) (hadj : D.adj (p.getLast hp) x) : IsWalk D (p ++ [x]) :=
  isWalk_append_arc' hp (List.cons_ne_nil x []) hpW trivial hadj

lemma isWalk_snoc_adj' {D : Digraph V} :
    ∀ {p : List V} (hp : p ≠ []) {x : V}, IsWalk D (p ++ [x]) → D.adj (p.getLast hp) x
  | [], hp, _, _ => (hp rfl).elim
  | [_], _, _, hwx => hwx.1
  | _ :: b :: r, _, _, hwx => by
    simpa [List.getLast_cons (List.cons_ne_nil b r)] using
      isWalk_snoc_adj' (List.cons_ne_nil b r) hwx.2

lemma isWalk_suffix_from_mem' {D : Digraph V} :
    ∀ {p : List V} (hp : p ≠ []), IsWalk D p → ∀ {x : V}, x ∈ p →
      ∃ p₂ : List V, ∃ hp₂ : p₂ ≠ [], p₂ <:+ p ∧ IsWalk D p₂ ∧ p₂.head hp₂ = x ∧
        p₂.getLast hp₂ = p.getLast hp ∧ ∀ v ∈ p₂, v ∈ p
  | [], hp, _, _, _ => (hp rfl).elim
  | a :: t, _, hw, x, hx => by
    by_cases hax : a = x
    · subst hax
      exact ⟨a :: t, List.cons_ne_nil _ _, ⟨[], rfl⟩, hw, rfl, rfl, fun _ h => h⟩
    · have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      cases t with
      | nil => simp at hxt
      | cons b rest =>
        obtain ⟨p₂, hp₂, hsuff, hp₂w, hp₂h, hp₂l, hp₂sub⟩ :=
          isWalk_suffix_from_mem' (List.cons_ne_nil b rest) hw.2 hxt
        rcases hsuff with ⟨l, hl⟩
        refine ⟨p₂, hp₂, ⟨a :: l, by simp [hl]⟩, hp₂w, hp₂h, ?_,
          fun v hv => List.mem_cons_of_mem a (hp₂sub v hv)⟩
        simpa [List.getLast_cons (List.cons_ne_nil b rest)] using hp₂l

lemma isWalk_prefix_to_mem' {D : Digraph V} :
    ∀ {p : List V} (hp : p ≠ []), IsWalk D p → ∀ {x : V}, x ∈ p →
      ∃ p₁ : List V, ∃ hp₁ : p₁ ≠ [], p₁ <+: p ∧ IsWalk D p₁ ∧ p₁.head hp₁ = p.head hp ∧
        p₁.getLast hp₁ = x ∧ ∀ v ∈ p₁, v ∈ p
  | [], hp, _, _, _ => (hp rfl).elim
  | a :: t, _, hw, x, hx => by
    by_cases hax : a = x
    · subst hax
      exact ⟨[a], List.cons_ne_nil _ _, ⟨t, rfl⟩, trivial, rfl, rfl, fun v hv => by
        simp only [List.mem_singleton] at hv; simp [hv]⟩
    · have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      cases t with
      | nil => simp at hxt
      | cons b rest =>
        obtain ⟨p₁, hp₁, hpref, hp₁w, hp₁h, hp₁l, hp₁sub⟩ :=
          isWalk_prefix_to_mem' (List.cons_ne_nil b rest) hw.2 hxt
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

lemma simplePath_of_walk {D : Digraph V} {p : List V} (hp : p ≠ []) (hw : IsWalk D p) :
    ∃ q : List V, ∃ hq : q ≠ [], q.Nodup ∧ IsWalk D q ∧ q.head hq = p.head hp ∧
      q.getLast hq = p.getLast hp ∧ ∀ v ∈ q, v ∈ p := by
  obtain ⟨q, ⟨hq, hnd, hqW, hqh, hql⟩, hsub⟩ :=
    walk_to_simple_path hp ((isDirWalk_iff_isWalk D).mpr hw)
  exact ⟨q, hq, hnd, (isDirWalk_iff_isWalk D).mp hqW, hqh, hql, hsub⟩

lemma head_dropLast_append' {p q : List V} (hp : p ≠ []) (hq : q ≠ [])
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

lemma mem_dropLast_append_sub {p q : List V} {v : V} (hv : v ∈ p.dropLast ++ q) :
    v ∈ p ∨ v ∈ q := by
  rcases List.mem_append.mp hv with h1 | h2
  · exact Or.inl (List.dropLast_subset _ h1)
  · exact Or.inr h2

/-- Rotate a simple directed cycle `c` so that a specified vertex `x ∈ c` becomes its head. -/
lemma rotate_dirCycle_to_mem {D : Digraph V} {c : List V} (hc : IsDirectedCycle D c)
    {x : V} (hx : x ∈ c) :
    ∃ c' : List V, ∃ hne : c' ≠ [], IsDirectedCycle D c' ∧ c'.head hne = x ∧
      ∀ v : V, v ∈ c' ↔ v ∈ c := by
  rcases hc with ⟨hcne, hcnd, hcw, hclose⟩
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  cases l₁ with
  | nil =>
    exact ⟨x :: l₂, List.cons_ne_nil _ _, ⟨List.cons_ne_nil _ _, hcnd, hcw, hclose⟩, rfl,
      fun _ => by simp⟩
  | cons a r =>
    let c' : List V := (x :: l₂) ++ (a :: r)
    have hc'_ne : c' ≠ [] := by simp [c']
    have hperm : c'.Perm ((a :: r) ++ x :: l₂) := List.perm_append_comm
    have hc'_nd : c'.Nodup := hperm.nodup_iff.mpr hcnd
    have h1 : IsWalk D (x :: l₂) := isWalk_of_append_right' hcw
    have h2 : IsWalk D (a :: r) := isWalk_of_append_left' hcw
    have hlast_eq : ((a :: r) ++ x :: l₂).getLast hcne = (x :: l₂).getLast (List.cons_ne_nil _ _) :=
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
    have hhead_eq : ((a :: r) ++ x :: l₂).head hcne = a := rfl
    have hadj_join : D.adj ((x :: l₂).getLast (List.cons_ne_nil _ _)) a := by
      have hcl : D.adj (((a :: r) ++ x :: l₂).getLast hcne) a := hclose
      rwa [hlast_eq] at hcl
    have hc'_w : IsWalk D c' :=
      isWalk_append_arc' (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h1 h2 hadj_join
    have hc'_head : c'.head hc'_ne = x := rfl
    have hc'_last : c'.getLast hc'_ne = (a :: r).getLast (List.cons_ne_nil _ _) :=
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
    have hadj_close : D.adj (c'.getLast hc'_ne) (c'.head hc'_ne) := by
      rw [hc'_last, hc'_head]
      have hsplit : (a :: r) ++ x :: l₂ = ((a :: r) ++ [x]) ++ l₂ := by simp
      rw [hsplit] at hcw
      exact isWalk_snoc_adj' (List.cons_ne_nil _ _) (isWalk_of_append_left' hcw)
    exact ⟨c', hc'_ne, ⟨hc'_ne, hc'_nd, hc'_w, hadj_close⟩, hc'_head, fun v => hperm.mem_iff⟩

/-- A `(v, B)`-fan of size `ℓ`: `ℓ` simple directed paths from `v` to `B` sharing only `v`. -/
def IsFan [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) (B : Finset V) (ℓ : ℕ)
    (F : Fin ℓ → List V) : Prop :=
  (∀ i : Fin ℓ, IsABPath D {v} B (F i)) ∧
  ∀ i j : Fin ℓ, i ≠ j → ∀ w : V, w ∈ F i → w ∈ F j → w = v

/-- **Fan Form of Directed Vertex Menger's Theorem (Ai–Yi `arXiv:2612.36586v1`, Lemma 2.1(b)):**
If `v ∉ B` and every vertex set `W ⊆ V \ {v}` meeting every simple `({v}, B)`-path has size at
least `ℓ`, then `D` contains a `(v, B)`-fan of size `ℓ`. -/
theorem directed_menger_fan [Fintype V] [DecidableEq V]
    (D : Digraph V) (v : V) (B : Finset V) (hvB : v ∉ B) (ℓ : ℕ)
    (hsep : ∀ W : Finset V, v ∉ W → IsABSeparator D {v} B W → ℓ ≤ W.card) :
    ∃ F : Fin ℓ → List V, IsFan D v B ℓ F := by
  let D' : Digraph (V ⊕ Fin ℓ) :=
    { adj := fun x y => match x, y with
        | Sum.inl a, Sum.inl b => D.adj a b ∧ a ≠ v ∧ b ≠ v
        | Sum.inr _, Sum.inl b => D.adj v b
        | _, Sum.inr _ => False
      loopless := fun x hx => match x with
        | Sum.inl a => D.loopless a hx.1
        | Sum.inr _ => hx }
  let A' : Finset (V ⊕ Fin ℓ) := Finset.univ.image Sum.inr
  let B' : Finset (V ⊕ Fin ℓ) := B.image Sum.inl
  have hsep' : ∀ W' : Finset (V ⊕ Fin ℓ), IsABSeparator D' A' B' W' → ℓ ≤ W'.card := by
    intro W' hW'
    by_contra hlt
    push Not at hlt
    have hex_src : ∃ k : Fin ℓ, Sum.inr k ∉ W' := by
      by_contra hall
      push Not at hall
      have hsub : A' ⊆ W' := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact hall k
      have hcardA : A'.card = ℓ := by
        rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_card hsub
      omega
    obtain ⟨k₀, hk₀⟩ := hex_src
    let W : Finset V := (Finset.univ.filter fun x : V => Sum.inl x ∈ W').erase v
    have hW_card : W.card ≤ W'.card := by
      calc W.card ≤ (Finset.univ.filter fun x : V => Sum.inl x ∈ W').card :=
            Finset.card_erase_le
        _ = ((Finset.univ.filter fun x : V => Sum.inl x ∈ W').image Sum.inl).card :=
            (Finset.card_image_of_injective _ Sum.inl_injective).symm
        _ ≤ W'.card := Finset.card_le_card fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
            exact (Finset.mem_filter.mp ha).2
    have hW_sep : IsABSeparator D {v} B W := by
      rintro p ⟨hpne, hpnd, hpw, hph, hpl⟩
      cases p with
      | nil => exact (hpne rfl).elim
      | cons a t =>
        have hav : a = v := by simpa [List.head_cons, Finset.mem_singleton] using hph
        subst hav
        cases t with
        | nil =>
          simp only [List.getLast_singleton] at hpl
          exact (hvB hpl).elim
        | cons b rest =>
          have hvt : a ∉ b :: rest := (List.nodup_cons.mp hpnd).1
          let p' : List (V ⊕ Fin ℓ) := Sum.inr k₀ :: (b :: rest).map Sum.inl
          have hp'_ne : p' ≠ [] := List.cons_ne_nil _ _
          have hp'_nd : p'.Nodup := by
            refine List.nodup_cons.mpr ⟨?_, (List.nodup_cons.mp hpnd).2.map Sum.inl_injective⟩
            intro hm
            rcases List.mem_map.mp hm with ⟨x, _, hx⟩
            cases hx
          have hp'_w : IsWalk D' p' := by
            refine ⟨hpw.1, ?_⟩
            have hgo : ∀ (l : List V), IsWalk D l → (∀ x ∈ l, x ≠ a) → IsWalk D' (l.map Sum.inl) := by
              intro l
              induction l with
              | nil => intro _ _; trivial
              | cons x xs ih =>
                intro hw hnv
                cases xs with
                | nil => trivial
                | cons y ys =>
                  exact ⟨⟨hw.1, hnv x List.mem_cons_self,
                    hnv y (List.mem_cons_of_mem x List.mem_cons_self)⟩,
                    ih hw.2 (fun z hz => hnv z (List.mem_cons_of_mem x hz))⟩
            exact hgo (b :: rest) hpw.2 (fun x hx hxv => hvt (hxv ▸ hx))
          have hp'_h : p'.head hp'_ne ∈ A' := Finset.mem_image.mpr ⟨k₀, Finset.mem_univ _, rfl⟩
          have hp'_l : p'.getLast hp'_ne ∈ B' := by
            have hgl : p'.getLast hp'_ne = Sum.inl ((b :: rest).getLast (List.cons_ne_nil _ _)) := by
              dsimp only [p']
              rw [List.getLast_cons (by simp), List.getLast_map (by simp)]
            rw [hgl]
            exact Finset.mem_image.mpr ⟨_, by simpa using hpl, rfl⟩
          obtain ⟨z, hzp', hzW'⟩ := hW' p' ⟨hp'_ne, hp'_nd, hp'_w, hp'_h, hp'_l⟩
          rcases List.mem_cons.mp hzp' with rfl | hzt
          · exact (hk₀ hzW').elim
          · rcases List.mem_map.mp hzt with ⟨x, hx, rfl⟩
            have hxv : x ≠ a := fun h => hvt (h ▸ hx)
            exact ⟨x, List.mem_cons_of_mem a hx,
              Finset.mem_erase.mpr ⟨hxv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzW'⟩⟩⟩
    have := hsep W (Finset.notMem_erase v _) hW_sep
    omega
  obtain ⟨L, hLp, hLd⟩ := directed_menger D' A' B' ℓ hsep'
  let proj : V ⊕ Fin ℓ → V := fun x => match x with | Sum.inl a => a | Sum.inr _ => v
  refine ⟨fun i => (L i).map proj, ?_, ?_⟩
  · intro i
    rcases hLp i with ⟨hne, hnd, hw, hh, hl⟩
    cases hLi : L i with
    | nil => exact (hne hLi).elim
    | cons h0 t =>
      simp only [hLi, List.head_cons] at hh
      rcases Finset.mem_image.mp hh with ⟨k, _, hk⟩
      subst hk
      have ht_inl : ∀ z ∈ t, ∃ x : V, z = Sum.inl x ∧ x ≠ v := by
        have hstep : ∀ (u : V ⊕ Fin ℓ) (l : List (V ⊕ Fin ℓ)), IsWalk D' (u :: l) →
            ∀ z ∈ l, ∃ x : V, z = Sum.inl x ∧ x ≠ v := by
          intro u l
          induction l generalizing u with
          | nil => intro _ _ hz; simp at hz
          | cons y ys ih =>
            intro hwy z hz
            have hy : ∃ x : V, y = Sum.inl x ∧ x ≠ v := by
              cases u with
              | inl a =>
                cases y with
                | inl b => exact ⟨b, rfl, hwy.1.2.2⟩
                | inr _ => exact False.elim hwy.1
              | inr _ =>
                cases y with
                | inl b => exact ⟨b, rfl, fun hbv => D.loopless v (by
                    have hvb : D.adj v b := hwy.1
                    rwa [hbv] at hvb)⟩
                | inr _ => exact False.elim hwy.1
            rcases List.mem_cons.mp hz with rfl | hzs
            · exact hy
            · exact ih y hwy.2 z hzs
        exact hstep (Sum.inr k) t (hLi ▸ hw)
      have hp_ne : (Sum.inr k :: t).map proj ≠ [] := List.cons_ne_nil _ _
      have hp_nd : ((Sum.inr k :: t).map proj).Nodup := by
        refine List.nodup_cons.mpr ⟨?_, ?_⟩
        · intro hm
          rcases List.mem_map.mp hm with ⟨z, hz, hzv⟩
          obtain ⟨x, rfl, hxv⟩ := ht_inl z hz
          exact hxv hzv
        · rw [List.nodup_iff_injective_getElem]
          intro ⟨a, ha⟩ ⟨b, hb⟩ hab
          simp only [List.length_map] at ha hb
          simp only [List.getElem_map] at hab
          obtain ⟨xa, hxa, _⟩ := ht_inl t[a] (List.getElem_mem ha)
          obtain ⟨xb, hxb, _⟩ := ht_inl t[b] (List.getElem_mem hb)
          rw [hxa, hxb] at hab
          have hteq : t[a] = t[b] := by rw [hxa, hxb]; exact congrArg Sum.inl hab
          have htnd := (List.nodup_cons.mp (hLi ▸ hnd)).2
          have hfeq := (List.nodup_iff_injective_getElem.mp htnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hteq
          simp only [Fin.mk.injEq] at hfeq
          exact Fin.ext hfeq
      have hp_w : IsWalk D ((Sum.inr k :: t).map proj) := by
        refine isWalk_map' proj ?_ (hLi ▸ hw)
        intro x y hxy
        cases x with
        | inl a =>
          cases y with
          | inl b => exact hxy.1
          | inr _ => exact False.elim hxy
        | inr _ =>
          cases y with
          | inl b => exact hxy
          | inr _ => exact False.elim hxy
      have hp_h : ((Sum.inr k :: t).map proj).head hp_ne ∈ ({v} : Finset V) := by
        simp [proj]
      have hp_l : ((Sum.inr k :: t).map proj).getLast hp_ne ∈ B := by
        have hgl : ((Sum.inr k :: t).map proj).getLast hp_ne = proj ((Sum.inr k :: t).getLast (by simp)) :=
          List.getLast_map (by simp)
        rw [hgl]
        have hl' : (Sum.inr k :: t).getLast (by simp) ∈ B' := by simpa [hLi] using hl
        rcases Finset.mem_image.mp hl' with ⟨b, hb, hbeq⟩
        rw [← hbeq]
        exact hb
      change IsABPath D {v} B ((L i).map proj)
      rw [hLi]
      exact ⟨hp_ne, hp_nd, hp_w, hp_h, hp_l⟩
  · intro i j hij w hwi hwj
    by_contra hwv
    rcases List.mem_map.mp hwi with ⟨zi, hzi, hzwi⟩
    rcases List.mem_map.mp hwj with ⟨zj, hzj, hzwj⟩
    have hzi_eq : zi = Sum.inl w := by
      cases zi with
      | inl a => simp [proj] at hzwi; rw [hzwi]
      | inr _ => simp [proj] at hzwi; exact (hwv hzwi.symm).elim
    have hzj_eq : zj = Sum.inl w := by
      cases zj with
      | inl a => simp [proj] at hzwj; rw [hzwj]
      | inr _ => simp [proj] at hzwj; exact (hwv hzwj.symm).elim
    exact hLd i j hij (Sum.inl w) (hzi_eq ▸ hzi) (hzj_eq ▸ hzj)

end WalkAndFanHelpers

/-! ## Section 2: Degree-Bounded Menger Linkage & Reciprocal-Pair Closing (Ai–Yi Lemmas 2.2–2.4) -/

section LinkageAndReciprocalPairs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Degree-Bounded Menger Linkage (Ai–Yi `arXiv:2612.36586v1`, Lemma 2.2):**
Given disjoint `P, Y ⊆ V`, target set `E ⊆ P ∪ Y`, integers `a, b ≥ 0`, and a relation `R`
between `P` and `Y` in which every `x ∈ Y` is related to at most `b` elements of `P`, if:
(i) every `v ∈ (P ∪ Y) \ E` has strictly more than `a + b` out-neighbors in `Y`, and
(ii) for every `p ∈ P \ E` and `W ⊆ Y`, there is a simple path from `p` with tail in `W` whose
last vertex `w` has at most `a` out-neighbors in `W` and satisfies `R p x` for every out-neighbor
`x ∈ Y \ W` of `w`,
then there exist pairwise vertex-disjoint simple paths `Q p` (`p ∈ P`) starting at `p`, with all
subsequent vertices in `Y` and ending in `E`, and trivial (`Q p = [p]`) for every `p ∈ P ∩ E`. -/
theorem menger_degree_bounded_linkage (D : Digraph V) (P Y E : Finset V)
    (hPY : Disjoint P Y) (_hE : E ⊆ P ∪ Y) (a b : ℕ) (R : V → V → Prop)
    (hrel : ∀ x ∈ Y, (P.filter fun p => R p x).card ≤ b)
    (hdeg : ∀ v ∈ (P ∪ Y) \ E, a + b < (Y.filter fun y => D.adj v y).card)
    (hext : ∀ p ∈ P \ E, ∀ W ⊆ Y,
      ∃ q : List V, ∃ hne : q ≠ [],
        q.Nodup ∧ IsWalk D q ∧ q.head hne = p ∧
        (∀ u ∈ q.tail, u ∈ W) ∧
        (W.filter fun y => D.adj (q.getLast hne) y).card ≤ a ∧
        (∀ x ∈ Y \ W, D.adj (q.getLast hne) x → R p x)) :
    ∃ Q : V → List V,
      (∀ p ∈ P, ∃ hne : Q p ≠ [],
        (Q p).Nodup ∧ IsWalk D (Q p) ∧ (Q p).head hne = p ∧ (Q p).getLast hne ∈ E ∧
        (∀ u ∈ (Q p).tail, u ∈ Y)) ∧
      (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, v ∈ Q p₁ → v ∉ Q p₂) ∧
      (∀ p ∈ P ∩ E, Q p = [p]) := by
  let P' : Finset V := P \ E
  let D' : Digraph V :=
    { adj := fun u v => D.adj u v ∧ u ∈ P' ∪ Y ∧ v ∈ Y
      loopless := fun x h => D.loopless x h.1 }
  have hD'_tail_Y : ∀ {q : List V} (hne : q ≠ []), IsWalk D' q → ∀ u ∈ q.tail, u ∈ Y := by
    intro q
    induction q with
    | nil => intro hne; exact (hne rfl).elim
    | cons x t ih =>
      intro _ hw u hu
      cases t with
      | nil => simp at hu
      | cons y ys =>
        rcases List.mem_cons.mp hu with rfl | hys
        · exact hw.1.2.2
        · exact ih (List.cons_ne_nil y ys) hw.2 u hys
  have hsep : ∀ Z₀ : Finset V, IsABSeparator D' P' (E ∩ Y) Z₀ → P'.card ≤ Z₀.card := by
    intro Z₀ hZ₀
    by_contra hlt
    push Not at hlt
    let Z : Finset V := Z₀ ∩ (P' ∪ Y)
    have hZ_sub : Z ⊆ P' ∪ Y := Finset.inter_subset_right
    have hZ_lt : Z.card < P'.card := lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) hlt
    let P'' : Finset V := P' \ Z
    let W : Finset V := Y \ Z
    have hP'_Z : (Z ∩ P').card + P''.card = P'.card := by
      rw [Finset.inter_comm]
      exact Finset.card_inter_add_card_sdiff P' Z
    have hZ_split : Z.card = (Z ∩ P').card + (Z ∩ Y).card := by
      have hdisj : Disjoint (Z ∩ P') (Z ∩ Y) :=
        (hPY.mono Finset.sdiff_subset (Finset.Subset.refl Y)).mono
          Finset.inter_subset_right Finset.inter_subset_right
      have hunion : Z = (Z ∩ P') ∪ (Z ∩ Y) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        exact ⟨fun hx => by
          rcases Finset.mem_union.mp (hZ_sub hx) with h1 | h2
          · exact Or.inl ⟨hx, h1⟩
          · exact Or.inr ⟨hx, h2⟩,
          fun h => h.elim And.left And.left⟩
      conv_lhs => rw [hunion]
      rw [Finset.card_union_of_disjoint hdisj]
    have hZY_lt_P'' : (Z ∩ Y).card < P''.card := by omega
    have hP''_hit : ∀ p ∈ P'', b + 1 ≤ ((Z ∩ Y).filter fun x => R p x).card := by
      intro p hp
      have hpP' : p ∈ P' := (Finset.mem_sdiff.mp hp).1
      have hpZ : p ∉ Z := (Finset.mem_sdiff.mp hp).2
      have hpE : p ∉ E := (Finset.mem_sdiff.mp hpP').2
      obtain ⟨q, hqne, hqnd, hqw, hqh, hqtail, hqdegW, hqrel⟩ :=
        hext p hpP' W Finset.sdiff_subset
      have hq_in_D' : IsWalk D' q := by
        have hgo : ∀ (l : List V), IsWalk D l → (∀ u ∈ l, u ∈ P' ∪ Y) →
            (∀ u ∈ l.tail, u ∈ Y) → IsWalk D' l := by
          intro l
          induction l with
          | nil => intro _ _ _; trivial
          | cons x t ih =>
            intro hw hall htl
            cases t with
            | nil => trivial
            | cons y ys =>
              exact ⟨⟨hw.1, hall x List.mem_cons_self, htl y List.mem_cons_self⟩,
                ih hw.2 (fun u hu => hall u (List.mem_cons_of_mem x hu))
                  (fun u hu => htl u (List.mem_cons_of_mem y hu))⟩
        refine hgo q hqw ?_ (fun u hu => Finset.sdiff_subset (hqtail u hu))
        intro u hu
        cases q with
        | nil => exact (hqne rfl).elim
        | cons x t =>
          rcases List.mem_cons.mp hu with rfl | ht
          · simp only [List.head_cons] at hqh
            exact Finset.mem_union_left Y (hqh ▸ hpP')
          · exact Finset.mem_union_right P' (Finset.sdiff_subset (hqtail u ht))
      have hq_avoid : ∀ u ∈ q, u ∉ Z₀ := by
        intro u hu huZ₀
        have hu_in : u ∈ P' ∪ Y := by
          cases q with
          | nil => exact (hqne rfl).elim
          | cons x t =>
            rcases List.mem_cons.mp hu with rfl | ht
            · simp only [List.head_cons] at hqh
              exact Finset.mem_union_left Y (hqh ▸ hpP')
            · exact Finset.mem_union_right P' (Finset.sdiff_subset (hqtail u ht))
        have huZ : u ∈ Z := Finset.mem_inter.mpr ⟨huZ₀, hu_in⟩
        cases q with
        | nil => exact (hqne rfl).elim
        | cons x t =>
          rcases List.mem_cons.mp hu with rfl | ht
          · simp only [List.head_cons] at hqh
            exact hpZ (hqh ▸ huZ)
          · exact (Finset.mem_sdiff.mp (hqtail u ht)).2 huZ
      set w := q.getLast hqne
      have hw_not_E : w ∉ E := by
        intro hwE
        have hwp : w ≠ p := fun h => hpE (h ▸ hwE)
        have hw_tail : w ∈ q.tail := by
          cases q with
          | nil => exact (hqne rfl).elim
          | cons x t =>
            have hwm : w ∈ x :: t := List.getLast_mem hqne
            rcases List.mem_cons.mp hwm with heq | ht
            · simp only [List.head_cons] at hqh
              exact (hwp (heq.trans hqh)).elim
            · exact ht
        have hwY : w ∈ Y := Finset.sdiff_subset (hqtail w hw_tail)
        obtain ⟨u, huq, huZ₀⟩ :=
          hZ₀ q ⟨hqne, hqnd, hq_in_D', hqh.symm ▸ hpP', Finset.mem_inter.mpr ⟨hwE, hwY⟩⟩
        exact hq_avoid u huq huZ₀
      have hw_in_PY : w ∈ P ∪ Y := by
        cases hq : q with
        | nil => exact (hqne hq).elim
        | cons x t =>
          have hwm : w ∈ x :: t := hq ▸ List.getLast_mem hqne
          rcases List.mem_cons.mp hwm with rfl | ht
          · have hxp : w = p := by simpa [hq] using hqh
            exact Finset.mem_union_left Y (hxp.symm ▸ (Finset.mem_sdiff.mp hpP').1)
          · exact Finset.mem_union_right P (Finset.sdiff_subset (hqtail w (by simp [hq, ht])))
      have hw_deg : a + b < (Y.filter fun y => D.adj w y).card :=
        hdeg w (Finset.mem_sdiff.mpr ⟨hw_in_PY, hw_not_E⟩)
      have hsplitY :
          (Y.filter fun y => D.adj w y).card =
          (W.filter fun y => D.adj w y).card + ((Z ∩ Y).filter fun y => D.adj w y).card := by
        have hd : Disjoint (W.filter fun y => D.adj w y) ((Z ∩ Y).filter fun y => D.adj w y) := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2
            (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).1
        have hu : Y.filter (fun y => D.adj w y) =
            (W.filter fun y => D.adj w y) ∪ ((Z ∩ Y).filter fun y => D.adj w y) := by
          ext x
          simp only [W, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
          by_cases hxZ : x ∈ Z <;> tauto
        rw [hu, Finset.card_union_of_disjoint hd]
      have hsub_rel : (Z ∩ Y).filter (fun y => D.adj w y) ⊆ (Z ∩ Y).filter (fun x => R p x) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxZY, hwx⟩
        have hxW : x ∈ Y \ W := by
          rw [Finset.mem_sdiff]
          exact ⟨(Finset.mem_inter.mp hxZY).2, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hxZY).1⟩
        exact Finset.mem_filter.mpr ⟨hxZY, hqrel x hxW hwx⟩
      have hcard_rel := Finset.card_le_card hsub_rel
      omega
    have hcount_lo : (b + 1) * P''.card ≤ ∑ p ∈ P'', ((Z ∩ Y).filter fun x => R p x).card := by
      calc (b + 1) * P''.card = ∑ _p ∈ P'', (b + 1) := by simp [mul_comm]
        _ ≤ ∑ p ∈ P'', ((Z ∩ Y).filter fun x => R p x).card := Finset.sum_le_sum hP''_hit
    have hswap :
        ∑ p ∈ P'', ((Z ∩ Y).filter fun x => R p x).card =
        ∑ x ∈ Z ∩ Y, (P''.filter fun p => R p x).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hcount_hi : ∑ x ∈ Z ∩ Y, (P''.filter fun p => R p x).card ≤ b * (Z ∩ Y).card := by
      calc ∑ x ∈ Z ∩ Y, (P''.filter fun p => R p x).card
          ≤ ∑ _x ∈ Z ∩ Y, b := Finset.sum_le_sum fun x hx =>
            le_trans (Finset.card_le_card (Finset.filter_subset_filter _
              (Finset.sdiff_subset.trans Finset.sdiff_subset))) (hrel x (Finset.mem_inter.mp hx).2)
        _ = b * (Z ∩ Y).card := by simp [mul_comm]
    nlinarith
  obtain ⟨L, hLp, hLd⟩ := directed_menger D' P' (E ∩ Y) P'.card hsep
  let startOf : Fin P'.card → {x : V // x ∈ P'} := fun i =>
    ⟨(L i).head (hLp i).choose, (hLp i).choose_spec.2.2.1⟩
  have hstart_inj : Function.Injective startOf := by
    intro i j hij
    by_contra hne
    have hval : (L i).head (hLp i).choose = (L j).head (hLp j).choose := congrArg Subtype.val hij
    have hm1 : (L i).head (hLp i).choose ∈ L i := List.head_mem _
    have hm2 : (L j).head (hLp j).choose ∈ L j := List.head_mem _
    exact hLd i j hne _ hm1 (hval.symm ▸ hm2)
  have hstart_bij : Function.Bijective startOf :=
    (Fintype.bijective_iff_injective_and_card startOf).mpr
      ⟨hstart_inj, by rw [Fintype.card_fin, Fintype.card_coe]⟩
  let e : {x : V // x ∈ P'} ≃ Fin P'.card := (Equiv.ofBijective startOf hstart_bij).symm
  let Q : V → List V := fun p =>
    if hp : p ∈ P' then L (e ⟨p, hp⟩) else [p]
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro p hpP
    by_cases hpP' : p ∈ P'
    · have hspec := (hLp (e ⟨p, hpP'⟩)).choose_spec
      have hne : Q p ≠ [] := by simpa [Q, hpP'] using (hLp (e ⟨p, hpP'⟩)).choose
      have hhead : (Q p).head hne = p := by
        have hbij := congrArg Subtype.val ((Equiv.ofBijective startOf hstart_bij).apply_symm_apply ⟨p, hpP'⟩)
        change (L (e ⟨p, hpP'⟩)).head _ = p at hbij
        simpa [Q, hpP'] using hbij
      have hwalkD : IsWalk D (Q p) := by
        have hwD' : IsWalk D' (Q p) := by simpa [Q, hpP'] using hspec.2.1
        exact isWalk_mono' (fun _ _ (h : D'.adj _ _) => h.1) hwD'
      refine ⟨hne, by simpa [Q, hpP'] using hspec.1, hwalkD, hhead,
        Finset.inter_subset_left (by simpa [Q, hpP'] using hspec.2.2.2),
        fun u hu => hD'_tail_Y hne (by simpa [Q, hpP'] using hspec.2.1) u hu⟩
    · have hpE : p ∈ E := by
        by_contra h; exact hpP' (Finset.mem_sdiff.mpr ⟨hpP, h⟩)
      refine ⟨by simp [Q, hpP'], by simp [Q, hpP'], by simp [Q, hpP', IsWalk],
        by simp [Q, hpP'], by simp [Q, hpP', hpE], by simp [Q, hpP']⟩
  · intro p₁ hp₁ p₂ hp₂ hne v hv₁ hv₂
    by_cases h1 : p₁ ∈ P' <;> by_cases h2 : p₂ ∈ P'
    · have hene : e ⟨p₁, h1⟩ ≠ e ⟨p₂, h2⟩ := fun heq =>
        hne (congrArg Subtype.val (e.injective heq))
      exact hLd _ _ hene v (by simpa [Q, h1] using hv₁) (by simpa [Q, h2] using hv₂)
    · simp only [Q, h2, ↓reduceDIte, List.mem_singleton] at hv₂
      subst hv₂
      simp only [Q, h1, ↓reduceDIte] at hv₁
      have hspec := (hLp (e ⟨p₁, h1⟩)).choose_spec
      cases hL : L (e ⟨p₁, h1⟩) with
      | nil => exact (hLp (e ⟨p₁, h1⟩)).choose hL
      | cons x t =>
        rw [hL] at hv₁
        rcases List.mem_cons.mp hv₁ with rfl | ht
        · have hhead : v = p₁ := by
            have := congrArg Subtype.val ((Equiv.ofBijective startOf hstart_bij).apply_symm_apply ⟨p₁, h1⟩)
            change (L (e ⟨p₁, h1⟩)).head _ = p₁ at this
            simpa [hL] using this
          exact hne hhead.symm
        · have hvY : v ∈ Y := hD'_tail_Y (by simp) (hL ▸ hspec.2.1) v (by simp [ht])
          exact (Finset.disjoint_left.mp hPY hp₂) hvY
    · simp only [Q, h1, ↓reduceDIte, List.mem_singleton] at hv₁
      subst hv₁
      simp only [Q, h2, ↓reduceDIte] at hv₂
      have hspec := (hLp (e ⟨p₂, h2⟩)).choose_spec
      cases hL : L (e ⟨p₂, h2⟩) with
      | nil => exact (hLp (e ⟨p₂, h2⟩)).choose hL
      | cons x t =>
        rw [hL] at hv₂
        rcases List.mem_cons.mp hv₂ with rfl | ht
        · have hhead : v = p₂ := by
            have := congrArg Subtype.val ((Equiv.ofBijective startOf hstart_bij).apply_symm_apply ⟨p₂, h2⟩)
            change (L (e ⟨p₂, h2⟩)).head _ = p₂ at this
            simpa [hL] using this
          exact hne hhead
        · have hvY : v ∈ Y := hD'_tail_Y (by simp) (hL ▸ hspec.2.1) v (by simp [ht])
          exact (Finset.disjoint_left.mp hPY hp₁) hvY
    · simp only [Q, h1, h2, ↓reduceDIte, List.mem_singleton] at hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂)
  · intro p hp
    have hnot : p ∉ P' := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hp).2
    simp [Q, hnot]

/-- Reachability from `p` to `x` using only vertices of `Y` after `p`. -/
def ReachesThrough (D : Digraph V) (Y : Finset V) (p x : V) : Prop :=
  ∃ q : List V, ∃ hne : q ≠ [],
    q.Nodup ∧ IsWalk D q ∧ q.head hne = p ∧ q.getLast hne = x ∧ ∀ u ∈ q.tail, u ∈ Y

/-- **Reachability Form of Degree-Bounded Menger Linkage (Ai–Yi `arXiv:2612.36586v1`, Lemma 2.3):**
Specializes `menger_degree_bounded_linkage` to `ReachesThrough D Y` whenever every nonempty
`W ⊆ Y` has a vertex with at most `a` out-neighbors in `W` and each `x ∈ Y` is reached through
`Y` from at most `b` vertices of `P`. -/
theorem menger_reachability_linkage (D : Digraph V) (P Y E : Finset V)
    (hPY : Disjoint P Y) (hE : E ⊆ P ∪ Y) (a b : ℕ)
    (hdeg : ∀ v ∈ (P ∪ Y) \ E, a + b < (Y.filter fun y => D.adj v y).card)
    (hlow : ∀ W : Finset V, W.Nonempty → W ⊆ Y →
      ∃ w ∈ W, (W.filter fun y => D.adj w y).card ≤ a)
    (hreach : ∀ x ∈ Y, (P.filter fun p => ReachesThrough D Y p x).card ≤ b) :
    ∃ Q : V → List V,
      (∀ p ∈ P, ∃ hne : Q p ≠ [],
        (Q p).Nodup ∧ IsWalk D (Q p) ∧ (Q p).head hne = p ∧ (Q p).getLast hne ∈ E ∧
        (∀ u ∈ (Q p).tail, u ∈ Y)) ∧
      (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, v ∈ Q p₁ → v ∉ Q p₂) ∧
      (∀ p ∈ P ∩ E, Q p = [p]) := by
  refine menger_degree_bounded_linkage D P Y E hPY hE a b (ReachesThrough D Y) hreach hdeg ?_
  intro p hp W hWY
  let Wp : Finset V := W.filter fun w => ReachesThrough D W p w
  by_cases hWp : Wp.Nonempty
  · obtain ⟨w, hwWp, hwdeg⟩ := hlow Wp hWp (Finset.filter_subset _ _ |>.trans hWY)
    obtain ⟨hwW, q, hqne, hqnd, hqw, hqh, hql, hqtail⟩ := Finset.mem_filter.mp hwWp
    refine ⟨q, hqne, hqnd, hqw, hqh, hqtail, ?_, ?_⟩
    · have hsub : W.filter (fun y => D.adj w y) ⊆ Wp.filter (fun y => D.adj w y) := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyW, hwy⟩
        have hwalk : IsWalk D (q ++ [y]) := isWalk_append_singleton hqne hqw (hql.symm ▸ hwy)
        obtain ⟨q', hq'ne, hq'nd, hq'w, hq'h, hq'l, hq'sub⟩ :=
          simplePath_of_walk (List.append_ne_nil_of_left_ne_nil hqne [y]) hwalk
        have hq'head : q'.head hq'ne = p := by
          rw [hq'h, List.head_append_of_ne_nil hqne, hqh]
        have hq'last : q'.getLast hq'ne = y := by
          rw [hq'l, List.getLast_append_of_ne_nil _ (List.cons_ne_nil y [])]; rfl
        have hq'tail : ∀ u ∈ q'.tail, u ∈ W := by
          intro u hu
          have hup : u ≠ p := by
            cases q' with
            | nil => exact (hq'ne rfl).elim
            | cons a t =>
              intro heq; subst heq
              simp only [List.head_cons] at hq'head
              subst hq'head
              exact (List.nodup_cons.mp hq'nd).1 hu
          have hum : u ∈ q ++ [y] := hq'sub u (List.mem_of_mem_tail hu)
          rcases List.mem_append.mp hum with huq | huy
          · cases q with
            | nil => exact (hqne rfl).elim
            | cons a t =>
              rcases List.mem_cons.mp huq with rfl | ht
              · simp only [List.head_cons] at hqh
                exact (hup hqh).elim
              · exact hqtail u ht
          · rw [List.mem_singleton.mp huy]; exact hyW
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyW, q', hq'ne, hq'nd, hq'w, hq'head, hq'last, hq'tail⟩, hwy⟩
      exact le_trans (Finset.card_le_card (by simpa [hql] using hsub)) hwdeg
    · intro x hx hwx
      have hxY : x ∈ Y := (Finset.mem_sdiff.mp hx).1
      have hxW : x ∉ W := (Finset.mem_sdiff.mp hx).2
      have hx_not_q : x ∉ q := by
        cases q with
        | nil => exact (hqne rfl).elim
        | cons a t =>
          intro hm
          rcases List.mem_cons.mp hm with rfl | ht
          · simp only [List.head_cons] at hqh
            have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
            exact (Finset.disjoint_left.mp hPY) (hqh ▸ hpP) hxY
          · exact hxW (hqtail x ht)
      have hnd' : (q ++ [x]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hqnd, List.nodup_singleton x, fun u hu v hv huv => by
          rw [List.mem_singleton.mp hv] at huv; exact hx_not_q (huv ▸ hu)⟩
      have hwalk' : IsWalk D (q ++ [x]) := isWalk_append_singleton hqne hqw hwx
      have hhead' : (q ++ [x]).head (List.append_ne_nil_of_left_ne_nil hqne [x]) = p := by
        rw [List.head_append_of_ne_nil hqne, hqh]
      have hlast' : (q ++ [x]).getLast (List.append_ne_nil_of_left_ne_nil hqne [x]) = x := by
        simp
      have htail' : ∀ u ∈ (q ++ [x]).tail, u ∈ Y := by
        cases q with
        | nil => exact (hqne rfl).elim
        | cons a t =>
          intro u hu
          simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton] at hu
          rcases hu with ht | rfl
          · exact hWY (hqtail u ht)
          · exact hxY
      exact ⟨q ++ [x], _, hnd', hwalk', hhead', hlast', htail'⟩
  · have hWp_emp : Wp = ∅ := Finset.not_nonempty_iff_eq_empty.mp hWp
    refine ⟨[p], List.cons_ne_nil _ _, List.nodup_singleton p, trivial, rfl, by simp, ?_, ?_⟩
    · have h0 : (W.filter fun y => D.adj p y).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyW, hpy⟩
        have hpy_ne : p ≠ y := fun h => D.loopless p (h ▸ hpy)
        have hmem : y ∈ Wp := Finset.mem_filter.mpr ⟨hyW, [p, y], List.cons_ne_nil _ _,
          by simp [hpy_ne], ⟨hpy, trivial⟩, rfl, rfl, by simp [hyW]⟩
        rw [hWp_emp] at hmem; simp at hmem
      change (W.filter fun y => D.adj p y).card ≤ a
      omega
    · intro x hx hpx
      have hxY : x ∈ Y := (Finset.mem_sdiff.mp hx).1
      have hpx_ne : p ≠ x := fun h => D.loopless p (h ▸ hpx)
      exact ⟨[p, x], List.cons_ne_nil _ _, by simp [hpx_ne], ⟨hpx, trivial⟩, rfl, rfl, by simp [hxY]⟩

/-- Two distinct roots `p, q` form a reciprocal pair for endpoint map `endOf` when `endOf p → q`
and `endOf q → p`. -/
def IsReciprocalPair (D : Digraph V) (endOf : V → V) (p q : V) : Prop :=
  p ≠ q ∧ D.adj (endOf p) q ∧ D.adj (endOf q) p

/-- A family of `m` pairwise vertex-disjoint pairs in `P` satisfying relation `R`. -/
def IsDisjointPairFamily (P : Finset V) (R : V → V → Prop) (m : ℕ) (f : Fin m → V × V) : Prop :=
  (∀ i : Fin m, (f i).1 ∈ P ∧ (f i).2 ∈ P ∧ (f i).1 ≠ (f i).2 ∧ R (f i).1 (f i).2) ∧
  ∀ i j : Fin m, i ≠ j →
    Disjoint ({(f i).1, (f i).2} : Finset V) {(f j).1, (f j).2}

/-- Vertices covered by a disjoint pair family. -/
def pairCovered {m : ℕ} (f : Fin m → V × V) : Finset V :=
  Finset.univ.biUnion fun i => {(f i).1, (f i).2}

omit [Fintype V] in
lemma pairCovered_subset {P : Finset V} {R : V → V → Prop} {m : ℕ} {f : Fin m → V × V}
    (hf : IsDisjointPairFamily P R m f) : pairCovered f ⊆ P := by
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvi
  exact hvi.elim (fun h => h ▸ (hf.1 i).1) (fun h => h ▸ (hf.1 i).2.1)

omit [Fintype V] in
lemma pairCovered_card {P : Finset V} {R : V → V → Prop} {m : ℕ} {f : Fin m → V × V}
    (hf : IsDisjointPairFamily P R m f) : (pairCovered f).card = 2 * m := by
  unfold pairCovered
  rw [Finset.card_biUnion (fun i _ j _ hij => hf.2 i j hij)]
  calc ∑ i : Fin m, ({(f i).1, (f i).2} : Finset V).card
      = ∑ _i : Fin m, 2 := Finset.sum_congr rfl fun i _ => Finset.card_pair (hf.1 i).2.2.1
    _ = 2 * m := by simp [mul_comm]

omit [Fintype V] in
/-- **Reciprocal-Pair Cycle Closing (Ai–Yi `arXiv:2612.36586v1`, Lemma 2.4(a)):**
Every family of `m` pairwise disjoint reciprocal pairs on disjoint paths `Q p` (`p ∈ P`) produces
`m` pairwise vertex-disjoint directed cycles, with cycle `i` supported on `V(Q pᵢ) ∪ V(Q qᵢ)`. -/
theorem reciprocal_pair_cycles (D : Digraph V) (P : Finset V) (Q : V → List V) (endOf : V → V)
    (hQ : ∀ p ∈ P, ∃ hne : Q p ≠ [], (Q p).Nodup ∧ IsWalk D (Q p) ∧
      (Q p).head hne = p ∧ (Q p).getLast hne = endOf p)
    (hdisj : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, v ∈ Q p₁ → v ∉ Q p₂)
    {m : ℕ} {f : Fin m → V × V}
    (hf : IsDisjointPairFamily P (IsReciprocalPair D endOf) m f) :
    ∃ C : Fin m → List V,
      (∀ i : Fin m, IsDirCycle D (C i) ∧
        (C i).toFinset = (Q (f i).1).toFinset ∪ (Q (f i).2).toFinset) ∧
      ∀ i j : Fin m, i ≠ j → ∀ v : V, v ∈ C i → v ∉ C j := by
  refine ⟨fun i => Q (f i).1 ++ Q (f i).2, ?_, ?_⟩
  · intro i
    have hfi := hf.1 i
    obtain ⟨h1ne, h1nd, h1w, h1h, h1l⟩ := hQ (f i).1 hfi.1
    obtain ⟨h2ne, h2nd, h2w, h2h, h2l⟩ := hQ (f i).2 hfi.2.1
    have hne : Q (f i).1 ++ Q (f i).2 ≠ [] := List.append_ne_nil_of_left_ne_nil h1ne _
    have hnd : (Q (f i).1 ++ Q (f i).2).Nodup := by
      rw [List.nodup_append]
      exact ⟨h1nd, h2nd, fun a ha b hb hab =>
        hdisj (f i).1 hfi.1 (f i).2 hfi.2.1 hfi.2.2.1 a ha (hab ▸ hb)⟩
    have hw : IsWalk D (Q (f i).1 ++ Q (f i).2) :=
      isWalk_append_arc' h1ne h2ne h1w h2w (by rw [h1l, h2h]; exact hfi.2.2.2.2.1)
    have hclose : D.adj ((Q (f i).1 ++ Q (f i).2).getLast hne)
        ((Q (f i).1 ++ Q (f i).2).head hne) := by
      rw [List.getLast_append_of_ne_nil _ h2ne, List.head_append_of_ne_nil h1ne, h2l, h1h]
      exact hfi.2.2.2.2.2
    refine ⟨(isDirCycle_iff_isDirectedCycle D _).mpr ⟨hne, hnd, hw, hclose⟩, ?_⟩
    ext v; simp
  · intro i j hij v hvi hvj
    have hd := Finset.disjoint_left.mp (hf.2 i j hij)
    have hfi := hf.1 i
    have hfj := hf.1 j
    have hne11 : (f i).1 ≠ (f j).1 := fun h =>
      hd (Finset.mem_insert_self _ _) (by rw [h]; exact Finset.mem_insert_self _ _)
    have hne12 : (f i).1 ≠ (f j).2 := fun h =>
      hd (Finset.mem_insert_self _ _) (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hne21 : (f i).2 ≠ (f j).1 := fun h =>
      hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by rw [h]; exact Finset.mem_insert_self _ _)
    have hne22 : (f i).2 ≠ (f j).2 := fun h =>
      hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases List.mem_append.mp hvi with h1 | h2 <;> rcases List.mem_append.mp hvj with h3 | h4
    · exact hdisj _ hfi.1 _ hfj.1 hne11 v h1 h3
    · exact hdisj _ hfi.1 _ hfj.2.1 hne12 v h1 h4
    · exact hdisj _ hfi.2.1 _ hfj.1 hne21 v h2 h3
    · exact hdisj _ hfi.2.1 _ hfj.2.1 hne22 v h2 h4

omit [Fintype V] in
private lemma exists_max_disjoint_pair_family (P : Finset V) (R : V → V → Prop) :
    ∃ (m : ℕ) (f : Fin m → V × V), IsDisjointPairFamily P R m f ∧
      (∀ m' : ℕ, ∀ f' : Fin m' → V × V, IsDisjointPairFamily P R m' f' → m' ≤ m) ∧
      ∀ p ∈ P \ pairCovered f, ∀ q ∈ P \ pairCovered f, p ≠ q → ¬ R p q := by
  have hex : ∃ m : ℕ, ∃ f : Fin m → V × V, IsDisjointPairFamily P R m f :=
    ⟨0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  have hbdd : ∀ m : ℕ, (∃ f : Fin m → V × V, IsDisjointPairFamily P R m f) → 2 * m ≤ P.card := by
    rintro m ⟨f, hf⟩
    rw [← pairCovered_card hf]
    exact Finset.card_le_card (pairCovered_subset hf)
  let m₀ := sSup {m : ℕ | ∃ f : Fin m → V × V, IsDisjointPairFamily P R m f}
  have hmem : m₀ ∈ {m : ℕ | ∃ f : Fin m → V × V, IsDisjointPairFamily P R m f} :=
    Nat.sSup_mem hex ⟨P.card, fun m hm => by have := hbdd m hm; omega⟩
  have hglob : ∀ m' : ℕ, ∀ f' : Fin m' → V × V, IsDisjointPairFamily P R m' f' → m' ≤ m₀ :=
    fun m' f' hf' => le_csSup ⟨P.card, fun m hm => by have := hbdd m hm; omega⟩ ⟨f', hf'⟩
  obtain ⟨f, hf⟩ := hmem
  refine ⟨m₀, f, hf, hglob, ?_⟩
  intro p hp q hq hpq hR
  let f' : Fin (m₀ + 1) → V × V := Fin.snoc f (p, q)
  have hf' : IsDisjointPairFamily P R (m₀ + 1) f' := by
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [f', Fin.snoc_last]
        exact ⟨(Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hq).1, hpq, hR⟩
      · intro j
        simpa [f', Fin.snoc_castSucc] using hf.1 j
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ j
        · intro hij; exact (hij rfl).elim
        · intro j' _
          simp only [f', Fin.snoc_last, Fin.snoc_castSucc]
          rw [Finset.disjoint_left]
          intro v h1 h2
          have hv : v ∈ pairCovered f := Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, h2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          exact h1.elim (fun h => (Finset.mem_sdiff.mp hp).2 (h ▸ hv))
            (fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hv))
      · intro i'
        refine Fin.lastCases ?_ ?_ j
        · intro _
          simp only [f', Fin.snoc_last, Fin.snoc_castSucc]
          rw [Finset.disjoint_left]
          intro v h1 h2
          have hv : v ∈ pairCovered f := Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, h1⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          exact h2.elim (fun h => (Finset.mem_sdiff.mp hp).2 (h ▸ hv))
            (fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hv))
        · intro j' hij
          have hne : i' ≠ j' := fun h => hij (congrArg Fin.castSucc h)
          simpa [f', Fin.snoc_castSucc] using hf.2 i' j' hne
  have hle : m₀ + 1 ≤ m₀ := hglob (m₀ + 1) f' hf'
  omega

omit [Fintype V] in
/-- Pure relational core of Ai–Yi Lemma 2.4(b): if every `p ∈ P` hits at least `|P| - b` vertices
of `P \ {p}` (`b ≥ 1`), then disjoint mutually-hitting pairs cover all but at most `2b` elements. -/
theorem pair_matching_of_miss_bound (P : Finset V) (hit : V → V → Prop) (b : ℕ) (hb : 1 ≤ b)
    (hhit : ∀ p ∈ P, P.card - b ≤ ((P.erase p).filter fun q => hit p q).card) :
    ∃ (m : ℕ) (f : Fin m → V × V),
      IsDisjointPairFamily P (fun p q => hit p q ∧ hit q p) m f ∧
      P.card ≤ 2 * m + 2 * b := by
  obtain ⟨m, f, hf, _, hmax⟩ := exists_max_disjoint_pair_family P (fun p q => hit p q ∧ hit q p)
  refine ⟨m, f, hf, ?_⟩
  let U : Finset V := P \ pairCovered f
  have hU_card : U.card + 2 * m = P.card := by
    have := Finset.card_sdiff_add_card_eq_card (pairCovered_subset hf)
    rwa [pairCovered_card hf] at this
  suffices U.card ≤ 2 * b by omega
  have hlow : ∀ p ∈ U, U.card - b ≤ ((U.erase p).filter fun q => hit p q).card := by
    intro p hp
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
    have h1 := hhit p hpP
    have hmiss_P : ((P.erase p).filter fun q => hit p q).card +
        ((P.erase p).filter fun q => ¬ hit p q).card = (P.erase p).card :=
      Finset.card_filter_add_card_filter_not _
    have hsub : (U.erase p).filter (fun q => ¬ hit p q) ⊆
        (P.erase p).filter (fun q => ¬ hit p q) :=
      Finset.filter_subset_filter _ (Finset.erase_subset_erase p Finset.sdiff_subset)
    have hmiss_U : ((U.erase p).filter fun q => hit p q).card +
        ((U.erase p).filter fun q => ¬ hit p q).card = (U.erase p).card :=
      Finset.card_filter_add_card_filter_not _
    have hceP : (P.erase p).card = P.card - 1 := Finset.card_erase_of_mem hpP
    have hceU : (U.erase p).card = U.card - 1 := Finset.card_erase_of_mem hp
    have hle := Finset.card_le_card hsub
    omega
  have hsum_lo : U.card * (U.card - b) ≤ ∑ p ∈ U, ((U.erase p).filter fun q => hit p q).card := by
    calc U.card * (U.card - b) = ∑ _p ∈ U, (U.card - b) := by simp
      _ ≤ ∑ p ∈ U, ((U.erase p).filter fun q => hit p q).card := Finset.sum_le_sum hlow
  have hdouble :
      2 * ∑ p ∈ U, ((U.erase p).filter fun q => hit p q).card ≤ U.card * (U.card - 1) := by
    have hsum_pairs :
        2 * ∑ p ∈ U, ((U.erase p).filter fun q => hit p q).card =
        ∑ p ∈ U, ∑ q ∈ U.erase p, ((if hit p q then 1 else 0) + (if hit q p then 1 else 0)) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.card_filter]
      have hcomm : ∑ p ∈ U, ∑ q ∈ U.erase p, (if hit q p then 1 else 0) =
          ∑ p ∈ U, ∑ q ∈ U.erase p, (if hit p q then 1 else 0) := by
        calc ∑ p ∈ U, ∑ q ∈ U.erase p, (if hit q p then 1 else 0)
            = ∑ p ∈ U, ∑ q ∈ U, (if p ≠ q ∧ hit q p then 1 else 0) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [← Finset.sum_erase_add U _ hp]
              simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
              refine Finset.sum_congr rfl fun q hq => by
                simp [(Finset.mem_erase.mp hq).1.symm]
          _ = ∑ q ∈ U, ∑ p ∈ U, (if p ≠ q ∧ hit q p then 1 else 0) := Finset.sum_comm
          _ = ∑ q ∈ U, ∑ p ∈ U.erase q, (if hit q p then 1 else 0) := by
              refine Finset.sum_congr rfl fun q hq => ?_
              rw [← Finset.sum_erase_add U _ hq]
              simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
              refine Finset.sum_congr rfl fun p hp => by
                simp [(Finset.mem_erase.mp hp).1]
      have hfin : ∑ p ∈ U, 2 * ∑ q ∈ U.erase p, (if hit p q then 1 else 0) =
          ∑ p ∈ U, ∑ q ∈ U.erase p, (if hit p q then 1 else 0) +
          ∑ p ∈ U, ∑ q ∈ U.erase p, (if hit p q then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by omega
      rw [hfin]
      conv_lhs => arg 2; rw [← hcomm]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => (Finset.sum_add_distrib).symm
    rw [hsum_pairs]
    calc ∑ p ∈ U, ∑ q ∈ U.erase p, ((if hit p q then 1 else 0) + (if hit q p then 1 else 0))
        ≤ ∑ p ∈ U, ∑ _q ∈ U.erase p, 1 := Finset.sum_le_sum fun p hp =>
          Finset.sum_le_sum fun q hq => by
            have hqp : p ≠ q := (Finset.mem_erase.mp hq).1.symm
            have hqU : q ∈ U := (Finset.mem_erase.mp hq).2
            by_cases h1 : hit p q <;> by_cases h2 : hit q p
            · exact (hmax p hp q hqU hqp ⟨h1, h2⟩).elim
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
      _ = ∑ p ∈ U, (U.erase p).card := by simp
      _ = ∑ _p ∈ U, (U.card - 1) := Finset.sum_congr rfl fun p hp => Finset.card_erase_of_mem hp
      _ = U.card * (U.card - 1) := by simp
  by_contra hgt
  push Not at hgt
  have h1 : 2 * (U.card * (U.card - b)) ≤ U.card * (U.card - 1) := by omega
  have h2 : 2 * (U.card - b) > U.card - 1 := by omega
  have hpos : 0 < U.card := by omega
  have h3 : U.card * (U.card - 1) < U.card * (2 * (U.card - b)) :=
    Nat.mul_lt_mul_of_pos_left h2 hpos
  linarith

omit [Fintype V] in
/-- **Ai–Yi `arXiv:2612.36586v1`, Lemma 2.4(b):**
If every path endpoint `endOf p` (`p ∈ P`) hits at least `|P| - b` vertices of `P \ {p}` (`b ≥ 1`),
then pairwise disjoint reciprocal-pair cycles cover all but at most `2b` vertices of `P`. -/
theorem reciprocal_pair_cover_miss_bound (D : Digraph V) (P : Finset V) (Q : V → List V)
    (endOf : V → V) (b : ℕ) (hb : 1 ≤ b)
    (hQ : ∀ p ∈ P, ∃ hne : Q p ≠ [], (Q p).Nodup ∧ IsWalk D (Q p) ∧
      (Q p).head hne = p ∧ (Q p).getLast hne = endOf p)
    (hdisj : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, v ∈ Q p₁ → v ∉ Q p₂)
    (hhit : ∀ p ∈ P, P.card - b ≤ ((P.erase p).filter fun q => D.adj (endOf p) q).card) :
    ∃ (m : ℕ) (C : Fin m → List V),
      (∀ i : Fin m, IsDirCycle D (C i)) ∧
      (∀ i j : Fin m, i ≠ j → ∀ v : V, v ∈ C i → v ∉ C j) ∧
      P.card ≤ 2 * m + 2 * b := by
  obtain ⟨m, f, hf, hcov⟩ :=
    pair_matching_of_miss_bound P (fun p q => D.adj (endOf p) q) b hb hhit
  have hf' : IsDisjointPairFamily P (IsReciprocalPair D endOf) m f :=
    ⟨fun i => ⟨(hf.1 i).1, (hf.1 i).2.1, (hf.1 i).2.2.1, (hf.1 i).2.2.1, (hf.1 i).2.2.2⟩, hf.2⟩
  obtain ⟨C, hC, hCd⟩ := reciprocal_pair_cycles D P Q endOf hQ hdisj hf'
  exact ⟨m, C, fun i => (hC i).1, hCd, hcov⟩

omit [Fintype V] in
/-- Pure relational core of Ai–Yi Lemma 2.4(c): for any symmetric relation `R`, if every `p ∈ P`
has `2 * deg_P(p) ≥ |P|`, then disjoint `R`-pairs cover all but at most `1` vertex of `P`. -/
theorem pair_matching_of_half_deg (P : Finset V) (R : V → V → Prop)
    (_hsym : ∀ p q, R p q → R q p)
    (hdeg : ∀ p ∈ P, P.card ≤ 2 * ((P.erase p).filter fun q => R p q).card) :
    ∃ (m : ℕ) (f : Fin m → V × V),
      IsDisjointPairFamily P R m f ∧ P.card ≤ 2 * m + 1 := by
  obtain ⟨m, f, hf, hglob, hmax⟩ := exists_max_disjoint_pair_family P R
  refine ⟨m, f, hf, ?_⟩
  let U : Finset V := P \ pairCovered f
  have hU_card : U.card + 2 * m = P.card := by
    have := Finset.card_sdiff_add_card_eq_card (pairCovered_subset hf)
    rwa [pairCovered_card hf] at this
  suffices U.card ≤ 1 by omega
  by_contra hgt
  push Not at hgt
  obtain ⟨x, hxU, y, hyU, hxy⟩ := Finset.one_lt_card.mp hgt
  have hnbr_in_cov : ∀ z ∈ U, ∀ w ∈ (P.erase z).filter (fun q => R z q), w ∈ pairCovered f := by
    intro z hz w hw
    by_contra hw_not
    have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2, hw_not⟩
    have hzw : z ≠ w := (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).1.symm
    exact hmax z hz w hwU hzw (Finset.mem_filter.mp hw).2
  have hbound : ∀ z ∈ U, ((P.erase z).filter fun q => R z q).card ≤
      ∑ i : Fin m, ((if R z (f i).1 then 1 else 0) + (if R z (f i).2 then 1 else 0)) := by
    intro z hz
    have hsub : (P.erase z).filter (fun q => R z q) ⊆ (pairCovered f).filter (fun q => R z q) :=
      fun w hw => Finset.mem_filter.mpr ⟨hnbr_in_cov z hz w hw, (Finset.mem_filter.mp hw).2⟩
    calc ((P.erase z).filter fun q => R z q).card
        ≤ ((pairCovered f).filter fun q => R z q).card := Finset.card_le_card hsub
      _ = (Finset.univ.biUnion fun i : Fin m =>
            ({(f i).1, (f i).2} : Finset V).filter fun q => R z q).card := by
          congr 1; ext w; simp [pairCovered]
      _ ≤ ∑ i : Fin m, (({(f i).1, (f i).2} : Finset V).filter fun q => R z q).card :=
          Finset.card_biUnion_le
      _ = ∑ i : Fin m, ((if R z (f i).1 then 1 else 0) + (if R z (f i).2 then 1 else 0)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hne : (f i).1 ≠ (f i).2 := (hf.1 i).2.2.1
          by_cases h1 : R z (f i).1 <;> by_cases h2 : R z (f i).2 <;>
            simp [Finset.filter_insert, Finset.filter_singleton, h1, h2, hne]
  have hpair_le2 : ∀ i : Fin m,
      ((if R x (f i).1 then 1 else 0) + (if R x (f i).2 then 1 else 0)) +
      ((if R y (f i).1 then 1 else 0) + (if R y (f i).2 then 1 else 0)) ≤ 2 := by
    intro i
    have hswap_ok : ∀ (a b : V), (a = (f i).1 ∧ b = (f i).2 ∨ a = (f i).2 ∧ b = (f i).1) →
        R x a → R y b → False := by
      intro a b hab hxa hyb
      have hxP : x ∈ P := (Finset.mem_sdiff.mp hxU).1
      have hyP : y ∈ P := (Finset.mem_sdiff.mp hyU).1
      have haP : a ∈ P := hab.elim (fun h => h.1 ▸ (hf.1 i).1) (fun h => h.1 ▸ (hf.1 i).2.1)
      have hbP : b ∈ P := hab.elim (fun h => h.2 ▸ (hf.1 i).2.1) (fun h => h.2 ▸ (hf.1 i).1)
      have hxa_ne : x ≠ a := fun h =>
        (Finset.mem_sdiff.mp hxU).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h]⟩)
      have hyb_ne : y ≠ b := fun h =>
        (Finset.mem_sdiff.mp hyU).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h]⟩)
      have hxb_ne : x ≠ b := fun h =>
        (Finset.mem_sdiff.mp hxU).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h]⟩)
      have hya_ne : y ≠ a := fun h =>
        (Finset.mem_sdiff.mp hyU).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h]⟩)
      have hab_ne : a ≠ b := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hf.1 i).2.2.1
        · exact (hf.1 i).2.2.1.symm
      -- Replace pair `i` with `(x, a)` and append `(y, b)` to get `m + 1` disjoint pairs!
      let g : Fin (m + 1) → V × V := Fin.snoc (Function.update f i (x, a)) (y, b)
      have hg : IsDisjointPairFamily P R (m + 1) g := by
        refine ⟨?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simp only [g, Fin.snoc_last]; exact ⟨hyP, hbP, hyb_ne, hyb⟩
          · intro j'
            simp only [g, Fin.snoc_castSucc]
            by_cases hj : j' = i
            · subst hj; simp [hxP, haP, hxa_ne, hxa]
            · simp [hj, hf.1 j']
        · intro j₁ j₂ hjne
          have hmem_i : ∀ w, w ∈ ({a, b} : Finset V) ↔ w ∈ ({(f i).1, (f i).2} : Finset V) := by
            intro w; rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [or_comm]
          have hdisj_i : ∀ j' : Fin m, j' ≠ i →
              Disjoint ({a, b} : Finset V) {(f j').1, (f j').2} := fun j' hj' => by
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            exact Finset.disjoint_left.mp (hf.2 i j' hj'.symm) ((hmem_i w).mp hw1) hw2
          have hdisj_new : ∀ j' : Fin m, j' ≠ i →
              Disjoint ({x, a} : Finset V) {(f j').1, (f j').2} ∧
              Disjoint ({y, b} : Finset V) {(f j').1, (f j').2} := fun j' hj' => by
            refine ⟨Finset.disjoint_left.mpr fun w h1 h2 => ?_,
                    Finset.disjoint_left.mpr fun w h1 h2 => ?_⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
              rcases h1 with rfl | rfl
              · exact (Finset.mem_sdiff.mp hxU).2 (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, h2⟩)
              · exact Finset.disjoint_left.mp (hdisj_i j' hj') (by simp) h2
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
              rcases h1 with rfl | rfl
              · exact (Finset.mem_sdiff.mp hyU).2 (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, h2⟩)
              · exact Finset.disjoint_left.mp (hdisj_i j' hj') (by simp) h2
          have hdisj_xy : Disjoint ({x, a} : Finset V) {y, b} := by
            rw [Finset.disjoint_left]
            intro w h1 h2
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact hxy rfl
            · exact hxb_ne rfl
            · exact hya_ne rfl
            · exact hab_ne rfl
          revert hjne
          refine Fin.lastCases ?_ ?_ j₁
          · refine Fin.lastCases (fun h => (h rfl).elim) ?_ j₂
            · intro j₂' _
              simp only [g, Fin.snoc_last, Fin.snoc_castSucc]
              by_cases hj : j₂' = i
              · subst hj; simpa using hdisj_xy.symm
              · simpa [hj] using (hdisj_new j₂' hj).2
          · intro j₁'
            refine Fin.lastCases ?_ ?_ j₂
            · intro _
              simp only [g, Fin.snoc_last, Fin.snoc_castSucc]
              by_cases hj : j₁' = i
              · subst hj; simpa using hdisj_xy
              · simpa [hj] using (hdisj_new j₁' hj).2.symm
            · intro j₂' hjne
              have hjne' : j₁' ≠ j₂' := fun h => hjne (congrArg Fin.castSucc h)
              simp only [g, Fin.snoc_castSucc]
              by_cases h1 : j₁' = i <;> by_cases h2 : j₂' = i
              · exact (hjne' (h1.trans h2.symm)).elim
              · subst h1; simpa [h2] using (hdisj_new j₂' h2).1
              · subst h2; simpa [h1] using (hdisj_new j₁' h1).1.symm
              · simpa [h1, h2] using hf.2 j₁' j₂' hjne'
      have hmax_le : m + 1 ≤ m := hglob (m + 1) g hg
      omega
    by_cases h1 : R x (f i).1 <;> by_cases h2 : R x (f i).2 <;>
      by_cases h3 : R y (f i).1 <;> by_cases h4 : R y (f i).2 <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] <;>
      first
      | omega
      | exact (hswap_ok (f i).1 (f i).2 (Or.inl ⟨rfl, rfl⟩) h1 h4).elim
      | exact (hswap_ok (f i).2 (f i).1 (Or.inr ⟨rfl, rfl⟩) h2 h3).elim
  have hsum_le : ((P.erase x).filter fun q => R x q).card +
      ((P.erase y).filter fun q => R y q).card ≤ 2 * m := by
    calc ((P.erase x).filter fun q => R x q).card + ((P.erase y).filter fun q => R y q).card
        ≤ ∑ i : Fin m, (((if R x (f i).1 then 1 else 0) + (if R x (f i).2 then 1 else 0)) +
            ((if R y (f i).1 then 1 else 0) + (if R y (f i).2 then 1 else 0))) := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (hbound x hxU) (hbound y hyU)
      _ ≤ ∑ _i : Fin m, 2 := Finset.sum_le_sum fun i _ => hpair_le2 i
      _ = 2 * m := by simp [mul_comm]
  have hxdeg := hdeg x (Finset.mem_sdiff.mp hxU).1
  have hydeg := hdeg y (Finset.mem_sdiff.mp hyU).1
  omega

omit [Fintype V] in
/-- **Ai–Yi `arXiv:2612.36586v1`, Lemma 2.4(c):**
If every vertex of `P` belongs to at least `|P| / 2` reciprocal pairs inside `P`, then pairwise
disjoint reciprocal-pair cycles cover all but at most one vertex of `P`. -/
theorem reciprocal_pair_cover_half_deg (D : Digraph V) (P : Finset V) (Q : V → List V)
    (endOf : V → V)
    (hQ : ∀ p ∈ P, ∃ hne : Q p ≠ [], (Q p).Nodup ∧ IsWalk D (Q p) ∧
      (Q p).head hne = p ∧ (Q p).getLast hne = endOf p)
    (hdisj : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, v ∈ Q p₁ → v ∉ Q p₂)
    (hdeg : ∀ p ∈ P, P.card ≤ 2 * ((P.erase p).filter fun q => IsReciprocalPair D endOf p q).card) :
    ∃ (m : ℕ) (C : Fin m → List V),
      (∀ i : Fin m, IsDirCycle D (C i)) ∧
      (∀ i j : Fin m, i ≠ j → ∀ v : V, v ∈ C i → v ∉ C j) ∧
      P.card ≤ 2 * m + 1 := by
  obtain ⟨m, f, hf, hcov⟩ :=
    pair_matching_of_half_deg P (IsReciprocalPair D endOf)
      (fun _ _ ⟨hne, h1, h2⟩ => ⟨hne.symm, h2, h1⟩) hdeg
  obtain ⟨C, hC, hCd⟩ := reciprocal_pair_cycles D P Q endOf hQ hdisj hf
  exact ⟨m, C, fun i => (hC i).1, hCd, hcov⟩

end LinkageAndReciprocalPairs

/-! ## Section 3: Origin-Bounding Separation (Ai–Yi Lemma 9.1) -/

section OriginSeparation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Root `p ∈ P` is an *origin* of exterior vertex `x ∈ V \ P` in `D` if there is a simple path
from `p` to `x` whose vertices after `p` all lie outside `P`. -/
def IsOrigin (D : Digraph V) (P : Finset V) (p x : V) : Prop :=
  p ∈ P ∧ x ∉ P ∧
  ∃ q : List V, ∃ hne : q ≠ [],
    q.Nodup ∧ IsWalk D q ∧ q.head hne = p ∧ q.getLast hne = x ∧ ∀ u ∈ q.tail, u ∉ P

/-- A simple directed cycle in `D` meeting the root set `P` in exactly one vertex. -/
def IsOneRootCycle (D : Digraph V) (P : Finset V) (c : List V) : Prop :=
  IsDirectedCycle D c ∧ (c.toFinset ∩ P).card = 1

/-- Origin predicate in `D - Z` with surviving roots `P \ Z` (no subtype boilerplate). -/
def IsOriginInDel (D : Digraph V) (P Z : Finset V) (p x : V) : Prop :=
  p ∈ P \ Z ∧ x ∉ P ∧ x ∉ Z ∧
  ∃ q : List V, ∃ hne : q ≠ [],
    q.Nodup ∧ IsWalk D q ∧ q.head hne = p ∧ q.getLast hne = x ∧
    (∀ u ∈ q, u ∉ Z) ∧ (∀ u ∈ q.tail, u ∉ P)

/-- One-root cycle predicate in `D - Z` with surviving roots `P \ Z`. -/
def IsOneRootCycleInDel (D : Digraph V) (P Z : Finset V) (c : List V) : Prop :=
  IsDirectedCycle D c ∧ (∀ u ∈ c, u ∉ Z) ∧ (c.toFinset ∩ P).card = 1

omit [Fintype V] [DecidableEq V] in
/-- Finite-sum Markov inequality for `RepairSampling.prodExpect`. -/
private lemma prodExpect_markov {Y : Finset V} {p : V → ℝ} {f : Finset V → ℝ} {a : ℝ}
    (hp : ∀ y ∈ Y, 0 ≤ p y ∧ p y ≤ 1) (hf : ∀ S ⊆ Y, 0 ≤ f S) (ha : 0 < a) :
    prodExpect Y p (fun S => if a ≤ f S then (1 : ℝ) else 0) ≤ prodExpect Y p f / a := by
  have hle : prodExpect Y p (fun S => a * if a ≤ f S then (1 : ℝ) else 0) ≤ prodExpect Y p f := by
    refine prodExpect_mono hp fun S hS => ?_
    split_ifs with h
    · simpa using h
    · simp [hf S hS]
  rw [prodExpect_const_mul] at hle
  exact (le_div_iff₀' ha).mpr hle

omit [Fintype V] [DecidableEq V] in
/-- Greedy hitting-set extraction: if a single random subset `Φ ⊆ P` hits each pair `(v, p) ∈ T`
with probability at least `α ∈ (0, 1]`, then `N` subsets cover all of `T` whenever
`|T| * exp(-α * N) < 1`. -/
private lemma exists_good_sample_family {ι : Type*} [DecidableEq ι]
    (P : Finset V) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset ι) (isGood : ι → Finset V → Prop) (α : ℝ) (_hα0 : 0 < α) (hα1 : α ≤ 1)
    (hprob : ∀ t ∈ T, α ≤ prodExpect P (fun _ => q) (fun Φ => if isGood t Φ then (1 : ℝ) else 0))
    (N : ℕ) (hbound : (T.card : ℝ) * Real.exp (-α * N) < 1) :
    ∃ Φ : Fin N → Finset V, (∀ j : Fin N, Φ j ⊆ P) ∧ ∀ t ∈ T, ∃ j : Fin N, isGood t (Φ j) := by
  have hstep : ∀ (k : ℕ), ∃ Φ : Fin k → Finset V,
      (∀ j : Fin k, Φ j ⊆ P) ∧
      ((T.filter fun t => ∀ j : Fin k, ¬ isGood t (Φ j)).card : ℝ) ≤
        (T.card : ℝ) * (1 - α) ^ k := by
    intro k
    induction k with
    | zero =>
      exact ⟨fun j => j.elim0, fun j => j.elim0, by simp⟩
    | succ k ih =>
      obtain ⟨Φ, hΦsub, hcard⟩ := ih
      let U : Finset ι := T.filter fun t => ∀ j : Fin k, ¬ isGood t (Φ j)
      have hex_cov : ∃ S ⊆ P, α * (U.card : ℝ) ≤
          ∑ t ∈ U, (if isGood t S then (1 : ℝ) else 0) := by
        have hE_ge : α * (U.card : ℝ) ≤
            prodExpect P (fun _ => q) (fun S => ∑ t ∈ U, if isGood t S then (1 : ℝ) else 0) := by
          rw [prodExpect_sum]
          calc α * (U.card : ℝ) = ∑ _t ∈ U, α := by simp [mul_comm]
            _ ≤ ∑ t ∈ U, prodExpect P (fun _ => q) (fun S => if isGood t S then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun t ht => hprob t (Finset.mem_filter.mp ht).1
        -- Pick `S ⊆ P` attaining at least the expectation.
        by_contra hno
        push Not at hno
        have hlt : prodExpect P (fun _ => q) (fun S => ∑ t ∈ U, if isGood t S then (1 : ℝ) else 0) <
            prodExpect P (fun _ => q) (fun _ => α * (U.card : ℝ)) := by
          have hsum_pos : 0 < ∑ S ∈ P.powerset, prodProb P (fun _ => q) S := by
            rw [sum_prodProb_eq_one]; norm_num
          unfold prodExpect
          refine Finset.sum_lt_sum ?_ ?_
          · intro S hS
            exact mul_le_mul_of_nonneg_left (le_of_lt (hno S (Finset.mem_powerset.mp hS)))
              (prodProb_nonneg (fun _ _ => ⟨hq0, hq1⟩) (Finset.mem_powerset.mp hS))
          · by_contra hall
            push Not at hall
            have heq : ∑ S ∈ P.powerset, prodProb P (fun _ => q) S * (α * (U.card : ℝ)) ≤
                ∑ S ∈ P.powerset, prodProb P (fun _ => q) S *
                  (∑ t ∈ U, if isGood t S then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun S hS => by
                by_cases hp0 : prodProb P (fun _ => q) S = 0
                · simp [hp0]
                · have hge := hall S hS
                  have hlt' := mul_lt_mul_of_pos_left (hno S (Finset.mem_powerset.mp hS))
                    (lt_of_le_of_ne (prodProb_nonneg (fun _ _ => ⟨hq0, hq1⟩) (Finset.mem_powerset.mp hS))
                      (Ne.symm hp0))
                  linarith
            have : (∑ S ∈ P.powerset, prodProb P (fun _ => q) S *
                (∑ t ∈ U, if isGood t S then (1 : ℝ) else 0)) <
                ∑ S ∈ P.powerset, prodProb P (fun _ => q) S * (α * (U.card : ℝ)) := by
              have hexS : ∃ S ∈ P.powerset, 0 < prodProb P (fun _ => q) S := by
                by_contra h0; push Not at h0
                have hzero : ∑ S ∈ P.powerset, prodProb P (fun _ => q) S = 0 :=
                  Finset.sum_eq_zero fun S hS => le_antisymm (h0 S hS)
                    (prodProb_nonneg (fun _ _ => ⟨hq0, hq1⟩) (Finset.mem_powerset.mp hS))
                linarith
              obtain ⟨S₀, hS₀, hp₀⟩ := hexS
              exact Finset.sum_lt_sum (fun S hS => mul_le_mul_of_nonneg_left
                (le_of_lt (hno S (Finset.mem_powerset.mp hS)))
                (prodProb_nonneg (fun _ _ => ⟨hq0, hq1⟩) (Finset.mem_powerset.mp hS)))
                ⟨S₀, hS₀, mul_lt_mul_of_pos_left (hno S₀ (Finset.mem_powerset.mp hS₀)) hp₀⟩
            linarith
        rw [prodExpect_const] at hlt
        linarith
      obtain ⟨S, hSP, hScov⟩ := hex_cov
      let Φ' : Fin (k + 1) → Finset V := Fin.snoc Φ S
      refine ⟨Φ', fun j => Fin.lastCases (by simpa [Φ'] using hSP)
        (fun j' => by simpa [Φ'] using hΦsub j') j, ?_⟩
      let U' : Finset ι := T.filter fun t => ∀ j : Fin (k + 1), ¬ isGood t (Φ' j)
      have hU'_eq : U' = U.filter fun t => ¬ isGood t S := by
        ext t
        simp only [U', U, Finset.mem_filter, Φ']
        constructor
        · rintro ⟨htT, hall⟩
          exact ⟨⟨htT, fun j => by simpa [Fin.snoc_castSucc] using hall j.castSucc⟩,
            by simpa [Fin.snoc_last] using hall (Fin.last k)⟩
        · rintro ⟨⟨htT, hall⟩, hnotS⟩
          refine ⟨htT, fun j => Fin.lastCases ?_ ?_ j⟩
          · simpa [Fin.snoc_last] using hnotS
          · intro j'; simpa [Fin.snoc_castSucc] using hall j'
      have hsplit : (U'.card : ℝ) + ∑ t ∈ U, (if isGood t S then (1 : ℝ) else 0) = (U.card : ℝ) := by
        rw [hU'_eq]
        have h1 : (U.filter fun t => isGood t S).card + (U.filter fun t => ¬ isGood t S).card = U.card :=
          Finset.card_filter_add_card_filter_not _
        have h2 : ∑ t ∈ U, (if isGood t S then (1 : ℝ) else 0) = ((U.filter fun t => isGood t S).card : ℝ) := by
          rw [Finset.card_filter]; push_cast; rfl
        rw [h2]
        have h1r : ((U.filter fun t => isGood t S).card : ℝ) +
            ((U.filter fun t => ¬ isGood t S).card : ℝ) = (U.card : ℝ) := by exact_mod_cast h1
        linarith
      have hmul : (U'.card : ℝ) ≤ (1 - α) * (U.card : ℝ) := by linarith
      calc (U'.card : ℝ) ≤ (1 - α) * (U.card : ℝ) := hmul
        _ ≤ (1 - α) * ((T.card : ℝ) * (1 - α) ^ k) :=
          mul_le_mul_of_nonneg_left hcard (by linarith)
        _ = (T.card : ℝ) * (1 - α) ^ (k + 1) := by ring
  obtain ⟨Φ, hΦsub, hcard⟩ := hstep N
  have hexp : (1 - α) ^ N ≤ Real.exp (-α * N) := by
    have h1 : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
    calc (1 - α) ^ N ≤ (Real.exp (-α)) ^ N := pow_le_pow_left₀ (by linarith) h1 N
      _ = Real.exp (N * (-α)) := (Real.exp_nat_mul (-α) N).symm
      _ = Real.exp (-α * N) := by congr 1; ring
  have hlt1 : ((T.filter fun t => ∀ j : Fin N, ¬ isGood t (Φ j)).card : ℝ) < 1 := by
    calc ((T.filter fun t => ∀ j : Fin N, ¬ isGood t (Φ j)).card : ℝ)
        ≤ (T.card : ℝ) * (1 - α) ^ N := hcard
      _ ≤ (T.card : ℝ) * Real.exp (-α * N) := mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
      _ < 1 := hbound
  have hzero : (T.filter fun t => ∀ j : Fin N, ¬ isGood t (Φ j)).card = 0 := by
    have : (T.filter fun t => ∀ j : Fin N, ¬ isGood t (Φ j)).card < 1 := by exact_mod_cast hlt1
    omega
  refine ⟨Φ, hΦsub, fun t ht => ?_⟩
  by_contra hno
  push Not at hno
  have hmem : t ∈ T.filter fun t => ∀ j : Fin N, ¬ isGood t (Φ j) := Finset.mem_filter.mpr ⟨ht, hno⟩
  have hpos : 0 < (T.filter fun t => ∀ j : Fin N, ¬ isGood t (Φ j)).card :=
    Finset.card_pos.mpr ⟨t, hmem⟩
  omega

/-- **Origin-Bounding Separation (Ai–Yi `arXiv:2612.36586v1`, Lemma 9.1):**
Let `D` be a finite loopless digraph with root set `P` and exterior `X = V \ P`. Let `a, c : ℕ`,
`b : ℕ` (`1 ≤ b`), and `L : ℝ` with `1 ≤ L` and `|V|^2 < exp (4 * L)`. Suppose:
(i) `D` contains no `c + 1` pairwise vertex-disjoint one-root cycles,
(ii) every nonempty `Y ⊆ X` has a vertex with at most `a` out-neighbors in `Y`, and
(iii) every `x ∈ X` with at most `a + 4(c + 1)` out-neighbors in `X` misses at most `b` roots.
Then there exists `Z ⊆ V` with `|Z| ≤ 69 * b * c * L` such that in `D - Z` with roots `P \ Z`,
every exterior vertex has strictly fewer than `4 * b` origins and there is no one-root cycle. -/
theorem origin_separation_lemma (D : Digraph V) (P : Finset V) (a c b : ℕ) (hb : 1 ≤ b)
    (L : ℝ) (hL1 : 1 ≤ L) (hLn : ((Fintype.card V : ℝ) ^ 2) < Real.exp (4 * L))
    (hno_cyc : ¬ ∃ C : Fin (c + 1) → List V,
      (∀ i, IsOneRootCycle D P (C i)) ∧
      ∀ i j, i ≠ j → ∀ v, v ∈ C i → v ∉ C j)
    (hdeg_sub : ∀ Y : Finset V, Y.Nonempty → Y ⊆ Finset.univ \ P →
      ∃ y ∈ Y, (Y.filter fun u => D.adj y u).card ≤ a)
    (hmiss : ∀ x ∈ Finset.univ \ P,
      ((Finset.univ \ P).filter fun u => D.adj x u).card ≤ a + 4 * (c + 1) →
      (P.filter fun p => ¬ D.adj x p).card ≤ b) :
    ∃ Z : Finset V,
      (Z.card : ℝ) ≤ 69 * (b : ℝ) * (c : ℝ) * L ∧
      (∀ x ∈ (Finset.univ \ P) \ Z,
        (P.filter fun p => IsOriginInDel D P Z p x).card < 4 * b) ∧
      (∀ cyc : List V, ¬ IsOneRootCycleInDel D P Z cyc) := by
  let X : Finset V := Finset.univ \ P
  let ℓ : ℕ := 4 * (c + 1)
  let W : Finset V := X.filter fun x => (X.filter fun u => D.adj x u).card ≤ a + ℓ
  -- Step 1: Construct a `(v, W)`-fan of size `ℓ` in `D[X]` for every `v ∈ X \ W`, and its end map `wEnd`.
  have hfan_exists : ∀ v ∈ X \ W,
      ∃ F : Fin ℓ → List V,
        (∀ i : Fin ℓ, ∃ hne : F i ≠ [], (F i).Nodup ∧ IsWalk D (F i) ∧
          (F i).head hne = v ∧ (F i).getLast hne ∈ W ∧ ∀ u ∈ F i, u ∈ X) ∧
        (∀ i j : Fin ℓ, i ≠ j → ∀ u : V, u ∈ F i → u ∈ F j → u = v) := by
    intro v hv
    have hvX : v ∈ X := (Finset.mem_sdiff.mp hv).1
    have hvW : v ∉ W := (Finset.mem_sdiff.mp hv).2
    let DX : Digraph {u : V // u ∈ X} := D.induce X
    let vsub : {u : V // u ∈ X} := ⟨v, hvX⟩
    let Wsub : Finset {u : V // u ∈ X} := W.attach.map
      ⟨fun x : {u : V // u ∈ W} => (⟨x.1, (Finset.mem_filter.mp x.2).1⟩ : {u : V // u ∈ X}),
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
    have hv_not_Wsub : vsub ∉ Wsub := by
      intro hm
      rcases Finset.mem_map.mp hm with ⟨⟨x, hx⟩, _, hxeq⟩
      have hsubeq : (⟨x, (Finset.mem_filter.mp hx).1⟩ : {u : V // u ∈ X}) = ⟨v, hvX⟩ := hxeq
      exact hvW (Subtype.mk.inj hsubeq ▸ hx)
    have hsepX : ∀ Zv : Finset {u : V // u ∈ X}, vsub ∉ Zv →
        IsABSeparator DX {vsub} Wsub Zv → ℓ ≤ Zv.card := by
      intro Zv hvZv hZv
      by_contra hlt
      push Not at hlt
      let DXZ : Digraph {u : V // u ∈ X} :=
        { adj := fun x y => DX.adj x y ∧ x ∉ Zv ∧ y ∉ Zv
          loopless := fun x h => DX.loopless x h.1 }
      let Ysub : Finset {u : V // u ∈ X} := Finset.univ.filter fun u => DXZ.Reaches vsub u
      let Y : Finset V := Ysub.image Subtype.val
      have hvY : vsub ∈ Ysub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hYne : Y.Nonempty := ⟨v, Finset.mem_image.mpr ⟨vsub, hvY, rfl⟩⟩
      have hYX : Y ⊆ X := fun u hu => by
        rcases Finset.mem_image.mp hu with ⟨s, _, rfl⟩; exact s.2
      obtain ⟨y, hyY, hydeg⟩ := hdeg_sub Y hYne hYX
      rcases Finset.mem_image.mp hyY with ⟨ysub, hysub, rfl⟩
      have hy_not_Wsub : ysub ∉ Wsub := by
        intro hyW
        have hr : DXZ.Reaches vsub ysub := (Finset.mem_filter.mp hysub).2
        obtain ⟨p, hpne, hpnd, hpw, hph, hpl⟩ := reaches_iff_exists_dirPath.mp hr
        have hpDX : IsDirWalk DX p := isDirWalk_mono (fun _ _ (h : DXZ.adj _ _) => h.1) hpw
        have hp_avoid : ∀ u ∈ p, u ∉ Zv := by
          cases p with
          | nil => exact (hpne rfl).elim
          | cons a t =>
            simp only [List.head_cons] at hph
            subst hph
            intro u hu
            rcases List.mem_cons.mp hu with rfl | ht
            · exact hvZv
            · have hgo : ∀ (x : {u : V // u ∈ X}) (l : List {u : V // u ∈ X}),
                  IsDirWalk DXZ (x :: l) → ∀ z ∈ l, z ∉ Zv := by
                intro x l
                induction l generalizing x with
                | nil => intro _ _ hz; simp at hz
                | cons b rest ih =>
                  intro hwl z hz
                  rcases List.mem_cons.mp hz with rfl | hzr
                  · exact hwl.1.2.2
                  · exact ih b hwl.2 z hzr
              exact hgo vsub t hpw u ht
        obtain ⟨u, hup, huZv⟩ := hZv p ⟨hpne, hpnd, (isDirWalk_iff_isWalk DX).mp hpDX,
          by simp [hph], by simpa [hpl] using hyW⟩
        exact hp_avoid u hup huZv
      have hy_not_W : ysub.1 ∉ W := fun h => hy_not_Wsub (Finset.mem_map.mpr ⟨⟨ysub.1, h⟩, Finset.mem_attach _ _, rfl⟩)
      have hy_deg_X : a + ℓ < (X.filter fun u => D.adj ysub.1 u).card := by
        have h := Finset.mem_filter.not.mp (show ysub.1 ∉ W from hy_not_W)
        push Not at h
        exact h ysub.2
      have hsub_union : X.filter (fun u => D.adj ysub.1 u) ⊆
          (Y.filter fun u => D.adj ysub.1 u) ∪ (Zv.image Subtype.val) := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huX, hyu⟩
        by_cases huZv : (⟨u, huX⟩ : {z : V // z ∈ X}) ∈ Zv
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨u, huX⟩, huZv, rfl⟩)
        · have hy_not_Zv : ysub ∉ Zv := by
            have hr : DXZ.Reaches vsub ysub := (Finset.mem_filter.mp hysub).2
            induction hr with
            | refl => exact hvZv
            | @tail b c _ hbc => exact hbc.2.2
          have hru : DXZ.Reaches vsub ⟨u, huX⟩ :=
            (Finset.mem_filter.mp hysub).2.trans (Relation.ReflTransGen.single ⟨hyu, hy_not_Zv, huZv⟩)
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨⟨u, huX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩, rfl⟩, hyu⟩)
      have hcard_le := (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
      have hZv_img : (Zv.image Subtype.val).card ≤ Zv.card := Finset.card_image_le
      omega
    obtain ⟨Fsub, hFp, hFd⟩ := directed_menger_fan DX vsub Wsub hv_not_Wsub ℓ hsepX
    refine ⟨fun i => (Fsub i).map Subtype.val, ?_, ?_⟩
    · intro i
      rcases hFp i with ⟨hne, hnd, hw, hh, hl⟩
      refine ⟨by rw [← List.length_pos_iff_ne_nil, List.length_map]; exact List.length_pos_iff_ne_nil.mpr hne,
        hnd.map Subtype.val_injective,
        isWalk_map' Subtype.val (fun _ _ h => h) hw,
        by rw [List.head_map]; simpa [vsub] using congrArg Subtype.val (Finset.mem_singleton.mp hh),
        ?_, ?_⟩
      · rw [List.getLast_map]
        rcases Finset.mem_map.mp hl with ⟨⟨x, hxW⟩, _, hxeq⟩
        exact hxeq ▸ hxW
      · intro u hu
        rcases List.mem_map.mp hu with ⟨s, _, rfl⟩
        exact s.2
    · intro i j hij u hui huj
      rcases List.mem_map.mp hui with ⟨si, hsi, rfl⟩
      rcases List.mem_map.mp huj with ⟨sj, hsj, hsjeq⟩
      have hseq : si = sj := Subtype.ext hsjeq.symm
      subst hseq
      exact congrArg Subtype.val (hFd i j hij si hsi hsj)
  let wEnd : V → Fin ℓ → V := fun v i =>
    if hv : v ∈ X \ W then
      (hfan_exists v hv).choose i |>.getLast ((hfan_exists v hv).choose_spec.1 i).choose
    else v
  have hwEnd_mem_W : ∀ v ∈ X, ∀ i : Fin ℓ, wEnd v i ∈ W := by
    intro v hvX i
    by_cases hv : v ∈ X \ W
    · simp only [wEnd, hv, ↓reduceDIte]
      exact ((hfan_exists v hv).choose_spec.1 i).choose_spec.2.2.2.1
    · simp only [wEnd, hv, ↓reduceDIte]
      by_contra hnotW
      exact hv (Finset.mem_sdiff.mpr ⟨hvX, hnotW⟩)
  -- Define `Nv v` = roots missed by `wEnd v i` for more than `ℓ / 4 = c + 1` indices `i`.
  let Nv : V → Finset V := fun v =>
    P.filter fun p => c + 1 < (Finset.univ.filter fun i : Fin ℓ => ¬ D.adj (wEnd v i) p).card
  have hNv_lt : ∀ v ∈ X, (Nv v).card < 4 * b := by
    intro v hvX
    have hsum_lo : (c + 2) * (Nv v).card ≤
        ∑ p ∈ Nv v, (Finset.univ.filter fun i : Fin ℓ => ¬ D.adj (wEnd v i) p).card := by
      calc (c + 2) * (Nv v).card = ∑ _p ∈ Nv v, (c + 2) := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
    have hswap :
        ∑ p ∈ Nv v, (Finset.univ.filter fun i : Fin ℓ => ¬ D.adj (wEnd v i) p).card =
        ∑ i : Fin ℓ, ((Nv v).filter fun p => ¬ D.adj (wEnd v i) p).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hsum_hi : ∑ i : Fin ℓ, ((Nv v).filter fun p => ¬ D.adj (wEnd v i) p).card ≤ ℓ * b := by
      calc ∑ i : Fin ℓ, ((Nv v).filter fun p => ¬ D.adj (wEnd v i) p).card
          ≤ ∑ _i : Fin ℓ, b := Finset.sum_le_sum fun i _ => by
            have hwW := hwEnd_mem_W v hvX i
            have hwX := (Finset.mem_filter.mp hwW).1
            have hwdeg := (Finset.mem_filter.mp hwW).2
            exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
              (hmiss (wEnd v i) hwX hwdeg)
        _ = ℓ * b := by simp [ℓ]
    have hineq : (c + 2) * (Nv v).card ≤ 4 * (c + 1) * b := by
      have heq : ℓ * b = 4 * (c + 1) * b := rfl
      rw [hswap] at hsum_lo
      exact le_trans hsum_lo (heq ▸ hsum_hi)
    by_contra hge; push Not at hge
    nlinarith
  -- Step 2: Greedy sample family `Φ : Fin N → Finset V` with `N = ⌈64 * b * L⌉₊`.
  let N : ℕ := ⌈64 * (b : ℝ) * L⌉₊
  let qprob : ℝ := 1 / (8 * (b : ℝ))
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hq0 : 0 ≤ qprob := by positivity
  have hq1 : qprob ≤ 1 := by
    dsimp only [qprob]
    rw [div_le_one (by positivity)]
    linarith [show (1 : ℝ) ≤ (b : ℝ) by exact_mod_cast hb]
  let pairs : Finset (V × V) := (X ×ˢ P).filter fun vp => vp.2 ∉ Nv vp.1
  let isGood : V × V → Finset V → Prop := fun vp Φ =>
    vp.2 ∈ Φ ∧ c + 1 < (Finset.univ.filter fun i : Fin ℓ => ∀ r ∈ Φ, D.adj (wEnd vp.1 i) r).card
  have hgood_prob : ∀ vp ∈ pairs, (1 / (16 * (b : ℝ))) ≤
      prodExpect P (fun _ => qprob) (fun Φ => if isGood vp Φ then (1 : ℝ) else 0) := by
    rintro ⟨v, p⟩ hvp
    rcases Finset.mem_filter.mp hvp with ⟨hvpXP, hp_not_Nv⟩
    rcases Finset.mem_product.mp hvpXP with ⟨hvX, hpP⟩
    have hsplit : prodExpect P (fun _ => qprob) (fun Φ => if isGood (v, p) Φ then (1 : ℝ) else 0) =
        qprob * prodExpect (P.erase p) (fun _ => qprob)
          (fun Φ' => if c + 1 < (Finset.univ.filter fun i : Fin ℓ =>
            ∀ r ∈ insert p Φ', D.adj (wEnd v i) r).card then (1 : ℝ) else 0) := by
      have hPe : insert p (P.erase p) = P := Finset.insert_erase hpP
      conv_lhs => rw [← hPe]
      have hpe := prodExpect_insert (Y := P.erase p) (a := p) (Finset.notMem_erase p P) (fun _ => qprob)
        (fun Φ => if isGood (v, p) Φ then (1 : ℝ) else 0)
      have hpe' : prodExpect (insert p (P.erase p)) (fun _ => qprob)
          (fun Φ => if isGood (v, p) Φ then (1 : ℝ) else 0) =
          (1 - qprob) * prodExpect (P.erase p) (fun _ => qprob)
            (fun Φ => if isGood (v, p) Φ then (1 : ℝ) else 0) +
          qprob * prodExpect (P.erase p) (fun _ => qprob)
            (fun Φ => if isGood (v, p) (insert p Φ) then (1 : ℝ) else 0) := by
        convert hpe
      rw [hpe']
      have h0 : prodExpect (P.erase p) (fun _ => qprob)
          (fun Φ' => if isGood (v, p) Φ' then (1 : ℝ) else 0) = 0 := by
        refine (prodExpect_congr fun Φ' hΦ' => ?_).trans (prodExpect_const _ _ 0)
        have hnot : p ∉ Φ' := fun h => Finset.notMem_erase p P (hΦ' h)
        simp [isGood, hnot]
      rw [h0, mul_zero, zero_add]
      congr 1
      exact prodExpect_congr fun Φ' _ => by simp [isGood]
    rw [hsplit]
    let badCnt : Finset V → ℝ := fun Φ' =>
      ((Finset.univ.filter fun i : Fin ℓ => ∃ r ∈ insert p Φ', ¬ D.adj (wEnd v i) r).card : ℝ)
    have hE_bad : prodExpect (P.erase p) (fun _ => qprob) badCnt ≤ 3 * (ℓ : ℝ) / 8 := by
      have hrew : ∀ Φ', badCnt Φ' =
          ∑ i : Fin ℓ, (if ∃ r ∈ insert p Φ', ¬ D.adj (wEnd v i) r then (1 : ℝ) else 0) := by
        intro Φ'; dsimp only [badCnt]; rw [Finset.card_filter]; push_cast; rfl
      change prodExpect (P.erase p) (fun _ => qprob) (fun Φ' => badCnt Φ') ≤ 3 * (ℓ : ℝ) / 8
      simp_rw [hrew]
      rw [prodExpect_sum]
      let I_p : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ => ¬ D.adj (wEnd v i) p
      have hIp_le : I_p.card ≤ c + 1 := by
        by_contra hgt; push Not at hgt
        exact hp_not_Nv (Finset.mem_filter.mpr ⟨hpP, hgt⟩)
      have hterm : ∀ i : Fin ℓ,
          prodExpect (P.erase p) (fun _ => qprob)
            (fun Φ' => if ∃ r ∈ insert p Φ', ¬ D.adj (wEnd v i) r then (1 : ℝ) else 0) ≤
          (if i ∈ I_p then (1 : ℝ) else 1 / 8) := by
        intro i
        by_cases hi : i ∈ I_p
        · simp only [hi, ↓reduceIte]
          calc prodExpect (P.erase p) (fun _ => qprob) _
              ≤ prodExpect (P.erase p) (fun _ => qprob) (fun _ => 1) :=
                prodExpect_mono (fun _ _ => ⟨hq0, hq1⟩) fun _ _ => by split_ifs <;> norm_num
            _ = 1 := prodExpect_const _ _ 1
        · simp only [hi, ↓reduceIte]
          have hdp : D.adj (wEnd v i) p := by
            by_contra hn; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
          let M_i : Finset V := (P.erase p).filter fun r => ¬ D.adj (wEnd v i) r
          have hMi_le : M_i.card ≤ b := by
            have hwW := hwEnd_mem_W v hvX i
            exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset p P)))
              (hmiss (wEnd v i) (Finset.mem_filter.mp hwW).1 (Finset.mem_filter.mp hwW).2)
          calc prodExpect (P.erase p) (fun _ => qprob)
                  (fun Φ' => if ∃ r ∈ insert p Φ', ¬ D.adj (wEnd v i) r then (1 : ℝ) else 0)
              ≤ prodExpect (P.erase p) (fun _ => qprob)
                  (fun Φ' => ∑ r ∈ M_i, if r ∈ Φ' then (1 : ℝ) else 0) :=
                prodExpect_mono (fun _ _ => ⟨hq0, hq1⟩) fun Φ' hΦ' => by
                  split_ifs with hex
                  · obtain ⟨r, hr, hnr⟩ := hex
                    have hrp : r ≠ p := fun h => hnr (h ▸ hdp)
                    have hrΦ' : r ∈ Φ' := (Finset.mem_insert.mp hr).resolve_left hrp
                    have hrMi : r ∈ M_i := Finset.mem_filter.mpr ⟨hΦ' hrΦ', hnr⟩
                    calc (1 : ℝ) = if r ∈ Φ' then 1 else 0 := by simp [hrΦ']
                      _ ≤ ∑ r' ∈ M_i, if r' ∈ Φ' then (1 : ℝ) else 0 :=
                        Finset.single_le_sum (f := fun r' => if r' ∈ Φ' then (1 : ℝ) else 0)
                          (fun _ _ => by split_ifs <;> norm_num) hrMi
                  · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            _ = ∑ r ∈ M_i, prodExpect (P.erase p) (fun _ => qprob)
                  (fun Φ' => if r ∈ Φ' then (1 : ℝ) else 0) := prodExpect_sum _ _ _ _
            _ = ∑ _r ∈ M_i, qprob := Finset.sum_congr rfl fun r hr =>
                (prodExpect_congr fun Φ' _ => by by_cases h : r ∈ Φ' <;> simp [h]).trans
                  (prodExpect_indicator_mem (Finset.mem_filter.mp hr).1 _)
            _ = (M_i.card : ℝ) * qprob := by simp
            _ ≤ (b : ℝ) * (1 / (8 * (b : ℝ))) := mul_le_mul_of_nonneg_right (by exact_mod_cast hMi_le) hq0
            _ = 1 / 8 := by field_simp
      calc ∑ i : Fin ℓ, prodExpect (P.erase p) (fun _ => qprob)
              (fun Φ' => if ∃ r ∈ insert p Φ', ¬ D.adj (wEnd v i) r then (1 : ℝ) else 0)
          ≤ ∑ i : Fin ℓ, (if i ∈ I_p then (1 : ℝ) else 1 / 8) := Finset.sum_le_sum fun i _ => hterm i
        _ = (I_p.card : ℝ) * (7 / 8) + (ℓ : ℝ) / 8 := by
            have h1 : ∀ i : Fin ℓ, (if i ∈ I_p then (1 : ℝ) else 1 / 8) =
                (if i ∈ I_p then (7 / 8 : ℝ) else 0) + 1 / 8 := fun i => by split_ifs <;> norm_num
            simp_rw [h1, Finset.sum_add_distrib]
            have h2 : ∑ i : Fin ℓ, (if i ∈ I_p then (7 / 8 : ℝ) else 0) = (I_p.card : ℝ) * (7 / 8) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]; simp
            rw [h2]; simp [ℓ]; ring
        _ ≤ ((c + 1 : ℕ) : ℝ) * (7 / 8) + (ℓ : ℝ) / 8 := by
            have : (I_p.card : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast hIp_le
            linarith
        _ ≤ 3 * (ℓ : ℝ) / 8 := by
            have hℓr : (ℓ : ℝ) = 4 * ((c + 1 : ℕ) : ℝ) := by dsimp only [ℓ]; push_cast; ring
            linarith
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by dsimp only [ℓ]; omega)
    have hmarkov := prodExpect_markov (Y := P.erase p) (p := fun _ => qprob) (f := badCnt)
      (a := 3 * (ℓ : ℝ) / 4) (fun _ _ => ⟨hq0, hq1⟩) (fun _ _ => Nat.cast_nonneg _)
      (by linarith)
    have hbad_le : prodExpect (P.erase p) (fun _ => qprob)
        (fun Φ' => if 3 * (ℓ : ℝ) / 4 ≤ badCnt Φ' then (1 : ℝ) else 0) ≤ 1 / 2 := by
      calc _ ≤ prodExpect (P.erase p) (fun _ => qprob) badCnt / (3 * (ℓ : ℝ) / 4) := hmarkov
        _ ≤ (3 * (ℓ : ℝ) / 8) / (3 * (ℓ : ℝ) / 4) :=
          div_le_div_of_nonneg_right hE_bad (by linarith)
        _ = 1 / 2 := by
          have : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓ_pos
          field_simp; ring
    have hgood_ge : (1 / 2 : ℝ) ≤ prodExpect (P.erase p) (fun _ => qprob)
        (fun Φ' => if c + 1 < (Finset.univ.filter fun i : Fin ℓ =>
          ∀ r ∈ insert p Φ', D.adj (wEnd v i) r).card then (1 : ℝ) else 0) := by
      have hcomp : ∀ Φ',
          (if 3 * (ℓ : ℝ) / 4 ≤ badCnt Φ' then (1 : ℝ) else 0) +
          (if c + 1 < (Finset.univ.filter fun i : Fin ℓ =>
            ∀ r ∈ insert p Φ', D.adj (wEnd v i) r).card then (1 : ℝ) else 0) ≥ 1 := by
        intro Φ'
        have htot : (Finset.univ.filter fun i : Fin ℓ => ∃ r ∈ insert p Φ', ¬ D.adj (wEnd v i) r).card +
            (Finset.univ.filter fun i : Fin ℓ => ∀ r ∈ insert p Φ', D.adj (wEnd v i) r).card = ℓ := by
          have h := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin ℓ)))
            (p := fun i => ∃ r ∈ insert p Φ', ¬ D.adj (wEnd v i) r)
          simp only [Finset.card_univ, Fintype.card_fin] at h
          have heq : Finset.univ.filter (fun i : Fin ℓ => ¬ ∃ r ∈ insert p Φ', ¬ D.adj (wEnd v i) r) =
              Finset.univ.filter (fun i : Fin ℓ => ∀ r ∈ insert p Φ', D.adj (wEnd v i) r) := by
            ext i; simp
          rwa [heq] at h
        by_cases hlt : c + 1 < (Finset.univ.filter fun i : Fin ℓ =>
            ∀ r ∈ insert p Φ', D.adj (wEnd v i) r).card
        · have h1nn : (0 : ℝ) ≤ if 3 * (ℓ : ℝ) / 4 ≤ badCnt Φ' then 1 else 0 := by split_ifs <;> norm_num
          have h2eq : (if c + 1 < (Finset.univ.filter fun i : Fin ℓ =>
            ∀ r ∈ insert p Φ', D.adj (wEnd v i) r).card then (1 : ℝ) else 0) = 1 :=
            ite_eq_left hlt
          linarith
        · push Not at hlt
          have hge : 3 * (ℓ : ℝ) / 4 ≤ badCnt Φ' := by
            dsimp only [badCnt]
            have h1 : 3 * (c + 1) ≤ (Finset.univ.filter fun i : Fin ℓ =>
                ∃ r ∈ insert p Φ', ¬ D.adj (wEnd v i) r).card := by
              have hℓn : ℓ = 4 * (c + 1) := rfl; omega
            have h1r : ((3 * (c + 1) : ℕ) : ℝ) ≤
                ((Finset.univ.filter fun i : Fin ℓ => ∃ r ∈ insert p Φ', ¬ D.adj (wEnd v i) r).card : ℝ) := by
              exact_mod_cast h1
            have hℓr : (ℓ : ℝ) = 4 * ((c + 1 : ℕ) : ℝ) := by dsimp only [ℓ]; push_cast; ring
            push_cast at h1r hℓr ⊢; linarith
          have h1eq : (if 3 * (ℓ : ℝ) / 4 ≤ badCnt Φ' then (1 : ℝ) else 0) = 1 := by simp [hge]
          have h2nn : (0 : ℝ) ≤ if c + 1 < (Finset.univ.filter fun i : Fin ℓ =>
            ∀ r ∈ insert p Φ', D.adj (wEnd v i) r).card then 1 else 0 := by split_ifs <;> norm_num
          linarith
      have hsum_ge : 1 ≤ prodExpect (P.erase p) (fun _ => qprob)
          (fun Φ' => if 3 * (ℓ : ℝ) / 4 ≤ badCnt Φ' then (1 : ℝ) else 0) +
          prodExpect (P.erase p) (fun _ => qprob)
          (fun Φ' => if c + 1 < (Finset.univ.filter fun i : Fin ℓ =>
            ∀ r ∈ insert p Φ', D.adj (wEnd v i) r).card then (1 : ℝ) else 0) := by
        rw [← prodExpect_add]
        conv_lhs => rw [← prodExpect_const (P.erase p) (fun _ => qprob) 1]
        exact prodExpect_mono (fun _ _ => ⟨hq0, hq1⟩) fun Φ' _ => hcomp Φ'
      linarith
    calc 1 / (16 * (b : ℝ)) = qprob * (1 / 2) := by dsimp only [qprob]; ring
      _ ≤ qprob * _ := mul_le_mul_of_nonneg_left hgood_ge hq0
  have hpairs_bound : (pairs.card : ℝ) * Real.exp (-(1 / (16 * (b : ℝ))) * N) < 1 := by
    have hpc : (pairs.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      have hle : pairs.card ≤ Fintype.card V * Fintype.card V := by
        calc pairs.card ≤ (X ×ˢ P).card := Finset.card_filter_le _ _
          _ = X.card * P.card := Finset.card_product X P
          _ ≤ Fintype.card V * Fintype.card V :=
            Nat.mul_le_mul (Finset.card_le_univ X) (Finset.card_le_univ P)
      calc (pairs.card : ℝ) ≤ ((Fintype.card V * Fintype.card V : ℕ) : ℝ) := by exact_mod_cast hle
        _ = (Fintype.card V : ℝ) ^ 2 := by push_cast; ring
    have hNge : 64 * (b : ℝ) * L ≤ (N : ℝ) := Nat.le_ceil _
    have hexp_le : Real.exp (-(1 / (16 * (b : ℝ))) * N) ≤ Real.exp (-4 * L) := by
      apply Real.exp_le_exp.mpr
      have : 4 * L ≤ (1 / (16 * (b : ℝ))) * N := by
        have hbne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
        calc 4 * L = (1 / (16 * (b : ℝ))) * (64 * (b : ℝ) * L) := by field_simp; ring
          _ ≤ (1 / (16 * (b : ℝ))) * N := mul_le_mul_of_nonneg_left hNge (by positivity)
      linarith
    calc (pairs.card : ℝ) * Real.exp (-(1 / (16 * (b : ℝ))) * N)
        ≤ (Fintype.card V : ℝ) ^ 2 * Real.exp (-4 * L) :=
          mul_le_mul hpc hexp_le (le_of_lt (Real.exp_pos _)) (sq_nonneg _)
      _ < Real.exp (4 * L) * Real.exp (-4 * L) :=
          mul_lt_mul_of_pos_right hLn (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; simp
  obtain ⟨Φ, hΦsub, hΦcov⟩ := exists_good_sample_family P qprob hq0 hq1 pairs isGood
    (1 / (16 * (b : ℝ))) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (b : ℝ) by exact_mod_cast hb])
    (fun vp hvp => by
      have h := hgood_prob vp hvp
      exact le_trans h (le_of_eq (prodExpect_congr fun Φ _ => by by_cases hg : isGood vp Φ <;> simp [hg])))
    N hpairs_bound
  -- Step 3: Build `D⁻` (delete arcs entering `P`) and separators `Z_j` of size `≤ c`.
  let Dminus : Digraph V :=
    { adj := fun x y => D.adj x y ∧ y ∉ P
      loopless := fun x h => D.loopless x h.1 }
  have hDminus_tail : ∀ {q : List V} (hne : q ≠ []), IsWalk Dminus q → ∀ u ∈ q.tail, u ∉ P := by
    intro q
    induction q with
    | nil => intro hne; exact (hne rfl).elim
    | cons x t ih =>
      intro _ hw u hu
      cases t with
      | nil => simp at hu
      | cons y ys =>
        rcases List.mem_cons.mp hu with rfl | hys
        · exact hw.1.2
        · exact ih (List.cons_ne_nil y ys) hw.2 u hys
  let Wj : Fin N → Finset V := fun j => W.filter fun w => ∀ r ∈ Φ j, D.adj w r
  have hZj_exists : ∀ j : Fin N, ∃ Zj : Finset V, Zj.card ≤ c ∧ IsABSeparator Dminus (Φ j) (Wj j) Zj := by
    intro j
    by_contra hno
    push Not at hno
    obtain ⟨Lnk, hLp, hLd⟩ := directed_menger Dminus (Φ j) (Wj j) (c + 1)
      (fun Zj hZj => by
        by_contra hlt; push Not at hlt
        exact hno Zj (by omega) hZj)
    apply hno_cyc
    refine ⟨Lnk, fun i => ?_, hLd⟩
    rcases hLp i with ⟨hne, hnd, hw, hh, hl⟩
    have hhP : (Lnk i).head hne ∈ P := hΦsub j hh
    have hlW : (Lnk i).getLast hne ∈ Wj j := hl
    have hl_not_P : (Lnk i).getLast hne ∉ P :=
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hlW).1).1).2
    have hclose : D.adj ((Lnk i).getLast hne) ((Lnk i).head hne) :=
      (Finset.mem_filter.mp hlW).2 _ hh
    have hinter : (Lnk i).toFinset ∩ P = {(Lnk i).head hne} := by
      ext u
      simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨huL, huP⟩
        have hhd_eq : ∀ (l : List V) (hl : l ≠ []), IsWalk Dminus l →
            ∀ z ∈ l, z ∈ P → z = l.head hl := by
          intro l hl hwl z hz hzP
          cases l with
          | nil => exact (hl rfl).elim
          | cons x t =>
            rcases List.mem_cons.mp hz with rfl | ht
            · rfl
            · exact (hDminus_tail hl hwl z ht hzP).elim
        exact hhd_eq (Lnk i) hne hw u huL huP
      · rintro rfl
        exact ⟨List.head_mem hne, hhP⟩
    exact ⟨⟨hne, hnd, isWalk_mono' (fun _ _ (h : Dminus.adj _ _) => h.1) hw, hclose⟩, by simp [hinter]⟩
  let Zj : Fin N → Finset V := fun j => (hZj_exists j).choose
  let Z0 : Finset V := Finset.univ.biUnion Zj
  have hZ0_card : Z0.card ≤ c * N := by
    calc Z0.card ≤ ∑ j : Fin N, (Zj j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin N, c := Finset.sum_le_sum fun j _ => (hZj_exists j).choose_spec.1
      _ = c * N := by simp [mul_comm]
  -- Step 4: Every origin of `v ∈ X \ Z0` in `D - Z0` belongs to `Nv v`.
  have horig_sub : ∀ v ∈ X \ Z0, ∀ p : V, IsOriginInDel D P Z0 p v → p ∈ Nv v := by
    intro v hv p horig
    have hvX : v ∈ X := (Finset.mem_sdiff.mp hv).1
    have hvZ0 : v ∉ Z0 := (Finset.mem_sdiff.mp hv).2
    by_contra hp_not_Nv
    rcases horig with ⟨hpPZ0, _, _, q, hqne, hqnd, hqw, hqh, hql, hqavoid, hqtail⟩
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hpPZ0).1
    have hvp_mem : (v, p) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvX, hpP⟩, hp_not_Nv⟩
    obtain ⟨j, hpΦj, hmany⟩ := hΦcov (v, p) hvp_mem
    have hq_Dm : IsWalk Dminus q := by
      have hgo : ∀ (l : List V), IsWalk D l → (∀ u ∈ l.tail, u ∉ P) → IsWalk Dminus l := by
        intro l
        induction l with
        | nil => intro _ _; trivial
        | cons x t ih =>
          intro hw htl
          cases t with
          | nil => trivial
          | cons y ys =>
            exact ⟨⟨hw.1, htl y List.mem_cons_self⟩,
              ih hw.2 (fun u hu => htl u (List.mem_cons_of_mem y hu))⟩
      exact hgo q hqw hqtail
    have hq_av_Zj : ∀ u ∈ q, u ∉ Zj j := fun u hu hmem =>
      hqavoid u hu (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hmem⟩)
    by_cases hvW : v ∈ W
    · have hv_in_Wj : v ∈ Wj j := by
        refine Finset.mem_filter.mpr ⟨hvW, ?_⟩
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by
          have hmany' : c + 1 < (Finset.univ.filter fun i : Fin ℓ =>
            ∀ r ∈ Φ j, D.adj (wEnd v i) r).card := hmany
          omega : 0 < (Finset.univ.filter fun i : Fin ℓ =>
          ∀ r ∈ Φ j, D.adj (wEnd v i) r).card)
        have hv_not : ¬ (v ∈ X ∧ v ∉ W) := fun h => h.2 hvW
        simpa [wEnd, hv_not] using (Finset.mem_filter.mp hi₀).2
      obtain ⟨u, huq, huZj⟩ := (hZj_exists j).choose_spec.2 q
        ⟨hqne, hqnd, hq_Dm, hqh.symm ▸ hpΦj, hql.symm ▸ hv_in_Wj⟩
      exact hq_av_Zj u huq huZj
    · have hvXW : v ∈ X \ W := Finset.mem_sdiff.mpr ⟨hvX, hvW⟩
      let goodI : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ =>
        ∀ r ∈ Φ j, D.adj (wEnd v i) r
      let Fv := (hfan_exists v hvXW).choose
      have hFv_spec := (hfan_exists v hvXW).choose_spec
      have hex_av : ∃ i ∈ goodI, ∀ u ∈ Fv i, u ∉ Zj j := by
        by_contra hall
        push Not at hall
        have hbad : ∀ i ∈ goodI, ∃ u ∈ Zj j, u ∈ Fv i ∧ u ≠ v := by
          intro i hi
          obtain ⟨u, huF, huZ⟩ := hall i hi
          refine ⟨u, huZ, huF, fun huv => hvZ0 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, huv ▸ huZ⟩)⟩
        let pick : Fin ℓ → V := fun i => if h : i ∈ goodI then (hbad i h).choose else v
        have hpick_eq : ∀ (x : Fin ℓ) (hx : x ∈ goodI), pick x = (hbad x hx).choose := fun x hx => by
          dsimp only [pick]; split_ifs; rfl
        have hle : goodI.card ≤ (Zj j).card := by
          refine Finset.card_le_card_of_injOn pick ?_ ?_
          · intro i hi
            change pick i ∈ Zj j
            rw [hpick_eq i hi]
            exact (hbad i hi).choose_spec.1
          · intro i hi k hk heq
            rw [hpick_eq i hi, hpick_eq k hk] at heq
            by_contra hik
            have h1 := (hbad i hi).choose_spec.2.1
            have h2 := (hbad k hk).choose_spec.2.1
            have h3 := (hbad i hi).choose_spec.2.2
            have h2' : (hbad i hi).choose ∈ Fv k := by rwa [heq]
            exact h3 (hFv_spec.2 i k hik _ h1 h2')
        have hZjc : (Zj j).card ≤ c := (hZj_exists j).choose_spec.1
        have hgood_gt : c + 1 < goodI.card := hmany
        omega
      obtain ⟨i, hi_good, hFi_av⟩ := hex_av
      have hFi_spec := (hFv_spec.1 i).choose_spec
      have hFi_ne : Fv i ≠ [] := (hFv_spec.1 i).choose
      have hFi_w : IsWalk Dminus (Fv i) := by
        have hgo : ∀ (l : List V), IsWalk D l → (∀ u ∈ l, u ∈ X) → IsWalk Dminus l := by
          intro l
          induction l with
          | nil => intro _ _; trivial
          | cons x t ih =>
            intro hw hall
            cases t with
            | nil => trivial
            | cons y ys =>
              exact ⟨⟨hw.1, (Finset.mem_sdiff.mp (hall y (List.mem_cons_of_mem x List.mem_cons_self))).2⟩,
                ih hw.2 (fun u hu => hall u (List.mem_cons_of_mem x hu))⟩
        exact hgo (Fv i) hFi_spec.2.1 hFi_spec.2.2.2.2
      have hjoin : q.getLast hqne = (Fv i).head hFi_ne := hql.trans hFi_spec.2.2.1.symm
      let wlk : List V := q.dropLast ++ Fv i
      have hwlk_ne : wlk ≠ [] := List.append_ne_nil_of_right_ne_nil _ hFi_ne
      have hwlk_w : IsWalk Dminus wlk := isWalk_dropLast_append' hqne hFi_ne hq_Dm hFi_w hjoin
      obtain ⟨q', hq'ne, hq'nd, hq'w, hq'h, hq'l, hq'sub⟩ := simplePath_of_walk hwlk_ne hwlk_w
      have hwlk_head : wlk.head hwlk_ne = p := (head_dropLast_append' hqne hFi_ne hjoin).trans hqh
      have hwlk_last : wlk.getLast hwlk_ne ∈ Wj j := by
        rw [List.getLast_append_of_ne_nil _ hFi_ne]
        refine Finset.mem_filter.mpr ⟨hFi_spec.2.2.2.1, ?_⟩
        have heq : (Fv i).getLast hFi_ne = wEnd v i := by
          dsimp only [wEnd]; simp only [hvXW, ↓reduceDIte]; rfl
        rw [heq]
        exact (Finset.mem_filter.mp hi_good).2
      obtain ⟨u, huq', huZj⟩ := (hZj_exists j).choose_spec.2 q'
        ⟨hq'ne, hq'nd, hq'w, hq'h.trans hwlk_head |>.symm ▸ hpΦj, hq'l.symm ▸ hwlk_last⟩
      rcases mem_dropLast_append_sub (hq'sub u huq') with huq | huF
      · exact hq_av_Zj u huq huZj
      · exact hFi_av u huF huZj
  -- Step 5: Take a maximal disjoint family of one-root cycles in `D - Z0` and add origins of predecessors.
  have hmax_cyc : ∃ (k : ℕ) (C : Fin k → List V),
      (∀ i, IsOneRootCycleInDel D P Z0 (C i)) ∧
      (∀ i j, i ≠ j → ∀ v, v ∈ C i → v ∉ C j) ∧
      (∀ cyc : List V, IsOneRootCycleInDel D P Z0 cyc → ∃ i : Fin k, ∃ y ∈ cyc, y ∈ C i) := by
    let S : Set ℕ := {k : ℕ | ∃ C : Fin k → List V,
      (∀ i, IsOneRootCycleInDel D P Z0 (C i)) ∧ ∀ i j, i ≠ j → ∀ v, v ∈ C i → v ∉ C j}
    have h0 : 0 ∈ S := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have hbdd : ∀ k ∈ S, k ≤ c := by
      rintro k ⟨C, hC, hCd⟩
      by_contra hgt; push Not at hgt
      apply hno_cyc
      exact ⟨fun i => C (Fin.castLE hgt i),
        fun i => ⟨(hC _).1, (hC _).2.2⟩,
        fun i j hij => hCd _ _ (fun h => hij (Fin.castLE_injective hgt h))⟩
    have hmem : sSup S ∈ S := Nat.sSup_mem ⟨0, h0⟩ ⟨c, hbdd⟩
    obtain ⟨C, hC, hCd⟩ := hmem
    refine ⟨sSup S, C, hC, hCd, ?_⟩
    intro cyc hcyc
    by_contra hdisj
    push Not at hdisj
    let C' : Fin (sSup S + 1) → List V := Fin.snoc C cyc
    have hC'_mem : sSup S + 1 ∈ S := by
      refine ⟨C', fun i => Fin.lastCases (by simpa [C'] using hcyc) (fun j => by simpa [C'] using hC j) i, ?_⟩
      intro i j hij v hvi hvj
      revert hij hvi hvj
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases (fun hij => (hij rfl).elim) ?_ j
        · intro j' _ hvi hvj
          simp only [C', Fin.snoc_last, Fin.snoc_castSucc] at hvi hvj
          exact hdisj j' v hvi hvj
      · intro i'
        refine Fin.lastCases ?_ ?_ j
        · intro _ hvi hvj
          simp only [C', Fin.snoc_last, Fin.snoc_castSucc] at hvi hvj
          exact hdisj i' v hvj hvi
        · intro j' hij hvi hvj
          exact hCd i' j' (fun h => hij (congrArg Fin.castSucc h)) v
            (by simpa [C', Fin.snoc_castSucc] using hvi) (by simpa [C', Fin.snoc_castSucc] using hvj)
    have h1 := hbdd (sSup S + 1) hC'_mem
    have h2 : sSup S + 1 ≤ sSup S := le_csSup ⟨c, hbdd⟩ hC'_mem
    omega
  obtain ⟨k, C, hC, hCd, hCmax⟩ := hmax_cyc
  have hk_le_c : k ≤ c := by
    by_contra hgt; push Not at hgt
    exact hno_cyc ⟨fun i => C (Fin.castLE hgt i),
      fun i => ⟨(hC _).1, (hC _).2.2⟩,
      fun i j hij => hCd _ _ (fun h => hij (Fin.castLE_injective hgt h))⟩
  -- For each cycle `C i`, extract its unique root `p_i`, rotated cycle `cRot i`, and predecessor `x_i`.
  have hrot_i : ∀ i : Fin k, ∃ (p x : V) (cr : List V) (hne : cr ≠ []),
      p ∈ P ∧ p ∉ Z0 ∧ x ∈ X \ Z0 ∧
      IsDirectedCycle D cr ∧ cr.head hne = p ∧ cr.getLast hne = x ∧
      (∀ u, u ∈ cr ↔ u ∈ C i) ∧ (∀ u ∈ cr.tail, u ∉ P) ∧ (∀ u ∈ cr, u ∉ Z0) := by
    intro i
    rcases hC i with ⟨hcyc, hnotZ0, hcard1⟩
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ (C i).toFinset ∩ P := hp_eq ▸ Finset.mem_singleton_self p
    have hpC : p ∈ C i := List.mem_toFinset.mp (Finset.mem_inter.mp hp_mem).1
    have hpP : p ∈ P := (Finset.mem_inter.mp hp_mem).2
    have hpZ0 : p ∉ Z0 := hnotZ0 p hpC
    obtain ⟨cr, hcrne, hcrcyc, hcrh, hcrmem⟩ := rotate_dirCycle_to_mem hcyc hpC
    set x := cr.getLast hcrne
    have hxC : x ∈ C i := (hcrmem x).mp (List.getLast_mem hcrne)
    have hx_not_P : x ∉ P := by
      intro hxP
      have hxp : x = p := by
        have hm : x ∈ (C i).toFinset ∩ P := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hxC, hxP⟩
        rw [hp_eq] at hm; exact Finset.mem_singleton.mp hm
      have := hcrcyc.choose_spec.2.2
      rw [hcrh, show cr.getLast hcrne = x from rfl, hxp] at this
      exact D.loopless p this
    have htail_not_P : ∀ u ∈ cr.tail, u ∉ P := by
      intro u hu huP
      have hup : u = p := by
        have hm : u ∈ (C i).toFinset ∩ P :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ((hcrmem u).mp (List.mem_of_mem_tail hu)), huP⟩
        rw [hp_eq] at hm; exact Finset.mem_singleton.mp hm
      cases cr with
      | nil => exact (hcrne rfl).elim
      | cons a t =>
        have ha : a = p := by simpa [List.head_cons] using hcrh
        have hnd := (List.nodup_cons.mp hcrcyc.choose_spec.1).1
        exact hnd (by rw [ha, ← hup]; exact hu)
    exact ⟨p, x, cr, hcrne, hpP, hpZ0, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_not_P⟩, hnotZ0 x hxC⟩,
      hcrcyc, hcrh, rfl, hcrmem, htail_not_P, fun u hu => hnotZ0 u ((hcrmem u).mp hu)⟩
  let Zadd : Finset V := Finset.univ.biUnion fun i : Fin k =>
    P.filter fun p => IsOriginInDel D P Z0 p (hrot_i i).choose_spec.choose
  let Z : Finset V := Z0 ∪ Zadd
  refine ⟨Z, ?_, ?_, ?_⟩
  · have hZadd_card : Zadd.card ≤ 4 * b * c := by
      calc Zadd.card ≤ ∑ i : Fin k, (P.filter fun p =>
              IsOriginInDel D P Z0 p (hrot_i i).choose_spec.choose).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k, (4 * b) := Finset.sum_le_sum fun i _ => by
            have hx := (hrot_i i).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
            have hsub : P.filter (fun p => IsOriginInDel D P Z0 p (hrot_i i).choose_spec.choose) ⊆
                Nv (hrot_i i).choose_spec.choose :=
              fun p hp => horig_sub _ hx p (Finset.mem_filter.mp hp).2
            exact le_of_lt (lt_of_le_of_lt (Finset.card_le_card hsub) (hNv_lt _ (Finset.mem_sdiff.mp hx).1))
        _ = 4 * b * k := by simp [mul_comm]
        _ ≤ 4 * b * c := Nat.mul_le_mul_left _ hk_le_c
    have hZ_nat : Z.card ≤ c * N + 4 * b * c :=
      (Finset.card_union_le Z0 Zadd).trans (Nat.add_le_add hZ0_card hZadd_card)
    have hN_lt : (N : ℝ) ≤ 64 * (b : ℝ) * L + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hbr : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hcr : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hbc_ge : (c : ℝ) ≤ (b : ℝ) * (c : ℝ) := by nlinarith
    have hbcl : 5 * (b : ℝ) * (c : ℝ) ≤ 5 * (b : ℝ) * (c : ℝ) * L := by
      have : 0 ≤ 5 * (b : ℝ) * (c : ℝ) := by positivity
      nlinarith
    calc (Z.card : ℝ) ≤ (c : ℝ) * (N : ℝ) + 4 * (b : ℝ) * (c : ℝ) := by exact_mod_cast hZ_nat
      _ ≤ (c : ℝ) * (64 * (b : ℝ) * L + 1) + 4 * (b : ℝ) * (c : ℝ) := by nlinarith
      _ = 64 * (b : ℝ) * (c : ℝ) * L + (c : ℝ) + 4 * (b : ℝ) * (c : ℝ) := by ring
      _ ≤ 64 * (b : ℝ) * (c : ℝ) * L + 5 * (b : ℝ) * (c : ℝ) := by linarith
      _ ≤ 64 * (b : ℝ) * (c : ℝ) * L + 5 * (b : ℝ) * (c : ℝ) * L := by linarith
      _ = 69 * (b : ℝ) * (c : ℝ) * L := by ring
  · intro x hx
    have hxXZ0 : x ∈ X \ Z0 := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hx).1, fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)⟩
    have hsub : P.filter (fun p => IsOriginInDel D P Z p x) ⊆ Nv x := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hpPZ, hxP, hxZ, q, hqne, hqnd, hqw, hqh, hql, hqav, hqtl⟩
      refine horig_sub x hxXZ0 p ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hpPZ).1,
        fun h => (Finset.mem_sdiff.mp hpPZ).2 (Finset.mem_union_left _ h)⟩,
        hxP, fun h => hxZ (Finset.mem_union_left _ h), q, hqne, hqnd, hqw, hqh, hql,
        fun u hu h => hqav u hu (Finset.mem_union_left _ h), hqtl⟩
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (hNv_lt x (Finset.mem_sdiff.mp hx).1)
  · intro cyc hcycZ
    have hcycZ0 : IsOneRootCycleInDel D P Z0 cyc :=
      ⟨hcycZ.1, fun u hu h => hcycZ.2.1 u hu (Finset.mem_union_left _ h), hcycZ.2.2⟩
    obtain ⟨p', hp'_eq⟩ := Finset.card_eq_one.mp hcycZ.2.2
    have hp'_mem : p' ∈ cyc.toFinset ∩ P := hp'_eq ▸ Finset.mem_singleton_self p'
    have hp'cyc : p' ∈ cyc := List.mem_toFinset.mp (Finset.mem_inter.mp hp'_mem).1
    have hp'P : p' ∈ P := (Finset.mem_inter.mp hp'_mem).2
    have hp'notZ : p' ∉ Z := hcycZ.2.1 p' hp'cyc
    obtain ⟨i, y, hycyc, hyCi⟩ := hCmax cyc hcycZ0
    have hri := (hrot_i i).choose_spec.choose_spec.choose_spec.choose_spec
    let pi := (hrot_i i).choose
    let xi := (hrot_i i).choose_spec.choose
    let cr := (hrot_i i).choose_spec.choose_spec.choose
    let hcrne : cr ≠ [] := (hrot_i i).choose_spec.choose_spec.choose_spec.choose
    have hpi_in_Zadd : pi ∈ Zadd := by
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hri.1, ?_⟩⟩
      exact ⟨Finset.mem_sdiff.mpr ⟨hri.1, hri.2.1⟩,
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hri.2.2.1).1).2,
        (Finset.mem_sdiff.mp hri.2.2.1).2,
        cr, hcrne, hri.2.2.2.1.choose_spec.1, hri.2.2.2.1.choose_spec.2.1,
        hri.2.2.2.2.1, hri.2.2.2.2.2.1, hri.2.2.2.2.2.2.2.2, hri.2.2.2.2.2.2.2.1⟩
    have hy_ne_pi : y ≠ pi := fun h =>
      hcycZ.2.1 y hycyc (Finset.mem_union_right _ (h ▸ hpi_in_Zadd))
    have hy_cr : y ∈ cr := (hri.2.2.2.2.2.2.1 y).mpr hyCi
    have hy_cr_tail : y ∈ cr.tail := by
      cases hcr : cr with
      | nil => exact (hcrne hcr).elim
      | cons a t =>
        have ha : a = pi := by
          have := hri.2.2.2.2.1; change cr.head hcrne = pi at this; simpa [hcr] using this
        rw [hcr] at hy_cr
        rcases List.mem_cons.mp hy_cr with rfl | ht
        · exact (hy_ne_pi ha).elim
        · exact ht
    have hcrt_ne : cr.tail ≠ [] := List.ne_nil_of_mem hy_cr_tail
    have hcrt_last : cr.tail.getLast hcrt_ne = xi := by
      have hlast : cr.getLast hcrne = xi := hri.2.2.2.2.2.1
      rw [← hlast]
      have htail_gl : ∀ (l : List V) (hl : l ≠ []) (ht : l.tail ≠ []),
          l.tail.getLast ht = l.getLast hl := by
        intro l hl ht
        cases l with
        | nil => exact (hl rfl).elim
        | cons a t => exact (List.getLast_cons (a := a) ht).symm
      exact htail_gl cr hcrne hcrt_ne
    obtain ⟨s2, hs2ne, _, hs2w, hs2h, hs2l, hs2sub⟩ :=
      isWalk_suffix_from_mem' hcrt_ne (isWalk_of_tail hri.2.2.2.1.choose_spec.2.1) hy_cr_tail
    -- Rotate `cyc` to start at `p'`, take prefix to `y`, then append `s2` to reach `xi`.
    obtain ⟨cr', hcr'ne, hcr'cyc, hcr'h, hcr'mem⟩ := rotate_dirCycle_to_mem hcycZ.1 hp'cyc
    have hy_cr' : y ∈ cr' := (hcr'mem y).mpr hycyc
    obtain ⟨s1, hs1ne, _, hs1w, hs1h, hs1l, hs1sub⟩ :=
      isWalk_prefix_to_mem' hcr'ne hcr'cyc.choose_spec.2.1 hy_cr'
    have hjoin : s1.getLast hs1ne = s2.head hs2ne := hs1l.trans hs2h.symm
    let wlk : List V := s1.dropLast ++ s2
    have hwlk_ne : wlk ≠ [] := List.append_ne_nil_of_right_ne_nil _ hs2ne
    have hwlk_w : IsWalk D wlk := isWalk_dropLast_append' hs1ne hs2ne hs1w hs2w hjoin
    obtain ⟨q, hqne, hqnd, hqw, hqh, hql, hqsub⟩ := simplePath_of_walk hwlk_ne hwlk_w
    have hwlk_head : wlk.head hwlk_ne = p' := (head_dropLast_append' hs1ne hs2ne hjoin).trans (hs1h.trans hcr'h)
    have hwlk_last : wlk.getLast hwlk_ne = xi := by
      rw [List.getLast_append_of_ne_nil _ hs2ne, hs2l, hcrt_last]
    have hq_av_Z0 : ∀ u ∈ q, u ∉ Z0 := by
      intro u hu
      rcases mem_dropLast_append_sub (hqsub u hu) with hu1 | hu2
      · have hucyc : u ∈ cyc := (hcr'mem u).mp (hs1sub u hu1)
        exact fun hz => hcycZ.2.1 u hucyc (Finset.mem_union_left _ hz)
      · exact hri.2.2.2.2.2.2.2.2 u (List.mem_of_mem_tail (hs2sub u hu2))
    have hq_tail_not_P : ∀ u ∈ q.tail, u ∉ P := by
      intro u hu huP
      have hup' : u ≠ p' := by
        intro heq
        have hnd_hd : ∀ (l : List V) (hl : l ≠ []), l.Nodup → ∀ z ∈ l.tail, z ≠ l.head hl := by
          intro l hl hnd z hz
          cases l with
          | nil => exact (hl rfl).elim
          | cons a t => exact fun h => (List.nodup_cons.mp hnd).1 ((by simpa using h : z = a) ▸ hz)
        exact hnd_hd q hqne hqnd u hu (heq.trans (hqh.trans hwlk_head).symm)
      rcases mem_dropLast_append_sub (hqsub u (List.mem_of_mem_tail hu)) with hu1 | hu2
      · have hucyc : u ∈ cyc := (hcr'mem u).mp (hs1sub u hu1)
        have hm : u ∈ cyc.toFinset ∩ P := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hucyc, huP⟩
        rw [hp'_eq] at hm
        exact hup' (Finset.mem_singleton.mp hm)
      · exact hri.2.2.2.2.2.2.2.1 u (hs2sub u hu2) huP
    have hp'_in_Zadd : p' ∈ Zadd :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp'P,
        ⟨Finset.mem_sdiff.mpr ⟨hp'P, fun hz => hp'notZ (Finset.mem_union_left _ hz)⟩,
         (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hri.2.2.1).1).2,
         (Finset.mem_sdiff.mp hri.2.2.1).2,
         q, hqne, hqnd, hqw, hqh.trans hwlk_head, hql.trans hwlk_last, hq_av_Z0, hq_tail_not_P⟩⟩⟩
    exact hp'notZ (Finset.mem_union_right _ hp'_in_Zadd)

/-- Parameter-free corollary of `origin_separation_lemma` with `L = max 1 (log (2 * |V|))`. -/
theorem origin_separation_lemma_log (D : Digraph V) (P : Finset V) (a c b : ℕ) (hb : 1 ≤ b)
    (hno_cyc : ¬ ∃ C : Fin (c + 1) → List V,
      (∀ i, IsOneRootCycle D P (C i)) ∧
      ∀ i j, i ≠ j → ∀ v, v ∈ C i → v ∉ C j)
    (hdeg_sub : ∀ Y : Finset V, Y.Nonempty → Y ⊆ Finset.univ \ P →
      ∃ y ∈ Y, (Y.filter fun u => D.adj y u).card ≤ a)
    (hmiss : ∀ x ∈ Finset.univ \ P,
      ((Finset.univ \ P).filter fun u => D.adj x u).card ≤ a + 4 * (c + 1) →
      (P.filter fun p => ¬ D.adj x p).card ≤ b) :
    ∃ Z : Finset V,
      (Z.card : ℝ) ≤ 69 * (b : ℝ) * (c : ℝ) * max 1 (Real.log (2 * (Fintype.card V : ℝ))) ∧
      (∀ x ∈ (Finset.univ \ P) \ Z,
        (P.filter fun p => IsOriginInDel D P Z p x).card < 4 * b) ∧
      (∀ cyc : List V, ¬ IsOneRootCycleInDel D P Z cyc) := by
  by_cases hn : Fintype.card V ≤ 1
  · refine ⟨∅, by
      have hL_nn : (0 : ℝ) ≤ max 1 (Real.log (2 * (Fintype.card V : ℝ))) :=
        le_trans zero_le_one (le_max_left _ _)
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (by positivity) hL_nn, ?_, ?_⟩
    · intro x hx
      have hsub : P.filter (fun p => IsOriginInDel D P ∅ p x) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨hpP, hxP, _, _, _, _, _, _, _, _, _⟩
        have heq : p = x := Fintype.card_le_one_iff.mp hn p x
        exact hxP (heq ▸ (Finset.mem_sdiff.mp hpP).1)
      rw [hsub, Finset.card_empty]; omega
    · intro cyc hcyc
      have hlen : 2 ≤ cyc.length := dicycle_length_ge_two ((isDirCycle_iff_isDirectedCycle D cyc).mpr hcyc.1)
      have hle : cyc.length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup hcyc.1.choose_spec.1]
        exact Finset.card_le_univ _
      omega
  · push Not at hn
    let L : ℝ := max 1 (Real.log (2 * (Fintype.card V : ℝ)))
    have hL1 : 1 ≤ L := le_max_left _ _
    have hLn : ((Fintype.card V : ℝ) ^ 2) < Real.exp (4 * L) := by
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
      have h1 : (2 * (Fintype.card V : ℝ)) ^ 4 = Real.exp (4 * Real.log (2 * (Fintype.card V : ℝ))) := by
        rw [show (4 : ℝ) * Real.log (2 * (Fintype.card V : ℝ)) =
            (4 : ℕ) * Real.log (2 * (Fintype.card V : ℝ)) by norm_num,
          Real.exp_nat_mul, Real.exp_log (by positivity)]
      have h2 : Real.exp (4 * Real.log (2 * (Fintype.card V : ℝ))) ≤ Real.exp (4 * L) :=
        Real.exp_le_exp.mpr (by linarith [le_max_right (1 : ℝ) (Real.log (2 * (Fintype.card V : ℝ)))])
      have hge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card V by omega)
      have h4 : (Fintype.card V : ℝ) ^ 2 < (2 * (Fintype.card V : ℝ)) ^ 4 := by
        have h1sq : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by nlinarith
        have hsq : (Fintype.card V : ℝ) ^ 2 ≤ (Fintype.card V : ℝ) ^ 4 := by nlinarith
        nlinarith
      linarith
    exact origin_separation_lemma D P a c b hb L hL1 hLn hno_cyc hdeg_sub hmiss

end OriginSeparation

/-! ## Section 4: Acyclic Dual-Rule Two-Path Exchange (Ai–Yi Lemma 13.3) -/

section AcyclicDualRule

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Acyclic Dual-Rule Two-Path Exchange (Ai–Yi `arXiv:2612.36586v1`, Lemma 13.3):**
In any finite acyclic digraph `D`, given distinct starting vertices `x₁, x₂`, stopping sets
`E₁, E₂ ⊆ V`, and allowed step sets `N₁ v, N₂ v ⊆ N⁺(v)` of size at least `2` for every
`v ∉ Eᵢ`, there exist two vertex-disjoint simple directed paths `W₁, W₂` such that `Wᵢ` starts at
`xᵢ`, ends in `Eᵢ`, and every non-final vertex `v` on `Wᵢ` lies outside `Eᵢ` and is followed by a
vertex in `Nᵢ v`. -/
theorem acyclic_dual_rule_two_paths (D : Digraph V)
    (hacyc : ∀ c : List V, ¬ IsDirectedCycle D c)
    {x₁ x₂ : V} (hxne : x₁ ≠ x₂)
    (E₁ E₂ : Finset V) (N₁ N₂ : V → Finset V)
    (hN₁ : ∀ v, v ∉ E₁ → 2 ≤ (N₁ v).card ∧ ∀ u ∈ N₁ v, D.adj v u)
    (hN₂ : ∀ v, v ∉ E₂ → 2 ≤ (N₂ v).card ∧ ∀ u ∈ N₂ v, D.adj v u) :
    ∃ W₁ W₂ : List V,
      (∃ h1 : W₁ ≠ [], W₁.Nodup ∧ IsWalk D W₁ ∧ W₁.head h1 = x₁ ∧ W₁.getLast h1 ∈ E₁ ∧
        W₁.IsChain (fun v u => v ∉ E₁ ∧ u ∈ N₁ v)) ∧
      (∃ h2 : W₂ ≠ [], W₂.Nodup ∧ IsWalk D W₂ ∧ W₂.head h2 = x₂ ∧ W₂.getLast h2 ∈ E₂ ∧
        W₂.IsChain (fun v u => v ∉ E₂ ∧ u ∈ N₂ v)) ∧
      ∀ v : V, v ∈ W₁ → v ∉ W₂ := by
  have hacyc' : ∀ c : List V, ¬ IsDirCycle D c := fun c hc =>
    hacyc c ((isDirCycle_iff_isDirectedCycle D c).mp hc)
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic (Fintype.card V) D rfl hacyc'
  let n := Fintype.card V
  have hinv : ∀ (m : ℕ) (W₁ W₂ : List V) (h1 : W₁ ≠ []) (h2 : W₂ ≠ []),
      W₁.Nodup → W₂.Nodup → IsWalk D W₁ → IsWalk D W₂ →
      W₁.head h1 = x₁ → W₂.head h2 = x₂ →
      W₁.IsChain (fun v u => v ∉ E₁ ∧ u ∈ N₁ v) →
      W₂.IsChain (fun v u => v ∉ E₂ ∧ u ∈ N₂ v) →
      (∀ v, v ∈ W₁ → v ∉ W₂) →
      (∀ v, (v ∈ W₁.dropLast ∨ v ∈ W₂.dropLast) →
        (W₁.getLast h1 ∉ E₁ → (ord v).1 < (ord (W₁.getLast h1)).1) ∧
        (W₂.getLast h2 ∉ E₂ → (ord v).1 < (ord (W₂.getLast h2)).1)) →
      ((if W₁.getLast h1 ∈ E₁ then 0 else n - (ord (W₁.getLast h1)).1) +
       (if W₂.getLast h2 ∈ E₂ then 0 else n - (ord (W₂.getLast h2)).1) = m) →
      ∃ W₁' W₂' : List V,
        (∃ h1' : W₁' ≠ [], W₁'.Nodup ∧ IsWalk D W₁' ∧ W₁'.head h1' = x₁ ∧ W₁'.getLast h1' ∈ E₁ ∧
          W₁'.IsChain (fun v u => v ∉ E₁ ∧ u ∈ N₁ v)) ∧
        (∃ h2' : W₂' ≠ [], W₂'.Nodup ∧ IsWalk D W₂' ∧ W₂'.head h2' = x₂ ∧ W₂'.getLast h2' ∈ E₂ ∧
          W₂'.IsChain (fun v u => v ∉ E₂ ∧ u ∈ N₂ v)) ∧
        ∀ v : V, v ∈ W₁' → v ∉ W₂' := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro W₁ W₂ h1 h2 h1nd h2nd h1w h2w h1h h2h h1ch h2ch hdisj hfront hm
      set e₁ := W₁.getLast h1
      set e₂ := W₂.getLast h2
      by_cases he₁ : e₁ ∈ E₁
      · by_cases he₂ : e₂ ∈ E₂
        · exact ⟨W₁, W₂, ⟨h1, h1nd, h1w, h1h, he₁, h1ch⟩, ⟨h2, h2nd, h2w, h2h, he₂, h2ch⟩, hdisj⟩
        · -- Advance `W₂` by one step avoiding `e₁`.
          obtain ⟨hcard, hstep⟩ := hN₂ e₂ he₂
          obtain ⟨u, huN, hune⟩ : ∃ u ∈ N₂ e₂, u ≠ e₁ := by
            have hpos : 0 < ((N₂ e₂).erase e₁).card := by
              by_cases hm' : e₁ ∈ N₂ e₂
              · rw [Finset.card_erase_of_mem hm']; omega
              · rw [Finset.erase_eq_of_notMem hm']; omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
            exact ⟨u, (Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hu).1⟩
          have hadj : D.adj e₂ u := hstep u huN
          have hord_lt : (ord e₂).1 < (ord u).1 := hord e₂ u hadj
          have hu_not_W₁ : u ∉ W₁ := by
            intro huW₁
            rw [← List.dropLast_append_getLast h1, List.mem_append, List.mem_singleton] at huW₁
            rcases huW₁ with hud | rfl
            · have := (hfront u (Or.inl hud)).2 he₂; omega
            · exact hune rfl
          have hu_not_W₂ : u ∉ W₂ := by
            intro huW₂
            rw [← List.dropLast_append_getLast h2, List.mem_append, List.mem_singleton] at huW₂
            rcases huW₂ with hud | rfl
            · have := (hfront u (Or.inr hud)).2 he₂; omega
            · exact (Nat.lt_irrefl _ hord_lt).elim
          let W₂' := W₂ ++ [u]
          have h2' : W₂' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          have h2'nd : W₂'.Nodup := by
            rw [List.nodup_append]
            exact ⟨h2nd, List.nodup_singleton u, fun a ha b hb hab => by
              rw [List.mem_singleton.mp hb] at hab; exact hu_not_W₂ (hab ▸ ha)⟩
          have h2'w : IsWalk D W₂' := isWalk_append_singleton h2 h2w hadj
          have h2'h : W₂'.head h2' = x₂ := by rw [List.head_append_of_ne_nil h2, h2h]
          have h2'l : W₂'.getLast h2' = u := by simp [W₂']
          have h2'ch : W₂'.IsChain (fun v w => v ∉ E₂ ∧ w ∈ N₂ v) := by
            refine List.IsChain.append h2ch (List.isChain_singleton u) fun a ha b hb => ?_
            have hae : a = e₂ := by
              rw [List.getLast?_eq_some_getLast h2] at ha; exact (Option.some.inj ha).symm
            have hbu : b = u := (by simpa using hb : u = b).symm
            subst hae; subst hbu; exact ⟨he₂, huN⟩
          have hm' : (if W₁.getLast h1 ∈ E₁ then 0 else n - (ord (W₁.getLast h1)).1) +
              (if W₂'.getLast h2' ∈ E₂ then 0 else n - (ord (W₂'.getLast h2')).1) < m := by
            have hm_eq : (if e₁ ∈ E₁ then 0 else n - (ord e₁).1) +
                (if e₂ ∈ E₂ then 0 else n - (ord e₂).1) = m := hm
            change (if e₁ ∈ E₁ then 0 else n - (ord e₁).1) +
                (if W₂'.getLast h2' ∈ E₂ then 0 else n - (ord (W₂'.getLast h2')).1) < m
            rw [h2'l]
            simp only [he₁, he₂, ↓reduceIte] at hm_eq ⊢
            have hbound : (ord u).1 < n := (ord u).2
            have h1b : (ord e₁).1 < n := (ord e₁).2
            have h2b : (ord e₂).1 < n := (ord e₂).2
            have hdec : (if u ∈ E₂ then 0 else n - (ord u).1) < n - (ord e₂).1 := by
              split_ifs
              · exact Nat.sub_pos_of_lt h2b
              · exact Nat.sub_lt_sub_left (lt_trans hord_lt hbound) hord_lt
            split_ifs at hm_eq ⊢ <;> omega
          refine ih _ hm' W₁ W₂' h1 h2' h1nd h2'nd h1w h2'w h1h h2'h h1ch h2'ch ?_ ?_ rfl
          · intro v hv1 hv2
            rcases List.mem_append.mp hv2 with hv2' | hvu
            · exact hdisj v hv1 hv2'
            · exact hu_not_W₁ (List.mem_singleton.mp hvu ▸ hv1)
          · intro v hv
            refine ⟨fun h => (h he₁).elim, fun huE => ?_⟩
            rw [h2'l]
            have hdrop : W₂'.dropLast = W₂ := List.dropLast_concat
            rw [hdrop] at hv
            rcases hv with h1d | hv2
            · have := (hfront v (Or.inl h1d)).2 he₂; omega
            · rw [← List.dropLast_append_getLast h2, List.mem_append, List.mem_singleton] at hv2
              rcases hv2 with h2d | rfl
              · have := (hfront v (Or.inr h2d)).2 he₂; omega
              · exact hord_lt
      · -- `e₁ ∉ E₁`. Advance `W₁` if `e₂ ∈ E₂` or `ord e₁ ≤ ord e₂`; otherwise advance `W₂`.
        by_cases hpick : e₂ ∈ E₂ ∨ (ord e₁).1 ≤ (ord e₂).1
        · obtain ⟨hcard, hstep⟩ := hN₁ e₁ he₁
          obtain ⟨u, huN, hune⟩ : ∃ u ∈ N₁ e₁, u ≠ e₂ := by
            have hpos : 0 < ((N₁ e₁).erase e₂).card := by
              by_cases hm' : e₂ ∈ N₁ e₁
              · rw [Finset.card_erase_of_mem hm']; omega
              · rw [Finset.erase_eq_of_notMem hm']; omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
            exact ⟨u, (Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hu).1⟩
          have hadj : D.adj e₁ u := hstep u huN
          have hord_lt : (ord e₁).1 < (ord u).1 := hord e₁ u hadj
          have hu_not_W₁ : u ∉ W₁ := by
            intro huW₁
            rw [← List.dropLast_append_getLast h1, List.mem_append, List.mem_singleton] at huW₁
            rcases huW₁ with hud | rfl
            · have := (hfront u (Or.inl hud)).1 he₁; omega
            · exact (Nat.lt_irrefl _ hord_lt).elim
          have hu_not_W₂ : u ∉ W₂ := by
            intro huW₂
            rw [← List.dropLast_append_getLast h2, List.mem_append, List.mem_singleton] at huW₂
            rcases huW₂ with hud | rfl
            · have := (hfront u (Or.inr hud)).1 he₁; omega
            · exact hune rfl
          let W₁' := W₁ ++ [u]
          have h1' : W₁' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          have h1'nd : W₁'.Nodup := by
            rw [List.nodup_append]
            exact ⟨h1nd, List.nodup_singleton u, fun a ha b hb hab => by
              rw [List.mem_singleton.mp hb] at hab; exact hu_not_W₁ (hab ▸ ha)⟩
          have h1'w : IsWalk D W₁' := isWalk_append_singleton h1 h1w hadj
          have h1'h : W₁'.head h1' = x₁ := by rw [List.head_append_of_ne_nil h1, h1h]
          have h1'l : W₁'.getLast h1' = u := by simp [W₁']
          have h1'ch : W₁'.IsChain (fun v w => v ∉ E₁ ∧ w ∈ N₁ v) := by
            refine List.IsChain.append h1ch (List.isChain_singleton u) fun a ha b hb => ?_
            have hae : a = e₁ := by
              rw [List.getLast?_eq_some_getLast h1] at ha; exact (Option.some.inj ha).symm
            have hbu : b = u := (by simpa using hb : u = b).symm
            subst hae; subst hbu; exact ⟨he₁, huN⟩
          have hm' : (if W₁'.getLast h1' ∈ E₁ then 0 else n - (ord (W₁'.getLast h1')).1) +
              (if W₂.getLast h2 ∈ E₂ then 0 else n - (ord (W₂.getLast h2)).1) < m := by
            have hm_eq : (if e₁ ∈ E₁ then 0 else n - (ord e₁).1) +
                (if e₂ ∈ E₂ then 0 else n - (ord e₂).1) = m := hm
            change (if W₁'.getLast h1' ∈ E₁ then 0 else n - (ord (W₁'.getLast h1')).1) +
                (if e₂ ∈ E₂ then 0 else n - (ord e₂).1) < m
            rw [h1'l]
            simp only [he₁, ↓reduceIte] at hm_eq ⊢
            have hbound : (ord u).1 < n := (ord u).2
            have h1b : (ord e₁).1 < n := (ord e₁).2
            have h2b : (ord e₂).1 < n := (ord e₂).2
            have hdec : (if u ∈ E₁ then 0 else n - (ord u).1) < n - (ord e₁).1 := by
              split_ifs
              · exact Nat.sub_pos_of_lt h1b
              · exact Nat.sub_lt_sub_left (lt_trans hord_lt hbound) hord_lt
            split_ifs at hm_eq ⊢ <;> omega
          refine ih _ hm' W₁' W₂ h1' h2 h1'nd h2nd h1'w h2w h1'h h2h h1'ch h2ch ?_ ?_ rfl
          · intro v hv1 hv2
            rcases List.mem_append.mp hv1 with hv1' | hvu
            · exact hdisj v hv1' hv2
            · exact hu_not_W₂ (List.mem_singleton.mp hvu ▸ hv2)
          · intro v hv
            have hdrop : W₁'.dropLast = W₁ := List.dropLast_concat
            rw [hdrop] at hv
            have he12_lt : e₂ ∉ E₂ → (ord e₁).1 < (ord e₂).1 := fun he₂ => by
              have hle : (ord e₁).1 ≤ (ord e₂).1 := hpick.resolve_left (fun h => he₂ h)
              have hne' : e₁ ≠ e₂ := fun h => hdisj e₁ (List.getLast_mem h1) (h ▸ List.getLast_mem h2)
              have hordne : (ord e₁).1 ≠ (ord e₂).1 := fun h => hne' (ord.injective (Fin.ext h))
              omega
            refine ⟨fun huE => ?_, fun he₂ => ?_⟩
            · rw [h1'l]
              rcases hv with hv1 | h2d
              · rw [← List.dropLast_append_getLast h1, List.mem_append, List.mem_singleton] at hv1
                rcases hv1 with h1d | rfl
                · have := (hfront v (Or.inl h1d)).1 he₁; omega
                · exact hord_lt
              · have := (hfront v (Or.inr h2d)).1 he₁; omega
            · rcases hv with hv1 | h2d
              · rw [← List.dropLast_append_getLast h1, List.mem_append, List.mem_singleton] at hv1
                rcases hv1 with h1d | rfl
                · exact (hfront v (Or.inl h1d)).2 he₂
                · exact he12_lt he₂
              · exact (hfront v (Or.inr h2d)).2 he₂
        · push Not at hpick
          obtain ⟨he₂, hord_gt⟩ := hpick
          obtain ⟨hcard, hstep⟩ := hN₂ e₂ he₂
          obtain ⟨u, huN, hune⟩ : ∃ u ∈ N₂ e₂, u ≠ e₁ := by
            have hpos : 0 < ((N₂ e₂).erase e₁).card := by
              by_cases hm' : e₁ ∈ N₂ e₂
              · rw [Finset.card_erase_of_mem hm']; omega
              · rw [Finset.erase_eq_of_notMem hm']; omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
            exact ⟨u, (Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hu).1⟩
          have hadj : D.adj e₂ u := hstep u huN
          have hord_lt : (ord e₂).1 < (ord u).1 := hord e₂ u hadj
          have hu_not_W₁ : u ∉ W₁ := by
            intro huW₁
            rw [← List.dropLast_append_getLast h1, List.mem_append, List.mem_singleton] at huW₁
            rcases huW₁ with hud | rfl
            · have := (hfront u (Or.inl hud)).2 he₂; omega
            · exact hune rfl
          have hu_not_W₂ : u ∉ W₂ := by
            intro huW₂
            rw [← List.dropLast_append_getLast h2, List.mem_append, List.mem_singleton] at huW₂
            rcases huW₂ with hud | rfl
            · have := (hfront u (Or.inr hud)).2 he₂; omega
            · exact (Nat.lt_irrefl _ hord_lt).elim
          let W₂' := W₂ ++ [u]
          have h2' : W₂' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          have h2'nd : W₂'.Nodup := by
            rw [List.nodup_append]
            exact ⟨h2nd, List.nodup_singleton u, fun a ha b hb hab => by
              rw [List.mem_singleton.mp hb] at hab; exact hu_not_W₂ (hab ▸ ha)⟩
          have h2'w : IsWalk D W₂' := isWalk_append_singleton h2 h2w hadj
          have h2'h : W₂'.head h2' = x₂ := by rw [List.head_append_of_ne_nil h2, h2h]
          have h2'l : W₂'.getLast h2' = u := by simp [W₂']
          have h2'ch : W₂'.IsChain (fun v w => v ∉ E₂ ∧ w ∈ N₂ v) := by
            refine List.IsChain.append h2ch (List.isChain_singleton u) fun a ha b hb => ?_
            have hae : a = e₂ := by
              rw [List.getLast?_eq_some_getLast h2] at ha; exact (Option.some.inj ha).symm
            have hbu : b = u := (by simpa using hb : u = b).symm
            subst hae; subst hbu; exact ⟨he₂, huN⟩
          have hm' : (if W₁.getLast h1 ∈ E₁ then 0 else n - (ord (W₁.getLast h1)).1) +
              (if W₂'.getLast h2' ∈ E₂ then 0 else n - (ord (W₂'.getLast h2')).1) < m := by
            have hm_eq : (if e₁ ∈ E₁ then 0 else n - (ord e₁).1) +
                (if e₂ ∈ E₂ then 0 else n - (ord e₂).1) = m := hm
            change (if e₁ ∈ E₁ then 0 else n - (ord e₁).1) +
                (if W₂'.getLast h2' ∈ E₂ then 0 else n - (ord (W₂'.getLast h2')).1) < m
            rw [h2'l]
            simp only [he₁, he₂, ↓reduceIte] at hm_eq ⊢
            have hbound : (ord u).1 < n := (ord u).2
            have h1b : (ord e₁).1 < n := (ord e₁).2
            have h2b : (ord e₂).1 < n := (ord e₂).2
            have hdec : (if u ∈ E₂ then 0 else n - (ord u).1) < n - (ord e₂).1 := by
              split_ifs
              · exact Nat.sub_pos_of_lt h2b
              · exact Nat.sub_lt_sub_left (lt_trans hord_lt hbound) hord_lt
            split_ifs at hm_eq ⊢ <;> omega
          refine ih _ hm' W₁ W₂' h1 h2' h1nd h2'nd h1w h2'w h1h h2'h h1ch h2'ch ?_ ?_ rfl
          · intro v hv1 hv2
            rcases List.mem_append.mp hv2 with hv2' | hvu
            · exact hdisj v hv1 hv2'
            · exact hu_not_W₁ (List.mem_singleton.mp hvu ▸ hv1)
          · intro v hv
            have hdrop : W₂'.dropLast = W₂ := List.dropLast_concat
            rw [hdrop] at hv
            refine ⟨fun _ => ?_, fun huE => ?_⟩
            · rcases hv with h1d | hv2
              · exact (hfront v (Or.inl h1d)).1 he₁
              · rw [← List.dropLast_append_getLast h2, List.mem_append, List.mem_singleton] at hv2
                rcases hv2 with h2d | rfl
                · exact (hfront v (Or.inr h2d)).1 he₁
                · exact hord_gt
            · rw [h2'l]
              rcases hv with h1d | hv2
              · have := (hfront v (Or.inl h1d)).2 he₂; omega
              · rw [← List.dropLast_append_getLast h2, List.mem_append, List.mem_singleton] at hv2
                rcases hv2 with h2d | rfl
                · have := (hfront v (Or.inr h2d)).2 he₂; omega
                · exact hord_lt
  exact hinv _ [x₁] [x₂] (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
    (List.nodup_singleton _) (List.nodup_singleton _) trivial trivial rfl rfl
    (List.isChain_singleton _) (List.isChain_singleton _)
    (by simp [hxne]) (by simp) rfl

end AcyclicDualRule

/-! ## Section 5: Order-Increasing Out-Regular Lift (Bang-Jensen–Wang–Wang Lemma 3.5) -/

section OutRegularLift

variable {V : Type*}

/-- A digraph is *oriented* if it contains no directed `2`-cycle (no pair of opposite arcs). -/
def IsOriented (D : Digraph V) : Prop :=
  ∀ u v : V, D.adj u v → ¬ D.adj v u

/-- A finite digraph is *`d`-out-regular* if every vertex has out-degree exactly `d`. -/
def IsOutRegular [Fintype V] (D : Digraph V) (d : ℕ) : Prop :=
  ∀ v : V, CyclePacking.outDeg D v = d

/-- **Order-increasing arc expansion `G_m`** of Bang-Jensen–Wang–Wang (`arXiv:2610.11517v1`,
Lemma 3.5): replaces an arc `u → v` by a path `u → x₀ → … → x_{m-1} → v` and joins every new
vertex `xᵢ` to all `w ∈ N⁺(u) \ {v}`. -/
def expandArc (D : Digraph V) (u v : V) (m : ℕ) : Digraph (V ⊕ Fin m) where
  adj x y :=
    match x, y with
    | Sum.inl a, Sum.inl b => D.adj a b ∧ ¬ (a = u ∧ b = v)
    | Sum.inl a, Sum.inr i => a = u ∧ i.val = 0
    | Sum.inr i, Sum.inr j => i.val + 1 = j.val
    | Sum.inr i, Sum.inl b => (i.val + 1 = m ∧ b = v) ∨ (D.adj u b ∧ b ≠ v)
  loopless x hx :=
    match x with
    | Sum.inl a => D.loopless a hx.1
    | Sum.inr i => by simp at hx

/-- `expandArc` preserves orientedness (`IsOriented`). -/
theorem expandArc_isOriented {D : Digraph V} (hor : IsOriented D) {u v : V} (huv : D.adj u v)
    (m : ℕ) : IsOriented (expandArc D u v m) := by
  intro x y hxy hyx
  cases x with
  | inl a =>
    cases y with
    | inl b => exact hor a b hxy.1 hyx.1
    | inr i =>
      rcases hxy with ⟨hau, _⟩
      rcases hyx with ⟨_, hav⟩ | ⟨haa, _⟩
      · subst hau; subst hav; exact D.loopless a huv
      · subst hau; exact D.loopless a haa
  | inr i =>
    cases y with
    | inl b =>
      rcases hyx with ⟨hbu, _⟩
      rcases hxy with ⟨_, hbv⟩ | ⟨hbb, _⟩
      · subst hbu; subst hbv; exact D.loopless b huv
      · subst hbu; exact D.loopless b hbb
    | inr j => dsimp only [expandArc] at hxy hyx; omega

/-- `expandArc` preserves the out-degree of every original vertex when `m ≥ 1`. -/
theorem expandArc_outDeg_inl [Fintype V] [DecidableEq V]
    (D : Digraph V) {u v : V} (huv : D.adj u v) {m : ℕ} (hm : 1 ≤ m) (x : V) :
    CyclePacking.outDeg (expandArc D u v m) (Sum.inl x) = CyclePacking.outDeg D x := by
  unfold CyclePacking.outDeg
  by_cases hxu : x = u
  · subst hxu
    let i0 : Fin m := ⟨0, by omega⟩
    let φ : V → V ⊕ Fin m := fun y => if y = v then Sum.inr i0 else Sum.inl y
    refine Finset.card_bij (fun y _ => φ y) ?_ ?_ ?_ |>.symm
    · intro y hy
      have huy : D.adj x y := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hyv : y = v
      · simp [φ, hyv, expandArc, i0]
      · simp [φ, hyv, expandArc, huy]
    · intro y₁ _ y₂ _ heq
      dsimp only [φ] at heq
      split_ifs at heq with h1 h2 h2 <;>
        first
        | exact h1.trans h2.symm
        | exact Sum.inl.inj heq
    · intro z hz
      have hxz := (Finset.mem_filter.mp hz).2
      cases z with
      | inl b =>
        rcases hxz with ⟨hxb, hnot⟩
        have hbv : b ≠ v := fun h => hnot ⟨rfl, h⟩
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩, by simp [φ, hbv]⟩
      | inr i =>
        rcases hxz with ⟨_, hi0⟩
        have hi : i = i0 := Fin.ext hi0
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, by simp [φ, hi]⟩
  · refine Finset.card_bij (fun y _ => Sum.inl y) ?_ ?_ ?_ |>.symm
    · intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2, fun h => hxu h.1⟩
    · intro _ _ _ _ h; exact Sum.inl.inj h
    · intro z hz
      have hxz := (Finset.mem_filter.mp hz).2
      cases z with
      | inl b => exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz.1⟩, rfl⟩
      | inr _ => exact (hxu hxz.1).elim

/-- Every newly added vertex `Sum.inr i` has out-degree equal to `outDeg D u`. -/
theorem expandArc_outDeg_inr [Fintype V] [DecidableEq V]
    (D : Digraph V) {u v : V} (huv : D.adj u v) {m : ℕ} (i : Fin m) :
    CyclePacking.outDeg (expandArc D u v m) (Sum.inr i) = CyclePacking.outDeg D u := by
  unfold CyclePacking.outDeg
  let nextOfV : V ⊕ Fin m :=
    if h : i.val + 1 < m then Sum.inr ⟨i.val + 1, h⟩ else Sum.inl v
  let φ : V → V ⊕ Fin m := fun y => if y = v then nextOfV else Sum.inl y
  refine Finset.card_bij (fun y _ => φ y) ?_ ?_ ?_ |>.symm
  · intro y hy
    have huy : D.adj u y := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hyv : y = v
    · simp only [φ, hyv, ↓reduceIte, nextOfV]
      split_ifs with hlt
      · simp [expandArc]
      · dsimp only [expandArc]; left; exact ⟨by omega, rfl⟩
    · simp [φ, hyv, expandArc, huy]
  · intro y₁ _ y₂ _ heq
    dsimp only [φ] at heq
    by_cases h1 : y₁ = v <;> by_cases h2 : y₂ = v
    · exact h1.trans h2.symm
    · simp only [h1, h2, ↓reduceIte, nextOfV] at heq
      by_cases hlt : i.val + 1 < m
      · simp [hlt] at heq
      · simp [hlt] at heq; exact (h2 heq.symm).elim
    · simp only [h1, h2, ↓reduceIte, nextOfV] at heq
      by_cases hlt : i.val + 1 < m
      · simp [hlt] at heq
      · simp [hlt] at heq; exact (h1 heq).elim
    · simp only [h1, h2, ↓reduceIte] at heq
      exact Sum.inl.inj heq
  · intro z hz
    have hiz := (Finset.mem_filter.mp hz).2
    cases z with
    | inl b =>
      rcases hiz with ⟨hlast, hbv⟩ | ⟨hub, hbv⟩
      · subst hbv
        refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, ?_⟩
        simp [φ, nextOfV, show ¬ (i.val + 1 < m) by omega]
      · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hub⟩, by simp [φ, hbv]⟩
    | inr j =>
      have hj : i.val + 1 = j.val := hiz
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, ?_⟩
      have hlt : i.val + 1 < m := hj ▸ j.2
      have hjeq : (⟨i.val + 1, hlt⟩ : Fin m) = j := Fin.ext hj
      simp [φ, nextOfV, hlt, hjeq]

/-- `expandArc` preserves `d`-out-regularity when `m ≥ 1`. -/
theorem expandArc_isOutRegular [Fintype V] [DecidableEq V]
    {D : Digraph V} {d : ℕ} (hreg : IsOutRegular D d) {u v : V} (huv : D.adj u v)
    {m : ℕ} (hm : 1 ≤ m) : IsOutRegular (expandArc D u v m) d := by
  intro x
  cases x with
  | inl a => rw [expandArc_outDeg_inl D huv hm a, hreg a]
  | inr i => rw [expandArc_outDeg_inr D huv i, hreg u]

/-- `expandArc` preserves strong connectivity when `m ≥ 1`. -/
theorem expandArc_isStronglyConnected {D : Digraph V} (hsc : D.IsStronglyConnected)
    {u v : V} (huv : D.adj u v) {m : ℕ} (hm : 1 ≤ m) :
    (expandArc D u v m).IsStronglyConnected := by
  let G := expandArc D u v m
  have hinr_chain : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a ≤ b →
      G.Reaches (Sum.inr ⟨a, ha⟩) (Sum.inr ⟨b, hb⟩) := by
    intro a b ha hb hab
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact Relation.ReflTransGen.refl
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact Relation.ReflTransGen.refl
      · have h1 := ih (by omega) (by omega)
        exact h1.trans (Relation.ReflTransGen.single (show G.adj (Sum.inr ⟨b, by omega⟩) (Sum.inr ⟨b + 1, hb⟩) from rfl))
  have hu_to_inr : ∀ i : Fin m, G.Reaches (Sum.inl u) (Sum.inr i) := fun i =>
    (Relation.ReflTransGen.single (show G.adj (Sum.inl u) (Sum.inr ⟨0, by omega⟩) from ⟨rfl, rfl⟩)).trans
      (hinr_chain 0 i.val (by omega) i.2 (Nat.zero_le _))
  have hinr_to_v : ∀ i : Fin m, G.Reaches (Sum.inr i) (Sum.inl v) := fun i =>
    (hinr_chain i.val (m - 1) i.2 (by omega) (by omega)).trans
      (Relation.ReflTransGen.single (show G.adj (Sum.inr ⟨m - 1, by omega⟩) (Sum.inl v) from
        Or.inl ⟨show m - 1 + 1 = m by omega, rfl⟩))
  have hlift : ∀ a b : V, D.Reaches a b → G.Reaches (Sum.inl a) (Sum.inl b) := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      by_cases heq : b = u ∧ c = v
      · rcases heq with ⟨rfl, rfl⟩
        exact ih.trans ((hu_to_inr ⟨0, by omega⟩).trans (hinr_to_v ⟨0, by omega⟩))
      · exact ih.trans (Relation.ReflTransGen.single (show G.adj (Sum.inl b) (Sum.inl c) from ⟨hbc, heq⟩))
  intro x y
  cases x with
  | inl a =>
    cases y with
    | inl b => exact hlift a b (hsc a b)
    | inr j => exact (hlift a u (hsc a u)).trans (hu_to_inr j)
  | inr i =>
    cases y with
    | inl b => exact (hinr_to_v i).trans (hlift v b (hsc v b))
    | inr j => exact (hinr_to_v i).trans ((hlift v u (hsc v u)).trans (hu_to_inr j))

/-- Every directed cycle of `expandArc D u v m` compresses (by keeping only `Sum.inl` vertices)
to a directed cycle of `D`! -/
private lemma expandArc_compress_cycle {D : Digraph V} {u v : V} (huv : D.adj u v) {m : ℕ}
    {c : List (V ⊕ Fin m)} (hc : IsDirCycle (expandArc D u v m) c) :
    ∃ c' : List V, IsDirCycle D c' ∧ ∀ x ∈ c', Sum.inl x ∈ c := by
  have hcyc := (isDirCycle_iff_isDirectedCycle _ c).mp hc
  -- First show: if `c` contains a `Sum.inr` vertex, it must contain `Sum.inl u`.
  have hmust_u : (∃ i : Fin m, Sum.inr i ∈ c) → Sum.inl u ∈ c := by
    rintro ⟨i, hi⟩
    by_contra hnu
    -- Rotate `c` to start at `Sum.inr i`; every predecessor of a `Sum.inr` outside `{inl u}` is a strictly smaller `Sum.inr`!
    obtain ⟨cr, hcrne, hcrcyc, hcrh, hcrmem⟩ := rotate_dirCycle_to_mem hcyc hi
    have hno_u : ∀ z ∈ cr, z ≠ Sum.inl u := fun z hz heq => hnu (heq ▸ (hcrmem z).mp hz)
    -- Look directly at the closing arc into the minimum-index `Sum.inr` vertex in `cr`.
    have hidx_min : ∃ i₀ ∈ (Finset.univ.filter fun j : Fin m => Sum.inr j ∈ cr),
        ∀ j : Fin m, Sum.inr j ∈ cr → i₀.val ≤ j.val := by
      have hne_f : (Finset.univ.filter fun j : Fin m => Sum.inr j ∈ cr).Nonempty :=
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcrmem _).mpr hi⟩⟩
      obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image _ (fun j : Fin m => j.val) hne_f
      exact ⟨j₀, hj₀, fun j hj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
    obtain ⟨i₀, hi₀, hmin⟩ := hidx_min
    obtain ⟨cr₀, hcr₀ne, hcr₀cyc, hcr₀h, hcr₀mem⟩ :=
      rotate_dirCycle_to_mem hcrcyc (Finset.mem_filter.mp hi₀).2
    have hprev := hcr₀cyc.choose_spec.2.2
    rw [hcr₀h] at hprev
    cases hp : cr₀.getLast hcr₀ne with
    | inl a =>
      rw [hp] at hprev
      exact hno_u (Sum.inl a) ((hcr₀mem _).mp (hp ▸ List.getLast_mem hcr₀ne)) (by rw [hprev.1])
    | inr j =>
      rw [hp] at hprev
      have hjl : j.val + 1 = i₀.val := hprev
      have hle := hmin j ((hcr₀mem _).mp (hp ▸ List.getLast_mem hcr₀ne))
      omega
  -- Filter function preserving only `Sum.inl`.
  let proj : V ⊕ Fin m → Option V := fun z => match z with | Sum.inl a => some a | Sum.inr _ => none
  -- Key lemma: any walk in `expandArc` starting and ending at `Sum.inl` projects to a walk in `D`!
  have hproj_walk : ∀ (l : List (V ⊕ Fin m)), IsWalk (expandArc D u v m) l →
      ∀ (x : V) (r : List (V ⊕ Fin m)),
        (l = Sum.inl x :: r → IsWalk D ((Sum.inl x :: r).filterMap proj)) ∧
        (∀ i : Fin m, l = Sum.inr i :: r → IsWalk D (u :: r.filterMap proj)) := by
    intro l
    induction l with
    | nil => intro _ x r; simp
    | cons z zs ih =>
      intro hw x r
      constructor
      · intro heq
        cases heq
        cases zs with
        | nil => simp [proj, IsWalk]
        | cons y ys =>
          cases y with
          | inl b =>
            have hxb : D.adj x b := hw.1.1
            have hsub := (ih hw.2 b ys).1 rfl
            simpa [proj, IsWalk] using ⟨hxb, hsub⟩
          | inr j =>
            have hxu : x = u := hw.1.1
            subst hxu
            have hsub := (ih hw.2 x ys).2 j rfl
            simpa [proj] using hsub
      · intro i heq
        cases heq
        cases zs with
        | nil => simp [proj, IsWalk]
        | cons y ys =>
          cases y with
          | inl b =>
            have hub : D.adj u b := by
              rcases hw.1 with ⟨_, rfl⟩ | ⟨hub, _⟩
              · exact huv
              · exact hub
            have hsub := (ih hw.2 b ys).1 rfl
            simpa [proj, IsWalk] using ⟨hub, hsub⟩
          | inr j =>
            exact (ih hw.2 u ys).2 j rfl
  -- Now split on whether `c` contains a `Sum.inr` vertex.
  by_cases hhas_inr : ∃ i : Fin m, Sum.inr i ∈ c
  · have hu_mem := hmust_u hhas_inr
    obtain ⟨cr, hcrne, hcrcyc, hcrh, hcrmem⟩ := rotate_dirCycle_to_mem hcyc hu_mem
    cases hcr : cr with
    | nil => exact (hcrne hcr).elim
    | cons h0 t =>
      have hh0 : h0 = Sum.inl u := by simpa [hcr] using hcrh
      subst hh0
      let c' : List V := (Sum.inl u :: t).filterMap proj
      have hcrw : IsWalk (expandArc D u v m) (Sum.inl u :: t) := hcr ▸ hcrcyc.choose_spec.2.1
      have hc'w : IsWalk D c' := (hproj_walk (Sum.inl u :: t) hcrw u t).1 rfl
      have hc'nd : c'.Nodup := by
        have hnd := hcr ▸ hcrcyc.choose_spec.1
        rw [List.nodup_iff_injective_getElem]
        have hsub : ∀ {l : List (V ⊕ Fin m)}, l.Nodup → (l.filterMap proj).Nodup := by
          intro l; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons a as ih =>
            intro h
            rw [List.nodup_cons] at h
            cases a with
            | inl x =>
              rw [show (Sum.inl x :: as).filterMap proj = x :: as.filterMap proj from rfl, List.nodup_cons]
              refine ⟨?_, ih h.2⟩
              intro hx
              rcases List.mem_filterMap.mp hx with ⟨z, hz, hzx⟩
              cases z with
              | inl y => simp [proj] at hzx; exact h.1 (hzx ▸ hz)
              | inr _ => simp [proj] at hzx
            | inr _ =>
              rw [show (Sum.inr _ :: as).filterMap proj = as.filterMap proj from rfl]
              exact ih h.2
        exact (List.nodup_iff_injective_getElem.mp (hsub hnd))
      have hc'head : ∀ (hne : c' ≠ []), c'.head hne = u := fun _ => by simp [c', proj]
      have hclose_raw : (expandArc D u v m).adj ((Sum.inl u :: t).getLast (by simp)) (Sum.inl u) := by
        have := hcrcyc.choose_spec.2.2; simpa [hcr] using this
      -- Check the last element of `Sum.inl u :: t`: it cannot be `Sum.inr` (since `D.loopless u`)!
      have hlast_inl : ∃ b : V, (Sum.inl u :: t).getLast (by simp) = Sum.inl b ∧ D.adj b u := by
        cases hgl : (Sum.inl u :: t).getLast (by simp) with
        | inl b =>
          rw [hgl] at hclose_raw; exact ⟨b, rfl, hclose_raw.1⟩
        | inr j =>
          rw [hgl] at hclose_raw
          rcases hclose_raw with ⟨_, rfl⟩ | ⟨huu, _⟩
          · exact (D.loopless u (by simpa using huv)).elim
          · exact (D.loopless u huu).elim
      obtain ⟨b, hb_gl, hbu⟩ := hlast_inl
      have hc'_ne : c' ≠ [] := by simp [c', proj]
      have hc'_last : c'.getLast hc'_ne = b := by
        have hlast_opt : ∀ (l : List (V ⊕ Fin m)) (y : V),
            l.getLast? = some (Sum.inl y) → (l.filterMap proj).getLast? = some y := by
          intro l
          induction l with
          | nil => intro y h; simp at h
          | cons a as ih =>
            intro y hy
            cases as with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hy
              subst hy; simp [proj]
            | cons a' as' =>
              have hgl' : (a' :: as').getLast? = some (Sum.inl y) := by
                simpa [List.getLast?_cons_cons] using hy
              have hih := ih y hgl'
              have hfm_ne : (a' :: as').filterMap proj ≠ [] := by
                intro h; rw [h] at hih; simp at hih
              cases a with
              | inl x =>
                change (x :: (a' :: as').filterMap proj).getLast? = some y
                cases hfm : (a' :: as').filterMap proj with
                | nil => exact (hfm_ne hfm).elim
                | cons w ws =>
                  rw [List.getLast?_cons_cons]; rwa [← hfm]
              | inr _ =>
                change ((a' :: as').filterMap proj).getLast? = some y
                exact hih
        have hopt : c'.getLast? = some b :=
          hlast_opt (Sum.inl u :: t) b (by rw [List.getLast?_eq_some_getLast (by simp), hb_gl])
        rw [List.getLast?_eq_some_getLast hc'_ne] at hopt
        exact Option.some.inj hopt
      have hclose' : D.adj (c'.getLast hc'_ne) (c'.head hc'_ne) := by
        rw [hc'_last, hc'head hc'_ne]; exact hbu
      refine ⟨c', (isDirCycle_iff_isDirectedCycle D c').mpr ⟨hc'_ne, hc'nd, hc'w, hclose'⟩, ?_⟩
      intro x hx
      rcases List.mem_filterMap.mp hx with ⟨z, hz, hzx⟩
      cases z with
      | inl y => simp [proj] at hzx; rw [← hzx]; exact (hcrmem _).mp (hcr ▸ hz)
      | inr _ => simp [proj] at hzx
  · push Not at hhas_inr
    let c' : List V := c.filterMap proj
    have hall_inl : ∀ z ∈ c, ∃ x : V, z = Sum.inl x := by
      intro z hz; cases z with
      | inl x => exact ⟨x, rfl⟩
      | inr i => exact (hhas_inr i hz).elim
    have hc_eq : c'.map Sum.inl = c := by
      have hgo : ∀ (l : List (V ⊕ Fin m)), (∀ z ∈ l, ∃ x : V, z = Sum.inl x) →
          (l.filterMap proj).map Sum.inl = l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a as ih =>
          intro hall
          obtain ⟨x, rfl⟩ := hall a List.mem_cons_self
          have := ih (fun z hz => hall z (List.mem_cons_of_mem _ hz))
          simp [proj, this]
      exact hgo c hall_inl
    rcases hcyc with ⟨hne, hnd, hw, hclose⟩
    have hc'_ne : c' ≠ [] := fun h => hne (by rw [← hc_eq, h]; rfl)
    have hc'_nd : c'.Nodup := by
      have : (c'.map Sum.inl).Nodup := hc_eq.symm ▸ hnd
      exact this.of_map _
    have hc'_w : IsWalk D c' := by
      have hgo : ∀ (l : List V), IsWalk (expandArc D u v m) (l.map Sum.inl) → IsWalk D l := by
        intro l; induction l with
        | nil => intro _; trivial
        | cons a as ih =>
          intro h; cases as with
          | nil => trivial
          | cons b bs => exact ⟨h.1.1, ih h.2⟩
      exact hgo c' (hc_eq.symm ▸ hw)
    have hc'_close : D.adj (c'.getLast hc'_ne) (c'.head hc'_ne) := by
      have : (expandArc D u v m).adj ((c'.map Sum.inl).getLast (by simp [hc'_ne]))
          ((c'.map Sum.inl).head (by simp [hc'_ne])) := by
        simpa [hc_eq] using hclose
      rw [List.getLast_map, List.head_map] at this
      exact this.1
    refine ⟨c', (isDirCycle_iff_isDirectedCycle D c').mpr ⟨hc'_ne, hc'_nd, hc'_w, hc'_close⟩, ?_⟩
    intro x hx
    rw [← hc_eq]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩

/-- Replace every occurrence of the consecutive transition `u → v` in a list by inserting
`Sum.inr 0, …, Sum.inr (m - 1)` between `Sum.inl u` and `Sum.inl v`. -/
private noncomputable def liftList (u v : V) (m : ℕ) : List V → List (V ⊕ Fin m)
  | [] => []
  | [a] => [Sum.inl a]
  | a :: b :: t =>
    if a = u ∧ b = v then
      Sum.inl a :: (List.finRange m).map Sum.inr ++ liftList u v m (b :: t)
    else Sum.inl a :: liftList u v m (b :: t)

private lemma liftList_ne_nil (u v : V) (m : ℕ) : ∀ {l : List V}, l ≠ [] → liftList u v m l ≠ []
  | [], h => (h rfl).elim
  | [_], _ => by simp [liftList]
  | a :: b :: t, _ => by unfold liftList; split_ifs <;> simp

private lemma liftList_head (u v : V) (m : ℕ) : ∀ {l : List V} (h : l ≠ []),
    (liftList u v m l).head (liftList_ne_nil u v m h) = Sum.inl (l.head h)
  | [], h => (h rfl).elim
  | [_], _ => rfl
  | a :: b :: t, _ => by unfold liftList; split_ifs <;> simp

private lemma liftList_getLast (u v : V) (m : ℕ) : ∀ {l : List V} (h : l ≠ []),
    (liftList u v m l).getLast (liftList_ne_nil u v m h) = Sum.inl (l.getLast h)
  | [], h => (h rfl).elim
  | [_], _ => rfl
  | a :: b :: t, _ => by
    unfold liftList
    have hne := liftList_ne_nil u v m (List.cons_ne_nil b t)
    split_ifs
    · rw [List.getLast_append_of_ne_nil _ hne, liftList_getLast u v m (List.cons_ne_nil b t)]
      rfl
    · rw [List.getLast_cons hne, liftList_getLast u v m (List.cons_ne_nil b t)]
      rfl

private lemma mem_liftList_iff (u v : V) (m : ℕ) : ∀ {l : List V} {z : V ⊕ Fin m},
    z ∈ liftList u v m l ↔
    (∃ x ∈ l, z = Sum.inl x) ∨ (∃ i : Fin m, z = Sum.inr i ∧ ∃ l₁ l₂, l = l₁ ++ u :: v :: l₂)
  | [], z => by simp [liftList]
  | [a], z => by
    simp only [liftList, List.mem_singleton]
    constructor
    · intro h; exact Or.inl ⟨a, rfl, h⟩
    · rintro (⟨x, rfl, h⟩ | ⟨_, _, l₁, l₂, h⟩)
      · exact h
      · have := congrArg List.length h; simp at this; omega
  | a :: b :: t, z => by
    unfold liftList
    split_ifs with hab
    · rcases hab with ⟨rfl, rfl⟩
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange, true_and,
        mem_liftList_iff a b m]
      constructor
      · rintro ((rfl | ⟨i, rfl⟩) | (⟨x, hx, rfl⟩ | ⟨i, rfl, _⟩))
        · exact Or.inl ⟨a, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨i, rfl, [], t, rfl⟩
        · exact Or.inl ⟨x, Or.inr hx, rfl⟩
        · exact Or.inr ⟨i, rfl, [], t, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨i, rfl, _⟩)
        · rcases hx with rfl | hxt
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl ⟨x, hxt, rfl⟩)
        · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · rw [List.mem_cons, mem_liftList_iff u v m]
      constructor
      · rintro (rfl | ⟨x, hx, rfl⟩ | ⟨i, rfl, l₁, l₂, h⟩)
        · exact Or.inl ⟨a, List.mem_cons_self, rfl⟩
        · exact Or.inl ⟨x, List.mem_cons_of_mem a hx, rfl⟩
        · exact Or.inr ⟨i, rfl, a :: l₁, l₂, by simp [h]⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨i, rfl, l₁, l₂, h⟩)
        · rcases List.mem_cons.mp hx with rfl | hxt
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨x, hxt, rfl⟩)
        · cases l₁ with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h
            exact (hab ⟨h.1, h.2.1⟩).elim
          | cons c r =>
            simp only [List.cons_append, List.cons.injEq] at h
            exact Or.inr (Or.inr ⟨i, rfl, r, l₂, h.2⟩)

private lemma liftList_nodup {u v : V} (m : ℕ) : ∀ {l : List V}, l.Nodup → (liftList u v m l).Nodup
  | [], _ => by simp [liftList]
  | [_], _ => by simp [liftList]
  | a :: b :: t, hnd => by
    unfold liftList
    have hcons := List.nodup_cons.mp hnd
    have ha_not : a ∉ b :: t := hcons.1
    have ih := liftList_nodup (u := u) (v := v) m hcons.2
    split_ifs with hab
    · rcases hab with ⟨rfl, rfl⟩
      have hno_uv : ¬ ∃ l₁ l₂, (b :: t) = l₁ ++ a :: b :: l₂ := by
        rintro ⟨l₁, l₂, heq⟩
        exact ha_not (heq ▸ by simp)
      rw [List.nodup_append]
      refine ⟨?_, ih, ?_⟩
      · refine List.nodup_cons.mpr ⟨by simp, (List.nodup_finRange m).map Sum.inr_injective⟩
      · intro z hz w hw hzw
        subst hzw
        rcases List.mem_cons.mp hz with rfl | hzi
        · rcases (mem_liftList_iff a b m).mp hw with ⟨x, hx, heq⟩ | ⟨_, heq, _⟩
          · exact ha_not ((Sum.inl.inj heq) ▸ hx)
          · cases heq
        · rcases List.mem_map.mp hzi with ⟨i, _, rfl⟩
          rcases (mem_liftList_iff a b m).mp hw with ⟨_, _, heq⟩ | ⟨_, _, l₁, l₂, heq⟩
          · cases heq
          · exact hno_uv ⟨l₁, l₂, heq⟩
    · refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hm
      rcases (mem_liftList_iff u v m).mp hm with ⟨x, hx, heq⟩ | ⟨_, heq, _⟩
      · exact ha_not ((Sum.inl.inj heq) ▸ hx)
      · cases heq

private lemma liftList_isWalk {D : Digraph V} {u v : V} {m : ℕ} (hm : 1 ≤ m) :
    ∀ {l : List V}, IsWalk D l → IsWalk (expandArc D u v m) (liftList u v m l)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: t, hw => by
    unfold liftList
    have ih := liftList_isWalk (D := D) (u := u) (v := v) hm hw.2
    split_ifs with hab
    · rcases hab with ⟨rfl, rfl⟩
      have hfin_w : ∀ (k : ℕ) (hk : k ≤ m),
          IsWalk (expandArc D a b m)
            (((List.finRange m).drop (m - k)).map Sum.inr) := by
        intro k
        induction k with
        | zero => intro _; rw [Nat.sub_zero, List.drop_of_length_le (by simp)]; trivial
        | succ k ihk =>
          intro hk
          have hi : m - (k + 1) < (List.finRange m).length := by simp; omega
          have hdrop : (List.finRange m).drop (m - (k + 1)) =
              ⟨m - (k + 1), by omega⟩ :: (List.finRange m).drop (m - k) := by
            rw [show m - k = m - (k + 1) + 1 by omega]
            rw [List.drop_eq_getElem_cons hi]
            simp
          rw [hdrop, List.map_cons]
          cases k with
          | zero =>
            rw [show m - 0 = m by omega, List.drop_of_length_le (by simp)]
            trivial
          | succ k' =>
            have hj : m - (k' + 1) < (List.finRange m).length := by simp; omega
            have hdrop2 : (List.finRange m).drop (m - (k' + 1)) =
                ⟨m - (k' + 1), by omega⟩ :: (List.finRange m).drop (m - k') := by
              rw [show m - k' = m - (k' + 1) + 1 by omega]
              rw [List.drop_eq_getElem_cons hj]
              simp
            have hprev := ihk (by omega)
            rw [hdrop2, List.map_cons] at hprev ⊢
            exact ⟨by dsimp only [expandArc]; omega, hprev⟩
      have hfin_ne : (List.finRange m).map (Sum.inr : Fin m → V ⊕ Fin m) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hfin_head : ((List.finRange m).map (Sum.inr : Fin m → V ⊕ Fin m)).head hfin_ne = Sum.inr ⟨0, by omega⟩ := by
        rw [List.head_map, List.head_eq_getElem_zero]; simp
      have hfin_last : ((List.finRange m).map (Sum.inr : Fin m → V ⊕ Fin m)).getLast hfin_ne =
          Sum.inr ⟨m - 1, by omega⟩ := by
        rw [List.getLast_map, List.getLast_eq_getElem]; simp
      have hmid_w : IsWalk (expandArc D a b m) ((List.finRange m).map Sum.inr) := by
        simpa using hfin_w m le_rfl
      have h1 : IsWalk (expandArc D a b m) (Sum.inl a :: (List.finRange m).map Sum.inr) :=
        isWalk_append_arc' (p := [Sum.inl a]) (q := (List.finRange m).map Sum.inr)
          (List.cons_ne_nil _ _) hfin_ne trivial hmid_w (by rw [hfin_head]; exact ⟨rfl, rfl⟩)
      exact isWalk_append_arc' (List.cons_ne_nil _ _) (liftList_ne_nil a b m (List.cons_ne_nil _ _))
        h1 ih (by
          rw [List.getLast_cons hfin_ne, hfin_last, liftList_head a b m (List.cons_ne_nil _ _)]
          exact Or.inl ⟨show m - 1 + 1 = m by omega, rfl⟩)
    · have hne := liftList_ne_nil u v m (List.cons_ne_nil b t)
      cases hl : liftList u v m (b :: t) with
      | nil => exact (hne hl).elim
      | cons z zs =>
        have hz : z = Sum.inl b := by
          have := liftList_head u v m (List.cons_ne_nil b t)
          simpa [hl] using this
        subst hz
        exact ⟨⟨hw.1, hab⟩, hl ▸ ih⟩

/-- **Exact Cycle-Packing Preservation of `expandArc` (Bang-Jensen–Wang–Wang Lemma 3.5):**
For `m ≥ 1` and `huv : D.adj u v`, `expandArc D u v m` has `k` disjoint directed cycles iff `D`
does! -/
theorem expandArc_hasDisjointDirCycles_iff (D : Digraph V) {u v : V} (huv : D.adj u v)
    {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    HasDisjointDirCycles (expandArc D u v m) k ↔ HasDisjointDirCycles D k := by
  constructor
  · rintro ⟨C, hC, hCd⟩
    have hcomp : ∀ i : Fin k, ∃ c' : List V, IsDirCycle D c' ∧ ∀ x ∈ c', Sum.inl x ∈ C i :=
      fun i => expandArc_compress_cycle huv (hC i)
    refine ⟨fun i => (hcomp i).choose, fun i => (hcomp i).choose_spec.1, ?_⟩
    intro i j hij x hxi hxj
    exact hCd i j hij (Sum.inl x) ((hcomp i).choose_spec.2 x hxi) ((hcomp j).choose_spec.2 x hxj)
  · rintro ⟨C, hC, hCd⟩
    have hlift_i : ∀ i : Fin k, ∃ c' : List (V ⊕ Fin m),
        IsDirCycle (expandArc D u v m) c' ∧
        (∀ x, Sum.inl x ∈ c' ↔ x ∈ C i) ∧
        ((∃ j : Fin m, Sum.inr j ∈ c') → u ∈ C i) := by
      intro i
      have hcyc := (isDirCycle_iff_isDirectedCycle D (C i)).mp (hC i)
      by_cases hu : u ∈ C i
      · obtain ⟨cr, hcrne, hcrcyc, hcrh, hcrmem⟩ := rotate_dirCycle_to_mem hcyc hu
        rcases hcrcyc with ⟨_, hcrnd, hcrw, hclose⟩
        have hlift_c : ∃ c' : List (V ⊕ Fin m),
            IsDirCycle (expandArc D u v m) c' ∧
            (∀ x, Sum.inl x ∈ c' ↔ x ∈ cr) := by
          have hlast_ne_u : cr.getLast hcrne ≠ u := fun h =>
            D.loopless u (by rwa [h, hcrh] at hclose)
          let lc := liftList u v m cr
          have hlc_ne : lc ≠ [] := liftList_ne_nil u v m hcrne
          have hlc_nd : lc.Nodup := liftList_nodup m hcrnd
          have hlc_w : IsWalk (expandArc D u v m) lc := liftList_isWalk hm hcrw
          have hlc_head : lc.head hlc_ne = Sum.inl u := (liftList_head u v m hcrne).trans (by rw [hcrh])
          have hlc_last : lc.getLast hlc_ne = Sum.inl (cr.getLast hcrne) := liftList_getLast u v m hcrne
          by_cases hcv : cr.getLast hcrne = v
          · -- Wait: closing arc is `v → u`, not `u → v` (unless `cr = [u, v]`, handled by `hcrh` = `u`, `getLast` = `v`!).
            -- Even simpler: check if `cr.getLast = u` (impossible)! So closing arc `(cr.getLast, u)` has `cr.getLast ≠ u`!
            have hcl : (expandArc D u v m).adj (lc.getLast hlc_ne) (lc.head hlc_ne) := by
              rw [hlc_last, hlc_head]
              refine ⟨by rwa [← hcrh], fun h => hlast_ne_u h.1⟩
            refine ⟨lc, (isDirCycle_iff_isDirectedCycle _ _).mpr ⟨hlc_ne, hlc_nd, hlc_w, hcl⟩, ?_⟩
            intro x
            rw [mem_liftList_iff]
            constructor
            · rintro (⟨y, hy, heq⟩ | ⟨_, heq, _⟩)
              · exact (Sum.inl.inj heq) ▸ hy
              · cases heq
            · intro hx; exact Or.inl ⟨x, hx, rfl⟩
          · have hcl : (expandArc D u v m).adj (lc.getLast hlc_ne) (lc.head hlc_ne) := by
              rw [hlc_last, hlc_head]
              refine ⟨by rwa [← hcrh], fun h => hlast_ne_u h.1⟩
            refine ⟨lc, (isDirCycle_iff_isDirectedCycle _ _).mpr ⟨hlc_ne, hlc_nd, hlc_w, hcl⟩, ?_⟩
            intro x
            rw [mem_liftList_iff]
            constructor
            · rintro (⟨y, hy, heq⟩ | ⟨_, heq, _⟩)
              · exact (Sum.inl.inj heq) ▸ hy
              · cases heq
            · intro hx; exact Or.inl ⟨x, hx, rfl⟩
        obtain ⟨c', hc', hc'mem⟩ := hlift_c
        exact ⟨c', hc', fun x => (hc'mem x).trans (hcrmem x), fun _ => hu⟩
      · -- `u ∉ C i`, so `C i` never uses arc `(u, v)`!
        rcases hcyc with ⟨hne, hnd, hw, hclose⟩
        have hnot_u : ∀ x ∈ C i, x ≠ u := fun x hx heq => hu (heq ▸ hx)
        let c' : List (V ⊕ Fin m) := (C i).map Sum.inl
        have hc'ne : c' ≠ [] := by simp [c', hne]
        have hc'nd : c'.Nodup := hnd.map Sum.inl_injective
        have hc'w : IsWalk (expandArc D u v m) c' := by
          have hgo : ∀ (l : List V), IsWalk D l → (∀ x ∈ l, x ≠ u) →
              IsWalk (expandArc D u v m) (l.map Sum.inl) := by
            intro l; induction l with
            | nil => intro _ _; trivial
            | cons a as ih =>
              intro h hn; cases as with
              | nil => trivial
              | cons b bs =>
                exact ⟨⟨h.1, fun hp => hn a List.mem_cons_self hp.1⟩,
                  ih h.2 (fun z hz => hn z (List.mem_cons_of_mem _ hz))⟩
          exact hgo (C i) hw hnot_u
        have hc'cl : (expandArc D u v m).adj (c'.getLast hc'ne) (c'.head hc'ne) := by
          rw [List.getLast_map, List.head_map]
          exact ⟨hclose, fun hp => hnot_u _ (List.getLast_mem hne) hp.1⟩
        refine ⟨c', (isDirCycle_iff_isDirectedCycle _ _).mpr ⟨hc'ne, hc'nd, hc'w, hc'cl⟩, ?_, ?_⟩
        · intro x; simp [c']
        · rintro ⟨j, hj⟩; rcases List.mem_map.mp hj with ⟨x, _, hx⟩; cases hx
    refine ⟨fun i => (hlift_i i).choose, fun i => (hlift_i i).choose_spec.1, ?_⟩
    intro i j hij z hzi hzj
    cases z with
    | inl x =>
      exact hCd i j hij x ((hlift_i i).choose_spec.2.1 x |>.mp hzi)
        ((hlift_i j).choose_spec.2.1 x |>.mp hzj)
    | inr r =>
      exact hCd i j hij u ((hlift_i i).choose_spec.2.2 ⟨r, hzi⟩)
        ((hlift_i j).choose_spec.2.2 ⟨r, hzj⟩)

private lemma digraph_transport {A B : Type*} (e : A ≃ B) (D : Digraph A) :
    ∃ D' : Digraph B,
      (∀ u v, D'.adj u v ↔ D.adj (e.symm u) (e.symm v)) ∧
      (IsOriented D → IsOriented D') ∧
      (D.IsStronglyConnected → D'.IsStronglyConnected) ∧
      (∀ k, HasDisjointDirCycles D' k ↔ HasDisjointDirCycles D k) := by
  let D' : Digraph B :=
    { adj := fun u v => D.adj (e.symm u) (e.symm v)
      loopless := fun u => D.loopless (e.symm u) }
  refine ⟨D', fun _ _ => Iff.rfl, fun hor u v h1 h2 => hor _ _ h1 h2, ?_, ?_⟩
  · intro hsc u v
    have hgo : ∀ a b : A, D.Reaches a b → D'.Reaches (e a) (e b) := by
      intro a b hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y _ hxy ih =>
        exact ih.trans (Relation.ReflTransGen.single (by simpa [D'] using hxy))
    simpa using hgo (e.symm u) (e.symm v) (hsc (e.symm u) (e.symm v))
  · intro k
    constructor
    · intro h
      exact hasDisjointDirCycles_of_inj_hom e.symm e.symm.injective (fun _ _ h' => h') h
    · intro h
      exact hasDisjointDirCycles_of_inj_hom e e.injective
        (fun a b hab => by simpa [D'] using hab) h

private lemma exists_outRegular_subdigraph {W : Type*} [Fintype W] [DecidableEq W]
    (D : Digraph W) (d : ℕ) (hdeg : ∀ v : W, d ≤ CyclePacking.outDeg D v) :
    ∃ D' : Digraph W, (∀ u v, D'.adj u v → D.adj u v) ∧ IsOutRegular D' d := by
  have hpick : ∀ v : W, ∃ S : Finset W, S ⊆ Finset.univ.filter (D.adj v) ∧ S.card = d :=
    fun v => Finset.exists_subset_card_eq (hdeg v)
  let D' : Digraph W :=
    { adj := fun u v => v ∈ (hpick u).choose
      loopless := fun u hu => D.loopless u (Finset.mem_filter.mp ((hpick u).choose_spec.1 hu)).2 }
  refine ⟨D', fun u v h => (Finset.mem_filter.mp ((hpick u).choose_spec.1 h)).2, fun v => ?_⟩
  unfold CyclePacking.outDeg
  convert (hpick v).choose_spec.2 using 2
  ext u; simp [D']

private lemma exists_strong_outRegular_counterexample {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] (D : Digraph W) (d k : ℕ) (_hd : 1 ≤ d)
    (hdeg : ∀ v : W, d ≤ CyclePacking.outDeg D v) (hno : ¬ HasDisjointDirCycles D k) :
    ∃ (n : ℕ) (H : Digraph (Fin n)),
      1 ≤ n ∧ H.IsStronglyConnected ∧ IsOutRegular H d ∧
      (IsOriented D → IsOriented H) ∧ ¬ HasDisjointDirCycles H k := by
  obtain ⟨D', hsub, hreg'⟩ := exists_outRegular_subdigraph D d hdeg
  obtain ⟨u₀, hclosed⟩ := exists_sink_scc D'
  let S : Finset W := scc D' u₀
  let Hs : Digraph {v : W // v ∈ S} := D'.induce S
  have hneS : Nonempty {v : W // v ∈ S} := ⟨⟨u₀, mem_scc_self D' u₀⟩⟩
  have hscS : Hs.IsStronglyConnected := scc_induce_isStronglyConnected D' u₀
  have hregS : IsOutRegular Hs d := by
    intro x
    have hcard_eq : CyclePacking.outDeg Hs x = CyclePacking.outDeg D' x.1 := by
      unfold CyclePacking.outDeg
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro y hy
        have hxy : D'.adj x.1 y := (Finset.mem_filter.mp hy).2
        have hyS : y ∈ S := hclosed x.1 x.2 y hxy
        exact ⟨⟨y, hyS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩
    rw [hcard_eq, hreg' x.1]
  have horS : IsOriented D → IsOriented Hs := fun hor x y h1 h2 =>
    hor x.1 y.1 (hsub _ _ h1) (hsub _ _ h2)
  have hnoS : ¬ HasDisjointDirCycles Hs k := fun h =>
    hno (hasDisjointDirCycles_of_inj_hom Subtype.val Subtype.val_injective (fun _ _ h' => hsub _ _ h') h)
  let e : {v : W // v ∈ S} ≃ Fin (Fintype.card {v : W // v ∈ S}) := Fintype.equivFin _
  obtain ⟨H, hHadj, hHor, hHsc, hHcyc⟩ := digraph_transport e Hs
  have hHreg : IsOutRegular H d := by
    intro y
    unfold CyclePacking.outDeg
    rw [← hregS (e.symm y)]
    unfold CyclePacking.outDeg
    refine Finset.card_bij (fun z _ => e.symm z) ?_ ?_ ?_
    · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hHadj y z).mp (Finset.mem_filter.mp hz).2⟩
    · intro _ _ _ _ h; exact e.symm.injective h
    · intro z hz
      exact ⟨e z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hHadj y (e z)).mpr (by simpa using (Finset.mem_filter.mp hz).2)⟩, by simp⟩
  have hnpos : 1 ≤ Fintype.card {v : W // v ∈ S} := Fintype.card_pos_iff.mpr hneS
  exact ⟨_, H, hnpos, hHsc hscS, hHreg, fun h => hHor (horS h), fun h => hnoS ((hHcyc k).mp h)⟩

/-- Direct consequence of Bang-Jensen–Wang–Wang Lemma 3.5: a single finite counterexample of
minimum out-degree `≥ d ≥ 1` produces strongly connected `d`-out-regular counterexamples of every
sufficiently large order `N` (preserving orientedness). -/
theorem exists_large_strong_outRegular_counterexample {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] (D : Digraph W) (d k : ℕ) (hd : 1 ≤ d)
    (hdeg : ∀ v : W, d ≤ CyclePacking.outDeg D v) (hno : ¬ HasDisjointDirCycles D k) :
    ∃ n₁ : ℕ, ∀ N ≥ n₁, ∃ H : Digraph (Fin N),
      H.IsStronglyConnected ∧ IsOutRegular H d ∧
      (IsOriented D → IsOriented H) ∧ ¬ HasDisjointDirCycles H k := by
  obtain ⟨n, H₀, hn1, hsc₀, hreg₀, hor₀, hno₀⟩ :=
    exists_strong_outRegular_counterexample D d k hd hdeg hno
  refine ⟨n, fun N hN => ?_⟩
  by_cases heq : N = n
  · subst heq; exact ⟨H₀, hsc₀, hreg₀, hor₀, hno₀⟩
  · have hm : 1 ≤ N - n := by omega
    let u₀ : Fin n := ⟨0, by omega⟩
    have hpos : 0 < CyclePacking.outDeg H₀ u₀ := by rw [hreg₀ u₀]; omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
    have huv : H₀.adj u₀ v₀ := (Finset.mem_filter.mp hv₀).2
    let G := expandArc H₀ u₀ v₀ (N - n)
    have hGsc : G.IsStronglyConnected := expandArc_isStronglyConnected hsc₀ huv hm
    have hGreg : IsOutRegular G d := expandArc_isOutRegular hreg₀ huv hm
    have hGor : IsOriented D → IsOriented G := fun h => expandArc_isOriented (hor₀ h) huv _
    have hGno : ¬ HasDisjointDirCycles G k := fun h =>
      hno₀ ((expandArc_hasDisjointDirCycles_iff H₀ huv hm k).mp h)
    let e : (Fin n ⊕ Fin (N - n)) ≃ Fin N :=
      Fintype.equivFinOfCardEq (by simp; omega)
    obtain ⟨H, hHadj, hHor, hHsc, hHcyc⟩ := digraph_transport e G
    have hHreg : IsOutRegular H d := by
      intro y
      unfold CyclePacking.outDeg
      rw [← hGreg (e.symm y)]
      unfold CyclePacking.outDeg
      refine Finset.card_bij (fun z _ => e.symm z) ?_ ?_ ?_
      · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hHadj y z).mp (Finset.mem_filter.mp hz).2⟩
      · intro _ _ _ _ h; exact e.symm.injective h
      · intro z hz
        exact ⟨e z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hHadj y (e z)).mpr (by simpa using (Finset.mem_filter.mp hz).2)⟩, by simp⟩
    exact ⟨H, hHsc hGsc, hHreg, fun h => hHor (hGor h), fun h => hGno ((hHcyc k).mp h)⟩

/-- **Bang-Jensen–Wang–Wang (`arXiv:2610.11517v1`, Lemma 3.5), General Digraphs:**
For fixed `k ≥ 1` and `d ≥ 1`, requiring `k` disjoint directed cycles in:
(i) all nonempty finite digraphs with `δ⁺ ≥ d`,
(ii) all sufficiently large finite digraphs with `δ⁺ ≥ d`, and
(iii) all sufficiently large strongly connected `d`-out-regular digraphs,
are pairwise equivalent. -/
theorem out_regular_lift_equiv (k d : ℕ) (_hk : 1 ≤ k) (hd : 1 ≤ d) :
    ((∀ (n : ℕ), 1 ≤ n → ∀ D : Digraph (Fin n),
        (∀ v, d ≤ CyclePacking.outDeg D v) → HasDisjointDirCycles D k) ↔
     (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : Digraph (Fin n),
        (∀ v, d ≤ CyclePacking.outDeg D v) → HasDisjointDirCycles D k)) ∧
    ((∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : Digraph (Fin n),
        (∀ v, d ≤ CyclePacking.outDeg D v) → HasDisjointDirCycles D k) ↔
     (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : Digraph (Fin n),
        D.IsStronglyConnected → IsOutRegular D d → HasDisjointDirCycles D k)) := by
  have h12 : (∀ (n : ℕ), 1 ≤ n → ∀ D : Digraph (Fin n),
        (∀ v, d ≤ CyclePacking.outDeg D v) → HasDisjointDirCycles D k) →
      (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : Digraph (Fin n),
        (∀ v, d ≤ CyclePacking.outDeg D v) → HasDisjointDirCycles D k) :=
    fun h => ⟨1, fun n hn D hdeg => h n hn D hdeg⟩
  have h23 : (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : Digraph (Fin n),
        (∀ v, d ≤ CyclePacking.outDeg D v) → HasDisjointDirCycles D k) →
      (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : Digraph (Fin n),
        D.IsStronglyConnected → IsOutRegular D d → HasDisjointDirCycles D k) :=
    fun ⟨n₀, h⟩ => ⟨n₀, fun n hn D _ hreg => h n hn D (fun v => le_of_eq (hreg v).symm)⟩
  have h31 : (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : Digraph (Fin n),
        D.IsStronglyConnected → IsOutRegular D d → HasDisjointDirCycles D k) →
      (∀ (n : ℕ), 1 ≤ n → ∀ D : Digraph (Fin n),
        (∀ v, d ≤ CyclePacking.outDeg D v) → HasDisjointDirCycles D k) := by
    rintro ⟨n₀, h⟩ n hn D hdeg
    by_contra hno
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨n₁, hgen⟩ := exists_large_strong_outRegular_counterexample D d k hd hdeg hno
    obtain ⟨H, hsc, hreg, _, hHno⟩ := hgen (max n₀ n₁) (le_max_right _ _)
    exact hHno (h (max n₀ n₁) (le_max_left _ _) H hsc hreg)
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

/-- **Bang-Jensen–Wang–Wang (`arXiv:2610.11517v1`, Lemma 3.5), Oriented Graphs:**
Exact equivalence specialized to oriented digraphs (no directed `2`-cycles). -/
theorem out_regular_lift_oriented_equiv (k d : ℕ) (_hk : 1 ≤ k) (hd : 1 ≤ d) :
    ((∀ (n : ℕ), 1 ≤ n → ∀ D : Digraph (Fin n),
        IsOriented D → (∀ v, d ≤ CyclePacking.outDeg D v) → HasDisjointDirCycles D k) ↔
     (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : Digraph (Fin n),
        IsOriented D → (∀ v, d ≤ CyclePacking.outDeg D v) → HasDisjointDirCycles D k)) ∧
    ((∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : Digraph (Fin n),
        IsOriented D → (∀ v, d ≤ CyclePacking.outDeg D v) → HasDisjointDirCycles D k) ↔
     (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : Digraph (Fin n),
        IsOriented D → D.IsStronglyConnected → IsOutRegular D d → HasDisjointDirCycles D k)) := by
  have h12 : (∀ (n : ℕ), 1 ≤ n → ∀ D : Digraph (Fin n),
        IsOriented D → (∀ v, d ≤ CyclePacking.outDeg D v) → HasDisjointDirCycles D k) →
      (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : Digraph (Fin n),
        IsOriented D → (∀ v, d ≤ CyclePacking.outDeg D v) → HasDisjointDirCycles D k) :=
    fun h => ⟨1, fun n hn D hor hdeg => h n hn D hor hdeg⟩
  have h23 : (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : Digraph (Fin n),
        IsOriented D → (∀ v, d ≤ CyclePacking.outDeg D v) → HasDisjointDirCycles D k) →
      (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : Digraph (Fin n),
        IsOriented D → D.IsStronglyConnected → IsOutRegular D d → HasDisjointDirCycles D k) :=
    fun ⟨n₀, h⟩ => ⟨n₀, fun n hn D hor _ hreg => h n hn D hor (fun v => le_of_eq (hreg v).symm)⟩
  have h31 : (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : Digraph (Fin n),
        IsOriented D → D.IsStronglyConnected → IsOutRegular D d → HasDisjointDirCycles D k) →
      (∀ (n : ℕ), 1 ≤ n → ∀ D : Digraph (Fin n),
        IsOriented D → (∀ v, d ≤ CyclePacking.outDeg D v) → HasDisjointDirCycles D k) := by
    rintro ⟨n₀, h⟩ n hn D hor hdeg
    by_contra hno
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨n₁, hgen⟩ := exists_large_strong_outRegular_counterexample D d k hd hdeg hno
    obtain ⟨H, hsc, hreg, hHor, hHno⟩ := hgen (max n₀ n₁) (le_max_right _ _)
    exact hHno (h (max n₀ n₁) (le_max_left _ _) H (hHor hor) hsc hreg)
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

end OutRegularLift

/-! ## Section 6: Concave Regularized Row Potential (Ai–Yi Lemmas 6.1–6.3 & Prop. 6.5 Skeleton) -/

section ConcaveRowPotential

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Row of vertex `i` restricted to remaining subset `S`: `Aᵢ(S) = N⁺(i) ∩ S`. -/
noncomputable def rowOf (D : Digraph V) (S : Finset V) (i : V) : Finset V :=
  S.filter (D.adj i)

/-- Minimum row size `r(S) = min_{i ∈ V} |Aᵢ(S)|`. -/
noncomputable def minRowSize [Nonempty V] (D : Digraph V) (S : Finset V) : ℕ :=
  (Finset.univ.image fun i => (rowOf D S i).card).min' (Finset.univ_nonempty.image _)

/-- Probability simplex on `V`. -/
def IsProbVec (π : V → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1

/-- Price induced by row distribution `π`: `zᵥ = ∑ᵢ πᵢ [v ∈ Aᵢ]`. -/
noncomputable def rowPrice (D : Digraph V) (π : V → ℝ) (v : V) : ℝ :=
  ∑ i, π i * if D.adj i v then 1 else 0

/-- Bernoulli variance sum `Λ_z(S) = ∑_{v ∈ S} zᵥ (1 - zᵥ)`. -/
noncomputable def priceVar (S : Finset V) (z : V → ℝ) : ℝ :=
  ∑ v ∈ S, z v * (1 - z v)

/-- Concave entropy-like regularizer `Ψ(π) = ∑ᵢ πᵢ^α` (`0^α = 0` for `α > 0`). -/
noncomputable def rowPsi (α : ℝ) (π : V → ℝ) : ℝ :=
  ∑ i, (π i) ^ α

/-- `α`-tilted mean indicator `xᵥ(π) = (∑ᵢ πᵢ^α [v ∈ Aᵢ]) / Ψ(π)`. -/
noncomputable def rowMean (α : ℝ) (D : Digraph V) (π : V → ℝ) (v : V) : ℝ :=
  (∑ i, (π i) ^ α * if D.adj i v then 1 else 0) / rowPsi α π

/-- Row squared-deviation `ωᵢ(x) = ∑_{v ∈ S} ([v ∈ Aᵢ] - xᵥ)²`. -/
noncomputable def rowOmega (D : Digraph V) (S : Finset V) (x : V → ℝ) (i : V) : ℝ :=
  ∑ v ∈ S, ((if D.adj i v then (1 : ℝ) else 0) - x v) ^ 2

/-- Regularized row variation energy `E_S(π) = Ψ(π) ∑_{v ∈ S} xᵥ(π) (1 - xᵥ(π))`. -/
noncomputable def rowEnergy (α : ℝ) (D : Digraph V) (S : Finset V) (π : V → ℝ) : ℝ :=
  rowPsi α π * ∑ v ∈ S, rowMean α D π v * (1 - rowMean α D π v)

/-- Count of low-price vertices (`zᵥ ≤ 1/4`) in row `i` restricted to `S`. -/
noncomputable def rowLowCount (D : Digraph V) (S : Finset V) (z : V → ℝ) (i : V) : ℕ :=
  ((rowOf D S i).filter fun v => z v ≤ 1 / 4).card

/-- Concave regularized row potential
`F_S(π) = z(S) - τ * (Ψ(π) + log (1 + E_S(π) / T))`. -/
noncomputable def rowPotential (α τ T : ℝ) (D : Digraph V) (S : Finset V) (π : V → ℝ) : ℝ :=
  (∑ v ∈ S, rowPrice D π v) - τ * (rowPsi α π + Real.log (1 + rowEnergy α D S π / T))

private lemma self_le_rpow_of_unit {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) : x ≤ x ^ α := by
  by_cases h0 : x = 0
  · simp [h0, Real.zero_rpow (ne_of_gt hα0)]
  · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (lt_of_le_of_ne hx0 (Ne.symm h0)) hx1 hα1

/-- Concave power inequality for `α ∈ (0, 1)`: `∑_{j ∈ s} u_j^α ≤ |s|^(1 - α) * (∑_{j ∈ s} u_j)^α`. -/
private lemma sum_rpow_le_card_rpow_mul {ι : Type*} (s : Finset ι) (u : ι → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hu : ∀ j ∈ s, 0 ≤ u j) :
    ∑ j ∈ s, (u j) ^ α ≤ (s.card : ℝ) ^ (1 - α) * (∑ j ∈ s, u j) ^ α := by
  by_cases hs : ∑ j ∈ s, u j = 0
  · have hall : ∀ j ∈ s, u j = 0 := fun j hj =>
      le_antisymm (by
        have hle : u j ≤ ∑ k ∈ s, u k := Finset.single_le_sum hu hj
        linarith) (hu j hj)
    have hzero : ∑ j ∈ s, (u j) ^ α = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [hall j hj, Real.zero_rpow (ne_of_gt hα0)]
    rw [hzero, hs, Real.zero_rpow (ne_of_gt hα0), mul_zero]
  · have hsum_pos : 0 < ∑ j ∈ s, u j := lt_of_le_of_ne (Finset.sum_nonneg hu) (Ne.symm hs)
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by
      by_contra h0; push Not at h0
      have hc0 : s.card = 0 := by exact_mod_cast (le_antisymm h0 (Nat.cast_nonneg _))
      rw [Finset.card_eq_zero.mp hc0] at hsum_pos; simp at hsum_pos
    set m : ℝ := (∑ j ∈ s, u j) / (s.card : ℝ)
    have hm_pos : 0 < m := div_pos hsum_pos hcard_pos
    -- Pointwise Young inequality: `y^α ≤ α * (y / m) * m^α + (1 - α) * m^α`.
    have hpt : ∀ j ∈ s, (u j) ^ α ≤ α * (u j / m) * m ^ α + (1 - α) * m ^ α := by
      intro j hj
      have hy : 0 ≤ u j / m := div_nonneg (hu j hj) (le_of_lt hm_pos)
      have hgm := Real.geom_mean_le_arith_mean2_weighted
        (w₁ := α) (w₂ := 1 - α) (p₁ := u j / m) (p₂ := 1)
        (le_of_lt hα0) (by linarith) hy zero_le_one (by ring)
      simp only [Real.one_rpow, mul_one] at hgm
      have hmul := mul_le_mul_of_nonneg_right hgm (Real.rpow_nonneg (le_of_lt hm_pos) α)
      have hlhs : (u j / m) ^ α * m ^ α = (u j) ^ α := by
        rw [← Real.mul_rpow hy (le_of_lt hm_pos), div_mul_cancel₀ _ (ne_of_gt hm_pos)]
      rw [hlhs] at hmul; linarith
    calc ∑ j ∈ s, (u j) ^ α
        ≤ ∑ j ∈ s, (α * (u j / m) * m ^ α + (1 - α) * m ^ α) := Finset.sum_le_sum hpt
      _ = α * ((∑ j ∈ s, u j) / m) * m ^ α + (s.card : ℝ) * ((1 - α) * m ^ α) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
          simp [mul_assoc]
      _ = (s.card : ℝ) * m ^ α := by
          have : (∑ j ∈ s, u j) / m = (s.card : ℝ) := by
            dsimp only [m]; field_simp [ne_of_gt hsum_pos, ne_of_gt hcard_pos]
          rw [this]; ring
      _ = (s.card : ℝ) ^ (1 - α) * (∑ j ∈ s, u j) ^ α := by
          dsimp only [m]
          rw [Real.div_rpow (le_of_lt hsum_pos) (le_of_lt hcard_pos)]
          have : (s.card : ℝ) / (s.card : ℝ) ^ α = (s.card : ℝ) ^ (1 - α) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (s.card : ℝ)]
            rw [← Real.rpow_sub hcard_pos]
          calc (s.card : ℝ) * ((∑ j ∈ s, u j) ^ α / (s.card : ℝ) ^ α)
              = ((s.card : ℝ) / (s.card : ℝ) ^ α) * (∑ j ∈ s, u j) ^ α := by ring
            _ = (s.card : ℝ) ^ (1 - α) * (∑ j ∈ s, u j) ^ α := by rw [this]

omit [DecidableEq V] in
/-- Completing the square shows `E_S(π) ≤ ∑ᵢ πᵢ^α ωᵢ(x)` for every `x`, with equality at
`x = rowMean α D π`. -/
lemma rowEnergy_le_sum_omega {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (D : Digraph V) (S : Finset V)
    {π : V → ℝ} (hπ : IsProbVec π) (x : V → ℝ) :
    rowEnergy α D S π ≤ ∑ i, (π i) ^ α * rowOmega D S x i := by
  have hpsi_pos : 0 < rowPsi α π := by
    have h1 : 1 ≤ rowPsi α π := by
      rw [← hπ.2]
      refine Finset.sum_le_sum fun i _ => self_le_rpow_of_unit (hπ.1 i)
        (hπ.2 ▸ Finset.single_le_sum (fun j _ => hπ.1 j) (Finset.mem_univ i)) hα0 hα1
    linarith
  have hrew : ∑ i, (π i) ^ α * rowOmega D S x i =
      ∑ v ∈ S, ∑ i, (π i) ^ α * ((if D.adj i v then (1 : ℝ) else 0) - x v) ^ 2 := by
    simp_rw [rowOmega, Finset.mul_sum]; exact Finset.sum_comm
  rw [hrew, rowEnergy, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  set m := rowMean α D π v
  set A := ∑ i, (π i) ^ α * (if D.adj i v then (1 : ℝ) else 0)
  have hA : A = rowPsi α π * m := by
    dsimp only [A, m, rowMean]; field_simp [ne_of_gt hpsi_pos]
  have hsum_sq : ∑ i, (π i) ^ α * ((if D.adj i v then (1 : ℝ) else 0) - x v) ^ 2 =
      rowPsi α π * m * (1 - m) + rowPsi α π * (x v - m) ^ 2 := by
    have hexp : ∀ i, (π i) ^ α * ((if D.adj i v then (1 : ℝ) else 0) - x v) ^ 2 =
        (π i) ^ α * (if D.adj i v then (1 : ℝ) else 0) -
        2 * x v * ((π i) ^ α * (if D.adj i v then (1 : ℝ) else 0)) +
        (x v) ^ 2 * (π i) ^ α := fun i => by split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change A - 2 * x v * A + (x v) ^ 2 * rowPsi α π = _
    rw [hA]; ring
  rw [hsum_sq]
  nlinarith [sq_nonneg (x v - m)]

omit [DecidableEq V] in
lemma rowEnergy_eq_sum_omega_mean {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (D : Digraph V) (S : Finset V)
    {π : V → ℝ} (hπ : IsProbVec π) :
    rowEnergy α D S π = ∑ i, (π i) ^ α * rowOmega D S (rowMean α D π) i := by
  have hpsi_pos : 0 < rowPsi α π := by
    have : 1 ≤ rowPsi α π := by
      rw [← hπ.2]
      refine Finset.sum_le_sum fun i _ => self_le_rpow_of_unit (hπ.1 i)
        (hπ.2 ▸ Finset.single_le_sum (fun j _ => hπ.1 j) (Finset.mem_univ i)) hα0 hα1
    linarith
  have hrew : ∑ i, (π i) ^ α * rowOmega D S (rowMean α D π) i =
      ∑ v ∈ S, ∑ i, (π i) ^ α * ((if D.adj i v then (1 : ℝ) else 0) - rowMean α D π v) ^ 2 := by
    simp_rw [rowOmega, Finset.mul_sum]; exact Finset.sum_comm
  rw [hrew, rowEnergy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  set m := rowMean α D π v
  set A := ∑ i, (π i) ^ α * (if D.adj i v then (1 : ℝ) else 0)
  have hA : A = rowPsi α π * m := by
    dsimp only [A, m, rowMean]; field_simp [ne_of_gt hpsi_pos]
  have hexp : ∀ i, (π i) ^ α * ((if D.adj i v then (1 : ℝ) else 0) - m) ^ 2 =
      (π i) ^ α * (if D.adj i v then (1 : ℝ) else 0) -
      2 * m * ((π i) ^ α * (if D.adj i v then (1 : ℝ) else 0)) +
      m ^ 2 * (π i) ^ α := fun i => by split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change rowPsi α π * (m * (1 - m)) = A - 2 * m * A + m ^ 2 * rowPsi α π
  rw [hA]; ring

omit [DecidableEq V] in
lemma rowPsi_ge_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {π : V → ℝ} (hπ : IsProbVec π) :
    1 ≤ rowPsi α π := by
  rw [← hπ.2]
  refine Finset.sum_le_sum fun i _ => self_le_rpow_of_unit (hπ.1 i)
    (hπ.2 ▸ Finset.single_le_sum (fun j _ => hπ.1 j) (Finset.mem_univ i)) hα0 hα1

omit [DecidableEq V] in
lemma rowPsi_le_exp_bound {L : ℝ} (hL : 3 ≤ L)
    (hn : (Fintype.card V : ℝ) ≤ Real.exp (0.3 * L)) {π : V → ℝ} (hπ : IsProbVec π) :
    rowPsi (1 - 1 / L) π ≤ Real.exp 0.3 := by
  have hα0 : 0 < 1 - 1 / L := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hα1 : 1 - 1 / L < 1 := by linarith [show (0 : ℝ) < 1 / L by positivity]
  have h1 := sum_rpow_le_card_rpow_mul Finset.univ π hα0 hα1 (fun i _ => hπ.1 i)
  simp only [Finset.card_univ, hπ.2, Real.one_rpow, mul_one, show 1 - (1 - 1 / L) = 1 / L by ring] at h1
  calc rowPsi (1 - 1 / L) π ≤ (Fintype.card V : ℝ) ^ (1 / L) := h1
    _ ≤ (Real.exp (0.3 * L)) ^ (1 / L) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hn (by positivity)
    _ = Real.exp ((0.3 * L) * (1 / L)) := (Real.exp_mul _ _).symm
    _ = Real.exp 0.3 := by congr 1; field_simp

private lemma exp_06_lt_two : Real.exp 0.6 < 2 := by
  have h := Real.log_two_gt_d9
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mp (by linarith)

private lemma exp_03_lt_three_halves : Real.exp 0.3 < 3 / 2 := by
  have h06 := exp_06_lt_two
  have hsq : (Real.exp 0.3) ^ 2 = Real.exp 0.6 := by
    rw [sq, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 0.3]

omit [DecidableEq V] in
lemma rowMean_mem_Icc {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (D : Digraph V) {π : V → ℝ} (hπ : IsProbVec π) (v : V) :
    0 ≤ rowMean α D π v ∧ rowMean α D π v ≤ 1 := by
  have hpsi_pos : 0 < rowPsi α π := lt_of_lt_of_le zero_lt_one (rowPsi_ge_one hα0 hα1 hπ)
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (Real.rpow_nonneg (hπ.1 i) α) (by split_ifs <;> norm_num)) (le_of_lt hpsi_pos)
  · rw [rowMean, div_le_one hpsi_pos]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs <;> linarith [Real.rpow_nonneg (hπ.1 i) α]

omit [DecidableEq V] in
lemma rowPrice_mem_Icc (D : Digraph V) {π : V → ℝ} (hπ : IsProbVec π) (v : V) :
    0 ≤ rowPrice D π v ∧ rowPrice D π v ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hπ.1 i) (by split_ifs <;> norm_num)
  · rw [← hπ.2]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs <;> linarith [hπ.1 i]

omit [DecidableEq V] in
lemma rowEnergy_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (D : Digraph V) (S : Finset V)
    {π : V → ℝ} (hπ : IsProbVec π) : 0 ≤ rowEnergy α D S π := by
  refine mul_nonneg (le_trans zero_le_one (rowPsi_ge_one hα0 hα1 hπ))
    (Finset.sum_nonneg fun v _ => ?_)
  have hm := rowMean_mem_Icc hα0 hα1 D hπ v
  exact mul_nonneg hm.1 (by linarith [hm.2])

omit [DecidableEq V] in
lemma rowEnergy_le_card_mul_psi {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (D : Digraph V) (S : Finset V)
    {π : V → ℝ} (hπ : IsProbVec π) :
    rowEnergy α D S π ≤ (S.card : ℝ) * rowPsi α π / 4 := by
  have hpsi_nn : 0 ≤ rowPsi α π := le_trans zero_le_one (rowPsi_ge_one hα0 hα1 hπ)
  have hsum : ∑ v ∈ S, rowMean α D π v * (1 - rowMean α D π v) ≤ (S.card : ℝ) / 4 := by
    calc ∑ v ∈ S, rowMean α D π v * (1 - rowMean α D π v)
        ≤ ∑ _v ∈ S, (1 / 4 : ℝ) := Finset.sum_le_sum fun v _ => by
          nlinarith [sq_nonneg (rowMean α D π v - 1 / 2)]
      _ = (S.card : ℝ) / 4 := by simp; ring
  calc rowEnergy α D S π = rowPsi α π * ∑ v ∈ S, rowMean α D π v * (1 - rowMean α D π v) := rfl
    _ ≤ rowPsi α π * ((S.card : ℝ) / 4) := mul_le_mul_of_nonneg_left hsum hpsi_nn
    _ = (S.card : ℝ) * rowPsi α π / 4 := by ring

omit [DecidableEq V] in
lemma rowPrice_sum_eq (D : Digraph V) (S : Finset V) (π : V → ℝ) :
    ∑ v ∈ S, rowPrice D π v = ∑ i, π i * ((rowOf D S i).card : ℝ) := by
  simp_rw [rowPrice, Finset.sum_comm (s := S) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, rowOf, Finset.card_filter]; push_cast; rfl

omit [DecidableEq V] in
/-- **Ai–Yi `arXiv:2612.36586v1`, Lemma 6.1(b):** the minimum of `rowPotential` on the simplex is
attained, and every minimizer has strictly positive coordinates. -/
theorem row_potential_exists_min_and_pos [Nonempty V] {L τ T : ℝ}
    (hL : 3 ≤ L) (hτ : 0 < τ) (hT : 0 < T) (D : Digraph V) (S : Finset V) :
    (∃ π : V → ℝ, IsProbVec π ∧ ∀ q : V → ℝ, IsProbVec q →
      rowPotential (1 - 1 / L) τ T D S π ≤ rowPotential (1 - 1 / L) τ T D S q) ∧
    (∀ π : V → ℝ, IsProbVec π →
      (∀ q : V → ℝ, IsProbVec q →
        rowPotential (1 - 1 / L) τ T D S π ≤ rowPotential (1 - 1 / L) τ T D S q) →
      ∀ i : V, 0 < π i) := by
  set α := 1 - 1 / L
  have hα0 : 0 < α := by dsimp only [α]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hα1 : α < 1 := by dsimp only [α]; linarith [show (0 : ℝ) < 1 / L by positivity]
  let Δ : Set (V → ℝ) := {π | (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1}
  have hΔ_comp : IsCompact Δ := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : V => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed Δ := by
      have hnn : IsClosed {π : V → ℝ | ∀ i, 0 ≤ π i} := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun i : V =>
          isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_apply i)
      exact hnn.inter (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    refine hbox.of_isClosed_subset hclosed fun π hπ i _ => ⟨hπ.1 i, ?_⟩
    exact hπ.2 ▸ Finset.single_le_sum (fun j _ => hπ.1 j) (Finset.mem_univ i)
  have hΔ_ne : Δ.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨fun i => if i = v₀ then 1 else 0, fun i => by dsimp only; split_ifs <;> norm_num, by simp⟩
  have hpsi_cont : Continuous (rowPsi (V := V) α) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).rpow_const fun _ => Or.inr (le_of_lt hα0)
  have hcont : ContinuousOn (rowPotential α τ T D S) Δ := by
    refine ContinuousOn.sub ?_ (ContinuousOn.mul continuousOn_const (ContinuousOn.add hpsi_cont.continuousOn ?_))
    · exact (continuous_finsetSum _ fun v _ =>
        continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const).continuousOn
    · have hmean_cont : ∀ v : V, ContinuousOn (fun π : V → ℝ => rowMean α D π v) Δ := fun v =>
        ContinuousOn.div
          (continuous_finsetSum _ fun i _ =>
            ((continuous_apply i).rpow_const fun _ => Or.inr (le_of_lt hα0)).mul continuous_const).continuousOn
          hpsi_cont.continuousOn
          (fun π hπ => ne_of_gt (lt_of_lt_of_le zero_lt_one (rowPsi_ge_one hα0 (le_of_lt hα1) hπ)))
      have heng_cont : ContinuousOn (rowEnergy α D S) Δ :=
        hpsi_cont.continuousOn.mul (continuousOn_finsetSum S fun v _ =>
          (hmean_cont v).mul (continuousOn_const.sub (hmean_cont v)))
      exact ContinuousOn.log (continuousOn_const.add (heng_cont.div_const T)) fun π hπ => by
        have := rowEnergy_nonneg hα0 (le_of_lt hα1) D S hπ; positivity
  constructor
  · obtain ⟨π, hπΔ, hmin⟩ := hΔ_comp.exists_isMinOn hΔ_ne hcont
    exact ⟨π, hπΔ, fun q hq => hmin hq⟩
  · intro π hπ hmin j
    by_contra hnp
    have hj0 : π j = 0 := le_antisymm (le_of_not_gt hnp) (hπ.1 j)
    have hex_pos : ∃ i : V, 0 < π i := by
      by_contra hall; push Not at hall
      have : ∑ i, π i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hπ.1 i)
      linarith [hπ.2]
    obtain ⟨i, hi_pos⟩ := hex_pos
    have hij : i ≠ j := fun h => by rw [h, hj0] at hi_pos; linarith
    -- Transfer `u ∈ (0, π i / 2]` from `i` to `j`.
    set c : ℝ := α * (π i / 2) ^ (α - 1)
    have hc_pos : 0 < c := by positivity
    set K : ℝ := (S.card : ℝ) + τ * c * (1 + (S.card : ℝ) / T)
    have hK_pos : 0 < K := by positivity
    set u : ℝ := min (π i / 2) ((τ / (2 * K)) ^ L)
    have hu_pos : 0 < u := lt_min (by linarith) (Real.rpow_pos_of_pos (by positivity) L)
    have hu_le_half : u ≤ π i / 2 := min_le_left _ _
    let π' : V → ℝ := fun k => if k = j then u else if k = i then π i - u else π k
    have hπ'_prob : IsProbVec π' := by
      refine ⟨fun k => ?_, ?_⟩
      · dsimp only [π']; split_ifs <;> linarith [hπ.1 k]
      · have hdiff : ∀ k : V, π' k - π k =
            (if k = j then u else 0) - (if k = i then u else 0) := fun k => by
          dsimp only [π']
          by_cases hkj : k = j
          · subst hkj; simp [hij.symm, hj0]
          · by_cases hki : k = i
            · subst hki; simp [hkj]
            · simp [hkj, hki]
        have hsum_diff : ∑ k, (π' k - π k) = 0 := by
          simp_rw [hdiff, Finset.sum_sub_distrib]; simp
        rw [Finset.sum_sub_distrib] at hsum_diff
        linarith [hπ.2]
    -- Mean Value Theorem bound: `(π i)^α - (π i - u)^α ≤ c * u`.
    have hmvt : (π i) ^ α - (π i - u) ^ α ≤ c * u := by
      have hderiv : ∀ x ∈ Set.Icc (π i - u) (π i),
          HasDerivAt (fun t : ℝ => t ^ α) (α * x ^ (α - 1)) x := fun x hx =>
        Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
      have hcont' : ContinuousOn (fun t : ℝ => t ^ α) (Set.Icc (π i - u) (π i)) :=
        fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      have hdiff' : DifferentiableOn ℝ (fun t : ℝ => t ^ α) (Set.Ioo (π i - u) (π i)) :=
        fun x hx => (hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ => t ^ α) (by linarith : π i - u < π i) hcont' hdiff'
      have hd_eq : deriv (fun t : ℝ => t ^ α) ξ = α * ξ ^ (α - 1) :=
        (hderiv ξ ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩).deriv
      have hξ_ge : π i / 2 ≤ ξ := by linarith [hξ.1]
      have hd_le : α * ξ ^ (α - 1) ≤ c := by
        dsimp only [c]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hα0)
        exact Real.rpow_le_rpow_of_nonpos (by linarith) hξ_ge (by linarith)
      rw [hd_eq, eq_div_iff (by linarith)] at hslope
      have : α * ξ ^ (α - 1) * u ≤ c * u := mul_le_mul_of_nonneg_right hd_le (le_of_lt hu_pos)
      linarith
    have hpsi_diff : u ^ α - c * u ≤ rowPsi α π' - rowPsi α π := by
      have hrew : rowPsi α π' - rowPsi α π =
          u ^ α - ((π i) ^ α - (π i - u) ^ α) := by
        unfold rowPsi
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ k : V, (π' k) ^ α - (π k) ^ α =
            (if k = j then u ^ α else 0) -
            (if k = i then (π i) ^ α - (π i - u) ^ α else 0) := fun k => by
          dsimp only [π']
          by_cases hkj : k = j
          · subst hkj; simp [hij.symm, hj0, Real.zero_rpow (ne_of_gt hα0)]
          · by_cases hki : k = i
            · subst hki; simp [hkj]
            · simp [hkj, hki]
        simp_rw [hpt, Finset.sum_sub_distrib]; simp
      linarith
    have hprice_diff : (∑ v ∈ S, rowPrice D π' v) - (∑ v ∈ S, rowPrice D π v) ≤ u * (S.card : ℝ) := by
      rw [rowPrice_sum_eq, rowPrice_sum_eq, ← Finset.sum_sub_distrib]
      have hpt : ∀ k : V, (π' k - π k) * ((rowOf D S k).card : ℝ) =
          (if k = j then u * ((rowOf D S j).card : ℝ) else 0) -
          (if k = i then u * ((rowOf D S i).card : ℝ) else 0) := fun k => by
        dsimp only [π']
        by_cases hkj : k = j
        · subst hkj; simp [hij.symm, hj0]
        · by_cases hki : k = i
          · subst hki; simp [hkj]
          · simp [hkj, hki]
      have hrew : ∑ k, (π' k * ((rowOf D S k).card : ℝ) - π k * ((rowOf D S k).card : ℝ)) =
          u * ((rowOf D S j).card : ℝ) - u * ((rowOf D S i).card : ℝ) := by
        simp_rw [← sub_mul, hpt, Finset.sum_sub_distrib]; simp
      rw [hrew]
      have hjcard : ((rowOf D S j).card : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
      nlinarith [show (0 : ℝ) ≤ ((rowOf D S i).card : ℝ) from Nat.cast_nonneg _]
    have heng_diff : rowEnergy α D S π - rowEnergy α D S π' ≤ c * u * (S.card : ℝ) := by
      let x' := rowMean α D π'
      have h1 := rowEnergy_eq_sum_omega_mean hα0 (le_of_lt hα1) D S hπ'_prob
      have h2 := rowEnergy_le_sum_omega hα0 (le_of_lt hα1) D S hπ x'
      have hω_le : rowOmega D S x' i ≤ (S.card : ℝ) := by
        calc rowOmega D S x' i ≤ ∑ _v ∈ S, (1 : ℝ) := Finset.sum_le_sum fun v _ => by
              have hm := rowMean_mem_Icc hα0 (le_of_lt hα1) D hπ'_prob v
              split_ifs <;> nlinarith
          _ = (S.card : ℝ) := by simp
      have hsum_sub : (∑ k, (π k) ^ α * rowOmega D S x' k) -
          (∑ k, (π' k) ^ α * rowOmega D S x' k) ≤
          ((π i) ^ α - (π i - u) ^ α) * rowOmega D S x' i := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ k : V, (π k) ^ α * rowOmega D S x' k - (π' k) ^ α * rowOmega D S x' k =
            (if k = i then ((π i) ^ α - (π i - u) ^ α) * rowOmega D S x' i else 0) -
            (if k = j then u ^ α * rowOmega D S x' j else 0) := fun k => by
          dsimp only [π']
          by_cases hkj : k = j
          · subst hkj; simp [hij.symm, hj0, Real.zero_rpow (ne_of_gt hα0)]
          · by_cases hki : k = i
            · subst hki; simp [hkj]; ring
            · simp [hkj, hki]
        simp_rw [hpt, Finset.sum_sub_distrib]; simp
        exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu_pos) α)
          (Finset.sum_nonneg fun v _ => sq_nonneg _)
      have hω_nn : 0 ≤ rowOmega D S x' i := Finset.sum_nonneg fun v _ => sq_nonneg _
      have hmul1 : ((π i) ^ α - (π i - u) ^ α) * rowOmega D S x' i ≤ (c * u) * rowOmega D S x' i :=
        mul_le_mul_of_nonneg_right hmvt hω_nn
      have hmul2 : (c * u) * rowOmega D S x' i ≤ (c * u) * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hω_le (mul_nonneg (le_of_lt hc_pos) (le_of_lt hu_pos))
      linarith
    have hlog_diff : Real.log (1 + rowEnergy α D S π / T) - Real.log (1 + rowEnergy α D S π' / T) ≤
        c * u * (S.card : ℝ) / T := by
      have ha_nn : 0 ≤ rowEnergy α D S π := rowEnergy_nonneg hα0 (le_of_lt hα1) D S hπ
      have hb_nn : 0 ≤ rowEnergy α D S π' := rowEnergy_nonneg hα0 (le_of_lt hα1) D S hπ'_prob
      rw [← Real.log_div (by positivity) (by positivity)]
      have hstep := Real.log_le_sub_one_of_pos (show 0 < (1 + rowEnergy α D S π / T) / (1 + rowEnergy α D S π' / T) by positivity)
      have hfrac : (1 + rowEnergy α D S π / T) / (1 + rowEnergy α D S π' / T) - 1 =
          (rowEnergy α D S π - rowEnergy α D S π') / (T * (1 + rowEnergy α D S π' / T)) := by
        field_simp; ring
      rw [hfrac] at hstep
      have hle_rhs : (rowEnergy α D S π - rowEnergy α D S π') / (T * (1 + rowEnergy α D S π' / T)) ≤
          c * u * (S.card : ℝ) / T := by
        by_cases hd : rowEnergy α D S π - rowEnergy α D S π' ≤ 0
        · exact le_trans (div_nonpos_of_nonpos_of_nonneg hd (by positivity)) (by positivity)
        · push Not at hd
          calc _ ≤ (c * u * (S.card : ℝ)) / (T * (1 + rowEnergy α D S π' / T)) :=
                div_le_div_of_nonneg_right heng_diff (by positivity)
            _ ≤ (c * u * (S.card : ℝ)) / T :=
                div_le_div_of_nonneg_left (by positivity) hT
                  (by have : 0 ≤ rowEnergy α D S π' := hb_nn; nlinarith [div_nonneg hb_nn (le_of_lt hT)])
      linarith
    have hF_diff : rowPotential α τ T D S π' - rowPotential α τ T D S π ≤ K * u - τ * u ^ α := by
      unfold rowPotential
      have hK_eq : K * u = u * (S.card : ℝ) + τ * c * u + τ * (c * u * (S.card : ℝ) / T) := by
        dsimp only [K]; ring
      nlinarith
    have hu_small : K * u - τ * u ^ α < 0 := by
      have hu_rpow : u ^ (1 / L) ≤ τ / (2 * K) := by
        calc u ^ (1 / L) ≤ ((τ / (2 * K)) ^ L) ^ (1 / L) :=
              Real.rpow_le_rpow (le_of_lt hu_pos) (min_le_right _ _) (by positivity)
          _ = (τ / (2 * K)) ^ (L * (1 / L)) := (Real.rpow_mul (by positivity) _ _).symm
          _ = τ / (2 * K) := by rw [mul_one_div_cancel (by linarith), Real.rpow_one]
      have hsplit : u = u ^ α * u ^ (1 / L) := by
        rw [← Real.rpow_add hu_pos, show α + 1 / L = 1 by dsimp only [α]; ring, Real.rpow_one]
      have hua_pos : 0 < u ^ α := Real.rpow_pos_of_pos hu_pos α
      conv_lhs => arg 1; arg 2; rw [hsplit]
      have : K * (u ^ α * u ^ (1 / L)) ≤ (τ / 2) * u ^ α := by
        have h1 : K * u ^ (1 / L) ≤ τ / 2 := by
          have := mul_le_mul_of_nonneg_left hu_rpow (le_of_lt hK_pos)
          have hKeq : K * (τ / (2 * K)) = τ / 2 := by field_simp [ne_of_gt hK_pos]
          linarith
        nlinarith
      nlinarith
    linarith [hmin π' hπ'_prob]

/-- **Ai–Yi `arXiv:2612.36586v1`, Lemma 6.1(c)–(d) (KKT first-order optimality & price sum bound):**
At any minimizer `π` of `rowPotential`, all coordinates satisfy the exact Euler–Lagrange equation
`|Aᵢ(S)| - τ * α * πᵢ^(α - 1) * (1 + ωᵢ / (T + E)) = γ` with `γ < r(S)`. -/
theorem row_potential_kkt [Nonempty V] {L τ T : ℝ}
    (hL : 3 ≤ L) (hτ : 0 < τ) (hT : 0 < T) (D : Digraph V) (S : Finset V)
    {π : V → ℝ} (hπ : IsProbVec π)
    (hmin : ∀ q : V → ℝ, IsProbVec q →
      rowPotential (1 - 1 / L) τ T D S π ≤ rowPotential (1 - 1 / L) τ T D S q) :
    let α := 1 - 1 / L
    let x := rowMean α D π
    let E := rowEnergy α D S π
    ∃ γ : ℝ, γ < (minRowSize D S : ℝ) ∧
      ∀ i : V, ((rowOf D S i).card : ℝ) -
        τ * α * (π i) ^ (α - 1) * (1 + rowOmega D S x i / (T + E)) = γ := by
  intro α x E
  have hpos : ∀ i, 0 < π i := (row_potential_exists_min_and_pos hL hτ hT D S).2 π hπ hmin
  have hα0 : 0 < α := by dsimp only [α]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hα1 : α < 1 := by dsimp only [α]; linarith [show (0 : ℝ) < 1 / L by positivity]
  have hE_nn : 0 ≤ E := rowEnergy_nonneg hα0 (le_of_lt hα1) D S hπ
  let g : V → ℝ := fun i =>
    ((rowOf D S i).card : ℝ) - τ * α * (π i) ^ (α - 1) * (1 + rowOmega D S x i / (T + E))
  have hg_eq : ∀ i j : V, g i = g j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · -- Direct smooth first-order optimality along the simplex edge `q(t) = π + t(eᵢ - eⱼ)`.
      let q : ℝ → V → ℝ := fun t k => if k = i then π i + t else if k = j then π j - t else π k
      let φ : ℝ → ℝ := fun t => rowPotential α τ T D S (q t)
      have hq0_eq : q 0 = π := by
        ext k; dsimp only [q]; by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2, Ne.symm hij]
      have hqt_prob_mem : ∀ t, |t| < min (π i) (π j) → IsProbVec (q t) := by
        intro t ht
        have ht1 : |t| < π i := lt_of_lt_of_le ht (min_le_left _ _)
        have ht2 : |t| < π j := lt_of_lt_of_le ht (min_le_right _ _)
        refine ⟨fun k => ?_, ?_⟩
        · dsimp only [q]
          split_ifs
          · linarith [(abs_lt.mp ht1).1]
          · linarith [(abs_lt.mp ht2).2]
          · exact hπ.1 k
        · have hpt : ∀ k : V, q t k - π k =
              (if k = i then t else 0) - (if k = j then t else 0) := fun k => by
            dsimp only [q]
            by_cases hki : k = i
            · subst hki; simp [hij]
            · by_cases hkj : k = j
              · subst hkj; simp [hki]
              · simp [hki, hkj]
          have hsd : ∑ k, (q t k - π k) = 0 := by
            simp_rw [hpt, Finset.sum_sub_distrib]; simp
          rw [Finset.sum_sub_distrib] at hsd; linarith [hπ.2]
      have hloc : IsLocalMin φ 0 := by
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (lt_min (hpos i) (hpos j))) fun t ht => ?_
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        change rowPotential α τ T D S (q 0) ≤ rowPotential α τ T D S (q t)
        rw [hq0_eq]
        exact hmin (q t) (hqt_prob_mem t ht)
      -- Compute `HasDerivAt` of coordinates, `rowPsi`, `rowMean`, and `rowEnergy` at `t = 0`.
      have hq_deriv : ∀ k : V, HasDerivAt (fun t => q t k)
          ((if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0)) 0 := fun k => by
        by_cases hki : k = i
        · subst hki
          simp only [q, ↓reduceIte, hij, sub_zero]
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (π k)
        · by_cases hkj : k = j
          · subst hkj
            simp only [q, hki, ↓reduceIte, zero_sub]
            simpa using (hasDerivAt_id (0 : ℝ)).const_sub (π k)
          · simp only [q, hki, hkj, ↓reduceIte, sub_self]
            exact hasDerivAt_const 0 (π k)
      have hq_rpow_deriv : ∀ k : V, HasDerivAt (fun t => (q t k) ^ α)
          (α * (π k) ^ (α - 1) * ((if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0))) 0 := fun k => by
        have hq0 : q 0 k = π k := congrFun hq0_eq k
        have hr' : HasDerivAt (fun x : ℝ => x ^ α) (α * (π k) ^ (α - 1)) (q 0 k) := by
          have hr := Real.hasDerivAt_rpow_const (p := α) (x := q 0 k) (Or.inl (hq0 ▸ ne_of_gt (hpos k)))
          have heq : α * (q 0 k) ^ (α - 1) = α * (π k) ^ (α - 1) := by rw [hq0]
          exact heq ▸ hr
        exact hr'.comp 0 (hq_deriv k)
      have hsum1 : HasDerivAt (fun t => ∑ k, q t k * ((rowOf D S k).card : ℝ))
          (((rowOf D S i).card : ℝ) - ((rowOf D S j).card : ℝ)) 0 := by
        have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hq_deriv k).mul_const ((rowOf D S k).card : ℝ)
        convert h using 1
        simp_rw [sub_mul, Finset.sum_sub_distrib]; simp
      have hsum_psi : HasDerivAt (fun t => rowPsi α (q t))
          (α * (π i) ^ (α - 1) - α * (π j) ^ (α - 1)) 0 := by
        have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hq_rpow_deriv k
        have hd : ∑ k : V, α * (π k) ^ (α - 1) * ((if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0)) =
            α * (π i) ^ (α - 1) - α * (π j) ^ (α - 1) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]; simp
        exact hd ▸ h
      have hsum_E : HasDerivAt (fun t => ∑ k, (q t k) ^ α * rowOmega D S x k)
          (α * (π i) ^ (α - 1) * rowOmega D S x i - α * (π j) ^ (α - 1) * rowOmega D S x j) 0 := by
        have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hq_rpow_deriv k).mul_const (rowOmega D S x k)
        convert h using 1
        simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]; simp
      have hpsi0_ne : rowPsi α (q 0) ≠ 0 := by
        rw [hq0_eq]; exact ne_of_gt (lt_of_lt_of_le zero_lt_one (rowPsi_ge_one hα0 (le_of_lt hα1) hπ))
      have hmean_diff_sq_d : ∀ v : V,
          HasDerivAt (fun t => (rowMean α D (q t) v - x v) ^ 2) 0 0 := fun v => by
        have hnum_d := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
          (hq_rpow_deriv k).mul_const (if D.adj k v then (1 : ℝ) else 0)
        have hmean_d : HasDerivAt (fun t => rowMean α D (q t) v) _ 0 :=
          hnum_d.fun_div hsum_psi hpsi0_ne
        have hsub_d : HasDerivAt (fun t => rowMean α D (q t) v - x v) _ 0 :=
          hmean_d.sub_const (x v)
        have hmul_d : HasDerivAt (fun t => (rowMean α D (q t) v - x v) * (rowMean α D (q t) v - x v)) _ 0 :=
          hsub_d.fun_mul hsub_d
        have hval0 : rowMean α D (q 0) v - x v = 0 := by rw [hq0_eq]; dsimp only [x]; ring
        have hsq_eq : (fun t => (rowMean α D (q t) v - x v) ^ 2) =
            fun t => (rowMean α D (q t) v - x v) * (rowMean α D (q t) v - x v) := by
          ext t; ring
        rw [hsq_eq]
        convert hmul_d using 1
        rw [hval0]; ring
      have hcorr_d : HasDerivAt
          (fun t => rowPsi α (q t) * ∑ v ∈ S, (rowMean α D (q t) v - x v) ^ 2) 0 0 := by
        have hsum_d := HasDerivAt.fun_sum (u := S) fun v _ => hmean_diff_sq_d v
        have hmul_d := hsum_psi.mul hsum_d
        have hsum0 : ∑ v ∈ S, (rowMean α D (q 0) v - x v) ^ 2 = 0 :=
          Finset.sum_eq_zero fun v _ => by rw [hq0_eq]; dsimp only [x]; ring
        convert hmul_d using 1
        rw [hsum0]; simp
      have hE_eq_ev : (fun t => rowEnergy α D S (q t)) =ᶠ[nhds 0]
          fun t => (∑ k, (q t k) ^ α * rowOmega D S x k) -
            rowPsi α (q t) * ∑ v ∈ S, (rowMean α D (q t) v - x v) ^ 2 := by
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (lt_min (hpos i) (hpos j))) fun t ht => ?_
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        have hqt := hqt_prob_mem t ht
        have hpsi_pos : 0 < rowPsi α (q t) := lt_of_lt_of_le zero_lt_one (rowPsi_ge_one hα0 (le_of_lt hα1) hqt)
        have hrew : ∑ k, (q t k) ^ α * rowOmega D S x k =
            ∑ v ∈ S, ∑ k, (q t k) ^ α * ((if D.adj k v then (1 : ℝ) else 0) - x v) ^ 2 := by
          simp_rw [rowOmega, Finset.mul_sum]; exact Finset.sum_comm
        dsimp only
        rw [hrew, rowEnergy, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        set m := rowMean α D (q t) v
        set A := ∑ k, (q t k) ^ α * (if D.adj k v then (1 : ℝ) else 0)
        have hA : A = rowPsi α (q t) * m := by
          dsimp only [A, m, rowMean]; field_simp [ne_of_gt hpsi_pos]
        have hsum_sq : ∑ k, (q t k) ^ α * ((if D.adj k v then (1 : ℝ) else 0) - x v) ^ 2 =
            rowPsi α (q t) * m * (1 - m) + rowPsi α (q t) * (m - x v) ^ 2 := by
          have hexp : ∀ k, (q t k) ^ α * ((if D.adj k v then (1 : ℝ) else 0) - x v) ^ 2 =
              (q t k) ^ α * (if D.adj k v then (1 : ℝ) else 0) -
              2 * x v * ((q t k) ^ α * (if D.adj k v then (1 : ℝ) else 0)) +
              (x v) ^ 2 * (q t k) ^ α := fun k => by split_ifs <;> ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          change A - 2 * x v * A + (x v) ^ 2 * rowPsi α (q t) = _
          rw [hA]; ring
        rw [hsum_sq]; ring
      have hE_d : HasDerivAt (fun t => rowEnergy α D S (q t))
          (α * (π i) ^ (α - 1) * rowOmega D S x i - α * (π j) ^ (α - 1) * rowOmega D S x j) 0 := by
        have hdiff := hsum_E.sub hcorr_d
        rw [sub_zero] at hdiff
        exact hdiff.congr_of_eventuallyEq hE_eq_ev
      have hE0 : rowEnergy α D S (q 0) = E := by rw [hq0_eq]
      have hlog_d : HasDerivAt (fun t => Real.log (1 + rowEnergy α D S (q t) / T))
          ((α * (π i) ^ (α - 1) * rowOmega D S x i - α * (π j) ^ (α - 1) * rowOmega D S x j) / (T + E)) 0 := by
        have hinner : HasDerivAt (fun t => 1 + rowEnergy α D S (q t) / T)
            ((α * (π i) ^ (α - 1) * rowOmega D S x i - α * (π j) ^ (α - 1) * rowOmega D S x j) / T) 0 :=
          (hE_d.div_const T).const_add 1
        have hlog := hinner.log (by rw [hE0]; positivity)
        convert hlog using 1
        rw [hE0]; field_simp [ne_of_gt hT, show T + E ≠ 0 by positivity]
      have hφ_d : HasDerivAt φ (g i - g j) 0 := by
        have h := hsum1.sub ((hsum_psi.add hlog_d).const_mul τ)
        have hfun : φ = fun t => (∑ k, q t k * ((rowOf D S k).card : ℝ)) -
            τ * (rowPsi α (q t) + Real.log (1 + rowEnergy α D S (q t) / T)) := by
          ext t; dsimp only [φ, rowPotential]; rw [rowPrice_sum_eq]
        rw [hfun]
        convert h using 1
        dsimp only [g]; ring
      have hzero : g i - g j = 0 := hloc.hasDerivAt_eq_zero hφ_d
      linarith
  obtain ⟨i₀, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image fun i => (rowOf D S i).card)
    (Finset.univ_nonempty.image _))
  refine ⟨g i₀, ?_, fun i => hg_eq i i₀⟩
  have hcard : (rowOf D S i₀).card = minRowSize D S := hi₀.2
  dsimp only [g]
  rw [hcard]
  have hpos_term : 0 < τ * α * (π i₀) ^ (α - 1) * (1 + rowOmega D S x i₀ / (T + E)) := by
    have hω_nn : 0 ≤ rowOmega D S x i₀ := Finset.sum_nonneg fun v _ => sq_nonneg _
    have hpi_p := hpos i₀
    positivity
  linarith

/-- **Ai–Yi `arXiv:2612.36586v1`, Lemma 6.1(d):** `r(S) ≤ z(S) ≤ r(S) + τ * α * (Ψ(π) + E / (T + E))`. -/
theorem row_potential_price_sum_bounds [Nonempty V] {L τ T : ℝ}
    (hL : 3 ≤ L) (hτ : 0 < τ) (hT : 0 < T) (D : Digraph V) (S : Finset V)
    {π : V → ℝ} (hπ : IsProbVec π)
    (hmin : ∀ q : V → ℝ, IsProbVec q →
      rowPotential (1 - 1 / L) τ T D S π ≤ rowPotential (1 - 1 / L) τ T D S q) :
    let α := 1 - 1 / L
    let E := rowEnergy α D S π
    (minRowSize D S : ℝ) ≤ ∑ v ∈ S, rowPrice D π v ∧
    ∑ v ∈ S, rowPrice D π v ≤ (minRowSize D S : ℝ) + τ * α * (rowPsi α π + E / (T + E)) := by
  intro α E
  constructor
  · rw [rowPrice_sum_eq]
    calc (minRowSize D S : ℝ) = ∑ i, π i * (minRowSize D S : ℝ) := by rw [← Finset.sum_mul, hπ.2, one_mul]
      _ ≤ ∑ i, π i * ((rowOf D S i).card : ℝ) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by
            exact_mod_cast Finset.min'_le (Finset.univ.image fun j => (rowOf D S j).card)
              (rowOf D S i).card (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)) (hπ.1 i)
  · obtain ⟨γ, hγ_lt, hkkt⟩ := row_potential_kkt hL hτ hT D S hπ hmin
    have hpos : ∀ i, 0 < π i := (row_potential_exists_min_and_pos hL hτ hT D S).2 π hπ hmin
    have hα0 : 0 < α := by dsimp only [α]; rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hα1 : α ≤ 1 := by dsimp only [α]; linarith [show (0 : ℝ) < 1 / L by positivity]
    have hsum : ∑ i, π i * ((rowOf D S i).card : ℝ) =
        γ + τ * α * (rowPsi α π + E / (T + E)) := by
      have hpt : ∀ i, π i * ((rowOf D S i).card : ℝ) =
          π i * γ + τ * α * ((π i) ^ α + (π i) ^ α * rowOmega D S (rowMean α D π) i / (T + E)) := by
        intro i
        have hi := hkkt i
        have hpow : π i * (π i) ^ (α - 1) = (π i) ^ α := by
          rw [← Real.rpow_one_add' (le_of_lt (hpos i)) (by linarith)]; congr 1; ring
        have hlin : ((rowOf D S i).card : ℝ) =
            γ + τ * α * (π i) ^ (α - 1) * (1 + rowOmega D S (rowMean α D π) i / (T + E)) := by
          linarith
        rw [hlin]
        have : π i * (τ * α * (π i) ^ (α - 1) * (1 + rowOmega D S (rowMean α D π) i / (T + E))) =
            τ * α * (π i * (π i) ^ (α - 1)) * (1 + rowOmega D S (rowMean α D π) i / (T + E)) := by ring
        rw [mul_add, this, hpow]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hπ.2, one_mul, ← Finset.mul_sum,
        Finset.sum_add_distrib, ← Finset.sum_div, ← rowEnergy_eq_sum_omega_mean hα0 hα1 D S hπ]
      rfl
    rw [rowPrice_sum_eq, hsum]; linarith

omit [DecidableEq V] in
/-- **Ai–Yi `arXiv:2612.36586v1`, Lemma 6.1(e):** `E_S(π) ≤ 4 * Λ_z(S) + 2` when `|V| ≤ exp(0.3 L)`. -/
lemma rowEnergy_le_four_var_add_two {L : ℝ} (hL : 3 ≤ L)
    (hn : (Fintype.card V : ℝ) ≤ Real.exp (0.3 * L))
    (D : Digraph V) (S : Finset V) {π : V → ℝ} (hπ : IsProbVec π) :
    rowEnergy (1 - 1 / L) D S π ≤ 4 * priceVar S (rowPrice D π) + 2 := by
  set α := 1 - 1 / L
  have hα0 : 0 < α := by dsimp only [α]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hα1 : α < 1 := by dsimp only [α]; linarith [show (0 : ℝ) < 1 / L by positivity]
  let z := rowPrice D π
  let x0 : V → ℝ := fun v => if 1 / 2 < z v then 1 else 0
  let M : Finset (V × V) := (Finset.univ ×ˢ S).filter fun iv =>
    (if D.adj iv.1 iv.2 then (1 : ℝ) else 0) ≠ x0 iv.2
  have hE_le_M : rowEnergy α D S π ≤ ∑ iv ∈ M, (π iv.1) ^ α := by
    calc rowEnergy α D S π ≤ ∑ i, (π i) ^ α * rowOmega D S x0 i :=
          rowEnergy_le_sum_omega hα0 (le_of_lt hα1) D S hπ x0
      _ = ∑ iv ∈ Finset.univ ×ˢ S, (π iv.1) ^ α *
            ((if D.adj iv.1 iv.2 then (1 : ℝ) else 0) - x0 iv.2) ^ 2 := by
          rw [Finset.sum_product]; simp_rw [rowOmega, Finset.mul_sum]
      _ = ∑ iv ∈ M, (π iv.1) ^ α := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun iv _ => ?_
          dsimp only [x0]
          by_cases h1 : D.adj iv.1 iv.2 <;> by_cases h2 : (1 / 2 : ℝ) < z iv.2
          · have h2' : (2⁻¹ : ℝ) < z iv.2 := by simpa only [one_div] using h2
            have h2n : ¬ z iv.2 ≤ 2⁻¹ := not_le.mpr h2'
            simp [h1, h2']
          · have h2' : ¬ (2⁻¹ : ℝ) < z iv.2 := by simpa only [one_div] using h2
            simp [h1, h2']
          · have h2' : (2⁻¹ : ℝ) < z iv.2 := by simpa only [one_div] using h2
            simp [h1, h2']
          · have h2' : ¬ (2⁻¹ : ℝ) < z iv.2 := by simpa only [one_div] using h2
            simp [h1, h2']
  have hsum_M_le : ∑ iv ∈ M, π iv.1 ≤ 2 * priceVar S z := by
    rw [show ∑ iv ∈ M, π iv.1 = ∑ iv ∈ Finset.univ ×ˢ S,
        if (if D.adj iv.1 iv.2 then (1 : ℝ) else 0) ≠ x0 iv.2 then π iv.1 else 0 from Finset.sum_filter _ _]
    rw [Finset.sum_product, Finset.sum_comm, priceVar, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hz := rowPrice_mem_Icc D hπ v
    have heq_z : z v = ∑ x, if D.adj x v then π x else 0 :=
      Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    by_cases hv : (1 / 2 : ℝ) < z v
    · have hv' : ¬ (∑ x, if D.adj x v then π x else 0) ≤ 2⁻¹ := by linarith
      have heq : ∑ i, (if (if D.adj i v then (1 : ℝ) else 0) ≠ x0 v then π i else 0) = 1 - z v := by
        have : ∑ i, (if (if D.adj i v then (1 : ℝ) else 0) ≠ x0 v then π i else 0) + z v = ∑ i, π i := by
          dsimp only [z, rowPrice, x0]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by
            by_cases ha : D.adj i v <;> simp [ha, hv']
        linarith [hπ.2]
      rw [heq]; nlinarith
    · push Not at hv
      have hv' : ¬ (2⁻¹ : ℝ) < ∑ x, if D.adj x v then π x else 0 := by linarith
      have heq : ∑ i, (if (if D.adj i v then (1 : ℝ) else 0) ≠ x0 v then π i else 0) = z v := by
        dsimp only [z, rowPrice, x0]
        refine Finset.sum_congr rfl fun i _ => by
          by_cases ha : D.adj i v <;> simp [ha, hv']
      rw [heq]; nlinarith
  have hM_card : (M.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have : M.card ≤ Fintype.card V * Fintype.card V := by
      calc M.card ≤ (Finset.univ ×ˢ S).card := Finset.card_filter_le _ _
        _ = Fintype.card V * S.card := by simp
        _ ≤ Fintype.card V * Fintype.card V := Nat.mul_le_mul_left _ (Finset.card_le_univ S)
    calc (M.card : ℝ) ≤ ((Fintype.card V * Fintype.card V : ℕ) : ℝ) := by exact_mod_cast this
      _ = (Fintype.card V : ℝ) ^ 2 := by push_cast; ring
  have hcard_pow : (M.card : ℝ) ^ (1 - α) ≤ 2 := by
    rw [show 1 - α = 1 / L by dsimp only [α]; ring]
    calc (M.card : ℝ) ^ (1 / L) ≤ ((Fintype.card V : ℝ) ^ 2) ^ (1 / L) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hM_card (by positivity)
      _ ≤ (Real.exp (0.3 * L) ^ 2) ^ (1 / L) :=
          Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2) (by positivity)
      _ = Real.exp 0.6 := by
          rw [sq, ← Real.exp_add, ← Real.exp_mul]; congr 1; field_simp; ring
      _ ≤ 2 := le_of_lt exp_06_lt_two
  have hvar_nn : 0 ≤ priceVar S z := Finset.sum_nonneg fun v _ => by
    have hz := rowPrice_mem_Icc D hπ v; exact mul_nonneg hz.1 (by linarith [hz.2])
  have hconc := sum_rpow_le_card_rpow_mul M (fun iv => π iv.1) hα0 hα1 (fun iv _ => hπ.1 iv.1)
  have hrpow_le : (∑ iv ∈ M, π iv.1) ^ α ≤ 2 * priceVar S z + 1 := by
    have hS_nn : 0 ≤ ∑ iv ∈ M, π iv.1 := Finset.sum_nonneg fun iv _ => hπ.1 iv.1
    by_cases h1 : ∑ iv ∈ M, π iv.1 ≤ 1
    · calc (∑ iv ∈ M, π iv.1) ^ α ≤ 1 ^ α := Real.rpow_le_rpow hS_nn h1 (le_of_lt hα0)
        _ = 1 := Real.one_rpow α
        _ ≤ 2 * priceVar S z + 1 := by linarith
    · push Not at h1
      calc (∑ iv ∈ M, π iv.1) ^ α ≤ (∑ iv ∈ M, π iv.1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (le_of_lt h1) (le_of_lt hα1)
        _ = ∑ iv ∈ M, π iv.1 := Real.rpow_one _
        _ ≤ 2 * priceVar S z + 1 := by linarith
  calc rowEnergy α D S π ≤ ∑ iv ∈ M, (π iv.1) ^ α := hE_le_M
    _ ≤ (M.card : ℝ) ^ (1 - α) * (∑ iv ∈ M, π iv.1) ^ α := hconc
    _ ≤ 2 * (2 * priceVar S z + 1) := mul_le_mul hcard_pow hrpow_le
        (Real.rpow_nonneg (Finset.sum_nonneg fun iv _ => hπ.1 iv.1) α) (by norm_num)
    _ = 4 * priceVar S z + 2 := by ring

omit [DecidableEq V] in
/-- **Ai–Yi `arXiv:2612.36586v1`, Lemma 6.1(f):** `ωᵢ(x(π)) ≥ ℓᵢ / 4`. -/
lemma rowOmega_ge_lowCount_div_four {L : ℝ} (hL : 3 ≤ L)
    (hn : (Fintype.card V : ℝ) ≤ Real.exp (0.3 * L))
    (D : Digraph V) (S : Finset V) {π : V → ℝ} (hπ : IsProbVec π) (i : V) :
    (rowLowCount D S (rowPrice D π) i : ℝ) / 4 ≤
      rowOmega D S (rowMean (1 - 1 / L) D π) i := by
  set α := 1 - 1 / L
  have hα0 : 0 < α := by dsimp only [α]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith [show (0 : ℝ) < 1 / L by positivity]
  have hpsi_pos : 0 < rowPsi α π := lt_of_lt_of_le zero_lt_one (rowPsi_ge_one hα0 hα1 hπ)
  have hpsi_le : rowPsi α π ≤ 3 / 2 := le_trans (rowPsi_le_exp_bound hL hn hπ) (le_of_lt exp_03_lt_three_halves)
  let lowSet := (rowOf D S i).filter fun v => rowPrice D π v ≤ 1 / 4
  have hsub : lowSet ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  calc (rowLowCount D S (rowPrice D π) i : ℝ) / 4
      = ∑ _v ∈ lowSet, (1 / 4 : ℝ) := by simp [rowLowCount, lowSet]; ring
    _ ≤ ∑ v ∈ lowSet, ((if D.adj i v then (1 : ℝ) else 0) - rowMean α D π v) ^ 2 := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hadj : D.adj i v := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        have hzv : rowPrice D π v ≤ 1 / 4 := (Finset.mem_filter.mp hv).2
        have h1_sub_x : 1 / 2 ≤ 1 - rowMean α D π v := by
          have hnum : 1 - rowPrice D π v ≤ ∑ k, (π k) ^ α * if ¬ D.adj k v then 1 else 0 := by
            have heq : 1 - rowPrice D π v = ∑ k, π k * if ¬ D.adj k v then 1 else 0 := by
              conv_lhs => arg 1; rw [← hπ.2]
              rw [rowPrice, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
            rw [heq]
            refine Finset.sum_le_sum fun k _ => ?_
            have hk1 : π k ≤ 1 := hπ.2 ▸ Finset.single_le_sum (fun j _ => hπ.1 j) (Finset.mem_univ k)
            split_ifs
            · simp
            · rw [mul_one, mul_one]; exact self_le_rpow_of_unit (hπ.1 k) hk1 hα0 hα1
          have hcomp : 1 - rowMean α D π v =
              (∑ k, (π k) ^ α * if ¬ D.adj k v then 1 else 0) / rowPsi α π := by
            rw [rowMean, show (1 : ℝ) - _ = (rowPsi α π - _) / rowPsi α π by field_simp [ne_of_gt hpsi_pos]]
            congr 1; unfold rowPsi; rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
          rw [hcomp, le_div_iff₀ hpsi_pos]
          linarith
        simp only [hadj, ↓reduceIte]; nlinarith
    _ ≤ rowOmega D S (rowMean α D π) i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

/-- Elementary quadratic upper bound for `y ↦ y^(1 - 1/L)` (`L ≥ 3`, `0 < u ≤ 1`, `0 ≤ y ≤ 1`). -/
private lemma rpow_alpha_quadratic_upper {L u y : ℝ} (hL : 3 ≤ L)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let α := 1 - 1 / L
    y ^ α ≤ u ^ α + α * u ^ (α - 1) * (y - u) - (y - u) ^ 2 / (3 * L * max u y) := by
  intro α
  have hα0 : 0 < α := by dsimp only [α]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hpos_case : ∀ z : ℝ, 0 < z → z ≤ 1 →
      z ^ α ≤ u ^ α + α * u ^ (α - 1) * (z - u) - (z - u) ^ 2 / (3 * L * max u z) := by
    intro z hz0 hz1
    set M := max u z
    have hM0 : 0 < M := lt_of_lt_of_le hu0 (le_max_left _ _)
    have hM1 : M ≤ 1 := max_le hu1 hz1
    set c : ℝ := 2 / (3 * L * M)
    let h : ℝ → ℝ := fun t => t ^ α - u ^ α - α * u ^ (α - 1) * (t - u) + c * (t - u) ^ 2 / 2
    let h' : ℝ → ℝ := fun t => α * t ^ (α - 1) - α * u ^ (α - 1) + c * (t - u)
    have hh_d : ∀ t ∈ Set.Ioc 0 M, HasDerivAt h (h' t) t := fun t ht => by
      have h1 := Real.hasDerivAt_rpow_const (p := α) (Or.inl (ne_of_gt ht.1))
      have h2 := ((hasDerivAt_id t).sub_const u).const_mul (α * u ^ (α - 1))
      have h3 := ((((hasDerivAt_id t).sub_const u).pow 2).const_mul c).div_const 2
      have hfun : h = ((fun x => x ^ α - u ^ α) - fun y => α * u ^ (α - 1) * (id y - u)) +
          fun x => c * ((fun y => id y - u) ^ 2) x / 2 := by
        ext s; dsimp only [h, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
      rw [hfun]
      convert ((h1.sub_const (u ^ α)).sub h2).add h3 using 1
      dsimp only [h', id_eq]; norm_num; ring
    have hh'_d : ∀ t ∈ Set.Ioc 0 M,
        HasDerivAt h' (α * (α - 1) * t ^ (α - 2) + c) t := fun t ht => by
      have h1 := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl (ne_of_gt ht.1))).const_mul α
      have h2 := ((hasDerivAt_id t).sub_const u).const_mul c
      have hfun : h' = (fun x => α * x ^ (α - 1) - α * u ^ (α - 1)) + fun y => c * (id y - u) := by
        ext s; dsimp only [h', Pi.add_apply, id_eq]
      rw [hfun]
      convert (h1.sub_const (α * u ^ (α - 1))).add h2 using 1
      rw [show α - 1 - 1 = α - 2 by ring]; ring
    have hh'_anti : AntitoneOn h' (Set.Ioc 0 M) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 M)
        (fun t ht => (hh'_d t ht).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Ioc] at ht
          exact (hh'_d t ⟨ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      rw [interior_Ioc] at ht
      have ht' : t ∈ Set.Ioc 0 M := ⟨ht.1, le_of_lt ht.2⟩
      rw [(hh'_d t ht').deriv]
      have hpow : M⁻¹ ≤ t ^ (α - 2) := by
        calc M⁻¹ = M ^ (-1 : ℝ) := (Real.rpow_neg_one M).symm
          _ ≤ M ^ (α - 2) := Real.rpow_le_rpow_of_exponent_ge hM0 hM1 (by dsimp only [α]; linarith [show (0 : ℝ) < 1 / L by positivity])
          _ ≤ t ^ (α - 2) := Real.rpow_le_rpow_of_nonpos ht'.1 ht'.2 (by dsimp only [α]; linarith [show (0 : ℝ) < 1 / L by positivity])
      have hcoeff : 2 / (3 * L) ≤ α * (1 - α) := by
        dsimp only [α]
        have : (1 - 1 / L) * (1 - (1 - 1 / L)) = (L - 1) / L ^ 2 := by field_simp; ring
        rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hprod : c ≤ α * (1 - α) * t ^ (α - 2) := by
        calc c = (2 / (3 * L)) * M⁻¹ := by dsimp only [c]; ring
          _ ≤ (α * (1 - α)) * t ^ (α - 2) :=
            mul_le_mul hcoeff hpow (by positivity) (by linarith [show (0 : ℝ) < 2 / (3 * L) by positivity])
      linarith
    have hu_mem : u ∈ Set.Ioc 0 M := ⟨hu0, le_max_left _ _⟩
    have hz_mem : z ∈ Set.Ioc 0 M := ⟨hz0, le_max_right _ _⟩
    have hh'u : h' u = 0 := by simp [h']
    have hhu : h u = 0 := by simp [h]
    have hhz_le : h z ≤ 0 := by
      rcases le_total u z with huz | hzu
      · have hanti : AntitoneOn h (Set.Icc u M) :=
          antitoneOn_of_deriv_nonpos (convex_Icc u M)
            (fun t ht => (hh_d t ⟨lt_of_lt_of_le hu0 ht.1, ht.2⟩).continuousAt.continuousWithinAt)
            (fun t ht => by
              rw [interior_Icc] at ht
              exact (hh_d t ⟨lt_of_lt_of_le hu0 (le_of_lt ht.1), le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt)
            fun t ht => by
              rw [interior_Icc] at ht
              rw [(hh_d t ⟨lt_of_lt_of_le hu0 (le_of_lt ht.1), le_of_lt ht.2⟩).deriv]
              rw [← hh'u]; exact hh'_anti hu_mem ⟨lt_of_lt_of_le hu0 (le_of_lt ht.1), le_of_lt ht.2⟩ (le_of_lt ht.1)
        exact le_trans (hanti ⟨le_rfl, le_max_left _ _⟩ ⟨huz, le_max_right _ _⟩ huz) (by rw [hhu])
      · have hmono : MonotoneOn h (Set.Icc z u) :=
          monotoneOn_of_deriv_nonneg (convex_Icc z u)
            (fun t ht => (hh_d t ⟨lt_of_lt_of_le hz0 ht.1, le_trans ht.2 (le_max_left _ _)⟩).continuousAt.continuousWithinAt)
            (fun t ht => by
              rw [interior_Icc] at ht
              exact (hh_d t ⟨lt_of_lt_of_le hz0 (le_of_lt ht.1), le_trans (le_of_lt ht.2) (le_max_left _ _)⟩).differentiableAt.differentiableWithinAt)
            fun t ht => by
              rw [interior_Icc] at ht
              rw [(hh_d t ⟨lt_of_lt_of_le hz0 (le_of_lt ht.1), le_trans (le_of_lt ht.2) (le_max_left _ _)⟩).deriv]
              rw [← hh'u]; exact hh'_anti ⟨lt_of_lt_of_le hz0 (le_of_lt ht.1), le_trans (le_of_lt ht.2) (le_max_left _ _)⟩ hu_mem (le_of_lt ht.2)
        exact le_trans (hmono ⟨le_rfl, hzu⟩ ⟨hzu, le_rfl⟩ hzu) (by rw [hhu])
    have heq : c * (z - u) ^ 2 / 2 = (z - u) ^ 2 / (3 * L * M) := by dsimp only [c]; ring
    dsimp only [h] at hhz_le; rw [heq] at hhz_le; linarith
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · -- Limit as `z → 0⁺`: `max u z = u` for `z ≤ u`.
    have hRHS : ∀ ε > 0, ∃ z ∈ Set.Ioo 0 u,
        z ^ α - (u ^ α + α * u ^ (α - 1) * (z - u) - (z - u) ^ 2 / (3 * L * u)) >
        (0 : ℝ) ^ α - (u ^ α + α * u ^ (α - 1) * (0 - u) - (0 - u) ^ 2 / (3 * L * u)) - ε := by
      intro ε hε
      let φ : ℝ → ℝ := fun z =>
        z ^ α - (u ^ α + α * u ^ (α - 1) * (z - u) - (z - u) ^ 2 / (3 * L * u))
      have hcont : Continuous φ :=
        (continuous_id.rpow_const fun _ => Or.inr (le_of_lt hα0)).sub
          ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).sub
            (((continuous_id.sub continuous_const).pow 2).div_const _))
      have hmem := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) ε hε
      obtain ⟨δ, hδ, hball⟩ := hmem
      set z := min (u / 2) (δ / 2)
      refine ⟨z, ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩, ?_⟩
      have := hball (x := z) (by rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) (by linarith))]; linarith [min_le_right (u / 2) (δ / 2)])
      rw [Real.dist_eq] at this
      linarith [(abs_lt.mp this).1]
    by_contra hgt; push Not at hgt
    rw [max_eq_left (le_of_lt hu0)] at hgt
    obtain ⟨z, ⟨hz0, hzu⟩, hclose⟩ := hRHS
      (((0 : ℝ) ^ α - (u ^ α + α * u ^ (α - 1) * (0 - u) - (0 - u) ^ 2 / (3 * L * u))) / 2)
      (by linarith)
    have hp := hpos_case z hz0 (le_trans (le_of_lt hzu) hu1)
    rw [max_eq_left (le_of_lt hzu)] at hp
    linarith
  · exact hpos_case y hy_pos hy1

/-- **Ai–Yi `arXiv:2612.36586v1`, Lemma 6.2 (Strong Convexity of `rowPotential`):**
For `L ≥ 3`, `M > 0`, `T ≥ 1`, `τ = 64 * M * L`, and `|V| ≤ exp(0.3 * L)`, at any minimizer `π`
of `rowPotential` and any probability vector `q`:
`F_S(q) - F_S(π) ≥ ∑ᵢ M * (1 + ℓᵢ / (T + Λ)) * (qᵢ - πᵢ)² / max(qᵢ, πᵢ)`. -/
theorem row_potential_strong_convexity [Nonempty V] {L M T : ℝ}
    (hL : 3 ≤ L) (hM : 0 < M) (hT : 1 ≤ T)
    (hn : (Fintype.card V : ℝ) ≤ Real.exp (0.3 * L))
    (D : Digraph V) (S : Finset V) {π : V → ℝ} (hπ : IsProbVec π)
    (hmin : ∀ q : V → ℝ, IsProbVec q →
      rowPotential (1 - 1 / L) (64 * M * L) T D S π ≤
      rowPotential (1 - 1 / L) (64 * M * L) T D S q)
    {q : V → ℝ} (hq : IsProbVec q) :
    let α := 1 - 1 / L
    let τ := 64 * M * L
    let Λ := priceVar S (rowPrice D π)
    ∑ i, M * (1 + (rowLowCount D S (rowPrice D π) i : ℝ) / (T + Λ)) *
        (q i - π i) ^ 2 / max (q i) (π i) ≤
      rowPotential α τ T D S q - rowPotential α τ T D S π := by
  intro α τ Λ
  have hτ : 0 < τ := by positivity
  have hT0 : 0 < T := by linarith
  have hpos : ∀ i, 0 < π i := (row_potential_exists_min_and_pos hL hτ hT0 D S).2 π hπ hmin
  have hα0 : 0 < α := by dsimp only [α]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith [show (0 : ℝ) < 1 / L by positivity]
  obtain ⟨γ, _, hkkt⟩ := row_potential_kkt hL hτ hT0 D S hπ hmin
  let x := rowMean α D π
  let E := rowEnergy α D S π
  have hE_nn : 0 ≤ E := rowEnergy_nonneg hα0 hα1 D S hπ
  have hE_le : E ≤ 4 * Λ + 2 := rowEnergy_le_four_var_add_two hL hn D S hπ
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun v _ => by
    have hz := rowPrice_mem_Icc D hπ v; exact mul_nonneg hz.1 (by linarith [hz.2])
  have hlog_le : Real.log (1 + rowEnergy α D S q / T) - Real.log (1 + E / T) ≤
      (∑ i, ((q i) ^ α - (π i) ^ α) * rowOmega D S x i) / (T + E) := by
    have hEq_le : rowEnergy α D S q ≤ ∑ i, (q i) ^ α * rowOmega D S x i :=
      rowEnergy_le_sum_omega hα0 hα1 D S hq x
    have hEq_nn : 0 ≤ rowEnergy α D S q := rowEnergy_nonneg hα0 hα1 D S hq
    have h1 : Real.log (1 + rowEnergy α D S q / T) - Real.log (1 + E / T) ≤
        (rowEnergy α D S q - E) / (T + E) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have hst := Real.log_le_sub_one_of_pos
        (show 0 < (1 + rowEnergy α D S q / T) / (1 + E / T) by positivity)
      have heq : (1 + rowEnergy α D S q / T) / (1 + E / T) - 1 = (rowEnergy α D S q - E) / (T + E) := by
        field_simp; ring
      linarith
    have h2 : (rowEnergy α D S q - E) / (T + E) ≤
        (∑ i, ((q i) ^ α - (π i) ^ α) * rowOmega D S x i) / (T + E) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [← rowEnergy_eq_sum_omega_mean hα0 hα1 D S hπ]; linarith
    linarith
  have hF_step : ∑ i, (q i - π i) * ((rowOf D S i).card : ℝ) -
      τ * ∑ i, ((q i) ^ α - (π i) ^ α) * (1 + rowOmega D S x i / (T + E)) ≤
      rowPotential α τ T D S q - rowPotential α τ T D S π := by
    unfold rowPotential
    rw [rowPrice_sum_eq, rowPrice_sum_eq]
    have hlin_sub : (∑ i, q i * ((rowOf D S i).card : ℝ)) -
        (∑ i, π i * ((rowOf D S i).card : ℝ)) =
        ∑ i, (q i - π i) * ((rowOf D S i).card : ℝ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have hpsi_split : ∑ i, ((q i) ^ α - (π i) ^ α) * (1 + rowOmega D S x i / (T + E)) =
        (rowPsi α q - rowPsi α π) + (∑ i, ((q i) ^ α - (π i) ^ α) * rowOmega D S x i) / (T + E) := by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_one, mul_div_assoc', ← Finset.sum_div]
      unfold rowPsi; rw [Finset.sum_sub_distrib]
    rw [hpsi_split]; nlinarith
  have hpow_step : ∀ i : V, (q i) ^ α - (π i) ^ α ≤
      α * (π i) ^ (α - 1) * (q i - π i) - (q i - π i) ^ 2 / (3 * L * max (q i) (π i)) := by
    intro i
    have hpi1 : π i ≤ 1 := hπ.2 ▸ Finset.single_le_sum (fun j _ => hπ.1 j) (Finset.mem_univ i)
    have hqi1 : q i ≤ 1 := hq.2 ▸ Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)
    have h := rpow_alpha_quadratic_upper hL (hpos i) hpi1 (hq.1 i) hqi1
    rw [max_comm] at h; linarith
  have hkkt_step :
      ∑ i, (τ / (3 * L)) * (1 + rowOmega D S x i / (T + E)) * (q i - π i) ^ 2 / max (q i) (π i) ≤
      ∑ i, (q i - π i) * ((rowOf D S i).card : ℝ) -
      τ * ∑ i, ((q i) ^ α - (π i) ^ α) * (1 + rowOmega D S x i / (T + E)) := by
    have hlin0 : ∑ i, (q i - π i) * γ = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hq.2, hπ.2, sub_self, zero_mul]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsub0 : ∑ i, ((q i - π i) * ((rowOf D S i).card : ℝ) -
        τ * (((q i) ^ α - (π i) ^ α) * (1 + rowOmega D S x i / (T + E)))) =
        ∑ i, ((q i - π i) * (((rowOf D S i).card : ℝ) - γ) -
          τ * (((q i) ^ α - (π i) ^ α) * (1 + rowOmega D S x i / (T + E)))) := by
      have : ∀ i, (q i - π i) * (((rowOf D S i).card : ℝ) - γ) -
          τ * (((q i) ^ α - (π i) ^ α) * (1 + rowOmega D S x i / (T + E))) =
          ((q i - π i) * ((rowOf D S i).card : ℝ) -
          τ * (((q i) ^ α - (π i) ^ α) * (1 + rowOmega D S x i / (T + E)))) -
          (q i - π i) * γ := fun i => by ring
      simp_rw [this]
      conv_rhs => rw [Finset.sum_sub_distrib, hlin0, sub_zero]
    rw [hsub0]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : ((rowOf D S i).card : ℝ) - γ =
        τ * α * (π i) ^ (α - 1) * (1 + rowOmega D S x i / (T + E)) := by
      have h0 := hkkt i; change ((rowOf D S i).card : ℝ) - τ * α * (π i) ^ (α - 1) * (1 + rowOmega D S x i / (T + E)) = γ at h0; linarith
    have hcoeff_nn : 0 ≤ τ * (1 + rowOmega D S x i / (T + E)) := by
      have : 0 ≤ rowOmega D S x i := Finset.sum_nonneg fun v _ => sq_nonneg _; positivity
    have hp := mul_le_mul_of_nonneg_left (hpow_step i) hcoeff_nn
    have heq : (τ * (1 + rowOmega D S x i / (T + E))) *
        ((q i - π i) ^ 2 / (3 * L * max (q i) (π i))) =
        (τ / (3 * L)) * (1 + rowOmega D S x i / (T + E)) * (q i - π i) ^ 2 / max (q i) (π i) := by ring
    rw [hi]; nlinarith
  have hcoeff_step : ∀ i : V,
      M * (1 + (rowLowCount D S (rowPrice D π) i : ℝ) / (T + Λ)) ≤
      (τ / (3 * L)) * (1 + rowOmega D S x i / (T + E)) := by
    intro i
    have hω := rowOmega_ge_lowCount_div_four hL hn D S hπ i
    have hTE : T + E ≤ 4 * (T + Λ) := by linarith
    have hdiv : (rowLowCount D S (rowPrice D π) i : ℝ) / (16 * (T + Λ)) ≤ rowOmega D S x i / (T + E) := by
      calc (rowLowCount D S (rowPrice D π) i : ℝ) / (16 * (T + Λ))
          = ((rowLowCount D S (rowPrice D π) i : ℝ) / 4) / (4 * (T + Λ)) := by field_simp; ring
        _ ≤ rowOmega D S x i / (4 * (T + Λ)) := div_le_div_of_nonneg_right hω (by positivity)
        _ ≤ rowOmega D S x i / (T + E) :=
          div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity) hTE
    have hτL : τ / (3 * L) = 64 * M / 3 := by dsimp only [τ]; field_simp [show L ≠ 0 by linarith]
    rw [hτL]
    have hℓ_nn : (0 : ℝ) ≤ (rowLowCount D S (rowPrice D π) i : ℝ) := Nat.cast_nonneg _
    have h1 : (1 / 16 : ℝ) * (1 + (rowLowCount D S (rowPrice D π) i : ℝ) / (T + Λ)) ≤
        1 + rowOmega D S x i / (T + E) := by
      have : (1 / 16 : ℝ) * ((rowLowCount D S (rowPrice D π) i : ℝ) / (T + Λ)) =
          (rowLowCount D S (rowPrice D π) i : ℝ) / (16 * (T + Λ)) := by field_simp
      linarith
    have hmul : M * (1 + (rowLowCount D S (rowPrice D π) i : ℝ) / (T + Λ)) ≤
        (16 * M) * (1 + rowOmega D S x i / (T + E)) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hM)]
    have h16 : (16 * M) * (1 + rowOmega D S x i / (T + E)) ≤
        (64 * M / 3) * (1 + rowOmega D S x i / (T + E)) :=
      mul_le_mul_of_nonneg_right (by linarith)
        (by have : 0 ≤ rowOmega D S x i := Finset.sum_nonneg fun _ _ => sq_nonneg _; positivity)
    linarith
  calc ∑ i, M * (1 + (rowLowCount D S (rowPrice D π) i : ℝ) / (T + Λ)) *
          (q i - π i) ^ 2 / max (q i) (π i)
      ≤ ∑ i, (τ / (3 * L)) * (1 + rowOmega D S x i / (T + E)) *
          (q i - π i) ^ 2 / max (q i) (π i) :=
        Finset.sum_le_sum fun i _ =>
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hcoeff_step i) (sq_nonneg _))
            (le_trans (le_of_lt (hpos i)) (le_max_right _ _))
    _ ≤ _ := le_trans hkkt_step hF_step

/-- **Ai–Yi `arXiv:2612.36586v1`, Lemma 6.3 (Subset-Deletion Potential Drop Control):**
If `R ⊆ S` satisfies `z(R) ≤ 5` and `|Aᵢ(S) ∩ R| ≤ (ε * M / 10) * (1 + ℓᵢ / (T + Λ))` for every
row `i` (with `0 < ε ≤ 1`, `50 ≤ ε * M`), then deleting `R` drops the minimum row potential by at
most `z(R) + (ε / 2) * Λ_z(R)`. -/
theorem row_potential_subset_delete_bound [Nonempty V] {L M T ε : ℝ}
    (hL : 3 ≤ L) (hM : 0 < M) (hT : 1 ≤ T) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεM : 50 ≤ ε * M)
    (hn : (Fintype.card V : ℝ) ≤ Real.exp (0.3 * L))
    (D : Digraph V) (S R : Finset V) (hRS : R ⊆ S)
    {π q : V → ℝ} (hπ : IsProbVec π) (hq : IsProbVec q)
    (hmin : ∀ p : V → ℝ, IsProbVec p →
      rowPotential (1 - 1 / L) (64 * M * L) T D S π ≤
      rowPotential (1 - 1 / L) (64 * M * L) T D S p)
    (hzR : ∑ v ∈ R, rowPrice D π v ≤ 5)
    (hrow : ∀ i : V, ((rowOf D S i ∩ R).card : ℝ) ≤
      (ε * M / 10) * (1 + (rowLowCount D S (rowPrice D π) i : ℝ) / (T + priceVar S (rowPrice D π)))) :
    let α := 1 - 1 / L
    let τ := 64 * M * L
    rowPotential α τ T D S π - rowPotential α τ T D (S \ R) q ≤
      (∑ v ∈ R, rowPrice D π v) + (ε / 2) * priceVar R (rowPrice D π) := by
  intro α τ
  have hα0 : 0 < α := by dsimp only [α]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith [show (0 : ℝ) < 1 / L by positivity]
  have hτ : 0 < τ := by positivity
  have hT0 : 0 < T := by linarith
  have hpos : ∀ i, 0 < π i := (row_potential_exists_min_and_pos hL hτ hT0 D S).2 π hπ hmin
  let z := rowPrice D π
  let Λ := priceVar S z
  let μ := ∑ v ∈ R, z v
  let c : V → ℝ := fun i => ((rowOf D S i ∩ R).card : ℝ)
  let Mi : V → ℝ := fun i => M * (1 + (rowLowCount D S z i : ℝ) / (T + Λ))
  -- Deleting `R` decreases total price by `∑ qᵢ cᵢ` and cannot increase `rowEnergy`.
  have hF_mono : rowPotential α τ T D S q - ∑ i, q i * c i ≤ rowPotential α τ T D (S \ R) q := by
    have hE_mono : rowEnergy α D (S \ R) q ≤ rowEnergy α D S q :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ =>
          mul_nonneg (rowMean_mem_Icc hα0 hα1 D hq v).1 (by linarith [(rowMean_mem_Icc hα0 hα1 D hq v).2]))
        (le_trans zero_le_one (rowPsi_ge_one hα0 hα1 hq))
    have hlog_mono : Real.log (1 + rowEnergy α D (S \ R) q / T) ≤
        Real.log (1 + rowEnergy α D S q / T) :=
      Real.log_le_log (by have := rowEnergy_nonneg hα0 hα1 D (S \ R) hq; positivity)
        (by linarith [div_le_div_of_nonneg_right hE_mono (le_of_lt hT0)])
    have hp_split : ∑ v ∈ S, rowPrice D q v =
        (∑ v ∈ S \ R, rowPrice D q v) + ∑ v ∈ R, rowPrice D q v :=
      (Finset.sum_sdiff hRS).symm
    have hp_R : ∑ v ∈ R, rowPrice D q v = ∑ i, q i * c i := by
      rw [rowPrice_sum_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hset : rowOf D R i = rowOf D S i ∩ R := by
        ext v; simp only [rowOf, Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun ⟨hR, hadj⟩ => ⟨⟨hRS hR, hadj⟩, hR⟩, fun ⟨⟨_, hadj⟩, hR⟩ => ⟨hR, hadj⟩⟩
      dsimp only [c]; rw [hset]
    unfold rowPotential
    nlinarith
  have hsc := row_potential_strong_convexity hL hM hT hn D S hπ hmin hq
  have hμ_eq : ∑ i, π i * c i = μ := by
    dsimp only [μ, z, c]
    rw [rowPrice_sum_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hset : rowOf D S i ∩ R = rowOf D R i := by
      ext v; simp only [rowOf, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨⟨_, hadj⟩, hR⟩ => ⟨hR, hadj⟩, fun ⟨hR, hadj⟩ => ⟨⟨hRS hR, hadj⟩, hR⟩⟩
    rw [hset]
  have hdiff_eq : ∑ i, (q i - π i) * (c i - μ) = (∑ i, q i * c i) - μ := by
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hq.2, hπ.2, hμ_eq]; ring
  have hsum_step : rowPotential α τ T D S π - rowPotential α τ T D (S \ R) q - μ ≤
      ∑ i, ((q i - π i) * (c i - μ) - Mi i * (q i - π i) ^ 2 / max (q i) (π i)) := by
    rw [Finset.sum_sub_distrib, hdiff_eq]
    linarith
  have hpt_le : ∀ i : V,
      (q i - π i) * (c i - μ) - Mi i * (q i - π i) ^ 2 / max (q i) (π i) ≤
      (ε / 4) * π i * |c i - μ| := by
    intro i
    have hci_nn : 0 ≤ c i := Nat.cast_nonneg _
    have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun v _ => (rowPrice_mem_Icc D hπ v).1
    have hMi_ge : M ≤ Mi i := by
      dsimp only [Mi]
      have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun v _ =>
        mul_nonneg (rowPrice_mem_Icc D hπ v).1 (sub_nonneg.mpr (rowPrice_mem_Icc D hπ v).2)
      have hterm_nn : 0 ≤ (rowLowCount D S z i : ℝ) / (T + Λ) :=
        div_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith [mul_nonneg (le_of_lt hM) hterm_nn]
    have h5_le : (5 : ℝ) ≤ ε * Mi i / 10 := by nlinarith
    have hc_le : c i ≤ ε * Mi i / 10 := by
      have := hrow i; dsimp only [Mi, c, z, Λ]; linarith
    have habs_le : |c i - μ| ≤ ε * Mi i / 10 := by
      rw [abs_le]; constructor <;> linarith
    by_cases hbig : ε * π i / 4 ≤ |q i - π i|
    · have hmax_le : max (q i) (π i) ≤ (5 / ε) * |q i - π i| := by
        have h1 : max (q i) (π i) ≤ π i + |q i - π i| := by
          refine max_le ?_ (by linarith [abs_nonneg (q i - π i)])
          linarith [le_abs_self (q i - π i)]
        have h2 : π i ≤ (4 / ε) * |q i - π i| := by
          have := mul_le_mul_of_nonneg_left hbig (show 0 ≤ 4 / ε by positivity)
          have heq : (4 / ε) * (ε * π i / 4) = π i := by field_simp [ne_of_gt hε0]
          linarith
        have h3 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1
        have h4 : (4 / ε + 1) * |q i - π i| ≤ (5 / ε) * |q i - π i| :=
          mul_le_mul_of_nonneg_right (by rw [show (5 / ε : ℝ) = 4 / ε + 1 / ε by ring]; linarith) (abs_nonneg _)
        linarith
      have hratio : ε / 10 ≤ |q i - π i| / max (q i) (π i) := by
        have hmax_pos : 0 < max (q i) (π i) := lt_of_lt_of_le (hpos i) (le_max_right _ _)
        have habs_pos : 0 < |q i - π i| := lt_of_lt_of_le (by have := hpos i; positivity) hbig
        rw [div_le_div_iff₀ (by norm_num) hmax_pos]
        have : ε / 10 * ((5 / ε) * |q i - π i|) = |q i - π i| / 2 := by field_simp [ne_of_gt hε0]; ring
        nlinarith
      have hquad_ge : (q i - π i) * (c i - μ) ≤ Mi i * (q i - π i) ^ 2 / max (q i) (π i) := by
        have h1 : (q i - π i) * (c i - μ) ≤ |q i - π i| * |c i - μ| := by
          rw [← abs_mul]; exact le_abs_self _
        have h2 : |q i - π i| * |c i - μ| ≤ |q i - π i| * (ε * Mi i / 10) :=
          mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
        have h3 : Mi i * (ε / 10) * |q i - π i| ≤
            Mi i * (|q i - π i| / max (q i) (π i)) * |q i - π i| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by linarith)) (abs_nonneg _)
        have h4 : Mi i * (|q i - π i| / max (q i) (π i)) * |q i - π i| =
            Mi i * (q i - π i) ^ 2 / max (q i) (π i) := by
          rw [← sq_abs (q i - π i)]; ring
        linarith
      have hrhs_nn : 0 ≤ (ε / 4) * π i * |c i - μ| := by have := hpos i; positivity
      linarith
    · push Not at hbig
      have hneg_nn : 0 ≤ Mi i * (q i - π i) ^ 2 / max (q i) (π i) :=
        div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (le_trans (le_of_lt (hpos i)) (le_max_right _ _))
      have h1 : (q i - π i) * (c i - μ) ≤ |q i - π i| * |c i - μ| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : |q i - π i| * |c i - μ| ≤ (ε * π i / 4) * |c i - μ| :=
        mul_le_mul_of_nonneg_right (le_of_lt hbig) (abs_nonneg _)
      linarith
  have hvar_eq : ∑ i, π i * |c i - μ| ≤ 2 * priceVar R z := by
    have htri : ∀ i : V, |c i - μ| ≤ ∑ v ∈ R, |(if D.adj i v then (1 : ℝ) else 0) - z v| := by
      intro i
      have heq : c i - μ = ∑ v ∈ R, ((if D.adj i v then (1 : ℝ) else 0) - z v) := by
        rw [Finset.sum_sub_distrib]
        have hci : c i = ∑ v ∈ R, if D.adj i v then (1 : ℝ) else 0 := by
          have hset : rowOf D S i ∩ R = R.filter (D.adj i) := by
            ext v; simp only [rowOf, Finset.mem_inter, Finset.mem_filter]
            exact ⟨fun ⟨⟨_, h⟩, hR⟩ => ⟨hR, h⟩, fun ⟨hR, h⟩ => ⟨⟨hRS hR, h⟩, hR⟩⟩
          dsimp only [c]; rw [hset, Finset.card_filter]; push_cast; rfl
        rw [hci]
      rw [heq]; exact Finset.abs_sum_le_sum_abs _ _
    calc ∑ i, π i * |c i - μ|
        ≤ ∑ i, π i * ∑ v ∈ R, |(if D.adj i v then (1 : ℝ) else 0) - z v| :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htri i) (hπ.1 i)
      _ = ∑ v ∈ R, ∑ i, π i * |(if D.adj i v then (1 : ℝ) else 0) - z v| := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ v ∈ R, 2 * (z v * (1 - z v)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          have hz := rowPrice_mem_Icc D hπ v
          have hpt : ∀ i, π i * |(if D.adj i v then (1 : ℝ) else 0) - z v| =
              (if D.adj i v then π i * (1 - z v) else π i * z v) := fun i => by
            split_ifs
            · rw [abs_of_nonneg (by linarith [hz.2])]
            · rw [zero_sub, abs_neg, abs_of_nonneg hz.1]
          simp_rw [hpt]
          have hsplit : ∑ i, (if D.adj i v then π i * (1 - z v) else π i * z v) =
              (∑ i, π i * if D.adj i v then 1 else 0) * (1 - z v) +
              (∑ i, π i * if ¬ D.adj i v then 1 else 0) * z v := by
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          have hcomp : ∑ i, π i * (if ¬ D.adj i v then (1 : ℝ) else 0) = 1 - z v := by
            have : ∑ i, π i * (if ¬ D.adj i v then (1 : ℝ) else 0) + z v = ∑ i, π i := by
              dsimp only [z, rowPrice]; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
            linarith [hπ.2]
          rw [hsplit, hcomp]; change z v * (1 - z v) + (1 - z v) * z v = _; ring
      _ = 2 * priceVar R z := by rw [← Finset.mul_sum, priceVar]
  have hfinal_sum : ∑ i, (ε / 4) * π i * |c i - μ| = (ε / 4) * ∑ i, π i * |c i - μ| := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have hfinal : rowPotential α τ T D S π - rowPotential α τ T D (S \ R) q - μ ≤
      (ε / 2) * priceVar R z := by
    calc rowPotential α τ T D S π - rowPotential α τ T D (S \ R) q - μ
        ≤ ∑ i, ((q i - π i) * (c i - μ) - Mi i * (q i - π i) ^ 2 / max (q i) (π i)) := hsum_step
      _ ≤ ∑ i, (ε / 4) * π i * |c i - μ| := Finset.sum_le_sum fun i _ => hpt_le i
      _ = (ε / 4) * ∑ i, π i * |c i - μ| := hfinal_sum
      _ ≤ (ε / 4) * (2 * priceVar R z) := mul_le_mul_of_nonneg_left hvar_eq (by positivity)
      _ = (ε / 2) * priceVar R z := by ring
  linarith

/-- Cycle specialization of `row_potential_subset_delete_bound` (**Ai–Yi Lemma 6.3**). -/
theorem row_potential_cycle_delete_bound [Nonempty V] {L M T ε : ℝ}
    (hL : 3 ≤ L) (hM : 0 < M) (hT : 1 ≤ T) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεM : 50 ≤ ε * M)
    (hn : (Fintype.card V : ℝ) ≤ Real.exp (0.3 * L))
    (D : Digraph V) (S : Finset V) (C : List V)
    (_hC : IsDirCycle D C) (hCS : C.toFinset ⊆ S)
    {π q : V → ℝ} (hπ : IsProbVec π) (hq : IsProbVec q)
    (hmin : ∀ p : V → ℝ, IsProbVec p →
      rowPotential (1 - 1 / L) (64 * M * L) T D S π ≤
      rowPotential (1 - 1 / L) (64 * M * L) T D S p)
    (hzC : ∑ v ∈ C.toFinset, rowPrice D π v ≤ 5)
    (hrow : ∀ i : V, ((rowOf D S i ∩ C.toFinset).card : ℝ) ≤
      (ε * M / 10) * (1 + (rowLowCount D S (rowPrice D π) i : ℝ) / (T + priceVar S (rowPrice D π)))) :
    let α := 1 - 1 / L
    let τ := 64 * M * L
    rowPotential α τ T D S π - rowPotential α τ T D (S \ C.toFinset) q ≤
      (∑ v ∈ C.toFinset, rowPrice D π v) + (ε / 2) * priceVar C.toFinset (rowPrice D π) :=
  row_potential_subset_delete_bound hL hM hT hε0 hε1 hεM hn D S C.toFinset hCS hπ hq hmin hzC hrow

/-- Harmonic sum `H_j = ∑_{i=1}^j 1 / i`. -/
noncomputable def harmonicReal : ℕ → ℝ
  | 0 => 0
  | j + 1 => harmonicReal j + 1 / ((j + 1 : ℕ) : ℝ)

lemma harmonicReal_mono {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : harmonicReal j₁ ≤ harmonicReal j₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    dsimp only [harmonicReal]
    have hp : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- **Harmonic-Induction Skeleton of Ai–Yi Proposition 6.5:**
If a potential function `F : Finset V → ℝ` satisfies `F S ≤ r(S)` on nonempty subsets and every
nonempty `S` with `r(S) > 2 * ν(D[S]) + 2 * T` admits a directed cycle `C` in `D[S]` leaving
`S' = S \ V(C)` nonempty with `F S - F S' ≤ 2 + 4 * T / r(S)`, then every nonempty `S ⊆ V` satisfies
`F S ≤ 2 * ν(D[S]) + 2 * T * (1 + H_{ν(D[S])})`. -/
theorem row_potential_harmonic_induction [Nonempty V] (D : Digraph V) (F : Finset V → ℝ)
    {T : ℝ} (hT : 0 ≤ T)
    (hupper : ∀ S : Finset V, S.Nonempty → F S ≤ (minRowSize D S : ℝ))
    (hstep : ∀ S : Finset V, S.Nonempty →
      2 * (dirCyclePackNum (D.induce S) : ℝ) + 2 * T < (minRowSize D S : ℝ) →
      ∃ C : List V, IsDirCycle D C ∧ C.toFinset ⊆ S ∧ (S \ C.toFinset).Nonempty ∧
        F S - F (S \ C.toFinset) ≤ 2 + 4 * T / (minRowSize D S : ℝ)) :
    ∀ S : Finset V, S.Nonempty →
      F S ≤ 2 * (dirCyclePackNum (D.induce S) : ℝ) +
        2 * T * (1 + harmonicReal (dirCyclePackNum (D.induce S))) := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro hSne
    set j := dirCyclePackNum (D.induce S)
    by_cases hle : (minRowSize D S : ℝ) ≤ 2 * (j : ℝ) + 2 * T
    · have hH_nn : 0 ≤ harmonicReal j := harmonicReal_mono (Nat.zero_le j)
      have := hupper S hSne
      nlinarith
    · push Not at hle
      obtain ⟨C, hC, hCS, hS'ne, hdrop⟩ := hstep S hSne hle
      set S' := S \ C.toFinset
      have hCne : C.toFinset.Nonempty := by
        obtain ⟨hne, _⟩ := hC; exact ⟨C.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩
      have hcard_lt : S'.card < n := by
        rw [← hn]; exact Finset.card_lt_card (by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩
          obtain ⟨v, hv⟩ := hCne
          have := heq ▸ hCS hv
          exact (Finset.mem_sdiff.mp this).2 hv)
      have hj_pos : 1 ≤ j := by
        by_contra h0; push Not at h0
        have hj0 : j = 0 := by omega
        -- At least one cycle `C` lies in `D[S]`, so `dirCyclePackNum (D.induce S) ≥ 1`!
        have h1 : HasDisjointDirCycles (D.induce S) 1 := by
          obtain ⟨hne, hnd, hw, hcl⟩ := hC
          let Clift : List {x : V // x ∈ S} := C.pmap (fun v hv => ⟨v, hv⟩) (fun v hv => hCS (List.mem_toFinset.mpr hv))
          have hClne : Clift ≠ [] := by simp [Clift, hne]
          refine ⟨fun _ => Clift, fun _ => ⟨hClne, ?_, ?_, ?_⟩, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
          · exact hnd.pmap fun _ _ _ _ h => congrArg Subtype.val h
          · have hgo : ∀ (l : List V) (hl : ∀ v ∈ l, v ∈ S),
                IsDirWalk D l → IsDirWalk (D.induce S) (l.pmap (fun v hv => ⟨v, hv⟩) hl) := by
              intro l; induction l with
              | nil => intro _ _; trivial
              | cons a as ihl =>
                intro hl hwl; cases as with
                | nil => trivial
                | cons b bs => exact ⟨hwl.1, ihl (fun v hv => hl v (List.mem_cons_of_mem _ hv)) hwl.2⟩
            exact hgo C _ hw
          · have hgl : (Clift.getLast hClne).1 = C.getLast hne := by
              simp [Clift, List.getLast_pmap]
            have hhd : (Clift.head hClne).1 = C.head hne := by
              simp [Clift, List.head_pmap]
            change D.adj (Clift.getLast hClne).1 (Clift.head hClne).1
            rw [hgl, hhd]; exact hcl
        have := (hasDisjointDirCycles_iff_le_packNum (D.induce S) 1).mp h1
        omega
      -- `dirCyclePackNum (D.induce S') + 1 ≤ j` since `C` is disjoint from `S'`.
      set j' := dirCyclePackNum (D.induce S')
      have hj'_lt : j' + 1 ≤ j := by
        obtain ⟨Cs, hCs, hCsd⟩ := hasDisjointDirCycles_packNum (D.induce S')
        have hlift_C : IsDirCycle (D.induce S) (C.pmap (fun v hv => ⟨v, hv⟩)
            (fun v hv => hCS (List.mem_toFinset.mpr hv))) := by
          obtain ⟨hne, hnd, hw, hcl⟩ := hC
          have hClne : C.pmap (fun v hv => (⟨v, hv⟩ : {x : V // x ∈ S})) (fun v hv => hCS (List.mem_toFinset.mpr hv)) ≠ [] := by
            simp [hne]
          refine ⟨hClne, hnd.pmap fun _ _ _ _ h => congrArg Subtype.val h, ?_, ?_⟩
          · have hgo : ∀ (l : List V) (hl : ∀ v ∈ l, v ∈ S),
                IsDirWalk D l → IsDirWalk (D.induce S) (l.pmap (fun v hv => ⟨v, hv⟩) hl) := by
              intro l; induction l with
              | nil => intro _ _; trivial
              | cons a as ihl =>
                intro hl hwl; cases as with
                | nil => trivial
                | cons b bs => exact ⟨hwl.1, ihl (fun v hv => hl v (List.mem_cons_of_mem _ hv)) hwl.2⟩
            exact hgo C _ hw
          · change D.adj _ _; simpa [List.getLast_pmap, List.head_pmap] using hcl
        let Cs' : Fin (j' + 1) → List {x : V // x ∈ S} := Fin.snoc
          (fun i => (Cs i).map fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
          (C.pmap (fun v hv => ⟨v, hv⟩) (fun v hv => hCS (List.mem_toFinset.mpr hv)))
        have hpack : HasDisjointDirCycles (D.induce S) (j' + 1) := by
          refine ⟨Cs', ?_, ?_⟩
          · intro i
            refine Fin.lastCases ?_ ?_ i
            · simpa [Cs'] using hlift_C
            · intro r
              simp only [Cs', Fin.snoc_castSucc]
              rcases hCs r with ⟨hne, hnd, hw, hcl⟩
              refine ⟨by simp [hne], hnd.map fun _ _ h => Subtype.ext (Subtype.mk.inj h), ?_, ?_⟩
              · have hgo : ∀ (l : List {x : V // x ∈ S'}),
                    IsDirWalk (D.induce S') l →
                    IsDirWalk (D.induce S) (l.map fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩) := by
                  intro l; induction l with
                  | nil => intro _; trivial
                  | cons a as ihl =>
                    intro hwl; cases as with
                    | nil => trivial
                    | cons b bs => exact ⟨hwl.1, ihl hwl.2⟩
                exact hgo (Cs r) hw
              · change D.adj _ _
                rw [List.getLast_map, List.head_map]; exact hcl
          · intro a b hab x hxa hxb
            revert hab hxa hxb
            refine Fin.lastCases ?_ ?_ a
            · refine Fin.lastCases ?_ ?_ b
              · intro hab _ _; exact (hab rfl).elim
              · intro b' _ hxa hxb
                simp only [Cs', Fin.snoc_last, Fin.snoc_castSucc] at hxa hxb
                rcases List.mem_pmap.mp hxa with ⟨v, hvC, hvx⟩
                rcases List.mem_map.mp hxb with ⟨y, _, hyx⟩
                have hvy : v = y.1 := congrArg Subtype.val (hvx.trans hyx.symm)
                exact (Finset.mem_sdiff.mp y.2).2 (hvy ▸ List.mem_toFinset.mpr hvC)
            · intro a'
              refine Fin.lastCases ?_ ?_ b
              · intro _ hxa hxb
                simp only [Cs', Fin.snoc_last, Fin.snoc_castSucc] at hxa hxb
                rcases List.mem_map.mp hxa with ⟨y, _, hyx⟩
                rcases List.mem_pmap.mp hxb with ⟨v, hvC, hvx⟩
                have hvy : v = y.1 := congrArg Subtype.val (hvx.trans hyx.symm)
                exact (Finset.mem_sdiff.mp y.2).2 (hvy ▸ List.mem_toFinset.mpr hvC)
              · intro b' hab hxa hxb
                have hne' : a' ≠ b' := fun h => hab (congrArg Fin.castSucc h)
                simp only [Cs', Fin.snoc_castSucc] at hxa hxb
                rcases List.mem_map.mp hxa with ⟨ya, hya, hay⟩
                rcases List.mem_map.mp hxb with ⟨yb, hyb, hby⟩
                have hyab : ya = yb := Subtype.ext (Subtype.mk.inj (hay.trans hby.symm))
                exact hCsd a' b' hne' ya hya (hyab ▸ hyb)
        exact (hasDisjointDirCycles_iff_le_packNum (D.induce S) (j' + 1)).mp hpack
      have hih := ih S'.card hcard_lt S' rfl hS'ne
      have hj'_le_pred : j' ≤ j - 1 := by omega
      have hH_le : harmonicReal j' ≤ harmonicReal (j - 1) := harmonicReal_mono hj'_le_pred
      have hH_step : harmonicReal (j - 1) + 1 / (j : ℝ) = harmonicReal j := by
        cases hj : j with
        | zero => omega
        | succ m => simp [harmonicReal]
      have hfrac_le : 4 * T / (minRowSize D S : ℝ) ≤ 2 * T / (j : ℝ) := by
        have hjp : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_pos
        have hmrp : (0 : ℝ) < (minRowSize D S : ℝ) := by linarith
        rw [div_le_div_iff₀ hmrp hjp]
        nlinarith
      have hjm : (j' : ℝ) ≤ (j : ℝ) - 1 := by
        have : (j' : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj'_lt
        linarith
      calc F S ≤ F S' + (2 + 4 * T / (minRowSize D S : ℝ)) := by linarith
        _ ≤ (2 * (j' : ℝ) + 2 * T * (1 + harmonicReal j')) + (2 + 2 * T / (j : ℝ)) := by linarith
        _ ≤ (2 * ((j : ℝ) - 1) + 2 * T * (1 + harmonicReal (j - 1))) + (2 + 2 * T / (j : ℝ)) := by nlinarith
        _ = 2 * (j : ℝ) + 2 * T * (1 + (harmonicReal (j - 1) + 1 / (j : ℝ))) := by ring
        _ = 2 * (j : ℝ) + 2 * T * (1 + harmonicReal j) := by rw [hH_step]

end ConcaveRowPotential

end DATG.Core.DirectedOriginSeparation

