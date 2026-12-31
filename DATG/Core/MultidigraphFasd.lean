/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.BoundedDegreeFasd
import DATG.Core.CutFlow
import DATG.Core.HoleRotation
import DATG.Core.PlanarDuality

/-!
# DATG.Core.MultidigraphFasd — Exact 3-Order & Parallel-Arc Multiplicity Lift of Degree-4 FASD

Sovereign Core Engine lifting the degree-4 oriented feedback arc set decomposition theorem
(`DATG.Core.BoundedDegreeFasd`) from simple oriented graphs to arbitrary finite loopless
digon-free multidigraphs (`CutFlow.MultiDigraph` and `PlanarDuality.OrientedCombMap`) with
**arbitrary parallel-arc multiplicities**:

1. **Exact Good-Triple Extraction (`Section 1`):**
   - `exists_goodTriple_of_maxTotalDeg_le_four`: every finite oriented graph of underlying maximum
     total degree `≤ 4` admits three explicit vertex linear orderings `(σ₁, σ₂, σ₃)`
     (`IsGoodTripleOn D Finset.univ σ₁ σ₂ σ₃`) in which every arc is backward in **exactly one**
     ordering and forward in the other two.
   - `orderListToEquiv`: converts any `IsOrderOn Finset.univ σ` to `V ≃ Fin (Fintype.card V)`
     preserving strict order (`Before σ u v ↔ (e u).1 < (e v).1`).
2. **Parallel-Arc Multiplicity Lift for `CutFlow.MultiDigraph` (`Section 2`):**
   - `IsMultiDigonFree`, `underlyingSimpleDigraph`, `IsMultiDicycle`, `IsMultiFAS`,
     `IsMultiAcyclicAfter`, and `HasMultiFASDecomposition`.
   - `exists_exact_three_orders_of_simpleMaxDeg_le_four`: exact 3-ordering and 3-way arc partition
     `(col, ord)` on any finite loopless digon-free `MultiDigraph` of underlying simple max total
     degree `≤ 4` (with arbitrary parallel same-direction arcs).
   - `exists_three_disjoint_fas_of_simpleMaxDeg_le_four`: 3 pairwise arc-disjoint feedback arc
     sets partitioning the entire arc set `Finset.univ`, certifying both circulation hitting
     (`IsMultiFAS`) and full acyclicity after deletion (`IsMultiAcyclicAfter`).
   - `exists_multi_fas_weight_le_third_of_simpleMaxDeg_le_four`: weighted pigeonhole corollary
     (`3 * w(F) ≤ w(A)`).
3. **`PlanarDuality.OrientedCombMap` Specialization (`Section 3`):**
   - `orientedCombMap_exact_three_orders_of_simpleMaxDeg_le_four`: direct exact 3-order export
     for any finite loopless digon-free `OrientedCombMap` of underlying simple max total degree
     `≤ 4`.
-/

namespace DATG.Core.MultidigraphFasd

open scoped BigOperators Classical
open DATG.Core.CutFlow
open DATG.Core.HoleRotation
open DATG.Core.BoundedDegreeFasd
open DATG.Core.PlanarDuality

/-! ## Section 1: Exact Good-Triple Extraction for `Δ ≤ 4` Oriented Graphs -/

section GoodTripleExtraction

variable {V : Type*}

/-- Connected 2-regular transitive-triangle-free oriented graphs possess an exact good triple
(using public lemmas `gnyz_lemma1_unbalanced`, `gnyz_lemma3_antidir_path`, `gnyz_obs2` from
`DATG.Core.BoundedDegreeFasd`). -/
private lemma connected_2reg_tf_exists_goodTriple [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hO : D.IsOriented)
    (h2reg : ∀ v : V, outDegS D Finset.univ v = 2 ∧ inDegS D Finset.univ v = 2)
    (hconn : ∀ u v : V, Relation.ReflTransGen D.undirAdj u v)
    (hnotf : ∀ u v w : V, ¬ (D.adj u v ∧ D.adj u w ∧ D.adj v w)) :
    ∃ σ₁ σ₂ σ₃ : List V, IsGoodTripleOn D Finset.univ σ₁ σ₂ σ₃ := by
  obtain ⟨x⟩ := ‹Nonempty V›
  let inX : Finset V := Finset.univ.filter fun u => D.adj u x
  let outX : Finset V := Finset.univ.filter fun u => D.adj x u
  obtain ⟨a₁, a₂, ha12_ne, hinX_eq⟩ := Finset.card_eq_two.mp (h2reg x).2
  obtain ⟨b₁, b₂, hb12_ne, houtX_eq⟩ := Finset.card_eq_two.mp (h2reg x).1
  have ha1x : D.adj a₁ x :=
    (Finset.mem_filter.mp (show a₁ ∈ inX by
      change a₁ ∈ Finset.univ.filter (fun u => D.adj u x); rw [hinX_eq]; simp)).2
  have ha2x : D.adj a₂ x :=
    (Finset.mem_filter.mp (show a₂ ∈ inX by
      change a₂ ∈ Finset.univ.filter (fun u => D.adj u x); rw [hinX_eq]; simp)).2
  have hxb1 : D.adj x b₁ :=
    (Finset.mem_filter.mp (show b₁ ∈ outX by
      change b₁ ∈ Finset.univ.filter (fun u => D.adj x u); rw [houtX_eq]; simp)).2
  have hxb2 : D.adj x b₂ :=
    (Finset.mem_filter.mp (show b₂ ∈ outX by
      change b₂ ∈ Finset.univ.filter (fun u => D.adj x u); rw [houtX_eq]; simp)).2
  have ha1_ne_x : a₁ ≠ x := fun h => D.loopless x (h ▸ ha1x)
  have ha2_ne_x : a₂ ≠ x := fun h => D.loopless x (h ▸ ha2x)
  have hb1_ne_x : b₁ ≠ x := fun h => D.loopless x (h ▸ hxb1)
  have hb2_ne_x : b₂ ≠ x := fun h => D.loopless x (h ▸ hxb2)
  have ha1_ne_b1 : a₁ ≠ b₁ := fun h => hO x b₁ hxb1 (h ▸ ha1x)
  have ha1_ne_b2 : a₁ ≠ b₂ := fun h => hO x b₂ hxb2 (h ▸ ha1x)
  have ha2_ne_b1 : a₂ ≠ b₁ := fun h => hO x b₁ hxb1 (h ▸ ha2x)
  have ha2_ne_b2 : a₂ ≠ b₂ := fun h => hO x b₂ hxb2 (h ▸ ha2x)
  let SD : Finset V := Finset.univ.erase x
  have ha1_SD : a₁ ∈ SD := Finset.mem_erase.mpr ⟨ha1_ne_x, Finset.mem_univ _⟩
  have ha2_SD : a₂ ∈ SD := Finset.mem_erase.mpr ⟨ha2_ne_x, Finset.mem_univ _⟩
  have hb1_SD : b₁ ∈ SD := Finset.mem_erase.mpr ⟨hb1_ne_x, Finset.mem_univ _⟩
  have hb2_SD : b₂ ∈ SD := Finset.mem_erase.mpr ⟨hb2_ne_x, Finset.mem_univ _⟩
  have hno_SD : NoTwoRegComp D SD := noTwoRegComp_of_conn_twoReg_erase h2reg hconn x
  have hΔ_SD : ∀ u ∈ SD, totalDegS D SD u ≤ 4 := fun u _ => by
    have := h2reg u
    have h1 : outDegS D SD u ≤ outDegS D Finset.univ u :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    have h2 : inDegS D SD u ≤ inDegS D Finset.univ u :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    unfold totalDegS; omega
  have ha1_unb : ∀ T : Finset V, a₁ ∈ SD \ T →
      outDegS D (SD \ T) a₁ ≤ 1 ∨ inDegS D (SD \ T) a₁ ≤ 1 := by
    intro T _
    have hlt : outDegS D (SD \ T) a₁ < outDegS D Finset.univ a₁ :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset_filter _ (fun _ _ => Finset.mem_univ _), fun heq => by
          have hm : x ∈ Finset.univ.filter (D.adj a₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1x⟩
          rw [← heq] at hm
          exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).1).1 rfl⟩)
    left; have := (h2reg a₁).1; omega
  have hfinish : ∀ π₁ π₂ π₃ : List V, IsVTripleOn D SD a₂ π₁ π₂ π₃ →
      Before π₁ a₁ b₁ → Before π₁ a₁ b₂ →
      ∃ σ₁ σ₂ σ₃ : List V, IsGoodTripleOn D Finset.univ σ₁ σ₂ σ₃ := by
    intro π₁ π₂ π₃ hT h1b1 h1b2
    have ha1_in : a₁ ∈ π₁ := h1b1.1
    have hx_not_SD : x ∉ SD := Finset.notMem_erase x Finset.univ
    have hx_not_π1 : x ∉ π₁ := fun h => hx_not_SD ((hT.1.1.2 x).mp h)
    have hres := gnyz_obs2 hx_not_SD hT.1 (isOrderOn_insertAfter hT.1.1 ha1_SD hx_not_SD)
      (sublist_insertAfter π₁ a₁ x)
      (fun y hy => ⟨fun hxy => by
        have hy_eq : y = b₁ ∨ y = b₂ := by
          have hm : y ∈ Finset.univ.filter (fun u => D.adj x u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
          rw [houtX_eq] at hm
          simpa using hm
        have hbef_a1 : Before π₁ a₁ y := hy_eq.elim (fun h => h ▸ h1b1) (fun h => h ▸ h1b2)
        exact before_asymm ((before_insertAfter_iff hT.1.1.1 ha1_in hx_not_π1
          ((hT.1.1.2 y).mpr hy)).mpr hbef_a1),
        fun hyx => by
          have hy_eq : y = a₁ ∨ y = a₂ := by
            have hm : y ∈ Finset.univ.filter (fun u => D.adj u x) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩
            rw [hinX_eq] at hm
            simpa using hm
          rcases hy_eq with hy1 | hy2
          · rw [hy1]; exact before_asymm (before_insertAfter_self hT.1.1.1 ha1_in hx_not_π1)
          · rw [hy2]
            have h21 : Before π₁ a₂ a₁ := before_of_head? hT.1.1.1 hT.2.1 ha1_in ha12_ne
            have h21' := before_of_sublist (sublist_insertAfter π₁ a₁ x)
              (nodup_insertAfter hT.1.1.1 hx_not_π1) h21
            exact before_asymm (before_trans h21'
              (before_insertAfter_self hT.1.1.1 ha1_in hx_not_π1))⟩)
    rw [Finset.insert_erase (Finset.mem_univ x)] at hres
    exact ⟨_, _, _, hres.1⟩
  have hmax_path : ∀ (S stops : Finset V) (a b : V),
      a ∈ S → b ∈ S → a ∉ stops → D.adj a b →
      ∃ p : List V, ∃ h2 : 2 ≤ p.length,
        IsAntiDirPath D S p ∧
        p.head? = some a ∧
        p[1]'(by omega) = b ∧
        (∀ y ∈ p.dropLast, y ∉ stops) ∧
        (p[p.length - 1]'(by omega) ∈ stops ∨
          ((D.adj (p[p.length - 2]'(by omega)) (p[p.length - 1]'(by omega)) →
              ∀ u ∈ S, u ∉ p → ¬ D.adj u (p[p.length - 1]'(by omega))) ∧
           (D.adj (p[p.length - 1]'(by omega)) (p[p.length - 2]'(by omega)) →
              ∀ u ∈ S, u ∉ p → ¬ D.adj (p[p.length - 1]'(by omega)) u))) := by
    intro S stops a b haS hbS ha_ns hab
    let Valid : List V → Prop := fun p =>
      ∃ h2 : 2 ≤ p.length, IsAntiDirPath D S p ∧ p.head? = some a ∧
        p[1]'(by omega) = b ∧ (∀ y ∈ p.dropLast, y ∉ stops)
    have hbd : ∀ p : List V, Valid p → p.length ≤ S.card := fun p ⟨_, hanti, _, _, _⟩ => by
      have hsub : p.toFinset ⊆ S := fun y hy => hanti.2.1 y (List.mem_toFinset.mp hy)
      rw [← List.toFinset_card_of_nodup hanti.1]
      exact Finset.card_le_card hsub
    have hbase : Valid [a, b] := ⟨le_rfl,
      ⟨by simp [show a ≠ b from fun h => D.loopless b (h ▸ hab)],
       fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption,
       fun i hi => by
         have hi0 : i = 0 := by simp at hi; omega
         subst hi0; left; exact hab,
       fun i hi => by simp at hi⟩,
      rfl, rfl, fun y hy => by simp at hy; rwa [hy]⟩
    let Pnat : ℕ → Prop := fun k => ∃ p : List V, Valid p ∧ p.length = k
    obtain ⟨p, hpV, hplen⟩ := Nat.findGreatest_spec (P := Pnat) (m := [a, b].length)
      (hbd [a, b] hbase) ⟨[a, b], hbase, rfl⟩
    have hmax : ∀ q : List V, Valid q → q.length ≤ p.length := fun q hq => by
      rw [hplen]; exact Nat.le_findGreatest (hbd q hq) ⟨q, hq, rfl⟩
    rcases hpV with ⟨h2, hanti, hh, hp1, hdl⟩
    refine ⟨p, h2, hanti, hh, hp1, hdl, ?_⟩
    by_cases hstop : p[p.length - 1]'(by omega) ∈ stops
    · exact Or.inl hstop
    · right
      have hdl_all : ∀ y ∈ p, y ∉ stops := fun y hy => by
        rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
        by_cases hL : i = p.length - 1
        · simpa [hL] using hstop
        · exact hdl _ (by
            have hilen : i < p.dropLast.length := by rw [List.length_dropLast]; omega
            rw [← List.getElem_dropLast hilen]
            exact List.getElem_mem _)
      have hext : ∀ u ∈ S, u ∉ p →
          (D.adj (p[p.length - 2]'(by omega)) (p[p.length - 1]'(by omega)) →
            ¬ D.adj u (p[p.length - 1]'(by omega))) ∧
          (D.adj (p[p.length - 1]'(by omega)) (p[p.length - 2]'(by omega)) →
            ¬ D.adj (p[p.length - 1]'(by omega)) u) := by
        intro u huS hunp
        have hcons_valid : (D.adj (p[p.length - 2]'(by omega)) (p[p.length - 1]'(by omega)) ∧
              D.adj u (p[p.length - 1]'(by omega))) ∨
            (D.adj (p[p.length - 1]'(by omega)) (p[p.length - 2]'(by omega)) ∧
              D.adj (p[p.length - 1]'(by omega)) u) → Valid (p ++ [u]) := by
          intro hor
          refine ⟨by simp; omega, ⟨List.nodup_append.mpr ⟨hanti.1, List.nodup_singleton u,
              fun y hy z hz heq => by subst heq; exact hunp (List.mem_singleton.mp hz ▸ hy)⟩,
            fun y hy => by
              rcases List.mem_append.mp hy with hy | hy
              · exact hanti.2.1 y hy
              · rw [List.mem_singleton.mp hy]; exact huS,
            fun i hi => by
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hi1 : i + 1 < p.length
              · simp only [List.getElem_append_left (by omega : i < p.length),
                  List.getElem_append_left hi1]; exact hanti.2.2.1 i hi1
              · have heq : i = p.length - 1 := by omega
                have h1 : (p ++ [u])[i]'(by simp; omega) = p[p.length - 1]'(by omega) := by
                  rw [List.getElem_append_left (by omega)]; congr 1
                have h2' : (p ++ [u])[i + 1]'(by simp; omega) = u := by
                  rw [List.getElem_append_right (by omega)]
                  simp [show i + 1 - p.length = 0 by omega]
                rw [h1, h2']
                exact hor.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2),
            fun i hi => by
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hi2 : i + 2 < p.length
              · simp only [List.getElem_append_left (by omega : i < p.length),
                  List.getElem_append_left (by omega : i + 1 < p.length),
                  List.getElem_append_left hi2]; exact hanti.2.2.2 i hi2
              · have heq : i = p.length - 2 := by omega
                have h0 : (p ++ [u])[i]'(by simp; omega) = p[p.length - 2]'(by omega) := by
                  rw [List.getElem_append_left (by omega)]; congr 1
                have h1 : (p ++ [u])[i + 1]'(by simp; omega) = p[p.length - 1]'(by omega) := by
                  rw [List.getElem_append_left (by omega)]; congr 1; omega
                have h2' : (p ++ [u])[i + 2]'(by simp; omega) = u := by
                  rw [List.getElem_append_right (by omega)]
                  simp [show i + 2 - p.length = 0 by omega]
                rw [h0, h1, h2']
                rcases hor with ⟨hf, hu_in⟩ | ⟨hb, hu_out⟩
                · exact ⟨fun _ => hu_in, fun h => absurd h (hO _ _ hf)⟩
                · exact ⟨fun h => absurd h (hO _ _ hb), fun _ => hu_out⟩⟩,
            by rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by omega))]; exact hh,
            by rw [List.getElem_append_left (by omega)]; exact hp1,
            by intro y hy; rw [List.dropLast_concat] at hy; exact hdl_all y hy⟩
        refine ⟨fun hf hu_in => ?_, fun hb hu_out => ?_⟩
        · have hle := hmax (p ++ [u]) (hcons_valid (Or.inl ⟨hf, hu_in⟩))
          simp at hle
        · have hle := hmax (p ++ [u]) (hcons_valid (Or.inr ⟨hb, hu_out⟩))
          simp at hle
      exact ⟨fun hf u huS hunp => (hext u huS hunp).1 hf,
             fun hb u huS hunp => (hext u huS hunp).2 hb⟩
  have ha2_out_card : outDegS D SD a₂ = 1 := by
    have h1 : outDegS D SD a₂ + 1 = outDegS D Finset.univ a₂ := by
      have heq : (Finset.univ.filter (D.adj a₂)) = insert x (SD.filter (D.adj a₂)) := by
        ext y; simp only [SD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, and_true]
        constructor
        · intro hy; by_cases hx : y = x; · exact Or.inl hx
          exact Or.inr ⟨hx, hy⟩
        · rintro (rfl | ⟨_, hy⟩) <;> assumption
      unfold outDegS; rw [heq, Finset.card_insert_of_notMem (by simp [SD])]
    have := (h2reg a₂).1; omega
  obtain ⟨x1, hx1_eq⟩ := Finset.card_eq_one.mp ha2_out_card
  have ha2x1 : D.adj a₂ x1 := (Finset.mem_filter.mp (hx1_eq ▸ Finset.mem_singleton_self x1)).2
  have hx1_SD : x1 ∈ SD := (Finset.mem_filter.mp (hx1_eq ▸ Finset.mem_singleton_self x1)).1
  have ha2_out_eq : ∀ y ∈ SD, D.adj a₂ y → y = x1 := fun y hy hay =>
    Finset.mem_singleton.mp (hx1_eq ▸ Finset.mem_filter.mpr ⟨hy, hay⟩)
  have hx1_ne_a1 : x1 ≠ a₁ := fun h => hnotf a₂ a₁ x ⟨h ▸ ha2x1, ha2x, ha1x⟩
  have hx1_ne_b1 : x1 ≠ b₁ := fun h => hnotf a₂ x b₁ ⟨ha2x, h ▸ ha2x1, hxb1⟩
  have hx1_ne_b2 : x1 ≠ b₂ := fun h => hnotf a₂ x b₂ ⟨ha2x, h ▸ ha2x1, hxb2⟩
  have ha2_ns : a₂ ∉ ({a₁, b₁, b₂} : Finset V) := by simp [ha12_ne.symm, ha2_ne_b1, ha2_ne_b2]
  obtain ⟨P, hP2, hP_anti, hP_head, hP1, hP_dl, hP_end⟩ :=
    hmax_path SD {a₁, b₁, b₂} a₂ x1 ha2_SD hx1_SD ha2_ns ha2x1
  let xl : V := P[P.length - 1]'(by omega)
  have hP_last : P.getLast? = some xl := by
    rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega : 0 < P.length)),
        List.getLast_eq_getElem]
  have hP3 : 3 ≤ P.length := by
    by_contra hlt
    have hP_eq2 : P.length = 2 := by omega
    rcases hP_end with hstop | ⟨hf, _⟩
    · have hxl_x1 : xl = x1 := by simpa [xl, show P.length - 1 = 1 by omega] using hP1
      have hst : x1 ∈ ({a₁, b₁, b₂} : Finset V) := hxl_x1 ▸ hstop
      simp [hx1_ne_a1, hx1_ne_b1, hx1_ne_b2] at hst
    · have hcard_in : (Finset.univ.filter fun u => D.adj u x1).card = 2 := (h2reg x1).2
      have hsub : ∃ u : V, u ≠ a₂ ∧ D.adj u x1 := by
        by_contra hall; push Not at hall
        have : (Finset.univ.filter fun u => D.adj u x1) ⊆ {a₂} := fun u hu =>
          Finset.mem_singleton.mpr (by by_contra hne; exact hall u hne (Finset.mem_filter.mp hu).2)
        have hle := Finset.card_le_card this; simp at hle; omega
      obtain ⟨u, hu_ne_a2, hux1⟩ := hsub
      have hu_ne_x : u ≠ x := fun h => hnotf a₂ x x1 ⟨ha2x, ha2x1, h ▸ hux1⟩
      have hu_not_P : u ∉ P := fun hm => by
        rcases List.getElem_of_mem hm with ⟨i, hi, rfl⟩
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · have h0 : P[0]'(by omega) = a₂ := by
            have := List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega : 0 < P.length))
            rw [hP_head] at this; simpa [List.head_eq_getElem] using (Option.some.inj this).symm
          exact hu_ne_a2 h0
        · rw [hP1] at hux1; exact D.loopless x1 hux1
      have := hf (by simpa [xl, show P.length - 2 = 0 by omega, show P.length - 1 = 1 by omega] using
        (by
          have h0 : P[0]'(by omega) = a₂ := by
            have := List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega : 0 < P.length))
            rw [hP_head] at this; simpa [List.head_eq_getElem] using (Option.some.inj this).symm
          rw [h0, hP1]; exact ha2x1)) u (Finset.mem_erase.mpr ⟨hu_ne_x, Finset.mem_univ _⟩) hu_not_P
      exact this (by simpa [xl, show P.length - 1 = 1 by omega, hP1] using hux1)
  have hP_rem : ∀ y ∈ P, y ∈ ({a₁, b₁, b₂} : Finset V) → y = xl := fun y hy hys => by
    rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
    by_cases hL : i = P.length - 1
    · simp [xl, hL]
    · exfalso; exact hP_dl _ (by
        have hilen : i < P.dropLast.length := by rw [List.length_dropLast]; omega
        rw [← List.getElem_dropLast hilen]
        exact List.getElem_mem _) hys
  let S' : Finset V := (SD \ P.toFinset) ∪ {xl}
  let Sm : Finset V := SD \ P.toFinset
  have hxl_not_Sm : xl ∉ Sm := fun h =>
    (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr (List.getElem_mem (by omega)))
  have hS'_ins : insert xl Sm = S' := by ext y; simp [S', Sm, or_comm]
  have hS'_sub_SD : S' ⊆ SD := fun y hy => by
    rcases Finset.mem_union.mp hy with h | h
    · exact (Finset.mem_sdiff.mp h).1
    · rw [Finset.mem_singleton.mp h]; exact hP_anti.2.1 xl (List.getElem_mem (by omega))
  have hΔ_of_sub : ∀ T : Finset V, T ⊆ SD → ∀ u ∈ T, totalDegS D T u ≤ 4 := fun T hT u hu => by
    have hSD := hΔ_SD u (hT hu)
    have h1 : outDegS D T u ≤ outDegS D SD u :=
      Finset.card_le_card (Finset.filter_subset_filter (D.adj u) hT)
    have h2 : inDegS D T u ≤ inDegS D SD u :=
      Finset.card_le_card (Finset.filter_subset_filter (fun v => D.adj v u) hT)
    change outDegS D T u + inDegS D T u ≤ 4
    change outDegS D SD u + inDegS D SD u ≤ 4 at hSD
    omega
  have hno_S' : NoTwoRegComp D S' := by
    have heq : S' = SD \ (P.toFinset.erase xl) := by
      ext y; simp only [S', Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨h1, fun h => h2 h.2⟩
        · exact ⟨hP_anti.2.1 xl (List.getElem_mem (by omega)), fun h => h.1 rfl⟩
      · rintro ⟨h1, h2⟩
        by_cases hy : y = xl; · exact Or.inr hy
        exact Or.inl ⟨h1, fun hm => h2 ⟨hy, hm⟩⟩
    rw [heq]; exact noTwoRegComp_sdiff hΔ_SD hno_SD _
  have hno_Sm : NoTwoRegComp D Sm := noTwoRegComp_sdiff hΔ_SD hno_SD _
  have hxl_S' : xl ∈ S' := Finset.mem_union_right _ (Finset.mem_singleton_self xl)
  have hliftP : ∀ (π1 π2 π3 : List V), IsVTripleOn D S' xl π1 π2 π3 →
      ∀ πStar : List V, (πStar = π1 ∨ πStar = π2) →
      ∃ σ1 σ2 σ3 : List V, IsVTripleOn D SD a₂ σ1 σ2 σ3 ∧ List.Sublist πStar σ1 :=
    fun π1 π2 π3 hT πStar hS =>
      (gnyz_lemma3_antidir_path D hO h2reg P.length SD P rfl hP3 hP_anti a₂ xl hP_head hP_last
        (Or.inl ⟨hP1 ▸ ha2x1, fun y hy hay => hP1 ▸ ha2_out_eq y hy hay⟩)
        π1 π2 π3 hT πStar hS).1
  by_cases hstop : xl ∈ ({a₁, b₁, b₂} : Finset V)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hstop
    rcases hstop with hxl_a1 | hxl_b
    · have ha1_in_S' : a₁ ∈ S' := hxl_a1 ▸ hxl_S'
      have hb1_in_S' : b₁ ∈ S' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb1_SD, fun hm =>
        ha1_ne_b1 (hxl_a1 ▸ hP_rem b₁ (List.mem_toFinset.mp hm) (by simp)).symm⟩)
      have hb2_in_S' : b₂ ∈ S' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb2_SD, fun hm =>
        ha1_ne_b2 (hxl_a1 ▸ hP_rem b₂ (List.mem_toFinset.mp hm) (by simp)).symm⟩)
      have ha1_unb' : outDegS D S' a₁ ≤ 1 ∨ inDegS D S' a₁ ≤ 1 := by
        have hlt : outDegS D S' a₁ < outDegS D Finset.univ a₁ :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset_filter _ (fun _ _ => Finset.mem_univ _), fun heq => by
              have hm : x ∈ Finset.univ.filter (D.adj a₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1x⟩
              rw [← heq] at hm; exact (Finset.mem_erase.mp (hS'_sub_SD (Finset.mem_filter.mp hm).1)).1 rfl⟩)
        left; have := (h2reg a₁).1; omega
      obtain ⟨π1, π2, π3, hT⟩ :=
        gnyz_lemma1_unbalanced D hO S'.card S' rfl (hΔ_of_sub S' hS'_sub_SD) hno_S' a₁ ha1_in_S' ha1_unb'
      obtain ⟨σ1, σ2, σ3, hσT, hsub⟩ := hliftP π1 π2 π3 (hxl_a1.symm ▸ hT) π1 (Or.inl rfl)
      exact hfinish σ1 σ2 σ3 hσT
        (before_of_sublist hsub hσT.1.1.1
          (before_of_head? hT.1.1.1 hT.2.1 ((hT.1.1.2 b₁).mpr hb1_in_S') ha1_ne_b1.symm))
        (before_of_sublist hsub hσT.1.1.1
          (before_of_head? hT.1.1.1 hT.2.1 ((hT.1.1.2 b₂).mpr hb2_in_S') ha1_ne_b2.symm))
    · have hcase3 : ∀ (bv bo : V), bv ∈ ({b₁, b₂} : Finset V) → bo ∈ ({b₁, b₂} : Finset V) →
          bv ≠ bo → xl = bv →
          ∃ σ₁ σ₂ σ₃ : List V, IsGoodTripleOn D Finset.univ σ₁ σ₂ σ₃ := by
        intro bv bo hbt_m hbo_m hbt_ne hxl_eq
        have hxbt : D.adj x bv := by
          simp at hbt_m; rcases hbt_m with rfl | rfl <;> assumption
        have hxbo : D.adj x bo := by
          simp at hbo_m; rcases hbo_m with rfl | rfl <;> assumption
        have hbo_SD : bo ∈ SD := Finset.mem_erase.mpr ⟨fun h => D.loopless x (h ▸ hxbo), Finset.mem_univ _⟩
        have ha1_ne_bt : a₁ ≠ bv := fun h => hO x bv hxbt (h ▸ ha1x)
        have ha1_ne_bo : a₁ ≠ bo := fun h => hO x bo hxbo (h ▸ ha1x)
        have ha1_Sm : a₁ ∈ Sm := Finset.mem_sdiff.mpr ⟨ha1_SD, fun hm =>
          ha1_ne_bt (hxl_eq ▸ hP_rem a₁ (List.mem_toFinset.mp hm) (by simp))⟩
        have hbo_Sm : bo ∈ Sm := Finset.mem_sdiff.mpr ⟨hbo_SD, fun hm =>
          hbt_ne.symm (hxl_eq ▸ hP_rem bo (List.mem_toFinset.mp hm) (by
            simp at hbo_m; rcases hbo_m with rfl | rfl <;> simp))⟩
        have hfinish_bt : ∀ (π1 π2 π3 : List V), IsVTripleOn D S' bv π1 π2 π3 →
            Before π2 a₁ bo →
            ∃ σ₁ σ₂ σ₃ : List V, IsGoodTripleOn D Finset.univ σ₁ σ₂ σ₃ := by
          intro π1 π2 π3 hT h1bo
          have hT' : IsVTripleOn D S' xl π1 π2 π3 := hxl_eq ▸ hT
          obtain ⟨σ1, σ2, σ3, hσT, hsub⟩ := hliftP π1 π2 π3 hT' π2 (Or.inr rfl)
          have h1bt : Before π2 a₁ bv := before_of_getLast? hT.1.2.1.1 hT.2.2
            ((hT.1.2.1.2 a₁).mpr (Finset.mem_union_left _ ha1_Sm)) ha1_ne_bt
          have h1bt' := before_of_sublist hsub hσT.1.1.1 h1bt
          have h1bo' := before_of_sublist hsub hσT.1.1.1 h1bo
          simp at hbt_m hbo_m
          rcases hbt_m with rfl | rfl <;> rcases hbo_m with rfl | rfl
          · exact absurd rfl hbt_ne
          · exact hfinish σ1 σ2 σ3 hσT h1bt' h1bo'
          · exact hfinish σ1 σ2 σ3 hσT h1bo' h1bt'
          · exact absurd rfl hbt_ne
        let prev := P[P.length - 2]'(by omega)
        have hprev_ne_x : prev ≠ x :=
          (Finset.mem_erase.mp (hP_anti.2.1 prev (List.getElem_mem (by omega)))).1
        have hprev_not_S' : prev ∉ S' := fun hm => by
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact (Finset.mem_sdiff.mp h1).2 (List.mem_toFinset.mpr (List.getElem_mem (by omega)))
          · have heq := Finset.mem_singleton.mp h2
            have hfv := congrArg Fin.val ((List.nodup_iff_injective_get.mp hP_anti.1)
              (a₁ := ⟨P.length - 2, by omega⟩) (a₂ := ⟨P.length - 1, by omega⟩)
              (by simpa [prev, xl, List.get_eq_getElem] using heq))
            dsimp at hfv; omega
        rcases hP_anti.2.2.1 (P.length - 2) (by omega) with hprev_in | hprev_out
        · have hbt_in0 : ∀ y ∈ Sm, ¬ D.adj y bv := fun y hy hybt => by
            have hsub : ({x, prev, y} : Finset V) ⊆ Finset.univ.filter (fun u => D.adj u bv) :=
              fun z hz => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxbt⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simpa [prev, xl, hxl_eq, show P.length - 2 + 1 = P.length - 1 by omega] using hprev_in⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hybt⟩
            have hyx : y ≠ x := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1
            have hyp : y ≠ prev := fun h => hprev_not_S' (h ▸ Finset.mem_union_left _ hy)
            have hcard : ({x, prev, y} : Finset V).card = 3 := by simp [hprev_ne_x.symm, hyx.symm, hyp.symm]
            have hle := Finset.card_le_card hsub
            have := (h2reg bv).2; unfold inDegS at this; omega
          obtain ⟨π1, π2, π3, hTm⟩ := gnyz_lemma1_unbalanced D hO Sm.card Sm rfl
            (hΔ_of_sub Sm (fun y hy => (Finset.mem_sdiff.mp hy).1)) hno_Sm a₁ ha1_Sm (ha1_unb P.toFinset ha1_Sm)
          have hbt_not_Sm : bv ∉ Sm := hxl_eq ▸ hxl_not_Sm
          have hT : IsVTripleOn D S' bv (bv :: π2) (π1 ++ [bv]) (bv :: π3) := by
            rw [← hxl_eq, ← hS'_ins, hxl_eq]
            exact gnyz_obs2 hbt_not_Sm (isGoodTripleOn_rot hTm.1 |> isGoodTripleOn_swap12)
              (isOrderOn_cons hTm.1.2.2.1 hbt_not_Sm) (List.sublist_cons_self _ _)
              (fun y hy => ⟨fun _ => before_asymm (before_cons_left
                (fun h => hbt_not_Sm ((hTm.1.2.2.1.2 _).mp h)) ((hTm.1.2.2.1.2 y).mpr hy)),
                fun h => absurd h (hbt_in0 y hy)⟩)
          have h1bo : Before (π1 ++ [bv]) a₁ bo :=
            before_of_sublist (List.sublist_append_left _ _) hT.1.2.1.1
              (before_of_head? hTm.1.1.1 hTm.2.1 ((hTm.1.1.2 bo).mpr hbo_Sm) ha1_ne_bo.symm)
          exact hfinish_bt _ _ _ hT h1bo
        · have hbt_out_uniq : ∀ y ∈ Sm, ∀ z ∈ Sm, D.adj bv y → D.adj bv z → y = z := by
            intro y hy z hz hby hbz; by_contra hne
            have hsub : ({prev, y, z} : Finset V) ⊆ Finset.univ.filter (D.adj bv) :=
              fun w hw => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simpa [prev, xl, hxl_eq, show P.length - 2 + 1 = P.length - 1 by omega] using hprev_out⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hby⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbz⟩
            have hyp : y ≠ prev := fun h => hprev_not_S' (h ▸ Finset.mem_union_left _ hy)
            have hzp : z ≠ prev := fun h => hprev_not_S' (h ▸ Finset.mem_union_left _ hz)
            have hcard : ({prev, y, z} : Finset V).card = 3 := by simp [hyp.symm, hzp.symm, hne]
            have hle := Finset.card_le_card hsub
            have hdeg := (h2reg bv).1
            change ({prev, y, z} : Finset V).card ≤ outDegS D Finset.univ bv at hle; omega
          by_cases hsub3b : ∀ y ∈ Sm, D.adj bv y → y = a₁
          · obtain ⟨π1, π2, π3, hTm⟩ := gnyz_lemma1_unbalanced D hO Sm.card Sm rfl
              (hΔ_of_sub Sm (fun y hy => (Finset.mem_sdiff.mp hy).1)) hno_Sm a₁ ha1_Sm (ha1_unb P.toFinset ha1_Sm)
            have hbt_not_Sm : bv ∉ Sm := hxl_eq ▸ hxl_not_Sm
            have ha1_in_π2 : a₁ ∈ π2 := (hTm.1.2.1.2 a₁).mpr ha1_Sm
            have hbt_not_π2 : bv ∉ π2 := fun h => hbt_not_Sm ((hTm.1.2.1.2 bv).mp h)
            have hT : IsVTripleOn D S' bv (bv :: π3) (π1 ++ [bv]) (insertBefore π2 a₁ bv) := by
              rw [← hxl_eq, ← hS'_ins, hxl_eq]
              exact gnyz_obs2 hbt_not_Sm (isGoodTripleOn_rot hTm.1)
                (isOrderOn_insertBefore hTm.1.2.1 ha1_Sm hbt_not_Sm) (sublist_insertBefore π2 a₁ bv)
                (fun y hy => ⟨fun hby => by
                  rw [hsub3b y hy hby]
                  exact before_asymm (before_insertBefore_self hTm.1.2.1.1 ha1_in_π2 hbt_not_π2),
                  fun hyb => by
                    have hya1 : y ≠ a₁ := fun h => hnotf a₁ x bv ⟨ha1x, h ▸ hyb, hxbt⟩
                    exact before_asymm ((before_insertBefore_iff hTm.1.2.1.1 ha1_in_π2 hbt_not_π2
                      ((hTm.1.2.1.2 y).mpr hy)).mpr
                      (before_of_getLast? hTm.1.2.1.1 hTm.2.2 ((hTm.1.2.1.2 y).mpr hy) hya1))⟩)
            have h1bo : Before (π1 ++ [bv]) a₁ bo :=
              before_of_sublist (List.sublist_append_left _ _) hT.1.2.1.1
                (before_of_head? hTm.1.1.1 hTm.2.1 ((hTm.1.1.2 bo).mpr hbo_Sm) ha1_ne_bo.symm)
            exact hfinish_bt _ _ _ hT h1bo
          · push Not at hsub3b
            obtain ⟨s1, hs1_Sm, hbt_s1, hs1_ne_a1⟩ := hsub3b
            have hs1_ne_bo : s1 ≠ bo := fun h => hnotf x bv bo ⟨hxbt, hxbo, h ▸ hbt_s1⟩
            have hbt_S' : bv ∈ S' := hxl_eq ▸ hxl_S'
            have hs1_S' : s1 ∈ S' := Finset.mem_union_left _ hs1_Sm
            have hbt_ns : bv ∉ ({a₁, bo} : Finset V) := by simp [ha1_ne_bt.symm, hbt_ne]
            obtain ⟨Q, hQ2, hQ_anti, hQ_head, hQ1, hQ_dl, hQ_end⟩ :=
              hmax_path S' {a₁, bo} bv s1 hbt_S' hs1_S' hbt_ns hbt_s1
            let sk : V := Q[Q.length - 1]'(by omega)
            have hQ_last : Q.getLast? = some sk := by
              rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega : 0 < Q.length)),
                  List.getLast_eq_getElem]
            let S'' : Finset V := (S' \ Q.toFinset) ∪ {sk}
            let SQm : Finset V := S' \ Q.toFinset
            have hS''_sub_SD : S'' ⊆ SD := fun y hy => by
              rcases Finset.mem_union.mp hy with h | h
              · exact hS'_sub_SD (Finset.mem_sdiff.mp h).1
              · rw [Finset.mem_singleton.mp h]; exact hS'_sub_SD (hQ_anti.2.1 sk (List.getElem_mem (by omega)))
            have hno_S'' : NoTwoRegComp D S'' := by
              have heq : S'' = S' \ (Q.toFinset.erase sk) := by
                ext y; simp only [S'', Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
                constructor
                · rintro (⟨h1, h2⟩ | rfl)
                  · exact ⟨h1, fun h => h2 h.2⟩
                  · exact ⟨hQ_anti.2.1 sk (List.getElem_mem (by omega)), fun h => h.1 rfl⟩
                · rintro ⟨h1, h2⟩
                  by_cases hy : y = sk; · exact Or.inr hy
                  exact Or.inl ⟨h1, fun hm => h2 ⟨hy, hm⟩⟩
              rw [heq]; exact noTwoRegComp_sdiff (hΔ_of_sub S' hS'_sub_SD) hno_S' _
            have hno_SQm : NoTwoRegComp D SQm := noTwoRegComp_sdiff (hΔ_of_sub S' hS'_sub_SD) hno_S' _
            have hQ_rem : ∀ y ∈ Q, y ∈ ({a₁, bo} : Finset V) → y = sk := fun y hy hys => by
              rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
              by_cases hL : i = Q.length - 1
              · simp [sk, hL]
              · exfalso; exact hQ_dl _ (by
                  have hilen : i < Q.dropLast.length := by rw [List.length_dropLast]; omega
                  rw [← List.getElem_dropLast hilen]
                  exact List.getElem_mem _) hys
            have hbt_out_S' : ∀ y ∈ S', D.adj bv y → y = s1 := fun y hy hby => by
              by_cases hyeq : y = bv
              · exact absurd (hyeq ▸ hby) (D.loopless bv)
              · have hySm : y ∈ Sm := by
                  rcases Finset.mem_union.mp hy with h | h
                  · exact h
                  · exact absurd (hxl_eq ▸ Finset.mem_singleton.mp h) hyeq
                exact hbt_out_uniq y hySm s1 hs1_Sm hby hbt_s1
            by_cases hQ_stop : sk ∈ ({a₁, bo} : Finset V)
            · have hQ3 : 3 ≤ Q.length := by
                by_contra hlt
                have hsk_s1 : sk = s1 := by simpa [sk, show Q.length - 1 = 1 by omega] using hQ1
                rw [hsk_s1] at hQ_stop; simp [hs1_ne_a1, hs1_ne_bo] at hQ_stop
              have hsk_S'' : sk ∈ S'' := Finset.mem_union_right _ (Finset.mem_singleton_self sk)
              have ha1_S'' : a₁ ∈ S'' := by
                by_cases h : sk = a₁
                · exact h ▸ hsk_S''
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha1_Sm,
                    fun hm => h (hQ_rem a₁ (List.mem_toFinset.mp hm) (by simp)).symm⟩)
              have hbo_S'' : bo ∈ S'' := by
                by_cases h : sk = bo
                · exact h ▸ hsk_S''
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hbo_Sm,
                    fun hm => h (hQ_rem bo (List.mem_toFinset.mp hm) (by simp)).symm⟩)
              have hsk_unb : outDegS D S'' sk ≤ 1 ∨ inDegS D S'' sk ≤ 1 := by
                simp at hQ_stop; rcases hQ_stop with hska | hskb
                · rw [hska]
                  have hlt : outDegS D S'' a₁ < outDegS D Finset.univ a₁ :=
                    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                      ⟨Finset.filter_subset_filter _ (fun _ _ => Finset.mem_univ _), fun heq => by
                        have hm : x ∈ Finset.univ.filter (D.adj a₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1x⟩
                        rw [← heq] at hm; exact (Finset.mem_erase.mp (hS''_sub_SD (Finset.mem_filter.mp hm).1)).1 rfl⟩)
                  left; have := (h2reg a₁).1; omega
                · rw [hskb]
                  have hlt : inDegS D S'' bo < inDegS D Finset.univ bo :=
                    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                      ⟨Finset.filter_subset_filter _ (fun _ _ => Finset.mem_univ _), fun heq => by
                        have hm : x ∈ Finset.univ.filter (fun u => D.adj u bo) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxbo⟩
                        rw [← heq] at hm; exact (Finset.mem_erase.mp (hS''_sub_SD (Finset.mem_filter.mp hm).1)).1 rfl⟩)
                  right; have := (h2reg bo).2; omega
              obtain ⟨π1, π2, π3, hT''⟩ :=
                gnyz_lemma1_unbalanced D hO S''.card S'' rfl (hΔ_of_sub S'' hS''_sub_SD) hno_S'' sk hsk_S'' hsk_unb
              have hπStar : ∃ πStar, (πStar = π1 ∨ πStar = π2) ∧ Before πStar a₁ bo := by
                simp at hQ_stop; rcases hQ_stop with rfl | rfl
                · exact ⟨π1, Or.inl rfl, before_of_head? hT''.1.1.1 hT''.2.1 ((hT''.1.1.2 bo).mpr hbo_S'') ha1_ne_bo.symm⟩
                · exact ⟨π2, Or.inr rfl, before_of_getLast? hT''.1.2.1.1 hT''.2.2 ((hT''.1.2.1.2 a₁).mpr ha1_S'') ha1_ne_bo⟩
              obtain ⟨πStar, hps, h1bo⟩ := hπStar
              obtain ⟨τ1, τ2, τ3, hτT, hτsub⟩ :=
                (gnyz_lemma3_antidir_path D hO h2reg Q.length S' Q rfl hQ3 hQ_anti bv sk hQ_head hQ_last
                  (Or.inl ⟨hQ1 ▸ hbt_s1, fun y hy hby => hQ1 ▸ hbt_out_S' y hy hby⟩)
                  π1 π2 π3 hT'' πStar hps).2
              exact hfinish_bt τ1 τ2 τ3 hτT (before_of_sublist hτsub hτT.1.2.1.1 h1bo)
            · have hQ_max := hQ_end.resolve_left hQ_stop
              have ha1_SQm : a₁ ∈ SQm := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha1_Sm,
                fun hm => hQ_stop (hQ_rem a₁ (List.mem_toFinset.mp hm) (by simp) ▸ by simp)⟩
              have hbo_SQm : bo ∈ SQm := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hbo_Sm,
                fun hm => hQ_stop (hQ_rem bo (List.mem_toFinset.mp hm) (by simp) ▸ by simp)⟩
              have ha1_unb_SQm : outDegS D SQm a₁ ≤ 1 ∨ inDegS D SQm a₁ ≤ 1 := by
                have hlt : outDegS D SQm a₁ < outDegS D Finset.univ a₁ :=
                  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.filter_subset_filter _ (fun _ _ => Finset.mem_univ _), fun heq => by
                      have hm : x ∈ Finset.univ.filter (D.adj a₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1x⟩
                      rw [← heq] at hm
                      exact (Finset.mem_erase.mp (hS'_sub_SD (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).1)).1 rfl⟩)
                left; have := (h2reg a₁).1; omega
              obtain ⟨π1, π2, π3, hTqm⟩ :=
                gnyz_lemma1_unbalanced D hO SQm.card SQm rfl
                  (hΔ_of_sub SQm (fun y hy => hS'_sub_SD (Finset.mem_sdiff.mp hy).1)) hno_SQm a₁ ha1_SQm ha1_unb_SQm
              have hsk_not_SQm : sk ∉ SQm := fun h =>
                (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr (List.getElem_mem (by omega)))
              have hS''_ins : insert sk SQm = S'' := by ext y; simp [S'', SQm]
              have hT'_sk : ∃ α1 α2 α3, IsVTripleOn D S'' sk α1 α2 α3 ∧ List.Sublist π1 α1 := by
                rcases hQ_anti.2.2.1 (Q.length - 2) (by omega) with hf | hb
                · have hno_in : ∀ y ∈ SQm, ¬ D.adj y sk := fun y hy =>
                    hQ_max.1 (by simpa [sk, show Q.length - 2 + 1 = Q.length - 1 by omega] using hf)
                      y (Finset.mem_sdiff.mp hy).1 (fun hm => (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr hm))
                  refine ⟨sk :: π1, π2 ++ [sk], sk :: π3, ?_, List.sublist_cons_self _ _⟩
                  rw [← hS''_ins]
                  exact gnyz_obs2 hsk_not_SQm (isGoodTripleOn_rot hTqm.1 |> isGoodTripleOn_rot)
                    (isOrderOn_cons hTqm.1.2.2.1 hsk_not_SQm) (List.sublist_cons_self _ _)
                    (fun y hy => ⟨fun _ => before_asymm (before_cons_left
                      (fun h => hsk_not_SQm ((hTqm.1.2.2.1.2 _).mp h)) ((hTqm.1.2.2.1.2 y).mpr hy)),
                      fun h => absurd h (hno_in y hy)⟩)
                · have hno_out : ∀ y ∈ SQm, ¬ D.adj sk y := fun y hy =>
                    hQ_max.2 (by simpa [sk, show Q.length - 2 + 1 = Q.length - 1 by omega] using hb)
                      y (Finset.mem_sdiff.mp hy).1 (fun hm => (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr hm))
                  refine ⟨sk :: π1, π2 ++ [sk], π3 ++ [sk], ?_, List.sublist_cons_self _ _⟩
                  rw [← hS''_ins]
                  exact gnyz_obs2 hsk_not_SQm (isGoodTripleOn_rot hTqm.1 |> isGoodTripleOn_rot)
                    (isOrderOn_concat hTqm.1.2.2.1 hsk_not_SQm) (List.sublist_append_left _ _)
                    (fun y hy => ⟨fun h => absurd h (hno_out y hy),
                      fun _ => before_asymm (before_concat_right
                        (fun h => hsk_not_SQm ((hTqm.1.2.2.1.2 _).mp h)) ((hTqm.1.2.2.1.2 y).mpr hy))⟩)
              obtain ⟨α1, α2, α3, hTsk, hαsub⟩ := hT'_sk
              have h1bo_qm : Before π1 a₁ bo :=
                before_of_head? hTqm.1.1.1 hTqm.2.1 ((hTqm.1.1.2 bo).mpr hbo_SQm) ha1_ne_bo.symm
              by_cases hQ3 : 3 ≤ Q.length
              · obtain ⟨τ1, τ2, τ3, hτT, hτsub⟩ :=
                  (gnyz_lemma3_antidir_path D hO h2reg Q.length S' Q rfl hQ3 hQ_anti bv sk hQ_head hQ_last
                    (Or.inl ⟨hQ1 ▸ hbt_s1, fun y hy hby => hQ1 ▸ hbt_out_S' y hy hby⟩)
                    α1 α2 α3 hTsk α1 (Or.inl rfl)).2
                exact hfinish_bt τ1 τ2 τ3 hτT
                  (before_of_sublist (hαsub.trans hτsub) hτT.1.2.1.1 h1bo_qm)
              · have hQ_eq2 : Q = [bv, s1] := List.ext_getElem (by simp; omega) fun i hi _ => by
                  match i with
                  | 0 =>
                    have := List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega : 0 < Q.length))
                    rw [hQ_head] at this; simpa [List.head_eq_getElem] using (Option.some.inj this).symm
                  | 1 => exact hQ1
                have hsk_s1 : sk = s1 := by simpa [sk, show Q.length - 1 = 1 by omega] using hQ1
                have hbt_ne_s1 : bv ≠ s1 := fun h => D.loopless s1 (h ▸ hbt_s1)
                have hs1_no_in : ∀ y ∈ SQm, ¬ D.adj y s1 := fun y hy => by
                  have := hQ_max.1 (by simpa [hQ_eq2] using hbt_s1) y (Finset.mem_sdiff.mp hy).1
                    (fun hm => (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr hm))
                  simpa [hQ_eq2] using this
                have hbt_no_out : ∀ y ∈ SQm, ¬ D.adj bv y := fun y hy hby => by
                  have hys1 : y = s1 := hbt_out_S' y (Finset.mem_sdiff.mp hy).1 hby
                  exact (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr (by rw [hys1, hQ_eq2]; simp))
                have hbt_not_SQm : bv ∉ SQm := fun h =>
                  (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr (by rw [hQ_eq2]; simp))
                have hs1_not_SQm : s1 ∉ SQm := hsk_s1 ▸ hsk_not_SQm
                have hS'_decomp : S' = insert bv (insert s1 SQm) := by
                  ext y; simp only [SQm, hQ_eq2, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
                    Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
                  constructor
                  · intro hy; by_cases h1 : y = bv; · exact Or.inl h1
                    by_cases h2 : y = s1; · exact Or.inr (Or.inl h2)
                    exact Or.inr (Or.inr ⟨hy, by simp [h1, h2]⟩)
                  · rintro (rfl | rfl | ⟨hy, _⟩) <;> assumption
                let τ1 : List V := bv :: s1 :: π3
                let τ2 : List V := s1 :: π1 ++ [bv]
                let τ3 : List V := π2 ++ [bv, s1]
                have hτ_good : IsVTripleOn D S' bv τ1 τ2 τ3 := by
                  have ho1 : IsOrderOn S' τ1 := by
                    rw [hS'_decomp]; exact isOrderOn_cons (isOrderOn_cons hTqm.1.2.2.1 hs1_not_SQm)
                      (by simp [hbt_ne_s1, hbt_not_SQm])
                  have ho2 : IsOrderOn S' τ2 := by
                    rw [hS'_decomp, show τ2 = (s1 :: π1) ++ [bv] by simp [τ2]]
                    exact isOrderOn_concat (isOrderOn_cons hTqm.1.1 hs1_not_SQm)
                      (by simp [hbt_ne_s1, hbt_not_SQm])
                  have ho3 : IsOrderOn S' τ3 := by
                    have hswap : S' = insert s1 (insert bv SQm) := by
                      rw [hS'_decomp]; ext y; simp [or_left_comm]
                    rw [hswap, show τ3 = (π2 ++ [bv]) ++ [s1] by simp [τ3]]
                    exact isOrderOn_concat (isOrderOn_concat hTqm.1.2.1 hbt_not_SQm)
                      (by simp [hbt_ne_s1.symm, hs1_not_SQm])
                  have hmemS' : ∀ y ∈ S', y = bv ∨ y = s1 ∨ y ∈ SQm := fun y hy => by
                    rw [hS'_decomp] at hy; simpa using hy
                  have hbt_not_π1 : bv ∉ π1 := fun h => hbt_not_SQm ((hTqm.1.1.2 bv).mp h)
                  have hs1_not_π1 : s1 ∉ π1 := fun h => hs1_not_SQm ((hTqm.1.1.2 s1).mp h)
                  have hbt_not_π2 : bv ∉ π2 := fun h => hbt_not_SQm ((hTqm.1.2.1.2 bv).mp h)
                  have hs1_not_π2 : s1 ∉ π2 := fun h => hs1_not_SQm ((hTqm.1.2.1.2 s1).mp h)
                  have hbt_not_π3 : bv ∉ π3 := fun h => hbt_not_SQm ((hTqm.1.2.2.1.2 bv).mp h)
                  have hs1_not_π3 : s1 ∉ π3 := fun h => hs1_not_SQm ((hTqm.1.2.2.1.2 s1).mp h)
                  have hidx_cat2 : ∀ (σ : List V) (a b : V), a ∈ σ → b ∈ σ →
                      (Before (σ ++ [bv, s1]) b a ↔ Before σ b a) := fun σ a b ha hb => by
                    constructor
                    · rintro ⟨_, _, hlt⟩
                      rw [List.idxOf_append_of_mem hb, List.idxOf_append_of_mem ha] at hlt
                      exact ⟨hb, ha, hlt⟩
                    · rintro ⟨_, _, hlt⟩
                      exact ⟨List.mem_append_left _ hb, List.mem_append_left _ ha, by
                        rw [List.idxOf_append_of_mem hb, List.idxOf_append_of_mem ha]; exact hlt⟩
                  refine ⟨⟨ho1, ho2, ho3, fun u hu w hw huw => ?_⟩, rfl, by
                    rw [show τ2 = (s1 :: π1) ++ [bv] by rfl]; exact List.getLast?_concat⟩
                  rcases hmemS' u hu with hu_bt | hu_s1 | hu' <;> rcases hmemS' w hw with hw_bt | hw_s1 | hw'
                  · rw [hu_bt, hw_bt] at huw; exact absurd huw (D.loopless _)
                  · rw [hu_bt, hw_s1]
                    refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
                    · exact before_asymm (before_cons_left (by simp [hbt_ne_s1, hbt_not_π3]) (List.mem_cons_self ..))
                    · exact before_concat_right (by simp [hbt_ne_s1, hbt_not_π1]) (List.mem_cons_self ..)
                    · refine before_asymm ⟨by simp [τ3], by simp [τ3], ?_⟩
                      simp only [τ3]
                      rw [List.idxOf_append_of_notMem hbt_not_π2, List.idxOf_append_of_notMem hs1_not_π2]
                      simp [List.idxOf_cons_self, List.idxOf_cons_ne, hbt_ne_s1]
                  · rw [hu_bt] at huw; exact absurd huw (hbt_no_out w hw')
                  · rw [hu_s1, hw_bt] at huw; exact absurd huw (hO bv s1 hbt_s1)
                  · rw [hu_s1, hw_s1] at huw; exact absurd huw (D.loopless _)
                  · rw [hu_s1]
                    refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
                    · have hsw : Before (s1 :: π3) s1 w := before_cons_left hs1_not_π3 ((hTqm.1.2.2.1.2 w).mpr hw')
                      exact before_asymm ⟨List.mem_cons_of_mem _ hsw.1, List.mem_cons_of_mem _ hsw.2.1, by
                        have hwb' : bv ≠ w := Ne.symm (fun h : w = bv => hbt_not_SQm (h ▸ hw'))
                        have h1' : τ1.idxOf s1 = (s1 :: π3).idxOf s1 + 1 := List.idxOf_cons_ne _ hbt_ne_s1
                        have h2' : τ1.idxOf w = (s1 :: π3).idxOf w + 1 := List.idxOf_cons_ne _ hwb'
                        rw [h1', h2']
                        exact Nat.succ_lt_succ hsw.2.2⟩
                    · exact before_asymm (before_of_sublist (List.sublist_append_left _ _) ho2.1
                        (before_cons_left hs1_not_π1 ((hTqm.1.1.2 w).mpr hw')))
                    · rw [show τ3 = (π2 ++ [bv]) ++ [s1] by simp [τ3]]
                      exact before_concat_right (by simp [hs1_not_π2, hbt_ne_s1.symm])
                        (List.mem_append_left _ ((hTqm.1.2.1.2 w).mpr hw'))
                  · rw [hw_bt]
                    refine Or.inl ⟨before_cons_left (by simp [hbt_ne_s1, hbt_not_π3])
                        (List.mem_cons_of_mem _ ((hTqm.1.2.2.1.2 u).mpr hu')), ?_, ?_⟩
                    · exact before_asymm (before_concat_right (by simp [hbt_ne_s1, hbt_not_π1])
                        (List.mem_cons_of_mem _ ((hTqm.1.1.2 u).mpr hu')))
                    · refine before_asymm ⟨List.mem_append_left _ ((hTqm.1.2.1.2 u).mpr hu'), by simp [τ3], ?_⟩
                      simp only [τ3]
                      rw [List.idxOf_append_of_mem ((hTqm.1.2.1.2 u).mpr hu'),
                          List.idxOf_append_of_notMem hbt_not_π2]
                      have := List.idxOf_lt_length_of_mem ((hTqm.1.2.1.2 u).mpr hu')
                      simp; omega
                  · rw [hw_s1] at huw; exact absurd huw (hs1_no_in u hu')
                  · have h1_eq : Before τ1 w u ↔ Before π3 w u := by
                      have hu3 := (hTqm.1.2.2.1.2 u).mpr hu'
                      have hw3 := (hTqm.1.2.2.1.2 w).mpr hw'
                      have hub : u ≠ bv := fun h => hbt_not_SQm (h ▸ hu')
                      have hwb : w ≠ bv := fun h => hbt_not_SQm (h ▸ hw')
                      have hus : u ≠ s1 := fun h => hs1_not_SQm (h ▸ hu')
                      have hws : w ≠ s1 := fun h => hs1_not_SQm (h ▸ hw')
                      simp [τ1, Before, hu3, hw3, List.idxOf_cons_ne _ hub.symm, List.idxOf_cons_ne _ hwb.symm,
                        List.idxOf_cons_ne _ hus.symm, List.idxOf_cons_ne _ hws.symm]
                    have h2_eq : Before τ2 w u ↔ Before π1 w u := by
                      have hu1 := (hTqm.1.1.2 u).mpr hu'
                      have hw1 := (hTqm.1.1.2 w).mpr hw'
                      have hus : s1 ≠ u := Ne.symm (fun h => hs1_not_SQm (h ▸ hu'))
                      have hws : s1 ≠ w := Ne.symm (fun h => hs1_not_SQm (h ▸ hw'))
                      have hτ2 : τ2 = (s1 :: π1) ++ [bv] := by simp [τ2]
                      constructor
                      · rintro ⟨_, _, hlt⟩
                        rw [hτ2, List.idxOf_append_of_mem (List.mem_cons_of_mem _ hw1),
                            List.idxOf_append_of_mem (List.mem_cons_of_mem _ hu1),
                            List.idxOf_cons_ne _ hws, List.idxOf_cons_ne _ hus, Nat.succ_lt_succ_iff] at hlt
                        exact ⟨hw1, hu1, hlt⟩
                      · rintro ⟨_, _, hlt⟩
                        refine ⟨by rw [hτ2]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw1),
                                by rw [hτ2]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hu1), ?_⟩
                        rw [hτ2, List.idxOf_append_of_mem (List.mem_cons_of_mem _ hw1),
                            List.idxOf_append_of_mem (List.mem_cons_of_mem _ hu1),
                            List.idxOf_cons_ne _ hws, List.idxOf_cons_ne _ hus]
                        exact Nat.succ_lt_succ hlt
                    rw [h1_eq, h2_eq, hidx_cat2 π2 u w ((hTqm.1.2.1.2 u).mpr hu') ((hTqm.1.2.1.2 w).mpr hw')]
                    rcases hTqm.1.2.2.2 u hu' w hw' huw with h | h | h
                    · exact Or.inr (Or.inl ⟨h.2.2, h.1, h.2.1⟩)
                    · exact Or.inr (Or.inr ⟨h.2.2, h.1, h.2.1⟩)
                    · exact Or.inl ⟨h.2.2, h.1, h.2.1⟩
                have h1bo_τ : Before τ2 a₁ bo :=
                  before_of_sublist ((List.sublist_cons_self s1 π1).trans (List.sublist_append_left _ [bv]))
                    hτ_good.1.2.1.1 h1bo_qm
                exact hfinish_bt τ1 τ2 τ3 hτ_good h1bo_τ
      rcases hxl_b with h1 | h2
      · exact hcase3 b₁ b₂ (by simp) (by simp) hb12_ne h1
      · exact hcase3 b₂ b₁ (by simp) (by simp) hb12_ne.symm h2
  · have hP_max := hP_end.resolve_left hstop
    have ha1_Sm : a₁ ∈ Sm := Finset.mem_sdiff.mpr ⟨ha1_SD, fun hm =>
      hstop (hP_rem a₁ (List.mem_toFinset.mp hm) (by simp) ▸ by simp)⟩
    have hb1_Sm : b₁ ∈ Sm := Finset.mem_sdiff.mpr ⟨hb1_SD, fun hm =>
      hstop (hP_rem b₁ (List.mem_toFinset.mp hm) (by simp) ▸ by simp)⟩
    have hb2_Sm : b₂ ∈ Sm := Finset.mem_sdiff.mpr ⟨hb2_SD, fun hm =>
      hstop (hP_rem b₂ (List.mem_toFinset.mp hm) (by simp) ▸ by simp)⟩
    obtain ⟨π1, π2, π3, hTm⟩ :=
      gnyz_lemma1_unbalanced D hO Sm.card Sm rfl
        (hΔ_of_sub Sm (fun y hy => (Finset.mem_sdiff.mp hy).1)) hno_Sm a₁ ha1_Sm (ha1_unb P.toFinset ha1_Sm)
    have hT' : ∃ α1 α2 α3, IsVTripleOn D S' xl α1 α2 α3 ∧ List.Sublist π1 α1 := by
      rcases hP_anti.2.2.1 (P.length - 2) (by omega) with hf | hb
      · have hno_in : ∀ y ∈ Sm, ¬ D.adj y xl := fun y hy =>
          hP_max.1 (by simpa [xl, show P.length - 2 + 1 = P.length - 1 by omega] using hf)
            y (Finset.mem_sdiff.mp hy).1 (fun hm => (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr hm))
        refine ⟨xl :: π1, π2 ++ [xl], xl :: π3, ?_, List.sublist_cons_self _ _⟩
        rw [← hS'_ins]
        exact gnyz_obs2 hxl_not_Sm (isGoodTripleOn_rot hTm.1 |> isGoodTripleOn_rot)
          (isOrderOn_cons hTm.1.2.2.1 hxl_not_Sm) (List.sublist_cons_self _ _)
          (fun y hy => ⟨fun _ => before_asymm (before_cons_left
            (fun h => hxl_not_Sm ((hTm.1.2.2.1.2 _).mp h)) ((hTm.1.2.2.1.2 y).mpr hy)),
            fun h => absurd h (hno_in y hy)⟩)
      · have hno_out : ∀ y ∈ Sm, ¬ D.adj xl y := fun y hy =>
          hP_max.2 (by simpa [xl, show P.length - 2 + 1 = P.length - 1 by omega] using hb)
            y (Finset.mem_sdiff.mp hy).1 (fun hm => (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr hm))
        refine ⟨xl :: π1, π2 ++ [xl], π3 ++ [xl], ?_, List.sublist_cons_self _ _⟩
        rw [← hS'_ins]
        exact gnyz_obs2 hxl_not_Sm (isGoodTripleOn_rot hTm.1 |> isGoodTripleOn_rot)
          (isOrderOn_concat hTm.1.2.2.1 hxl_not_Sm) (List.sublist_append_left _ _)
          (fun y hy => ⟨fun h => absurd h (hno_out y hy),
            fun _ => before_asymm (before_concat_right
              (fun h => hxl_not_Sm ((hTm.1.2.2.1.2 _).mp h)) ((hTm.1.2.2.1.2 y).mpr hy))⟩)
    obtain ⟨α1, α2, α3, hTxl, hαsub⟩ := hT'
    obtain ⟨σ1, σ2, σ3, hσT, hσsub⟩ := hliftP α1 α2 α3 hTxl α1 (Or.inl rfl)
    exact hfinish σ1 σ2 σ3 hσT
      (before_of_sublist (hαsub.trans hσsub) hσT.1.1.1
        (before_of_head? hTm.1.1.1 hTm.2.1 ((hTm.1.1.2 b₁).mpr hb1_Sm) ha1_ne_b1.symm))
      (before_of_sublist (hαsub.trans hσsub) hσT.1.1.1
        (before_of_head? hTm.1.1.1 hTm.2.1 ((hTm.1.1.2 b₂).mpr hb2_Sm) ha1_ne_b2.symm))

/-- **Exact Good-Triple Existence for `Δ ≤ 4` Oriented Graphs:**
Every finite oriented graph `D` with underlying maximum total degree `≤ 4` admits three vertex
orderings `(σ₁, σ₂, σ₃)` (`IsGoodTripleOn D Finset.univ σ₁ σ₂ σ₃`) such that every arc `u → v`
of `D` is backward (`Before σ_i v u`) in **exactly one** of `σ₁, σ₂, σ₃`. -/
theorem exists_goodTriple_of_maxTotalDeg_le_four [Fintype V] [DecidableEq V] (D : Digraph V)
    (hO : D.IsOriented) (hΔ : maxTotalDegLe D 4) :
    ∃ σ₁ σ₂ σ₃ : List V, IsGoodTripleOn D Finset.univ σ₁ σ₂ σ₃ := by
  suffices hgood : ∀ (S : Finset V), (∀ v ∈ S, totalDegS D S v ≤ 4) →
      ∃ σ₁ σ₂ σ₃ : List V, IsGoodTripleOn D S σ₁ σ₂ σ₃ from
    hgood Finset.univ (fun v _ => hΔ v)
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    intro hΔS
    by_cases h0 : n = 0
    · have hemp : S = ∅ := Finset.card_eq_zero.mp (hn ▸ h0)
      subst hemp
      exact ⟨[], [], [], ⟨List.nodup_nil, by simp⟩, ⟨List.nodup_nil, by simp⟩,
        ⟨List.nodup_nil, by simp⟩, fun _ h => absurd h (Finset.notMem_empty _)⟩
    · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨r, hrS⟩ := hSne
      let C : Finset V := S.filter fun u =>
        Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ D.undirAdj a b) r u
      have hrC : r ∈ C := Finset.mem_filter.mpr ⟨hrS, .refl⟩
      have hC_sub : C ⊆ S := Finset.filter_subset _ _
      have hC_closed : ∀ v ∈ C, ∀ u ∈ S, D.undirAdj v u → u ∈ C := fun v hv u hu hvu =>
        Finset.mem_filter.mpr ⟨hu, (Finset.mem_filter.mp hv).2.tail ⟨hC_sub hv, hu, hvu⟩⟩
      have hcomp_good : ∃ σ₁ σ₂ σ₃ : List V, IsGoodTripleOn D C σ₁ σ₂ σ₃ := by
        by_cases h2r : ∀ v ∈ C, outDegS D C v = 2 ∧ inDegS D C v = 2
        · let DC : Digraph {v : V // v ∈ C} := D.induce (· ∈ C)
          have hDC_O : DC.IsOriented := fun u v h1 h2 => hO u.1 v.1 h1 h2
          have hDC_2r : ∀ v : {v : V // v ∈ C},
              outDegS DC Finset.univ v = 2 ∧ inDegS DC Finset.univ v = 2 := by
            intro v
            have ho : outDegS DC Finset.univ v = outDegS D C v.1 :=
              Finset.card_bij (fun u _ => u.1)
                (fun u hu => Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
            have hi : inDegS DC Finset.univ v = inDegS D C v.1 :=
              Finset.card_bij (fun u _ => u.1)
                (fun u hu => Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
            rw [ho, hi]; exact h2r v.1 v.2
          have hDC_conn : ∀ u v : {v : V // v ∈ C}, Relation.ReflTransGen DC.undirAdj u v := by
            have hfrom_r : ∀ v : {v : V // v ∈ C},
                Relation.ReflTransGen DC.undirAdj ⟨r, hrC⟩ v := by
              intro v
              have go : ∀ {a b : V}
                  (hr : Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.undirAdj x y) a b)
                  (ha : a ∈ C) (hb : b ∈ C),
                  Relation.ReflTransGen DC.undirAdj ⟨a, ha⟩ ⟨b, hb⟩ := by
                intro a b hr
                induction hr with
                | refl => intro _ _; exact .refl
                | @tail p q _ h2 ih =>
                  intro ha hq
                  have hp : p ∈ C := hC_closed q hq p h2.1 h2.2.2.symm
                  exact (ih ha hp).tail h2.2.2
              exact go (Finset.mem_filter.mp v.2).2 hrC v.2
            have hsymm : ∀ {a b : {v : V // v ∈ C}},
                Relation.ReflTransGen DC.undirAdj a b →
                Relation.ReflTransGen DC.undirAdj b a := by
              intro a b h; induction h with
              | refl => exact .refl
              | tail _ hstep ih => exact .head hstep.symm ih
            intro u v; exact (hsymm (hfrom_r u)).trans (hfrom_r v)
          have : Nonempty {v : V // v ∈ C} := ⟨⟨r, hrC⟩⟩
          have hDC_good : ∃ σ₁ σ₂ σ₃ : List {v : V // v ∈ C},
              IsGoodTripleOn DC Finset.univ σ₁ σ₂ σ₃ := by
            by_cases htf : ∃ u v w : {v : V // v ∈ C}, DC.adj u v ∧ DC.adj u w ∧ DC.adj v w
            · rcases htf with ⟨u, v, w, huv, huw, hvw⟩
              exact gnyz_lemma2_transitive_triangle DC hDC_O hDC_2r hDC_conn huv huw hvw
            · exact connected_2reg_tf_exists_goodTriple DC hDC_O hDC_2r hDC_conn
                (fun u v w h => htf ⟨u, v, w, h⟩)
          obtain ⟨σ₁, σ₂, σ₃, h1, h2, h3, hxor⟩ := hDC_good
          have hidx_map : ∀ (σ : List {v : V // v ∈ C}) (x : {v : V // v ∈ C}),
              (σ.map Subtype.val).idxOf x.1 = σ.idxOf x := by
            intro σ x; induction σ with
            | nil => simp
            | cons a t ih =>
              simp only [List.map_cons]
              by_cases hax : a = x
              · subst hax; simp
              · have hne : a.1 ≠ x.1 := fun h => hax (Subtype.ext h)
                simp only [List.idxOf_cons_ne _ hne, List.idxOf_cons_ne _ hax]
                exact congrArg Nat.succ ih
          have hmap_ord : ∀ σ : List {v : V // v ∈ C}, IsOrderOn Finset.univ σ →
              IsOrderOn C (σ.map Subtype.val) := fun σ hσ =>
            ⟨hσ.1.map Subtype.val_injective, fun x => by
              simp only [List.mem_map]
              constructor
              · rintro ⟨t, _, rfl⟩; exact t.2
              · intro hx; exact ⟨⟨x, hx⟩, (hσ.2 ⟨x, hx⟩).mpr (Finset.mem_univ _), rfl⟩⟩
          have hmap_bef : ∀ (σ : List {v : V // v ∈ C}) (a b : {v : V // v ∈ C}),
              (Before (σ.map Subtype.val) b.1 a.1 ↔ Before σ b a) := fun σ a b => by
            constructor
            · rintro ⟨hb, ha, hlt⟩
              have hb' : b ∈ σ := by
                rcases List.mem_map.mp hb with ⟨t, ht, hte⟩; exact (Subtype.ext hte : t = b) ▸ ht
              have ha' : a ∈ σ := by
                rcases List.mem_map.mp ha with ⟨t, ht, hte⟩; exact (Subtype.ext hte : t = a) ▸ ht
              rw [hidx_map σ b, hidx_map σ a] at hlt
              exact ⟨hb', ha', by convert hlt⟩
            · rintro ⟨hb, ha, hlt⟩
              refine ⟨List.mem_map_of_mem hb, List.mem_map_of_mem ha, ?_⟩
              rw [hidx_map σ b, hidx_map σ a]
              convert hlt
          exact ⟨σ₁.map Subtype.val, σ₂.map Subtype.val, σ₃.map Subtype.val,
            hmap_ord σ₁ h1, hmap_ord σ₂ h2, hmap_ord σ₃ h3, fun u hu w hw huw => by
              simp only [hmap_bef σ₁ ⟨u, hu⟩ ⟨w, hw⟩, hmap_bef σ₂ ⟨u, hu⟩ ⟨w, hw⟩,
                hmap_bef σ₃ ⟨u, hu⟩ ⟨w, hw⟩]
              exact hxor ⟨u, hu⟩ (Finset.mem_univ _) ⟨w, hw⟩ (Finset.mem_univ _) huw⟩
        · push Not at h2r
          have hΔC : ∀ v ∈ C, totalDegS D C v ≤ 4 := fun v hv => by
            have := hΔS v (hC_sub hv)
            have h1 := Finset.card_le_card (Finset.filter_subset_filter (D.adj v) hC_sub)
            have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun u => D.adj u v) hC_sub)
            change outDegS D C v + inDegS D C v ≤ 4
            change outDegS D S v + inDegS D S v ≤ 4 at this
            change outDegS D C v ≤ outDegS D S v at h1
            change inDegS D C v ≤ inDegS D S v at h2
            omega
          have hnoC : NoTwoRegComp D C := fun K hK hKsub hKcl => by
            obtain ⟨v₀, hv₀, hv₀_not⟩ := h2r
            have hKeq : K = C := by
              obtain ⟨k0, hk0⟩ := hK
              have hfrom : ∀ {a b : V}
                  (hr : Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.undirAdj x y) a b),
                  a ∈ K → b ∈ K := fun hr => by
                induction hr with
                | refl => exact id
                | @tail p q _ hpq ih =>
                  intro ha; exact hKcl p (ih ha) q (hC_closed p (hKsub (ih ha)) q hpq.2.1 hpq.2.2) hpq.2.2
              have hsymm : ∀ {a b : V},
                  Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.undirAdj x y) a b →
                  Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.undirAdj x y) b a := fun h => by
                induction h with
                | refl => exact .refl
                | tail _ hs ih => exact .head ⟨hs.2.1, hs.1, hs.2.2.symm⟩ ih
              exact Finset.Subset.antisymm hKsub fun y hy =>
                hfrom ((hsymm (Finset.mem_filter.mp (hKsub hk0)).2).trans (Finset.mem_filter.mp hy).2) hk0
            rw [hKeq]
            exact ⟨v₀, hv₀, fun ⟨h1, h2⟩ => hv₀_not h1 h2⟩
          obtain ⟨v, hvC, hunb⟩ := exists_unbalanced_of_noTwoRegComp ⟨r, hrC⟩ hΔC hnoC
          obtain ⟨σ₁, σ₂, σ₃, hT⟩ := gnyz_lemma1_unbalanced D hO C.card C rfl hΔC hnoC v hvC hunb
          exact ⟨σ₁, σ₂, σ₃, hT.1⟩
      let R := S \ C
      have hR_lt : R.card < n := by
        rw [← hn]; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun heq => (Finset.mem_sdiff.mp (heq ▸ hrS)).2 hrC⟩)
      have hΔR : ∀ v ∈ R, totalDegS D R v ≤ 4 := fun v hv => by
        have hS := hΔS v (Finset.mem_sdiff.mp hv).1
        have h1 : outDegS D R v ≤ outDegS D S v :=
          Finset.card_le_card (Finset.filter_subset_filter (D.adj v) Finset.sdiff_subset)
        have h2 : inDegS D R v ≤ inDegS D S v :=
          Finset.card_le_card (Finset.filter_subset_filter (fun u => D.adj u v) Finset.sdiff_subset)
        change outDegS D R v + inDegS D R v ≤ 4
        change outDegS D S v + inDegS D S v ≤ 4 at hS
        omega
      obtain ⟨τ₁, τ₂, τ₃, hR1, hR2, hR3, hRxor⟩ := ih R.card hR_lt R rfl hΔR
      obtain ⟨σ₁, σ₂, σ₃, hC1, hC2, hC3, hCxor⟩ := hcomp_good
      have hglue_ord : ∀ (α β : List V), IsOrderOn C α → IsOrderOn R β → IsOrderOn S (α ++ β) :=
        fun α β hα hβ => ⟨List.nodup_append.mpr ⟨hα.1, hβ.1, fun a ha b hb heq => by
            subst heq; exact (Finset.mem_sdiff.mp ((hβ.2 a).mp hb)).2 ((hα.2 a).mp ha)⟩,
          fun x => by
            simp only [List.mem_append, hα.2 x, hβ.2 x, R, Finset.mem_sdiff]
            exact ⟨fun h => h.elim (fun h1 => hC_sub h1) And.left,
                   fun hx => by by_cases hc : x ∈ C; exact Or.inl hc; exact Or.inr ⟨hx, hc⟩⟩⟩
      have hglue_befC : ∀ (α β : List V) (a : V) (_ : a ∈ C) (b : V) (_ : b ∈ C), IsOrderOn C α →
          (Before (α ++ β) b a ↔ Before α b a) := fun α β a ha b hb hα => by
        simp [Before, List.idxOf_append_of_mem ((hα.2 a).mpr ha),
          List.idxOf_append_of_mem ((hα.2 b).mpr hb), (hα.2 a).mpr ha, (hα.2 b).mpr hb]
      have hglue_befR : ∀ (α β : List V) (a : V) (_ : a ∈ R) (b : V) (_ : b ∈ R),
          IsOrderOn C α → IsOrderOn R β →
          (Before (α ++ β) b a ↔ Before β b a) := fun α β a ha b hb hα hβ => by
        have ha' : a ∉ α := fun h => (Finset.mem_sdiff.mp ha).2 ((hα.2 a).mp h)
        have hb' : b ∉ α := fun h => (Finset.mem_sdiff.mp hb).2 ((hα.2 b).mp h)
        simp [Before, List.idxOf_append_of_notMem ha', List.idxOf_append_of_notMem hb',
          (hβ.2 a).mpr ha, (hβ.2 b).mpr hb]
      refine ⟨σ₁ ++ τ₁, σ₂ ++ τ₂, σ₃ ++ τ₃, hglue_ord σ₁ τ₁ hC1 hR1,
        hglue_ord σ₂ τ₂ hC2 hR2, hglue_ord σ₃ τ₃ hC3 hR3, fun u hu w hw huw => ?_⟩
      by_cases huC : u ∈ C
      · have hwC : w ∈ C := hC_closed u huC w hw (Or.inl huw)
        simp only [hglue_befC σ₁ τ₁ u huC w hwC hC1, hglue_befC σ₂ τ₂ u huC w hwC hC2,
          hglue_befC σ₃ τ₃ u huC w hwC hC3]
        exact hCxor u huC w hwC huw
      · have hwC : w ∉ C := fun h => huC (hC_closed w h u hu (Or.inr huw))
        have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨hu, huC⟩
        have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨hw, hwC⟩
        simp only [hglue_befR σ₁ τ₁ u huR w hwR hC1 hR1, hglue_befR σ₂ τ₂ u huR w hwR hC2 hR2,
          hglue_befR σ₃ τ₃ u huR w hwR hC3 hR3]
        exact hRxor u huR w hwR huw

/-- Convert a duplicate-free list ordering `IsOrderOn Finset.univ σ` into a linear equivalence
`V ≃ Fin (Fintype.card V)`. -/
def orderListToEquiv [Fintype V] [DecidableEq V] {σ : List V} (hσ : IsOrderOn Finset.univ σ) :
    V ≃ Fin (Fintype.card V) := by
  have hlen : σ.length = Fintype.card V := by
    have hto : σ.toFinset = Finset.univ := by
      ext x; simp [hσ.2 x]
    rw [← List.toFinset_card_of_nodup hσ.1, hto, Finset.card_univ]
  exact
    { toFun := fun v =>
        ⟨σ.idxOf v, hlen ▸ List.idxOf_lt_length_of_mem ((hσ.2 v).mpr (Finset.mem_univ v))⟩
      invFun := fun i => σ[i.1]'(hlen.symm ▸ i.2)
      left_inv := fun v => by
        dsimp only
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem ((hσ.2 v).mpr (Finset.mem_univ v)))
      right_inv := fun i => by
        apply Fin.ext
        dsimp only
        exact List.Nodup.idxOf_getElem hσ.1 i.1 (hlen.symm ▸ i.2) }

lemma orderListToEquiv_lt_iff [Fintype V] [DecidableEq V] {σ : List V}
    (hσ : IsOrderOn Finset.univ σ) (u v : V) :
    (orderListToEquiv hσ u).1 < (orderListToEquiv hσ v).1 ↔ Before σ u v := by
  have hu : u ∈ σ := (hσ.2 u).mpr (Finset.mem_univ u)
  have hv : v ∈ σ := (hσ.2 v).mpr (Finset.mem_univ v)
  simp [orderListToEquiv, Before, hu, hv]

end GoodTripleExtraction

/-! ## Section 2: Parallel-Arc Multiplicity Lift for `CutFlow.MultiDigraph` -/

section MultiDigraphLift

variable {V A : Type*}

/-- A finite loopless multidigraph is digon-free if it has no pair of opposite arcs. -/
def IsMultiDigonFree (M : MultiDigraph V A) : Prop :=
  ∀ a b : A, ¬ (M.src a = M.tgt b ∧ M.tgt a = M.src b)

/-- The underlying simple digraph of a loopless multidigraph `M` (collapsing parallel arcs). -/
def underlyingSimpleDigraph (M : MultiDigraph V A) : Digraph V where
  adj u v := ∃ a : A, M.src a = u ∧ M.tgt a = v
  loopless v h := by
    obtain ⟨a, hs, ht⟩ := h
    exact M.loopless a (hs.trans ht.symm)

lemma underlyingSimpleDigraph_isOriented {M : MultiDigraph V A} (hnd : IsMultiDigonFree M) :
    (underlyingSimpleDigraph M).IsOriented := by
  rintro u v ⟨a, hsa, hta⟩ ⟨b, hsb, htb⟩
  exact hnd a b ⟨hsa.trans htb.symm, hta.trans hsb.symm⟩

/-- A nonempty directed circulation (Eulerian arc subset) in `M`. -/
def IsMultiDicycle [DecidableEq V] [Fintype A] [DecidableEq A]
    (M : MultiDigraph V A) (C : Finset A) : Prop :=
  C.Nonempty ∧
  ∀ v : V, (C.filter fun a => M.src a = v).card = (C.filter fun a => M.tgt a = v).card

/-- Feedback arc set of a multidigraph `M`: hits every nonempty directed circulation. -/
def IsMultiFAS [DecidableEq V] [Fintype A] [DecidableEq A]
    (M : MultiDigraph V A) (F : Finset A) : Prop :=
  ∀ C : Finset A, IsMultiDicycle M C → (F ∩ C).Nonempty

/-- Acyclicity after deleting `F`: no closed directed walk remains in `M \ F`. -/
def IsMultiAcyclicAfter (M : MultiDigraph V A) (F : Finset A) : Prop :=
  ∀ v : V, ¬ Relation.TransGen (fun x y => ∃ a : A, a ∉ F ∧ M.src a = x ∧ M.tgt a = y) v v

/-- Partition of all arcs of a multidigraph `M` into `k` pairwise disjoint feedback arc sets
(each hitting all directed circulations and leaving an acyclic residual multidigraph). -/
def HasMultiFASDecomposition [DecidableEq V] [Fintype A] [DecidableEq A]
    (M : MultiDigraph V A) (k : ℕ) : Prop :=
  ∃ F : Fin k → Finset A,
    (∀ i j : Fin k, i ≠ j → Disjoint (F i) (F j)) ∧
    (Finset.univ.biUnion F = Finset.univ) ∧
    (∀ i : Fin k, IsMultiFAS M (F i)) ∧
    (∀ i : Fin k, IsMultiAcyclicAfter M (F i))

/-- Backward arcs of any linear vertex ordering form a feedback arc set of `M` in both the
circulation and closed-walk senses. -/
lemma backward_arcs_isMultiFAS_and_acyclic [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (M : MultiDigraph V A) (ord : V ≃ Fin (Fintype.card V)) :
    let F : Finset A := Finset.univ.filter fun a => (ord (M.tgt a)).1 < (ord (M.src a)).1
    IsMultiFAS M F ∧ IsMultiAcyclicAfter M F := by
  intro F
  have hfwd_of_notMem : ∀ a : A, a ∉ F → (ord (M.src a)).1 < (ord (M.tgt a)).1 := by
    intro a ha
    have hnotlt : ¬ (ord (M.tgt a)).1 < (ord (M.src a)).1 := fun hlt =>
      ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩)
    have hne : (ord (M.src a)).1 ≠ (ord (M.tgt a)).1 := fun heq =>
      M.loopless a (ord.injective (Fin.ext heq))
    omega
  constructor
  · intro C hC
    by_contra hemp
    have hlt_all : ∀ a ∈ C, (ord (M.src a)).1 < (ord (M.tgt a)).1 := fun a ha =>
      hfwd_of_notMem a (fun haF => hemp ⟨a, Finset.mem_inter.mpr ⟨haF, ha⟩⟩)
    let S : Finset V := C.image M.tgt
    have hSne : S.Nonempty := hC.1.image M.tgt
    obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S (fun x => (ord x).1) hSne
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp hvS
    have hin_pos : 0 < (C.filter fun a => M.tgt a = M.tgt a₀).card :=
      Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, rfl⟩⟩
    have hout_pos : 0 < (C.filter fun a => M.src a = M.tgt a₀).card := by
      rw [hC.2 (M.tgt a₀)]; exact hin_pos
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hout_pos
    rcases Finset.mem_filter.mp hb with ⟨hbC, hbsrc⟩
    have hle : (ord (M.tgt b)).1 ≤ (ord (M.tgt a₀)).1 :=
      hvmax (M.tgt b) (Finset.mem_image.mpr ⟨b, hbC, rfl⟩)
    have hlt := hlt_all b hbC
    rw [hbsrc] at hlt
    omega
  · intro v htr
    have hmono : ∀ x y : V,
        Relation.TransGen (fun p q => ∃ a : A, a ∉ F ∧ M.src a = p ∧ M.tgt a = q) x y →
        (ord x).1 < (ord y).1 := by
      intro x y h
      induction h with
      | @single z hxz =>
        obtain ⟨a, haF, rfl, rfl⟩ := hxz
        exact hfwd_of_notMem a haF
      | @tail y z _ hyz ih =>
        obtain ⟨a, haF, rfl, rfl⟩ := hyz
        exact lt_trans ih (hfwd_of_notMem a haF)
    exact lt_irrefl _ (hmono v v htr)

/-- **Exact 3-Order Multiplicity Lift (`exists_exact_three_orders_of_simpleMaxDeg_le_four`):**
Every finite loopless digon-free `MultiDigraph` (with **arbitrary parallel-arc multiplicities**)
whose underlying simple digraph has maximum total degree `≤ 4` admits a 3-way arc partition
`col : A → Fin 3` and three linear vertex orders `ord : Fin 3 → V ≃ Fin |V|` such that every arc
is backward in its unique color class `col a` and forward in the other two orders. -/
theorem exists_exact_three_orders_of_simpleMaxDeg_le_four
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (M : MultiDigraph V A) (hnd : IsMultiDigonFree M)
    (hΔ : maxTotalDegLe (underlyingSimpleDigraph M) 4) :
    ∃ (col : A → Fin 3) (ord : Fin 3 → V ≃ Fin (Fintype.card V)),
      (∀ (i : Fin 3) (a : A),
        if col a = i then (ord i (M.tgt a)).1 < (ord i (M.src a)).1
        else (ord i (M.src a)).1 < (ord i (M.tgt a)).1) ∧
      (∀ a : A,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src a)).1 < (ord i (M.tgt a)).1).card = 2) := by
  let D := underlyingSimpleDigraph M
  have hO : D.IsOriented := underlyingSimpleDigraph_isOriented hnd
  obtain ⟨σ₁, σ₂, σ₃, h1, h2, h3, hxor⟩ := exists_goodTriple_of_maxTotalDeg_le_four D hO hΔ
  let ord : Fin 3 → V ≃ Fin (Fintype.card V) := fun i =>
    match i with
    | ⟨0, _⟩ => orderListToEquiv h1
    | ⟨1, _⟩ => orderListToEquiv h2
    | ⟨2, _⟩ => orderListToEquiv h3
  have hord_lt : ∀ a : A,
      ((ord 0 (M.tgt a)).1 < (ord 0 (M.src a)).1 ∧
        (ord 1 (M.src a)).1 < (ord 1 (M.tgt a)).1 ∧
        (ord 2 (M.src a)).1 < (ord 2 (M.tgt a)).1) ∨
      ((ord 0 (M.src a)).1 < (ord 0 (M.tgt a)).1 ∧
        (ord 1 (M.tgt a)).1 < (ord 1 (M.src a)).1 ∧
        (ord 2 (M.src a)).1 < (ord 2 (M.tgt a)).1) ∨
      ((ord 0 (M.src a)).1 < (ord 0 (M.tgt a)).1 ∧
        (ord 1 (M.src a)).1 < (ord 1 (M.tgt a)).1 ∧
        (ord 2 (M.tgt a)).1 < (ord 2 (M.src a)).1) := by
    intro a
    have hadj : D.adj (M.src a) (M.tgt a) := ⟨a, rfl, rfl⟩
    have hne : ∀ i : Fin 3, (ord i (M.src a)).1 ≠ (ord i (M.tgt a)).1 := fun i heq =>
      M.loopless a ((ord i).injective (Fin.ext heq))
    have h0 := hne 0; have h1' := hne 1; have h2' := hne 2
    have hxor_a := hxor (M.src a) (Finset.mem_univ _) (M.tgt a) (Finset.mem_univ _) hadj
    rw [← orderListToEquiv_lt_iff h1, ← orderListToEquiv_lt_iff h2, ← orderListToEquiv_lt_iff h3] at hxor_a
    change ((ord 0 (M.tgt a)).1 < (ord 0 (M.src a)).1 ∧
        ¬ (ord 1 (M.tgt a)).1 < (ord 1 (M.src a)).1 ∧
        ¬ (ord 2 (M.tgt a)).1 < (ord 2 (M.src a)).1) ∨
      (¬ (ord 0 (M.tgt a)).1 < (ord 0 (M.src a)).1 ∧
        (ord 1 (M.tgt a)).1 < (ord 1 (M.src a)).1 ∧
        ¬ (ord 2 (M.tgt a)).1 < (ord 2 (M.src a)).1) ∨
      (¬ (ord 0 (M.tgt a)).1 < (ord 0 (M.src a)).1 ∧
        ¬ (ord 1 (M.tgt a)).1 < (ord 1 (M.src a)).1 ∧
        (ord 2 (M.tgt a)).1 < (ord 2 (M.src a)).1) at hxor_a
    rcases hxor_a with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · exact Or.inl ⟨ha, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, hb, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, hc⟩)
  let col : A → Fin 3 := fun a =>
    if (ord 0 (M.tgt a)).1 < (ord 0 (M.src a)).1 then 0
    else if (ord 1 (M.tgt a)).1 < (ord 1 (M.src a)).1 then 1
    else 2
  have hdir : ∀ (i : Fin 3) (a : A),
      if col a = i then (ord i (M.tgt a)).1 < (ord i (M.src a)).1
      else (ord i (M.src a)).1 < (ord i (M.tgt a)).1 := by
    intro i a
    rcases hord_lt a with ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩
    · have hc : col a = 0 := by dsimp only [col]; split_ifs; rfl
      rw [hc]; fin_cases i <;> simp [h0, h1', h2']
    · have hc : col a = 1 := by dsimp only [col]; split_ifs <;> first | rfl | omega
      rw [hc]; fin_cases i <;> simp [h0, h1', h2']
    · have hc : col a = 2 := by dsimp only [col]; split_ifs <;> first | rfl | omega
      rw [hc]; fin_cases i <;> simp [h0, h1', h2']
  refine ⟨col, ord, hdir, fun a => ?_⟩
  have hset : (Finset.univ.filter fun i : Fin 3 =>
      (ord i (M.src a)).1 < (ord i (M.tgt a)).1) = Finset.univ.erase (col a) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    have hd := hdir i a
    by_cases hci : col a = i
    · simp only [hci, ↓reduceIte] at hd
      exact ⟨fun hlt => absurd (lt_trans hlt hd) (lt_irrefl _), fun hne => absurd hci.symm hne⟩
    · simp only [hci, ↓reduceIte] at hd
      exact ⟨fun _ => Ne.symm hci, fun _ => hd⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- **Multidigraph `fasd = 3` at Underlying Simple Max Total Degree `≤ 4`
(`exists_three_disjoint_fas_of_simpleMaxDeg_le_four`):**
Every finite loopless digon-free `MultiDigraph` (with **arbitrary parallel-arc multiplicities**)
whose underlying simple digraph has maximum total degree `≤ 4` partitions into `3` pairwise
arc-disjoint feedback arc sets (`HasMultiFASDecomposition M 3`). -/
theorem exists_three_disjoint_fas_of_simpleMaxDeg_le_four
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (M : MultiDigraph V A) (hnd : IsMultiDigonFree M)
    (hΔ : maxTotalDegLe (underlyingSimpleDigraph M) 4) :
    HasMultiFASDecomposition M 3 := by
  obtain ⟨col, ord, hdir, _⟩ := exists_exact_three_orders_of_simpleMaxDeg_le_four M hnd hΔ
  let F : Fin 3 → Finset A := fun i =>
    Finset.univ.filter fun a => (ord i (M.tgt a)).1 < (ord i (M.src a)).1
  have hF_eq : ∀ i : Fin 3, F i = Finset.univ.filter fun a => col a = i := by
    intro i; ext a
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    have hd := hdir i a
    by_cases hc : col a = i
    · simp only [hc, ↓reduceIte] at hd
      exact ⟨fun _ => hc, fun _ => hd⟩
    · simp only [hc, ↓reduceIte] at hd
      exact ⟨fun hlt => absurd (lt_trans hlt hd) (lt_irrefl _), fun h => absurd h hc⟩
  refine ⟨F, fun i j hij => ?_, ?_, fun i => (backward_arcs_isMultiFAS_and_acyclic M (ord i)).1,
    fun i => (backward_arcs_isMultiFAS_and_acyclic M (ord i)).2⟩
  · rw [hF_eq i, hF_eq j]
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hij (h1.symm.trans h2)
  · ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    refine ⟨col a, ?_⟩
    rw [hF_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩

/-- **Weighted Multidigraph FAS Corollary (`3 * w(F) ≤ w(A)`):**
Every nonnegative arc-weighted finite loopless digon-free `MultiDigraph` of underlying simple max
total degree `≤ 4` has a feedback arc set `F` (both circulation-hitting and acyclic-residual) of
total weight at most `w(A) / 3`. -/
theorem exists_multi_fas_weight_le_third_of_simpleMaxDeg_le_four
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (M : MultiDigraph V A) (hnd : IsMultiDigonFree M)
    (hΔ : maxTotalDegLe (underlyingSimpleDigraph M) 4) (w : A → ℕ) :
    ∃ F : Finset A, IsMultiFAS M F ∧ IsMultiAcyclicAfter M F ∧
      3 * (∑ a ∈ F, w a) ≤ ∑ a : A, w a := by
  obtain ⟨Fs, hdisj, hunion, hfas, hacyc⟩ :=
    exists_three_disjoint_fas_of_simpleMaxDeg_le_four M hnd hΔ
  have hsum : ∑ i : Fin 3, ∑ a ∈ Fs i, w a = ∑ a : A, w a := by
    rw [← Finset.sum_biUnion (fun i _ j _ hne => hdisj i j hne), hunion]
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 3))
    (fun i => ∑ a ∈ Fs i, w a) ⟨0, Finset.mem_univ _⟩
  refine ⟨Fs i₀, hfas i₀, hacyc i₀, ?_⟩
  calc 3 * ∑ a ∈ Fs i₀, w a
      = ∑ _i : Fin 3, ∑ a ∈ Fs i₀, w a := by simp
    _ ≤ ∑ i : Fin 3, ∑ a ∈ Fs i, w a := Finset.sum_le_sum fun i _ => hi₀_min i (Finset.mem_univ i)
    _ = ∑ a : A, w a := hsum

end MultiDigraphLift

/-! ## Section 3: Direct `OrientedCombMap` Specialization -/

section OrientedCombMapLift

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Exact 3-order specialization to any loopless digon-free `OrientedCombMap` (arbitrary parallel
same-direction arcs) whose underlying simple digraph has maximum total degree `≤ 4`. -/
theorem orientedCombMap_exact_three_orders_of_simpleMaxDeg_le_four
    (M : OrientedCombMap D)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : IsMultiDigonFree (OrientedCombMap.orientedToMultiDigraph M hloop))
    (hΔ : maxTotalDegLe (underlyingSimpleDigraph (OrientedCombMap.orientedToMultiDigraph M hloop)) 4) :
    ∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
      (∀ (i : Fin 3) (e : M.FwdDarts),
        if col e = i then (ord i (M.tgt e)).1 < (ord i (M.src e)).1
        else (ord i (M.src e)).1 < (ord i (M.tgt e)).1) ∧
      (∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) :=
  exists_exact_three_orders_of_simpleMaxDeg_le_four (OrientedCombMap.orientedToMultiDigraph M hloop) hnd hΔ

end OrientedCombMapLift

end DATG.Core.MultidigraphFasd
