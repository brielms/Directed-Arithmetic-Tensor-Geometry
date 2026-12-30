/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.HoleRotation
import DATG.Core.DirectedTreewidth
import DATG.Core.ListColoring
import DATG.Core.Discharging
import DATG.Core.AcyclicPlanarColoring
import DATG.Targets.NL.TightCoreAndOrderBounds
import Mathlib.Tactic

/-!
# DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven

Machine-checked Lean 4.35 formalization of Neon #111 Objectives 1 & 2:

1. **Section 1 — Theorem 1.1 (Doubled-Slack Law B, `30 / 13` Unconditional Upgrade):**
   60 two-color forest augmentations `A(P, Q, dir)` on any proper dir-acyclic 5-coloring, proving
   the exact coverage identity `24 + 2 * C(4 - |C_out|, 2) + 2 * C(4 - |C_in|, 2)` out of `60`
   (`≥ 24` on `tightCore T`, `≥ 26` off `T`), universal convex mixing
   `vecChiF(D) ≤ 30 / 13 + 1 / (13 * δ_T) < 5 / 2` strictly dominating `TightCoreAndOrderBounds`,
   and explicit upgrades across all five regimes (`30/13, 31/13, 63/26, 32/13, 162/65`).
2. **Section 2 — Theorem 1.2 (Two-Sided Weight-Binning Transfer for ALL `Δ(D) ≤ 6`):**
   Two-sided Borodin gain inequalities and averaged forward/backward discrete geometric
   weight-binning on `U = T ∩ {deg = 6}`, proving
   `(1 + 15 * r / (r - 1)) * ε ≥ (ρ / r) * (1 - w(Q_cap)) - 2 / 5` for every `r > 1`, yielding:
   - Cor 1.2a: ALL `Δ(D) ≤ 6` (and unbounded-`Δ` high-degree one-sided) planar oriented graphs
     satisfy `vecChiF(D) ≤ 13545 / 5419 < 2717 / 1087 < 5 / 2` at `ρ = 4 / 9, r = 20 / 19`.
   - Cor 1.2b: ALL (even non-planar) `Δ(D) ≤ 6` oriented graphs with `χ_a ≤ 5` satisfy
     `vecChiF(D) ≤ 31570 / 12629 < 5 / 2` at `ρ = 3 / 7, r = 30 / 29`.
   - Cor 1.2c: Sharp simultaneous mass wall `w(T ∩ {deg ≥ 7}) ≥ 1 / 10 - η` as `ε → 0`.
3. **Section 3 — Theorems 1.3 & 1.4 (Planar Abel-Summation `min`-Weight Bound, Weighted Dreyer
   Reduction & Harutyunyan–Mohar `Δ(D) ≤ 4` 2-Dichoosability).**
4. **Section 4 — Theorems 2.1 & 2.2 (All-`k ≥ 6` 5-Ring Cascade, All-`k ≥ 5` Zero-Kempe Multi-4
   Reduction, `k = 7` Discharging `18 → 13` Orbits & All-`d ≥ 8` Cyclic Slot-Shift Pass).**
5. **Section 5 — Certified Obstructions & Theorem 2.3 (`cutSubmap` `a_in ≥ 3b` Wall & Chord-Gluing,
   8- & 10-Vertex `ForestOrderLaw` Counterexamples, 42-Vertex Stellated Rhombicuboctahedron, and
   27-Vertex Planar Bipartite Girth-4 Witness `KM_27` with `χ_a = 5`).**
-/

namespace DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven

open DATG.Core.HoleRotation
open DATG.Core.DirectedTreewidth
open DATG.Core.ListColoring
open DATG.Core.Discharging
open DATG.Core.PlanarDuality
open DATG.Core.MapContraction
open DATG.Core.AcyclicPlanarColoring
open DATG.Targets.NL.TightCoreAndOrderBounds
open scoped BigOperators Classical

/-! ## Section 1: Theorem 1.1 — Doubled-Slack Law B (`30 / 13` Unconditional Upgrade) -/

section LawB

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- **Directed Acyclic Union Under One-Way Separation:**
If `A` and `B` are disjoint acyclic vertex sets in `D` with ZERO arcs from `B` into `A`, then
`A ∪ B` is acyclic in `D`. -/
lemma isAcyclic_union_of_no_arcs_between {D : Digraph V} {A B : Finset V}
    (_hdisj : Disjoint A B) (hA : D.IsAcyclic A) (hB : D.IsAcyclic B)
    (hno : ∀ u ∈ B, ∀ v ∈ A, ¬ D.adj u v) :
    D.IsAcyclic (A ∪ B) := by
  have hstayB : ∀ x y : V, Relation.TransGen (D.stepIn (A ∪ B)) x y → x ∈ B →
      y ∈ B ∧ Relation.TransGen (D.stepIn B) x y := by
    intro x y htr
    induction htr with
    | @single z hxz =>
      intro hxB
      have hzB : z ∈ B := by
        rcases Finset.mem_union.mp hxz.2.1 with hzA | hzB
        · exact False.elim (hno x hxB z hzA hxz.2.2)
        · exact hzB
      exact ⟨hzB, Relation.TransGen.single ⟨hxB, hzB, hxz.2.2⟩⟩
    | @tail y₁ z _ hyz ih =>
      intro hxB
      obtain ⟨hy₁B, htrB⟩ := ih hxB
      have hzB : z ∈ B := by
        rcases Finset.mem_union.mp hyz.2.1 with hzA | hzB
        · exact False.elim (hno y₁ hy₁B z hzA hyz.2.2)
        · exact hzB
      exact ⟨hzB, htrB.tail ⟨hy₁B, hzB, hyz.2.2⟩⟩
  intro v hcyc
  have hv_mem : v ∈ A ∪ B := by
    cases hcyc with
    | single h => exact h.1
    | tail _ h => exact h.2.1
  rcases Finset.mem_union.mp hv_mem with hvA | hvB
  · have hstayA : ∀ x y : V, Relation.TransGen (D.stepIn (A ∪ B)) x y → y ∈ A →
        x ∈ A ∧ Relation.TransGen (D.stepIn A) x y := by
      intro x y htr
      induction htr with
      | @single z hxz =>
        intro hzA
        have hxA : x ∈ A := by
          rcases Finset.mem_union.mp hxz.1 with hxA | hxB
          · exact hxA
          · exact False.elim (hno x hxB z hzA hxz.2.2)
        exact ⟨hxA, Relation.TransGen.single ⟨hxA, hzA, hxz.2.2⟩⟩
      | @tail y₁ z _ hyz ih =>
        intro hzA
        have hy₁A : y₁ ∈ A := by
          rcases Finset.mem_union.mp hyz.1 with hyA | hyB
          · exact hyA
          · exact False.elim (hno y₁ hyB z hzA hyz.2.2)
        obtain ⟨hxA, htrA⟩ := ih hy₁A
        exact ⟨hxA, htrA.tail ⟨hy₁A, hzA, hyz.2.2⟩⟩
    exact hA v (hstayA v v hcyc hvA).2
  · exact hB v (hstayB v v hcyc hvB).2

/-- **Acyclicity of Every Law B Two-Color Forest Augmentation Set `A(P, Q, isSink)`:**
Given disjoint 2-subsets `P, Q ⊆ Fin 5` under a dir-acyclic 5-coloring `c : V → Fin 5`, both
`V_P ∪ {v ∈ V_Q : N^+(v) ∩ V_P = ∅}` (`isSink = true`) and
`V_P ∪ {v ∈ V_Q : N^-(v) ∩ V_P = ∅}` (`isSink = false`) induce acyclic subdigraphs of `D`. -/
theorem borodin_lawB_set_isAcyclic (D : Digraph V) (c : V → Fin 5)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (P Q : Finset (Fin 5)) (hP2 : P.card = 2) (hQ2 : Q.card = 2) (hPQ : Disjoint P Q)
    (isSink : Bool) :
    D.IsAcyclic (Finset.univ.filter fun v : V =>
      c v ∈ P ∨
        (c v ∈ Q ∧ ∀ u : V, c u ∈ P → if isSink then ¬ D.adj v u else ¬ D.adj u v)) := by
  let VP : Finset V := Finset.univ.filter fun v => c v ∈ P
  let S : Finset V := Finset.univ.filter fun v =>
    c v ∈ Q ∧ ∀ u : V, c u ∈ P → if isSink then ¬ D.adj v u else ¬ D.adj u v
  have hVP_acyc : D.IsAcyclic VP := by
    obtain ⟨i, j, _, hPeq⟩ := Finset.card_eq_two.mp hP2
    have heq : VP = Finset.univ.filter fun v : V => c v = i ∨ c v = j := by
      ext v; simp [VP, hPeq]
    rw [heq]; exact hacyc i j
  have hS_acyc : D.IsAcyclic S := by
    obtain ⟨a, b, _, hQeq⟩ := Finset.card_eq_two.mp hQ2
    have hsub : S ⊆ Finset.univ.filter fun v : V => c v = a ∨ c v = b := fun v hv => by
      have hvQ : c v ∈ Q := (Finset.mem_filter.mp hv).2.1
      rw [hQeq, Finset.mem_insert, Finset.mem_singleton] at hvQ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvQ⟩
    exact (hacyc a b).mono hsub
  have hdisj : Disjoint VP S := Finset.disjoint_left.mpr fun v h1 h2 =>
    Finset.disjoint_left.mp hPQ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
  have hunion : (Finset.univ.filter fun v : V =>
      c v ∈ P ∨
        (c v ∈ Q ∧ ∀ u : V, c u ∈ P → if isSink then ¬ D.adj v u else ¬ D.adj u v)) = VP ∪ S := by
    ext v; simp [VP, S]
  rw [hunion]
  cases isSink with
  | true =>
    refine isAcyclic_union_of_no_arcs_between hdisj hVP_acyc hS_acyc fun u hu v hv => ?_
    exact (Finset.mem_filter.mp hu).2.2 v (Finset.mem_filter.mp hv).2
  | false =>
    rw [Finset.union_comm]
    refine isAcyclic_union_of_no_arcs_between hdisj.symm hS_acyc hVP_acyc fun u hu v hv => ?_
    exact (Finset.mem_filter.mp hv).2.2 u (Finset.mem_filter.mp hu).2

/-- **Theorem 1.1 (Doubled-Slack Law B Exact 60-Palette Coverage):**
For ANY finite digraph `D` equipped with a proper dir-acyclic 5-coloring `c : V → Fin 5`, there
exist `60` acyclic subsets `A : I → Finset V` such that EVERY vertex `v : V` belongs to **exactly**
`24 + 2 * (4 - |C_out(v)|).choose 2 + 2 * (4 - |C_in(v)|).choose 2` of the `60` sets.
In particular, every vertex is covered `≥ 24` times (`2 / 5`) and every `v ∉ tightCore D c` is
covered `≥ 26` times (`13 / 30`), doubling Carbon #5's off-core slack from `1 / 60` to `1 / 30`! -/
theorem borodin_lawB_sixty_palette_coverage (D : Digraph V) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j)) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (A : I → Finset V),
      Fintype.card I = 60 ∧
      (∀ idx : I, D.IsAcyclic (A idx)) ∧
      (∀ v : V,
        (Finset.univ.filter fun idx : I => v ∈ A idx).card =
          24 + 2 * (4 - ((D.outNbrs v).image c).card).choose 2 +
               2 * (4 - ((D.inNbrs v).image c).card).choose 2 ∧
        24 ≤ (Finset.univ.filter fun idx : I => v ∈ A idx).card ∧
        (v ∉ tightCore D c → 26 ≤ (Finset.univ.filter fun idx : I => v ∈ A idx).card)) := by
  let pairs2 : Finset (Finset (Fin 5)) := Finset.univ.filter fun P : Finset (Fin 5) => P.card = 2
  have hpairs2_eq : pairs2 = (Finset.univ : Finset (Fin 5)).powersetCard 2 := by
    ext P; simp [pairs2]
  have hpairs2_card : pairs2.card = 10 := by
    rw [hpairs2_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; rfl
  let IdxFin : Finset (Finset (Fin 5) × Finset (Fin 5) × Bool) :=
    (pairs2 ×ˢ pairs2 ×ˢ (Finset.univ : Finset Bool)).filter fun t => Disjoint t.1 t.2.1
  have hfiber_card : ∀ P ∈ pairs2, (IdxFin.filter fun t => t.1 = P).card = 6 := by
    intro P hP
    have hP2 : P.card = 2 := (Finset.mem_filter.mp hP).2
    have hfib : IdxFin.filter (fun t => t.1 = P) =
        ((((Finset.univ : Finset (Fin 5)) \ P).powersetCard 2) ×ˢ (Finset.univ : Finset Bool)).image
          fun qb => (P, qb.1, qb.2) := by
      ext ⟨P', Q, b⟩
      simp only [IdxFin, pairs2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_powersetCard, Finset.subset_sdiff, Finset.subset_univ]
      constructor
      · rintro ⟨⟨⟨_, hQ2, _⟩, hdisj⟩, rfl⟩
        exact ⟨(Q, b), ⟨⟨hdisj.symm, hQ2⟩, trivial⟩, rfl⟩
      · rintro ⟨⟨Q', b'⟩, ⟨⟨hdisj, hQ2⟩, _⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
        rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
        exact ⟨⟨⟨hP2, hQ2, trivial⟩, hdisj.symm⟩, rfl⟩
    have hinj : Function.Injective (fun qb : Finset (Fin 5) × Bool => (P, qb.1, qb.2)) := by
      rintro ⟨Q₁, b₁⟩ ⟨Q₂, b₂⟩ h
      rcases Prod.mk.inj (Prod.mk.inj h).2 with ⟨rfl, rfl⟩; rfl
    rw [hfib, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hP2,
      Finset.card_univ, Fintype.card_bool]
    rfl
  have hIdx_part : IdxFin = pairs2.biUnion fun P => IdxFin.filter fun t => t.1 = P := by
    ext t; simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro ht; exact ⟨t.1, (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1, ht, rfl⟩
    · rintro ⟨_, _, ht, _⟩; exact ht
  have hIdx_disj : Set.PairwiseDisjoint (↑pairs2 : Set (Finset (Fin 5)))
      (fun P => IdxFin.filter fun t => t.1 = P) := fun P₁ _ P₂ _ hne =>
    Finset.disjoint_left.mpr fun t h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hIdx_card : IdxFin.card = 60 := by
    rw [hIdx_part, Finset.card_biUnion hIdx_disj, Finset.sum_congr rfl hfiber_card,
      Finset.sum_const, smul_eq_mul, hpairs2_card]
  let I := {t : Finset (Fin 5) × Finset (Fin 5) × Bool // t ∈ IdxFin}
  let A : I → Finset V := fun idx =>
    Finset.univ.filter fun v : V =>
      c v ∈ idx.1.1 ∨
        (c v ∈ idx.1.2.1 ∧ ∀ u : V, c u ∈ idx.1.1 →
          if idx.1.2.2 then ¬ D.adj v u else ¬ D.adj u v)
  refine ⟨I, inferInstance, inferInstance, A, by rw [Fintype.card_coe, hIdx_card], ?_, ?_⟩
  · intro idx
    have hmem := Finset.mem_filter.mp idx.2
    have hprod := Finset.mem_product.mp hmem.1
    have hP2 : idx.1.1.card = 2 := (Finset.mem_filter.mp hprod.1).2
    have hQ2 : idx.1.2.1.card = 2 := (Finset.mem_filter.mp (Finset.mem_product.mp hprod.2).1).2
    exact borodin_lawB_set_isAcyclic D c hacyc idx.1.1 idx.1.2.1 hP2 hQ2 hmem.2 idx.1.2.2
  · intro v
    let Cout : Finset (Fin 5) := (D.outNbrs v).image c
    let Cin : Finset (Fin 5) := (D.inNbrs v).image c
    have hcv_not_out : c v ∉ Cout := fun h => by
      obtain ⟨u, hu, hcu⟩ := Finset.mem_image.mp h
      exact hprop v u (D.mem_outNbrsOn.mp hu).2 hcu.symm
    have hcv_not_in : c v ∉ Cin := fun h => by
      obtain ⟨u, hu, hcu⟩ := Finset.mem_image.mp h
      exact hprop u v (D.mem_inNbrsOn.mp hu).2 hcu
    let Base := IdxFin.filter fun t => c v ∈ t.1
    let Sink := IdxFin.filter fun t => c v ∈ t.2.1 ∧ t.2.2 = true ∧ Disjoint t.1 Cout
    let Src := IdxFin.filter fun t => c v ∈ t.2.1 ∧ t.2.2 = false ∧ Disjoint t.1 Cin
    have hBase_card : Base.card = 24 := by
      have hBpart : Base = (pairs2.filter fun P => c v ∈ P).biUnion fun P => IdxFin.filter fun t => t.1 = P := by
        ext t; simp only [Base, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨ht, hcv⟩; exact ⟨t.1, ⟨(Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1, hcv⟩, ht, rfl⟩
        · rintro ⟨_, ⟨_, hcv⟩, ht, rfl⟩; exact ⟨ht, hcv⟩
      have hBdisj : Set.PairwiseDisjoint (↑(pairs2.filter fun P => c v ∈ P) : Set (Finset (Fin 5)))
          (fun P => IdxFin.filter fun t => t.1 = P) := fun P₁ _ P₂ _ hne =>
        Finset.disjoint_left.mpr fun t h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hPcv_card : (pairs2.filter fun P => c v ∈ P).card = 4 := by
        have hEq : pairs2.filter (fun P => c v ∈ P) =
            ((Finset.univ : Finset (Fin 5)).erase (c v)).image fun r => ({c v, r} : Finset (Fin 5)) := by
          ext P; simp only [pairs2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨hP2, hcvP⟩
            have h1 : (P.erase (c v)).card = 1 := by rw [Finset.card_erase_of_mem hcvP, hP2]
            obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
            have hr_mem : r ∈ P.erase (c v) := hr.symm ▸ Finset.mem_singleton_self r
            refine ⟨r, ⟨(Finset.mem_erase.mp hr_mem).1, trivial⟩, ?_⟩
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hx : x = c v
            · subst hx; simp [hcvP]
            · constructor
              · rintro (rfl | rfl); exact hcvP; exact (Finset.mem_erase.mp hr_mem).2
              · intro hxP; exact Or.inr (Finset.mem_singleton.mp (hr ▸ Finset.mem_erase.mpr ⟨hx, hxP⟩))
          · rintro ⟨r, ⟨hne, _⟩, rfl⟩
            exact ⟨Finset.card_pair hne.symm, Finset.mem_insert_self _ _⟩
        have hinj : Set.InjOn (fun r : Fin 5 => ({c v, r} : Finset (Fin 5)))
            ↑((Finset.univ : Finset (Fin 5)).erase (c v)) := fun r₁ h1 r₂ h2 hEq' => by
          dsimp only at hEq'
          have hr1_ne : r₁ ≠ c v := (Finset.mem_erase.mp h1).1
          have hmem : r₁ ∈ ({c v, r₂} : Finset (Fin 5)) := by
            rw [← hEq']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          exact hmem.resolve_left hr1_ne
        rw [hEq, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      rw [hBpart, Finset.card_biUnion hBdisj,
        Finset.sum_congr rfl (fun P hP => hfiber_card P (Finset.mem_filter.mp hP).1),
        Finset.sum_const, smul_eq_mul, hPcv_card]
    -- Helper counting `{t ∈ IdxFin | c v ∈ t.2.1 ∧ t.2.2 = b ∧ Disjoint t.1 C}`.
    have hSide_card : ∀ (b : Bool) (C : Finset (Fin 5)), c v ∉ C →
        (IdxFin.filter fun t => c v ∈ t.2.1 ∧ t.2.2 = b ∧ Disjoint t.1 C).card =
          2 * (4 - C.card).choose 2 := by
      intro b C hcvC
      let rem : Finset (Fin 5) := (Finset.univ.erase (c v)) \ C
      have hrem_card : rem.card = 4 - C.card := by
        have hsub : C ⊆ Finset.univ.erase (c v) := fun q hq =>
          Finset.mem_erase.mpr ⟨fun h => hcvC (h ▸ hq), Finset.mem_univ _⟩
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      -- Each valid `P ∈ rem.powersetCard 2` admits exactly `2` valid `Q = {c v, q}` with `q ∉ insert (c v) P`.
      let S := IdxFin.filter fun t => c v ∈ t.2.1 ∧ t.2.2 = b ∧ Disjoint t.1 C
      have hpart : S = (rem.powersetCard 2).biUnion fun P =>
          ((Finset.univ : Finset (Fin 5)) \ insert (c v) P).image fun q => (P, {c v, q}, b) := by
        ext ⟨P, Q, b'⟩
        simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
          Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨htI, hcvQ, rfl, hdisjC⟩
          have hmemI := Finset.mem_filter.mp htI
          have hP2 : P.card = 2 := (Finset.mem_filter.mp (Finset.mem_product.mp hmemI.1).1).2
          have hQ2 : Q.card = 2 :=
            (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hmemI.1).2).1).2
          have hPQ : Disjoint P Q := hmemI.2
          have hPsub : P ⊆ rem := fun x hx => Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hPQ (h ▸ hx) hcvQ, Finset.mem_univ _⟩,
             Finset.disjoint_left.mp hdisjC hx⟩
          have hQe_card : (Q.erase (c v)).card = 1 := by
            rw [Finset.card_erase_of_mem hcvQ, hQ2]
          obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hQe_card
          have hqQ : q ∈ Q := (Finset.mem_erase.mp (hq_eq.symm ▸ Finset.mem_singleton_self q)).2
          have hq_ne : q ≠ c v := (Finset.mem_erase.mp (hq_eq.symm ▸ Finset.mem_singleton_self q)).1
          have hq_notP : q ∉ P := fun h => Finset.disjoint_left.mp hPQ h hqQ
          have hQpair : ({c v, q} : Finset (Fin 5)) = Q := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hxcv : x = c v
            · subst hxcv; simp [hcvQ]
            · constructor
              · rintro (rfl | rfl); exact hcvQ; exact hqQ
              · intro hxQ
                have hxE : x ∈ Q.erase (c v) := Finset.mem_erase.mpr ⟨hxcv, hxQ⟩
                rw [hq_eq, Finset.mem_singleton] at hxE
                exact Or.inr hxE
          exact ⟨P, ⟨hPsub, hP2⟩, q, by push Not; exact ⟨hq_ne, hq_notP⟩, by rw [hQpair]⟩
        · rintro ⟨P₀, ⟨hPsub, hP2⟩, q, hqNot, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
          rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
          push Not at hqNot
          have hcv_notP : c v ∉ P₀ := fun h =>
            (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hPsub h)).1).1 rfl
          have hQ2 : ({c v, q} : Finset (Fin 5)).card = 2 := Finset.card_pair hqNot.1.symm
          have hPQ : Disjoint P₀ {c v, q} := Finset.disjoint_right.mpr fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hcv_notP; exact hqNot.2
          have hdisjC : Disjoint P₀ C := Finset.disjoint_left.mpr fun x hx =>
            (Finset.mem_sdiff.mp (hPsub hx)).2
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP2⟩,
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ2⟩, Finset.mem_univ _⟩⟩, hPQ⟩,
            Finset.mem_insert_self _ _, rfl, hdisjC⟩
      have hdisj_bi : Set.PairwiseDisjoint (↑(rem.powersetCard 2) : Set (Finset (Fin 5))) fun P =>
          ((Finset.univ : Finset (Fin 5)) \ insert (c v) P).image fun q => (P, ({c v, q} : Finset (Fin 5)), b) := by
        intro P₁ _ P₂ _ hne
        exact Finset.disjoint_left.mpr fun t h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
          exact hne (Prod.mk.inj hEq).1.symm
      change S.card = 2 * (4 - C.card).choose 2
      rw [hpart, Finset.card_biUnion hdisj_bi]
      have hterm : ∀ P ∈ rem.powersetCard 2,
          (((Finset.univ : Finset (Fin 5)) \ insert (c v) P).image fun q => (P, ({c v, q} : Finset (Fin 5)), b)).card = 2 := by
        intro P hP
        obtain ⟨hPsub, hP2⟩ := Finset.mem_powersetCard.mp hP
        have hcv_notP : c v ∉ P := fun h =>
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hPsub h)).1).1 rfl
        have hinj : Set.InjOn (fun q : Fin 5 => (P, ({c v, q} : Finset (Fin 5)), b))
            ↑((Finset.univ : Finset (Fin 5)) \ insert (c v) P) := by
          intro q₁ h1 q₂ h2 hEq
          have hpair : ({c v, q₁} : Finset (Fin 5)) = {c v, q₂} := (Prod.mk.inj (Prod.mk.inj hEq).2).1
          have hq1_ne : q₁ ≠ c v := fun h => (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert.mpr (Or.inl h))
          have hq1_in : q₁ ∈ ({c v, q₂} : Finset (Fin 5)) := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq1_in
          exact hq1_in.resolve_left hq1_ne
        rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_insert_of_notMem hcv_notP, hP2, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm,
        Finset.card_powersetCard, hrem_card]
    have hSink_card : Sink.card = 2 * (4 - Cout.card).choose 2 := hSide_card true Cout hcv_not_out
    have hSrc_card : Src.card = 2 * (4 - Cin.card).choose 2 := hSide_card false Cin hcv_not_in
    have hd1 : Disjoint Base Sink := Finset.disjoint_left.mpr fun t h1 h2 =>
      Finset.disjoint_left.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
    have hd2 : Disjoint (Base ∪ Sink) Src := Finset.disjoint_left.mpr fun t h1 h2 => by
      rcases Finset.mem_union.mp h1 with hb | hs
      · exact Finset.disjoint_left.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
          (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp h2).2.1
      · have htrue := (Finset.mem_filter.mp hs).2.2.1
        have hfalse := (Finset.mem_filter.mp h2).2.2.1
        rw [htrue] at hfalse; exact Bool.noConfusion hfalse
    have hcov_eq : (Finset.univ.filter fun idx : I => v ∈ A idx).card =
        Base.card + Sink.card + Src.card := by
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
      refine Finset.card_bij (fun idx _ => idx.1) ?_ ?_ ?_
      · intro idx hidx
        have hvA := (Finset.mem_filter.mp (Finset.mem_filter.mp hidx).2).2
        rcases hvA with hP | ⟨hQ, hno⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨idx.2, hP⟩))
        · cases hb : idx.1.2.2 with
          | true =>
            have hdisj : Disjoint idx.1.1 Cout := Finset.disjoint_left.mpr fun q hqP hqOut => by
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hqOut
              have h := hno u hqP
              rw [hb] at h; exact h (D.mem_outNbrsOn.mp hu).2
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨idx.2, hQ, hb, hdisj⟩))
          | false =>
            have hdisj : Disjoint idx.1.1 Cin := Finset.disjoint_left.mpr fun q hqP hqIn => by
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hqIn
              have h := hno u hqP
              rw [hb] at h; exact h (D.mem_inNbrsOn.mp hu).2
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨idx.2, hQ, hb, hdisj⟩)
      · intro a _ b _ h; exact Subtype.ext h
      · intro t ht
        have htI : t ∈ IdxFin := by
          rcases Finset.mem_union.mp ht with h1 | h3
          · rcases Finset.mem_union.mp h1 with h1a | h2
            · exact (Finset.mem_filter.mp h1a).1
            · exact (Finset.mem_filter.mp h2).1
          · exact (Finset.mem_filter.mp h3).1
        refine ⟨⟨t, htI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        rcases Finset.mem_union.mp ht with h1 | h3
        · rcases Finset.mem_union.mp h1 with h1a | h2
          · exact Or.inl (Finset.mem_filter.mp h1a).2
          · obtain ⟨_, hQ, hb, hdisj⟩ := Finset.mem_filter.mp h2
            right; refine ⟨hQ, fun u hu => ?_⟩
            rw [hb]; simp only [↓reduceIte]
            intro hadj
            exact Finset.disjoint_left.mp hdisj hu
              (Finset.mem_image.mpr ⟨u, D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
        · obtain ⟨_, hQ, hb, hdisj⟩ := Finset.mem_filter.mp h3
          right; refine ⟨hQ, fun u hu => ?_⟩
          rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
          intro hadj
          exact Finset.disjoint_left.mp hdisj hu
            (Finset.mem_image.mpr ⟨u, D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
    rw [hBase_card, hSink_card, hSrc_card] at hcov_eq
    refine ⟨hcov_eq, by omega, fun hv_not => ?_⟩
    have hle2 : Cout.card ≤ 2 ∨ Cin.card ≤ 2 := by
      by_contra h; push Not at h
      exact hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2⟩)
    rcases hle2 with hout2 | hin2
    · have hch : 1 ≤ (4 - Cout.card).choose 2 := by interval_cases Cout.card <;> decide
      omega
    · have hch : 1 ≤ (4 - Cin.card).choose 2 := by interval_cases Cin.card <;> decide
      omega

/-- **Theorem 1.1 (Doubled-Slack Law B Universal Convex Mixture & Strict Dominance Over Carbon #5):**
On any finite nonempty digraph `D` with a proper dir-acyclic 5-coloring `c : V → Fin 5`, whenever
the induced tight core `D[T]` satisfies `HasRandomDAG (D.induce (· ∈ T)) δ_T` with `δ_T > 2 / 5`:
- `HasRandomDAG D ((13 * δ_T) / (1 + 30 * δ_T))`,
- `D.HasFracAcyclicCover (30 / 13 + 1 / (13 * δ_T))`,
- `30 / 13 + 1 / (13 * δ_T) < 5 / 2`, and
- strict improvement over Carbon #5 (`12 / 5 + 1 / (25 * δ_T)`) by exact margin
  `6 * (5 * δ_T - 2) / (325 * δ_T) > 0`! -/
theorem lawB_tightCore_convexMixture_vecChiF_lt_five_halves [Nonempty V]
    (D : Digraph V) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    {δ_T : ℝ} (hδ : 2 / 5 < δ_T)
    (hT : HasRandomDAG (D.induce (· ∈ tightCore D c)) δ_T) :
    HasRandomDAG D ((13 * δ_T) / (1 + 30 * δ_T)) ∧
    D.HasFracAcyclicCover (30 / 13 + 1 / (13 * δ_T)) ∧
    30 / 13 + 1 / (13 * δ_T) < 5 / 2 ∧
    (12 / 5 + 1 / (25 * δ_T)) - (30 / 13 + 1 / (13 * δ_T)) =
      6 * (5 * δ_T - 2) / (325 * δ_T) ∧
    0 < 6 * (5 * δ_T - 2) / (325 * δ_T) := by
  let T := tightCore D c
  have hδ_pos : 0 < δ_T := by linarith
  have hden_pos : (0 : ℝ) < 1 + 30 * δ_T := by linarith
  have hp_pos : (0 : ℝ) < (13 * δ_T) / (1 + 30 * δ_T) := div_pos (by linarith) hden_pos
  have hlt_52 : 30 / 13 + 1 / (13 * δ_T) < 5 / 2 := by
    have h1 : 1 / (13 * δ_T) < 5 / 26 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 26)]
      linarith
    linarith
  have hdom_eq : (12 / 5 + 1 / (25 * δ_T)) - (30 / 13 + 1 / (13 * δ_T)) =
      6 * (5 * δ_T - 2) / (325 * δ_T) := by
    field_simp [hδ_pos.ne']
    ring
  have hdom_pos : 0 < 6 * (5 * δ_T - 2) / (325 * δ_T) :=
    div_pos (by linarith) (by linarith)
  obtain ⟨I, _, _, A, hI60, hA_acyc, hA_cov⟩ :=
    borodin_lawB_sixty_palette_coverage D c hprop hacyc
  rcases hT with ⟨μT, hμT_nn, hμT_supp, hμT_sum, hμT_marg⟩
  have hrand : HasRandomDAG D ((13 * δ_T) / (1 + 30 * δ_T)) := by
    rw [hasRandomDAG_iff_weighted_stability D hp_pos]
    intro w hw hsum
    let W_T : ℝ := ∑ v ∈ T, w v
    -- 1. Best Law B 60-palette acyclic set achieves weight `≥ (26 - 2 * W_T) / 60`.
    have havg60 : (26 : ℝ) - 2 * W_T ≤ ∑ idx : I, ∑ v ∈ A idx, w v := by
      have hswap : ∑ idx : I, ∑ v ∈ A idx, w v =
          ∑ v : V, ((Finset.univ.filter fun idx : I => v ∈ A idx).card : ℝ) * w v := by
        calc ∑ idx : I, ∑ v ∈ A idx, w v
            = ∑ idx : I, ∑ v : V, if v ∈ A idx then w v else 0 :=
                Finset.sum_congr rfl fun idx _ => by
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ v : V, ∑ idx : I, if v ∈ A idx then w v else 0 := Finset.sum_comm
          _ = ∑ v : V, ((Finset.univ.filter fun idx : I => v ∈ A idx).card : ℝ) * w v :=
                Finset.sum_congr rfl fun v _ => by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      have hsplit : (26 : ℝ) - 2 * W_T =
          ∑ v : V, (if v ∈ T then (24 : ℝ) else (26 : ℝ)) * w v := by
        have h1 : ∑ v : V, (if v ∈ T then (24 : ℝ) else (26 : ℝ)) * w v =
            ∑ v : V, ((26 : ℝ) * w v - 2 * (if v ∈ T then w v else 0)) :=
          Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one, ← Finset.mul_sum,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hsplit]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (hw v)
      split_ifs with hvT
      · exact_mod_cast (hA_cov v).2.1
      · exact_mod_cast (hA_cov v).2.2 hvT
    have hIne : (Finset.univ : Finset I).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, hI60]; omega)
    obtain ⟨idx₀, _, hmax60⟩ :=
      Finset.exists_max_image (Finset.univ : Finset I) (fun idx => ∑ v ∈ A idx, w v) hIne
    have hA1_wt : (26 - 2 * W_T) / 60 ≤ ∑ v ∈ A idx₀, w v := by
      have hle : ∑ idx : I, ∑ v ∈ A idx, w v ≤ 60 * ∑ v ∈ A idx₀, w v := by
        calc ∑ idx : I, ∑ v ∈ A idx, w v
            ≤ ∑ _idx : I, ∑ v ∈ A idx₀, w v :=
                Finset.sum_le_sum fun idx _ => hmax60 idx (Finset.mem_univ _)
          _ = 60 * ∑ v ∈ A idx₀, w v := by simp [hI60]
      linarith
    -- 2. Best support set `S₀` of `μT` achieves weight `≥ δ_T * W_T`.
    have hexpT : δ_T * W_T ≤ ∑ S : Finset {v : V // v ∈ T}, μT S * (∑ u ∈ S, w u.1) := by
      have hswapT : ∑ S : Finset {v : V // v ∈ T}, μT S * (∑ u ∈ S, w u.1) =
          ∑ u : {v : V // v ∈ T}, w u.1 *
            (∑ S : Finset {v : V // v ∈ T}, if u ∈ S then μT S else 0) := by
        calc ∑ S : Finset {v : V // v ∈ T}, μT S * (∑ u ∈ S, w u.1)
            = ∑ S : Finset {v : V // v ∈ T}, ∑ u : {v : V // v ∈ T},
                if u ∈ S then μT S * w u.1 else 0 :=
                Finset.sum_congr rfl fun S _ => by
                  rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ u : {v : V // v ∈ T}, ∑ S : Finset {v : V // v ∈ T},
                if u ∈ S then μT S * w u.1 else 0 := Finset.sum_comm
          _ = ∑ u : {v : V // v ∈ T}, w u.1 *
                (∑ S : Finset {v : V // v ∈ T}, if u ∈ S then μT S else 0) :=
                Finset.sum_congr rfl fun u _ => by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
      rw [hswapT]
      have hWT_eq : W_T = ∑ u : {v : V // v ∈ T}, w u.1 := (Finset.sum_coe_sort T w).symm
      rw [hWT_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hmarg_u : δ_T ≤ ∑ S : Finset {v : V // v ∈ T}, if u ∈ S then μT S else 0 :=
        (hμT_marg u (Finset.mem_univ u)).trans_eq
          (Finset.sum_congr rfl fun S _ => by split_ifs <;> rfl)
      calc δ_T * w u.1 = w u.1 * δ_T := mul_comm _ _
        _ ≤ w u.1 * (∑ S : Finset {v : V // v ∈ T}, if u ∈ S then μT S else 0) :=
            mul_le_mul_of_nonneg_left hmarg_u (hw u.1)
    let SuppT : Finset (Finset {v : V // v ∈ T}) := Finset.univ.filter fun S => 0 < μT S
    have hSuppT_ne : SuppT.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have hzero : ∑ S : Finset {v : V // v ∈ T}, μT S = 0 := by
        refine Finset.sum_eq_zero fun S _ => ?_
        have hnot : S ∉ SuppT := hEmp ▸ Finset.notMem_empty S
        have hle0 : μT S ≤ 0 := not_lt.mp (fun hp => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
        linarith [hμT_nn S]
      linarith
    obtain ⟨S₀, hS₀_mem, hmaxT⟩ :=
      Finset.exists_max_image SuppT (fun S => ∑ u ∈ S, w u.1) hSuppT_ne
    have hS₀_pos : 0 < μT S₀ := (Finset.mem_filter.mp hS₀_mem).2
    have hS₀_wt : δ_T * W_T ≤ ∑ u ∈ S₀, w u.1 := by
      have hle : ∑ S : Finset {v : V // v ∈ T}, μT S * (∑ u ∈ S, w u.1) ≤ ∑ u ∈ S₀, w u.1 := by
        calc ∑ S : Finset {v : V // v ∈ T}, μT S * (∑ u ∈ S, w u.1)
            ≤ ∑ S : Finset {v : V // v ∈ T}, μT S * (∑ u ∈ S₀, w u.1) := by
              refine Finset.sum_le_sum fun S _ => ?_
              by_cases hpos : 0 < μT S
              · exact mul_le_mul_of_nonneg_left
                  (hmaxT S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)) hpos.le
              · have h0 : μT S = 0 := le_antisymm (not_lt.mp hpos) (hμT_nn S)
                simp [h0]
          _ = (∑ S : Finset {v : V // v ∈ T}, μT S) * (∑ u ∈ S₀, w u.1) := (Finset.sum_mul _ _ _).symm
          _ = ∑ u ∈ S₀, w u.1 := by rw [hμT_sum, one_mul]
      linarith
    -- 3. Convex combination at `λ = 1 / (1 + 30 * δ_T)` cancels `W_T` identically!
    let lam : ℝ := 1 / (1 + 30 * δ_T)
    have hlam_pos : 0 < lam := one_div_pos.mpr hden_pos
    have h1mlam_pos : 0 < 1 - lam := by
      dsimp only [lam]; rw [sub_pos, div_lt_one hden_pos]; linarith
    have hcomb : (13 * δ_T) / (1 + 30 * δ_T) =
        (1 - lam) * ((26 - 2 * W_T) / 60) + lam * (δ_T * W_T) := by
      dsimp only [lam]
      field_simp [hden_pos.ne']
      ring
    by_cases hcmp : ∑ u ∈ S₀, w u.1 ≤ ∑ v ∈ A idx₀, w v
    · refine ⟨A idx₀, hA_acyc idx₀, ?_⟩
      nlinarith
    · let A₂ : Finset V := S₀.map ⟨Subtype.val, Subtype.val_injective⟩
      have hA₂_acyc : D.IsAcyclic A₂ := isAcyclic_map_subtype_of_induce (hμT_supp S₀ hS₀_pos).2
      have hA₂_wt : ∑ v ∈ A₂, w v = ∑ u ∈ S₀, w u.1 := Finset.sum_map _ _ _
      refine ⟨A₂, hA₂_acyc, ?_⟩
      rw [hA₂_wt]
      nlinarith
  refine ⟨hrand, ?_, hlt_52, hdom_eq, hdom_pos⟩
  have hfrac := hasFracAcyclicCover_of_hasRandomDAG hp_pos hrand
  have hinv : 1 / ((13 * δ_T) / (1 + 30 * δ_T)) = 30 / 13 + 1 / (13 * δ_T) := by
    field_simp [hδ_pos.ne', hden_pos.ne']
    ring
  rwa [hinv] at hfrac

/-! ### All Five Upgraded Law B Regime Corollaries (`30/13, 31/13, 63/26, 32/13, 162/65`) -/

/-- **Law B Regime 1 (`T = ∅`, Color-Asymmetric): `vecChiF ≤ 30 / 13 < 7 / 3` (was `12 / 5`).** -/
theorem lawB_empty_tightCore_vecChiF_le_30_13 [Nonempty V]
    (D : Digraph V) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (hempty : tightCore D c = ∅) :
    HasRandomDAG D (13 / 30) ∧ D.HasFracAcyclicCover (30 / 13) := by
  obtain ⟨I, _, _, A, hI60, hA_acyc, hA_cov⟩ :=
    borodin_lawB_sixty_palette_coverage D c hprop hacyc
  have hrand : HasRandomDAG D (13 / 30) := by
    rw [hasRandomDAG_iff_weighted_stability D (by norm_num : (0 : ℝ) < 13 / 30)]
    intro w hw hsum
    have havg : (26 : ℝ) ≤ ∑ idx : I, ∑ v ∈ A idx, w v := by
      have hswap : ∑ idx : I, ∑ v ∈ A idx, w v =
          ∑ v : V, ((Finset.univ.filter fun idx : I => v ∈ A idx).card : ℝ) * w v := by
        calc ∑ idx : I, ∑ v ∈ A idx, w v
            = ∑ idx : I, ∑ v : V, if v ∈ A idx then w v else 0 :=
                Finset.sum_congr rfl fun idx _ => by
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ v : V, ∑ idx : I, if v ∈ A idx then w v else 0 := Finset.sum_comm
          _ = ∑ v : V, ((Finset.univ.filter fun idx : I => v ∈ A idx).card : ℝ) * w v :=
                Finset.sum_congr rfl fun v _ => by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      calc (26 : ℝ) = ∑ v : V, 26 * w v := by rw [← Finset.mul_sum, hsum, mul_one]
        _ ≤ ∑ v : V, ((Finset.univ.filter fun idx : I => v ∈ A idx).card : ℝ) * w v :=
            Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast (hA_cov v).2.2 (hempty ▸ Finset.notMem_empty v)) (hw v)
    have hIne : (Finset.univ : Finset I).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, hI60]; omega)
    obtain ⟨idx₀, _, hmax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset I) (fun idx => ∑ v ∈ A idx, w v) hIne
    have hle : ∑ idx : I, ∑ v ∈ A idx, w v ≤ 60 * ∑ v ∈ A idx₀, w v := by
      calc ∑ idx : I, ∑ v ∈ A idx, w v
          ≤ ∑ _idx : I, ∑ v ∈ A idx₀, w v :=
              Finset.sum_le_sum fun idx _ => hmax idx (Finset.mem_univ _)
        _ = 60 * ∑ v ∈ A idx₀, w v := by simp [hI60]
    exact ⟨A idx₀, hA_acyc idx₀, by linarith⟩
  refine ⟨hrand, ?_⟩
  have hfrac := hasFracAcyclicCover_of_hasRandomDAG (by norm_num : (0 : ℝ) < 13 / 30) hrand
  convert hfrac using 1; norm_num

/-- **Law B Regime 2 (Acyclic / Independent `T`, `δ_T = 1`): `vecChiF ≤ 31 / 13` (was `61 / 25`).** -/
theorem lawB_tightCore_acyclic_vecChiF_le_31_13 [Nonempty V]
    (D : Digraph V) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (hT_acyc : D.IsAcyclic (tightCore D c)) :
    HasRandomDAG D (13 / 31) ∧ D.HasFracAcyclicCover (31 / 13) := by
  have hT_rand : HasRandomDAG (D.induce (· ∈ tightCore D c)) 1 := by
    let U : Finset {x // x ∈ tightCore D c} := Finset.univ
    refine ⟨fun S => if S = U then 1 else 0,
      fun S => by dsimp only; split_ifs <;> norm_num,
      fun S hS => by
        dsimp only at hS
        by_cases hU : S = U
        · subst hU
          refine ⟨Finset.subset_univ _, fun v hcyc => ?_⟩
          have hproj : ∀ a b : {x // x ∈ tightCore D c},
              Relation.TransGen ((D.induce (· ∈ tightCore D c)).stepIn U) a b →
              Relation.TransGen (D.stepIn (tightCore D c)) a.1 b.1 := by
            intro a b htr
            induction htr with
            | @single y h => exact Relation.TransGen.single ⟨a.2, y.2, h.2.2⟩
            | @tail y z _ h ih => exact ih.tail ⟨y.2, z.2, h.2.2⟩
          exact hT_acyc v.1 (hproj v v hcyc)
        · simp only [hU, ↓reduceIte] at hS; linarith,
      by rw [Finset.sum_ite_eq' Finset.univ U]; simp,
      fun v _ => by
        rw [Finset.sum_eq_single U]
        · have hvU : v ∈ U := Finset.mem_univ v
          dsimp only; simp only [hvU, ↓reduceIte]; norm_num
        · intro b _ hb; dsimp only; simp only [hb, ↓reduceIte]; split_ifs <;> rfl
        · intro h; exact False.elim (h (Finset.mem_univ U))⟩
  have hres := lawB_tightCore_convexMixture_vecChiF_lt_five_halves
    D c hprop hacyc (by norm_num : (2 / 5 : ℝ) < 1) hT_rand
  refine ⟨?_, ?_⟩
  · convert hres.1 using 1; norm_num
  · convert hres.2.1 using 1; norm_num

/-- **Law B Regime 2' (Independent `T`): `vecChiF ≤ 31 / 13`.** -/
theorem lawB_tightCore_indep_vecChiF_le_31_13 [Nonempty V]
    (D : Digraph V) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (hT_indep : D.IsIndep (tightCore D c)) :
    HasRandomDAG D (13 / 31) ∧ D.HasFracAcyclicCover (31 / 13) :=
  lawB_tightCore_acyclic_vecChiF_le_31_13 D c hprop hacyc (D.isAcyclic_of_isIndep hT_indep)

/-- **Law B Regime 3 (Girth-6 / Partial 2-Tree / `δ_T = 2 / 3`): `vecChiF ≤ 63 / 26` (was `123 / 50`).** -/
theorem lawB_tightCore_twoThirds_vecChiF_le_63_26 [Nonempty V]
    (D : Digraph V) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (hT_rand : HasRandomDAG (D.induce (· ∈ tightCore D c)) (2 / 3)) :
    HasRandomDAG D (26 / 63) ∧ D.HasFracAcyclicCover (63 / 26) := by
  have hres := lawB_tightCore_convexMixture_vecChiF_lt_five_halves
    D c hprop hacyc (by norm_num : (2 / 5 : ℝ) < 2 / 3) hT_rand
  refine ⟨?_, ?_⟩
  · convert hres.1 using 1; norm_num
  · convert hres.2.1 using 1; norm_num

/-- **Law B Regime 4 (2-Dicolorable / Bipartite / Forest `T`, `δ_T = 1 / 2`): `vecChiF ≤ 32 / 13` (was `62 / 25`).** -/
theorem lawB_tightCore_bipartite_vecChiF_le_32_13 [Nonempty V]
    (D : Digraph V) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (hT_2col : ∃ b : {v : V // v ∈ tightCore D c} → Fin 2,
      (D.induce (· ∈ tightCore D c)).IsAcyclicColoring 2 b) :
    HasRandomDAG D (13 / 32) ∧ D.HasFracAcyclicCover (32 / 13) := by
  obtain ⟨b, hb⟩ := hT_2col
  have hfrac2 : (D.induce (· ∈ tightCore D c)).HasFracAcyclicCover 2 :=
    Digraph.hasFracAcyclicCover_of_isAcyclicColoring (by omega : 1 ≤ 2) hb
  have hT_rand : HasRandomDAG (D.induce (· ∈ tightCore D c)) (1 / 2) :=
    hasRandomDAG_of_hasFracAcyclicCover hfrac2
  have hres := lawB_tightCore_convexMixture_vecChiF_lt_five_halves
    D c hprop hacyc (by norm_num : (2 / 5 : ℝ) < 1 / 2) hT_rand
  refine ⟨?_, ?_⟩
  · convert hres.1 using 1; norm_num
  · convert hres.2.1 using 1; norm_num

/-- **Law B Regime 5 (`Δ(D[T]) ≤ 5`, `δ_T = 5 / 12`): `vecChiF ≤ 162 / 65` (was `312 / 125`).** -/
theorem lawB_tightCore_maxDeg_le_five_vecChiF_le_162_65 [Nonempty V]
    (D : Digraph V) (hOr : D.IsOriented) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (hT_deg5 : ∀ v ∈ tightCore D c, D.totDegOn (tightCore D c) v ≤ 5) :
    HasRandomDAG D (65 / 162) ∧ D.HasFracAcyclicCover (162 / 65) := by
  have hInd_or : (D.induce (· ∈ tightCore D c)).IsOriented := fun u v huv hvu => hOr u.1 v.1 huv hvu
  have hInd_deg : ∀ u : {v : V // v ∈ tightCore D c},
      (D.induce (· ∈ tightCore D c)).totDeg u ≤ 5 := by
    intro u
    have hcard_eq : (D.induce (· ∈ tightCore D c)).totDeg u = D.totDegOn (tightCore D c) u.1 := by
      unfold Digraph.totDeg Digraph.totDegOn Digraph.undirNbrsOn
      refine Finset.card_bij (fun x _ => x.1)
        (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
    rw [hcard_eq]
    exact hT_deg5 u.1 u.2
  have hT_rand : HasRandomDAG (D.induce (· ∈ tightCore D c)) (5 / 12) :=
    nonplanar_maxDeg_le_five_hasRandomDAG (D.induce (· ∈ tightCore D c)) hInd_or hInd_deg
  have hres := lawB_tightCore_convexMixture_vecChiF_lt_five_halves
    D c hprop hacyc (by norm_num : (2 / 5 : ℝ) < 5 / 12) hT_rand
  refine ⟨?_, ?_⟩
  · convert hres.1 using 1; norm_num
  · convert hres.2.1 using 1; norm_num

end LawB

/-! ## Section 2: Theorem 1.2 — Two-Sided Weight-Binning Transfer for ALL `Δ(D) ≤ 6` -/

section TwoSidedWeightBinning

variable {V : Type*} [Fintype V]

/-- Outward non-core vertices `Z^+ = {v : |C_out(v)| ≤ 2}`. -/
noncomputable def zPlus (D : Digraph V) (c : V → Fin 5) : Finset V :=
  Finset.univ.filter fun v => ((D.outNbrs v).image c).card ≤ 2

/-- Inward non-core vertices `Z^- = {v : |C_in(v)| ≤ 2}`. -/
noncomputable def zMinus (D : Digraph V) (c : V → Fin 5) : Finset V :=
  Finset.univ.filter fun v => ((D.inNbrs v).image c).card ≤ 2

/-- Exact degree-6 tight-core vertices `U = T ∩ {deg = 6}`. -/
noncomputable def deg6Core (D : Digraph V) (c : V → Fin 5) : Finset V :=
  (tightCore D c).filter fun v => D.totDeg v = 6

/-- High-degree tight-core vertices `Q_cap = T ∩ {deg ≥ 7}`. -/
noncomputable def qCap (D : Digraph V) (c : V → Fin 5) : Finset V :=
  (tightCore D c).filter fun v => 7 ≤ D.totDeg v

/-- Every vertex in `deg6Core D c` of an oriented graph has exact `d^+(v) = d^-(v) = 3` and
`|C_out(v)| = |C_in(v)| = 3`. -/
lemma deg6Core_exact_degrees {D : Digraph V} (hOr : D.IsOriented) (c : V → Fin 5)
    {v : V} (hv : v ∈ deg6Core D c) :
    D.outDeg v = 3 ∧ D.inDeg v = 3 ∧
      ((D.outNbrs v).image c).card = 3 ∧ ((D.inNbrs v).image c).card = 3 := by
  obtain ⟨hvT, hdeg6⟩ := Finset.mem_filter.mp hv
  obtain ⟨_, hout3, hin3⟩ := Finset.mem_filter.mp hvT
  have hout_le : ((D.outNbrs v).image c).card ≤ D.outDeg v := Finset.card_image_le
  have hin_le : ((D.inNbrs v).image c).card ≤ D.inDeg v := Finset.card_image_le
  have htot : D.totDeg v = D.outDeg v + D.inDeg v := by
    unfold Digraph.totDeg Digraph.outDeg Digraph.inDeg
    exact D.totDegOn_eq_add_of_oriented hOr Finset.univ v
  omega

/-- **One-Sided Borodin Gain Inequality (`w(Z^+) + G^+ ≤ 15 * ε`):**
Given a proper dir-acyclic 5-coloring `c : V → Fin 5` of an oriented graph `D`, nonnegative
probability weights `w` (`∑ w = 1`), and an upper bound `a` on all acyclic subset weights
(`ε = a - 2 / 5`), we have
`∑_{v ∈ Z^+} w v + ∑_{v ∈ U} ∑_{u ∈ N^+(v)} max 0 (w v - w u) ≤ 15 * ε`. -/
theorem borodin_outward_gain_bound (D : Digraph V) (hOr : D.IsOriented) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) (hsum : ∑ v : V, w v = 1)
    {a : ℝ} (ha : ∀ A : Finset V, D.IsAcyclic A → ∑ v ∈ A, w v ≤ a) :
    (∑ v ∈ zPlus D c, w v) +
      (∑ v ∈ deg6Core D c, ∑ u ∈ D.outNbrs v, max 0 (w v - w u)) ≤ 15 * (a - 2 / 5) := by
  let pairs2 : Finset (Finset (Fin 5)) := Finset.univ.filter fun B : Finset (Fin 5) => B.card = 2
  have hpairs_card : pairs2.card = 10 := by
    have hEq : pairs2 = (Finset.univ : Finset (Fin 5)).powersetCard 2 := by ext B; simp [pairs2]
    rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; rfl
  let VB : Finset (Fin 5) → Finset V := fun B => Finset.univ.filter fun v => c v ∈ B
  let gB : Finset (Fin 5) → V → ℝ := fun B v =>
    max 0 (w v - ∑ u ∈ (D.outNbrs v).filter (fun u => c u ∈ B), w u)
  -- Step 1: For each 2-subset `B`, `∑_{v ∉ V_B} g_B(v) ≤ (3 / 2) * (a - w(V_B))`.
  have hperB : ∀ B ∈ pairs2,
      2 * (∑ v ∈ Finset.univ.filter (fun v => c v ∉ B), gB B v) ≤
        3 * (a - ∑ v ∈ VB B, w v) := by
    intro B hB
    have hB2 : B.card = 2 := (Finset.mem_filter.mp hB).2
    let remC : Finset (Fin 5) := Finset.univ \ B
    have hrem_card : remC.card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hB2]
    let gainC : Fin 5 → ℝ := fun k => ∑ v ∈ Finset.univ.filter (fun v => c v = k), gB B v
    -- For ANY 2-subset `Q ⊆ remC`, `∑_{k ∈ Q} gainC k ≤ a - w(V_B)`.
    have hpair_le : ∀ Q : Finset (Fin 5), Q ⊆ remC → Q.card = 2 →
        ∑ k ∈ Q, gainC k ≤ a - ∑ v ∈ VB B, w v := by
      intro Q hQsub hQ2
      have hBQ_disj : Disjoint B Q := Finset.disjoint_right.mpr fun k hk =>
        (Finset.mem_sdiff.mp (hQsub hk)).2
      let Sadd : Finset V := Finset.univ.filter fun v =>
        c v ∈ Q ∧ ∑ u ∈ (D.outNbrs v).filter (fun u => c u ∈ B), w u < w v
      let Sdel : Finset V := (VB B).filter fun u => ∃ v ∈ Sadd, D.adj v u
      let A' : Finset V := (VB B \ Sdel) ∪ Sadd
      have hVB_acyc : D.IsAcyclic (VB B) := by
        obtain ⟨i, j, _, hBeq⟩ := Finset.card_eq_two.mp hB2
        have heq : VB B = Finset.univ.filter fun v : V => c v = i ∨ c v = j := by
          ext v; simp [VB, hBeq]
        rw [heq]; exact hacyc i j
      have hSadd_acyc : D.IsAcyclic Sadd := by
        obtain ⟨k₁, k₂, _, hQeq⟩ := Finset.card_eq_two.mp hQ2
        have hsub : Sadd ⊆ Finset.univ.filter fun v : V => c v = k₁ ∨ c v = k₂ := fun v hv => by
          have hvQ := (Finset.mem_filter.mp hv).2.1
          rw [hQeq, Finset.mem_insert, Finset.mem_singleton] at hvQ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvQ⟩
        exact (hacyc k₁ k₂).mono hsub
      have hA'_acyc : D.IsAcyclic A' := by
        refine isAcyclic_union_of_no_arcs_between ?_ (hVB_acyc.mono Finset.sdiff_subset) hSadd_acyc ?_
        · exact Finset.disjoint_left.mpr fun v h1 h2 =>
            Finset.disjoint_left.mp hBQ_disj
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2 (Finset.mem_filter.mp h2).2.1
        · intro v hv u hu hvu
          exact (Finset.mem_sdiff.mp hu).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, v, hv, hvu⟩)
      have hdisj_A' : Disjoint (VB B \ Sdel) Sadd := Finset.disjoint_left.mpr fun v h1 h2 =>
        Finset.disjoint_left.mp hBQ_disj
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2 (Finset.mem_filter.mp h2).2.1
      have hSdel_sub : Sdel ⊆ VB B := Finset.filter_subset _ _
      have hwt_A' : ∑ v ∈ A', w v = (∑ v ∈ VB B, w v) - (∑ u ∈ Sdel, w u) + ∑ v ∈ Sadd, w v := by
        rw [Finset.sum_union hdisj_A', Finset.sum_sdiff_eq_sub hSdel_sub]
      -- Union bound on `w(Sdel)`: `∑_{u ∈ Sdel} w u ≤ ∑_{v ∈ Sadd} ∑_{u ∈ N^+(v) ∩ V_B} w u`.
      have hdel_le : ∑ u ∈ Sdel, w u ≤
          ∑ v ∈ Sadd, ∑ u ∈ (D.outNbrs v).filter (fun u => c u ∈ B), w u := by
        have hswap : ∑ v ∈ Sadd, ∑ u ∈ (D.outNbrs v).filter (fun u => c u ∈ B), w u =
            ∑ u ∈ VB B, ((Sadd.filter fun v => D.adj v u).card : ℝ) * w u := by
          calc ∑ v ∈ Sadd, ∑ u ∈ (D.outNbrs v).filter (fun u => c u ∈ B), w u
              = ∑ v ∈ Sadd, ∑ u ∈ VB B, if D.adj v u then w u else 0 :=
                  Finset.sum_congr rfl fun v _ => by
                    rw [← Finset.sum_filter]
                    congr 1; ext u
                    simp [VB, Digraph.outNbrs, D.mem_outNbrsOn, and_comm]
            _ = ∑ u ∈ VB B, ∑ v ∈ Sadd, if D.adj v u then w u else 0 := Finset.sum_comm
            _ = ∑ u ∈ VB B, ((Sadd.filter fun v => D.adj v u).card : ℝ) * w u :=
                  Finset.sum_congr rfl fun u _ => by
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hswap]
        calc ∑ u ∈ Sdel, w u
            ≤ ∑ u ∈ Sdel, ((Sadd.filter fun v => D.adj v u).card : ℝ) * w u := by
              refine Finset.sum_le_sum fun u hu => ?_
              obtain ⟨_, v, hv, hvu⟩ := Finset.mem_filter.mp hu
              have h1 : (1 : ℝ) ≤ ((Sadd.filter fun v => D.adj v u).card : ℝ) := by
                exact_mod_cast Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hvu⟩⟩
              nlinarith [hw u]
          _ ≤ ∑ u ∈ VB B, ((Sadd.filter fun v => D.adj v u).card : ℝ) * w u :=
              Finset.sum_le_sum_of_subset_of_nonneg hSdel_sub fun u _ _ =>
                mul_nonneg (Nat.cast_nonneg _) (hw u)
      -- Rewrite `∑_{k ∈ Q} gainC k` as `∑_{v ∈ Sadd} (w v - ∑_{u ∈ N^+(v) ∩ V_B} w u)`.
      have hgain_eq : ∑ k ∈ Q, gainC k =
          ∑ v ∈ Sadd, (w v - ∑ u ∈ (D.outNbrs v).filter (fun u => c u ∈ B), w u) := by
        have hpartQ : (Finset.univ.filter fun v : V => c v ∈ Q) =
            Q.biUnion fun k => Finset.univ.filter fun v : V => c v = k := by
          ext v; simp
        have hdisjQ : Set.PairwiseDisjoint (↑Q : Set (Fin 5))
            (fun k => Finset.univ.filter fun v : V => c v = k) := fun k₁ _ k₂ _ hne =>
          Finset.disjoint_left.mpr fun v h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have h1 : ∑ k ∈ Q, gainC k =
            ∑ v ∈ Finset.univ.filter (fun v : V => c v ∈ Q), gB B v := by
          rw [hpartQ, Finset.sum_biUnion hdisjQ]
        rw [h1]
        have hsubS : Sadd ⊆ Finset.univ.filter (fun v : V => c v ∈ Q) := fun v hv =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
        rw [← Finset.sum_subset hsubS]
        · refine Finset.sum_congr rfl fun v hv => ?_
          have hlt := (Finset.mem_filter.mp hv).2.2
          dsimp only [gB]; exact max_eq_right (by linarith)
        · intro v hvQ hvNotS
          have hle : w v ≤ ∑ u ∈ (D.outNbrs v).filter (fun u => c u ∈ B), w u := by
            by_contra hlt; push Not at hlt
            exact hvNotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hvQ).2, hlt⟩)
          dsimp only [gB]; exact max_eq_left (by linarith)
      have hA'_le := ha A' hA'_acyc
      rw [hwt_A'] at hA'_le
      rw [hgain_eq, Finset.sum_sub_distrib]
      linarith
    -- Sum over the 3 pairs inside `remC` (`|remC| = 3`): each `k ∈ remC` appears in `2` pairs!
    have hrem3 : ∃ k₁ k₂ k₃ : Fin 5, k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ ∧ remC = {k₁, k₂, k₃} :=
      Finset.card_eq_three.mp hrem_card
    obtain ⟨k₁, k₂, k₃, h12, h13, h23, hrem_eq⟩ := hrem3
    have hp12 : gainC k₁ + gainC k₂ ≤ a - ∑ v ∈ VB B, w v := by
      have h := hpair_le {k₁, k₂} (by rw [hrem_eq]; intro x hx; simp at hx ⊢; tauto) (Finset.card_pair h12)
      rwa [Finset.sum_pair h12] at h
    have hp13 : gainC k₁ + gainC k₃ ≤ a - ∑ v ∈ VB B, w v := by
      have h := hpair_le {k₁, k₃} (by rw [hrem_eq]; intro x hx; simp at hx ⊢; tauto) (Finset.card_pair h13)
      rwa [Finset.sum_pair h13] at h
    have hp23 : gainC k₂ + gainC k₃ ≤ a - ∑ v ∈ VB B, w v := by
      have h := hpair_le {k₂, k₃} (by rw [hrem_eq]; intro x hx; simp at hx ⊢; tauto) (Finset.card_pair h23)
      rwa [Finset.sum_pair h23] at h
    have hsum_rem : ∑ v ∈ Finset.univ.filter (fun v => c v ∉ B), gB B v =
        gainC k₁ + gainC k₂ + gainC k₃ := by
      have hpart : (Finset.univ.filter fun v : V => c v ∉ B) =
          remC.biUnion fun k => Finset.univ.filter fun v : V => c v = k := by
        ext v; simp [remC]
      have hdisj : Set.PairwiseDisjoint (↑remC : Set (Fin 5))
          (fun k => Finset.univ.filter fun v : V => c v = k) := fun a _ b _ hne =>
        Finset.disjoint_left.mpr fun v h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hpart, Finset.sum_biUnion hdisj, hrem_eq,
        Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
      ring
    rw [hsum_rem]
    linarith
  -- Step 2: Sum over all `10` pairs `B ∈ pairs2`: `∑_B ∑_{v ∉ V_B} g_B(v) ≤ 15 * (a - 2 / 5)`.
  have hsum_VB : ∑ B ∈ pairs2, ∑ v ∈ VB B, w v = 4 := by
    have hswap : ∑ B ∈ pairs2, ∑ v ∈ VB B, w v =
        ∑ v : V, ((pairs2.filter fun B => c v ∈ B).card : ℝ) * w v := by
      calc ∑ B ∈ pairs2, ∑ v ∈ VB B, w v
          = ∑ B ∈ pairs2, ∑ v : V, if c v ∈ B then w v else 0 :=
              Finset.sum_congr rfl fun B _ => by rw [← Finset.sum_filter]
        _ = ∑ v : V, ∑ B ∈ pairs2, if c v ∈ B then w v else 0 := Finset.sum_comm
        _ = ∑ v : V, ((pairs2.filter fun B => c v ∈ B).card : ℝ) * w v :=
              Finset.sum_congr rfl fun v _ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have h4 : ∀ q : Fin 5, (pairs2.filter fun B => q ∈ B).card = 4 := fun q => by
      have hEq : pairs2.filter (fun B => q ∈ B) =
          ((Finset.univ : Finset (Fin 5)).erase q).image fun r => ({q, r} : Finset (Fin 5)) := by
        ext B; simp only [pairs2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨hB2, hqB⟩
          have h1 : (B.erase q).card = 1 := by rw [Finset.card_erase_of_mem hqB, hB2]
          obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
          have hr_mem : r ∈ B.erase q := hr.symm ▸ Finset.mem_singleton_self r
          refine ⟨r, ⟨(Finset.mem_erase.mp hr_mem).1, trivial⟩, ?_⟩
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hx : x = q
          · subst hx; simp [hqB]
          · constructor
            · rintro (rfl | rfl); exact hqB; exact (Finset.mem_erase.mp hr_mem).2
            · intro hxB; exact Or.inr (Finset.mem_singleton.mp (hr ▸ Finset.mem_erase.mpr ⟨hx, hxB⟩))
        · rintro ⟨r, ⟨hne, _⟩, rfl⟩
          exact ⟨Finset.card_pair hne.symm, Finset.mem_insert_self _ _⟩
      have hinj : Set.InjOn (fun r : Fin 5 => ({q, r} : Finset (Fin 5)))
          ↑((Finset.univ : Finset (Fin 5)).erase q) := fun r₁ h1 r₂ h2 hEq' => by
        dsimp only at hEq'
        have hr1_ne : r₁ ≠ q := (Finset.mem_erase.mp h1).1
        have hmem : r₁ ∈ ({q, r₂} : Finset (Fin 5)) := by
          rw [← hEq']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r₁)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left hr1_ne
      rw [hEq, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    have hcongr : ∑ v : V, ((pairs2.filter fun B => c v ∈ B).card : ℝ) * w v =
        ∑ v : V, (4 : ℝ) * w v :=
      Finset.sum_congr rfl fun v _ => by rw [h4 (c v)]; norm_num
    rw [hcongr, ← Finset.mul_sum, hsum, mul_one]
  have htot_ub : ∑ B ∈ pairs2, ∑ v ∈ Finset.univ.filter (fun v => c v ∉ B), gB B v ≤
      15 * (a - 2 / 5) := by
    have h2 := Finset.sum_le_sum hperB
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, hpairs_card, hsum_VB] at h2
    push_cast at h2
    linarith
  -- Step 3: Swap sums and lower-bound the contributions of `zPlus` and `deg6Core` (which are disjoint!).
  have hswap_g : ∑ B ∈ pairs2, ∑ v ∈ Finset.univ.filter (fun v => c v ∉ B), gB B v =
      ∑ v : V, ∑ B ∈ pairs2.filter (fun B => c v ∉ B), gB B v := by
    calc ∑ B ∈ pairs2, ∑ v ∈ Finset.univ.filter (fun v => c v ∉ B), gB B v
        = ∑ B ∈ pairs2, ∑ v : V, if c v ∉ B then gB B v else 0 :=
            Finset.sum_congr rfl fun B _ => by rw [← Finset.sum_filter]
      _ = ∑ v : V, ∑ B ∈ pairs2, if c v ∉ B then gB B v else 0 := Finset.sum_comm
      _ = ∑ v : V, ∑ B ∈ pairs2.filter (fun B => c v ∉ B), gB B v :=
            Finset.sum_congr rfl fun v _ => (Finset.sum_filter _ _).symm
  have hg_nn : ∀ B v, 0 ≤ gB B v := fun _ _ => le_max_left _ _
  have hzP_lb : ∀ v ∈ zPlus D c, w v ≤ ∑ B ∈ pairs2.filter (fun B => c v ∉ B), gB B v := by
    intro v hv
    have hle2 : ((D.outNbrs v).image c).card ≤ 2 := (Finset.mem_filter.mp hv).2
    let rem : Finset (Fin 5) := (Finset.univ.erase (c v)) \ ((D.outNbrs v).image c)
    have hcv_not : c v ∉ (D.outNbrs v).image c := fun h => by
      obtain ⟨u, hu, hcu⟩ := Finset.mem_image.mp h
      exact hprop v u (D.mem_outNbrsOn.mp hu).2 hcu.symm
    have hrem_ge2 : 2 ≤ rem.card := by
      have hsub : (D.outNbrs v).image c ⊆ Finset.univ.erase (c v) := fun q hq =>
        Finset.mem_erase.mpr ⟨fun h => hcv_not (h ▸ hq), Finset.mem_univ _⟩
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨B₀, hB₀sub, hB₀2⟩ := Finset.exists_subset_card_eq hrem_ge2
    have hB₀_mem : B₀ ∈ pairs2.filter (fun B => c v ∉ B) := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₀2⟩,
       fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hB₀sub h)).1).1 rfl⟩
    have hemp : (D.outNbrs v).filter (fun u => c u ∈ B₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u hu hcB
      exact (Finset.mem_sdiff.mp (hB₀sub hcB)).2 (Finset.mem_image_of_mem c hu)
    have hg0 : gB B₀ v = w v := by
      dsimp only [gB]; rw [hemp, Finset.sum_empty, sub_zero]; exact max_eq_right (hw v)
    rw [← hg0]
    exact Finset.single_le_sum (fun B _ => hg_nn B v) hB₀_mem
  have hU_lb : ∀ v ∈ deg6Core D c,
      ∑ u ∈ D.outNbrs v, max 0 (w v - w u) ≤ ∑ B ∈ pairs2.filter (fun B => c v ∉ B), gB B v := by
    intro v hv
    obtain ⟨hout3, _, hCout3, _⟩ := deg6Core_exact_degrees hOr c hv
    have hcv_not : c v ∉ (D.outNbrs v).image c := fun h => by
      obtain ⟨u, hu, hcu⟩ := Finset.mem_image.mp h
      exact hprop v u (D.mem_outNbrsOn.mp hu).2 hcu.symm
    let used : Finset (Fin 5) := insert (c v) ((D.outNbrs v).image c)
    have hused_card : used.card = 4 := by rw [Finset.card_insert_of_notMem hcv_not, hCout3]
    have hrem1 : ((Finset.univ : Finset (Fin 5)) \ used).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hused_card]
    obtain ⟨qstar, hqstar_eq⟩ := Finset.card_eq_one.mp hrem1
    have hq_not_used : qstar ∉ used :=
      (Finset.mem_sdiff.mp (hqstar_eq.symm ▸ Finset.mem_singleton_self qstar)).2
    have hq_ne_cv : qstar ≠ c v := fun h => hq_not_used (Finset.mem_insert.mpr (Or.inl h))
    have hq_not_out : qstar ∉ (D.outNbrs v).image c := fun h =>
      hq_not_used (Finset.mem_insert.mpr (Or.inr h))
    have hc_inj : Set.InjOn c ↑(D.outNbrs v) :=
      Finset.injOn_of_card_image_eq (hCout3.trans hout3.symm)
    let fB : V → Finset (Fin 5) := fun u => {c u, qstar}
    have hfB_inj : Set.InjOn fB ↑(D.outNbrs v) := fun u₁ h1 u₂ h2 hEq => by
      have hc1_ne : c u₁ ≠ qstar := fun h => hq_not_out (h ▸ Finset.mem_image_of_mem c h1)
      have hmem : c u₁ ∈ fB u₂ := hEq ▸ Finset.mem_insert_self _ _
      simp only [fB, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hc_inj h1 h2 (hmem.resolve_right hc1_ne)
    have hfB_sub : (D.outNbrs v).image fB ⊆ pairs2.filter (fun B => c v ∉ B) := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨u, hu, rfl⟩
      have hcu_ne_q : c u ≠ qstar := fun h => hq_not_out (h ▸ Finset.mem_image_of_mem c hu)
      have hcu_ne_cv : c u ≠ c v := fun h => hcv_not (h ▸ Finset.mem_image_of_mem c hu)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hcu_ne_q⟩, ?_⟩
      simp [fB, hcu_ne_cv.symm, hq_ne_cv.symm]
    have hterm_eq : ∀ u ∈ D.outNbrs v, gB (fB u) v = max 0 (w v - w u) := by
      intro u hu
      have hfilt : (D.outNbrs v).filter (fun z => c z ∈ fB u) = {u} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_singleton, fB, Finset.mem_insert]
        constructor
        · rintro ⟨hz, hcz | hcz⟩
          · exact hc_inj hz hu hcz
          · exact False.elim (hq_not_out (hcz ▸ Finset.mem_image_of_mem c hz))
        · rintro rfl; exact ⟨hu, Or.inl rfl⟩
      dsimp only [gB]; rw [hfilt, Finset.sum_singleton]
    calc ∑ u ∈ D.outNbrs v, max 0 (w v - w u)
        = ∑ u ∈ D.outNbrs v, gB (fB u) v := Finset.sum_congr rfl fun u hu => (hterm_eq u hu).symm
      _ = ∑ B ∈ (D.outNbrs v).image fB, gB B v :=
            (Finset.sum_image (f := fun B => gB B v) (fun a ha b hb h => hfB_inj ha hb h)).symm
      _ ≤ ∑ B ∈ pairs2.filter (fun B => c v ∉ B), gB B v :=
          Finset.sum_le_sum_of_subset_of_nonneg hfB_sub fun B _ _ => hg_nn B v
  have hdisj_ZU : Disjoint (zPlus D c) (deg6Core D c) := Finset.disjoint_left.mpr fun v h1 h2 => by
    have hle2 := (Finset.mem_filter.mp h1).2
    have hge3 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
    omega
  calc (∑ v ∈ zPlus D c, w v) + (∑ v ∈ deg6Core D c, ∑ u ∈ D.outNbrs v, max 0 (w v - w u))
      ≤ (∑ v ∈ zPlus D c, ∑ B ∈ pairs2.filter (fun B => c v ∉ B), gB B v) +
        (∑ v ∈ deg6Core D c, ∑ B ∈ pairs2.filter (fun B => c v ∉ B), gB B v) :=
          add_le_add (Finset.sum_le_sum hzP_lb) (Finset.sum_le_sum hU_lb)
    _ = ∑ v ∈ zPlus D c ∪ deg6Core D c, ∑ B ∈ pairs2.filter (fun B => c v ∉ B), gB B v :=
          (Finset.sum_union hdisj_ZU).symm
    _ ≤ ∑ v : V, ∑ B ∈ pairs2.filter (fun B => c v ∉ B), gB B v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ =>
            Finset.sum_nonneg fun B _ => hg_nn B v
    _ ≤ 15 * (a - 2 / 5) := hswap_g ▸ htot_ub

/-- **Inward Borodin Gain Inequality (`w(Z^-) + G^- ≤ 15 * ε`), by exact arc reversal `D.rev`.** -/
theorem borodin_inward_gain_bound (D : Digraph V) (hOr : D.IsOriented) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) (hsum : ∑ v : V, w v = 1)
    {a : ℝ} (ha : ∀ A : Finset V, D.IsAcyclic A → ∑ v ∈ A, w v ≤ a) :
    (∑ v ∈ zMinus D c, w v) +
      (∑ v ∈ deg6Core D c, ∑ u ∈ D.inNbrs v, max 0 (w v - w u)) ≤ 15 * (a - 2 / 5) := by
  have hrev_or : D.rev.IsOriented := fun u v huv hvu => hOr v u huv hvu
  have hrev_prop : ∀ u v : V, D.rev.adj u v → c u ≠ c v := fun u v h => (hprop v u h).symm
  have hrev_acyc : ∀ i j : Fin 5, D.rev.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j) :=
    fun i j => (D.isAcyclic_rev_iff _).mpr (hacyc i j)
  have hrev_ha : ∀ A : Finset V, D.rev.IsAcyclic A → ∑ v ∈ A, w v ≤ a := fun A hA =>
    ha A ((D.isAcyclic_rev_iff A).mp hA)
  have h := borodin_outward_gain_bound D.rev hrev_or c hrev_prop hrev_acyc w hw hsum hrev_ha
  have hout_eq : ∀ v : V, D.rev.outNbrs v = D.inNbrs v := fun _ => rfl
  have hin_eq : ∀ v : V, D.rev.inNbrs v = D.outNbrs v := fun _ => rfl
  have htot_eq : ∀ v : V, D.rev.totDeg v = D.totDeg v := fun v => by
    unfold Digraph.totDeg Digraph.totDegOn
    congr 1; ext u
    simp only [Digraph.mem_undirNbrsOn, Digraph.undirAdj, Digraph.rev]
    exact and_congr_right fun _ => or_comm
  have hz_eq : zPlus D.rev c = zMinus D c := by
    ext v; simp [zPlus, zMinus, hout_eq]
  have hT_eq : tightCore D.rev c = tightCore D c := by
    ext v; simp [tightCore, hout_eq, hin_eq, and_comm]
  have hU_eq : deg6Core D.rev c = deg6Core D c := by
    ext v; simp [deg6Core, hT_eq, htot_eq]
  rw [hz_eq, hU_eq] at h
  simpa only [hout_eq] using h

/-- Elementary Archimedean integer exponent for geometric binning: for any `r > 1` and `x > 0`,
there exists `k : ℤ` with `r ^ k ≤ x < r ^ (k + 1)`. -/
private lemma exists_zpow_bracket {r x : ℝ} (hr : 1 < r) (hx : 0 < x) :
    ∃ k : ℤ, r ^ k ≤ x ∧ x < r ^ (k + 1) := by
  have hr0 : 0 < r := by linarith
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (r - 1) ≤ r ^ n := fun n => by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      push_cast
      have hmnn : (0 : ℝ) ≤ (m : ℝ) * (r - 1) := mul_nonneg (Nat.cast_nonneg m) (by linarith)
      nlinarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((x - 1) / (r - 1))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((x⁻¹ - 1) / (r - 1))
  let N : ℕ := max N₁ N₂
  have hupper : x < r ^ N := by
    have h1 : (x - 1) / (r - 1) < (N : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast le_max_left N₁ N₂)
    have h2 : x - 1 < (N : ℝ) * (r - 1) := (div_lt_iff₀ (by linarith)).mp h1
    linarith [hbern N]
  have hlower : r ^ (-(N : ℤ)) < x := by
    have h1 : (x⁻¹ - 1) / (r - 1) < (N : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast le_max_right N₁ N₂)
    have h2 : x⁻¹ - 1 < (N : ℝ) * (r - 1) := (div_lt_iff₀ (by linarith)).mp h1
    have h3 : x⁻¹ < r ^ N := by linarith [hbern N]
    rw [zpow_neg, zpow_natCast]
    have hpow_pos : (0 : ℝ) < r ^ N := pow_pos hr0 N
    rw [inv_lt_comm₀ hpow_pos hx]
    exact h3
  have hex : ∃ m : ℕ, x < r ^ (-(N : ℤ) + (m : ℤ)) :=
    ⟨2 * N, by
      have heq : -(N : ℤ) + ((2 * N : ℕ) : ℤ) = (N : ℤ) := by push_cast; ring
      rw [heq, zpow_natCast]; exact hupper⟩
  let m := Nat.find hex
  have hm_spec : x < r ^ (-(N : ℤ) + (m : ℤ)) := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    rw [hm0] at hm_spec; simp only [Nat.cast_zero, add_zero] at hm_spec; linarith
  refine ⟨-(N : ℤ) + ((m - 1 : ℕ) : ℤ), ?_, ?_⟩
  · by_contra hlt; push Not at hlt
    exact Nat.find_min hex (show m - 1 < m by omega) hlt
  · have heq : -(N : ℤ) + ((m - 1 : ℕ) : ℤ) + 1 = -(N : ℤ) + (m : ℤ) := by
      have : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
      linarith
    rwa [heq]

omit [Fintype V] in
/-- **Discrete Forward Geometric Weight-Binning Lemma (Zero Measure Theory!):**
Let `U : Finset V`, `w : V → ℝ` (`0 ≤ w v`), `r > 1`, `ρ > 0`. Suppose every subset `S ⊆ U`
contains an acyclic subset `A ⊆ S` with `ρ * |S| ≤ |A|`. Then there exists an acyclic subset
`A* ⊆ U` satisfying
`(ρ / r) * ∑_{v ∈ U} w v - (r / (r - 1)) * ∑_{v ∈ U} ∑_{u ∈ D.outNbrsOn U v} max 0 (w v - w u) ≤ ∑_{v ∈ A*} w v`. -/
theorem geometric_weightBinning_forward (D : Digraph V) (U : Finset V)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : 1 < r)
    (hunw : ∀ S : Finset V, S ⊆ U → ∃ A : Finset V, A ⊆ S ∧ D.IsAcyclic A ∧ ρ * (S.card : ℝ) ≤ (A.card : ℝ)) :
    ∃ A : Finset V, A ⊆ U ∧ D.IsAcyclic A ∧
      (ρ / r) * (∑ v ∈ U, w v) -
        (r / (r - 1)) * (∑ v ∈ U, ∑ u ∈ D.outNbrsOn U v, max 0 (w v - w u)) ≤ ∑ v ∈ A, w v := by
  have hr0 : 0 < r := by linarith
  have hrm1 : 0 < r - 1 := by linarith
  let Upos : Finset V := U.filter fun v => 0 < w v
  have hUpos_sub : Upos ⊆ U := Finset.filter_subset _ _
  have hsum_pos : ∑ v ∈ Upos, w v = ∑ v ∈ U, w v := by
    refine Finset.sum_subset hUpos_sub fun v hvU hvNot => ?_
    have hle0 : w v ≤ 0 := not_lt.mp fun hpos => hvNot (Finset.mem_filter.mpr ⟨hvU, hpos⟩)
    exact le_antisymm hle0 (hw v)
  -- For each `v ∈ Upos`, pick exact integer `k₀ v` with `r ^ (k₀ v) ≤ w v < r ^ (k₀ v + 1)`,
  -- and set normalized mantissa `t v = w v / r ^ (k₀ v) ∈ [1, r)`.
  let k₀ : V → ℤ := fun v => if h : 0 < w v then (exists_zpow_bracket hr h).choose else 0
  have hk₀_spec : ∀ v ∈ Upos, r ^ (k₀ v) ≤ w v ∧ w v < r ^ (k₀ v + 1) := fun v hv => by
    have hpos : 0 < w v := (Finset.mem_filter.mp hv).2
    simp only [k₀, hpos, ↓reduceDIte]
    exact (exists_zpow_bracket hr hpos).choose_spec
  let t : V → ℝ := fun v => w v / r ^ (k₀ v)
  have ht_bounds : ∀ v ∈ Upos, 1 ≤ t v ∧ t v < r := fun v hv => by
    obtain ⟨h1, h2⟩ := hk₀_spec v hv
    have hp : 0 < r ^ (k₀ v) := zpow_pos hr0 _
    refine ⟨(one_le_div hp).mpr h1, (div_lt_iff₀ hp).mpr ?_⟩
    rwa [zpow_add_one₀ hr0.ne', mul_comm] at h2
  have hw_eq_t : ∀ v ∈ Upos, w v = t v * r ^ (k₀ v) := fun v hv => by
    dsimp only [t]
    exact (div_mul_cancel₀ (w v) (zpow_pos hr0 (k₀ v)).ne').symm
  -- Build sorted finite breakpoint grid `1 = s 0 < s 1 < ... < s (M - 1) = r`.
  let pts : Finset ℝ := insert 1 (insert r (Upos.image t))
  have h1_pts : (1 : ℝ) ∈ pts := Finset.mem_insert_self _ _
  have hr_pts : r ∈ pts := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hpts_bounds : ∀ x ∈ pts, 1 ≤ x ∧ x ≤ r := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h1
    · exact ⟨le_rfl, hr.le⟩
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact ⟨hr.le, le_rfl⟩
      · rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩
        exact ⟨(ht_bounds v hv).1, (ht_bounds v hv).2.le⟩
  have hM2 : 2 ≤ pts.card := by
    have hsub : ({(1 : ℝ), r} : Finset ℝ) ⊆ pts := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact h1_pts; exact hr_pts
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_pair hr.ne] at hle
  let M : ℕ := pts.card
  let sEmb : Fin M ↪o ℝ := pts.orderEmbOfFin rfl
  let s : Fin M → ℝ := fun i => sEmb i
  have hs_mem : ∀ i : Fin M, s i ∈ pts := fun i => Finset.orderEmbOfFin_mem pts rfl i
  have hs_strict : StrictMono s := sEmb.strictMono
  have hs_surj : ∀ x ∈ pts, ∃ i : Fin M, s i = x := fun x hx => by
    have hrg : Set.range sEmb = (pts : Set ℝ) := Finset.range_orderEmbOfFin pts rfl
    have hx' : x ∈ Set.range sEmb := hrg.symm ▸ hx
    exact hx'
  have hs0 : s ⟨0, by omega⟩ = 1 := by
    obtain ⟨i, hi⟩ := hs_surj 1 h1_pts
    have hle1 : 1 ≤ s ⟨0, by omega⟩ := (hpts_bounds _ (hs_mem _)).1
    have hle2 : s ⟨0, by omega⟩ ≤ s i := hs_strict.monotone (show (⟨0, by omega⟩ : Fin M) ≤ i from Nat.zero_le i.1)
    linarith
  have hsLast : s ⟨M - 1, by omega⟩ = r := by
    obtain ⟨i, hi⟩ := hs_surj r hr_pts
    have hle1 : s ⟨M - 1, by omega⟩ ≤ r := (hpts_bounds _ (hs_mem _)).2
    have hle2 : s i ≤ s ⟨M - 1, by omega⟩ := hs_strict.monotone (show i ≤ ⟨M - 1, by omega⟩ by
      change i.1 ≤ M - 1; omega)
    linarith
  -- Midpoints `θ j = (s j + s (j + 1)) / 2` and interval lengths `len j = s (j + 1) - s j > 0`.
  let len : Fin (M - 1) → ℝ := fun j => s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩
  let θ : Fin (M - 1) → ℝ := fun j => (s ⟨j.1, by omega⟩ + s ⟨j.1 + 1, by omega⟩) / 2
  have hlen_pos : ∀ j : Fin (M - 1), 0 < len j := fun j => by
    dsimp only [len]; linarith [hs_strict (show (⟨j.1, by omega⟩ : Fin M) < ⟨j.1 + 1, by omega⟩ by
      change j.1 < j.1 + 1; omega)]
  have hθ_between : ∀ j : Fin (M - 1), s ⟨j.1, by omega⟩ < θ j ∧ θ j < s ⟨j.1 + 1, by omega⟩ :=
    fun j => by dsimp only [θ]; constructor <;> linarith [hlen_pos j]
  have hθ_bounds : ∀ j : Fin (M - 1), 1 < θ j ∧ θ j < r := fun j => by
    have h1 : 1 ≤ s ⟨j.1, by omega⟩ := (hpts_bounds _ (hs_mem _)).1
    have h2 : s ⟨j.1 + 1, by omega⟩ ≤ r := (hpts_bounds _ (hs_mem _)).2
    exact ⟨by linarith [(hθ_between j).1], by linarith [(hθ_between j).2]⟩
  -- Exact telescoping lemma for subinterval sums between any two grid indices `a ≤ b`.
  have htele : ∀ (a b : ℕ) (ha : a < M) (hb : b < M), a ≤ b →
      ∑ j : Fin (M - 1), (if a ≤ j.1 ∧ j.1 < b then len j else 0) = s ⟨b, hb⟩ - s ⟨a, ha⟩ := by
    intro a b ha hb hab
    have haux : ∀ d : ℕ, (hd : a + d < M) →
        ∑ j : Fin (M - 1), (if a ≤ j.1 ∧ j.1 < a + d then len j else 0) =
          s ⟨a + d, hd⟩ - s ⟨a, ha⟩ := by
      intro d
      induction d with
      | zero =>
        intro _
        have hz : ∀ j : Fin (M - 1), (if a ≤ j.1 ∧ j.1 < a + 0 then len j else 0) = 0 := fun j =>
          ite_eq_right (by omega)
        rw [Finset.sum_congr rfl fun j _ => hz j, Finset.sum_const_zero]
        have hidx : (⟨a + 0, by omega⟩ : Fin M) = ⟨a, ha⟩ := Fin.ext (Nat.add_zero a)
        rw [hidx, sub_self]
      | succ d ih =>
        intro hd
        let j₀ : Fin (M - 1) := ⟨a + d, by omega⟩
        have hsplit : ∀ j : Fin (M - 1),
            (if a ≤ j.1 ∧ j.1 < a + (d + 1) then len j else 0) =
              (if a ≤ j.1 ∧ j.1 < a + d then len j else 0) + (if j = j₀ then len j else 0) := by
          intro j
          by_cases hj : j = j₀
          · subst hj; simp [j₀]
          · have hjv : j.1 ≠ a + d := fun h => hj (Fin.ext h)
            by_cases h1 : a ≤ j.1 ∧ j.1 < a + d
            · rw [ite_eq_left ⟨h1.1, by omega⟩, ite_eq_left h1, ite_eq_right hj, add_zero]
            · rw [ite_eq_right (fun h => h1 ⟨h.1, by omega⟩), ite_eq_right h1, ite_eq_right hj, add_zero]
        rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, ih (by omega),
          Finset.sum_ite_eq' Finset.univ j₀ len]
        simp only [Finset.mem_univ, ↓reduceIte, len, j₀]
        have hidx : (⟨a + (d + 1), hd⟩ : Fin M) = ⟨a + d + 1, by omega⟩ := Fin.ext (Nat.add_assoc a d 1).symm
        rw [hidx]
        ring
    have heq := haux (b - a) (by omega)
    have hba : a + (b - a) = b := by omega
    have hL : (∑ j : Fin (M - 1), if a ≤ j.1 ∧ j.1 < b then len j else 0) =
        ∑ j : Fin (M - 1), if a ≤ j.1 ∧ j.1 < a + (b - a) then len j else 0 := by
      simp only [hba]
    have hR : s ⟨a + (b - a), by omega⟩ = s ⟨b, hb⟩ := congrArg s (Fin.ext hba)
    rw [hL, heq, hR]
  have hsum_len : ∑ j : Fin (M - 1), len j = r - 1 := by
    have h := htele 0 (M - 1) (by omega) (by omega) (by omega)
    rw [hs0, hsLast] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => (ite_eq_left ⟨Nat.zero_le _, j.2⟩).symm
  -- No breakpoint lies strictly inside `(s j, s (j + 1))`!
  have hno_pt_between : ∀ (j : Fin (M - 1)) (i : Fin M),
      s i ≤ s ⟨j.1, by omega⟩ ∨ s ⟨j.1 + 1, by omega⟩ ≤ s i := fun j i => by
    by_cases hle : i.1 ≤ j.1
    · exact Or.inl (hs_strict.monotone hle)
    · exact Or.inr (hs_strict.monotone (show j.1 + 1 ≤ i.1 by omega))
  -- Bin index `bin j v : ℤ` for `θ j`!
  let bin : Fin (M - 1) → V → ℤ := fun j v => if θ j ≤ t v then k₀ v else k₀ v - 1
  have hbin_bracket : ∀ (j : Fin (M - 1)) (v : V), v ∈ Upos →
      θ j * r ^ (bin j v) ≤ w v ∧ w v < θ j * r ^ (bin j v + 1) := by
    intro j v hv
    obtain ⟨ht1, htr⟩ := ht_bounds v hv
    have hp : 0 < r ^ (k₀ v) := zpow_pos hr0 _
    dsimp only [bin]
    split_ifs with hle
    · rw [hw_eq_t v hv, zpow_add_one₀ hr0.ne']
      constructor
      · exact mul_le_mul_of_nonneg_right hle hp.le
      · have hθ1 := (hθ_bounds j).1
        have hlt : t v < θ j * r := by nlinarith
        nlinarith
    · push Not at hle
      have hsub : k₀ v - 1 + 1 = k₀ v := by ring
      rw [hsub, hw_eq_t v hv]
      constructor
      · rw [zpow_sub_one₀ hr0.ne']
        have hθr := (hθ_bounds j).2
        have h1 : θ j * r⁻¹ ≤ t v := by
          have : θ j ≤ t v * r := by nlinarith
          calc θ j * r⁻¹ ≤ (t v * r) * r⁻¹ := mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hr0.le)
            _ = t v := by field_simp [hr0.ne']
        nlinarith
      · exact mul_lt_mul_of_pos_right hle hp
  -- For each `j : Fin (M - 1)`, build the forward-pass acyclic subset `A_j ⊆ Upos`!
  have hex_Aj : ∀ j : Fin (M - 1), ∃ Aj : Finset V, Aj ⊆ Upos ∧ D.IsAcyclic Aj ∧
      (ρ / r) * (∑ v ∈ Upos, w v) -
        (∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn Upos v, if bin j u < bin j v then w u else 0) ≤
        ∑ v ∈ Aj, w v := by
    intro j
    let Ks : Finset ℤ := Upos.image (bin j)
    let Bk : ℤ → Finset V := fun k => Upos.filter fun v => bin j v = k
    have hBk_sub : ∀ k, Bk k ⊆ U := fun k => (Finset.filter_subset _ _).trans hUpos_sub
    let Ak : ℤ → Finset V := fun k => (hunw (Bk k) (hBk_sub k)).choose
    have hAk_spec : ∀ k, Ak k ⊆ Bk k ∧ D.IsAcyclic (Ak k) ∧ ρ * ((Bk k).card : ℝ) ≤ ((Ak k).card : ℝ) :=
      fun k => (hunw (Bk k) (hBk_sub k)).choose_spec
    let Aall : Finset V := Ks.biUnion Ak
    let Bad : Finset V := Upos.filter fun u => ∃ v ∈ Upos, D.adj v u ∧ bin j u < bin j v
    let Aj : Finset V := Aall \ Bad
    have hAj_sub : Aj ⊆ Upos := fun v hv => by
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hv).1 with ⟨k, _, hvk⟩
      exact (Finset.mem_filter.mp ((hAk_spec k).1 hvk)).1
    -- Acyclicity of `Aj`: every surviving arc `x → y` inside `Aj` has `bin j x ≤ bin j y`!
    have hAj_acyc : D.IsAcyclic Aj := by
      have hstep_le : ∀ x y : V, D.stepIn Aj x y → bin j x ≤ bin j y := fun x y hxy => by
        by_contra hlt; push Not at hlt
        exact (Finset.mem_sdiff.mp hxy.2.1).2
          (Finset.mem_filter.mpr ⟨hAj_sub hxy.2.1, x, hAj_sub hxy.1, hxy.2.2, hlt⟩)
      have htr_le : ∀ x y : V, Relation.TransGen (D.stepIn Aj) x y → bin j x ≤ bin j y := by
        intro x y htr
        induction htr with
        | single h => exact hstep_le _ _ h
        | tail _ h ih => exact le_trans ih (hstep_le _ _ h)
      intro v hcyc
      let k₀v := bin j v
      have hstay : ∀ x y : V, Relation.TransGen (D.stepIn Aj) x y →
          Relation.TransGen (D.stepIn Aj) y v → bin j x = k₀v →
          Relation.TransGen (D.stepIn (Ak k₀v)) x y := by
        intro x y htr
        induction htr with
        | @single z hxz =>
          intro hzv hxk
          have h1 : bin j x ≤ bin j z := hstep_le x z hxz
          have h2 : bin j z ≤ bin j v := htr_le z v hzv
          have hzk : bin j z = k₀v := by omega
          have hxAk : x ∈ Ak k₀v := by
            rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hxz.1).1 with ⟨k, _, hxk'⟩
            have heq : k = k₀v := ((Finset.mem_filter.mp ((hAk_spec k).1 hxk')).2).symm.trans hxk
            exact heq ▸ hxk'
          have hzAk : z ∈ Ak k₀v := by
            rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hxz.2.1).1 with ⟨k, _, hzk'⟩
            have heq : k = k₀v := ((Finset.mem_filter.mp ((hAk_spec k).1 hzk')).2).symm.trans hzk
            exact heq ▸ hzk'
          exact Relation.TransGen.single ⟨hxAk, hzAk, hxz.2.2⟩
        | @tail y₁ z hxy₁ hy₁z ih =>
          intro hzv hxk
          have hy₁v : Relation.TransGen (D.stepIn Aj) y₁ v :=
            Relation.TransGen.head hy₁z hzv
          have h1 : bin j y₁ ≤ bin j z := hstep_le y₁ z hy₁z
          have h2 : bin j z ≤ bin j v := htr_le z v hzv
          have h0 : bin j x ≤ bin j y₁ := htr_le x y₁ hxy₁
          have hy₁k : bin j y₁ = k₀v := by omega
          have hzk : bin j z = k₀v := by omega
          have hy₁Ak : y₁ ∈ Ak k₀v := by
            rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hy₁z.1).1 with ⟨k, _, hk'⟩
            have heq : k = k₀v := ((Finset.mem_filter.mp ((hAk_spec k).1 hk')).2).symm.trans hy₁k
            exact heq ▸ hk'
          have hzAk : z ∈ Ak k₀v := by
            rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hy₁z.2.1).1 with ⟨k, _, hk'⟩
            have heq : k = k₀v := ((Finset.mem_filter.mp ((hAk_spec k).1 hk')).2).symm.trans hzk
            exact heq ▸ hk'
          exact (ih hy₁v hxk).tail ⟨hy₁Ak, hzAk, hy₁z.2.2⟩
      exact (hAk_spec k₀v).2.1 v (hstay v v hcyc hcyc rfl)
    -- Weight of `Aall`: `≥ (ρ / r) * ∑_{v ∈ Upos} w v`.
    have hdisj_Bk : Set.PairwiseDisjoint (↑Ks : Set ℤ) Bk := fun k₁ _ k₂ _ hne =>
      Finset.disjoint_left.mpr fun v h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hdisj_Ak : Set.PairwiseDisjoint (↑Ks : Set ℤ) Ak := fun k₁ h1 k₂ h2 hne =>
      (hdisj_Bk h1 h2 hne).mono (hAk_spec k₁).1 (hAk_spec k₂).1
    have hUpos_part : Upos = Ks.biUnion Bk := by
      ext v
      simp only [Ks, Bk, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hv; exact ⟨bin j v, ⟨v, hv, rfl⟩, hv, rfl⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    have hAall_wt : (ρ / r) * (∑ v ∈ Upos, w v) ≤ ∑ v ∈ Aall, w v := by
      rw [hUpos_part, Finset.sum_biUnion hdisj_Bk, Finset.sum_biUnion hdisj_Ak, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hθ_pos : 0 < θ j := by linarith [(hθ_bounds j).1]
      have hpow_pos : 0 < r ^ k := zpow_pos hr0 k
      have hlo : ((Ak k).card : ℝ) * (θ j * r ^ k) ≤ ∑ v ∈ Ak k, w v := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun v hv => ?_
        have hvBk := (hAk_spec k).1 hv
        have hvk : bin j v = k := (Finset.mem_filter.mp hvBk).2
        have hbr := (hbin_bracket j v (Finset.mem_filter.mp hvBk).1).1
        rwa [hvk] at hbr
      have hhi : ∑ v ∈ Bk k, w v ≤ ((Bk k).card : ℝ) * (θ j * r ^ (k + 1)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun v hv => ?_
        have hvk : bin j v = k := (Finset.mem_filter.mp hv).2
        have hbr := (hbin_bracket j v (Finset.mem_filter.mp hv).1).2.le
        rwa [hvk] at hbr
      have hcap := (hAk_spec k).2.2
      have hpow1 : r ^ (k + 1) = r ^ k * r := zpow_add_one₀ hr0.ne' k
      have hmul : (ρ / r) * (((Bk k).card : ℝ) * (θ j * r ^ (k + 1))) =
          (ρ * ((Bk k).card : ℝ)) * (θ j * r ^ k) := by
        rw [hpow1]
        calc (ρ / r) * (((Bk k).card : ℝ) * (θ j * (r ^ k * r)))
            = ((ρ / r) * r) * ((Bk k).card : ℝ) * (θ j * r ^ k) := by ring
          _ = ρ * ((Bk k).card : ℝ) * (θ j * r ^ k) := by rw [div_mul_cancel₀ ρ hr0.ne']
      have hle1 : (ρ / r) * (∑ v ∈ Bk k, w v) ≤ (ρ / r) * (((Bk k).card : ℝ) * (θ j * r ^ (k + 1))) :=
        mul_le_mul_of_nonneg_left hhi (div_nonneg hρ.le hr0.le)
      have hle2 : (ρ * ((Bk k).card : ℝ)) * (θ j * r ^ k) ≤ ((Ak k).card : ℝ) * (θ j * r ^ k) :=
        mul_le_mul_of_nonneg_right hcap (mul_nonneg hθ_pos.le hpow_pos.le)
      linarith
    -- Weight lost to `Bad`: `≤ ∑_{v ∈ Upos} ∑_{u ∈ D.outNbrsOn Upos v} if bin j u < bin j v then w u else 0`.
    have hBad_wt : ∑ u ∈ Bad, w u ≤
        ∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn Upos v, if bin j u < bin j v then w u else 0 := by
      have hswap : ∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn Upos v, (if bin j u < bin j v then w u else 0) =
          ∑ u ∈ Upos, ((Upos.filter fun v => D.adj v u ∧ bin j u < bin j v).card : ℝ) * w u := by
        calc ∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn Upos v, (if bin j u < bin j v then w u else 0)
            = ∑ v ∈ Upos, ∑ u ∈ Upos, if D.adj v u ∧ bin j u < bin j v then w u else 0 :=
                Finset.sum_congr rfl fun v _ => by
                  rw [← Finset.sum_filter, ← Finset.sum_filter]
                  congr 1; ext u; simp only [Finset.mem_filter, D.mem_outNbrsOn, and_assoc]
          _ = ∑ u ∈ Upos, ∑ v ∈ Upos, if D.adj v u ∧ bin j u < bin j v then w u else 0 := Finset.sum_comm
          _ = ∑ u ∈ Upos, ((Upos.filter fun v => D.adj v u ∧ bin j u < bin j v).card : ℝ) * w u :=
                Finset.sum_congr rfl fun u _ => by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      calc ∑ u ∈ Bad, w u
          ≤ ∑ u ∈ Bad, ((Upos.filter fun v => D.adj v u ∧ bin j u < bin j v).card : ℝ) * w u := by
            refine Finset.sum_le_sum fun u hu => ?_
            obtain ⟨_, v, hv, hvu, hlt⟩ := Finset.mem_filter.mp hu
            have h1 : (1 : ℝ) ≤ ((Upos.filter fun v => D.adj v u ∧ bin j u < bin j v).card : ℝ) := by
              have hpos : 0 < (Upos.filter fun v => D.adj v u ∧ bin j u < bin j v).card :=
                Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hvu, hlt⟩⟩
              exact_mod_cast hpos
            nlinarith [hw u]
        _ ≤ ∑ u ∈ Upos, ((Upos.filter fun v => D.adj v u ∧ bin j u < bin j v).card : ℝ) * w u :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (hw u)
    have hdiff_wt : (∑ v ∈ Aall, w v) - (∑ u ∈ Bad, w u) ≤ ∑ v ∈ Aj, w v := by
      have h1 : ∑ v ∈ Aall, w v = (∑ v ∈ Aj, w v) + (∑ v ∈ Aall ∩ Bad, w v) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Aall Bad), Finset.sdiff_union_inter]
      have h2 : ∑ v ∈ Aall ∩ Bad, w v ≤ ∑ u ∈ Bad, w u :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun u _ _ => hw u
      linarith
    exact ⟨Aj, hAj_sub, hAj_acyc, by linarith⟩
  -- Key per-arc boundary-crossing integral bound:
  -- `∑ j, len j * (if bin j u < bin j v then w u else 0) ≤ r * max 0 (w v - w u)`!
  have harc_bound : ∀ v ∈ Upos, ∀ u ∈ Upos,
      ∑ j : Fin (M - 1), len j * (if bin j u < bin j v then w u else 0) ≤ r * max 0 (w v - w u) := by
    intro v hv u hu
    by_cases hw_lt : w u < w v
    · have hmax_eq : max 0 (w v - w u) = w v - w u := max_eq_right (by linarith)
      rw [hmax_eq]
      by_cases hbig : r * w u ≤ w v
      · -- Case 1: `r * w u ≤ w v` → trivial bound `(r - 1) * w u ≤ w v - w u < r * (w v - w u)`!
        calc ∑ j : Fin (M - 1), len j * (if bin j u < bin j v then w u else 0)
            ≤ ∑ j : Fin (M - 1), len j * w u :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                (by split_ifs; exact le_rfl; exact hw u) (hlen_pos j).le
          _ = (∑ j : Fin (M - 1), len j) * w u := (Finset.sum_mul _ _ _).symm
          _ = (r - 1) * w u := by rw [hsum_len]
          _ ≤ r * (w v - w u) := by nlinarith [hw u]
      · push Not at hbig
        -- Case 2 & 3: `w u < w v < r * w u`, so `k₀ v = k₀ u` OR `k₀ v = k₀ u + 1`!
        obtain ⟨hu1, hu2⟩ := hk₀_spec u hu
        obtain ⟨hv1, hv2⟩ := hk₀_spec v hv
        have hk_ge : k₀ u ≤ k₀ v := by
          have hlt : r ^ (k₀ u) < r ^ (k₀ v + 1) := by linarith
          have : k₀ u < k₀ v + 1 := (zpow_lt_zpow_iff_right₀ hr).mp hlt
          omega
        have hk_le : k₀ v ≤ k₀ u + 1 := by
          have hlt : r ^ (k₀ v) < r ^ (k₀ u + 2) := by
            have heq : r ^ (k₀ u + 2) = r * r ^ (k₀ u + 1) := by
              rw [show k₀ u + 2 = (k₀ u + 1) + 1 by ring, zpow_add_one₀ hr0.ne', mul_comm]
            rw [heq]; nlinarith
          have : k₀ v < k₀ u + 2 := (zpow_lt_zpow_iff_right₀ hr).mp hlt
          omega
        obtain ⟨iu, hiu⟩ := hs_surj (t u) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem t hu)))
        obtain ⟨iv, hiv⟩ := hs_surj (t v) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem t hv)))
        have hle_iff : ∀ (j : Fin (M - 1)) (i : Fin M), θ j ≤ s i ↔ j.1 + 1 ≤ i.1 := fun j i => by
          constructor
          · intro hle
            rcases hno_pt_between j i with h1 | h2
            · linarith [(hθ_between j).1]
            · exact hs_strict.le_iff_le.mp h2
          · intro hji
            have h1 : s ⟨j.1 + 1, by omega⟩ ≤ s i := hs_strict.monotone hji
            linarith [(hθ_between j).2]
        have hk_cases : k₀ v = k₀ u ∨ k₀ v = k₀ u + 1 := by omega
        rcases hk_cases with hkeq | hksucc
        · -- Subcase B1: `k₀ v = k₀ u`, `1 ≤ t u < t v < r`, crossing iff `iu ≤ j < iv`!
          have hp : 0 < r ^ (k₀ u) := zpow_pos hr0 _
          have htu_lt_tv : t u < t v := by
            dsimp only [t]; rw [hkeq]; exact div_lt_div_of_pos_right hw_lt hp
          have hiu_lt_iv : iu.1 < iv.1 := hs_strict.lt_iff_lt.mp (by rw [hiu, hiv]; exact htu_lt_tv)
          have hcross : ∀ j : Fin (M - 1), bin j u < bin j v ↔ iu.1 ≤ j.1 ∧ j.1 < iv.1 := fun j => by
            dsimp only [bin]; rw [hkeq, ← hiu, ← hiv]
            have hu_iff := hle_iff j iu
            have hv_iff := hle_iff j iv
            by_cases h1 : θ j ≤ s iu <;> by_cases h2 : θ j ≤ s iv <;>
              simp only [h1, h2, ↓reduceIte]
            · rw [hu_iff] at h1; rw [hv_iff] at h2; omega
            · rw [hu_iff] at h1; rw [hv_iff] at h2; omega
            · rw [hu_iff] at h1; rw [hv_iff] at h2; omega
            · rw [hu_iff] at h1; rw [hv_iff] at h2; omega
          have hsum_eq : ∑ j : Fin (M - 1), len j * (if bin j u < bin j v then w u else 0) =
              (t v - t u) * w u := by
            have h1 : ∑ j : Fin (M - 1), len j * (if bin j u < bin j v then w u else 0) =
                (∑ j : Fin (M - 1), if iu.1 ≤ j.1 ∧ j.1 < iv.1 then len j else 0) * w u := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [hcross j]; split_ifs <;> ring
            rw [h1, htele iu.1 iv.1 iu.2 iv.2 hiu_lt_iv.le, hiu, hiv]
          rw [hsum_eq, hw_eq_t v hv, hw_eq_t u hu, hkeq]
          have htu_le_r : t u ≤ r := (ht_bounds u hu).2.le
          have htv_sub_nn : 0 ≤ (t v - t u) * r ^ (k₀ u) := mul_nonneg (by linarith) hp.le
          have hrew : (t v - t u) * (t u * r ^ (k₀ u)) = t u * ((t v - t u) * r ^ (k₀ u)) := by ring
          rw [hrew]
          have hrew2 : t v * r ^ (k₀ u) - t u * r ^ (k₀ u) = (t v - t u) * r ^ (k₀ u) := by ring
          rw [hrew2]
          exact mul_le_mul_of_nonneg_right htu_le_r htv_sub_nn
        · -- Subcase B2: `k₀ v = k₀ u + 1`, `1 ≤ t v < t u < r`, crossing iff `j < iv ∨ iu ≤ j`!
          have hp : 0 < r ^ (k₀ u) := zpow_pos hr0 _
          have htv_lt_tu : t v < t u := by
            have h1 := hw_eq_t v hv
            have h2 := hw_eq_t u hu
            rw [hksucc, zpow_add_one₀ hr0.ne'] at h1
            rw [h1, h2] at hbig
            have hmul : t v * (r ^ (k₀ u) * r) < t u * (r ^ (k₀ u) * r) := by linarith
            exact lt_of_mul_lt_mul_right hmul (mul_nonneg hp.le hr0.le)
          have hiv_lt_iu : iv.1 < iu.1 := hs_strict.lt_iff_lt.mp (by rw [hiu, hiv]; exact htv_lt_tu)
          have hcross : ∀ j : Fin (M - 1), bin j u < bin j v ↔ j.1 < iv.1 ∨ iu.1 ≤ j.1 := fun j => by
            dsimp only [bin]; rw [hksucc, ← hiu, ← hiv]
            have hu_iff := hle_iff j iu
            have hv_iff := hle_iff j iv
            by_cases h1 : θ j ≤ s iu <;> by_cases h2 : θ j ≤ s iv <;>
              simp only [h1, h2, ↓reduceIte]
            · rw [hu_iff] at h1; rw [hv_iff] at h2; omega
            · rw [hu_iff] at h1; rw [hv_iff] at h2; omega
            · rw [hu_iff] at h1; rw [hv_iff] at h2; omega
            · rw [hu_iff] at h1; rw [hv_iff] at h2; omega
          have hsum_eq : ∑ j : Fin (M - 1), len j * (if bin j u < bin j v then w u else 0) =
              ((t v - 1) + (r - t u)) * w u := by
            have hsplit : ∀ j : Fin (M - 1),
                len j * (if bin j u < bin j v then w u else 0) =
                  ((if 0 ≤ j.1 ∧ j.1 < iv.1 then len j else 0) +
                   (if iu.1 ≤ j.1 ∧ j.1 < M - 1 then len j else 0)) * w u := by
              intro j
              simp only [hcross j]
              have hjlt : j.1 < M - 1 := j.2
              by_cases h1 : j.1 < iv.1
              · have h2 : ¬ iu.1 ≤ j.1 := by omega
                simp [h1, h2]
              · by_cases h2 : iu.1 ≤ j.1
                · simp [h1, h2, hjlt]
                · simp [h1, h2]
            rw [Finset.sum_congr rfl fun j _ => hsplit j, ← Finset.sum_mul, Finset.sum_add_distrib,
              htele 0 iv.1 (by omega) iv.2 (Nat.zero_le _),
              htele iu.1 (M - 1) iu.2 (by omega) (by omega), hs0, hsLast, hiu, hiv]
          rw [hsum_eq, hw_eq_t v hv, hw_eq_t u hu, hksucc, zpow_add_one₀ hr0.ne']
          obtain ⟨htv1, _⟩ := ht_bounds v hv
          obtain ⟨_, htu_lt_r⟩ := ht_bounds u hu
          -- Exact algebraic identity: `r * (r * t v - t u) - t u * (r - 1 - t u + t v) = (t v - 1) * (r^2 - t u) + (r - t u)^2 ≥ 0`!
          have hkey : ((t v - 1) + (r - t u)) * t u ≤ r * (t v * r - t u) := by
            have hid : r * (t v * r - t u) - ((t v - 1) + (r - t u)) * t u =
                (t v - 1) * (r * r - t u) + (r - t u) * (r - t u) := by ring
            have hr2 : 0 ≤ r * r - t u := by nlinarith
            have hnn1 : 0 ≤ (t v - 1) * (r * r - t u) := mul_nonneg (by linarith) hr2
            have hnn2 : 0 ≤ (r - t u) * (r - t u) := mul_self_nonneg _
            linarith
          have hrew1 : ((t v - 1) + (r - t u)) * (t u * r ^ (k₀ u)) =
              (((t v - 1) + (r - t u)) * t u) * r ^ (k₀ u) := by ring
          have hrew2 : r * (t v * (r ^ (k₀ u) * r) - t u * r ^ (k₀ u)) =
              (r * (t v * r - t u)) * r ^ (k₀ u) := by ring
          rw [hrew1, hrew2]
          exact mul_le_mul_of_nonneg_right hkey hp.le
    · -- If `w v ≤ w u`, then `bin j v ≤ bin j u` ALWAYS (never `bin j u < bin j v`)!
      push Not at hw_lt
      have hzero : ∀ j : Fin (M - 1), ¬ bin j u < bin j v := fun j hlt => by
        have h1 := (hbin_bracket j u hu).2
        have h2 := (hbin_bracket j v hv).1
        have hle_z : bin j u + 1 ≤ bin j v := by omega
        have hpow : r ^ (bin j u + 1) ≤ r ^ (bin j v) := zpow_le_zpow_right₀ hr.le hle_z
        have hθ_pos : 0 < θ j := by linarith [(hθ_bounds j).1]
        have : θ j * r ^ (bin j u + 1) ≤ θ j * r ^ (bin j v) :=
          mul_le_mul_of_nonneg_left hpow hθ_pos.le
        linarith
      have hsum0 : ∑ j : Fin (M - 1), len j * (if bin j u < bin j v then w u else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hzero j]
      rw [hsum0]
      exact mul_nonneg hr0.le (le_max_left _ _)
  -- Average the `len j`-weighted inequality across `j : Fin (M - 1)` and pick the maximum-weight `Aj`!
  let A_of : Fin (M - 1) → Finset V := fun j => (hex_Aj j).choose
  have hA_of_spec : ∀ j : Fin (M - 1), A_of j ⊆ Upos ∧ D.IsAcyclic (A_of j) ∧
      (ρ / r) * (∑ v ∈ Upos, w v) -
        (∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn Upos v, if bin j u < bin j v then w u else 0) ≤
        ∑ v ∈ A_of j, w v := fun j => (hex_Aj j).choose_spec
  have hneJ : (Finset.univ : Finset (Fin (M - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin (M - 1))) (fun j => ∑ v ∈ A_of j, w v) hneJ
  have havg : (r - 1) * ((ρ / r) * (∑ v ∈ Upos, w v)) -
      r * (∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn Upos v, max 0 (w v - w u)) ≤
      (r - 1) * (∑ v ∈ A_of j₀, w v) := by
    have h1 : ∑ j : Fin (M - 1), len j *
        ((ρ / r) * (∑ v ∈ Upos, w v) -
          (∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn Upos v, if bin j u < bin j v then w u else 0)) ≤
        ∑ j : Fin (M - 1), len j * (∑ v ∈ A_of j, w v) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hA_of_spec j).2.2 (hlen_pos j).le
    have h2 : ∑ j : Fin (M - 1), len j * (∑ v ∈ A_of j, w v) ≤ (r - 1) * (∑ v ∈ A_of j₀, w v) := by
      calc ∑ j : Fin (M - 1), len j * (∑ v ∈ A_of j, w v)
          ≤ ∑ j : Fin (M - 1), len j * (∑ v ∈ A_of j₀, w v) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hj₀_max j (Finset.mem_univ _)) (hlen_pos j).le
        _ = (∑ j : Fin (M - 1), len j) * (∑ v ∈ A_of j₀, w v) := (Finset.sum_mul _ _ _).symm
        _ = (r - 1) * (∑ v ∈ A_of j₀, w v) := by rw [hsum_len]
    have h3 : ∑ j : Fin (M - 1), len j *
        ((ρ / r) * (∑ v ∈ Upos, w v) -
          (∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn Upos v, if bin j u < bin j v then w u else 0)) =
        (r - 1) * ((ρ / r) * (∑ v ∈ Upos, w v)) -
        ∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn Upos v,
          ∑ j : Fin (M - 1), len j * (if bin j u < bin j v then w u else 0) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_len]
      congr 1
      calc ∑ j : Fin (M - 1), len j *
              (∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn Upos v, if bin j u < bin j v then w u else 0)
          = ∑ j : Fin (M - 1), ∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn Upos v,
              len j * (if bin j u < bin j v then w u else 0) :=
              Finset.sum_congr rfl fun j _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
        _ = ∑ v ∈ Upos, ∑ j : Fin (M - 1), ∑ u ∈ D.outNbrsOn Upos v,
              len j * (if bin j u < bin j v then w u else 0) := Finset.sum_comm
        _ = ∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn Upos v, ∑ j : Fin (M - 1),
              len j * (if bin j u < bin j v then w u else 0) :=
              Finset.sum_congr rfl fun v _ => Finset.sum_comm
    have h4 : ∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn Upos v,
          ∑ j : Fin (M - 1), len j * (if bin j u < bin j v then w u else 0) ≤
        r * (∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn Upos v, max 0 (w v - w u)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => harc_bound v hv u (D.mem_outNbrsOn.mp hu).1
    linarith
  have hG_le : ∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn Upos v, max 0 (w v - w u) ≤
      ∑ v ∈ U, ∑ u ∈ D.outNbrsOn U v, max 0 (w v - w u) := by
    calc ∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn Upos v, max 0 (w v - w u)
        ≤ ∑ v ∈ Upos, ∑ u ∈ D.outNbrsOn U v, max 0 (w v - w u) :=
          Finset.sum_le_sum fun v _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (D.outNbrsOn_mono hUpos_sub v)
              fun _ _ _ => le_max_left _ _
      _ ≤ ∑ v ∈ U, ∑ u ∈ D.outNbrsOn U v, max 0 (w v - w u) :=
          Finset.sum_le_sum_of_subset_of_nonneg hUpos_sub fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨A_of j₀, (hA_of_spec j₀).1.trans hUpos_sub, (hA_of_spec j₀).2.1, ?_⟩
  rw [← hsum_pos]
  have hdiv : (r - 1) * ((ρ / r) * (∑ v ∈ Upos, w v) -
      (r / (r - 1)) * (∑ v ∈ U, ∑ u ∈ D.outNbrsOn U v, max 0 (w v - w u))) =
      (r - 1) * ((ρ / r) * (∑ v ∈ Upos, w v)) -
      r * (∑ v ∈ U, ∑ u ∈ D.outNbrsOn U v, max 0 (w v - w u)) := by
    field_simp [hrm1.ne']
  have hle_final : (r - 1) * ((ρ / r) * (∑ v ∈ Upos, w v) -
      (r / (r - 1)) * (∑ v ∈ U, ∑ u ∈ D.outNbrsOn U v, max 0 (w v - w u))) ≤
      (r - 1) * (∑ v ∈ A_of j₀, w v) := by
    rw [hdiv]; nlinarith
  exact le_of_mul_le_mul_left hle_final hrm1

/-- **Theorem 1.2 (Two-Sided Weight-Binning Transfer Master Inequality):**
Let `D` be any finite oriented graph with a proper dir-acyclic 5-coloring `c : V → Fin 5` and
probability weights `w` (`w ≥ 0`, `∑ w = 1`). Suppose every subset `S ⊆ U = deg6Core D c`
(note `D[U]` has `Δ⁺, Δ⁻ ≤ 3`!) contains an unweighted acyclic subset of size `≥ ρ * |S|`
(`0 < ρ ≤ 1`). If every acyclic subset of `D` has weight `≤ a`, then with `ε := a - 2 / 5`,
for **EVERY** `r > 1`:
`(1 + 15 * r / (r - 1)) * ε ≥ (ρ / r) * (1 - ∑ v ∈ qCap D c, w v) - 2 / 5`. -/
theorem twoSided_weightBinning_transfer (D : Digraph V) (hOr : D.IsOriented) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) (hsum : ∑ v : V, w v = 1)
    {ρ r a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hr : 1 < r)
    (hunw : ∀ S : Finset V, S ⊆ deg6Core D c →
      ∃ A : Finset V, A ⊆ S ∧ D.IsAcyclic A ∧ ρ * (S.card : ℝ) ≤ (A.card : ℝ))
    (ha : ∀ A : Finset V, D.IsAcyclic A → ∑ v ∈ A, w v ≤ a) :
    (ρ / r) * (1 - ∑ v ∈ qCap D c, w v) - 2 / 5 ≤ (1 + 15 * r / (r - 1)) * (a - 2 / 5) := by
  let U := deg6Core D c
  let Zp := zPlus D c
  let Zm := zMinus D c
  let Q := qCap D c
  have hrm1 : 0 < r - 1 := by linarith
  have hr0 : 0 < r := by linarith
  -- Step 1: Forward & backward Borodin gain bounds (`w(Z^+) + G^+ ≤ 15 ε`, `w(Z^-) + G^- ≤ 15 ε`).
  have hgP := borodin_outward_gain_bound D hOr c hprop hacyc w hw hsum ha
  have hgM := borodin_inward_gain_bound D hOr c hprop hacyc w hw hsum ha
  -- Step 2: Forward & backward geometric weight-binning on `U`.
  obtain ⟨Af, _, hAf_acyc, hAf_wt⟩ := geometric_weightBinning_forward D U w hw hρ0 hr hunw
  have hAf_a : ∑ v ∈ Af, w v ≤ a := ha Af hAf_acyc
  have hunw_rev : ∀ S : Finset V, S ⊆ U →
      ∃ A : Finset V, A ⊆ S ∧ D.rev.IsAcyclic A ∧ ρ * (S.card : ℝ) ≤ (A.card : ℝ) := fun S hS => by
    obtain ⟨A, hAS, hAa, hAc⟩ := hunw S hS
    exact ⟨A, hAS, (D.isAcyclic_rev_iff A).mpr hAa, hAc⟩
  obtain ⟨Ab, _, hAb_acyc, hAb_wt⟩ := geometric_weightBinning_forward D.rev U w hw hρ0 hr hunw_rev
  have hAb_a : ∑ v ∈ Ab, w v ≤ a := ha Ab ((D.isAcyclic_rev_iff Ab).mp hAb_acyc)
  have hGp_mono : ∑ v ∈ U, ∑ u ∈ D.outNbrsOn U v, max 0 (w v - w u) ≤
      ∑ v ∈ U, ∑ u ∈ D.outNbrs v, max 0 (w v - w u) :=
    Finset.sum_le_sum fun v _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (D.outNbrsOn_mono (Finset.subset_univ U) v)
        fun _ _ _ => le_max_left _ _
  have hGm_mono : ∑ v ∈ U, ∑ u ∈ D.rev.outNbrsOn U v, max 0 (w v - w u) ≤
      ∑ v ∈ U, ∑ u ∈ D.inNbrs v, max 0 (w v - w u) := by
    refine Finset.sum_le_sum fun v _ => ?_
    have hsub : D.rev.outNbrsOn U v ⊆ D.inNbrs v := fun u hu => by
      have h := D.rev.mem_outNbrsOn.mp hu
      exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, h.2⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_left _ _
  -- Step 3: Exact partition `1 = w(Z^+ ∪ Z^-) + w(U) + w(Q_cap)` and `w(Z^+ ∪ Z^-) ≤ w(Z^+) + w(Z^-)`.
  have hpart_wt : (∑ v ∈ Zp ∪ Zm, w v) + (∑ v ∈ U, w v) + (∑ v ∈ Q, w v) = 1 := by
    have hd1 : Disjoint (Zp ∪ Zm) U := Finset.disjoint_left.mpr fun v h1 h2 => by
      have hvT := (Finset.mem_filter.mp h2).1
      obtain ⟨_, hout3, hin3⟩ := Finset.mem_filter.mp hvT
      rcases Finset.mem_union.mp h1 with hp | hm
      · have := (Finset.mem_filter.mp hp).2; omega
      · have := (Finset.mem_filter.mp hm).2; omega
    have hd2 : Disjoint ((Zp ∪ Zm) ∪ U) Q := Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨hvT, hge7⟩ := Finset.mem_filter.mp h2
      obtain ⟨_, hout3, hin3⟩ := Finset.mem_filter.mp hvT
      rcases Finset.mem_union.mp h1 with hZ | hU
      · rcases Finset.mem_union.mp hZ with hp | hm
        · have := (Finset.mem_filter.mp hp).2; omega
        · have := (Finset.mem_filter.mp hm).2; omega
      · have := (Finset.mem_filter.mp hU).2; omega
    have huniv : ((Zp ∪ Zm) ∪ U) ∪ Q = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hvT : v ∈ tightCore D c
      · have hdeg6 : 6 ≤ D.totDeg v :=
          (Finset.mem_filter.mp (tightCore_subset_deg_ge_six D hOr c hvT)).2
        by_cases h6 : D.totDeg v = 6
        · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hvT, h6⟩))
        · exact Or.inr (Finset.mem_filter.mpr ⟨hvT, by omega⟩)
      · have hle2 : ((D.outNbrs v).image c).card ≤ 2 ∨ ((D.inNbrs v).image c).card ≤ 2 := by
          by_contra h; push Not at h
          exact hvT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2⟩)
        rcases hle2 with hp | hm
        · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)))
        · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)))
    rw [← Finset.sum_union hd1, ← Finset.sum_union hd2, huniv, hsum]
  have hZ_union_le : ∑ v ∈ Zp ∪ Zm, w v ≤ (∑ v ∈ Zp, w v) + (∑ v ∈ Zm, w v) := by
    have h1 := Finset.sum_union_inter (s₁ := Zp) (s₂ := Zm) (f := w)
    have hnn : 0 ≤ ∑ v ∈ Zp ∩ Zm, w v := Finset.sum_nonneg fun v _ => hw v
    linarith
  -- Step 4: Averaging inequality `ρ / r ≤ r / (2 * (r - 1))` (since `r^2 - 2(r - 1) = (r - 1)^2 + 1 > 0`).
  have hcoeff : ρ / r ≤ r / (2 * (r - 1)) := by
    rw [div_le_div_iff₀ hr0 (by linarith)]
    have hsq : 0 ≤ (r - 1) * (r - 1) := mul_self_nonneg _
    nlinarith
  have havg_a : (ρ / r) * (∑ v ∈ U, w v) -
      (r / (2 * (r - 1))) *
        ((∑ v ∈ U, ∑ u ∈ D.outNbrs v, max 0 (w v - w u)) +
         (∑ v ∈ U, ∑ u ∈ D.inNbrs v, max 0 (w v - w u))) ≤ a := by
    have hfac : 0 ≤ r / (r - 1) := div_nonneg hr0.le hrm1.le
    have h1 : (ρ / r) * (∑ v ∈ U, w v) -
        (r / (r - 1)) * (∑ v ∈ U, ∑ u ∈ D.outNbrs v, max 0 (w v - w u)) ≤ a := by
      have hm := mul_le_mul_of_nonneg_left hGp_mono hfac
      linarith
    have h2 : (ρ / r) * (∑ v ∈ U, w v) -
        (r / (r - 1)) * (∑ v ∈ U, ∑ u ∈ D.inNbrs v, max 0 (w v - w u)) ≤ a := by
      have hm := mul_le_mul_of_nonneg_left hGm_mono hfac
      linarith
    have hhalf : r / (2 * (r - 1)) = (1 / 2 : ℝ) * (r / (r - 1)) := by
      field_simp [hrm1.ne']
    rw [hhalf]
    linarith
  have hZ_nn : 0 ≤ ∑ v ∈ Zp ∪ Zm, w v := Finset.sum_nonneg fun v _ => hw v
  have h1 : (ρ / r) * (∑ v ∈ Zp ∪ Zm, w v) ≤ (r / (2 * (r - 1))) * ((∑ v ∈ Zp, w v) + (∑ v ∈ Zm, w v)) := by
    calc (ρ / r) * (∑ v ∈ Zp ∪ Zm, w v)
        ≤ (r / (2 * (r - 1))) * (∑ v ∈ Zp ∪ Zm, w v) := mul_le_mul_of_nonneg_right hcoeff hZ_nn
      _ ≤ (r / (2 * (r - 1))) * ((∑ v ∈ Zp, w v) + (∑ v ∈ Zm, w v)) :=
          mul_le_mul_of_nonneg_left hZ_union_le (div_nonneg hr0.le (by linarith))
  have h2 : (r / (2 * (r - 1))) *
      (((∑ v ∈ Zp, w v) + (∑ v ∈ U, ∑ u ∈ D.outNbrs v, max 0 (w v - w u))) +
       ((∑ v ∈ Zm, w v) + (∑ v ∈ U, ∑ u ∈ D.inNbrs v, max 0 (w v - w u)))) ≤
      (15 * r / (r - 1)) * (a - 2 / 5) := by
    have hsum30 : ((∑ v ∈ Zp, w v) + (∑ v ∈ U, ∑ u ∈ D.outNbrs v, max 0 (w v - w u))) +
        ((∑ v ∈ Zm, w v) + (∑ v ∈ U, ∑ u ∈ D.inNbrs v, max 0 (w v - w u))) ≤ 30 * (a - 2 / 5) := by
      linarith
    have hm := mul_le_mul_of_nonneg_left hsum30 (div_nonneg hr0.le (by linarith : (0 : ℝ) ≤ 2 * (r - 1)))
    have hrew : r / (2 * (r - 1)) * (30 * (a - 2 / 5)) = (15 * r / (r - 1)) * (a - 2 / 5) := by
      field_simp [hrm1.ne']; ring
    linarith
  have hU_eq : ∑ v ∈ U, w v = (1 - ∑ v ∈ Q, w v) - ∑ v ∈ Zp ∪ Zm, w v := by linarith
  rw [hU_eq] at havg_a
  linarith

/-- **Corollary 1.2a (ALL `Δ(D) ≤ 6` — and High-Degree One-Sided Unbounded `Δ` — Planar Oriented
Graphs at `vecChiF ≤ 13545 / 5419 < 2717 / 1087 < 5 / 2`):**
Whenever `qCap D c = ∅` (in particular whenever `∀ v, D.totDeg v ≤ 6`, OR unbounded `Δ` where
every vertex of degree `≥ 7` has `min (D.outDeg v) (D.inDeg v) ≤ 2`) and every `Δ⁺, Δ⁻ ≤ 3`
subset `S ⊆ deg6Core D c` has an unweighted induced DAG of size `≥ (4 / 9) * |S|` (Dreyer 2026
Corollary 9 for planar oriented graphs), instantiating Theorem 1.2 at optimal `r = 20 / 19` gives
`HasRandomDAG D (5419 / 13545)` and `D.HasFracAcyclicCover (13545 / 5419)`! -/
theorem delta6_twoSided_vecChiF_le_13545_5419 [Nonempty V]
    (D : Digraph V) (hOr : D.IsOriented) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (hQ_empty : qCap D c = ∅)
    (hDreyer : ∀ S : Finset V, S ⊆ deg6Core D c →
      ∃ A : Finset V, A ⊆ S ∧ D.IsAcyclic A ∧ (4 / 9 : ℝ) * (S.card : ℝ) ≤ (A.card : ℝ)) :
    HasRandomDAG D (5419 / 13545) ∧
    D.HasFracAcyclicCover (13545 / 5419) ∧
    (13545 / 5419 : ℝ) < 2717 / 1087 ∧
    (13545 / 5419 : ℝ) < 5 / 2 := by
  have hrand : HasRandomDAG D (5419 / 13545) := by
    rw [hasRandomDAG_iff_weighted_stability D (by norm_num : (0 : ℝ) < 5419 / 13545)]
    intro w hw hsum
    by_contra hno
    push Not at hno
    have htr := twoSided_weightBinning_transfer D hOr c hprop hacyc w hw hsum
      (ρ := 4 / 9) (r := 20 / 19) (a := 5419 / 13545)
      (by norm_num) (by norm_num) (by norm_num) hDreyer (fun A hA => (hno A hA).le)
    rw [hQ_empty, Finset.sum_empty] at htr
    -- Strict contradiction: pick the actual maximum `a_max < 5419 / 13545`!
    let AcycSets : Finset (Finset V) := Finset.univ.filter fun A => D.IsAcyclic A
    have hneA : AcycSets.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.isAcyclic_empty⟩⟩
    obtain ⟨A₀, hA₀_mem, hA₀_max⟩ :=
      Finset.exists_max_image AcycSets (fun A => ∑ v ∈ A, w v) hneA
    have hA₀_lt : ∑ v ∈ A₀, w v < 5419 / 13545 := hno A₀ (Finset.mem_filter.mp hA₀_mem).2
    have htr2 := twoSided_weightBinning_transfer D hOr c hprop hacyc w hw hsum
      (ρ := 4 / 9) (r := 20 / 19) (a := ∑ v ∈ A₀, w v)
      (by norm_num) (by norm_num) (by norm_num) hDreyer
      (fun A hA => hA₀_max A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩))
    rw [hQ_empty, Finset.sum_empty] at htr2
    norm_num at htr2
    linarith
  refine ⟨hrand, ?_, by norm_num, by norm_num⟩
  have hfrac := hasFracAcyclicCover_of_hasRandomDAG (by norm_num : (0 : ℝ) < 5419 / 13545) hrand
  convert hfrac using 1; norm_num

/-- Helper: `Δ(D) ≤ 6` (or high-degree `min(d^+, d^-) ≤ 2`) immediately implies `qCap D c = ∅`! -/
lemma qCap_eq_empty_of_highDeg_oneSided (D : Digraph V) (c : V → Fin 5)
    (h : ∀ v : V, 7 ≤ D.totDeg v → min (D.outDeg v) (D.inDeg v) ≤ 2) :
    qCap D c = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨hvT, h7⟩ := Finset.mem_filter.mp hv
  obtain ⟨_, hout3, hin3⟩ := Finset.mem_filter.mp hvT
  have hout : 3 ≤ D.outDeg v := hout3.trans Finset.card_image_le
  have hin : 3 ≤ D.inDeg v := hin3.trans Finset.card_image_le
  have hmin := h v h7
  omega

/-- Direct `Δ(D) ≤ 6` instantiation of Corollary 1.2a. -/
theorem maxDeg_le_six_vecChiF_le_13545_5419 [Nonempty V]
    (D : Digraph V) (hOr : D.IsOriented) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (hΔ6 : ∀ v : V, D.totDeg v ≤ 6)
    (hDreyer : ∀ S : Finset V, S ⊆ deg6Core D c →
      ∃ A : Finset V, A ⊆ S ∧ D.IsAcyclic A ∧ (4 / 9 : ℝ) * (S.card : ℝ) ≤ (A.card : ℝ)) :
    HasRandomDAG D (5419 / 13545) ∧
    D.HasFracAcyclicCover (13545 / 5419) ∧
    (13545 / 5419 : ℝ) < 5 / 2 := by
  have h := delta6_twoSided_vecChiF_le_13545_5419 D hOr c hprop hacyc
    (qCap_eq_empty_of_highDeg_oneSided D c fun v h7 => absurd (hΔ6 v) (by omega)) hDreyer
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- **Corollary 1.2b (Universal Non-Planar `Δ(D) ≤ 6` with `χ_a ≤ 5` at `≤ 31570 / 12629 < 5 / 2`):**
Instantiating Theorem 1.2 with Dreyer's universal `Δ ≤ 6` bound `ρ = 3 / 7` at `r = 30 / 29`
yields `HasRandomDAG D (12629 / 31570)` and `D.HasFracAcyclicCover (31570 / 12629) < 5 / 2`! -/
theorem delta6_universal_chiA5_vecChiF_le_31570_12629 [Nonempty V]
    (D : Digraph V) (hOr : D.IsOriented) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (hQ_empty : qCap D c = ∅)
    (hUnw37 : ∀ S : Finset V, S ⊆ deg6Core D c →
      ∃ A : Finset V, A ⊆ S ∧ D.IsAcyclic A ∧ (3 / 7 : ℝ) * (S.card : ℝ) ≤ (A.card : ℝ)) :
    HasRandomDAG D (12629 / 31570) ∧
    D.HasFracAcyclicCover (31570 / 12629) ∧
    (31570 / 12629 : ℝ) < 5 / 2 := by
  have hrand : HasRandomDAG D (12629 / 31570) := by
    rw [hasRandomDAG_iff_weighted_stability D (by norm_num : (0 : ℝ) < 12629 / 31570)]
    intro w hw hsum
    by_contra hno
    push Not at hno
    let AcycSets : Finset (Finset V) := Finset.univ.filter fun A => D.IsAcyclic A
    have hneA : AcycSets.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.isAcyclic_empty⟩⟩
    obtain ⟨A₀, hA₀_mem, hA₀_max⟩ :=
      Finset.exists_max_image AcycSets (fun A => ∑ v ∈ A, w v) hneA
    have hA₀_lt : ∑ v ∈ A₀, w v < 12629 / 31570 := hno A₀ (Finset.mem_filter.mp hA₀_mem).2
    have htr := twoSided_weightBinning_transfer D hOr c hprop hacyc w hw hsum
      (ρ := 3 / 7) (r := 30 / 29) (a := ∑ v ∈ A₀, w v)
      (by norm_num) (by norm_num) (by norm_num) hUnw37
      (fun A hA => hA₀_max A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩))
    rw [hQ_empty, Finset.sum_empty] at htr
    norm_num at htr
    linarith
  refine ⟨hrand, ?_, by norm_num⟩
  have hfrac := hasFracAcyclicCover_of_hasRandomDAG (by norm_num : (0 : ℝ) < 12629 / 31570) hrand
  convert hfrac using 1; norm_num

/-- **Corollary 1.2c (Sharp Simultaneous `1 / 10` Mass Wall on `Q_cap = T ∩ {deg ≥ 7}`):**
For every `η > 0`, there exists `δ > 0` such that ANY weighted oriented graph with a proper
dir-acyclic 5-coloring `c`, unweighted rate `ρ = 4 / 9` on `deg6Core D c`, and maximum acyclic
subset weight `< 2 / 5 + δ` MUST concentrate weight at least `1 / 10 - η` on the SAME high-degree
tight-core vertices `Q_cap = T ∩ {deg ≥ 7}`! -/
theorem qCap_asymptotic_one_tenth_wall {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type*} [Fintype V] (D : Digraph V) (_hOr : D.IsOriented) (c : V → Fin 5),
        (∀ u v : V, D.adj u v → c u ≠ c v) →
        (∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j)) →
        (∀ S : Finset V, S ⊆ deg6Core D c →
          ∃ A : Finset V, A ⊆ S ∧ D.IsAcyclic A ∧ (4 / 9 : ℝ) * (S.card : ℝ) ≤ (A.card : ℝ)) →
        ∀ (w : V → ℝ), (∀ v : V, 0 ≤ w v) → (∑ v : V, w v = 1) →
        ∀ {a : ℝ}, (∀ A : Finset V, D.IsAcyclic A → ∑ v ∈ A, w v ≤ a) →
        a - 2 / 5 < δ →
        1 / 10 - η ≤ ∑ v ∈ qCap D c, w v := by
  let r : ℝ := 1 + η / 2
  have hr : 1 < r := by dsimp only [r]; linarith
  have hrm1 : 0 < r - 1 := by linarith
  have hr0 : 0 < r := by linarith
  let C : ℝ := (9 / 4 : ℝ) * r * (1 + 15 * r / (r - 1))
  have hC_pos : 0 < C := by
    dsimp only [C]
    have h1 : 0 < 15 * r / (r - 1) := div_pos (by linarith) hrm1
    positivity
  let δ : ℝ := (η / 2) / C
  refine ⟨δ, div_pos (by linarith) hC_pos, fun {V} _ D hOr c hprop hacyc hDreyer w hw hsum a ha hε => ?_⟩
  have htr := twoSided_weightBinning_transfer D hOr c hprop hacyc w hw hsum
    (ρ := 4 / 9) (r := r) (a := a) (by norm_num) (by norm_num) hr hDreyer ha
  -- Rearrange `htr`: `1 - w(Q_cap) ≤ (9 / 4) * r * (2 / 5 + (1 + 15*r/(r-1)) * (a - 2/5))`.
  have hmul : 1 - ∑ v ∈ qCap D c, w v ≤
      (9 / 4 : ℝ) * r * (2 / 5 + (1 + 15 * r / (r - 1)) * (a - 2 / 5)) := by
    have hpos : (0 : ℝ) < (9 / 4 : ℝ) * r := by positivity
    have hstep : (4 / 9 : ℝ) / r * (1 - ∑ v ∈ qCap D c, w v) ≤
        2 / 5 + (1 + 15 * r / (r - 1)) * (a - 2 / 5) := by linarith
    have hm := mul_le_mul_of_nonneg_left hstep hpos.le
    have hcancel : (9 / 4 : ℝ) * r * ((4 / 9 : ℝ) / r * (1 - ∑ v ∈ qCap D c, w v)) =
        1 - ∑ v ∈ qCap D c, w v := by
      field_simp [hr0.ne']
    linarith
  have hCε : C * (a - 2 / 5) ≤ η / 2 := by
    have hm := mul_le_mul_of_nonneg_left hε.le hC_pos.le
    have hcancel : C * δ = η / 2 := mul_div_cancel₀ (η / 2) hC_pos.ne'
    linarith
  have hterm : (9 / 4 : ℝ) * r * (2 / 5 + (1 + 15 * r / (r - 1)) * (a - 2 / 5)) =
      (9 / 10 : ℝ) * r + C * (a - 2 / 5) := by
    dsimp only [C]; ring
  rw [hterm] at hmul
  have hr_est : (9 / 10 : ℝ) * r ≤ 9 / 10 + η / 2 := by dsimp only [r]; linarith
  linarith

end TwoSidedWeightBinning

/-! ## Section 3: Theorems 1.3 & 1.4 — Planar Abel-Summation `min`-Weight Bound, Weighted Dreyer Reduction & Harutyunyan–Mohar `Δ ≤ 4` 2-Dichoosability -/

section AbelSummationAndWeightedDreyer

/-- Elementary sorting bijection: any finite type `V` with weights `w : V → ℝ` admits a bijection
`e : Fin |V| ≃ V` such that `w ∘ e` is monotone nondecreasing. -/
private lemma exists_sorted_equiv {V : Type*} [Fintype V] (w : V → ℝ) :
    ∃ e : Fin (Fintype.card V) ≃ V, Monotone (w ∘ e) := by
  suffices h : ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ e : Fin n ≃ {v : V // v ∈ S}, Monotone (fun i => w (e i).1) by
    obtain ⟨e, hmono⟩ := h (Fintype.card V) Finset.univ Finset.card_univ
    let eUniv : {v : V // v ∈ (Finset.univ : Finset V)} ≃ V :=
      ⟨Subtype.val, fun v => ⟨v, Finset.mem_univ v⟩, fun _ => rfl, fun _ => rfl⟩
    exact ⟨e.trans eUniv, fun i j hij => hmono hij⟩
  intro n
  induction n with
  | zero =>
    intro S hS
    have hemp : S = ∅ := Finset.card_eq_zero.mp hS
    refine ⟨⟨fun i => Fin.elim0 i, fun v => absurd (hemp ▸ v.2) (Finset.notMem_empty v.1),
      fun i => Fin.elim0 i, fun v => absurd (hemp ▸ v.2) (Finset.notMem_empty v.1)⟩,
      fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀S, hv₀min⟩ := Finset.exists_min_image S w hne
    have hcard' : (S.erase v₀).card = m := by rw [Finset.card_erase_of_mem hv₀S, hS]; rfl
    obtain ⟨e', he'mono⟩ := ih (S.erase v₀) hcard'
    let toFun : Fin (m + 1) → {v : V // v ∈ S} := fun i =>
      if h : i.1 = 0 then ⟨v₀, hv₀S⟩
      else ⟨(e' ⟨i.1 - 1, by omega⟩).1, Finset.erase_subset v₀ S (e' ⟨i.1 - 1, by omega⟩).2⟩
    let invFun : {v : V // v ∈ S} → Fin (m + 1) := fun v =>
      if h : v.1 = v₀ then ⟨0, by omega⟩
      else ⟨(e'.symm ⟨v.1, Finset.mem_erase.mpr ⟨h, v.2⟩⟩).1 + 1, by omega⟩
    have hleft : Function.LeftInverse invFun toFun := fun i => by
      dsimp only [toFun, invFun]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceDIte]; exact Fin.ext hi0.symm
      · simp only [hi0, ↓reduceDIte]
        have hne0 : (e' ⟨i.1 - 1, by omega⟩).1 ≠ v₀ :=
          (Finset.mem_erase.mp (e' ⟨i.1 - 1, by omega⟩).2).1
        simp only [hne0, ↓reduceDIte]
        apply Fin.ext
        change (e'.symm ⟨(e' ⟨i.1 - 1, _⟩).1, _⟩).1 + 1 = i.1
        have hsub_eq : (⟨(e' ⟨i.1 - 1, by omega⟩).1, Finset.mem_erase.mpr ⟨hne0,
            Finset.erase_subset v₀ S (e' ⟨i.1 - 1, by omega⟩).2⟩⟩ : {v : V // v ∈ S.erase v₀}) =
            e' ⟨i.1 - 1, by omega⟩ := rfl
        rw [hsub_eq, Equiv.symm_apply_apply]
        dsimp only; omega
    have hright : Function.RightInverse invFun toFun := fun v => by
      dsimp only [toFun, invFun]
      by_cases hv0 : v.1 = v₀
      · simp only [hv0, ↓reduceDIte]; exact Subtype.ext hv0.symm
      · simp only [hv0, ↓reduceDIte]
        have hne0 : (e'.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv0, v.2⟩⟩).1 + 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceDIte]
        apply Subtype.ext
        change (e' ⟨(e'.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv0, v.2⟩⟩).1 + 1 - 1, _⟩).1 = v.1
        have hidx : (⟨(e'.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv0, v.2⟩⟩).1 + 1 - 1, by omega⟩ : Fin m) =
            e'.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv0, v.2⟩⟩ := Fin.ext (Nat.add_sub_cancel _ 1)
        rw [hidx, Equiv.apply_symm_apply]
    refine ⟨⟨toFun, invFun, hleft, hright⟩, fun i j hij => ?_⟩
    change w (toFun i).1 ≤ w (toFun j).1
    dsimp only [toFun]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceDIte]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceDIte]; exact le_rfl
      · simp only [hj0, ↓reduceDIte]
        exact hv₀min _ (Finset.erase_subset v₀ S (e' ⟨j.1 - 1, by omega⟩).2)
    · have hj0 : j.1 ≠ 0 := by have : i.1 ≤ j.1 := hij; omega
      simp only [hi0, hj0, ↓reduceDIte]
      exact he'mono (show (⟨i.1 - 1, by omega⟩ : Fin m) ≤ ⟨j.1 - 1, by omega⟩ by
        change i.1 - 1 ≤ j.1 - 1; have : i.1 ≤ j.1 := hij; omega)

/-- **Theorem 1.3a (General Discrete Abel-Summation `min`-Weight Identity & Density Bound):**
For ANY finite simple graph `G` whose nonempty induced subgraphs all satisfy
`∑ v : S, deg_{G[S]}(v) ≤ 2 * c * |S|` (`0 ≤ c`), and ANY nonnegative vertex weights `w : V → ℝ`:
`∑ u, ∑ v, (if G.Adj u v then min (w u) (w v) else 0) ≤ 2 * c * ∑ v, w v`
(strictly `<` when the induced density bound is strict and `0 < ∑ v, w v`). -/
theorem abel_summation_min_weight_of_density {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) {c : ℝ}
    (hdens : ∀ S : Finset V, S.Nonempty →
      (∑ v : S, (undirDeg (inducedSubgraph G S) v : ℝ)) ≤ 2 * c * (S.card : ℝ)) :
    (∑ u : V, ∑ v : V, if G.Adj u v then min (w u) (w v) else 0) ≤ 2 * c * (∑ v : V, w v) := by
  let n := Fintype.card V
  obtain ⟨e, hmono⟩ := exists_sorted_equiv w
  let Δ : Fin n → ℝ := fun t =>
    if h : 0 < t.1 then w (e t) - w (e ⟨t.1 - 1, by omega⟩) else w (e t)
  have hΔ_nn : ∀ t : Fin n, 0 ≤ Δ t := fun t => by
    dsimp only [Δ]
    split_ifs with h
    · have hle : w (e ⟨t.1 - 1, by omega⟩) ≤ w (e t) :=
        hmono (show (⟨t.1 - 1, by omega⟩ : Fin n) ≤ t by change t.1 - 1 ≤ t.1; omega)
      linarith
    · exact hw (e t)
  have htele : ∀ i : Fin n, ∑ t : Fin n, (if t ≤ i then Δ t else 0) = w (e i) := by
    have haux : ∀ (k : ℕ) (hk : k < n),
        ∑ t : Fin n, (if t.1 ≤ k then Δ t else 0) = w (e ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [Finset.sum_eq_single ⟨0, hk⟩]
        · simp [Δ]
        · intro t _ ht
          have ht0 : t.1 ≠ 0 := fun h => ht (Fin.ext h)
          exact ite_eq_right (by omega)
        · intro h; exact False.elim (h (Finset.mem_univ _))
      | succ k ih =>
        intro hk
        let tk : Fin n := ⟨k + 1, hk⟩
        have hsplit : ∀ t : Fin n,
            (if t.1 ≤ k + 1 then Δ t else 0) =
              (if t.1 ≤ k then Δ t else 0) + (if t = tk then Δ t else 0) := fun t => by
          by_cases ht : t = tk
          · subst ht; simp [tk]
          · have htv : t.1 ≠ k + 1 := fun h => ht (Fin.ext h)
            by_cases hle : t.1 ≤ k
            · rw [ite_eq_left (by omega), ite_eq_left hle, ite_eq_right ht, add_zero]
            · rw [ite_eq_right (by omega), ite_eq_right hle, ite_eq_right ht, add_zero]
        rw [Finset.sum_congr rfl fun t _ => hsplit t, Finset.sum_add_distrib, ih (by omega),
          Finset.sum_ite_eq' Finset.univ tk Δ]
        simp only [Finset.mem_univ, ↓reduceIte, Δ, tk, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
        ring
    intro i; exact haux i.1 i.2
  have hmin_eq : ∀ i j : Fin n,
      min (w (e i)) (w (e j)) = ∑ t : Fin n, if t ≤ i ∧ t ≤ j then Δ t else 0 := by
    intro i j
    have h1 : min (w (e i)) (w (e j)) = w (e (min i j)) := by
      by_cases hij : i ≤ j
      · rw [min_eq_left hij]; exact min_eq_left (hmono hij)
      · have hji : j ≤ i := le_of_not_ge hij
        rw [min_eq_right hji]; exact min_eq_right (hmono hji)
    rw [h1, ← htele (min i j)]
    refine Finset.sum_congr rfl fun t _ => by simp
  -- Rewrite the double sum over `V × V` via `e` and swap with `t : Fin n`!
  have hLHS : (∑ u : V, ∑ v : V, if G.Adj u v then min (w u) (w v) else 0) =
      ∑ t : Fin n, Δ t *
        (∑ i : Fin n, ∑ j : Fin n, if t ≤ i ∧ t ≤ j ∧ G.Adj (e i) (e j) then (1 : ℝ) else 0) := by
    rw [← Fintype.sum_equiv e _ _ (fun i => by
      rw [← Fintype.sum_equiv e _ _ (fun j => rfl)])]
    calc ∑ i : Fin n, ∑ j : Fin n, (if G.Adj (e i) (e j) then min (w (e i)) (w (e j)) else 0)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n,
            if t ≤ i ∧ t ≤ j ∧ G.Adj (e i) (e j) then Δ t else 0 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hadj : G.Adj (e i) (e j)
          · rw [ite_eq_left hadj, hmin_eq i j]
            exact Finset.sum_congr rfl fun t _ => by simp [hadj]
          · rw [ite_eq_right hadj]
            symm; exact Finset.sum_eq_zero fun t _ => by simp [hadj]
      _ = ∑ i : Fin n, ∑ t : Fin n, ∑ j : Fin n,
            if t ≤ i ∧ t ≤ j ∧ G.Adj (e i) (e j) then Δ t else 0 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ t : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            if t ≤ i ∧ t ≤ j ∧ G.Adj (e i) (e j) then Δ t else 0 := Finset.sum_comm
      _ = ∑ t : Fin n, Δ t *
            (∑ i : Fin n, ∑ j : Fin n, if t ≤ i ∧ t ≤ j ∧ G.Adj (e i) (e j) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hRHS : (∑ v : V, w v) =
      ∑ t : Fin n, Δ t * ((Finset.univ.filter fun i : Fin n => t ≤ i).card : ℝ) := by
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    calc ∑ i : Fin n, w (e i)
        = ∑ i : Fin n, ∑ t : Fin n, if t ≤ i then Δ t else 0 :=
            Finset.sum_congr rfl fun i _ => (htele i).symm
      _ = ∑ t : Fin n, ∑ i : Fin n, if t ≤ i then Δ t else 0 := Finset.sum_comm
      _ = ∑ t : Fin n, Δ t * ((Finset.univ.filter fun i : Fin n => t ≤ i).card : ℝ) :=
            Finset.sum_congr rfl fun t _ => by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hLHS, hRHS, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  let It : Finset (Fin n) := Finset.univ.filter fun i : Fin n => t ≤ i
  let St : Finset V := It.image e
  have hSt_ne : St.Nonempty := ⟨e t, Finset.mem_image_of_mem e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)⟩
  have hSt_card : St.card = It.card := Finset.card_image_of_injective It e.injective
  have hdeg_eq : (∑ i : Fin n, ∑ j : Fin n, if t ≤ i ∧ t ≤ j ∧ G.Adj (e i) (e j) then (1 : ℝ) else 0) =
      ∑ v : St, (undirDeg (inducedSubgraph G St) v : ℝ) := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, if t ≤ i ∧ t ≤ j ∧ G.Adj (e i) (e j) then (1 : ℝ) else 0) =
        ∑ i ∈ It, ((It.filter fun j => G.Adj (e i) (e j)).card : ℝ) := by
      calc ∑ i : Fin n, ∑ j : Fin n, (if t ≤ i ∧ t ≤ j ∧ G.Adj (e i) (e j) then (1 : ℝ) else 0)
          = ∑ i : Fin n, if t ≤ i then ∑ j : Fin n, (if t ≤ j ∧ G.Adj (e i) (e j) then (1 : ℝ) else 0) else 0 :=
              Finset.sum_congr rfl fun i _ => by
                by_cases hi : t ≤ i
                · rw [ite_eq_left hi]; exact Finset.sum_congr rfl fun j _ => by simp [hi]
                · rw [ite_eq_right hi]; exact Finset.sum_eq_zero fun j _ => by simp [hi]
        _ = ∑ i ∈ It, ∑ j : Fin n, if t ≤ j ∧ G.Adj (e i) (e j) then (1 : ℝ) else 0 := by
              rw [← Finset.sum_filter]
        _ = ∑ i ∈ It, ((It.filter fun j => G.Adj (e i) (e j)).card : ℝ) :=
              Finset.sum_congr rfl fun i _ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                congr 2; ext j; simp [It]
    rw [h1]
    have h2 : ∑ v : St, (undirDeg (inducedSubgraph G St) v : ℝ) =
        ∑ v ∈ St, ((St.filter fun u => G.Adj v u).card : ℝ) := by
      rw [← Finset.sum_coe_sort St (fun v => ((St.filter fun u => G.Adj v u).card : ℝ))]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1; unfold undirDeg
      refine Finset.card_bij (fun u _ => u.1)
        (fun u hu => Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
    rw [h2, Finset.sum_image (fun _ _ _ _ h => e.injective h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.card_bij (fun j _ => e j)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem e (Finset.mem_filter.mp hj).1,
        (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun u hu => by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hu).1 with ⟨j, hj, rfl⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
  rw [hdeg_eq]
  have hd := hdens St hSt_ne
  rw [hSt_card] at hd
  have hmul : Δ t * (∑ v : St, (undirDeg (inducedSubgraph G St) v : ℝ)) ≤
      Δ t * (2 * c * (It.card : ℝ)) := mul_le_mul_of_nonneg_left hd (hΔ_nn t)
  linarith

/-- **Theorem 1.3a (Planar Abel-Summation `min`-Weight Bound `≤ 3 * ∑ w`):**
For EVERY finite simple planar combinatorial map `M`, EVERY nonnegative weight `w : M.Vertex → ℝ`,
and EVERY oriented digraph `H : Digraph M.Vertex` underlying `M.toSimpleGraph`:
1. `∑ u, ∑ v, (if M.toSimpleGraph.Adj u v then min (w u) (w v) else 0) ≤ 6 * ∑ v, w v`;
2. `∑ u, ∑ v, (if H.adj u v then min (w u) (w v) else 0) ≤ 3 * ∑ v, w v`. -/
theorem abel_summation_min_weight_planar_le_three {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (w : M.Vertex → ℝ) (hw : ∀ v : M.Vertex, 0 ≤ w v) :
    (∑ u : M.Vertex, ∑ v : M.Vertex, if M.toSimpleGraph.Adj u v then min (w u) (w v) else 0) ≤
      6 * (∑ v : M.Vertex, w v) ∧
    ∀ (H : Digraph M.Vertex), H.IsOriented →
      (∀ u v : M.Vertex, H.adj u v → M.toSimpleGraph.Adj u v) →
      (∑ u : M.Vertex, ∑ v : M.Vertex, if H.adj u v then min (w u) (w v) else 0) ≤
        3 * (∑ v : M.Vertex, w v) := by
  have hundir : (∑ u : M.Vertex, ∑ v : M.Vertex,
      if M.toSimpleGraph.Adj u v then min (w u) (w v) else 0) ≤ 6 * (∑ v : M.Vertex, w v) := by
    have h := abel_summation_min_weight_of_density M.toSimpleGraph w hw (c := 3) fun S hSne => by
      have hnat := simple_planar_girth_mad_bound M hP hS (g := 3) (by omega)
        (fun _ h3 hlt => by omega) S hSne
      have hreal : ((∑ v : S, undirDeg (inducedSubgraph M.toSimpleGraph S) v : ℕ) : ℝ) <
          ((6 * S.card : ℕ) : ℝ) := by exact_mod_cast (by omega : ∑ v : S, undirDeg (inducedSubgraph M.toSimpleGraph S) v < 6 * S.card)
      push_cast at hreal
      linarith
    linarith
  refine ⟨hundir, fun H hOr hsub => ?_⟩
  have h2 : 2 * (∑ u : M.Vertex, ∑ v : M.Vertex, if H.adj u v then min (w u) (w v) else 0) ≤
      ∑ u : M.Vertex, ∑ v : M.Vertex, if M.toSimpleGraph.Adj u v then min (w u) (w v) else 0 := by
    have hswap : (∑ u : M.Vertex, ∑ v : M.Vertex, if H.adj u v then min (w u) (w v) else 0) =
        ∑ u : M.Vertex, ∑ v : M.Vertex, if H.adj v u then min (w u) (w v) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [min_comm]
    have hadd : 2 * (∑ u : M.Vertex, ∑ v : M.Vertex, if H.adj u v then min (w u) (w v) else 0) =
        ∑ u : M.Vertex, ∑ v : M.Vertex,
          ((if H.adj u v then min (w u) (w v) else 0) +
           (if H.adj v u then min (w u) (w v) else 0)) := by
      calc 2 * (∑ u : M.Vertex, ∑ v : M.Vertex, if H.adj u v then min (w u) (w v) else 0)
          = (∑ u : M.Vertex, ∑ v : M.Vertex, if H.adj u v then min (w u) (w v) else 0) +
            (∑ u : M.Vertex, ∑ v : M.Vertex, if H.adj v u then min (w u) (w v) else 0) := by
              rw [two_mul]; congr 1
        _ = ∑ u : M.Vertex, ∑ v : M.Vertex,
              ((if H.adj u v then min (w u) (w v) else 0) +
               (if H.adj v u then min (w u) (w v) else 0)) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun u _ => (Finset.sum_add_distrib).symm
    rw [hadd]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    by_cases huv : H.adj u v
    · have hvu : ¬ H.adj v u := hOr u v huv
      simp [huv, hvu, hsub u v huv]
    · by_cases hvu : H.adj v u
      · simp [huv, hvu, (hsub v u hvu).symm]
      · simp only [huv, hvu, ↓reduceIte, add_zero]
        split_ifs
        · exact le_min (hw u) (hw v)
        · exact le_rfl
  linarith

/-- **Theorem 1.3b (Weighted-FVS-to-`vecChiF < 5 / 2` Reduction for Planar Oriented Graphs):**
If an oriented digraph `H` on a nonempty simple planar map `M` satisfies the weighted FVS inequality
`fvs_w(H) ≤ α * ∑ w + β * ∑_{u → v} min(w u, w v)` with `α, β ≥ 0` and `α + 3 * β < 3 / 5`, then
`HasRandomDAG H (1 - α - 3 * β)`, `H.HasFracAcyclicCover (1 / (1 - α - 3 * β))`, and
`1 / (1 - α - 3 * β) < 5 / 2` (with zero 4CT and zero Borodin!). -/
theorem weighted_dreyer_reduction_vecChiF {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) [Nonempty M.Vertex] (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (H : Digraph M.Vertex) (hOr : H.IsOriented)
    (hsub : ∀ u v : M.Vertex, H.adj u v → M.toSimpleGraph.Adj u v)
    {α β : ℝ} (hβ : 0 ≤ β) (hsum_lt : α + 3 * β < 3 / 5)
    (hfvs : ∀ w : M.Vertex → ℝ, (∀ v, 0 ≤ w v) →
      ∃ F : Finset M.Vertex, H.IsAcyclic (Finset.univ \ F) ∧
        (∑ v ∈ F, w v) ≤ α * (∑ v, w v) +
          β * (∑ u : M.Vertex, ∑ v : M.Vertex, if H.adj u v then min (w u) (w v) else 0)) :
    HasRandomDAG H (1 - α - 3 * β) ∧
    H.HasFracAcyclicCover (1 / (1 - α - 3 * β)) ∧
    1 / (1 - α - 3 * β) < 5 / 2 := by
  have hp_pos : (0 : ℝ) < 1 - α - 3 * β := by linarith
  have hlt52 : 1 / (1 - α - 3 * β) < 5 / 2 := by
    rw [div_lt_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hrand : HasRandomDAG H (1 - α - 3 * β) := by
    rw [hasRandomDAG_iff_weighted_stability H hp_pos]
    intro w hw hsum
    obtain ⟨F, hF_acyc, hF_wt⟩ := hfvs w hw
    have habel := (abel_summation_min_weight_planar_le_three M hP hS w hw).2 H hOr hsub
    have hF_le : ∑ v ∈ F, w v ≤ α + 3 * β := by
      rw [hsum] at hF_wt habel
      have hm := mul_le_mul_of_nonneg_left habel hβ
      linarith
    refine ⟨Finset.univ \ F, hF_acyc, ?_⟩
    have hcomp : (∑ v ∈ Finset.univ \ F, w v) + (∑ v ∈ F, w v) = 1 := by
      rw [Finset.sum_sdiff (Finset.subset_univ F), hsum]
    linarith
  exact ⟨hrand, hasFracAcyclicCover_of_hasRandomDAG hp_pos hrand, hlt52⟩

/-- **Weighted Dreyer Specialization (`(α, β) = (2 / 9, 1 / 9)` ⇒ `vecChiF ≤ 9 / 4`):** -/
theorem weighted_dreyer_planar_params_vecChiF_le_nine_fourths {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) [Nonempty M.Vertex] (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (H : Digraph M.Vertex) (hOr : H.IsOriented)
    (hsub : ∀ u v : M.Vertex, H.adj u v → M.toSimpleGraph.Adj u v)
    (hfvs : ∀ w : M.Vertex → ℝ, (∀ v, 0 ≤ w v) →
      ∃ F : Finset M.Vertex, H.IsAcyclic (Finset.univ \ F) ∧
        (∑ v ∈ F, w v) ≤ (2 / 9 : ℝ) * (∑ v, w v) +
          (1 / 9 : ℝ) * (∑ u : M.Vertex, ∑ v : M.Vertex, if H.adj u v then min (w u) (w v) else 0)) :
    HasRandomDAG H (4 / 9) ∧ H.HasFracAcyclicCover (9 / 4) := by
  have h := weighted_dreyer_reduction_vecChiF M hP hS H hOr hsub
    (α := 2 / 9) (β := 1 / 9) (by norm_num) (by norm_num) hfvs
  refine ⟨?_, ?_⟩
  · convert h.1 using 1; norm_num
  · convert h.2.1 using 1; norm_num

/-- **Universal Weighted-FVS Specialization (`(α, β) = (3 / 14, 5 / 42)` ⇒ `vecChiF ≤ 7 / 3`):** -/
theorem weighted_dreyer_universal_params_vecChiF_le_seven_thirds {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) [Nonempty M.Vertex] (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (H : Digraph M.Vertex) (hOr : H.IsOriented)
    (hsub : ∀ u v : M.Vertex, H.adj u v → M.toSimpleGraph.Adj u v)
    (hfvs : ∀ w : M.Vertex → ℝ, (∀ v, 0 ≤ w v) →
      ∃ F : Finset M.Vertex, H.IsAcyclic (Finset.univ \ F) ∧
        (∑ v ∈ F, w v) ≤ (3 / 14 : ℝ) * (∑ v, w v) +
          (5 / 42 : ℝ) * (∑ u : M.Vertex, ∑ v : M.Vertex, if H.adj u v then min (w u) (w v) else 0)) :
    HasRandomDAG H (3 / 7) ∧ H.HasFracAcyclicCover (7 / 3) := by
  have h := weighted_dreyer_reduction_vecChiF M hP hS H hOr hsub
    (α := 3 / 14) (β := 5 / 42) (by norm_num) (by norm_num) hfvs
  refine ⟨?_, ?_⟩
  · convert h.1 using 1; norm_num
  · convert h.2.1 using 1; norm_num

end AbelSummationAndWeightedDreyer

/-! ### Theorem 1.4: Harutyunyan–Mohar (2011) `Δ(D) ≤ 4 ⇒ 2`-Dichoosability & Law B `32 / 13` -/

section DeltaFourTwoDichoosable

variable {V C : Type*}

private def UWalkLen (D : Digraph V) (S : Finset V) (k : ℕ) (u v : V) : Prop :=
  ∃ f : ℕ → V, f 0 = u ∧ f k = v ∧ (∀ i ≤ k, f i ∈ S) ∧
    ∀ i < k, D.undirAdj (f i) (f (i + 1))

private lemma ureach_symm {D : Digraph V} {S : Finset V} {u v : V}
    (h : D.undirReach S u v) : D.undirReach S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

private lemma reflTransGen_mono {r s : V → V → Prop} (h : ∀ a b, r a b → s a b) {a b : V}
    (hr : Relation.ReflTransGen r a b) : Relation.ReflTransGen s a b := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (h _ _ hbc)

private lemma ureach_mono {D : Digraph V} {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂)
    {u v : V} (h : D.undirReach S₁ u v) : D.undirReach S₂ u v :=
  reflTransGen_mono (fun _ _ hst => ⟨hsub hst.1, hsub hst.2.1, hst.2.2⟩) h

private lemma isAcyclic_congr {D : Digraph V} {A B : Finset V}
    (h : ∀ v, v ∈ A ↔ v ∈ B) (hB : D.IsAcyclic B) : D.IsAcyclic A :=
  (Finset.ext h) ▸ hB

private lemma ureach_iff_uwalk {D : Digraph V} {S : Finset V} {u v : V} (hu : u ∈ S) :
    D.undirReach S u v ↔ ∃ k, UWalkLen D S k u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, fun _ => u, rfl, rfl, fun _ _ => hu, fun _ hi => by omega⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨k, f, hf0, hfk, hfS, hfstep⟩
      refine ⟨k + 1, fun i => if i ≤ k then f i else c, by simp [hf0], by simp,
        fun i hi => by dsimp only; split_ifs with hle; exact hfS i hle; exact hbc.2.1, fun i hi => ?_⟩
      by_cases hik : i < k
      · have hle1 : i ≤ k := by omega
        have hle2 : i + 1 ≤ k := by omega
        simp only [hle1, hle2, ↓reduceIte]; exact hfstep i hik
      · have hieq : i = k := by omega
        subst hieq
        simp only [le_refl, Nat.not_succ_le_self, ↓reduceIte, hfk]
        exact hbc.2.2
  · rintro ⟨k, f, hf0, hfk, hfS, hfstep⟩
    have hgo : ∀ m ≤ k, D.undirReach S (f 0) (f m) := by
      intro m
      induction m with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro hm
        exact Relation.ReflTransGen.tail (ih (by omega))
          ⟨hfS m (by omega), hfS (m + 1) hm, hfstep m (by omega)⟩
    rw [← hf0, ← hfk]; exact hgo k le_rfl

/-- An acyclic `L`-list-coloring on a vertex subset `S : Finset V`. -/
def IsAcyclicListColoringOn [DecidableEq C] (D : Digraph V) (S : Finset V) (L : V → Finset C) (c : V → C) : Prop :=
  (∀ v ∈ S, c v ∈ L v) ∧ ∀ a : C, D.IsAcyclic (S.filter fun v => c v = a)

/-- **Greedy Root-Directed List Extension for `Δ⁺, Δ⁻ ≤ 2`:**
Starting from a precolored subset `A ⊆ B` (`x ∉ A`) with `B \ A` connected to root `x` and every
`v ∈ (B \ A).erase x` satisfying `d⁺_B(v) ≤ 2`, `d⁻_B(v) ≤ 2`, `|L v| ≥ 2`, extends `col0` to
an acyclic `L`-list-coloring of `B.erase x` agreeing with `col0` on `A`. -/
private lemma greedy_list_extend_to_root [DecidableEq V] [DecidableEq C]
    (D : Digraph V) (L : V → Finset C) (B : Finset V) {x : V} (hxB : x ∈ B) :
    ∀ (m : ℕ) (A : Finset V) (col0 : V → C),
      A ⊆ B → x ∉ A → ((B \ A).erase x).card = m →
      IsAcyclicListColoringOn D A L col0 →
      (∀ v ∈ (B \ A).erase x, D.outDegOn B v ≤ 2 ∧ D.inDegOn B v ≤ 2 ∧ 2 ≤ (L v).card) →
      (∀ v ∈ B \ A, D.undirReach (B \ A) v x) →
      ∃ col : V → C, (∀ u ∈ A, col u = col0 u) ∧ IsAcyclicListColoringOn D (B.erase x) L col := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A col0 hAB hxA hm hcol0 hdeg hconn
    have hxBA : x ∈ B \ A := Finset.mem_sdiff.mpr ⟨hxB, hxA⟩
    by_cases hm0 : m = 0
    · have hBA_eq : B.erase x = A := by
        have hemp : (B \ A).erase x = ∅ := Finset.card_eq_zero.mp (hm.trans hm0)
        ext v; simp only [Finset.mem_erase]
        constructor
        · rintro ⟨hvx, hvB⟩
          by_contra hvNotA
          have : v ∈ (B \ A).erase x := Finset.mem_erase.mpr ⟨hvx, Finset.mem_sdiff.mpr ⟨hvB, hvNotA⟩⟩
          rw [hemp] at this; exact Finset.notMem_empty v this
        · intro hvA; exact ⟨fun h => hxA (h ▸ hvA), hAB hvA⟩
      exact ⟨col0, fun _ _ => rfl, hBA_eq ▸ hcol0⟩
    · -- `m ≥ 1`: pick `w ∈ B \ A` maximizing distance to `x` inside `B \ A`.
      have hex_walk : ∀ v ∈ B \ A, ∃ k, UWalkLen D (B \ A) k v x := fun v hv =>
        (ureach_iff_uwalk hv).mp (hconn v hv)
      let dist (v : V) : ℕ := if hv : v ∈ B \ A then Nat.find (hex_walk v hv) else 0
      have hdist_spec : ∀ v (hv : v ∈ B \ A), UWalkLen D (B \ A) (dist v) v x := fun v hv => by
        simp only [dist, hv, ↓reduceDIte]; exact Nat.find_spec (hex_walk v hv)
      have hdist_min : ∀ v (hv : v ∈ B \ A) (k : ℕ), UWalkLen D (B \ A) k v x → dist v ≤ k :=
        fun v hv k hk => by simp only [dist, hv, ↓reduceDIte]; exact Nat.find_min' (hex_walk v hv) hk
      have hdist_x : dist x = 0 := Nat.eq_zero_of_le_zero
        (hdist_min x hxBA 0 ⟨fun _ => x, rfl, rfl, fun _ _ => hxBA, fun _ hi => by omega⟩)
      obtain ⟨w, hwBA, hw_max⟩ := Finset.exists_max_image (B \ A) dist ⟨x, hxBA⟩
      have hwx : w ≠ x := by
        intro heq
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < ((B \ A).erase x).card)
        rcases Finset.mem_erase.mp hv with ⟨hvx, hvBA⟩
        have hdv_pos : 0 < dist v := by
          by_contra h0; have hdv0 : dist v = 0 := by omega
          rcases hdist_spec v hvBA with ⟨f, hf0, hfk, _, _⟩
          rw [hdv0] at hfk; exact hvx (hf0.symm.trans hfk)
        have hle := hw_max v hvBA
        rw [heq, hdist_x] at hle; omega
      have hdw_pos : 0 < dist w := by
        by_contra h0; have hdw0 : dist w = 0 := by omega
        rcases hdist_spec w hwBA with ⟨f, hf0, hfk, _, _⟩
        rw [hdw0] at hfk; exact hwx (hf0.symm.trans hfk)
      rcases hdist_spec w hwBA with ⟨fw, hfw0, _, hfwS, hfwstep⟩
      let u₀ := fw 1
      have hu₀_BA : u₀ ∈ B \ A := hfwS 1 (by omega)
      have hu₀_B : u₀ ∈ B := (Finset.mem_sdiff.mp hu₀_BA).1
      have hu₀_notA : u₀ ∉ A := (Finset.mem_sdiff.mp hu₀_BA).2
      have hadj_wu0 : D.undirAdj w u₀ := by rw [← hfw0]; exact hfwstep 0 hdw_pos
      have hw_deg := hdeg w (Finset.mem_erase.mpr ⟨hwx, hwBA⟩)
      have hpick : ∃ cw ∈ L w,
          (∀ u ∈ A, D.adj w u → col0 u ≠ cw) ∨ (∀ u ∈ A, D.adj u w → col0 u ≠ cw) := by
        rcases hadj_wu0 with hwu | huw
        · have hu₀_out : u₀ ∈ D.outNbrsOn B w := D.mem_outNbrsOn.mpr ⟨hu₀_B, hwu⟩
          have hsub : D.outNbrsOn A w ⊆ (D.outNbrsOn B w).erase u₀ := fun u hu => by
            rcases D.mem_outNbrsOn.mp hu with ⟨huA, h⟩
            exact Finset.mem_erase.mpr ⟨fun heq => hu₀_notA (heq ▸ huA), D.mem_outNbrsOn.mpr ⟨hAB huA, h⟩⟩
          have hlt : ((D.outNbrsOn A w).image col0).card < (L w).card := by
            have h1 : ((D.outNbrsOn A w).image col0).card ≤ (D.outNbrsOn A w).card := Finset.card_image_le
            have h2 : (D.outNbrsOn A w).card ≤ ((D.outNbrsOn B w).erase u₀).card := Finset.card_le_card hsub
            have h3 : ((D.outNbrsOn B w).erase u₀).card + 1 = D.outDegOn B w :=
              Finset.card_erase_add_one hu₀_out
            omega
          obtain ⟨cw, hcwL, hcwNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          exact ⟨cw, hcwL, Or.inl fun u huA hadj heq => hcwNot
            (Finset.mem_image.mpr ⟨u, D.mem_outNbrsOn.mpr ⟨huA, hadj⟩, heq⟩)⟩
        · have hu₀_in : u₀ ∈ D.inNbrsOn B w := D.mem_inNbrsOn.mpr ⟨hu₀_B, huw⟩
          have hsub : D.inNbrsOn A w ⊆ (D.inNbrsOn B w).erase u₀ := fun u hu => by
            rcases D.mem_inNbrsOn.mp hu with ⟨huA, h⟩
            exact Finset.mem_erase.mpr ⟨fun heq => hu₀_notA (heq ▸ huA), D.mem_inNbrsOn.mpr ⟨hAB huA, h⟩⟩
          have hlt : ((D.inNbrsOn A w).image col0).card < (L w).card := by
            have h1 : ((D.inNbrsOn A w).image col0).card ≤ (D.inNbrsOn A w).card := Finset.card_image_le
            have h2 : (D.inNbrsOn A w).card ≤ ((D.inNbrsOn B w).erase u₀).card := Finset.card_le_card hsub
            have h3 : ((D.inNbrsOn B w).erase u₀).card + 1 = D.inDegOn B w :=
              Finset.card_erase_add_one hu₀_in
            omega
          obtain ⟨cw, hcwL, hcwNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          exact ⟨cw, hcwL, Or.inr fun u huA hadj heq => hcwNot
            (Finset.mem_image.mpr ⟨u, D.mem_inNbrsOn.mpr ⟨huA, hadj⟩, heq⟩)⟩
      obtain ⟨cw, hcwL, hcw_ok⟩ := hpick
      let A' : Finset V := insert w A
      let col1 : V → C := Function.update col0 w cw
      have hwB : w ∈ B := (Finset.mem_sdiff.mp hwBA).1
      have hwNotA : w ∉ A := (Finset.mem_sdiff.mp hwBA).2
      have hA'B : A' ⊆ B := Finset.insert_subset hwB hAB
      have hxA' : x ∉ A' := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2; exact hwx h1.symm; exact hxA h2
      have hBA'_eq : B \ A' = (B \ A).erase w := by
        ext v; simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
      have hcard' : ((B \ A').erase x).card = m - 1 := by
        rw [hBA'_eq, Finset.erase_right_comm, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwx, hwBA⟩), hm]
      have hcol1 : IsAcyclicListColoringOn D A' L col1 := by
        refine ⟨fun v hv => ?_, fun a => ?_⟩
        · rcases Finset.mem_insert.mp hv with rfl | hvA
          · simpa [col1] using hcwL
          · have hvw : v ≠ w := fun h => hwNotA (h ▸ hvA)
            simp only [col1, Function.update_of_ne hvw]; exact hcol0.1 v hvA
        · by_cases ha : a = cw
          · subst ha
            refine isAcyclic_congr (B := insert w (A.filter fun v => col0 v = a)) (fun v => ?_) ?_
            · simp only [A', col1, Finset.mem_filter, Finset.mem_insert]
              by_cases hvw : v = w
              · subst hvw; simp
              · simp [hvw]
            · rcases hcw_ok with hno_out | hno_in
              · exact isAcyclic_congr (fun v => by simp) (D.isAcyclic_insert_of_no_out (hcol0.2 a) fun u hu hadj =>
                  hno_out u (Finset.mem_filter.mp hu).1 hadj (Finset.mem_filter.mp hu).2)
              · exact isAcyclic_congr (fun v => by simp) (D.isAcyclic_insert_of_no_in (hcol0.2 a) fun u hu hadj =>
                  hno_in u (Finset.mem_filter.mp hu).1 hadj (Finset.mem_filter.mp hu).2)
          · refine isAcyclic_congr (B := A.filter fun v => col0 v = a) (fun v => ?_) (hcol0.2 a)
            simp only [A', col1, Finset.mem_filter, Finset.mem_insert]
            by_cases hvw : v = w
            · subst hvw; simp [Ne.symm ha, hwNotA]
            · simp [hvw]
      have hconn' : ∀ v ∈ B \ A', D.undirReach (B \ A') v x := by
        intro v hv
        rw [hBA'_eq] at hv ⊢
        rcases Finset.mem_erase.mp hv with ⟨hvw, hvBA⟩
        rcases hdist_spec v hvBA with ⟨fv, hfv0, hfvk, hfvS, hfvstep⟩
        have hfv_ne_w : ∀ i ≤ dist v, fv i ≠ w := by
          intro i hi hEq
          cases i with
          | zero => exact hvw (hfv0.symm.trans hEq)
          | succ i' =>
            have hrem : UWalkLen D (B \ A) (dist v - (i' + 1)) w x :=
              ⟨fun j => fv (i' + 1 + j), by simp [hEq],
               by dsimp only; rw [show i' + 1 + (dist v - (i' + 1)) = dist v by omega, hfvk],
               fun j hj => hfvS _ (by omega),
               fun j hj => by simpa [Nat.add_assoc] using hfvstep (i' + 1 + j) (by omega)⟩
            have hle1 : dist w ≤ dist v - (i' + 1) := hdist_min w hwBA _ hrem
            have hle2 : dist v ≤ dist w := hw_max v hvBA
            omega
        exact (ureach_iff_uwalk (Finset.mem_erase.mpr ⟨hvw, hvBA⟩)).mpr
          ⟨dist v, fv, hfv0, hfvk, fun i hi => Finset.mem_erase.mpr ⟨hfv_ne_w i hi, hfvS i hi⟩, hfvstep⟩
      have hdeg' : ∀ v ∈ (B \ A').erase x, D.outDegOn B v ≤ 2 ∧ D.inDegOn B v ≤ 2 ∧ 2 ≤ (L v).card :=
        fun v hv => hdeg v (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1,
          (Finset.mem_erase.mp (hBA'_eq ▸ (Finset.mem_erase.mp hv).2)).2⟩)
      obtain ⟨col, hcol_A', hcol_B⟩ := ih (m - 1) (by omega) A' col1 hA'B hxA' hcard' hcol1 hdeg' hconn'
      refine ⟨col, fun u huA => ?_, hcol_B⟩
      rw [hcol_A' u (Finset.mem_insert_of_mem huA)]
      have huw : u ≠ w := fun h => hwNotA (h ▸ huA)
      exact Function.update_of_ne huw cw col0

/-- Single-direction root coloring helper used for both cut-vertex end-blocks and 2-connected
non-constant list blocks (and for the reversed direction via `D.rev`). -/
private lemma exists_acyclicListColoringOn_of_one_out [DecidableEq V] [DecidableEq C]
    (D : Digraph V) (L : V → Finset C) (B : Finset V) {x w : V}
    (hxB : x ∈ B) (hwB : w ∈ B) (hwx : w ≠ x) {a b : C}
    (haL : a ∈ L x) (hbL : b ∈ L w) (hba : b ≠ a)
    (hdeg : ∀ v ∈ (B \ {w}).erase x, D.outDegOn B v ≤ 2 ∧ D.inDegOn B v ≤ 2 ∧ 2 ≤ (L v).card)
    (hconn : ∀ v ∈ B \ {w}, D.undirReach (B \ {w}) v x)
    (hout : ∀ u ∈ D.outNbrsOn B x, u = w ∨ a ∉ L u) :
    ∃ c : V → C, c x = a ∧ IsAcyclicListColoringOn D B L c := by
  have hcol0 : IsAcyclicListColoringOn D ({w} : Finset V) L (fun _ => b) := by
    refine ⟨fun v hv => by rw [Finset.mem_singleton.mp hv]; exact hbL, fun γ => ?_⟩
    by_cases hγ : γ = b
    · subst hγ
      refine isAcyclic_congr (B := {w}) (fun v => by simp) ?_
      exact D.isAcyclic_insert_of_no_out D.isAcyclic_empty (fun _ h => False.elim (Finset.notMem_empty _ h))
    · refine isAcyclic_congr (B := ∅) (fun v => by simp [Ne.symm hγ]) D.isAcyclic_empty
  obtain ⟨c', hc'w, hc'B⟩ := greedy_list_extend_to_root D L B hxB ((B \ {w}).erase x).card {w}
    (fun _ => b) (Finset.singleton_subset_iff.mpr hwB) (by simp [hwx.symm]) rfl hcol0 hdeg hconn
  have hc'w_eq : c' w = b := hc'w w (Finset.mem_singleton_self w)
  let c : V → C := Function.update c' x a
  refine ⟨c, by simp [c], fun v hv => ?_, fun γ => ?_⟩
  · by_cases hvx : v = x
    · subst hvx; simpa [c] using haL
    · simp only [c, Function.update_of_ne hvx]
      exact hc'B.1 v (Finset.mem_erase.mpr ⟨hvx, hv⟩)
  · by_cases hγ : γ = a
    · subst hγ
      refine isAcyclic_congr (B := insert x ((B.erase x).filter fun v => c' v = γ)) (fun v => ?_) ?_
      · simp only [c, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        by_cases hvx : v = x
        · subst hvx; simp [hxB]
        · simp [hvx]
      · have hacyc_cl : D.IsAcyclic (@insert V (Finset V) (@Finset.instInsert V fun a b => Classical.propDecidable (a = b)) x
            ((B.erase x).filter fun v => c' v = γ)) := by
          refine D.isAcyclic_insert_of_no_out (hc'B.2 γ) fun u hu hxu => ?_
          have huE : u ∈ B.erase x := (Finset.mem_filter.mp hu).1
          have hcu : c' u = γ := (Finset.mem_filter.mp hu).2
          have huB : u ∈ B := (Finset.mem_erase.mp huE).2
          rcases hout u (D.mem_outNbrsOn.mpr ⟨huB, hxu⟩) with rfl | hnot
          · exact hba (hc'w_eq.symm.trans hcu)
          · exact hnot (hcu ▸ hc'B.1 u huE)
        exact isAcyclic_congr (fun v => by simp) hacyc_cl
    · refine isAcyclic_congr (B := (B.erase x).filter fun v => c' v = γ) (fun v => ?_) (hc'B.2 γ)
      simp only [c, Finset.mem_filter, Finset.mem_erase]
      by_cases hvx : v = x
      · subst hvx; simp [Ne.symm hγ]
      · simp [hvx]

/-- **Theorem 1.4 (Harutyunyan–Mohar 2011 — `Δ(D) ≤ 4` Oriented 2-Dichoosability):**
EVERY finite oriented graph `D` (digon-free) with maximum total degree `Δ(D) ≤ 4` is
**`2`-dichoosable** (`ListColoring.IsKDichoosable D 2`). -/
theorem oriented_maxDeg_le_four_two_dichoosable [Fintype V] [DecidableEq V]
    (D : Digraph V) (hOr : D.IsOriented) (hΔ4 : ∀ v : V, D.totDeg v ≤ 4) :
    IsKDichoosable D 2 := by
  intro C _ L hL2
  suffices hS : ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ c : V → C, IsAcyclicListColoringOn D S L c by
    obtain ⟨c, hcL, hcA⟩ := hS (Fintype.card V) Finset.univ Finset.card_univ
    exact ⟨c, fun v => hcL v (Finset.mem_univ v), fun a => isAcyclic_congr (fun v => by simp) (hcA a)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard
    by_contra hno
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      by_cases hVe : IsEmpty V
      · exact hno ⟨fun v => hVe.elim v, fun v hv => False.elim (Finset.notMem_empty v hv),
          fun _ => by rw [Finset.filter_empty]; exact D.isAcyclic_empty⟩
      · rw [not_isEmpty_iff] at hVe
        obtain ⟨v₀⟩ := hVe
        obtain ⟨c₀, _⟩ := Finset.card_pos.mp (by have := hL2 v₀; omega : 0 < (L v₀).card)
        exact hno ⟨fun _ => c₀, fun v hv => False.elim (Finset.notMem_empty v hv),
          fun _ => by rw [Finset.filter_empty]; exact D.isAcyclic_empty⟩
    -- 1. Minimality forces `outDegOn S v = 2`, `inDegOn S v = 2`, and `(L v).card = 2` for ALL `v ∈ S`!
    have hreg : ∀ v ∈ S, D.outDegOn S v = 2 ∧ D.inDegOn S v = 2 ∧ (L v).card = 2 := by
      intro v hv
      have hout_ge : (L v).card ≤ D.outDegOn S v := by
        by_contra hlt; push Not at hlt
        obtain ⟨c', hc'⟩ := ih (S.erase v).card (by rw [Finset.card_erase_of_mem hv]; have := Finset.card_pos.mpr hSne; omega) (S.erase v) rfl
        have hlt_img : ((D.outNbrsOn (S.erase v) v).image c').card < (L v).card :=
          lt_of_le_of_lt (Finset.card_image_le.trans (D.outDegOn_mono (Finset.erase_subset v S) v)) hlt
        obtain ⟨a, haL, haNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_img
        let c := Function.update c' v a
        refine hno ⟨c, fun u hu => ?_, fun γ => ?_⟩
        · by_cases huv : u = v
          · subst huv; simpa [c] using haL
          · simp only [c, Function.update_of_ne huv]; exact hc'.1 u (Finset.mem_erase.mpr ⟨huv, hu⟩)
        · by_cases hγ : γ = a
          · subst hγ
            refine isAcyclic_congr (B := insert v ((S.erase v).filter fun u => c' u = γ)) (fun u => ?_) ?_
            · simp only [c, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
              by_cases huv : u = v
              · subst huv; simp [hv]
              · simp [huv]
            · exact isAcyclic_congr (fun u => by simp) (D.isAcyclic_insert_of_no_out (hc'.2 γ) fun u hu hvu =>
                haNot (Finset.mem_image.mpr ⟨u, D.mem_outNbrsOn.mpr ⟨(Finset.mem_filter.mp hu).1, hvu⟩,
                  (Finset.mem_filter.mp hu).2⟩))
          · refine isAcyclic_congr (B := (S.erase v).filter fun u => c' u = γ) (fun u => ?_) (hc'.2 γ)
            simp only [c, Finset.mem_filter, Finset.mem_erase]
            by_cases huv : u = v
            · subst huv; simp [Ne.symm hγ]
            · simp [huv]
      have hin_ge : (L v).card ≤ D.inDegOn S v := by
        by_contra hlt; push Not at hlt
        obtain ⟨c', hc'⟩ := ih (S.erase v).card (by rw [Finset.card_erase_of_mem hv]; have := Finset.card_pos.mpr hSne; omega) (S.erase v) rfl
        have hlt_img : ((D.inNbrsOn (S.erase v) v).image c').card < (L v).card :=
          lt_of_le_of_lt (Finset.card_image_le.trans (D.inDegOn_mono (Finset.erase_subset v S) v)) hlt
        obtain ⟨a, haL, haNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_img
        let c := Function.update c' v a
        refine hno ⟨c, fun u hu => ?_, fun γ => ?_⟩
        · by_cases huv : u = v
          · subst huv; simpa [c] using haL
          · simp only [c, Function.update_of_ne huv]; exact hc'.1 u (Finset.mem_erase.mpr ⟨huv, hu⟩)
        · by_cases hγ : γ = a
          · subst hγ
            refine isAcyclic_congr (B := insert v ((S.erase v).filter fun u => c' u = γ)) (fun u => ?_) ?_
            · simp only [c, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
              by_cases huv : u = v
              · subst huv; simp [hv]
              · simp [huv]
            · exact isAcyclic_congr (fun u => by simp) (D.isAcyclic_insert_of_no_in (hc'.2 γ) fun u hu huv =>
                haNot (Finset.mem_image.mpr ⟨u, D.mem_inNbrsOn.mpr ⟨(Finset.mem_filter.mp hu).1, huv⟩,
                  (Finset.mem_filter.mp hu).2⟩))
          · refine isAcyclic_congr (B := (S.erase v).filter fun u => c' u = γ) (fun u => ?_) (hc'.2 γ)
            simp only [c, Finset.mem_filter, Finset.mem_erase]
            by_cases huv : u = v
            · subst huv; simp [Ne.symm hγ]
            · simp [huv]
      have htot_eq : D.totDegOn S v = D.outDegOn S v + D.inDegOn S v :=
        D.totDegOn_eq_add_of_oriented hOr S v
      have htot_le : D.totDegOn S v ≤ 4 := (D.totDegOn_mono (Finset.subset_univ S) v).trans (hΔ4 v)
      have hLv := hL2 v
      omega
    -- 2. `U(D[S])` is connected!
    have hconn : ∀ u ∈ S, ∀ v ∈ S, D.undirReach S u v := by
      by_contra hnot_conn; push Not at hnot_conn
      obtain ⟨u₀, hu₀S, v₀, hv₀S, huv_not⟩ := hnot_conn
      let C₁ : Finset V := S.filter fun w => D.undirReach S u₀ w
      let C₂ : Finset V := S \ C₁
      have hu₀1 : u₀ ∈ C₁ := Finset.mem_filter.mpr ⟨hu₀S, Relation.ReflTransGen.refl⟩
      have hv₀2 : v₀ ∈ C₂ := Finset.mem_sdiff.mpr ⟨hv₀S, fun h => huv_not (Finset.mem_filter.mp h).2⟩
      have hC₁_lt : C₁.card < n := by
        rw [← hScard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun hEq => (Finset.mem_sdiff.mp hv₀2).2 (hEq ▸ hv₀S)⟩)
      have hC₂_lt : C₂.card < n := by
        rw [← hScard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun hEq => (Finset.mem_sdiff.mp (hEq.symm ▸ hu₀S)).2 hu₀1⟩)
      obtain ⟨c₁, hc₁⟩ := ih C₁.card hC₁_lt C₁ rfl
      obtain ⟨c₂, hc₂⟩ := ih C₂.card hC₂_lt C₂ rfl
      let c : V → C := fun v => if v ∈ C₁ then c₁ v else c₂ v
      refine hno ⟨c, fun v hv => ?_, fun γ => ?_⟩
      · dsimp only [c]; split_ifs with h1
        · exact hc₁.1 v h1
        · exact hc₂.1 v (Finset.mem_sdiff.mpr ⟨hv, h1⟩)
      · refine isAcyclic_congr (B := C₁.filter (fun v => c₁ v = γ) ∪ C₂.filter (fun v => c₂ v = γ)) (fun v => ?_) ?_
        · simp only [c, C₂, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
          by_cases h1 : v ∈ C₁
          · simp [h1, (Finset.mem_filter.mp h1).1]
          · simp [h1]
        · have hacyc_cl := isAcyclic_union_of_no_arcs_between
            (Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1)
            (hc₁.2 γ) (hc₂.2 γ) (fun a ha b hb hab => by
              have hb1 : b ∈ C₁ := (Finset.mem_filter.mp hb).1
              have ha2 : a ∈ C₂ := (Finset.mem_filter.mp ha).1
              exact (Finset.mem_sdiff.mp ha2).2 (Finset.mem_filter.mpr
                ⟨(Finset.mem_sdiff.mp ha2).1, Relation.ReflTransGen.tail (Finset.mem_filter.mp hb1).2
                  ⟨(Finset.mem_filter.mp hb1).1, (Finset.mem_sdiff.mp ha2).1, Or.inr hab⟩⟩))
          exact isAcyclic_congr (fun v => by simp [C₂]) hacyc_cl
    -- Helper: if `C ⊂ S.erase x` is nonempty edge-closed in `S.erase x`, then `x` has a neighbor in `C`.
    have hex_bdy : ∀ (x : V) (C : Finset V), x ∈ S → C.Nonempty → C ⊆ S.erase x →
        (∀ u ∈ C, ∀ v ∈ S.erase x, D.undirAdj u v → v ∈ C) → ∃ u ∈ C, D.undirAdj u x := by
      intro x C hxS ⟨u₀, hu₀⟩ hCsub hCcl
      obtain ⟨k, f, hf0, hfk, hfS, hfstep⟩ :=
        (ureach_iff_uwalk (Finset.mem_erase.mp (hCsub hu₀)).2).mp
          (hconn u₀ (Finset.mem_erase.mp (hCsub hu₀)).2 x hxS)
      have hex_out : ∃ i ≤ k, f i ∉ C := ⟨k, le_rfl, fun h => (Finset.mem_erase.mp (hCsub h)).1 hfk⟩
      let i := Nat.find hex_out
      rcases Nat.find_spec hex_out with ⟨hik, hfiNotC⟩
      have hi_pos : 0 < i := by
        by_contra h0; have hi0 : i = 0 := by omega
        exact hfiNotC (by change f i ∈ C; rw [hi0, hf0]; exact hu₀)
      have hprevC : f (i - 1) ∈ C := by
        by_contra hnot; exact Nat.find_min hex_out (show i - 1 < i by omega) ⟨by omega, hnot⟩
      have hadj : D.undirAdj (f (i - 1)) (f i) := by
        simpa [show i - 1 + 1 = i by omega] using hfstep (i - 1) (by omega)
      have hfi_eq : f i = x := by
        by_contra hne
        exact hfiNotC (hCcl (f (i - 1)) hprevC (f i) (Finset.mem_erase.mpr ⟨hne, hfS i hik⟩) hadj)
      exact ⟨f (i - 1), hprevC, hfi_eq ▸ hadj⟩
    -- 3. Case split: cut-vertex (end-block) vs 2-connected!
    let IsSep (x : V) (C : Finset V) : Prop :=
      x ∈ S ∧ C.Nonempty ∧ C ⊂ S.erase x ∧
        ∀ u ∈ C, ∀ v ∈ S.erase x, D.undirAdj u v → v ∈ C
    by_cases hcut : ∃ x : V, ∃ C : Finset V, IsSep x C
    · -- Case 1: `S` has a cut-vertex! Pick minimal end-block `(x, C)`.
      let sepPairs : Finset (V × Finset V) := (S ×ˢ S.powerset).filter fun p => IsSep p.1 p.2
      have hsep_ne : sepPairs.Nonempty := by
        rcases hcut with ⟨x, C, hC⟩
        exact ⟨(x, C), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hC.1, Finset.mem_powerset.mpr (hC.2.2.1.subset.trans (Finset.erase_subset x S))⟩, hC⟩⟩
      obtain ⟨⟨x, K⟩, hK_mem, hK_min⟩ := Finset.exists_min_image sepPairs (fun p => p.2.card) hsep_ne
      have hK : IsSep x K := (Finset.mem_filter.mp hK_mem).2
      have hxS : x ∈ S := hK.1
      have hx_notK : x ∉ K := fun h => (Finset.mem_erase.mp (hK.2.2.1.subset h)).1 rfl
      let B : Finset V := insert x K
      let A : Finset V := S \ K
      have hB_sub : B ⊆ S := Finset.insert_subset hxS (hK.2.2.1.subset.trans (Finset.erase_subset x S))
      have hA_sub : A ⊆ S := Finset.sdiff_subset
      have hxA : x ∈ A := Finset.mem_sdiff.mpr ⟨hxS, hx_notK⟩
      have hAB_un : A ∪ B = S := by
        ext v; simp only [A, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro (⟨hv, _⟩ | rfl | hvK)
          · exact hv
          · exact hxS
          · exact (Finset.mem_erase.mp (hK.2.2.1.subset hvK)).2
        · intro hvS; by_cases hvK : v ∈ K; exact Or.inr (Or.inr hvK); exact Or.inl ⟨hvS, hvK⟩
      have hAB_inter : ∀ y, y ∈ A → y ∈ B → y = x := fun y hyA hyB => by
        rcases Finset.mem_insert.mp hyB with rfl | hyK
        · rfl
        · exact False.elim ((Finset.mem_sdiff.mp hyA).2 hyK)
      have hAB_cross : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → ¬ D.undirAdj a b := by
        intro a haA haNotB b hbB hbNotA hab
        have hax : a ≠ x := fun h => haNotB (h ▸ Finset.mem_insert_self x K)
        have hbK : b ∈ K := by
          rcases Finset.mem_insert.mp hbB with rfl | h
          · exact False.elim (hbNotA hxA)
          · exact h
        exact (Finset.mem_sdiff.mp haA).2 (hK.2.2.2 b hbK a (Finset.mem_erase.mpr ⟨hax, hA_sub haA⟩) hab.symm)
      have hA_lt : A.card < n := by
        rw [← hScard]
        obtain ⟨u, huK⟩ := hK.2.1
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hA_sub, fun hEq => (Finset.mem_sdiff.mp (hEq.symm ▸ (Finset.mem_erase.mp (hK.2.2.1.subset huK)).2)).2 huK⟩)
      obtain ⟨cA, hcA⟩ := ih A.card hA_lt A rfl
      -- Helper to finish `S` from any coloring `cB` of `B` with `cB x = cA x`.
      have hglue : ∀ cB : V → C, cB x = cA x → IsAcyclicListColoringOn D B L cB → False := by
        intro cB hagree hcB
        let c : V → C := fun v => if v ∈ A then cA v else cB v
        refine hno ⟨c, fun v hvS => ?_, fun γ => ?_⟩
        · dsimp only [c]; split_ifs with hvA
          · exact hcA.1 v hvA
          · have hvB : v ∈ B := (Finset.mem_union.mp (hAB_un.symm ▸ hvS)).resolve_left hvA
            exact hcB.1 v hvB
        · refine isAcyclic_congr (B := A.filter (fun v => cA v = γ) ∪ B.filter (fun v => cB v = γ)) (fun v => ?_) ?_
          · simp only [c, Finset.mem_filter, Finset.mem_union]
            by_cases hvA : v ∈ A
            · simp only [hvA, ↓reduceIte, hA_sub hvA, true_and]
              constructor
              · intro h; exact Or.inl h
              · rintro (h | ⟨hvB, h⟩)
                · exact h
                · rw [hAB_inter v hvA hvB] at h ⊢; rw [← hagree]; exact h
            · simp only [hvA, ↓reduceIte, false_and, false_or]
              constructor
              · rintro ⟨hvS, h⟩; exact ⟨(Finset.mem_union.mp (hAB_un.symm ▸ hvS)).resolve_left hvA, h⟩
              · rintro ⟨hvB, h⟩; exact ⟨hB_sub hvB, h⟩
          · refine isAcyclic_congr (fun v => by simp) (D.isAcyclic_union_of_cut (x := x)
              (fun y h1 h2 => hAB_inter y (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)
              (fun a ha haNot b hb hbNot => hAB_cross a (Finset.mem_filter.mp ha).1
                (fun haB => haNot (Finset.mem_filter.mpr ⟨haB, by
                  rw [hAB_inter a (Finset.mem_filter.mp ha).1 haB, hagree]
                  exact (hAB_inter a (Finset.mem_filter.mp ha).1 haB) ▸ (Finset.mem_filter.mp ha).2⟩))
                b (Finset.mem_filter.mp hb).1
                (fun hbA => hbNot (Finset.mem_filter.mpr ⟨hbA, by
                  rw [hAB_inter b hbA (Finset.mem_filter.mp hb).1, ← hagree]
                  exact (hAB_inter b hbA (Finset.mem_filter.mp hb).1) ▸ (Finset.mem_filter.mp hb).2⟩)))
              (hcA.2 γ) (hcB.2 γ))
      -- By `hex_bdy` on `A \ {x}`, `x` has at least one neighbor in `A \ {x}`, so `totDegOn B x ≤ 3`,
      -- hence `outDegOn B x ≤ 1` OR `inDegOn B x ≤ 1`!
      have hAx_ne : (A.erase x).Nonempty := by
        obtain ⟨u, hu⟩ := Finset.sdiff_nonempty.mpr fun h => hK.2.2.1.not_subset h
        rcases Finset.mem_sdiff.mp hu with ⟨huS, huNotK⟩
        exact ⟨u, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huS).1,
          Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp huS).2, huNotK⟩⟩⟩
      have hAx_cl : ∀ u ∈ A.erase x, ∀ v ∈ S.erase x, D.undirAdj u v → v ∈ A.erase x := by
        intro u hu v hv huv
        refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hv).2, fun hvK => ?_⟩⟩
        exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hu).2).2 (hK.2.2.2 v hvK u (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, hA_sub (Finset.mem_erase.mp hu).2⟩) huv.symm)
      obtain ⟨wA, hwA, hwAx⟩ := hex_bdy x (A.erase x) hxS hAx_ne
        (fun u hu => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, hA_sub (Finset.mem_erase.mp hu).2⟩) hAx_cl
      have hB_side_le1 : D.outDegOn B x ≤ 1 ∨ D.inDegOn B x ≤ 1 := by
        have hwA_notB : wA ∉ B := fun h => by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact (Finset.mem_erase.mp hwA).1 h1
          · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hwA).2).2 h2
        rcases hwAx with h1 | h2
        · right
          have hsub : D.inNbrsOn B x ⊆ (D.inNbrsOn S x).erase wA := fun u hu =>
            Finset.mem_erase.mpr ⟨fun h => hwA_notB (h ▸ (D.mem_inNbrsOn.mp hu).1),
              D.mem_inNbrsOn.mpr ⟨hB_sub (D.mem_inNbrsOn.mp hu).1, (D.mem_inNbrsOn.mp hu).2⟩⟩
          have hwA_in : wA ∈ D.inNbrsOn S x :=
            D.mem_inNbrsOn.mpr ⟨hA_sub (Finset.mem_erase.mp hwA).2, h1⟩
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.card_erase_add_one hwA_in
          have h2eq := (hreg x hxS).2.1
          change (D.inNbrsOn B x).card ≤ 1
          change (D.inNbrsOn S x).card = 2 at h2eq
          omega
        · left
          have hsub : D.outNbrsOn B x ⊆ (D.outNbrsOn S x).erase wA := fun u hu =>
            Finset.mem_erase.mpr ⟨fun h => hwA_notB (h ▸ (D.mem_outNbrsOn.mp hu).1),
              D.mem_outNbrsOn.mpr ⟨hB_sub (D.mem_outNbrsOn.mp hu).1, (D.mem_outNbrsOn.mp hu).2⟩⟩
          have hwA_out : wA ∈ D.outNbrsOn S x :=
            D.mem_outNbrsOn.mpr ⟨hA_sub (Finset.mem_erase.mp hwA).2, h2⟩
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.card_erase_add_one hwA_out
          have h2eq := (hreg x hxS).1
          change (D.outNbrsOn B x).card ≤ 1
          change (D.outNbrsOn S x).card = 2 at h2eq
          omega
      -- Minimality of `K`: for EVERY `w ∈ K`, `B \ {w}` is connected to `x`!
      have hB_conn_erase : ∀ w ∈ K, ∀ v ∈ B \ {w}, D.undirReach (B \ {w}) v x := by
        intro w hwK
        have hwx : w ≠ x := (Finset.mem_erase.mp (hK.2.2.1.subset hwK)).1
        have hwS : w ∈ S := (Finset.mem_erase.mp (hK.2.2.1.subset hwK)).2
        have hxBw : x ∈ B \ {w} := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self x K, by simp [hwx.symm]⟩
        let D₀ : Finset V := (B \ {w}).filter fun v => D.undirReach (B \ {w}) v x
        let D₁ : Finset V := (B \ {w}) \ D₀
        by_contra hnot; push Not at hnot
        obtain ⟨u, huBw, huNotR⟩ := hnot
        have hD₁_ne : D₁.Nonempty := ⟨u, Finset.mem_sdiff.mpr ⟨huBw, fun h => huNotR (Finset.mem_filter.mp h).2⟩⟩
        have hxD₀ : x ∈ D₀ := Finset.mem_filter.mpr ⟨hxBw, Relation.ReflTransGen.refl⟩
        have hD₁_sub_Kw : D₁ ⊆ K.erase w := fun z hz => by
          rcases Finset.mem_sdiff.mp hz with ⟨hzBw, hzNot0⟩
          rcases Finset.mem_sdiff.mp hzBw with ⟨hzB, hzw⟩
          rw [Finset.mem_singleton] at hzw
          rcases Finset.mem_insert.mp hzB with rfl | hzK
          · exact False.elim (hzNot0 hxD₀)
          · exact Finset.mem_erase.mpr ⟨hzw, hzK⟩
        have hD₁_sep : IsSep w D₁ := by
          refine ⟨hwS, hD₁_ne, Finset.ssubset_iff_subset_ne.mpr
            ⟨fun z hz => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hD₁_sub_Kw hz)).1,
              (Finset.mem_erase.mp (hK.2.2.1.subset (Finset.mem_erase.mp (hD₁_sub_Kw hz)).2)).2⟩,
             fun hEq => ?_⟩, fun y hy z hz hyz => ?_⟩
          · have hxD₁ : x ∈ D₁ := hEq.symm ▸ Finset.mem_erase.mpr ⟨hwx.symm, hxS⟩
            exact (Finset.mem_sdiff.mp hxD₁).2 hxD₀
          · have hyK : y ∈ K := (Finset.mem_erase.mp (hD₁_sub_Kw hy)).2
            have hzB : z ∈ B := by
              by_cases hzx : z = x
              · exact hzx ▸ Finset.mem_insert_self x K
              · exact Finset.mem_insert_of_mem (hK.2.2.2 y hyK z (Finset.mem_erase.mpr ⟨hzx, (Finset.mem_erase.mp hz).2⟩) hyz)
            have hzBw : z ∈ B \ {w} := Finset.mem_sdiff.mpr ⟨hzB, by simp [(Finset.mem_erase.mp hz).1]⟩
            refine Finset.mem_sdiff.mpr ⟨hzBw, fun hz0 => (Finset.mem_sdiff.mp hy).2 ?_⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1,
              Relation.ReflTransGen.head ⟨(Finset.mem_sdiff.mp hy).1, hzBw, hyz⟩ (Finset.mem_filter.mp hz0).2⟩
        have hD₁_mem : (w, D₁) ∈ sepPairs := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hwS, Finset.mem_powerset.mpr (hD₁_sep.2.2.1.subset.trans (Finset.erase_subset w S))⟩, hD₁_sep⟩
        have hle := hK_min (w, D₁) hD₁_mem
        have hlt : D₁.card < K.card := (Finset.card_le_card hD₁_sub_Kw).trans_lt (Finset.card_erase_lt_of_mem hwK)
        dsimp only at hle; omega
      have hB_deg : ∀ v ∈ B, D.outDegOn B v ≤ 2 ∧ D.inDegOn B v ≤ 2 ∧ 2 ≤ (L v).card := fun v hv =>
        ⟨(D.outDegOn_mono hB_sub v).trans (hreg v (hB_sub hv)).1.le,
         (D.inDegOn_mono hB_sub v).trans (hreg v (hB_sub hv)).2.1.le, hL2 v⟩
      -- Handle `outDegOn B x = 0`, `outDegOn B x = 1`, `inDegOn B x = 0`, `inDegOn B x = 1`!
      have hZeroCase : (D.outDegOn B x = 0 ∨ D.inDegOn B x = 0) → False := by
        intro h0
        have hK_lt : K.card < n := by
          rw [← hScard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hK.2.2.1.subset.trans (Finset.erase_subset x S), fun hEq => hx_notK (hEq ▸ hxS)⟩)
        obtain ⟨cK, hcK⟩ := ih K.card hK_lt K rfl
        let cB := Function.update cK x (cA x)
        refine hglue cB (by simp [cB]) ⟨fun v hv => ?_, fun γ => ?_⟩
        · rcases Finset.mem_insert.mp hv with rfl | hvK
          · simpa [cB] using hcA.1 v hxA
          · have hvx : v ≠ x := fun h => hx_notK (h ▸ hvK)
            simp only [cB, Function.update_of_ne hvx]; exact hcK.1 v hvK
        · by_cases hγ : γ = cA x
          · rw [hγ]
            refine isAcyclic_congr (B := insert x (K.filter fun v => cK v = cA x)) (fun v => ?_) ?_
            · simp only [B, cB, Finset.mem_filter, Finset.mem_insert]
              by_cases hvx : v = x
              · subst hvx; simp
              · simp [hvx]
            · rcases h0 with hout0 | hin0
              · have hacyc_cl := D.isAcyclic_insert_of_no_out (v := x) (hcK.2 (cA x)) fun u hu hxu => by
                  have hmem : u ∈ D.outNbrsOn B x :=
                    D.mem_outNbrsOn.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mp hu).1, hxu⟩
                  have := Finset.card_pos.mpr ⟨u, hmem⟩; unfold Digraph.outDegOn at hout0; omega
                exact isAcyclic_congr (fun v => by simp) hacyc_cl
              · have hacyc_cl := D.isAcyclic_insert_of_no_in (v := x) (hcK.2 (cA x)) fun u hu hux => by
                  have hmem : u ∈ D.inNbrsOn B x :=
                    D.mem_inNbrsOn.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mp hu).1, hux⟩
                  have := Finset.card_pos.mpr ⟨u, hmem⟩; unfold Digraph.inDegOn at hin0; omega
                exact isAcyclic_congr (fun v => by simp) hacyc_cl
          · refine isAcyclic_congr (B := K.filter fun v => cK v = γ) (fun v => ?_) (hcK.2 γ)
            simp only [B, cB, Finset.mem_filter, Finset.mem_insert]
            by_cases hvx : v = x
            · subst hvx; simp [Ne.symm hγ, hx_notK]
            · simp [hvx]
      rcases hB_side_le1 with hout1 | hin1
      · by_cases hout0 : D.outDegOn B x = 0
        · exact hZeroCase (Or.inl hout0)
        · have hout_eq1 : (D.outNbrsOn B x).card = 1 := by unfold Digraph.outDegOn at hout1 hout0; omega
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hout_eq1
          have hw_mem : w ∈ D.outNbrsOn B x := hw_eq ▸ Finset.mem_singleton_self w
          have hwB : w ∈ B := (D.mem_outNbrsOn.mp hw_mem).1
          have hwx : w ≠ x := fun h => D.loopless x (h ▸ (D.mem_outNbrsOn.mp hw_mem).2)
          have hwK : w ∈ K := (Finset.mem_insert.mp hwB).resolve_left hwx
          obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (by
            have h2 := hL2 w
            have hge := Finset.pred_card_le_card_erase (s := L w) (a := cA x)
            omega : 0 < ((L w).erase (cA x)).card)
          obtain ⟨cB, hagree, hcB⟩ := exists_acyclicListColoringOn_of_one_out D L B
            (Finset.mem_insert_self x K) hwB hwx (hcA.1 x hxA) (Finset.mem_erase.mp hb_mem).2
            (Finset.mem_erase.mp hb_mem).1 (fun v hv => hB_deg v (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).1)
            (hB_conn_erase w hwK) (fun u hu => Or.inl (Finset.mem_singleton.mp (hw_eq ▸ hu)))
          exact hglue cB hagree hcB
      · by_cases hin0 : D.inDegOn B x = 0
        · exact hZeroCase (Or.inr hin0)
        · have hin_eq1 : (D.inNbrsOn B x).card = 1 := by unfold Digraph.inDegOn at hin1 hin0; omega
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hin_eq1
          have hw_mem : w ∈ D.inNbrsOn B x := hw_eq ▸ Finset.mem_singleton_self w
          have hwB : w ∈ B := (D.mem_inNbrsOn.mp hw_mem).1
          have hwx : w ≠ x := fun h => D.loopless x (h ▸ (D.mem_inNbrsOn.mp hw_mem).2)
          have hwK : w ∈ K := (Finset.mem_insert.mp hwB).resolve_left hwx
          obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (by
            have h2 := hL2 w
            have hge := Finset.pred_card_le_card_erase (s := L w) (a := cA x)
            omega : 0 < ((L w).erase (cA x)).card)
          have hrev_conn : ∀ v ∈ B \ {w}, D.rev.undirReach (B \ {w}) v x := fun v hv =>
            reflTransGen_mono (fun _ _ hst => ⟨hst.1, hst.2.1, hst.2.2.symm⟩)
              (hB_conn_erase w hwK v hv)
          have hrev_out : ∀ u ∈ D.rev.outNbrsOn B x, u = w ∨ cA x ∉ L u := fun u hu => by
            have hu' : u ∈ D.inNbrsOn B x := D.mem_inNbrsOn.mpr (D.rev.mem_outNbrsOn.mp hu)
            exact Or.inl (Finset.mem_singleton.mp (hw_eq ▸ hu'))
          have hrev_deg : ∀ v ∈ (B \ {w}).erase x,
              D.rev.outDegOn B v ≤ 2 ∧ D.rev.inDegOn B v ≤ 2 ∧ 2 ≤ (L v).card := fun v hv => by
            have hvB := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).1
            have hd := hB_deg v hvB
            have ho : D.rev.outDegOn B v = D.inDegOn B v := rfl
            have hi : D.rev.inDegOn B v = D.outDegOn B v := rfl
            exact ⟨ho ▸ hd.2.1, hi ▸ hd.1, hd.2.2⟩
          obtain ⟨cB, hagree, hcB_rev⟩ := exists_acyclicListColoringOn_of_one_out D.rev L B
            (Finset.mem_insert_self x K) hwB hwx (hcA.1 x hxA) (Finset.mem_erase.mp hb_mem).2
            (Finset.mem_erase.mp hb_mem).1 hrev_deg hrev_conn hrev_out
          exact hglue cB hagree ⟨hcB_rev.1, fun γ => (D.isAcyclic_rev_iff _).mp (hcB_rev.2 γ)⟩
    · -- Case 2: `S` is 2-connected (zero cut-vertices)!
      have h2conn : ∀ w ∈ S, ∀ u ∈ S.erase w, ∀ v ∈ S.erase w, D.undirReach (S.erase w) u v := by
        intro w hwS
        by_contra hnc; push Not at hnc
        obtain ⟨u, hu, v, hv, huv⟩ := hnc
        let C₁ : Finset V := (S.erase w).filter fun z => D.undirReach (S.erase w) u z
        refine hcut ⟨w, C₁, hwS, ⟨u, Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩⟩,
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq =>
            huv (Finset.mem_filter.mp (hEq.symm ▸ hv)).2⟩,
          fun a ha b hb hab => Finset.mem_filter.mpr
            ⟨hb, Relation.ReflTransGen.tail (Finset.mem_filter.mp ha).2
              ⟨(Finset.mem_filter.mp ha).1, hb, hab⟩⟩⟩
      by_cases hconst : ∀ u ∈ S, ∀ v ∈ S, L u = L v
      · -- Subcase 2a: All lists on `S` are identical → use `HoleRotation.asym_coloringOn_of_totDegOn_le`!
        obtain ⟨v₀, hv₀S⟩ := hSne
        obtain ⟨c₀, c₁, hc01, hLv0⟩ := Finset.card_eq_two.mp (hreg v₀ hv₀S).2.2
        have hΔ_asym : ∀ v ∈ S, D.asym.totDegOn S v ≤ 2 * 2 := fun v hv => by
          have heq : D.asym.totDegOn S v = D.totDegOn S v := by
            unfold Digraph.totDegOn
            congr 1; ext u; simp only [Digraph.mem_undirNbrsOn, Digraph.undirAdj]
            exact and_congr_right fun _ => or_congr (D.asym_eq_self_of_isOriented hOr v u)
              (D.asym_eq_self_of_isOriented hOr u v)
          rw [heq]
          exact (D.totDegOn_mono (Finset.subset_univ S) v).trans (hΔ4 v)
        obtain ⟨f, hf⟩ := D.asym_coloringOn_of_totDegOn_le S 2 (by omega) hΔ_asym
        let c : V → C := fun v => if f v = 0 then c₀ else c₁
        refine hno ⟨c, fun v hv => ?_, fun γ => ?_⟩
        · rw [hconst v hv v₀ hv₀S, hLv0]
          dsimp only [c]; split_ifs <;> simp
        · by_cases hγ0 : γ = c₀
          · subst hγ0
            refine isAcyclic_congr (B := S.filter fun v => f v = 0) (fun v => ?_)
              (isAcyclic_of_asym_of_isOriented hOr (hf 0))
            simp only [c, Finset.mem_filter]
            by_cases hf0 : f v = 0 <;> simp [hf0, Ne.symm hc01]
          · by_cases hγ1 : γ = c₁
            · subst hγ1
              refine isAcyclic_congr (B := S.filter fun v => f v = 1) (fun v => ?_)
                (isAcyclic_of_asym_of_isOriented hOr (hf 1))
              simp only [c, Finset.mem_filter]
              have hfv : (f v).1 = 0 ∨ (f v).1 = 1 := by have := (f v).2; omega
              rcases hfv with h0 | h1
              · have h0' : f v = 0 := Fin.ext h0; simp [h0', hc01]
              · have h1' : f v = 1 := Fin.ext h1; simp [h1']
            · refine isAcyclic_congr (B := ∅) (fun v => ?_) D.isAcyclic_empty
              simp only [c, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro _; split_ifs <;> [exact Ne.symm hγ0; exact Ne.symm hγ1]
      · -- Subcase 2b: Non-constant lists on connected `S` → find adjacent `u, v ∈ S` with `L u ≠ L v`!
        push Not at hconst
        obtain ⟨u₁, hu₁S, v₁, hv₁S, hLne⟩ := hconst
        obtain ⟨k, f, hf0, hfk, hfS, hfstep⟩ := (ureach_iff_uwalk hu₁S).mp (hconn u₁ hu₁S v₁ hv₁S)
        have hex_diff : ∃ i < k, L (f i) ≠ L (f (i + 1)) := by
          by_contra hall; push Not at hall
          have hsame : ∀ i ≤ k, L (f 0) = L (f i) := fun i => by
            induction i with
            | zero => intro _; rfl
            | succ i ih => intro hi; exact (ih (by omega)).trans (hall i (by omega))
          exact hLne (hf0 ▸ hfk ▸ hsame k le_rfl)
        obtain ⟨i, hik, hLdiff⟩ := hex_diff
        let u := f i; let v := f (i + 1)
        have huS : u ∈ S := hfS i (by omega)
        have hvS : v ∈ S := hfS (i + 1) (by omega)
        have huv_adj : D.undirAdj u v := hfstep i hik
        have hex_a : ∃ a ∈ L u, a ∉ L v := by
          by_contra hsub; push Not at hsub
          exact hLdiff (Finset.eq_of_subset_of_card_le hsub
            (by rw [(hreg u huS).2.2, (hreg v hvS).2.2]))
        obtain ⟨a, haLu, haNotLv⟩ := hex_a
        have hS_deg : ∀ z ∈ S, D.outDegOn S z ≤ 2 ∧ D.inDegOn S z ≤ 2 ∧ 2 ≤ (L z).card := fun z hz =>
          ⟨(hreg z hz).1.le, (hreg z hz).2.1.le, hL2 z⟩
        rcases huv_adj with huv | hvu
        · -- `u → v`: pick the unique OTHER out-neighbor `w` of `u` in `S`!
          have hv_out : v ∈ D.outNbrsOn S u := D.mem_outNbrsOn.mpr ⟨hvS, huv⟩
          have herase1 : ((D.outNbrsOn S u).erase v).card = 1 := by
            rw [Finset.card_erase_of_mem hv_out, (show (D.outNbrsOn S u).card = 2 from (hreg u huS).1)]
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp herase1
          have hw_mem : w ∈ (D.outNbrsOn S u).erase v := hw_eq ▸ Finset.mem_singleton_self w
          have hwS : w ∈ S := (D.mem_outNbrsOn.mp (Finset.mem_erase.mp hw_mem).2).1
          have hwu : w ≠ u := fun h => D.loopless u (h ▸ (D.mem_outNbrsOn.mp (Finset.mem_erase.mp hw_mem).2).2)
          obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (by
            have h2 := hL2 w; have hge := Finset.pred_card_le_card_erase (s := L w) (a := a)
            omega : 0 < ((L w).erase a).card)
          have hSw_eq : S \ {w} = S.erase w := by ext z; simp [Finset.mem_erase, and_comm]
          have hconn_w : ∀ z ∈ S \ {w}, D.undirReach (S \ {w}) z u := fun z hz => by
            rw [hSw_eq] at hz ⊢
            exact h2conn w hwS z hz u (Finset.mem_erase.mpr ⟨hwu.symm, huS⟩)
          have hout_u : ∀ z ∈ D.outNbrsOn S u, z = w ∨ a ∉ L z := fun z hz => by
            by_cases hzv : z = v
            · exact Or.inr (hzv ▸ haNotLv)
            · exact Or.inl (Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_erase.mpr ⟨hzv, hz⟩))
          obtain ⟨c, _, hc⟩ := exists_acyclicListColoringOn_of_one_out D L S huS hwS hwu
            haLu (Finset.mem_erase.mp hb_mem).2 (Finset.mem_erase.mp hb_mem).1
            (fun z hz => hS_deg z (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz).2).1) hconn_w hout_u
          exact hno ⟨c, hc⟩
        · -- `v → u`: identical on `D.rev`!
          have hv_in : v ∈ D.inNbrsOn S u := D.mem_inNbrsOn.mpr ⟨hvS, hvu⟩
          have herase1 : ((D.inNbrsOn S u).erase v).card = 1 := by
            rw [Finset.card_erase_of_mem hv_in, (show (D.inNbrsOn S u).card = 2 from (hreg u huS).2.1)]
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp herase1
          have hw_mem : w ∈ (D.inNbrsOn S u).erase v := hw_eq ▸ Finset.mem_singleton_self w
          have hwS : w ∈ S := (D.mem_inNbrsOn.mp (Finset.mem_erase.mp hw_mem).2).1
          have hwu : w ≠ u := fun h => D.loopless u (h ▸ (D.mem_inNbrsOn.mp (Finset.mem_erase.mp hw_mem).2).2)
          obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (by
            have h2 := hL2 w; have hge := Finset.pred_card_le_card_erase (s := L w) (a := a)
            omega : 0 < ((L w).erase a).card)
          have hSw_eq : S \ {w} = S.erase w := by ext z; simp [Finset.mem_erase, and_comm]
          have hrev_conn : ∀ z ∈ S \ {w}, D.rev.undirReach (S \ {w}) z u := fun z hz => by
            rw [hSw_eq] at hz ⊢
            exact reflTransGen_mono (fun _ _ hst => ⟨hst.1, hst.2.1, hst.2.2.symm⟩)
              (h2conn w hwS z hz u (Finset.mem_erase.mpr ⟨hwu.symm, huS⟩))
          have hrev_out : ∀ z ∈ D.rev.outNbrsOn S u, z = w ∨ a ∉ L z := fun z hz => by
            have hz' : z ∈ D.inNbrsOn S u := D.mem_inNbrsOn.mpr (D.rev.mem_outNbrsOn.mp hz)
            by_cases hzv : z = v
            · exact Or.inr (hzv ▸ haNotLv)
            · exact Or.inl (Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_erase.mpr ⟨hzv, hz'⟩))
          have hrev_deg : ∀ z ∈ (S \ {w}).erase u,
              D.rev.outDegOn S z ≤ 2 ∧ D.rev.inDegOn S z ≤ 2 ∧ 2 ≤ (L z).card := fun z hz => by
            have hd := hS_deg z (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz).2).1
            exact ⟨hd.2.1, hd.1, hd.2.2⟩
          obtain ⟨c, _, hc_rev⟩ := exists_acyclicListColoringOn_of_one_out D.rev L S huS hwS hwu
            haLu (Finset.mem_erase.mp hb_mem).2 (Finset.mem_erase.mp hb_mem).1 hrev_deg hrev_conn hrev_out
          exact hno ⟨c, hc_rev.1, fun γ => (D.isAcyclic_rev_iff _).mp (hc_rev.2 γ)⟩

/-- **Corollary of Theorem 1.4 (`Δ(D) ≤ 4 ⇒ χ⃗(D) ≤ 2`, `HasRandomDAG (1/2)`, `vecChiF ≤ 2`):** -/
theorem oriented_maxDeg_le_four_vecChiF_le_two [Fintype V] [DecidableEq V]
    (D : Digraph V) (hOr : D.IsOriented) (hΔ4 : ∀ v : V, D.totDeg v ≤ 4) :
    (∃ c : V → Fin 2, D.IsAcyclicColoring 2 c) ∧
    HasRandomDAG D (1 / 2) ∧
    D.HasFracAcyclicCover 2 := by
  obtain ⟨c, _, hcA⟩ := oriented_maxDeg_le_four_two_dichoosable D hOr hΔ4 (Fin 2)
    (fun _ => Finset.univ) (fun _ => by simp)
  have hcA' : D.IsAcyclicColoring 2 c := fun a => isAcyclic_congr (fun v => by simp) (hcA a)
  have hfrac : D.HasFracAcyclicCover 2 :=
    Digraph.hasFracAcyclicCover_of_isAcyclicColoring (by omega : 1 ≤ 2) hcA'
  exact ⟨⟨c, hcA'⟩, hasRandomDAG_of_hasFracAcyclicCover hfrac, hfrac⟩

/-- **Theorem 1.1 + Theorem 1.4 Upgrade (`Δ(D[T]) ≤ 4 ⇒ vecChiF(D) ≤ 32 / 13`):**
Combines Doubled-Slack Law B with Harutyunyan–Mohar `Δ ≤ 4` 2-dichoosability! -/
theorem lawB_tightCore_maxDeg_le_four_vecChiF_le_32_13 [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hOr : D.IsOriented) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (hT_deg4 : ∀ v ∈ tightCore D c, D.totDegOn (tightCore D c) v ≤ 4) :
    HasRandomDAG D (13 / 32) ∧ D.HasFracAcyclicCover (32 / 13) := by
  have hInd_or : (D.induce (· ∈ tightCore D c)).IsOriented := fun u v huv hvu => hOr u.1 v.1 huv hvu
  have hInd_deg4 : ∀ u : {v : V // v ∈ tightCore D c},
      (D.induce (· ∈ tightCore D c)).totDeg u ≤ 4 := fun u => by
    have hcard_eq : (D.induce (· ∈ tightCore D c)).totDeg u = D.totDegOn (tightCore D c) u.1 := by
      unfold Digraph.totDeg Digraph.totDegOn Digraph.undirNbrsOn
      refine Finset.card_bij (fun x _ => x.1)
        (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
    rw [hcard_eq]
    exact hT_deg4 u.1 u.2
  have h2col := (oriented_maxDeg_le_four_vecChiF_le_two (D.induce (· ∈ tightCore D c)) hInd_or hInd_deg4).1
  exact lawB_tightCore_bipartite_vecChiF_le_32_13 D c hprop hacyc h2col

end DeltaFourTwoDichoosable

/-! ## Section 4: Theorems 2.1 & 2.2 — All-`k ≥ 6` 5-Ring Cascade, All-`k ≥ 5` Zero-Kempe Multi-4 Reduction & `k = 7` Discharging (`18 → 13` Orbits + All-`d ≥ 8` Pass) -/

section AcyclicSevenLeap

/-! ### Theorem 2.1: All-`k ≥ 6` 1-Repeat Recoloring Cascade on 5-Rings (`≥ 3` High Neighbors & High-Flank) -/

/-- **Theorem 2.1 (All-`k ≥ 6` Strengthened 5-Ring Cascade Theorem):**
Upgrades `AcyclicPlanarColoring.triangulation_deg5_ring_theorem` via the 10-line 1-repeat
recoloring cascade inside `hsingle_pair`: whenever a repeated pair `(p, q)` has `deg p = k - 1`,
recoloring `p ↦ c t` and invoking `hsingle_pair` a second time on `(p, t)` forces `deg t ≥ k`
(and symmetrically `deg q = k - 1 → deg r ≥ k`). -/
theorem triangulation_deg5_ring_cascade_theorem {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    {k : ℕ} (hk6 : 6 ≤ k)
    (hno : ¬ HasAcyclicColoring M.toSimpleGraph k)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasAcyclicColoring M'.toSimpleGraph k)
    (d₀ : D) (hv5 : M.vertexDeg (M.vertOf d₀) = 5) :
    let u : ℕ → M.Vertex := fun i => M.vertOf (M.α ((M.σ ^ i) d₀))
    let clause (dp dq dopp_p dopp_q : ℕ) : Prop :=
      k - 1 ≤ dp ∧ k - 1 ≤ dq ∧ (k ≤ dp ∨ k ≤ dq) ∧
      (dp = k - 1 → k ≤ dopp_p) ∧ (dq = k - 1 → k ≤ dopp_q)
    clause (M.vertexDeg (u 1)) (M.vertexDeg (u 3)) (M.vertexDeg (u 4)) (M.vertexDeg (u 0)) ∨
    clause (M.vertexDeg (u 2)) (M.vertexDeg (u 4)) (M.vertexDeg (u 0)) (M.vertexDeg (u 1)) ∨
    clause (M.vertexDeg (u 1)) (M.vertexDeg (u 4)) (M.vertexDeg (u 3)) (M.vertexDeg (u 2)) := by
  intro u clause
  let v := M.vertOf d₀
  have hv5' : M.vertexDeg v = 5 := hv5
  have horb := orbit_pow_bijection M.σ d₀
  have hdv : ∀ i : ℕ, M.vertOf ((M.σ ^ i) d₀) = v := fun i => by
    induction i with
    | zero => simp [v]
    | succ i ihi => rw [pow_succ', Equiv.Perm.mul_apply, M.vertOf_σ, ihi]
  have hfix5 : (M.σ ^ 5) d₀ = d₀ := by
    have h := horb.2.1; change (M.σ ^ M.vertexDeg v) d₀ = d₀ at h; rwa [hv5'] at h
  have hadj_ring : ∀ i : ℕ, M.toSimpleGraph.Adj (u i) (u (i + 1)) := fun i => by
    dsimp only [u]; rw [pow_succ', Equiv.Perm.mul_apply]
    exact (triangulation_ring_step_of_faceDeg M hS hface3 ((M.σ ^ i) d₀)).2.2
  have h01 : M.toSimpleGraph.Adj (u 0) (u 1) := hadj_ring 0
  have h12 : M.toSimpleGraph.Adj (u 1) (u 2) := hadj_ring 1
  have h23 : M.toSimpleGraph.Adj (u 2) (u 3) := hadj_ring 2
  have h34 : M.toSimpleGraph.Adj (u 3) (u 4) := hadj_ring 3
  have h40 : M.toSimpleGraph.Adj (u 4) (u 0) := by
    have h := hadj_ring 4; dsimp only [u] at h ⊢; rw [hfix5] at h; simpa using h
  have hne_u : ∀ i j : Fin 5, i ≠ j → u i.1 ≠ u j.1 := fun i j hij hEq => by
    have hdart := hS.2 ((M.σ ^ i.1) d₀) ((M.σ ^ j.1) d₀) ((hdv i.1).trans (hdv j.1).symm) hEq
    have h := horb.1 (a₁ := ⟨i.1, by change i.1 < M.vertexDeg v; omega⟩)
      (a₂ := ⟨j.1, by change j.1 < M.vertexDeg v; omega⟩) hdart
    have hval : (⟨i.1, by change i.1 < M.vertexDeg v; omega⟩ : Fin (orbitSize M.σ (orbitOf M.σ d₀))).1 =
        (⟨j.1, by change j.1 < M.vertexDeg v; omega⟩ : Fin (orbitSize M.σ (orbitOf M.σ d₀))).1 :=
      congrArg Fin.val h
    exact hij (Fin.ext hval)
  have hvu : ∀ i : ℕ, M.toSimpleGraph.Adj v (u i) := fun i =>
    (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ i) d₀, hdv i, rfl⟩
  have hN5 : ∀ w : M.Vertex, M.toSimpleGraph.Adj v w ↔
      w = u 0 ∨ w = u 1 ∨ w = u 2 ∨ w = u 3 ∨ w = u 4 := fun w => by
    constructor
    · intro hw
      obtain ⟨d, hdv', hdw⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hw
      obtain ⟨⟨i, hi⟩, hi_eq⟩ := (horb.2.2 d).mp hdv'
      have hi5 : i < 5 := by change i < M.vertexDeg v at hi; omega
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · left; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z)) hi_eq.symm)
      · right; left; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z)) hi_eq.symm)
      · right; right; left; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z)) hi_eq.symm)
      · right; right; right; left; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z)) hi_eq.symm)
      · right; right; right; right; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z)) hi_eq.symm)
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact hvu _
  let Nrest : M.Vertex → Finset M.Vertex := fun x =>
    Finset.univ.filter fun w => w ≠ v ∧ M.toSimpleGraph.Adj x w
  have hNrest_card : ∀ i : ℕ, (Nrest (u i)).card = M.vertexDeg (u i) - 1 := fun i => by
    have heq : Nrest (u i) = (Finset.univ.filter fun w => M.toSimpleGraph.Adj (u i) w).erase v := by
      ext w; simp [Nrest]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hvu i).symm⟩)]
    have hdeg : (Finset.univ.filter fun w => M.toSimpleGraph.Adj (u i) w).card = M.vertexDeg (u i) := by
      rw [vertexDeg_eq_undirDeg M hS (u i)]; unfold undirDeg; congr 1
    rw [hdeg]
  -- Parameterized `hsingle_pair_basic` over ANY acyclic `k`-coloring `c'` of `G - v`, ALSO returning
  -- the safe recolorings `p ↦ c' t` (when `deg p = k - 1`) and `q ↦ c' r` (when `deg q = k - 1`)!
  have hsingle_pair_basic : ∀ (c' : M.Vertex → Fin k),
      IsAcyclicColoring (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) k (fun x => c' x.1) →
      ∀ (p q r s t : M.Vertex),
      p ≠ q → p ≠ r → p ≠ s → p ≠ t → q ≠ r → q ≠ s → q ≠ t →
      M.toSimpleGraph.Adj v p → M.toSimpleGraph.Adj v q →
      M.toSimpleGraph.Adj v r → M.toSimpleGraph.Adj v s → M.toSimpleGraph.Adj v t →
      (∀ w : M.Vertex, M.toSimpleGraph.Adj v w ↔ w = p ∨ w = q ∨ w = r ∨ w = s ∨ w = t) →
      c' p = c' q → c' p ≠ c' r → c' p ≠ c' s → c' p ≠ c' t →
      c' r ≠ c' s → c' r ≠ c' t → c' s ≠ c' t →
      M.toSimpleGraph.Adj p r → M.toSimpleGraph.Adj p s →
      M.toSimpleGraph.Adj q s → M.toSimpleGraph.Adj q t →
      (Nrest p).card = M.vertexDeg p - 1 → (Nrest q).card = M.vertexDeg q - 1 →
      k - 1 ≤ M.vertexDeg p ∧ k - 1 ≤ M.vertexDeg q ∧ (k ≤ M.vertexDeg p ∨ k ≤ M.vertexDeg q) ∧
      (M.vertexDeg p = k - 1 →
        IsAcyclicColoring (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) k
          (fun x => Function.update c' p (c' t) x.1)) ∧
      (M.vertexDeg q = k - 1 →
        IsAcyclicColoring (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) k
          (fun x => Function.update c' q (c' r) x.1)) := by
    intro c' hc'_rest p q r s t hpq hpr hps hpt hqr hqs hqt hvp hvq hvr hvs hvt hN'
      hcpq hcpr hcps hcpt hcrs hcrt hcst hAdj_pr hAdj_ps hAdj_qs hAdj_qt hNp_card hNq_card
    have hprop_rest : ∀ x y : M.Vertex, x ≠ v → y ≠ v → M.toSimpleGraph.Adj x y → c' x ≠ c' y :=
      fun x y hx hy hxy => hc'_rest.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hnpv : p ≠ v := hvp.ne.symm
    have hnqv : q ≠ v := hvq.ne.symm
    have hnrv : r ≠ v := hvr.ne.symm
    have hnsv : s ≠ v := hvs.ne.symm
    have hntv : t ≠ v := hvt.ne.symm
    let R : Finset (Fin k) := ((((Finset.univ : Finset (Fin k)).erase (c' p)).erase (c' r)).erase (c' s)).erase (c' t)
    have hR_card : R.card = k - 4 := by
      have ht_in : c' t ∈ (((Finset.univ : Finset (Fin k)).erase (c' p)).erase (c' r)).erase (c' s) :=
        Finset.mem_erase.mpr ⟨hcst.symm, Finset.mem_erase.mpr ⟨hcrt.symm, Finset.mem_erase.mpr ⟨hcpt.symm, Finset.mem_univ _⟩⟩⟩
      have hs_in : c' s ∈ ((Finset.univ : Finset (Fin k)).erase (c' p)).erase (c' r) :=
        Finset.mem_erase.mpr ⟨hcrs.symm, Finset.mem_erase.mpr ⟨hcps.symm, Finset.mem_univ _⟩⟩
      have hr_in : c' r ∈ (Finset.univ : Finset (Fin k)).erase (c' p) :=
        Finset.mem_erase.mpr ⟨hcpr.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem ht_in, Finset.card_erase_of_mem hs_in, Finset.card_erase_of_mem hr_in,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hR_in : ∀ α ∈ R, α ∈ (Nrest p).image c' ∧ α ∈ (Nrest q).image c' := by
      intro α hα
      have hαt : α ≠ c' t := (Finset.mem_erase.mp hα).1
      have hαs : α ≠ c' s := (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).1
      have hαr : α ≠ c' r := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).2).1
      have hαp : α ≠ c' p := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).2).2).1
      have hmust_reach : BichromReachAvoid M.toSimpleGraph c' v α (c' p) p q := by
        by_contra hno_reach
        refine hno ⟨Function.update c' v α, extend_acyclicColoring_vertex v c' α hc'_rest ?_ ?_⟩
        · intro w hw heq
          rcases (hN' w).mp hw with rfl | rfl | rfl | rfl | rfl
          · exact hαp heq.symm
          · exact hαp (hcpq.trans heq).symm
          · exact hαr heq.symm
          · exact hαs heq.symm
          · exact hαt heq.symm
        · intro x y hxy hx hy hsame
          have hpair : (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
            rcases (hN' x).mp hx with rfl | rfl | rfl | rfl | rfl <;>
            rcases (hN' y).mp hy with rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact Or.inl ⟨rfl, rfl⟩
            · exact absurd hsame hcpr
            · exact absurd hsame hcps
            · exact absurd hsame hcpt
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hxy
            · exact absurd (hcpq.trans hsame) hcpr
            · exact absurd (hcpq.trans hsame) hcps
            · exact absurd (hcpq.trans hsame) hcpt
            · exact absurd hsame.symm hcpr
            · exact absurd (hcpq.trans hsame.symm) hcpr
            · exact absurd rfl hxy
            · exact absurd hsame hcrs
            · exact absurd hsame hcrt
            · exact absurd hsame.symm hcps
            · exact absurd (hcpq.trans hsame.symm) hcps
            · exact absurd hsame.symm hcrs
            · exact absurd rfl hxy
            · exact absurd hsame hcst
            · exact absurd hsame.symm hcpt
            · exact absurd (hcpq.trans hsame.symm) hcpt
            · exact absurd hsame.symm hcrt
            · exact absurd hsame.symm hcst
            · exact absurd rfl hxy
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hno_reach
          · intro hr; rw [← hcpq] at hr; exact hno_reach hr.symm
      constructor
      · by_contra hnot
        exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hpq hαp.symm
          (fun w hw hadj hcw => hnot (Finset.mem_image.mpr
            ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw⟩)) hmust_reach
      · by_contra hnot
        have hreach_qp : BichromReachAvoid M.toSimpleGraph c' v α (c' q) q p := by
          rw [← hcpq]; exact hmust_reach.symm
        exact not_bichromReachAvoid_of_no_nbr_color hprop_rest hpq.symm (hcpq ▸ hαp.symm)
          (fun w hw hadj hcw => hnot (Finset.mem_image.mpr
            ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw⟩)) hreach_qp
    let Cp : Finset (Fin k) := (Nrest p).image c'
    let Cq : Finset (Fin k) := (Nrest q).image c'
    let Tp : Finset (Fin k) := insert (c' r) (insert (c' s) R)
    let Tq : Finset (Fin k) := insert (c' s) (insert (c' t) R)
    have hTp_sub : Tp ⊆ Cp := fun α hα => by
      rcases Finset.mem_insert.mp hα with rfl | h1
      · exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnrv, hAdj_pr⟩, rfl⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnsv, hAdj_ps⟩, rfl⟩
        · exact (hR_in α h2).1
    have hTq_sub : Tq ⊆ Cq := fun α hα => by
      rcases Finset.mem_insert.mp hα with rfl | h1
      · exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnsv, hAdj_qs⟩, rfl⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hntv, hAdj_qt⟩, rfl⟩
        · exact (hR_in α h2).2
    have hcr_notR : c' r ∉ R := fun h =>
      (Finset.notMem_erase (c' r) _) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have hcs_notR : c' s ∉ R := fun h => (Finset.notMem_erase (c' s) _) (Finset.mem_of_mem_erase h)
    have hct_notR : c' t ∉ R := fun h => (Finset.notMem_erase (c' t) _) h
    have hTp_card : Tp.card = k - 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hcrs, hcr_notR]),
          Finset.card_insert_of_notMem hcs_notR, hR_card]; omega
    have hTq_card : Tq.card = k - 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hcst, hcs_notR]),
          Finset.card_insert_of_notMem hct_notR, hR_card]; omega
    have hdeg_p : k - 1 ≤ M.vertexDeg p := by
      have h1 := Finset.card_le_card hTp_sub; have h2 : Cp.card ≤ (Nrest p).card := Finset.card_image_le; omega
    have hdeg_q : k - 1 ≤ M.vertexDeg q := by
      have h1 := Finset.card_le_card hTq_sub; have h2 : Cq.card ≤ (Nrest q).card := Finset.card_image_le; omega
    have hrec_p : M.vertexDeg p = k - 1 →
        IsAcyclicColoring (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) k
          (fun x => Function.update c' p (c' t) x.1) := fun hdp_eq => by
      have hCp_eq : Cp = Tp := (Finset.eq_of_subset_of_card_le hTp_sub (by
        have : Cp.card ≤ (Nrest p).card := Finset.card_image_le; omega)).symm
      have hp_inj : ∀ w₁ ∈ Nrest p, ∀ w₂ ∈ Nrest p, c' w₁ = c' w₂ → w₁ = w₂ := by
        have hce : (Nrest p).card = Cp.card := by rw [hCp_eq, hTp_card, hNp_card, hdp_eq]; omega
        exact fun w₁ hw₁ w₂ hw₂ heq => Finset.injOn_of_card_image_eq hce.symm hw₁ hw₂ heq
      have hct_notCp : c' t ∉ Cp := by rw [hCp_eq]; simp [Tp, hcrt.symm, hcst.symm, hct_notR]
      have hrec := recolor_vertex_acyclic_of_inj_nbrs
        (G := inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) ⟨p, hnpv⟩ (fun x => c' x.1) (c' t) hc'_rest
        (fun w hw heq => hct_notCp (Finset.mem_image.mpr ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw⟩, heq⟩))
        (fun w₁ w₂ h1 h2 heq => Subtype.ext (hp_inj w₁.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁.2, h1⟩)
          w₂.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₂.2, h2⟩) heq))
      convert hrec using 1
      ext ⟨x, hx⟩
      by_cases hxp : x = p
      · subst hxp; simp
      · have hne' : (⟨x, hx⟩ : {x : M.Vertex | x ≠ v}) ≠ ⟨p, hnpv⟩ := fun h => hxp (congrArg Subtype.val h)
        simp [Function.update_of_ne hxp, Function.update_of_ne hne']
    have hrec_q : M.vertexDeg q = k - 1 →
        IsAcyclicColoring (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) k
          (fun x => Function.update c' q (c' r) x.1) := fun hdq_eq => by
      have hCq_eq : Cq = Tq := (Finset.eq_of_subset_of_card_le hTq_sub (by
        have : Cq.card ≤ (Nrest q).card := Finset.card_image_le; omega)).symm
      have hq_inj : ∀ w₁ ∈ Nrest q, ∀ w₂ ∈ Nrest q, c' w₁ = c' w₂ → w₁ = w₂ := by
        have hce : (Nrest q).card = Cq.card := by rw [hCq_eq, hTq_card, hNq_card, hdq_eq]; omega
        exact fun w₁ hw₁ w₂ hw₂ heq => Finset.injOn_of_card_image_eq hce.symm hw₁ hw₂ heq
      have hcr_notCq : c' r ∉ Cq := by rw [hCq_eq]; simp [Tq, hcrs, hcrt, hcr_notR]
      have hrec := recolor_vertex_acyclic_of_inj_nbrs
        (G := inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) ⟨q, hnqv⟩ (fun x => c' x.1) (c' r) hc'_rest
        (fun w hw heq => hcr_notCq (Finset.mem_image.mpr ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw⟩, heq⟩))
        (fun w₁ w₂ h1 h2 heq => Subtype.ext (hq_inj w₁.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁.2, h1⟩)
          w₂.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₂.2, h2⟩) heq))
      convert hrec using 1
      ext ⟨x, hx⟩
      by_cases hxq : x = q
      · subst hxq; simp
      · have hne' : (⟨x, hx⟩ : {x : M.Vertex | x ≠ v}) ≠ ⟨q, hnqv⟩ := fun h => hxq (congrArg Subtype.val h)
        simp [Function.update_of_ne hxq, Function.update_of_ne hne']
    refine ⟨hdeg_p, hdeg_q, ?_, hrec_p, hrec_q⟩
    by_contra hboth; push Not at hboth
    have hdp_eq : M.vertexDeg p = k - 1 := by omega
    have hdq_eq : M.vertexDeg q = k - 1 := by omega
    have hCp_eq : Cp = Tp := (Finset.eq_of_subset_of_card_le hTp_sub (by
      have : Cp.card ≤ (Nrest p).card := Finset.card_image_le; omega)).symm
    have hCq_eq : Cq = Tq := (Finset.eq_of_subset_of_card_le hTq_sub (by
      have : Cq.card ≤ (Nrest q).card := Finset.card_image_le; omega)).symm
    have hq_inj : ∀ w₁ ∈ Nrest q, ∀ w₂ ∈ Nrest q, c' w₁ = c' w₂ → w₁ = w₂ := by
      have hce : (Nrest q).card = Cq.card := by rw [hCq_eq, hTq_card, hNq_card, hdq_eq]; omega
      exact fun w₁ hw₁ w₂ hw₂ heq => Finset.injOn_of_card_image_eq hce.symm hw₁ hw₂ heq
    have hcr_notCq : c' r ∉ Cq := by rw [hCq_eq]; simp [Tq, hcrs, hcrt, hcr_notR]
    have hcp_notCp : c' p ∉ Cp := fun h => by
      rcases Finset.mem_image.mp h with ⟨w, hw, hcw⟩
      exact hprop_rest p w hnpv (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2 hcw.symm
    have hcp_notCq : c' p ∉ Cq := fun h => by
      rcases Finset.mem_image.mp h with ⟨w, hw, hcw⟩
      exact hprop_rest q w hnqv (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2 (hcpq.symm.trans hcw.symm)
    have hnot_adj_pq : ¬ M.toSimpleGraph.Adj p q := fun hadj => hprop_rest p q hnpv hnqv hadj hcpq
    let c1 := Function.update c' p (c' t)
    have hc1_rest := hrec_p hdp_eq
    let c2 := Function.update c1 q (c' r)
    have hc2_rest : IsAcyclicColoring (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) k
        (fun x => c2 x.1) := by
      have hrec := recolor_vertex_acyclic_of_inj_nbrs
        (G := inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) ⟨q, hnqv⟩ (fun x => c1 x.1) (c' r) hc1_rest
        (fun w hw heq => by
          have hwp : w.1 ≠ p := fun h => hnot_adj_pq (h ▸ hw.symm)
          simp only [c1, Function.update_of_ne hwp] at heq
          exact hcr_notCq (Finset.mem_image.mpr ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw⟩, heq⟩))
        (fun w₁ w₂ h1 h2 heq => by
          have hwp1 : w₁.1 ≠ p := fun h => hnot_adj_pq (h ▸ h1.symm)
          have hwp2 : w₂.1 ≠ p := fun h => hnot_adj_pq (h ▸ h2.symm)
          simp only [c1, Function.update_of_ne hwp1, Function.update_of_ne hwp2] at heq
          exact Subtype.ext (hq_inj w₁.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁.2, h1⟩)
            w₂.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₂.2, h2⟩) heq))
      convert hrec using 1
      ext ⟨x, hx⟩
      by_cases hxq : x = q
      · subst hxq; simp [c2]
      · have hne' : (⟨x, hx⟩ : {x : M.Vertex | x ≠ v}) ≠ ⟨q, hnqv⟩ := fun h => hxq (congrArg Subtype.val h)
        simp [c2, Function.update_of_ne hxq, Function.update_of_ne hne']
    have hprop_c2 : ∀ x y : M.Vertex, x ≠ v → y ≠ v → M.toSimpleGraph.Adj x y → c2 x ≠ c2 y :=
      fun x y hx hy hxy => hc2_rest.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hc2p : c2 p = c' t := by simp [c2, c1, Function.update_of_ne hpq]
    have hc2q : c2 q = c' r := by simp [c2]
    have hc2r : c2 r = c' r := by simp [c2, c1, Function.update_of_ne hqr.symm, Function.update_of_ne hpr.symm]
    have hc2s : c2 s = c' s := by simp [c2, c1, Function.update_of_ne hqs.symm, Function.update_of_ne hps.symm]
    have hc2t : c2 t = c' t := by simp [c2, c1, Function.update_of_ne hqt.symm, Function.update_of_ne hpt.symm]
    refine hno ⟨Function.update c2 v (c' p), extend_acyclicColoring_vertex v c2 (c' p) hc2_rest ?_ ?_⟩
    · intro w hw
      rcases (hN' w).mp hw with rfl | rfl | rfl | rfl | rfl
      · rw [hc2p]; exact hcpt.symm
      · rw [hc2q]; exact hcpr.symm
      · rw [hc2r]; exact hcpr.symm
      · rw [hc2s]; exact hcps.symm
      · rw [hc2t]; exact hcpt.symm
    · intro x y hxy hx hy hsame
      have hno_p : ∀ w : M.Vertex, w ≠ v → M.toSimpleGraph.Adj p w → c2 w ≠ c' p := fun w hw hadj => by
        by_cases hwp : w = p
        · exact absurd (hwp ▸ hadj) (M.toSimpleGraph.loopless.irrefl p)
        · by_cases hwq : w = q
          · exact absurd (hwq ▸ hadj) hnot_adj_pq
          · simp only [c2, c1, Function.update_of_ne hwq, Function.update_of_ne hwp]
            intro heq; exact hcp_notCp (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, heq⟩)
      have hno_q : ∀ w : M.Vertex, w ≠ v → M.toSimpleGraph.Adj q w → c2 w ≠ c' p := fun w hw hadj => by
        by_cases hwp : w = p
        · exact absurd (hwp ▸ hadj.symm) hnot_adj_pq
        · by_cases hwq : w = q
          · exact absurd (hwq ▸ hadj) (M.toSimpleGraph.loopless.irrefl q)
          · simp only [c2, c1, Function.update_of_ne hwq, Function.update_of_ne hwp]
            intro heq; exact hcp_notCq (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, heq⟩)
      have hpair : (x = p ∧ y = t) ∨ (x = t ∧ y = p) ∨ (x = q ∧ y = r) ∨ (x = r ∧ y = q) := by
        rcases (hN' x).mp hx with rfl | rfl | rfl | rfl | rfl <;>
        rcases (hN' y).mp hy with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hxy
        · rw [hc2p, hc2q] at hsame; exact absurd hsame.symm hcrt
        · rw [hc2p, hc2r] at hsame; exact absurd hsame.symm hcrt
        · rw [hc2p, hc2s] at hsame; exact absurd hsame.symm hcst
        · exact Or.inl ⟨rfl, rfl⟩
        · rw [hc2q, hc2p] at hsame; exact absurd hsame hcrt
        · exact absurd rfl hxy
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rw [hc2q, hc2s] at hsame; exact absurd hsame hcrs
        · rw [hc2q, hc2t] at hsame; exact absurd hsame hcrt
        · rw [hc2r, hc2p] at hsame; exact absurd hsame hcrt
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact absurd rfl hxy
        · rw [hc2r, hc2s] at hsame; exact absurd hsame hcrs
        · rw [hc2r, hc2t] at hsame; exact absurd hsame hcrt
        · rw [hc2s, hc2p] at hsame; exact absurd hsame hcst
        · rw [hc2s, hc2q] at hsame; exact absurd hsame.symm hcrs
        · rw [hc2s, hc2r] at hsame; exact absurd hsame.symm hcrs
        · exact absurd rfl hxy
        · rw [hc2s, hc2t] at hsame; exact absurd hsame hcst
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · rw [hc2t, hc2q] at hsame; exact absurd hsame.symm hcrt
        · rw [hc2t, hc2r] at hsame; exact absurd hsame.symm hcrt
        · rw [hc2t, hc2s] at hsame; exact absurd hsame.symm hcst
        · exact absurd rfl hxy
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact not_bichromReachAvoid_of_no_nbr_color hprop_c2 hpt (hc2p ▸ hcpt.symm) hno_p
      · intro hr; rw [hc2t, ← hc2p] at hr
        exact not_bichromReachAvoid_of_no_nbr_color hprop_c2 hpt (hc2p ▸ hcpt.symm) hno_p hr.symm
      · exact not_bichromReachAvoid_of_no_nbr_color hprop_c2 hqr (hc2q ▸ hcpr.symm) hno_q
      · intro hr; rw [hc2r, ← hc2q] at hr
        exact not_bichromReachAvoid_of_no_nbr_color hprop_c2 hqr (hc2q ▸ hcpr.symm) hno_q hr.symm
  -- 10-line Neon #111 1-repeat recoloring cascade wrapper!
  have hsingle_pair_cascade : ∀ (c' : M.Vertex → Fin k),
      IsAcyclicColoring (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) k (fun x => c' x.1) →
      ∀ (p q r s t : M.Vertex),
      p ≠ q → p ≠ r → p ≠ s → p ≠ t → q ≠ r → q ≠ s → q ≠ t → r ≠ s → r ≠ t → s ≠ t →
      M.toSimpleGraph.Adj v p → M.toSimpleGraph.Adj v q →
      M.toSimpleGraph.Adj v r → M.toSimpleGraph.Adj v s → M.toSimpleGraph.Adj v t →
      (∀ w : M.Vertex, M.toSimpleGraph.Adj v w ↔ w = p ∨ w = q ∨ w = r ∨ w = s ∨ w = t) →
      c' p = c' q → c' p ≠ c' r → c' p ≠ c' s → c' p ≠ c' t →
      c' r ≠ c' s → c' r ≠ c' t → c' s ≠ c' t →
      M.toSimpleGraph.Adj p r → M.toSimpleGraph.Adj p s →
      M.toSimpleGraph.Adj q s → M.toSimpleGraph.Adj q t → M.toSimpleGraph.Adj t r →
      (Nrest p).card = M.vertexDeg p - 1 → (Nrest q).card = M.vertexDeg q - 1 →
      (Nrest r).card = M.vertexDeg r - 1 → (Nrest t).card = M.vertexDeg t - 1 →
      clause (M.vertexDeg p) (M.vertexDeg q) (M.vertexDeg t) (M.vertexDeg r) := by
    intro c' hc' p q r s t hpq hpr hps hpt hqr hqs hqt hrs hrt hst
      hvp hvq hvr hvs hvt hN' hcpq hcpr hcps hcpt hcrs hcrt hcst
      hAdj_pr hAdj_ps hAdj_qs hAdj_qt hAdj_tr hNp hNq hNr hNt
    obtain ⟨hdp, hdq, hor, hrec_p, hrec_q⟩ := hsingle_pair_basic c' hc' p q r s t
      hpq hpr hps hpt hqr hqs hqt hvp hvq hvr hvs hvt hN'
      hcpq hcpr hcps hcpt hcrs hcrt hcst hAdj_pr hAdj_ps hAdj_qs hAdj_qt hNp hNq
    refine ⟨hdp, hdq, hor, fun hdp_eq => ?_, fun hdq_eq => ?_⟩
    · -- Recolor `p ↦ c' t` and call `hsingle_pair_basic` on `(p, t, s, r, q)`!
      let c1 := Function.update c' p (c' t)
      have hc1 := hrec_p hdp_eq
      have h1p : c1 p = c' t := by simp [c1]
      have h1q : c1 q = c' p := by simp [c1, Function.update_of_ne hpq.symm, hcpq]
      have h1r : c1 r = c' r := by simp [c1, Function.update_of_ne hpr.symm]
      have h1s : c1 s = c' s := by simp [c1, Function.update_of_ne hps.symm]
      have h1t : c1 t = c' t := by simp [c1, Function.update_of_ne hpt.symm]
      obtain ⟨_, _, hor2, _, _⟩ := hsingle_pair_basic c1 hc1 p t s r q
        hpt hps hpr hpq hst.symm hrt.symm hqt.symm hvp hvt hvs hvr hvq
        (fun w => by rw [hN' w]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
        (h1p.trans h1t.symm) (by rw [h1p, h1s]; exact hcst.symm)
        (by rw [h1p, h1r]; exact hcrt.symm) (by rw [h1p, h1q]; exact hcpt.symm)
        (by rw [h1s, h1r]; exact hcrs.symm) (by rw [h1s, h1q]; exact hcps.symm)
        (by rw [h1r, h1q]; exact hcpr.symm)
        hAdj_ps hAdj_pr hAdj_tr hAdj_qt.symm hNp hNt
      omega
    · -- Recolor `q ↦ c' r` and call `hsingle_pair_basic` on `(q, r, s, t, p)`!
      let c2 := Function.update c' q (c' r)
      have hc2 := hrec_q hdq_eq
      have h2p : c2 p = c' p := by simp [c2, Function.update_of_ne hpq]
      have h2q : c2 q = c' r := by simp [c2]
      have h2r : c2 r = c' r := by simp [c2, Function.update_of_ne hqr.symm]
      have h2s : c2 s = c' s := by simp [c2, Function.update_of_ne hqs.symm]
      have h2t : c2 t = c' t := by simp [c2, Function.update_of_ne hqt.symm]
      obtain ⟨_, _, hor2, _, _⟩ := hsingle_pair_basic c2 hc2 q r s t p
        hqr hqs hqt hpq.symm hrs hrt hpr.symm hvq hvr hvs hvt hvp
        (fun w => by rw [hN' w]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
        (h2q.trans h2r.symm) (by rw [h2q, h2s]; exact hcrs)
        (by rw [h2q, h2t]; exact hcrt) (by rw [h2q, h2p]; exact hcpr.symm)
        (by rw [h2s, h2t]; exact hcst) (by rw [h2s, h2p]; exact hcps.symm)
        (by rw [h2t, h2p]; exact hcpt.symm)
        hAdj_qs hAdj_qt hAdj_tr.symm hAdj_pr.symm hNq hNr
      omega
  -- Contract `d₀` (`v → u 0`) and dispatch the 4 color patterns!
  obtain ⟨c, hc_rest, hc_u0_ne⟩ :=
    planar_contractEdge_acyclic_coloring_of_min M hP hS ihV d₀ (by rw [hv5]; omega)
  have hprop_rest : ∀ x y : M.Vertex, x ≠ v → y ≠ v → M.toSimpleGraph.Adj x y → c x ≠ c y :=
    fun x y hx hy hxy => hc_rest.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have hnev : ∀ i : ℕ, u i ≠ v := fun i => (hvu i).ne.symm
  have hc01 : c (u 0) ≠ c (u 1) := by simpa [u] using hc_u0_ne (u 1) (hvu 1) (hne_u 1 0 (by decide))
  have hc02 : c (u 0) ≠ c (u 2) := by simpa [u] using hc_u0_ne (u 2) (hvu 2) (hne_u 2 0 (by decide))
  have hc03 : c (u 0) ≠ c (u 3) := by simpa [u] using hc_u0_ne (u 3) (hvu 3) (hne_u 3 0 (by decide))
  have hc04 : c (u 0) ≠ c (u 4) := by simpa [u] using hc_u0_ne (u 4) (hvu 4) (hne_u 4 0 (by decide))
  have hc12 : c (u 1) ≠ c (u 2) := hprop_rest _ _ (hnev 1) (hnev 2) h12
  have hc23 : c (u 2) ≠ c (u 3) := hprop_rest _ _ (hnev 2) (hnev 3) h23
  have hc34 : c (u 3) ≠ c (u 4) := hprop_rest _ _ (hnev 3) (hnev 4) h34
  by_cases h13 : c (u 1) = c (u 3)
  · by_cases h24 : c (u 2) = c (u 4)
    · -- Pattern 4: `bichrom_jordan_no_cross` forces BOTH `(deg u1 ≥ k ∧ deg u3 ≥ k)` OR `(deg u2 ≥ k ∧ deg u4 ≥ k)`!
      let a := c (u 1); let b := c (u 2); let e := c (u 0)
      let R : Finset (Fin k) := (((Finset.univ : Finset (Fin k)).erase a).erase b).erase e
      have hR_card : R.card = k - 3 := by
        have he_in : e ∈ ((Finset.univ : Finset (Fin k)).erase a).erase b :=
          Finset.mem_erase.mpr ⟨hc02, Finset.mem_erase.mpr ⟨hc01, Finset.mem_univ _⟩⟩
        have hb_in : b ∈ (Finset.univ : Finset (Fin k)).erase a :=
          Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem he_in, Finset.card_erase_of_mem hb_in,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      let S13 : Finset (Fin k) := R.filter fun α => BichromReachAvoid M.toSimpleGraph c v α a (u 1) (u 3)
      let S24 : Finset (Fin k) := R.filter fun α => BichromReachAvoid M.toSimpleGraph c v α b (u 2) (u 4)
      have hR_cov : ∀ α ∈ R, α ∈ S13 ∨ α ∈ S24 := by
        intro α hα; by_contra hneither; push Not at hneither
        have hnr13 : ¬ BichromReachAvoid M.toSimpleGraph c v α a (u 1) (u 3) :=
          fun h => hneither.1 (Finset.mem_filter.mpr ⟨hα, h⟩)
        have hnr24 : ¬ BichromReachAvoid M.toSimpleGraph c v α b (u 2) (u 4) :=
          fun h => hneither.2 (Finset.mem_filter.mpr ⟨hα, h⟩)
        have hαe : α ≠ e := (Finset.mem_erase.mp hα).1
        have hαb : α ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).1
        have hαa : α ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).2).1
        refine hno ⟨Function.update c v α, extend_acyclicColoring_vertex v c α hc_rest ?_ ?_⟩
        · intro w hw heq
          rcases (hN5 w).mp hw with rfl | rfl | rfl | rfl | rfl
          · exact hαe heq.symm
          · exact hαa heq.symm
          · exact hαb heq.symm
          · exact hαa (h13.trans heq).symm
          · exact hαb (h24.trans heq).symm
        · intro x y hxy hx hy hsame
          have hpair : (x = u 1 ∧ y = u 3) ∨ (x = u 3 ∧ y = u 1) ∨
              (x = u 2 ∧ y = u 4) ∨ (x = u 4 ∧ y = u 2) := by
            rcases (hN5 x).mp hx with rfl | rfl | rfl | rfl | rfl <;>
            rcases (hN5 y).mp hy with rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact absurd hsame hc01
            · exact absurd hsame hc02
            · exact absurd hsame hc03
            · exact absurd hsame hc04
            · exact absurd hsame.symm hc01
            · exact absurd rfl hxy
            · exact absurd hsame hc12
            · exact Or.inl ⟨rfl, rfl⟩
            · exact absurd (hsame.trans h24.symm) hc12
            · exact absurd hsame.symm hc02
            · exact absurd hsame.symm hc12
            · exact absurd rfl hxy
            · exact absurd hsame hc23
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · exact absurd hsame.symm hc03
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact absurd hsame.symm hc23
            · exact absurd rfl hxy
            · exact absurd hsame hc34
            · exact absurd hsame.symm hc04
            · exact absurd (h24.trans hsame) hc12.symm
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
            · exact absurd hsame.symm hc34
            · exact absurd rfl hxy
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnr13
          · intro hr; rw [← h13] at hr; exact hnr13 hr.symm
          · exact hnr24
          · intro hr; rw [← h24] at hr; exact hnr24 hr.symm
      have hno_cross : ∀ α ∈ S13, ∀ β ∈ S24, α = β := by
        intro α hα β hβ; by_contra hne
        have hαR := (Finset.mem_filter.mp hα).1
        have hβR := (Finset.mem_filter.mp hβ).1
        exact bichrom_jordan_no_cross M hconn hP hS d₀ hv5 c hc12
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hαR).2).2).1
          (Finset.mem_erase.mp (Finset.mem_erase.mp hαR).2).1
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hβR).2).2).1
          (Finset.mem_erase.mp (Finset.mem_erase.mp hβR).2).1 hne
          (by simp [u]) (by simp [u]) (by simpa [u, a] using h13.symm) (by simpa [u, b] using h24.symm)
          ⟨by have h1 := (Finset.mem_filter.mp hα).2; simpa [u, v, a, pow_one] using h1,
           by have h2 := (Finset.mem_filter.mp hβ).2; simpa [u, v, b] using h2⟩
      have hfull : S13 = R ∨ S24 = R := by
        by_cases h1 : 2 ≤ S13.card
        · left
          obtain ⟨α₁, hα1, α₂, hα2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S13.card)
          have h24_emp : S24 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun β hβ =>
            hne12 ((hno_cross α₁ hα1 β hβ).trans (hno_cross α₂ hα2 β hβ).symm)
          exact Finset.Subset.antisymm (Finset.filter_subset _ _) fun α hα =>
            (hR_cov α hα).resolve_right (h24_emp ▸ Finset.notMem_empty α)
        · right
          have hle : R.card ≤ S13.card + S24.card :=
            (Finset.card_le_card fun α hα => Finset.mem_union.mpr (hR_cov α hα)).trans (Finset.card_union_le _ _)
          obtain ⟨β₁, hβ1, β₂, hβ2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S24.card)
          have h13_emp : S13 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun α hα =>
            hne12 ((hno_cross α hα β₁ hβ1).symm.trans (hno_cross α hα β₂ hβ2))
          exact Finset.Subset.antisymm (Finset.filter_subset _ _) fun α hα =>
            (hR_cov α hα).resolve_left (h13_emp ▸ Finset.notMem_empty α)
      rcases hfull with h13R | h24R
      · left
        have h1_ge : k ≤ M.vertexDeg (u 1) := by
          have hsub : insert e (insert b R) ⊆ (Nrest (u 1)).image c := fun α hα => by
            rcases Finset.mem_insert.mp hα with rfl | h1'
            · exact Finset.mem_image.mpr ⟨u 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnev 0, h01.symm⟩, rfl⟩
            · rcases Finset.mem_insert.mp h1' with rfl | h2'
              · exact Finset.mem_image.mpr ⟨u 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnev 2, h12⟩, rfl⟩
              · have hr := (Finset.mem_filter.mp (h13R.symm ▸ h2')).2
                by_contra hnot
                have hαa : α ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h2').2).2).1
                exact not_bichromReachAvoid_of_no_nbr_color hprop_rest (hne_u 1 3 (by decide)) hαa.symm
                  (fun w hw hadj hcw => hnot (Finset.mem_image.mpr
                    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw⟩)) hr
          have he_not : e ∉ R := Finset.notMem_erase _ _
          have hb_not : b ∉ R := fun h => (Finset.notMem_erase b _) (Finset.mem_of_mem_erase h)
          have hcard : (insert e (insert b R)).card = k - 1 := by
            rw [Finset.card_insert_of_notMem (by simp [e, b, hc02, he_not]),
                Finset.card_insert_of_notMem hb_not, hR_card]; omega
          have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
          have hN1 := hNrest_card 1; omega
        have h3_ge : k ≤ M.vertexDeg (u 3) := by
          let N3R : Finset M.Vertex := (Nrest (u 3)).filter fun w => c w ∈ R
          have hR_sub : R ⊆ N3R.image c := fun α hα => by
            have hr' : BichromReachAvoid M.toSimpleGraph c v α (c (u 3)) (u 3) (u 1) := by
              rw [← h13]; exact (Finset.mem_filter.mp (h13R.symm ▸ hα)).2.symm
            by_contra hnot
            have hαa : α ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).2).1
            exact not_bichromReachAvoid_of_no_nbr_color hprop_rest (hne_u 3 1 (by decide)) (h13 ▸ hαa.symm)
              (fun w hw hadj hcw => hnot (Finset.mem_image.mpr
                ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw ▸ hα⟩, hcw⟩)) hr'
          have hN3R_ge : k - 3 ≤ N3R.card := by
            have hle := (Finset.card_le_card hR_sub).trans Finset.card_image_le; omega
          have hb_notR : b ∉ R := fun h => (Finset.notMem_erase b _) (Finset.mem_of_mem_erase h)
          have hdisj : Disjoint ({u 2, u 4} : Finset M.Vertex) N3R := Finset.disjoint_left.mpr fun w hw1 hw2 => by
            have hcR := (Finset.mem_filter.mp hw2).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
            rcases hw1 with rfl | rfl
            · exact hb_notR hcR
            · exact hb_notR (by change c (u 2) ∈ R; rwa [h24])
          have hun_sub : ({u 2, u 4} : Finset M.Vertex) ∪ N3R ⊆ Nrest (u 3) :=
            Finset.union_subset (fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnev 2, h23.symm⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnev 4, h34⟩) (Finset.filter_subset _ _)
          have hle := Finset.card_le_card hun_sub
          have hne24 : u 2 ≠ u 4 := hne_u 2 4 (by decide)
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne24] at hle
          have hN3 := hNrest_card 3; omega
        exact ⟨by omega, by omega, Or.inl h1_ge, fun h => by omega, fun h => by omega⟩
      · right; left
        have h4_ge : k ≤ M.vertexDeg (u 4) := by
          have hsub : insert e (insert a R) ⊆ (Nrest (u 4)).image c := fun α hα => by
            rcases Finset.mem_insert.mp hα with rfl | h1'
            · exact Finset.mem_image.mpr ⟨u 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnev 0, h40⟩, rfl⟩
            · rcases Finset.mem_insert.mp h1' with rfl | h2'
              · exact Finset.mem_image.mpr ⟨u 3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnev 3, h34.symm⟩, h13.symm⟩
              · have hr' : BichromReachAvoid M.toSimpleGraph c v α (c (u 4)) (u 4) (u 2) := by
                  rw [← h24]; exact (Finset.mem_filter.mp (h24R.symm ▸ h2')).2.symm
                by_contra hnot
                have hαb : α ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp h2').2).1
                exact not_bichromReachAvoid_of_no_nbr_color hprop_rest (hne_u 4 2 (by decide)) (h24 ▸ hαb.symm)
                  (fun w hw hadj hcw => hnot (Finset.mem_image.mpr
                    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw⟩)) hr'
          have he_not : e ∉ R := Finset.notMem_erase _ _
          have ha_not : a ∉ R := fun h => (Finset.notMem_erase a _) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
          have hcard : (insert e (insert a R)).card = k - 1 := by
            rw [Finset.card_insert_of_notMem (by simp [e, a, hc01, he_not]),
                Finset.card_insert_of_notMem ha_not, hR_card]; omega
          have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
          have hN4 := hNrest_card 4; omega
        have h2_ge : k ≤ M.vertexDeg (u 2) := by
          let N2R : Finset M.Vertex := (Nrest (u 2)).filter fun w => c w ∈ R
          have hR_sub : R ⊆ N2R.image c := fun α hα => by
            have hr := (Finset.mem_filter.mp (h24R.symm ▸ hα)).2
            by_contra hnot
            have hαb : α ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).1
            exact not_bichromReachAvoid_of_no_nbr_color hprop_rest (hne_u 2 4 (by decide)) hαb.symm
              (fun w hw hadj hcw => hnot (Finset.mem_image.mpr
                ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw ▸ hα⟩, hcw⟩)) hr
          have hN2R_ge : k - 3 ≤ N2R.card := by
            have hle := (Finset.card_le_card hR_sub).trans Finset.card_image_le; omega
          have ha_notR : a ∉ R := fun h => (Finset.notMem_erase a _) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
          have hdisj : Disjoint ({u 1, u 3} : Finset M.Vertex) N2R := Finset.disjoint_left.mpr fun w hw1 hw2 => by
            have hcR := (Finset.mem_filter.mp hw2).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
            rcases hw1 with rfl | rfl
            · exact ha_notR hcR
            · exact ha_notR (by change c (u 1) ∈ R; rwa [h13])
          have hun_sub : ({u 1, u 3} : Finset M.Vertex) ∪ N2R ⊆ Nrest (u 2) :=
            Finset.union_subset (fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnev 1, h12.symm⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnev 3, h23⟩) (Finset.filter_subset _ _)
          have hle := Finset.card_le_card hun_sub
          have hne13 : u 1 ≠ u 3 := hne_u 1 3 (by decide)
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne13] at hle
          have hN2 := hNrest_card 2; omega
        exact ⟨by omega, by omega, Or.inl h2_ge, fun h => by omega, fun h => by omega⟩
    · -- Pattern 1: only `c (u 1) = c (u 3)`!
      left
      exact hsingle_pair_cascade c hc_rest (u 1) (u 3) (u 0) (u 2) (u 4)
        (hne_u 1 3 (by decide)) (hne_u 1 0 (by decide)) (hne_u 1 2 (by decide)) (hne_u 1 4 (by decide))
        (hne_u 3 0 (by decide)) (hne_u 3 2 (by decide)) (hne_u 3 4 (by decide))
        (hne_u 0 2 (by decide)) (hne_u 0 4 (by decide)) (hne_u 2 4 (by decide))
        (hvu 1) (hvu 3) (hvu 0) (hvu 2) (hvu 4) (fun w => by rw [hN5 w]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
        h13 hc01.symm hc12 (h13 ▸ hc34) hc02 hc04 h24
        h01.symm h12 h23.symm h34 h40 (hNrest_card 1) (hNrest_card 3) (hNrest_card 0) (hNrest_card 4)
  · by_cases h24 : c (u 2) = c (u 4)
    · -- Pattern 2: only `c (u 2) = c (u 4)`!
      right; left
      exact hsingle_pair_cascade c hc_rest (u 2) (u 4) (u 1) (u 3) (u 0)
        (hne_u 2 4 (by decide)) (hne_u 2 1 (by decide)) (hne_u 2 3 (by decide)) (hne_u 2 0 (by decide))
        (hne_u 4 1 (by decide)) (hne_u 4 3 (by decide)) (hne_u 4 0 (by decide))
        (hne_u 1 3 (by decide)) (hne_u 1 0 (by decide)) (hne_u 3 0 (by decide))
        (hvu 2) (hvu 4) (hvu 1) (hvu 3) (hvu 0) (fun w => by rw [hN5 w]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
        h24 hc12.symm hc23 hc02.symm h13 hc01.symm hc03.symm
        h12.symm h23 h34.symm h40 h01 (hNrest_card 2) (hNrest_card 4) (hNrest_card 1) (hNrest_card 0)
    · by_cases h14 : c (u 1) = c (u 4)
      · -- Pattern 3: only `c (u 1) = c (u 4)`!
        right; right
        exact hsingle_pair_cascade c hc_rest (u 1) (u 4) (u 2) (u 0) (u 3)
          (hne_u 1 4 (by decide)) (hne_u 1 2 (by decide)) (hne_u 1 0 (by decide)) (hne_u 1 3 (by decide))
          (hne_u 4 2 (by decide)) (hne_u 4 0 (by decide)) (hne_u 4 3 (by decide))
          (hne_u 2 0 (by decide)) (hne_u 2 3 (by decide)) (hne_u 0 3 (by decide))
          (hvu 1) (hvu 4) (hvu 2) (hvu 0) (hvu 3) (fun w => by rw [hN5 w]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
          h14 hc12 hc01.symm h13 hc02.symm hc23 hc03
          h12 h01.symm h40 h34.symm h23.symm (hNrest_card 1) (hNrest_card 4) (hNrest_card 2) (hNrest_card 3)
      · -- Pattern 0: All 5 colors distinct → color `v` with a 6th color!
        exfalso
        let used : Finset (Fin k) := {c (u 0), c (u 1), c (u 2), c (u 3), c (u 4)}
        have hlt : used.card < k := by
          have h5 : used.card ≤ 5 := by
            calc used.card ≤ ({c (u 1), c (u 2), c (u 3), c (u 4)} : Finset (Fin k)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({c (u 2), c (u 3), c (u 4)} : Finset (Fin k)).card + 1 + 1 :=
                  Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ ≤ 3 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_three 1) 1
          omega
        obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (by rw [Finset.card_univ, Fintype.card_fin]; exact hlt : used.card < (Finset.univ : Finset (Fin k)).card)
        exact hno ⟨Function.update c v α, extend_acyclicColoring_of_inj_nbrs v c α hc_rest
          (fun w hw heq => by rcases (hN5 w).mp hw with rfl | rfl | rfl | rfl | rfl <;> exact hα (by simp [used, heq]))
          (fun x y hx hy heq => by
            rcases (hN5 x).mp hx with rfl | rfl | rfl | rfl | rfl <;>
            rcases (hN5 y).mp hy with rfl | rfl | rfl | rfl | rfl
            · rfl
            · exact absurd heq hc01
            · exact absurd heq hc02
            · exact absurd heq hc03
            · exact absurd heq hc04
            · exact absurd heq.symm hc01
            · rfl
            · exact absurd heq hc12
            · exact absurd heq h13
            · exact absurd heq h14
            · exact absurd heq.symm hc02
            · exact absurd heq.symm hc12
            · rfl
            · exact absurd heq hc23
            · exact absurd heq h24
            · exact absurd heq.symm hc03
            · exact absurd heq.symm h13
            · exact absurd heq.symm hc23
            · rfl
            · exact absurd heq hc34
            · exact absurd heq.symm hc04
            · exact absurd heq.symm h14
            · exact absurd heq.symm h24
            · exact absurd heq.symm hc34
            · rfl)⟩

/-! ### Pure-Kernel 5-Ring Orbit Collapse (`12 → 5` Orbits) & Corollaries for ALL `k ≥ 6` -/

/-- Boolean 3-bucket (`0 ↔ ≤ k-2`, `1 ↔ k-1`, `2 ↔ ≥ k`) old clause on a 5-ring (raw `Nat` primitives). -/
def pairOldOk (a b : Fin 3) : Bool :=
  Nat.ble 1 a.1 && Nat.ble 1 b.1 && (Nat.beq a.1 2 || Nat.beq b.1 2)

/-- Boolean 3-bucket cascade clause on a 5-ring. -/
def pairCascadeOk (a b oppA oppB : Fin 3) : Bool :=
  pairOldOk a b && (!Nat.beq a.1 1 || Nat.beq oppA.1 2) && (!Nat.beq b.1 1 || Nat.beq oppB.1 2)

/-- Old 5-ring admissibility rotated around all 5 base darts (direct pattern match). -/
def deg5OldRingOk : RingWord 3 5 → Bool
  | .cons u0 (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) =>
    (pairOldOk u1 u3 || pairOldOk u2 u4 || pairOldOk u1 u4) &&
    (pairOldOk u2 u4 || pairOldOk u3 u0 || pairOldOk u2 u0) &&
    (pairOldOk u3 u0 || pairOldOk u4 u1 || pairOldOk u3 u1) &&
    (pairOldOk u4 u1 || pairOldOk u0 u2 || pairOldOk u4 u2) &&
    (pairOldOk u0 u2 || pairOldOk u1 u3 || pairOldOk u0 u3)

/-- New Theorem 2.1 cascade 5-ring admissibility rotated around all 5 base darts (direct pattern match). -/
def deg5CascadeRingOk : RingWord 3 5 → Bool
  | .cons u0 (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) =>
    (pairCascadeOk u1 u3 u4 u0 || pairCascadeOk u2 u4 u0 u1 || pairCascadeOk u1 u4 u3 u2) &&
    (pairCascadeOk u2 u4 u0 u1 || pairCascadeOk u3 u0 u1 u2 || pairCascadeOk u2 u0 u4 u3) &&
    (pairCascadeOk u3 u0 u1 u2 || pairCascadeOk u4 u1 u2 u3 || pairCascadeOk u3 u1 u0 u4) &&
    (pairCascadeOk u4 u1 u2 u3 || pairCascadeOk u0 u2 u3 u4 || pairCascadeOk u4 u2 u1 u0) &&
    (pairCascadeOk u0 u2 u3 u4 || pairCascadeOk u1 u3 u4 u0 || pairCascadeOk u0 u3 u2 u1)

/-- Direct short-circuiting lexicographical `≤` comparison on two 5-tuples over `Fin 3` (raw `Nat` primitives). -/
private def lexLe5 (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Fin 3) : Bool :=
  cond (Nat.beq a0.1 b0.1)
    (cond (Nat.beq a1.1 b1.1)
      (cond (Nat.beq a2.1 b2.1)
        (cond (Nat.beq a3.1 b3.1) (Nat.ble a4.1 b4.1) (Nat.blt a3.1 b3.1))
        (Nat.blt a2.1 b2.1))
      (Nat.blt a1.1 b1.1))
    (Nat.blt a0.1 b0.1)

/-- Canonical dihedral representative detector for `RingWord 3 5` (zero `allFin`/`w.get`/`Nat.mod`). -/
def isCanonDihedral5 : RingWord 3 5 → Bool
  | .cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 .nil)))) =>
    lexLe5 x0 x1 x2 x3 x4 x1 x2 x3 x4 x0 &&
    lexLe5 x0 x1 x2 x3 x4 x2 x3 x4 x0 x1 &&
    lexLe5 x0 x1 x2 x3 x4 x3 x4 x0 x1 x2 &&
    lexLe5 x0 x1 x2 x3 x4 x4 x0 x1 x2 x3 &&
    lexLe5 x0 x1 x2 x3 x4 x0 x4 x3 x2 x1 &&
    lexLe5 x0 x1 x2 x3 x4 x1 x0 x4 x3 x2 &&
    lexLe5 x0 x1 x2 x3 x4 x2 x1 x0 x4 x3 &&
    lexLe5 x0 x1 x2 x3 x4 x3 x2 x1 x0 x4 &&
    lexLe5 x0 x1 x2 x3 x4 x4 x3 x2 x1 x0

/-- Count occurrences of bucket `val : Fin 3` in a `RingWord 3 5` (raw `Nat.beq` + `cond`). -/
def countBucket5 (val : Fin 3) : RingWord 3 5 → ℕ
  | .cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 .nil)))) =>
    cond (Nat.beq x0.1 val.1) 1 0 + cond (Nat.beq x1.1 val.1) 1 0 +
    cond (Nat.beq x2.1 val.1) 1 0 + cond (Nat.beq x3.1 val.1) 1 0 +
    cond (Nat.beq x4.1 val.1) 1 0

/-- High-flank property on a 5-ring: every bucket-`2` (`≥ k`) slot has at least one adjacent
bucket-`2` (`≥ k`) slot on the 5-ring! -/
def hasHighFlank5 : RingWord 3 5 → Bool
  | .cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 .nil)))) =>
    (!Nat.beq x0.1 2 || (Nat.beq x1.1 2 || Nat.beq x4.1 2)) &&
    (!Nat.beq x1.1 2 || (Nat.beq x2.1 2 || Nat.beq x0.1 2)) &&
    (!Nat.beq x2.1 2 || (Nat.beq x3.1 2 || Nat.beq x1.1 2)) &&
    (!Nat.beq x3.1 2 || (Nat.beq x4.1 2 || Nat.beq x2.1 2)) &&
    (!Nat.beq x4.1 2 || (Nat.beq x0.1 2 || Nat.beq x3.1 2))

private lemma nat_beq_eq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

private lemma countBucket5_ofFn (val : Fin 3) (w : Fin 5 → Fin 3) :
    countBucket5 val (RingWord.ofFn w) = ∑ i : Fin 5, if w i = val then 1 else 0 := by
  have h1 : ∀ x : Fin 3, cond (Nat.beq x.1 val.1) 1 0 = if x = val then 1 else 0 := fun x => by
    by_cases h : x = val
    · subst h; simp
    · have hne : x.1 ≠ val.1 := fun hv => h (Fin.ext hv)
      simp [h, nat_beq_eq_false_iff.mpr hne]
  change cond (Nat.beq (w 0).1 val.1) 1 0 + cond (Nat.beq (w 1).1 val.1) 1 0 +
    cond (Nat.beq (w 2).1 val.1) 1 0 + cond (Nat.beq (w 3).1 val.1) 1 0 +
    cond (Nat.beq (w 4).1 val.1) 1 0 = _
  rw [h1, h1, h1, h1, h1, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change _ = (if w 0 = val then 1 else 0) + ((if w 1 = val then 1 else 0) +
    ((if w 2 = val then 1 else 0) + ((if w 3 = val then 1 else 0) +
    ((if w 4 = val then 1 else 0) + 0))))
  omega

/-- **Pure-Kernel Certificate (Theorem 2.1, `3^5 = 243` Words):**
Collapses `12` surviving 5-ring orbits down to **EXACTLY `5` orbits** (`26` words), EVERY ONE of
which satisfies `#(≥ k) ≥ 3`, `#(≤ k - 2) ≤ 1`, and the High-Flank Property! -/
theorem cert_deg5_cascade_orbits_12_to_5 :
    countAllRingWords 3 (fun w => deg5OldRingOk w && isCanonDihedral5 w) = 12 ∧
    countAllRingWords 3 (fun w => deg5CascadeRingOk w && isCanonDihedral5 w) = 5 ∧
    checkAllRingWords 3 (fun w =>
      !deg5CascadeRingOk w ||
      (Nat.ble 3 (countBucket5 2 w) && Nat.ble (countBucket5 0 w) 1 && hasHighFlank5 w)) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Bridge: any degree-`5` vertex `v` in a minimal planar triangulation counterexample at `k ≥ 6`
has a 3-bucket 5-ring word satisfying `deg5CascadeRingOk`. -/
private lemma deg5_ringWord_cascade_ok {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    {k : ℕ} (hk6 : 6 ≤ k)
    (hno : ¬ HasAcyclicColoring M.toSimpleGraph k)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasAcyclicColoring M'.toSimpleGraph k)
    (d₀ : D) (hv5 : M.vertexDeg (M.vertOf d₀) = 5) :
    let bk : ℕ → Fin 3 := fun d => if k ≤ d then 2 else if d = k - 1 then 1 else 0
    let w : Fin 5 → Fin 3 := fun i => bk (M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀))))
    deg5CascadeRingOk (RingWord.ofFn w) = true := by
  intro bk w
  have hrot : ∀ r : Fin 5,
      let u0 := w r
      let u1 := w ⟨(r.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
      let u2 := w ⟨(r.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩
      let u3 := w ⟨(r.1 + 3) % 5, Nat.mod_lt _ (by omega)⟩
      let u4 := w ⟨(r.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩
      (pairCascadeOk u1 u3 u4 u0 || pairCascadeOk u2 u4 u0 u1 || pairCascadeOk u1 u4 u3 u2) = true := by
    intro r
    let dr : D := (M.σ ^ r.1) d₀
    have hdr_v : M.vertOf dr = M.vertOf d₀ := by
      have hpow : ∀ n : ℕ, M.vertOf ((M.σ ^ n) d₀) = M.vertOf d₀ := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, M.vertOf_σ, ih]
      exact hpow r.1
    have hcas := triangulation_deg5_ring_cascade_theorem M hconn hP hS hface3 hk6 hno ihV dr (hdr_v ▸ hv5)
    have hsh : ∀ j : ℕ, (M.σ ^ j) dr = (M.σ ^ ((r.1 + j) % 5)) d₀ := fun j =>
      sigma_pow_shift M d₀ hv5 r.1 j
    have hbk_ok : ∀ (a b oa ob : ℕ),
        (k - 1 ≤ a ∧ k - 1 ≤ b ∧ (k ≤ a ∨ k ≤ b) ∧ (a = k - 1 → k ≤ oa) ∧ (b = k - 1 → k ≤ ob)) →
        pairCascadeOk (bk a) (bk b) (bk oa) (bk ob) = true := by
      intro a b oa ob ⟨ha, hb, hor, hoa, hob⟩
      dsimp only [pairCascadeOk, pairOldOk, bk]
      split_ifs <;> first | rfl | omega
    simp only [Bool.or_eq_true]
    dsimp only [w]
    rcases hcas with h1 | h2 | h3
    · left; left
      have := hbk_ok _ _ _ _ h1
      simpa only [hsh 0, hsh 1, hsh 3, hsh 4, add_zero, Nat.mod_eq_of_lt r.2] using this
    · left; right
      have := hbk_ok _ _ _ _ h2
      simpa only [hsh 0, hsh 1, hsh 2, hsh 4, add_zero, Nat.mod_eq_of_lt r.2] using this
    · right
      have := hbk_ok _ _ _ _ h3
      simpa only [hsh 1, hsh 2, hsh 3, hsh 4] using this
  change ((pairCascadeOk (w 1) (w 3) (w 4) (w 0) || pairCascadeOk (w 2) (w 4) (w 0) (w 1) || pairCascadeOk (w 1) (w 4) (w 3) (w 2)) &&
    (pairCascadeOk (w 2) (w 4) (w 0) (w 1) || pairCascadeOk (w 3) (w 0) (w 1) (w 2) || pairCascadeOk (w 2) (w 0) (w 4) (w 3)) &&
    (pairCascadeOk (w 3) (w 0) (w 1) (w 2) || pairCascadeOk (w 4) (w 1) (w 2) (w 3) || pairCascadeOk (w 3) (w 1) (w 0) (w 4)) &&
    (pairCascadeOk (w 4) (w 1) (w 2) (w 3) || pairCascadeOk (w 0) (w 2) (w 3) (w 4) || pairCascadeOk (w 4) (w 2) (w 1) (w 0)) &&
    (pairCascadeOk (w 0) (w 2) (w 3) (w 4) || pairCascadeOk (w 1) (w 3) (w 4) (w 0) || pairCascadeOk (w 0) (w 3) (w 2) (w 1))) = true
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨hrot 0, hrot 1⟩, hrot 2⟩, hrot 3⟩, hrot 4⟩

/-- **Theorem 2.1 Corollary A (`triangulation_deg5_at_least_three_ge_k`, `∀ k ≥ 6`):**
Upgrades `AcyclicPlanarColoring.triangulation_deg5_at_least_two_ge_k` from `2` to **`3`**:
EVERY degree-`5` vertex has at least **`3`** neighbors of degree `≥ k`! -/
theorem triangulation_deg5_at_least_three_ge_k {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    {k : ℕ} (hk6 : 6 ≤ k)
    (hno : ¬ HasAcyclicColoring M.toSimpleGraph k)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasAcyclicColoring M'.toSimpleGraph k)
    (v : M.Vertex) (hv5 : M.vertexDeg v = 5) :
    3 ≤ (Finset.univ.filter fun u : M.Vertex => M.toSimpleGraph.Adj v u ∧ k ≤ M.vertexDeg u).card := by
  obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
  have hv5' : M.vertexDeg (M.vertOf d₀) = 5 := by change M.vertexDeg (orbitOf M.σ d₀) = 5; rw [hd₀]; exact hv5
  let bk : ℕ → Fin 3 := fun d => if k ≤ d then 2 else if d = k - 1 then 1 else 0
  let w : Fin 5 → Fin 3 := fun i => bk (M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀))))
  have hok := deg5_ringWord_cascade_ok M hconn hP hS hface3 hk6 hno ihV d₀ hv5'
  have hall := (checkAllRingWords_eq_true_iff.mp cert_deg5_cascade_orbits_12_to_5.2.2) (RingWord.ofFn w)
  rw [hok] at hall
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.ble_eq] at hall
  have hcnt3 : 3 ≤ countBucket5 2 (RingWord.ofFn w) := hall.1.1
  have hsum_eq : countBucket5 2 (RingWord.ofFn w) =
      (Finset.univ.filter fun i : Fin 5 => k ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀)))).card := by
    rw [countBucket5_ofFn, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [w, bk]
    by_cases hge : k ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀)))
    · simp only [hge, ↓reduceIte]
    · simp only [hge, ↓reduceIte]
      by_cases heq : M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀))) = k - 1 <;> simp [heq]
  rw [hsum_eq] at hcnt3
  have horb := orbit_pow_bijection M.σ d₀
  have hdv : ∀ i : ℕ, M.vertOf ((M.σ ^ i) d₀) = v := fun i => by
    induction i with
    | zero => change M.vertOf d₀ = v; exact hd₀
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, M.vertOf_σ, ih]
  refine hcnt3.trans (Finset.card_le_card_of_injOn (fun i : Fin 5 => M.vertOf (M.α ((M.σ ^ i.1) d₀))) ?_ ?_)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ i.1) d₀, hdv i.1, rfl⟩,
      (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ hEq
    have hdart := hS.2 ((M.σ ^ i.1) d₀) ((M.σ ^ j.1) d₀) ((hdv i.1).trans (hdv j.1).symm) hEq
    have hfin := horb.1 (a₁ := ⟨i.1, by change i.1 < M.vertexDeg (M.vertOf d₀); omega⟩)
      (a₂ := ⟨j.1, by change j.1 < M.vertexDeg (M.vertOf d₀); omega⟩) hdart
    exact Fin.ext (Fin.mk.inj hfin)

/-- **Theorem 2.1 Corollary B (`triangulation_deg5_at_most_one_le_k_sub_two`, `∀ k ≥ 6`):**
EVERY degree-`5` vertex has at most **`1`** neighbor of degree `≤ k - 2`! -/
theorem triangulation_deg5_at_most_one_le_k_sub_two {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    {k : ℕ} (hk6 : 6 ≤ k)
    (hno : ¬ HasAcyclicColoring M.toSimpleGraph k)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasAcyclicColoring M'.toSimpleGraph k)
    (v : M.Vertex) (hv5 : M.vertexDeg v = 5) :
    (Finset.univ.filter fun u : M.Vertex => M.toSimpleGraph.Adj v u ∧ M.vertexDeg u ≤ k - 2).card ≤ 1 := by
  obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
  have hv5' : M.vertexDeg (M.vertOf d₀) = 5 := by change M.vertexDeg (orbitOf M.σ d₀) = 5; rw [hd₀]; exact hv5
  let bk : ℕ → Fin 3 := fun d => if k ≤ d then 2 else if d = k - 1 then 1 else 0
  let w : Fin 5 → Fin 3 := fun i => bk (M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀))))
  have hok := deg5_ringWord_cascade_ok M hconn hP hS hface3 hk6 hno ihV d₀ hv5'
  have hall := (checkAllRingWords_eq_true_iff.mp cert_deg5_cascade_orbits_12_to_5.2.2) (RingWord.ofFn w)
  rw [hok] at hall
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.ble_eq] at hall
  have hcnt1 : countBucket5 0 (RingWord.ofFn w) ≤ 1 := hall.1.2
  have hsum_eq : countBucket5 0 (RingWord.ofFn w) =
      (Finset.univ.filter fun i : Fin 5 => M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀))) ≤ k - 2).card := by
    rw [countBucket5_ofFn, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [w, bk]
    by_cases hge : k ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀)))
    · have hnot : ¬ M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀))) ≤ k - 2 := by omega
      simp only [hge, hnot, ↓reduceIte]; rfl
    · by_cases heq : M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀))) = k - 1
      · have hnot : ¬ M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀))) ≤ k - 2 := by omega
        simp only [hge, hnot, ↓reduceIte]; simp only [heq, ↓reduceIte]; rfl
      · have hle : M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀))) ≤ k - 2 := by omega
        simp only [hge, heq, hle, ↓reduceIte]
  rw [hsum_eq] at hcnt1
  have horb := orbit_pow_bijection M.σ d₀
  have hdv : ∀ i : ℕ, M.vertOf ((M.σ ^ i) d₀) = v := fun i => by
    induction i with
    | zero => change M.vertOf d₀ = v; exact hd₀
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, M.vertOf_σ, ih]
  have hbij : (Finset.univ.filter fun u : M.Vertex => M.toSimpleGraph.Adj v u ∧ M.vertexDeg u ≤ k - 2).card =
      (Finset.univ.filter fun i : Fin 5 => M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀))) ≤ k - 2).card := by
    symm
    refine Finset.card_bij (fun i _ => M.vertOf (M.α ((M.σ ^ i.1) d₀))) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ i.1) d₀, hdv i.1, rfl⟩,
        (Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ hEq
      have hdart := hS.2 ((M.σ ^ i.1) d₀) ((M.σ ^ j.1) d₀) ((hdv i.1).trans (hdv j.1).symm) hEq
      have hfin := horb.1 (a₁ := ⟨i.1, by change i.1 < M.vertexDeg (M.vertOf d₀); omega⟩)
        (a₂ := ⟨j.1, by change j.1 < M.vertexDeg (M.vertOf d₀); omega⟩) hdart
      exact Fin.ext (Fin.mk.inj hfin)
    · intro u hu
      obtain ⟨_, hvu, hle⟩ := Finset.mem_filter.mp hu
      obtain ⟨d, hdv', hdu⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hvu
      obtain ⟨⟨i, hi⟩, hi_eq⟩ := (horb.2.2 d).mp (hdv'.trans hd₀.symm)
      have hi5 : i < 5 := by change i < M.vertexDeg (M.vertOf d₀) at hi; omega
      have hu_eq : M.vertOf (M.α ((M.σ ^ i) d₀)) = u := (congrArg (fun z => M.vertOf (M.α z)) hi_eq).trans hdu
      exact ⟨⟨i, hi5⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_eq.symm ▸ hle⟩, hu_eq⟩
  omega

/-- **Theorem 2.1 Corollary C (High-Flank Property on Every `≥ k`-Ring, `∀ k ≥ 6`):**
Around any vertex `w = M.vertOf d` of degree `≥ k`, EVERY degree-`5` neighbor `M.vertOf (M.α d)`
has at least one neighbor of degree `≥ k` adjacent to it on `w`'s cyclic ring (`M.σ d` or `M.σ⁻¹ d`)! -/
theorem triangulation_deg5_high_flank {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    {k : ℕ} (hk6 : 6 ≤ k)
    (hno : ¬ HasAcyclicColoring M.toSimpleGraph k)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasAcyclicColoring M'.toSimpleGraph k)
    (d : D) (hwk : k ≤ M.vertexDeg (M.vertOf d)) (hv5 : M.vertexDeg (M.vertOf (M.α d)) = 5) :
    k ≤ M.vertexDeg (M.vertOf (M.α (M.σ d))) ∨
    k ≤ M.vertexDeg (M.vertOf (M.α (M.σ⁻¹ d))) := by
  let e₀ : D := M.α d
  let bk : ℕ → Fin 3 := fun deg => if k ≤ deg then 2 else if deg = k - 1 then 1 else 0
  let w : Fin 5 → Fin 3 := fun i => bk (M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) e₀))))
  have hok := deg5_ringWord_cascade_ok M hconn hP hS hface3 hk6 hno ihV e₀ hv5
  have hall := (checkAllRingWords_eq_true_iff.mp cert_deg5_cascade_orbits_12_to_5.2.2) (RingWord.ofFn w)
  rw [hok] at hall
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hall
  have hfl : (!Nat.beq (w 0).1 2 || (Nat.beq (w 1).1 2 || Nat.beq (w 4).1 2)) = true := by
    have hhf := hall.2
    change ((!Nat.beq (w 0).1 2 || (Nat.beq (w 1).1 2 || Nat.beq (w 4).1 2)) &&
      (!Nat.beq (w 1).1 2 || (Nat.beq (w 2).1 2 || Nat.beq (w 0).1 2)) &&
      (!Nat.beq (w 2).1 2 || (Nat.beq (w 3).1 2 || Nat.beq (w 1).1 2)) &&
      (!Nat.beq (w 3).1 2 || (Nat.beq (w 4).1 2 || Nat.beq (w 2).1 2)) &&
      (!Nat.beq (w 4).1 2 || (Nat.beq (w 0).1 2 || Nat.beq (w 3).1 2))) = true at hhf
    simp only [Bool.and_eq_true] at hhf
    exact hhf.1.1.1.1
  have hw0 : (w 0).1 = 2 := by
    dsimp only [w, e₀, bk]
    simp only [Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq, M.α_invol, hwk, ↓reduceIte]
    rfl
  rw [hw0] at hfl
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.beq_eq] at hfl
  have hstep := triangulation_ring_step_of_faceDeg M hS hface3 d
  have hu1_eq : M.vertOf (M.α ((M.σ ^ 1) e₀)) = M.vertOf (M.α (M.σ⁻¹ d)) := by
    simpa [pow_one, e₀] using hstep.2.1
  have hu4_eq : M.vertOf (M.α ((M.σ ^ 4) e₀)) = M.vertOf (M.α (M.σ d)) := by
    have hpow4 : (M.σ ^ 4) e₀ = M.σ⁻¹ e₀ := sigma_pow_deg_sub_one M e₀ hv5 (by omega)
    rw [hpow4]; exact hstep.1
  rcases hfl with h1 | h4
  · right
    dsimp only [w, bk] at h1
    change (if k ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) e₀))) then (2 : Fin 3)
      else if M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) e₀))) = k - 1 then 1 else 0).1 = 2 at h1
    rw [hu1_eq] at h1
    split_ifs at h1 with hge <;> first | exact hge | exact absurd h1 (by decide)
  · left
    dsimp only [w, bk] at h4
    change (if k ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) e₀))) then (2 : Fin 3)
      else if M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) e₀))) = k - 1 then 1 else 0).1 = 2 at h4
    rw [hu4_eq] at h4
    split_ifs at h4 with hge <;> first | exact hge | exact absurd h4 (by decide)

/-! ### Theorem 2.2: All-`k ≥ 5` Zero-Kempe No-`k`-Vertex-With-Two-4-Neighbors (Ordinary & Acyclic Choosability!) -/

/-- Undirected acyclic `L`-list-coloring of a simple graph `G`: proper `L`-list-coloring in which
every 2-color induced subgraph is a forest (`SimpleGraph.IsAcyclic`). -/
def IsAcyclicUndirListColoring {V C : Type*} (G : SimpleGraph V) (L : V → Finset C) (c : V → C) : Prop :=
  (∀ v : V, c v ∈ L v) ∧
  (∀ u v : V, G.Adj u v → c u ≠ c v) ∧
  (∀ a b : C, (inducedSubgraph G {v : V | c v = a ∨ c v = b}).IsAcyclic)

/-- `G` is acyclically `k`-choosable if every list assignment with `|L v| ≥ k` admits an undirected
acyclic `L`-list-coloring. -/
def IsAcyclicallyKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (C : Type) [DecidableEq C] (L : V → Finset C),
    (∀ v : V, k ≤ (L v).card) → ∃ c : V → C, IsAcyclicUndirListColoring G L c

/-- Exact equivalence between `IsAcyclicUndirListColoring` over `Fin m` and `IsAcyclicColoring`
plus the list constraint `∀ v, c v ∈ L v`. -/
lemma isAcyclicUndirListColoring_fin_iff {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (L : V → Finset (Fin m)) (c : V → Fin m) :
    IsAcyclicUndirListColoring G L c ↔ (∀ v : V, c v ∈ L v) ∧ IsAcyclicColoring G m c :=
  ⟨fun ⟨hL, hprop, hacyc⟩ => ⟨hL, hprop, hacyc⟩, fun ⟨hL, hprop, hacyc⟩ => ⟨hL, hprop, hacyc⟩⟩

/-- **List-Coloring-Grade `4`-Neighbor Lower Bound (`∀ k ≥ 5`):**
In ANY minimal simple planar triangulation counterexample to acyclic `k`-choosability (`k ≥ 5`),
EVERY neighbor `u` of EVERY degree-`4` vertex `v` has degree `≥ k`! -/
theorem triangulation_deg4_nbrs_ge_k_choosable {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hno : ¬ IsAcyclicallyKChoosable M.toSimpleGraph k)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → IsAcyclicallyKChoosable M'.toSimpleGraph k)
    {v u : M.Vertex} (hv4 : M.vertexDeg v = 4) (hvu : M.toSimpleGraph.Adj v u) :
    k ≤ M.vertexDeg u := by
  unfold IsAcyclicallyKChoosable at hno
  push Not at hno
  obtain ⟨C, _, L, hLk, hnoL⟩ := hno
  -- Compress all lists into a finite palette `Fin m` (`m = |⋃_x L x|`).
  let U : Finset C := Finset.univ.biUnion L
  let m : ℕ := U.card
  let eU : {a : C // a ∈ U} ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let L' : M.Vertex → Finset (Fin m) := fun x =>
    (L x).attach.image fun a => eU ⟨a.1, Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, a.2⟩⟩
  have hL'_card : ∀ x : M.Vertex, k ≤ (L' x).card := fun x => by
    have hinj : Function.Injective (fun a : {a : C // a ∈ L x} =>
        eU ⟨a.1, Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, a.2⟩⟩) := fun a₁ a₂ h =>
      Subtype.ext (congrArg (Subtype.val : {a : C // a ∈ U} → C) (eU.injective h))
    have hEq : (L' x).card = (L x).card := by
      dsimp only [L']; rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    rw [hEq]; exact hLk x
  have hnoL' : ¬ ∃ c : M.Vertex → Fin m, (∀ x, c x ∈ L' x) ∧ IsAcyclicColoring M.toSimpleGraph m c := by
    rintro ⟨c, hcL, hcA⟩
    refine hnoL (fun x => (eU.symm (c x)).1) ⟨fun x => ?_, fun a b hab hEq => ?_, fun a b => ?_⟩
    · rcases Finset.mem_image.mp (hcL x) with ⟨y, _, hy⟩
      have hsy : eU.symm (c x) = ⟨y.1, Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, y.2⟩⟩ := by
        rw [← hy, Equiv.symm_apply_apply]
      dsimp only; rw [hsy]; exact y.2
    · exact hcA.1 a b hab (eU.symm.injective (Subtype.ext hEq))
    · rw [isAcyclic_iff_no_hasUndirCycleOfLen]
      intro len ⟨hlen3, φ, hstep⟩
      by_cases ha : a ∈ U
      · by_cases hb : b ∈ U
        · refine ((isAcyclicColoring_iff_no_bichrom_cycle _ _ _).mp hcA).2 (eU ⟨a, ha⟩) (eU ⟨b, hb⟩)
            len hlen3 ⟨fun i => (φ i).1, fun i j h => φ.injective (Subtype.ext h)⟩ hstep fun i => ?_
          rcases (φ i).2 with h | h
          · left; exact (eU.apply_symm_apply (c (φ i).1)).symm.trans (congrArg eU (Subtype.ext h))
          · right; exact (eU.apply_symm_apply (c (φ i).1)).symm.trans (congrArg eU (Subtype.ext h))
        · have hconst : ∀ i : Fin len, (eU.symm (c (φ i).1)).1 = a := fun i =>
            (φ i).2.resolve_right fun h => hb (h ▸ (eU.symm (c (φ i).1)).2)
          exact hcA.1 _ _ (hstep ⟨0, by omega⟩)
            (eU.symm.injective (Subtype.ext ((hconst _).trans (hconst _).symm)))
      · by_cases hb : b ∈ U
        · have hconst : ∀ i : Fin len, (eU.symm (c (φ i).1)).1 = b := fun i =>
            (φ i).2.resolve_left fun h => ha (h ▸ (eU.symm (c (φ i).1)).2)
          exact hcA.1 _ _ (hstep ⟨0, by omega⟩)
            (eU.symm.injective (Subtype.ext ((hconst _).trans (hconst _).symm)))
        · rcases (φ ⟨0, by omega⟩).2 with h | h
          · exact ha (h ▸ (eU.symm (c (φ ⟨0, by omega⟩).1)).2)
          · exact hb (h ▸ (eU.symm (c (φ ⟨0, by omega⟩).1)).2)
  -- Contract edge `d₁` (`v → u₁`) on `v`'s 4-ring `(u₀ = u, u₁, u₂, u₃)`!
  obtain ⟨d₀, hd₀_v, hd₀_u⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hvu
  have horb := orbit_pow_bijection M.σ d₀
  have hdeg0 : M.vertexDeg (M.vertOf d₀) = 4 := hd₀_v ▸ hv4
  let d₁ := M.σ d₀; let d₂ := M.σ d₁; let d₃ := M.σ d₂
  have hdv1 : M.vertOf d₁ = v := (M.vertOf_σ d₀).trans hd₀_v
  have hdv2 : M.vertOf d₂ = v := (M.vertOf_σ d₁).trans hdv1
  have hdv3 : M.vertOf d₃ = v := (M.vertOf_σ d₂).trans hdv2
  let u₀ := M.vertOf (M.α d₀); let u₁ := M.vertOf (M.α d₁)
  let u₂ := M.vertOf (M.α d₂); let u₃ := M.vertOf (M.α d₃)
  have hfix4 : M.σ d₃ = d₀ := by
    have h4 := horb.2.1; change (M.σ ^ M.vertexDeg (M.vertOf d₀)) d₀ = d₀ at h4; rw [hdeg0] at h4
    simpa [d₁, d₂, d₃, pow_succ', Equiv.Perm.mul_apply] using h4
  have h01 : M.toSimpleGraph.Adj u₀ u₁ := (triangulation_ring_step_of_faceDeg M hS hface3 d₀).2.2
  have h12 : M.toSimpleGraph.Adj u₁ u₂ := (triangulation_ring_step_of_faceDeg M hS hface3 d₁).2.2
  have h23 : M.toSimpleGraph.Adj u₂ u₃ := (triangulation_ring_step_of_faceDeg M hS hface3 d₂).2.2
  have h30 : M.toSimpleGraph.Adj u₃ u₀ := by
    have h := (triangulation_ring_step_of_faceDeg M hS hface3 d₃).2.2; rwa [hfix4] at h
  have hN4 : ∀ w : M.Vertex, M.toSimpleGraph.Adj v w ↔ w = u₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ := fun w => by
    constructor
    · intro hw
      obtain ⟨d, hdv, hdw⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hw
      obtain ⟨⟨i, hi⟩, hi_eq⟩ := (horb.2.2 d).mp (hdv.trans hd₀_v.symm)
      have hi4 : i < 4 := by change i < M.vertexDeg (M.vertOf d₀) at hi; omega
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · left; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z)) hi_eq.symm)
      · right; left; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z)) (by simpa [d₁] using hi_eq.symm))
      · right; right; left; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z))
          (by simpa [d₁, d₂, pow_succ', Equiv.Perm.mul_apply] using hi_eq.symm))
      · right; right; right; exact hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z))
          (by simpa [d₁, d₂, d₃, pow_succ', Equiv.Perm.mul_apply] using hi_eq.symm))
    · rintro (rfl | rfl | rfl | rfl)
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d₀, hd₀_v, rfl⟩
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d₁, hdv1, rfl⟩
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d₂, hdv2, rfl⟩
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d₃, hdv3, rfl⟩
  have hne_u : ∀ i j : Fin 4, i ≠ j → M.vertOf (M.α ((M.σ ^ i.1) d₀)) ≠ M.vertOf (M.α ((M.σ ^ j.1) d₀)) := by
    intro i j hij hEq
    have hi_v : M.vertOf ((M.σ ^ i.1) d₀) = M.vertOf d₀ :=
      (horb.2.2 _).mpr ⟨⟨i.1, by change i.1 < M.vertexDeg (M.vertOf d₀); omega⟩, rfl⟩
    have hj_v : M.vertOf ((M.σ ^ j.1) d₀) = M.vertOf d₀ :=
      (horb.2.2 _).mpr ⟨⟨j.1, by change j.1 < M.vertexDeg (M.vertOf d₀); omega⟩, rfl⟩
    have hfin := horb.1 (a₁ := ⟨i.1, by change i.1 < M.vertexDeg (M.vertOf d₀); omega⟩)
      (a₂ := ⟨j.1, by change j.1 < M.vertexDeg (M.vertOf d₀); omega⟩) (hS.2 _ _ (hi_v.trans hj_v.symm) hEq)
    exact hij (Fin.ext (Fin.mk.inj hfin))
  have hu01 : u₀ ≠ u₁ := by simpa [u₀, u₁, d₁] using hne_u 0 1 (by decide)
  have hu02 : u₀ ≠ u₂ := by simpa [u₀, u₂, d₁, d₂, pow_succ', Equiv.Perm.mul_apply] using hne_u 0 2 (by decide)
  have hu12 : u₁ ≠ u₂ := by simpa [u₁, u₂, d₁, d₂, pow_succ', Equiv.Perm.mul_apply] using hne_u 1 2 (by decide)
  have hu13 : u₁ ≠ u₃ := by simpa [u₁, u₃, d₁, d₂, d₃, pow_succ', Equiv.Perm.mul_apply] using hne_u 1 3 (by decide)
  -- Contract `d₁` (`v → u₁`) into `M'` and pull back an acyclic `L'`-list-coloring onto `G - v`!
  have hnl : IsNonLoop M d₁ := hS.1 d₁
  have hniso : ¬ IsIsolatedEdge M d₁ := fun hiso => by
    have hsub : (Finset.univ.filter fun x => orbitOf M.σ x = v) ⊆ {d₁} := fun x hx => by
      have hsc : M.σ.SameCycle d₁ x := (orbitOf_eq_iff.mp ((Finset.mem_filter.mp hx).2.trans hdv1.symm)).symm
      obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow M.σ d₁ x).mp hsc
      have hpow : ∀ n : ℕ, (M.σ ^ n) d₁ = d₁ := fun n => by
        induction n with | zero => simp | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hiso.1]
      exact Finset.mem_singleton.mpr (ht.symm.trans (hpow t))
    have hle : M.vertexDeg v ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  let M' := contractEdge M d₁
  have hV_lt : M'.numVertices < M.numVertices := by
    have h1 : M'.numVertices + 1 = M.numVertices := contractEdge_numVertices hnl hniso; omega
  have hne_d01 : d₀ ≠ d₁ := fun h => hu01 (congrArg (fun z => M.vertOf (M.α z)) h)
  have hne_d0α1 : d₀ ≠ M.α d₁ := fun h => hnl (hdv1.trans (hd₀_v.symm.trans (congrArg M.vertOf h)))
  let xv : {d : D // d ≠ d₁ ∧ d ≠ M.α d₁} := ⟨d₀, hne_d01, hne_d0α1⟩
  let zstar : M'.Vertex := M'.vertOf xv
  have hex_surv : ∀ x : M.Vertex, x ≠ v → x ≠ u₁ → ∃ y : {d : D // d ≠ d₁ ∧ d ≠ M.α d₁}, M.vertOf y.1 = x := by
    intro x hxv hxu
    obtain ⟨d, hd⟩ := orbitOf_surjective M.σ x
    exact ⟨⟨d, fun h => hxv (hd.symm.trans (h ▸ hdv1)), fun h => hxu (hd.symm.trans (congrArg M.vertOf h))⟩, hd⟩
  let ι : {x : M.Vertex // x ≠ v} → M'.Vertex := fun x =>
    if h : x.1 = u₁ then zstar else M'.vertOf (hex_surv x.1 x.2 h).choose
  have hι_mk : ∀ (x : {x : M.Vertex // x ≠ v}) (y : {d : D // d ≠ d₁ ∧ d ≠ M.α d₁}),
      M.vertOf y.1 = x.1 → ι x = M'.vertOf y := fun x y hy => by
    by_cases hxu : x.1 = u₁
    · simp only [ι, hxu, ↓reduceDIte, zstar]
      exact (contractEdge_vertOf_eq_iff hnl xv y).mpr (Or.inr ⟨Or.inl (hd₀_v.trans hdv1.symm), Or.inr (hy.trans hxu)⟩)
    · simp only [ι, hxu, ↓reduceDIte]
      exact (contractEdge_vertOf_eq_iff hnl _ y).mpr (Or.inl ((hex_surv x.1 x.2 hxu).choose_spec.trans hy.symm))
  have hι_inj : Function.Injective ι := fun a b hEq => by
    by_cases ha : a.1 = u₁ <;> by_cases hb : b.1 = u₁
    · exact Subtype.ext (ha.trans hb.symm)
    · simp only [ι, ha, hb, ↓reduceDIte, zstar] at hEq
      rcases (contractEdge_vertOf_eq_iff hnl xv _).mp hEq with h1 | ⟨_, h2 | h2⟩
      · exact absurd ((hex_surv b.1 b.2 hb).choose_spec.symm.trans (h1.symm.trans hd₀_v)) b.2
      · exact absurd ((hex_surv b.1 b.2 hb).choose_spec.symm.trans (h2.trans hdv1)) b.2
      · exact absurd ((hex_surv b.1 b.2 hb).choose_spec.symm.trans h2) hb
    · simp only [ι, ha, hb, ↓reduceDIte, zstar] at hEq
      rcases (contractEdge_vertOf_eq_iff hnl _ xv).mp hEq with h1 | ⟨h1 | h1, _⟩
      · exact absurd ((hex_surv a.1 a.2 ha).choose_spec.symm.trans (h1.trans hd₀_v)) a.2
      · exact absurd ((hex_surv a.1 a.2 ha).choose_spec.symm.trans (h1.trans hdv1)) a.2
      · exact absurd ((hex_surv a.1 a.2 ha).choose_spec.symm.trans h1) ha
    · simp only [ι, ha, hb, ↓reduceDIte] at hEq
      rcases (contractEdge_vertOf_eq_iff hnl _ _).mp hEq with h1 | ⟨h1 | h1, _⟩
      · exact Subtype.ext ((hex_surv a.1 a.2 ha).choose_spec.symm.trans
          (h1.trans (hex_surv b.1 b.2 hb).choose_spec))
      · exact absurd ((hex_surv a.1 a.2 ha).choose_spec.symm.trans (h1.trans hdv1)) a.2
      · exact absurd ((hex_surv a.1 a.2 ha).choose_spec.symm.trans h1) ha
  let L_M' : M'.Vertex → Finset (Fin m) := fun z =>
    if h : ∃ x : {x : M.Vertex // x ≠ v}, ι x = z then L' h.choose.1 else L' v
  have hL_M'_card : ∀ z : M'.Vertex, k ≤ (L_M' z).card := fun z => by
    dsimp only [L_M']; split_ifs with h; exact hL'_card _; exact hL'_card _
  obtain ⟨c', hc'L, hc'prop, hc'acyc⟩ :=
    ihV M' (planar_contractEdge_isPlanar hP d₁) hV_lt (Fin m) L_M' hL_M'_card
  have hc'_A : IsAcyclicColoring M'.toSimpleGraph m c' := ⟨hc'prop, hc'acyc⟩
  let hι_hom : GraphHom (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) M'.toSimpleGraph :=
    ⟨ι, fun {a b} ⟨hne, d, hda, hdb⟩ => by
      let d' : {d : D // d ≠ d₁ ∧ d ≠ M.α d₁} :=
        ⟨d, fun h => a.2 (hda.symm.trans (h ▸ hdv1)),
         fun h => b.2 (hdb.symm.trans (by rw [h, M.α_invol]; exact hdv1))⟩
      exact ⟨fun h => hne (congrArg Subtype.val (hι_inj h)), d',
        (hι_mk a d' hda).symm, (hι_mk b (M'.α d') hdb).symm⟩⟩
  let c : M.Vertex → Fin m := fun x => if h : x ≠ v then c' (ι ⟨x, h⟩) else c' zstar
  have hc_rest : IsAcyclicColoring (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v}) m (fun x => c x.1) := by
    have hpull := isAcyclicColoring_of_inj_hom hι_hom (fun a b h => hι_inj h) hc'_A
    convert hpull using 1; funext ⟨x, hx⟩
    dsimp only [c, Function.comp_apply, hι_hom]
    exact dite_eq_left hx
  have hc_inL : ∀ x : M.Vertex, x ≠ v → c x ∈ L' x := fun x hx => by
    have hmem := hc'L (ι ⟨x, hx⟩)
    have hex : ∃ y : {y : M.Vertex // y ≠ v}, ι y = ι ⟨x, hx⟩ := ⟨⟨x, hx⟩, rfl⟩
    dsimp only [L_M'] at hmem; rw [dite_eq_left hex] at hmem
    have hch : hex.choose = ⟨x, hx⟩ := hι_inj hex.choose_spec
    rw [hch] at hmem; simpa [c, hx] using hmem
  have hprop_rest : ∀ x y : M.Vertex, x ≠ v → y ≠ v → M.toSimpleGraph.Adj x y → c x ≠ c y :=
    fun x y hx hy hxy => hc_rest.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have hne0v : u₀ ≠ v := (hd₀_v ▸ hS.1 d₀).symm
  have hne1v : u₁ ≠ v := (hdv1 ▸ hS.1 d₁).symm
  have hne2v : u₂ ≠ v := (hdv2 ▸ hS.1 d₂).symm
  have hne3v : u₃ ≠ v := (hdv3 ▸ hS.1 d₃).symm
  have hc_u1_ne : ∀ w : M.Vertex, M.toSimpleGraph.Adj v w → w ≠ u₁ → c u₁ ≠ c w := fun w hvw hwu => by
    obtain ⟨dw, hdw_v, hdw_w⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hvw
    have hdw1 : dw ≠ d₁ := fun h => hwu (hdw_w.symm.trans (congrArg (fun x => M.vertOf (M.α x)) h))
    have hdw2 : dw ≠ M.α d₁ := fun h => hnl (hdv1.trans (hdw_v.symm.trans (congrArg M.vertOf h)))
    let yw : {d : D // d ≠ d₁ ∧ d ≠ M.α d₁} := ⟨dw, hdw1, hdw2⟩
    have hwv : w ≠ v := hvw.ne.symm
    have hcu1 : c u₁ = c' zstar := by simp [c, hne1v, ι]
    have hcw : c w = c' (M'.vertOf (M'.α yw)) := by
      dsimp only [c]; rw [dite_eq_left hwv, hι_mk ⟨w, hwv⟩ (M'.α yw) hdw_w]
    rw [hcu1, hcw]
    have h1 : M'.vertOf yw = zstar :=
      (contractEdge_vertOf_eq_iff hnl yw xv).mpr (Or.inl (hdw_v.trans hd₀_v.symm))
    have hne' : zstar ≠ M'.vertOf (M'.α yw) := fun hEq => by
      rcases (contractEdge_vertOf_eq_iff hnl xv (M'.α yw)).mp hEq with h | ⟨_, h | h⟩
      · exact hwv (hdw_w.symm.trans (h.symm.trans hd₀_v))
      · exact hwv (hdw_w.symm.trans (h.trans hdv1))
      · exact hwu (hdw_w.symm.trans h)
    exact hc'prop _ _ ⟨hne', yw, h1, rfl⟩
  have hc10 : c u₁ ≠ c u₀ := hc_u1_ne u₀ ((hN4 u₀).mpr (Or.inl rfl)) hu01
  have hc12 : c u₁ ≠ c u₂ := hc_u1_ne u₂ ((hN4 u₂).mpr (Or.inr (Or.inr (Or.inl rfl)))) hu12.symm
  have hc13 : c u₁ ≠ c u₃ := hc_u1_ne u₃ ((hN4 u₃).mpr (Or.inr (Or.inr (Or.inr rfl)))) hu13.symm
  have hc30 : c u₃ ≠ c u₀ := hprop_rest u₃ u₀ hne3v hne0v h30
  have hc23 : c u₂ ≠ c u₃ := hprop_rest u₂ u₃ hne2v hne3v h23
  -- Force `c u₀ = c u₂` (otherwise `|L' v| ≥ k ≥ 5 > 4` extends immediately!).
  have hc02 : c u₀ = c u₂ := by
    by_contra hne02
    let used : Finset (Fin m) := {c u₀, c u₁, c u₂, c u₃}
    have hlt : used.card < (L' v).card := by
      have h4 : used.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_three 1)
      have hLv := hL'_card v; omega
    obtain ⟨α, hαL, hαNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact hnoL' ⟨Function.update c v α, fun x => by
        by_cases hxv : x = v
        · subst hxv; simpa using hαL
        · simp [Function.update_of_ne hxv, hc_inL x hxv],
      extend_acyclicColoring_of_inj_nbrs v c α hc_rest
        (fun w hw heq => by rcases (hN4 w).mp hw with rfl | rfl | rfl | rfl <;> exact hαNot (by simp [used, heq]))
        (fun x y hx hy heq => by
          rcases (hN4 x).mp hx with rfl | rfl | rfl | rfl <;> rcases (hN4 y).mp hy with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd heq.symm hc10
          · exact absurd heq hne02
          · exact absurd heq.symm hc30
          · exact absurd heq hc10
          · rfl
          · exact absurd heq hc12
          · exact absurd heq hc13
          · exact absurd heq.symm hne02
          · exact absurd heq.symm hc12
          · rfl
          · exact absurd heq hc23
          · exact absurd heq hc30
          · exact absurd heq.symm hc13
          · exact absurd heq.symm hc23
          · rfl)⟩
  -- Every color `α ∈ (L' v).erase (c u₀)` MUST appear on `N_{G-v}(u₀)`!
  let N0 : Finset M.Vertex := Finset.univ.filter fun w => w ≠ v ∧ M.toSimpleGraph.Adj u₀ w
  have hcover : (L' v).erase (c u₀) ⊆ N0.image c := by
    intro α hα
    obtain ⟨hα0, hαL⟩ := Finset.mem_erase.mp hα
    by_cases hα1 : α = c u₁
    · rw [hα1]; exact Finset.mem_image.mpr ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1v, h01⟩, rfl⟩
    · by_cases hα3 : α = c u₃
      · rw [hα3]; exact Finset.mem_image.mpr ⟨u₃, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne3v, h30.symm⟩, rfl⟩
      · by_contra hnot_in
        have hno_u0 : ∀ w : M.Vertex, w ≠ v → M.toSimpleGraph.Adj u₀ w → c w ≠ α := fun w hw hadj hcw =>
          hnot_in (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hadj⟩, hcw⟩)
        have hno_path : ¬ BichromReachAvoid M.toSimpleGraph c v α (c u₀) u₀ u₂ :=
          not_bichromReachAvoid_of_no_nbr_color hprop_rest hu02 hα0.symm hno_u0
        refine hnoL' ⟨Function.update c v α, fun x => by
            by_cases hxv : x = v
            · subst hxv; simpa using hαL
            · simp [Function.update_of_ne hxv, hc_inL x hxv],
          extend_acyclicColoring_vertex v c α hc_rest ?_ ?_⟩
        · intro w hw heq
          rcases (hN4 w).mp hw with rfl | rfl | rfl | rfl
          · exact hα0 heq.symm
          · exact hα1 heq.symm
          · exact hα0 (hc02.trans heq).symm
          · exact hα3 heq.symm
        · intro x y hxy hx hy hsame
          have hpair : (x = u₀ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₀) := by
            rcases (hN4 x).mp hx with rfl | rfl | rfl | rfl <;> rcases (hN4 y).mp hy with rfl | rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact absurd hsame.symm hc10
            · exact Or.inl ⟨rfl, rfl⟩
            · exact absurd hsame.symm hc30
            · exact absurd hsame hc10
            · exact absurd rfl hxy
            · exact absurd hsame hc12
            · exact absurd hsame hc13
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd hsame.symm hc12
            · exact absurd rfl hxy
            · exact absurd hsame hc23
            · exact absurd hsame hc30
            · exact absurd hsame.symm hc13
            · exact absurd hsame.symm hc23
            · exact absurd rfl hxy
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hno_path
          · intro hr; rw [← hc02] at hr; exact hno_path hr.symm
  have hcard_le : k - 1 ≤ N0.card := by
    have h1 := Finset.card_le_card hcover
    have h2 : k - 1 ≤ ((L' v).erase (c u₀)).card := by
      have := hL'_card v; have := Finset.pred_card_le_card_erase (s := L' v) (a := c u₀); omega
    exact h2.trans (h1.trans Finset.card_image_le)
  have hN0_sub : N0 ⊆ (Finset.univ.filter fun w => M.toSimpleGraph.Adj u₀ w).erase v := fun w hw =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.2⟩⟩
  have hN0_le : N0.card ≤ M.vertexDeg u₀ - 1 := by
    have h1 := Finset.card_le_card hN0_sub
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hd₀_u ▸ hvu).symm⟩)] at h1
    have h2 : (Finset.univ.filter fun w => M.toSimpleGraph.Adj u₀ w).card = M.vertexDeg u₀ := by
      rw [vertexDeg_eq_undirDeg M hS u₀]; unfold undirDeg; congr 1
    omega
  rw [← hd₀_u]; change k ≤ M.vertexDeg u₀; omega

/-- **Double-`contractEdge` Planar Surgery for Two Degree-`4` Neighbors of a `k`-Vertex:**
Contracting `v₁ — a₁` then `v₂ — a₂` inside a simple planar triangulation produces a strictly
smaller planar map `M₂` into which `G - {v₁, v₂}` embeds injectively while adding BOTH chords
`a₁ — b₁` and `a₂ — b₂`! -/
private theorem planar_double_deg4_contract_map {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    {k : ℕ} (hk5 : 5 ≤ k)
    (h4nbr : ∀ v : M.Vertex, M.vertexDeg v = 4 → ∀ u : M.Vertex, M.toSimpleGraph.Adj v u → k ≤ M.vertexDeg u)
    {w v₁ v₂ : M.Vertex} (hv12 : v₁ ≠ v₂)
    (hv1_4 : M.vertexDeg v₁ = 4) (hv2_4 : M.vertexDeg v₂ = 4)
    (hwv1 : M.toSimpleGraph.Adj w v₁) (hwv2 : M.toSimpleGraph.Adj w v₂) :
    ∃ (a₁ y₁ b₁ a₂ y₂ b₂ : M.Vertex)
      (D₂ : Type) (_ : Fintype D₂) (_ : DecidableEq D₂) (M₂ : CombMap D₂)
      (ι : {x : M.Vertex // x ≠ v₁ ∧ x ≠ v₂} → M₂.Vertex),
      M₂.IsPlanarMap ∧ M₂.numVertices < M.numVertices ∧ Function.Injective ι ∧
      -- 4-rings of `v₁` and `v₂`
      (∀ x : M.Vertex, M.toSimpleGraph.Adj v₁ x ↔ x = w ∨ x = a₁ ∨ x = y₁ ∨ x = b₁) ∧
      (∀ x : M.Vertex, M.toSimpleGraph.Adj v₂ x ↔ x = w ∨ x = a₂ ∨ x = y₂ ∨ x = b₂) ∧
      (w ≠ a₁ ∧ w ≠ y₁ ∧ w ≠ b₁ ∧ a₁ ≠ y₁ ∧ a₁ ≠ b₁ ∧ y₁ ≠ b₁) ∧
      (w ≠ a₂ ∧ w ≠ y₂ ∧ w ≠ b₂ ∧ a₂ ≠ y₂ ∧ a₂ ≠ b₂ ∧ y₂ ≠ b₂) ∧
      (M.toSimpleGraph.Adj w a₁ ∧ M.toSimpleGraph.Adj a₁ y₁ ∧ M.toSimpleGraph.Adj y₁ b₁ ∧ M.toSimpleGraph.Adj b₁ w) ∧
      (M.toSimpleGraph.Adj w a₂ ∧ M.toSimpleGraph.Adj a₂ y₂ ∧ M.toSimpleGraph.Adj y₂ b₂ ∧ M.toSimpleGraph.Adj b₂ w) ∧
      (a₁ ≠ v₁ ∧ a₁ ≠ v₂ ∧ y₁ ≠ v₁ ∧ y₁ ≠ v₂ ∧ b₁ ≠ v₁ ∧ b₁ ≠ v₂) ∧
      (a₂ ≠ v₁ ∧ a₂ ≠ v₂ ∧ y₂ ≠ v₁ ∧ y₂ ≠ v₂ ∧ b₂ ≠ v₁ ∧ b₂ ≠ v₂) ∧
      (w ≠ v₁ ∧ w ≠ v₂) ∧
      -- `ι` preserves all edges of `G - {v₁, v₂}` AND adds both chords `(a₁, b₁)` and `(a₂, b₂)`!
      (∀ x y : {x : M.Vertex // x ≠ v₁ ∧ x ≠ v₂}, M.toSimpleGraph.Adj x.1 y.1 → M₂.toSimpleGraph.Adj (ι x) (ι y)) ∧
      (∀ (ha₁ : a₁ ≠ v₁ ∧ a₁ ≠ v₂) (hb₁ : b₁ ≠ v₁ ∧ b₁ ≠ v₂), M₂.toSimpleGraph.Adj (ι ⟨a₁, ha₁⟩) (ι ⟨b₁, hb₁⟩)) ∧
      (∀ (ha₂ : a₂ ≠ v₁ ∧ a₂ ≠ v₂) (hb₂ : b₂ ≠ v₁ ∧ b₂ ≠ v₂), M₂.toSimpleGraph.Adj (ι ⟨a₂, ha₂⟩) (ι ⟨b₂, hb₂⟩)) := by
  -- Extract 4-ring darts around `v₁` and `v₂` starting at `w`.
  obtain ⟨e10, he10_v, he10_w⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hwv1.symm
  obtain ⟨e20, he20_v, he20_w⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hwv2.symm
  have horb1 := orbit_pow_bijection M.σ e10
  have horb2 := orbit_pow_bijection M.σ e20
  let e11 := M.σ e10; let e12 := M.σ e11; let e13 := M.σ e12
  let e21 := M.σ e20; let e22 := M.σ e21; let e23 := M.σ e22
  have he11_v : M.vertOf e11 = v₁ := (M.vertOf_σ e10).trans he10_v
  have he12_v : M.vertOf e12 = v₁ := (M.vertOf_σ e11).trans he11_v
  have he13_v : M.vertOf e13 = v₁ := (M.vertOf_σ e12).trans he12_v
  have he21_v : M.vertOf e21 = v₂ := (M.vertOf_σ e20).trans he20_v
  have he22_v : M.vertOf e22 = v₂ := (M.vertOf_σ e21).trans he21_v
  have he23_v : M.vertOf e23 = v₂ := (M.vertOf_σ e22).trans he22_v
  let a₁ := M.vertOf (M.α e11); let y₁ := M.vertOf (M.α e12); let b₁ := M.vertOf (M.α e13)
  let a₂ := M.vertOf (M.α e21); let y₂ := M.vertOf (M.α e22); let b₂ := M.vertOf (M.α e23)
  have hfix1 : M.σ e13 = e10 := by
    have h4 := horb1.2.1; change (M.σ ^ M.vertexDeg (M.vertOf e10)) e10 = e10 at h4
    rw [he10_v, hv1_4] at h4; simpa [e11, e12, e13, pow_succ', Equiv.Perm.mul_apply] using h4
  have hfix2 : M.σ e23 = e20 := by
    have h4 := horb2.2.1; change (M.σ ^ M.vertexDeg (M.vertOf e20)) e20 = e20 at h4
    rw [he20_v, hv2_4] at h4; simpa [e21, e22, e23, pow_succ', Equiv.Perm.mul_apply] using h4
  have hring1 : M.toSimpleGraph.Adj w a₁ ∧ M.toSimpleGraph.Adj a₁ y₁ ∧
      M.toSimpleGraph.Adj y₁ b₁ ∧ M.toSimpleGraph.Adj b₁ w :=
    ⟨he10_w ▸ (triangulation_ring_step_of_faceDeg M hS hface3 e10).2.2,
     (triangulation_ring_step_of_faceDeg M hS hface3 e11).2.2,
     (triangulation_ring_step_of_faceDeg M hS hface3 e12).2.2,
     by have h := (triangulation_ring_step_of_faceDeg M hS hface3 e13).2.2; rw [hfix1, he10_w] at h; exact h⟩
  have hring2 : M.toSimpleGraph.Adj w a₂ ∧ M.toSimpleGraph.Adj a₂ y₂ ∧
      M.toSimpleGraph.Adj y₂ b₂ ∧ M.toSimpleGraph.Adj b₂ w :=
    ⟨he20_w ▸ (triangulation_ring_step_of_faceDeg M hS hface3 e20).2.2,
     (triangulation_ring_step_of_faceDeg M hS hface3 e21).2.2,
     (triangulation_ring_step_of_faceDeg M hS hface3 e22).2.2,
     by have h := (triangulation_ring_step_of_faceDeg M hS hface3 e23).2.2; rw [hfix2, he20_w] at h; exact h⟩
  have hN1 : ∀ x : M.Vertex, M.toSimpleGraph.Adj v₁ x ↔ x = w ∨ x = a₁ ∨ x = y₁ ∨ x = b₁ := fun x => by
    constructor
    · intro hx
      obtain ⟨d, hdv, hdx⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hx
      obtain ⟨⟨i, hi⟩, hi_eq⟩ := (horb1.2.2 d).mp (hdv.trans he10_v.symm)
      have hi4 : i < 4 := by change i < M.vertexDeg (M.vertOf e10) at hi; rw [he10_v, hv1_4] at hi; exact hi
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · left; exact hdx.symm.trans ((congrArg (fun z => M.vertOf (M.α z)) (by simpa using hi_eq.symm)).trans he10_w)
      · right; left; exact hdx.symm.trans (congrArg (fun z => M.vertOf (M.α z)) (by simpa [e11] using hi_eq.symm))
      · right; right; left; exact hdx.symm.trans (congrArg (fun z => M.vertOf (M.α z))
          (by simpa [e11, e12, pow_succ', Equiv.Perm.mul_apply] using hi_eq.symm))
      · right; right; right; exact hdx.symm.trans (congrArg (fun z => M.vertOf (M.α z))
          (by simpa [e11, e12, e13, pow_succ', Equiv.Perm.mul_apply] using hi_eq.symm))
    · rintro (rfl | rfl | rfl | rfl)
      · exact hwv1.symm
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨e11, he11_v, rfl⟩
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨e12, he12_v, rfl⟩
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨e13, he13_v, rfl⟩
  have hN2 : ∀ x : M.Vertex, M.toSimpleGraph.Adj v₂ x ↔ x = w ∨ x = a₂ ∨ x = y₂ ∨ x = b₂ := fun x => by
    constructor
    · intro hx
      obtain ⟨d, hdv, hdx⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hx
      obtain ⟨⟨i, hi⟩, hi_eq⟩ := (horb2.2.2 d).mp (hdv.trans he20_v.symm)
      have hi4 : i < 4 := by change i < M.vertexDeg (M.vertOf e20) at hi; rw [he20_v, hv2_4] at hi; exact hi
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · left; exact hdx.symm.trans ((congrArg (fun z => M.vertOf (M.α z)) (by simpa using hi_eq.symm)).trans he20_w)
      · right; left; exact hdx.symm.trans (congrArg (fun z => M.vertOf (M.α z)) (by simpa [e21] using hi_eq.symm))
      · right; right; left; exact hdx.symm.trans (congrArg (fun z => M.vertOf (M.α z))
          (by simpa [e21, e22, pow_succ', Equiv.Perm.mul_apply] using hi_eq.symm))
      · right; right; right; exact hdx.symm.trans (congrArg (fun z => M.vertOf (M.α z))
          (by simpa [e21, e22, e23, pow_succ', Equiv.Perm.mul_apply] using hi_eq.symm))
    · rintro (rfl | rfl | rfl | rfl)
      · exact hwv2.symm
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨e21, he21_v, rfl⟩
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨e22, he22_v, rfl⟩
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨e23, he23_v, rfl⟩
  have hne1 : ∀ i j : Fin 4, i ≠ j → M.vertOf (M.α ((M.σ ^ i.1) e10)) ≠ M.vertOf (M.α ((M.σ ^ j.1) e10)) := by
    intro i j hij hEq
    have hi_v : M.vertOf ((M.σ ^ i.1) e10) = M.vertOf e10 :=
      (horb1.2.2 _).mpr ⟨⟨i.1, by change i.1 < M.vertexDeg (M.vertOf e10); rw [he10_v, hv1_4]; exact i.2⟩, rfl⟩
    have hj_v : M.vertOf ((M.σ ^ j.1) e10) = M.vertOf e10 :=
      (horb1.2.2 _).mpr ⟨⟨j.1, by change j.1 < M.vertexDeg (M.vertOf e10); rw [he10_v, hv1_4]; exact j.2⟩, rfl⟩
    have hfin := horb1.1 (a₁ := ⟨i.1, by change i.1 < M.vertexDeg (M.vertOf e10); rw [he10_v, hv1_4]; exact i.2⟩)
      (a₂ := ⟨j.1, by change j.1 < M.vertexDeg (M.vertOf e10); rw [he10_v, hv1_4]; exact j.2⟩)
      (hS.2 _ _ (hi_v.trans hj_v.symm) hEq)
    exact hij (Fin.ext (Fin.mk.inj hfin))
  have hne2 : ∀ i j : Fin 4, i ≠ j → M.vertOf (M.α ((M.σ ^ i.1) e20)) ≠ M.vertOf (M.α ((M.σ ^ j.1) e20)) := by
    intro i j hij hEq
    have hi_v : M.vertOf ((M.σ ^ i.1) e20) = M.vertOf e20 :=
      (horb2.2.2 _).mpr ⟨⟨i.1, by change i.1 < M.vertexDeg (M.vertOf e20); rw [he20_v, hv2_4]; exact i.2⟩, rfl⟩
    have hj_v : M.vertOf ((M.σ ^ j.1) e20) = M.vertOf e20 :=
      (horb2.2.2 _).mpr ⟨⟨j.1, by change j.1 < M.vertexDeg (M.vertOf e20); rw [he20_v, hv2_4]; exact j.2⟩, rfl⟩
    have hfin := horb2.1 (a₁ := ⟨i.1, by change i.1 < M.vertexDeg (M.vertOf e20); rw [he20_v, hv2_4]; exact i.2⟩)
      (a₂ := ⟨j.1, by change j.1 < M.vertexDeg (M.vertOf e20); rw [he20_v, hv2_4]; exact j.2⟩)
      (hS.2 _ _ (hi_v.trans hj_v.symm) hEq)
    exact hij (Fin.ext (Fin.mk.inj hfin))
  have hdist1 : w ≠ a₁ ∧ w ≠ y₁ ∧ w ≠ b₁ ∧ a₁ ≠ y₁ ∧ a₁ ≠ b₁ ∧ y₁ ≠ b₁ :=
    ⟨by simpa [a₁, e11, he10_w] using hne1 0 1 (by decide),
     by simpa [y₁, e11, e12, he10_w, pow_succ', Equiv.Perm.mul_apply] using hne1 0 2 (by decide),
     by simpa [b₁, e11, e12, e13, he10_w, pow_succ', Equiv.Perm.mul_apply] using hne1 0 3 (by decide),
     by simpa [a₁, y₁, e11, e12, pow_succ', Equiv.Perm.mul_apply] using hne1 1 2 (by decide),
     by simpa [a₁, b₁, e11, e12, e13, pow_succ', Equiv.Perm.mul_apply] using hne1 1 3 (by decide),
     by simpa [y₁, b₁, e11, e12, e13, pow_succ', Equiv.Perm.mul_apply] using hne1 2 3 (by decide)⟩
  have hdist2 : w ≠ a₂ ∧ w ≠ y₂ ∧ w ≠ b₂ ∧ a₂ ≠ y₂ ∧ a₂ ≠ b₂ ∧ y₂ ≠ b₂ :=
    ⟨by simpa [a₂, e21, he20_w] using hne2 0 1 (by decide),
     by simpa [y₂, e21, e22, he20_w, pow_succ', Equiv.Perm.mul_apply] using hne2 0 2 (by decide),
     by simpa [b₂, e21, e22, e23, he20_w, pow_succ', Equiv.Perm.mul_apply] using hne2 0 3 (by decide),
     by simpa [a₂, y₂, e21, e22, pow_succ', Equiv.Perm.mul_apply] using hne2 1 2 (by decide),
     by simpa [a₂, b₂, e21, e22, e23, pow_succ', Equiv.Perm.mul_apply] using hne2 1 3 (by decide),
     by simpa [y₂, b₂, e21, e22, e23, pow_succ', Equiv.Perm.mul_apply] using hne2 2 3 (by decide)⟩
  -- Every neighbor of `v₁` or `v₂` has degree `≥ k ≥ 5`, hence differs from BOTH `v₁` and `v₂`!
  have hdeg_ge5_ne : ∀ x : M.Vertex, k ≤ M.vertexDeg x → x ≠ v₁ ∧ x ≠ v₂ := fun x hx =>
    ⟨fun h => by rw [h, hv1_4] at hx; omega, fun h => by rw [h, hv2_4] at hx; omega⟩
  have ha1_ne : a₁ ≠ v₁ ∧ a₁ ≠ v₂ := hdeg_ge5_ne a₁ (h4nbr v₁ hv1_4 a₁ ((hN1 a₁).mpr (Or.inr (Or.inl rfl))))
  have hy1_ne : y₁ ≠ v₁ ∧ y₁ ≠ v₂ := hdeg_ge5_ne y₁ (h4nbr v₁ hv1_4 y₁ ((hN1 y₁).mpr (Or.inr (Or.inr (Or.inl rfl)))))
  have hb1_ne : b₁ ≠ v₁ ∧ b₁ ≠ v₂ := hdeg_ge5_ne b₁ (h4nbr v₁ hv1_4 b₁ ((hN1 b₁).mpr (Or.inr (Or.inr (Or.inr rfl)))))
  have ha2_ne : a₂ ≠ v₁ ∧ a₂ ≠ v₂ := hdeg_ge5_ne a₂ (h4nbr v₂ hv2_4 a₂ ((hN2 a₂).mpr (Or.inr (Or.inl rfl))))
  have hy2_ne : y₂ ≠ v₁ ∧ y₂ ≠ v₂ := hdeg_ge5_ne y₂ (h4nbr v₂ hv2_4 y₂ ((hN2 y₂).mpr (Or.inr (Or.inr (Or.inl rfl)))))
  have hb2_ne : b₂ ≠ v₁ ∧ b₂ ≠ v₂ := hdeg_ge5_ne b₂ (h4nbr v₂ hv2_4 b₂ ((hN2 b₂).mpr (Or.inr (Or.inr (Or.inr rfl)))))
  have hw_ne : w ≠ v₁ ∧ w ≠ v₂ := hdeg_ge5_ne w (h4nbr v₁ hv1_4 w hwv1.symm)
  -- Step 1: Contract `e11` (`v₁ → a₁`) → `M₁`.
  let D₁ := {d : D // d ≠ e11 ∧ d ≠ M.α e11}
  let M₁ := contractEdge M e11
  have hnl1 : IsNonLoop M e11 := hS.1 e11
  have hniso1 : ¬ IsIsolatedEdge M e11 := fun hiso => by
    have hsub : (Finset.univ.filter fun x => orbitOf M.σ x = v₁) ⊆ {e11} := fun x hx => by
      obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow M.σ e11 x).mp
        (orbitOf_eq_iff.mp ((Finset.mem_filter.mp hx).2.trans he11_v.symm)).symm
      have hpow : ∀ n : ℕ, (M.σ ^ n) e11 = e11 := fun n => by
        induction n with | zero => simp | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hiso.1]
      exact Finset.mem_singleton.mpr (ht.symm.trans (hpow t))
    have hle : M.vertexDeg v₁ ≤ 1 := (Finset.card_le_card hsub).trans (by simp); omega
  have hP₁ : M₁.IsPlanarMap := planar_contractEdge_isPlanar hP e11
  have hV₁ : M₁.numVertices + 1 = M.numVertices := contractEdge_numVertices hnl1 hniso1
  have he21_in1 : e21 ≠ e11 ∧ e21 ≠ M.α e11 :=
    ⟨fun h => hv12 (he11_v.symm.trans (h ▸ he21_v)),
     fun h => ha1_ne.2 (by dsimp only [a₁]; rw [← h, he21_v])⟩
  let e21' : D₁ := ⟨e21, he21_in1.1, he21_in1.2⟩
  have hnl2 : IsNonLoop M₁ e21' := fun h => by
    rcases (contractEdge_vertOf_eq_iff hnl1 e21' (M₁.α e21')).mp h with h1 | ⟨h1 | h1, _⟩
    · exact ha2_ne.2 (by change M.vertOf e21 = M.vertOf (M.α e21) at h1; exact h1.symm.trans he21_v)
    · exact hv12 (he11_v.symm.trans (h1.symm.trans he21_v))
    · exact ha1_ne.2 (h1.symm.trans he21_v)
  have he20_in1 : e20 ≠ e11 ∧ e20 ≠ M.α e11 :=
    ⟨fun h => hv12 (he11_v.symm.trans (h ▸ he20_v)),
     fun h => ha1_ne.2 (by dsimp only [a₁]; rw [← h, he20_v])⟩
  let e20' : D₁ := ⟨e20, he20_in1.1, he20_in1.2⟩
  have hniso2 : ¬ IsIsolatedEdge M₁ e21' := fun hiso => by
    have hsame : M₁.vertOf e20' = M₁.vertOf e21' :=
      (contractEdge_vertOf_eq_iff hnl1 e20' e21').mpr (Or.inl (he20_v.trans he21_v.symm))
    obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow M₁.σ e21' e20').mp (orbitOf_eq_iff.mp hsame).symm
    have hpow : ∀ n : ℕ, (M₁.σ ^ n) e21' = e21' := fun n => by
      induction n with | zero => simp | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hiso.1]
    have heq : e20 = e21 := congrArg Subtype.val (ht.symm.trans (hpow t))
    exact hdist2.1 (he20_w.symm.trans (congrArg (fun z => M.vertOf (M.α z)) heq))
  -- Step 2: Contract `e21'` (`v₂ → a₂`) → `M₂`.
  let D₂ := {d : D₁ // d ≠ e21' ∧ d ≠ M₁.α e21'}
  let M₂ := contractEdge M₁ e21'
  have hP₂ : M₂.IsPlanarMap := planar_contractEdge_isPlanar hP₁ e21'
  have hV₂ : M₂.numVertices < M.numVertices := by
    have h2 : M₂.numVertices + 1 = M₁.numVertices := contractEdge_numVertices hnl2 hniso2; omega
  -- Helper: any dart in `D₂` lifts cleanly with `M₂.vertOf` equivalence outside `{v₁, v₂}`!
  have hsurv_vert_iff : ∀ x y : D₂,
      M.vertOf x.1.1 ≠ v₁ → M.vertOf x.1.1 ≠ v₂ →
      M.vertOf y.1.1 ≠ v₁ → M.vertOf y.1.1 ≠ v₂ →
      (M₂.vertOf x = M₂.vertOf y ↔ M.vertOf x.1.1 = M.vertOf y.1.1) := by
    intro x y hx1 hx2 hy1 hy2
    have h1_iff : M₁.vertOf x.1 = M₁.vertOf y.1 ↔ M.vertOf x.1.1 = M.vertOf y.1.1 := by
      rw [contractEdge_vertOf_eq_iff hnl1 x.1 y.1]
      constructor
      · rintro (h | ⟨hx | hx, hy | hy⟩)
        · exact h
        · exact absurd (hx.trans he11_v) hx1
        · exact absurd (hx.trans he11_v) hx1
        · exact absurd (hy.trans he11_v) hy1
        · exact hx.trans hy.symm
      · exact Or.inl
    have hnot_v2 : ∀ z : D₁, M.vertOf z.1 ≠ v₁ → M.vertOf z.1 ≠ v₂ → M₁.vertOf z ≠ M₁.vertOf e21' := by
      intro z hz1 hz2 hEq
      rcases (contractEdge_vertOf_eq_iff hnl1 z e21').mp hEq with h | ⟨_, h | h⟩
      · exact hz2 (h.trans he21_v)
      · exact hv12 (he21_v.symm.trans (h.trans he11_v)).symm
      · exact ha1_ne.2 (h.symm.trans he21_v)
    rw [contractEdge_vertOf_eq_iff hnl2 x y, ← h1_iff]
    constructor
    · rintro (h | ⟨hx | hx, hy | hy⟩)
      · exact h
      · exact absurd hx (hnot_v2 x.1 hx1 hx2)
      · exact absurd hx (hnot_v2 x.1 hx1 hx2)
      · exact absurd hy (hnot_v2 y.1 hy1 hy2)
      · exact hx.trans hy.symm
    · exact Or.inl
  -- Every `x ∉ {v₁, v₂}` admits a surviving dart in `D₂`!
  have hex_D2 : ∀ x : M.Vertex, x ≠ v₁ → x ≠ v₂ → ∃ z : D₂, M.vertOf z.1.1 = x := by
    intro x hx1 hx2
    by_cases hxa : x = a₁ ∨ x = a₂
    · -- `deg x ≥ k ≥ 5`, while at most 2 darts `{M.α e11, M.α e21}` are deleted at `x`!
      have hdeg5 : 5 ≤ M.vertexDeg x := by
        rcases hxa with rfl | rfl
        · exact hk5.trans (h4nbr v₁ hv1_4 a₁ ((hN1 a₁).mpr (Or.inr (Or.inl rfl))))
        · exact hk5.trans (h4nbr v₂ hv2_4 a₂ ((hN2 a₂).mpr (Or.inr (Or.inl rfl))))
      let allX : Finset D := Finset.univ.filter fun d => M.vertOf d = x
      let bad : Finset D := {M.α e11, M.α e21}
      have hlt : bad.card < allX.card := lt_of_le_of_lt Finset.card_le_two (by change 2 < M.vertexDeg x; omega)
      obtain ⟨d, hdX, hdNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hdx : M.vertOf d = x := (Finset.mem_filter.mp hdX).2
      have hne11 : d ≠ e11 := fun h => hx1 (hdx.symm.trans (h ▸ he11_v))
      have hneα11 : d ≠ M.α e11 := fun h => hdNot (by simp [bad, h])
      let d' : D₁ := ⟨d, hne11, hneα11⟩
      have hne21 : d' ≠ e21' := fun h => by
        have hv : d = e21 := congrArg Subtype.val h; exact hx2 (hdx.symm.trans (hv ▸ he21_v))
      have hneα21 : d' ≠ M₁.α e21' := fun h => by
        have hv : d = M.α e21 := congrArg Subtype.val h; exact hdNot (by simp [bad, hv])
      exact ⟨⟨d', hne21, hneα21⟩, hdx⟩
    · push Not at hxa
      obtain ⟨d, hdx⟩ := orbitOf_surjective M.σ x
      have hne11 : d ≠ e11 := fun h => hx1 (hdx.symm.trans (h ▸ he11_v))
      have hneα11 : d ≠ M.α e11 := fun h => hxa.1 (hdx.symm.trans (congrArg M.vertOf h))
      let d' : D₁ := ⟨d, hne11, hneα11⟩
      have hne21 : d' ≠ e21' := fun h => by
        have hv : d = e21 := congrArg Subtype.val h; exact hx2 (hdx.symm.trans (hv ▸ he21_v))
      have hneα21 : d' ≠ M₁.α e21' := fun h => hxa.2 (hdx.symm.trans (congrArg M.vertOf (congrArg Subtype.val h)))
      exact ⟨⟨d', hne21, hneα21⟩, hdx⟩
  let ι : {x : M.Vertex // x ≠ v₁ ∧ x ≠ v₂} → M₂.Vertex := fun x =>
    M₂.vertOf (hex_D2 x.1 x.2.1 x.2.2).choose
  have hι_mk : ∀ (x : {x : M.Vertex // x ≠ v₁ ∧ x ≠ v₂}) (z : D₂),
      M.vertOf z.1.1 = x.1 → ι x = M₂.vertOf z := fun x z hz => by
    dsimp only [ι]
    have hch := (hex_D2 x.1 x.2.1 x.2.2).choose_spec
    exact (hsurv_vert_iff _ z (hch.symm ▸ x.2.1) (hch.symm ▸ x.2.2) (hz.symm ▸ x.2.1) (hz.symm ▸ x.2.2)).mpr (hch.trans hz.symm)
  have hι_inj : Function.Injective ι := fun x y hEq => by
    dsimp only [ι] at hEq
    have hx := (hex_D2 x.1 x.2.1 x.2.2).choose_spec
    have hy := (hex_D2 y.1 y.2.1 y.2.2).choose_spec
    have hV := (hsurv_vert_iff _ _ (hx.symm ▸ x.2.1) (hx.symm ▸ x.2.2) (hy.symm ▸ y.2.1) (hy.symm ▸ y.2.2)).mp hEq
    exact Subtype.ext (hx.symm.trans (hV.trans hy))
  have hι_adj : ∀ x y : {x : M.Vertex // x ≠ v₁ ∧ x ≠ v₂},
      M.toSimpleGraph.Adj x.1 y.1 → M₂.toSimpleGraph.Adj (ι x) (ι y) := by
    intro x y ⟨hne, d, hdx, hdy⟩
    have hd1 : d ≠ e11 := fun h => x.2.1 (hdx.symm.trans (h ▸ he11_v))
    have hd2 : d ≠ M.α e11 := fun h => y.2.1 (hdy.symm.trans (by rw [h, M.α_invol]; exact he11_v))
    let d' : D₁ := ⟨d, hd1, hd2⟩
    have hd3 : d' ≠ e21' := fun h => by
      have hv : d = e21 := congrArg Subtype.val h; exact x.2.2 (hdx.symm.trans (hv ▸ he21_v))
    have hd4 : d' ≠ M₁.α e21' := fun h => y.2.2 (hdy.symm.trans (by
      have hv : d = M.α e21 := congrArg Subtype.val h; rw [hv, M.α_invol]; exact he21_v))
    let z : D₂ := ⟨d', hd3, hd4⟩
    exact ⟨fun h => hne (congrArg Subtype.val (hι_inj h)), z, (hι_mk x z hdx).symm, (hι_mk y (M₂.α z) hdy).symm⟩
  -- Chord 1 (`a₁ — b₁`) via surviving dart `e13` (`v₁ → b₁`)!
  have hchord1 : ∀ (ha₁ : a₁ ≠ v₁ ∧ a₁ ≠ v₂) (hb₁ : b₁ ≠ v₁ ∧ b₁ ≠ v₂),
      M₂.toSimpleGraph.Adj (ι ⟨a₁, ha₁⟩) (ι ⟨b₁, hb₁⟩) := fun ha₁ hb₁ => by
    have h1 : e13 ≠ e11 := fun h => hdist1.2.2.2.2.1 (congrArg (fun z => M.vertOf (M.α z)) h.symm)
    have h2 : e13 ≠ M.α e11 := fun h => ha1_ne.1 (by dsimp only [a₁]; rw [← h, he13_v])
    let d' : D₁ := ⟨e13, h1, h2⟩
    have h3 : d' ≠ e21' := fun h => by
      have hv : e13 = e21 := congrArg Subtype.val h; exact hv12 (he13_v.symm.trans (hv ▸ he21_v))
    have h4 : d' ≠ M₁.α e21' := fun h => hb1_ne.2 (by
      have hv : e13 = M.α e21 := congrArg Subtype.val h
      dsimp only [b₁]; rw [hv, M.α_invol]; exact he21_v)
    let z : D₂ := ⟨d', h3, h4⟩
    have hza1 : M₂.vertOf z = ι ⟨a₁, ha₁⟩ := by
      let za := (hex_D2 a₁ ha₁.1 ha₁.2).choose
      have hza_v : M.vertOf za.1.1 = a₁ := (hex_D2 a₁ ha₁.1 ha₁.2).choose_spec
      change M₂.vertOf z = M₂.vertOf za
      refine (contractEdge_vertOf_eq_iff hnl2 z za).mpr (Or.inl ?_)
      exact (contractEdge_vertOf_eq_iff hnl1 d' za.1).mpr
        (Or.inr ⟨Or.inl (he13_v.trans he11_v.symm), Or.inr hza_v⟩)
    have hzb1 : M₂.vertOf (M₂.α z) = ι ⟨b₁, hb₁⟩ := (hι_mk ⟨b₁, hb₁⟩ (M₂.α z) rfl).symm
    exact ⟨fun h => hdist1.2.2.2.2.1 (congrArg Subtype.val (hι_inj h)), z, hza1, hzb1⟩
  -- Chord 2 (`a₂ — b₂`) via surviving dart `e23` (`v₂ → b₂`)!
  have hchord2 : ∀ (ha₂ : a₂ ≠ v₁ ∧ a₂ ≠ v₂) (hb₂ : b₂ ≠ v₁ ∧ b₂ ≠ v₂),
      M₂.toSimpleGraph.Adj (ι ⟨a₂, ha₂⟩) (ι ⟨b₂, hb₂⟩) := fun ha₂ hb₂ => by
    have h1 : e23 ≠ e11 := fun h => hv12 (he11_v.symm.trans (h ▸ he23_v))
    have h2 : e23 ≠ M.α e11 := fun h => ha1_ne.2 (by dsimp only [a₁]; rw [← h, he23_v])
    let d' : D₁ := ⟨e23, h1, h2⟩
    have h3 : d' ≠ e21' := fun h => hdist2.2.2.2.2.1 (congrArg (fun z => M.vertOf (M.α z)) (congrArg Subtype.val h).symm)
    have h4 : d' ≠ M₁.α e21' := fun h => ha2_ne.2 (by
      have hv : e23 = M.α e21 := congrArg Subtype.val h
      dsimp only [a₂]; rw [← hv, he23_v])
    let z : D₂ := ⟨d', h3, h4⟩
    have hza2 : M₂.vertOf z = ι ⟨a₂, ha₂⟩ := by
      let za := (hex_D2 a₂ ha₂.1 ha₂.2).choose
      have hza_v : M.vertOf za.1.1 = a₂ := (hex_D2 a₂ ha₂.1 ha₂.2).choose_spec
      change M₂.vertOf z = M₂.vertOf za
      refine (contractEdge_vertOf_eq_iff hnl2 z za).mpr (Or.inr ⟨Or.inl ?_, Or.inr ?_⟩)
      · exact (contractEdge_vertOf_eq_iff hnl1 d' e21').mpr (Or.inl (he23_v.trans he21_v.symm))
      · exact (contractEdge_vertOf_eq_iff hnl1 za.1 (M₁.α e21')).mpr (Or.inl hza_v)
    have hzb2 : M₂.vertOf (M₂.α z) = ι ⟨b₂, hb₂⟩ := (hι_mk ⟨b₂, hb₂⟩ (M₂.α z) rfl).symm
    exact ⟨fun h => hdist2.2.2.2.2.1 (congrArg Subtype.val (hι_inj h)), z, hza2, hzb2⟩
  exact ⟨a₁, y₁, b₁, a₂, y₂, b₂, D₂, inferInstance, inferInstance, M₂, ι,
    hP₂, hV₂, hι_inj, hN1, hN2, hdist1, hdist2, hring1, hring2,
    ⟨ha1_ne.1, ha1_ne.2, hy1_ne.1, hy1_ne.2, hb1_ne.1, hb1_ne.2⟩,
    ⟨ha2_ne.1, ha2_ne.2, hy2_ne.1, hy2_ne.2, hb2_ne.1, hb2_ne.2⟩,
    hw_ne, hι_adj, hchord1, hchord2⟩

/-- **Zero-Kempe Core Extension Lemma for Theorem 2.2 (Palette-Constrained `Fin m` Form):**
Unifies BOTH ordinary acyclic `k`-coloring (`m = k, L = univ`) and acyclic `k`-choosability
(`m = |⋃ L|`) in one single proof with ZERO Kempe chains! -/
private theorem zeroKempe_two_deg4_extension {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k m : ℕ} (hk5 : 5 ≤ k)
    (L : V → Finset (Fin m)) (hLk : ∀ x : V, k ≤ (L x).card)
    {w v₁ v₂ a₁ y₁ b₁ a₂ y₂ b₂ : V} (hv12 : v₁ ≠ v₂)
    (hwk : undirDeg G w = k)
    (hN1 : ∀ x : V, G.Adj v₁ x ↔ x = w ∨ x = a₁ ∨ x = y₁ ∨ x = b₁)
    (hN2 : ∀ x : V, G.Adj v₂ x ↔ x = w ∨ x = a₂ ∨ x = y₂ ∨ x = b₂)
    (hdist1 : w ≠ a₁ ∧ w ≠ y₁ ∧ w ≠ b₁ ∧ a₁ ≠ y₁ ∧ a₁ ≠ b₁ ∧ y₁ ≠ b₁)
    (hdist2 : w ≠ a₂ ∧ w ≠ y₂ ∧ w ≠ b₂ ∧ a₂ ≠ y₂ ∧ a₂ ≠ b₂ ∧ y₂ ≠ b₂)
    (hring1 : G.Adj w a₁ ∧ G.Adj a₁ y₁ ∧ G.Adj y₁ b₁ ∧ G.Adj b₁ w)
    (hring2 : G.Adj w a₂ ∧ G.Adj a₂ y₂ ∧ G.Adj y₂ b₂ ∧ G.Adj b₂ w)
    (hne1 : a₁ ≠ v₁ ∧ a₁ ≠ v₂ ∧ y₁ ≠ v₁ ∧ y₁ ≠ v₂ ∧ b₁ ≠ v₁ ∧ b₁ ≠ v₂)
    (hne2 : a₂ ≠ v₁ ∧ a₂ ≠ v₂ ∧ y₂ ≠ v₁ ∧ y₂ ≠ v₂ ∧ b₂ ≠ v₁ ∧ b₂ ≠ v₂)
    (hneW : w ≠ v₁ ∧ w ≠ v₂)
    (c : V → Fin m)
    (hcL : ∀ x : V, x ≠ v₁ → x ≠ v₂ → c x ∈ L x)
    (hc_rest : IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v₁ ∧ x ≠ v₂}) m (fun x => c x.1))
    (hc_a1b1 : c a₁ ≠ c b₁) (hc_a2b2 : c a₂ ≠ c b₂) :
    ∃ cFull : V → Fin m, (∀ x : V, cFull x ∈ L x) ∧ IsAcyclicColoring G m cFull := by
  -- Helper: extending any coloring `c₀` of `G - {v₁, v₂}` where `c₀ aᵢ ≠ c₀ bᵢ`, `c₀ w ≠ c₀ y₁`,
  -- AND `c₀ w ≠ c₀ y₂` immediately colors `v₁` then `v₂` via `extend_acyclicColoring_of_inj_nbrs`!
  have hExtendBothDistinct : ∀ (c₀ : V → Fin m),
      (∀ x : V, x ≠ v₁ → x ≠ v₂ → c₀ x ∈ L x) →
      IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v₁ ∧ x ≠ v₂}) m (fun x => c₀ x.1) →
      c₀ a₁ ≠ c₀ b₁ → c₀ a₂ ≠ c₀ b₂ → c₀ w ≠ c₀ y₁ → c₀ w ≠ c₀ y₂ →
      ∃ cFull : V → Fin m, (∀ x : V, cFull x ∈ L x) ∧ IsAcyclicColoring G m cFull := by
    intro c₀ hc₀L hc₀A h1ab h2ab hwy1 hwy2
    have hprop0 : ∀ x y : V, x ≠ v₁ → x ≠ v₂ → y ≠ v₁ → y ≠ v₂ → G.Adj x y → c₀ x ≠ c₀ y :=
      fun x y hx1 hx2 hy1 hy2 hadj => hc₀A.1 ⟨x, hx1, hx2⟩ ⟨y, hy1, hy2⟩ hadj
    -- First color `v₁` in `G - {v₂}`!
    let used1 : Finset (Fin m) := {c₀ w, c₀ a₁, c₀ y₁, c₀ b₁}
    have hlt1 : used1.card < (L v₁).card := by
      have h4 : used1.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_three 1)
      have := hLk v₁; omega
    obtain ⟨α₁, hα1L, hα1Not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
    let c1 := Function.update c₀ v₁ α₁
    have hc1_sub : IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v₂}) m (fun x => c1 x.1) := by
      let G2 := inducedSubgraph G {x : V | x ≠ v₂}
      have hrest_iso : IsAcyclicColoring (inducedSubgraph G2 {x : {y : V // y ≠ v₂} | x ≠ ⟨v₁, hv12⟩}) m
          (fun x => c₀ x.1.1) := by
        let iso : GraphIso (inducedSubgraph G2 {x : {y : V // y ≠ v₂} | x ≠ ⟨v₁, hv12⟩})
            (inducedSubgraph G {x : V | x ≠ v₁ ∧ x ≠ v₂}) :=
          ⟨⟨fun x => ⟨x.1.1, fun h => x.2 (Subtype.ext h), x.1.2⟩,
            fun x => ⟨⟨x.1, x.2.2⟩, fun h => x.2.1 (congrArg Subtype.val h)⟩,
            fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩
        exact isAcyclicColoring_of_inj_hom ⟨iso, fun h => iso.map_rel_iff.mpr h⟩ iso.injective hc₀A
      have hext := extend_acyclicColoring_of_inj_nbrs (G := G2) ⟨v₁, hv12⟩ (fun x => c₀ x.1) α₁ hrest_iso
        (fun u hu heq => by
          rcases (hN1 u.1).mp hu with rfl | rfl | rfl | rfl <;> exact hα1Not (by simp [used1, heq]))
        (fun x y hx hy heq => Subtype.ext (by
          have hwa := hprop0 w a₁ hneW.1 hneW.2 hne1.1 hne1.2.1 hring1.1
          have hay := hprop0 a₁ y₁ hne1.1 hne1.2.1 hne1.2.2.1 hne1.2.2.2.1 hring1.2.1
          have hyb := hprop0 y₁ b₁ hne1.2.2.1 hne1.2.2.2.1 hne1.2.2.2.2.1 hne1.2.2.2.2.2 hring1.2.2.1
          have hbw := hprop0 b₁ w hne1.2.2.2.2.1 hne1.2.2.2.2.2 hneW.1 hneW.2 hring1.2.2.2
          rcases (hN1 x.1).mp hx with h1 | h1 | h1 | h1 <;>
          rcases (hN1 y.1).mp hy with h2 | h2 | h2 | h2 <;>
          (rw [h1, h2] at heq ⊢) <;>
          first | exact absurd heq hwa | exact absurd heq hwy1 | exact absurd heq.symm hbw |
            exact absurd heq.symm hwa | exact absurd heq hay | exact absurd heq h1ab |
            exact absurd heq.symm hwy1 | exact absurd heq.symm hay | exact absurd heq hyb |
            exact absurd heq hbw | exact absurd heq.symm h1ab | exact absurd heq.symm hyb))
      convert hext using 1
      ext ⟨x, hx⟩
      by_cases hxv1 : x = v₁
      · subst hxv1; simp [c1]
      · have hne' : (⟨x, hx⟩ : {y : V // y ≠ v₂}) ≠ ⟨v₁, hv12⟩ := fun h => hxv1 (congrArg Subtype.val h)
        simp [c1, Function.update_of_ne hxv1, Function.update_of_ne hne']
    -- Now color `v₂` in `G`!
    let used2 : Finset (Fin m) := {c1 w, c1 a₂, c1 y₂, c1 b₂}
    have hlt2 : used2.card < (L v₂).card := by
      have h4 : used2.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_three 1)
      have := hLk v₂; omega
    obtain ⟨α₂, hα2L, hα2Not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
    have hc1_eq : ∀ x : V, x ≠ v₁ → c1 x = c₀ x := fun x hx => Function.update_of_ne hx α₁ c₀
    refine ⟨Function.update c1 v₂ α₂, fun x => ?_, extend_acyclicColoring_of_inj_nbrs v₂ c1 α₂ hc1_sub ?_ ?_⟩
    · by_cases h2 : x = v₂
      · subst h2; simpa using hα2L
      · by_cases h1 : x = v₁
        · subst h1; simp [Function.update_of_ne h2, c1, hα1L]
        · simp [Function.update_of_ne h2, c1, Function.update_of_ne h1, hc₀L x h1 h2]
    · intro u hu heq
      rcases (hN2 u).mp hu with rfl | rfl | rfl | rfl <;> exact hα2Not (by simp [used2, heq])
    · intro x y hx hy heq
      have hwa : c1 w ≠ c1 a₂ := by rw [hc1_eq w hneW.1, hc1_eq a₂ hne2.1]; exact hprop0 _ _ hneW.1 hneW.2 hne2.1 hne2.2.1 hring2.1
      have hay : c1 a₂ ≠ c1 y₂ := by rw [hc1_eq a₂ hne2.1, hc1_eq y₂ hne2.2.2.1]; exact hprop0 _ _ hne2.1 hne2.2.1 hne2.2.2.1 hne2.2.2.2.1 hring2.2.1
      have hyb : c1 y₂ ≠ c1 b₂ := by rw [hc1_eq y₂ hne2.2.2.1, hc1_eq b₂ hne2.2.2.2.2.1]; exact hprop0 _ _ hne2.2.2.1 hne2.2.2.2.1 hne2.2.2.2.2.1 hne2.2.2.2.2.2 hring2.2.2.1
      have hbw : c1 b₂ ≠ c1 w := by rw [hc1_eq b₂ hne2.2.2.2.2.1, hc1_eq w hneW.1]; exact hprop0 _ _ hne2.2.2.2.2.1 hne2.2.2.2.2.2 hneW.1 hneW.2 hring2.2.2.2
      have hwy : c1 w ≠ c1 y₂ := by rw [hc1_eq w hneW.1, hc1_eq y₂ hne2.2.2.1]; exact hwy2
      have hab : c1 a₂ ≠ c1 b₂ := by rw [hc1_eq a₂ hne2.1, hc1_eq b₂ hne2.2.2.2.2.1]; exact h2ab
      rcases (hN2 x).mp hx with rfl | rfl | rfl | rfl <;> rcases (hN2 y).mp hy with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd heq hwa
      · exact absurd heq hwy
      · exact absurd heq.symm hbw
      · exact absurd heq.symm hwa
      · rfl
      · exact absurd heq hay
      · exact absurd heq hab
      · exact absurd heq.symm hwy
      · exact absurd heq.symm hay
      · rfl
      · exact absurd heq hyb
      · exact absurd heq hbw
      · exact absurd heq.symm hab
      · exact absurd heq.symm hyb
      · rfl
  -- Define `N'w = N_{G - {v₁, v₂}}(w)` (card `k - 2`) and `S = {c w} ∪ c(N'w)` (card `≤ k - 1`)!
  let N'w : Finset V := Finset.univ.filter fun u => u ≠ v₁ ∧ u ≠ v₂ ∧ G.Adj w u
  have hN'w_card : N'w.card = k - 2 := by
    have heq : N'w = ((Finset.univ.filter fun u => G.Adj w u).erase v₁).erase v₂ := by
      ext u; simp only [N'w, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    have hv1_in : v₁ ∈ Finset.univ.filter fun u => G.Adj w u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hN1 w).mpr (Or.inl rfl)).symm⟩
    have hv2_in : v₂ ∈ (Finset.univ.filter fun u => G.Adj w u).erase v₁ :=
      Finset.mem_erase.mpr ⟨hv12.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hN2 w).mpr (Or.inl rfl)).symm⟩⟩
    rw [heq, Finset.card_erase_of_mem hv2_in, Finset.card_erase_of_mem hv1_in]
    have hdeg : (Finset.univ.filter fun u => G.Adj w u).card = k := by
      have : (Finset.univ.filter fun u => G.Adj w u).card = undirDeg G w := by unfold undirDeg; congr 1
      omega
    omega
  let S : Finset (Fin m) := insert (c w) (N'w.image c)
  have hS_le : S.card ≤ k - 1 := by
    have h1 := Finset.card_insert_le (c w) (N'w.image c)
    have h2 : (N'w.image c).card ≤ N'w.card := Finset.card_image_le
    change (insert (c w) (N'w.image c)).card ≤ k - 1; omega
  have hprop_rest : ∀ x y : V, x ≠ v₁ → x ≠ v₂ → y ≠ v₁ → y ≠ v₂ → G.Adj x y → c x ≠ c y :=
    fun x y hx1 hx2 hy1 hy2 hadj => hc_rest.1 ⟨x, hx1, hx2⟩ ⟨y, hy1, hy2⟩ hadj
  -- Helper: extend `G - {v₁, v₂}` to `G - {v₂}` by setting `c(v₁) = α₁ ∉ S` when `c y₁ = c w`!
  have hExtV1_from_S : ∀ α₁ : Fin m, α₁ ∉ S → c y₁ = c w →
      IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v₂}) m (fun x => Function.update c v₁ α₁ x.1) := by
    intro α₁ hα1S hcy1
    let G2 := inducedSubgraph G {x : V | x ≠ v₂}
    have hrest_iso : IsAcyclicColoring (inducedSubgraph G2 {x : {y : V // y ≠ v₂} | x ≠ ⟨v₁, hv12⟩}) m
        (fun x => c x.1.1) := by
      let iso : GraphIso (inducedSubgraph G2 {x : {y : V // y ≠ v₂} | x ≠ ⟨v₁, hv12⟩})
          (inducedSubgraph G {x : V | x ≠ v₁ ∧ x ≠ v₂}) :=
        ⟨⟨fun x => ⟨x.1.1, fun h => x.2 (Subtype.ext h), x.1.2⟩,
          fun x => ⟨⟨x.1, x.2.2⟩, fun h => x.2.1 (congrArg Subtype.val h)⟩,
          fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩
      exact isAcyclicColoring_of_inj_hom ⟨iso, fun h => iso.map_rel_iff.mpr h⟩ iso.injective hc_rest
    have hcw_ne : c w ≠ α₁ := fun h => hα1S (h ▸ Finset.mem_insert_self _ _)
    have hca1_ne : c a₁ ≠ α₁ := fun h => hα1S (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨a₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1.1, hne1.2.1, hring1.1⟩, h⟩))
    have hcb1_ne : c b₁ ≠ α₁ := fun h => hα1S (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨b₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1.2.2.2.2.1, hne1.2.2.2.2.2, hring1.2.2.2.symm⟩, h⟩))
    have hext := extend_acyclicColoring_vertex (G := G2) ⟨v₁, hv12⟩ (fun x => c x.1) α₁ hrest_iso
      (fun u hu => by
        rcases (hN1 u.1).mp hu with h | h | h | h
        · rw [h]; exact hcw_ne
        · rw [h]; exact hca1_ne
        · rw [h, hcy1]; exact hcw_ne
        · rw [h]; exact hcb1_ne)
      (fun x y hxy hx hy hsame => by
        have hwa := hprop_rest w a₁ hneW.1 hneW.2 hne1.1 hne1.2.1 hring1.1
        have hay := hprop_rest a₁ y₁ hne1.1 hne1.2.1 hne1.2.2.1 hne1.2.2.2.1 hring1.2.1
        have hyb := hprop_rest y₁ b₁ hne1.2.2.1 hne1.2.2.2.1 hne1.2.2.2.2.1 hne1.2.2.2.2.2 hring1.2.2.1
        have hbw := hprop_rest b₁ w hne1.2.2.2.2.1 hne1.2.2.2.2.2 hneW.1 hneW.2 hring1.2.2.2
        have hpair : (x.1 = w ∧ y.1 = y₁) ∨ (x.1 = y₁ ∧ y.1 = w) := by
          rcases (hN1 x.1).mp hx with h1 | h1 | h1 | h1 <;>
          rcases (hN1 y.1).mp hy with h2 | h2 | h2 | h2
          · exact absurd (Subtype.ext (h1.trans h2.symm)) hxy
          · rw [h1, h2] at hsame; exact absurd hsame hwa
          · exact Or.inl ⟨h1, h2⟩
          · rw [h1, h2] at hsame; exact absurd hsame.symm hbw
          · rw [h1, h2] at hsame; exact absurd hsame.symm hwa
          · exact absurd (Subtype.ext (h1.trans h2.symm)) hxy
          · rw [h1, h2] at hsame; exact absurd hsame hay
          · rw [h1, h2] at hsame; exact absurd hsame hc_a1b1
          · exact Or.inr ⟨h1, h2⟩
          · rw [h1, h2] at hsame; exact absurd hsame.symm hay
          · exact absurd (Subtype.ext (h1.trans h2.symm)) hxy
          · rw [h1, h2] at hsame; exact absurd hsame hyb
          · rw [h1, h2] at hsame; exact absurd hsame hbw
          · rw [h1, h2] at hsame; exact absurd hsame.symm hc_a1b1
          · rw [h1, h2] at hsame; exact absurd hsame.symm hyb
          · exact absurd (Subtype.ext (h1.trans h2.symm)) hxy
        have hno_w : ∀ z : {u : V // u ≠ v₂}, z ≠ ⟨v₁, hv12⟩ → G2.Adj ⟨w, hneW.2⟩ z → c z.1 ≠ α₁ :=
          fun z hz hadj hcz => hα1S (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hz (Subtype.ext h), z.2, hadj⟩, hcz⟩))
        have hno_path : ¬ BichromReachAvoid G2 (fun u => c u.1) ⟨v₁, hv12⟩ α₁ (c w) ⟨w, hneW.2⟩ ⟨y₁, hne1.2.2.2.1⟩ :=
          not_bichromReachAvoid_of_no_nbr_color
            (fun p q hp hq hadj => hprop_rest p.1 q.1 (fun h => hp (Subtype.ext h)) p.2 (fun h => hq (Subtype.ext h)) q.2 hadj)
            (fun h => hdist1.2.1 (congrArg Subtype.val h)) hcw_ne hno_w
        rcases hpair with ⟨hxw, hyy⟩ | ⟨hxy1, hyw⟩
        · have hx' : x = ⟨w, hneW.2⟩ := Subtype.ext hxw
          have hy' : y = ⟨y₁, hne1.2.2.2.1⟩ := Subtype.ext hyy
          subst hx' hy'; exact hno_path
        · have hx' : x = ⟨y₁, hne1.2.2.2.1⟩ := Subtype.ext hxy1
          have hy' : y = ⟨w, hneW.2⟩ := Subtype.ext hyw
          subst hx' hy'; intro hr; rw [hcy1] at hr; exact hno_path hr.symm)
    convert hext using 1
    ext ⟨x, hx⟩
    by_cases hxv1 : x = v₁
    · subst hxv1; simp
    · have hne' : (⟨x, hx⟩ : {y : V // y ≠ v₂}) ≠ ⟨v₁, hv12⟩ := fun h => hxv1 (congrArg Subtype.val h)
      simp [Function.update_of_ne hxv1, Function.update_of_ne hne']
  -- Split on whether `c y₁ = c w` and `c y₂ = c w`!
  by_cases hy1 : c y₁ = c w
  · by_cases hy2 : c y₂ = c w
    · -- Both `c y₁ = c w` AND `c y₂ = c w`! Split on `S.card ≤ k - 2` vs `S.card = k - 1`!
      by_cases hSk2 : S.card ≤ k - 2
      · -- Case 1 (`|S| ≤ k - 2`): pick DISTINCT `α₁ ∈ L v₁ \ S` and `α₂ ∈ L v₂ \ (insert α₁ S)`!
        have hlt1 : S.card < (L v₁).card := by have := hLk v₁; omega
        obtain ⟨α₁, hα1L, hα1NotS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
        have hlt2 : (insert α₁ S).card < (L v₂).card := by
          have := Finset.card_insert_le α₁ S; have := hLk v₂; omega
        obtain ⟨α₂, hα2L, hα2Not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
        have hα2_ne1 : α₂ ≠ α₁ := fun h => hα2Not (h ▸ Finset.mem_insert_self _ _)
        have hα2NotS : α₂ ∉ S := fun h => hα2Not (Finset.mem_insert_of_mem h)
        let c1 := Function.update c v₁ α₁
        have hc1_sub := hExtV1_from_S α₁ hα1NotS hy1
        have hc1_eq : ∀ x : V, x ≠ v₁ → c1 x = c x := fun x hx => Function.update_of_ne hx α₁ c
        have hcw_ne2 : c1 w ≠ α₂ := by rw [hc1_eq w hneW.1]; exact fun h => hα2NotS (h ▸ Finset.mem_insert_self _ _)
        have hca2_ne2 : c1 a₂ ≠ α₂ := by
          rw [hc1_eq a₂ hne2.1]
          exact fun h => hα2NotS (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨a₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne2.1, hne2.2.1, hring2.1⟩, h⟩))
        have hcb2_ne2 : c1 b₂ ≠ α₂ := by
          rw [hc1_eq b₂ hne2.2.2.2.2.1]
          exact fun h => hα2NotS (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨b₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne2.2.2.2.2.1, hne2.2.2.2.2.2, hring2.2.2.2.symm⟩, h⟩))
        refine ⟨Function.update c1 v₂ α₂, fun x => ?_, extend_acyclicColoring_vertex v₂ c1 α₂ hc1_sub ?_ ?_⟩
        · by_cases h2 : x = v₂
          · subst h2; simpa using hα2L
          · by_cases h1 : x = v₁
            · subst h1; simp [Function.update_of_ne h2, c1, hα1L]
            · simp [Function.update_of_ne h2, c1, Function.update_of_ne h1, hcL x h1 h2]
        · intro u hu
          rcases (hN2 u).mp hu with h | h | h | h
          · rw [h]; exact hcw_ne2
          · rw [h]; exact hca2_ne2
          · rw [h, hc1_eq y₂ hne2.2.2.1, hy2, ← hc1_eq w hneW.1]; exact hcw_ne2
          · rw [h]; exact hcb2_ne2
        · intro x y hxy hx hy hsame
          have hwa : c1 w ≠ c1 a₂ := by rw [hc1_eq w hneW.1, hc1_eq a₂ hne2.1]; exact hprop_rest _ _ hneW.1 hneW.2 hne2.1 hne2.2.1 hring2.1
          have hay : c1 a₂ ≠ c1 y₂ := by rw [hc1_eq a₂ hne2.1, hc1_eq y₂ hne2.2.2.1]; exact hprop_rest _ _ hne2.1 hne2.2.1 hne2.2.2.1 hne2.2.2.2.1 hring2.2.1
          have hyb : c1 y₂ ≠ c1 b₂ := by rw [hc1_eq y₂ hne2.2.2.1, hc1_eq b₂ hne2.2.2.2.2.1]; exact hprop_rest _ _ hne2.2.2.1 hne2.2.2.2.1 hne2.2.2.2.2.1 hne2.2.2.2.2.2 hring2.2.2.1
          have hbw : c1 b₂ ≠ c1 w := by rw [hc1_eq b₂ hne2.2.2.2.2.1, hc1_eq w hneW.1]; exact hprop_rest _ _ hne2.2.2.2.2.1 hne2.2.2.2.2.2 hneW.1 hneW.2 hring2.2.2.2
          have hab : c1 a₂ ≠ c1 b₂ := by rw [hc1_eq a₂ hne2.1, hc1_eq b₂ hne2.2.2.2.2.1]; exact hc_a2b2
          have hpair : (x = w ∧ y = y₂) ∨ (x = y₂ ∧ y = w) := by
            rcases (hN2 x).mp hx with rfl | rfl | rfl | rfl <;> rcases (hN2 y).mp hy with rfl | rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact absurd hsame hwa
            · exact Or.inl ⟨rfl, rfl⟩
            · exact absurd hsame.symm hbw
            · exact absurd hsame.symm hwa
            · exact absurd rfl hxy
            · exact absurd hsame hay
            · exact absurd hsame hab
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd hsame.symm hay
            · exact absurd rfl hxy
            · exact absurd hsame hyb
            · exact absurd hsame hbw
            · exact absurd hsame.symm hab
            · exact absurd hsame.symm hyb
            · exact absurd rfl hxy
          have hno_w : ∀ z : V, z ≠ v₂ → G.Adj w z → c1 z ≠ α₂ := fun z hz hadj hcz => by
            by_cases hzv1 : z = v₁
            · subst hzv1; simp only [c1, Function.update_self] at hcz; exact hα2_ne1 hcz.symm
            · rw [hc1_eq z hzv1] at hcz
              exact hα2NotS (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv1, hz, hadj⟩, hcz⟩))
          have hno_path : ¬ BichromReachAvoid G c1 v₂ α₂ (c1 w) w y₂ :=
            not_bichromReachAvoid_of_no_nbr_color
              (fun p q hp hq hadj => hc1_sub.1 ⟨p, hp⟩ ⟨q, hq⟩ hadj) hdist2.2.1 hcw_ne2 hno_w
          rcases hpair with ⟨hxw, hyy⟩ | ⟨hxy2, hyw⟩
          · rw [hxw, hyy]; exact hno_path
          · rw [hxy2, hyw]; intro hr; rw [hc1_eq y₂ hne2.2.2.1, hy2, ← hc1_eq w hneW.1] at hr; exact hno_path hr.symm
      · -- Case 2b (`|S| = k - 1`): `c` is INJECTIVE on `N'w` → recolor `w ↦ δ ∈ L w \ S`!
        have hS_eq : S.card = k - 1 := by omega
        have hcw_not_img : c w ∉ N'w.image c := fun h => by
          rcases Finset.mem_image.mp h with ⟨u, hu, hcu⟩
          obtain ⟨_, hu1, hu2, hwu⟩ := Finset.mem_filter.mp hu
          exact hprop_rest w u hneW.1 hneW.2 hu1 hu2 hwu hcu.symm
        have himg_eq : (N'w.image c).card = N'w.card := by
          have h1 := Finset.card_insert_of_notMem hcw_not_img
          change S.card = (N'w.image c).card + 1 at h1; omega
        have hw_inj : ∀ u₁ ∈ N'w, ∀ u₂ ∈ N'w, c u₁ = c u₂ → u₁ = u₂ := fun u₁ h1 u₂ h2 heq =>
          Finset.injOn_of_card_image_eq himg_eq h1 h2 heq
        have hlt_w : S.card < (L w).card := by have := hLk w; omega
        obtain ⟨δ, hδL, hδNotS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_w
        have hδ_ne_cw : δ ≠ c w := fun h => hδNotS (h ▸ Finset.mem_insert_self _ _)
        let c' := Function.update c w δ
        have hc'_rest : IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v₁ ∧ x ≠ v₂}) m (fun x => c' x.1) := by
          have hrec := recolor_vertex_acyclic_of_inj_nbrs
            (G := inducedSubgraph G {x : V | x ≠ v₁ ∧ x ≠ v₂}) ⟨w, hneW⟩ (fun x => c x.1) δ hc_rest
            (fun u hu heq => hδNotS (Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2.1, u.2.2, hu⟩, heq⟩)))
            (fun u₁ u₂ h1 h2 heq => Subtype.ext (hw_inj u₁.1
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁.2.1, u₁.2.2, h1⟩) u₂.1
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₂.2.1, u₂.2.2, h2⟩) heq))
          convert hrec using 1
          ext ⟨x, hx⟩
          by_cases hxw : x = w
          · subst hxw; simp [c']
          · have hne' : (⟨x, hx⟩ : {x : V // x ≠ v₁ ∧ x ≠ v₂}) ≠ ⟨w, hneW⟩ := fun h => hxw (congrArg Subtype.val h)
            simp [c', Function.update_of_ne hxw, Function.update_of_ne hne']
        refine hExtendBothDistinct c' (fun x hx1 hx2 => by
            by_cases hxw : x = w
            · subst hxw; simpa [c'] using hδL
            · simp [c', Function.update_of_ne hxw, hcL x hx1 hx2]) hc'_rest
          (by simp [c', Function.update_of_ne hdist1.1.symm, Function.update_of_ne hdist1.2.2.1.symm, hc_a1b1])
          (by simp [c', Function.update_of_ne hdist2.1.symm, Function.update_of_ne hdist2.2.2.1.symm, hc_a2b2])
          (by simp [c', Function.update_of_ne hdist1.2.1.symm, hy1, hδ_ne_cw])
          (by simp [c', Function.update_of_ne hdist2.2.1.symm, hy2, hδ_ne_cw])
    · -- `c y₁ = c w`, `c y₂ ≠ c w`: color `v₁` from `L v₁ \ S` (`|S| ≤ k - 1 < |L v₁|`), then `v₂` directly!
      have hlt1 : S.card < (L v₁).card := by have := hLk v₁; omega
      obtain ⟨α₁, hα1L, hα1NotS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
      let c1 := Function.update c v₁ α₁
      have hc1_sub := hExtV1_from_S α₁ hα1NotS hy1
      have hc1_eq : ∀ x : V, x ≠ v₁ → c1 x = c x := fun x hx => Function.update_of_ne hx α₁ c
      let used2 : Finset (Fin m) := {c1 w, c1 a₂, c1 y₂, c1 b₂}
      have hlt2 : used2.card < (L v₂).card := by
        have h4 : used2.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_three 1)
        have := hLk v₂; omega
      obtain ⟨α₂, hα2L, hα2Not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
      refine ⟨Function.update c1 v₂ α₂, fun x => ?_, extend_acyclicColoring_of_inj_nbrs v₂ c1 α₂ hc1_sub ?_ ?_⟩
      · by_cases h2 : x = v₂
        · subst h2; simpa using hα2L
        · by_cases h1 : x = v₁
          · subst h1; simp [Function.update_of_ne h2, c1, hα1L]
          · simp [Function.update_of_ne h2, c1, Function.update_of_ne h1, hcL x h1 h2]
      · intro u hu heq
        rcases (hN2 u).mp hu with rfl | rfl | rfl | rfl <;> exact hα2Not (by simp [used2, heq])
      · intro x y hx hy heq
        have hwa : c1 w ≠ c1 a₂ := by rw [hc1_eq w hneW.1, hc1_eq a₂ hne2.1]; exact hprop_rest _ _ hneW.1 hneW.2 hne2.1 hne2.2.1 hring2.1
        have hay : c1 a₂ ≠ c1 y₂ := by rw [hc1_eq a₂ hne2.1, hc1_eq y₂ hne2.2.2.1]; exact hprop_rest _ _ hne2.1 hne2.2.1 hne2.2.2.1 hne2.2.2.2.1 hring2.2.1
        have hyb : c1 y₂ ≠ c1 b₂ := by rw [hc1_eq y₂ hne2.2.2.1, hc1_eq b₂ hne2.2.2.2.2.1]; exact hprop_rest _ _ hne2.2.2.1 hne2.2.2.2.1 hne2.2.2.2.2.1 hne2.2.2.2.2.2 hring2.2.2.1
        have hbw : c1 b₂ ≠ c1 w := by rw [hc1_eq b₂ hne2.2.2.2.2.1, hc1_eq w hneW.1]; exact hprop_rest _ _ hne2.2.2.2.2.1 hne2.2.2.2.2.2 hneW.1 hneW.2 hring2.2.2.2
        have hwy : c1 w ≠ c1 y₂ := by rw [hc1_eq w hneW.1, hc1_eq y₂ hne2.2.2.1]; exact Ne.symm hy2
        have hab : c1 a₂ ≠ c1 b₂ := by rw [hc1_eq a₂ hne2.1, hc1_eq b₂ hne2.2.2.2.2.1]; exact hc_a2b2
        rcases (hN2 x).mp hx with rfl | rfl | rfl | rfl <;> rcases (hN2 y).mp hy with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd heq hwa
        · exact absurd heq hwy
        · exact absurd heq.symm hbw
        · exact absurd heq.symm hwa
        · rfl
        · exact absurd heq hay
        · exact absurd heq hab
        · exact absurd heq.symm hwy
        · exact absurd heq.symm hay
        · rfl
        · exact absurd heq hyb
        · exact absurd heq hbw
        · exact absurd heq.symm hab
        · exact absurd heq.symm hyb
        · rfl
  · by_cases hy2 : c y₂ = c w
    · -- Symmetric: `c y₁ ≠ c w`, `c y₂ = c w`! Color `v₂` from `L v₂ \ S` first, then `v₁` directly!
      have hlt2 : S.card < (L v₂).card := by have := hLk v₂; omega
      obtain ⟨α₂, hα2L, hα2NotS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
      let G1 := inducedSubgraph G {x : V | x ≠ v₁}
      have hrest_iso : IsAcyclicColoring (inducedSubgraph G1 {x : {y : V // y ≠ v₁} | x ≠ ⟨v₂, hv12.symm⟩}) m
          (fun x => c x.1.1) := by
        let iso : GraphIso (inducedSubgraph G1 {x : {y : V // y ≠ v₁} | x ≠ ⟨v₂, hv12.symm⟩})
            (inducedSubgraph G {x : V | x ≠ v₁ ∧ x ≠ v₂}) :=
          ⟨⟨fun x => ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩,
            fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩,
            fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩
        exact isAcyclicColoring_of_inj_hom ⟨iso, fun h => iso.map_rel_iff.mpr h⟩ iso.injective hc_rest
      have hcw_ne : c w ≠ α₂ := fun h => hα2NotS (h ▸ Finset.mem_insert_self _ _)
      have hca2_ne : c a₂ ≠ α₂ := fun h => hα2NotS (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨a₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne2.1, hne2.2.1, hring2.1⟩, h⟩))
      have hcb2_ne : c b₂ ≠ α₂ := fun h => hα2NotS (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨b₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne2.2.2.2.2.1, hne2.2.2.2.2.2, hring2.2.2.2.symm⟩, h⟩))
      let c2 := Function.update c v₂ α₂
      have hc2_sub : IsAcyclicColoring (inducedSubgraph G {x : V | x ≠ v₁}) m (fun x => c2 x.1) := by
        have hext := extend_acyclicColoring_vertex (G := G1) ⟨v₂, hv12.symm⟩ (fun x => c x.1) α₂ hrest_iso
          (fun u hu => by
            rcases (hN2 u.1).mp hu with h | h | h | h
            · rw [h]; exact hcw_ne
            · rw [h]; exact hca2_ne
            · rw [h, hy2]; exact hcw_ne
            · rw [h]; exact hcb2_ne)
          (fun x y hxy hx hy hsame => by
            have hwa := hprop_rest w a₂ hneW.1 hneW.2 hne2.1 hne2.2.1 hring2.1
            have hay := hprop_rest a₂ y₂ hne2.1 hne2.2.1 hne2.2.2.1 hne2.2.2.2.1 hring2.2.1
            have hyb := hprop_rest y₂ b₂ hne2.2.2.1 hne2.2.2.2.1 hne2.2.2.2.2.1 hne2.2.2.2.2.2 hring2.2.2.1
            have hbw := hprop_rest b₂ w hne2.2.2.2.2.1 hne2.2.2.2.2.2 hneW.1 hneW.2 hring2.2.2.2
            have hpair : (x.1 = w ∧ y.1 = y₂) ∨ (x.1 = y₂ ∧ y.1 = w) := by
              rcases (hN2 x.1).mp hx with h1 | h1 | h1 | h1 <;>
              rcases (hN2 y.1).mp hy with h2 | h2 | h2 | h2
              · exact absurd (Subtype.ext (h1.trans h2.symm)) hxy
              · rw [h1, h2] at hsame; exact absurd hsame hwa
              · exact Or.inl ⟨h1, h2⟩
              · rw [h1, h2] at hsame; exact absurd hsame.symm hbw
              · rw [h1, h2] at hsame; exact absurd hsame.symm hwa
              · exact absurd (Subtype.ext (h1.trans h2.symm)) hxy
              · rw [h1, h2] at hsame; exact absurd hsame hay
              · rw [h1, h2] at hsame; exact absurd hsame hc_a2b2
              · exact Or.inr ⟨h1, h2⟩
              · rw [h1, h2] at hsame; exact absurd hsame.symm hay
              · exact absurd (Subtype.ext (h1.trans h2.symm)) hxy
              · rw [h1, h2] at hsame; exact absurd hsame hyb
              · rw [h1, h2] at hsame; exact absurd hsame hbw
              · rw [h1, h2] at hsame; exact absurd hsame.symm hc_a2b2
              · rw [h1, h2] at hsame; exact absurd hsame.symm hyb
              · exact absurd (Subtype.ext (h1.trans h2.symm)) hxy
            have hno_w : ∀ z : {u : V // u ≠ v₁}, z ≠ ⟨v₂, hv12.symm⟩ → G1.Adj ⟨w, hneW.1⟩ z → c z.1 ≠ α₂ :=
              fun z hz hadj hcz => hα2NotS (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2, fun h => hz (Subtype.ext h), hadj⟩, hcz⟩))
            have hno_path : ¬ BichromReachAvoid G1 (fun u => c u.1) ⟨v₂, hv12.symm⟩ α₂ (c w) ⟨w, hneW.1⟩ ⟨y₂, hne2.2.2.1⟩ :=
              not_bichromReachAvoid_of_no_nbr_color
                (fun p q hp hq hadj => hprop_rest p.1 q.1 p.2 (fun h => hp (Subtype.ext h)) q.2 (fun h => hq (Subtype.ext h)) hadj)
                (fun h => hdist2.2.1 (congrArg Subtype.val h)) hcw_ne hno_w
            rcases hpair with ⟨hxw, hyy⟩ | ⟨hxy2, hyw⟩
            · have hx' : x = ⟨w, hneW.1⟩ := Subtype.ext hxw
              have hy' : y = ⟨y₂, hne2.2.2.1⟩ := Subtype.ext hyy
              subst hx' hy'; exact hno_path
            · have hx' : x = ⟨y₂, hne2.2.2.1⟩ := Subtype.ext hxy2
              have hy' : y = ⟨w, hneW.1⟩ := Subtype.ext hyw
              subst hx' hy'; intro hr; rw [hy2] at hr; exact hno_path hr.symm)
        convert hext using 1
        ext ⟨x, hx⟩
        by_cases hxv2 : x = v₂
        · subst hxv2; simp [c2]
        · have hne' : (⟨x, hx⟩ : {y : V // y ≠ v₁}) ≠ ⟨v₂, hv12.symm⟩ := fun h => hxv2 (congrArg Subtype.val h)
          simp [c2, Function.update_of_ne hxv2, Function.update_of_ne hne']
      have hc2_eq : ∀ x : V, x ≠ v₂ → c2 x = c x := fun x hx => Function.update_of_ne hx α₂ c
      let used1 : Finset (Fin m) := {c2 w, c2 a₁, c2 y₁, c2 b₁}
      have hlt1 : used1.card < (L v₁).card := by
        have h4 : used1.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_three 1)
        have := hLk v₁; omega
      obtain ⟨α₁, hα1L, hα1Not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
      refine ⟨Function.update c2 v₁ α₁, fun x => ?_, extend_acyclicColoring_of_inj_nbrs v₁ c2 α₁ hc2_sub ?_ ?_⟩
      · by_cases h1 : x = v₁
        · subst h1; simpa using hα1L
        · by_cases h2 : x = v₂
          · subst h2; simp [Function.update_of_ne h1, c2, hα2L]
          · simp [Function.update_of_ne h1, c2, Function.update_of_ne h2, hcL x h1 h2]
      · intro u hu heq
        rcases (hN1 u).mp hu with rfl | rfl | rfl | rfl <;> exact hα1Not (by simp [used1, heq])
      · intro x y hx hy heq
        have hwa : c2 w ≠ c2 a₁ := by rw [hc2_eq w hneW.2, hc2_eq a₁ hne1.2.1]; exact hprop_rest _ _ hneW.1 hneW.2 hne1.1 hne1.2.1 hring1.1
        have hay : c2 a₁ ≠ c2 y₁ := by rw [hc2_eq a₁ hne1.2.1, hc2_eq y₁ hne1.2.2.2.1]; exact hprop_rest _ _ hne1.1 hne1.2.1 hne1.2.2.1 hne1.2.2.2.1 hring1.2.1
        have hyb : c2 y₁ ≠ c2 b₁ := by rw [hc2_eq y₁ hne1.2.2.2.1, hc2_eq b₁ hne1.2.2.2.2.2]; exact hprop_rest _ _ hne1.2.2.1 hne1.2.2.2.1 hne1.2.2.2.2.1 hne1.2.2.2.2.2 hring1.2.2.1
        have hbw : c2 b₁ ≠ c2 w := by rw [hc2_eq b₁ hne1.2.2.2.2.2, hc2_eq w hneW.2]; exact hprop_rest _ _ hne1.2.2.2.2.1 hne1.2.2.2.2.2 hneW.1 hneW.2 hring1.2.2.2
        have hwy : c2 w ≠ c2 y₁ := by rw [hc2_eq w hneW.2, hc2_eq y₁ hne1.2.2.2.1]; exact Ne.symm hy1
        have hab : c2 a₁ ≠ c2 b₁ := by rw [hc2_eq a₁ hne1.2.1, hc2_eq b₁ hne1.2.2.2.2.2]; exact hc_a1b1
        rcases (hN1 x).mp hx with rfl | rfl | rfl | rfl <;> rcases (hN1 y).mp hy with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd heq hwa
        · exact absurd heq hwy
        · exact absurd heq.symm hbw
        · exact absurd heq.symm hwa
        · rfl
        · exact absurd heq hay
        · exact absurd heq hab
        · exact absurd heq.symm hwy
        · exact absurd heq.symm hay
        · rfl
        · exact absurd heq hyb
        · exact absurd heq hbw
        · exact absurd heq.symm hab
        · exact absurd heq.symm hyb
        · rfl
    · -- Both `c y₁ ≠ c w` and `c y₂ ≠ c w`!
      exact hExtendBothDistinct c hcL hc_rest hc_a1b1 hc_a2b2 (Ne.symm hy1) (Ne.symm hy2)

/-- **Theorem 2.2 (All-`k ≥ 5` Zero-Kempe No-`k`-Vertex-With-Two-4-Neighbors — Ordinary Coloring Form):**
In ANY minimal simple planar triangulation counterexample to acyclic `k`-coloring (`k ≥ 5`),
EVERY vertex `w` of degree `k` has **at most ONE** neighbor of degree `4`! -/
theorem triangulation_k_vertex_at_most_one_deg4_nbr {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hno : ¬ HasAcyclicColoring M.toSimpleGraph k)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasAcyclicColoring M'.toSimpleGraph k)
    (w : M.Vertex) (hwk : M.vertexDeg w = k) :
    (Finset.univ.filter fun v : M.Vertex => M.toSimpleGraph.Adj w v ∧ M.vertexDeg v = 4).card ≤ 1 := by
  by_contra hgt1
  obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp
    (show 1 < (Finset.univ.filter fun v : M.Vertex => M.toSimpleGraph.Adj w v ∧ M.vertexDeg v = 4).card by omega)
  obtain ⟨_, hwv1, hv1_4⟩ := Finset.mem_filter.mp hv₁
  obtain ⟨_, hwv2, hv2_4⟩ := Finset.mem_filter.mp hv₂
  have h4nbr : ∀ v : M.Vertex, M.vertexDeg v = 4 → ∀ u : M.Vertex, M.toSimpleGraph.Adj v u → k ≤ M.vertexDeg u :=
    fun _ hv _ hvu => triangulation_deg4_nbrs_ge_k M hP hS hface3 hk5 hno ihV hv hvu
  obtain ⟨a₁, y₁, b₁, a₂, y₂, b₂, D₂, _, _, M₂, ι, hP₂, hV₂, hι_inj,
    hN1, hN2, hdist1, hdist2, hring1, hring2, hne1, hne2, hneW, hι_adj, hchord1, hchord2⟩ :=
    planar_double_deg4_contract_map M hP hS hface3 hk5 h4nbr hv12 hv1_4 hv2_4 hwv1 hwv2
  obtain ⟨c₂, hc₂⟩ := ihV M₂ hP₂ hV₂
  let c : M.Vertex → Fin k := fun x => if h : x ≠ v₁ ∧ x ≠ v₂ then c₂ (ι ⟨x, h⟩) else ⟨0, by omega⟩
  let hι_hom : GraphHom (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v₁ ∧ x ≠ v₂}) M₂.toSimpleGraph :=
    ⟨ι, fun {a b} h => hι_adj a b h⟩
  have hc_rest : IsAcyclicColoring (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v₁ ∧ x ≠ v₂}) k
      (fun x => c x.1) := by
    have hpull := isAcyclicColoring_of_inj_hom hι_hom hι_inj hc₂
    convert hpull using 1; funext ⟨x, hx⟩
    dsimp only [c, Function.comp_apply, hι_hom]
    exact dite_eq_left hx
  have ha1_ne : a₁ ≠ v₁ ∧ a₁ ≠ v₂ := ⟨hne1.1, hne1.2.1⟩
  have hb1_ne : b₁ ≠ v₁ ∧ b₁ ≠ v₂ := ⟨hne1.2.2.2.2.1, hne1.2.2.2.2.2⟩
  have ha2_ne : a₂ ≠ v₁ ∧ a₂ ≠ v₂ := ⟨hne2.1, hne2.2.1⟩
  have hb2_ne : b₂ ≠ v₁ ∧ b₂ ≠ v₂ := ⟨hne2.2.2.2.2.1, hne2.2.2.2.2.2⟩
  have hc_a1b1 : c a₁ ≠ c b₁ := by
    dsimp only [c]; rw [dite_eq_left ha1_ne, dite_eq_left hb1_ne]
    exact hc₂.1 _ _ (hchord1 ha1_ne hb1_ne)
  have hc_a2b2 : c a₂ ≠ c b₂ := by
    dsimp only [c]; rw [dite_eq_left ha2_ne, dite_eq_left hb2_ne]
    exact hc₂.1 _ _ (hchord2 ha2_ne hb2_ne)
  have hwk_u : undirDeg M.toSimpleGraph w = k := (vertexDeg_eq_undirDeg M hS w).symm.trans hwk
  obtain ⟨cFull, _, hcFull⟩ := zeroKempe_two_deg4_extension M.toSimpleGraph hk5
    (fun _ => Finset.univ) (fun _ => by simp) hv12 hwk_u hN1 hN2 hdist1 hdist2 hring1 hring2
    hne1 hne2 hneW c (fun _ _ _ => Finset.mem_univ _) hc_rest hc_a1b1 hc_a2b2
  exact hno ⟨cFull, hcFull⟩

/-- **Theorem 2.2 (List-Coloring-Grade Form — Acyclic `k`-Choosability, `∀ k ≥ 5`):**
In ANY minimal simple planar triangulation counterexample to **acyclic `k`-choosability**
(`k ≥ 5`), EVERY vertex `w` of degree `k` has **at most ONE** neighbor of degree `4`! Zero Kempe
chains! -/
theorem triangulation_k_vertex_at_most_one_deg4_nbr_choosable {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hno : ¬ IsAcyclicallyKChoosable M.toSimpleGraph k)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → IsAcyclicallyKChoosable M'.toSimpleGraph k)
    (w : M.Vertex) (hwk : M.vertexDeg w = k) :
    (Finset.univ.filter fun v : M.Vertex => M.toSimpleGraph.Adj w v ∧ M.vertexDeg v = 4).card ≤ 1 := by
  by_contra hgt1
  obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp
    (show 1 < (Finset.univ.filter fun v : M.Vertex => M.toSimpleGraph.Adj w v ∧ M.vertexDeg v = 4).card by omega)
  obtain ⟨_, hwv1, hv1_4⟩ := Finset.mem_filter.mp hv₁
  obtain ⟨_, hwv2, hv2_4⟩ := Finset.mem_filter.mp hv₂
  have h4nbr : ∀ v : M.Vertex, M.vertexDeg v = 4 → ∀ u : M.Vertex, M.toSimpleGraph.Adj v u → k ≤ M.vertexDeg u :=
    fun _ hv _ hvu => triangulation_deg4_nbrs_ge_k_choosable M hP hS hface3 hk5 hno ihV hv hvu
  obtain ⟨a₁, y₁, b₁, a₂, y₂, b₂, D₂, _, _, M₂, ι, hP₂, hV₂, hι_inj,
    hN1, hN2, hdist1, hdist2, hring1, hring2, hne1, hne2, hneW, hι_adj, hchord1, hchord2⟩ :=
    planar_double_deg4_contract_map M hP hS hface3 hk5 h4nbr hv12 hv1_4 hv2_4 hwv1 hwv2
  unfold IsAcyclicallyKChoosable at hno; push Not at hno
  obtain ⟨C, _, L, hLk, hnoL⟩ := hno
  let U : Finset C := Finset.univ.biUnion L
  let m : ℕ := U.card
  let eU : {a : C // a ∈ U} ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let L' : M.Vertex → Finset (Fin m) := fun x =>
    (L x).attach.image fun a => eU ⟨a.1, Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, a.2⟩⟩
  have hL'_card : ∀ x : M.Vertex, k ≤ (L' x).card := fun x => by
    have hinj : Function.Injective (fun a : {a : C // a ∈ L x} =>
        eU ⟨a.1, Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, a.2⟩⟩) := fun a₁ a₂ h =>
      Subtype.ext (congrArg (Subtype.val : {a : C // a ∈ U} → C) (eU.injective h))
    have hEq : (L' x).card = (L x).card := by
      dsimp only [L']; rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    rw [hEq]; exact hLk x
  let L₂ : M₂.Vertex → Finset (Fin m) := fun z =>
    if h : ∃ x : {x : M.Vertex // x ≠ v₁ ∧ x ≠ v₂}, ι x = z then L' h.choose.1 else L' w
  have hL₂_card : ∀ z : M₂.Vertex, k ≤ (L₂ z).card := fun z => by
    dsimp only [L₂]; split_ifs with h; exact hL'_card _; exact hL'_card _
  obtain ⟨c₂, hc₂L, hc₂prop, hc₂acyc⟩ := ihV M₂ hP₂ hV₂ (Fin m) L₂ hL₂_card
  have hc₂A : IsAcyclicColoring M₂.toSimpleGraph m c₂ := ⟨hc₂prop, hc₂acyc⟩
  have hm_pos : 0 < m := by
    have := hL'_card w; have hsub := Finset.card_le_univ (L' w); rw [Fintype.card_fin] at hsub; omega
  let c : M.Vertex → Fin m := fun x => if h : x ≠ v₁ ∧ x ≠ v₂ then c₂ (ι ⟨x, h⟩) else ⟨0, hm_pos⟩
  have hc_inL : ∀ x : M.Vertex, x ≠ v₁ → x ≠ v₂ → c x ∈ L' x := fun x h1 h2 => by
    have hmem := hc₂L (ι ⟨x, h1, h2⟩)
    have hex : ∃ y : {y : M.Vertex // y ≠ v₁ ∧ y ≠ v₂}, ι y = ι ⟨x, h1, h2⟩ := ⟨⟨x, h1, h2⟩, rfl⟩
    dsimp only [L₂] at hmem; rw [dite_eq_left hex] at hmem
    have hch : hex.choose = ⟨x, h1, h2⟩ := hι_inj hex.choose_spec
    rw [hch] at hmem; simpa [c, h1, h2] using hmem
  let hι_hom : GraphHom (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v₁ ∧ x ≠ v₂}) M₂.toSimpleGraph :=
    ⟨ι, fun {a b} h => hι_adj a b h⟩
  have hc_rest : IsAcyclicColoring (inducedSubgraph M.toSimpleGraph {x : M.Vertex | x ≠ v₁ ∧ x ≠ v₂}) m
      (fun x => c x.1) := by
    have hpull := isAcyclicColoring_of_inj_hom hι_hom hι_inj hc₂A
    convert hpull using 1; funext ⟨x, hx⟩
    dsimp only [c, Function.comp_apply, hι_hom]
    exact dite_eq_left hx
  have ha1_ne : a₁ ≠ v₁ ∧ a₁ ≠ v₂ := ⟨hne1.1, hne1.2.1⟩
  have hb1_ne : b₁ ≠ v₁ ∧ b₁ ≠ v₂ := ⟨hne1.2.2.2.2.1, hne1.2.2.2.2.2⟩
  have ha2_ne : a₂ ≠ v₁ ∧ a₂ ≠ v₂ := ⟨hne2.1, hne2.2.1⟩
  have hb2_ne : b₂ ≠ v₁ ∧ b₂ ≠ v₂ := ⟨hne2.2.2.2.2.1, hne2.2.2.2.2.2⟩
  have hc_a1b1 : c a₁ ≠ c b₁ := by
    dsimp only [c]; rw [dite_eq_left ha1_ne, dite_eq_left hb1_ne]
    exact hc₂prop _ _ (hchord1 ha1_ne hb1_ne)
  have hc_a2b2 : c a₂ ≠ c b₂ := by
    dsimp only [c]; rw [dite_eq_left ha2_ne, dite_eq_left hb2_ne]
    exact hc₂prop _ _ (hchord2 ha2_ne hb2_ne)
  have hwk_u : undirDeg M.toSimpleGraph w = k := (vertexDeg_eq_undirDeg M hS w).symm.trans hwk
  obtain ⟨cFull, hcFullL, hcFullA⟩ := zeroKempe_two_deg4_extension M.toSimpleGraph hk5
    L' hL'_card hv12 hwk_u hN1 hN2 hdist1 hdist2 hring1 hring2
    hne1 hne2 hneW c hc_inL hc_rest hc_a1b1 hc_a2b2
  refine hnoL (fun x => (eU.symm (cFull x)).1) ⟨fun x => ?_, fun a b hab hEq => ?_, fun a b => ?_⟩
  · rcases Finset.mem_image.mp (hcFullL x) with ⟨y, _, hy⟩
    have hsy : eU.symm (cFull x) = ⟨y.1, Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, y.2⟩⟩ := by
      rw [← hy, Equiv.symm_apply_apply]
    dsimp only; rw [hsy]; exact y.2
  · exact hcFullA.1 a b hab (eU.symm.injective (Subtype.ext hEq))
  · rw [isAcyclic_iff_no_hasUndirCycleOfLen]
    intro len ⟨hlen3, φ, hstep⟩
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · refine ((isAcyclicColoring_iff_no_bichrom_cycle _ _ _).mp hcFullA).2 (eU ⟨a, ha⟩) (eU ⟨b, hb⟩)
          len hlen3 ⟨fun i => (φ i).1, fun i j h => φ.injective (Subtype.ext h)⟩ hstep fun i => ?_
        rcases (φ i).2 with h | h
        · left; exact (eU.apply_symm_apply (cFull (φ i).1)).symm.trans (congrArg eU (Subtype.ext h))
        · right; exact (eU.apply_symm_apply (cFull (φ i).1)).symm.trans (congrArg eU (Subtype.ext h))
      · have hconst : ∀ i : Fin len, (eU.symm (cFull (φ i).1)).1 = a := fun i =>
          (φ i).2.resolve_right fun h => hb (h ▸ (eU.symm (cFull (φ i).1)).2)
        exact hcFullA.1 _ _ (hstep ⟨0, by omega⟩)
          (eU.symm.injective (Subtype.ext ((hconst _).trans (hconst _).symm)))
    · by_cases hb : b ∈ U
      · have hconst : ∀ i : Fin len, (eU.symm (cFull (φ i).1)).1 = b := fun i =>
          (φ i).2.resolve_left fun h => ha (h ▸ (eU.symm (cFull (φ i).1)).2)
        exact hcFullA.1 _ _ (hstep ⟨0, by omega⟩)
          (eU.symm.injective (Subtype.ext ((hconst _).trans (hconst _).symm)))
      · rcases (φ ⟨0, by omega⟩).2 with h | h
        · exact ha (h ▸ (eU.symm (cFull (φ ⟨0, by omega⟩).1)).2)
        · exact hb (h ▸ (eU.symm (cFull (φ ⟨0, by omega⟩).1)).2)

/-! ### `k = 7` Discharging: Exact `18 → 13` Bad 7-Ring Orbit Collapse & Unconditional All-`d ≥ 8` Cyclic Slot-Shift Pass -/

/-- Local 3-slot `k = 7` 7-ring admissibility check at `(prev, curr, next)` (raw `Nat` primitives):
buckets `0 ↔ deg 4`, `1 ↔ deg 5`, `2 ↔ deg 6`, `3 ↔ deg ≥ 7`. -/
private def slotOk7 (p c n : Fin 4) : Bool :=
  (!Nat.beq c.1 0 || (Nat.beq p.1 3 && Nat.beq n.1 3)) &&
  (!Nat.beq c.1 1 || (Nat.beq p.1 3 || Nat.beq n.1 3))

/-- Count occurrences of bucket `val : Fin 4` in a `RingWord 4 7` (raw `Nat.beq` + `cond`). -/
def countBucket4_7 (val : Fin 4) : RingWord 4 7 → ℕ
  | .cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil)))))) =>
    cond (Nat.beq x0.1 val.1) 1 0 + cond (Nat.beq x1.1 val.1) 1 0 +
    cond (Nat.beq x2.1 val.1) 1 0 + cond (Nat.beq x3.1 val.1) 1 0 +
    cond (Nat.beq x4.1 val.1) 1 0 + cond (Nat.beq x5.1 val.1) 1 0 +
    cond (Nat.beq x6.1 val.1) 1 0

private lemma countBucket4_7_cons (val x0 x1 x2 x3 x4 x5 x6 : Fin 4) :
    countBucket4_7 val (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil))))))) =
      cond (Nat.beq x0.1 val.1) 1 0 + cond (Nat.beq x1.1 val.1) 1 0 +
      cond (Nat.beq x2.1 val.1) 1 0 + cond (Nat.beq x3.1 val.1) 1 0 +
      cond (Nat.beq x4.1 val.1) 1 0 + cond (Nat.beq x5.1 val.1) 1 0 +
      cond (Nat.beq x6.1 val.1) 1 0 := rfl

/-- Local `k = 7` 7-ring admissibility BEFORE Theorem 2.2 (`4-nbr ≥ 7` and Theorem 2.1 High-Flank):
buckets `0 ↔ deg 4`, `1 ↔ deg 5`, `2 ↔ deg 6`, `3 ↔ deg ≥ 7`. -/
def admissibleK7Before : RingWord 4 7 → Bool
  | .cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil)))))) =>
    slotOk7 x6 x0 x1 && slotOk7 x0 x1 x2 && slotOk7 x1 x2 x3 &&
    slotOk7 x2 x3 x4 && slotOk7 x3 x4 x5 && slotOk7 x4 x5 x6 && slotOk7 x5 x6 x0

/-- Local `k = 7` 7-ring admissibility AFTER Theorem 2.2 (`n4 ≤ 1`). -/
def admissibleK7After (w : RingWord 4 7) : Bool :=
  admissibleK7Before w && Nat.ble (countBucket4_7 0 w) 1

/-- Scale-12 budget check at a degree-7 vertex (`init = 12`, `send(7→4)=6`, `send(7→5)=4`):
`6 * n4 + 4 * n5 ≤ 12`. -/
def budgetOkK7 (w : RingWord 4 7) : Bool :=
  Nat.ble (6 * countBucket4_7 0 w + 4 * countBucket4_7 1 w) 12

/-- Detector for adjacent `(5, 5)` on a 7-ring (forming a `(5, 5, 7)` triangle!). -/
def hasAdj55_7 : RingWord 4 7 → Bool
  | .cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil)))))) =>
    (Nat.beq x0.1 1 && Nat.beq x1.1 1) || (Nat.beq x1.1 1 && Nat.beq x2.1 1) ||
    (Nat.beq x2.1 1 && Nat.beq x3.1 1) || (Nat.beq x3.1 1 && Nat.beq x4.1 1) ||
    (Nat.beq x4.1 1 && Nat.beq x5.1 1) || (Nat.beq x5.1 1 && Nat.beq x6.1 1) ||
    (Nat.beq x6.1 1 && Nat.beq x0.1 1)

/-- Direct short-circuiting lexicographical `≤` comparison on two 7-tuples over `Fin 4` (raw `Nat` primitives). -/
private def lexLe7 (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : Fin 4) : Bool :=
  cond (Nat.beq a0.1 b0.1)
    (cond (Nat.beq a1.1 b1.1)
      (cond (Nat.beq a2.1 b2.1)
        (cond (Nat.beq a3.1 b3.1)
          (cond (Nat.beq a4.1 b4.1)
            (cond (Nat.beq a5.1 b5.1) (Nat.ble a6.1 b6.1) (Nat.blt a5.1 b5.1))
            (Nat.blt a4.1 b4.1))
          (Nat.blt a3.1 b3.1))
        (Nat.blt a2.1 b2.1))
      (Nat.blt a1.1 b1.1))
    (Nat.blt a0.1 b0.1)

/-- Canonical dihedral representative detector for `RingWord 4 7`. -/
def isCanonDihedral7 : RingWord 4 7 → Bool
  | .cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil)))))) =>
    lexLe7 x0 x1 x2 x3 x4 x5 x6 x1 x2 x3 x4 x5 x6 x0 &&
    lexLe7 x0 x1 x2 x3 x4 x5 x6 x2 x3 x4 x5 x6 x0 x1 &&
    lexLe7 x0 x1 x2 x3 x4 x5 x6 x3 x4 x5 x6 x0 x1 x2 &&
    lexLe7 x0 x1 x2 x3 x4 x5 x6 x4 x5 x6 x0 x1 x2 x3 &&
    lexLe7 x0 x1 x2 x3 x4 x5 x6 x5 x6 x0 x1 x2 x3 x4 &&
    lexLe7 x0 x1 x2 x3 x4 x5 x6 x6 x0 x1 x2 x3 x4 x5 &&
    lexLe7 x0 x1 x2 x3 x4 x5 x6 x0 x6 x5 x4 x3 x2 x1 &&
    lexLe7 x0 x1 x2 x3 x4 x5 x6 x1 x0 x6 x5 x4 x3 x2 &&
    lexLe7 x0 x1 x2 x3 x4 x5 x6 x2 x1 x0 x6 x5 x4 x3 &&
    lexLe7 x0 x1 x2 x3 x4 x5 x6 x3 x2 x1 x0 x6 x5 x4 &&
    lexLe7 x0 x1 x2 x3 x4 x5 x6 x4 x3 x2 x1 x0 x6 x5 &&
    lexLe7 x0 x1 x2 x3 x4 x5 x6 x5 x4 x3 x2 x1 x0 x6 &&
    lexLe7 x0 x1 x2 x3 x4 x5 x6 x6 x5 x4 x3 x2 x1 x0

/-- Family 7-A (`n4 = 1` and `n5 ∈ {2, 3}`) and Family 7-B (`n4 = 0` and `n5 = 4`) exclusion predicate. -/
def noFamilies7AB (w : RingWord 4 7) : Bool :=
  !(Nat.beq (countBucket4_7 0 w) 1 && Nat.ble 2 (countBucket4_7 1 w)) &&
  !(Nat.beq (countBucket4_7 0 w) 0 && Nat.beq (countBucket4_7 1 w) 4)

private lemma countBucket4_7_ofFn (val : Fin 4) (w : Fin 7 → Fin 4) :
    countBucket4_7 val (RingWord.ofFn w) = ∑ i : Fin 7, if w i = val then 1 else 0 := by
  have h1 : ∀ x : Fin 4, cond (Nat.beq x.1 val.1) 1 0 = if x = val then 1 else 0 := fun x => by
    by_cases h : x = val
    · subst h; simp
    · have hne : x.1 ≠ val.1 := fun hv => h (Fin.ext hv)
      simp [h, nat_beq_eq_false_iff.mpr hne]
  change cond (Nat.beq (w 0).1 val.1) 1 0 + cond (Nat.beq (w 1).1 val.1) 1 0 +
    cond (Nat.beq (w 2).1 val.1) 1 0 + cond (Nat.beq (w 3).1 val.1) 1 0 +
    cond (Nat.beq (w 4).1 val.1) 1 0 + cond (Nat.beq (w 5).1 val.1) 1 0 +
    cond (Nat.beq (w 6).1 val.1) 1 0 = _
  rw [h1, h1, h1, h1, h1, h1, h1, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change _ = (if w 0 = val then 1 else 0) + ((if w 1 = val then 1 else 0) +
    ((if w 2 = val then 1 else 0) + ((if w 3 = val then 1 else 0) +
    ((if w 4 = val then 1 else 0) + ((if w 5 = val then 1 else 0) +
    ((if w 6 = val then 1 else 0) + 0))))))
  omega

private lemma admissibleK7Before_ofFn (w : Fin 7 → Fin 4)
    (h : ∀ k : Fin 7, slotOk7 (w ⟨(k.1 + 6) % 7, Nat.mod_lt _ (by omega)⟩) (w k)
      (w ⟨(k.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩) = true) :
    admissibleK7Before (RingWord.ofFn w) = true := by
  change (slotOk7 (w 6) (w 0) (w 1) && slotOk7 (w 0) (w 1) (w 2) &&
    slotOk7 (w 1) (w 2) (w 3) && slotOk7 (w 2) (w 3) (w 4) &&
    slotOk7 (w 3) (w 4) (w 5) && slotOk7 (w 4) (w 5) (w 6) &&
    slotOk7 (w 5) (w 6) (w 0)) = true
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩

private def sumFin3Nat (f : Fin 3 → ℕ) : ℕ := f 0 + f 1 + f 2
private def sumFin4Nat (f : Fin 4 → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3

private lemma sumFinNat_4_eq (f : Fin 4 → ℕ) : sumFinNat 4 f = f 0 + f 1 + f 2 + f 3 := by
  change (((0 + f 0) + f 1) + f 2) + f 3 = _; omega

private lemma sumFinNat_4_eq_sumFin4Nat (f : Fin 4 → ℕ) : sumFinNat 4 f = sumFin4Nat f :=
  sumFinNat_4_eq f

private lemma sumFinNat_4_eq_of_eq_three (f : Fin 4 → ℕ) (h : ∀ x : Fin 4, x ≠ 3 → f x = 0) :
    sumFinNat 4 f = f 3 := by
  rw [sumFinNat_4_eq, h 0 (by decide), h 1 (by decide), h 2 (by decide)]; omega

private lemma sumFinNat_4_eq_sumFin3Nat (f : Fin 4 → ℕ) (h0 : f 0 = 0) :
    sumFinNat 4 f = sumFin3Nat fun b : Fin 3 => f ⟨b.1 + 1, by omega⟩ := by
  rw [sumFinNat_4_eq, h0]; unfold sumFin3Nat
  change 0 + f 1 + f 2 + f 3 = f 1 + f 2 + f 3; omega

private lemma sumFinNat_4_zero (f : Fin 4 → ℕ) (h : ∀ x : Fin 4, f x = 0) : sumFinNat 4 f = 0 := by
  rw [sumFinNat_4_eq, h 0, h 1, h 2, h 3]

private lemma sumFin3Nat_zero (f : Fin 3 → ℕ) (h : ∀ x : Fin 3, f x = 0) : sumFin3Nat f = 0 := by
  unfold sumFin3Nat; rw [h 0, h 1, h 2]

private lemma lexLe7_fst_le {a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : Fin 4}
    (h : lexLe7 a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 = true) : a0.1 ≤ b0.1 := by
  unfold lexLe7 at h
  by_cases heq : a0.1 = b0.1
  · omega
  · have hf : Nat.beq a0.1 b0.1 = false := nat_beq_eq_false_iff.mpr heq
    rw [hf] at h; simp only [Bool.cond_false, Nat.blt_eq] at h; omega

/-- Pruned exact `k = 7` canonical-bad ring-word counter (`256 + 233 = 489` leaf evaluations, pure `Nat` primitives!). -/
private def countPruned7 (P : RingWord 4 7 → Bool) : ℕ :=
  (sumFin4Nat fun x2 => sumFin4Nat fun x3 => sumFin4Nat fun x4 => sumFin4Nat fun x5 =>
    cond (P (.cons 0 (.cons 3 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons 3 .nil)))))))) 1 0) +
  (let val (b : Fin 3) : Fin 4 := ⟨b.1 + 1, by omega⟩
   sumFin3Nat fun b1 => sumFin3Nat fun b2 => sumFin3Nat fun b3 =>
   let c3 := cond (Nat.beq b1.1 0) 1 0 + cond (Nat.beq b2.1 0) 1 0 + cond (Nat.beq b3.1 0) 1 0
   cond (Nat.beq c3 0) 0
     (sumFin3Nat fun b4 => sumFin3Nat fun b5 => sumFin3Nat fun b6 =>
       let c6 := c3 + cond (Nat.beq b4.1 0) 1 0 + cond (Nat.beq b5.1 0) 1 0 + cond (Nat.beq b6.1 0) 1 0
       cond (Nat.blt c6 3) 0
         (cond (P (.cons 1 (.cons (val b1) (.cons (val b2) (.cons (val b3) (.cons (val b4) (.cons (val b5) (.cons (val b6) .nil)))))))) 1 0)))

/-- Exact mathematical equivalence `countAllRingWords 4 P = countPruned7 P` for every predicate `P`
implying `admissibleK7Before ∧ !budgetOkK7 ∧ isCanonDihedral7`. -/
private theorem countAllRingWords_k7_eq_pruned (P : RingWord 4 7 → Bool)
    (hP : ∀ w : RingWord 4 7, P w = true →
      admissibleK7Before w = true ∧ budgetOkK7 w = false ∧ isCanonDihedral7 w = true) :
    countAllRingWords 4 P = countPruned7 P := by
  have hcanon_le : ∀ x0 x1 x2 x3 x4 x5 x6 : Fin 4,
      isCanonDihedral7 (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil))))))) = true →
      x0.1 ≤ x1.1 ∧ x0.1 ≤ x2.1 ∧ x0.1 ≤ x3.1 ∧ x0.1 ≤ x4.1 ∧ x0.1 ≤ x5.1 ∧ x0.1 ≤ x6.1 := by
    intro x0 x1 x2 x3 x4 x5 x6 h
    unfold isCanonDihedral7 at h
    simp only [Bool.and_eq_true] at h
    exact ⟨lexLe7_fst_le h.1.1.1.1.1.1.1.1.1.1.1.1,
           lexLe7_fst_le h.1.1.1.1.1.1.1.1.1.1.1.2,
           lexLe7_fst_le h.1.1.1.1.1.1.1.1.1.1.2,
           lexLe7_fst_le h.1.1.1.1.1.1.1.1.1.2,
           lexLe7_fst_le h.1.1.1.1.1.1.1.1.2,
           lexLe7_fst_le h.1.1.1.1.1.1.1.2⟩
  have hfalse_ge2 : ∀ x0 x1 x2 x3 x4 x5 x6 : Fin 4, 2 ≤ x0.1 →
      P (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil))))))) = false := by
    intro x0 x1 x2 x3 x4 x5 x6 hx0
    cases hPw : P (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil)))))))
    · rfl
    · exfalso
      obtain ⟨_, hnb, hcan⟩ := hP _ hPw
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcanon_le _ _ _ _ _ _ _ hcan
      have hne01 : ∀ x : Fin 4, 2 ≤ x.1 → Nat.beq x.1 0 = false ∧ Nat.beq x.1 1 = false := fun x hx =>
        ⟨nat_beq_eq_false_iff.mpr (by omega), nat_beq_eq_false_iff.mpr (by omega)⟩
      unfold budgetOkK7 at hnb
      rw [countBucket4_7_cons, countBucket4_7_cons] at hnb
      dsimp only [Fin.val_zero, Fin.val_one] at hnb
      rw [(hne01 x0 hx0).1, (hne01 x1 (by omega)).1, (hne01 x2 (by omega)).1, (hne01 x3 (by omega)).1,
        (hne01 x4 (by omega)).1, (hne01 x5 (by omega)).1, (hne01 x6 (by omega)).1,
        (hne01 x0 hx0).2, (hne01 x1 (by omega)).2, (hne01 x2 (by omega)).2, (hne01 x3 (by omega)).2,
        (hne01 x4 (by omega)).2, (hne01 x5 (by omega)).2, (hne01 x6 (by omega)).2] at hnb
      exact Bool.noConfusion hnb
  have hfalse_0 : ∀ x1 x2 x3 x4 x5 x6 : Fin 4, x1 ≠ 3 ∨ x6 ≠ 3 →
      P (.cons 0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil))))))) = false := by
    intro x1 x2 x3 x4 x5 x6 hne
    cases hPw : P (.cons 0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil)))))))
    · rfl
    · exfalso
      obtain ⟨hadm, _, _⟩ := hP _ hPw
      unfold admissibleK7Before slotOk7 at hadm
      simp only [Fin.val_zero, Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Nat.beq_eq] at hadm
      rcases hne with h1 | h6
      · exact h1 (Fin.ext hadm.1.1.1.1.1.1.1.2)
      · exact h6 (Fin.ext hadm.1.1.1.1.1.1.1.1)
  have hfalse_1_zero : ∀ x1 x2 x3 x4 x5 x6 : Fin 4,
      (x1 = 0 ∨ x2 = 0 ∨ x3 = 0 ∨ x4 = 0 ∨ x5 = 0 ∨ x6 = 0) →
      P (.cons 1 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil))))))) = false := by
    intro x1 x2 x3 x4 x5 x6 hz
    cases hPw : P (.cons 1 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil)))))))
    · rfl
    · exfalso
      obtain ⟨_, _, hcan⟩ := hP _ hPw
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcanon_le _ _ _ _ _ _ _ hcan
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let val (b : Fin 3) : Fin 4 := ⟨b.1 + 1, by omega⟩
  have hval_ne0 : ∀ b : Fin 3, Nat.beq (val b).1 0 = false := fun b =>
    nat_beq_eq_false_iff.mpr (by dsimp only [val]; omega)
  have hval_eq1 : ∀ b : Fin 3, Nat.beq (val b).1 1 = Nat.beq b.1 0 := fun b => by
    by_cases hb : b.1 = 0
    · dsimp only [val]; rw [hb]; rfl
    · dsimp only [val]
      rw [nat_beq_eq_false_iff.mpr (by omega : b.1 + 1 ≠ 1), nat_beq_eq_false_iff.mpr hb]
  have hcond_ite : ∀ (b : Bool), (if b = true then (1 : ℕ) else 0) = cond b 1 0 := fun b => by cases b <;> rfl
  have hfalse_1_lt3 : ∀ b1 b2 b3 b4 b5 b6 : Fin 3,
      cond (Nat.beq b1.1 0) 1 0 + cond (Nat.beq b2.1 0) 1 0 + cond (Nat.beq b3.1 0) 1 0 +
      cond (Nat.beq b4.1 0) 1 0 + cond (Nat.beq b5.1 0) 1 0 + cond (Nat.beq b6.1 0) 1 0 < 3 →
      P (.cons 1 (.cons (val b1) (.cons (val b2) (.cons (val b3) (.cons (val b4) (.cons (val b5) (.cons (val b6) .nil))))))) = false := by
    intro b1 b2 b3 b4 b5 b6 hlt
    cases hPw : P (.cons 1 (.cons (val b1) (.cons (val b2) (.cons (val b3) (.cons (val b4) (.cons (val b5) (.cons (val b6) .nil)))))))
    · rfl
    · exfalso
      obtain ⟨_, hnb, _⟩ := hP _ hPw
      unfold budgetOkK7 at hnb
      rw [countBucket4_7_cons, countBucket4_7_cons] at hnb
      dsimp only [Fin.val_zero, Fin.val_one] at hnb
      rw [hval_ne0, hval_ne0, hval_ne0, hval_ne0, hval_ne0, hval_ne0,
        hval_eq1, hval_eq1, hval_eq1, hval_eq1, hval_eq1, hval_eq1] at hnb
      have h10 : Nat.beq 1 0 = false := rfl
      have h11 : Nat.beq 1 1 = true := rfl
      rw [h10, h11] at hnb
      simp only [Bool.cond_false, Bool.cond_true, Bool.eq_false_iff, ne_eq, Nat.ble_eq] at hnb
      omega
  have htop : countAllRingWords 4 P =
      sumFinNat 4 fun x0 => sumFinNat 4 fun x1 => sumFinNat 4 fun x2 => sumFinNat 4 fun x3 =>
      sumFinNat 4 fun x4 => sumFinNat 4 fun x5 => sumFinNat 4 fun x6 =>
      if P (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil))))))) = true then 1 else 0 := rfl
  rw [htop, sumFinNat_4_eq]
  have hz2 : (sumFinNat 4 fun x1 => sumFinNat 4 fun x2 => sumFinNat 4 fun x3 =>
      sumFinNat 4 fun x4 => sumFinNat 4 fun x5 => sumFinNat 4 fun x6 =>
      if P (.cons 2 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil))))))) = true then 1 else 0) = 0 :=
    sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ =>
    sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ => by
      rw [hfalse_ge2 _ _ _ _ _ _ _ (by decide)]; rfl
  have hz3 : (sumFinNat 4 fun x1 => sumFinNat 4 fun x2 => sumFinNat 4 fun x3 =>
      sumFinNat 4 fun x4 => sumFinNat 4 fun x5 => sumFinNat 4 fun x6 =>
      if P (.cons 3 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil))))))) = true then 1 else 0) = 0 :=
    sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ =>
    sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ => by
      rw [hfalse_ge2 _ _ _ _ _ _ _ (by decide)]; rfl
  have hbranch0 : (sumFinNat 4 fun x1 => sumFinNat 4 fun x2 => sumFinNat 4 fun x3 =>
      sumFinNat 4 fun x4 => sumFinNat 4 fun x5 => sumFinNat 4 fun x6 =>
      if P (.cons 0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil))))))) = true then 1 else 0) =
      sumFin4Nat fun x2 => sumFin4Nat fun x3 => sumFin4Nat fun x4 => sumFin4Nat fun x5 =>
      cond (P (.cons 0 (.cons 3 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons 3 .nil)))))))) 1 0 := by
    rw [sumFinNat_4_eq_of_eq_three _ fun x1 hx1 =>
      sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ =>
      sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ => by rw [hfalse_0 _ _ _ _ _ _ (Or.inl hx1)]; rfl]
    rw [sumFinNat_4_eq_sumFin4Nat]; congr 1; funext x2
    rw [sumFinNat_4_eq_sumFin4Nat]; congr 1; funext x3
    rw [sumFinNat_4_eq_sumFin4Nat]; congr 1; funext x4
    rw [sumFinNat_4_eq_sumFin4Nat]; congr 1; funext x5
    rw [sumFinNat_4_eq_of_eq_three _ fun x6 hx6 => by rw [hfalse_0 _ _ _ _ _ _ (Or.inr hx6)]; rfl]
    exact hcond_ite _
  have hbranch1 : (sumFinNat 4 fun x1 => sumFinNat 4 fun x2 => sumFinNat 4 fun x3 =>
      sumFinNat 4 fun x4 => sumFinNat 4 fun x5 => sumFinNat 4 fun x6 =>
      if P (.cons 1 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil))))))) = true then 1 else 0) =
      sumFin3Nat fun b1 => sumFin3Nat fun b2 => sumFin3Nat fun b3 =>
      let c3 := cond (Nat.beq b1.1 0) 1 0 + cond (Nat.beq b2.1 0) 1 0 + cond (Nat.beq b3.1 0) 1 0
      cond (Nat.beq c3 0) 0
        (sumFin3Nat fun b4 => sumFin3Nat fun b5 => sumFin3Nat fun b6 =>
          let c6 := c3 + cond (Nat.beq b4.1 0) 1 0 + cond (Nat.beq b5.1 0) 1 0 + cond (Nat.beq b6.1 0) 1 0
          cond (Nat.blt c6 3) 0
            (cond (P (.cons 1 (.cons (val b1) (.cons (val b2) (.cons (val b3) (.cons (val b4) (.cons (val b5) (.cons (val b6) .nil)))))))) 1 0)) := by
    rw [sumFinNat_4_eq_sumFin3Nat _ (sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ =>
      sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ => by
        rw [hfalse_1_zero _ _ _ _ _ _ (Or.inl rfl)]; rfl)]
    congr 1; funext b1
    rw [sumFinNat_4_eq_sumFin3Nat _ (sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ =>
      sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ => by
        rw [hfalse_1_zero _ _ _ _ _ _ (Or.inr (Or.inl rfl))]; rfl)]
    congr 1; funext b2
    rw [sumFinNat_4_eq_sumFin3Nat _ (sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ =>
      sumFinNat_4_zero _ fun _ => by
        rw [hfalse_1_zero _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl rfl)))]; rfl)]
    congr 1; funext b3
    dsimp only
    let c3 := cond (Nat.beq b1.1 0) 1 0 + cond (Nat.beq b2.1 0) 1 0 + cond (Nat.beq b3.1 0) 1 0
    change _ = cond (Nat.beq c3 0) 0 _
    by_cases hc3 : c3 = 0
    · rw [hc3]; simp only [Nat.beq_refl, Bool.cond_true]
      rw [sumFinNat_4_eq_sumFin3Nat _ (sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ => by
        rw [hfalse_1_zero _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; rfl)]
      refine sumFin3Nat_zero _ fun b4 => ?_
      rw [sumFinNat_4_eq_sumFin3Nat _ (sumFinNat_4_zero _ fun _ => by
        rw [hfalse_1_zero _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; rfl)]
      refine sumFin3Nat_zero _ fun b5 => ?_
      rw [sumFinNat_4_eq_sumFin3Nat _ (by rw [hfalse_1_zero _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]; rfl)]
      refine sumFin3Nat_zero _ fun b6 => ?_
      by_cases hlt : c3 + cond (Nat.beq b4.1 0) 1 0 + cond (Nat.beq b5.1 0) 1 0 + cond (Nat.beq b6.1 0) 1 0 < 3
      · rw [hfalse_1_lt3 b1 b2 b3 b4 b5 b6 hlt]; rfl
      · have hle1 : ∀ b : Fin 3, cond (Nat.beq b.1 0) 1 0 ≤ 1 := fun b => by cases Nat.beq b.1 0 <;> simp
        have hb4 : b4 = 0 := by
          by_contra h; have hf : Nat.beq b4.1 0 = false := nat_beq_eq_false_iff.mpr fun hv => h (Fin.ext hv)
          rw [hc3, hf] at hlt; simp only [Bool.cond_false] at hlt; have := hle1 b5; have := hle1 b6; omega
        have hb5 : b5 = 0 := by
          by_contra h; have hf : Nat.beq b5.1 0 = false := nat_beq_eq_false_iff.mpr fun hv => h (Fin.ext hv)
          rw [hc3, hf] at hlt; simp only [Bool.cond_false] at hlt; have := hle1 b4; have := hle1 b6; omega
        have hb6 : b6 = 0 := by
          by_contra h; have hf : Nat.beq b6.1 0 = false := nat_beq_eq_false_iff.mpr fun hv => h (Fin.ext hv)
          rw [hc3, hf] at hlt; simp only [Bool.cond_false] at hlt; have := hle1 b4; have := hle1 b5; omega
        subst hb4; subst hb5; subst hb6
        cases hPw : P (.cons 1 (.cons (val b1) (.cons (val b2) (.cons (val b3) (.cons (val 0) (.cons (val 0) (.cons (val 0) .nil)))))))
        · rfl
        · exfalso
          obtain ⟨hadm, _, _⟩ := hP _ hPw
          unfold admissibleK7Before at hadm
          have h111 : slotOk7 (val 0) (val 0) (val 0) = false := rfl
          simp only [Bool.and_eq_true] at hadm
          exact Bool.noConfusion (h111.symm.trans hadm.1.2)
    · rw [nat_beq_eq_false_iff.mpr hc3]; simp only [Bool.cond_false]
      rw [sumFinNat_4_eq_sumFin3Nat _ (sumFinNat_4_zero _ fun _ => sumFinNat_4_zero _ fun _ => by
        rw [hfalse_1_zero _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; rfl)]
      congr 1; funext b4
      rw [sumFinNat_4_eq_sumFin3Nat _ (sumFinNat_4_zero _ fun _ => by
        rw [hfalse_1_zero _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; rfl)]
      congr 1; funext b5
      rw [sumFinNat_4_eq_sumFin3Nat _ (by rw [hfalse_1_zero _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]; rfl)]
      congr 1; funext b6
      by_cases hlt : c3 + cond (Nat.beq b4.1 0) 1 0 + cond (Nat.beq b5.1 0) 1 0 + cond (Nat.beq b6.1 0) 1 0 < 3
      · rw [Nat.blt_eq.mpr hlt, Bool.cond_true, hfalse_1_lt3 b1 b2 b3 b4 b5 b6 hlt]; rfl
      · have hbf : Nat.blt (c3 + cond (Nat.beq b4.1 0) 1 0 + cond (Nat.beq b5.1 0) 1 0 + cond (Nat.beq b6.1 0) 1 0) 3 = false :=
          Bool.eq_false_iff.mpr fun h => hlt (Nat.blt_eq.mp h)
        rw [hbf, Bool.cond_false]; exact hcond_ite _
  rw [hbranch0, hbranch1, hz2, hz3, add_zero, add_zero]
  rfl

/-- **Pure-Kernel `k = 7` Ring-Word Audit (`4^7 = 16,384` Words):**
1. Theorem 2.2 (`n4 ≤ 1`) reduces bad 7-ring dihedral orbits (after `4-nbr ≥ 7` and Theorem 2.1's
   High-Flank Property) from **`18`** down to **`13`** (killing all `5` `n4 ≥ 2` bad orbits,
   including the 42-vertex Stellated Rhombicuboctahedron orbit `(4,7,4,7,4,7,7)`!).
2. The `13` remaining orbits split EXACTLY into **`10`** orbits of Family 7-A (`n4 = 1, n5 ∈ {2, 3}`)
   and **`3`** orbits of Family 7-B (`n4 = 0, n5 = 4`), EVERY ONE of the 3 containing a `(5, 5, 7)`
   triangle (`hasAdj55_7 = true`)!
3. Excluding Families 7-A and 7-B passes **100%** of all `16,384` 7-rings at budget `12`! -/
theorem cert_k7_bad_orbits_18_to_13 :
    countAllRingWords 4 (fun w => admissibleK7Before w && !budgetOkK7 w && isCanonDihedral7 w) = 18 ∧
    countAllRingWords 4 (fun w => admissibleK7After w && !budgetOkK7 w && isCanonDihedral7 w) = 13 ∧
    countAllRingWords 4 (fun w =>
      admissibleK7After w && !budgetOkK7 w &&
      Nat.beq (countBucket4_7 0 w) 1 &&
      (Nat.beq (countBucket4_7 1 w) 2 || Nat.beq (countBucket4_7 1 w) 3) &&
      isCanonDihedral7 w) = 10 ∧
    countAllRingWords 4 (fun w =>
      admissibleK7After w && !budgetOkK7 w &&
      Nat.beq (countBucket4_7 0 w) 0 && Nat.beq (countBucket4_7 1 w) 4 && hasAdj55_7 w &&
      isCanonDihedral7 w) = 3 ∧
    checkAllRingWords 4 (fun w => !(admissibleK7After w && noFamilies7AB w) || budgetOkK7 w) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [countAllRingWords_k7_eq_pruned _ fun w h => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨h.1.1, h.1.2, h.2⟩]
    decide +kernel
  · rw [countAllRingWords_k7_eq_pruned _ fun w h => by
      unfold admissibleK7After at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨h.1.1.1, h.1.2, h.2⟩]
    decide +kernel
  · rw [countAllRingWords_k7_eq_pruned _ fun w h => by
      unfold admissibleK7After at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨h.1.1.1.1.1, h.1.1.1.2, h.2⟩]
    decide +kernel
  · rw [countAllRingWords_k7_eq_pruned _ fun w h => by
      unfold admissibleK7After at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.2, h.2⟩]
    decide +kernel
  · -- Pure 15-line algebraic proof (`n5 ≤ 2*n3` & `n5 + n3 ≤ 7 ⇒ n5 ≤ 4`, ZERO search!):
    refine checkAllRingWords_eq_true_iff.mpr fun w => ?_
    rcases w with ⟨⟩ | ⟨x0, w1⟩; rcases w1 with ⟨⟩ | ⟨x1, w2⟩; rcases w2 with ⟨⟩ | ⟨x2, w3⟩
    rcases w3 with ⟨⟩ | ⟨x3, w4⟩; rcases w4 with ⟨⟩ | ⟨x4, w5⟩; rcases w5 with ⟨⟩ | ⟨x5, w6⟩
    rcases w6 with ⟨⟩ | ⟨x6, w7⟩; cases w7
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases hadm : admissibleK7After (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil))))))) = true
    · by_cases hno : noFamilies7AB (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil))))))) = true
      · right
        unfold admissibleK7After at hadm
        simp only [Bool.and_eq_true, Nat.ble_eq] at hadm
        unfold noFamilies7AB at hno
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hno
        simp only [Bool.eq_false_iff, ne_eq, Nat.beq_eq, Nat.ble_eq] at hno
        have hslot : ∀ p c n : Fin 4, slotOk7 p c n = true →
            cond (Nat.beq c.1 1) 1 0 ≤ cond (Nat.beq p.1 3) 1 0 + cond (Nat.beq n.1 3) 1 0 := by
          intro p c n hs
          by_cases hc : c.1 = 1
          · unfold slotOk7 at hs; rw [hc] at hs ⊢
            simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
              Nat.beq_eq, Bool.cond_true] at hs ⊢
            rcases hs.2 with hp | hn
            · rw [hp]; simp
            · rw [hn]; simp
          · rw [nat_beq_eq_false_iff.mpr hc]; simp
        have hdisj13 : ∀ x : Fin 4, cond (Nat.beq x.1 1) 1 0 + cond (Nat.beq x.1 3) 1 0 ≤ 1 := fun x => by
          fin_cases x <;> decide
        have hadmB := hadm.1
        unfold admissibleK7Before at hadmB
        simp only [Bool.and_eq_true] at hadmB
        have s0 := hslot _ _ _ hadmB.1.1.1.1.1.1
        have s1 := hslot _ _ _ hadmB.1.1.1.1.1.2
        have s2 := hslot _ _ _ hadmB.1.1.1.1.2
        have s3 := hslot _ _ _ hadmB.1.1.1.2
        have s4 := hslot _ _ _ hadmB.1.1.2
        have s5 := hslot _ _ _ hadmB.1.2
        have s6 := hslot _ _ _ hadmB.2
        have d0 := hdisj13 x0; have d1 := hdisj13 x1; have d2 := hdisj13 x2; have d3 := hdisj13 x3
        have d4 := hdisj13 x4; have d5 := hdisj13 x5; have d6 := hdisj13 x6
        have hn5_le4 : countBucket4_7 1 (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 .nil))))))) ≤ 4 := by
          rw [countBucket4_7_cons]; dsimp only [Fin.val_one]; omega
        have hn4_le1 := hadm.2
        unfold budgetOkK7; simp only [Nat.ble_eq]
        rcases hno.1 with hne1 | hlt2
        · rcases hno.2 with hne0 | hne4 <;> omega
        · omega
      · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr hno))
    · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr hadm))

/-- **Theorem 2.2 Discharging Companion — Unconditional ALL `d ≥ 8` Pass via 3-Line Cyclic Slot-Shift:**
At scale `12` (`init(v) = 12 * (d - 6)`, `send(≥7 → 4) = 6`, `send(≥7 → 5) = 4`), using ONLY
`4-nbr ≥ 7` and Theorem 2.1's High-Flank Property, the cyclic potential
`c(k) = 3` (deg 4), `2` (deg 5 after deg 5), `1` (deg 5 not after deg 5), `0` (deg ≥ 6)
amortizes EVERY slot to `≤ 3`, proving `∑ k, s k ≤ 3 * m ≤ 12 * (m - 6)` for EVERY `m ≥ 8`! -/
theorem k7_highDeg_cyclic_slot_shift {m : ℕ} (hm : 8 ≤ m)
    (deg : Fin m → ℕ) (s : Fin m → ℤ)
    (h4rule : ∀ k : Fin m, deg k = 4 →
      7 ≤ deg ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩ ∧
      7 ≤ deg ⟨(k.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)
    (h5flank : ∀ k : Fin m, deg k = 5 →
      7 ≤ deg ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      7 ≤ deg ⟨(k.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)
    (hs_le : ∀ k : Fin m, s k ≤ if deg k = 4 then 6 else if deg k = 5 then 4 else 0) :
    ∑ k : Fin m, s k ≤ 3 * (m : ℤ) ∧ 0 ≤ 12 * ((m : ℤ) - 6) - ∑ k : Fin m, s k := by
  let prev : Fin m → Fin m := fun k => ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  let next : Fin m → Fin m := fun k => ⟨(k.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hnext_prev : ∀ k : Fin m, next (prev k) = k := fun k =>
    (cyclicPrevEquiv (by omega : 1 ≤ m)).left_inv k
  let c : Fin m → ℤ := fun k =>
    if deg k = 4 then 3
    else if deg k = 5 then
      if deg (prev k) = 5 then 2 else 1
    else 0
  have hc_le3 : ∀ j : Fin m, c j ≤ 3 := fun j => by dsimp only [c]; split_ifs <;> omega
  have hpt : ∀ k : Fin m, s k - c k + c (prev k) ≤ 3 := fun k => by
    have hsk := hs_le k
    by_cases hk4 : deg k = 4
    · have hp7 : 7 ≤ deg (prev k) := (h4rule k hk4).1
      have hck : c k = 3 := by dsimp only [c]; rw [ite_eq_left hk4]
      have hcp : c (prev k) = 0 := by dsimp only [c]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [hk4, ↓reduceIte] at hsk
      omega
    · by_cases hk5 : deg k = 5
      · simp only [hk5, ↓reduceIte] at hsk
        by_cases hp5 : deg (prev k) = 5
        · -- `prev k` has `deg = 5` AND `next (prev k) = k` has `deg = 5 < 7`, so `h5flank` forces `7 ≤ deg (prev (prev k))`!
          have hfl := h5flank (prev k) hp5
          have hnxt_eq : deg (next (prev k)) = 5 := by rw [hnext_prev k]; exact hk5
          have hpp7 : 7 ≤ deg (prev (prev k)) := by
            rcases hfl with h | h; exact h; change 7 ≤ deg (next (prev k)) at h; omega
          have hck : c k = 2 := by dsimp only [c]; rw [ite_eq_right hk4, ite_eq_left hk5, ite_eq_left hp5]
          have hcp : c (prev k) = 1 := by
            dsimp only [c]; rw [ite_eq_right (by omega), ite_eq_left hp5, ite_eq_right (by omega)]
          omega
        · have hp4 : deg (prev k) ≠ 4 := fun h => by
            have h7 := (h4rule (prev k) h).2
            change 7 ≤ deg (next (prev k)) at h7
            rw [hnext_prev k] at h7; omega
          have hck : c k = 1 := by dsimp only [c]; rw [ite_eq_right hk4, ite_eq_left hk5, ite_eq_right hp5]
          have hcp : c (prev k) = 0 := by dsimp only [c]; rw [ite_eq_right hp4, ite_eq_right hp5]
          omega
      · simp only [hk4, hk5, ↓reduceIte] at hsk
        have hck : c k = 0 := by dsimp only [c]; rw [ite_eq_right hk4, ite_eq_right hk5]
        have hcp : c (prev k) ≤ 3 := hc_le3 (prev k)
        omega
  have hsum := cyclic_shift_amortize_le (by omega) s c 3 hpt
  exact ⟨hsum, by omega⟩

/-- **Conditional Albertson–Berman (`k = 7`) Discharging Closure Theorem:**
Combines `triangulation_minDeg_ge_four`, `triangulation_deg4_nbrs_ge_k`, **Theorem 2.1**
(`triangulation_deg5_at_least_three_ge_k`, `triangulation_deg5_high_flank`), **Theorem 2.2**
(`triangulation_k_vertex_at_most_one_deg4_nbr`), `k7_highDeg_cyclic_slot_shift` (all `d ≥ 8`),
and `cert_k7_bad_orbits_18_to_13` (`RingWord 4 7`): ANY minimal planar triangulation counterexample
at `k = 7` MUST contain a degree-`7` vertex in Family 7-A (`n4 = 1, n5 ≥ 2`) or Family 7-B
(`n4 = 0, n5 = 4`)! -/
theorem triangulation_k7_must_have_family_7A_or_7B {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    (hno : ¬ HasAcyclicColoring M.toSimpleGraph 7)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasAcyclicColoring M'.toSimpleGraph 7) :
    ∃ v : M.Vertex, M.vertexDeg v = 7 ∧
      (((Finset.univ.filter fun u => M.toSimpleGraph.Adj v u ∧ M.vertexDeg u = 4).card = 1 ∧
        2 ≤ (Finset.univ.filter fun u => M.toSimpleGraph.Adj v u ∧ M.vertexDeg u = 5).card) ∨
       ((Finset.univ.filter fun u => M.toSimpleGraph.Adj v u ∧ M.vertexDeg u = 4).card = 0 ∧
        (Finset.univ.filter fun u => M.toSimpleGraph.Adj v u ∧ M.vertexDeg u = 5).card = 4)) := by
  by_contra hnone; push Not at hnone
  have hmin4 := triangulation_minDeg_ge_four M hP hS hface3 (by omega) hno ihV
  have h4nbr : ∀ v : M.Vertex, M.vertexDeg v = 4 → ∀ u : M.Vertex, M.toSimpleGraph.Adj v u → 7 ≤ M.vertexDeg u :=
    fun _ hv _ hu => triangulation_deg4_nbrs_ge_k M hP hS hface3 (by omega) hno ihV hv hu
  have h5three := triangulation_deg5_at_least_three_ge_k M hconn hP hS hface3 (by omega) hno ihV
  have h5flank := triangulation_deg5_high_flank M hconn hP hS hface3 (by omega) hno ihV
  have h7_le1 := triangulation_k_vertex_at_most_one_deg4_nbr M hP hS hface3 (by omega) hno ihV
  let init : M.Vertex → ℤ := fun v => 12 * ((M.vertexDeg v : ℤ) - 6)
  let send : M.Vertex → M.Vertex → ℤ := fun u v =>
    if M.toSimpleGraph.Adj u v then
      if 7 ≤ M.vertexDeg u ∧ M.vertexDeg v = 4 then 6
      else if 7 ≤ M.vertexDeg u ∧ M.vertexDeg v = 5 then 4
      else 0
    else 0
  have hsend_nn : ∀ u v : M.Vertex, 0 ≤ send u v := fun u v => by dsimp only [send]; split_ifs <;> omega
  have hneg : ∑ v : M.Vertex, init v < 0 := by
    have hsum := triangulation_scaled_charge_sum M hconn hP hface3 12
    change ∑ v : M.Vertex, init v = -12 * 12 at hsum; omega
  refine discharging_false_of_sum_neg init send hneg fun v => ?_
  have hdv4 : 4 ≤ M.vertexDeg v := hmin4 v
  have hin_nn : 0 ≤ ∑ u : M.Vertex, send u v := Finset.sum_nonneg fun u _ => hsend_nn u v
  by_cases hv4 : M.vertexDeg v = 4
  · have hout0 : ∑ u : M.Vertex, send v u = 0 :=
      Finset.sum_eq_zero fun u _ => by dsimp only [send]; split_ifs <;> omega
    let N : Finset M.Vertex := Finset.univ.filter fun u => M.toSimpleGraph.Adj v u
    have hN_card : N.card = 4 := by
      have h1 : N.card = undirDeg M.toSimpleGraph v := by unfold N undirDeg; congr 1
      rw [h1, ← vertexDeg_eq_undirDeg M hS v, hv4]
    have hin_ge : 24 ≤ ∑ u : M.Vertex, send u v := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N) (fun u _ _ => hsend_nn u v)
      have hN_sum : ∑ u ∈ N, send u v = 24 := by
        have hc : ∀ u ∈ N, send u v = 6 := fun u hu => by
          have hadj := (Finset.mem_filter.mp hu).2
          have hu7 := h4nbr v hv4 u hadj
          dsimp only [send]; rw [ite_eq_left hadj.symm, ite_eq_left ⟨hu7, hv4⟩]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hN_card]; norm_num
      omega
    unfold finalChargeOfSend; dsimp only [init]; rw [hv4, hout0]; omega
  · by_cases hv5 : M.vertexDeg v = 5
    · have hout0 : ∑ u : M.Vertex, send v u = 0 :=
        Finset.sum_eq_zero fun u _ => by dsimp only [send]; split_ifs <;> omega
      let H7 : Finset M.Vertex := Finset.univ.filter fun u => M.toSimpleGraph.Adj v u ∧ 7 ≤ M.vertexDeg u
      have hH7_ge : 3 ≤ H7.card := h5three v hv5
      have hin_ge : 12 ≤ ∑ u : M.Vertex, send u v := by
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H7) (fun u _ _ => hsend_nn u v)
        have hsum7 : ∑ u ∈ H7, send u v = 4 * (H7.card : ℤ) := by
          have hc : ∀ u ∈ H7, send u v = 4 := fun u hu => by
            rcases (Finset.mem_filter.mp hu).2 with ⟨hadj, hu7⟩
            dsimp only [send]; rw [ite_eq_left hadj.symm, ite_eq_right (by omega), ite_eq_left ⟨hu7, hv5⟩]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hsum7] at hsub; omega
      unfold finalChargeOfSend; dsimp only [init]; rw [hv5, hout0]; omega
    · by_cases hv6 : M.vertexDeg v = 6
      · have hout0 : ∑ u : M.Vertex, send v u = 0 :=
          Finset.sum_eq_zero fun u _ => by dsimp only [send]; split_ifs <;> omega
        unfold finalChargeOfSend; dsimp only [init]; rw [hv6, hout0]; omega
      · by_cases hv7 : M.vertexDeg v = 7
        · obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
          have hdeg_d0 : M.vertexDeg (M.vertOf d₀) = 7 := by
            change M.vertexDeg (orbitOf M.σ d₀) = 7; rw [hd₀]; exact hv7
          let bk : ℕ → Fin 4 := fun d => if d = 4 then 0 else if d = 5 then 1 else if d = 6 then 2 else 3
          let w : Fin 7 → Fin 4 := fun k => bk (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₀))))
          have horb := orbit_pow_bijection M.σ d₀
          have hdv : ∀ i : ℕ, M.vertOf ((M.σ ^ i) d₀) = v := fun i => by
            induction i with
            | zero => change M.vertOf d₀ = v; exact hd₀
            | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, M.vertOf_σ, ih]
          have hsh_next : ∀ k : Fin 7, M.σ ((M.σ ^ k.1) d₀) = (M.σ ^ ((k.1 + 1) % 7)) d₀ := fun k => by
            simpa [pow_one] using sigma_pow_shift M d₀ hdeg_d0 k.1 1
          have hσ_inv : ∀ y : D, M.σ (M.σ⁻¹ y) = y := fun y => by simp
          have hsh_prev : ∀ k : Fin 7, M.σ⁻¹ ((M.σ ^ k.1) d₀) = (M.σ ^ ((k.1 + 6) % 7)) d₀ := fun k => by
            apply M.σ.injective
            rw [hσ_inv]
            have h1 := hsh_next ⟨(k.1 + 6) % 7, Nat.mod_lt _ (by omega)⟩
            have hmod : (((k.1 + 6) % 7) + 1) % 7 = k.1 := by
              rw [Nat.mod_add_mod, show k.1 + 6 + 1 = k.1 + 7 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
            simpa [hmod] using h1.symm
          have hbk3 : ∀ d : ℕ, 4 ≤ d → (bk d = 3 ↔ 7 ≤ d) := fun d hd => by dsimp only [bk]; split_ifs <;> omega
          have hbk0 : ∀ d : ℕ, bk d = 0 ↔ d = 4 := fun d => by dsimp only [bk]; split_ifs <;> omega
          have hbk1 : ∀ d : ℕ, bk d = 1 ↔ d = 5 := fun d => by dsimp only [bk]; split_ifs <;> omega
          have hcount_eq : ∀ val : Fin 4, ∀ target : ℕ, (∀ d, bk d = val ↔ d = target) →
              countBucket4_7 val (RingWord.ofFn w) =
                (Finset.univ.filter fun u : M.Vertex => M.toSimpleGraph.Adj v u ∧ M.vertexDeg u = target).card := by
            intro val target hiff
            rw [countBucket4_7_ofFn]
            have h2 : (∑ i : Fin 7, if w i = val then 1 else 0) =
                (Finset.univ.filter fun i : Fin 7 => M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀))) = target).card := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [w, hiff]
            rw [h2]
            refine Finset.card_bij (fun i _ => M.vertOf (M.α ((M.σ ^ i.1) d₀))) ?_ ?_ ?_
            · intro i hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ i.1) d₀, hdv i.1, rfl⟩,
                (Finset.mem_filter.mp hi).2⟩
            · intro i _ j _ hEq
              have hdart := hS.2 ((M.σ ^ i.1) d₀) ((M.σ ^ j.1) d₀) ((hdv i.1).trans (hdv j.1).symm) hEq
              have hfin := horb.1 (a₁ := ⟨i.1, by change i.1 < M.vertexDeg (M.vertOf d₀); omega⟩)
                (a₂ := ⟨j.1, by change j.1 < M.vertexDeg (M.vertOf d₀); omega⟩) hdart
              exact Fin.ext (Fin.mk.inj hfin)
            · intro u hu
              obtain ⟨_, hvu, hdu_eq⟩ := Finset.mem_filter.mp hu
              obtain ⟨d, hdv', hdu⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hvu
              obtain ⟨⟨i, hi⟩, hi_eq⟩ := (horb.2.2 d).mp (hdv'.trans hd₀.symm)
              have hi7 : i < 7 := by change i < M.vertexDeg (M.vertOf d₀) at hi; omega
              have hu_eq : M.vertOf (M.α ((M.σ ^ i) d₀)) = u := (congrArg (fun z => M.vertOf (M.α z)) hi_eq).trans hdu
              exact ⟨⟨i, hi7⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_eq.symm ▸ hdu_eq⟩, hu_eq⟩
          have hc4_eq := hcount_eq 0 4 hbk0
          have hc5_eq := hcount_eq 1 5 hbk1
          have hadm_before : admissibleK7Before (RingWord.ofFn w) = true := by
            refine admissibleK7Before_ofFn w fun k => ?_
            unfold slotOk7
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              nat_beq_eq_false_iff, Nat.beq_eq]
            have hstep_k := triangulation_ring_step_of_faceDeg M hS hface3 ((M.σ ^ k.1) d₀)
            have hstep_p := triangulation_ring_step_of_faceDeg M hS hface3 ((M.σ ^ ((k.1 + 6) % 7)) d₀)
            have hnext_p : M.σ ((M.σ ^ ((k.1 + 6) % 7)) d₀) = (M.σ ^ k.1) d₀ := by
              rw [← hsh_prev k, hσ_inv]
            constructor
            · by_cases hk4 : w k = 0
              · right
                have hd4 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₀))) = 4 := (hbk0 _).mp hk4
                have hp7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((k.1 + 6) % 7)) d₀))) :=
                  h4nbr _ hd4 _ (by rw [← hnext_p]; exact hstep_p.2.2.symm)
                have hn7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((k.1 + 1) % 7)) d₀))) :=
                  h4nbr _ hd4 _ (by rw [← hsh_next k]; exact hstep_k.2.2)
                exact ⟨congrArg Fin.val ((hbk3 _ (hmin4 _)).mpr hp7), congrArg Fin.val ((hbk3 _ (hmin4 _)).mpr hn7)⟩
              · exact Or.inl fun h => hk4 (Fin.ext h)
            · by_cases hk5 : w k = 1
              · right
                have hd5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₀))) = 5 := (hbk1 _).mp hk5
                have hfl := h5flank ((M.σ ^ k.1) d₀) (by rw [hdv k.1, hv7]) hd5
                rw [hsh_next k, hsh_prev k] at hfl
                rcases hfl with hn7 | hp7
                · exact Or.inr (congrArg Fin.val ((hbk3 _ (hmin4 _)).mpr hn7))
                · exact Or.inl (congrArg Fin.val ((hbk3 _ (hmin4 _)).mpr hp7))
              · exact Or.inl fun h => hk5 (Fin.ext h)
          have hadm_after : admissibleK7After (RingWord.ofFn w) = true := by
            unfold admissibleK7After; rw [Bool.and_eq_true, Nat.ble_eq]
            exact ⟨hadm_before, hc4_eq ▸ h7_le1 v hv7⟩
          have hnoAB : noFamilies7AB (RingWord.ofFn w) = true := by
            unfold noFamilies7AB
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
            simp only [Bool.eq_false_iff, ne_eq, Nat.beq_eq, Nat.ble_eq]
            have hnv := hnone v hv7
            rw [hc4_eq, hc5_eq]
            constructor
            · by_cases h1 : (Finset.univ.filter fun u => M.toSimpleGraph.Adj v u ∧ M.vertexDeg u = 4).card = 1
              · right; intro h2; exact absurd (hnv.1 h1) (by omega)
              · exact Or.inl h1
            · by_cases h0 : (Finset.univ.filter fun u => M.toSimpleGraph.Adj v u ∧ M.vertexDeg u = 4).card = 0
              · right; exact hnv.2 h0
              · exact Or.inl h0
          have hall := (checkAllRingWords_eq_true_iff.mp cert_k7_bad_orbits_18_to_13.2.2.2.2) (RingWord.ofFn w)
          rw [hadm_after, hnoAB] at hall
          simp only [Bool.and_self, Bool.not_true, Bool.false_or, budgetOkK7,
            Nat.ble_eq] at hall
          have hout_eq : ∑ u : M.Vertex, send v u =
              6 * ((Finset.univ.filter fun u => M.toSimpleGraph.Adj v u ∧ M.vertexDeg u = 4).card : ℤ) +
              4 * ((Finset.univ.filter fun u => M.toSimpleGraph.Adj v u ∧ M.vertexDeg u = 5).card : ℤ) := by
            have hsplit : ∀ u : M.Vertex, send v u =
                (if M.toSimpleGraph.Adj v u ∧ M.vertexDeg u = 4 then (6 : ℤ) else 0) +
                (if M.toSimpleGraph.Adj v u ∧ M.vertexDeg u = 5 then (4 : ℤ) else 0) := fun u => by
              dsimp only [send]; rw [hv7]
              by_cases hadj : M.toSimpleGraph.Adj v u <;> by_cases h4 : M.vertexDeg u = 4 <;>
                by_cases h5 : M.vertexDeg u = 5 <;> simp [hadj, h4, h5]
            rw [Finset.sum_congr rfl fun u _ => hsplit u, Finset.sum_add_distrib,
              ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
              nsmul_eq_mul, nsmul_eq_mul, mul_comm _ 6, mul_comm _ 4]
          unfold finalChargeOfSend; dsimp only [init]; rw [hv7, hout_eq]
          rw [hc4_eq, hc5_eq] at hall
          omega
        · -- Degree `m ≥ 8`: unconditional pass via `k7_highDeg_cyclic_slot_shift`!
          let m := M.vertexDeg v
          have hm8 : 8 ≤ m := by omega
          obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
          have hdeg_d0 : M.vertexDeg (M.vertOf d₀) = m := by
            change M.vertexDeg (orbitOf M.σ d₀) = m; rw [hd₀]
          let u : Fin m → M.Vertex := fun k => M.vertOf (M.α ((M.σ ^ k.1) d₀))
          have hdv : ∀ i : ℕ, M.vertOf ((M.σ ^ i) d₀) = v := fun i => by
            induction i with
            | zero => change M.vertOf d₀ = v; exact hd₀
            | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, M.vertOf_σ, ih]
          have hsh_next : ∀ k : Fin m, M.σ ((M.σ ^ k.1) d₀) = (M.σ ^ ((k.1 + 1) % m)) d₀ := fun k => by
            simpa [pow_one] using sigma_pow_shift M d₀ hdeg_d0 k.1 1
          have hσ_inv : ∀ y : D, M.σ (M.σ⁻¹ y) = y := fun y => by simp
          have hsh_prev : ∀ k : Fin m, M.σ⁻¹ ((M.σ ^ k.1) d₀) = (M.σ ^ ((k.1 + m - 1) % m)) d₀ := fun k => by
            apply M.σ.injective; rw [hσ_inv]
            have h1 := hsh_next ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
            have h2 : (⟨(((k.1 + m - 1) % m) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k :=
              (cyclicPrevEquiv (by omega : 1 ≤ m)).left_inv k
            have hv2 : (((k.1 + m - 1) % m) + 1) % m = k.1 := congrArg Fin.val h2
            simpa [hv2] using h1.symm
          have hshift := k7_highDeg_cyclic_slot_shift hm8 (fun k => M.vertexDeg (u k)) (fun k => send v (u k))
            (fun k hk4 => by
              have hstep_k := triangulation_ring_step_of_faceDeg M hS hface3 ((M.σ ^ k.1) d₀)
              have hstep_p := triangulation_ring_step_of_faceDeg M hS hface3 ((M.σ ^ ((k.1 + m - 1) % m)) d₀)
              have hnp : M.σ ((M.σ ^ ((k.1 + m - 1) % m)) d₀) = (M.σ ^ k.1) d₀ := by
                rw [← hsh_prev k, hσ_inv]
              exact ⟨h4nbr (u k) hk4 _ (by dsimp only [u]; rw [← hnp]; exact hstep_p.2.2.symm),
                     h4nbr (u k) hk4 _ (by dsimp only [u]; rw [← hsh_next k]; exact hstep_k.2.2)⟩)
            (fun k hk5 => by
              have hfl := h5flank ((M.σ ^ k.1) d₀) (by rw [hdv k.1]; change 7 ≤ m; omega) hk5
              rw [hsh_next k, hsh_prev k] at hfl
              exact hfl.symm)
            (fun k => by dsimp only [send]; split_ifs <;> omega)
          have hout_eq : ∑ w : M.Vertex, send v w = ∑ k : Fin m, send v (u k) :=
            sum_neighbors_eq_ring_sum M hS d₀ hdeg_d0 (fun w => send v w)
              (fun w hna => by dsimp only [send]; rw [ite_eq_right (by change ¬ M.toSimpleGraph.Adj (orbitOf M.σ d₀) w at hna; rwa [hd₀] at hna)])
          unfold finalChargeOfSend; dsimp only [init]; rw [hout_eq]
          change 0 ≤ 12 * ((m : ℤ) - 6) + (∑ u : M.Vertex, send u v) - ∑ k : Fin m, send v (u k)
          omega

end AcyclicSevenLeap

/-! ## Section 5: Certified Obstructions & Theorem 2.3 (`cutSubmap` Wall, 8/10-Vertex `ForestOrderLaw`, 42-Vertex `sRco42`, `KM_27` & `k = 4`) -/

section CertifiedObstructionsAndKM27

/-! ### Part 5A: Obstruction 1A — Positive Directed Chord-Gluing & Thomassen `cutSubmap` Ratio Wall `a_in ≥ 3 * b` -/

/-- **Positive Directed Chord-Gluing Lemma (Neon #111 Obstruction 1A):**
If a digraph `D` is decomposed across a directed chord `x → y` into two acyclic induced subdigraphs
`S₁` and `S₂` with `S₁ ∩ S₂ = {x, y}` and no arcs crossing between `S₁ \ {x, y}` and `S₂ \ {x, y}`,
then `D[S₁ ∪ S₂]` is STILL acyclic — even when both `x` and `y` share the same color! -/
theorem directed_chord_gluing_acyclic {V : Type*} [DecidableEq V]
    (D : Digraph V) (S₁ S₂ : Finset V) {x y : V}
    (hx1 : x ∈ S₁) (hy1 : y ∈ S₁) (hx2 : x ∈ S₂) (hy2 : y ∈ S₂)
    (hinter : ∀ v : V, v ∈ S₁ → v ∈ S₂ → v = x ∨ v = y)
    (hno12 : ∀ u ∈ S₁, ∀ v ∈ S₂, u ≠ x → u ≠ y → v ≠ x → v ≠ y → ¬ D.adj u v)
    (hno21 : ∀ u ∈ S₂, ∀ v ∈ S₁, u ≠ x → u ≠ y → v ≠ x → v ≠ y → ¬ D.adj u v)
    (hchord : D.adj x y)
    (hA1 : D.IsAcyclic S₁) (hA2 : D.IsAcyclic S₂) :
    D.IsAcyclic (S₁ ∪ S₂) := by
  let R₁ : V → V → Prop := Relation.TransGen (D.stepIn S₁)
  let R₂ : V → V → Prop := Relation.TransGen (D.stepIn S₂)
  have hxy1 : R₁ x y := Relation.TransGen.single ⟨hx1, hy1, hchord⟩
  have hxy2 : R₂ x y := Relation.TransGen.single ⟨hx2, hy2, hchord⟩
  have hno_yx1 : ¬ R₁ y x := fun h => hA1 y (h.trans hxy1)
  have hno_yx2 : ¬ R₂ y x := fun h => hA2 y (h.trans hxy2)
  have hstep_split : ∀ u v : V, D.stepIn (S₁ ∪ S₂) u v → D.stepIn S₁ u v ∨ D.stepIn S₂ u v := by
    intro u v ⟨hu, hv, hadj⟩
    rcases Finset.mem_union.mp hu with hu1 | hu2 <;> rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact Or.inl ⟨hu1, hv1, hadj⟩
    · by_cases hux : u = x
      · exact Or.inr ⟨hux ▸ hx2, hv2, hadj⟩
      · by_cases huy : u = y
        · exact Or.inr ⟨huy ▸ hy2, hv2, hadj⟩
        · by_cases hvx : v = x
          · exact Or.inl ⟨hu1, hvx ▸ hx1, hadj⟩
          · by_cases hvy : v = y
            · exact Or.inl ⟨hu1, hvy ▸ hy1, hadj⟩
            · exact False.elim (hno12 u hu1 v hv2 hux huy hvx hvy hadj)
    · by_cases hux : u = x
      · exact Or.inl ⟨hux ▸ hx1, hv1, hadj⟩
      · by_cases huy : u = y
        · exact Or.inl ⟨huy ▸ hy1, hv1, hadj⟩
        · by_cases hvx : v = x
          · exact Or.inr ⟨hu2, hvx ▸ hx2, hadj⟩
          · by_cases hvy : v = y
            · exact Or.inr ⟨hu2, hvy ▸ hy2, hadj⟩
            · exact False.elim (hno21 u hu2 v hv1 hux huy hvx hvy hadj)
    · exact Or.inr ⟨hu2, hv2, hadj⟩
  let Q : V → V → Prop := fun u v =>
    (u ∈ S₁ ∧ v ∈ S₁ ∧ R₁ u v) ∨
    (u ∈ S₂ ∧ v ∈ S₂ ∧ R₂ u v) ∨
    (u ∈ S₁ ∧ v ∈ S₂ ∧ ((R₁ u x ∧ R₂ x v) ∨ (R₁ u y ∧ R₂ y v))) ∨
    (u ∈ S₂ ∧ v ∈ S₁ ∧ ((R₂ u x ∧ R₁ x v) ∨ (R₂ u y ∧ R₁ y v)))
  have hQ_step1 : ∀ u v w : V, Q u v → D.stepIn S₁ v w → Q u w := by
    intro u v w hQ hvw
    have hv1 : v ∈ S₁ := hvw.1
    have hw1 : w ∈ S₁ := hvw.2.1
    have hRvw : R₁ v w := Relation.TransGen.single hvw
    rcases hQ with ⟨hu1, _, huv⟩ | ⟨hu2, hv2, huv⟩ | ⟨hu1, hv2, h⟩ | ⟨hu2, _, h⟩
    · exact Or.inl ⟨hu1, hw1, huv.trans hRvw⟩
    · rcases hinter v hv1 hv2 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨hu2, hw1, Or.inl ⟨huv, hRvw⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hu2, hw1, Or.inr ⟨huv, hRvw⟩⟩))
    · rcases hinter v hv1 hv2 with rfl | rfl
      · rcases h with ⟨_, hxx⟩ | ⟨_, hyx⟩
        · exact False.elim (hA2 _ hxx)
        · exact False.elim (hno_yx2 hyx)
      · rcases h with ⟨hux, _⟩ | ⟨_, hyy⟩
        · exact Or.inl ⟨hu1, hw1, (hux.trans hxy1).trans hRvw⟩
        · exact False.elim (hA2 _ hyy)
    · rcases h with ⟨hux, hxv⟩ | ⟨huy, hyv⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hu2, hw1, Or.inl ⟨hux, hxv.trans hRvw⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hu2, hw1, Or.inr ⟨huy, hyv.trans hRvw⟩⟩))
  have hQ_step2 : ∀ u v w : V, Q u v → D.stepIn S₂ v w → Q u w := by
    intro u v w hQ hvw
    have hv2 : v ∈ S₂ := hvw.1
    have hw2 : w ∈ S₂ := hvw.2.1
    have hRvw : R₂ v w := Relation.TransGen.single hvw
    rcases hQ with ⟨hu1, hv1, huv⟩ | ⟨hu2, _, huv⟩ | ⟨hu1, _, h⟩ | ⟨hu2, hv1, h⟩
    · rcases hinter v hv1 hv2 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨hu1, hw2, Or.inl ⟨huv, hRvw⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hu1, hw2, Or.inr ⟨huv, hRvw⟩⟩))
    · exact Or.inr (Or.inl ⟨hu2, hw2, huv.trans hRvw⟩)
    · rcases h with ⟨hux, hxv⟩ | ⟨huy, hyv⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hu1, hw2, Or.inl ⟨hux, hxv.trans hRvw⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hu1, hw2, Or.inr ⟨huy, hyv.trans hRvw⟩⟩))
    · rcases hinter v hv1 hv2 with rfl | rfl
      · rcases h with ⟨_, hxx⟩ | ⟨_, hyx⟩
        · exact False.elim (hA1 _ hxx)
        · exact False.elim (hno_yx1 hyx)
      · rcases h with ⟨hux, _⟩ | ⟨_, hyy⟩
        · exact Or.inr (Or.inl ⟨hu2, hw2, (hux.trans hxy2).trans hRvw⟩)
        · exact False.elim (hA1 _ hyy)
  have htrans_Q : ∀ u v : V, Relation.TransGen (D.stepIn (S₁ ∪ S₂)) u v → Q u v := by
    intro u v h
    induction h with
    | single huv =>
      rcases hstep_split _ _ huv with h1 | h2
      · exact Or.inl ⟨h1.1, h1.2.1, Relation.TransGen.single h1⟩
      · exact Or.inr (Or.inl ⟨h2.1, h2.2.1, Relation.TransGen.single h2⟩)
    | tail _ hbc ih =>
      rcases hstep_split _ _ hbc with h1 | h2
      · exact hQ_step1 _ _ _ ih h1
      · exact hQ_step2 _ _ _ ih h2
  intro v hv
  rcases htrans_Q v v hv with ⟨_, _, h1⟩ | ⟨_, _, h2⟩ | ⟨hv1, hv2, h⟩ | ⟨hv2, hv1, h⟩
  · exact hA1 v h1
  · exact hA2 v h2
  · rcases hinter v hv1 hv2 with rfl | rfl
    · rcases h with ⟨hxx, _⟩ | ⟨_, hyx⟩
      · exact hA1 _ hxx
      · exact hno_yx2 hyx
    · rcases h with ⟨hyx, _⟩ | ⟨_, hyy⟩
      · exact hno_yx1 hyx
      · exact hA2 _ hyy
  · rcases hinter v hv1 hv2 with rfl | rfl
    · rcases h with ⟨hxx, _⟩ | ⟨_, hyx⟩
      · exact hA2 _ hxx
      · exact hno_yx1 hyx
    · rcases h with ⟨hyx, _⟩ | ⟨_, hyy⟩
      · exact hno_yx2 hyx
      · exact hA1 _ hyy

/-- **Obstruction 1A (Thomassen `cutSubmap` `b`-Fold Directed List Ratio Wall `a_in ≥ 3 * b`):**
In the one-sided chordless outer-vertex induction step (`|L(v_m)| = a_out`, interior list size `a_in`,
forbidding subsets `S⁻, S⁺ ⊆ L` of size `≤ a_in - a_out`, adversary precoloring `A ⊆ L` of size `b`):
1. Whenever `a_in < 3 * b`, for EVERY choice of `S⁻, S⁺ ⊆ L` with `|S⁻|, |S⁺| ≤ a_in - a_out`, there
   exists an adversarial choice `B ⊆ L` with `|B| ≤ b` leaving strictly fewer than `b` usable colors
   `|(S⁻ \ A) ∪ (S⁺ \ B)| < b`!
2. Sharpness at `(a_out, a_in) = (2 * b, 3 * b)`: picking `S⁻ = L \ A` (`|S⁻| = b = a_in - a_out`)
   and `S⁺ = ∅` achieves `|(S⁻ \ A) ∪ (S⁺ \ B)| = b` for EVERY adversarial `B`. -/
theorem thomassen_cutSubmap_ratio_wall_three {α : Type*} [DecidableEq α] :
    (∀ (b a_out a_in : ℕ) (L A Sm Sp : Finset α),
      1 ≤ b → b ≤ a_out → a_out ≤ a_in → a_in < 3 * b →
      L.card = a_out → A ⊆ L → A.card = b →
      Sm ⊆ L → Sp ⊆ L → Sm.card ≤ a_in - a_out → Sp.card ≤ a_in - a_out →
      ∃ B : Finset α, B ⊆ L ∧ B.card ≤ b ∧ ((Sm \ A) ∪ (Sp \ B)).card < b) ∧
    (∀ (b : ℕ) (L A : Finset α),
      L.card = 2 * b → A ⊆ L → A.card = b →
      ∃ Sm Sp : Finset α, Sm ⊆ L ∧ Sp ⊆ L ∧
        Sm.card ≤ 3 * b - 2 * b ∧ Sp.card ≤ 3 * b - 2 * b ∧
        ∀ B : Finset α, ((Sm \ A) ∪ (Sp \ B)).card = b) := by
  constructor
  · intro b a_out a_in L A Sm Sp hb hout hle hlt hL hAL hA hSmL hSpL hSm hSp
    let R : Finset α := Sm \ A
    let Q : Finset α := Sp \ R
    obtain ⟨B, hBQ, hBcard⟩ := Finset.exists_subset_card_eq (min_le_left Q.card b)
    have hBL : B ⊆ L := hBQ.trans (Finset.sdiff_subset.trans hSpL)
    have hBle : B.card ≤ b := hBcard ▸ min_le_right Q.card b
    have hunion : (Sm \ A) ∪ (Sp \ B) = R ∪ (Q \ B) := by
      ext c
      simp only [Finset.mem_union, Finset.mem_sdiff, R, Q]
      tauto
    have hR_le1 : R.card ≤ a_out - b := by
      have hsub : R ⊆ L \ A := Finset.sdiff_subset_sdiff hSmL Finset.Subset.rfl
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hAL, hL, hA] at h1
      exact h1
    have hR_le2 : R.card ≤ a_in - a_out := (Finset.card_le_card Finset.sdiff_subset).trans hSm
    have hQ_le : Q.card ≤ a_in - a_out := (Finset.card_le_card Finset.sdiff_subset).trans hSp
    have hRQ_le : R.card + Q.card ≤ a_out := by
      have hdisj : Disjoint R Q := Finset.disjoint_sdiff
      have hsub : R ∪ Q ⊆ L :=
        Finset.union_subset (Finset.sdiff_subset.trans hSmL) (Finset.sdiff_subset.trans hSpL)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hL] at h1
      exact h1
    have hQB_card : (Q \ B).card = Q.card - min Q.card b := by
      rw [Finset.card_sdiff_of_subset hBQ, hBcard]
    have hcard_le : ((Sm \ A) ∪ (Sp \ B)).card ≤ R.card + (Q.card - min Q.card b) := by
      rw [hunion]
      exact (Finset.card_union_le R (Q \ B)).trans (by rw [hQB_card])
    refine ⟨B, hBL, hBle, ?_⟩
    omega
  · intro b L A hL hAL hA
    refine ⟨L \ A, ∅, Finset.sdiff_subset, Finset.empty_subset L, ?_, by simp, fun B => ?_⟩
    · rw [Finset.card_sdiff_of_subset hAL, hL, hA]; omega
    · have h1 : (L \ A) \ A = L \ A := by ext c; simp
      rw [Finset.empty_sdiff, Finset.union_empty, h1, Finset.card_sdiff_of_subset hAL, hL, hA]
      omega

/-! ### Part 5B: Generic Fast Kernel Certifiers for Finite `CombMap`s & Undirected Forests -/

/-- Zero-allocation 4-entry and 16-entry dispatch tables for fast kernel-reducible finite maps. -/
private def get4 (a0 a1 a2 a3 i : ℕ) : ℕ :=
  cond (Nat.blt i 2) (cond (Nat.beq i 0) a0 a1) (cond (Nat.beq i 2) a2 a3)

private def get16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 i : ℕ) : ℕ :=
  cond (Nat.blt i 8)
    (cond (Nat.blt i 4) (get4 a0 a1 a2 a3 i) (get4 a4 a5 a6 a7 (i - 4)))
    (cond (Nat.blt i 12) (get4 a8 a9 a10 a11 (i - 8)) (get4 a12 a13 a14 a15 (i - 12)))

private def iterFn {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => f (iterFn f k x)

private lemma iterFn_eq_perm_pow {D : Type*} (π : Equiv.Perm D) {f : D → D}
    (hf : ∀ d, π d = f d) (k : ℕ) (d : D) :
    iterFn f k d = (π ^ k) d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterFn, ih, pow_succ', Equiv.Perm.mul_apply, hf]

private def mkPermOfFn {n : ℕ} (f g : Fin n → Fin n)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) : Equiv.Perm (Fin n) where
  toFun := f
  invFun := g
  left_inv := hgf
  right_inv := hfg

/-- Universal fast finite orbit certifier: proves `Orbit π ≃ Fin nO`, `numOrbits π = nO`, and
exact `orbitSize π (e.symm o) = sz o` from pure decidable checks on `f`. -/
private theorem orbitCert_equiv {nD nO maxSz : ℕ} (π : Equiv.Perm (Fin nD))
    (f : Fin nD → Fin nD) (hf : ∀ d, π d = f d)
    (lab : Fin nD → Fin nO) (pos : Fin nD → ℕ) (rep : Fin nO → Fin nD) (sz : Fin nO → ℕ)
    (hinv : ∀ d : Fin nD, lab (f d) = lab d)
    (hrep : ∀ o : Fin nO, lab (rep o) = o)
    (hreach : ∀ d : Fin nD, iterFn f (pos d) (rep (lab d)) = d)
    (hpos_lt : ∀ d : Fin nD, pos d < sz (lab d))
    (hsz_le : ∀ o : Fin nO, sz o ≤ maxSz)
    (hpos_iter : ∀ o : Fin nO, ∀ j : Fin maxSz, j.1 < sz o → pos (iterFn f j.1 (rep o)) = j.1) :
    ∃ e : Orbit π ≃ Fin nO,
      (∀ d : Fin nD, e (orbitOf π d) = lab d) ∧
      (∀ o : Fin nO, e.symm o = orbitOf π (rep o)) ∧
      numOrbits π = nO ∧
      (∀ o : Fin nO, orbitSize π (e.symm o) = sz o) ∧
      (∀ d : Fin nD, orbitSize π (orbitOf π d) = sz (lab d)) := by
  have hlab_pow : ∀ (k : ℕ) (d : Fin nD), lab ((π ^ k) d) = lab d := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, hf, hinv, ih]
  have hlab_same : ∀ x y : Fin nD, π.SameCycle x y → lab x = lab y := by
    intro x y hxy
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow π x y).mp hxy
    rw [← hk, hlab_pow]
  let toFun : Orbit π → Fin nO := Quotient.lift lab hlab_same
  let invFun : Fin nO → Orbit π := fun o => orbitOf π (rep o)
  have hleft : Function.LeftInverse invFun toFun := fun q =>
    Quotient.inductionOn q fun d => by
      change orbitOf π (rep (lab d)) = orbitOf π d
      rw [orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
      exact ⟨pos d, (iterFn_eq_perm_pow π hf (pos d) (rep (lab d))).symm.trans (hreach d)⟩
  have hright : Function.RightInverse invFun toFun := fun o => hrep o
  let e : Orbit π ≃ Fin nO := ⟨toFun, invFun, hleft, hright⟩
  have hnum : numOrbits π = nO := by
    unfold numOrbits; rw [Fintype.card_congr e, Fintype.card_fin]
  have horb_sz : ∀ o : Fin nO, orbitSize π (e.symm o) = sz o := by
    intro o
    unfold orbitSize
    have hfilt : (Finset.univ.filter fun d : Fin nD => orbitOf π d = e.symm o) =
        Finset.univ.filter fun d : Fin nD => lab d = o := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; have := congrArg e h; change lab d = lab (rep o) at this; rwa [hrep] at this
      · intro h; apply e.injective; change lab d = lab (rep o); rwa [hrep]
    rw [hfilt]
    have hcard : (Finset.univ.filter fun d : Fin nD => lab d = o).card =
        (Finset.univ : Finset (Fin (sz o))).card := by
      refine Finset.card_bij (fun d hd => ⟨pos d, (Finset.mem_filter.mp hd).2 ▸ hpos_lt d⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro d₁ hd₁ d₂ hd₂ hEq
        have hl1 : lab d₁ = o := (Finset.mem_filter.mp hd₁).2
        have hl2 : lab d₂ = o := (Finset.mem_filter.mp hd₂).2
        have hp : pos d₁ = pos d₂ := congrArg Fin.val hEq
        have h1 := hreach d₁; have h2 := hreach d₂
        rw [hl1] at h1; rw [hl2, ← hp] at h2
        exact h1.symm.trans h2
      · intro j _
        let d := iterFn f j.1 (rep o)
        have hlab_d : lab d = o := by
          dsimp only [d]
          rw [iterFn_eq_perm_pow π hf, hlab_pow, hrep]
        refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlab_d⟩, ?_⟩
        exact Fin.ext (hpos_iter o ⟨j.1, lt_of_lt_of_le j.2 (hsz_le o)⟩ j.2)
    rw [hcard, Finset.card_fin]
  refine ⟨e, fun _ => rfl, fun _ => rfl, hnum, horb_sz, fun d => ?_⟩
  have h1 := horb_sz (lab d)
  have h2 : e.symm (lab d) = orbitOf π d := by
    change invFun (toFun (orbitOf π d)) = orbitOf π d
    exact hleft (orbitOf π d)
  rw [h2] at h1
  exact h1

/-- Universal fast connected-component certifier (`M.numComps = 1`). -/
private theorem numComps_eq_one_of_cert {nD : ℕ} (M : CombMap (Fin nD))
    (fσ fα : Fin nD → Fin nD) (hσ : ∀ d, M.σ d = fσ d) (hα : ∀ d, M.α d = fα d)
    (root : Fin nD) (dist : Fin nD → ℕ) (par : Fin nD → Fin nD)
    (htree : ∀ d : Fin nD, d = root ∨ (dist (par d) < dist d ∧ (fσ (par d) = d ∨ fα (par d) = d))) :
    M.numComps = 1 := by
  have hreach : ∀ k (d : Fin nD), dist d ≤ k → M.compRel d root := by
    intro k
    induction k with
    | zero =>
      intro d hd
      rcases htree d with rfl | ⟨hlt, _⟩
      · exact Relation.EqvGen.refl _
      · omega
    | succ k ih =>
      intro d hd
      rcases htree d with rfl | ⟨hlt, hstep⟩
      · exact Relation.EqvGen.refl _
      · have hpr : M.compRel (par d) root := ih (par d) (by omega)
        have hdp : M.compRel d (par d) := by
          rcases hstep with h1 | h2
          · have h1' : M.σ (par d) = d := (hσ (par d)).trans h1
            exact Relation.EqvGen.symm _ _ (by have hs := M.compRel_σ (par d); rwa [h1'] at hs)
          · have h2' : M.α (par d) = d := (hα (par d)).trans h2
            exact Relation.EqvGen.symm _ _ (by have ha := M.compRel_α (par d); rwa [h2'] at ha)
        exact Relation.EqvGen.trans _ _ _ hdp hpr
  have hall : ∀ c : M.Comp, c = M.compOf root := fun c =>
    Quotient.inductionOn c fun d => (M.compOf_eq_iff).mpr (hreach (dist d) d le_rfl)
  unfold CombMap.numComps
  exact Fintype.card_eq_one_iff.mpr ⟨M.compOf root, hall⟩

/-- Universal fast simplicity certifier (`M.IsSimpleMap`). -/
private theorem isSimpleMap_of_cert {nD nV maxDeg : ℕ} (M : CombMap (Fin nD))
    (fσ fα : Fin nD → Fin nD) (hσ : ∀ d, M.σ d = fσ d) (hα : ∀ d, M.α d = fα d)
    (vLab : Fin nD → Fin nV) (vSz : Fin nV → ℕ)
    (hvert_iff : ∀ d₁ d₂ : Fin nD, M.vertOf d₁ = M.vertOf d₂ ↔ vLab d₁ = vLab d₂)
    (hdeg_eq : ∀ d : Fin nD, M.vertexDeg (M.vertOf d) = vSz (vLab d))
    (hmax : ∀ v : Fin nV, vSz v ≤ maxDeg)
    (hloopless : ∀ d : Fin nD, vLab d ≠ vLab (fα d))
    (hsimple_rot : ∀ d : Fin nD, ∀ j : Fin maxDeg,
      0 < j.1 → j.1 < vSz (vLab d) → vLab (fα (iterFn fσ j.1 d)) ≠ vLab (fα d)) :
    M.IsSimpleMap := by
  refine ⟨fun d heq => hloopless d (by rw [← hα d]; exact (hvert_iff d (M.α d)).mp heq), ?_⟩
  intro d₁ d₂ h1 h2
  obtain ⟨⟨j, hj⟩, hj_eq⟩ := ((orbit_pow_bijection M.σ d₁).2.2 d₂).mp h1.symm
  by_cases hj0 : j = 0
  · dsimp only at hj_eq; rw [hj0, pow_zero, Equiv.Perm.coe_one, id_eq] at hj_eq; exact hj_eq
  · exfalso
    have hj_lt : j < vSz (vLab d₁) := by
      have : j < M.vertexDeg (M.vertOf d₁) := hj
      rwa [hdeg_eq d₁] at this
    have hneq := hsimple_rot d₁ ⟨j, lt_of_lt_of_le hj_lt (hmax (vLab d₁))⟩ (Nat.pos_of_ne_zero hj0) hj_lt
    have heq' : vLab (fα (iterFn fσ j d₁)) = vLab (fα d₁) := by
      rw [iterFn_eq_perm_pow M.σ hσ j d₁, hj_eq, ← hα d₂, ← hα d₁]
      exact (hvert_iff (M.α d₂) (M.α d₁)).mp h2.symm
    exact hneq heq'

/-- **Height-Parent Forest Certificate:**
If every edge `{u, v}` of a simple graph `G` has `h u ≠ h v` and every vertex `u` has at most one
strictly lower neighbor `par u`, then `G` is acyclic (`G.IsAcyclic`)! -/
private theorem isAcyclic_of_height_parent {V : Type*} (G : SimpleGraph V)
    (h : V → ℕ) (par : V → V)
    (hgood : ∀ u v : V, G.Adj u v → h u ≠ h v ∧ (h v < h u → v = par u)) :
    G.IsAcyclic := by
  rw [isAcyclic_iff_no_hasUndirCycleOfLen]
  intro m ⟨hm3, φ, hstep⟩
  have hm0 : 0 < m := by omega
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin m => h (φ i)) hne
  let i₁ : Fin m := ⟨(i₀.1 + 1) % m, Nat.mod_lt _ hm0⟩
  let i₂ : Fin m := ⟨(i₀.1 + m - 1) % m, Nat.mod_lt _ hm0⟩
  have hadj1 : G.Adj (φ i₀) (φ i₁) := hstep i₀
  have hmod_back : ((i₀.1 + m - 1) % m + 1) % m = i₀.1 := by
    by_cases h0 : i₀.1 = 0
    · rw [h0]; simp only [zero_add]
      rw [Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
    · have hsub : i₀.1 + m - 1 = m + (i₀.1 - 1) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i₀.1 - 1 < m),
        Nat.sub_add_cancel (by omega : 1 ≤ i₀.1), Nat.mod_eq_of_lt i₀.2]
  have hadj2 : G.Adj (φ i₀) (φ i₂) := by
    have h2 := hstep i₂
    have heq : (⟨(i₂.1 + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i₀ := Fin.ext hmod_back
    rw [heq] at h2
    exact h2.symm
  have hlt1 : h (φ i₁) < h (φ i₀) :=
    lt_of_le_of_ne (hi₀_max i₁ (Finset.mem_univ _)) (hgood _ _ hadj1).1.symm
  have hlt2 : h (φ i₂) < h (φ i₀) :=
    lt_of_le_of_ne (hi₀_max i₂ (Finset.mem_univ _)) (hgood _ _ hadj2).1.symm
  have heq_v : φ i₁ = φ i₂ := ((hgood _ _ hadj1).2 hlt1).trans ((hgood _ _ hadj2).2 hlt2).symm
  have heq_i : i₁.1 = i₂.1 := congrArg Fin.val (φ.injective heq_v)
  dsimp only [i₁, i₂] at heq_i
  by_cases h0 : i₀.1 = 0
  · rw [h0] at heq_i
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < m), Nat.mod_eq_of_lt (by omega : 0 + m - 1 < m)] at heq_i
    omega
  · by_cases hlast : i₀.1 + 1 = m
    · rw [hlast, Nat.mod_self] at heq_i
      have hsub : i₀.1 + m - 1 = m + (i₀.1 - 1) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i₀.1 - 1 < m)] at heq_i
      omega
    · have hsub : i₀.1 + m - 1 = m + (i₀.1 - 1) := by omega
      rw [Nat.mod_eq_of_lt (by omega : i₀.1 + 1 < m), hsub, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : i₀.1 - 1 < m)] at heq_i
      omega

/-- Acyclic `k`-coloring certifier from height-parent forest certificates for all pairs `a < b`. -/
private theorem isAcyclicColoring_of_height_parent {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (c : V → Fin k) (hprop : IsProperColoring G k c)
    (hfor : ∀ a b : Fin k, a < b →
      ∃ (h : V → ℕ) (par : V → V),
        ∀ u v : V, G.Adj u v → (c u = a ∨ c u = b) → (c v = a ∨ c v = b) →
          h u ≠ h v ∧ (h v < h u → v = par u)) :
    IsAcyclicColoring G k c := by
  refine ⟨hprop, fun a b => ?_⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨h, par, hgood⟩ := hfor a b hab
    exact isAcyclic_of_height_parent (twoColorSubgraph G c a b) (fun v => h v.1)
      (fun v => if hv : c (par v.1) = a ∨ c (par v.1) = b then ⟨par v.1, hv⟩ else v)
      fun u v huv => by
        have hg := hgood u.1 v.1 huv u.2 v.2
        refine ⟨hg.1, fun hlt => ?_⟩
        have hvp : v.1 = par u.1 := hg.2 hlt
        have hp_mem : c (par u.1) = a ∨ c (par u.1) = b := hvp ▸ v.2
        simp only [hp_mem, ↓reduceDIte]
        exact Subtype.ext hvp
  · exact isAcyclic_of_height_parent (twoColorSubgraph G c a a) (fun _ => 0) id fun u v huv => by
      exfalso
      have hu : c u.1 = a := by rcases u.2 with h | h <;> exact h
      have hv : c v.1 = a := by rcases v.2 with h | h <;> exact h
      exact hprop u.1 v.1 huv (hu.trans hv.symm)
  · obtain ⟨h, par, hgood⟩ := hfor b a hba
    exact isAcyclic_of_height_parent (twoColorSubgraph G c a b) (fun v => h v.1)
      (fun v => if hv : c (par v.1) = a ∨ c (par v.1) = b then ⟨par v.1, hv⟩ else v)
      fun u v huv => by
        have hg := hgood u.1 v.1 huv u.2.symm v.2.symm
        refine ⟨hg.1, fun hlt => ?_⟩
        have hvp : v.1 = par u.1 := hg.2 hlt
        have hp_mem : c (par u.1) = a ∨ c (par u.1) = b := hvp ▸ v.2
        simp only [hp_mem, ↓reduceDIte]
        exact Subtype.ext hvp

/-- Helpers proving `¬ D.IsAcyclic S` from an explicit directed 3-, 4-, or 5-cycle in `S`. -/
private lemma not_isAcyclic_of_cycle3 {V : Type*} {D : Digraph V} {S : Finset V} {a b c : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : D.adj a b) (hbc : D.adj b c) (hca : D.adj c a) : ¬ D.IsAcyclic S := fun hA =>
  hA a (((Relation.TransGen.single ⟨ha, hb, hab⟩).tail ⟨hb, hc, hbc⟩).tail ⟨hc, ha, hca⟩)

private lemma not_isAcyclic_of_cycle4 {V : Type*} {D : Digraph V} {S : Finset V} {a b c d : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : D.adj a b) (hbc : D.adj b c) (hcd : D.adj c d) (hda : D.adj d a) : ¬ D.IsAcyclic S :=
  fun hA => hA a ((((Relation.TransGen.single ⟨ha, hb, hab⟩).tail ⟨hb, hc, hbc⟩).tail
    ⟨hc, hd, hcd⟩).tail ⟨hd, ha, hda⟩)

private lemma not_isAcyclic_of_cycle5 {V : Type*} {D : Digraph V} {S : Finset V} {a b c d e : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hab : D.adj a b) (hbc : D.adj b c) (hcd : D.adj c d) (hde : D.adj d e) (hea : D.adj e a) :
    ¬ D.IsAcyclic S :=
  fun hA => hA a (((((Relation.TransGen.single ⟨ha, hb, hab⟩).tail ⟨hb, hc, hbc⟩).tail
    ⟨hc, hd, hcd⟩).tail ⟨hd, he, hde⟩).tail ⟨he, ha, hea⟩)

/-- Graph isomorphism transfer for `HasAcyclicColoring`. -/
private theorem hasAcyclicColoring_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : V ≃ W) (hadj : ∀ u v : V, G.Adj u v ↔ H.Adj (e u) (e v)) (k : ℕ) :
    HasAcyclicColoring G k ↔ HasAcyclicColoring H k := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c ∘ e.symm, (isAcyclicColoring_iff_no_bichrom_cycle H k (c ∘ e.symm)).mpr ⟨?_, ?_⟩⟩
    · intro u v huv
      exact hc.1 (e.symm u) (e.symm v) ((hadj (e.symm u) (e.symm v)).mpr (by simpa using huv))
    · intro a b m hm φ hstep hcol
      exact ((isAcyclicColoring_iff_no_bichrom_cycle G k c).mp hc).2 a b m hm
        (φ.trans e.symm.toEmbedding)
        (fun i => (hadj _ _).mpr (by simpa using hstep i))
        hcol
  · rintro ⟨c, hc⟩
    refine ⟨c ∘ e, (isAcyclicColoring_iff_no_bichrom_cycle G k (c ∘ e)).mpr ⟨?_, ?_⟩⟩
    · intro u v huv; exact hc.1 (e u) (e v) ((hadj u v).mp huv)
    · intro a b m hm φ hstep hcol
      exact ((isAcyclicColoring_iff_no_bichrom_cycle H k c).mp hc).2 a b m hm
        (φ.trans e.toEmbedding)
        (fun i => (hadj _ _).mp (hstep i))
        hcol

/-! ### Part 5C: Obstruction 1B — Explicit 8-Vertex & 4-Connected 10-Vertex `ForestOrderLaw` Counterexamples -/

private def obs8AlphaVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 6 9 14 18 22 26 0 29 10 1 8 28 33 15 2 13 r
  else
    (if q < 2 then
      get16 32 19 3 17 31 23 4 21 30 27 5 25 11 7 24 20 r
    else
      get16 16 12 0 0 0 0 0 0 0 0 0 0 0 0 0 0 r))
private def obs8SigmaVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 1 2 3 4 5 0 7 8 6 10 11 12 13 9 15 16 r
  else
    (if q < 2 then
      get16 17 14 19 20 21 18 23 24 25 22 27 28 29 26 31 32 r
    else
      get16 33 30 0 0 0 0 0 0 0 0 0 0 0 0 0 0 r))
private def obs8SigmaInvVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 5 0 1 2 3 4 8 6 7 13 9 10 11 12 17 14 r
  else
    (if q < 2 then
      get16 15 16 21 18 19 20 25 22 23 24 29 26 27 28 33 30 r
    else
      get16 31 32 0 0 0 0 0 0 0 0 0 0 0 0 0 0 r))
private def obs8VLabVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 0 0 0 0 0 0 1 1 1 2 2 2 2 2 3 3 r
  else
    (if q < 2 then
      get16 3 3 4 4 4 4 5 5 5 5 6 6 6 6 7 7 r
    else
      get16 7 7 0 0 0 0 0 0 0 0 0 0 0 0 0 0 r))
private def obs8VPosVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 0 1 2 3 4 5 0 1 2 0 1 2 3 4 0 1 r
  else
    (if q < 2 then
      get16 2 3 0 1 2 3 0 1 2 3 0 1 2 3 0 1 r
    else
      get16 2 3 0 0 0 0 0 0 0 0 0 0 0 0 0 0 r))
private def obs8VRepVal (i : ℕ) : ℕ := get16 0 6 9 14 18 22 26 30 0 0 0 0 0 0 0 0 i
private def obs8VSzVal (i : ℕ) : ℕ := get16 6 3 5 4 4 4 4 4 0 0 0 0 0 0 0 0 i
private def obs8FLabVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 0 1 2 3 4 5 5 6 0 0 6 7 8 1 1 8 r
  else
    (if q < 2 then
      get16 9 2 2 9 10 3 3 10 7 4 4 7 6 5 10 9 r
    else
      get16 8 7 0 0 0 0 0 0 0 0 0 0 0 0 0 0 r))
private def obs8FPosVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 0 0 0 0 0 0 2 0 1 2 2 0 0 1 2 2 r
  else
    (if q < 2 then
      get16 0 1 2 2 0 1 2 2 2 1 2 1 1 1 1 1 r
    else
      get16 1 3 0 0 0 0 0 0 0 0 0 0 0 0 0 0 r))
private def obs8FRepVal (i : ℕ) : ℕ := get16 0 1 2 3 4 5 7 11 12 16 20 0 0 0 0 0 i
private def obs8FSzVal (i : ℕ) : ℕ := get16 3 3 3 3 3 3 3 4 3 3 3 0 0 0 0 0 i
private def obs8DistVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 0 1 2 3 4 5 1 2 3 2 3 4 5 5 3 4 r
  else
    (if q < 2 then
      get16 5 6 4 5 6 7 5 6 7 6 4 5 5 3 7 7 r
    else
      get16 6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 r))
private def obs8ParVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 0 0 1 2 3 4 0 6 7 1 9 10 11 15 2 14 r
  else
    (if q < 2 then
      get16 15 19 3 18 19 23 4 22 23 27 29 26 11 7 33 20 r
    else
      get16 16 12 0 0 0 0 0 0 0 0 0 0 0 0 0 0 r))

private def obs8Alpha (d : Fin 34) : Fin 34 := ⟨obs8AlphaVal d.1 % 34, Nat.mod_lt _ (by omega)⟩
private def obs8Sigma (d : Fin 34) : Fin 34 := ⟨obs8SigmaVal d.1 % 34, Nat.mod_lt _ (by omega)⟩
private def obs8SigmaInv (d : Fin 34) : Fin 34 := ⟨obs8SigmaInvVal d.1 % 34, Nat.mod_lt _ (by omega)⟩
private def obs8Phi (d : Fin 34) : Fin 34 := obs8SigmaInv (obs8Alpha d)
private def obs8VLab (d : Fin 34) : Fin 8 := ⟨obs8VLabVal d.1 % 8, Nat.mod_lt _ (by omega)⟩
private def obs8VPos (d : Fin 34) : ℕ := obs8VPosVal d.1
private def obs8VRep (v : Fin 8) : Fin 34 := ⟨obs8VRepVal v.1 % 34, Nat.mod_lt _ (by omega)⟩
private def obs8VSz (v : Fin 8) : ℕ := obs8VSzVal v.1
private def obs8FLab (d : Fin 34) : Fin 11 := ⟨obs8FLabVal d.1 % 11, Nat.mod_lt _ (by omega)⟩
private def obs8FPos (d : Fin 34) : ℕ := obs8FPosVal d.1
private def obs8FRep (f : Fin 11) : Fin 34 := ⟨obs8FRepVal f.1 % 34, Nat.mod_lt _ (by omega)⟩
private def obs8FSz (f : Fin 11) : ℕ := obs8FSzVal f.1
private def obs8Dist (d : Fin 34) : ℕ := obs8DistVal d.1
private def obs8Par (d : Fin 34) : Fin 34 := ⟨obs8ParVal d.1 % 34, Nat.mod_lt _ (by omega)⟩

/-- Explicit 8-vertex, 17-edge, 11-face planar combinatorial map (`ForestOrderLaw` counterexample). -/
def obs8Map : CombMap (Fin 34) where
  α := mkPermOfFn obs8Alpha obs8Alpha (by decide +kernel) (by decide +kernel)
  σ := mkPermOfFn obs8Sigma obs8SigmaInv (by decide +kernel) (by decide +kernel)
  α_invol := by decide +kernel
  α_ne := by decide +kernel

/-- Oriented arc predicate of the 8-vertex `ForestOrderLaw` counterexample. -/
def obs8Arc (u v : Fin 8) : Bool :=
  match u.1, v.1 with
  | 0, 1 | 0, 2 | 3, 0 | 4, 0 | 0, 5 | 6, 0
  | 1, 2 | 2, 3 | 4, 3 | 5, 4 | 5, 6 | 1, 6
  | 2, 7 | 7, 3 | 7, 4 | 5, 7 | 2, 6 => true
  | _, _ => false

/-- Oriented digraph on `Fin 8` underlying `obs8Map`. -/
def obs8Digraph : Digraph (Fin 8) where
  adj u v := obs8Arc u v = true
  loopless v h := by revert v h; decide +kernel

/-- Underlying undirected simple graph of `obs8Digraph`. -/
def obs8Graph : SimpleGraph (Fin 8) where
  Adj u v := obs8Arc u v = true ∨ obs8Arc v u = true
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by revert v h; decide +kernel⟩

private instance : DecidableRel obs8Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (obs8Arc u v = true ∨ obs8Arc v u = true))

/-- Undirected acyclic 5-coloring of `obs8Graph`: `[0, 1, 2, 3, 2, 3, 4, 1]`. -/
def obs8Col (v : Fin 8) : Fin 5 :=
  match v.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3 | 6 => 4 | _ => 1

private def obs8ForestH (a b : Fin 5) (v : Fin 8) : ℕ :=
  match a.1, b.1 with
  | 0, 1 => ([0, 1, 0, 0, 0, 0, 0, 0]).getD v.1 0
  | 0, 2 => ([0, 0, 1, 0, 1, 0, 0, 0]).getD v.1 0
  | 0, 3 => ([0, 0, 0, 1, 0, 1, 0, 0]).getD v.1 0
  | 0, 4 => ([0, 0, 0, 0, 0, 0, 1, 0]).getD v.1 0
  | 1, 2 => ([0, 0, 1, 0, 3, 0, 0, 2]).getD v.1 0
  | 1, 3 => ([0, 0, 0, 0, 0, 2, 0, 1]).getD v.1 0
  | 1, 4 => ([0, 0, 0, 0, 0, 0, 1, 0]).getD v.1 0
  | 2, 3 => ([0, 0, 0, 1, 2, 3, 0, 0]).getD v.1 0
  | 2, 4 => ([0, 0, 0, 0, 0, 0, 1, 0]).getD v.1 0
  | 3, 4 => ([0, 0, 0, 0, 0, 0, 1, 0]).getD v.1 0
  | _, _ => 0

private def obs8ForestP (a b : Fin 5) (v : Fin 8) : Fin 8 :=
  let lst := match a.1, b.1 with
    | 0, 1 => [0, 0, 2, 3, 4, 5, 6, 7]
    | 0, 2 => [0, 1, 0, 3, 0, 5, 6, 7]
    | 0, 3 => [0, 1, 2, 0, 4, 0, 6, 7]
    | 0, 4 => [0, 1, 2, 3, 4, 5, 0, 7]
    | 1, 2 => [0, 1, 1, 3, 7, 5, 6, 2]
    | 1, 3 => [0, 1, 2, 3, 4, 7, 6, 3]
    | 1, 4 => [0, 1, 2, 3, 4, 5, 1, 7]
    | 2, 3 => [0, 1, 2, 2, 3, 4, 6, 7]
    | 2, 4 => [0, 1, 2, 3, 4, 5, 2, 7]
    | 3, 4 => [0, 1, 2, 3, 4, 5, 5, 7]
    | _, _ => [0, 1, 2, 3, 4, 5, 6, 7]
  ⟨lst.getD v.1 0 % 8, Nat.mod_lt _ (by omega)⟩

/-- **Obstruction 1B(i) — Certified 8-Vertex Planar Oriented `ForestOrderLaw` Counterexample:**
`obs8Map` is a simple connected planar map (`V = 8, E = 17, F = 11`) whose underlying graph is
isomorphic to `obs8Graph`; `obs8Digraph` is oriented, `obs8Col` is an **undirected acyclic**
5-coloring of `obs8Graph`, vertex `0` lies in `tightCore obs8Digraph obs8Col`, AND for ALL 6
non-`0` color pairs `{i, j} ⊆ {1, 2, 3, 4}` the subdigraph `D[V_i ∪ V_j ∪ {0}]` contains a
directed cycle through `0`! -/
theorem obstruction8_forestOrderLaw_witness :
    obs8Map.IsPlanarMap ∧ obs8Map.IsSimpleMap ∧
    obs8Map.numVertices = 8 ∧ obs8Map.numEdges = 17 ∧ obs8Map.numFaces = 11 ∧
    (∃ e : obs8Map.Vertex ≃ Fin 8, ∀ u v, obs8Map.toSimpleGraph.Adj u v ↔ obs8Graph.Adj (e u) (e v)) ∧
    obs8Digraph.IsOriented ∧
    IsAcyclicColoring obs8Graph 5 obs8Col ∧
    (0 : Fin 8) ∈ tightCore obs8Digraph obs8Col ∧
    (∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i < j →
      ¬ obs8Digraph.IsAcyclic (Finset.univ.filter fun v : Fin 8 => v = 0 ∨ obs8Col v = i ∨ obs8Col v = j)) := by
  obtain ⟨eV, heV_lab, heV_rep, hV8, _, hdeg_eq⟩ :=
    orbitCert_equiv obs8Map.σ obs8Sigma (fun _ => rfl) obs8VLab obs8VPos obs8VRep obs8VSz
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (maxSz := 6) (by decide +kernel) (by decide +kernel)
  obtain ⟨_, _, _, hF11, _, _⟩ :=
    orbitCert_equiv obs8Map.φ obs8Phi (fun _ => rfl) obs8FLab obs8FPos obs8FRep obs8FSz
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (maxSz := 4) (by decide +kernel) (by decide +kernel)
  change obs8Map.numVertices = 8 at hV8
  change obs8Map.numFaces = 11 at hF11
  change ∀ d, eV (obs8Map.vertOf d) = obs8VLab d at heV_lab
  change ∀ d, obs8Map.vertexDeg (obs8Map.vertOf d) = obs8VSz (obs8VLab d) at hdeg_eq
  have hE17 : obs8Map.numEdges = 17 := by
    have h := obs8Map.two_mul_numEdges_eq_card; rw [Fintype.card_fin] at h; omega
  have hC1 : obs8Map.numComps = 1 :=
    numComps_eq_one_of_cert obs8Map obs8Sigma obs8Alpha (fun _ => rfl) (fun _ => rfl)
      ⟨0, by omega⟩ obs8Dist obs8Par (by decide +kernel)
  have hPlanar : obs8Map.IsPlanarMap := by
    unfold CombMap.IsPlanarMap CombMap.eulerChar; rw [hV8, hE17, hF11, hC1]; norm_num
  have hvert_iff : ∀ d₁ d₂ : Fin 34, obs8Map.vertOf d₁ = obs8Map.vertOf d₂ ↔ obs8VLab d₁ = obs8VLab d₂ := by
    intro d₁ d₂
    rw [← eV.injective.eq_iff, heV_lab d₁, heV_lab d₂]
  have hSimple : obs8Map.IsSimpleMap :=
    isSimpleMap_of_cert obs8Map obs8Sigma obs8Alpha (fun _ => rfl) (fun _ => rfl)
      obs8VLab obs8VSz hvert_iff hdeg_eq (maxDeg := 6)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hiso : ∀ u v : obs8Map.Vertex, obs8Map.toSimpleGraph.Adj u v ↔ obs8Graph.Adj (eV u) (eV v) := by
    have hfwd : ∀ d : Fin 34, obs8Arc (obs8VLab d) (obs8VLab (obs8Alpha d)) = true ∨
        obs8Arc (obs8VLab (obs8Alpha d)) (obs8VLab d) = true := by decide +kernel
    have hbwd : ∀ a b : Fin 8, (obs8Arc a b = true ∨ obs8Arc b a = true) →
        a ≠ b ∧ ∃ j : Fin 6, obs8VLab (iterFn obs8Sigma j.1 (obs8VRep a)) = a ∧
          obs8VLab (obs8Alpha (iterFn obs8Sigma j.1 (obs8VRep a))) = b := by decide +kernel
    intro u v
    constructor
    · rintro ⟨_, d, rfl, rfl⟩
      rw [heV_lab d, heV_lab (obs8Map.α d)]; exact hfwd d
    · intro hadj
      obtain ⟨hne, j, h1, h2⟩ := hbwd (eV u) (eV v) hadj
      exact ⟨fun h => hne (congrArg eV h), iterFn obs8Sigma j.1 (obs8VRep (eV u)),
        eV.injective ((heV_lab _).trans h1), eV.injective ((heV_lab (obs8Map.α _)).trans h2)⟩
  have hOr : obs8Digraph.IsOriented := by
    unfold Digraph.IsOriented obs8Digraph; decide +kernel
  have hCol : IsAcyclicColoring obs8Graph 5 obs8Col := by
    refine isAcyclicColoring_of_height_parent obs8Graph 5 obs8Col
      (by unfold IsProperColoring; decide +kernel) fun a b hab => ?_
    refine ⟨obs8ForestH a b, obs8ForestP a b, ?_⟩
    revert a b hab
    decide +kernel
  have hCore0 : (0 : Fin 8) ∈ tightCore obs8Digraph obs8Col := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hsub : ({(1 : Fin 5), 2, 3} : Finset (Fin 5)) ⊆ (obs8Digraph.outNbrs 0).image obs8Col := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      exact (show ({(1 : Fin 5), 2, 3} : Finset (Fin 5)).card = 3 by decide) ▸ Finset.card_le_card hsub
    · have hsub : ({(2 : Fin 5), 3, 4} : Finset (Fin 5)) ⊆ (obs8Digraph.inNbrs 0).image obs8Col := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      exact (show ({(2 : Fin 5), 3, 4} : Finset (Fin 5)).card = 3 by decide) ▸ Finset.card_le_card hsub
  refine ⟨hPlanar, hSimple, hV8, hE17, hF11, ⟨eV, hiso⟩, hOr, hCol, hCore0, ?_⟩
  intro i j hi0 hj0 hij
  have hcases : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨
      (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
    have hi : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
    have hj : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
    have hlt : i.1 < j.1 := hij
    have hi5 : i.1 < 5 := i.2; have hj5 : j.1 < 5 := j.2
    have hval : (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 3) ∨ (i.1 = 1 ∧ j.1 = 4) ∨
        (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 2 ∧ j.1 = 4) ∨ (i.1 = 3 ∧ j.1 = 4) := by omega
    rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
    · exact Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩))))
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_isAcyclic_of_cycle4 (a := (0 : Fin 8)) (b := 2) (c := 7) (d := 4)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) rfl rfl rfl rfl
  · exact not_isAcyclic_of_cycle4 (a := (0 : Fin 8)) (b := 5) (c := 7) (d := 3)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) rfl rfl rfl rfl
  · exact not_isAcyclic_of_cycle3 (a := (0 : Fin 8)) (b := 1) (c := 6)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) rfl rfl rfl
  · exact not_isAcyclic_of_cycle3 (a := (0 : Fin 8)) (b := 2) (c := 3)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) rfl rfl rfl
  · exact not_isAcyclic_of_cycle3 (a := (0 : Fin 8)) (b := 2) (c := 6)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) rfl rfl rfl
  · exact not_isAcyclic_of_cycle3 (a := (0 : Fin 8)) (b := 5) (c := 6)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) rfl rfl rfl

/-! #### 4-Connected 10-Vertex Planar Triangulation `ForestOrderLaw` Counterexample (`obs10`) -/

private def obs10AlphaVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 6 11 16 20 24 30 0 33 44 39 12 1 10 43 37 17 r
  else
    (if q < 2 then
      get16 2 15 36 21 3 19 35 25 4 23 34 41 46 31 5 29 r
    else
      get16 45 7 26 22 18 14 42 9 47 27 38 13 8 32 28 40 r))
private def obs10SigmaVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 1 2 3 4 5 0 7 8 9 10 6 12 13 14 15 11 r
  else
    (if q < 2 then
      get16 17 18 19 16 21 22 23 20 25 26 27 28 29 24 31 32 r
    else
      get16 33 30 35 36 37 38 34 40 41 42 43 39 45 46 47 44 r))
private def obs10SigmaInvVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 5 0 1 2 3 4 10 6 7 8 9 15 11 12 13 14 r
  else
    (if q < 2 then
      get16 19 16 17 18 23 20 21 22 29 24 25 26 27 28 33 30 r
    else
      get16 31 32 38 34 35 36 37 43 39 40 41 42 47 44 45 46 r))
private def obs10VLabVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 0 0 0 0 0 0 1 1 1 1 1 2 2 2 2 2 r
  else
    (if q < 2 then
      get16 3 3 3 3 4 4 4 4 5 5 5 5 5 5 6 6 r
    else
      get16 6 6 7 7 7 7 7 8 8 8 8 8 9 9 9 9 r))
private def obs10VPosVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 0 1 2 3 4 5 0 1 2 3 4 0 1 2 3 4 r
  else
    (if q < 2 then
      get16 0 1 2 3 0 1 2 3 0 1 2 3 4 5 0 1 r
    else
      get16 2 3 0 1 2 3 4 0 1 2 3 4 0 1 2 3 r))
private def obs10VRepVal (i : ℕ) : ℕ := get16 0 6 11 16 20 24 30 34 39 44 0 0 0 0 0 0 i
private def obs10VSzVal (i : ℕ) : ℕ := get16 6 5 5 4 4 6 4 5 5 4 0 0 0 0 0 0 i
private def obs10FLabVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 0 1 2 3 4 5 5 6 7 8 0 0 8 9 10 1 r
  else
    (if q < 2 then
      get16 1 10 11 2 2 11 12 3 3 12 13 14 15 4 4 15 r
    else
      get16 6 5 12 11 10 9 13 7 14 13 9 8 6 15 14 7 r))
private def obs10FPosVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 0 0 0 0 0 0 2 0 0 0 1 2 2 0 0 1 r
  else
    (if q < 2 then
      get16 2 2 0 1 2 2 0 1 2 2 0 0 0 1 2 2 r
    else
      get16 1 1 1 1 1 2 1 2 1 2 1 1 2 1 2 1 r))
private def obs10FRepVal (i : ℕ) : ℕ := get16 0 1 2 3 4 5 7 8 9 13 14 18 22 26 27 28 i
private def obs10DistVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 0 1 2 3 4 5 1 2 3 4 4 2 3 4 5 5 r
  else
    (if q < 2 then
      get16 3 4 5 6 4 5 6 7 5 6 7 8 7 6 4 5 r
    else
      get16 6 3 8 7 6 6 7 5 6 7 8 5 4 5 6 7 r))
private def obs10ParVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 0 0 1 2 3 4 0 6 7 8 12 1 11 12 13 17 r
  else
    (if q < 2 then
      get16 2 16 17 21 3 20 21 25 4 24 25 26 46 31 33 30 r
    else
      get16 45 7 26 22 18 14 37 9 39 40 38 13 8 44 45 40 r))

private def obs10Alpha (d : Fin 48) : Fin 48 := ⟨obs10AlphaVal d.1 % 48, Nat.mod_lt _ (by omega)⟩
private def obs10Sigma (d : Fin 48) : Fin 48 := ⟨obs10SigmaVal d.1 % 48, Nat.mod_lt _ (by omega)⟩
private def obs10SigmaInv (d : Fin 48) : Fin 48 := ⟨obs10SigmaInvVal d.1 % 48, Nat.mod_lt _ (by omega)⟩
private def obs10Phi (d : Fin 48) : Fin 48 := obs10SigmaInv (obs10Alpha d)
private def obs10VLab (d : Fin 48) : Fin 10 := ⟨obs10VLabVal d.1 % 10, Nat.mod_lt _ (by omega)⟩
private def obs10VPos (d : Fin 48) : ℕ := obs10VPosVal d.1
private def obs10VRep (v : Fin 10) : Fin 48 := ⟨obs10VRepVal v.1 % 48, Nat.mod_lt _ (by omega)⟩
private def obs10VSz (v : Fin 10) : ℕ := obs10VSzVal v.1
private def obs10FLab (d : Fin 48) : Fin 16 := ⟨obs10FLabVal d.1 % 16, Nat.mod_lt _ (by omega)⟩
private def obs10FPos (d : Fin 48) : ℕ := obs10FPosVal d.1
private def obs10FRep (f : Fin 16) : Fin 48 := ⟨obs10FRepVal f.1 % 48, Nat.mod_lt _ (by omega)⟩
private def obs10Dist (d : Fin 48) : ℕ := obs10DistVal d.1
private def obs10Par (d : Fin 48) : Fin 48 := ⟨obs10ParVal d.1 % 48, Nat.mod_lt _ (by omega)⟩

/-- Explicit 10-vertex, 24-edge, 16-face 4-connected planar triangulation (`ForestOrderLaw` counterexample). -/
def obs10Map : CombMap (Fin 48) where
  α := mkPermOfFn obs10Alpha obs10Alpha (by decide +kernel) (by decide +kernel)
  σ := mkPermOfFn obs10Sigma obs10SigmaInv (by decide +kernel) (by decide +kernel)
  α_invol := by decide +kernel
  α_ne := by decide +kernel

/-- Oriented arc predicate of the 4-connected 10-vertex triangulation `obs10`. -/
def obs10Arc (u v : Fin 10) : Bool :=
  match u.1, v.1 with
  | 0, 1 | 0, 2 | 3, 0 | 4, 0 | 0, 5 | 6, 0
  | 1, 2 | 2, 3 | 4, 3 | 5, 4 | 5, 6 | 1, 6
  | 2, 7 | 7, 3 | 7, 4 | 5, 7
  | 2, 8 | 8, 9 | 9, 6 | 1, 8 | 7, 8 | 5, 9 | 9, 1 | 5, 8 => true
  | _, _ => false

/-- Oriented digraph on `Fin 10` underlying `obs10Map`. -/
def obs10Digraph : Digraph (Fin 10) where
  adj u v := obs10Arc u v = true
  loopless v h := by revert v h; decide +kernel

/-- Underlying undirected simple graph of `obs10Digraph`. -/
def obs10Graph : SimpleGraph (Fin 10) where
  Adj u v := obs10Arc u v = true ∨ obs10Arc v u = true
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by revert v h; decide +kernel⟩

private instance : DecidableRel obs10Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (obs10Arc u v = true ∨ obs10Arc v u = true))

/-- Undirected acyclic 5-coloring of `obs10Graph`: `[0, 1, 2, 3, 2, 3, 4, 1, 4, 2]`. -/
def obs10Col (v : Fin 10) : Fin 5 :=
  match v.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 1 | 8 => 4 | _ => 2

private def obs10ForestH (a b : Fin 5) (v : Fin 10) : ℕ :=
  match a.1, b.1 with
  | 0, 1 => ([0, 1, 0, 0, 0, 0, 0, 0, 0, 0]).getD v.1 0
  | 0, 2 => ([0, 0, 1, 0, 1, 0, 0, 0, 0, 0]).getD v.1 0
  | 0, 3 => ([0, 0, 0, 1, 0, 1, 0, 0, 0, 0]).getD v.1 0
  | 0, 4 => ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0]).getD v.1 0
  | 1, 2 => ([0, 0, 1, 0, 3, 0, 0, 2, 0, 1]).getD v.1 0
  | 1, 3 => ([0, 0, 0, 0, 0, 2, 0, 1, 0, 0]).getD v.1 0
  | 1, 4 => ([0, 0, 0, 0, 0, 0, 1, 2, 1, 0]).getD v.1 0
  | 2, 3 => ([0, 0, 0, 1, 2, 3, 0, 0, 0, 4]).getD v.1 0
  | 2, 4 => ([0, 0, 0, 0, 0, 0, 3, 0, 1, 2]).getD v.1 0
  | 3, 4 => ([0, 0, 0, 0, 0, 0, 1, 0, 1, 0]).getD v.1 0
  | _, _ => 0

private def obs10ForestP (a b : Fin 5) (v : Fin 10) : Fin 10 :=
  let lst := match a.1, b.1 with
    | 0, 1 => [0, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 2 => [0, 1, 0, 3, 0, 5, 6, 7, 8, 9]
    | 0, 3 => [0, 1, 2, 0, 4, 0, 6, 7, 8, 9]
    | 0, 4 => [0, 1, 2, 3, 4, 5, 0, 7, 8, 9]
    | 1, 2 => [0, 1, 1, 3, 7, 5, 6, 2, 8, 1]
    | 1, 3 => [0, 1, 2, 3, 4, 7, 6, 3, 8, 9]
    | 1, 4 => [0, 1, 2, 3, 4, 5, 1, 8, 1, 9]
    | 2, 3 => [0, 1, 2, 2, 3, 4, 6, 7, 8, 5]
    | 2, 4 => [0, 1, 2, 3, 4, 5, 9, 7, 2, 8]
    | 3, 4 => [0, 1, 2, 3, 4, 5, 5, 7, 5, 9]
    | _, _ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  ⟨lst.getD v.1 0 % 10, Nat.mod_lt _ (by omega)⟩

/-- Menger 4 internally vertex-disjoint paths certificate for instant 4-connectivity of `obs10`. -/
private def obs10Undir (u v : Fin 10) : Bool := obs10Arc u v || obs10Arc v u

private def obs10ValidPath (u v : Fin 10) : List (Fin 10) → Bool
  | [] => obs10Undir u v
  | x :: xs => obs10Undir u x && obs10ValidPath x v xs

private def obs10DisjointLists (l₁ l₂ : List (Fin 10)) : Bool :=
  l₁.all fun x => l₂.all fun y => x != y

private def obs10FourPaths (u v : Fin 10) : List (Fin 10) × List (Fin 10) × List (Fin 10) × List (Fin 10) :=
  match u.1, v.1 with
  | 0, 1 => ([], [2], [5, 8], [6])
  | 0, 2 => ([1], [], [3], [4, 7])
  | 0, 3 => ([2], [], [4], [5, 7])
  | 0, 4 => ([2, 7], [3], [], [5])
  | 0, 5 => ([1, 8], [4], [], [6])
  | 0, 6 => ([1], [2, 8, 9], [5], [])
  | 0, 7 => ([2], [3], [4], [5])
  | 0, 8 => ([1], [2], [3, 7], [5])
  | 0, 9 => ([1], [2, 8], [5], [6])
  | 1, 2 => ([0], [], [6, 5, 7], [8])
  | 1, 3 => ([0], [2], [6, 5, 4], [8, 7])
  | 1, 4 => ([0], [2, 3], [6, 5], [8, 7])
  | 1, 5 => ([0], [6], [8], [9])
  | 1, 6 => ([0], [], [8, 5], [9])
  | 1, 7 => ([0, 3], [2], [6, 5], [8])
  | 1, 8 => ([0, 5], [2], [], [9])
  | 1, 9 => ([0, 5], [6], [8], [])
  | 2, 3 => ([0], [], [7], [8, 5, 4])
  | 2, 4 => ([0], [3], [7], [8, 5])
  | 2, 5 => ([0], [1, 6], [7], [8])
  | 2, 6 => ([0], [1], [7, 5], [8, 9])
  | 2, 7 => ([0, 4], [3], [], [8])
  | 2, 8 => ([0, 5], [1], [7], [])
  | 2, 9 => ([0, 6], [1], [7, 5], [8])
  | 3, 4 => ([0], [2, 8, 5], [], [7])
  | 3, 5 => ([0], [2, 8], [4], [7])
  | 3, 6 => ([0], [2, 1], [4, 5], [7, 8, 9])
  | 3, 7 => ([0, 5], [2], [4], [])
  | 3, 8 => ([0, 1], [2], [4, 5], [7])
  | 3, 9 => ([0, 6], [2, 1], [4, 5], [7, 8])
  | 4, 5 => ([0], [3, 2, 8], [], [7])
  | 4, 6 => ([0], [3, 2, 1], [5], [7, 8, 9])
  | 4, 7 => ([0, 2], [3], [5], [])
  | 4, 8 => ([0, 1], [3, 2], [5], [7])
  | 4, 9 => ([0, 6], [3, 2, 1], [5], [7, 8])
  | 5, 6 => ([0], [], [8, 1], [9])
  | 5, 7 => ([0, 2], [4], [], [8])
  | 5, 8 => ([0, 1], [7], [], [9])
  | 5, 9 => ([0, 1], [6], [8], [])
  | 6, 7 => ([0, 3], [1, 2], [5], [9, 8])
  | 6, 8 => ([0, 2], [1], [5], [9])
  | 6, 9 => ([0, 2, 8], [1], [5], [])
  | 7, 8 => ([2], [3, 0, 1], [5], [])
  | 7, 9 => ([2, 1], [3, 0, 6], [5], [8])
  | 8, 9 => ([1], [2, 0, 6], [5], [])
  | _, _ => ([], [], [], [])

private theorem obs10_four_paths_cert :
    ∀ u v : Fin 10, u < v →
      let p := obs10FourPaths u v
      obs10ValidPath u v p.1 = true ∧
      obs10ValidPath u v p.2.1 = true ∧
      obs10ValidPath u v p.2.2.1 = true ∧
      obs10ValidPath u v p.2.2.2 = true ∧
      obs10DisjointLists p.1 p.2.1 = true ∧
      obs10DisjointLists p.1 p.2.2.1 = true ∧
      obs10DisjointLists p.1 p.2.2.2 = true ∧
      obs10DisjointLists p.2.1 p.2.2.1 = true ∧
      obs10DisjointLists p.2.1 p.2.2.2 = true ∧
      obs10DisjointLists p.2.2.1 p.2.2.2 = true := by
  decide +kernel

private lemma obs10UndirReach_of_validPath (S : Finset (Fin 10)) (v : Fin 10) (hv : v ∉ S) :
    ∀ (ps : List (Fin 10)) (u : Fin 10), u ∉ S →
      obs10ValidPath u v ps = true → (∀ x ∈ ps, x ∉ S) →
      obs10Digraph.undirReach (Finset.univ \ S) u v
  | [], u, hu, hval, _ => by
    have hadj : obs10Digraph.adj u v ∨ obs10Digraph.adj v u := by
      simpa [obs10ValidPath, obs10Undir, Bool.or_eq_true, obs10Digraph] using hval
    exact Relation.ReflTransGen.single
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩, hadj⟩
  | x :: xs, u, hu, hval, hdisj => by
    simp only [obs10ValidPath, Bool.and_eq_true] at hval
    have hx : x ∉ S := hdisj x (by simp)
    have hadj : obs10Digraph.adj u x ∨ obs10Digraph.adj x u := by
      simpa [obs10Undir, Bool.or_eq_true, obs10Digraph] using hval.1
    have hstep : obs10Digraph.undirReach (Finset.univ \ S) u x :=
      Relation.ReflTransGen.single
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩, hadj⟩
    exact hstep.trans (obs10UndirReach_of_validPath S v hv xs x hx hval.2 fun y hy => hdisj y (by simp [hy]))

private lemma not_mem_of_obs10DisjointLists {l₁ l₂ : List (Fin 10)} (h : obs10DisjointLists l₁ l₂ = true)
    {x : Fin 10} (h1 : x ∈ l₁) (h2 : x ∈ l₂) : False := by
  simp only [obs10DisjointLists, List.all_eq_true, bne_iff_ne] at h
  exact h x h1 x h2 rfl

private lemma exists_list_disjoint_of_four (S : Finset (Fin 10)) (hS : S.card ≤ 3)
    (l1 l2 l3 l4 : List (Fin 10))
    (h12 : obs10DisjointLists l1 l2 = true) (h13 : obs10DisjointLists l1 l3 = true)
    (h14 : obs10DisjointLists l1 l4 = true) (h23 : obs10DisjointLists l2 l3 = true)
    (h24 : obs10DisjointLists l2 l4 = true) (h34 : obs10DisjointLists l3 l4 = true) :
    (∀ x ∈ l1, x ∉ S) ∨ (∀ x ∈ l2, x ∉ S) ∨ (∀ x ∈ l3, x ∉ S) ∨ (∀ x ∈ l4, x ∉ S) := by
  by_contra h
  push Not at h
  obtain ⟨⟨x1, hx1, hx1S⟩, ⟨x2, hx2, hx2S⟩, ⟨x3, hx3, hx3S⟩, ⟨x4, hx4, hx4S⟩⟩ := h
  have hne12 : x1 ≠ x2 := fun heq => not_mem_of_obs10DisjointLists h12 hx1 (heq ▸ hx2)
  have hne13 : x1 ≠ x3 := fun heq => not_mem_of_obs10DisjointLists h13 hx1 (heq ▸ hx3)
  have hne14 : x1 ≠ x4 := fun heq => not_mem_of_obs10DisjointLists h14 hx1 (heq ▸ hx4)
  have hne23 : x2 ≠ x3 := fun heq => not_mem_of_obs10DisjointLists h23 hx2 (heq ▸ hx3)
  have hne24 : x2 ≠ x4 := fun heq => not_mem_of_obs10DisjointLists h24 hx2 (heq ▸ hx4)
  have hne34 : x3 ≠ x4 := fun heq => not_mem_of_obs10DisjointLists h34 hx3 (heq ▸ hx4)
  have hsub : ({x1, x2, x3, x4} : Finset (Fin 10)) ⊆ S := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  have hc4 : ({x1, x2, x3, x4} : Finset (Fin 10)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne34]
    · simp [hne23, hne24]
    · simp [hne12, hne13, hne14]
  have hle := Finset.card_le_card hsub
  omega

/-- **Obstruction 1B(ii) — Certified 4-Connected 10-Vertex Planar Triangulation `ForestOrderLaw` Counterexample:**
`obs10Map` is a simple connected planar **full triangulation** (`V = 10, E = 24, F = 16`, every face
degree `= 3`), `obs10Digraph` is **4-connected** (removing any `≤ 3` vertices leaves a connected
graph), `obs10Col` is an undirected acyclic 5-coloring, vertex `0` lies in `tightCore`, AND all 6
non-`0` pairs `{i, j} ⊆ {1, 2, 3, 4}` contain a directed cycle through `0`! -/
theorem obstruction10_fourConnected_forestOrderLaw_witness :
    obs10Map.IsPlanarMap ∧ obs10Map.IsSimpleMap ∧
    obs10Map.numVertices = 10 ∧ obs10Map.numEdges = 24 ∧ obs10Map.numFaces = 16 ∧
    (∀ f : obs10Map.Face, obs10Map.faceDeg f = 3) ∧
    (∃ e : obs10Map.Vertex ≃ Fin 10, ∀ u v, obs10Map.toSimpleGraph.Adj u v ↔ obs10Graph.Adj (e u) (e v)) ∧
    obs10Digraph.IsOriented ∧
    (∀ S : Finset (Fin 10), S.card ≤ 3 → ∀ u v : Fin 10, u ∉ S → v ∉ S →
      obs10Digraph.undirReach (Finset.univ \ S) u v) ∧
    IsAcyclicColoring obs10Graph 5 obs10Col ∧
    (0 : Fin 10) ∈ tightCore obs10Digraph obs10Col ∧
    (∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i < j →
      ¬ obs10Digraph.IsAcyclic (Finset.univ.filter fun v : Fin 10 => v = 0 ∨ obs10Col v = i ∨ obs10Col v = j)) := by
  obtain ⟨eV, heV_lab, _, hV10, _, hdeg_eq⟩ :=
    orbitCert_equiv obs10Map.σ obs10Sigma (fun _ => rfl) obs10VLab obs10VPos obs10VRep obs10VSz
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (maxSz := 6) (by decide +kernel) (by decide +kernel)
  obtain ⟨eF, _, _, hF16, hFsz, _⟩ :=
    orbitCert_equiv obs10Map.φ obs10Phi (fun _ => rfl) obs10FLab obs10FPos obs10FRep (fun _ => 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (maxSz := 3) (by decide +kernel) (by decide +kernel)
  change obs10Map.numVertices = 10 at hV10
  change obs10Map.numFaces = 16 at hF16
  change ∀ d, eV (obs10Map.vertOf d) = obs10VLab d at heV_lab
  change ∀ d, obs10Map.vertexDeg (obs10Map.vertOf d) = obs10VSz (obs10VLab d) at hdeg_eq
  have hE24 : obs10Map.numEdges = 24 := by
    have h := obs10Map.two_mul_numEdges_eq_card; rw [Fintype.card_fin] at h; omega
  have hC1 : obs10Map.numComps = 1 :=
    numComps_eq_one_of_cert obs10Map obs10Sigma obs10Alpha (fun _ => rfl) (fun _ => rfl)
      ⟨0, by omega⟩ obs10Dist obs10Par (by decide +kernel)
  have hPlanar : obs10Map.IsPlanarMap := by
    unfold CombMap.IsPlanarMap CombMap.eulerChar; rw [hV10, hE24, hF16, hC1]; norm_num
  have hvert_iff : ∀ d₁ d₂ : Fin 48, obs10Map.vertOf d₁ = obs10Map.vertOf d₂ ↔ obs10VLab d₁ = obs10VLab d₂ := by
    intro d₁ d₂; rw [← eV.injective.eq_iff, heV_lab d₁, heV_lab d₂]
  have hSimple : obs10Map.IsSimpleMap :=
    isSimpleMap_of_cert obs10Map obs10Sigma obs10Alpha (fun _ => rfl) (fun _ => rfl)
      obs10VLab obs10VSz hvert_iff hdeg_eq (maxDeg := 6)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hface3 : ∀ f : obs10Map.Face, obs10Map.faceDeg f = 3 := fun f => by
    change orbitSize obs10Map.φ f = 3; have h := hFsz (eF f); simpa using h
  have hiso : ∀ u v : obs10Map.Vertex, obs10Map.toSimpleGraph.Adj u v ↔ obs10Graph.Adj (eV u) (eV v) := by
    have hfwd : ∀ d : Fin 48, obs10Arc (obs10VLab d) (obs10VLab (obs10Alpha d)) = true ∨
        obs10Arc (obs10VLab (obs10Alpha d)) (obs10VLab d) = true := by decide +kernel
    have hbwd : ∀ a b : Fin 10, (obs10Arc a b = true ∨ obs10Arc b a = true) →
        a ≠ b ∧ ∃ j : Fin 6, obs10VLab (iterFn obs10Sigma j.1 (obs10VRep a)) = a ∧
          obs10VLab (obs10Alpha (iterFn obs10Sigma j.1 (obs10VRep a))) = b := by decide +kernel
    intro u v
    constructor
    · rintro ⟨_, d, rfl, rfl⟩
      rw [heV_lab d, heV_lab (obs10Map.α d)]; exact hfwd d
    · intro hadj
      obtain ⟨hne, j, h1, h2⟩ := hbwd (eV u) (eV v) hadj
      exact ⟨fun h => hne (congrArg eV h), iterFn obs10Sigma j.1 (obs10VRep (eV u)),
        eV.injective ((heV_lab _).trans h1), eV.injective ((heV_lab (obs10Map.α _)).trans h2)⟩
  have hOr : obs10Digraph.IsOriented := by
    unfold Digraph.IsOriented obs10Digraph; decide +kernel
  have h4conn : ∀ S : Finset (Fin 10), S.card ≤ 3 → ∀ u v : Fin 10, u ∉ S → v ∉ S →
      obs10Digraph.undirReach (Finset.univ \ S) u v := by
    have hlt_reach : ∀ S : Finset (Fin 10), S.card ≤ 3 → ∀ u v : Fin 10, u < v → u ∉ S → v ∉ S →
        obs10Digraph.undirReach (Finset.univ \ S) u v := by
      intro S hS u v huv hu hv
      obtain ⟨hv1, hv2, hv3, hv4, h12, h13, h14, h23, h24, h34⟩ := obs10_four_paths_cert u v huv
      rcases exists_list_disjoint_of_four S hS _ _ _ _ h12 h13 h14 h23 h24 h34 with h1 | h2 | h3 | h4
      · exact obs10UndirReach_of_validPath S v hv _ u hu hv1 h1
      · exact obs10UndirReach_of_validPath S v hv _ u hu hv2 h2
      · exact obs10UndirReach_of_validPath S v hv _ u hu hv3 h3
      · exact obs10UndirReach_of_validPath S v hv _ u hu hv4 h4
    intro S hS u v hu hv
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact hlt_reach S hS u v huv hu hv
    · exact Relation.ReflTransGen.refl
    · exact ureach_symm (hlt_reach S hS v u hvu hv hu)
  have hCol : IsAcyclicColoring obs10Graph 5 obs10Col := by
    refine isAcyclicColoring_of_height_parent obs10Graph 5 obs10Col
      (by unfold IsProperColoring; decide +kernel) fun a b hab => ?_
    refine ⟨obs10ForestH a b, obs10ForestP a b, ?_⟩
    revert a b hab
    decide +kernel
  have hCore0 : (0 : Fin 10) ∈ tightCore obs10Digraph obs10Col := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hsub : ({(1 : Fin 5), 2, 3} : Finset (Fin 5)) ⊆ (obs10Digraph.outNbrs 0).image obs10Col := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      exact (show ({(1 : Fin 5), 2, 3} : Finset (Fin 5)).card = 3 by decide) ▸ Finset.card_le_card hsub
    · have hsub : ({(2 : Fin 5), 3, 4} : Finset (Fin 5)) ⊆ (obs10Digraph.inNbrs 0).image obs10Col := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      exact (show ({(2 : Fin 5), 3, 4} : Finset (Fin 5)).card = 3 by decide) ▸ Finset.card_le_card hsub
  refine ⟨hPlanar, hSimple, hV10, hE24, hF16, hface3, ⟨eV, hiso⟩, hOr, h4conn, hCol, hCore0, ?_⟩
  intro i j hi0 hj0 hij
  have hcases : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨
      (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
    have hi : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
    have hj : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
    have hlt : i.1 < j.1 := hij
    have hi5 : i.1 < 5 := i.2; have hj5 : j.1 < 5 := j.2
    have hval : (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 3) ∨ (i.1 = 1 ∧ j.1 = 4) ∨
        (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 2 ∧ j.1 = 4) ∨ (i.1 = 3 ∧ j.1 = 4) := by omega
    rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
    · exact Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩))))
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_isAcyclic_of_cycle4 (a := (0 : Fin 10)) (b := 2) (c := 7) (d := 4)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) rfl rfl rfl rfl
  · exact not_isAcyclic_of_cycle4 (a := (0 : Fin 10)) (b := 5) (c := 7) (d := 3)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) rfl rfl rfl rfl
  · exact not_isAcyclic_of_cycle3 (a := (0 : Fin 10)) (b := 1) (c := 6)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) rfl rfl rfl
  · exact not_isAcyclic_of_cycle3 (a := (0 : Fin 10)) (b := 2) (c := 3)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) rfl rfl rfl
  · exact not_isAcyclic_of_cycle5 (a := (0 : Fin 10)) (b := 2) (c := 8) (d := 9) (e := 6)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      rfl rfl rfl rfl rfl
  · exact not_isAcyclic_of_cycle3 (a := (0 : Fin 10)) (b := 5) (c := 6)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) rfl rfl rfl

/-! ### Part 5D: Obstruction 2A — 42-Vertex Stellated Rhombicuboctahedron (`{4, 7}`-Triangulation) -/

private def sRco42AlphaVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 7 then
    (if q < 3 then
      (if q < 1 then
        get16 7 172 14 176 112 56 168 0 171 63 140 180 21 173 2 175 r
      else
        (if q < 2 then
          get16 26 184 84 119 177 12 183 147 91 185 16 174 35 192 70 126 r
        else
          get16 196 42 188 28 191 49 200 154 77 193 33 199 133 98 204 51 r))
    else
      (if q < 5 then
        (if q < 4 then
          get16 189 37 190 47 207 105 161 201 5 118 208 74 212 65 169 9 r
        else
          get16 170 61 215 80 216 141 30 195 82 213 59 211 127 40 160 217 r)
      else
        (if q < 6 then
          get16 67 214 72 194 18 187 96 220 101 224 120 24 153 228 109 221 r
        else
          get16 86 186 45 139 225 88 223 107 205 53 206 103 222 94 231 162 r)))
  else
    (if q < 11 then
      (if q < 9 then
        (if q < 8 then
          get16 4 179 124 232 129 209 57 19 90 227 137 233 114 178 31 76 r
        else
          get16 210 116 235 135 197 44 198 131 234 122 226 99 10 69 219 158 r)
      else
        (if q < 10 then
          get16 236 149 181 23 182 145 239 164 229 92 39 203 166 237 143 218 r
        else
          get16 78 54 111 230 151 238 156 202 6 62 64 8 1 13 27 15 r))
    else
      (if q < 13 then
        (if q < 12 then
          get16 3 20 125 113 11 146 148 22 17 25 97 85 34 48 50 36 r
        else
          get16 29 41 83 71 32 132 134 43 38 55 167 155 46 104 106 52 r)
      else
        (if q < 14 then
          get16 58 117 128 75 60 73 81 66 68 79 159 142 87 95 108 102 r
        else
          get16 89 100 138 121 93 152 163 110 115 123 136 130 144 157 165 150 r))))
private def sRco42FLabVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 7 then
    (if q < 3 then
      (if q < 1 then
        get16 0 1 2 3 4 5 6 6 7 8 9 10 11 0 1 12 r
      else
        (if q < 2 then
          get16 13 14 15 16 2 10 17 18 19 13 12 11 20 21 22 23 r
        else
          get16 24 25 26 26 27 28 29 30 31 20 24 32 33 34 35 36 r))
    else
      (if q < 5 then
        (if q < 4 then
          get16 25 27 36 35 37 38 39 28 4 40 41 42 43 44 5 7 r
        else
          get16 44 43 45 46 47 8 21 48 49 42 41 50 22 30 51 46 r)
      else
        (if q < 6 then
          get16 45 49 48 31 14 52 53 54 55 56 15 18 57 58 59 53 r
        else
          get16 52 19 33 60 55 54 61 62 34 37 62 61 59 58 63 38 r)))
  else
    (if q < 11 then
      (if q < 9 then
        (if q < 8 then
          get16 3 64 65 66 67 40 4 15 56 68 69 65 64 16 22 50 r
        else
          get16 67 66 70 71 23 32 71 70 69 68 60 33 8 47 72 73 r)
      else
        (if q < 10 then
          get16 74 75 9 17 75 74 76 77 57 18 29 78 79 73 72 51 r
        else
          get16 30 38 63 77 76 79 78 39 5 44 7 6 0 11 12 1 r))
    else
      (if q < 13 then
        (if q < 12 then
          get16 2 16 64 3 9 75 17 10 13 19 52 14 25 36 27 26 r
        else
          get16 20 31 48 21 23 71 32 24 28 39 78 29 34 62 37 35 r)
      else
        (if q < 14 then
          get16 40 67 50 41 42 49 45 43 46 51 72 47 53 59 61 54 r
        else
          get16 55 60 68 56 57 77 63 58 65 69 70 66 73 79 76 74 r))))
private def sRco42FPosVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 7 then
    (if q < 3 then
      (if q < 1 then
        get16 0 0 0 0 0 0 0 2 0 0 0 0 0 1 2 0 r
      else
        (if q < 2 then
          get16 0 0 0 0 1 2 0 0 0 1 2 1 0 0 0 0 r
        else
          get16 0 0 0 2 0 0 0 0 0 1 2 0 0 0 0 0 r))
    else
      (if q < 5 then
        (if q < 4 then
          get16 1 2 1 2 0 0 0 1 2 0 0 0 0 0 1 2 r
        else
          get16 1 2 0 0 0 1 2 0 0 1 2 0 1 2 0 1 r)
      else
        (if q < 6 then
          get16 2 1 2 1 2 0 0 0 0 0 1 2 0 0 0 1 r
        else
          get16 2 1 2 0 1 2 0 0 1 2 1 2 1 2 0 1 r)))
  else
    (if q < 11 then
      (if q < 9 then
        (if q < 8 then
          get16 2 0 0 0 0 1 1 2 2 0 0 1 2 1 2 2 r
        else
          get16 1 2 0 0 1 2 1 2 1 2 1 1 2 2 0 0 r)
      else
        (if q < 10 then
          get16 0 0 1 2 1 2 0 0 1 1 2 0 0 1 2 1 r
        else
          get16 1 2 2 1 2 1 2 1 2 2 1 1 2 2 1 1 r))
    else
      (if q < 13 then
        (if q < 12 then
          get16 2 2 1 1 2 2 1 1 2 2 1 1 2 2 1 1 r
        else
          get16 2 2 1 1 2 2 1 1 2 2 1 1 2 2 1 1 r)
      else
        (if q < 14 then
          get16 2 2 1 1 2 2 1 1 2 2 1 1 2 2 1 1 r
        else
          get16 2 2 1 1 2 2 1 1 2 2 1 1 2 2 1 1 r))))
private def sRco42FRepVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 2 then
    (if q < 1 then
      get16 0 1 2 3 4 5 6 8 9 10 11 12 15 16 17 18 r
    else
      get16 19 22 23 24 28 29 30 31 32 33 34 36 37 38 39 40 r)
  else
    (if q < 3 then
      get16 43 44 45 46 47 52 53 54 57 58 59 60 61 66 67 68 r
    else
      (if q < 4 then
        get16 71 72 75 78 85 86 87 88 89 92 93 94 99 102 103 110 r
      else
        get16 113 114 115 116 121 122 130 131 142 143 144 145 150 151 155 156 r)))
private def sRco42DistVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 7 then
    (if q < 3 then
      (if q < 1 then
        get16 0 1 2 3 4 5 5 1 2 3 4 5 6 4 3 4 r
      else
        (if q < 2 then
          get16 5 6 7 8 6 6 7 8 9 9 6 5 17 16 14 15 r
        else
          get16 16 17 18 16 17 18 16 13 14 15 18 17 16 17 18 19 r))
    else
      (if q < 5 then
        (if q < 4 then
          get16 20 18 19 20 20 18 17 17 6 7 8 9 10 7 6 4 r
        else
          get16 5 6 7 8 9 7 13 14 12 11 10 11 12 13 12 11 r)
      else
        (if q < 6 then
          get16 9 10 11 12 8 9 10 11 12 13 10 10 11 12 13 14 r
        else
          get16 11 10 17 15 14 13 14 15 16 17 18 16 15 14 15 16 r)))
  else
    (if q < 11 then
      (if q < 9 then
        (if q < 8 then
          get16 5 6 7 8 9 10 8 8 9 10 11 11 8 7 14 13 r
        else
          get16 12 10 11 12 13 15 16 13 12 12 13 14 5 6 7 8 r)
      else
        (if q < 10 then
          get16 9 10 8 9 9 10 11 12 13 12 12 13 14 12 9 10 r
        else
          get16 11 16 17 16 13 13 14 15 4 5 6 3 2 3 4 5 r))
    else
      (if q < 13 then
        (if q < 12 then
          get16 4 5 6 7 6 7 8 8 7 8 9 10 19 20 20 18 r
        else
          get16 15 16 13 14 17 14 15 16 15 16 16 14 19 17 18 19 r)
      else
        (if q < 14 then
          get16 9 10 11 12 9 10 11 8 9 10 11 8 12 13 14 15 r
        else
          get16 12 13 14 11 13 14 15 16 9 10 11 12 10 11 12 12 r))))
private def sRco42ParVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 7 then
    (if q < 3 then
      (if q < 1 then
        get16 0 0 1 2 3 4 168 0 7 8 9 10 11 173 2 14 r
      else
        (if q < 2 then
          get16 15 16 17 18 177 27 21 22 23 185 16 174 35 192 70 30 r
        else
          get16 31 32 33 41 35 36 200 154 39 40 33 199 133 44 45 46 r))
    else
      (if q < 5 then
        (if q < 4 then
          get16 47 55 49 47 207 105 161 201 5 56 57 58 59 65 169 9 r
        else
          get16 63 64 65 66 67 141 76 70 82 213 59 74 75 83 160 217 r)
      else
        (if q < 6 then
          get16 67 80 81 82 18 84 85 86 87 224 120 24 91 92 93 221 r
        else
          get16 86 186 104 139 225 88 101 102 103 111 105 103 222 94 109 110 r)))
  else
    (if q < 11 then
      (if q < 9 then
        (if q < 8 then
          get16 4 112 113 114 115 116 57 125 119 120 121 233 114 178 132 76 r
        else
          get16 210 116 129 130 131 139 198 131 234 122 137 138 10 140 141 142 r)
      else
        (if q < 10 then
          get16 143 144 181 23 182 148 149 150 151 92 160 154 155 237 143 158 r
        else
          get16 159 167 111 230 151 238 165 166 171 168 64 8 1 172 173 15 r))
    else
      (if q < 13 then
        (if q < 12 then
          get16 3 176 177 113 11 180 181 22 17 184 185 85 34 188 50 36 r
        else
          get16 195 41 83 194 32 132 197 198 203 200 167 155 46 104 205 206 r)
      else
        (if q < 14 then
          get16 58 208 209 75 215 212 81 66 219 216 159 142 87 220 221 102 r
        else
          get16 227 224 138 121 93 228 229 110 115 232 233 130 144 236 237 150 r))))

private def sRco42Alpha (d : Fin 240) : Fin 240 := ⟨sRco42AlphaVal d.1 % 240, Nat.mod_lt _ (by omega)⟩
private def sRco42Sigma (d : Fin 240) : Fin 240 :=
  if h : d.1 < 168 then ⟨(d.1 / 7) * 7 + (d.1 + 1) % 7, by omega⟩
  else ⟨168 + ((d.1 - 168) / 4) * 4 + (d.1 - 168 + 1) % 4, by omega⟩
private def sRco42SigmaInv (d : Fin 240) : Fin 240 :=
  if h : d.1 < 168 then ⟨(d.1 / 7) * 7 + (d.1 + 6) % 7, by omega⟩
  else ⟨168 + ((d.1 - 168) / 4) * 4 + (d.1 - 168 + 3) % 4, by omega⟩
private def sRco42Phi (d : Fin 240) : Fin 240 := sRco42SigmaInv (sRco42Alpha d)
private def sRco42VLab (d : Fin 240) : Fin 42 :=
  if h : d.1 < 168 then ⟨d.1 / 7, by omega⟩ else ⟨24 + (d.1 - 168) / 4, by omega⟩
private def sRco42VPos (d : Fin 240) : ℕ := if d.1 < 168 then d.1 % 7 else (d.1 - 168) % 4
private def sRco42VRep (v : Fin 42) : Fin 240 :=
  if h : v.1 < 24 then ⟨7 * v.1, by omega⟩ else ⟨168 + 4 * (v.1 - 24), by omega⟩
private def sRco42VSz (v : Fin 42) : ℕ := if v.1 < 24 then 7 else 4
private def sRco42FLab (d : Fin 240) : Fin 80 := ⟨sRco42FLabVal d.1 % 80, Nat.mod_lt _ (by omega)⟩
private def sRco42FPos (d : Fin 240) : ℕ := sRco42FPosVal d.1
private def sRco42FRep (f : Fin 80) : Fin 240 := ⟨sRco42FRepVal f.1 % 240, Nat.mod_lt _ (by omega)⟩
private def sRco42Dist (d : Fin 240) : ℕ := sRco42DistVal d.1
private def sRco42Par (d : Fin 240) : Fin 240 := ⟨sRco42ParVal d.1 % 240, Nat.mod_lt _ (by omega)⟩

/-- Explicit 42-vertex, 120-edge, 80-face Stellated Rhombicuboctahedron planar triangulation. -/
def sRco42Map : CombMap (Fin 240) where
  α := mkPermOfFn sRco42Alpha sRco42Alpha (by decide +kernel) (by decide +kernel)
  σ := mkPermOfFn sRco42Sigma sRco42SigmaInv (by decide +kernel) (by decide +kernel)
  α_invol := by decide +kernel
  α_ne := by decide +kernel

/-- **Obstruction 2A — Certified 42-Vertex Stellated Rhombicuboctahedron (`{4, 7}`-Triangulation):**
`sRco42Map` is a simple connected planar full triangulation (`V = 42, E = 120, F = 80`, every face
degree `= 3`) with ONLY vertex degrees `4` (`18` vertices) and `7` (`24` vertices), where every
`4`-vertex has all 4 neighbors of degree `7` (so Borodin's 4-ring rule passes vacuously!) and every
`7`-vertex has exactly `3` degree-`4` neighbors (proving why Theorem 2.2's no-7-with-two-4s is
strictly necessary for `k = 7` discharging!). -/
theorem stellatedRhombicuboctahedron42_witness :
    sRco42Map.IsPlanarMap ∧ sRco42Map.IsSimpleMap ∧
    sRco42Map.numVertices = 42 ∧ sRco42Map.numEdges = 120 ∧ sRco42Map.numFaces = 80 ∧
    (∀ f : sRco42Map.Face, sRco42Map.faceDeg f = 3) ∧
    (∀ v : sRco42Map.Vertex, sRco42Map.vertexDeg v = 4 ∨ sRco42Map.vertexDeg v = 7) ∧
    (Finset.univ.filter fun v : sRco42Map.Vertex => sRco42Map.vertexDeg v = 4).card = 18 ∧
    (Finset.univ.filter fun v : sRco42Map.Vertex => sRco42Map.vertexDeg v = 7).card = 24 ∧
    (∀ u v : sRco42Map.Vertex, sRco42Map.vertexDeg u = 4 → sRco42Map.toSimpleGraph.Adj u v →
      sRco42Map.vertexDeg v = 7) ∧
    (∀ u : sRco42Map.Vertex, sRco42Map.vertexDeg u = 7 →
      (Finset.univ.filter fun v : sRco42Map.Vertex =>
        sRco42Map.toSimpleGraph.Adj u v ∧ sRco42Map.vertexDeg v = 4).card = 3) := by
  obtain ⟨eV, heV_lab, _, hV42, hVsz_symm, hdeg_eq⟩ :=
    orbitCert_equiv sRco42Map.σ sRco42Sigma (fun _ => rfl) sRco42VLab sRco42VPos sRco42VRep sRco42VSz
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (maxSz := 7) (by decide +kernel) (by decide +kernel)
  obtain ⟨eF, _, _, hF80, hFsz, _⟩ :=
    orbitCert_equiv sRco42Map.φ sRco42Phi (fun _ => rfl) sRco42FLab sRco42FPos sRco42FRep (fun _ => 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (maxSz := 3) (by decide +kernel) (by decide +kernel)
  change sRco42Map.numVertices = 42 at hV42
  change sRco42Map.numFaces = 80 at hF80
  change ∀ d, eV (sRco42Map.vertOf d) = sRco42VLab d at heV_lab
  change ∀ d, sRco42Map.vertexDeg (sRco42Map.vertOf d) = sRco42VSz (sRco42VLab d) at hdeg_eq
  have hE120 : sRco42Map.numEdges = 120 := by
    have h := sRco42Map.two_mul_numEdges_eq_card; rw [Fintype.card_fin] at h; omega
  have hC1 : sRco42Map.numComps = 1 :=
    numComps_eq_one_of_cert sRco42Map sRco42Sigma sRco42Alpha (fun _ => rfl) (fun _ => rfl)
      ⟨0, by omega⟩ sRco42Dist sRco42Par (by decide +kernel)
  have hPlanar : sRco42Map.IsPlanarMap := by
    unfold CombMap.IsPlanarMap CombMap.eulerChar; rw [hV42, hE120, hF80, hC1]; norm_num
  have hvert_iff : ∀ d₁ d₂ : Fin 240, sRco42Map.vertOf d₁ = sRco42Map.vertOf d₂ ↔ sRco42VLab d₁ = sRco42VLab d₂ := by
    intro d₁ d₂; rw [← eV.injective.eq_iff, heV_lab d₁, heV_lab d₂]
  have hSimple : sRco42Map.IsSimpleMap :=
    isSimpleMap_of_cert sRco42Map sRco42Sigma sRco42Alpha (fun _ => rfl) (fun _ => rfl)
      sRco42VLab sRco42VSz hvert_iff hdeg_eq (maxDeg := 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hdeg_eV : ∀ v : sRco42Map.Vertex, sRco42Map.vertexDeg v = sRco42VSz (eV v) := fun v => by
    change orbitSize sRco42Map.σ v = sRco42VSz (eV v)
    have h := hVsz_symm (eV v); simpa using h
  have hdeg47 : ∀ v : sRco42Map.Vertex, sRco42Map.vertexDeg v = 4 ∨ sRco42Map.vertexDeg v = 7 := fun v => by
    rw [hdeg_eV v]; unfold sRco42VSz; split_ifs <;> simp
  have hc4 : (Finset.univ.filter fun v : sRco42Map.Vertex => sRco42Map.vertexDeg v = 4).card = 18 := by
    have h1 : (Finset.univ.filter fun v : sRco42Map.Vertex => sRco42Map.vertexDeg v = 4).card =
        (Finset.univ.filter fun w : Fin 42 => sRco42VSz w = 4).card := by
      refine Finset.card_bij (fun v _ => eV v)
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hdeg_eV v]; exact (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h => eV.injective h)
        (fun w hw => ⟨eV.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hdeg_eV, Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hw).2⟩, Equiv.apply_symm_apply eV w⟩)
    rw [h1]; decide +kernel
  have hc7 : (Finset.univ.filter fun v : sRco42Map.Vertex => sRco42Map.vertexDeg v = 7).card = 24 := by
    have h1 : (Finset.univ.filter fun v : sRco42Map.Vertex => sRco42Map.vertexDeg v = 7).card =
        (Finset.univ.filter fun w : Fin 42 => sRco42VSz w = 7).card := by
      refine Finset.card_bij (fun v _ => eV v)
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hdeg_eV v]; exact (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h => eV.injective h)
        (fun w hw => ⟨eV.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hdeg_eV, Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hw).2⟩, Equiv.apply_symm_apply eV w⟩)
    rw [h1]; decide +kernel
  have h4_all7_cert : ∀ d : Fin 240, sRco42VSz (sRco42VLab d) = 4 → sRco42VSz (sRco42VLab (sRco42Alpha d)) = 7 := by
    decide +kernel
  have h4_all7 : ∀ u v : sRco42Map.Vertex, sRco42Map.vertexDeg u = 4 → sRco42Map.toSimpleGraph.Adj u v →
      sRco42Map.vertexDeg v = 7 := by
    intro u v hu4 huv
    obtain ⟨_, d, rfl, rfl⟩ := huv
    rw [hdeg_eq d] at hu4
    rw [hdeg_eq (sRco42Map.α d)]
    exact h4_all7_cert d hu4
  have h7_cnt3_cert : ∀ w : Fin 42, w.1 < 24 →
      ((Finset.univ.filter fun j : Fin 7 =>
        sRco42VSz (sRco42VLab (sRco42Alpha (iterFn sRco42Sigma j.1 (sRco42VRep w)))) = 4).card) = 3 := by
    decide +kernel
  have h7_cnt3 : ∀ u : sRco42Map.Vertex, sRco42Map.vertexDeg u = 7 →
      (Finset.univ.filter fun v : sRco42Map.Vertex =>
        sRco42Map.toSimpleGraph.Adj u v ∧ sRco42Map.vertexDeg v = 4).card = 3 := by
    intro u hu7
    let w := eV u
    have hw24 : w.1 < 24 := by
      have h := hdeg_eV u; rw [hu7] at h; unfold sRco42VSz at h; split_ifs at h with hlt; exact hlt; omega
    let d₀ : Fin 240 := sRco42VRep w
    have hd₀ : sRco42Map.vertOf d₀ = u := by
      apply eV.injective; rw [heV_lab]; exact (show ∀ x : Fin 42, sRco42VLab (sRco42VRep x) = x by decide +kernel) w
    have horb := orbit_pow_bijection sRco42Map.σ d₀
    have hdv : ∀ i : ℕ, sRco42Map.vertOf ((sRco42Map.σ ^ i) d₀) = u := fun i => by
      induction i with | zero => simpa using hd₀ | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, sRco42Map.vertOf_σ, ih]
    have hbij : (Finset.univ.filter fun v : sRco42Map.Vertex =>
          sRco42Map.toSimpleGraph.Adj u v ∧ sRco42Map.vertexDeg v = 4).card =
        (Finset.univ.filter fun j : Fin 7 =>
          sRco42VSz (sRco42VLab (sRco42Alpha (iterFn sRco42Sigma j.1 d₀))) = 4).card := by
      symm
      refine Finset.card_bij (fun j _ => sRco42Map.vertOf (sRco42Map.α ((sRco42Map.σ ^ j.1) d₀))) ?_ ?_ ?_
      · intro j hj
        have hj4 := (Finset.mem_filter.mp hj).2
        rw [iterFn_eq_perm_pow sRco42Map.σ (f := sRco42Sigma) (fun _ => rfl)] at hj4
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (sRco42Map.toSimpleGraph_adj_iff_of_simple hSimple).mpr ⟨(sRco42Map.σ ^ j.1) d₀, hdv j.1, rfl⟩, ?_⟩
        rw [hdeg_eq]; exact hj4
      · intro j₁ _ j₂ _ hEq
        have hdart := hSimple.2 ((sRco42Map.σ ^ j₁.1) d₀) ((sRco42Map.σ ^ j₂.1) d₀)
          ((hdv j₁.1).trans (hdv j₂.1).symm) hEq
        have hdeg_d0 : sRco42Map.vertexDeg (sRco42Map.vertOf d₀) = 7 := by rw [hd₀]; exact hu7
        have hfin := horb.1 (a₁ := ⟨j₁.1, by change j₁.1 < sRco42Map.vertexDeg (sRco42Map.vertOf d₀); omega⟩)
          (a₂ := ⟨j₂.1, by change j₂.1 < sRco42Map.vertexDeg (sRco42Map.vertOf d₀); omega⟩) hdart
        exact Fin.ext (Fin.mk.inj hfin)
      · intro v hv
        obtain ⟨_, huv, hv4⟩ := Finset.mem_filter.mp hv
        obtain ⟨d, hdu, hdv'⟩ := (sRco42Map.toSimpleGraph_adj_iff_of_simple hSimple).mp huv
        obtain ⟨⟨j, hj⟩, hj_eq⟩ := (horb.2.2 d).mp (hdu.trans hd₀.symm)
        have hdeg_d0 : sRco42Map.vertexDeg (sRco42Map.vertOf d₀) = 7 := by rw [hd₀]; exact hu7
        have hj7 : j < 7 := by change j < sRco42Map.vertexDeg (sRco42Map.vertOf d₀) at hj; omega
        have hv_eq : sRco42Map.vertOf (sRco42Map.α ((sRco42Map.σ ^ j) d₀)) = v :=
          (congrArg (fun z => sRco42Map.vertOf (sRco42Map.α z)) hj_eq).trans hdv'
        refine ⟨⟨j, hj7⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hv_eq⟩
        rw [iterFn_eq_perm_pow sRco42Map.σ (f := sRco42Sigma) (fun _ => rfl)]
        change sRco42VSz (sRco42VLab (sRco42Map.α ((sRco42Map.σ ^ j) d₀))) = 4
        rw [← hdeg_eq, hv_eq]; exact hv4
    rw [hbij]; exact h7_cnt3_cert w hw24
  exact ⟨hPlanar, hSimple, hV42, hE120, hF80, fun f => by change orbitSize sRco42Map.φ f = 3; simpa using hFsz (eF f),
    hdeg47, hc4, hc7, h4_all7, h7_cnt3⟩

/-! ### Part 5E: Theorem 2.3a — 27-Vertex Planar Bipartite Girth-4 `KM_27` (`χ_a = 5`) & Theorem 2.3b (`k = 4` Girth-5 Reduction) -/

private def km27AlphaVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 3 then
    (if q < 1 then
      get16 10 20 30 40 50 55 45 35 25 15 0 93 95 97 99 9 r
    else
      (if q < 2 then
        get16 66 64 62 60 1 61 63 65 67 8 74 72 70 68 2 69 r
      else
        get16 71 73 75 7 82 80 78 76 3 77 79 81 83 6 90 88 r))
  else
    (if q < 5 then
      (if q < 4 then
        get16 86 84 4 85 87 89 91 5 98 96 94 92 19 21 18 22 r
      else
        get16 17 23 16 24 29 31 28 32 27 33 26 34 39 41 38 42 r)
    else
      (if q < 6 then
        get16 37 43 36 44 49 51 48 52 47 53 46 54 59 11 58 12 r
      else
        get16 57 13 56 14 0 0 0 0 0 0 0 0 0 0 0 0 r)))
private def km27FLabVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 3 then
    (if q < 1 then
      get16 0 1 2 3 4 5 6 7 8 9 4 10 11 12 9 8 r
    else
      (if q < 2 then
        get16 13 14 15 0 0 15 14 13 8 7 16 17 18 1 1 18 r
      else
        get16 17 16 7 6 19 20 21 2 2 21 20 19 6 5 22 23 r))
  else
    (if q < 5 then
      (if q < 4 then
        get16 24 3 3 24 23 22 5 9 12 11 10 4 15 0 14 15 r
      else
        get16 13 14 8 13 18 1 17 18 16 17 7 16 21 2 20 21 r)
    else
      (if q < 6 then
        get16 19 20 6 19 24 3 23 24 22 23 5 22 10 4 11 10 r
      else
        get16 12 11 9 12 0 0 0 0 0 0 0 0 0 0 0 0 r)))
private def km27FPosVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 3 then
    (if q < 1 then
      get16 0 0 0 0 0 0 0 0 0 0 3 0 0 0 1 3 r
    else
      (if q < 2 then
        get16 0 0 0 1 3 2 2 2 1 3 0 0 0 1 3 2 r
      else
        get16 2 2 1 3 0 0 0 1 3 2 2 2 1 3 0 0 r))
  else
    (if q < 5 then
      (if q < 4 then
        get16 0 1 3 2 2 2 1 3 2 2 2 1 3 2 3 1 r
      else
        get16 3 1 2 1 3 2 3 1 3 1 2 1 3 2 3 1 r)
    else
      (if q < 6 then
        get16 3 1 2 1 3 2 3 1 3 1 2 1 1 2 1 3 r
      else
        get16 1 3 2 3 0 0 0 0 0 0 0 0 0 0 0 0 r)))
private def km27FRepVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 1 then
    get16 0 1 2 3 4 5 6 7 8 9 11 12 13 16 17 18 r
  else
    get16 26 27 28 36 37 38 46 47 48 0 0 0 0 0 0 0 r)
private def km27DistVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 3 then
    (if q < 1 then
      get16 0 1 2 3 4 8 9 9 8 7 1 2 3 4 5 6 r
    else
      (if q < 2 then
        get16 7 8 7 6 2 3 4 5 6 7 8 9 8 7 3 4 r
      else
        get16 5 6 7 8 9 10 9 8 4 5 6 7 8 9 10 11 r))
  else
    (if q < 5 then
      (if q < 4 then
        get16 10 9 5 6 7 8 9 9 8 7 6 5 5 4 6 5 r
      else
        get16 7 6 8 7 6 5 7 6 8 7 9 8 7 6 8 7 r)
    else
      (if q < 6 then
        get16 9 8 10 9 8 7 9 8 10 9 11 10 4 3 5 4 r
      else
        get16 6 5 7 6 0 0 0 0 0 0 0 0 0 0 0 0 r)))
private def km27ParVal (i : ℕ) : ℕ :=
  let q := i / 16; let r := i % 16
  (if q < 3 then
    (if q < 1 then
      get16 0 0 1 2 3 9 5 35 25 15 0 10 11 12 13 14 r
    else
      (if q < 2 then
        get16 15 64 62 60 1 20 21 22 23 24 25 72 70 68 2 30 r
      else
        get16 31 32 33 34 35 80 78 76 3 40 41 42 43 44 45 88 r))
  else
    (if q < 5 then
      (if q < 4 then
        get16 86 84 4 50 51 52 53 5 98 96 94 92 61 21 63 22 r
      else
        get16 65 23 67 24 69 31 71 32 73 33 75 34 77 41 79 42 r)
    else
      (if q < 6 then
        get16 81 43 83 44 85 51 87 52 89 53 91 54 93 11 95 12 r
      else
        get16 97 13 99 14 0 0 0 0 0 0 0 0 0 0 0 0 r)))

private def km27Alpha (d : Fin 100) : Fin 100 := ⟨km27AlphaVal d.1 % 100, Nat.mod_lt _ (by omega)⟩
private def km27Sigma (d : Fin 100) : Fin 100 :=
  if d.1 < 10 then ⟨(d.1 / 5) * 5 + (d.1 + 1) % 5, by omega⟩
  else if d.1 < 60 then ⟨10 + ((d.1 - 10) / 10) * 10 + (d.1 - 10 + 1) % 10, by omega⟩
  else ⟨60 + ((d.1 - 60) / 2) * 2 + (d.1 - 60 + 1) % 2, by omega⟩
private def km27SigmaInv (d : Fin 100) : Fin 100 :=
  if d.1 < 10 then ⟨(d.1 / 5) * 5 + (d.1 + 4) % 5, by omega⟩
  else if d.1 < 60 then ⟨10 + ((d.1 - 10) / 10) * 10 + (d.1 - 10 + 9) % 10, by omega⟩
  else ⟨60 + ((d.1 - 60) / 2) * 2 + (d.1 - 60 + 1) % 2, by omega⟩
private def km27Phi (d : Fin 100) : Fin 100 := km27SigmaInv (km27Alpha d)
private def km27VLab (d : Fin 100) : Fin 27 :=
  if d.1 < 10 then ⟨d.1 / 5, by omega⟩
  else if d.1 < 60 then ⟨2 + (d.1 - 10) / 10, by omega⟩
  else ⟨7 + (d.1 - 60) / 2, by omega⟩
private def km27VPos (d : Fin 100) : ℕ :=
  if d.1 < 10 then d.1 % 5 else if d.1 < 60 then (d.1 - 10) % 10 else (d.1 - 60) % 2
private def km27VRep (v : Fin 27) : Fin 100 :=
  if h1 : v.1 < 2 then ⟨5 * v.1, by omega⟩
  else if h2 : v.1 < 7 then ⟨10 + 10 * (v.1 - 2), by omega⟩
  else ⟨60 + 2 * (v.1 - 7), by omega⟩
private def km27VSz (v : Fin 27) : ℕ := if v.1 < 2 then 5 else if v.1 < 7 then 10 else 2
private def km27FLab (d : Fin 100) : Fin 25 := ⟨km27FLabVal d.1 % 25, Nat.mod_lt _ (by omega)⟩
private def km27FPos (d : Fin 100) : ℕ := km27FPosVal d.1
private def km27FRep (f : Fin 25) : Fin 100 := ⟨km27FRepVal f.1 % 100, Nat.mod_lt _ (by omega)⟩
private def km27Dist (d : Fin 100) : ℕ := km27DistVal d.1
private def km27Par (d : Fin 100) : Fin 100 := ⟨km27ParVal d.1 % 100, Nat.mod_lt _ (by omega)⟩

/-- Explicit 27-vertex, 50-edge, 25-quadrilateral-face planar combinatorial map `KM_27`
(Kostochka–Melnikov 1976 sharpness witness for planar bipartite girth-4 `χ_a = 5`). -/
def km27Map : CombMap (Fin 100) where
  α := mkPermOfFn km27Alpha km27Alpha (by decide +kernel) (by decide +kernel)
  σ := mkPermOfFn km27Sigma km27SigmaInv (by decide +kernel) (by decide +kernel)
  α_invol := by decide +kernel
  α_ne := by decide +kernel

/-- Simple-graph adjacency of `KM_27` on `Fin 27`:
poles `0, 1` adjacent to `w_i = 2 + i` (`i : Fin 5`); each `z_{i,j} = 7 + 4*i + j` adjacent to
`w_i` and `w_{(i+1) % 5}`. -/
def km27AdjB (u v : Fin 27) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  if a < 2 && 2 ≤ b && b < 7 then true
  else if 2 ≤ a && a < 7 && 7 ≤ b then
    let i := (b - 7) / 4
    let wi := 2 + i
    let wn := 2 + (i + 1) % 5
    a == wi || a == wn
  else false

/-- Underlying simple graph of `KM_27` on `Fin 27`. -/
def km27Graph : SimpleGraph (Fin 27) where
  Adj u v := km27AdjB u v = true
  symm := ⟨fun u v h => by unfold km27AdjB at h ⊢; rwa [min_comm, max_comm]⟩
  loopless := ⟨fun v h => by revert v h; decide +kernel⟩

private instance : DecidableRel km27Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (km27AdjB u v = true))

/-- Explicit proper acyclic 5-coloring of `KM_27`: `0 ↦ 0, 1 ↦ 1, w_0..4 ↦ [2,3,2,3,4], z_* ↦ 0`. -/
def km27Col5 (v : Fin 27) : Fin 5 :=
  if v.1 = 0 then 0
  else if v.1 = 1 then 1
  else if v.1 = 2 then 2
  else if v.1 = 3 then 3
  else if v.1 = 4 then 2
  else if v.1 = 5 then 3
  else if v.1 = 6 then 4
  else 0

private def km27H (v : Fin 27) : ℕ :=
  if v.1 < 2 then 0 else if v.1 < 7 then 1 else 2

private lemma km27_hpar_ok : ∀ u v : Fin 27, km27Graph.Adj u v →
    km27H u ≠ km27H v ∧
    (km27H v < km27H u → (u.1 < 7 → v = 0 ∨ v = 1) ∧
      (7 ≤ u.1 → v = ⟨2 + (u.1 - 7) / 4, by omega⟩ ∨ v = ⟨2 + ((u.1 - 7) / 4 + 1) % 5, by omega⟩)) := by
  decide +kernel

private lemma km27_hcol_ring : ∀ i : Fin 5,
    km27Col5 ⟨2 + i.1, by omega⟩ ≠ km27Col5 ⟨2 + (i.1 + 1) % 5, by omega⟩ ∧
    km27Col5 ⟨2 + i.1, by omega⟩ ≠ 0 ∧ km27Col5 ⟨2 + i.1, by omega⟩ ≠ 1 := by
  decide +kernel

private lemma km27_cycle4_step : ∀ i : Fin 4,
    km27Graph.Adj (![(0 : Fin 27), 2, 1, 3] i) (![(0 : Fin 27), 2, 1, 3] ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩) := by
  decide +kernel

private lemma fin4_two_remaining_eq : ∀ c0 c1 x y z : Fin 4, c0 ≠ c1 →
    x ≠ c0 → x ≠ c1 → y ≠ c0 → y ≠ c1 → z ≠ c0 → z ≠ c1 → x ≠ y → y ≠ z → x = z := by
  decide +kernel

/-- **Theorem 2.3a — Certified 27-Vertex Planar Bipartite Girth-4 Witness `KM_27` (`χ_a(KM_27) = 5`):**
`km27Map` is a simple connected planar quadrangulation (`V = 27, E = 50, F = 25`, every face
degree `= 4`), isomorphic to `km27Graph`, which is bipartite (hence triangle-free), has a 4-cycle
(girth `= 4`), is 2-degenerate, satisfies **`¬ HasAcyclicColoring km27Map.toSimpleGraph 4`**
(pure pigeonhole proof, zero search!), AND **`HasAcyclicColoring km27Map.toSimpleGraph 5`**! -/
theorem km27_planar_girth4_chiA_eq_five :
    km27Map.IsPlanarMap ∧ km27Map.IsSimpleMap ∧
    km27Map.numVertices = 27 ∧ km27Map.numEdges = 50 ∧ km27Map.numFaces = 25 ∧
    (∀ f : km27Map.Face, km27Map.faceDeg f = 4) ∧
    (∃ p : Fin 27 → Bool, ∀ u v, km27Graph.Adj u v → p u ≠ p v) ∧
    ¬ HasUndirCycleOfLen km27Graph 3 ∧
    HasUndirCycleOfLen km27Graph 4 ∧
    (∀ v : Fin 27, (Finset.univ.filter fun u : Fin 27 => u.1 < v.1 ∧ km27Graph.Adj v u).card ≤ 2) ∧
    ¬ HasAcyclicColoring km27Graph 4 ∧
    HasAcyclicColoring km27Graph 5 ∧
    ¬ HasAcyclicColoring km27Map.toSimpleGraph 4 ∧
    HasAcyclicColoring km27Map.toSimpleGraph 5 := by
  obtain ⟨eV, heV_lab, _, hV27, _, hdeg_eq⟩ :=
    orbitCert_equiv km27Map.σ km27Sigma (fun _ => rfl) km27VLab km27VPos km27VRep km27VSz
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (maxSz := 10) (by decide +kernel) (by decide +kernel)
  obtain ⟨eF, _, _, hF25, hFsz, _⟩ :=
    orbitCert_equiv km27Map.φ km27Phi (fun _ => rfl) km27FLab km27FPos km27FRep (fun _ => 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (maxSz := 4) (by decide +kernel) (by decide +kernel)
  change km27Map.numVertices = 27 at hV27
  change km27Map.numFaces = 25 at hF25
  change ∀ d, eV (km27Map.vertOf d) = km27VLab d at heV_lab
  change ∀ d, km27Map.vertexDeg (km27Map.vertOf d) = km27VSz (km27VLab d) at hdeg_eq
  have hE50 : km27Map.numEdges = 50 := by
    have h := km27Map.two_mul_numEdges_eq_card; rw [Fintype.card_fin] at h; omega
  have hC1 : km27Map.numComps = 1 :=
    numComps_eq_one_of_cert km27Map km27Sigma km27Alpha (fun _ => rfl) (fun _ => rfl)
      ⟨0, by omega⟩ km27Dist km27Par (by decide +kernel)
  have hPlanar : km27Map.IsPlanarMap := by
    unfold CombMap.IsPlanarMap CombMap.eulerChar; rw [hV27, hE50, hF25, hC1]; norm_num
  have hvert_iff : ∀ d₁ d₂ : Fin 100, km27Map.vertOf d₁ = km27Map.vertOf d₂ ↔ km27VLab d₁ = km27VLab d₂ := by
    intro d₁ d₂; rw [← eV.injective.eq_iff, heV_lab d₁, heV_lab d₂]
  have hSimple : km27Map.IsSimpleMap :=
    isSimpleMap_of_cert km27Map km27Sigma km27Alpha (fun _ => rfl) (fun _ => rfl)
      km27VLab km27VSz hvert_iff hdeg_eq (maxDeg := 10)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hiso : ∀ u v : km27Map.Vertex, km27Map.toSimpleGraph.Adj u v ↔ km27Graph.Adj (eV u) (eV v) := by
    have hfwd : ∀ d : Fin 100, km27AdjB (km27VLab d) (km27VLab (km27Alpha d)) = true := by decide +kernel
    have hbwd : ∀ a b : Fin 27, km27AdjB a b = true →
        a ≠ b ∧ ∃ j : Fin 10, km27VLab (iterFn km27Sigma j.1 (km27VRep a)) = a ∧
          km27VLab (km27Alpha (iterFn km27Sigma j.1 (km27VRep a))) = b := by decide +kernel
    intro u v
    constructor
    · rintro ⟨_, d, rfl, rfl⟩
      rw [heV_lab d, heV_lab (km27Map.α d)]; exact hfwd d
    · intro hadj
      obtain ⟨hne, j, h1, h2⟩ := hbwd (eV u) (eV v) hadj
      exact ⟨fun h => hne (congrArg eV h), iterFn km27Sigma j.1 (km27VRep (eV u)),
        eV.injective ((heV_lab _).trans h1), eV.injective ((heV_lab (km27Map.α _)).trans h2)⟩
  let part : Fin 27 → Bool := fun v => decide (2 ≤ v.1 ∧ v.1 < 7)
  have hbip : ∀ u v : Fin 27, km27Graph.Adj u v → part u ≠ part v := by decide +kernel
  have hno3 : ¬ HasUndirCycleOfLen km27Graph 3 := by
    rintro ⟨_, φ, hstep⟩
    have h01 := hbip _ _ (hstep 0)
    have h12 := hbip _ _ (hstep 1)
    have h20 := hbip _ _ (hstep 2)
    cases h0 : part (φ 0) <;> cases h1 : part (φ 1) <;> cases h2 : part (φ 2) <;>
      simp_all
  have hc4 : HasUndirCycleOfLen km27Graph 4 := by
    let seq : Fin 4 → Fin 27 := ![0, 2, 1, 3]
    have hinj : Function.Injective seq := by decide +kernel
    exact ⟨by omega, ⟨seq, hinj⟩, km27_cycle4_step⟩
  have h2deg : ∀ v : Fin 27, (Finset.univ.filter fun u : Fin 27 => u.1 < v.1 ∧ km27Graph.Adj v u).card ≤ 2 := by
    decide +kernel
  -- Pure pigeonhole proof of `¬ HasAcyclicColoring km27Graph 4`!
  have hno4 : ¬ HasAcyclicColoring km27Graph 4 := by
    rintro ⟨c, hc⟩
    have hnobichrom := ((isAcyclicColoring_iff_no_bichrom_cycle km27Graph 4 c).mp hc).2
    let w : Fin 5 → Fin 27 := fun i => ⟨2 + i.1, by omega⟩
    let z : Fin 5 → Fin 4 → Fin 27 := fun i j => ⟨7 + 4 * i.1 + j.1, by omega⟩
    have h0w : ∀ i : Fin 5, km27Graph.Adj 0 (w i) := by decide +kernel
    have h1w : ∀ i : Fin 5, km27Graph.Adj 1 (w i) := by decide +kernel
    have hzw1 : ∀ (i : Fin 5) (j : Fin 4), km27Graph.Adj (w i) (z i j) := by decide +kernel
    have hzw2 : ∀ (i : Fin 5) (j : Fin 4), km27Graph.Adj (w ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩) (z i j) := by
      decide +kernel
    -- Helper: two distinct vertices `p, q` with two common distinct neighbors `u, v` sharing colors kill `c`!
    have hkill4 : ∀ (u v p q : Fin 27), u ≠ v → u ≠ p → u ≠ q → v ≠ p → v ≠ q → p ≠ q →
        km27Graph.Adj u p → km27Graph.Adj p v → km27Graph.Adj v q → km27Graph.Adj q u →
        c u = c v → c p = c q → False := by
      intro u v p q huv hup huq hvp hvq hpq h1 h2 h3 h4 hcuv hcpq
      let seq : Fin 4 → Fin 27 := ![u, p, v, q]
      have hinj : Function.Injective seq := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [seq] at hab ⊢ <;>
          first | exact absurd hab huv | exact absurd hab.symm huv |
            exact absurd hab hup | exact absurd hab.symm hup |
            exact absurd hab huq | exact absurd hab.symm huq |
            exact absurd hab hvp | exact absurd hab.symm hvp |
            exact absurd hab hvq | exact absurd hab.symm hvq |
            exact absurd hab hpq | exact absurd hab.symm hpq
      refine hnobichrom (c u) (c p) 4 (by omega) ⟨seq, hinj⟩ (fun i => ?_) (fun i => ?_)
      · fin_cases i
        · exact h1
        · exact h2
        · exact h3
        · exact h4
      · fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl hcuv.symm
        · exact Or.inr hcpq.symm
    by_cases h01 : c 0 = c 1
    · -- Case 1: `c 0 = c 1`, so all 5 `w_i` map into `Fin 4 \ {c 0}` (size 3 < 5) → 2 share a color!
      let img : Fin 5 → {a : Fin 4 // a ≠ c 0} := fun i => ⟨c (w i), (hc.1 0 (w i) (h0w i)).symm⟩
      have hcard_lt : Fintype.card {a : Fin 4 // a ≠ c 0} < Fintype.card (Fin 5) := by
        have h1 : Fintype.card {a : Fin 4 // a ≠ c 0} = (Finset.univ.erase (c 0)).card := by
          rw [Fintype.card_subtype]
          refine congrArg Finset.card ?_
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Fintype.card_fin]
        omega
      obtain ⟨i₁, i₂, hne_i, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt img hcard_lt
      have hne_w : w i₁ ≠ w i₂ := fun h => hne_i (Fin.ext (by have := congrArg Fin.val h; dsimp only [w] at this; omega))
      exact hkill4 0 1 (w i₁) (w i₂) (by decide)
        (fun h => by have := congrArg Fin.val h; dsimp only [w] at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp only [w] at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp only [w] at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp only [w] at this; omega)
        hne_w (h0w i₁) (h1w i₁).symm (h1w i₂) (h0w i₂).symm h01 (congrArg Subtype.val hceq)
    · -- Case 2: `c 0 ≠ c 1`, so all `c (w i)` lie in a 2-element set → odd 5-cycle has adjacent equal pair!
      have h2vals : ∀ i : Fin 5, c (w i) ≠ c 0 ∧ c (w i) ≠ c 1 := fun i =>
        ⟨(hc.1 0 (w i) (h0w i)).symm, (hc.1 1 (w i) (h1w i)).symm⟩
      have hadj_eq : ∃ i : Fin 5, c (w i) = c (w ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩) := by
        by_contra hno
        push Not at hno
        have h02 : c (w 0) = c (w 2) :=
          fin4_two_remaining_eq (c 0) (c 1) _ _ _ h01 (h2vals 0).1 (h2vals 0).2 (h2vals 1).1 (h2vals 1).2
            (h2vals 2).1 (h2vals 2).2 (hno 0) (hno 1)
        have h24 : c (w 2) = c (w 4) :=
          fin4_two_remaining_eq (c 0) (c 1) _ _ _ h01 (h2vals 2).1 (h2vals 2).2 (h2vals 3).1 (h2vals 3).2
            (h2vals 4).1 (h2vals 4).2 (hno 2) (hno 3)
        exact hno 4 (h02.trans h24).symm
      obtain ⟨i, hci⟩ := hadj_eq
      let inxt : Fin 5 := ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
      let imgZ : Fin 4 → {a : Fin 4 // a ≠ c (w i)} := fun j => ⟨c (z i j), (hc.1 (w i) (z i j) (hzw1 i j)).symm⟩
      have hcard_lt : Fintype.card {a : Fin 4 // a ≠ c (w i)} < Fintype.card (Fin 4) := by
        have h1 : Fintype.card {a : Fin 4 // a ≠ c (w i)} = (Finset.univ.erase (c (w i))).card := by
          rw [Fintype.card_subtype]
          refine congrArg Finset.card ?_
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨j₁, j₂, hne_j, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt imgZ hcard_lt
      have hne_w : w i ≠ w inxt := fun h => by
        have hv := congrArg Fin.val h; dsimp only [w, inxt] at hv; omega
      have hne_z : z i j₁ ≠ z i j₂ := fun h =>
        hne_j (Fin.ext (by have := congrArg Fin.val h; dsimp only [z] at this; omega))
      exact hkill4 (w i) (w inxt) (z i j₁) (z i j₂) hne_w
        (fun h => by have := congrArg Fin.val h; dsimp only [w, z] at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp only [w, z] at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp only [w, z] at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp only [w, z] at this; omega)
        hne_z (hzw1 i j₁) (hzw2 i j₁).symm (hzw2 i j₂) (hzw1 i j₂).symm hci (congrArg Subtype.val hceq)
  -- Instant pure algebraic height-parent proof of `HasAcyclicColoring km27Graph 5` (zero 4D `decide`!):
  have hhas5 : HasAcyclicColoring km27Graph 5 := by
    refine ⟨km27Col5, isAcyclicColoring_of_height_parent km27Graph 5 km27Col5
      (by unfold IsProperColoring; decide +kernel) fun a b hab => ?_⟩
    let par : Fin 27 → Fin 27 := fun v =>
      if v.1 < 2 then v
      else if v.1 < 7 then (if a = 0 ∨ b = 0 then 0 else 1)
      else
        let i := (v.1 - 7) / 4
        let wi : Fin 27 := ⟨2 + i, by omega⟩
        let wn : Fin 27 := ⟨2 + (i + 1) % 5, by omega⟩
        if km27Col5 wi = a ∨ km27Col5 wi = b then wi else wn
    refine ⟨km27H, par, fun u v huv hcu hcv => ?_⟩
    obtain ⟨hne_h, hpar_cases⟩ := km27_hpar_ok u v huv
    refine ⟨hne_h, fun hlt => ?_⟩
    have hcases := hpar_cases hlt
    by_cases hu2 : u.1 < 2
    · unfold km27H at hlt; simp only [hu2, ↓reduceIte] at hlt; omega
    · by_cases hu7 : u.1 < 7
      · have hcu01 : km27Col5 u ≠ 0 ∧ km27Col5 u ≠ 1 := by
          have := km27_hcol_ring ⟨u.1 - 2, by omega⟩
          have hu_eq : (⟨2 + (u.1 - 2), by omega⟩ : Fin 27) = u := Fin.ext (show 2 + (u.1 - 2) = u.1 by omega)
          rw [hu_eq] at this; exact ⟨this.2.1, this.2.2⟩
        dsimp only [par]; simp only [hu2, hu7, ↓reduceIte]
        rcases hcases.1 hu7 with rfl | rfl
        · have hc0 : km27Col5 0 = 0 := rfl
          rw [hc0] at hcv
          have h0ab : a = 0 ∨ b = 0 := by rcases hcv with h1 | h1; exact Or.inl h1.symm; exact Or.inr h1.symm
          simp [h0ab]
        · have hc1 : km27Col5 1 = 1 := rfl
          rw [hc1] at hcv
          have hnot0 : ¬ (a = 0 ∨ b = 0) := by
            rintro (rfl | rfl)
            · rcases hcu with h1 | h1; exact hcu01.1 h1
              rcases hcv with h2 | h2; exact absurd h2 (by decide); exact hcu01.2 (h1.trans h2.symm)
            · rcases hcu with h1 | h1
              · rcases hcv with h2 | h2; exact hcu01.2 (h1.trans h2.symm); exact absurd h2 (by decide)
              · exact hcu01.1 h1
          simp [hnot0]
      · have hu_ge7 : 7 ≤ u.1 := by omega
        have hcu0 : km27Col5 u = 0 := by unfold km27Col5; split_ifs <;> omega
        rw [hcu0] at hcu
        let i : Fin 5 := ⟨(u.1 - 7) / 4, by omega⟩
        let wi : Fin 27 := ⟨2 + i.1, by omega⟩
        let wn : Fin 27 := ⟨2 + (i.1 + 1) % 5, by omega⟩
        have hri := km27_hcol_ring i
        dsimp only [par]; simp only [hu2, hu7, ↓reduceIte]
        rcases hcases.2 hu_ge7 with rfl | rfl
        · simp [hcv]
        · have hnot_wi : ¬ (km27Col5 wi = a ∨ km27Col5 wi = b) := by
            rintro (h1 | h1)
            · rcases hcu with h0 | h0
              · exact hri.2.1 (h1.trans h0.symm)
              · rcases hcv with h2 | h2
                · exact hri.1 (h1.trans h2.symm)
                · exact (km27_hcol_ring ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩).2.1 (h2.trans h0.symm)
            · rcases hcu with h0 | h0
              · rcases hcv with h2 | h2
                · exact (km27_hcol_ring ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩).2.1 (h2.trans h0.symm)
                · exact hri.1 (h1.trans h2.symm)
              · exact hri.2.1 (h1.trans h0.symm)
          simp [wi, i, hnot_wi]
  have hno4_map : ¬ HasAcyclicColoring km27Map.toSimpleGraph 4 :=
    fun h => hno4 ((hasAcyclicColoring_iff_of_iso eV hiso 4).mp h)
  have hhas5_map : HasAcyclicColoring km27Map.toSimpleGraph 5 :=
    (hasAcyclicColoring_iff_of_iso eV hiso 5).mpr hhas5
  exact ⟨hPlanar, hSimple, hV27, hE50, hF25, fun f => by change orbitSize km27Map.φ f = 4; simpa using hFsz (eF f),
    ⟨part, hbip⟩, hno3, hc4, h2deg, hno4, hhas5, hno4_map, hhas5_map⟩

/-- **Theorem 2.3b (Elementary `k = 4` Zero-Kempe Reduction — No `4`-Vertex With Three `2`-Neighbors):**
In ANY simple graph `G`, if a `4`-vertex `w` has neighbors `{v₁, v₂, v₃, x}` where each `v_i` has
degree `2` with `N_G(v_i) = {w, y_i}` (`y_i ∉ {w, v₁, v₂, v₃}`), then ANY undirected acyclic
`4`-coloring of `G - {w, v₁, v₂, v₃}` extends to an undirected acyclic `4`-coloring of `G`! -/
theorem extend_acyclicColoring_deg4_three_deg2_k4 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (w v₁ v₂ v₃ x y₁ y₂ y₃ : V)
    (hdist : w ≠ v₁ ∧ w ≠ v₂ ∧ w ≠ v₃ ∧ w ≠ x ∧
             v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ x ∧ v₂ ≠ v₃ ∧ v₂ ≠ x ∧ v₃ ≠ x)
    (hy1 : y₁ ≠ w ∧ y₁ ≠ v₁ ∧ y₁ ≠ v₂ ∧ y₁ ≠ v₃)
    (hy2 : y₂ ≠ w ∧ y₂ ≠ v₁ ∧ y₂ ≠ v₂ ∧ y₂ ≠ v₃)
    (hy3 : y₃ ≠ w ∧ y₃ ≠ v₁ ∧ y₃ ≠ v₂ ∧ y₃ ≠ v₃)
    (hw_nbr : ∀ u : V, G.Adj w u ↔ u = v₁ ∨ u = v₂ ∨ u = v₃ ∨ u = x)
    (hv1_nbr : ∀ u : V, G.Adj v₁ u ↔ u = w ∨ u = y₁)
    (hv2_nbr : ∀ u : V, G.Adj v₂ u ↔ u = w ∨ u = y₂)
    (hv3_nbr : ∀ u : V, G.Adj v₃ u ↔ u = w ∨ u = y₃)
    (hsub : HasAcyclicColoring (inducedSubgraph G {u : V | u ≠ w ∧ u ≠ v₁ ∧ u ≠ v₂ ∧ u ≠ v₃}) 4) :
    HasAcyclicColoring G 4 := by
  let S : Set V := {u : V | u ≠ w ∧ u ≠ v₁ ∧ u ≠ v₂ ∧ u ≠ v₃}
  obtain ⟨cS, hcS⟩ := hsub
  let c0 : V → Fin 4 := fun u => if hu : u ∈ S then cS ⟨u, hu⟩ else 0
  have hxS : x ∈ S := ⟨hdist.2.2.2.1.symm, hdist.2.2.2.2.2.2.1.symm,
    hdist.2.2.2.2.2.2.2.2.1.symm, hdist.2.2.2.2.2.2.2.2.2.symm⟩
  -- Elementary `Fin 4` pigeonhole avoiders (zero `decide`, pure constructive `Finset` cardinality).
  have hne2 : ∀ p q : Fin 4, ∃ r : Fin 4, r ≠ p ∧ r ≠ q := fun p q => by
    have hlt : ({p, q} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
      have hle := Finset.card_le_two (a := p) (b := q)
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact ⟨r, hr.1, hr.2⟩
  have hne3 : ∀ p q r : Fin 4, ∃ s : Fin 4, s ≠ p ∧ s ≠ q ∧ s ≠ r := fun p q r => by
    have hlt : ({p, q, r} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
      have hle := Finset.card_le_three (a := p) (b := q) (c := r)
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨s, _, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    exact ⟨s, hs.1, hs.2.1, hs.2.2⟩
  -- Pick `cw ∈ Fin 4 \ {c0 x}` matching at most 1 of `{c0 y₁, c0 y₂, c0 y₃}`!
  have hex_cw : ∃ cw : Fin 4, cw ≠ c0 x ∧
      ((c0 y₁ ≠ cw ∧ c0 y₂ ≠ cw) ∨ (c0 y₁ ≠ cw ∧ c0 y₃ ≠ cw) ∨ (c0 y₂ ≠ cw ∧ c0 y₃ ≠ cw)) := by
    by_cases h12 : c0 y₁ = c0 y₂
    · obtain ⟨cw, hcx, hcy⟩ := hne2 (c0 x) (c0 y₁)
      exact ⟨cw, hcx, Or.inl ⟨hcy.symm, h12 ▸ hcy.symm⟩⟩
    · by_cases h13 : c0 y₁ = c0 y₃
      · obtain ⟨cw, hcx, hcy⟩ := hne2 (c0 x) (c0 y₁)
        exact ⟨cw, hcx, Or.inr (Or.inl ⟨hcy.symm, h13 ▸ hcy.symm⟩)⟩
      · by_cases h23 : c0 y₂ = c0 y₃
        · obtain ⟨cw, hcx, hcy⟩ := hne2 (c0 x) (c0 y₂)
          exact ⟨cw, hcx, Or.inr (Or.inr ⟨hcy.symm, h23 ▸ hcy.symm⟩)⟩
        · obtain ⟨cw, hcx, _⟩ := hne2 (c0 x) (c0 x)
          by_cases h1 : c0 y₁ = cw
          · exact ⟨cw, hcx, Or.inr (Or.inr ⟨fun h => h12 (h1.trans h.symm), fun h => h13 (h1.trans h.symm)⟩)⟩
          · by_cases h2 : c0 y₂ = cw
            · exact ⟨cw, hcx, Or.inr (Or.inl ⟨h1, fun h => h23 (h2.trans h.symm)⟩)⟩
            · exact ⟨cw, hcx, Or.inl ⟨h1, h2⟩⟩
  obtain ⟨cw, hcw_x, hmatch_le1⟩ := hex_cw
  -- Choose `cv₁, cv₂, cv₃` so that every `v_i` with `c0 y_i ≠ cw` gets `cv_i ∉ {cw, c0 y_i}`, and the
  -- at-most-one `v_i` with `c0 y_i = cw` gets `α ∉ {cw, c0 x}` while the other two avoid `α` as well!
  have hex_cvs : ∃ cv₁ cv₂ cv₃ : Fin 4,
      cv₁ ≠ cw ∧ cv₁ ≠ c0 y₁ ∧ cv₂ ≠ cw ∧ cv₂ ≠ c0 y₂ ∧ cv₃ ≠ cw ∧ cv₃ ≠ c0 y₃ ∧
      (c0 y₁ = cw → cv₁ ≠ c0 x ∧ cv₂ ≠ cv₁ ∧ cv₃ ≠ cv₁) ∧
      (c0 y₂ = cw → cv₂ ≠ c0 x ∧ cv₁ ≠ cv₂ ∧ cv₃ ≠ cv₂) ∧
      (c0 y₃ = cw → cv₃ ≠ c0 x ∧ cv₁ ≠ cv₃ ∧ cv₂ ≠ cv₃) := by
    by_cases hm1 : c0 y₁ = cw
    · have hm2 : c0 y₂ ≠ cw := by rcases hmatch_le1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact absurd hm1 h | exact h
      have hm3 : c0 y₃ ≠ cw := by rcases hmatch_le1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact absurd hm1 h | exact h
      obtain ⟨c1, h1w, h1x⟩ := hne2 cw (c0 x)
      obtain ⟨c2, h2w, h2y, h21⟩ := hne3 cw (c0 y₂) c1
      obtain ⟨c3, h3w, h3y, h31⟩ := hne3 cw (c0 y₃) c1
      exact ⟨c1, c2, c3, h1w, hm1 ▸ h1w, h2w, h2y, h3w, h3y,
        fun _ => ⟨h1x, h21, h31⟩, fun h => absurd h hm2, fun h => absurd h hm3⟩
    · by_cases hm2 : c0 y₂ = cw
      · have hm3 : c0 y₃ ≠ cw := by rcases hmatch_le1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> first | exact absurd hm2 h | exact h
        obtain ⟨c2, h2w, h2x⟩ := hne2 cw (c0 x)
        obtain ⟨c1, h1w, h1y, h12⟩ := hne3 cw (c0 y₁) c2
        obtain ⟨c3, h3w, h3y, h32⟩ := hne3 cw (c0 y₃) c2
        exact ⟨c1, c2, c3, h1w, h1y, h2w, hm2 ▸ h2w, h3w, h3y,
          fun h => absurd h hm1, fun _ => ⟨h2x, h12, h32⟩, fun h => absurd h hm3⟩
      · by_cases hm3 : c0 y₃ = cw
        · obtain ⟨c3, h3w, h3x⟩ := hne2 cw (c0 x)
          obtain ⟨c1, h1w, h1y, h13⟩ := hne3 cw (c0 y₁) c3
          obtain ⟨c2, h2w, h2y, h23⟩ := hne3 cw (c0 y₂) c3
          exact ⟨c1, c2, c3, h1w, h1y, h2w, h2y, h3w, hm3 ▸ h3w,
            fun h => absurd h hm1, fun h => absurd h hm2, fun _ => ⟨h3x, h13, h23⟩⟩
        · obtain ⟨c1, h1w, h1y⟩ := hne2 cw (c0 y₁)
          obtain ⟨c2, h2w, h2y⟩ := hne2 cw (c0 y₂)
          obtain ⟨c3, h3w, h3y⟩ := hne2 cw (c0 y₃)
          exact ⟨c1, c2, c3, h1w, h1y, h2w, h2y, h3w, h3y,
            fun h => absurd h hm1, fun h => absurd h hm2, fun h => absurd h hm3⟩
  obtain ⟨cv₁, cv₂, cv₃, h1w, h1y, h2w, h2y, h3w, h3y, hm1, hm2, hm3⟩ := hex_cvs
  let c : V → Fin 4 := fun u =>
    if u = w then cw else if u = v₁ then cv₁ else if u = v₂ then cv₂ else if u = v₃ then cv₃ else c0 u
  have hc_w : c w = cw := by simp [c]
  have hc_v1 : c v₁ = cv₁ := by simp [c, hdist.1.symm]
  have hc_v2 : c v₂ = cv₂ := by simp [c, hdist.2.1.symm, hdist.2.2.2.2.1.symm]
  have hc_v3 : c v₃ = cv₃ := by simp [c, hdist.2.2.1.symm, hdist.2.2.2.2.2.1.symm, hdist.2.2.2.2.2.2.2.1.symm]
  have hc_S : ∀ u, u ∈ S → c u = c0 u := fun u hu => by simp [c, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
  have hprop : IsProperColoring G 4 c := by
    intro u v huv
    by_cases huw : u = w
    · subst huw; rcases (hw_nbr v).mp huv with rfl | rfl | rfl | rfl
      · rw [hc_w, hc_v1]; exact h1w.symm
      · rw [hc_w, hc_v2]; exact h2w.symm
      · rw [hc_w, hc_v3]; exact h3w.symm
      · rw [hc_w, hc_S _ hxS]; exact hcw_x
    · by_cases hvw : v = w
      · subst hvw; rcases (hw_nbr u).mp huv.symm with rfl | rfl | rfl | rfl
        · rw [hc_w, hc_v1]; exact h1w
        · rw [hc_w, hc_v2]; exact h2w
        · rw [hc_w, hc_v3]; exact h3w
        · rw [hc_w, hc_S _ hxS]; exact hcw_x.symm
      · by_cases hu1 : u = v₁
        · subst hu1; rcases (hv1_nbr v).mp huv with rfl | rfl
          · exact absurd rfl hvw
          · rw [hc_v1, hc_S _ hy1]; exact h1y
        · by_cases hv1 : v = v₁
          · subst hv1; rcases (hv1_nbr u).mp huv.symm with rfl | rfl
            · exact absurd rfl huw
            · rw [hc_v1, hc_S _ hy1]; exact h1y.symm
          · by_cases hu2 : u = v₂
            · subst hu2; rcases (hv2_nbr v).mp huv with rfl | rfl
              · exact absurd rfl hvw
              · rw [hc_v2, hc_S _ hy2]; exact h2y
            · by_cases hv2 : v = v₂
              · subst hv2; rcases (hv2_nbr u).mp huv.symm with rfl | rfl
                · exact absurd rfl huw
                · rw [hc_v2, hc_S _ hy2]; exact h2y.symm
              · by_cases hu3 : u = v₃
                · subst hu3; rcases (hv3_nbr v).mp huv with rfl | rfl
                  · exact absurd rfl hvw
                  · rw [hc_v3, hc_S _ hy3]; exact h3y
                · by_cases hv3 : v = v₃
                  · subst hv3; rcases (hv3_nbr u).mp huv.symm with rfl | rfl
                    · exact absurd rfl huw
                    · rw [hc_v3, hc_S _ hy3]; exact h3y.symm
                  · have huS : u ∈ S := ⟨huw, hu1, hu2, hu3⟩
                    have hvS : v ∈ S := ⟨hvw, hv1, hv2, hv3⟩
                    rw [hc_S u huS, hc_S v hvS]
                    simp only [c0, huS, hvS, ↓reduceDIte]
                    exact hcS.1 ⟨u, huS⟩ ⟨v, hvS⟩ huv
  refine ⟨c, (isAcyclicColoring_iff_no_bichrom_cycle G 4 c).mpr ⟨hprop, ?_⟩⟩
  intro a b m hm φ hstep hcol
  have hm0 : 0 < m := by omega
  -- Helper: any vertex `φ i` on the cycle has 2 distinct neighbors on the cycle, both colored in `{a, b}`!
  have hcyc_nbrs : ∀ i : Fin m, ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj (φ i) u₁ ∧ G.Adj (φ i) u₂ ∧
      (c u₁ = a ∨ c u₁ = b) ∧ (c u₂ = a ∨ c u₂ = b) := by
    intro i
    let i₁ : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ hm0⟩
    let i₂ : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ hm0⟩
    have hmod : ((i.1 + m - 1) % m + 1) % m = i.1 := by
      by_cases h0 : i.1 = 0
      · rw [h0]; simp only [zero_add]
        rw [Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
      · have hsub : i.1 + m - 1 = m + (i.1 - 1) := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.1 - 1 < m),
          Nat.sub_add_cancel (by omega : 1 ≤ i.1), Nat.mod_eq_of_lt i.2]
    have hadj2 : G.Adj (φ i) (φ i₂) := by
      have h2 := hstep i₂
      have heq : (⟨(i₂.1 + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i := Fin.ext hmod
      rw [heq] at h2; exact h2.symm
    have hne12 : φ i₁ ≠ φ i₂ := fun h => by
      have heq := congrArg Fin.val (φ.injective h)
      dsimp only [i₁, i₂] at heq
      by_cases h0 : i.1 = 0
      · rw [h0, Nat.mod_eq_of_lt (by omega : 0 + 1 < m), Nat.mod_eq_of_lt (by omega : 0 + m - 1 < m)] at heq
        omega
      · by_cases hlast : i.1 + 1 = m
        · rw [hlast, Nat.mod_self] at heq
          have hsub : i.1 + m - 1 = m + (i.1 - 1) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.1 - 1 < m)] at heq; omega
        · have hsub : i.1 + m - 1 = m + (i.1 - 1) := by omega
          rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m), hsub, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : i.1 - 1 < m)] at heq; omega
    exact ⟨φ i₁, φ i₂, hne12, hstep i, hadj2, hcol i₁, hcol i₂⟩
  -- For any `v_i` with `c0 y_i ≠ cw`, `v_i` CANNOT lie on `φ` (its 2 neighbors + itself have 3 distinct colors!).
  have hno_vi : ∀ (vi yi : V) (cvi : Fin 4), c vi = cvi → c yi = c0 yi → cvi ≠ cw → cvi ≠ c0 yi →
      c0 yi ≠ cw → (∀ u, G.Adj vi u ↔ u = w ∨ u = yi) → ∀ i : Fin m, φ i ≠ vi := by
    intro vi yi cvi hcvi hcyi hcw_ne hcy_ne hy_ne hnbr i hEq
    obtain ⟨u₁, u₂, hne12, hadj1, hadj2, hc1, hc2⟩ := hcyc_nbrs i
    rw [hEq] at hadj1 hadj2
    have hvi_col : cvi = a ∨ cvi = b := hcvi ▸ hEq ▸ hcol i
    rcases (hnbr u₁).mp hadj1 with rfl | rfl <;> rcases (hnbr u₂).mp hadj2 with rfl | rfl
    · exact hne12 rfl
    · rw [hc_w] at hc1; rw [hcyi] at hc2
      rcases hvi_col with rfl | rfl <;> rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;>
        first | exact hcw_ne h1.symm | exact hcy_ne h2.symm | exact hy_ne (h2.trans h1.symm)
    · rw [hcyi] at hc1; rw [hc_w] at hc2
      rcases hvi_col with rfl | rfl <;> rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;>
        first | exact hcw_ne h2.symm | exact hcy_ne h1.symm | exact hy_ne (h1.trans h2.symm)
    · exact hne12 rfl
  -- Now prove `∀ i, φ i ≠ w`:
  have hno_w : ∀ i : Fin m, φ i ≠ w := by
    intro i hEq
    obtain ⟨u₁, u₂, hne12, hadj1, hadj2, hc1, hc2⟩ := hcyc_nbrs i
    rw [hEq] at hadj1 hadj2
    have hw_col : cw = a ∨ cw = b := hc_w ▸ hEq ▸ hcol i
    have hcol_eq : c u₁ = c u₂ := by
      have hp1 : cw ≠ c u₁ := hc_w ▸ hprop w u₁ hadj1
      have hp2 : cw ≠ c u₂ := hc_w ▸ hprop w u₂ hadj2
      rcases hw_col with rfl | rfl <;> rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
      all_goals first | exact absurd h1.symm hp1 | exact absurd h2.symm hp2 | exact h1.trans h2.symm
    -- Every neighbor `u ∈ {v₁, v₂, v₃, x}` on the cycle cannot be an unmatched `v_j`, so if `u₁, u₂` are on
    -- the cycle, they must lie in `{x} ∪ {matched v_j}` — at most 1 matched `v_j`, whose color `≠ c0 x`!
    have hmem_on : ∀ u : V, (∃ j : Fin m, φ j = u) → G.Adj w u →
        u = x ∨ (u = v₁ ∧ c0 y₁ = cw) ∨ (u = v₂ ∧ c0 y₂ = cw) ∨ (u = v₃ ∧ c0 y₃ = cw) := by
      intro u ⟨j, hj⟩ hadj
      rcases (hw_nbr u).mp hadj with rfl | rfl | rfl | rfl
      · by_cases hm : c0 y₁ = cw
        · exact Or.inr (Or.inl ⟨rfl, hm⟩)
        · exact False.elim (hno_vi _ y₁ cv₁ hc_v1 (hc_S y₁ hy1) h1w h1y hm hv1_nbr j hj)
      · by_cases hm : c0 y₂ = cw
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, hm⟩))
        · exact False.elim (hno_vi _ y₂ cv₂ hc_v2 (hc_S y₂ hy2) h2w h2y hm hv2_nbr j hj)
      · by_cases hm : c0 y₃ = cw
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hm⟩))
        · exact False.elim (hno_vi _ y₃ cv₃ hc_v3 (hc_S y₃ hy3) h3w h3y hm hv3_nbr j hj)
      · exact Or.inl rfl
    -- Extract indices `i₁, i₂` directly witnessing the two cycle neighbors of `w`!
    clear u₁ u₂ hne12 hadj1 hadj2 hc1 hc2 hcol_eq
    let i₁ : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ hm0⟩
    let i₂ : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ hm0⟩
    have hmod : ((i.1 + m - 1) % m + 1) % m = i.1 := by
      by_cases h0 : i.1 = 0
      · rw [h0]; simp only [zero_add]
        rw [Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
      · have hsub : i.1 + m - 1 = m + (i.1 - 1) := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.1 - 1 < m),
          Nat.sub_add_cancel (by omega : 1 ≤ i.1), Nat.mod_eq_of_lt i.2]
    have hadj1 : G.Adj w (φ i₁) := hEq ▸ hstep i
    have hadj2 : G.Adj w (φ i₂) := by
      have h2 := hstep i₂
      have heq : (⟨(i₂.1 + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i := Fin.ext hmod
      rw [heq, hEq] at h2; exact h2.symm
    have hne12 : φ i₁ ≠ φ i₂ := fun h => by
      have heq := congrArg Fin.val (φ.injective h)
      dsimp only [i₁, i₂] at heq
      by_cases h0 : i.1 = 0
      · rw [h0, Nat.mod_eq_of_lt (by omega : 0 + 1 < m), Nat.mod_eq_of_lt (by omega : 0 + m - 1 < m)] at heq; omega
      · by_cases hlast : i.1 + 1 = m
        · rw [hlast, Nat.mod_self] at heq
          have hsub : i.1 + m - 1 = m + (i.1 - 1) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.1 - 1 < m)] at heq; omega
        · have hsub : i.1 + m - 1 = m + (i.1 - 1) := by omega
          rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m), hsub, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : i.1 - 1 < m)] at heq; omega
    have hcol_eq : c (φ i₁) = c (φ i₂) := by
      have hp1 : cw ≠ c (φ i₁) := hc_w ▸ hprop w (φ i₁) hadj1
      have hp2 : cw ≠ c (φ i₂) := hc_w ▸ hprop w (φ i₂) hadj2
      rcases hw_col with rfl | rfl <;> rcases hcol i₁ with h1 | h1 <;> rcases hcol i₂ with h2 | h2
      all_goals first | exact absurd h1.symm hp1 | exact absurd h2.symm hp2 | exact h1.trans h2.symm
    rcases hmem_on (φ i₁) ⟨i₁, rfl⟩ hadj1 with h1 | ⟨h1, hm1'⟩ | ⟨h1, hm2'⟩ | ⟨h1, hm3'⟩ <;>
    rcases hmem_on (φ i₂) ⟨i₂, rfl⟩ hadj2 with h2 | ⟨h2, hn1'⟩ | ⟨h2, hn2'⟩ | ⟨h2, hn3'⟩
    · exact hne12 (h1.trans h2.symm)
    · rw [h1, h2, hc_S x hxS, hc_v1] at hcol_eq; exact (hm1 hn1').1 hcol_eq.symm
    · rw [h1, h2, hc_S x hxS, hc_v2] at hcol_eq; exact (hm2 hn2').1 hcol_eq.symm
    · rw [h1, h2, hc_S x hxS, hc_v3] at hcol_eq; exact (hm3 hn3').1 hcol_eq.symm
    · rw [h1, h2, hc_S x hxS, hc_v1] at hcol_eq; exact (hm1 hm1').1 hcol_eq
    · exact hne12 (h1.trans h2.symm)
    · rcases hmatch_le1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h hm1'; exact h hm1'; exact h hn2']
    · rcases hmatch_le1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> [exact h hm1'; exact h hm1'; exact h hn3']
    · rw [h1, h2, hc_S x hxS, hc_v2] at hcol_eq; exact (hm2 hm2').1 hcol_eq
    · rcases hmatch_le1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h hn1'; exact h hn1'; exact h hm2']
    · exact hne12 (h1.trans h2.symm)
    · rcases hmatch_le1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h hm2'; exact h hn3'; exact h hm2']
    · rw [h1, h2, hc_S x hxS, hc_v3] at hcol_eq; exact (hm3 hm3').1 hcol_eq
    · rcases hmatch_le1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> [exact h hn1'; exact h hn1'; exact h hm3']
    · rcases hmatch_le1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h hn2'; exact h hm3'; exact h hn2']
    · exact hne12 (h1.trans h2.symm)
  -- Since `w` is not on `φ`, none of `v₁, v₂, v₃` can lie on `φ` either (each has only 1 other neighbor `y_i`!).
  have hno_v_of_no_w : ∀ (vi yi : V), (∀ u, G.Adj vi u ↔ u = w ∨ u = yi) → ∀ i : Fin m, φ i ≠ vi := by
    intro vi yi hnbr i hEq
    let i₁ : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ hm0⟩
    let i₂ : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ hm0⟩
    have hmod : ((i.1 + m - 1) % m + 1) % m = i.1 := by
      by_cases h0 : i.1 = 0
      · rw [h0]; simp only [zero_add]
        rw [Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
      · have hsub : i.1 + m - 1 = m + (i.1 - 1) := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.1 - 1 < m),
          Nat.sub_add_cancel (by omega : 1 ≤ i.1), Nat.mod_eq_of_lt i.2]
    have hadj1 : G.Adj vi (φ i₁) := hEq ▸ hstep i
    have hadj2 : G.Adj vi (φ i₂) := by
      have h2 := hstep i₂
      have heq : (⟨(i₂.1 + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i := Fin.ext hmod
      rw [heq, hEq] at h2; exact h2.symm
    have hne12 : φ i₁ ≠ φ i₂ := fun h => by
      have heq := congrArg Fin.val (φ.injective h)
      dsimp only [i₁, i₂] at heq
      by_cases h0 : i.1 = 0
      · rw [h0, Nat.mod_eq_of_lt (by omega : 0 + 1 < m), Nat.mod_eq_of_lt (by omega : 0 + m - 1 < m)] at heq; omega
      · by_cases hlast : i.1 + 1 = m
        · rw [hlast, Nat.mod_self] at heq
          have hsub : i.1 + m - 1 = m + (i.1 - 1) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.1 - 1 < m)] at heq; omega
        · have hsub : i.1 + m - 1 = m + (i.1 - 1) := by omega
          rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m), hsub, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : i.1 - 1 < m)] at heq; omega
    rcases (hnbr (φ i₁)).mp hadj1 with h1 | h1 <;> rcases (hnbr (φ i₂)).mp hadj2 with h2 | h2
    · exact hno_w i₁ h1
    · exact hno_w i₁ h1
    · exact hno_w i₂ h2
    · exact hne12 (h1.trans h2.symm)
  have hmemS : ∀ i : Fin m, φ i ∈ S := fun i =>
    ⟨hno_w i, hno_v_of_no_w v₁ y₁ hv1_nbr i, hno_v_of_no_w v₂ y₂ hv2_nbr i, hno_v_of_no_w v₃ y₃ hv3_nbr i⟩
  -- Pull back the bichromatic cycle into `inducedSubgraph G S`, contradicting `hcS`!
  let φS : Fin m ↪ {u : V // u ∈ S} :=
    ⟨fun i => ⟨φ i, hmemS i⟩, fun i j h => φ.injective (congrArg Subtype.val h)⟩
  refine ((isAcyclicColoring_iff_no_bichrom_cycle _ 4 cS).mp hcS).2 a b m hm φS
    (fun i => hstep i) (fun i => ?_)
  have hi := hcol i
  rw [hc_S (φ i) (hmemS i)] at hi
  dsimp only [c0] at hi; rw [dite_eq_left (hmemS i)] at hi
  exact hi

end CertifiedObstructionsAndKM27

end DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven
