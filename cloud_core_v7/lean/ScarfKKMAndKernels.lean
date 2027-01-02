/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# ScarfKKMAndKernels — Finite Sperner/KKM, Choquet–Kakutani, Scarf's Lemma, & Fractional Kernels

Self-contained pure-Mathlib Lean 4.35.0 formalization of Part A of DATG Core v7 Pillar 3:

1. **Abstract Simplicial Pseudomanifold Parity & All-`d` Freudenthal–Kuhn Sperner's Lemma**:
   - `pseudomanifold_sperner_parity`: `ZMod 2` double-counting parity on any finite simplicial
     pseudomanifold.
   - `kuhn_three_case_involution` and `kuhn_sperner_odd`: exact 3-case adjacency involution on the
     Freudenthal–Kuhn triangulation `K(d, N)` yielding an odd number of panchromatic simplices for
     all `d ≥ 0` and `N ≥ 1`.
2. **Discrete KKM & Double-Mesh Choquet Approximate Kakutani Fixed Point**:
   - `discrete_kkm` and `double_mesh_choquet_approx_kakutani` over any ordered field `𝕜`, plus the
     bridge to Transpose-Weight Duality self-dual equilibria.
3. **Finite Combinatorial Scarf's Lemma over Any Ordered Field `𝕜`**:
   - Canonical 4-tier strict ordinal extension, Dantzig–Orden–Wolfe lexicographic feasibility
     (`lex_pivot_exact_involution`), exact ordinal replacement (`ordinal_replace_exact_involution`),
     and `scarf_lemma_exact` (odd number of dominating lex-feasible bases via Király–Pap graph
     parity).
4. **Cross-Target Corollaries (`ES`, `NL`, `Tuza`, `ListColoring`)**:
   - `aharoni_holzman_fractional_kernel`, `unconditional_fractional_quasi_kernel`,
     `scarf_fractional_galvin_list_coloring`, and `scarf_fractional_stable_hypergraph_matching`.
-/

namespace ScarfKKMAndKernels

open scoped BigOperators

/-! ## Section 1: Abstract Simplicial Pseudomanifold Parity & All-`d` Kuhn Sperner's Lemma -/

section PseudomanifoldParity

/-- A finite `d`-dimensional simplicial pseudomanifold: every simplex has `d + 1` vertices, every
boundary facet has `d` vertices, and every `d`-vertex subset is contained in an odd number of
simplices iff it lies in `boundary`. -/
structure SimplicialPseudomanifold (V : Type*) [DecidableEq V] (d : ℕ) where
  simplices : Finset (Finset V)
  boundary : Finset (Finset V)
  card_simplex : ∀ σ ∈ simplices, σ.card = d + 1
  card_boundary : ∀ τ ∈ boundary, τ.card = d
  parity : ∀ τ : Finset V, τ.card = d →
    (simplices.filter (fun σ => τ ⊆ σ)).card % 2 = if τ ∈ boundary then 1 else 0

/-- A simplex is panchromatic under `c : V → Fin (d + 1)` if its image covers all colors. -/
def IsPanchromatic {V : Type*} [DecidableEq V] {d : ℕ}
    (c : V → Fin (d + 1)) (σ : Finset V) : Prop :=
  σ.image c = Finset.univ

/-- A facet is a door facet under `c : V → Fin (d + 1)` if its image is `{0, ..., d - 1}`. -/
def IsDoorFacet {V : Type*} [DecidableEq V] {d : ℕ}
    (c : V → Fin (d + 1)) (τ : Finset V) : Prop :=
  τ.image c = Finset.univ.erase (Fin.last d)

instance instDecidableIsPanchromatic {V : Type*} [DecidableEq V] {d : ℕ}
    (c : V → Fin (d + 1)) (σ : Finset V) : Decidable (IsPanchromatic c σ) :=
  inferInstanceAs (Decidable (σ.image c = Finset.univ))

instance instDecidableIsDoorFacet {V : Type*} [DecidableEq V] {d : ℕ}
    (c : V → Fin (d + 1)) (τ : Finset V) : Decidable (IsDoorFacet c τ) :=
  inferInstanceAs (Decidable (τ.image c = Finset.univ.erase (Fin.last d)))

private lemma card_powersetCard_filter_eq_erase {V : Type*} [DecidableEq V] {d : ℕ}
    {σ : Finset V} (hσ : σ.card = d + 1) (P : Finset V → Prop) [DecidablePred P] :
    ((σ.powersetCard d).filter P).card = (σ.filter (fun v => P (σ.erase v))).card := by
  symm
  refine Finset.card_bij (fun v _ => σ.erase v) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    rw [Finset.mem_powersetCard]
    exact ⟨⟨Finset.erase_subset v σ, by rw [Finset.card_erase_of_mem hv.1, hσ]; omega⟩, hv.2⟩
  · intro u hu v hv huv
    rw [Finset.mem_filter] at hu hv
    by_contra hne
    have hmem : u ∈ σ.erase v := Finset.mem_erase.mpr ⟨hne, hu.1⟩
    rw [← huv] at hmem
    exact (Finset.notMem_erase u σ) hmem
  · intro τ hτ
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hτ
    have hcard : (σ \ τ).card = 1 := by
      rw [Finset.card_sdiff_of_subset hτ.1.1, hσ, hτ.1.2]
      omega
    rcases Finset.card_eq_one.mp hcard with ⟨v, hv⟩
    have hv_sdiff : v ∈ σ \ τ := hv ▸ Finset.mem_singleton_self v
    have hvσ : v ∈ σ := (Finset.mem_sdiff.mp hv_sdiff).1
    have hvτ : v ∉ τ := (Finset.mem_sdiff.mp hv_sdiff).2
    have hτeq : σ.erase v = τ := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_erase.mp hx with ⟨hxv, hxσ⟩
        by_contra hxτ
        have hx_sdiff : x ∈ σ \ τ := Finset.mem_sdiff.mpr ⟨hxσ, hxτ⟩
        rw [hv, Finset.mem_singleton] at hx_sdiff
        exact hxv hx_sdiff
      · intro hxτ
        refine Finset.mem_erase.mpr ⟨?_, hτ.1.1 hxτ⟩
        intro hxv
        exact hvτ (hxv ▸ hxτ)
    exact ⟨v, Finset.mem_filter.mpr ⟨hvσ, hτeq.symm ▸ hτ.2⟩, hτeq⟩

private lemma exists_unique_one_of_sum_eq_one {α : Type*}
    {s : Finset α} {f : α → ℕ} (hsum : ∑ a ∈ s, f a = 1) :
    ∃ a₀ ∈ s, f a₀ = 1 ∧ ∀ a ∈ s, a ≠ a₀ → f a = 0 := by
  classical
  have hne : ∃ a₀ ∈ s, f a₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ a ∈ s, f a = 0 := Finset.sum_eq_zero hall
    omega
  rcases hne with ⟨a₀, ha₀, hfa₀⟩
  have hsplit := Finset.add_sum_erase s f ha₀
  have hfa₀_eq : f a₀ = 1 := by omega
  have hrest : ∑ a ∈ s.erase a₀, f a = 0 := by omega
  refine ⟨a₀, ha₀, hfa₀_eq, fun a ha hne => ?_⟩
  exact (Finset.sum_eq_zero_iff.mp hrest) a (Finset.mem_erase.mpr ⟨hne, ha⟩)

private lemma door_count_mod_two {V : Type*} [DecidableEq V] {d : ℕ}
    (c : V → Fin (d + 1)) {σ : Finset V} (hσ : σ.card = d + 1) :
    ((σ.powersetCard d).filter (IsDoorFacet c)).card % 2 =
      if IsPanchromatic c σ then 1 else 0 := by
  rw [card_powersetCard_filter_eq_erase hσ]
  by_cases hP : IsPanchromatic c σ
  · simp only [hP, ↓reduceIte]
    have hcard_img : (σ.image c).card = σ.card := by
      rw [hP, Finset.card_univ, Fintype.card_fin, hσ]
    have hinj : Set.InjOn c (σ : Set V) := Finset.injOn_of_card_image_eq hcard_img
    have hlast : Fin.last d ∈ σ.image c := by rw [hP]; exact Finset.mem_univ _
    rcases Finset.mem_image.mp hlast with ⟨v₀, hv₀, hcv₀⟩
    have hfilt : σ.filter (fun v => IsDoorFacet c (σ.erase v)) = {v₀} := by
      ext v
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hdoor⟩
        have herase_img : (σ.erase v).image c = (σ.image c).erase (c v) := by
          ext a
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨w, ⟨hwv, hwσ⟩, rfl⟩
            exact ⟨fun h => hwv (hinj hwσ hv h), ⟨w, hwσ, rfl⟩⟩
          · rintro ⟨hac, ⟨w, hwσ, rfl⟩⟩
            exact ⟨w, ⟨fun h => hac (congrArg c h), hwσ⟩, rfl⟩
        rw [IsDoorFacet, herase_img, hP] at hdoor
        have hcv : c v = Fin.last d := by
          by_contra hne
          have hmem : c v ∈ (Finset.univ : Finset (Fin (d + 1))).erase (Fin.last d) :=
            Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
          rw [← hdoor] at hmem
          exact (Finset.notMem_erase (c v) Finset.univ) hmem
        exact hinj hv hv₀ (hcv.trans hcv₀.symm)
      · rintro rfl
        refine ⟨hv₀, ?_⟩
        have herase_img : (σ.erase v).image c = (σ.image c).erase (c v) := by
          ext a
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨w, ⟨hwv, hwσ⟩, rfl⟩
            exact ⟨fun h => hwv (hinj hwσ hv₀ h), ⟨w, hwσ, rfl⟩⟩
          · rintro ⟨hac, ⟨w, hwσ, rfl⟩⟩
            exact ⟨w, ⟨fun h => hac (congrArg c h), hwσ⟩, rfl⟩
        rw [IsDoorFacet, herase_img, hP, hcv₀]
    rw [hfilt, Finset.card_singleton]
  · simp only [hP, ↓reduceIte]
    set T : Finset (Fin (d + 1)) := Finset.univ.erase (Fin.last d)
    by_cases hsub : T ⊆ σ.image c
    · have him : σ.image c = T := by
        apply Finset.Subset.antisymm
        · intro a ha
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ a⟩
          intro hlast
          apply hP
          ext x
          simp only [Finset.mem_univ, iff_true]
          by_cases hx : x = Fin.last d
          · exact hx ▸ hlast ▸ ha
          · exact hsub (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
        · exact hsub
      have hTcard : T.card = d := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      let fib : Fin (d + 1) → Finset V := fun a => σ.filter (fun w => c w = a)
      have hfib_sum : ∑ a ∈ T, (fib a).card = d + 1 := by
        calc
          ∑ a ∈ T, (fib a).card = ∑ a ∈ σ.image c, (fib a).card := by rw [him]
          _ = σ.card :=
            (Finset.card_eq_sum_card_fiberwise (fun _ hx => Finset.mem_image_of_mem c hx)).symm
          _ = d + 1 := hσ
      have hfib_pos : ∀ a ∈ T, 1 ≤ (fib a).card := by
        intro a ha
        rw [← him] at ha
        rcases Finset.mem_image.mp ha with ⟨w, hw, hcw⟩
        exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hcw⟩⟩
      have hdiff_sum : ∑ a ∈ T, ((fib a).card - 1) = 1 := by
        have hadd : ∑ a ∈ T, ((fib a).card - 1) + ∑ a ∈ T, 1 = ∑ a ∈ T, (fib a).card := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          have := hfib_pos a ha
          omega
        simp only [Finset.sum_const, smul_eq_mul, mul_one, hTcard] at hadd
        omega
      rcases exists_unique_one_of_sum_eq_one hdiff_sum with ⟨a₀, ha₀, hfa₀, hothers⟩
      have hcard_a₀ : (fib a₀).card = 2 := by
        have := hfib_pos a₀ ha₀
        omega
      have hfilt : σ.filter (fun v => IsDoorFacet c (σ.erase v)) = fib a₀ := by
        ext v
        rw [Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro ⟨hv, hdoor⟩
          refine ⟨hv, ?_⟩
          have hcvT : c v ∈ T := him ▸ Finset.mem_image_of_mem c hv
          have hcv_in : c v ∈ (σ.erase v).image c := hdoor.symm ▸ hcvT
          rcases Finset.mem_image.mp hcv_in with ⟨w, hw, hcw⟩
          rcases Finset.mem_erase.mp hw with ⟨hwv, hwσ⟩
          have hpair : ({v, w} : Finset V) ⊆ fib (c v) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hv, rfl⟩
            · exact Finset.mem_filter.mpr ⟨hwσ, hcw⟩
          have hge2 : 2 ≤ (fib (c v)).card := by
            have := Finset.card_le_card hpair
            rwa [Finset.card_pair hwv.symm] at this
          by_contra hne
          have h0 := hothers (c v) hcvT hne
          have h1 := hfib_pos (c v) hcvT
          omega
        · rintro ⟨hv, hcv⟩
          refine ⟨hv, ?_⟩
          rw [IsDoorFacet]
          apply Finset.Subset.antisymm
          · exact (Finset.image_subset_image (Finset.erase_subset v σ)).trans him.subset
          · intro a ha
            by_cases ha0 : a = a₀
            · subst ha0
              have hex : ∃ w ∈ fib a, w ≠ v := by
                have hgt : 1 < (fib a).card := by omega
                rcases Finset.one_lt_card.mp hgt with ⟨x, hx, y, hy, hxy⟩
                by_cases hxv : x = v
                · exact ⟨y, hy, hxv ▸ hxy.symm⟩
                · exact ⟨x, hx, hxv⟩
              rcases hex with ⟨w, hw, hwv⟩
              rw [Finset.mem_filter] at hw
              exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwv, hw.1⟩, hw.2⟩
            · change a ∈ T at ha
              rw [← him] at ha
              rcases Finset.mem_image.mp ha with ⟨w, hw, hcw⟩
              have hwv : w ≠ v := by
                intro h
                exact ha0 (hcw.symm.trans (h ▸ hcv))
              exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwv, hw⟩, hcw⟩
      rw [hfilt, hcard_a₀]
    · have hempty : σ.filter (fun v => IsDoorFacet c (σ.erase v)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _ hdoor
        apply hsub
        have hdoor' : (σ.erase v).image c = T := hdoor
        rw [← hdoor']
        exact Finset.image_subset_image (Finset.erase_subset v σ)
      rw [hempty, Finset.card_empty]

/-- **Theorem A1.1 (`pseudomanifold_sperner_parity`)**: On any finite `d`-dimensional simplicial
pseudomanifold `M` and any `(d + 1)`-coloring `c`, the number of panchromatic simplices has the same
parity as the number of door-colored boundary facets. -/
theorem pseudomanifold_sperner_parity {V : Type*} [DecidableEq V] {d : ℕ}
    (M : SimplicialPseudomanifold V d) (c : V → Fin (d + 1)) :
    (M.simplices.filter (IsPanchromatic c)).card % 2 =
      (M.boundary.filter (IsDoorFacet c)).card % 2 := by
  let F : Finset (Finset V) := (M.simplices.biUnion (fun σ => σ.powersetCard d)) ∪ M.boundary
  let D : Finset (Finset V) := F.filter (IsDoorFacet c)
  have hD_card : ∀ τ ∈ D, τ.card = d := by
    intro τ hτ
    have hF := (Finset.mem_filter.mp hτ).1
    rcases Finset.mem_union.mp hF with h1 | h2
    · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hpow⟩
      exact (Finset.mem_powersetCard.mp hpow).2
    · exact M.card_boundary τ h2
  have hlhs :
      (∑ σ ∈ M.simplices, ∑ τ ∈ D, (if τ ⊆ σ then (1 : ZMod 2) else 0)) =
        ((M.simplices.filter (IsPanchromatic c)).card : ZMod 2) := by
    have hinner : ∀ σ ∈ M.simplices,
        (∑ τ ∈ D, (if τ ⊆ σ then (1 : ZMod 2) else 0)) =
          (if IsPanchromatic c σ then (1 : ZMod 2) else 0) := by
      intro σ hσ
      rw [Finset.sum_boole]
      have hfilt_eq : D.filter (fun τ => τ ⊆ σ) = (σ.powersetCard d).filter (IsDoorFacet c) := by
        ext τ
        simp only [Finset.mem_filter, D, F, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨h1 | h2, hdoor⟩, hsub⟩
          · rcases h1 with ⟨_, _, _, hcard⟩
            exact ⟨⟨hsub, hcard⟩, hdoor⟩
          · exact ⟨⟨hsub, M.card_boundary τ h2⟩, hdoor⟩
        · rintro ⟨⟨hsub, hcard⟩, hdoor⟩
          exact ⟨⟨Or.inl ⟨σ, hσ, hsub, hcard⟩, hdoor⟩, hsub⟩
      rw [hfilt_eq]
      have hmod := door_count_mod_two c (M.card_simplex σ hσ)
      have hcast : (((σ.powersetCard d).filter (IsDoorFacet c)).card : ZMod 2) =
          (((if IsPanchromatic c σ then 1 else 0 : ℕ) : ZMod 2)) := by
        rw [ZMod.natCast_eq_natCast_iff']
        split_ifs at hmod ⊢ <;> omega
      rw [hcast]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_boole]
  have hrhs :
      (∑ τ ∈ D, ∑ σ ∈ M.simplices, (if τ ⊆ σ then (1 : ZMod 2) else 0)) =
        ((M.boundary.filter (IsDoorFacet c)).card : ZMod 2) := by
    have hinner : ∀ τ ∈ D,
        (∑ σ ∈ M.simplices, (if τ ⊆ σ then (1 : ZMod 2) else 0)) =
          (if τ ∈ M.boundary then (1 : ZMod 2) else 0) := by
      intro τ hτ
      rw [Finset.sum_boole]
      have hmod := M.parity τ (hD_card τ hτ)
      have hcast : ((M.simplices.filter (fun σ => τ ⊆ σ)).card : ZMod 2) =
          (((if τ ∈ M.boundary then 1 else 0 : ℕ) : ZMod 2)) := by
        rw [ZMod.natCast_eq_natCast_iff']
        split_ifs at hmod ⊢ <;> omega
      rw [hcast]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_boole]
    have hfilt : D.filter (fun τ => τ ∈ M.boundary) = M.boundary.filter (IsDoorFacet c) := by
      ext τ
      simp only [Finset.mem_filter, D, F, Finset.mem_union]
      tauto
    rw [hfilt]
  have heq : ((M.simplices.filter (IsPanchromatic c)).card : ZMod 2) =
      ((M.boundary.filter (IsDoorFacet c)).card : ZMod 2) := by
    rw [← hlhs, ← hrhs, Finset.sum_comm]
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp heq

end PseudomanifoldParity

section KuhnTriangulation

/-- Prefix-sum vertices of the Freudenthal–Kuhn grid `K(d, N)`: monotone functions
`0 ≤ u₀ ≤ u₁ ≤ ... ≤ u_{d-1} ≤ N`. -/
abbrev KuhnVertex (d N : ℕ) := { u : Fin d → Fin (N + 1) // Monotone u }

/-- Extended prefix sequence `0, u₀, ..., u_{d-1}, N` on `ℕ`, unifying all boundary cases and
`d = 0`. -/
def prefExt {d N : ℕ} (u : KuhnVertex d N) (k : ℕ) : ℕ :=
  if h0 : k = 0 then 0
  else if h : k ≤ d then (u.1 ⟨k - 1, by omega⟩).1
  else N

lemma prefExt_mono {d N : ℕ} (u : KuhnVertex d N) : Monotone (prefExt u) := by
  intro a b hab
  unfold prefExt
  split_ifs with ha0 ha hb0 hb
  · exact le_rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · omega
  · have hle : (⟨a - 1, by omega⟩ : Fin d) ≤ ⟨b - 1, by omega⟩ := by
      change a - 1 ≤ b - 1; omega
    exact u.2 hle
  · have := (u.1 ⟨a - 1, by omega⟩).2; omega
  · omega
  · omega
  · exact le_rfl

/-- Exact integer barycentric coordinates `z₀(u), ..., z_d(u)` summing to `N`. -/
def baryCoord {d N : ℕ} (u : KuhnVertex d N) (i : Fin (d + 1)) : ℕ :=
  prefExt u (i.1 + 1) - prefExt u i.1

lemma sum_baryCoord {d N : ℕ} (u : KuhnVertex d N) :
    ∑ i : Fin (d + 1), baryCoord u i = N := by
  have htel : ∀ k : ℕ, ∑ i ∈ Finset.range k, (prefExt u (i + 1) - prefExt u i) =
      prefExt u k - prefExt u 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : prefExt u 0 ≤ prefExt u k := prefExt_mono u (Nat.zero_le k)
      have h2 : prefExt u k ≤ prefExt u (k + 1) := prefExt_mono u (Nat.le_succ k)
      omega
  unfold baryCoord
  rw [Fin.sum_univ_eq_sum_range (fun i => prefExt u (i + 1) - prefExt u i) (d + 1), htel]
  simp [prefExt]

/-- Coordinate sum of a Kuhn grid vertex. -/
def coordSum {d N : ℕ} (u : KuhnVertex d N) : ℕ :=
  ∑ j : Fin d, (u.1 j).1

/-- Valid Freudenthal–Kuhn `d`-simplex `(base, perm)` in `K(d, N)`. -/
@[ext]
structure KuhnPair (d N : ℕ) where
  base : Fin d → Fin N
  perm : Equiv.Perm (Fin d)
  mono : Monotone base
  tie : ∀ (i : ℕ) (h : i + 1 < d),
    base ⟨i, by omega⟩ = base ⟨i + 1, h⟩ →
    (perm.symm ⟨i + 1, h⟩).1 < (perm.symm ⟨i, by omega⟩).1

instance instDecidableEqKuhnPair (d N : ℕ) : DecidableEq (KuhnPair d N) := fun P Q =>
  decidable_of_iff (P.base = Q.base ∧ P.perm = Q.perm) (by
    constructor
    · rintro ⟨h1, h2⟩; exact KuhnPair.ext h1 h2
    · rintro rfl; exact ⟨rfl, rfl⟩)

noncomputable instance instFintypeKuhnPair (d N : ℕ) : Fintype (KuhnPair d N) :=
  open scoped Classical in
  let S := { p : (Fin d → Fin N) × Equiv.Perm (Fin d) //
    Monotone p.1 ∧ ∀ (i : ℕ) (h : i + 1 < d),
      p.1 ⟨i, by omega⟩ = p.1 ⟨i + 1, h⟩ →
      (p.2.symm ⟨i + 1, h⟩).1 < (p.2.symm ⟨i, by omega⟩).1 }
  Fintype.ofEquiv S
    { toFun := fun ⟨⟨b, π⟩, hm, ht⟩ => ⟨b, π, hm, ht⟩
      invFun := fun P => ⟨⟨P.base, P.perm⟩, P.mono, P.tie⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- The `k`-th vertex `v^(k)` of Kuhn simplex `P`, obtained by adding `1` to coordinates
`P.perm 0, ..., P.perm (k - 1)`. -/
def kuhnVert {d N : ℕ} (P : KuhnPair d N) (k : Fin (d + 1)) : KuhnVertex d N :=
  ⟨fun j => ⟨(P.base j).1 + if (P.perm.symm j).1 < k.1 then 1 else 0, by
    have := (P.base j).2; split_ifs <;> omega⟩, by
    intro a b hab
    change (P.base a).1 + (if (P.perm.symm a).1 < k.1 then 1 else 0) ≤
      (P.base b).1 + (if (P.perm.symm b).1 < k.1 then 1 else 0)
    have hbase : (P.base a).1 ≤ (P.base b).1 := P.mono hab
    by_cases hlt : (P.base a).1 < (P.base b).1
    · split_ifs <;> omega
    · have heq : (P.base a).1 = (P.base b).1 := by omega
      have htie_chain : ∀ (t : ℕ) (ht : a.1 + t < d),
          (P.base a).1 = (P.base ⟨a.1 + t, ht⟩).1 →
          (P.perm.symm ⟨a.1 + t, ht⟩).1 ≤ (P.perm.symm a).1 := by
        intro t
        induction t with
        | zero =>
          intro ht _
          have : (⟨a.1 + 0, ht⟩ : Fin d) = a := Fin.ext (by simp)
          rw [this]
        | succ t ih =>
          intro ht hEq
          have hfin : (⟨a.1 + (t + 1), ht⟩ : Fin d) = ⟨a.1 + t + 1, by omega⟩ :=
            Fin.ext (by simp [Nat.add_assoc])
          rw [hfin] at hEq ⊢
          have hle1 : (P.base a).1 ≤ (P.base ⟨a.1 + t, by omega⟩).1 :=
            P.mono (show a ≤ ⟨a.1 + t, by omega⟩ by change a.1 ≤ a.1 + t; omega)
          have hle2 : (P.base ⟨a.1 + t, by omega⟩).1 ≤ (P.base ⟨a.1 + t + 1, by omega⟩).1 :=
            P.mono (show (⟨a.1 + t, by omega⟩ : Fin d) ≤ ⟨a.1 + t + 1, by omega⟩ by
              change a.1 + t ≤ a.1 + t + 1; omega)
          have hmid : (P.base a).1 = (P.base ⟨a.1 + t, by omega⟩).1 := by omega
          have hstep : P.base ⟨a.1 + t, by omega⟩ = P.base ⟨a.1 + t + 1, by omega⟩ :=
            Fin.ext (by omega)
          have hlt_perm := P.tie (a.1 + t) (by omega) hstep
          have hih := ih (by omega) hmid
          omega
      have hab' : a.1 ≤ b.1 := hab
      have hperm_le : (P.perm.symm b).1 ≤ (P.perm.symm a).1 := by
        have hbd : a.1 + (b.1 - a.1) < d := by have := b.2; omega
        have hb_eq : (⟨a.1 + (b.1 - a.1), hbd⟩ : Fin d) = b := Fin.ext (by simp; omega)
        have h := htie_chain (b.1 - a.1) hbd (by rw [hb_eq]; exact heq)
        simpa [hb_eq] using h
      split_ifs <;> omega⟩

/-- The `(d + 1)`-element vertex set of a Kuhn simplex `P`. -/
def kuhnSet {d N : ℕ} (P : KuhnPair d N) : Finset (KuhnVertex d N) :=
  Finset.univ.image (kuhnVert P)

lemma coordSum_kuhnVert {d N : ℕ} (P : KuhnPair d N) (k : Fin (d + 1)) :
    coordSum (kuhnVert P k) = (∑ j : Fin d, (P.base j).1) + k.1 := by
  unfold coordSum kuhnVert
  dsimp
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_boole]
  have hbij : (Finset.univ.filter (fun j : Fin d => (P.perm.symm j).1 < k.1)).card =
      (Finset.univ.filter (fun r : Fin d => r.1 < k.1)).card := by
    refine Finset.card_bij (fun j _ => P.perm.symm j) ?_ ?_ ?_
    · intro j hj; simpa using hj
    · intro j₁ _ j₂ _ h; exact P.perm.symm.injective h
    · intro r hr
      refine ⟨P.perm r, ?_, P.perm.symm_apply_apply r⟩
      simpa using hr
  rw [hbij]
  have hfin : (Finset.univ.filter (fun r : Fin d => r.1 < k.1)).card = k.1 := by
    have hbij2 : (Finset.univ.filter (fun r : Fin d => r.1 < k.1)).card =
        (Finset.range k.1).card := by
      refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
    rw [hbij2, Finset.card_range]
  simpa using hfin

lemma kuhnVert_injective {d N : ℕ} (P : KuhnPair d N) : Function.Injective (kuhnVert P) := by
  intro k₁ k₂ h
  have hs := congrArg coordSum h
  rw [coordSum_kuhnVert, coordSum_kuhnVert] at hs
  exact Fin.ext (by omega)

lemma card_kuhnSet {d N : ℕ} (P : KuhnPair d N) : (kuhnSet P).card = d + 1 := by
  rw [kuhnSet, Finset.card_image_of_injective _ (kuhnVert_injective P),
    Finset.card_univ, Fintype.card_fin]

lemma kuhnVert_succ_sub {d N : ℕ} (P : KuhnPair d N) (r : Fin d) (j : Fin d) :
    ((kuhnVert P r.succ).1 j).1 =
      ((kuhnVert P r.castSucc).1 j).1 + if j = P.perm r then 1 else 0 := by
  simp only [kuhnVert, Fin.val_succ, Fin.val_castSucc]
  by_cases hj : j = P.perm r
  · subst hj
    simp
  · have hne : P.perm.symm j ≠ r := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
    have hval : (P.perm.symm j).1 ≠ r.1 := fun h => hne (Fin.ext h)
    simp only [hj, ↓reduceIte, add_zero]
    split_ifs <;> omega

lemma kuhnSet_injective {d N : ℕ} : Function.Injective (@kuhnSet d N) := by
  intro P₁ P₂ hset
  have hmem0 : kuhnVert P₁ 0 ∈ kuhnSet P₂ :=
    hset ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rcases Finset.mem_image.mp hmem0 with ⟨k₀, _, hk₀⟩
  have hmem0' : kuhnVert P₂ 0 ∈ kuhnSet P₁ :=
    hset.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rcases Finset.mem_image.mp hmem0' with ⟨k₀', _, hk₀'⟩
  have hs1 := congrArg coordSum hk₀
  have hs2 := congrArg coordSum hk₀'
  rw [coordSum_kuhnVert, coordSum_kuhnVert] at hs1 hs2
  have hbase_sum : (∑ j : Fin d, (P₁.base j).1) = (∑ j : Fin d, (P₂.base j).1) := by
    simp only [Fin.val_zero, add_zero] at hs1 hs2
    omega
  have hall : ∀ k : Fin (d + 1), kuhnVert P₁ k = kuhnVert P₂ k := by
    intro k
    have hm : kuhnVert P₁ k ∈ kuhnSet P₂ :=
      hset ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rcases Finset.mem_image.mp hm with ⟨k', _, hk'⟩
    have hs := congrArg coordSum hk'
    rw [coordSum_kuhnVert, coordSum_kuhnVert, hbase_sum] at hs
    have hkk' : k' = k := Fin.ext (by omega)
    exact hk'.symm.trans (congrArg (kuhnVert P₂) hkk')
  apply KuhnPair.ext
  · funext j
    apply Fin.ext
    have h0 := congrArg (fun v : KuhnVertex d N => (v.1 j).1) (hall 0)
    simpa [kuhnVert] using h0
  · ext j
    have h1 := kuhnVert_succ_sub P₁ j (P₁.perm j)
    have h2 := kuhnVert_succ_sub P₂ j (P₁.perm j)
    rw [hall j.succ, hall j.castSucc] at h1
    simp only [↓reduceIte] at h1
    split_ifs at h2 with h
    · exact congrArg Fin.val h
    · omega

/-- Cyclic left shift `0 ↦ 1 ↦ ... ↦ d ↦ 0` on `Fin (d + 1)`. -/
def rotLeft (d : ℕ) : Equiv.Perm (Fin (d + 1)) where
  toFun i := if h : i.1 < d then ⟨i.1 + 1, by omega⟩ else ⟨0, by omega⟩
  invFun i := if h : 0 < i.1 then ⟨i.1 - 1, by omega⟩ else ⟨d, by omega⟩
  left_inv i := by
    ext
    have hi := i.2
    by_cases h : i.1 < d
    · simp only [h, ↓reduceDIte, Nat.zero_lt_succ, Fin.val_mk]
      omega
    · simp only [h, ↓reduceDIte, Nat.lt_irrefl, Fin.val_mk]
      omega
  right_inv i := by
    ext
    have hi := i.2
    by_cases h : 0 < i.1
    · have hlt : i.1 - 1 < d := by omega
      simp only [h, hlt, ↓reduceDIte, Fin.val_mk]
      omega
    · simp only [h, ↓reduceDIte, Nat.lt_irrefl, Fin.val_mk]
      omega

private lemma rotLeft_apply_val {d : ℕ} (i : Fin (d + 1)) :
    (rotLeft d i).1 = if i.1 < d then i.1 + 1 else 0 := by
  unfold rotLeft
  by_cases h : i.1 < d
  · simp [h]
  · simp [h]

private lemma rotLeft_symm_apply_val {d : ℕ} (i : Fin (d + 1)) :
    ((rotLeft d).symm i).1 = if 0 < i.1 then i.1 - 1 else d := by
  change (if h : 0 < i.1 then (⟨i.1 - 1, by have := i.2; omega⟩ : Fin (d + 1))
    else ⟨d, by omega⟩).1 = _
  by_cases h : 0 < i.1
  · simp only [h, ↓reduceDIte, ↓reduceIte]
  · simp only [h, ↓reduceDIte, ↓reduceIte]

private lemma kuhnShiftUp_lt {d N : ℕ} (P : KuhnPair (d + 1) N)
    (hnb : ¬ ((P.perm 0).1 = d ∧ (P.base (P.perm 0)).1 + 1 = N)) :
    (P.base (P.perm 0)).1 + 1 < N := by
  set p := P.perm 0
  by_contra hge
  have hltN : (P.base p).1 < N := (P.base p).2
  have hEqN : (P.base p).1 + 1 = N := by omega
  have hp_lt_d : p.1 < d := by
    have := p.2
    by_contra hpge
    exact hnb ⟨by omega, hEqN⟩
  have hle : (P.base p).1 ≤ (P.base ⟨p.1 + 1, by omega⟩).1 :=
    P.mono (show p ≤ ⟨p.1 + 1, by omega⟩ by change p.1 ≤ p.1 + 1; omega)
  have hltN2 := (P.base ⟨p.1 + 1, by omega⟩).2
  have hp_mk : (⟨p.1, by omega⟩ : Fin (d + 1)) = p := Fin.ext rfl
  have hbase_eq : P.base ⟨p.1, by omega⟩ = P.base ⟨p.1 + 1, by omega⟩ := by
    rw [hp_mk]; exact Fin.ext (by omega)
  have htie := P.tie p.1 (by omega) hbase_eq
  rw [hp_mk] at htie
  have hpsym : P.perm.symm p = 0 := P.perm.symm_apply_apply 0
  rw [hpsym] at htie
  simp at htie

private def kuhnShiftUp {d N : ℕ} (P : KuhnPair (d + 1) N)
    (hnb : ¬ ((P.perm 0).1 = d ∧ (P.base (P.perm 0)).1 + 1 = N)) : KuhnPair (d + 1) N :=
  let p := P.perm 0
  let a' : Fin (d + 1) → Fin N := Function.update P.base p ⟨(P.base p).1 + 1, kuhnShiftUp_lt P hnb⟩
  let π' : Equiv.Perm (Fin (d + 1)) := P.perm * rotLeft d
  { base := a'
    perm := π'
    mono := by
      intro x y hxy
      change (a' x).1 ≤ (a' y).1
      by_cases hxp : x = p
      · subst hxp
        by_cases hyp : y = p
        · subst hyp; exact le_rfl
        · have hlt : p.1 < y.1 := lt_of_le_of_ne hxy (fun h => hyp (Fin.ext h.symm))
          have hy2 := y.2
          have hp_lt_d : p.1 < d := by omega
          have hle1 : (P.base p).1 ≤ (P.base ⟨p.1 + 1, by omega⟩).1 :=
            P.mono (show p ≤ ⟨p.1 + 1, by omega⟩ by change p.1 ≤ p.1 + 1; omega)
          have hne : (P.base p).1 ≠ (P.base ⟨p.1 + 1, by omega⟩).1 := by
            intro hEq
            have hp_mk : (⟨p.1, by omega⟩ : Fin (d + 1)) = p := Fin.ext rfl
            have htie := P.tie p.1 (by omega) (by rw [hp_mk]; exact Fin.ext hEq)
            rw [hp_mk] at htie
            have hpsym : P.perm.symm p = 0 := P.perm.symm_apply_apply 0
            rw [hpsym] at htie
            simp at htie
          have hle2 : (P.base ⟨p.1 + 1, by omega⟩).1 ≤ (P.base y).1 :=
            P.mono (show (⟨p.1 + 1, by omega⟩ : Fin (d + 1)) ≤ y by change p.1 + 1 ≤ y.1; omega)
          simp only [a', Function.update_self, Function.update_of_ne hyp]
          omega
      · by_cases hyp : y = p
        · subst hyp
          have hle : (P.base x).1 ≤ (P.base p).1 := P.mono hxy
          simp only [a', Function.update_self, Function.update_of_ne hxp]
          omega
        · simp only [a', Function.update_of_ne hxp, Function.update_of_ne hyp]
          exact P.mono hxy
    tie := by
      intro i hi hEq
      have hsym_eval : ∀ x : Fin (d + 1),
          (π'.symm x).1 = if x = p then d else (P.perm.symm x).1 - 1 := by
        intro x
        change ((rotLeft d).symm (P.perm.symm x)).1 = _
        rw [rotLeft_symm_apply_val]
        by_cases hxp : x = p
        · subst hxp
          have hs : P.perm.symm p = 0 := P.perm.symm_apply_apply 0
          simp [hs]
        · have hne0 : (P.perm.symm x).1 ≠ 0 := by
            intro h0
            exact hxp (P.perm.symm_apply_eq.mp (Fin.ext h0))
          have hpos : 0 < (P.perm.symm x).1 := by omega
          simp [hxp, hpos]
      rw [hsym_eval, hsym_eval]
      by_cases hip : (⟨i, by omega⟩ : Fin (d + 1)) = p
      · have hi1p : (⟨i + 1, hi⟩ : Fin (d + 1)) ≠ p := by
          intro h
          have := congrArg Fin.val (hip.trans h.symm)
          dsimp at this
          omega
        simp only [hip, hi1p, ↓reduceIte]
        have hlt := (P.perm.symm ⟨i + 1, hi⟩).2
        have hne0 : (P.perm.symm ⟨i + 1, hi⟩).1 ≠ 0 := by
          intro h0
          exact hi1p (P.perm.symm_apply_eq.mp (Fin.ext h0))
        omega
      · by_cases hi1p : (⟨i + 1, hi⟩ : Fin (d + 1)) = p
        · exfalso
          have hEqv := congrArg Fin.val hEq
          simp only [a', Function.update_of_ne hip, hi1p, Function.update_self] at hEqv
          have hle : (P.base ⟨i, by omega⟩).1 ≤ (P.base p).1 :=
            P.mono (show (⟨i, by omega⟩ : Fin (d + 1)) ≤ p by
              rw [← hi1p]; change i ≤ i + 1; omega)
          omega
        · simp only [hip, hi1p, ↓reduceIte]
          simp only [a', Function.update_of_ne hip, Function.update_of_ne hi1p] at hEq
          have htie := P.tie i hi hEq
          have hne0 : (P.perm.symm ⟨i + 1, hi⟩).1 ≠ 0 := by
            intro h0
            exact hi1p (P.perm.symm_apply_eq.mp (Fin.ext h0))
          omega }

private lemma kuhnShiftDown_pos {d N : ℕ} (P : KuhnPair (d + 1) N)
    (hnb : ¬ ((P.perm (Fin.last d)).1 = 0 ∧ (P.base (P.perm (Fin.last d))).1 = 0)) :
    0 < (P.base (P.perm (Fin.last d))).1 := by
  set q := P.perm (Fin.last d)
  by_contra h0
  have hq0 : (P.base q).1 = 0 := by omega
  have hq_gt : 0 < q.1 := by
    by_contra hle0
    exact hnb ⟨by omega, hq0⟩
  have hq2 := q.2
  have hqeq : (⟨q.1 - 1 + 1, by omega⟩ : Fin (d + 1)) = q := Fin.ext (by simp; omega)
  have hle : (P.base ⟨q.1 - 1, by omega⟩).1 ≤ (P.base q).1 :=
    P.mono (show (⟨q.1 - 1, by omega⟩ : Fin (d + 1)) ≤ q by change q.1 - 1 ≤ q.1; omega)
  have hbase_eq : P.base ⟨q.1 - 1, by omega⟩ = P.base ⟨q.1 - 1 + 1, by omega⟩ := by
    rw [hqeq]; exact Fin.ext (by omega)
  have htie := P.tie (q.1 - 1) (by omega) hbase_eq
  rw [hqeq] at htie
  have hqsym : P.perm.symm q = Fin.last d := P.perm.symm_apply_apply (Fin.last d)
  rw [hqsym] at htie
  have hlt := (P.perm.symm ⟨q.1 - 1, by omega⟩).2
  simp at htie
  omega

private def kuhnShiftDown {d N : ℕ} (P : KuhnPair (d + 1) N)
    (hnb : ¬ ((P.perm (Fin.last d)).1 = 0 ∧ (P.base (P.perm (Fin.last d))).1 = 0)) :
    KuhnPair (d + 1) N :=
  let q := P.perm (Fin.last d)
  let a' : Fin (d + 1) → Fin N := Function.update P.base q
    ⟨(P.base q).1 - 1, by have := (P.base q).2; omega⟩
  let π' : Equiv.Perm (Fin (d + 1)) := P.perm * (rotLeft d).symm
  { base := a'
    perm := π'
    mono := by
      intro x y hxy
      change (a' x).1 ≤ (a' y).1
      by_cases hxq : x = q
      · subst hxq
        by_cases hyq : y = q
        · subst hyq; exact le_rfl
        · have hle : (P.base q).1 ≤ (P.base y).1 := P.mono hxy
          simp only [a', Function.update_self, Function.update_of_ne hyq]
          omega
      · by_cases hyq : y = q
        · subst hyq
          have hlt : x.1 < q.1 := lt_of_le_of_ne hxy (fun h => hxq (Fin.ext h))
          have hq2 := q.2
          have hqeq : (⟨q.1 - 1 + 1, by omega⟩ : Fin (d + 1)) = q := Fin.ext (by simp; omega)
          have hle1 : (P.base x).1 ≤ (P.base ⟨q.1 - 1, by omega⟩).1 :=
            P.mono (show x ≤ ⟨q.1 - 1, by omega⟩ by change x.1 ≤ q.1 - 1; omega)
          have hle2 : (P.base ⟨q.1 - 1, by omega⟩).1 ≤ (P.base q).1 :=
            P.mono (show (⟨q.1 - 1, by omega⟩ : Fin (d + 1)) ≤ q by change q.1 - 1 ≤ q.1; omega)
          have hne : (P.base ⟨q.1 - 1, by omega⟩).1 ≠ (P.base q).1 := by
            intro hEq
            have htie := P.tie (q.1 - 1) (by omega) (by rw [hqeq]; exact Fin.ext hEq)
            rw [hqeq] at htie
            have hqsym : P.perm.symm q = Fin.last d := P.perm.symm_apply_apply (Fin.last d)
            rw [hqsym] at htie
            have := (P.perm.symm ⟨q.1 - 1, by omega⟩).2
            simp at htie
            omega
          simp only [a', Function.update_self, Function.update_of_ne hxq]
          omega
        · simp only [a', Function.update_of_ne hxq, Function.update_of_ne hyq]
          exact P.mono hxy
    tie := by
      intro i hi hEq
      have hsym_eval : ∀ x : Fin (d + 1),
          (π'.symm x).1 = if x = q then 0 else (P.perm.symm x).1 + 1 := by
        intro x
        change (rotLeft d (P.perm.symm x)).1 = _
        rw [rotLeft_apply_val]
        by_cases hxq : x = q
        · subst hxq
          have hs : P.perm.symm q = Fin.last d := P.perm.symm_apply_apply (Fin.last d)
          simp [hs]
        · have hned : (P.perm.symm x).1 ≠ d := by
            intro hd
            exact hxq (P.perm.symm_apply_eq.mp (Fin.ext (by simpa using hd)))
          have hlt : (P.perm.symm x).1 < d := by have := (P.perm.symm x).2; omega
          simp [hxq, hlt]
      rw [hsym_eval, hsym_eval]
      by_cases hi1q : (⟨i + 1, hi⟩ : Fin (d + 1)) = q
      · have hiq : (⟨i, by omega⟩ : Fin (d + 1)) ≠ q := by
          intro h
          have := congrArg Fin.val (hi1q.trans h.symm)
          dsimp at this
          omega
        simp only [hi1q, hiq, ↓reduceIte]
        omega
      · by_cases hiq : (⟨i, by omega⟩ : Fin (d + 1)) = q
        · exfalso
          have hEqv := congrArg Fin.val hEq
          simp only [a', hiq, Function.update_self, Function.update_of_ne hi1q] at hEqv
          have hle : (P.base q).1 ≤ (P.base ⟨i + 1, hi⟩).1 :=
            P.mono (show q ≤ ⟨i + 1, hi⟩ by rw [← hiq]; change i ≤ i + 1; omega)
          have hpos : 0 < (P.base q).1 := kuhnShiftDown_pos P hnb
          change (P.base q).1 - 1 = (P.base ⟨i + 1, hi⟩).1 at hEqv
          omega
        · simp only [hi1q, hiq, ↓reduceIte]
          simp only [a', Function.update_of_ne hiq, Function.update_of_ne hi1q] at hEq
          have htie := P.tie i hi hEq
          omega }

private def kuhnSwap {d N : ℕ} (P : KuhnPair (d + 1) N) (k : Fin (d + 2))
    (hk0 : k.1 ≠ 0) (hkd : k.1 ≠ d + 1)
    (hnb : ¬ ((P.perm ⟨k.1 - 1, by have := k.2; omega⟩).1 =
        (P.perm ⟨k.1, by have := k.2; omega⟩).1 + 1 ∧
        P.base (P.perm ⟨k.1, by have := k.2; omega⟩) =
        P.base (P.perm ⟨k.1 - 1, by have := k.2; omega⟩))) :
    KuhnPair (d + 1) N :=
  let r₁ : Fin (d + 1) := ⟨k.1 - 1, by have := k.2; omega⟩
  let r₂ : Fin (d + 1) := ⟨k.1, by have := k.2; omega⟩
  let π' : Equiv.Perm (Fin (d + 1)) := P.perm * Equiv.swap r₁ r₂
  { base := P.base
    perm := π'
    mono := P.mono
    tie := by
      intro i hi hEq
      have htie := P.tie i hi hEq
      change (Equiv.swap r₁ r₂ (P.perm.symm ⟨i + 1, hi⟩)).1 <
        (Equiv.swap r₁ r₂ (P.perm.symm ⟨i, by omega⟩)).1
      set a := P.perm.symm ⟨i + 1, hi⟩
      set b := P.perm.symm ⟨i, by omega⟩
      have hab : a.1 < b.1 := htie
      have hr : r₁.1 + 1 = r₂.1 := by dsimp [r₁, r₂]; omega
      by_cases ha1 : a = r₁
      · by_cases hb2 : b = r₂
        · exfalso
          apply hnb
          have hp_eq : P.perm r₁ = ⟨i + 1, hi⟩ := by rw [← ha1]; exact P.perm.apply_symm_apply _
          have hq_eq : P.perm r₂ = ⟨i, by omega⟩ := by rw [← hb2]; exact P.perm.apply_symm_apply _
          exact ⟨by rw [hp_eq, hq_eq], by rw [hp_eq, hq_eq]; exact hEq⟩
        · have hb1 : b ≠ r₁ := by intro h; rw [ha1, h] at hab; exact lt_irrefl _ hab
          rw [ha1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
          have hne : b.1 ≠ r₂.1 := fun h => hb2 (Fin.ext h)
          have ha1v : a.1 = r₁.1 := congrArg Fin.val ha1
          omega
      · by_cases ha2 : a = r₂
        · have ha2v : a.1 = r₂.1 := congrArg Fin.val ha2
          have hb1 : b ≠ r₁ := by intro h; have := congrArg Fin.val h; omega
          have hb2 : b ≠ r₂ := by intro h; rw [ha2, h] at hab; exact lt_irrefl _ hab
          rw [ha2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
          by_cases hb1 : b = r₁
          · have hb1v : b.1 = r₁.1 := congrArg Fin.val hb1
            rw [hb1, Equiv.swap_apply_left]
            omega
          · by_cases hb2 : b = r₂
            · have hb2v : b.1 = r₂.1 := congrArg Fin.val hb2
              have hne : a.1 ≠ r₁.1 := fun h => ha1 (Fin.ext h)
              rw [hb2, Equiv.swap_apply_right]
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2]
              exact hab }

/-- Exact 3-case adjacency involution on `K(d + 1, N)`: returns `some P'` for the unique adjacent
Kuhn simplex across the facet opposite `v^(k)`, or `none` iff that facet lies on a boundary face
`{z_i = 0}`. -/
def kuhnNeighbor {d N : ℕ} (P : KuhnPair (d + 1) N) (k : Fin (d + 2)) :
    Option (KuhnPair (d + 1) N) :=
  if hk0 : k.1 = 0 then
    if hbd : (P.perm 0).1 = d ∧ (P.base (P.perm 0)).1 + 1 = N then
      none
    else
      some (kuhnShiftUp P hbd)
  else if hkd : k.1 = d + 1 then
    if hbd : (P.perm (Fin.last d)).1 = 0 ∧ (P.base (P.perm (Fin.last d))).1 = 0 then
      none
    else
      some (kuhnShiftDown P hbd)
  else
    if hbd : (P.perm ⟨k.1 - 1, by have := k.2; omega⟩).1 =
        (P.perm ⟨k.1, by have := k.2; omega⟩).1 + 1 ∧
        P.base (P.perm ⟨k.1, by have := k.2; omega⟩) =
        P.base (P.perm ⟨k.1 - 1, by have := k.2; omega⟩) then
      none
    else
      some (kuhnSwap P k hk0 hkd hbd)

private lemma kuhnNeighbor_none_boundary {d N : ℕ} (P : KuhnPair (d + 1) N) (k : Fin (d + 2))
    (hnone : kuhnNeighbor P k = none) :
    ∃ i : Fin (d + 2), (∀ r : Fin (d + 2), r ≠ k → baryCoord (kuhnVert P r) i = 0) ∧
      (i = Fin.last (d + 1) ↔
        k = 0 ∧ P.perm 0 = Fin.last d ∧ (P.base (Fin.last d)).1 + 1 = N) := by
  unfold kuhnNeighbor at hnone
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceDIte] at hnone
    by_cases hbd : (P.perm 0).1 = d ∧ (P.base (P.perm 0)).1 + 1 = N
    · refine ⟨Fin.last (d + 1), ?_, ?_⟩
      · intro r hr
        have hrpos : 0 < r.1 := by
          have : r.1 ≠ 0 := fun h => hr (Fin.ext (by omega))
          omega
        have hp_last : P.perm 0 = Fin.last d := Fin.ext hbd.1
        have hsym : P.perm.symm (Fin.last d) = 0 := by
          rw [← hp_last]; exact P.perm.symm_apply_apply 0
        have hval : ((kuhnVert P r).1 (Fin.last d)).1 = N := by
          simp only [kuhnVert, hsym, Fin.val_zero, hrpos, ↓reduceIte]
          rw [← hp_last]
          exact hbd.2
        simp only [baryCoord, Fin.val_last, prefExt]
        have h1 : ¬ (d + 1 + 1 = 0) := by omega
        have h2 : ¬ (d + 1 + 1 ≤ d + 1) := by omega
        have h3 : ¬ (d + 1 = 0) := by omega
        have h4 : d + 1 ≤ d + 1 := le_rfl
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        have hfin : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp)
        rw [hfin, hval]
        omega
      · refine ⟨fun _ => ⟨Fin.ext hk0, Fin.ext hbd.1, ?_⟩, fun _ => rfl⟩
        have hp_last : P.perm 0 = Fin.last d := Fin.ext hbd.1
        rw [← hp_last]
        exact hbd.2
    · simp only [hbd, ↓reduceDIte] at hnone
      cases hnone
  · simp only [hk0, ↓reduceDIte] at hnone
    by_cases hkd : k.1 = d + 1
    · simp only [hkd, ↓reduceDIte] at hnone
      by_cases hbd : (P.perm (Fin.last d)).1 = 0 ∧ (P.base (P.perm (Fin.last d))).1 = 0
      · refine ⟨0, ?_, ?_⟩
        · intro r hr
          have hrlt : r.1 < d + 1 := by
            have := r.2
            have : r.1 ≠ d + 1 := fun h => hr (Fin.ext (by omega))
            omega
          have hq0 : P.perm (Fin.last d) = 0 := Fin.ext hbd.1
          have hsym : P.perm.symm 0 = Fin.last d := by
            rw [← hq0]; exact P.perm.symm_apply_apply (Fin.last d)
          have hval : ((kuhnVert P r).1 0).1 = 0 := by
            simp only [kuhnVert, hsym, Fin.val_last]
            have hnot : ¬ (d < r.1) := by omega
            simp only [hnot, ↓reduceIte, add_zero]
            rw [← hq0]
            exact hbd.2
          simp only [baryCoord, Fin.val_zero, zero_add, prefExt]
          have h1 : ¬ (1 = 0) := by omega
          have h2 : 1 ≤ d + 1 := by omega
          simp only [h1, h2, ↓reduceDIte, Nat.sub_zero]
          have h0f : (⟨1 - 1, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext rfl
          rw [h0f]
          exact hval
        · constructor
          · intro h0
            have hval := congrArg Fin.val h0
            rw [Fin.val_zero, Fin.val_last] at hval
            omega
          · rintro ⟨hkz, _, _⟩
            have hval := congrArg Fin.val hkz
            rw [Fin.val_zero] at hval
            omega
      · simp only [hbd, ↓reduceDIte] at hnone
        cases hnone
    · simp only [hkd, ↓reduceDIte] at hnone
      set r₁ : Fin (d + 1) := ⟨k.1 - 1, by have := k.2; omega⟩
      set r₂ : Fin (d + 1) := ⟨k.1, by have := k.2; omega⟩
      set p := P.perm r₁
      set q := P.perm r₂
      by_cases hbd : p.1 = q.1 + 1 ∧ P.base q = P.base p
      · refine ⟨⟨p.1, by have := p.2; omega⟩, ?_, ?_⟩
        · intro r hr
          have hne : r.1 ≠ k.1 := fun h => hr (Fin.ext h)
          have hiff : r₁.1 < r.1 ↔ r₂.1 < r.1 := by dsimp [r₁, r₂]; omega
          have hsym_p : P.perm.symm p = r₁ := P.perm.symm_apply_apply _
          have hsym_q : P.perm.symm q = r₂ := P.perm.symm_apply_apply _
          simp only [baryCoord, prefExt]
          have h1 : ¬ (p.1 + 1 = 0) := by omega
          have h2 : p.1 + 1 ≤ d + 1 := by have := p.2; omega
          have h3 : ¬ (p.1 = 0) := by omega
          have h4 : p.1 ≤ d + 1 := by have := p.2; omega
          simp only [h1, h2, h3, h4, ↓reduceDIte]
          have hfp : (⟨p.1 + 1 - 1, by omega⟩ : Fin (d + 1)) = p := Fin.ext (by simp)
          have hfq : (⟨p.1 - 1, by omega⟩ : Fin (d + 1)) = q := Fin.ext (by simp; omega)
          rw [hfp, hfq]
          simp only [kuhnVert, hsym_p, hsym_q, hbd.2, hiff]
          omega
        · constructor
          · intro hlast
            have hval := congrArg Fin.val hlast
            rw [Fin.val_last] at hval
            have := p.2
            dsimp at hval
            omega
          · rintro ⟨hkz, _, _⟩
            have hval := congrArg Fin.val hkz
            rw [Fin.val_zero] at hval
            omega
      · dsimp only [p, q, r₁, r₂] at hbd
        simp only [hbd, ↓reduceDIte] at hnone
        cases hnone

private lemma kuhnNeighbor_some_props {d N : ℕ} (P P' : KuhnPair (d + 1) N) (k : Fin (d + 2))
    (hsome : kuhnNeighbor P k = some P') :
    P' ≠ P ∧ (kuhnSet P).erase (kuhnVert P k) ⊆ kuhnSet P' := by
  unfold kuhnNeighbor at hsome
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceDIte] at hsome
    by_cases hbd : (P.perm 0).1 = d ∧ (P.base (P.perm 0)).1 + 1 = N
    · simp only [hbd, and_self, ↓reduceDIte] at hsome; cases hsome
    · simp only [hbd, ↓reduceDIte, Option.some.injEq] at hsome
      subst hsome
      refine ⟨?_, ?_⟩
      · intro hEq
        have hb := congrArg (fun Q : KuhnPair (d + 1) N => (Q.base (P.perm 0)).1) hEq
        simp only [kuhnShiftUp, Function.update_self] at hb
        omega
      · intro v hv
        rcases Finset.mem_erase.mp hv with ⟨hvk, hvm⟩
        rcases Finset.mem_image.mp hvm with ⟨r, _, rfl⟩
        have hrpos : 0 < r.1 := by
          have : r ≠ k := fun h => hvk (congrArg (kuhnVert P) h)
          have : r.1 ≠ 0 := fun h => this (Fin.ext (by omega))
          omega
        refine Finset.mem_image.mpr ⟨⟨r.1 - 1, by have := r.2; omega⟩, Finset.mem_univ _, ?_⟩
        ext j
        change ((kuhnVert (kuhnShiftUp P hbd) ⟨r.1 - 1, by have := r.2; omega⟩).1 j).1 =
          ((kuhnVert P r).1 j).1
        simp only [kuhnVert, kuhnShiftUp]
        by_cases hjp : j = P.perm 0
        · subst hjp
          have hsym1 : ((P.perm * rotLeft d).symm (P.perm 0)).1 = d := by
            change ((rotLeft d).symm (P.perm.symm (P.perm 0))).1 = d
            rw [P.perm.symm_apply_apply, rotLeft_symm_apply_val]
            simp
          have hsym2 : (P.perm.symm (P.perm 0)).1 = 0 := by
            rw [P.perm.symm_apply_apply]; rfl
          have hr2 := r.2
          have hnot : ¬ (d < r.1 - 1) := by omega
          simp only [hsym1, hsym2, Function.update_self, hrpos, hnot, ↓reduceIte]
        · have hne0 : (P.perm.symm j).1 ≠ 0 := by
            intro h0; exact hjp (P.perm.symm_apply_eq.mp (Fin.ext h0))
          have hpos : 0 < (P.perm.symm j).1 := by omega
          have hsym1 : ((P.perm * rotLeft d).symm j).1 = (P.perm.symm j).1 - 1 := by
            change ((rotLeft d).symm (P.perm.symm j)).1 = _
            rw [rotLeft_symm_apply_val]
            simp [hpos]
          have hiff : (P.perm.symm j).1 - 1 < r.1 - 1 ↔ (P.perm.symm j).1 < r.1 := by omega
          simp only [hsym1, Function.update_of_ne hjp, hiff]
  · simp only [hk0, ↓reduceDIte] at hsome
    by_cases hkd : k.1 = d + 1
    · simp only [hkd, ↓reduceDIte] at hsome
      by_cases hbd : (P.perm (Fin.last d)).1 = 0 ∧ (P.base (P.perm (Fin.last d))).1 = 0
      · simp only [hbd, and_self, ↓reduceDIte] at hsome; cases hsome
      · simp only [hbd, ↓reduceDIte, Option.some.injEq] at hsome
        subst hsome
        have hqpos := kuhnShiftDown_pos P hbd
        refine ⟨?_, ?_⟩
        · intro hEq
          have hb := congrArg (fun Q : KuhnPair (d + 1) N => (Q.base (P.perm (Fin.last d))).1) hEq
          simp only [kuhnShiftDown, Function.update_self] at hb
          omega
        · intro v hv
          rcases Finset.mem_erase.mp hv with ⟨hvk, hvm⟩
          rcases Finset.mem_image.mp hvm with ⟨r, _, rfl⟩
          have hrlt : r.1 < d + 1 := by
            have := r.2
            have : r ≠ k := fun h => hvk (congrArg (kuhnVert P) h)
            have : r.1 ≠ d + 1 := fun h => this (Fin.ext (by omega))
            omega
          refine Finset.mem_image.mpr ⟨⟨r.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩
          ext j
          change ((kuhnVert (kuhnShiftDown P hbd) ⟨r.1 + 1, by omega⟩).1 j).1 =
            ((kuhnVert P r).1 j).1
          simp only [kuhnVert, kuhnShiftDown]
          by_cases hjq : j = P.perm (Fin.last d)
          · subst hjq
            have hsym1 : ((P.perm * (rotLeft d).symm).symm (P.perm (Fin.last d))).1 = 0 := by
              change (rotLeft d (P.perm.symm (P.perm (Fin.last d)))).1 = 0
              rw [P.perm.symm_apply_apply, rotLeft_apply_val]
              simp
            have hsym2 : (P.perm.symm (P.perm (Fin.last d))).1 = d := by
              rw [P.perm.symm_apply_apply]; simp
            have hnot : ¬ (d < r.1) := by omega
            have hpos : 0 < r.1 + 1 := by omega
            simp only [hsym1, hsym2, Function.update_self, hpos, hnot, ↓reduceIte]
            omega
          · have hned : (P.perm.symm j).1 ≠ d := by
              intro hd; exact hjq (P.perm.symm_apply_eq.mp (Fin.ext (by simpa using hd)))
            have hlt : (P.perm.symm j).1 < d := by have := (P.perm.symm j).2; omega
            have hsym1 : ((P.perm * (rotLeft d).symm).symm j).1 = (P.perm.symm j).1 + 1 := by
              change (rotLeft d (P.perm.symm j)).1 = _
              rw [rotLeft_apply_val]
              simp [hlt]
            have hiff : (P.perm.symm j).1 + 1 < r.1 + 1 ↔ (P.perm.symm j).1 < r.1 := by omega
            simp only [hsym1, Function.update_of_ne hjq, hiff]
    · simp only [hkd, ↓reduceDIte] at hsome
      set r₁ : Fin (d + 1) := ⟨k.1 - 1, by have := k.2; omega⟩
      set r₂ : Fin (d + 1) := ⟨k.1, by have := k.2; omega⟩
      by_cases hbd : (P.perm ⟨k.1 - 1, by have := k.2; omega⟩).1 =
          (P.perm ⟨k.1, by have := k.2; omega⟩).1 + 1 ∧
          P.base (P.perm ⟨k.1, by have := k.2; omega⟩) =
          P.base (P.perm ⟨k.1 - 1, by have := k.2; omega⟩)
      · simp only [hbd, and_self, ↓reduceDIte] at hsome; cases hsome
      · simp only [hbd, ↓reduceDIte, Option.some.injEq] at hsome
        subst hsome
        refine ⟨?_, ?_⟩
        · intro hEq
          have hp := congrArg (fun Q : KuhnPair (d + 1) N => Q.perm r₁) hEq
          change P.perm (Equiv.swap r₁ r₂ r₁) = P.perm r₁ at hp
          rw [Equiv.swap_apply_left] at hp
          have hne : r₂ ≠ r₁ := fun h => by
            have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega
          exact hne (P.perm.injective hp)
        · intro v hv
          rcases Finset.mem_erase.mp hv with ⟨hvk, hvm⟩
          rcases Finset.mem_image.mp hvm with ⟨r, _, rfl⟩
          have hrk : r.1 ≠ k.1 := fun h => hvk (congrArg (kuhnVert P) (Fin.ext h))
          refine Finset.mem_image.mpr ⟨r, Finset.mem_univ _, ?_⟩
          ext j
          change ((kuhnVert (kuhnSwap P k hk0 hkd hbd) r).1 j).1 = ((kuhnVert P r).1 j).1
          have hbase : (kuhnSwap P k hk0 hkd hbd).base j = P.base j := rfl
          have hiff : ((kuhnSwap P k hk0 hkd hbd).perm.symm j).1 < r.1 ↔
              (P.perm.symm j).1 < r.1 := by
            change (Equiv.swap r₁ r₂ (P.perm.symm j)).1 < r.1 ↔ (P.perm.symm j).1 < r.1
            by_cases h1 : P.perm.symm j = r₁
            · rw [h1, Equiv.swap_apply_left]; dsimp [r₁, r₂]; omega
            · by_cases h2 : P.perm.symm j = r₂
              · rw [h2, Equiv.swap_apply_right]; dsimp [r₁, r₂]; omega
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          simp only [kuhnVert, hbase, hiff]

private lemma perm_eq_of_eq_on_ne {α : Type*}
    (π₁ π₂ : Equiv.Perm α) (x₀ : α) (h : ∀ x, x ≠ x₀ → π₁ x = π₂ x) : π₁ = π₂ := by
  classical
  ext x
  by_cases hx : x = x₀
  · subst hx
    by_contra hne
    set y := π₁.symm (π₂ x)
    have h1 : π₁ y = π₂ x := π₁.apply_symm_apply _
    have hyx : y ≠ x := fun hy => hne ((congrArg π₁ hy.symm).trans h1)
    have hy := h y hyx
    rw [h1] at hy
    exact hyx (π₂.injective hy.symm)
  · exact h x hx

private lemma kuhn_unique_other_simplex {d N : ℕ} (P P₂ : KuhnPair (d + 1) N) (k : Fin (d + 2))
    (hsub : (kuhnSet P).erase (kuhnVert P k) ⊆ kuhnSet P₂) :
    P₂ = P ∨ kuhnNeighbor P k = some P₂ := by
  have hmem_k : kuhnVert P k ∈ kuhnSet P := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hcard_er : ((kuhnSet P).erase (kuhnVert P k)).card = d + 1 := by
    rw [Finset.card_erase_of_mem hmem_k, card_kuhnSet]
    omega
  have hcard_diff : (kuhnSet P₂ \ (kuhnSet P).erase (kuhnVert P k)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, card_kuhnSet, hcard_er]
    omega
  rcases Finset.card_eq_one.mp hcard_diff with ⟨v₂, hv₂⟩
  have hv₂_mem : v₂ ∈ kuhnSet P₂ :=
    (Finset.mem_sdiff.mp (hv₂ ▸ Finset.mem_singleton_self v₂)).1
  rcases Finset.mem_image.mp hv₂_mem with ⟨k₂, _, rfl⟩
  have hfacet_eq : (kuhnSet P).erase (kuhnVert P k) = (kuhnSet P₂).erase (kuhnVert P₂ k₂) := by
    ext x
    constructor
    · intro hx
      refine Finset.mem_erase.mpr ⟨?_, hsub hx⟩
      intro hxeq
      have hnot : kuhnVert P₂ k₂ ∉ (kuhnSet P).erase (kuhnVert P k) :=
        (Finset.mem_sdiff.mp (hv₂ ▸ Finset.mem_singleton_self _)).2
      exact hnot (hxeq ▸ hx)
    · intro hx
      rcases Finset.mem_erase.mp hx with ⟨hxk₂, hxP₂⟩
      by_contra hxnot
      have : x ∈ kuhnSet P₂ \ (kuhnSet P).erase (kuhnVert P k) :=
        Finset.mem_sdiff.mpr ⟨hxP₂, hxnot⟩
      rw [hv₂, Finset.mem_singleton] at this
      exact hxk₂ this
  let s₁ : ℕ := ∑ j : Fin (d + 1), (P.base j).1
  let s₂ : ℕ := ∑ j : Fin (d + 1), (P₂.base j).1
  have himg_sum : ∀ (Q : KuhnPair (d + 1) N) (m : Fin (d + 2)) (x : ℕ),
      x ∈ ((kuhnSet Q).erase (kuhnVert Q m)).image coordSum ↔
        (∑ j : Fin (d + 1), (Q.base j).1) ≤ x ∧
        x ≤ (∑ j : Fin (d + 1), (Q.base j).1) + (d + 1) ∧
        x ≠ (∑ j : Fin (d + 1), (Q.base j).1) + m.1 := by
    intro Q m x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      rcases Finset.mem_erase.mp hv with ⟨hvm, hvQ⟩
      rcases Finset.mem_image.mp hvQ with ⟨r, _, rfl⟩
      rw [coordSum_kuhnVert]
      have hr : r.1 ≤ d + 1 := by have := r.2; omega
      have hne : r.1 ≠ m.1 := fun h => hvm (congrArg (kuhnVert Q) (Fin.ext h))
      omega
    · rintro ⟨hlo, hhi, hne⟩
      let r : Fin (d + 2) := ⟨x - ∑ j : Fin (d + 1), (Q.base j).1, by omega⟩
      refine Finset.mem_image.mpr ⟨kuhnVert Q r, ?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        intro hEq
        have := congrArg Fin.val (kuhnVert_injective Q hEq)
        dsimp [r] at this
        omega
      · rw [coordSum_kuhnVert]; dsimp [r]; omega
  have hsum_iff : ∀ x : ℕ,
      (s₁ ≤ x ∧ x ≤ s₁ + (d + 1) ∧ x ≠ s₁ + k.1) ↔
        (s₂ ≤ x ∧ x ≤ s₂ + (d + 1) ∧ x ≠ s₂ + k₂.1) := by
    intro x
    rw [← himg_sum P k x, hfacet_eq, himg_sum P₂ k₂ x]
  have hvert_eq : ∀ (r₁ r₂ : Fin (d + 2)), r₁ ≠ k → r₂ ≠ k₂ →
      s₁ + r₁.1 = s₂ + r₂.1 → kuhnVert P r₁ = kuhnVert P₂ r₂ := by
    intro r₁ r₂ hr₁ hr₂ hseq
    have hm1 : kuhnVert P r₁ ∈ (kuhnSet P₂).erase (kuhnVert P₂ k₂) := by
      rw [← hfacet_eq]
      exact Finset.mem_erase.mpr ⟨fun h => hr₁ (kuhnVert_injective P h),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    rcases Finset.mem_image.mp (Finset.mem_erase.mp hm1).2 with ⟨r', _, hr'⟩
    have hs := congrArg coordSum hr'
    rw [coordSum_kuhnVert, coordSum_kuhnVert] at hs
    have : r' = r₂ := Fin.ext (by omega)
    exact hr'.symm.trans (congrArg (kuhnVert P₂) this)
  by_cases hk0 : k.1 = 0
  · have hnot_s1 : ¬ (s₂ ≤ s₁ ∧ s₁ ≤ s₂ + (d + 1) ∧ s₁ ≠ s₂ + k₂.1) := by
      rw [← hsum_iff]; omega
    have hmem_lo : s₂ ≤ s₁ + 1 ∧ s₁ + 1 ≤ s₂ + (d + 1) ∧ s₁ + 1 ≠ s₂ + k₂.1 :=
      (hsum_iff (s₁ + 1)).mp (by omega)
    have hmem_hi : s₂ ≤ s₁ + (d + 1) ∧ s₁ + (d + 1) ≤ s₂ + (d + 1) ∧
        s₁ + (d + 1) ≠ s₂ + k₂.1 :=
      (hsum_iff (s₁ + (d + 1))).mp (by omega)
    have hnot_hi : ¬ (s₂ ≤ s₁ + d + 2 ∧ s₁ + d + 2 ≤ s₂ + (d + 1) ∧
        s₁ + d + 2 ≠ s₂ + k₂.1) := by
      rw [← hsum_iff]; omega
    have hk2le : k₂.1 ≤ d + 1 := by have := k₂.2; omega
    have hcases : (s₂ = s₁ ∧ k₂.1 = 0) ∨ (s₂ = s₁ + 1 ∧ k₂.1 = d + 1) := by
      by_cases hs2eq : s₂ = s₁
      · left; exact ⟨hs2eq, by omega⟩
      · right; omega
    rcases hcases with ⟨hs2, hk2⟩ | ⟨hs2, hk2⟩
    · left
      have hv_all : ∀ r : Fin (d + 1), kuhnVert P₂ r.succ = kuhnVert P r.succ := fun r =>
        (hvert_eq r.succ r.succ
          (fun h => by have := congrArg Fin.val h; simp at this; omega)
          (fun h => by have := congrArg Fin.val h; simp at this; omega)
          (by simp [hs2])).symm
      have hperm_eq : P₂.perm = P.perm := by
        apply perm_eq_of_eq_on_ne P₂.perm P.perm 0
        intro r hr0
        have hrpos : 0 < r.1 := by
          have : r.1 ≠ 0 := fun h => hr0 (Fin.ext h)
          omega
        let r' : Fin d := ⟨r.1 - 1, by have := r.2; omega⟩
        have hreq : r = r'.succ := Fin.ext (by simp [r']; omega)
        rw [hreq]
        have h1 := kuhnVert_succ_sub P₂ r'.succ (P.perm r'.succ)
        have h2 := kuhnVert_succ_sub P r'.succ (P.perm r'.succ)
        have hcs : r'.succ.castSucc = r'.castSucc.succ := by ext; simp
        rw [hv_all r'.succ, hcs, hv_all r'.castSucc, ← hcs] at h1
        simp only [↓reduceIte] at h2
        split_ifs at h1 with h
        · exact h.symm
        · omega
      apply KuhnPair.ext
      · funext j
        apply Fin.ext
        have h1 := congrArg (fun v : KuhnVertex (d + 1) N => (v.1 j).1) (hv_all 0)
        simp only [kuhnVert, hperm_eq] at h1
        omega
      · exact hperm_eq
    · right
      have hv_all : ∀ r : Fin (d + 1), kuhnVert P₂ r.castSucc = kuhnVert P r.succ := fun r =>
        (hvert_eq r.succ r.castSucc
          (fun h => by have := congrArg Fin.val h; simp at this; omega)
          (fun h => by
            have hval := congrArg Fin.val h
            change r.1 = k₂.1 at hval
            have := r.2
            omega)
          (by simp [Fin.val_castSucc, hs2]; omega)).symm
      set p := P.perm 0
      have h0p := congrArg (fun v : KuhnVertex (d + 1) N => (v.1 p).1) (hv_all 0)
      have hsym_p : P.perm.symm p = 0 := P.perm.symm_apply_apply 0
      simp only [kuhnVert, hsym_p, Fin.val_zero, Fin.val_castSucc, Fin.val_succ,
        Nat.not_lt_zero, Nat.zero_lt_succ, ↓reduceIte, add_zero] at h0p
      have hnbdry : ¬ ((P.perm 0).1 = d ∧ (P.base (P.perm 0)).1 + 1 = N) := by
        rintro ⟨_, hpN⟩
        have := (P₂.base p).2
        change (P.base p).1 + 1 = N at hpN
        omega
      have hperm_eq : P₂.perm = P.perm * rotLeft d := by
        apply perm_eq_of_eq_on_ne P₂.perm (P.perm * rotLeft d) (Fin.last d)
        intro r hrl
        have hrlt : r.1 < d := by
          have := r.2
          have : r.1 ≠ d := fun h => hrl (Fin.ext (by simpa using h))
          omega
        let r' : Fin d := ⟨r.1, hrlt⟩
        have hreq : r = r'.castSucc := Fin.ext rfl
        rw [hreq]
        have hrot : rotLeft d r'.castSucc = r'.succ := by
          ext; rw [rotLeft_apply_val]; simp [r', hrlt]
        change P₂.perm r'.castSucc = P.perm (rotLeft d r'.castSucc)
        rw [hrot]
        have h1 := kuhnVert_succ_sub P₂ r'.castSucc (P.perm r'.succ)
        have h2 := kuhnVert_succ_sub P r'.succ (P.perm r'.succ)
        have hsc : r'.castSucc.succ = r'.succ.castSucc := by ext; simp
        have hcs : r'.succ.castSucc = r'.castSucc.succ := hsc.symm
        rw [hsc, hv_all r'.succ, hv_all r'.castSucc, ← hcs] at h1
        simp only [↓reduceIte] at h2
        split_ifs at h1 with h
        · exact h.symm
        · omega
      unfold kuhnNeighbor
      simp only [hk0, hnbdry, ↓reduceDIte, Option.some.injEq]
      apply KuhnPair.ext
      · funext j
        apply Fin.ext
        have h0 := congrArg (fun v : KuhnVertex (d + 1) N => (v.1 j).1) (hv_all 0)
        simp only [kuhnVert, Fin.val_castSucc, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte,
          add_zero, Fin.val_succ] at h0
        dsimp [kuhnShiftUp]
        by_cases hjp : j = p
        · subst hjp
          rw [Function.update_self]
          exact h0p.symm
        · have hne0 : (P.perm.symm j).1 ≠ 0 := fun h => hjp (P.perm.symm_apply_eq.mp (Fin.ext h))
          have hnot : ¬ ((P.perm.symm j).1 < 1) := by omega
          rw [Function.update_of_ne hjp]
          simp only [hnot, ↓reduceIte, add_zero] at h0
          exact h0.symm
      · exact hperm_eq.symm
  · by_cases hkd : k.1 = d + 1
    · have hmem_lo : s₂ ≤ s₁ ∧ s₁ ≤ s₂ + (d + 1) ∧ s₁ ≠ s₂ + k₂.1 :=
        (hsum_iff s₁).mp (by omega)
      have hmem_hi : s₂ ≤ s₁ + d ∧ s₁ + d ≤ s₂ + (d + 1) ∧ s₁ + d ≠ s₂ + k₂.1 :=
        (hsum_iff (s₁ + d)).mp (by omega)
      have hnot_hi : ¬ (s₂ ≤ s₁ + (d + 1) ∧ s₁ + (d + 1) ≤ s₂ + (d + 1) ∧
          s₁ + (d + 1) ≠ s₂ + k₂.1) := by
        rw [← hsum_iff]; omega
      have hnot_lo : ¬ (s₂ ≤ s₂ ∧ s₂ ≤ s₂ + (d + 1) ∧ s₂ ≠ s₂ + k₂.1) → s₂ ≠ s₁ → k₂.1 = 0 := by
        intro h _; omega
      have hk2le : k₂.1 ≤ d + 1 := by have := k₂.2; omega
      have hcases : (s₂ = s₁ ∧ k₂.1 = d + 1) ∨ (s₂ + 1 = s₁ ∧ k₂.1 = 0) := by
        by_cases hs2eq : s₂ = s₁
        · left; exact ⟨hs2eq, by omega⟩
        · right
          have hnl : ¬ (s₂ ≤ s₂ ∧ s₂ ≤ s₂ + (d + 1) ∧ s₂ ≠ s₂ + k₂.1) := by
            rw [← hsum_iff]; omega
          exact ⟨by omega, hnot_lo hnl hs2eq⟩
      rcases hcases with ⟨hs2, hk2⟩ | ⟨hs2, hk2⟩
      · left
        have hv_all : ∀ r : Fin (d + 1), kuhnVert P₂ r.castSucc = kuhnVert P r.castSucc := fun r =>
          (hvert_eq r.castSucc r.castSucc
            (fun h => by
              have hval := congrArg Fin.val h
              change r.1 = k.1 at hval
              have := r.2
              omega)
            (fun h => by
              have hval := congrArg Fin.val h
              change r.1 = k₂.1 at hval
              have := r.2
              omega)
            (by simp [hs2])).symm
        have hperm_eq : P₂.perm = P.perm := by
          apply perm_eq_of_eq_on_ne P₂.perm P.perm (Fin.last d)
          intro r hrl
          have hrlt : r.1 < d := by
            have := r.2
            have : r.1 ≠ d := fun h => hrl (Fin.ext (by simpa using h))
            omega
          let r' : Fin d := ⟨r.1, hrlt⟩
          have hreq : r = r'.castSucc := Fin.ext rfl
          rw [hreq]
          have h1 := kuhnVert_succ_sub P₂ r'.castSucc (P.perm r'.castSucc)
          have h2 := kuhnVert_succ_sub P r'.castSucc (P.perm r'.castSucc)
          have hsc : r'.castSucc.succ = r'.succ.castSucc := by ext; simp
          rw [hsc, hv_all r'.succ, hv_all r'.castSucc, ← hsc] at h1
          simp only [↓reduceIte] at h2
          split_ifs at h1 with h
          · exact h.symm
          · omega
        apply KuhnPair.ext
        · funext j
          apply Fin.ext
          have h0 := congrArg (fun v : KuhnVertex (d + 1) N => (v.1 j).1) (hv_all 0)
          simpa [kuhnVert] using h0
        · exact hperm_eq
      · right
        have hv_all : ∀ r : Fin (d + 1), kuhnVert P₂ r.succ = kuhnVert P r.castSucc := fun r =>
          (hvert_eq r.castSucc r.succ
            (fun h => by
              have hval := congrArg Fin.val h
              change r.1 = k.1 at hval
              have := r.2
              omega)
            (fun h => by have := congrArg Fin.val h; simp at this; omega)
            (by simp [Fin.val_castSucc]; omega)).symm
        set q := P.perm (Fin.last d)
        have hperm_eq : P₂.perm = P.perm * (rotLeft d).symm := by
          apply perm_eq_of_eq_on_ne P₂.perm (P.perm * (rotLeft d).symm) 0
          intro r hr0
          have hrpos : 0 < r.1 := by
            have : r.1 ≠ 0 := fun h => hr0 (Fin.ext h)
            omega
          let r' : Fin d := ⟨r.1 - 1, by have := r.2; omega⟩
          have hreq : r = r'.succ := Fin.ext (by simp [r']; omega)
          rw [hreq]
          have hrot : (rotLeft d).symm r'.succ = r'.castSucc := by
            ext; rw [rotLeft_symm_apply_val]; simp [r']
          change P₂.perm r'.succ = P.perm ((rotLeft d).symm r'.succ)
          rw [hrot]
          have h1 := kuhnVert_succ_sub P₂ r'.succ (P.perm r'.castSucc)
          have h2 := kuhnVert_succ_sub P r'.castSucc (P.perm r'.castSucc)
          have hcs : r'.succ.castSucc = r'.castSucc.succ := by ext; simp
          rw [hv_all r'.succ, hcs, hv_all r'.castSucc] at h1
          simp only [↓reduceIte] at h2
          split_ifs at h1 with h
          · exact h.symm
          · omega
        have hsym2_q : P₂.perm.symm q = 0 := by
          rw [hperm_eq]
          change rotLeft d (P.perm.symm q) = 0
          have hs : P.perm.symm q = Fin.last d := P.perm.symm_apply_apply (Fin.last d)
          ext; rw [hs, rotLeft_apply_val]; simp
        have h0q := congrArg (fun v : KuhnVertex (d + 1) N => (v.1 q).1) (hv_all 0)
        simp only [kuhnVert, hsym2_q, Fin.val_zero, Fin.val_castSucc, Fin.val_succ,
          Nat.zero_lt_succ, ↓reduceIte, Nat.not_lt_zero, add_zero] at h0q
        have hnbdry : ¬ ((P.perm (Fin.last d)).1 = 0 ∧ (P.base (P.perm (Fin.last d))).1 = 0) := by
          rintro ⟨_, hbq0⟩
          change (P.base q).1 = 0 at hbq0
          omega
        unfold kuhnNeighbor
        simp only [hk0, ↓reduceDIte]
        simp only [hkd, hnbdry, ↓reduceDIte, Option.some.injEq]
        apply KuhnPair.ext
        · funext j
          apply Fin.ext
          have h0 := congrArg (fun v : KuhnVertex (d + 1) N => (v.1 j).1) (hv_all 0)
          simp only [kuhnVert, Fin.val_castSucc, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte,
            add_zero, Fin.val_succ] at h0
          dsimp [kuhnShiftDown]
          by_cases hjq : j = q
          · subst hjq
            rw [Function.update_self]
            change (P.base q).1 - 1 = (P₂.base q).1
            omega
          · have hsym2_ne : (P₂.perm.symm j).1 ≠ 0 := by
              intro h0'
              apply hjq
              have hj_eq : j = P₂.perm 0 := P₂.perm.symm_apply_eq.mp (Fin.ext h0')
              rw [hj_eq, hperm_eq]
              change P.perm ((rotLeft d).symm 0) = q
              have hrot : (rotLeft d).symm 0 = Fin.last d := by ext; simp [rotLeft]
              rw [hrot]
            have hnot : ¬ ((P₂.perm.symm j).1 < 1) := by omega
            rw [Function.update_of_ne hjq]
            simp only [hnot, ↓reduceIte, add_zero] at h0
            exact h0.symm
        · exact hperm_eq.symm
    · have hkpos : 0 < k.1 := by omega
      have hklt : k.1 < d + 1 := by have := k.2; omega
      have hmem0 : s₂ ≤ s₁ ∧ s₁ ≤ s₂ + (d + 1) ∧ s₁ ≠ s₂ + k₂.1 :=
        (hsum_iff s₁).mp (by omega)
      have hmemd : s₂ ≤ s₁ + (d + 1) ∧ s₁ + (d + 1) ≤ s₂ + (d + 1) ∧
          s₁ + (d + 1) ≠ s₂ + k₂.1 :=
        (hsum_iff (s₁ + (d + 1))).mp (by omega)
      have hs2 : s₂ = s₁ := by omega
      have hnotk : ¬ (s₂ ≤ s₁ + k.1 ∧ s₁ + k.1 ≤ s₂ + (d + 1) ∧ s₁ + k.1 ≠ s₂ + k₂.1) := by
        rw [← hsum_iff]; omega
      have hk2 : k₂ = k := Fin.ext (by omega)
      have hv_all : ∀ r : Fin (d + 2), r ≠ k → kuhnVert P₂ r = kuhnVert P r := fun r hr =>
        (hvert_eq r r hr (hk2 ▸ hr) (by rw [hs2])).symm
      have hbase_eq : P₂.base = P.base := by
        funext j
        apply Fin.ext
        have h0 := congrArg (fun v : KuhnVertex (d + 1) N => (v.1 j).1)
          (hv_all 0 (fun h => by have := congrArg Fin.val h; simp at this; omega))
        simpa [kuhnVert] using h0
      let r₁ : Fin (d + 1) := ⟨k.1 - 1, by omega⟩
      let r₂ : Fin (d + 1) := ⟨k.1, by omega⟩
      have hperm_other : ∀ r : Fin (d + 1), r ≠ r₁ → r ≠ r₂ → P₂.perm r = P.perm r := by
        intro r hr1 hr2
        have h1 := kuhnVert_succ_sub P₂ r (P.perm r)
        have h2 := kuhnVert_succ_sub P r (P.perm r)
        have hne_s : r.succ ≠ k := fun h => hr1 (Fin.ext (by
          have := congrArg Fin.val h; dsimp [r₁] at *; omega))
        have hne_c : r.castSucc ≠ k := fun h => hr2 (Fin.ext (by
          have := congrArg Fin.val h; dsimp [r₂] at *; omega))
        rw [hv_all r.succ hne_s, hv_all r.castSucc hne_c] at h1
        simp only [↓reduceIte] at h2
        split_ifs at h1 with h
        · exact h.symm
        · omega
      have hmem_pair : ∀ r : Fin (d + 1), r = r₁ ∨ r = r₂ →
          P₂.perm r = P.perm r₁ ∨ P₂.perm r = P.perm r₂ := by
        intro r _
        set y := P.perm.symm (P₂.perm r)
        have hpy : P.perm y = P₂.perm r := P.perm.apply_symm_apply _
        by_cases hy1 : y = r₁
        · left; rw [← hy1, hpy]
        · by_cases hy2 : y = r₂
          · right; rw [← hy2, hpy]
          · exfalso
            have h := hperm_other y hy1 hy2
            rw [hpy] at h
            have hry := P₂.perm.injective h
            rcases ‹r = r₁ ∨ r = r₂› with rfl | rfl
            · exact hy1 hry
            · exact hy2 hry
      rcases hmem_pair r₁ (Or.inl rfl) with hsame | hswap
      · left
        have hperm_eq : P₂.perm = P.perm := by
          apply perm_eq_of_eq_on_ne P₂.perm P.perm r₂
          intro r hr2
          by_cases hr1 : r = r₁
          · rw [hr1, hsame]
          · exact hperm_other r hr1 hr2
        exact KuhnPair.ext hbase_eq hperm_eq
      · right
        have hperm_eq : P₂.perm = P.perm * Equiv.swap r₁ r₂ := by
          apply perm_eq_of_eq_on_ne P₂.perm (P.perm * Equiv.swap r₁ r₂) r₂
          intro r hr2
          by_cases hr1 : r = r₁
          · rw [hr1]; simp [hswap]
          · change P₂.perm r = P.perm (Equiv.swap r₁ r₂ r)
            rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2, hperm_other r hr1 hr2]
        have hperm_r2 : P₂.perm r₂ = P.perm r₁ := by rw [hperm_eq]; simp
        set p := P.perm r₁
        set q := P.perm r₂
        have hnbdry : ¬ ((P.perm ⟨k.1 - 1, by have := k.2; omega⟩).1 =
            (P.perm ⟨k.1, by have := k.2; omega⟩).1 + 1 ∧
            P.base (P.perm ⟨k.1, by have := k.2; omega⟩) =
            P.base (P.perm ⟨k.1 - 1, by have := k.2; omega⟩)) := by
          rintro ⟨hpq, hbpq⟩
          change p.1 = q.1 + 1 at hpq
          change P.base q = P.base p at hbpq
          have hp2 := p.2
          have hqeq : (⟨q.1, by omega⟩ : Fin (d + 1)) = q := Fin.ext rfl
          have hpeq : (⟨q.1 + 1, by omega⟩ : Fin (d + 1)) = p := Fin.ext hpq.symm
          have htie2 := P₂.tie q.1 (by omega) (by rw [hqeq, hpeq, hbase_eq]; exact hbpq)
          rw [hpeq, hqeq] at htie2
          have hs1' : P₂.perm.symm p = r₂ := by
            rw [← hperm_r2]; exact P₂.perm.symm_apply_apply r₂
          have hs2' : P₂.perm.symm q = r₁ := by
            rw [← hswap]; exact P₂.perm.symm_apply_apply r₁
          rw [hs1', hs2'] at htie2
          dsimp [r₁, r₂] at htie2
          omega
        unfold kuhnNeighbor
        simp only [hk0, hkd, hnbdry, ↓reduceDIte, Option.some.injEq]
        exact KuhnPair.ext hbase_eq.symm hperm_eq.symm

/-- **Lemma A1.2 (`kuhn_three_case_involution`)**: For every valid Kuhn `(d + 1)`-simplex `P` and
every `k : Fin (d + 2)`, either `kuhnNeighbor P k = none` (in which case `P` is the unique Kuhn
simplex containing the facet `τ = kuhnSet P \ {v^(k)}`, and `τ` lies on a boundary face
`{z_i = 0}`), or `kuhnNeighbor P k = some P'` with `P' ≠ P` and the Kuhn simplices containing `τ`
are precisely `{P, P'}`. -/
theorem kuhn_three_case_involution {d N : ℕ} (P : KuhnPair (d + 1) N) (k : Fin (d + 2)) :
    let τ := (kuhnSet P).erase (kuhnVert P k)
    match kuhnNeighbor P k with
    | none =>
        (∀ P₂ : KuhnPair (d + 1) N, τ ⊆ kuhnSet P₂ → P₂ = P) ∧
        (∃ i : Fin (d + 2), ∀ v ∈ τ, baryCoord v i = 0)
    | some P' =>
        P' ≠ P ∧ τ ⊆ kuhnSet P' ∧
        (∀ P₂ : KuhnPair (d + 1) N, τ ⊆ kuhnSet P₂ → P₂ = P ∨ P₂ = P') := by
  dsimp only
  cases h : kuhnNeighbor P k with
  | none =>
    refine ⟨fun P₂ hsub => ?_, ?_⟩
    · rcases kuhn_unique_other_simplex P P₂ k hsub with rfl | hbad
      · rfl
      · rw [h] at hbad; cases hbad
    · rcases kuhnNeighbor_none_boundary P k h with ⟨i, hi, _⟩
      refine ⟨i, fun v hv => ?_⟩
      rcases Finset.mem_erase.mp hv with ⟨hvk, hvm⟩
      rcases Finset.mem_image.mp hvm with ⟨r, _, rfl⟩
      exact hi r (fun hr => hvk (congrArg (kuhnVert P) hr))
  | some P' =>
    rcases kuhnNeighbor_some_props P P' k h with ⟨hne, hsub'⟩
    refine ⟨hne, hsub', fun P₂ hsub => ?_⟩
    rcases kuhn_unique_other_simplex P P₂ k hsub with rfl | hsome
    · exact Or.inl rfl
    · rw [h] at hsome
      exact Or.inr (Option.some.inj hsome).symm

/-- The simplicial pseudomanifold structure on `K(d + 1, N)`. -/
noncomputable def kuhnPseudomanifold (d N : ℕ) :
    SimplicialPseudomanifold (KuhnVertex (d + 1) N) (d + 1) where
  simplices := Finset.univ.image (@kuhnSet (d + 1) N)
  boundary :=
    (Finset.univ.filter (fun pk : KuhnPair (d + 1) N × Fin (d + 2) =>
      kuhnNeighbor pk.1 pk.2 = none)).image
      (fun pk => (kuhnSet pk.1).erase (kuhnVert pk.1 pk.2))
  card_simplex := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨P, _, rfl⟩
    exact card_kuhnSet P
  card_boundary := by
    intro τ hτ
    rcases Finset.mem_image.mp hτ with ⟨⟨P, k⟩, _, rfl⟩
    have hm : kuhnVert P k ∈ kuhnSet P := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [Finset.card_erase_of_mem hm, card_kuhnSet]
    omega
  parity := by
    intro τ hτ
    set S := (Finset.univ.image (@kuhnSet (d + 1) N)).filter (fun σ => τ ⊆ σ)
    by_cases hex : ∃ P : KuhnPair (d + 1) N, τ ⊆ kuhnSet P
    · rcases hex with ⟨P, hsub⟩
      have hcard_diff : (kuhnSet P \ τ).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, card_kuhnSet, hτ]
        omega
      rcases Finset.card_eq_one.mp hcard_diff with ⟨v, hv⟩
      have hvP : v ∈ kuhnSet P := (Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self v)).1
      rcases Finset.mem_image.mp hvP with ⟨k, _, rfl⟩
      have hτeq : τ = (kuhnSet P).erase (kuhnVert P k) := by
        ext x
        constructor
        · intro hx
          refine Finset.mem_erase.mpr ⟨?_, hsub hx⟩
          intro hxeq
          have hnot : kuhnVert P k ∉ τ :=
            (Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self _)).2
          exact hnot (hxeq ▸ hx)
        · intro hx
          rcases Finset.mem_erase.mp hx with ⟨hxk, hxP⟩
          by_contra hxτ
          have : x ∈ kuhnSet P \ τ := Finset.mem_sdiff.mpr ⟨hxP, hxτ⟩
          rw [hv, Finset.mem_singleton] at this
          exact hxk this
      have hinv := kuhn_three_case_involution P k
      cases hnb : kuhnNeighbor P k with
      | none =>
        rw [hnb] at hinv
        have hS : S = {kuhnSet P} := by
          ext σ
          simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨P₂, rfl⟩, hsub₂⟩
            rw [hτeq] at hsub₂
            exact congrArg kuhnSet (hinv.1 P₂ hsub₂)
          · rintro rfl
            exact ⟨⟨P, rfl⟩, hsub⟩
        have hmem_b : τ ∈ (Finset.univ.filter (fun pk : KuhnPair (d + 1) N × Fin (d + 2) =>
            kuhnNeighbor pk.1 pk.2 = none)).image
            (fun pk => (kuhnSet pk.1).erase (kuhnVert pk.1 pk.2)) :=
          Finset.mem_image.mpr ⟨(P, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnb⟩, hτeq.symm⟩
        rw [hS, Finset.card_singleton]
        simp only [hmem_b, ↓reduceIte]
      | some P' =>
        rw [hnb] at hinv
        have hS : S = {kuhnSet P, kuhnSet P'} := by
          ext σ
          simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨P₂, rfl⟩, hsub₂⟩
            rw [hτeq] at hsub₂
            rcases hinv.2.2 P₂ hsub₂ with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨⟨P, rfl⟩, hsub⟩
            · exact ⟨⟨P', rfl⟩, hτeq ▸ hinv.2.1⟩
        have hne_set : kuhnSet P ≠ kuhnSet P' := fun h => hinv.1 (kuhnSet_injective h).symm
        have hnot_b : τ ∉ (Finset.univ.filter (fun pk : KuhnPair (d + 1) N × Fin (d + 2) =>
            kuhnNeighbor pk.1 pk.2 = none)).image
            (fun pk => (kuhnSet pk.1).erase (kuhnVert pk.1 pk.2)) := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨⟨P₀, k₀⟩, hfilt, hEq⟩
          have hnone0 : kuhnNeighbor P₀ k₀ = none := (Finset.mem_filter.mp hfilt).2
          have hinv0 := kuhn_three_case_involution P₀ k₀
          rw [hnone0] at hinv0
          have h1 : P = P₀ := hinv0.1 P (hEq.symm ▸ hsub)
          have h2 : P' = P₀ := hinv0.1 P' (hEq.symm ▸ hτeq ▸ hinv.2.1)
          exact hinv.1 (h2.trans h1.symm)
        rw [hS, Finset.card_pair hne_set]
        simp only [hnot_b, ↓reduceIte]
    · have hS : S = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ hσ hsub
        rcases Finset.mem_image.mp hσ with ⟨P, _, rfl⟩
        exact hex ⟨P, hsub⟩
      have hnot_b : τ ∉ (Finset.univ.filter (fun pk : KuhnPair (d + 1) N × Fin (d + 2) =>
          kuhnNeighbor pk.1 pk.2 = none)).image
          (fun pk => (kuhnSet pk.1).erase (kuhnVert pk.1 pk.2)) := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨⟨P, k⟩, _, hEq⟩
        exact hex ⟨P, hEq ▸ Finset.erase_subset _ _⟩
      rw [hS, Finset.card_empty]
      simp only [hnot_b, ↓reduceIte]

/-- Lift a `d`-dimensional Kuhn vertex to the `{z_{d+1} = 0}` boundary face of `K(d + 1, N)` by
appending `N`. -/
def liftKuhnVertex {d N : ℕ} (u : KuhnVertex d N) : KuhnVertex (d + 1) N :=
  ⟨Fin.snoc u.1 (Fin.last N), by
    intro a b hab
    by_cases hbd : b.1 < d
    · have had : a.1 < d := lt_of_le_of_lt hab hbd
      have ha : a = (⟨a.1, had⟩ : Fin d).castSucc := Fin.ext rfl
      have hb : b = (⟨b.1, hbd⟩ : Fin d).castSucc := Fin.ext rfl
      rw [ha, hb, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact u.2 (show (⟨a.1, had⟩ : Fin d) ≤ ⟨b.1, hbd⟩ by exact hab)
    · have hb : b = Fin.last d := Fin.ext (by have := b.2; simp; omega)
      rw [hb, Fin.snoc_last]
      exact Fin.le_last _⟩

private lemma liftKuhnVertex_injective {d N : ℕ} : Function.Injective (@liftKuhnVertex d N) := by
  intro u v h
  ext j
  have := congrArg (fun w : KuhnVertex (d + 1) N => (w.1 j.castSucc).1) h
  simpa [liftKuhnVertex] using this

private lemma baryCoord_lift_castSucc {d N : ℕ} (u : KuhnVertex d N) (i : Fin (d + 1)) :
    baryCoord (liftKuhnVertex u) i.castSucc = baryCoord u i := by
  have hpref : ∀ k : ℕ, k ≤ d + 1 → prefExt (liftKuhnVertex u) k = prefExt u k := by
    intro k hk
    unfold prefExt
    by_cases h0 : k = 0
    · simp only [h0, ↓reduceDIte]
    · simp only [h0, hk, ↓reduceDIte]
      by_cases hkd : k ≤ d
      · simp only [hkd, ↓reduceDIte]
        have hcast : (⟨k - 1, by omega⟩ : Fin (d + 1)) = (⟨k - 1, by omega⟩ : Fin d).castSucc :=
          Fin.ext rfl
        rw [hcast]
        simp only [liftKuhnVertex, Fin.snoc_castSucc]
      · simp only [hkd, ↓reduceDIte]
        have hlast : (⟨k - 1, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp; omega)
        rw [hlast]
        simp only [liftKuhnVertex, Fin.snoc_last, Fin.val_last]
  simp only [baryCoord, Fin.val_castSucc]
  rw [hpref (i.1 + 1) (by omega), hpref i.1 (by omega)]

private lemma baryCoord_lift_last {d N : ℕ} (u : KuhnVertex d N) :
    baryCoord (liftKuhnVertex u) (Fin.last (d + 1)) = 0 := by
  simp only [baryCoord, Fin.val_last, prefExt]
  have h1 : ¬ (d + 1 + 1 = 0) := by omega
  have h2 : ¬ (d + 1 + 1 ≤ d + 1) := by omega
  have h3 : ¬ (d + 1 = 0) := by omega
  have h4 : d + 1 ≤ d + 1 := le_rfl
  simp only [h1, h2, h3, h4, ↓reduceDIte]
  have hlast : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp)
  rw [hlast]
  simp only [liftKuhnVertex, Fin.snoc_last, Fin.val_last, Nat.sub_self]

/-- Lift a permutation `π` on `Fin d` to `Fin (d + 1)` sending `0 ↦ last d` and
`r.succ ↦ (π r).castSucc`. -/
private def liftPerm {d : ℕ} (π : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun := Fin.cases (Fin.last d) (fun r => (π r).castSucc)
  invFun := Fin.lastCases 0 (fun j => (π.symm j).succ)
  left_inv := Fin.cases (by simp) (fun r => by simp)
  right_inv := Fin.lastCases (by simp) (fun j => by simp)

/-- Lift a `d`-dimensional Kuhn simplex `P'` to the unique `(d + 1)`-dimensional boundary simplex
whose `k = 0` facet equals `liftKuhnVertex '' kuhnSet P'`. -/
private def liftKuhnPair {d N : ℕ} (hN : 0 < N) (P' : KuhnPair d N) : KuhnPair (d + 1) N where
  base := Fin.snoc (α := fun _ => Fin N) P'.base ⟨N - 1, by omega⟩
  perm := liftPerm P'.perm
  mono := by
    intro a b hab
    by_cases hbd : b.1 < d
    · have had : a.1 < d := lt_of_le_of_lt hab hbd
      have ha : a = (⟨a.1, had⟩ : Fin d).castSucc := Fin.ext rfl
      have hb : b = (⟨b.1, hbd⟩ : Fin d).castSucc := Fin.ext rfl
      rw [ha, hb, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact P'.mono (show (⟨a.1, had⟩ : Fin d) ≤ ⟨b.1, hbd⟩ by exact hab)
    · have hb : b = Fin.last d := Fin.ext (by have := b.2; simp; omega)
      rw [hb, Fin.snoc_last]
      change (Fin.snoc (α := fun _ => Fin N) P'.base ⟨N - 1, by omega⟩ a).1 ≤ N - 1
      by_cases had : a.1 < d
      · have ha : a = (⟨a.1, had⟩ : Fin d).castSucc := Fin.ext rfl
        rw [ha, Fin.snoc_castSucc]
        have := (P'.base ⟨a.1, had⟩).2; omega
      · have ha : a = Fin.last d := Fin.ext (by have := a.2; simp; omega)
        rw [ha, Fin.snoc_last]
  tie := by
    intro i hi hEq
    by_cases hid : i + 1 < d
    · have ha : (⟨i, by omega⟩ : Fin (d + 1)) = (⟨i, by omega⟩ : Fin d).castSucc := Fin.ext rfl
      have hb : (⟨i + 1, hi⟩ : Fin (d + 1)) = (⟨i + 1, hid⟩ : Fin d).castSucc := Fin.ext rfl
      rw [ha, hb, Fin.snoc_castSucc, Fin.snoc_castSucc] at hEq
      have htie := P'.tie i hid hEq
      rw [ha, hb]
      change ((liftPerm P'.perm).symm (⟨i + 1, hid⟩ : Fin d).castSucc).1 <
        ((liftPerm P'.perm).symm (⟨i, by omega⟩ : Fin d).castSucc).1
      simp only [liftPerm, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, Fin.val_succ]
      omega
    · have hid_eq : i + 1 = d := by omega
      have ha : (⟨i, by omega⟩ : Fin (d + 1)) = (⟨i, by omega⟩ : Fin d).castSucc := Fin.ext rfl
      have hb : (⟨i + 1, hi⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp [hid_eq])
      rw [ha, hb]
      change ((liftPerm P'.perm).symm (Fin.last d)).1 <
        ((liftPerm P'.perm).symm (⟨i, by omega⟩ : Fin d).castSucc).1
      simp only [liftPerm, Equiv.coe_fn_symm_mk, Fin.lastCases_last, Fin.lastCases_castSucc,
        Fin.val_zero, Fin.val_succ]
      omega

private lemma liftKuhnPair_facet_eq {d N : ℕ} (hN : 0 < N) (P' : KuhnPair d N) :
    (kuhnSet (liftKuhnPair hN P')).erase (kuhnVert (liftKuhnPair hN P') 0) =
      (kuhnSet P').image liftKuhnVertex := by
  have hvert : ∀ r : Fin (d + 1),
      kuhnVert (liftKuhnPair hN P') r.succ = liftKuhnVertex (kuhnVert P' r) := by
    intro r
    ext j
    change ((kuhnVert (liftKuhnPair hN P') r.succ).1 j).1 =
      ((liftKuhnVertex (kuhnVert P' r)).1 j).1
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [kuhnVert, liftKuhnPair, liftKuhnVertex, Fin.snoc_last, liftPerm,
        Equiv.coe_fn_symm_mk, Fin.lastCases_last, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ,
        ↓reduceIte, Fin.val_last]
      omega
    · simp only [kuhnVert, liftKuhnPair, liftKuhnVertex, Fin.snoc_castSucc, liftPerm,
        Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, Fin.val_succ, Nat.add_lt_add_iff_right]
  ext v
  constructor
  · intro hv
    rcases Finset.mem_erase.mp hv with ⟨hv0, hvm⟩
    rcases Finset.mem_image.mp hvm with ⟨r, _, rfl⟩
    refine Fin.cases (fun h => absurd rfl h) (fun r' _ => ?_) r hv0
    rw [hvert r']
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩
    rw [← hvert r]
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    intro hEq
    have := kuhnVert_injective (liftKuhnPair hN P') hEq
    exact Fin.succ_ne_zero r this

/-- A vertex coloring `c : KuhnVertex d N → Fin (d + 1)` is a Sperner coloring if every vertex
receives a color with strictly positive barycentric coordinate. -/
def IsSpernerColoring {d N : ℕ} (c : KuhnVertex d N → Fin (d + 1)) : Prop :=
  ∀ u : KuhnVertex d N, 0 < baryCoord u (c u)

/-- **Theorem A1.3 (`kuhn_sperner_odd`, All-`d` Finite Sperner's Lemma)**: For every dimension
`d ≥ 0`, every grid resolution `N ≥ 1`, and every Sperner coloring `c` of `K(d, N)`, the number of
panchromatic Kuhn simplices is odd (hence at least one panchromatic simplex exists). -/
theorem kuhn_sperner_odd : ∀ (d : ℕ) {N : ℕ}, 0 < N →
    ∀ (c : KuhnVertex d N → Fin (d + 1)), IsSpernerColoring c →
      (Finset.univ.filter (fun P : KuhnPair d N => IsPanchromatic c (kuhnSet P))).card % 2 = 1
  | 0, N, hN, c, _ => by
    have huniq : ∀ P : KuhnPair 0 N, IsPanchromatic c (kuhnSet P) := by
      intro P
      ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp only [Finset.mem_univ, iff_true, Finset.mem_image]
      refine ⟨kuhnVert P 0, Finset.mem_image_of_mem (kuhnVert P) (Finset.mem_univ 0),
        Fin.eq_zero _⟩
    have hcard : (Finset.univ.filter (fun P : KuhnPair 0 N =>
        IsPanchromatic c (kuhnSet P))).card = 1 := by
      rw [Finset.filter_true_of_mem (fun P _ => huniq P), Finset.card_univ]
      let P₀ : KuhnPair 0 N :=
        { base := Fin.elim0
          perm := 1
          mono := fun a => Fin.elim0 a
          tie := fun _ h => by omega }
      refine Fintype.card_eq_one_iff.mpr ⟨P₀, fun P => ?_⟩
      apply KuhnPair.ext
      · funext j; exact Fin.elim0 j
      · ext j; exact Fin.elim0 j
    rw [hcard]
  | d + 1, N, hN, c, hc => by
    let M := kuhnPseudomanifold d N
    have hpar := pseudomanifold_sperner_parity M c
    have hlhs : (M.simplices.filter (IsPanchromatic c)).card =
        (Finset.univ.filter (fun P : KuhnPair (d + 1) N => IsPanchromatic c (kuhnSet P))).card := by
      symm
      refine Finset.card_bij (fun P _ => kuhnSet P) ?_ ?_ ?_
      · intro P hP
        rw [Finset.mem_filter] at hP ⊢
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ P), hP.2⟩
      · intro P₁ _ P₂ _ h; exact kuhnSet_injective h
      · intro σ hσ
        rw [Finset.mem_filter] at hσ
        rcases Finset.mem_image.mp hσ.1 with ⟨P, _, rfl⟩
        exact ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ P, hσ.2⟩, rfl⟩
    have hclift_ne : ∀ u : KuhnVertex d N, c (liftKuhnVertex u) ≠ Fin.last (d + 1) := by
      intro u hlast
      have hpos := hc (liftKuhnVertex u)
      rw [hlast, baryCoord_lift_last] at hpos
      omega
    let c' : KuhnVertex d N → Fin (d + 1) := fun u =>
      ⟨(c (liftKuhnVertex u)).1, by
        have hlt := (c (liftKuhnVertex u)).2
        have hne : (c (liftKuhnVertex u)).1 ≠ d + 1 := fun h => hclift_ne u (Fin.ext h)
        omega⟩
    have hc'_cast : ∀ u : KuhnVertex d N, (c' u).castSucc = c (liftKuhnVertex u) :=
      fun u => Fin.ext rfl
    have hc'_sperner : IsSpernerColoring c' := by
      intro u
      have hpos := hc (liftKuhnVertex u)
      rw [← hc'_cast u, baryCoord_lift_castSucc] at hpos
      exact hpos
    have hrhs : (M.boundary.filter (IsDoorFacet c)).card =
        (Finset.univ.filter (fun P' : KuhnPair d N => IsPanchromatic c' (kuhnSet P'))).card := by
      symm
      refine Finset.card_bij (fun P' _ => (kuhnSet P').image liftKuhnVertex) ?_ ?_ ?_
      · intro P' hP'
        rw [Finset.mem_filter] at hP' ⊢
        refine ⟨?_, ?_⟩
        · rw [← liftKuhnPair_facet_eq hN P']
          refine Finset.mem_image.mpr ⟨(liftKuhnPair hN P', 0), ?_, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          unfold kuhnNeighbor
          have h0 : (0 : Fin (d + 2)).1 = 0 := rfl
          have hbd : ((liftKuhnPair hN P').perm 0).1 = d ∧
              ((liftKuhnPair hN P').base ((liftKuhnPair hN P').perm 0)).1 + 1 = N := by
            have hp : (liftKuhnPair hN P').perm 0 = Fin.last d := by
              change liftPerm P'.perm 0 = Fin.last d
              simp [liftPerm]
            refine ⟨by rw [hp]; simp, ?_⟩
            rw [hp]
            simp only [liftKuhnPair, Fin.snoc_last]
            omega
          simp only [h0, hbd, and_self, ↓reduceDIte]
        · unfold IsDoorFacet
          ext a
          rw [Finset.image_image]
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨u, _, rfl⟩
            exact hclift_ne u
          · intro ha
            let a' : Fin (d + 1) := ⟨a.1, by
              have hlt := a.2
              have hne : a.1 ≠ d + 1 := fun h => ha (Fin.ext h)
              omega⟩
            have ha'_mem : a' ∈ (kuhnSet P').image c' := by rw [hP'.2]; exact Finset.mem_univ _
            rcases Finset.mem_image.mp ha'_mem with ⟨u, hu, hcu⟩
            refine ⟨u, hu, ?_⟩
            change c (liftKuhnVertex u) = a
            rw [← hc'_cast u, hcu]
            exact Fin.ext rfl
      · intro P₁ _ P₂ _ hEq
        have hset : kuhnSet P₁ = kuhnSet P₂ := by
          ext u
          have : liftKuhnVertex u ∈ (kuhnSet P₁).image liftKuhnVertex ↔
              liftKuhnVertex u ∈ (kuhnSet P₂).image liftKuhnVertex := by rw [hEq]
          simpa [liftKuhnVertex_injective.mem_finset_image] using this
        exact kuhnSet_injective hset
      · intro τ hτ
        rw [Finset.mem_filter] at hτ
        rcases Finset.mem_image.mp hτ.1 with ⟨⟨P, k⟩, hfilt, rfl⟩
        have hnone : kuhnNeighbor P k = none := (Finset.mem_filter.mp hfilt).2
        rcases kuhnNeighbor_none_boundary P k hnone with ⟨i, hi, hi_last⟩
        have hi_eq : i = Fin.last (d + 1) := by
          by_contra hne
          have himem : i ∈ ((kuhnSet P).erase (kuhnVert P k)).image c := by
            rw [hτ.2]
            exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
          rcases Finset.mem_image.mp himem with ⟨v, hv, hcv⟩
          rcases Finset.mem_erase.mp hv with ⟨hvk, hvm⟩
          rcases Finset.mem_image.mp hvm with ⟨r, _, rfl⟩
          have hrk : r ≠ k := fun h => hvk (congrArg (kuhnVert P) h)
          have hzero := hi r hrk
          have hpos := hc (kuhnVert P r)
          rw [hcv] at hpos
          omega
        rcases hi_last.mp hi_eq with ⟨rfl, hp0, hbase_last⟩
        have hp_succ_lt : ∀ r : Fin d, (P.perm r.succ).1 < d := by
          intro r
          have hne : P.perm r.succ ≠ Fin.last d := by
            rw [← hp0]
            intro h
            exact Fin.succ_ne_zero r (P.perm.injective h)
          have hlt := (P.perm r.succ).2
          have : (P.perm r.succ).1 ≠ d := fun h => hne (Fin.ext (by simpa using h))
          omega
        have hsym_cast_pos : ∀ j : Fin d, 0 < (P.perm.symm j.castSucc).1 := by
          intro j
          have hne : P.perm.symm j.castSucc ≠ 0 := by
            intro h
            have hj : j.castSucc = P.perm 0 := P.perm.symm_apply_eq.mp h
            rw [hp0] at hj
            have h1 := congrArg Fin.val hj
            have h2 := j.2
            simp at h1
            omega
          have : (P.perm.symm j.castSucc).1 ≠ 0 := fun h => hne (Fin.ext h)
          omega
        let π' : Equiv.Perm (Fin d) :=
          { toFun := fun r => ⟨(P.perm r.succ).1, hp_succ_lt r⟩
            invFun := fun j => ⟨(P.perm.symm j.castSucc).1 - 1, by
              have := (P.perm.symm j.castSucc).2; have := hsym_cast_pos j; omega⟩
            left_inv := fun r => by
              ext
              dsimp
              have hcast : (⟨(P.perm r.succ).1, hp_succ_lt r⟩ : Fin d).castSucc = P.perm r.succ :=
                Fin.ext rfl
              change (P.perm.symm (⟨(P.perm r.succ).1, hp_succ_lt r⟩ : Fin d).castSucc).1 - 1 = r.1
              rw [hcast, P.perm.symm_apply_apply]
              simp
            right_inv := fun j => by
              ext
              dsimp
              have hpos := hsym_cast_pos j
              have hsucc : (⟨(P.perm.symm j.castSucc).1 - 1, by
                  have := (P.perm.symm j.castSucc).2; omega⟩ : Fin d).succ =
                  P.perm.symm j.castSucc :=
                Fin.ext (by simp; omega)
              change (P.perm (⟨(P.perm.symm j.castSucc).1 - 1, by
                  have := (P.perm.symm j.castSucc).2; omega⟩ : Fin d).succ).1 = j.1
              rw [hsucc, P.perm.apply_symm_apply]
              rfl }
        let P' : KuhnPair d N :=
          { base := fun j => P.base j.castSucc
            perm := π'
            mono := fun a b hab => P.mono (Fin.castSucc_le_castSucc_iff.mpr hab)
            tie := fun i hi hEq => by
              have h1 := hsym_cast_pos ⟨i + 1, hi⟩
              have h2 := hsym_cast_pos ⟨i, by omega⟩
              have hc1 : (⟨i, by omega⟩ : Fin d).castSucc = ⟨i, by omega⟩ := Fin.ext rfl
              have hc2 : (⟨i + 1, hi⟩ : Fin d).castSucc = ⟨i + 1, by omega⟩ := Fin.ext rfl
              have htie := P.tie i (by omega) (by rw [← hc1, ← hc2]; exact hEq)
              rw [← hc1, ← hc2] at htie
              change (P.perm.symm (⟨i + 1, hi⟩ : Fin d).castSucc).1 - 1 <
                (P.perm.symm (⟨i, by omega⟩ : Fin d).castSucc).1 - 1
              omega }
        have hlift_eq : liftKuhnPair hN P' = P := by
          apply KuhnPair.ext
          · funext j
            apply Fin.ext
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · simp only [liftKuhnPair, Fin.snoc_last]; omega
            · simp [liftKuhnPair, P']
          · ext j
            refine Fin.cases ?_ (fun r => ?_) j
            · change (liftPerm π' 0).1 = (P.perm 0).1
              rw [hp0]
              simp [liftPerm]
            · change (liftPerm π' r.succ).1 = (P.perm r.succ).1
              simp [liftPerm, π']
        have hfacet : (kuhnSet P').image liftKuhnVertex = (kuhnSet P).erase (kuhnVert P 0) := by
          rw [← liftKuhnPair_facet_eq hN P', hlift_eq]
        refine ⟨P', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hfacet⟩
        unfold IsPanchromatic
        ext a
        simp only [Finset.mem_univ, iff_true, Finset.mem_image]
        have ha_mem : a.castSucc ∈ ((kuhnSet P).erase (kuhnVert P 0)).image c := by
          rw [hτ.2]
          exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last a, Finset.mem_univ _⟩
        rw [← hfacet, Finset.image_image] at ha_mem
        rcases Finset.mem_image.mp ha_mem with ⟨u, hu, hcu⟩
        refine ⟨u, hu, ?_⟩
        exact Fin.castSucc_injective (d + 1) ((hc'_cast u).trans hcu)
    rw [← hlhs, hpar, hrhs]
    exact kuhn_sperner_odd d hN c' hc'_sperner

end KuhnTriangulation

/-! ## Section 2: Discrete KKM & Double-Mesh Choquet Approximate Kakutani Fixed Point -/

section DiscreteKKMAndKakutani

/-- **Corollary A1.4 (`discrete_kkm`)**: If subsets `A₀, ..., A_d` of the Kuhn grid `K(d, N)`
satisfy the KKM covering condition (every vertex `u` belongs to `A_i` for some `i` with
`z_i(u) > 0`), then there exists a Kuhn simplex `P` meeting every `A_i`. -/
theorem discrete_kkm {d N : ℕ} (hN : 0 < N)
    (A : Fin (d + 1) → Set (KuhnVertex d N))
    (hcover : ∀ u : KuhnVertex d N, ∃ i : Fin (d + 1), 0 < baryCoord u i ∧ u ∈ A i) :
    ∃ P : KuhnPair d N, ∀ i : Fin (d + 1), ∃ u ∈ kuhnSet P, u ∈ A i := by
  classical
  let c : KuhnVertex d N → Fin (d + 1) := fun u => Classical.choose (hcover u)
  have hc : IsSpernerColoring c := fun u => (Classical.choose_spec (hcover u)).1
  have hodd := kuhn_sperner_odd d hN c hc
  have hpos :
      0 < (Finset.univ.filter (fun P : KuhnPair d N => IsPanchromatic c (kuhnSet P))).card := by
    omega
  rcases Finset.card_pos.mp hpos with ⟨P, hP⟩
  have hpan : IsPanchromatic c (kuhnSet P) := (Finset.mem_filter.mp hP).2
  refine ⟨P, fun i => ?_⟩
  have hi : i ∈ (kuhnSet P).image c := by rw [hpan]; exact Finset.mem_univ i
  rcases Finset.mem_image.mp hi with ⟨u, hu, hcu⟩
  exact ⟨u, hu, hcu ▸ (Classical.choose_spec (hcover u)).2⟩

/-- Barycentric simplex embedding of a Kuhn grid vertex into `𝕜^(d + 1)`. -/
def simplexPoint {𝕜 : Type*} [Field 𝕜] {d N : ℕ} (u : KuhnVertex d N) : Fin (d + 1) → 𝕜 :=
  fun i => (baryCoord u i : 𝕜) / (N : 𝕜)

lemma simplexPoint_nonneg {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {d N : ℕ} (u : KuhnVertex d N) (i : Fin (d + 1)) :
    0 ≤ simplexPoint (𝕜 := 𝕜) u i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma sum_simplexPoint {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {d N : ℕ} (hN : 0 < N) (u : KuhnVertex d N) :
    ∑ i : Fin (d + 1), simplexPoint (𝕜 := 𝕜) u i = 1 := by
  unfold simplexPoint
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_baryCoord]
  have hN0 : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact div_self hN0

/-- The `s`-th coarse Kuhn vertex in the exact finite Choquet/Lovász average of a fine vertex
`u' ∈ K(d, K * N)`: coordinate `j` is `((u'_j + s) / K)`. -/
def choquetVert {d N K : ℕ} (u' : KuhnVertex d (K * N)) (s : Fin K) :
    KuhnVertex d N :=
  ⟨fun j => ⟨((u'.1 j).1 + s.1) / K, by
    have hu : (u'.1 j).1 ≤ K * N := Nat.lt_succ_iff.mp (u'.1 j).2
    have hs : s.1 < K := s.2
    have hlt : (u'.1 j).1 + s.1 < K * (N + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact Nat.div_lt_of_lt_mul hlt⟩, by
    intro a b hab
    exact Nat.div_le_div_right (Nat.add_le_add_right (u'.2 hab) s.1)⟩

/-- Exact finite Choquet/Lovász extension `g_N` of a coarse simplex map `f : K(d, N) → Δ_d(𝕜)`
to the refined grid `K(d, K * N)`. -/
def choquetExtend {𝕜 : Type*} [Field 𝕜] {d N K : ℕ}
    (f : KuhnVertex d N → Fin (d + 1) → 𝕜) (u' : KuhnVertex d (K * N)) : Fin (d + 1) → 𝕜 :=
  fun i => (∑ s : Fin K, f (choquetVert u' s) i) / (K : 𝕜)

private lemma sum_div_add_eq (m K : ℕ) (hK : 0 < K) :
    ∑ s : Fin K, (m + s.1) / K = m := by
  set q := m / K
  set r := m % K
  have hqr : K * q + r = m := Nat.div_add_mod m K
  have hr : r < K := Nat.mod_lt m hK
  have hterm : ∀ s : Fin K, (m + s.1) / K = q + if K - r ≤ s.1 then 1 else 0 := by
    intro s
    have hs := s.2
    by_cases h : K - r ≤ s.1
    · simp only [h, ↓reduceIte]
      have hdecomp : m + s.1 = (r + s.1 - K) + K * (q + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hdecomp, Nat.add_mul_div_left _ _ hK]
      have hsmall : (r + s.1 - K) / K = 0 := Nat.div_eq_of_lt (by omega)
      omega
    · simp only [h, ↓reduceIte, add_zero]
      have hdecomp : m + s.1 = (r + s.1) + K * q := by omega
      rw [hdecomp, Nat.add_mul_div_left _ _ hK]
      have hsmall : (r + s.1) / K = 0 := Nat.div_eq_of_lt (by omega)
      omega
  rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun s : Fin K => K - r ≤ s.1)).card = r := by
    have hbij : (Finset.univ.filter (fun s : Fin K => K - r ≤ s.1)).card =
        (Finset.range r).card := by
      refine Finset.card_bij (fun s _ => s.1 - (K - r)) ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter] at hs
        have := s.2
        rw [Finset.mem_range]; omega
      · intro s₁ hs₁ s₂ hs₂ hEq
        rw [Finset.mem_filter] at hs₁ hs₂
        exact Fin.ext (by omega)
      · intro t ht
        rw [Finset.mem_range] at ht
        refine ⟨⟨K - r + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by dsimp; omega⟩
    rw [hbij, Finset.card_range]
  simp only [Nat.cast_id]
  rw [hcard]
  omega

private lemma sum_baryCoord_choquetVert {d N K : ℕ} (hK : 0 < K)
    (u' : KuhnVertex d (K * N)) (i : Fin (d + 1)) :
    ∑ s : Fin K, baryCoord (choquetVert u' s) i = baryCoord u' i := by
  have hpref : ∀ k : ℕ, ∑ s : Fin K, prefExt (choquetVert u' s) k = prefExt u' k := by
    intro k
    unfold prefExt
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases hkd : k ≤ d
      · simp only [h0, hkd, ↓reduceDIte]
        exact sum_div_add_eq (u'.1 ⟨k - 1, by omega⟩).1 K hK
      · simp only [h0, hkd, ↓reduceDIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
  have hle : ∀ s : Fin K,
      prefExt (choquetVert u' s) i.1 ≤ prefExt (choquetVert u' s) (i.1 + 1) :=
    fun s => prefExt_mono (choquetVert u' s) (Nat.le_succ i.1)
  have hadd :
      (∑ s : Fin K, baryCoord (choquetVert u' s) i) +
        (∑ s : Fin K, prefExt (choquetVert u' s) i.1) =
      ∑ s : Fin K, prefExt (choquetVert u' s) (i.1 + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold baryCoord
    have := hle s
    omega
  rw [hpref i.1, hpref (i.1 + 1)] at hadd
  have hle' : prefExt u' i.1 ≤ prefExt u' (i.1 + 1) := prefExt_mono u' (Nat.le_succ i.1)
  change (∑ s : Fin K, baryCoord (choquetVert u' s) i) = prefExt u' (i.1 + 1) - prefExt u' i.1
  omega

private lemma choquet_simplexPoint_avg {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {d N K : ℕ} (hK : 0 < K)
    (u' : KuhnVertex d (K * N)) (i : Fin (d + 1)) :
    (∑ s : Fin K, simplexPoint (𝕜 := 𝕜) (choquetVert u' s) i) / (K : 𝕜) =
      simplexPoint (𝕜 := 𝕜) u' i := by
  unfold simplexPoint
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_baryCoord_choquetVert hK u' i, div_div,
    ← Nat.cast_mul, mul_comm (N : ℕ) K]

private lemma exists_coarse_kuhnPair_of_choquet {d N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (u' : KuhnVertex d (K * N)) :
    ∃ P : KuhnPair d N, ∀ s : Fin K, choquetVert u' s ∈ kuhnSet P := by
  let a : Fin d → Fin N := fun j => ⟨min ((u'.1 j).1 / K) (N - 1), by omega⟩
  let rem : Fin d → ℕ := fun j => (u'.1 j).1 - K * (a j).1
  have hKa_le : ∀ j : Fin d, K * (a j).1 ≤ (u'.1 j).1 := by
    intro j
    have h1 : (a j).1 ≤ (u'.1 j).1 / K := Nat.min_le_left _ _
    exact (Nat.mul_le_mul_left K h1).trans (Nat.mul_div_le _ _)
  have hrem_le : ∀ j : Fin d, rem j ≤ K := by
    intro j
    dsimp only [rem, a]
    have hu : (u'.1 j).1 ≤ K * N := Nat.lt_succ_iff.mp (u'.1 j).2
    by_cases hlt : (u'.1 j).1 / K ≤ N - 1
    · rw [Nat.min_eq_left hlt]
      have hdm := Nat.div_add_mod (u'.1 j).1 K
      have hmod := Nat.mod_lt (u'.1 j).1 hK
      omega
    · rw [Nat.min_eq_right (by omega)]
      have hge : N ≤ (u'.1 j).1 / K := by omega
      have hmul : K * N ≤ (u'.1 j).1 := (Nat.mul_le_mul_left K hge).trans (Nat.mul_div_le _ _)
      have hsub : K * (N - 1) + K = K * N := by
        calc
          K * (N - 1) + K = K * (N - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = K * N := by congr 1; omega
      omega
  have hvert_formula : ∀ (s : Fin K) (j : Fin d),
      ((choquetVert u' s).1 j).1 = (a j).1 + if K ≤ rem j + s.1 then 1 else 0 := by
    intro s j
    have hs := s.2
    have hle := hKa_le j
    have hrl := hrem_le j
    change ((u'.1 j).1 + s.1) / K = _
    by_cases h : K ≤ rem j + s.1
    · simp only [h, ↓reduceIte]
      have hdecomp : (u'.1 j).1 + s.1 = (rem j + s.1 - K) + K * ((a j).1 + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; dsimp only [rem] at h hrl ⊢; omega
      rw [hdecomp, Nat.add_mul_div_left _ _ hK]
      have hsmall : (rem j + s.1 - K) / K = 0 := Nat.div_eq_of_lt (by omega)
      omega
    · simp only [h, ↓reduceIte, add_zero]
      have hdecomp : (u'.1 j).1 + s.1 = (rem j + s.1) + K * (a j).1 := by
        dsimp only [rem] at h hrl ⊢; omega
      rw [hdecomp, Nat.add_mul_div_left _ _ hK]
      have hsmall : (rem j + s.1) / K = 0 := Nat.div_eq_of_lt (by omega)
      omega
  let key : Fin d → ℕ := fun j => rem j * d + j.1
  have hkey_inj : Function.Injective key := by
    intro j₁ j₂ hEq
    have h1 := j₁.2; have h2 := j₂.2
    dsimp only [key] at hEq
    have hmod : (rem j₁ * d + j₁.1) % d = (rem j₂ * d + j₂.1) % d := congrArg (· % d) hEq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    exact Fin.ext hmod
  let rankDesc : Fin d → Fin d := fun j =>
    ⟨(Finset.univ.filter (fun x : Fin d => key j < key x)).card, by
      have hss : Finset.univ.filter (fun x : Fin d => key j < key x) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun hEq => ?_⟩
        have hj : j ∈ Finset.univ.filter (fun x : Fin d => key j < key x) := by
          rw [hEq]; exact Finset.mem_univ j
        exact lt_irrefl _ (Finset.mem_filter.mp hj).2
      simpa using Finset.card_lt_card hss⟩
  have hrank_anti : ∀ j₁ j₂ : Fin d, key j₁ < key j₂ → (rankDesc j₂).1 < (rankDesc j₁).1 := by
    intro j₁ j₂ hlt
    change (Finset.univ.filter (fun x : Fin d => key j₂ < key x)).card <
      (Finset.univ.filter (fun x : Fin d => key j₁ < key x)).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun hEq => ?_⟩
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ x, lt_trans hlt hx.2⟩
    · have hj2 : j₂ ∈ Finset.univ.filter (fun x : Fin d => key j₁ < key x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hlt⟩
      rw [← hEq, Finset.mem_filter] at hj2
      exact lt_irrefl _ hj2.2
  have hrank_inj : Function.Injective rankDesc := by
    intro j₁ j₂ hEq
    by_contra hne
    have hkne : key j₁ ≠ key j₂ := fun h => hne (hkey_inj h)
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have := hrank_anti j₁ j₂ hlt; rw [hEq] at this; exact lt_irrefl _ this
    · have := hrank_anti j₂ j₁ hgt; rw [hEq] at this; exact lt_irrefl _ this
  let π : Equiv.Perm (Fin d) :=
    (Equiv.ofBijective rankDesc (Finite.injective_iff_bijective.mp hrank_inj)).symm
  let P : KuhnPair d N :=
    { base := a
      perm := π
      mono := by
        intro x y hxy
        change min ((u'.1 x).1 / K) (N - 1) ≤ min ((u'.1 y).1 / K) (N - 1)
        exact min_le_min_right (N - 1) (Nat.div_le_div_right (u'.2 hxy))
      tie := by
        intro i hi hEq
        have hsym : ∀ x : Fin d, π.symm x = rankDesc x := fun x => rfl
        rw [hsym, hsym]
        apply hrank_anti
        have hu_le : (u'.1 ⟨i, by omega⟩).1 ≤ (u'.1 ⟨i + 1, hi⟩).1 :=
          u'.2 (show (⟨i, by omega⟩ : Fin d) ≤ ⟨i + 1, hi⟩ by change i ≤ i + 1; omega)
        have ha_eq : (a ⟨i, by omega⟩).1 = (a ⟨i + 1, hi⟩).1 := congrArg Fin.val hEq
        have hrem_le' : rem ⟨i, by omega⟩ ≤ rem ⟨i + 1, hi⟩ := by
          dsimp only [rem]; rw [ha_eq]; omega
        dsimp only [key]
        have hmul : rem ⟨i, by omega⟩ * d ≤ rem ⟨i + 1, hi⟩ * d := Nat.mul_le_mul_right d hrem_le'
        omega }
  refine ⟨P, fun s => ?_⟩
  let S : Finset (Fin d) := Finset.univ.filter (fun x : Fin d => K ≤ rem x + s.1)
  have hScard : S.card < d + 1 := by
    have : S.card ≤ (Finset.univ : Finset (Fin d)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  refine Finset.mem_image.mpr ⟨⟨S.card, hScard⟩, Finset.mem_univ _, ?_⟩
  ext j
  change ((kuhnVert P ⟨S.card, hScard⟩).1 j).1 = ((choquetVert u' s).1 j).1
  rw [hvert_formula s j]
  simp only [kuhnVert, P]
  have hiff : (π.symm j).1 < S.card ↔ K ≤ rem j + s.1 := by
    change (rankDesc j).1 < S.card ↔ K ≤ rem j + s.1
    dsimp only [rankDesc]
    constructor
    · intro hlt
      by_contra hnot
      have hsub : S ⊆ Finset.univ.filter (fun x : Fin d => key j < key x) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ x, ?_⟩
        have hrem_lt : rem j < rem x := by omega
        have hj2 := j.2
        dsimp only [key]
        have hmul : (rem j + 1) * d ≤ rem x * d := Nat.mul_le_mul_right d hrem_lt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      have hcard_le := Finset.card_le_card hsub
      omega
    · intro hge
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, fun hEq => ?_⟩
      · rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ x, ?_⟩
        have hrem_le' : rem j ≤ rem x := by
          by_contra hlt'
          have hxr : rem x + 1 ≤ rem j := by omega
          have hx2 := x.2
          dsimp only [key] at hx
          have hmul : (rem x + 1) * d ≤ rem j * d := Nat.mul_le_mul_right d hxr
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        omega
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩
        rw [← hEq, Finset.mem_filter] at hjS
        exact lt_irrefl _ hjS.2
  simp only [hiff]

private lemma card_div_ne_succ_le_one (a K : ℕ) (hK : 0 < K) :
    (Finset.univ.filter (fun s : Fin K => (a + s.1) / K ≠ (a + 1 + s.1) / K)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro s₁ hs₁ s₂ hs₂
  rw [Finset.mem_filter] at hs₁ hs₂
  have hmod : ∀ s : Fin K, (a + s.1) / K ≠ (a + 1 + s.1) / K → (a + 1 + s.1) % K = 0 := by
    intro s hne
    by_contra hnz
    apply hne
    have hq : (a + 1 + s.1) / K = (a + s.1) / K := by
      have h1 := Nat.div_add_mod (a + 1 + s.1) K
      have hlt := Nat.mod_lt (a + 1 + s.1) hK
      have hdecomp : a + s.1 = ((a + 1 + s.1) % K - 1) + K * ((a + 1 + s.1) / K) := by omega
      rw [hdecomp, Nat.add_mul_div_left _ _ hK]
      have hsm : ((a + 1 + s.1) % K - 1) / K = 0 := Nat.div_eq_of_lt (by omega)
      omega
    exact hq.symm
  have hm1 := hmod s₁ hs₁.2
  have hm2 := hmod s₂ hs₂.2
  have h1 := Nat.div_add_mod (a + 1 + s₁.1) K
  have h2 := Nat.div_add_mod (a + 1 + s₂.1) K
  rw [hm1, add_zero] at h1
  rw [hm2, add_zero] at h2
  have hs1 := s₁.2; have hs2 := s₂.2
  have hqeq : (a + 1 + s₁.1) / K = (a + 1 + s₂.1) / K := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : K * ((a + 1 + s₁.1) / K + 1) ≤ K * ((a + 1 + s₂.1) / K) :=
        Nat.mul_le_mul_left K hlt
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · have : K * ((a + 1 + s₂.1) / K + 1) ≤ K * ((a + 1 + s₁.1) / K) :=
        Nat.mul_le_mul_left K hgt
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  rw [hqeq] at h1
  exact Fin.ext (by omega)

private lemma choquetExtend_oscillation {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {d N K : ℕ} (hK : 0 < K)
    (f : KuhnVertex d N → Fin (d + 1) → 𝕜)
    (hf0 : ∀ v i, 0 ≤ f v i) (hf1 : ∀ v i, f v i ≤ 1)
    (P' : KuhnPair d (K * N)) {u' w' : KuhnVertex d (K * N)}
    (hu' : u' ∈ kuhnSet P') (hw' : w' ∈ kuhnSet P') (i : Fin (d + 1)) :
    |choquetExtend f u' i - choquetExtend f w' i| ≤ (d : 𝕜) / (K : 𝕜) := by
  rcases Finset.mem_image.mp hu' with ⟨r₁, _, rfl⟩
  rcases Finset.mem_image.mp hw' with ⟨r₂, _, rfl⟩
  let diffSet : Finset (Fin K) :=
    Finset.univ.filter (fun s : Fin K => choquetVert (kuhnVert P' r₁) s ≠
      choquetVert (kuhnVert P' r₂) s)
  have hdiff_sub : diffSet ⊆ Finset.univ.biUnion (fun j : Fin d =>
      Finset.univ.filter (fun s : Fin K =>
        (((kuhnVert P' r₁).1 j).1 + s.1) / K ≠ (((kuhnVert P' r₂).1 j).1 + s.1) / K)) := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have hex : ∃ j : Fin d,
        (((kuhnVert P' r₁).1 j).1 + s.1) / K ≠ (((kuhnVert P' r₂).1 j).1 + s.1) / K := by
      by_contra hall
      push Not at hall
      apply hs.2
      ext j
      exact hall j
    rcases hex with ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, hj⟩⟩
  have hdiff_card : diffSet.card ≤ d := by
    calc
      diffSet.card ≤ (Finset.univ.biUnion (fun j : Fin d =>
          Finset.univ.filter (fun s : Fin K =>
            (((kuhnVert P' r₁).1 j).1 + s.1) / K ≠ (((kuhnVert P' r₂).1 j).1 + s.1) / K))).card :=
        Finset.card_le_card hdiff_sub
      _ ≤ ∑ j : Fin d, (Finset.univ.filter (fun s : Fin K =>
            (((kuhnVert P' r₁).1 j).1 + s.1) / K ≠ (((kuhnVert P' r₂).1 j).1 + s.1) / K)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin d, 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [kuhnVert]
        by_cases h1 : (P'.perm.symm j).1 < r₁.1 <;> by_cases h2 : (P'.perm.symm j).1 < r₂.1
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceIte, add_zero]
          have hsym : Finset.univ.filter (fun s : Fin K =>
              ((P'.base j).1 + 1 + s.1) / K ≠ ((P'.base j).1 + s.1) / K) =
              Finset.univ.filter (fun s : Fin K =>
                ((P'.base j).1 + s.1) / K ≠ ((P'.base j).1 + 1 + s.1) / K) := by
            ext s; simp [ne_comm]
          rw [hsym]
          exact card_div_ne_succ_le_one (P'.base j).1 K hK
        · simp only [h1, h2, ↓reduceIte, add_zero]
          exact card_div_ne_succ_le_one (P'.base j).1 K hK
        · simp [h1, h2]
      _ = d := by simp
  unfold choquetExtend
  rw [← sub_div, abs_div, abs_of_pos (Nat.cast_pos.mpr hK : (0 : 𝕜) < K)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg K)
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ s : Fin K, (f (choquetVert (kuhnVert P' r₁) s) i -
        f (choquetVert (kuhnVert P' r₂) s) i)|
      ≤ ∑ s : Fin K, |f (choquetVert (kuhnVert P' r₁) s) i -
          f (choquetVert (kuhnVert P' r₂) s) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Fin K, if s ∈ diffSet then (1 : 𝕜) else 0 := by
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases hs : s ∈ diffSet
      · simp only [hs, ↓reduceIte]
        have h10 := hf0 (choquetVert (kuhnVert P' r₁) s) i
        have h11 := hf1 (choquetVert (kuhnVert P' r₁) s) i
        have h20 := hf0 (choquetVert (kuhnVert P' r₂) s) i
        have h21 := hf1 (choquetVert (kuhnVert P' r₂) s) i
        rw [abs_le]
        constructor <;> linarith
      · simp only [hs, ↓reduceIte]
        have heq : choquetVert (kuhnVert P' r₁) s = choquetVert (kuhnVert P' r₂) s := by
          by_contra hne
          exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hne⟩)
        rw [heq, sub_self, abs_zero]
    _ = (diffSet.card : 𝕜) := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ (d : 𝕜) := Nat.cast_le.mpr hdiff_card

private lemma simplexPoint_oscillation {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {d M : ℕ} (hM : 0 < M)
    (P' : KuhnPair d M) {u' w' : KuhnVertex d M}
    (hu' : u' ∈ kuhnSet P') (hw' : w' ∈ kuhnSet P') (i : Fin (d + 1)) :
    |simplexPoint (𝕜 := 𝕜) u' i - simplexPoint (𝕜 := 𝕜) w' i| ≤ (1 : 𝕜) / (M : 𝕜) := by
  rcases Finset.mem_image.mp hu' with ⟨r₁, _, rfl⟩
  rcases Finset.mem_image.mp hw' with ⟨r₂, _, rfl⟩
  have hpref_diff : ∀ (a b : Fin (d + 1)), a.1 ≤ b.1 → ∀ k : ℕ,
      prefExt (kuhnVert P' a) k ≤ prefExt (kuhnVert P' b) k ∧
      prefExt (kuhnVert P' b) k ≤ prefExt (kuhnVert P' a) k + 1 := by
    intro a b hab k
    unfold prefExt
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases hkd : k ≤ d
      · simp only [h0, hkd, ↓reduceDIte, kuhnVert]
        split_ifs <;> omega
      · simp [h0, hkd]
  have hbary_diff : (baryCoord (kuhnVert P' r₁) i : ℤ) - (baryCoord (kuhnVert P' r₂) i : ℤ) ≤ 1 ∧
      (baryCoord (kuhnVert P' r₂) i : ℤ) - (baryCoord (kuhnVert P' r₁) i : ℤ) ≤ 1 := by
    have hmo1 := prefExt_mono (kuhnVert P' r₁) (Nat.le_succ i.1)
    have hmo2 := prefExt_mono (kuhnVert P' r₂) (Nat.le_succ i.1)
    unfold baryCoord
    rcases le_total r₁.1 r₂.1 with hle | hle
    · have h1 := hpref_diff r₁ r₂ hle i.1
      have h2 := hpref_diff r₁ r₂ hle (i.1 + 1)
      omega
    · have h1 := hpref_diff r₂ r₁ hle i.1
      have h2 := hpref_diff r₂ r₁ hle (i.1 + 1)
      omega
  unfold simplexPoint
  rw [← sub_div, abs_div, abs_of_pos (Nat.cast_pos.mpr hM : (0 : 𝕜) < M)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
  rw [abs_le]
  have h1 : (baryCoord (kuhnVert P' r₁) i : 𝕜) - (baryCoord (kuhnVert P' r₂) i : 𝕜) ≤ 1 := by
    have := (Int.cast_le (R := 𝕜)).mpr hbary_diff.1
    simpa using this
  have h2 : (baryCoord (kuhnVert P' r₂) i : 𝕜) - (baryCoord (kuhnVert P' r₁) i : 𝕜) ≤ 1 := by
    have := (Int.cast_le (R := 𝕜)).mpr hbary_diff.2
    simpa using this
  constructor <;> linarith

/-- **Theorem A1.5 (`double_mesh_choquet_approx_kakutani`)**: Purely finite, zero-topology
approximate Kakutani fixed-point theorem over any ordered field `𝕜`. For every `d ≥ 0`, `N, K ≥ 1`,
and arbitrary map `f : K(d, N) → Δ_d(𝕜)` (with no continuity assumption), there exist a coarse Kuhn
simplex `P : KuhnPair d N` and barycentric weights `w : KuhnVertex d N → 𝕜` supported on `kuhnSet P`
such that `‖∑ v ∈ kuhnSet P, w v • f v - ∑ v ∈ kuhnSet P, w v • x(v)‖_∞ ≤ d(d + 1) / K`. -/
theorem double_mesh_choquet_approx_kakutani {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {d N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (f : KuhnVertex d N → Fin (d + 1) → 𝕜)
    (hf_nonneg : ∀ v i, 0 ≤ f v i) (hf_sum : ∀ v, ∑ i : Fin (d + 1), f v i = 1) :
    ∃ (P : KuhnPair d N) (w : KuhnVertex d N → 𝕜),
      (∀ v, 0 ≤ w v) ∧
      (∑ v ∈ kuhnSet P, w v = 1) ∧
      ∀ i : Fin (d + 1),
        |(∑ v ∈ kuhnSet P, w v * f v i) -
          (∑ v ∈ kuhnSet P, w v * simplexPoint (𝕜 := 𝕜) v i)| ≤
        ((d * (d + 1) : ℕ) : 𝕜) / (K : 𝕜) := by
  classical
  have hKN : 0 < K * N := Nat.mul_pos hK hN
  have hf_le1 : ∀ v i, f v i ≤ 1 := by
    intro v i
    have hle : f v i ≤ ∑ j : Fin (d + 1), f v j :=
      Finset.single_le_sum (fun j _ => hf_nonneg v j) (Finset.mem_univ i)
    linarith [hf_sum v]
  have hg_nonneg : ∀ u' i, 0 ≤ choquetExtend f u' i := fun u' i =>
    div_nonneg (Finset.sum_nonneg fun s _ => hf_nonneg _ i) (Nat.cast_nonneg K)
  have hg_sum : ∀ u' : KuhnVertex d (K * N), ∑ i : Fin (d + 1), choquetExtend f u' i = 1 := by
    intro u'
    unfold choquetExtend
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [hf_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))
  have hex_col : ∀ u' : KuhnVertex d (K * N),
      ∃ i : Fin (d + 1), 0 < baryCoord u' i ∧
        choquetExtend f u' i ≤ simplexPoint (𝕜 := 𝕜) u' i := by
    intro u'
    by_contra hno
    push Not at hno
    have hpos_ex : ∃ i : Fin (d + 1), 0 < baryCoord u' i := by
      by_contra hall0
      push Not at hall0
      have h0 : ∑ i : Fin (d + 1), baryCoord u' i = 0 :=
        Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall0 i)
      rw [sum_baryCoord] at h0
      omega
    rcases hpos_ex with ⟨i₀, hi₀⟩
    have hlt : ∑ i : Fin (d + 1), simplexPoint (𝕜 := 𝕜) u' i <
        ∑ i : Fin (d + 1), choquetExtend f u' i := by
      refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, hno i₀ hi₀⟩
      intro i _
      by_cases hb : 0 < baryCoord u' i
      · exact le_of_lt (hno i hb)
      · have hb0 : baryCoord u' i = 0 := by omega
        simp only [simplexPoint, hb0, Nat.cast_zero, zero_div]
        exact hg_nonneg u' i
    rw [sum_simplexPoint hKN u', hg_sum u'] at hlt
    exact lt_irrefl _ hlt
  let c : KuhnVertex d (K * N) → Fin (d + 1) := fun u' => Classical.choose (hex_col u')
  have hc : IsSpernerColoring c := fun u' => (Classical.choose_spec (hex_col u')).1
  have hodd := kuhn_sperner_odd d hKN c hc
  have hcard_pos : 0 < (Finset.univ.filter (fun P' : KuhnPair d (K * N) =>
      IsPanchromatic c (kuhnSet P'))).card := by omega
  rcases Finset.card_pos.mp hcard_pos with ⟨P', hP'⟩
  have hpan : IsPanchromatic c (kuhnSet P') := (Finset.mem_filter.mp hP').2
  let uStar : KuhnVertex d (K * N) := kuhnVert P' 0
  have huStar_mem : uStar ∈ kuhnSet P' := Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  rcases exists_coarse_kuhnPair_of_choquet hN hK uStar with ⟨P, hP_sub⟩
  let w : KuhnVertex d N → 𝕜 := fun v =>
    ((Finset.univ.filter (fun s : Fin K => choquetVert uStar s = v)).card : 𝕜) / (K : 𝕜)
  have hw_nonneg : ∀ v, 0 ≤ w v := fun v =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hw_sum : ∑ v ∈ kuhnSet P, w v = 1 := by
    unfold w
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun s : Fin K => choquetVert uStar s) (s := Finset.univ) (t := kuhnSet P)
      (fun s _ => hP_sub s)
    rw [← hfib, Finset.card_univ, Fintype.card_fin]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))
  have hw_eval : ∀ (φ : KuhnVertex d N → 𝕜),
      ∑ v ∈ kuhnSet P, w v * φ v = (∑ s : Fin K, φ (choquetVert uStar s)) / (K : 𝕜) := by
    intro φ
    have hsum_eq : ∑ s : Fin K, φ (choquetVert uStar s) =
        ∑ v ∈ kuhnSet P,
          ((Finset.univ.filter (fun s : Fin K => choquetVert uStar s = v)).card : 𝕜) * φ v := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Fin K => choquetVert uStar s)
        (fun s _ => hP_sub s)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hcongr : ∑ s ∈ Finset.univ.filter (fun s : Fin K => choquetVert uStar s = v),
          φ (choquetVert uStar s) =
          ∑ _s ∈ Finset.univ.filter (fun s : Fin K => choquetVert uStar s = v), φ v :=
        Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold w
    ring
  refine ⟨P, w, hw_nonneg, hw_sum, fun i => ?_⟩
  rw [hw_eval (fun v => f v i), hw_eval (fun v => simplexPoint (𝕜 := 𝕜) v i),
    choquet_simplexPoint_avg hK uStar i]
  change |choquetExtend f uStar i - simplexPoint (𝕜 := 𝕜) uStar i| ≤ _
  have hupper : ∀ j : Fin (d + 1),
      choquetExtend f uStar j - simplexPoint (𝕜 := 𝕜) uStar j ≤ ((d + 1 : ℕ) : 𝕜) / (K : 𝕜) := by
    intro j
    have hj_mem : j ∈ (kuhnSet P').image c := by rw [hpan]; exact Finset.mem_univ j
    rcases Finset.mem_image.mp hj_mem with ⟨u_j, hu_j, hcu_j⟩
    have hle_j : choquetExtend f u_j j ≤ simplexPoint (𝕜 := 𝕜) u_j j := by
      have hspec := (Classical.choose_spec (hex_col u_j)).2
      change choquetExtend f u_j (c u_j) ≤ simplexPoint (𝕜 := 𝕜) u_j (c u_j) at hspec
      rwa [hcu_j] at hspec
    have hosc_g := choquetExtend_oscillation hK f hf_nonneg hf_le1 P' huStar_mem hu_j j
    have hosc_x := simplexPoint_oscillation (𝕜 := 𝕜) hKN P' hu_j huStar_mem j
    have h1 : choquetExtend f uStar j - choquetExtend f u_j j ≤ (d : 𝕜) / (K : 𝕜) :=
      (le_abs_self _).trans hosc_g
    have h2 : simplexPoint (𝕜 := 𝕜) u_j j - simplexPoint (𝕜 := 𝕜) uStar j ≤ (1 : 𝕜) / (K : 𝕜) := by
      have hKN_le : (K : 𝕜) ≤ ((K * N : ℕ) : 𝕜) := by
        exact_mod_cast Nat.le_mul_of_pos_right K hN
      have hinv : (1 : 𝕜) / ((K * N : ℕ) : 𝕜) ≤ (1 : 𝕜) / (K : 𝕜) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr hK) hKN_le
      exact ((le_abs_self _).trans hosc_x).trans hinv
    have hsum_step : (d : 𝕜) / (K : 𝕜) + (1 : 𝕜) / (K : 𝕜) = ((d + 1 : ℕ) : 𝕜) / (K : 𝕜) := by
      rw [← add_div, Nat.cast_add, Nat.cast_one]
    linarith
  by_cases hd0 : d = 0
  · subst hd0
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    have h1 := hg_sum uStar
    have h2 := sum_simplexPoint (𝕜 := 𝕜) hKN uStar
    rw [Fin.sum_univ_one] at h1 h2
    rw [h1, h2, sub_self, abs_zero]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · rw [abs_le]
    have hKpos : (0 : 𝕜) < (K : 𝕜) := Nat.cast_pos.mpr hK
    constructor
    · have hzero : ∑ j : Fin (d + 1), (choquetExtend f uStar j - simplexPoint (𝕜 := 𝕜) uStar j) =
          0 := by
        rw [Finset.sum_sub_distrib, hg_sum uStar, sum_simplexPoint hKN uStar, sub_self]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j : Fin (d + 1) => choquetExtend f uStar j - simplexPoint (𝕜 := 𝕜) uStar j)
        (Finset.mem_univ i)
      have hrest_le :
          ∑ j ∈ Finset.univ.erase i,
            (choquetExtend f uStar j - simplexPoint (𝕜 := 𝕜) uStar j) ≤
          ((d * (d + 1) : ℕ) : 𝕜) / (K : 𝕜) := by
        calc
          ∑ j ∈ Finset.univ.erase i,
              (choquetExtend f uStar j - simplexPoint (𝕜 := 𝕜) uStar j)
            ≤ ∑ _j ∈ Finset.univ.erase i, ((d + 1 : ℕ) : 𝕜) / (K : 𝕜) :=
              Finset.sum_le_sum fun j _ => hupper j
          _ = ((Finset.univ.erase i).card : 𝕜) * (((d + 1 : ℕ) : 𝕜) / (K : 𝕜)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((d * (d + 1) : ℕ) : 𝕜) / (K : 𝕜) := by
              have hcard : (Finset.univ.erase i : Finset (Fin (d + 1))).card = d := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                  Fintype.card_fin]
                omega
              rw [hcard, Nat.cast_mul, mul_div_assoc]
      linarith
    · have hle_num : ((d + 1 : ℕ) : 𝕜) ≤ ((d * (d + 1) : ℕ) : 𝕜) := by
        have hnat : d + 1 ≤ d * (d + 1) := Nat.le_mul_of_pos_left (d + 1) (by omega)
        exact_mod_cast hnat
      exact (hupper i).trans (div_le_div_of_nonneg_right hle_num (le_of_lt hKpos))

/-- Transpose-Weight Duality between two simplex correspondences `P_A` and `P_AT`:
`p ∈ P_A w ↔ w ∈ P_AT p`. -/
def TransposeWeightDual {𝕜 : Type*} {d : ℕ}
    (P_A P_AT : (Fin (d + 1) → 𝕜) → Set (Fin (d + 1) → 𝕜)) : Prop :=
  ∀ w p : Fin (d + 1) → 𝕜, p ∈ P_A w ↔ w ∈ P_AT p

/-- **Corollary A1.6 (`transpose_weight_duality_approx_fixed_point`)**: Purely finite bridge to
`CH(q)` Transpose-Weight Duality. For any pair of correspondences `P_A, P_AT` satisfying
`p ∈ P_A w ↔ w ∈ P_AT p` such that `P_A` takes nonempty values inside `Δ_d(𝕜)` at all coarse grid
points, there exist a coarse Kuhn simplex `P`, barycentric weights `w` on `kuhnSet P`, and
selections `y v ∈ P_A (x(v))` (equivalently `x(v) ∈ P_AT (y v)`) with `ℓ_∞` fixed-point defect
at most `d(d + 1) / K`. -/
theorem transpose_weight_duality_approx_fixed_point {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {d N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (P_A P_AT : (Fin (d + 1) → 𝕜) → Set (Fin (d + 1) → 𝕜))
    (hdual : TransposeWeightDual P_A P_AT)
    (hnonempty : ∀ v : KuhnVertex d N,
      ∃ y : Fin (d + 1) → 𝕜,
        y ∈ P_A (simplexPoint (𝕜 := 𝕜) v) ∧ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1) :
    ∃ (P : KuhnPair d N) (w : KuhnVertex d N → 𝕜) (y : KuhnVertex d N → Fin (d + 1) → 𝕜),
      (∀ v, 0 ≤ w v) ∧
      (∑ v ∈ kuhnSet P, w v = 1) ∧
      (∀ v ∈ kuhnSet P, y v ∈ P_A (simplexPoint (𝕜 := 𝕜) v) ∧
        simplexPoint (𝕜 := 𝕜) v ∈ P_AT (y v)) ∧
      ∀ i : Fin (d + 1),
        |(∑ v ∈ kuhnSet P, w v * y v i) -
          (∑ v ∈ kuhnSet P, w v * simplexPoint (𝕜 := 𝕜) v i)| ≤
        ((d * (d + 1) : ℕ) : 𝕜) / (K : 𝕜) := by
  let y : KuhnVertex d N → Fin (d + 1) → 𝕜 := fun v => Classical.choose (hnonempty v)
  have hy_mem : ∀ v, y v ∈ P_A (simplexPoint (𝕜 := 𝕜) v) :=
    fun v => (Classical.choose_spec (hnonempty v)).1
  have hy_nonneg : ∀ v i, 0 ≤ y v i := fun v => (Classical.choose_spec (hnonempty v)).2.1
  have hy_sum : ∀ v, ∑ i, y v i = 1 := fun v => (Classical.choose_spec (hnonempty v)).2.2
  rcases double_mesh_choquet_approx_kakutani hN hK y hy_nonneg hy_sum with
    ⟨P, w, hw_nonneg, hw_sum, hbound⟩
  refine ⟨P, w, y, hw_nonneg, hw_sum, fun v _ => ?_, hbound⟩
  exact ⟨hy_mem v, (hdual (simplexPoint (𝕜 := 𝕜) v) (y v)).mp (hy_mem v)⟩

/-- Exact bilinear skew-dominance correspondence `P_A(w) = {p ∈ Δ_d : pᵀ A w ≥ pᵀ Aᵀ w}` satisfies
exact Transpose-Weight Duality `TransposeWeightDual P_A P_{Aᵀ}` and self-dual fixed points. -/
theorem bilinear_transpose_weight_dual {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) 𝕜) :
    TransposeWeightDual
      (fun w => {p : Fin (d + 1) → 𝕜 |
        ∑ i, ∑ j, p i * A j i * w j ≤ ∑ i, ∑ j, p i * A i j * w j})
      (fun w => {p : Fin (d + 1) → 𝕜 |
        ∑ i, ∑ j, p i * A.transpose j i * w j ≤ ∑ i, ∑ j, p i * A.transpose i j * w j}) := by
  intro w p
  simp only [Set.mem_ofPred_eq, Matrix.transpose_apply]
  have h1 : ∑ i, ∑ j, p i * A i j * w j = ∑ i, ∑ j, w i * A j i * p j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, ∑ j, p i * A j i * w j = ∑ i, ∑ j, w i * A i j * p j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]

end DiscreteKKMAndKakutani

/-! ## Section 3: Finite Combinatorial Scarf's Lemma over Any Ordered Field `𝕜` -/

section ScarfLemmaExact

/-- Column index type `Fin m ⊕ Fin n` separating `m` slack columns (`Sum.inl`) from `n` real
columns (`Sum.inr`). -/
abbrev ScarfCol (m n : ℕ) := Fin m ⊕ Fin n

/-- Standard-form matrix `A = [I_m | A_real]` with slack identity block on the left. -/
def stdMat {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜) :
    Matrix (Fin m) (ScarfCol m n) 𝕜 :=
  fun i => Sum.elim (fun s => if i = s then 1 else 0) (fun j => A_real i j)

/-- Initial slack basis `S = {Sum.inl i | i : Fin m}`. -/
def slackBasis (m n : ℕ) : Finset (ScarfCol m n) :=
  Finset.univ.image Sum.inl

lemma card_slackBasis (m n : ℕ) : (slackBasis m n).card = m := by
  rw [slackBasis, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
    Fintype.card_fin]

private lemma mem_slackBasis {m n : ℕ} (i : Fin m) : Sum.inl i ∈ slackBasis m n :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- Augmented right-hand side `[b | I_m] ∈ 𝕜^{m × (m + 1)}` for Dantzig–Orden–Wolfe
lexicographic feasibility. -/
def augRHS {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {m : ℕ} (b : Fin m → 𝕜) :
    Matrix (Fin m) (Fin (m + 1)) 𝕜 :=
  fun i => Fin.cases (b i) (fun k => if i = k then 1 else 0)

/-- Weight stride separating the four ordinal tiers of `scarfOrdinal`. -/
def scarfOrdinalWeight {m n : ℕ} (rank : Fin m → Fin n → ℕ) : ℕ :=
  (1 + Finset.univ.sup (fun i : Fin m => Finset.univ.sup (fun j : Fin n => rank i j))) *
    (n + 1) + m + 1

/-- Canonical 4-tier strict ordinal extension `C_i : ScarfCol m n ↪ ℕ` of row preferences `rank`:
- Tier 0: own slack `Sum.inl i` (`0`),
- Tier 1: positive real columns `Sum.inr j` (`0 < A_real i j`), ordered by `rank i j`,
- Tier 2: zero real columns `Sum.inr j` (`¬ 0 < A_real i j`),
- Tier 3: other slacks `Sum.inl s` (`s ≠ i`). -/
def scarfOrdinal {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜) (rank : Fin m → Fin n → ℕ)
    (i : Fin m) : ScarfCol m n → ℕ :=
  let W := scarfOrdinalWeight rank
  Sum.elim
    (fun s => if s = i then 0 else 3 * W + s.1)
    (fun j => if 0 < A_real i j then W + rank i j * (n + 1) + j.1 else 2 * W + j.1)

private lemma rank_le_sup {m n : ℕ} (rank : Fin m → Fin n → ℕ) (i : Fin m) (j : Fin n) :
    rank i j ≤ Finset.univ.sup (fun i' : Fin m => Finset.univ.sup (fun j' : Fin n => rank i' j')) :=
  le_trans (Finset.le_sup (f := fun j' : Fin n => rank i j') (Finset.mem_univ j))
    (Finset.le_sup (f := fun i' : Fin m => Finset.univ.sup (fun j' : Fin n => rank i' j'))
      (Finset.mem_univ i))

private lemma scarfOrdinal_tier0 {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜) (rank : Fin m → Fin n → ℕ) (i : Fin m) :
    scarfOrdinal A_real rank i (Sum.inl i) = 0 := by
  simp [scarfOrdinal]

private lemma scarfOrdinal_tier1_bounds {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜)
    (rank : Fin m → Fin n → ℕ) (i : Fin m) (j : Fin n) (hpos : 0 < A_real i j) :
    scarfOrdinalWeight rank ≤ scarfOrdinal A_real rank i (Sum.inr j) ∧
    scarfOrdinal A_real rank i (Sum.inr j) < 2 * scarfOrdinalWeight rank := by
  simp only [scarfOrdinal, Sum.elim_inr, hpos, ↓reduceIte]
  set R := Finset.univ.sup (fun i' : Fin m => Finset.univ.sup (fun j' : Fin n => rank i' j'))
  have hle : rank i j ≤ R := rank_le_sup rank i j
  have hj := j.2
  have hmul : rank i j * (n + 1) ≤ R * (n + 1) := Nat.mul_le_mul_right (n + 1) hle
  have hW : scarfOrdinalWeight rank = (1 + R) * (n + 1) + m + 1 := rfl
  rw [Nat.add_mul, Nat.one_mul] at hW
  omega

private lemma scarfOrdinal_tier2_bounds {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜)
    (rank : Fin m → Fin n → ℕ) (i : Fin m) (j : Fin n) (hnp : ¬ 0 < A_real i j) :
    2 * scarfOrdinalWeight rank ≤ scarfOrdinal A_real rank i (Sum.inr j) ∧
    scarfOrdinal A_real rank i (Sum.inr j) < 3 * scarfOrdinalWeight rank := by
  simp only [scarfOrdinal, Sum.elim_inr, hnp, ↓reduceIte]
  have hj := j.2
  have hW : n + 1 ≤ scarfOrdinalWeight rank := by
    unfold scarfOrdinalWeight
    have h1 : 1 * (n + 1) ≤
        (1 + Finset.univ.sup (fun i' : Fin m => Finset.univ.sup (fun j' : Fin n => rank i' j'))) *
          (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.le_add_right 1 _)
    omega
  omega

private lemma scarfOrdinal_tier3_ge {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜) (rank : Fin m → Fin n → ℕ)
    (i s : Fin m) (hne : s ≠ i) :
    3 * scarfOrdinalWeight rank ≤ scarfOrdinal A_real rank i (Sum.inl s) := by
  simp only [scarfOrdinal, Sum.elim_inl, hne, ↓reduceIte]
  omega

private lemma scarfOrdinal_weight_pos {m n : ℕ} (rank : Fin m → Fin n → ℕ) :
    0 < scarfOrdinalWeight rank := by
  unfold scarfOrdinalWeight; omega

lemma scarfOrdinal_injective {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜) (rank : Fin m → Fin n → ℕ) (i : Fin m) :
    Function.Injective (scarfOrdinal A_real rank i) := by
  have hWpos := scarfOrdinal_weight_pos rank
  intro w₁ w₂ hEq
  rcases w₁ with s₁ | j₁ <;> rcases w₂ with s₂ | j₂
  · by_cases h1 : s₁ = i <;> by_cases h2 : s₂ = i
    · rw [h1, h2]
    · exfalso
      have := scarfOrdinal_tier0 A_real rank i
      have := scarfOrdinal_tier3_ge A_real rank i s₂ h2
      rw [h1] at hEq; omega
    · exfalso
      have := scarfOrdinal_tier0 A_real rank i
      have := scarfOrdinal_tier3_ge A_real rank i s₁ h1
      rw [h2] at hEq; omega
    · simp only [scarfOrdinal, Sum.elim_inl, h1, h2, ↓reduceIte] at hEq
      exact congrArg Sum.inl (Fin.ext (by omega))
  · exfalso
    by_cases h1 : s₁ = i
    · rw [h1, scarfOrdinal_tier0] at hEq
      by_cases hp : 0 < A_real i j₂
      · have := scarfOrdinal_tier1_bounds A_real rank i j₂ hp; omega
      · have := scarfOrdinal_tier2_bounds A_real rank i j₂ hp; omega
    · have h3 := scarfOrdinal_tier3_ge A_real rank i s₁ h1
      by_cases hp : 0 < A_real i j₂
      · have := scarfOrdinal_tier1_bounds A_real rank i j₂ hp; omega
      · have := scarfOrdinal_tier2_bounds A_real rank i j₂ hp; omega
  · exfalso
    by_cases h2 : s₂ = i
    · rw [h2, scarfOrdinal_tier0] at hEq
      by_cases hp : 0 < A_real i j₁
      · have := scarfOrdinal_tier1_bounds A_real rank i j₁ hp; omega
      · have := scarfOrdinal_tier2_bounds A_real rank i j₁ hp; omega
    · have h3 := scarfOrdinal_tier3_ge A_real rank i s₂ h2
      by_cases hp : 0 < A_real i j₁
      · have := scarfOrdinal_tier1_bounds A_real rank i j₁ hp; omega
      · have := scarfOrdinal_tier2_bounds A_real rank i j₁ hp; omega
  · by_cases hp1 : 0 < A_real i j₁ <;> by_cases hp2 : 0 < A_real i j₂
    · simp only [scarfOrdinal, Sum.elim_inr, hp1, hp2, ↓reduceIte] at hEq
      have hsub : rank i j₁ * (n + 1) + j₁.1 = rank i j₂ * (n + 1) + j₂.1 := by omega
      have hmod := congrArg (· % (n + 1)) hsub
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by have := j₁.2; omega),
        Nat.mod_eq_of_lt (by have := j₂.2; omega)] at hmod
      exact congrArg Sum.inr (Fin.ext hmod)
    · exfalso
      have := scarfOrdinal_tier1_bounds A_real rank i j₁ hp1
      have := scarfOrdinal_tier2_bounds A_real rank i j₂ hp2
      omega
    · exfalso
      have := scarfOrdinal_tier2_bounds A_real rank i j₁ hp1
      have := scarfOrdinal_tier1_bounds A_real rank i j₂ hp2
      omega
    · simp only [scarfOrdinal, Sum.elim_inr, hp1, hp2, ↓reduceIte] at hEq
      exact congrArg Sum.inr (Fin.ext (by omega))

private lemma scarfOrdinal_real_lt_otherSlack {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜)
    (rank : Fin m → Fin n → ℕ) (i s : Fin m) (hne : s ≠ i) (j : Fin n) :
    scarfOrdinal A_real rank i (Sum.inr j) < scarfOrdinal A_real rank i (Sum.inl s) := by
  have h3 := scarfOrdinal_tier3_ge A_real rank i s hne
  by_cases hp : 0 < A_real i j
  · have := scarfOrdinal_tier1_bounds A_real rank i j hp; omega
  · have := scarfOrdinal_tier2_bounds A_real rank i j hp; omega

private lemma scarfOrdinal_tier1_rank_le {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜)
    (rank : Fin m → Fin n → ℕ) (i : Fin m) {j₁ j₂ : Fin n}
    (hp1 : 0 < A_real i j₁) (hp2 : 0 < A_real i j₂)
    (hle : scarfOrdinal A_real rank i (Sum.inr j₁) ≤ scarfOrdinal A_real rank i (Sum.inr j₂)) :
    rank i j₁ ≤ rank i j₂ := by
  simp only [scarfOrdinal, Sum.elim_inr, hp1, hp2, ↓reduceIte] at hle
  by_contra hgt
  have hlt : rank i j₂ + 1 ≤ rank i j₁ := by omega
  have hmul : (rank i j₂ + 1) * (n + 1) ≤ rank i j₁ * (n + 1) := Nat.mul_le_mul_right (n + 1) hlt
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hj2 := j₂.2
  omega

/-- Lexicographic strict positivity of a vector `v : Fin k → 𝕜`: the leftmost nonzero entry is
strictly positive. -/
def IsLexPos {k : ℕ} {𝕜 : Type*} [Zero 𝕜] [LT 𝕜] (v : Fin k → 𝕜) : Prop :=
  ∃ r : Fin k, (∀ j : Fin k, j < r → v j = 0) ∧ 0 < v r

/-- Strict lexicographic order `u <ₗ v` defined by `IsLexPos (v - u)`. -/
def LexLt {k : ℕ} {𝕜 : Type*} [Zero 𝕜] [LT 𝕜] [Sub 𝕜] (u v : Fin k → 𝕜) : Prop :=
  IsLexPos (v - u)

private lemma isLexPos_smul_pos {k : ℕ} {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {c : 𝕜} {v : Fin k → 𝕜} (hc : 0 < c) (hv : IsLexPos v) :
    IsLexPos (c • v) := by
  rcases hv with ⟨r, hr0, hrpos⟩
  refine ⟨r, fun j hj => ?_, ?_⟩
  · simp [hr0 j hj]
  · exact mul_pos hc hrpos

private lemma isLexPos_add {k : ℕ} {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {u v : Fin k → 𝕜} (hu : IsLexPos u) (hv : IsLexPos v) :
    IsLexPos (u + v) := by
  rcases hu with ⟨r₁, h10, h1p⟩
  rcases hv with ⟨r₂, h20, h2p⟩
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · refine ⟨r₁, fun j hj => by simp [h10 j hj, h20 j (lt_trans hj hlt)], ?_⟩
    simp [h20 r₁ hlt, h1p]
  · refine ⟨r₁, fun j hj => by simp [h10 j hj, h20 j hj], ?_⟩
    exact add_pos h1p h2p
  · refine ⟨r₂, fun j hj => by simp [h10 j (lt_trans hj hgt), h20 j hj], ?_⟩
    simp [h10 r₂ hgt, h2p]

private lemma isLexPos_add_nonneg_smul {k : ℕ} {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {c : 𝕜} {u v : Fin k → 𝕜} (hc : 0 ≤ c)
    (hu : IsLexPos u) (hv : IsLexPos v) : IsLexPos (u + c • v) := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simpa using hu
  · exact isLexPos_add hu (isLexPos_smul_pos hpos hv)

private lemma isLexPos_first_nonneg {m : ℕ} {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {v : Fin (m + 1) → 𝕜} (hv : IsLexPos v) : 0 ≤ v 0 := by
  rcases hv with ⟨r, hr0, hrpos⟩
  by_cases h0 : r = 0
  · rw [← h0]; exact le_of_lt hrpos
  · have hlt : (0 : Fin (m + 1)) < r := Fin.pos_iff_ne_zero.mpr h0
    rw [hr0 0 hlt]

private lemma isLexPos_not_zero {k : ℕ} {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] : ¬ IsLexPos (0 : Fin k → 𝕜) := by
  rintro ⟨r, _, hpos⟩
  exact lt_irrefl _ hpos

private lemma pos_of_isLexPos_smul {k : ℕ} {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {c : 𝕜} {v : Fin k → 𝕜}
    (hv : IsLexPos v) (hcv : IsLexPos (c • v)) : 0 < c := by
  rcases hv with ⟨r, hr0, hrpos⟩
  rcases hcv with ⟨r', hr'0, hr'pos⟩
  by_contra hle
  push Not at hle
  rcases lt_trichotomy r' r with hlt | rfl | hgt
  · simp [hr0 r' hlt] at hr'pos
  · have : c * v r' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hrpos)
    exact not_lt_of_ge this hr'pos
  · have h0 : c * v r = 0 := hr'0 r hgt
    have hc0 : c = 0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt hrpos)
    simp [hc0] at hr'pos

private lemma lexLt_asymm {k : ℕ} {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {u v : Fin k → 𝕜} (h1 : LexLt u v) (h2 : LexLt v u) : False := by
  have hsum := isLexPos_add h1 h2
  have h0 : (v - u) + (u - v) = 0 := by ext i; simp
  rw [h0] at hsum
  exact isLexPos_not_zero hsum

private lemma lexLt_trans {k : ℕ} {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {u v w : Fin k → 𝕜} (h1 : LexLt u v) (h2 : LexLt v w) :
    LexLt u w := by
  have hadd := isLexPos_add h2 h1
  have heq : (w - v) + (v - u) = w - u := by ext i; simp
  rwa [heq] at hadd

private lemma lexLt_trichotomy {k : ℕ} {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {u v : Fin k → 𝕜} (hne : u ≠ v) : LexLt u v ∨ LexLt v u := by
  let S : Finset (Fin k) := Finset.univ.filter (fun j => u j ≠ v j)
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext j
    by_contra hj
    have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hemp] at this
    exact Finset.notMem_empty j this
  let r : Fin k := S.min' hSne
  have hrS : r ∈ S := Finset.min'_mem S hSne
  have hrne : u r ≠ v r := (Finset.mem_filter.mp hrS).2
  have hbefore : ∀ j : Fin k, j < r → u j = v j := by
    intro j hj
    by_contra hne'
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne'⟩
    exact not_le_of_gt hj (Finset.min'_le S j hjS)
  rcases lt_or_gt_of_ne hrne with hlt | hgt
  · left
    exact ⟨r, fun j hj => sub_eq_zero.mpr (hbefore j hj).symm, sub_pos.mpr hlt⟩
  · right
    exact ⟨r, fun j hj => sub_eq_zero.mpr (hbefore j hj), sub_pos.mpr hgt⟩

private lemma exists_unique_lexMin {α : Type*} {k : ℕ} {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (S : Finset α) (hSne : S.Nonempty)
    (f : α → Fin k → 𝕜) (hinj : Set.InjOn f (S : Set α)) :
    ∃ p ∈ S, ∀ x ∈ S, x ≠ p → LexLt (f p) (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hSne Finset.not_nonempty_empty
  | @insert a T ha ih =>
    by_cases hT : T.Nonempty
    · have hinjT : Set.InjOn f (T : Set α) := hinj.mono (Finset.subset_insert a T)
      rcases ih hT hinjT with ⟨p, hpT, hpmin⟩
      have hne : f a ≠ f p := by
        intro hEq
        have hap : a = p := hinj (Finset.mem_insert_self a T) (Finset.mem_insert_of_mem hpT) hEq
        exact ha (hap ▸ hpT)
      rcases lexLt_trichotomy hne with hlt | hgt
      · refine ⟨a, Finset.mem_insert_self a T, fun x hx hxa => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact absurd rfl hxa
        · by_cases hxp : x = p
          · exact hxp ▸ hlt
          · exact lexLt_trans hlt (hpmin x hxT hxp)
      · refine ⟨p, Finset.mem_insert_of_mem hpT, fun x hx hxp => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hgt
        · exact hpmin x hxT hxp
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      refine ⟨a, Finset.mem_singleton_self a, fun x hx hxa => ?_⟩
      exact absurd (Finset.mem_singleton.mp hx) hxa

/-- Submatrix `A_B ∈ 𝕜^{m × B}` of `stdMat A_real` restricted to column set `B`. -/
def basisSubMat {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {m n : ℕ}
    (A_real : Matrix (Fin m) (Fin n) 𝕜) (B : Finset (ScarfCol m n)) :
    Matrix (Fin m) ↥B 𝕜 :=
  fun i c => stdMat A_real i c.1

/-- Dantzig–Orden–Wolfe lexicographic feasibility of a basis `B ⊆ Fin m ⊕ Fin n`: `|B| = m`, `A_B`
has an inverse `M`, and every row of `M * [b | I_m]` is lexicographically strictly positive. -/
def IsLexFeasibleBasis {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (B : Finset (ScarfCol m n)) : Prop :=
  B.card = m ∧ ∃ M : Matrix ↥B (Fin m) 𝕜,
    basisSubMat A_real B * M = 1 ∧
    ∀ c : ↥B, IsLexPos (fun col => (M * augRHS b) c col)

private lemma basisInv_left_mul_eq_one {𝕜 : Type*} [Field 𝕜] {m n : ℕ}
    (A_real : Matrix (Fin m) (Fin n) 𝕜) {B : Finset (ScarfCol m n)} (hB : B.card = m)
    {M : Matrix ↥B (Fin m) 𝕜} (hR : basisSubMat A_real B * M = 1) :
    M * basisSubMat A_real B = 1 :=
  (Matrix.mul_eq_one_comm_of_card_eq (Fin m) ↥B 𝕜 (by simp [hB])).mp hR

private lemma slackBasis_isLexFeasible {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜)
    {b : Fin m → 𝕜} (hb : ∀ i, 0 < b i) :
    IsLexFeasibleBasis A_real b (slackBasis m n) := by
  refine ⟨card_slackBasis m n, ?_⟩
  let M : Matrix ↥(slackBasis m n) (Fin m) 𝕜 := fun c j =>
    match c.1 with
    | Sum.inl s => if s = j then 1 else 0
    | Sum.inr _ => 0
  refine ⟨M, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ c : ↥(slackBasis m n), basisSubMat A_real (slackBasis m n) i c * M c j =
        ∑ s : Fin m, (if i = s then (1 : 𝕜) else 0) * (if s = j then 1 else 0) := by
      rw [Finset.univ_eq_attach]
      have hbij : ∑ c ∈ (slackBasis m n).attach, basisSubMat A_real (slackBasis m n) i c * M c j =
          ∑ c ∈ slackBasis m n, stdMat A_real i c *
            (match c with | Sum.inl s => if s = j then (1 : 𝕜) else 0 | Sum.inr _ => 0) :=
        Finset.sum_attach (slackBasis m n) (fun c => stdMat A_real i c *
          (match c with | Sum.inl s => if s = j then (1 : 𝕜) else 0 | Sum.inr _ => 0))
      rw [hbij, slackBasis, Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h)]
      rfl
    rw [hsum]
    simp [eq_comm]
  · intro c
    rcases Finset.mem_image.mp c.2 with ⟨s, _, hs⟩
    refine ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), ?_⟩
    dsimp only
    rw [Matrix.mul_apply]
    dsimp only [M, augRHS]
    rw [← hs]
    simp [hb s]

/-- **Lemma A2.1 (`lex_pivot_exact_involution`)**: Exact zero-tie bounded lexicographic simplex
pivot over any ordered field `𝕜`. Entering any nonbasic column `q ∉ B` into a lex-feasible basis
`B` uniquely determines leaving `p ∈ B` such that `insert q (B.erase p)` is lex-feasible. -/
theorem lex_pivot_exact_involution {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (hAnonneg : ∀ i j, 0 ≤ A_real i j) (hcol : ∀ j : Fin n, ∃ i : Fin m, 0 < A_real i j)
    {B : Finset (ScarfCol m n)} (hB : IsLexFeasibleBasis A_real b B)
    {q : ScarfCol m n} (hq : q ∉ B) :
    ∃! p : ScarfCol m n, p ∈ B ∧ IsLexFeasibleBasis A_real b (insert q (B.erase p)) := by
  classical
  rcases hB with ⟨hBcard, M, hRM, hXpos⟩
  have hLM : M * basisSubMat A_real B = 1 := basisInv_left_mul_eq_one A_real hBcard hRM
  let X : ↥B → Fin (m + 1) → 𝕜 := fun c col => (M * augRHS b) c col
  let d : ↥B → 𝕜 := fun c => ∑ i : Fin m, M c i * stdMat A_real i q
  have hAd : ∀ i : Fin m, ∑ c : ↥B, stdMat A_real i c.1 * d c = stdMat A_real i q := by
    intro i
    calc
      ∑ c : ↥B, stdMat A_real i c.1 * (∑ k : Fin m, M c k * stdMat A_real k q)
        = ∑ k : Fin m, (∑ c : ↥B, basisSubMat A_real B i c * M c k) * stdMat A_real k q := by
            dsimp only [basisSubMat]
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
      _ = ∑ k : Fin m, (1 : Matrix (Fin m) (Fin m) 𝕜) i k * stdMat A_real k q := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Matrix.mul_apply, hRM]
      _ = stdMat A_real i q := by simp [Matrix.one_apply]
  have hstd_nonneg : ∀ (i : Fin m) (w : ScarfCol m n), 0 ≤ stdMat A_real i w := by
    intro i w
    rcases w with s | j
    · simp only [stdMat, Sum.elim_inl]; split_ifs <;> norm_num
    · exact hAnonneg i j
  -- Step 1: Boundedness (some d c > 0)
  let Ipos : Finset ↥B := Finset.univ.filter (fun c : ↥B => 0 < d c)
  have hIpos_ne : Ipos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ c : ↥B, d c ≤ 0 := by
      intro c
      by_contra hgt
      push Not at hgt
      have : c ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hgt⟩
      rw [hemp] at this
      exact Finset.notMem_empty c this
    have hq_pos : ∃ i : Fin m, 0 < stdMat A_real i q := by
      rcases q with s | j
      · exact ⟨s, by simp [stdMat]⟩
      · rcases hcol j with ⟨i, hi⟩
        exact ⟨i, hi⟩
    rcases hq_pos with ⟨i, hi⟩
    have hle0 : ∑ c : ↥B, stdMat A_real i c.1 * d c ≤ 0 :=
      Finset.sum_nonpos fun c _ => mul_nonpos_of_nonneg_of_nonpos (hstd_nonneg i c.1) (hall c)
    rw [hAd i] at hle0
    exact not_lt_of_ge hle0 hi
  -- Step 2: Ratio vectors are pairwise distinct on Ipos
  let ratio : ↥B → Fin (m + 1) → 𝕜 := fun c => (d c)⁻¹ • X c
  have hX_succ : ∀ (c : ↥B) (j : Fin m), X c j.succ = M c j := by
    intro c j
    change ∑ k : Fin m, M c k * augRHS b k j.succ = M c j
    simp [augRHS]
  have hratio_inj : Set.InjOn ratio (Ipos : Set ↥B) := by
    intro c₁ hc₁ c₂ hc₂ hEq
    have hd1 : 0 < d c₁ := (Finset.mem_filter.mp hc₁).2
    have hd2 : 0 < d c₂ := (Finset.mem_filter.mp hc₂).2
    by_contra hne
    have hMcol : ∀ j : Fin m, (d c₁)⁻¹ * M c₁ j = (d c₂)⁻¹ * M c₂ j := by
      intro j
      have h := congrFun hEq j.succ
      simpa [ratio, hX_succ] using h
    have hsum1 : ∑ j : Fin m, ((d c₁)⁻¹ * M c₁ j) * stdMat A_real j c₁.1 = (d c₁)⁻¹ := by
      calc
        ∑ j : Fin m, ((d c₁)⁻¹ * M c₁ j) * stdMat A_real j c₁.1
          = (d c₁)⁻¹ * ∑ j : Fin m, M c₁ j * basisSubMat A_real B j c₁ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by dsimp only [basisSubMat]; ring
        _ = (d c₁)⁻¹ * (M * basisSubMat A_real B) c₁ c₁ := rfl
        _ = (d c₁)⁻¹ := by rw [hLM]; simp
    have hsum2 : ∑ j : Fin m, ((d c₂)⁻¹ * M c₂ j) * stdMat A_real j c₁.1 = 0 := by
      calc
        ∑ j : Fin m, ((d c₂)⁻¹ * M c₂ j) * stdMat A_real j c₁.1
          = (d c₂)⁻¹ * ∑ j : Fin m, M c₂ j * basisSubMat A_real B j c₁ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by dsimp only [basisSubMat]; ring
        _ = (d c₂)⁻¹ * (M * basisSubMat A_real B) c₂ c₁ := rfl
        _ = 0 := by rw [hLM]; simp [Ne.symm hne]
    have heq_sums : (d c₁)⁻¹ = 0 := by
      rw [← hsum1, ← hsum2]
      exact Finset.sum_congr rfl fun j _ => by rw [hMcol j]
    exact (inv_ne_zero (ne_of_gt hd1)) heq_sums
  -- Step 3: Unique lex-minimum ratio at p₀ ∈ Ipos
  rcases exists_unique_lexMin Ipos hIpos_ne ratio hratio_inj with ⟨p₀, hp₀_Ipos, hp₀_min⟩
  have hdp₀ : 0 < d p₀ := (Finset.mem_filter.mp hp₀_Ipos).2
  refine ⟨p₀.1, ⟨p₀.2, ?_⟩, ?_⟩
  · -- Step 4: B' = insert q (B.erase p₀.1) is lex-feasible
    let B' : Finset (ScarfCol m n) := insert q (B.erase p₀.1)
    have hB'card : B'.card = m := by
      have hq_not : q ∉ B.erase p₀.1 := fun h => hq (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hq_not, Finset.card_erase_of_mem p₀.2, hBcard]
      have hpos : 0 < B.card := Finset.card_pos.mpr ⟨p₀.1, p₀.2⟩
      omega
    have hmem_of_ne_q : ∀ c : ↥B', c.1 ≠ q → c.1 ∈ B := fun c hne =>
      Finset.mem_of_mem_erase ((Finset.mem_insert.mp c.2).resolve_left hne)
    let M' : Matrix ↥B' (Fin m) 𝕜 := fun c j =>
      if hc : c.1 = q then
        (d p₀)⁻¹ * M p₀ j
      else
        let cb : ↥B := ⟨c.1, hmem_of_ne_q c hc⟩
        M cb j - d cb * (d p₀)⁻¹ * M p₀ j
    have hRM' : basisSubMat A_real B' * M' = 1 := by
      ext i j
      change ∑ c : ↥B', stdMat A_real i c.1 * M' c j = (1 : Matrix (Fin m) (Fin m) 𝕜) i j
      rw [Finset.univ_eq_attach]
      have hq_in : (⟨q, Finset.mem_insert_self q _⟩ : ↥B') ∈ B'.attach := Finset.mem_attach _ _
      rw [← Finset.add_sum_erase _ _ hq_in]
      have hq_term :
          stdMat A_real i q * M' ⟨q, Finset.mem_insert_self q _⟩ j =
            stdMat A_real i q * ((d p₀)⁻¹ * M p₀ j) := by
        simp [M']
      rw [hq_term]
      -- Reindex B'.attach.erase q to B.attach.erase p₀
      have hrest :
          ∑ c ∈ B'.attach.erase ⟨q, Finset.mem_insert_self q _⟩, stdMat A_real i c.1 * M' c j =
          ∑ c ∈ B.attach.erase p₀,
            stdMat A_real i c.1 * (M c j - d c * (d p₀)⁻¹ * M p₀ j) := by
        refine Finset.sum_bij (fun c hc => ⟨c.1, hmem_of_ne_q c (fun h =>
            (Finset.mem_erase.mp hc).1 (Subtype.ext h))⟩) ?_ ?_ ?_ ?_
        · intro c hc
          have hne : c.1 ≠ q := fun h => (Finset.mem_erase.mp hc).1 (Subtype.ext h)
          have hmem_er : c.1 ∈ B.erase p₀.1 := (Finset.mem_insert.mp c.2).resolve_left hne
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_attach _ _⟩
          intro hEq
          exact (Finset.mem_erase.mp hmem_er).1 (congrArg Subtype.val hEq)
        · intro c₁ _ c₂ _ hEq
          have hval : c₁.1 = c₂.1 := congrArg (fun x : ↥B => x.1) hEq
          exact Subtype.ext hval
        · intro c hc
          have hnep : c.1 ≠ p₀.1 := fun h => (Finset.mem_erase.mp hc).1 (Subtype.ext h)
          have hcB' : c.1 ∈ B' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hnep, c.2⟩)
          refine ⟨⟨c.1, hcB'⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_attach _ _⟩, Subtype.ext rfl⟩
          intro hEq
          have hval : c.1 = q := congrArg Subtype.val hEq
          exact hq (hval ▸ c.2)
        · intro c hc
          have hne : c.1 ≠ q := fun h => (Finset.mem_erase.mp hc).1 (Subtype.ext h)
          simp only [M', hne, ↓reduceDIte]
      rw [hrest]
      have hsplit_d : stdMat A_real i q =
          stdMat A_real i p₀.1 * d p₀ + ∑ c ∈ B.attach.erase p₀, stdMat A_real i c.1 * d c := by
        rw [← hAd i, Finset.univ_eq_attach, ← Finset.add_sum_erase _ _ (Finset.mem_attach B p₀)]
      have hsplit_M : (1 : Matrix (Fin m) (Fin m) 𝕜) i j =
          stdMat A_real i p₀.1 * M p₀ j +
            ∑ c ∈ B.attach.erase p₀, stdMat A_real i c.1 * M c j := by
        have h1 := congrFun (congrFun hRM i) j
        rw [← h1, Matrix.mul_apply, Finset.univ_eq_attach,
          ← Finset.add_sum_erase _ _ (Finset.mem_attach B p₀)]
        rfl
      rw [hsplit_d, hsplit_M]
      have hdistrib :
          ∑ c ∈ B.attach.erase p₀, stdMat A_real i c.1 * (M c j - d c * (d p₀)⁻¹ * M p₀ j) =
          (∑ c ∈ B.attach.erase p₀, stdMat A_real i c.1 * M c j) -
            (∑ c ∈ B.attach.erase p₀, stdMat A_real i c.1 * d c) * ((d p₀)⁻¹ * M p₀ j) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hdistrib]
      have hdp0_ne : d p₀ ≠ 0 := ne_of_gt hdp₀
      field_simp [hdp0_ne]
      ring
    refine ⟨hB'card, M', hRM', fun c => ?_⟩
    by_cases hcq : c.1 = q
    · have hrow : (fun col => (M' * augRHS b) c col) = ratio p₀ := by
        ext col
        change ∑ k : Fin m, M' c k * augRHS b k col =
          (d p₀)⁻¹ * ∑ k : Fin m, M p₀ k * augRHS b k col
        simp only [M', hcq, ↓reduceDIte, Finset.mul_sum, mul_assoc]
      rw [hrow]
      exact isLexPos_smul_pos (inv_pos.mpr hdp₀) (hXpos p₀)
    · let cb : ↥B := ⟨c.1, hmem_of_ne_q c hcq⟩
      have hrow : (fun col => (M' * augRHS b) c col) = X cb - d cb • ratio p₀ := by
        ext col
        change ∑ k : Fin m, M' c k * augRHS b k col =
          (∑ k : Fin m, M cb k * augRHS b k col) -
            d cb * ((d p₀)⁻¹ * ∑ k : Fin m, M p₀ k * augRHS b k col)
        simp only [M', hcq, ↓reduceDIte]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hrow]
      by_cases hdc : 0 < d cb
      · have hne : cb ≠ p₀ := by
          intro hEq
          have hmem_er : c.1 ∈ B.erase p₀.1 := (Finset.mem_insert.mp c.2).resolve_left hcq
          exact (Finset.mem_erase.mp hmem_er).1 (congrArg Subtype.val hEq)
        have hlt : LexLt (ratio p₀) (ratio cb) :=
          hp₀_min cb (Finset.mem_filter.mpr ⟨Finset.mem_univ cb, hdc⟩) hne
        have hscale : X cb - d cb • ratio p₀ = d cb • (ratio cb - ratio p₀) := by
          ext col
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ratio]
          have hdc_ne : d cb ≠ 0 := ne_of_gt hdc
          field_simp [hdc_ne]
        rw [hscale]
        exact isLexPos_smul_pos hdc hlt
      · have hle : d cb ≤ 0 := not_lt.mp hdc
        have hadd_eq : X cb - d cb • ratio p₀ = X cb + (-d cb) • ratio p₀ := by
          ext col; simp [sub_eq_add_neg]
        rw [hadd_eq]
        exact isLexPos_add_nonneg_smul (neg_nonneg.mpr hle) (hXpos cb)
          (isLexPos_smul_pos (inv_pos.mpr hdp₀) (hXpos p₀))
  · -- Step 5: Uniqueness of leaving column p
    rintro p ⟨hpB, hB''card, M'', hRM'', hX''pos⟩
    let B'' : Finset (ScarfCol m n) := insert q (B.erase p)
    let X'' : ↥B'' → Fin (m + 1) → 𝕜 := fun c col => (M'' * augRHS b) c col
    have hMA : ∀ (c : ↥B) (k : ↥B''),
        (M * basisSubMat A_real B'') c k =
          if k.1 = q then d c else if c.1 = k.1 then 1 else 0 := by
      intro c k
      by_cases hkq : k.1 = q
      · simp only [hkq, ↓reduceIte, Matrix.mul_apply, basisSubMat, d]
      · simp only [hkq, ↓reduceIte]
        have hkB : k.1 ∈ B := Finset.mem_of_mem_erase ((Finset.mem_insert.mp k.2).resolve_left hkq)
        have h := congrFun (congrFun hLM c) ⟨k.1, hkB⟩
        simp only [Matrix.mul_apply, basisSubMat, Matrix.one_apply] at h ⊢
        rw [h]
        have hiff : c = ⟨k.1, hkB⟩ ↔ c.1 = k.1 :=
          ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
        simp only [hiff]
    have hM_eq : ∀ (c : ↥B) (j : Fin m),
        M c j = ∑ k : ↥B'', (M * basisSubMat A_real B'') c k * M'' k j := by
      intro c j
      have h1 : M * (basisSubMat A_real B'' * M'') = M := by rw [hRM'', Matrix.mul_one]
      rw [← Matrix.mul_assoc] at h1
      exact (congrFun (congrFun h1 c) j).symm
    let q'' : ↥B'' := ⟨q, Finset.mem_insert_self q _⟩
    -- Equation at row p: X ⟨p, hpB⟩ = d ⟨p, hpB⟩ • X'' q''
    have hp_not_B'' : p ∉ B'' := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | her
      · exact hq hpB
      · exact (Finset.mem_erase.mp her).1 rfl
    have hMp : ∀ j : Fin m, M ⟨p, hpB⟩ j = d ⟨p, hpB⟩ * M'' q'' j := by
      intro j
      rw [hM_eq ⟨p, hpB⟩ j]
      rw [Finset.univ_eq_attach, ← Finset.add_sum_erase _ _ (Finset.mem_attach B'' q'')]
      have hqterm : (M * basisSubMat A_real B'') ⟨p, hpB⟩ q'' * M'' q'' j =
          d ⟨p, hpB⟩ * M'' q'' j := by
        rw [hMA ⟨p, hpB⟩ q'']; simp [q'']
      have hrest0 : ∑ k ∈ B''.attach.erase q'',
          (M * basisSubMat A_real B'') ⟨p, hpB⟩ k * M'' k j = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkq : k.1 ≠ q := fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext h)
        have hpk : p ≠ k.1 := fun h => hp_not_B'' (h ▸ k.2)
        rw [hMA ⟨p, hpB⟩ k]
        simp [hkq, hpk]
      rw [hqterm, hrest0, add_zero]
    have hXp : X ⟨p, hpB⟩ = d ⟨p, hpB⟩ • X'' q'' := by
      ext col
      change ∑ j : Fin m, M ⟨p, hpB⟩ j * augRHS b j col =
        d ⟨p, hpB⟩ * ∑ j : Fin m, M'' q'' j * augRHS b j col
      simp_rw [hMp, Finset.mul_sum, mul_assoc]
    have hdp_pos : 0 < d ⟨p, hpB⟩ := pos_of_isLexPos_smul (hX''pos q'') (hXp ▸ hXpos ⟨p, hpB⟩)
    have hXq'' : X'' q'' = ratio ⟨p, hpB⟩ := by
      ext col
      have h := congrFun hXp col
      simp only [Pi.smul_apply, smul_eq_mul, ratio] at h ⊢
      have hne : d ⟨p, hpB⟩ ≠ 0 := ne_of_gt hdp_pos
      field_simp [hne] at h ⊢
      linarith
    -- Suppose p ≠ p₀.1; then p₀.1 ∈ B'' gives LexLt (ratio ⟨p, hpB⟩) (ratio p₀), contradiction!
    by_contra hnep
    have hp0_in : p₀.1 ∈ B'' :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hnep, p₀.2⟩)
    let p0'' : ↥B'' := ⟨p₀.1, hp0_in⟩
    have hMp0 : ∀ j : Fin m, M p₀ j = M'' p0'' j + d p₀ * M'' q'' j := by
      intro j
      rw [hM_eq p₀ j, Finset.univ_eq_attach,
        ← Finset.add_sum_erase _ _ (Finset.mem_attach B'' q'')]
      have hqterm : (M * basisSubMat A_real B'') p₀ q'' * M'' q'' j = d p₀ * M'' q'' j := by
        rw [hMA p₀ q'']; simp [q'']
      have hp0_in_er : p0'' ∈ B''.attach.erase q'' :=
        Finset.mem_erase.mpr
          ⟨fun h => by
            have hval : p₀.1 = q := congrArg Subtype.val h
            exact hq (hval ▸ p₀.2),
           Finset.mem_attach _ _⟩
      rw [← Finset.add_sum_erase _ _ hp0_in_er]
      have hp0term : (M * basisSubMat A_real B'') p₀ p0'' * M'' p0'' j = M'' p0'' j := by
        have hne : p0''.1 ≠ q := fun h => hq (h ▸ p₀.2)
        rw [hMA p₀ p0'']; simp [hne, p0'']
      have hrest0 : ∑ k ∈ (B''.attach.erase q'').erase p0'',
          (M * basisSubMat A_real B'') p₀ k * M'' k j = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkp0 : p₀.1 ≠ k.1 := fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext h.symm)
        have hkq : k.1 ≠ q := fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Subtype.ext h)
        rw [hMA p₀ k]
        simp [hkq, hkp0]
      rw [hqterm, hp0term, hrest0, add_zero, add_comm]
    have hXp0 : X'' p0'' = d p₀ • (ratio p₀ - ratio ⟨p, hpB⟩) := by
      ext col
      have hsum : X p₀ col = X'' p0'' col + d p₀ * X'' q'' col := by
        change ∑ j : Fin m, M p₀ j * augRHS b j col =
          (∑ j : Fin m, M'' p0'' j * augRHS b j col) +
            d p₀ * ∑ j : Fin m, M'' q'' j * augRHS b j col
        simp_rw [hMp0, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [hXq''] at hsum
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ratio] at hsum ⊢
      have hne : d p₀ ≠ 0 := ne_of_gt hdp₀
      have hnep_d : d ⟨p, hpB⟩ ≠ 0 := ne_of_gt hdp_pos
      field_simp [hne, hnep_d] at hsum ⊢
      linarith
    have hlt_bad : LexLt (ratio ⟨p, hpB⟩) (ratio p₀) := by
      have hpos : IsLexPos (X'' p0'') := hX''pos p0''
      rw [hXp0] at hpos
      have hinv := isLexPos_smul_pos (inv_pos.mpr hdp₀) hpos
      have heq : (d p₀)⁻¹ • (d p₀ • (ratio p₀ - ratio ⟨p, hpB⟩)) =
          ratio p₀ - ratio ⟨p, hpB⟩ := by
        ext col
        simp [inv_mul_cancel_left₀ (ne_of_gt hdp₀)]
      rwa [heq] at hinv
    have hlt_good : LexLt (ratio p₀) (ratio ⟨p, hpB⟩) :=
      hp₀_min ⟨p, hpB⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdp_pos⟩)
        (fun h => hnep (congrArg Subtype.val h))
    exact lexLt_asymm hlt_good hlt_bad

/-- An `m`-element column set `O` is dominating for ordinal matrix `C` if every column `w` is
dominated by `O` in some row `i` (`∀ k ∈ O, C i w ≤ C i k`). -/
def IsDominating {m n : ℕ} (C : Fin m → ScarfCol m n → ℕ) (O : Finset (ScarfCol m n)) : Prop :=
  O.card = m ∧ ∀ w : ScarfCol m n, ∃ i : Fin m, ∀ k ∈ O, C i w ≤ C i k

/-- Unique minimizer of `C i` on a nonempty column set `O`. -/
private noncomputable def rowMin {m n : ℕ} (C : Fin m → ScarfCol m n → ℕ)
    (O : Finset (ScarfCol m n)) (hO : O.Nonempty) (i : Fin m) : ScarfCol m n :=
  Classical.choose (Finset.exists_min_image O (C i) hO)

private lemma rowMin_mem {m n : ℕ} (C : Fin m → ScarfCol m n → ℕ)
    {O : Finset (ScarfCol m n)} (hO : O.Nonempty) (i : Fin m) :
    rowMin C O hO i ∈ O :=
  (Classical.choose_spec (Finset.exists_min_image O (C i) hO)).1

private lemma rowMin_le {m n : ℕ} (C : Fin m → ScarfCol m n → ℕ)
    {O : Finset (ScarfCol m n)} (hO : O.Nonempty) (i : Fin m) {k : ScarfCol m n} (hk : k ∈ O) :
    C i (rowMin C O hO i) ≤ C i k :=
  (Classical.choose_spec (Finset.exists_min_image O (C i) hO)).2 k hk

private lemma eq_rowMin_of_le {m n : ℕ} {C : Fin m → ScarfCol m n → ℕ}
    (hCinj : ∀ i, Function.Injective (C i))
    {O : Finset (ScarfCol m n)} (hO : O.Nonempty) (i : Fin m) {k : ScarfCol m n}
    (hk : k ∈ O) (hle : ∀ y ∈ O, C i k ≤ C i y) : k = rowMin C O hO i := by
  apply hCinj i
  exact le_antisymm (hle _ (rowMin_mem C hO i)) (rowMin_le C hO i hk)

private lemma rowMin_bijective_of_isDominating {m n : ℕ} {C : Fin m → ScarfCol m n → ℕ}
    (hCinj : ∀ i, Function.Injective (C i))
    {O : Finset (ScarfCol m n)} (hO : IsDominating C O) (hOne : O.Nonempty) :
    Function.Bijective (fun i : Fin m => (⟨rowMin C O hOne i, rowMin_mem C hOne i⟩ : ↥O)) := by
  have hsurj : Function.Surjective
      (fun i : Fin m => (⟨rowMin C O hOne i, rowMin_mem C hOne i⟩ : ↥O)) := by
    rintro ⟨u, hu⟩
    rcases hO.2 u with ⟨i, hi⟩
    exact ⟨i, Subtype.ext (eq_rowMin_of_le hCinj hOne i hu hi).symm⟩
  have hcard : Fintype.card (Fin m) = Fintype.card ↥O := by simp [hO.1]
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩

/-- Initial dominating set `O₀ = (S \ {0}) ∪ {j₀}` where `j₀ ∈ Fin n` maximizes row `0`'s
ordinal value among real columns. -/
private noncomputable def initDomSet {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜) (rank : Fin m → Fin n → ℕ)
    (hm : 0 < m) (hn : 0 < n) : Finset (ScarfCol m n) :=
  let C := scarfOrdinal A_real rank
  let i0 : Fin m := ⟨0, hm⟩
  let j₀ : Fin n := Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun j => C i0 (Sum.inr j))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
  insert (Sum.inr j₀) ((slackBasis m n).erase (Sum.inl i0))

private lemma initDomSet_spec {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜) (rank : Fin m → Fin n → ℕ)
    (hm : 0 < m) (hn : 0 < n) :
    let C := scarfOrdinal A_real rank
    let s₀ : ScarfCol m n := Sum.inl ⟨0, hm⟩
    let O₀ := initDomSet A_real rank hm hn
    IsDominating C O₀ ∧ s₀ ∉ O₀ ∧ (slackBasis m n).erase s₀ ⊆ O₀ ∧
    ∀ O : Finset (ScarfCol m n), IsDominating C O → (slackBasis m n).erase s₀ ⊆ O → O = O₀ := by
  dsimp only
  set C := scarfOrdinal A_real rank
  let i0 : Fin m := ⟨0, hm⟩
  let s₀ : ScarfCol m n := Sum.inl i0
  let j₀ : Fin n := Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun j => C i0 (Sum.inr j))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
  have hj₀_max : ∀ j : Fin n, C i0 (Sum.inr j) ≤ C i0 (Sum.inr j₀) := fun j =>
    (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun j => C i0 (Sum.inr j)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)).2 j (Finset.mem_univ j)
  let O₀ : Finset (ScarfCol m n) := insert (Sum.inr j₀) ((slackBasis m n).erase s₀)
  have hnot_er : (Sum.inr j₀ : ScarfCol m n) ∉ (slackBasis m n).erase s₀ := by
    intro h
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase h) with ⟨s, _, hs⟩
    cases hs
  have hO₀_card : O₀.card = m := by
    rw [Finset.card_insert_of_notMem hnot_er,
      Finset.card_erase_of_mem (mem_slackBasis i0), card_slackBasis]
    omega
  have hO₀_dom : IsDominating C O₀ := by
    refine ⟨hO₀_card, fun w => ?_⟩
    rcases w with s | j
    · by_cases hs : s = i0
      · subst hs
        exact ⟨i0, fun k _ => by dsimp only [C]; rw [scarfOrdinal_tier0]; exact Nat.zero_le _⟩
      · exact ⟨s, fun k _ => by dsimp only [C]; rw [scarfOrdinal_tier0]; exact Nat.zero_le _⟩
    · refine ⟨i0, fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk_er
      · exact hj₀_max j
      · rcases Finset.mem_erase.mp hk_er with ⟨hks₀, hks⟩
        rcases Finset.mem_image.mp hks with ⟨s, _, rfl⟩
        have hsi : s ≠ i0 := fun h => hks₀ (congrArg Sum.inl h)
        exact le_of_lt (scarfOrdinal_real_lt_otherSlack A_real rank i0 s hsi j)
  have hs₀_not : s₀ ∉ O₀ := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · simp only [s₀] at h1; cases h1
    · exact (Finset.mem_erase.mp h2).1 rfl
  refine ⟨hO₀_dom, hs₀_not, Finset.subset_insert _ _, fun O hO hsub => ?_⟩
  have hdiff_card : (O \ (slackBasis m n).erase s₀).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hO.1,
      Finset.card_erase_of_mem (mem_slackBasis i0), card_slackBasis]
    omega
  rcases Finset.card_eq_one.mp hdiff_card with ⟨w, hw⟩
  have hwO : w ∈ O := (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).1
  have hw_not : w ∉ (slackBasis m n).erase s₀ :=
    (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).2
  have hOeq : O = insert w ((slackBasis m n).erase s₀) := by
    ext x
    constructor
    · intro hx
      by_cases hx' : x ∈ (slackBasis m n).erase s₀
      · exact Finset.mem_insert_of_mem hx'
      · have : x ∈ O \ (slackBasis m n).erase s₀ := Finset.mem_sdiff.mpr ⟨hx, hx'⟩
        rw [hw, Finset.mem_singleton] at this
        rw [this]
        exact Finset.mem_insert_self w _
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hwO
      · exact hsub hx'
  -- w cannot be Sum.inl s (if s ≠ i0 then in erase; if s = i0 then O = S doesn't dominate j₀)
  rcases w with s | j
  · exfalso
    by_cases hs : s = i0
    · subst hs
      rcases hO.2 (Sum.inr j₀) with ⟨i, hi⟩
      have hi_mem : Sum.inl i ∈ O := by
        rw [hOeq]
        by_cases hii : i = i0
        · subst hii; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun h => hii (Sum.inl_injective h), mem_slackBasis i⟩)
      have hle := hi (Sum.inl i) hi_mem
      dsimp only [C] at hle
      rw [scarfOrdinal_tier0] at hle
      have hWpos := scarfOrdinal_weight_pos rank
      by_cases hp : 0 < A_real i j₀
      · have := scarfOrdinal_tier1_bounds A_real rank i j₀ hp; omega
      · have := scarfOrdinal_tier2_bounds A_real rank i j₀ hp; omega
    · exact hw_not (Finset.mem_erase.mpr
        ⟨fun h => hs (Sum.inl_injective h), mem_slackBasis s⟩)
  · -- O dominates Sum.inr j₀ in some row i; for i ≠ i0, Sum.inl i ∈ O gives tier 0 < tier 1/2
    rcases hO.2 (Sum.inr j₀) with ⟨i, hi⟩
    have hii0 : i = i0 := by
      by_contra hne
      have hi_mem : Sum.inl i ∈ O := hsub (Finset.mem_erase.mpr
        ⟨fun h => hne (Sum.inl_injective h), mem_slackBasis i⟩)
      have hle := hi (Sum.inl i) hi_mem
      dsimp only [C] at hle
      rw [scarfOrdinal_tier0] at hle
      have hWpos := scarfOrdinal_weight_pos rank
      by_cases hp : 0 < A_real i j₀
      · have := scarfOrdinal_tier1_bounds A_real rank i j₀ hp; omega
      · have := scarfOrdinal_tier2_bounds A_real rank i j₀ hp; omega
    subst hii0
    have hle : C i0 (Sum.inr j₀) ≤ C i0 (Sum.inr j) := hi (Sum.inr j) hwO
    have heq : C i0 (Sum.inr j) = C i0 (Sum.inr j₀) := le_antisymm (hj₀_max j) hle
    have hjeq : Sum.inr j = (Sum.inr j₀ : ScarfCol m n) := scarfOrdinal_injective A_real rank i0 heq
    exact hOeq.trans (by rw [hjeq]; rfl)

/-- **Lemma A2.2 (`ordinal_replace_exact_involution`)**: Exact Király–Pap / Scarf ordinal
replacement involution. For `m ≥ 2`, `n ≥ 1`, any dominating set `O` containing an `(m - 1)`-set
`O'` with `s₀ ∉ O'` and `O' ≠ S \ {s₀}`, there exists a **unique** other dominating set `O₂ ≠ O`
containing `O'`. -/
theorem ordinal_replace_exact_involution {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜)
    (rank : Fin m → Fin n → ℕ) (hm : 2 ≤ m)
    {O O' : Finset (ScarfCol m n)}
    (hO : IsDominating (scarfOrdinal A_real rank) O)
    (hO'sub : O' ⊆ O) (hO'card : O'.card = m - 1)
    (hs₀_not : Sum.inl ⟨0, by omega⟩ ∉ O')
    (hO'ne : O' ≠ (slackBasis m n).erase (Sum.inl ⟨0, by omega⟩)) :
    ∃! O₂ : Finset (ScarfCol m n),
      IsDominating (scarfOrdinal A_real rank) O₂ ∧ O' ⊆ O₂ ∧ O₂ ≠ O := by
  classical
  set C := scarfOrdinal A_real rank
  have hCinj : ∀ i, Function.Injective (C i) := scarfOrdinal_injective A_real rank
  have hOne : O.Nonempty := Finset.card_pos.mp (by rw [hO.1]; omega)
  have hO'ne_emp : O'.Nonempty := Finset.card_pos.mp (by omega)
  -- Extract unique q ∈ O \ O'
  have hdiff : (O \ O').card = 1 := by
    rw [Finset.card_sdiff_of_subset hO'sub, hO.1, hO'card]; omega
  rcases Finset.card_eq_one.mp hdiff with ⟨q, hq⟩
  have hqO : q ∈ O := (Finset.mem_sdiff.mp (hq ▸ Finset.mem_singleton_self q)).1
  have hqO' : q ∉ O' := (Finset.mem_sdiff.mp (hq ▸ Finset.mem_singleton_self q)).2
  have hO_eq : O = insert q O' := by
    ext x
    constructor
    · intro hx
      by_cases hx' : x ∈ O'
      · exact Finset.mem_insert_of_mem hx'
      · have : x ∈ O \ O' := Finset.mem_sdiff.mpr ⟨hx, hx'⟩
        rw [hq, Finset.mem_singleton] at this
        exact this ▸ Finset.mem_insert_self q O'
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hqO
      · exact hO'sub hx'
  -- Bijection i ↦ rowMin C O hOne i
  have hbij := rowMin_bijective_of_isDominating hCinj hO hOne
  rcases hbij.2 ⟨q, hqO⟩ with ⟨iStar, hiStar_sub⟩
  have hiStar : rowMin C O hOne iStar = q := congrArg Subtype.val hiStar_sub
  -- For i ≠ iStar, rowMin C O' i = rowMin C O i ∈ O'
  have hrowMin_eq : ∀ i : Fin m, i ≠ iStar → rowMin C O' hO'ne_emp i = rowMin C O hOne i := by
    intro i hi
    have hmemO : rowMin C O hOne i ∈ O := rowMin_mem C hOne i
    have hneq : rowMin C O hOne i ≠ q := by
      intro hEq
      have hsub : (⟨rowMin C O hOne i, hmemO⟩ : ↥O) =
          ⟨rowMin C O hOne iStar, rowMin_mem C hOne iStar⟩ :=
        Subtype.ext (hEq.trans hiStar.symm)
      exact hi (hbij.1 hsub)
    have hmemO' : rowMin C O hOne i ∈ O' := by
      have hmem_ins : rowMin C O hOne i ∈ insert q O' := (Finset.ext_iff.mp hO_eq _).mp hmemO
      exact (Finset.mem_insert.mp hmem_ins).resolve_left hneq
    exact (eq_rowMin_of_le hCinj hO'ne_emp i hmemO'
      (fun y hy => rowMin_le C hOne i (hO'sub hy))).symm
  -- Find unique i₂ ≠ iStar with rowMin C O' i₂ = rowMin C O' iStar
  set w₀ := rowMin C O' hO'ne_emp iStar
  have hw₀O' : w₀ ∈ O' := rowMin_mem C hO'ne_emp iStar
  rcases hbij.2 ⟨w₀, hO'sub hw₀O'⟩ with ⟨i₂, hi₂_sub⟩
  have hi₂_O : rowMin C O hOne i₂ = w₀ := congrArg Subtype.val hi₂_sub
  have hi₂_ne : i₂ ≠ iStar := by
    intro hEq
    subst hEq
    rw [hiStar] at hi₂_O
    exact hqO' (hi₂_O ▸ hw₀O')
  have hi₂_O' : rowMin C O' hO'ne_emp i₂ = w₀ := (hrowMin_eq i₂ hi₂_ne).trans hi₂_O
  -- Every u ∈ O' equals rowMin C O' i for a unique i ≠ iStar (and also for some i ≠ i₂)
  have hO'_cover_ne_i2 : ∀ u ∈ O', ∃ i : Fin m, i ≠ i₂ ∧ rowMin C O' hO'ne_emp i = u := by
    intro u hu
    by_cases huw : u = w₀
    · exact ⟨iStar, hi₂_ne.symm, huw.symm⟩
    · rcases hbij.2 ⟨u, hO'sub hu⟩ with ⟨i, hi_sub⟩
      have hiO : rowMin C O hOne i = u := congrArg Subtype.val hi_sub
      have hi_ne_star : i ≠ iStar := by
        intro hEq; subst hEq; rw [hiStar] at hiO; exact hqO' (hiO ▸ hu)
      have hi_ne_2 : i ≠ i₂ := by
        intro hEq; subst hEq; exact huw (hiO.symm.trans hi₂_O)
      exact ⟨i, hi_ne_2, (hrowMin_eq i hi_ne_star).trans hiO⟩
  -- O' dominates every w : ScarfCol m n
  have hO'_dom : ∀ w : ScarfCol m n, ∃ i : Fin m, C i w ≤ C i (rowMin C O' hO'ne_emp i) := by
    intro w
    rcases hO.2 w with ⟨i, hi⟩
    exact ⟨i, hi (rowMin C O' hO'ne_emp i) (hO'sub (rowMin_mem C hO'ne_emp i))⟩
  -- Define candidate set D := {w | ∀ i ≠ i₂, C i (rowMin C O' i) < C i w}
  let D : Finset (ScarfCol m n) :=
    Finset.univ.filter (fun w => ∀ i : Fin m, i ≠ i₂ → C i (rowMin C O' hO'ne_emp i) < C i w)
  -- Show O' contains at least one real column Sum.inr j₀
  have hex_real : ∃ j : Fin n, Sum.inr j ∈ O' := by
    by_contra hno
    push Not at hno
    have hsubS : O' ⊆ (slackBasis m n).erase (Sum.inl ⟨0, by omega⟩) := by
      intro w hw
      rcases w with s | j
      · refine Finset.mem_erase.mpr ⟨?_, mem_slackBasis s⟩
        intro hEq
        exact hs₀_not (hEq ▸ hw)
      · exact absurd hw (hno j)
    have hcardS : ((slackBasis m n).erase (Sum.inl ⟨0, by omega⟩)).card = m - 1 := by
      rw [Finset.card_erase_of_mem (mem_slackBasis ⟨0, by omega⟩), card_slackBasis]
    have heq := Finset.eq_of_subset_of_card_le hsubS (by omega)
    exact hO'ne heq
  rcases hex_real with ⟨j_real, hj_real⟩
  -- D is nonempty because Sum.inl i₂ ∈ D
  have hD_ne : D.Nonempty := by
    refine ⟨Sum.inl i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩⟩
    have hle : C i (rowMin C O' hO'ne_emp i) ≤ C i (Sum.inr j_real) :=
      rowMin_le C hO'ne_emp i hj_real
    have hlt := scarfOrdinal_real_lt_otherSlack A_real rank i i₂ hi.symm j_real
    exact lt_of_le_of_lt hle hlt
  -- Every w ∈ D satisfies w ∉ O' and C i₂ w < C i₂ w₀
  have hD_lt : ∀ w ∈ D, w ∉ O' ∧ C i₂ w < C i₂ w₀ := by
    intro w hw
    have hwD := (Finset.mem_filter.mp hw).2
    have hnotO' : w ∉ O' := by
      intro hwO'
      rcases hO'_cover_ne_i2 w hwO' with ⟨i, hi, hri⟩
      have hlt := hwD i hi
      rw [hri] at hlt
      exact lt_irrefl _ hlt
    refine ⟨hnotO', ?_⟩
    rcases hO'_dom w with ⟨i, hi⟩
    have hii2 : i = i₂ := by
      by_contra hne
      exact not_lt_of_ge hi (hwD i hne)
    rw [hii2, hi₂_O'] at hi
    exact lt_of_le_of_ne hi (fun hEq => hnotO' ((hCinj i₂ hEq) ▸ hw₀O'))
  -- Pick q_new = argmax_{w ∈ D} C i₂ w
  let q_new : ScarfCol m n := Classical.choose (Finset.exists_max_image D (C i₂) hD_ne)
  have hqnew_D : q_new ∈ D := (Classical.choose_spec (Finset.exists_max_image D (C i₂) hD_ne)).1
  have hqnew_max : ∀ w ∈ D, C i₂ w ≤ C i₂ q_new :=
    (Classical.choose_spec (Finset.exists_max_image D (C i₂) hD_ne)).2
  have hqnew_notO' : q_new ∉ O' := (hD_lt q_new hqnew_D).1
  have hqnew_lt_w0 : C i₂ q_new < C i₂ w₀ := (hD_lt q_new hqnew_D).2
  have hqnew_ne_q : q_new ≠ q := by
    intro hEq
    -- q is NOT < w₀ in row i₂ because w₀ = rowMin C O i₂ ≤ q!
    have hle : C i₂ w₀ ≤ C i₂ q := hi₂_O ▸ rowMin_le C hOne i₂ hqO
    rw [hEq] at hqnew_lt_w0
    omega
  let O_new : Finset (ScarfCol m n) := insert q_new O'
  have hOnew_dom : IsDominating C O_new := by
    refine ⟨by rw [Finset.card_insert_of_notMem hqnew_notO', hO'card]; omega, fun w => ?_⟩
    by_cases hwD : w ∈ D
    · refine ⟨i₂, fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hkO'
      · exact hqnew_max w hwD
      · have h1 := hqnew_max w hwD
        have h2 : C i₂ w₀ ≤ C i₂ k := hi₂_O' ▸ rowMin_le C hO'ne_emp i₂ hkO'
        omega
    · have hex : ∃ i : Fin m, i ≠ i₂ ∧ C i w ≤ C i (rowMin C O' hO'ne_emp i) := by
        by_contra hno
        push Not at hno
        exact hwD (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hno⟩)
      rcases hex with ⟨i, hi, hle⟩
      refine ⟨i, fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hkO'
      · exact le_trans hle (le_of_lt ((Finset.mem_filter.mp hqnew_D).2 i hi))
      · exact le_trans hle (rowMin_le C hO'ne_emp i hkO')
  have hOnew_ne_O : O_new ≠ O := by
    intro hEq
    have hmem : q_new ∈ O := hEq ▸ Finset.mem_insert_self q_new O'
    rw [hO_eq] at hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact hqnew_ne_q h1
    · exact hqnew_notO' h2
  refine ⟨O_new, ⟨hOnew_dom, Finset.subset_insert q_new O', hOnew_ne_O⟩, ?_⟩
  -- Uniqueness: any dominating O₂ ⊇ O' with O₂ ≠ O must equal O_new
  rintro O₂ ⟨hO₂_dom, hO'sub₂, hO₂_ne⟩
  have hdiff₂ : (O₂ \ O').card = 1 := by
    rw [Finset.card_sdiff_of_subset hO'sub₂, hO₂_dom.1, hO'card]; omega
  rcases Finset.card_eq_one.mp hdiff₂ with ⟨y, hy⟩
  have hyO₂ : y ∈ O₂ := (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).1
  have hyO' : y ∉ O' := (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).2
  have hO₂_eq : O₂ = insert y O' := by
    ext x
    constructor
    · intro hx
      by_cases hx' : x ∈ O'
      · exact Finset.mem_insert_of_mem hx'
      · have : x ∈ O₂ \ O' := Finset.mem_sdiff.mpr ⟨hx, hx'⟩
        rw [hy, Finset.mem_singleton] at this
        exact this ▸ Finset.mem_insert_self y O'
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hyO₂
      · exact hO'sub₂ hx'
  have hy_ne_q : y ≠ q := fun h => hO₂_ne (by rw [hO₂_eq, hO_eq, h])
  have hO₂_ne_emp : O₂.Nonempty := Finset.card_pos.mp (by rw [hO₂_dom.1]; omega)
  have hbij₂ := rowMin_bijective_of_isDominating hCinj hO₂_dom hO₂_ne_emp
  rcases hbij₂.2 ⟨y, hyO₂⟩ with ⟨iy, hiy_sub⟩
  have hiy : rowMin C O₂ hO₂_ne_emp iy = y := congrArg Subtype.val hiy_sub
  -- For i ≠ iy, rowMin C O₂ i = rowMin C O' i AND C i (rowMin C O' i) < C i y
  have hrowMin₂ : ∀ i : Fin m, i ≠ iy →
      rowMin C O₂ hO₂_ne_emp i = rowMin C O' hO'ne_emp i ∧
      C i (rowMin C O' hO'ne_emp i) < C i y := by
    intro i hi
    have hmem₂ := rowMin_mem C hO₂_ne_emp i
    have hney : rowMin C O₂ hO₂_ne_emp i ≠ y := by
      intro hEq
      have hsub : (⟨rowMin C O₂ hO₂_ne_emp i, hmem₂⟩ : ↥O₂) =
          ⟨rowMin C O₂ hO₂_ne_emp iy, rowMin_mem C hO₂_ne_emp iy⟩ :=
        Subtype.ext (hEq.trans hiy.symm)
      exact hi (hbij₂.1 hsub)
    have hmemO' : rowMin C O₂ hO₂_ne_emp i ∈ O' := by
      have hmem_ins : rowMin C O₂ hO₂_ne_emp i ∈ insert y O' :=
        (Finset.ext_iff.mp hO₂_eq _).mp hmem₂
      exact (Finset.mem_insert.mp hmem_ins).resolve_left hney
    have heq : rowMin C O₂ hO₂_ne_emp i = rowMin C O' hO'ne_emp i :=
      eq_rowMin_of_le hCinj hO'ne_emp i hmemO' (fun z hz => rowMin_le C hO₂_ne_emp i (hO'sub₂ hz))
    have hlt : C i (rowMin C O' hO'ne_emp i) < C i y := by
      rw [← heq]
      exact lt_of_le_of_ne (rowMin_le C hO₂_ne_emp i hyO₂) (fun h => hney (hCinj i h))
    exact ⟨heq, hlt⟩
  -- Since i ↦ rowMin C O₂ i is injective on Fin m \ {iy}, iy must be iStar or i₂!
  have hiy_cases : iy = iStar ∨ iy = i₂ := by
    by_contra hneither
    push Not at hneither
    have h1 := (hrowMin₂ iStar hneither.1.symm).1
    have h2 := (hrowMin₂ i₂ hneither.2.symm).1
    have hcol : (⟨rowMin C O₂ hO₂_ne_emp iStar, rowMin_mem C hO₂_ne_emp iStar⟩ : ↥O₂) =
        ⟨rowMin C O₂ hO₂_ne_emp i₂, rowMin_mem C hO₂_ne_emp i₂⟩ :=
      Subtype.ext (show rowMin C O₂ hO₂_ne_emp iStar = rowMin C O₂ hO₂_ne_emp i₂ by
        rw [h1, h2, hi₂_O'])
    exact hi₂_ne.symm (hbij₂.1 hcol)
  rcases hiy_cases with hiy_eq | hiy_eq
  · subst iy
    -- If iy = iStar, O₂ dominates q in row iStar and O dominates y in row iStar → y = q!
    exfalso
    rcases hO₂_dom.2 q with ⟨i, hi⟩
    have hii : i = iStar := by
      by_contra hne
      have hmin_eq : rowMin C O₂ hO₂_ne_emp i = rowMin C O hOne i :=
        (hrowMin₂ i hne).1.trans (hrowMin_eq i hne)
      have hle_q := hi (rowMin C O₂ hO₂_ne_emp i) (rowMin_mem C hO₂_ne_emp i)
      rw [hmin_eq] at hle_q
      have hq_le := rowMin_le C hOne i hqO
      have hEq : q = rowMin C O hOne i := hCinj i (le_antisymm hle_q hq_le)
      have hsub : (⟨rowMin C O hOne i, rowMin_mem C hOne i⟩ : ↥O) =
          ⟨rowMin C O hOne iStar, rowMin_mem C hOne iStar⟩ :=
        Subtype.ext (hEq.symm.trans hiStar.symm)
      exact hne (hbij.1 hsub)
    rw [hii] at hi
    have hqy : C iStar q ≤ C iStar y := hi y hyO₂
    -- Also O dominates y in row iStar!
    rcases hO.2 y with ⟨j, hj⟩
    have hji : j = iStar := by
      by_contra hne
      have h1 := (hrowMin₂ j hne).2
      have h2 := hj (rowMin C O' hO'ne_emp j) (hO'sub (rowMin_mem C hO'ne_emp j))
      omega
    rw [hji] at hj
    have hyq : C iStar y ≤ C iStar q := hj q hqO
    exact hy_ne_q (hCinj iStar (le_antisymm hyq hqy))
  · subst iy
    -- iy = i₂: then y ∈ D and O₂ dominates q_new in row i₂, so y = q_new!
    have hyD : y ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun i hi => (hrowMin₂ i hi).2⟩
    have hy_le : C i₂ y ≤ C i₂ q_new := hqnew_max y hyD
    rcases hO₂_dom.2 q_new with ⟨i, hi⟩
    have hii2 : i = i₂ := by
      by_contra hne
      have h1 := (Finset.mem_filter.mp hqnew_D).2 i hne
      have h2 := hi (rowMin C O' hO'ne_emp i) (hO'sub₂ (rowMin_mem C hO'ne_emp i))
      omega
    rw [hii2] at hi
    have hq_le : C i₂ q_new ≤ C i₂ y := hi y hyO₂
    have hyeq : y = q_new := hCinj i₂ (le_antisymm hy_le hq_le)
    rw [hO₂_eq, hyeq]

private lemma card_deg_one_even_of_symm_irrefl {V : Type*} [Fintype V]
    (Adj : V → V → Prop) [DecidableRel Adj]
    (hsymm : ∀ u v, Adj u v → Adj v u) (hirrefl : ∀ u, ¬ Adj u u)
    (P : V → Prop) [DecidablePred P]
    (hdeg : ∀ u : V, (Finset.univ.filter (Adj u)).card = if P u then 1 else 2) :
    (Finset.univ.filter P).card % 2 = 0 := by
  let : DecidableEq V := Classical.decEq V
  let G : SimpleGraph V := { Adj := Adj, symm := ⟨hsymm⟩, loopless := ⟨hirrefl⟩ }
  have hdegG : ∀ u : V, G.degree u = if P u then 1 else 2 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hdeg u]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset, G]
  have hshake : ∑ u : V, G.degree u = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hsum_mod : (∑ u : V, G.degree u) % 2 = 0 := by rw [hshake]; omega
  have hsum_zmod : (∑ u : V, (G.degree u : ZMod 2)) = 0 := by
    rw [← Nat.cast_sum]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hsum_mod)
  have hdeg_zmod : ∑ u : V, (G.degree u : ZMod 2) = ((Finset.univ.filter P).card : ZMod 2) := by
    have hterm : ∀ u : V, (G.degree u : ZMod 2) = if P u then (1 : ZMod 2) else 0 := by
      intro u; rw [hdegG u]; split_ifs
      · simp
      · decide
    rw [Finset.sum_congr rfl (fun u _ => hterm u), Finset.sum_boole]
  rw [hsum_zmod] at hdeg_zmod
  have hdvd : 2 ∣ (Finset.univ.filter P).card := (ZMod.natCast_eq_zero_iff _ _).mp hdeg_zmod.symm
  omega

/-- **Theorem A2.3a (`scarf_odd_solutions`, Király–Pap Degree-1/2 Graph-Parity Theorem)**:
For every `m ≥ 2`, `n ≥ 1`, nonnegative matrix `A_real` with no zero column, strictly positive
`b`, and arbitrary row preference ranks `rank`, the number of dominating lex-feasible bases is
**odd** (hence at least one exists). -/
theorem scarf_odd_solutions {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (rank : Fin m → Fin n → ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hAnonneg : ∀ i j, 0 ≤ A_real i j) (hcol : ∀ j : Fin n, ∃ i : Fin m, 0 < A_real i j)
    (hb : ∀ i : Fin m, 0 < b i) :
    Nat.card {B : Finset (ScarfCol m n) //
      IsLexFeasibleBasis A_real b B ∧ IsDominating (scarfOrdinal A_real rank) B} % 2 = 1 := by
  classical
  set C := scarfOrdinal A_real rank
  let i0 : Fin m := ⟨0, by omega⟩
  let s₀ : ScarfCol m n := Sum.inl i0
  let S : Finset (ScarfCol m n) := slackBasis m n
  let O₀ : Finset (ScarfCol m n) := initDomSet A_real rank (by omega) (by omega)
  have hO₀_spec := initDomSet_spec A_real rank (by omega) (by omega)
  -- S is never dominating (since n ≥ 1)
  have hS_not_dom : ¬ IsDominating C S := by
    intro hS
    rcases hS.2 (Sum.inr ⟨0, by omega⟩) with ⟨i, hi⟩
    have hle := hi (Sum.inl i) (mem_slackBasis i)
    dsimp only [C] at hle
    rw [scarfOrdinal_tier0] at hle
    have hWpos := scarfOrdinal_weight_pos rank
    by_cases hp : 0 < A_real i ⟨0, by omega⟩
    · have := scarfOrdinal_tier1_bounds A_real rank i ⟨0, by omega⟩ hp; omega
    · have := scarfOrdinal_tier2_bounds A_real rank i ⟨0, by omega⟩ hp; omega
  -- Vertex type V = Type 2 (B = O) ⊔ Type 1 (s₀ ∈ B, s₀ ∉ O, B.erase s₀ ⊆ O)
  let IsVert : Finset (ScarfCol m n) × Finset (ScarfCol m n) → Prop := fun p =>
    IsLexFeasibleBasis A_real b p.1 ∧ IsDominating C p.2 ∧
      (p.1 = p.2 ∨ (s₀ ∈ p.1 ∧ s₀ ∉ p.2 ∧ p.1.erase s₀ ⊆ p.2))
  let V := { p : Finset (ScarfCol m n) × Finset (ScarfCol m n) // IsVert p }
  -- Define Király–Pap adjacency on V with disjoint LP-edges and Ordinal-edges
  let lpAdj : V → V → Prop := fun u v =>
    u.1.2 = v.1.2 ∧ u.1.1 ≠ v.1.1 ∧ u.1.1 ∪ v.1.1 = insert s₀ u.1.2
  let ordAdj : V → V → Prop := fun u v =>
    u.1.1 = v.1.1 ∧ u.1.2 ≠ v.1.2 ∧ s₀ ∈ u.1.1 ∧
      u.1.1.erase s₀ ⊆ u.1.2 ∧ u.1.1.erase s₀ ⊆ v.1.2
  let Adj : V → V → Prop := fun u v => lpAdj u v ∨ ordAdj u v
  have hsymm : ∀ u v, Adj u v → Adj v u := by
    intro u v h
    rcases h with ⟨hO, hB, hun⟩ | ⟨hB, hO, hs, h1, h2⟩
    · left; exact ⟨hO.symm, hB.symm, by rw [Finset.union_comm, ← hO]; exact hun⟩
    · right; exact ⟨hB.symm, hO.symm, hB ▸ hs, hB ▸ h2, hB ▸ h1⟩
  have hirrefl : ∀ u, ¬ Adj u u := by
    intro u h
    rcases h with ⟨_, hB, _⟩ | ⟨_, hO, _⟩
    · exact hB rfl
    · exact hO rfl
  -- Helper: unique LP-neighbor when s₀ ∉ O (for any (B, O) ∈ V with s₀ ∉ O)
  have hlp_deg1 : ∀ u : V, s₀ ∉ u.1.2 →
      ∃! v : V, lpAdj u v := by
    intro u hs₀O
    have hsubU : u.1.1 ⊆ insert s₀ u.1.2 := by
      rcases u.2.2.2 with hEq | ⟨_, _, hsub⟩
      · rw [hEq]; exact Finset.subset_insert _ _
      · intro x hx
        by_cases hxs : x = s₀
        · exact hxs ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hsub (Finset.mem_erase.mpr ⟨hxs, hx⟩))
    have hUcard : (insert s₀ u.1.2).card = m + 1 := by
      rw [Finset.card_insert_of_notMem hs₀O, u.2.2.1.1]
    have hdiff : (insert s₀ u.1.2 \ u.1.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsubU, hUcard, u.2.1.1]; omega
    rcases Finset.card_eq_one.mp hdiff with ⟨q, hq⟩
    have hqU : q ∈ insert s₀ u.1.2 := (Finset.mem_sdiff.mp (hq ▸ Finset.mem_singleton_self q)).1
    have hqB : q ∉ u.1.1 := (Finset.mem_sdiff.mp (hq ▸ Finset.mem_singleton_self q)).2
    have hUeq : insert s₀ u.1.2 = insert q u.1.1 := by
      ext x
      constructor
      · intro hx
        by_cases hxB : x ∈ u.1.1
        · exact Finset.mem_insert_of_mem hxB
        · have : x ∈ insert s₀ u.1.2 \ u.1.1 := Finset.mem_sdiff.mpr ⟨hx, hxB⟩
          rw [hq, Finset.mem_singleton] at this
          rw [this]
          exact Finset.mem_insert_self q _
      · intro hx
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact hqU
        · exact hsubU hxB
    rcases lex_pivot_exact_involution A_real b hAnonneg hcol u.2.1 hqB with
      ⟨p, ⟨hpB, hB'lex⟩, hp_uniq⟩
    let B' : Finset (ScarfCol m n) := insert q (u.1.1.erase p)
    have hB'subU : B' ⊆ insert s₀ u.1.2 := by
      rw [hUeq]
      exact Finset.insert_subset_insert q (Finset.erase_subset p u.1.1)
    have hB'vert : IsVert (B', u.1.2) := by
      refine ⟨hB'lex, u.2.2.1, ?_⟩
      by_cases hsB' : s₀ ∈ B'
      · right
        refine ⟨hsB', hs₀O, fun x hx => ?_⟩
        rcases Finset.mem_erase.mp hx with ⟨hxs, hxB'⟩
        exact (Finset.mem_insert.mp (hB'subU hxB')).resolve_left hxs
      · left
        have hsubO : B' ⊆ u.1.2 := fun x hx =>
          (Finset.mem_insert.mp (hB'subU hx)).resolve_left (fun h => hsB' (h ▸ hx))
        exact Finset.eq_of_subset_of_card_le hsubO (by rw [hB'lex.1, u.2.2.1.1])
    let v₀ : V := ⟨(B', u.1.2), hB'vert⟩
    have hB'ne : u.1.1 ≠ B' := fun h => hqB (h ▸ Finset.mem_insert_self q _)
    have hunion : u.1.1 ∪ B' = insert s₀ u.1.2 := by
      rw [hUeq]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, B']
      tauto
    refine ⟨v₀, ⟨rfl, hB'ne, hunion⟩, fun v ⟨hOeq, hBne, hvun⟩ => ?_⟩
    have hvsub : v.1.1 ⊆ insert q u.1.1 := by
      rw [← hUeq, ← hvun]; exact Finset.subset_union_right
    have hqv : q ∈ v.1.1 := by
      by_contra hnot
      have hsubB : v.1.1 ⊆ u.1.1 := fun x hx =>
        (Finset.mem_insert.mp (hvsub hx)).resolve_left (fun h => hnot (h ▸ hx))
      exact hBne (Finset.eq_of_subset_of_card_le hsubB (by rw [v.2.1.1, u.2.1.1])).symm
    have hdiff2 : (u.1.1 \ v.1.1).card = 1 := by
      have hsub_er : v.1.1.erase q ⊆ u.1.1 := fun x hx =>
        (Finset.mem_insert.mp (hvsub (Finset.mem_of_mem_erase hx))).resolve_left
          (Finset.mem_erase.mp hx).1
      have hsdiff_eq : u.1.1 \ v.1.1 = u.1.1 \ v.1.1.erase q := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨hx1, hx2⟩; exact ⟨hx1, fun h => hx2 h.2⟩
        · rintro ⟨hx1, hx2⟩; exact ⟨hx1, fun h => hx2 ⟨fun hxq => hqB (hxq ▸ hx1), h⟩⟩
      rw [hsdiff_eq, Finset.card_sdiff_of_subset hsub_er, Finset.card_erase_of_mem hqv,
        u.2.1.1, v.2.1.1]
      omega
    rcases Finset.card_eq_one.mp hdiff2 with ⟨p', hp'⟩
    have hp'B : p' ∈ u.1.1 := (Finset.mem_sdiff.mp (hp' ▸ Finset.mem_singleton_self p')).1
    have hp'v : p' ∉ v.1.1 := (Finset.mem_sdiff.mp (hp' ▸ Finset.mem_singleton_self p')).2
    have hveq : v.1.1 = insert q (u.1.1.erase p') := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_insert.mp (hvsub hx) with hxq | hxB
        · rw [hxq]; exact Finset.mem_insert_self q _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hp'v (h ▸ hx), hxB⟩)
      · intro hx
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact hqv
        · rcases Finset.mem_erase.mp hxB with ⟨hxp', hxB⟩
          by_contra hxv
          have : x ∈ u.1.1 \ v.1.1 := Finset.mem_sdiff.mpr ⟨hxB, hxv⟩
          rw [hp', Finset.mem_singleton] at this
          exact hxp' this
    have hp'_eq : p' = p := hp_uniq p' ⟨hp'B, hveq ▸ v.2.1⟩
    exact Subtype.ext (Prod.ext (by rw [hveq, hp'_eq]) hOeq.symm)
  -- Helper: zero LP-neighbors when s₀ ∈ O (only Type 2 with s₀ ∈ B)
  have hlp_deg0 : ∀ u : V, s₀ ∈ u.1.2 → ∀ v : V, ¬ lpAdj u v := by
    intro u hs₀O v ⟨_, hBne, hun⟩
    have hBO : u.1.1 = u.1.2 := by
      rcases u.2.2.2 with hEq | ⟨_, hnot, _⟩
      · exact hEq
      · exact absurd hs₀O hnot
    have hsub : v.1.1 ⊆ u.1.1 := by
      have : insert s₀ u.1.2 = u.1.1 := by rw [← hBO, Finset.insert_eq_of_mem (hBO ▸ hs₀O)]
      rw [← this, ← hun]
      exact Finset.subset_union_right
    exact hBne (Finset.eq_of_subset_of_card_le hsub (by rw [v.2.1.1, u.2.1.1])).symm
  -- Helper: unique Ordinal-neighbor when s₀ ∈ B and B ≠ S
  have hord_deg1 : ∀ u : V, s₀ ∈ u.1.1 → u.1.1 ≠ S → ∃! v : V, ordAdj u v := by
    intro u hs₀B hBS
    have hO'sub : u.1.1.erase s₀ ⊆ u.1.2 := by
      rcases u.2.2.2 with hEq | ⟨_, _, hsub⟩
      · rw [hEq]; exact Finset.erase_subset _ _
      · exact hsub
    have hO'card : (u.1.1.erase s₀).card = m - 1 := by
      rw [Finset.card_erase_of_mem hs₀B, u.2.1.1]
    have hO'ne : u.1.1.erase s₀ ≠ S.erase s₀ := by
      intro hEq
      apply hBS
      have hs₀S : s₀ ∈ S := mem_slackBasis i0
      rw [← Finset.insert_erase hs₀B, hEq, Finset.insert_erase hs₀S]
    rcases ordinal_replace_exact_involution A_real rank hm u.2.2.1 hO'sub hO'card
      (Finset.notMem_erase s₀ u.1.1) hO'ne with ⟨O₂, ⟨hO₂dom, hO₂sub, hO₂ne⟩, hO₂uniq⟩
    have hO₂vert : IsVert (u.1.1, O₂) := by
      refine ⟨u.2.1, hO₂dom, ?_⟩
      by_cases hs₀O₂ : s₀ ∈ O₂
      · left
        have hsub : u.1.1 ⊆ O₂ := by
          rw [← Finset.insert_erase hs₀B]
          exact Finset.insert_subset hs₀O₂ hO₂sub
        exact Finset.eq_of_subset_of_card_le hsub (by rw [u.2.1.1, hO₂dom.1])
      · right; exact ⟨hs₀B, hs₀O₂, hO₂sub⟩
    refine ⟨⟨(u.1.1, O₂), hO₂vert⟩, ⟨rfl, hO₂ne.symm, hs₀B, hO'sub, hO₂sub⟩, ?_⟩
    rintro v ⟨hBeq, hOne, _, _, hvsub⟩
    have hvO₂ : v.1.2 = O₂ := hO₂uniq v.1.2 ⟨v.2.2.1, hvsub, hOne.symm⟩
    exact Subtype.ext (Prod.ext hBeq.symm hvO₂)
  -- Helper: start vertex v₀ = (S, O₀)
  have hv₀_vert : IsVert (S, O₀) :=
    ⟨slackBasis_isLexFeasible A_real hb, hO₀_spec.1, Or.inr ⟨
      mem_slackBasis i0, hO₀_spec.2.1, hO₀_spec.2.2.1⟩⟩
  let v₀ : V := ⟨(S, O₀), hv₀_vert⟩
  have hord_deg0_start : ∀ v : V, ¬ ordAdj v₀ v := by
    rintro v ⟨hBeq, hOne, _, _, hvsub⟩
    have hvO : v.1.2 = O₀ := hO₀_spec.2.2.2 v.1.2 v.2.2.1 hvsub
    exact hOne hvO.symm
  -- Degree calculation for every vertex u : V
  have hdeg : ∀ u : V,
      (Finset.univ.filter (Adj u)).card = if u.1.1 = u.1.2 ∨ u = v₀ then 1 else 2 := by
    intro u
    have hdisj : Disjoint (Finset.univ.filter (lpAdj u)) (Finset.univ.filter (ordAdj u)) := by
      rw [Finset.disjoint_filter]
      intro v _ h1 h2
      exact h1.2.1 h2.1
    have hnf : Finset.univ.filter (Adj u) =
        Finset.univ.filter (lpAdj u) ∪ Finset.univ.filter (ordAdj u) := by
      ext v
      simp [Adj]
    rw [hnf, Finset.card_union_of_disjoint hdisj]
    have hcard_one : ∀ (P : V → Prop) [DecidablePred P],
        (∃! v : V, P v) → (Finset.univ.filter P).card = 1 := by
      intro P _ ⟨v, hv, huniq⟩
      have hfilt : Finset.univ.filter P = {v} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hx => huniq x hx, fun h => h ▸ hv⟩
      rw [hfilt, Finset.card_singleton]
    have hcard_zero : ∀ (P : V → Prop) [DecidablePred P],
        (∀ v : V, ¬ P v) → (Finset.univ.filter P).card = 0 := by
      intro P _ hno
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun v _ => hno v
    by_cases hsol : u.1.1 = u.1.2
    · simp only [hsol, true_or, ↓reduceIte]
      by_cases hs₀B : s₀ ∈ u.1.1
      · have hlp0 : (Finset.univ.filter (lpAdj u)).card = 0 :=
          hcard_zero _ (hlp_deg0 u (hsol ▸ hs₀B))
        have hBS : u.1.1 ≠ S := fun h => hS_not_dom (h ▸ hsol ▸ u.2.2.1)
        have hord1 : (Finset.univ.filter (ordAdj u)).card = 1 :=
          hcard_one _ (hord_deg1 u hs₀B hBS)
        omega
      · have hlp1 : (Finset.univ.filter (lpAdj u)).card = 1 :=
          hcard_one _ (hlp_deg1 u (hsol ▸ hs₀B))
        have hord0 : (Finset.univ.filter (ordAdj u)).card = 0 :=
          hcard_zero _ (fun v h => hs₀B h.2.2.1)
        omega
    · rcases u.2.2.2 with hEq | ⟨hs₀B, hs₀O, hsub⟩
      · exact absurd hEq hsol
      · by_cases huv0 : u = v₀
        · subst huv0
          simp only [or_true, ↓reduceIte]
          have hlp1 : (Finset.univ.filter (lpAdj v₀)).card = 1 :=
            hcard_one _ (hlp_deg1 v₀ hs₀O)
          have hord0 : (Finset.univ.filter (ordAdj v₀)).card = 0 :=
            hcard_zero _ hord_deg0_start
          omega
        · simp only [hsol, huv0, or_self, ↓reduceIte]
          have hBS : u.1.1 ≠ S := by
            intro hEq
            apply huv0
            have hEq' : u.1.1 = slackBasis m n := hEq
            have hsub' : (slackBasis m n).erase s₀ ⊆ u.1.2 := by rw [← hEq']; exact hsub
            have hOeq : u.1.2 = O₀ := hO₀_spec.2.2.2 u.1.2 u.2.2.1 hsub'
            exact Subtype.ext (Prod.ext hEq hOeq)
          have hlp1 : (Finset.univ.filter (lpAdj u)).card = 1 := hcard_one _ (hlp_deg1 u hs₀O)
          have hord1 : (Finset.univ.filter (ordAdj u)).card = 1 :=
            hcard_one _ (hord_deg1 u hs₀B hBS)
          omega
  -- Apply Handshaking parity via opaque helper
  have hcard_even := card_deg_one_even_of_symm_irrefl Adj hsymm hirrefl
    (fun u : V => u.1.1 = u.1.2 ∨ u = v₀) hdeg
  let SolVerts : Finset V := Finset.univ.filter (fun u : V => u.1.1 = u.1.2)
  have hv₀_not_sol : v₀ ∉ SolVerts := by
    simp only [SolVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hEq
    change S = O₀ at hEq
    exact hS_not_dom (hEq ▸ hO₀_spec.1)
  have hfilt_eq : Finset.univ.filter (fun u : V => u.1.1 = u.1.2 ∨ u = v₀) =
      insert v₀ SolVerts := by
    ext u
    simp [SolVerts, or_comm]
  rw [hfilt_eq, Finset.card_insert_of_notMem hv₀_not_sol] at hcard_even
  have hbij_sol : SolVerts.card =
      (Finset.univ.filter (fun B : Finset (ScarfCol m n) =>
        IsLexFeasibleBasis A_real b B ∧ IsDominating C B)).card := by
    refine Finset.card_bij (fun u _ => u.1.1) ?_ ?_ ?_
    · intro u hu
      have heq : u.1.1 = u.1.2 := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2.1, heq ▸ u.2.2.1⟩
    · intro u₁ hu₁ u₂ hu₂ hEq
      have h1 : u₁.1.1 = u₁.1.2 := (Finset.mem_filter.mp hu₁).2
      have h2 : u₂.1.1 = u₂.1.2 := (Finset.mem_filter.mp hu₂).2
      exact Subtype.ext (Prod.ext hEq (h1.symm.trans (hEq.trans h2)))
    · intro B hB
      rcases (Finset.mem_filter.mp hB).2 with ⟨hlex, hdom⟩
      exact ⟨⟨(B, B), ⟨hlex, hdom, Or.inl rfl⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

/-- Extract a Scarf nonnegative dominating vector `x : Fin n → 𝕜` from any dominating
lex-feasible basis `B`. -/
theorem scarf_solution_of_dominating_lexBasis {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (rank : Fin m → Fin n → ℕ)
    (hb : ∀ i : Fin m, 0 < b i)
    {B : Finset (ScarfCol m n)}
    (hlex : IsLexFeasibleBasis A_real b B)
    (hdom : IsDominating (scarfOrdinal A_real rank) B) :
    ∃ x : Fin n → 𝕜,
      (∀ j, 0 ≤ x j) ∧
      (∀ i, ∑ j : Fin n, A_real i j * x j ≤ b i) ∧
      ∀ j : Fin n, ∃ i : Fin m,
        0 < A_real i j ∧
        (∑ k : Fin n, A_real i k * x k = b i) ∧
        ∀ k : Fin n, 0 < x k → 0 < A_real i k → rank i j ≤ rank i k := by
  classical
  rcases hlex with ⟨_, M, hRM, hXpos⟩
  let xB : ↥B → 𝕜 := fun c => (M * augRHS b) c 0
  have hxB_nonneg : ∀ c : ↥B, 0 ≤ xB c := fun c => isLexPos_first_nonneg (hXpos c)
  have hAx : ∀ i : Fin m, ∑ c : ↥B, stdMat A_real i c.1 * xB c = b i := by
    intro i
    calc
      ∑ c : ↥B, basisSubMat A_real B i c * (M * augRHS b) c 0
        = (basisSubMat A_real B * (M * augRHS b)) i 0 := rfl
      _ = ((basisSubMat A_real B * M) * augRHS b) i 0 := by rw [Matrix.mul_assoc]
      _ = b i := by rw [hRM, Matrix.one_mul]; simp [augRHS]
  let xFull : ScarfCol m n → 𝕜 := fun w => if hw : w ∈ B then xB ⟨w, hw⟩ else 0
  let x : Fin n → 𝕜 := fun j => xFull (Sum.inr j)
  have hxFull_nonneg : ∀ w, 0 ≤ xFull w := by
    intro w; unfold xFull; split_ifs with hw
    · exact hxB_nonneg ⟨w, hw⟩
    · exact le_rfl
  have hAxFull : ∀ i : Fin m, xFull (Sum.inl i) + ∑ j : Fin n, A_real i j * x j = b i := by
    intro i
    have h1 : ∑ w : ScarfCol m n, stdMat A_real i w * xFull w = b i := by
      calc
        ∑ w : ScarfCol m n, stdMat A_real i w * xFull w
          = ∑ w ∈ B, stdMat A_real i w * xFull w := by
              symm
              refine Finset.sum_subset (Finset.subset_univ B) fun w _ hwB => ?_
              simp [xFull, hwB]
        _ = ∑ c : ↥B, stdMat A_real i c.1 * xB c := by
              rw [Finset.univ_eq_attach]
              refine (Finset.sum_attach B (fun w => stdMat A_real i w * xFull w)).symm.trans ?_
              refine Finset.sum_congr rfl fun c _ => ?_
              simp [xFull, c.2]
        _ = b i := hAx i
    rw [Fintype.sum_sum_type] at h1
    have hslack : ∑ s : Fin m, stdMat A_real i (Sum.inl s) * xFull (Sum.inl s) =
        xFull (Sum.inl i) := by
      simp [stdMat]
    rw [hslack] at h1
    exact h1
  refine ⟨x, fun j => hxFull_nonneg (Sum.inr j),
    fun i => by linarith [hAxFull i, hxFull_nonneg (Sum.inl i)], fun j => ?_⟩
  -- Dominance extraction
  rcases hdom.2 (Sum.inr j) with ⟨i, hi⟩
  -- Since ∑_{c ∈ B} A_{i,c} xB_c = b_i > 0, some c* ∈ B has A_{i,c*} > 0
  have hex_pos : ∃ c ∈ B, 0 < stdMat A_real i c := by
    by_contra hno
    push Not at hno
    have h0 : ∑ c : ↥B, stdMat A_real i c.1 * xB c ≤ 0 :=
      Finset.sum_nonpos fun c _ => mul_nonpos_of_nonpos_of_nonneg (hno c.1 c.2) (hxB_nonneg c)
    rw [hAx i] at h0
    exact not_lt_of_ge h0 (hb i)
  rcases hex_pos with ⟨cStar, hcStar_B, hcStar_pos⟩
  have hWpos := scarfOrdinal_weight_pos rank
  have hcStar_lt : scarfOrdinal A_real rank i cStar < 2 * scarfOrdinalWeight rank := by
    rcases cStar with s | k
    · have hsi : s = i := by
        by_contra hne
        simp [stdMat, Ne.symm hne] at hcStar_pos
      rw [hsi, scarfOrdinal_tier0]
      omega
    · exact (scarfOrdinal_tier1_bounds A_real rank i k hcStar_pos).2
  have hj_le : scarfOrdinal A_real rank i (Sum.inr j) ≤ scarfOrdinal A_real rank i cStar :=
    hi cStar hcStar_B
  have hj_pos : 0 < A_real i j := by
    by_contra hnp
    have h2 := (scarfOrdinal_tier2_bounds A_real rank i j hnp).1
    omega
  have hslack_not_B : Sum.inl i ∉ B := by
    intro hmem
    have hle0 := hi (Sum.inl i) hmem
    rw [scarfOrdinal_tier0] at hle0
    have h1 := (scarfOrdinal_tier1_bounds A_real rank i j hj_pos).1
    omega
  have htight : ∑ k : Fin n, A_real i k * x k = b i := by
    have h0 : xFull (Sum.inl i) = 0 := by simp [xFull, hslack_not_B]
    linarith [hAxFull i]
  refine ⟨i, hj_pos, htight, fun k hxk hkpos => ?_⟩
  have hkB : Sum.inr k ∈ B := by
    by_contra hnot
    have : x k = 0 := by simp [x, xFull, hnot]
    linarith
  exact scarfOrdinal_tier1_rank_le A_real rank i hj_pos hkpos (hi (Sum.inr k) hkB)

/-- **Theorem A2.3 (`scarf_lemma_exact`, Finite Combinatorial Scarf's Lemma over Ordered Fields)**:
For every `m ≥ 1`, `n ≥ 0`, nonnegative matrix `A_real : Matrix (Fin m) (Fin n) 𝕜` with every column
nonzero, strictly positive `b : Fin m → 𝕜`, and arbitrary row preference ranks `rank`, there exists
a dominating nonnegative solution `x : Fin n → 𝕜` (arising from a dominating lex-feasible basis `B`)
satisfying `A_real x ≤ b` and exact ordinal dominance on every column `j : Fin n`. -/
theorem scarf_lemma_exact {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {m n : ℕ} (A_real : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (rank : Fin m → Fin n → ℕ) (hm : 1 ≤ m)
    (hAnonneg : ∀ i j, 0 ≤ A_real i j) (hcol : ∀ j : Fin n, ∃ i : Fin m, 0 < A_real i j)
    (hb : ∀ i : Fin m, 0 < b i) :
    ∃ x : Fin n → 𝕜,
      (∀ j, 0 ≤ x j) ∧
      (∀ i, ∑ j : Fin n, A_real i j * x j ≤ b i) ∧
      ∀ j : Fin n, ∃ i : Fin m,
        0 < A_real i j ∧
        (∑ k : Fin n, A_real i k * x k = b i) ∧
        ∀ k : Fin n, 0 < x k → 0 < A_real i k → rank i j ≤ rank i k := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨Fin.elim0, fun j => Fin.elim0 j,
      fun i => by simp [le_of_lt (hb i)], fun j => Fin.elim0 j⟩
  · have hn1 : 1 ≤ n := by omega
    by_cases hm1 : m = 1
    · subst hm1
      -- m = 1: pick j* maximizing rank 0 j
      let i0 : Fin 1 := 0
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      rcases Finset.exists_max_image Finset.univ (fun j : Fin n => rank i0 j) hne with
        ⟨jStar, _, hjStar⟩
      have hjStar_pos : 0 < A_real i0 jStar := by
        rcases hcol jStar with ⟨i, hi⟩
        rwa [Fin.eq_zero i] at hi
      let x : Fin n → 𝕜 := fun j => if j = jStar then b i0 / A_real i0 jStar else 0
      have hx_nonneg : ∀ j, 0 ≤ x j := by
        intro j; dsimp only [x]; split_ifs
        · exact div_nonneg (le_of_lt (hb i0)) (le_of_lt hjStar_pos)
        · exact le_rfl
      have hsum_eq : ∑ k : Fin n, A_real i0 k * x k = b i0 := by
        simp only [x, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact mul_div_cancel₀ (b i0) (ne_of_gt hjStar_pos)
      refine ⟨x, hx_nonneg, fun i => by rw [Fin.eq_zero i, hsum_eq], fun j => ?_⟩
      have hj_pos : 0 < A_real i0 j := by
        rcases hcol j with ⟨i, hi⟩
        rwa [Fin.eq_zero i] at hi
      refine ⟨i0, hj_pos, hsum_eq, fun k hxk _ => ?_⟩
      have hk_eq : k = jStar := by
        by_contra hne
        simp only [x, hne, ↓reduceIte] at hxk
        exact lt_irrefl _ hxk
      rw [hk_eq]
      exact hjStar j (Finset.mem_univ j)
    · classical
      have hm2 : 2 ≤ m := by omega
      have hodd := scarf_odd_solutions A_real b rank hm2 hn1 hAnonneg hcol hb
      have hne : Nonempty {B : Finset (ScarfCol m n) //
          IsLexFeasibleBasis A_real b B ∧ IsDominating (scarfOrdinal A_real rank) B} := by
        by_contra h
        have : IsEmpty {B : Finset (ScarfCol m n) //
            IsLexFeasibleBasis A_real b B ∧ IsDominating (scarfOrdinal A_real rank) B} :=
          not_nonempty_iff.mp h
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero] at hodd
        omega
      rcases hne with ⟨⟨B, hlex, hdom⟩⟩
      exact scarf_solution_of_dominating_lexBasis A_real b rank hb hlex hdom

end ScarfLemmaExact

/-! ## Section 4: Nuclear Cross-Target Corollaries of Scarf's Lemma (`ES`, `NL`, `Tuza`) -/

section ScarfCorollaries

/-- Convenience wrapper invoking `scarf_lemma_exact` over arbitrary finite index types `I`, `J`
with `Nonempty I`. -/
private lemma scarf_fintype {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {I J : Type*} [Finite I] [Fintype J] (hI : Nonempty I)
    (A : I → J → 𝕜) (b : I → 𝕜) (rank : I → J → ℕ)
    (hAnonneg : ∀ i j, 0 ≤ A i j)
    (hcol : ∀ j : J, ∃ i : I, 0 < A i j)
    (hb : ∀ i : I, 0 < b i) :
    ∃ x : J → 𝕜,
      (∀ j, 0 ≤ x j) ∧
      (∀ i, ∑ j : J, A i j * x j ≤ b i) ∧
      ∀ j : J, ∃ i : I,
        0 < A i j ∧
        (∑ k : J, A i k * x k = b i) ∧
        ∀ k : J, 0 < x k → 0 < A i k → rank i j ≤ rank i k := by
  let : Fintype I := Fintype.ofFinite I
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  have hm : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr hI
  let A' : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card J)) 𝕜 :=
    fun i j => A (eI.symm i) (eJ.symm j)
  let b' : Fin (Fintype.card I) → 𝕜 := fun i => b (eI.symm i)
  let rank' : Fin (Fintype.card I) → Fin (Fintype.card J) → ℕ :=
    fun i j => rank (eI.symm i) (eJ.symm j)
  rcases scarf_lemma_exact A' b' rank' hm
      (fun i j => hAnonneg (eI.symm i) (eJ.symm j))
      (fun j => by
        rcases hcol (eJ.symm j) with ⟨i, hi⟩
        exact ⟨eI i, by simpa [A'] using hi⟩)
      (fun i => hb (eI.symm i)) with ⟨x', hx'_nonneg, hx'_le, hx'_dom⟩
  let x : J → 𝕜 := fun j => x' (eJ j)
  have hsum_eq : ∀ i : I,
      ∑ j : J, A i j * x j = ∑ j' : Fin (Fintype.card J), A' (eI i) j' * x' j' := by
    intro i
    rw [← eJ.sum_comp (fun j' => A' (eI i) j' * x' j')]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [A', x]
  refine ⟨x, fun j => hx'_nonneg (eJ j), fun i => ?_, fun j => ?_⟩
  · rw [hsum_eq i]
    simpa [b'] using hx'_le (eI i)
  · rcases hx'_dom (eJ j) with ⟨i', hi'pos, hi'tight, hi'ord⟩
    refine ⟨eI.symm i', by simpa [A'] using hi'pos, ?_, fun k hxk hkpos => ?_⟩
    · rw [hsum_eq (eI.symm i')]
      simpa [b'] using hi'tight
    · have := hi'ord (eJ k) hxk (by simpa [A'] using hkpos)
      simpa [rank'] using this

/-- A vertex subset `C` is an undirected clique of digraph `(V, E)` if every two distinct vertices
in `C` are joined by an arc in at least one direction (digons and directed triangles allowed). -/
def IsUndirClique {V : Type*} (E : V → V → Prop) (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → E u v ∨ E v u

/-- Open out-neighborhood `N^+(u) = {v : E u v}`. -/
noncomputable def outNbr {V : Type*} [Fintype V] (E : V → V → Prop) (u : V) : Finset V := by
  classical exact Finset.univ.filter (fun v => E u v)

/-- Closed 1-step out-neighborhood `N^+[u] = {v : v = u ∨ E u v}`. -/
noncomputable def closedOutNbr {V : Type*} [Fintype V] (E : V → V → Prop) (u : V) : Finset V := by
  classical exact Finset.univ.filter (fun v => v = u ∨ E u v)

/-- Closed 2-step out-neighborhood `N^{+2}[u] = {v : v = u ∨ E u v ∨ ∃ w, E u w ∧ E w v}`. -/
noncomputable def closedTwoOutNbr {V : Type*} [Fintype V]
    (E : V → V → Prop) (u : V) : Finset V := by
  classical exact Finset.univ.filter (fun v => v = u ∨ E u v ∨ ∃ w, E u w ∧ E w v)

/-- Star of hyperedges incident to vertex `v`. -/
noncomputable def incidentEdges {V E_idx : Type*} [Fintype E_idx]
    (inc : E_idx → Finset V) (v : V) : Finset E_idx := by
  classical exact Finset.univ.filter (fun e => v ∈ inc e)

private lemma mem_outNbr {V : Type*} [Fintype V] {E : V → V → Prop} {u v : V} :
    v ∈ outNbr E u ↔ E u v := by
  unfold outNbr; simp

private lemma mem_closedOutNbr {V : Type*} [Fintype V] {E : V → V → Prop} {u v : V} :
    v ∈ closedOutNbr E u ↔ v = u ∨ E u v := by
  unfold closedOutNbr; simp

private lemma mem_closedTwoOutNbr {V : Type*} [Fintype V] {E : V → V → Prop} {u v : V} :
    v ∈ closedTwoOutNbr E u ↔ v = u ∨ E u v ∨ ∃ w, E u w ∧ E w v := by
  unfold closedTwoOutNbr; simp

private lemma mem_incidentEdges {V E_idx : Type*} [Fintype E_idx]
    {inc : E_idx → Finset V} {v : V} {e : E_idx} :
    e ∈ incidentEdges inc v ↔ v ∈ inc e := by
  unfold incidentEdges; simp

/-- **Corollary 4.1 (`aharoni_holzman_fractional_kernel`, Aharoni–Holzman 1998 — `ES`/`NL`)**:
Every finite digraph `(V, E)` covered by a family of cliques `cliques : I → Finset V` equipped with
sink-peeling orders (`u ≠ v → rank i u ≤ rank i v → E u v` on each `cliques i`) admits an exact
fractional 1-kernel `x : V → 𝕜` over any ordered field `𝕜`:
`x v ≥ 0`, `∑ v ∈ cliques i, x v ≤ 1`, and `∑ v ∈ closedOutNbr E u, x v ≥ 1` for every `u`. -/
theorem aharoni_holzman_fractional_kernel {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {V I : Type*} [Fintype V] [Finite I]
    (E : V → V → Prop) (cliques : I → Finset V) (rank : I → V → ℕ)
    (hcover : ∀ v : V, ∃ i : I, v ∈ cliques i)
    (hrank : ∀ i : I, ∀ u ∈ cliques i, ∀ v ∈ cliques i,
      u ≠ v → rank i u ≤ rank i v → E u v) :
    ∃ x : V → 𝕜,
      (∀ v, 0 ≤ x v) ∧
      (∀ i, ∑ v ∈ cliques i, x v ≤ 1) ∧
      ∀ u : V, 1 ≤ ∑ v ∈ closedOutNbr E u, x v := by
  classical
  rcases isEmpty_or_nonempty V with hVemp | hVne
  · refine ⟨isEmptyElim, fun v => isEmptyElim v, fun i => ?_, fun u => isEmptyElim u⟩
    rw [Finset.eq_empty_of_isEmpty (cliques i), Finset.sum_empty]
    exact zero_le_one
  · obtain ⟨v₀⟩ := hVne
    rcases hcover v₀ with ⟨i₀, _⟩
    let A : I → V → 𝕜 := fun i v => if v ∈ cliques i then 1 else 0
    have hA_nonneg : ∀ i v, 0 ≤ A i v := fun i v => by dsimp only [A]; split_ifs <;> norm_num
    have hA_col : ∀ v : V, ∃ i : I, 0 < A i v := fun v => by
      rcases hcover v with ⟨i, hi⟩
      exact ⟨i, by simp [A, hi]⟩
    rcases scarf_fintype ⟨i₀⟩ A (fun _ => 1) rank hA_nonneg hA_col (fun _ => zero_lt_one) with
      ⟨x, hx_nonneg, hx_le, hx_dom⟩
    have hsum_A : ∀ i : I, ∑ v : V, A i v * x v = ∑ v ∈ cliques i, x v := by
      intro i
      have h1 : ∑ v : V, A i v * x v = ∑ v : V, if v ∈ cliques i then x v else 0 :=
        Finset.sum_congr rfl fun v _ => by dsimp only [A]; split_ifs <;> simp
      rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    refine ⟨x, hx_nonneg, fun i => by rw [← hsum_A i]; exact hx_le i, fun u => ?_⟩
    rcases hx_dom u with ⟨i, hApos, htight, hord⟩
    have huC : u ∈ cliques i := by
      by_contra hnot
      simp only [A, hnot, ↓reduceIte] at hApos
      exact lt_irrefl _ hApos
    rw [hsum_A i] at htight
    rw [← htight]
    rw [← Finset.sum_filter_add_sum_filter_not (cliques i) (fun v => 0 < x v)]
    have hzero : ∑ v ∈ (cliques i).filter (fun v => ¬ 0 < x v), x v = 0 :=
      Finset.sum_eq_zero fun v hv =>
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hv).2) (hx_nonneg v)
    rw [hzero, add_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hx_nonneg v)
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvC, hxv⟩
    rw [mem_closedOutNbr]
    by_cases hvu : v = u
    · exact Or.inl hvu
    · exact Or.inr (hrank i u huC v hvC (Ne.symm hvu) (hord v hxv (by simp [A, hvC])))

/-- **Landau 2-Sink Peeling Order (`exists_landau_twoSink_order`)**:
Every finite undirected clique `C` (arbitrary directed triangles `C_3` and digons allowed) admits
an ordering `rank : V → ℕ` such that `u ≠ v` and `rank u ≤ rank v` implies `u` reaches `v` in at
most `2` directed steps inside `C`. -/
theorem exists_landau_twoSink_order {V : Type*} (E : V → V → Prop)
    {C : Finset V} (hC : IsUndirClique E C) :
    ∃ rank : V → ℕ, ∀ u ∈ C, ∀ v ∈ C, u ≠ v → rank u ≤ rank v →
      E u v ∨ ∃ w ∈ C, E u w ∧ E w v := by
  classical
  induction hn : C.card generalizing C with
  | zero =>
    have hCemp : C = ∅ := Finset.card_eq_zero.mp hn
    subst hCemp
    exact ⟨fun _ => 0, fun _ hu => absurd hu (Finset.notMem_empty _)⟩
  | succ n ih =>
    have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
    let inDeg : V → ℕ := fun v => (C.filter (fun x => x ≠ v ∧ E x v)).card
    rcases Finset.exists_max_image C inDeg hCne with ⟨vStar, hvStarC, hvStar_max⟩
    have hvStar_twoSink : ∀ u ∈ C, u ≠ vStar → E u vStar ∨ ∃ w ∈ C, E u w ∧ E w vStar := by
      intro u huC hne
      by_contra hno
      push Not at hno
      rcases hno with ⟨hno1, hno2⟩
      have hvu : E vStar u := (hC u huC vStar hvStarC hne).resolve_left hno1
      let Sstar : Finset V := C.filter (fun x => x ≠ vStar ∧ E x vStar)
      let Su : Finset V := C.filter (fun x => x ≠ u ∧ E x u)
      have hsub : insert vStar Sstar ⊆ Su := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact Finset.mem_filter.mpr ⟨hvStarC, Ne.symm hne, hvu⟩
        · rcases Finset.mem_filter.mp hxS with ⟨hxC, _, hxv⟩
          have hxu : x ≠ u := fun h => hno1 (h ▸ hxv)
          have hux : ¬ E u x := fun h => hno2 x hxC h hxv
          have hdir : E x u := (hC x hxC u huC hxu).resolve_right hux
          exact Finset.mem_filter.mpr ⟨hxC, hxu, hdir⟩
      have hv_not : vStar ∉ Sstar := by
        intro hmem
        exact (Finset.mem_filter.mp hmem).2.1 rfl
      have hcard_le : inDeg vStar + 1 ≤ inDeg u := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv_not] at h1
        exact h1
      have hmax := hvStar_max u huC
      omega
    let C' : Finset V := C.erase vStar
    have hC'card : C'.card = n := by
      rw [Finset.card_erase_of_mem hvStarC, hn]; omega
    have hC'clique : IsUndirClique E C' := fun u hu v hv hne =>
      hC u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hne
    rcases ih hC'clique hC'card with ⟨rank', hrank'⟩
    let M : ℕ := C'.sup rank' + 1
    refine ⟨fun v => if v = vStar then M else rank' v, fun u hu v hv hne hle => ?_⟩
    by_cases hvStar : v = vStar
    · subst hvStar
      exact hvStar_twoSink u hu hne
    · have hvC' : v ∈ C' := Finset.mem_erase.mpr ⟨hvStar, hv⟩
      have hrv_lt : rank' v < M := Nat.lt_succ_of_le (Finset.le_sup hvC')
      have huStar : u ≠ vStar := by
        intro h
        simp only [h, hvStar, ↓reduceIte] at hle
        omega
      have huC' : u ∈ C' := Finset.mem_erase.mpr ⟨huStar, hu⟩
      simp only [huStar, hvStar, ↓reduceIte] at hle
      rcases hrank' u huC' v hvC' hne hle with h1 | ⟨w, hw, h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨w, Finset.mem_of_mem_erase hw, h1, h2⟩

/-- **Corollary 4.2a (`unconditional_fractional_quasi_kernel`, Bridge to `ES` — ALL Digraphs)**:
Via Landau 2-sink clique peeling and Scarf's Lemma, **EVERY** finite digraph `(V, E)` (arbitrary
directed triangles `C_3` and digons allowed!) admits an exact fractional 2-quasi-kernel `x : V → 𝕜`:
`x v ≥ 0`, `∑ v ∈ C, x v ≤ 1` for every undirected clique `C`, and
`∑ v ∈ closedTwoOutNbr E u, x v ≥ 1` for every vertex `u`. -/
theorem unconditional_fractional_quasi_kernel {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {V : Type*} [Fintype V] (E : V → V → Prop) :
    ∃ x : V → 𝕜,
      (∀ v, 0 ≤ x v) ∧
      (∀ C : Finset V, IsUndirClique E C → ∑ v ∈ C, x v ≤ 1) ∧
      ∀ u : V, 1 ≤ ∑ v ∈ closedTwoOutNbr E u, x v := by
  classical
  let E2 : V → V → Prop := fun u v => E u v ∨ ∃ w, E u w ∧ E w v
  let Clq := { C : Finset V // C.Nonempty ∧ IsUndirClique E C }
  let rank : Clq → V → ℕ := fun C => Classical.choose (exists_landau_twoSink_order E C.2.2)
  have hrank : ∀ C : Clq, ∀ u ∈ C.1, ∀ v ∈ C.1, u ≠ v → rank C u ≤ rank C v → E2 u v := by
    intro C u hu v hv hne hle
    rcases Classical.choose_spec (exists_landau_twoSink_order E C.2.2) u hu v hv hne hle with
      h1 | ⟨w, _, h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨w, h1, h2⟩
  have hcover : ∀ v : V, ∃ C : Clq, v ∈ C.1 := fun v =>
    ⟨⟨{v}, Finset.singleton_nonempty v, fun a ha b hb hne =>
        absurd ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm) hne⟩,
      Finset.mem_singleton_self v⟩
  rcases aharoni_holzman_fractional_kernel (𝕜 := 𝕜) E2 (fun C : Clq => C.1) rank hcover hrank with
    ⟨x, hx_nonneg, hx_clq, hx_dom⟩
  refine ⟨x, hx_nonneg, fun C hC => ?_, fun u => ?_⟩
  · by_cases hCne : C.Nonempty
    · exact hx_clq ⟨C, hCne, hC⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hCne, Finset.sum_empty]
      exact zero_le_one
  · have hEq : closedOutNbr E2 u = closedTwoOutNbr E u := by
      ext v
      rw [mem_closedOutNbr, mem_closedTwoOutNbr]
    rw [← hEq]
    exact hx_dom u

/-- **Corollary 4.2b (`fractional_quasi_kernel_sum_le_half_card`)**:
Any clique-bounded vector `x : V → 𝕜` on a digraph admitting a fractional perfect matching `y`
satisfies the Erdős–Székely half-order bound `∑ v, x v ≤ |V| / 2`. -/
theorem fractional_quasi_kernel_sum_le_half_card {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {V : Type*} [Fintype V] {E : V → V → Prop}
    {x : V → 𝕜} (hx_clique : ∀ C : Finset V, IsUndirClique E C → ∑ v ∈ C, x v ≤ 1)
    {y : V → V → 𝕜} (hy_nonneg : ∀ u v, 0 ≤ y u v) (hy_symm : ∀ u v, y u v = y v u)
    (hy_supp : ∀ u v, 0 < y u v → u ≠ v ∧ (E u v ∨ E v u))
    (hy_sum : ∀ v : V, ∑ u : V, y v u = 1) :
    ∑ v : V, x v ≤ (Fintype.card V : 𝕜) / 2 := by
  classical
  have hterm : ∀ u v : V, y u v * (x u + x v) ≤ y u v := by
    intro u v
    by_cases hpos : 0 < y u v
    · rcases hy_supp u v hpos with ⟨hne, hedge⟩
      have hclq : IsUndirClique E ({u, v} : Finset V) := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · have hb' : b = v :=
            Finset.mem_singleton.mp ((Finset.mem_insert.mp hb).resolve_left hab.symm)
          exact hb' ▸ hedge
        · have ha'' : a = v := Finset.mem_singleton.mp ha'
          rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact ha'' ▸ hedge.symm
          · exact absurd (ha''.trans (Finset.mem_singleton.mp hb').symm) hab
      have hsum_pair : x u + x v ≤ 1 := by
        have h1 := hx_clique ({u, v} : Finset V) hclq
        rwa [Finset.sum_pair hne] at h1
      calc
        y u v * (x u + x v) ≤ y u v * 1 := mul_le_mul_of_nonneg_left hsum_pair (le_of_lt hpos)
        _ = y u v := mul_one _
    · have hy0 : y u v = 0 := le_antisymm (not_lt.mp hpos) (hy_nonneg u v)
      simp [hy0]
  have hsum1 : ∑ u : V, ∑ v : V, y u v * x u = ∑ u : V, x u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, hy_sum u, one_mul]
  have hsum2 : ∑ u : V, ∑ v : V, y u v * x v = ∑ v : V, x v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsym : ∑ u : V, y u v * x v = (∑ u : V, y v u) * x v := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => by rw [hy_symm u v]
    rw [hsym, hy_sum v, one_mul]
  have hdouble : 2 * ∑ v : V, x v = ∑ u : V, ∑ v : V, y u v * (x u + x v) := by
    have hdist : ∑ u : V, ∑ v : V, y u v * (x u + x v) =
        (∑ u : V, ∑ v : V, y u v * x u) + (∑ u : V, ∑ v : V, y u v * x v) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hdist, hsum1, hsum2, two_mul]
  have hle_card : ∑ u : V, ∑ v : V, y u v * (x u + x v) ≤ (Fintype.card V : 𝕜) := by
    calc
      ∑ u : V, ∑ v : V, y u v * (x u + x v)
        ≤ ∑ u : V, ∑ v : V, y u v :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v
      _ = ∑ _u : V, (1 : 𝕜) := Finset.sum_congr rfl fun u _ => hy_sum u
      _ = (Fintype.card V : 𝕜) := by simp
  linarith

/-- **Corollary 4.2c (`unconditional_fractional_quasi_kernel_half_bound`)**:
Every finite digraph `(V, E)` admitting a fractional perfect matching `y` admits an exact
fractional 2-quasi-kernel `x : V → 𝕜` of total weight `∑ v, x v ≤ |V| / 2`. -/
theorem unconditional_fractional_quasi_kernel_half_bound {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {V : Type*} [Fintype V] (E : V → V → Prop)
    {y : V → V → 𝕜} (hy_nonneg : ∀ u v, 0 ≤ y u v) (hy_symm : ∀ u v, y u v = y v u)
    (hy_supp : ∀ u v, 0 < y u v → u ≠ v ∧ (E u v ∨ E v u))
    (hy_sum : ∀ v : V, ∑ u : V, y v u = 1) :
    ∃ x : V → 𝕜,
      (∀ v, 0 ≤ x v) ∧
      (∀ C : Finset V, IsUndirClique E C → ∑ v ∈ C, x v ≤ 1) ∧
      (∀ u : V, 1 ≤ ∑ v ∈ closedTwoOutNbr E u, x v) ∧
      ∑ v : V, x v ≤ (Fintype.card V : 𝕜) / 2 := by
  rcases unconditional_fractional_quasi_kernel (𝕜 := 𝕜) E with ⟨x, h1, h2, h3⟩
  exact ⟨x, h1, h2, h3,
    fractional_quasi_kernel_sum_le_half_card h2 hy_nonneg hy_symm hy_supp hy_sum⟩

/-- **Corollary 4.3 (`scarf_fractional_galvin_list_coloring`, Bridge to `NL` & List Coloring)**:
Every loopless finite digraph `(V, E)` covered by a clique family `cliques : I → Finset V` with
sink-peeling orders `rank` admits a fractional clique-`L`-coloring `y : V → Γ → 𝕜` whenever
`|L(v)| ≥ d^+(v) + 1` for every `v : V`. -/
theorem scarf_fractional_galvin_list_coloring {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {V I Γ : Type*} [Fintype V] [Finite I]
    (E : V → V → Prop) (hloop : ∀ v : V, ¬ E v v)
    (cliques : I → Finset V) (rank : I → V → ℕ)
    (hrank : ∀ i : I, ∀ u ∈ cliques i, ∀ v ∈ cliques i,
      u ≠ v → rank i u ≤ rank i v → E u v)
    (L : V → Finset Γ)
    (hL : ∀ v : V, (outNbr E v).card + 1 ≤ (L v).card) :
    ∃ y : V → Γ → 𝕜,
      (∀ v c, 0 ≤ y v c) ∧
      (∀ v c, c ∉ L v → y v c = 0) ∧
      (∀ v, ∑ c ∈ L v, y v c = 1) ∧
      ∀ i c, ∑ v ∈ cliques i, y v c ≤ 1 := by
  classical
  let : Fintype I := Fintype.ofFinite I
  rcases isEmpty_or_nonempty V with hVemp | hVne
  · refine ⟨fun v => isEmptyElim v, fun v => isEmptyElim v, fun v => isEmptyElim v,
      fun v => isEmptyElim v, fun i c => ?_⟩
    rw [Finset.eq_empty_of_isEmpty (cliques i), Finset.sum_empty]
    exact zero_le_one
  · obtain ⟨v₀⟩ := hVne
    let Colors : Finset Γ := Finset.univ.biUnion L
    let Col := Σ v : V, ↥(L v)
    let Row := V ⊕ (I × ↥Colors)
    let A : Row → Col → 𝕜 := fun r p =>
      match r with
      | Sum.inl v => if p.1 = v then 1 else 0
      | Sum.inr (i, c) => if p.1 ∈ cliques i ∧ p.2.1 = c.1 then 1 else 0
    let rowRank : Row → Col → ℕ := fun r p =>
      match r with
      | Sum.inl _ => 0
      | Sum.inr (i, _) => rank i p.1
    have hA_nonneg : ∀ r p, 0 ≤ A r p := by
      intro r p
      rcases r with v | ⟨i, c⟩
      · dsimp only [A]; split_ifs <;> norm_num
      · dsimp only [A]; split_ifs <;> norm_num
    have hA_col : ∀ p : Col, ∃ r : Row, 0 < A r p := fun p =>
      ⟨Sum.inl p.1, by simp [A]⟩
    rcases scarf_fintype (⟨Sum.inl v₀⟩ : Nonempty Row) A (fun _ => 1) rowRank
        hA_nonneg hA_col (fun _ => zero_lt_one) with ⟨x, hx_nonneg, hx_le, hx_dom⟩
    let y : V → Γ → 𝕜 := fun v c => if h : c ∈ L v then x ⟨v, ⟨c, h⟩⟩ else 0
    have hy_nonneg : ∀ v c, 0 ≤ y v c := by
      intro v c; dsimp only [y]; split_ifs with h
      · exact hx_nonneg ⟨v, ⟨c, h⟩⟩
      · exact le_rfl
    have hy_zero : ∀ v c, c ∉ L v → y v c = 0 := fun v c hc => by simp [y, hc]
    have hrow_v : ∀ v : V, ∑ p : Col, A (Sum.inl v) p * x p = ∑ c ∈ L v, y v c := by
      intro v
      rw [Fintype.sum_sigma]
      have hinner : ∀ u : V,
          ∑ c : ↥(L u), A (Sum.inl v) ⟨u, c⟩ * x ⟨u, c⟩ =
            if u = v then ∑ c ∈ L v, y v c else 0 := by
        intro u
        by_cases huv : u = v
        · subst huv
          simp only [A, ↓reduceIte, one_mul]
          rw [Finset.univ_eq_attach]
          refine (Finset.sum_congr rfl fun c _ => ?_).trans
            (Finset.sum_attach (L u) (fun c => y u c))
          simp [y, c.2]
        · simp [A, huv]
      simp_rw [hinner]
      simp
    have hrow_ic : ∀ (i : I) (c : ↥Colors),
        ∑ p : Col, A (Sum.inr (i, c)) p * x p = ∑ v ∈ cliques i, y v c.1 := by
      intro i c
      rw [Fintype.sum_sigma]
      have hinner : ∀ v : V,
          ∑ d : ↥(L v), A (Sum.inr (i, c)) ⟨v, d⟩ * x ⟨v, d⟩ =
            if v ∈ cliques i then y v c.1 else 0 := by
        intro v
        by_cases hv : v ∈ cliques i
        · simp only [A, hv, true_and, ↓reduceIte]
          by_cases hc : c.1 ∈ L v
          · have h1 : ∑ d : ↥(L v), (if d.1 = c.1 then (1 : 𝕜) else 0) * x ⟨v, d⟩ =
                x ⟨v, ⟨c.1, hc⟩⟩ := by
              have h2 : ∑ d : ↥(L v), (if d.1 = c.1 then (1 : 𝕜) else 0) * x ⟨v, d⟩ =
                  ∑ d : ↥(L v), if d = ⟨c.1, hc⟩ then x ⟨v, d⟩ else 0 := by
                refine Finset.sum_congr rfl fun d _ => ?_
                have hiff : d.1 = c.1 ↔ d = ⟨c.1, hc⟩ :=
                  ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
                by_cases h : d.1 = c.1
                · simp [hiff.mp h]
                · simp [h, mt hiff.mpr h]
              rw [h2, Finset.sum_ite_eq']
              simp
            rw [h1]
            simp [y, hc]
          · have h0 : ∑ d : ↥(L v), (if d.1 = c.1 then (1 : 𝕜) else 0) * x ⟨v, d⟩ = 0 := by
              refine Finset.sum_eq_zero fun d _ => ?_
              have hne : d.1 ≠ c.1 := fun h => hc (h ▸ d.2)
              simp [hne]
            rw [h0]
            simp [y, hc]
        · simp [A, hv]
      simp_rw [hinner]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hv_le : ∀ v : V, ∑ c ∈ L v, y v c ≤ 1 := fun v => by
      rw [← hrow_v v]; exact hx_le (Sum.inl v)
    have hclq_le : ∀ (i : I) (c : Γ), ∑ v ∈ cliques i, y v c ≤ 1 := by
      intro i c
      by_cases hc : c ∈ Colors
      · rw [← hrow_ic i ⟨c, hc⟩]
        exact hx_le (Sum.inr (i, ⟨c, hc⟩))
      · have h0 : ∑ v ∈ cliques i, y v c = 0 := by
          refine Finset.sum_eq_zero fun v _ => hy_zero v c ?_
          intro hmem
          exact hc (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hmem⟩)
        rw [h0]
        exact zero_le_one
    have hv_eq : ∀ v : V, ∑ c ∈ L v, y v c = 1 := by
      intro v
      by_contra hne
      have hlt : ∑ c ∈ L v, y v c < 1 := lt_of_le_of_ne (hv_le v) hne
      have hcol_ge : ∀ c ∈ L v, (1 : 𝕜) ≤ y v c + ∑ u ∈ outNbr E v, y u c := by
        intro c hcL
        rcases hx_dom ⟨v, ⟨c, hcL⟩⟩ with ⟨r, hrpos, hrtight, hrord⟩
        rcases r with v' | ⟨i, c'⟩
        · have hv' : v = v' := by
            by_contra hne'
            simp only [A, hne', ↓reduceIte] at hrpos
            exact lt_irrefl _ hrpos
          subst hv'
          rw [hrow_v v] at hrtight
          linarith
        · have hmem : v ∈ cliques i ∧ c = c'.1 := by
            by_contra hnot
            simp only [A, hnot, ↓reduceIte] at hrpos
            exact lt_irrefl _ hrpos
          rcases hmem with ⟨hvC, hcc'⟩
          rw [hrow_ic i c', ← hcc'] at hrtight
          have hsub : ∑ u ∈ cliques i, y u c ≤ ∑ u ∈ insert v (outNbr E v), y u c := by
            rw [← Finset.sum_filter_add_sum_filter_not (cliques i) (fun u => 0 < y u c)]
            have hzero : ∑ u ∈ (cliques i).filter (fun u => ¬ 0 < y u c), y u c = 0 :=
              Finset.sum_eq_zero fun u hu =>
                le_antisymm (not_lt.mp (Finset.mem_filter.mp hu).2) (hy_nonneg u c)
            rw [hzero, add_zero]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => hy_nonneg u c)
            intro u hu
            rcases Finset.mem_filter.mp hu with ⟨huC, hypos⟩
            have hcLu : c ∈ L u := by
              by_contra hnot
              rw [hy_zero u c hnot] at hypos
              exact lt_irrefl _ hypos
            have hxpos : 0 < x ⟨u, ⟨c, hcLu⟩⟩ := by
              simpa [y, hcLu] using hypos
            have hApos_u : 0 < A (Sum.inr (i, c')) ⟨u, ⟨c, hcLu⟩⟩ := by
              simp [A, huC, hcc']
            have hord_u : rank i v ≤ rank i u := hrord ⟨u, ⟨c, hcLu⟩⟩ hxpos hApos_u
            by_cases huv : u = v
            · rw [huv]; exact Finset.mem_insert_self v _
            · exact Finset.mem_insert_of_mem
                (mem_outNbr.mpr (hrank i v hvC u huC (Ne.symm huv) hord_u))
          have hv_not : v ∉ outNbr E v := fun h => hloop v (mem_outNbr.mp h)
          rw [Finset.sum_insert hv_not] at hsub
          linarith
      have hsum_ge : ((L v).card : 𝕜) ≤
          (∑ c ∈ L v, y v c) + ∑ u ∈ outNbr E v, ∑ c ∈ L v, y u c := by
        calc
          ((L v).card : 𝕜) = ∑ _c ∈ L v, (1 : 𝕜) := by simp
          _ ≤ ∑ c ∈ L v, (y v c + ∑ u ∈ outNbr E v, y u c) :=
              Finset.sum_le_sum fun c hc => hcol_ge c hc
          _ = (∑ c ∈ L v, y v c) + ∑ c ∈ L v, ∑ u ∈ outNbr E v, y u c :=
              Finset.sum_add_distrib
          _ = (∑ c ∈ L v, y v c) + ∑ u ∈ outNbr E v, ∑ c ∈ L v, y u c := by
              rw [Finset.sum_comm]
      have hout_le : ∑ u ∈ outNbr E v, ∑ c ∈ L v, y u c ≤ ((outNbr E v).card : 𝕜) := by
        calc
          ∑ u ∈ outNbr E v, ∑ c ∈ L v, y u c
            ≤ ∑ u ∈ outNbr E v, ∑ c ∈ L u, y u c := by
                refine Finset.sum_le_sum fun u _ => ?_
                rw [← Finset.sum_filter_add_sum_filter_not (L v) (fun c => c ∈ L u)]
                have h0 : ∑ c ∈ (L v).filter (fun c => c ∉ L u), y u c = 0 :=
                  Finset.sum_eq_zero fun c hc => hy_zero u c (Finset.mem_filter.mp hc).2
                rw [h0, add_zero]
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (fun c hc => (Finset.mem_filter.mp hc).2) (fun c _ _ => hy_nonneg u c)
          _ ≤ ∑ _u ∈ outNbr E v, (1 : 𝕜) := Finset.sum_le_sum fun u _ => hv_le u
          _ = ((outNbr E v).card : 𝕜) := by simp
      have hcard_ge : ((outNbr E v).card : 𝕜) + 1 ≤ ((L v).card : 𝕜) := by
        exact_mod_cast hL v
      linarith
    exact ⟨y, hy_nonneg, hy_zero, hv_eq, hclq_le⟩

/-- **Corollary 4.4a (`scarf_fractional_stable_hypergraph_matching`, Bridge to `Tuza`)**:
Every finite hypergraph `inc : E_idx → Finset V` (with nonempty hyperedges) equipped with arbitrary
vertex preference orders `rank : V → E_idx → ℕ` admits a dominating (stable) fractional matching
`x : E_idx → 𝕜` over any ordered field `𝕜`. -/
theorem scarf_fractional_stable_hypergraph_matching {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {V E_idx : Type*} [Finite V] [Fintype E_idx]
    (inc : E_idx → Finset V) (rank : V → E_idx → ℕ)
    (hne : ∀ e : E_idx, (inc e).Nonempty) :
    ∃ x : E_idx → 𝕜,
      (∀ e, 0 ≤ x e) ∧
      (∀ v : V, ∑ e ∈ incidentEdges inc v, x e ≤ 1) ∧
      ∀ e : E_idx, ∃ v ∈ inc e,
        (∑ f ∈ incidentEdges inc v, x f = 1) ∧
        (∀ f : E_idx, v ∈ inc f → 0 < x f → rank v e ≤ rank v f) ∧
        (∑ f ∈ (incidentEdges inc v).filter (fun f => rank v e ≤ rank v f), x f = 1) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rcases isEmpty_or_nonempty E_idx with hEemp | hEne
  · refine ⟨isEmptyElim, fun e => isEmptyElim e, fun v => ?_, fun e => isEmptyElim e⟩
    rw [Finset.eq_empty_of_isEmpty (incidentEdges inc v), Finset.sum_empty]
    exact zero_le_one
  · obtain ⟨e₀⟩ := hEne
    rcases hne e₀ with ⟨v₀, _⟩
    let A : V → E_idx → 𝕜 := fun v e => if v ∈ inc e then 1 else 0
    have hA_nonneg : ∀ v e, 0 ≤ A v e := fun v e => by dsimp only [A]; split_ifs <;> norm_num
    have hA_col : ∀ e : E_idx, ∃ v : V, 0 < A v e := fun e => by
      rcases hne e with ⟨v, hv⟩
      exact ⟨v, by simp [A, hv]⟩
    rcases scarf_fintype ⟨v₀⟩ A (fun _ => 1) rank hA_nonneg hA_col (fun _ => zero_lt_one) with
      ⟨x, hx_nonneg, hx_le, hx_dom⟩
    have hsum_A : ∀ v : V, ∑ e : E_idx, A v e * x e = ∑ e ∈ incidentEdges inc v, x e := by
      intro v
      have h1 : ∑ e : E_idx, A v e * x e =
          ∑ e : E_idx, if e ∈ incidentEdges inc v then x e else 0 :=
        Finset.sum_congr rfl fun e _ => by
          dsimp only [A]
          by_cases h : v ∈ inc e
          · simp [h, mem_incidentEdges.mpr h]
          · simp [h, mt mem_incidentEdges.mp h]
      rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    refine ⟨x, hx_nonneg, fun v => by rw [← hsum_A v]; exact hx_le v, fun e => ?_⟩
    rcases hx_dom e with ⟨v, hvpos, hvtight, hvord⟩
    have hve : v ∈ inc e := by
      by_contra hnot
      simp only [A, hnot, ↓reduceIte] at hvpos
      exact lt_irrefl _ hvpos
    rw [hsum_A v] at hvtight
    have hord' : ∀ f : E_idx, v ∈ inc f → 0 < x f → rank v e ≤ rank v f :=
      fun f hvf hxf => hvord f hxf (by simp [A, hvf])
    have hfilt_eq : ∑ f ∈ (incidentEdges inc v).filter (fun f => rank v e ≤ rank v f), x f = 1 := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (incidentEdges inc v)
        (fun f => rank v e ≤ rank v f) x
      have h0 : ∑ f ∈ (incidentEdges inc v).filter (fun f => ¬ rank v e ≤ rank v f), x f = 0 := by
        refine Finset.sum_eq_zero fun f hf => ?_
        rcases Finset.mem_filter.mp hf with ⟨hfi, hnotle⟩
        have hle0 : x f ≤ 0 := by
          by_contra hgt
          push Not at hgt
          exact hnotle (hord' f (mem_incidentEdges.mp hfi) hgt)
        exact le_antisymm hle0 (hx_nonneg f)
      linarith
    exact ⟨v, hve, hvtight, hord', hfilt_eq⟩

/-- **Corollary 4.4b (`scarf_rUniform_saturated_transversal`, Tuza `τ(H) ≤ r · |x| ≤ r · ν*(H)`)**:
For every `r`-bounded hypergraph (`∀ e, (inc e).card ≤ r`) with nonempty hyperedges, the vertices
saturated by Scarf's dominating fractional matching `x` form an integral transversal `S` satisfying
`|S| ≤ r · ∑ e, x e ≤ r · ν*(H)`. -/
theorem scarf_rUniform_saturated_transversal {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {V E_idx : Type*} [Finite V] [Fintype E_idx]
    (inc : E_idx → Finset V) (rank : V → E_idx → ℕ) (r : ℕ)
    (hne : ∀ e : E_idx, (inc e).Nonempty)
    (hcard : ∀ e : E_idx, (inc e).card ≤ r) :
    ∃ (x : E_idx → 𝕜) (S : Finset V),
      (∀ e, 0 ≤ x e) ∧
      (∀ v : V, ∑ e ∈ incidentEdges inc v, x e ≤ 1) ∧
      (∀ e : E_idx, ∃ v ∈ S, v ∈ inc e) ∧
      (S.card : 𝕜) ≤ (r : 𝕜) * ∑ e : E_idx, x e ∧
      ∀ ν_star : 𝕜,
        (∀ y : E_idx → 𝕜, (∀ e, 0 ≤ y e) →
          (∀ v : V, ∑ e ∈ incidentEdges inc v, y e ≤ 1) → ∑ e : E_idx, y e ≤ ν_star) →
        (S.card : 𝕜) ≤ (r : 𝕜) * ν_star := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rcases scarf_fractional_stable_hypergraph_matching (𝕜 := 𝕜) inc rank hne with
    ⟨x, hx_nonneg, hx_le, hx_dom⟩
  let S : Finset V := Finset.univ.filter (fun v : V => ∑ e ∈ incidentEdges inc v, x e = 1)
  have htrans : ∀ e : E_idx, ∃ v ∈ S, v ∈ inc e := by
    intro e
    rcases hx_dom e with ⟨v, hve, htight, _⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, htight⟩, hve⟩
  have hbound : (S.card : 𝕜) ≤ (r : 𝕜) * ∑ e : E_idx, x e := by
    have hdbl : ∑ v : V, ∑ e ∈ incidentEdges inc v, x e =
        ∑ e : E_idx, ((inc e).card : 𝕜) * x e := by
      have h1 : ∀ v : V, ∑ e ∈ incidentEdges inc v, x e =
          ∑ e : E_idx, if v ∈ inc e then x e else 0 := by
        intro v
        rw [← Finset.univ_inter (incidentEdges inc v), ← Finset.sum_ite_mem]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : v ∈ inc e
        · simp [h, mem_incidentEdges.mpr h]
        · simp [h, mt mem_incidentEdges.mp h]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    calc
      (S.card : 𝕜) = ∑ _v ∈ S, (1 : 𝕜) := by simp
      _ = ∑ v ∈ S, ∑ e ∈ incidentEdges inc v, x e :=
          Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2.symm
      _ ≤ ∑ v : V, ∑ e ∈ incidentEdges inc v, x e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun v _ _ => Finset.sum_nonneg fun e _ => hx_nonneg e)
      _ = ∑ e : E_idx, ((inc e).card : 𝕜) * x e := hdbl
      _ ≤ ∑ e : E_idx, (r : 𝕜) * x e := by
          refine Finset.sum_le_sum fun e _ => ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard e) (hx_nonneg e)
      _ = (r : 𝕜) * ∑ e : E_idx, x e := by rw [← Finset.mul_sum]
  refine ⟨x, S, hx_nonneg, hx_le, htrans, hbound, fun ν_star hν => ?_⟩
  exact hbound.trans (mul_le_mul_of_nonneg_left (hν x hx_nonneg hx_le) (Nat.cast_nonneg r))

end ScarfCorollaries

end ScarfKKMAndKernels

/-! ## Axiom Audits (`#guard_msgs in #print axioms`) -/

section AxiomChecks

/--
info: 'ScarfKKMAndKernels.pseudomanifold_sperner_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.pseudomanifold_sperner_parity

/--
info: 'ScarfKKMAndKernels.kuhn_three_case_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.kuhn_three_case_involution

/--
info: 'ScarfKKMAndKernels.kuhn_sperner_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.kuhn_sperner_odd

/--
info: 'ScarfKKMAndKernels.discrete_kkm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.discrete_kkm

/--
info: 'ScarfKKMAndKernels.double_mesh_choquet_approx_kakutani' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.double_mesh_choquet_approx_kakutani

/--
info: 'ScarfKKMAndKernels.transpose_weight_duality_approx_fixed_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.transpose_weight_duality_approx_fixed_point

/--
info: 'ScarfKKMAndKernels.bilinear_transpose_weight_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.bilinear_transpose_weight_dual

/--
info: 'ScarfKKMAndKernels.lex_pivot_exact_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.lex_pivot_exact_involution

/--
info: 'ScarfKKMAndKernels.ordinal_replace_exact_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.ordinal_replace_exact_involution

/--
info: 'ScarfKKMAndKernels.scarf_odd_solutions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.scarf_odd_solutions

/--
info: 'ScarfKKMAndKernels.scarf_solution_of_dominating_lexBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.scarf_solution_of_dominating_lexBasis

/--
info: 'ScarfKKMAndKernels.scarf_lemma_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.scarf_lemma_exact

/--
info: 'ScarfKKMAndKernels.aharoni_holzman_fractional_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.aharoni_holzman_fractional_kernel

/--
info: 'ScarfKKMAndKernels.exists_landau_twoSink_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.exists_landau_twoSink_order

/--
info: 'ScarfKKMAndKernels.unconditional_fractional_quasi_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.unconditional_fractional_quasi_kernel

/--
info: 'ScarfKKMAndKernels.fractional_quasi_kernel_sum_le_half_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.fractional_quasi_kernel_sum_le_half_card

/--
info: 'ScarfKKMAndKernels.unconditional_fractional_quasi_kernel_half_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.unconditional_fractional_quasi_kernel_half_bound

/--
info: 'ScarfKKMAndKernels.scarf_fractional_galvin_list_coloring' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.scarf_fractional_galvin_list_coloring

/--
info: 'ScarfKKMAndKernels.scarf_fractional_stable_hypergraph_matching' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.scarf_fractional_stable_hypergraph_matching

/--
info: 'ScarfKKMAndKernels.scarf_rUniform_saturated_transversal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.scarf_rUniform_saturated_transversal

/--
info: 'ScarfKKMAndKernels.prefExt_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.prefExt_mono

/--
info: 'ScarfKKMAndKernels.sum_baryCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.sum_baryCoord

/--
info: 'ScarfKKMAndKernels.coordSum_kuhnVert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.coordSum_kuhnVert

/--
info: 'ScarfKKMAndKernels.kuhnVert_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.kuhnVert_injective

/--
info: 'ScarfKKMAndKernels.card_kuhnSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.card_kuhnSet

/--
info: 'ScarfKKMAndKernels.kuhnVert_succ_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.kuhnVert_succ_sub

/--
info: 'ScarfKKMAndKernels.kuhnSet_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.kuhnSet_injective

/--
info: 'ScarfKKMAndKernels.simplexPoint_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.simplexPoint_nonneg

/--
info: 'ScarfKKMAndKernels.sum_simplexPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.sum_simplexPoint

/--
info: 'ScarfKKMAndKernels.card_slackBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.card_slackBasis

/--
info: 'ScarfKKMAndKernels.scarfOrdinal_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ScarfKKMAndKernels.scarfOrdinal_injective

end AxiomChecks
