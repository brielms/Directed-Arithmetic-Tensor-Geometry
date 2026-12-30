/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Discharging
import DATG.Core.PlanarDuality
import DATG.Targets.ES.BrooksAndPlanar
import DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar
import DATG.Targets.ES.UnconditionalSixReselection
import DATG.Targets.NL.HereditaryAndC4Free
import Mathlib.Tactic

/-!
# DATG.Targets.ES.TwoFoldThresholdPlanar — 2-Fold 9-Color Local Threshold Law `L₉`, Rescued Planar `ES-QK` (`6356/12475`, `1169/3438`), High-Indegree Core `< 7/12`, & Exact Obstructions

Machine-checked Lean 4.35 certification of Carbon #8 Objective 2 (Theorems 2.1, 2.2 &
Obstructions 2.A, 2.B) for the Erdős–Székely quasi-kernel conjecture (`ES-QK`), allowing
arbitrary digons and unbounded out-degrees throughout, with zero Four-Color Theorem assumptions:

1. **Theorem 2.1 (`twoFoldThresholdSet`, `isKernelPerfect_twoFoldThresholdSet`,
   `twoFoldThresholdSet_palette_floor`, `twoFoldSingletonBlockKPSet`,
   `planar_deltaIn_le_three_vQK_le_6356_12475`, `planar_deltaIn_le_three_vQK_le_1892_3705`,
   `planar_deltaIn_le_two_indep_trace_le_1169_3438`, `planar_oriented_diamondFree_kp_17053_37050`,
   `planar_oriented_c4Free_kp_49687_103740`):**
   - Brand-new 2-fold 9-color local second-label threshold KP law `twoFoldThresholdSet` (`L₉(π)`),
     its unconditional hereditary kernel-perfection (arbitrary digons), and exact closed-form
     palette floors `Φ₉(s) = (1, 25/36, 5/9, 29/60, 4/9, 107/252, 5/12, 5/12)` for `s = 2..9`.
   - Singleton-first 5-layer KP law `twoFoldSingletonBlockKPSet` (`P_{1,2,2,2,2}`) and exact
     Block-0 depth-2 rescue on `pairBlock9Set` (`P_{2,2,2,2}`) and `twoFoldSingletonBlockKPSet`.
   - Zero-4CT arbitrary-digon planar records:
     * `Δ⁻(G) ≤ 3 ⇒ HasQKLoadLe (6356 / 12475)`, `12475 * G.q2 ≤ 6356 * |V|`, weighted 2-QK,
       `DPCG.vQK ≤ 6356 / 12475` (and 2-law `μ₂₄₇` bound `1892 / 3705`);
     * `Δ⁻(G) ≤ 2` independent-set exit trace `≤ 1169 / 3438`;
     * Unified all-degree law `μ₂₄₇` yielding zero-4CT oriented diamond-free planar
       `kp ≥ (17053 / 37050) |V|` and `C₄`-free planar `kp ≥ (49687 / 103740) |V|`.
2. **Theorem 2.2 (`planar_highInDegCore_convex_mixture_vQK_lt_seven_twelfths` & Corollaries):**
   - Global zero-4CT planar `v_QK < 7/12` at UNBOUNDED `Δ⁻` whenever `V_{≥4}` admits an induced
     KP cover of marginal `5/12 + ε₄` (`ε₄ > 0`), proving
     `HasQKLoadLe (7/12 - 1077 * ε₄ / (7252 + 14820 * ε₄))` (`< 7/12`), with explicit corollaries
     for independent (`8645 / 15897`), triangle-free (`4861 / 8487`), and `Δ⁻ ≤ 2`
     (`17711069 / 30858945`) high-indegree cores.
3. **Obstructions 2.A & 2.B (`oriented_C9_antihole_twoFold_five_twelfths_sharp`,
   `vacatedDisk_star_listExtension_nine_halves_wall`):**
   - Explicit 9-vertex oriented 3-regular anti-hole `C₉^{2,4,6}` hitting exact `5/12` on both
     full-rescue `pairBlock9Set` (`P_{2,2,2,2}`) and `twoFoldThresholdSet` (`L₉`).
   - Exact algebraic 2-leaf star list-extension wall `2(a - 4b) < b ↔ 2a < 9b` and explicit
     3-fold 13-coloring refutation (`a = 13, b = 3`).
-/

namespace DATG.Targets.ES.TwoFoldThresholdPlanar

open Finset
open scoped BigOperators Classical
open DATG.Core
open DATG.Core.Bridges
open DATG.Targets.ES.BrooksAndPlanar
open DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar
open DATG.Targets.ES.UnconditionalSixReselection
open DATG.Targets.NL.HereditaryAndC4Free

/-! ## Section 1: Exact Permutation-Counting Primitives (Fixed Prefix & Order Symmetry) -/

section PermCounting

/-- Exact count of permutations `π : Equiv.Perm α` extending a fixed injection `e : ↥U ↪ α`. -/
private lemma card_perm_extending_gen {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (e : ↥U ↪ α) :
    (Finset.univ.filter (fun π : Equiv.Perm α => ∀ x : ↥U, π x.1 = e x)).card =
      (Fintype.card α - U.card).factorial := by
  let im : Finset α := Finset.univ.image e
  have him_card : im.card = U.card := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_coe]
  have hcard_c1 : Fintype.card {x : α // x ∉ U} = Fintype.card α - U.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hcard_c2 : Fintype.card {y : α // y ∉ im} = Fintype.card α - U.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, him_card]
  let S : Finset (Equiv.Perm α) := Finset.univ.filter (fun π : Equiv.Perm α => ∀ x : ↥U, π x.1 = e x)
  have hbij : Nonempty (↥S ≃ ({x : α // x ∉ U} ≃ {y : α // y ∉ im})) := by
    refine ⟨{
      toFun := fun ⟨π, hπ⟩ =>
        have hπ_ext : ∀ x : ↥U, π x.1 = e x := (Finset.mem_filter.mp hπ).2
        { toFun := fun ⟨x, hx⟩ => ⟨π x, fun hmem => by
            rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
            exact hx ((π.injective (hu.symm.trans (hπ_ext u).symm)) ▸ u.2)⟩
          invFun := fun ⟨y, hy⟩ => ⟨π.symm y, fun hmem => by
            have hy_im : y ∈ im := Finset.mem_image.mpr ⟨⟨π.symm y, hmem⟩, Finset.mem_univ _,
              by rw [← hπ_ext ⟨π.symm y, hmem⟩, Equiv.apply_symm_apply]⟩
            exact hy hy_im⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (π.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ => Subtype.ext (π.apply_symm_apply y) }
      invFun := fun σ =>
        let g : α → α := fun x => if hx : x ∈ U then e ⟨x, hx⟩ else (σ ⟨x, hx⟩).1
        have hg_inj : Function.Injective g := fun x₁ x₂ h => by
          dsimp only [g] at h
          split_ifs at h with h1 h2 h2
          · exact congrArg Subtype.val (e.injective h)
          · exfalso; exact (σ ⟨x₂, h2⟩).2 (h ▸ Finset.mem_image_of_mem e (Finset.mem_univ (⟨x₁, h1⟩ : ↥U)))
          · exfalso; exact (σ ⟨x₁, h1⟩).2 (h.symm ▸ Finset.mem_image_of_mem e (Finset.mem_univ (⟨x₂, h2⟩ : ↥U)))
          · exact congrArg Subtype.val (σ.injective (Subtype.ext h))
        let π : Equiv.Perm α := Equiv.ofBijective g ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
        ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => by
          change g x.1 = e x; simp [g, x.2]⟩⟩
      left_inv := fun ⟨π, hπ⟩ => by
        apply Subtype.ext; ext x
        have hπ_ext : ∀ u : ↥U, π u.1 = e u := (Finset.mem_filter.mp hπ).2
        change (if hx : x ∈ U then e ⟨x, hx⟩ else π x) = π x
        split_ifs with hx
        · exact (hπ_ext ⟨x, hx⟩).symm
        · rfl
      right_inv := fun σ => by
        ext ⟨x, hx⟩
        change (if hx' : x ∈ U then e ⟨x, hx'⟩ else (σ ⟨x, hx'⟩).1) = (σ ⟨x, hx⟩).1
        simp [hx] }⟩
  rcases hbij with ⟨eqv⟩
  have h1 : S.card = Fintype.card ({x : α // x ∉ U} ≃ {y : α // y ∉ im}) := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr eqv
  have eqv_c : {x : α // x ∉ U} ≃ {y : α // y ∉ im} := Fintype.equivOfCardEq (hcard_c1.trans hcard_c2.symm)
  have h2 : Fintype.card ({x : α // x ∉ U} ≃ {y : α // y ∉ im}) =
      Fintype.card (Equiv.Perm {x : α // x ∉ U}) :=
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eqv_c.symm)
  rw [h1, h2, Fintype.card_perm, hcard_c1]

/-- Universal triple-target permutation count: `P` maps into `Q`, `A` into `R₁`, `B` into `R₂`,
with `P, A, B` pairwise disjoint, `Q` disjoint from `R₂`, and `R₁ ⊆ R₂`. -/
private lemma card_perm_maps_triple_into {α : Type*} [Fintype α] [DecidableEq α]
    {P A B Q R₁ R₂ : Finset α}
    (hPA : Disjoint P A) (hPB : Disjoint P B) (hAB : Disjoint A B)
    (hQR₂ : Disjoint Q R₂) (hR : R₁ ⊆ R₂) :
    (Finset.univ.filter (fun π : Equiv.Perm α =>
      (∀ p ∈ P, π p ∈ Q) ∧ (∀ a ∈ A, π a ∈ R₁) ∧ (∀ b ∈ B, π b ∈ R₂))).card =
    Q.card.descFactorial P.card * R₁.card.descFactorial A.card *
      (R₂.card - A.card).descFactorial B.card *
      (Fintype.card α - P.card - A.card - B.card).factorial := by
  let Ev := Finset.univ.filter (fun π : Equiv.Perm α =>
    (∀ p ∈ P, π p ∈ Q) ∧ (∀ a ∈ A, π a ∈ R₁) ∧ (∀ b ∈ B, π b ∈ R₂))
  let fibP (eP : ↥P ↪ ↥Q) : Finset (Equiv.Perm α) :=
    Ev.filter (fun π => ∀ p : ↥P, π p.1 = (eP p).1)
  have hEv_bi : Ev = Finset.univ.biUnion fibP := by
    ext π
    simp only [Ev, fibP, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨hP, hA, hB⟩
      let eP : ↥P ↪ ↥Q := ⟨fun p => ⟨π p.1, hP p.1 p.2⟩,
        fun p₁ p₂ h => Subtype.ext (π.injective (congrArg Subtype.val h))⟩
      exact ⟨eP, ⟨hP, hA, hB⟩, fun _ => rfl⟩
    · rintro ⟨_, hEv, _⟩; exact hEv
  have hdisjP : Set.PairwiseDisjoint (↑(Finset.univ : Finset (↥P ↪ ↥Q)) : Set (↥P ↪ ↥Q)) fibP := by
    intro e₁ _ e₂ _ hne
    refine Finset.disjoint_left.mpr fun π h1 h2 => hne ?_
    ext p; exact (Finset.mem_filter.mp h1).2 p |>.symm.trans ((Finset.mem_filter.mp h2).2 p)
  have hfibP_card : ∀ eP : ↥P ↪ ↥Q,
      (fibP eP).card = R₁.card.descFactorial A.card * (R₂.card - A.card).descFactorial B.card *
        (Fintype.card α - P.card - A.card - B.card).factorial := by
    intro eP
    let fibA (eA : ↥A ↪ ↥R₁) : Finset (Equiv.Perm α) :=
      (fibP eP).filter (fun π => ∀ a : ↥A, π a.1 = (eA a).1)
    have hfibP_bi : fibP eP = Finset.univ.biUnion fibA := by
      ext π
      simp only [fibP, Ev, fibA, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hP, hA, hB⟩, hExtP⟩
        let eA : ↥A ↪ ↥R₁ := ⟨fun a => ⟨π a.1, hA a.1 a.2⟩,
          fun a₁ a₂ h => Subtype.ext (π.injective (congrArg Subtype.val h))⟩
        exact ⟨eA, ⟨⟨hP, hA, hB⟩, hExtP⟩, fun _ => rfl⟩
      · rintro ⟨_, h, _⟩; exact h
    have hdisjA : Set.PairwiseDisjoint (↑(Finset.univ : Finset (↥A ↪ ↥R₁)) : Set (↥A ↪ ↥R₁)) fibA := by
      intro e₁ _ e₂ _ hne
      refine Finset.disjoint_left.mpr fun π h1 h2 => hne ?_
      ext a; exact (Finset.mem_filter.mp h1).2 a |>.symm.trans ((Finset.mem_filter.mp h2).2 a)
    have hfibA_card : ∀ eA : ↥A ↪ ↥R₁,
        (fibA eA).card = (R₂.card - A.card).descFactorial B.card *
          (Fintype.card α - P.card - A.card - B.card).factorial := by
      intro eA
      let imA : Finset α := Finset.univ.image (fun a : ↥A => (eA a).1)
      have himA_sub : imA ⊆ R₂ := fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩; exact hR (eA a).2
      have himA_card : imA.card = A.card := by
        rw [Finset.card_image_of_injective _ (fun x y h => eA.injective (Subtype.ext h)),
          Finset.card_univ, Fintype.card_coe]
      let R₂' : Finset α := R₂ \ imA
      have hR₂'_card : R₂'.card = R₂.card - A.card := by
        rw [Finset.card_sdiff_of_subset himA_sub, himA_card]
      let fibB (eB : ↥B ↪ ↥R₂') : Finset (Equiv.Perm α) :=
        Finset.univ.filter (fun π : Equiv.Perm α =>
          (∀ p : ↥P, π p.1 = (eP p).1) ∧ (∀ a : ↥A, π a.1 = (eA a).1) ∧ (∀ b : ↥B, π b.1 = (eB b).1))
      have hfibA_bi : fibA eA = Finset.univ.biUnion fibB := by
        ext π
        simp only [fibA, fibP, Ev, fibB, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨⟨⟨_, _, hB⟩, hExtP⟩, hExtA⟩
          have hB' : ∀ b : ↥B, π b.1 ∈ R₂' := fun b =>
            Finset.mem_sdiff.mpr ⟨hB b.1 b.2, fun hmem => by
              rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
              exact Finset.disjoint_left.mp hAB a.2 ((π.injective ((hExtA a).trans ha)).symm ▸ b.2)⟩
          let eB : ↥B ↪ ↥R₂' := ⟨fun b => ⟨π b.1, hB' b⟩,
            fun b₁ b₂ h => Subtype.ext (π.injective (congrArg Subtype.val h))⟩
          exact ⟨eB, hExtP, hExtA, fun _ => rfl⟩
        · rintro ⟨eB, hExtP, hExtA, hExtB⟩
          exact ⟨⟨⟨fun p hp => by rw [hExtP ⟨p, hp⟩]; exact (eP ⟨p, hp⟩).2,
            fun a ha => by rw [hExtA ⟨a, ha⟩]; exact (eA ⟨a, ha⟩).2,
            fun b hb => by rw [hExtB ⟨b, hb⟩]; exact (Finset.mem_sdiff.mp (eB ⟨b, hb⟩).2).1⟩, hExtP⟩, hExtA⟩
      have hdisjB : Set.PairwiseDisjoint (↑(Finset.univ : Finset (↥B ↪ ↥R₂')) : Set (↥B ↪ ↥R₂')) fibB := by
        intro e₁ _ e₂ _ hne
        refine Finset.disjoint_left.mpr fun π h1 h2 => hne ?_
        ext b; exact (Finset.mem_filter.mp h1).2.2.2 b |>.symm.trans ((Finset.mem_filter.mp h2).2.2.2 b)
      have hfibB_card : ∀ eB : ↥B ↪ ↥R₂',
          (fibB eB).card = (Fintype.card α - P.card - A.card - B.card).factorial := by
        intro eB
        let U : Finset α := P ∪ A ∪ B
        let fU : ↥U → α := fun x =>
          if hp : x.1 ∈ P then (eP ⟨x.1, hp⟩).1
          else if ha : x.1 ∈ A then (eA ⟨x.1, ha⟩).1
          else (eB ⟨x.1, by
            rcases Finset.mem_union.mp x.2 with h1 | hB
            · rcases Finset.mem_union.mp h1 with hP' | hA'
              · exact False.elim (hp hP')
              · exact False.elim (ha hA')
            · exact hB⟩).1
        have hfU_inj : Function.Injective fU := by
          intro x₁ x₂ h
          dsimp only [fU] at h
          by_cases hp1 : x₁.1 ∈ P
          · by_cases hp2 : x₂.1 ∈ P
            · simp only [hp1, hp2, ↓reduceDIte] at h
              exact Subtype.ext (congrArg (Subtype.val : ↥P → α) (eP.injective (Subtype.ext h)))
            · by_cases ha2 : x₂.1 ∈ A
              · simp only [hp1, hp2, ha2, ↓reduceDIte] at h
                exfalso; exact Finset.disjoint_left.mp hQR₂ (eP ⟨x₁.1, hp1⟩).2 (h ▸ hR (eA ⟨x₂.1, ha2⟩).2)
              · simp only [hp1, hp2, ha2, ↓reduceDIte] at h
                exfalso; exact Finset.disjoint_left.mp hQR₂ (eP ⟨x₁.1, hp1⟩).2
                  (h ▸ (Finset.mem_sdiff.mp (eB _).2).1)
          · by_cases ha1 : x₁.1 ∈ A
            · by_cases hp2 : x₂.1 ∈ P
              · simp only [hp1, ha1, hp2, ↓reduceDIte] at h
                exfalso; exact Finset.disjoint_left.mp hQR₂ (eP ⟨x₂.1, hp2⟩).2 (h.symm ▸ hR (eA ⟨x₁.1, ha1⟩).2)
              · by_cases ha2 : x₂.1 ∈ A
                · simp only [hp1, ha1, hp2, ha2, ↓reduceDIte] at h
                  exact Subtype.ext (congrArg (Subtype.val : ↥A → α) (eA.injective (Subtype.ext h)))
                · simp only [hp1, ha1, hp2, ha2, ↓reduceDIte] at h
                  exfalso
                  exact (Finset.mem_sdiff.mp (eB _).2).2
                    (h ▸ Finset.mem_image_of_mem (fun a : ↥A => (eA a).1) (Finset.mem_univ (⟨x₁.1, ha1⟩ : ↥A)))
            · by_cases hp2 : x₂.1 ∈ P
              · simp only [hp1, ha1, hp2, ↓reduceDIte] at h
                exfalso; exact Finset.disjoint_left.mp hQR₂ (eP ⟨x₂.1, hp2⟩).2
                  (h.symm ▸ (Finset.mem_sdiff.mp (eB _).2).1)
              · by_cases ha2 : x₂.1 ∈ A
                · simp only [hp1, ha1, hp2, ha2, ↓reduceDIte] at h
                  exfalso
                  exact (Finset.mem_sdiff.mp (eB _).2).2
                    (h.symm ▸ Finset.mem_image_of_mem (fun a : ↥A => (eA a).1) (Finset.mem_univ (⟨x₂.1, ha2⟩ : ↥A)))
                · simp only [hp1, ha1, hp2, ha2, ↓reduceDIte] at h
                  exact Subtype.ext (congrArg (Subtype.val : ↥B → α) (eB.injective (Subtype.ext h)))
        let eU : ↥U ↪ α := ⟨fU, hfU_inj⟩
        have hEq_filt : fibB eB = Finset.univ.filter (fun π : Equiv.Perm α => ∀ x : ↥U, π x.1 = eU x) := by
          ext π; simp only [fibB, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hP, hA, hB⟩ ⟨x, hx⟩
            change π x = fU ⟨x, hx⟩
            dsimp only [fU]
            split_ifs with hp ha
            · exact hP ⟨x, hp⟩
            · exact hA ⟨x, ha⟩
            · exact hB ⟨x, _⟩
          · intro hall
            refine ⟨fun p => ?_, fun a => ?_, fun b => ?_⟩
            · have h := hall ⟨p.1, Finset.mem_union_left B (Finset.mem_union_left A p.2)⟩
              simpa [eU, fU, p.2] using h
            · have haNotP : a.1 ∉ P := Finset.disjoint_right.mp hPA a.2
              have h := hall ⟨a.1, Finset.mem_union_left B (Finset.mem_union_right P a.2)⟩
              simpa [eU, fU, haNotP, a.2] using h
            · have hbNotP : b.1 ∉ P := Finset.disjoint_right.mp hPB b.2
              have hbNotA : b.1 ∉ A := Finset.disjoint_right.mp hAB b.2
              have h := hall ⟨b.1, Finset.mem_union_right (P ∪ A) b.2⟩
              simpa [eU, fU, hbNotP, hbNotA] using h
        have hU_card : U.card = P.card + A.card + B.card := by
          dsimp only [U]
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hPB, hAB⟩),
            Finset.card_union_of_disjoint hPA]
        rw [hEq_filt, card_perm_extending_gen U eU, hU_card, Nat.sub_add_eq, Nat.sub_add_eq]
      rw [hfibA_bi, Finset.card_biUnion hdisjB, Finset.sum_congr rfl fun eB _ => hfibB_card eB,
        Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
        hR₂'_card, smul_eq_mul]
    rw [hfibP_bi, Finset.card_biUnion hdisjA, Finset.sum_congr rfl fun eA _ => hfibA_card eA,
      Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
      smul_eq_mul, mul_assoc]
  change Ev.card = _
  rw [hEv_bi, Finset.card_biUnion hdisjP, Finset.sum_congr rfl fun eP _ => hfibP_card eP,
    Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
    smul_eq_mul]; ring

/-- Exact symmetry rewrite for `π.symm` on the triple-target permutation count. -/
private lemma card_perm_symm_maps_triple_into {α : Type*} [Fintype α] [DecidableEq α]
    {P A B Q R₁ R₂ : Finset α}
    (hPA : Disjoint P A) (hPB : Disjoint P B) (hAB : Disjoint A B)
    (hQR₂ : Disjoint Q R₂) (hR : R₁ ⊆ R₂) :
    (Finset.univ.filter (fun π : Equiv.Perm α =>
      (∀ p ∈ P, π.symm p ∈ Q) ∧ (∀ a ∈ A, π.symm a ∈ R₁) ∧ (∀ b ∈ B, π.symm b ∈ R₂))).card =
    Q.card.descFactorial P.card * R₁.card.descFactorial A.card *
      (R₂.card - A.card).descFactorial B.card *
      (Fintype.card α - P.card - A.card - B.card).factorial := by
  let S₁ := Finset.univ.filter (fun π : Equiv.Perm α =>
    (∀ p ∈ P, π.symm p ∈ Q) ∧ (∀ a ∈ A, π.symm a ∈ R₁) ∧ (∀ b ∈ B, π.symm b ∈ R₂))
  let S₂ := Finset.univ.filter (fun π : Equiv.Perm α =>
    (∀ p ∈ P, π p ∈ Q) ∧ (∀ a ∈ A, π a ∈ R₁) ∧ (∀ b ∈ B, π b ∈ R₂))
  have himg : S₁.image Equiv.symm = S₂ := by
    ext σ; simp only [S₁, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨π, hπ, heq⟩ => heq ▸ hπ,
      fun hσ => ⟨σ.symm, by simpa only [Equiv.symm_symm] using hσ, Equiv.symm_symm σ⟩⟩
  have hc : S₁.card = S₂.card := by
    rw [← himg, Finset.card_image_of_injective _ Equiv.symm_bijective.injective]
  exact hc.trans (card_perm_maps_triple_into hPA hPB hAB hQR₂ hR)

/-- Fixed-prefix layer-winning permutation count: `P` maps into `Q`, `A` and `B` map into `R₂`,
and NOT all of `A` maps into `R₁`. -/
private lemma card_perm_symm_fixed_prefix_win {α : Type*} [Fintype α] [DecidableEq α]
    {P A B Q R₁ R₂ : Finset α}
    (hPA : Disjoint P A) (hPB : Disjoint P B) (hAB : Disjoint A B)
    (hQR₂ : Disjoint Q R₂) (hR : R₁ ⊆ R₂)
    (Pred : Equiv.Perm α → Prop) [DecidablePred Pred]
    (hPred : ∀ π, Pred π ↔
      (∀ p ∈ P, π.symm p ∈ Q) ∧ (∀ a ∈ A, π.symm a ∈ R₂) ∧
      (∀ b ∈ B, π.symm b ∈ R₂) ∧ ¬ (∀ a ∈ A, π.symm a ∈ R₁)) :
    (Finset.univ.filter Pred).card =
      Q.card.descFactorial P.card *
        (R₂.card.descFactorial A.card - R₁.card.descFactorial A.card) *
        (R₂.card - A.card).descFactorial B.card *
        (Fintype.card α - P.card - A.card - B.card).factorial := by
  let All := Finset.univ.filter (fun π : Equiv.Perm α =>
    (∀ p ∈ P, π.symm p ∈ Q) ∧ (∀ a ∈ A, π.symm a ∈ R₂) ∧ (∀ b ∈ B, π.symm b ∈ R₂))
  let Skip := Finset.univ.filter (fun π : Equiv.Perm α =>
    (∀ p ∈ P, π.symm p ∈ Q) ∧ (∀ a ∈ A, π.symm a ∈ R₁) ∧ (∀ b ∈ B, π.symm b ∈ R₂))
  have hSkip_sub : Skip ⊆ All := fun π hπ => by
    rcases (Finset.mem_filter.mp hπ).2 with ⟨h1, h2, h3⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, fun a ha => hR (h2 a ha), h3⟩
  have hEq : Finset.univ.filter Pred = All \ Skip := by
    ext π; simp only [All, Skip, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hPred]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, fun ⟨_, h2', _⟩ => h4 h2'⟩,
      fun ⟨⟨h1, h2, h3⟩, hn⟩ => ⟨h1, h2, h3, fun h2' => hn ⟨h1, h2', h3⟩⟩⟩
  have hAll_c := card_perm_symm_maps_triple_into hPA hPB hAB hQR₂ (Finset.Subset.refl R₂)
  have hSkip_c := card_perm_symm_maps_triple_into hPA hPB hAB hQR₂ hR
  rw [hEq, Finset.card_sdiff_of_subset hSkip_sub]
  change All.card - Skip.card = _
  rw [show All.card = _ from (congrArg Finset.card (by ext π; simp [All])).trans hAll_c,
    show Skip.card = _ from (congrArg Finset.card (by ext π; simp [Skip])).trans hSkip_c,
    ← Nat.sub_mul, ← Nat.sub_mul, ← Nat.mul_sub_left_distrib]

end PermCounting

/-! ## Section 2: Brand-New 2-Fold 9-Color Local Second-Label Threshold KP Law `L₉` (`twoFoldThresholdSet`) -/

section TwoFoldThresholdLaw

variable {V : Type*}

/-- Rank `rank9 π c = (π.symm c).val ∈ {0, ..., 8}` of label `c : Fin 9` in permutation `π`. -/
def rank9 (π : Equiv.Perm (Fin 9)) (c : Fin 9) : ℕ :=
  (π.symm c).val

lemma rank9_lt_nine (π : Equiv.Perm (Fin 9)) (c : Fin 9) : rank9 π c < 9 :=
  (π.symm c).isLt

lemma rank9_inj (π : Equiv.Perm (Fin 9)) {c₁ c₂ : Fin 9} (h : rank9 π c₁ = rank9 π c₂) :
    c₁ = c₂ :=
  π.symm.injective (Fin.ext h)

lemma rank9_mul_left (τ π : Equiv.Perm (Fin 9)) (c : Fin 9) :
    rank9 (τ * π) (τ c) = rank9 π c := by
  unfold rank9
  congr 1
  rw [Equiv.symm_apply_eq]
  simp

/-- Local 2-fold label palette `S_v = f(v) ∪ ⋃_{u ∈ N^-_T(v)} f(u) ⊆ Fin 9`. -/
noncomputable def twoFoldPaletteOf (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (v : V) : Finset (Fin 9) :=
  f v ∪ (D.inNbrsOn T v).biUnion f

lemma f_subset_twoFoldPaletteOf (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (v : V) :
    f v ⊆ twoFoldPaletteOf D T f v :=
  Finset.subset_union_left

lemma pred_f_subset_twoFoldPaletteOf (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) {u v : V} (hu : u ∈ T) (huv : D.adj u v) :
    f u ⊆ twoFoldPaletteOf D T f v :=
  (Finset.subset_biUnion_of_mem f (D.mem_inNbrsOn.mpr ⟨hu, huv⟩)).trans Finset.subset_union_right

/-- Earliest rank `r₁(v, π) = min_{c ∈ f(v)} rank9 π c` (or sentinel `9` if empty). -/
noncomputable def twoFoldMinRank (π : Equiv.Perm (Fin 9)) (f : V → Finset (Fin 9)) (v : V) : ℕ :=
  if h : (f v).Nonempty then ((f v).image (rank9 π)).min' (h.image _) else 9

/-- Second-earliest rank `t_v(π) = τ₂(rank9 π (S_v)) ∈ {1, ..., 8}` (or sentinel `9` if `|S_v| < 2`). -/
noncomputable def twoFoldThreshold (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) (v : V) : ℕ :=
  let R := (twoFoldPaletteOf D T f v).image (rank9 π)
  if h : 2 ≤ R.card then
    let m := R.min' (Finset.card_pos.mp (by omega))
    (R.erase m).min' (Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]; omega))
  else 9

/-- **The 2-Fold 9-Color Local Second-Label Threshold KP Set `L₉(π)`:**
candidates `r₁(v, π) ≤ t_v(π)` having no candidate predecessor `u → v` with strictly smaller
threshold `t_u(π) < t_v(π)`. -/
noncomputable def twoFoldThresholdSet (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) : Finset V :=
  T.filter (fun v =>
    twoFoldMinRank π f v ≤ twoFoldThreshold D T f π v ∧
    ∀ u ∈ T, D.adj u v →
      twoFoldMinRank π f u ≤ twoFoldThreshold D T f π u →
      ¬ twoFoldThreshold D T f π u < twoFoldThreshold D T f π v)

lemma mem_twoFoldThresholdSet {D : HoleRotation.Digraph V} {T : Finset V}
    {f : V → Finset (Fin 9)} {π : Equiv.Perm (Fin 9)} {v : V} :
    v ∈ twoFoldThresholdSet D T f π ↔
      v ∈ T ∧ twoFoldMinRank π f v ≤ twoFoldThreshold D T f π v ∧
      ∀ u ∈ T, D.adj u v →
        twoFoldMinRank π f u ≤ twoFoldThreshold D T f π u →
        ¬ twoFoldThreshold D T f π u < twoFoldThreshold D T f π v :=
  Finset.mem_filter

lemma twoFoldThresholdSet_subset (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) :
    twoFoldThresholdSet D T f π ⊆ T :=
  Finset.filter_subset _ T

lemma twoFoldThreshold_spec_of_card_ge_two (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) (v : V)
    (h2 : 2 ≤ (twoFoldPaletteOf D T f v).card) :
    let R := (twoFoldPaletteOf D T f v).image (rank9 π)
    let m := R.min' (Finset.card_pos.mp (by
      rw [Finset.card_image_of_injective _ (fun _ _ h => rank9_inj π h)]; omega))
    twoFoldThreshold D T f π v ∈ R ∧
    m < twoFoldThreshold D T f π v ∧
    (∀ r ∈ R, r < twoFoldThreshold D T f π v ↔ r = m) ∧
    (∀ r ∈ R, r ≠ m → twoFoldThreshold D T f π v ≤ r) := by
  have hRcard : ((twoFoldPaletteOf D T f v).image (rank9 π)).card = (twoFoldPaletteOf D T f v).card :=
    Finset.card_image_of_injective _ (fun _ _ h => rank9_inj π h)
  have hR2 : 2 ≤ ((twoFoldPaletteOf D T f v).image (rank9 π)).card := by omega
  dsimp only
  set R := (twoFoldPaletteOf D T f v).image (rank9 π)
  have hRpos : 0 < R.card := by omega
  set m := R.min' (Finset.card_pos.mp hRpos)
  have hR2pos : 0 < (R.erase m).card := by
    rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]; omega
  have ht_eq : twoFoldThreshold D T f π v = (R.erase m).min' (Finset.card_pos.mp hR2pos) := by
    unfold twoFoldThreshold; dsimp only; split_ifs with h
    · rfl
    · exact absurd hR2 h
  have ht_mem_er : twoFoldThreshold D T f π v ∈ R.erase m := ht_eq ▸ Finset.min'_mem _ _
  have ht_mem : twoFoldThreshold D T f π v ∈ R := Finset.erase_subset m R ht_mem_er
  have ht_ne_m : twoFoldThreshold D T f π v ≠ m := (Finset.mem_erase.mp ht_mem_er).1
  have hm_le_t : m ≤ twoFoldThreshold D T f π v := Finset.min'_le R _ ht_mem
  have hm_lt_t : m < twoFoldThreshold D T f π v := lt_of_le_of_ne hm_le_t ht_ne_m.symm
  have hge : ∀ r ∈ R, r ≠ m → twoFoldThreshold D T f π v ≤ r := fun r hr hrm => by
    rw [ht_eq]; exact Finset.min'_le (R.erase m) r (Finset.mem_erase.mpr ⟨hrm, hr⟩)
  refine ⟨ht_mem, hm_lt_t, fun r hr => ?_, hge⟩
  constructor
  · intro hlt; by_contra hrm; have := hge r hr hrm; omega
  · rintro rfl; exact hm_lt_t

lemma twoFoldThreshold_le_nine (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) (v : V) :
    twoFoldThreshold D T f π v ≤ 9 := by
  by_cases h2 : 2 ≤ (twoFoldPaletteOf D T f v).card
  · obtain ⟨ht_mem, _, _, _⟩ := twoFoldThreshold_spec_of_card_ge_two D T f π v h2
    rcases Finset.mem_image.mp ht_mem with ⟨c, _, hc⟩
    rw [← hc]; exact le_of_lt (rank9_lt_nine π c)
  · have hcard : ((twoFoldPaletteOf D T f v).image (rank9 π)).card = (twoFoldPaletteOf D T f v).card :=
      Finset.card_image_of_injective _ (fun _ _ h => rank9_inj π h)
    unfold twoFoldThreshold; dsimp only; split_ifs with h
    · omega
    · exact le_rfl

lemma twoFoldThreshold_eq_nine_iff (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) (v : V) :
    twoFoldThreshold D T f π v = 9 ↔ (twoFoldPaletteOf D T f v).card ≤ 1 := by
  by_cases h2 : 2 ≤ (twoFoldPaletteOf D T f v).card
  · obtain ⟨ht_mem, _, _, _⟩ := twoFoldThreshold_spec_of_card_ge_two D T f π v h2
    rcases Finset.mem_image.mp ht_mem with ⟨c, _, hc⟩
    have hlt := rank9_lt_nine π c
    constructor <;> intro <;> omega
  · have hcard : ((twoFoldPaletteOf D T f v).image (rank9 π)).card = (twoFoldPaletteOf D T f v).card :=
      Finset.card_image_of_injective _ (fun _ _ h => rank9_inj π h)
    have h9 : twoFoldThreshold D T f π v = 9 := by
      unfold twoFoldThreshold; dsimp only; split_ifs with h
      · omega
      · rfl
    constructor <;> intro <;> omega

/-- **Unconditional Hereditary Kernel-Perfection of `twoFoldThresholdSet` (`L₉`, Arbitrary Digons):**
For ANY finite loopless digraph `D` (arbitrary digons allowed!), subset `T`, nonempty proper
set-coloring `f : V → Finset (Fin 9)` (`u → v ⇒ Disjoint (f u) (f v)`), and permutation
`π : Equiv.Perm (Fin 9)`, `twoFoldThresholdSet D T f π` is hereditarily kernel-perfect in `D`. -/
theorem isKernelPerfect_twoFoldThresholdSet [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    {f : V → Finset (Fin 9)}
    (hfne : ∀ v ∈ T, (f v).Nonempty)
    (hfadj : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → Disjoint (f u) (f v))
    (π : Equiv.Perm (Fin 9)) :
    D.IsKernelPerfect (twoFoldThresholdSet D T f π) := by
  let S := twoFoldThresholdSet D T f π
  let B (k : ℕ) : Finset V := S.filter (fun v => twoFoldThreshold D T f π v = k)
  let U (k : ℕ) : Finset V := S.filter (fun v => twoFoldThreshold D T f π v ≤ k)
  have hB_kp : ∀ k ≤ 9, D.IsKernelPerfect (B k) := by
    intro k hk
    by_cases hk9 : k = 9
    · subst hk9
      have hB_ind : D.IsIndep (B 9) := by
        intro u hu v hv huv
        have huT : u ∈ T := twoFoldThresholdSet_subset D T f π (Finset.mem_filter.mp hu).1
        have hvT : v ∈ T := twoFoldThresholdSet_subset D T f π (Finset.mem_filter.mp hv).1
        have hv9 : twoFoldThreshold D T f π v = 9 := (Finset.mem_filter.mp hv).2
        have hle1 : (twoFoldPaletteOf D T f v).card ≤ 1 :=
          (twoFoldThreshold_eq_nine_iff D T f π v).mp hv9
        obtain ⟨cu, hcu⟩ := hfne u huT
        obtain ⟨cv, hcv⟩ := hfne v hvT
        have hne : cu ≠ cv := fun h => Finset.disjoint_left.mp (hfadj u huT v hvT huv) hcu (h ▸ hcv)
        have hsub : ({cu, cv} : Finset (Fin 9)) ⊆ twoFoldPaletteOf D T f v := fun c hc => by
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact pred_f_subset_twoFoldPaletteOf D T f huT huv hcu
          · rw [Finset.mem_singleton.mp hc']; exact f_subset_twoFoldPaletteOf D T f v hcv
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at h2; omega
      simpa using TotalBipartite.isKernelPerfect_of_bipartite D hB_ind
        (fun _ h => False.elim (Finset.notMem_empty _ h))
    · let X : Finset V := (B k).filter (fun v => twoFoldMinRank π f v = k)
      let Y : Finset V := (B k).filter (fun v => twoFoldMinRank π f v < k)
      have hXY_eq : B k = X ∪ Y := by
        ext v; simp only [X, Y, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hv
          have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
          have htk : twoFoldThreshold D T f π v = k := (Finset.mem_filter.mp hv).2
          have hle : twoFoldMinRank π f v ≤ k := htk ▸ (mem_twoFoldThresholdSet.mp hvS).2.1
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inr ⟨hv, hlt⟩
          · exact Or.inl ⟨hv, heq⟩
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      have hX_ind : D.IsIndep X := by
        intro u hu v hv huv
        have huT : u ∈ T := twoFoldThresholdSet_subset D T f π
          (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
        have hvT : v ∈ T := twoFoldThresholdSet_subset D T f π
          (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
        have hru : twoFoldMinRank π f u = k := (Finset.mem_filter.mp hu).2
        have hrv : twoFoldMinRank π f v = k := (Finset.mem_filter.mp hv).2
        have hne_u := hfne u huT
        have hne_v := hfne v hvT
        have hmu := Finset.min'_mem ((f u).image (rank9 π)) (hne_u.image _)
        have hmv := Finset.min'_mem ((f v).image (rank9 π)) (hne_v.image _)
        rw [show ((f u).image (rank9 π)).min' (hne_u.image _) = k by simpa [twoFoldMinRank, hne_u] using hru] at hmu
        rw [show ((f v).image (rank9 π)).min' (hne_v.image _) = k by simpa [twoFoldMinRank, hne_v] using hrv] at hmv
        rcases Finset.mem_image.mp hmu with ⟨cu, hcu, hrcu⟩
        rcases Finset.mem_image.mp hmv with ⟨cv, hcv, hrcv⟩
        have hceq : cu = cv := rank9_inj π (hrcu.trans hrcv.symm)
        exact Finset.disjoint_left.mp (hfadj u huT v hvT huv) hcu (hceq ▸ hcv)
      have hY_ind : D.IsIndep Y := by
        intro u hu v hv huv
        have huB : u ∈ B k := (Finset.mem_filter.mp hu).1
        have hvB : v ∈ B k := (Finset.mem_filter.mp hv).1
        have huT : u ∈ T := twoFoldThresholdSet_subset D T f π (Finset.mem_filter.mp huB).1
        have hvT : v ∈ T := twoFoldThresholdSet_subset D T f π (Finset.mem_filter.mp hvB).1
        have htv : twoFoldThreshold D T f π v = k := (Finset.mem_filter.mp hvB).2
        have h2 : 2 ≤ (twoFoldPaletteOf D T f v).card := by
          by_contra hlt
          have h9 := (twoFoldThreshold_eq_nine_iff D T f π v).mpr (by omega)
          omega
        obtain ⟨_, _, hlt_iff, _⟩ := twoFoldThreshold_spec_of_card_ge_two D T f π v h2
        have hne_u := hfne u huT
        have hne_v := hfne v hvT
        rcases Finset.mem_image.mp (Finset.min'_mem ((f u).image (rank9 π)) (hne_u.image _)) with ⟨cu, hcu, hrcu⟩
        rcases Finset.mem_image.mp (Finset.min'_mem ((f v).image (rank9 π)) (hne_v.image _)) with ⟨cv, hcv, hrcv⟩
        have hru_lt : rank9 π cu < twoFoldThreshold D T f π v := by
          have := (Finset.mem_filter.mp hu).2
          simp only [twoFoldMinRank, hne_u, ↓reduceDIte] at this
          rw [hrcu, htv]; exact this
        have hrv_lt : rank9 π cv < twoFoldThreshold D T f π v := by
          have := (Finset.mem_filter.mp hv).2
          simp only [twoFoldMinRank, hne_v, ↓reduceDIte] at this
          rw [hrcv, htv]; exact this
        have h1 := (hlt_iff (rank9 π cu) (Finset.mem_image_of_mem _
          (pred_f_subset_twoFoldPaletteOf D T f huT huv hcu))).mp hru_lt
        have h2' := (hlt_iff (rank9 π cv) (Finset.mem_image_of_mem _
          (f_subset_twoFoldPaletteOf D T f v hcv))).mp hrv_lt
        have hceq : cu = cv := rank9_inj π (h1.trans h2'.symm)
        exact Finset.disjoint_left.mp (hfadj u huT v hvT huv) hcu (hceq ▸ hcv)
      rw [hXY_eq]
      exact TotalBipartite.isKernelPerfect_of_bipartite D hX_ind hY_ind
  have hU_kp : ∀ k ≤ 9, D.IsKernelPerfect (U k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : U 0 = B 0 := by ext v; simp [U, B]
      rw [heq]; exact hB_kp 0 (by omega)
    | succ k ih =>
      intro hk
      have hsplit : U (k + 1) = U k ∪ B (k + 1) := by
        ext v; simp only [U, B, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hvS, hle⟩
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨hvS, by omega⟩
          · exact Or.inr ⟨hvS, heq⟩
        · rintro (⟨hvS, hle⟩ | ⟨hvS, heq⟩) <;> exact ⟨hvS, by omega⟩
      rw [hsplit]
      refine TotalBipartite.isKernelPerfect_union_of_no_arcs_into D (ih (by omega))
        (hB_kp (k + 1) hk) (fun u hu v hv huv => ?_)
      have huS : u ∈ S := (Finset.mem_filter.mp hu).1
      have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
      have htu : twoFoldThreshold D T f π u ≤ k := (Finset.mem_filter.mp hu).2
      have htv : twoFoldThreshold D T f π v = k + 1 := (Finset.mem_filter.mp hv).2
      have huT : u ∈ T := twoFoldThresholdSet_subset D T f π huS
      have hcand_u : twoFoldMinRank π f u ≤ twoFoldThreshold D T f π u :=
        (mem_twoFoldThresholdSet.mp huS).2.1
      exact (mem_twoFoldThresholdSet.mp hvS).2.2 u huT huv hcand_u (by omega)
  have hU9 : U 9 = S := by
    ext v; simp only [U, Finset.mem_filter, and_iff_left_iff_imp]
    intro _; exact twoFoldThreshold_le_nine D T f π v
  change D.IsKernelPerfect S
  rw [← hU9]
  exact hU_kp 9 le_rfl

/-! ### Exact `S₉` Permutation-Symmetry Counting & Closed-Form Palette Floors `Φ₉(s)` -/

/-- `(a, b)` are the 1st- and 2nd-earliest elements of `A ⊆ Fin 9` under `π`. -/
def IsFirstTwoIn9 (π : Equiv.Perm (Fin 9)) (A : Finset (Fin 9)) (a b : Fin 9) : Prop :=
  a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ rank9 π a < rank9 π b ∧
    ∀ x ∈ A, x ≠ a → x ≠ b → rank9 π b < rank9 π x

private lemma card_perm_fin9 : Fintype.card (Equiv.Perm (Fin 9)) = 362880 := by
  rw [Fintype.card_perm, Fintype.card_fin]; decide

private lemma exists_perm_support_pair9 {A : Finset (Fin 9)} {a b a' b' : Fin 9}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (ha' : a' ∈ A) (hb' : b' ∈ A) (hab' : a' ≠ b') :
    ∃ τ : Equiv.Perm (Fin 9),
      (∀ x, x ∉ A → τ x = x) ∧ (∀ x, x ∈ A ↔ τ x ∈ A) ∧ τ a = a' ∧ τ b = b' := by
  let τ₁ : Equiv.Perm (Fin 9) := Equiv.swap a a'
  let τ₂ : Equiv.Perm (Fin 9) := Equiv.swap (τ₁ b) b'
  let τ : Equiv.Perm (Fin 9) := τ₂ * τ₁
  have hτ₁_b_mem : τ₁ b ∈ A := by
    dsimp only [τ₁]
    by_cases hba' : b = a'
    · subst hba'; rw [Equiv.swap_apply_right]; exact ha
    · rw [Equiv.swap_apply_of_ne_of_ne hab.symm hba']; exact hb
  have hτ₁_b_ne : τ₁ b ≠ a' := fun h => hab (τ₁.injective (by simp [τ₁, h]))
  have hfix : ∀ x, x ∉ A → τ x = x := fun x hx => by
    have h1 : τ₁ x = x := Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ ha)) (fun h => hx (h ▸ ha'))
    have h2 : τ₂ x = x := Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hτ₁_b_mem)) (fun h => hx (h ▸ hb'))
    simp [τ, Equiv.Perm.mul_apply, h1, h2]
  have hpres : ∀ x, x ∈ A ↔ τ x ∈ A := fun x => by
    constructor
    · intro hxA; by_contra hnot
      exact hnot ((τ.injective (hfix (τ x) hnot)).symm ▸ hxA)
    · intro hτA; by_contra hnot
      rw [hfix x hnot] at hτA; exact hnot hτA
  have hτa : τ a = a' := by
    change τ₂ (τ₁ a) = a'
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hτ₁_b_ne.symm hab'
  have hτb : τ b = b' := by
    change τ₂ (τ₁ b) = b'; exact Equiv.swap_apply_left (τ₁ b) b'
  exact ⟨τ, hfix, hpres, hτa, hτb⟩

/-- Exact uniformity of the ordered first two elements of any `A ⊆ Fin 9` (`|A| ≥ 2`). -/
lemma card_isFirstTwoIn9 (A : Finset (Fin 9)) {a b : Fin 9} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    A.card * (A.card - 1) *
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => IsFirstTwoIn9 π A a b)).card = 362880 := by
  have heq_card : ∀ p ∈ A.offDiag,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => IsFirstTwoIn9 π A p.1 p.2)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => IsFirstTwoIn9 π A a b)).card := by
    intro ⟨a', b'⟩ hp
    rcases Finset.mem_offDiag.mp hp with ⟨ha', hb', hab'⟩
    obtain ⟨τ, _, hpres, hτa, hτb⟩ := exists_perm_support_pair9 ha' hb' hab' ha hb hab
    have hpres_inv : ∀ x, x ∈ A ↔ τ.symm x ∈ A := fun x => by simpa using (hpres (τ.symm x)).symm
    refine Finset.card_bij (fun π _ => τ * π) (fun π hπ => ?_)
      (fun π₁ _ π₂ _ h => mul_left_cancel h) (fun π hπ => ?_)
    · rcases (Finset.mem_filter.mp hπ).2 with ⟨_, _, _, hltab, hmin⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb, hab, ?_, fun x hx hxa hxb => ?_⟩
      · rw [← hτa, ← hτb, rank9_mul_left, rank9_mul_left]; exact hltab
      · have hτxA : τ.symm x ∈ A := (hpres_inv x).mp hx
        have h1 : τ.symm x ≠ a' := fun h => hxa (by rw [← hτa, ← h, Equiv.apply_symm_apply])
        have h2 : τ.symm x ≠ b' := fun h => hxb (by rw [← hτb, ← h, Equiv.apply_symm_apply])
        have hrx : rank9 (τ * π) x = rank9 π (τ.symm x) := by
          have := rank9_mul_left τ π (τ.symm x); simpa using this
        rw [← hτb, rank9_mul_left, hrx]; exact hmin (τ.symm x) hτxA h1 h2
    · rcases (Finset.mem_filter.mp hπ).2 with ⟨_, _, _, hltab, hmin⟩
      refine ⟨τ⁻¹ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha', hb', hab', ?_, fun x hx hxa' hxb' => ?_⟩, ?_⟩
      · have h1 : rank9 (τ⁻¹ * π) a' = rank9 π a := by
          have := rank9_mul_left τ⁻¹ π a; simpa [← hτa] using this
        have h2 : rank9 (τ⁻¹ * π) b' = rank9 π b := by
          have := rank9_mul_left τ⁻¹ π b; simpa [← hτb] using this
        rw [h1, h2]; exact hltab
      · have hτxA : τ x ∈ A := (hpres x).mp hx
        have h1 : τ x ≠ a := fun h => hxa' (τ.injective (h.trans hτa.symm))
        have h2 : τ x ≠ b := fun h => hxb' (τ.injective (h.trans hτb.symm))
        have hrb : rank9 (τ⁻¹ * π) b' = rank9 π b := by
          have := rank9_mul_left τ⁻¹ π b; simpa [← hτb] using this
        have hrx : rank9 (τ⁻¹ * π) x = rank9 π (τ x) := by
          have := rank9_mul_left τ⁻¹ π (τ x); simpa using this
        rw [hrb, hrx]; exact hmin (τ x) hτxA h1 h2
      · ext z; simp
  have hpart : A.offDiag.biUnion
      (fun p => Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => IsFirstTwoIn9 π A p.1 p.2)) =
      Finset.univ := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    have hA2 : 2 ≤ A.card := by
      have hsub : ({a, b} : Finset (Fin 9)) ⊆ A := fun c hc => by
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact ha
        · rw [Finset.mem_singleton.mp hc']; exact hb
      exact (Finset.card_pair hab).symm ▸ Finset.card_le_card hsub
    have hRcard : (A.image (rank9 π)).card = A.card :=
      Finset.card_image_of_injective _ (fun _ _ h => rank9_inj π h)
    have hRne : (A.image (rank9 π)).Nonempty := Finset.card_pos.mp (by omega)
    let m1 := (A.image (rank9 π)).min' hRne
    rcases Finset.mem_image.mp (Finset.min'_mem _ hRne) with ⟨a', ha', ha'm⟩
    have hR2ne : ((A.image (rank9 π)).erase m1).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.min'_mem _ hRne)]; omega)
    let m2 := ((A.image (rank9 π)).erase m1).min' hR2ne
    rcases Finset.mem_image.mp (Finset.erase_subset m1 _ (Finset.min'_mem _ hR2ne)) with ⟨b', hb', hb'm⟩
    have hm12_ne : m2 ≠ m1 := (Finset.mem_erase.mp (Finset.min'_mem _ hR2ne)).1
    have hab'_ne : a' ≠ b' := fun h => hm12_ne (hb'm.symm.trans ((congrArg (rank9 π) h.symm).trans ha'm))
    have hm1_lt_m2 : m1 < m2 := lt_of_le_of_ne
      (Finset.min'_le _ _ (Finset.erase_subset m1 _ (Finset.min'_mem _ hR2ne))) hm12_ne.symm
    refine ⟨(a', b'), ⟨ha', hb', hab'_ne⟩, ha', hb', hab'_ne,
      by dsimp only; rw [ha'm, hb'm]; exact hm1_lt_m2, fun x hx hxa' hxb' => ?_⟩
    dsimp only at hxa' hxb' ⊢
    have hrx_ne1 : rank9 π x ≠ m1 := fun h => hxa' (rank9_inj π (h.trans ha'm.symm))
    have hrx_ne2 : rank9 π x ≠ m2 := fun h => hxb' (rank9_inj π (h.trans hb'm.symm))
    have hle : m2 ≤ rank9 π x := Finset.min'_le _ _
      (Finset.mem_erase.mpr ⟨hrx_ne1, Finset.mem_image_of_mem _ hx⟩)
    rw [hb'm]; omega
  have hdisj : Set.PairwiseDisjoint (↑A.offDiag : Set (Fin 9 × Fin 9))
      (fun p => Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => IsFirstTwoIn9 π A p.1 p.2)) := by
    intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hne
    refine Finset.disjoint_left.mpr fun π h1 h2 => ?_
    rcases (Finset.mem_filter.mp h1).2 with ⟨ha₁, hb₁, hab₁, hlt₁, hmin₁⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨ha₂, hb₂, hab₂, hlt₂, hmin₂⟩
    dsimp only at ha₁ hb₁ hab₁ hlt₁ hmin₁ ha₂ hb₂ hab₂ hlt₂ hmin₂
    have ha_eq : a₁ = a₂ := by
      by_contra h
      have h1' : rank9 π a₁ < rank9 π a₂ := by
        by_cases hba : a₂ = b₁
        · exact hba ▸ hlt₁
        · exact lt_trans hlt₁ (hmin₁ a₂ ha₂ (Ne.symm h) hba)
      have h2' : rank9 π a₂ < rank9 π a₁ := by
        by_cases hba : a₁ = b₂
        · exact hba ▸ hlt₂
        · exact lt_trans hlt₂ (hmin₂ a₁ ha₁ h hba)
      omega
    subst ha_eq
    have hb_eq : b₁ = b₂ := by
      by_contra h
      have h1' := hmin₁ b₂ hb₂ hab₂.symm (Ne.symm h)
      have h2' := hmin₂ b₁ hb₁ hab₁.symm h
      omega
    exact hne (Prod.ext rfl hb_eq)
  have hoff_card : A.offDiag.card = A.card * (A.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : A.card with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
  have hsum : ∑ p ∈ A.offDiag,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => IsFirstTwoIn9 π A p.1 p.2)).card = 362880 := by
    rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ, card_perm_fin9]
  rw [Finset.sum_congr rfl heq_card, Finset.sum_const, smul_eq_mul, hoff_card] at hsum
  exact hsum

/-- Joint uniformity when the first two elements of `A ∪ H` lie in `H` (disjoint from `A`). -/
lemma card_isFirstTwoIn9_joint {A H : Finset (Fin 9)} (hdisj : Disjoint A H)
    {a b : Fin 9} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (A ∪ H).card * ((A ∪ H).card - 1) * A.card * (A.card - 1) *
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
        (∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ IsFirstTwoIn9 π (A ∪ H) x y) ∧
        IsFirstTwoIn9 π A a b)).card =
      H.card * (H.card - 1) * 362880 := by
  let E_xy (p : Fin 9 × Fin 9) : Finset (Equiv.Perm (Fin 9)) :=
    Finset.univ.filter (fun π => IsFirstTwoIn9 π (A ∪ H) p.1 p.2 ∧ IsFirstTwoIn9 π A a b)
  let E_all := Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
    (∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ IsFirstTwoIn9 π (A ∪ H) x y) ∧ IsFirstTwoIn9 π A a b)
  have hE_union : H.offDiag.biUnion E_xy = E_all := by
    ext π
    simp only [E_xy, E_all, Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, h1, h2⟩ => ⟨⟨x, hx, y, hy, hxy, h1⟩, h2⟩,
      fun ⟨⟨x, hx, y, hy, hxy, h1⟩, h2⟩ => ⟨(x, y), ⟨hx, hy, hxy⟩, h1, h2⟩⟩
  have hE_disj : Set.PairwiseDisjoint (↑H.offDiag : Set (Fin 9 × Fin 9)) E_xy := by
    intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hne
    refine Finset.disjoint_left.mpr fun π h1 h2 => ?_
    rcases (Finset.mem_filter.mp h1).2.1 with ⟨hx₁, hy₁, hxy₁, hlt₁, hmin₁⟩
    rcases (Finset.mem_filter.mp h2).2.1 with ⟨hx₂, hy₂, hxy₂, hlt₂, hmin₂⟩
    dsimp only at hx₁ hy₁ hxy₁ hlt₁ hmin₁ hx₂ hy₂ hxy₂ hlt₂ hmin₂
    have hx_eq : x₁ = x₂ := by
      by_contra h
      have h1' : rank9 π x₁ < rank9 π x₂ := by
        by_cases h' : x₂ = y₁
        · exact h' ▸ hlt₁
        · exact lt_trans hlt₁ (hmin₁ x₂ hx₂ (Ne.symm h) h')
      have h2' : rank9 π x₂ < rank9 π x₁ := by
        by_cases h' : x₁ = y₂
        · exact h' ▸ hlt₂
        · exact lt_trans hlt₂ (hmin₂ x₁ hx₁ h h')
      omega
    subst hx_eq
    have hy_eq : y₁ = y₂ := by
      by_contra h
      have h1' := hmin₁ y₂ hy₂ hxy₂.symm (Ne.symm h)
      have h2' := hmin₂ y₁ hy₁ hxy₁.symm h
      omega
    exact hne (Prod.ext rfl hy_eq)
  have hfib_eq : ∀ p ∈ H.offDiag,
      (A ∪ H).card * ((A ∪ H).card - 1) * A.card * (A.card - 1) * (E_xy p).card = 362880 := by
    intro ⟨x, y⟩ hp
    rcases Finset.mem_offDiag.mp hp with ⟨hxH, hyH, hxy⟩
    have hfixed_count : ∀ q ∈ A.offDiag,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
          IsFirstTwoIn9 π (A ∪ H) x y ∧ IsFirstTwoIn9 π A q.1 q.2)).card = (E_xy (x, y)).card := by
      intro ⟨a', b'⟩ hq
      rcases Finset.mem_offDiag.mp hq with ⟨ha', hb', hab'⟩
      obtain ⟨τ, hfix, hpres, hτa, hτb⟩ := exists_perm_support_pair9 ha' hb' hab' ha hb hab
      have hτx : τ x = x := hfix x (Finset.disjoint_right.mp hdisj hxH)
      have hτy : τ y = y := hfix y (Finset.disjoint_right.mp hdisj hyH)
      have hτU : ∀ z, z ∈ A ∪ H ↔ τ z ∈ A ∪ H := fun z => by
        by_cases hzA : z ∈ A
        · simp [hzA, (hpres z).mp hzA]
        · rw [hfix z hzA]
      have hpres_inv : ∀ z, z ∈ A ↔ τ.symm z ∈ A := fun z => by simpa using (hpres (τ.symm z)).symm
      have hτU_inv : ∀ z, z ∈ A ∪ H ↔ τ.symm z ∈ A ∪ H := fun z => by simpa using (hτU (τ.symm z)).symm
      have hτinv_x : τ.symm x = x := τ.injective (by simp [hτx])
      have hτinv_y : τ.symm y = y := τ.injective (by simp [hτy])
      refine Finset.card_bij (fun π _ => τ * π) (fun π hπ => ?_)
        (fun π₁ _ π₂ _ h => mul_left_cancel h) (fun π hπ => ?_)
      · rcases (Finset.mem_filter.mp hπ).2 with ⟨⟨hxU, hyU, _, hlt_xy, hmin_xy⟩, ⟨_, _, _, hlt_ab, hmin_ab⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨hxU, hyU, hxy, ?_, fun z hz hzx hzy => ?_⟩,
          ⟨ha, hb, hab, ?_, fun z hz hza hzb => ?_⟩⟩
        · rw [← hτx, ← hτy, rank9_mul_left, rank9_mul_left]; exact hlt_xy
        · have hz' : τ.symm z ∈ A ∪ H := (hτU_inv z).mp hz
          have h1 : τ.symm z ≠ x := fun h => hzx (by rw [← hτx, ← h, Equiv.apply_symm_apply])
          have h2 : τ.symm z ≠ y := fun h => hzy (by rw [← hτy, ← h, Equiv.apply_symm_apply])
          have hrx : rank9 (τ * π) z = rank9 π (τ.symm z) := by
            have := rank9_mul_left τ π (τ.symm z); simpa using this
          rw [← hτy, rank9_mul_left, hrx]; exact hmin_xy _ hz' h1 h2
        · rw [← hτa, ← hτb, rank9_mul_left, rank9_mul_left]; exact hlt_ab
        · have hz' : τ.symm z ∈ A := (hpres_inv z).mp hz
          have h1 : τ.symm z ≠ a' := fun h => hza (by rw [← hτa, ← h, Equiv.apply_symm_apply])
          have h2 : τ.symm z ≠ b' := fun h => hzb (by rw [← hτb, ← h, Equiv.apply_symm_apply])
          have hrx : rank9 (τ * π) z = rank9 π (τ.symm z) := by
            have := rank9_mul_left τ π (τ.symm z); simpa using this
          rw [← hτb, rank9_mul_left, hrx]; exact hmin_ab _ hz' h1 h2
      · rcases (Finset.mem_filter.mp hπ).2 with ⟨⟨hxU, hyU, _, hlt_xy, hmin_xy⟩, ⟨_, _, _, hlt_ab, hmin_ab⟩⟩
        refine ⟨τ⁻¹ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨hxU, hyU, hxy, ?_, fun z hz hzx hzy => ?_⟩,
          ⟨ha', hb', hab', ?_, fun z hz hza' hzb' => ?_⟩⟩, by ext z; simp⟩
        · have h1 : rank9 (τ⁻¹ * π) x = rank9 π x := by
            have := rank9_mul_left τ⁻¹ π x; simpa [hτinv_x] using this
          have h2 : rank9 (τ⁻¹ * π) y = rank9 π y := by
            have := rank9_mul_left τ⁻¹ π y; simpa [hτinv_y] using this
          rw [h1, h2]; exact hlt_xy
        · have hz' : τ z ∈ A ∪ H := (hτU z).mp hz
          have h1 : τ z ≠ x := fun h => hzx (τ.injective (h.trans hτx.symm))
          have h2 : τ z ≠ y := fun h => hzy (τ.injective (h.trans hτy.symm))
          have hry : rank9 (τ⁻¹ * π) y = rank9 π y := by
            have := rank9_mul_left τ⁻¹ π y; simpa [hτinv_y] using this
          have hrz : rank9 (τ⁻¹ * π) z = rank9 π (τ z) := by
            have := rank9_mul_left τ⁻¹ π (τ z); simpa using this
          rw [hry, hrz]; exact hmin_xy _ hz' h1 h2
        · have h1 : rank9 (τ⁻¹ * π) a' = rank9 π a := by
            have := rank9_mul_left τ⁻¹ π a; simpa [← hτa] using this
          have h2 : rank9 (τ⁻¹ * π) b' = rank9 π b := by
            have := rank9_mul_left τ⁻¹ π b; simpa [← hτb] using this
          rw [h1, h2]; exact hlt_ab
        · have hz' : τ z ∈ A := (hpres z).mp hz
          have h1 : τ z ≠ a := fun h => hza' (τ.injective (h.trans hτa.symm))
          have h2 : τ z ≠ b := fun h => hzb' (τ.injective (h.trans hτb.symm))
          have hrb : rank9 (τ⁻¹ * π) b' = rank9 π b := by
            have := rank9_mul_left τ⁻¹ π b; simpa [← hτb] using this
          have hrz : rank9 (τ⁻¹ * π) z = rank9 π (τ z) := by
            have := rank9_mul_left τ⁻¹ π (τ z); simpa using this
          rw [hrb, hrz]; exact hmin_ab _ hz' h1 h2
    have hpart_A : A.offDiag.biUnion (fun q => Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
        IsFirstTwoIn9 π (A ∪ H) x y ∧ IsFirstTwoIn9 π A q.1 q.2)) =
        Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => IsFirstTwoIn9 π (A ∪ H) x y) := by
      ext π
      simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, h1, _⟩; exact h1
      · intro hxy_ft
        have hA2 : 2 ≤ A.card := by
          have hsub : ({a, b} : Finset (Fin 9)) ⊆ A := fun c hc => by
            rcases Finset.mem_insert.mp hc with rfl | hc'
            · exact ha
            · rw [Finset.mem_singleton.mp hc']; exact hb
          exact (Finset.card_pair hab).symm ▸ Finset.card_le_card hsub
        have hRcard : (A.image (rank9 π)).card = A.card :=
          Finset.card_image_of_injective _ (fun _ _ h => rank9_inj π h)
        have hRne : (A.image (rank9 π)).Nonempty := Finset.card_pos.mp (by omega)
        let m1 := (A.image (rank9 π)).min' hRne
        rcases Finset.mem_image.mp (Finset.min'_mem _ hRne) with ⟨a', ha', ha'm⟩
        have hR2ne : ((A.image (rank9 π)).erase m1).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.min'_mem _ hRne)]; omega)
        let m2 := ((A.image (rank9 π)).erase m1).min' hR2ne
        rcases Finset.mem_image.mp (Finset.erase_subset m1 _ (Finset.min'_mem _ hR2ne)) with ⟨b', hb', hb'm⟩
        have hm12_ne : m2 ≠ m1 := (Finset.mem_erase.mp (Finset.min'_mem _ hR2ne)).1
        have hab'_ne : a' ≠ b' := fun h => hm12_ne (hb'm.symm.trans ((congrArg (rank9 π) h.symm).trans ha'm))
        have hm1_lt_m2 : m1 < m2 := lt_of_le_of_ne
          (Finset.min'_le _ _ (Finset.erase_subset m1 _ (Finset.min'_mem _ hR2ne))) hm12_ne.symm
        refine ⟨(a', b'), ⟨ha', hb', hab'_ne⟩, hxy_ft, ha', hb', hab'_ne,
          by dsimp only; rw [ha'm, hb'm]; exact hm1_lt_m2, fun z hz hza' hzb' => ?_⟩
        dsimp only at hza' hzb' ⊢
        have hrz_ne1 : rank9 π z ≠ m1 := fun h => hza' (rank9_inj π (h.trans ha'm.symm))
        have hrz_ne2 : rank9 π z ≠ m2 := fun h => hzb' (rank9_inj π (h.trans hb'm.symm))
        have hle : m2 ≤ rank9 π z := Finset.min'_le _ _
          (Finset.mem_erase.mpr ⟨hrz_ne1, Finset.mem_image_of_mem _ hz⟩)
        rw [hb'm]; omega
    have hdisj_A : Set.PairwiseDisjoint (↑A.offDiag : Set (Fin 9 × Fin 9))
        (fun q => Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
          IsFirstTwoIn9 π (A ∪ H) x y ∧ IsFirstTwoIn9 π A q.1 q.2)) := by
      intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hne
      refine Finset.disjoint_left.mpr fun π h1 h2 => ?_
      rcases (Finset.mem_filter.mp h1).2.2 with ⟨ha₁, hb₁, hab₁, hlt₁, hmin₁⟩
      rcases (Finset.mem_filter.mp h2).2.2 with ⟨ha₂, hb₂, hab₂, hlt₂, hmin₂⟩
      dsimp only at ha₁ hb₁ hab₁ hlt₁ hmin₁ ha₂ hb₂ hab₂ hlt₂ hmin₂
      have ha_eq : a₁ = a₂ := by
        by_contra h
        have h1' : rank9 π a₁ < rank9 π a₂ := by
          by_cases h' : a₂ = b₁
          · exact h' ▸ hlt₁
          · exact lt_trans hlt₁ (hmin₁ a₂ ha₂ (Ne.symm h) h')
        have h2' : rank9 π a₂ < rank9 π a₁ := by
          by_cases h' : a₁ = b₂
          · exact h' ▸ hlt₂
          · exact lt_trans hlt₂ (hmin₂ a₁ ha₁ h h')
        omega
      subst ha_eq
      have hb_eq : b₁ = b₂ := by
        by_contra h
        have h1' := hmin₁ b₂ hb₂ hab₂.symm (Ne.symm h)
        have h2' := hmin₂ b₁ hb₁ hab₁.symm h
        omega
      exact hne (Prod.ext rfl hb_eq)
    have hsum_A : A.card * (A.card - 1) * (E_xy (x, y)).card =
        (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => IsFirstTwoIn9 π (A ∪ H) x y)).card := by
      have hoff : A.offDiag.card = A.card * (A.card - 1) := by
        rw [Finset.offDiag_card]
        cases h : A.card with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel]
          have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
          omega
      rw [← hoff, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hfixed_count,
        ← Finset.card_biUnion hdisj_A, hpart_A]
    have hU := card_isFirstTwoIn9 (A ∪ H) (Finset.mem_union_right A hxH) (Finset.mem_union_right A hyH) hxy
    calc (A ∪ H).card * ((A ∪ H).card - 1) * A.card * (A.card - 1) * (E_xy (x, y)).card
        = (A ∪ H).card * ((A ∪ H).card - 1) * (A.card * (A.card - 1) * (E_xy (x, y)).card) := by ring
      _ = (A ∪ H).card * ((A ∪ H).card - 1) *
          (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => IsFirstTwoIn9 π (A ∪ H) x y)).card := by
          rw [hsum_A]
      _ = 362880 := hU
  have hoff_H : H.offDiag.card = H.card * (H.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : H.card with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
  have hsum_H : ∑ p ∈ H.offDiag,
      (A ∪ H).card * ((A ∪ H).card - 1) * A.card * (A.card - 1) * (E_xy p).card =
      H.card * (H.card - 1) * 362880 := by
    rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, hoff_H, smul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.card_biUnion hE_disj, hE_union] at hsum_H
  exact hsum_H

/-- Exact count of permutations in `S₉` whose first two elements are fixed distinct `(a, b)`: `7! = 5040`. -/
private lemma card_perm9_first_two_eq {a b : Fin 9} (hab : a ≠ b) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
      rank9 π a = 0 ∧ rank9 π b = 1)).card = 5040 := by
  have hEq : Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => rank9 π a = 0 ∧ rank9 π b = 1) =
      Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => IsFirstTwoIn9 π Finset.univ a b) := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsFirstTwoIn9]
    constructor
    · rintro ⟨ha0, hb1⟩
      refine ⟨hab, by omega, fun x _ hxa hxb => ?_⟩
      have hne0 : rank9 π x ≠ 0 := fun h => hxa (rank9_inj π (h.trans ha0.symm))
      have hne1 : rank9 π x ≠ 1 := fun h => hxb (rank9_inj π (h.trans hb1.symm))
      omega
    · rintro ⟨_, hlt, hmin⟩
      have hge2 : ∀ x : Fin 9, x ≠ a → x ≠ b → 2 ≤ rank9 π x := fun x hxa hxb => by
        have := hmin x trivial hxa hxb; omega
      have ha0 : rank9 π a = 0 := by
        by_contra hne
        have hx0 := hge2 (π 0) (fun h => hne (by unfold rank9; rw [← h, Equiv.symm_apply_apply]; rfl))
          (fun h => by
            have hb0 : rank9 π b = 0 := by unfold rank9; rw [← h, Equiv.symm_apply_apply]; rfl
            omega)
        have h0 : rank9 π (π 0) = 0 := by unfold rank9; simp
        omega
      have hb1 : rank9 π b = 1 := by
        by_contra hne
        have hx1 := hge2 (π 1)
          (fun h => by have : rank9 π a = 1 := (by unfold rank9; rw [← h, Equiv.symm_apply_apply]; rfl); omega)
          (fun h => hne (by unfold rank9; rw [← h, Equiv.symm_apply_apply]; rfl))
        have h1 : rank9 π (π 1) = 1 := by unfold rank9; simp
        omega
      exact ⟨ha0, hb1⟩
  rw [hEq]
  have hc := card_isFirstTwoIn9 Finset.univ (Finset.mem_univ a) (Finset.mem_univ b) hab
  rw [Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- Exact equivalence for when predecessor `u` kills candidate `v` in `twoFoldThresholdSet`. -/
private lemma twoFoldThreshold_kill_iff (D : HoleRotation.Digraph V) (T : Finset V)
    {f : V → Finset (Fin 9)}
    (hf2 : ∀ w ∈ T, (f w).card = 2)
    (hfadj : ∀ x ∈ T, ∀ y ∈ T, D.adj x y → Disjoint (f x) (f y))
    {u v : V} (hu : u ∈ T) (hv : v ∈ T) (huv : D.adj u v) (π : Equiv.Perm (Fin 9)) :
    (twoFoldMinRank π f v ≤ twoFoldThreshold D T f π v ∧
     twoFoldMinRank π f u ≤ twoFoldThreshold D T f π u ∧
     twoFoldThreshold D T f π u < twoFoldThreshold D T f π v) ↔
    ∃ a ∈ f u, ∃ b ∈ f v,
      IsFirstTwoIn9 π (twoFoldPaletteOf D T f v) a b ∧
      ¬ IsFirstTwoIn9 π (twoFoldPaletteOf D T f v ∪ (twoFoldPaletteOf D T f u \ twoFoldPaletteOf D T f v)) a b ∧
      ¬ (∃ x ∈ twoFoldPaletteOf D T f u \ twoFoldPaletteOf D T f v,
         ∃ y ∈ twoFoldPaletteOf D T f u \ twoFoldPaletteOf D T f v,
           x ≠ y ∧ IsFirstTwoIn9 π (twoFoldPaletteOf D T f v ∪ (twoFoldPaletteOf D T f u \ twoFoldPaletteOf D T f v)) x y) := by
  set Sv := twoFoldPaletteOf D T f v
  set Su := twoFoldPaletteOf D T f u
  set Ou := Su \ Sv
  have hfv_ne : (f v).Nonempty := Finset.card_pos.mp (by rw [hf2 v hv]; omega)
  have hfu_ne : (f u).Nonempty := Finset.card_pos.mp (by rw [hf2 u hu]; omega)
  have hSv2 : 2 ≤ Sv.card := (hf2 v hv) ▸ Finset.card_le_card (f_subset_twoFoldPaletteOf D T f v)
  have hSu2 : 2 ≤ Su.card := (hf2 u hu) ▸ Finset.card_le_card (f_subset_twoFoldPaletteOf D T f u)
  have hdisj_uv : Disjoint (f u) (f v) := hfadj u hu v hv huv
  have hfu_sub_Sv : f u ⊆ Sv := pred_f_subset_twoFoldPaletteOf D T f hu huv
  have hfv_sub_Sv : f v ⊆ Sv := f_subset_twoFoldPaletteOf D T f v
  have hfu_sub_Su : f u ⊆ Su := f_subset_twoFoldPaletteOf D T f u
  obtain ⟨htv_mem, hmv_lt, hlt_v, hge_v⟩ := twoFoldThreshold_spec_of_card_ge_two D T f π v hSv2
  obtain ⟨htu_mem, hmu_lt, hlt_u, hge_u⟩ := twoFoldThreshold_spec_of_card_ge_two D T f π u hSu2
  have hmin_v_mem := Finset.min'_mem ((f v).image (rank9 π)) (hfv_ne.image _)
  have hmin_u_mem := Finset.min'_mem ((f u).image (rank9 π)) (hfu_ne.image _)
  have hmin_v_eq : twoFoldMinRank π f v = ((f v).image (rank9 π)).min' (hfv_ne.image _) := by
    simp [twoFoldMinRank, hfv_ne]
  have hmin_u_eq : twoFoldMinRank π f u = ((f u).image (rank9 π)).min' (hfu_ne.image _) := by
    simp [twoFoldMinRank, hfu_ne]
  constructor
  · rintro ⟨hcv, hcu, hlt_tu_tv⟩
    rcases Finset.mem_image.mp hmin_u_mem with ⟨a, hafu, hra⟩
    have hra_lt_tv : rank9 π a < twoFoldThreshold D T f π v := by rw [hra, ← hmin_u_eq]; omega
    have haSv : a ∈ Sv := hfu_sub_Sv hafu
    have hra_eq_mv : rank9 π a = (Sv.image (rank9 π)).min' _ :=
      (hlt_v (rank9 π a) (Finset.mem_image_of_mem _ haSv)).mp hra_lt_tv
    rcases Finset.mem_image.mp hmin_v_mem with ⟨b, hbfv, hrb⟩
    have hbSv : b ∈ Sv := hfv_sub_Sv hbfv
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj_uv hafu (h ▸ hbfv)
    have hrb_ne_mv : rank9 π b ≠ (Sv.image (rank9 π)).min' _ := fun h =>
      hab (rank9_inj π (hra_eq_mv.trans h.symm))
    have hrb_ge_tv : twoFoldThreshold D T f π v ≤ rank9 π b :=
      hge_v (rank9 π b) (Finset.mem_image_of_mem _ hbSv) hrb_ne_mv
    have hrb_eq_tv : rank9 π b = twoFoldThreshold D T f π v := by rw [← hmin_v_eq] at hrb; omega
    have hFT_Sv : IsFirstTwoIn9 π Sv a b := by
      refine ⟨haSv, hbSv, hab, by omega, fun x hx hxa hxb => ?_⟩
      have hx_ne_mv : rank9 π x ≠ (Sv.image (rank9 π)).min' _ := fun h =>
        hxa (rank9_inj π (h.trans hra_eq_mv.symm))
      have hx_ge : twoFoldThreshold D T f π v ≤ rank9 π x :=
        hge_v (rank9 π x) (Finset.mem_image_of_mem _ hx) hx_ne_mv
      have hx_ne_tv : rank9 π x ≠ rank9 π b := fun h => hxb (rank9_inj π h)
      omega
    refine ⟨a, hafu, b, hbfv, hFT_Sv, ?_, ?_⟩
    · intro hFT_U
      -- If `(a, b)` are still first two of `Sv ∪ Ou`, then every `c ∈ Su \ {a}` has rank ≥ `rank9 π b = t_v`,
      -- forcing `t_u ≥ t_v`, contradiction!
      rcases Finset.mem_image.mp htu_mem with ⟨c, hcSu, hrc⟩
      have hca : c ≠ a := fun h => by
        subst h
        have hSu_ne : ((twoFoldPaletteOf D T f u).image (rank9 π)).Nonempty :=
          (hfu_ne.mono hfu_sub_Su).image (rank9 π)
        have hle : rank9 π c ≤ ((twoFoldPaletteOf D T f u).image (rank9 π)).min' hSu_ne :=
          Finset.le_min' _ hSu_ne _ fun r hr => by
            rcases Finset.mem_image.mp hr with ⟨x, hxSu, rfl⟩
            by_cases hxc : x = c
            · rw [hxc]
            · by_cases hxb : x = b
              · rw [hxb]; exact le_of_lt hFT_U.2.2.2.1
              · exact le_of_lt (lt_trans hFT_U.2.2.2.1 (hFT_U.2.2.2.2 x (by
                  by_cases hxS : x ∈ Sv
                  · exact Finset.mem_union_left _ hxS
                  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxSu, hxS⟩)) hxc hxb))
        omega
      have hc_mem_U : c ∈ Sv ∪ Ou := by
        by_cases hcSv : c ∈ Sv
        · exact Finset.mem_union_left _ hcSv
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hcSu, hcSv⟩)
      have hge_b : rank9 π b ≤ rank9 π c := by
        by_cases hcb : c = b
        · rw [hcb]
        · exact le_of_lt (hFT_U.2.2.2.2 c hc_mem_U hca hcb)
      omega
    · rintro ⟨x, hxOu, y, hyOu, hxy, hFT_xy⟩
      -- Both `x, y ∈ Ou ⊆ Su` precede `a` (since `a ∈ Sv ⊆ Sv ∪ Ou` and `a ∉ Ou`),
      -- so `t_u ≤ rank9 π y < rank9 π a = twoFoldMinRank π f u`, contradicting `hcu`!
      have hxa : x ≠ a := fun h => (Finset.mem_sdiff.mp hxOu).2 (h ▸ haSv)
      have hya : y ≠ a := fun h => (Finset.mem_sdiff.mp hyOu).2 (h ▸ haSv)
      have hy_lt_a : rank9 π y < rank9 π a :=
        hFT_xy.2.2.2.2 a (Finset.mem_union_left _ haSv) hxa.symm hya.symm
      have hx_lt_y : rank9 π x < rank9 π y := hFT_xy.2.2.2.1
      have hxSu : x ∈ Su := (Finset.mem_sdiff.mp hxOu).1
      have hySu : y ∈ Su := (Finset.mem_sdiff.mp hyOu).1
      have hne_mu : rank9 π y ≠ ((twoFoldPaletteOf D T f u).image (rank9 π)).min' _ := fun h => by
        have hle : ((twoFoldPaletteOf D T f u).image (rank9 π)).min' _ ≤ rank9 π x :=
          Finset.min'_le _ (rank9 π x) (Finset.mem_image_of_mem _ hxSu)
        omega
      have htu_le_y : twoFoldThreshold D T f π u ≤ rank9 π y :=
        hge_u (rank9 π y) (Finset.mem_image_of_mem _ hySu) hne_mu
      have hru_eq_a : twoFoldMinRank π f u = rank9 π a := by rw [hmin_u_eq, hra]
      omega
  · rintro ⟨a, hafu, b, hbfv, hFT_Sv, hnot_FT_U, hnot_two_Ou⟩
    have haSv : a ∈ Sv := hFT_Sv.1
    have hbSv : b ∈ Sv := hFT_Sv.2.1
    have hab : a ≠ b := hFT_Sv.2.2.1
    have hlt_ab : rank9 π a < rank9 π b := hFT_Sv.2.2.2.1
    have hmin_Sv : ∀ x ∈ Sv, x ≠ a → x ≠ b → rank9 π b < rank9 π x := hFT_Sv.2.2.2.2
    -- Identify `m_v = rank9 π a` and `t_v = rank9 π b`.
    have hSv_ne : ((twoFoldPaletteOf D T f v).image (rank9 π)).Nonempty :=
      (hfv_ne.mono hfv_sub_Sv).image (rank9 π)
    have hSu_ne : ((twoFoldPaletteOf D T f u).image (rank9 π)).Nonempty :=
      (hfu_ne.mono hfu_sub_Su).image (rank9 π)
    have hmv_eq : ((twoFoldPaletteOf D T f v).image (rank9 π)).min' hSv_ne = rank9 π a := by
      apply le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ haSv))
      rcases Finset.mem_image.mp (Finset.min'_mem ((twoFoldPaletteOf D T f v).image (rank9 π)) hSv_ne) with ⟨x, hxSv, hrx⟩
      rw [← hrx]
      by_cases hxa : x = a
      · rw [hxa]
      · by_cases hxb : x = b
        · rw [hxb]; exact le_of_lt hlt_ab
        · exact le_of_lt (lt_trans hlt_ab (hmin_Sv x hxSv hxa hxb))
    have htv_eq : twoFoldThreshold D T f π v = rank9 π b := by
      apply le_antisymm
      · exact hge_v (rank9 π b) (Finset.mem_image_of_mem _ hbSv) (by omega)
      · rcases Finset.mem_image.mp htv_mem with ⟨x, hxSv, hrx⟩
        have hxa : x ≠ a := fun h => by rw [h, ← hmv_eq] at hrx; omega
        by_cases hxb : x = b
        · rw [← hrx, hxb]
        · rw [← hrx]; exact le_of_lt (hmin_Sv x hxSv hxa hxb)
    have hcv : twoFoldMinRank π f v ≤ twoFoldThreshold D T f π v := by
      rw [hmin_v_eq, htv_eq]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hbfv)
    -- Since `¬ IsFirstTwoIn9 π (Sv ∪ Ou) a b`, some `x ∈ Ou ⊆ Su` satisfies `rank9 π x < rank9 π b`.
    have hex_x : ∃ x ∈ Ou, rank9 π x < rank9 π b := by
      by_contra hno; push Not at hno
      apply hnot_FT_U
      refine ⟨Finset.mem_union_left _ haSv, Finset.mem_union_left _ hbSv, hab, hlt_ab, fun x hx hxa hxb => ?_⟩
      rcases Finset.mem_union.mp hx with hxS | hxO
      · exact hmin_Sv x hxS hxa hxb
      · have hge := hno x hxO
        have hne : rank9 π x ≠ rank9 π b := fun h => hxb (rank9_inj π h)
        omega
    rcases hex_x with ⟨x₀, hx₀Ou, hx₀_lt_b⟩
    have hx₀Su : x₀ ∈ Su := (Finset.mem_sdiff.mp hx₀Ou).1
    have hx₀_ne_a : x₀ ≠ a := fun h => (Finset.mem_sdiff.mp hx₀Ou).2 (h ▸ haSv)
    have haSu : a ∈ Su := hfu_sub_Su hafu
    have hlt_tu_tv : twoFoldThreshold D T f π u < twoFoldThreshold D T f π v := by
      rw [htv_eq]
      have hne_rk : rank9 π x₀ ≠ rank9 π a := fun h => hx₀_ne_a (rank9_inj π h)
      by_cases h1 : rank9 π x₀ = ((twoFoldPaletteOf D T f u).image (rank9 π)).min' hSu_ne
      · have hle := hge_u (rank9 π a) (Finset.mem_image_of_mem _ haSu) (by omega)
        omega
      · have hle := hge_u (rank9 π x₀) (Finset.mem_image_of_mem _ hx₀Su) h1
        omega
    -- Show `twoFoldMinRank π f u ≤ twoFoldThreshold D T f π u` using `hnot_two_Ou`.
    have hcu : twoFoldMinRank π f u ≤ twoFoldThreshold D T f π u := by
      have hru_le_a : twoFoldMinRank π f u ≤ rank9 π a := by
        rw [hmin_u_eq]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hafu)
      by_contra hgt
      have htu_lt_a : twoFoldThreshold D T f π u < rank9 π a := by omega
      -- Let `x₁, y₁` be the 1st and 2nd smallest elements of `Sv ∪ Ou`: both have rank `< rank9 π a`, hence lie in `Ou`!
      have hU2 : 2 ≤ (Sv ∪ Ou).card := hSv2.trans (Finset.card_le_card Finset.subset_union_left)
      let RU := (Sv ∪ Ou).image (rank9 π)
      have hRU_card : RU.card = (Sv ∪ Ou).card :=
        Finset.card_image_of_injective _ (fun _ _ h => rank9_inj π h)
      have hRU_ne : RU.Nonempty := Finset.card_pos.mp (by omega)
      let m1 := RU.min' hRU_ne
      rcases Finset.mem_image.mp (Finset.min'_mem RU hRU_ne) with ⟨x₁, hx₁U, hx₁m⟩
      have hRU2_ne : (RU.erase m1).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.min'_mem RU hRU_ne)]; omega)
      let m2 := (RU.erase m1).min' hRU2_ne
      rcases Finset.mem_image.mp (Finset.erase_subset m1 RU (Finset.min'_mem _ hRU2_ne)) with ⟨y₁, hy₁U, hy₁m⟩
      have hm12_ne : m2 ≠ m1 := (Finset.mem_erase.mp (Finset.min'_mem _ hRU2_ne)).1
      have hm1_lt_m2 : m1 < m2 := lt_of_le_of_ne
        (Finset.min'_le RU m2 (Finset.erase_subset m1 RU (Finset.min'_mem _ hRU2_ne))) hm12_ne.symm
      have hxy₁_ne : x₁ ≠ y₁ := fun h => hm12_ne (hy₁m.symm.trans ((congrArg (rank9 π) h.symm).trans hx₁m))
      -- `m2 ≤ twoFoldThreshold D T f π u < rank9 π a` since `Su ⊆ Sv ∪ Ou` has two elements `≤ t_u`.
      rcases Finset.mem_image.mp (Finset.min'_mem ((twoFoldPaletteOf D T f u).image (rank9 π)) hSu_ne) with ⟨p1, hp1Su, hp1m⟩
      rcases Finset.mem_image.mp htu_mem with ⟨p2, hp2Su, hp2m⟩
      have hp1U : p1 ∈ Sv ∪ Ou := by
        by_cases h : p1 ∈ Sv
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp1Su, h⟩)
      have hp2U : p2 ∈ Sv ∪ Ou := by
        by_cases h : p2 ∈ Sv
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp2Su, h⟩)
      have hm2_le_tu : m2 ≤ twoFoldThreshold D T f π u := by
        by_cases hp1_eq : rank9 π p1 = m1
        · have hp2_ne : rank9 π p2 ≠ m1 := by omega
          have := Finset.min'_le (RU.erase m1) (rank9 π p2)
            (Finset.mem_erase.mpr ⟨hp2_ne, Finset.mem_image_of_mem _ hp2U⟩)
          omega
        · have := Finset.min'_le (RU.erase m1) (rank9 π p1)
            (Finset.mem_erase.mpr ⟨hp1_eq, Finset.mem_image_of_mem _ hp1U⟩)
          omega
      have hx₁Ou : x₁ ∈ Ou := by
        rcases Finset.mem_union.mp hx₁U with hxS | hxO
        · have hle : rank9 π a ≤ rank9 π x₁ := by
            rw [← hmv_eq]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hxS)
          omega
        · exact hxO
      have hy₁Ou : y₁ ∈ Ou := by
        rcases Finset.mem_union.mp hy₁U with hyS | hyO
        · have hle : rank9 π a ≤ rank9 π y₁ := by
            rw [← hmv_eq]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hyS)
          omega
        · exact hyO
      apply hnot_two_Ou
      refine ⟨x₁, hx₁Ou, y₁, hy₁Ou, hxy₁_ne, hx₁U, hy₁U, hxy₁_ne, by rw [hx₁m, hy₁m]; exact hm1_lt_m2,
        fun z hz hzx hzy => ?_⟩
      have hne1 : rank9 π z ≠ m1 := fun h => hzx (rank9_inj π (h.trans hx₁m.symm))
      have hne2 : rank9 π z ≠ m2 := fun h => hzy (rank9_inj π (h.trans hy₁m.symm))
      have hle : m2 ≤ rank9 π z := Finset.min'_le (RU.erase m1) (rank9 π z)
        (Finset.mem_erase.mpr ⟨hne1, Finset.mem_image_of_mem _ hz⟩)
      rw [hy₁m]; omega
    exact ⟨hcv, hcu, hlt_tu_tv⟩

/-- Exact candidate count for `twoFoldThresholdSet`:
`s * (s - 1) * #{π | v is candidate} = (s * (s - 1) - (s - 2) * (s - 3)) * 362880`. -/
private lemma twoFoldThreshold_cand_count (D : HoleRotation.Digraph V) (T : Finset V)
    {f : V → Finset (Fin 9)} (hf2 : ∀ w ∈ T, (f w).card = 2) {v : V} (hv : v ∈ T) :
    let Sv := twoFoldPaletteOf D T f v
    let s := Sv.card
    s * (s - 1) * (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
      twoFoldMinRank π f v ≤ twoFoldThreshold D T f π v)).card =
    (s * (s - 1) - (s - 2) * (s - 3)) * 362880 := by
  intro Sv s
  have hfv2 : (f v).card = 2 := hf2 v hv
  have hfv_ne : (f v).Nonempty := Finset.card_pos.mp (by omega)
  have hfv_sub : f v ⊆ Sv := f_subset_twoFoldPaletteOf D T f v
  have hs2 : 2 ≤ s := hfv2 ▸ Finset.card_le_card hfv_sub
  let Rest : Finset (Fin 9) := Sv \ f v
  have hRest_card : Rest.card = s - 2 := by
    rw [Finset.card_sdiff_of_subset hfv_sub, hfv2]
  let NotCand := Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
    ¬ twoFoldMinRank π f v ≤ twoFoldThreshold D T f π v)
  let Ev (p : Fin 9 × Fin 9) := Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => IsFirstTwoIn9 π Sv p.1 p.2)
  have hNotCand_eq : NotCand = Rest.offDiag.biUnion Ev := by
    ext π
    simp only [NotCand, Ev, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_offDiag,
      Finset.mem_univ, true_and]
    obtain ⟨htv_mem, hmv_lt, hlt_v, hge_v⟩ := twoFoldThreshold_spec_of_card_ge_two D T f π v hs2
    constructor
    · intro hgt
      have hgt' : twoFoldThreshold D T f π v < twoFoldMinRank π f v := by omega
      rcases Finset.mem_image.mp (Finset.min'_mem ((twoFoldPaletteOf D T f v).image (rank9 π)) _) with ⟨a, haSv, ham⟩
      rcases Finset.mem_image.mp htv_mem with ⟨b, hbSv, hbm⟩
      have hab : a ≠ b := fun h => by rw [h] at ham; omega
      have haRest : a ∈ Rest := Finset.mem_sdiff.mpr ⟨haSv, fun hafv => by
        have hle : twoFoldMinRank π f v ≤ rank9 π a := by
          simp only [twoFoldMinRank, hfv_ne, ↓reduceDIte]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hafv)
        omega⟩
      have hbRest : b ∈ Rest := Finset.mem_sdiff.mpr ⟨hbSv, fun hbfv => by
        have hle : twoFoldMinRank π f v ≤ rank9 π b := by
          simp only [twoFoldMinRank, hfv_ne, ↓reduceDIte]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hbfv)
        omega⟩
      refine ⟨(a, b), ⟨haRest, hbRest, hab⟩, haSv, hbSv, hab, by dsimp only; omega, fun x hx hxa hxb => ?_⟩
      dsimp only at hxa hxb ⊢
      have hne1 : rank9 π x ≠ ((twoFoldPaletteOf D T f v).image (rank9 π)).min' _ := fun h => hxa (rank9_inj π (h.trans ham.symm))
      have hne2 : rank9 π x ≠ rank9 π b := fun h => hxb (rank9_inj π h)
      have hle := hge_v (rank9 π x) (Finset.mem_image_of_mem _ hx) hne1
      dsimp only [Sv] at *
      omega
    · rintro ⟨⟨a, b⟩, ⟨haR, hbR, hab⟩, haSv, hbSv, _, hlt_ab, hmin_Sv⟩
      dsimp only at haR hbR hab haSv hbSv hlt_ab hmin_Sv
      have hSv_ne : ((twoFoldPaletteOf D T f v).image (rank9 π)).Nonempty :=
        (hfv_ne.mono hfv_sub).image (rank9 π)
      have hmv_eq : ((twoFoldPaletteOf D T f v).image (rank9 π)).min' hSv_ne = rank9 π a := by
        apply le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ haSv))
        rcases Finset.mem_image.mp (Finset.min'_mem ((twoFoldPaletteOf D T f v).image (rank9 π)) hSv_ne) with ⟨x, hxSv, hrx⟩
        rw [← hrx]
        by_cases hxa : x = a
        · rw [hxa]
        · by_cases hxb : x = b
          · rw [hxb]; exact le_of_lt hlt_ab
          · exact le_of_lt (lt_trans hlt_ab (hmin_Sv x hxSv hxa hxb))
      have htv_eq : twoFoldThreshold D T f π v = rank9 π b := by
        apply le_antisymm (hge_v (rank9 π b) (Finset.mem_image_of_mem _ hbSv) (by omega))
        rcases Finset.mem_image.mp htv_mem with ⟨x, hxSv, hrx⟩
        have hxa : x ≠ a := fun h => by rw [h, ← hmv_eq] at hrx; omega
        by_cases hxb : x = b
        · rw [← hrx, hxb]
        · rw [← hrx]; exact le_of_lt (hmin_Sv x hxSv hxa hxb)
      rcases Finset.mem_image.mp (Finset.min'_mem ((f v).image (rank9 π)) (hfv_ne.image _)) with ⟨c, hcfv, hrc⟩
      have hca : c ≠ a := fun h => (Finset.mem_sdiff.mp haR).2 (h ▸ hcfv)
      have hcb : c ≠ b := fun h => (Finset.mem_sdiff.mp hbR).2 (h ▸ hcfv)
      have hlt_bc := hmin_Sv c (hfv_sub hcfv) hca hcb
      have hmr : twoFoldMinRank π f v = rank9 π c := by simp [twoFoldMinRank, hfv_ne, hrc]
      omega
  have hdisj : Set.PairwiseDisjoint (↑Rest.offDiag : Set (Fin 9 × Fin 9)) Ev := by
    intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hne
    refine Finset.disjoint_left.mpr fun π h1 h2 => ?_
    rcases (Finset.mem_filter.mp h1).2 with ⟨ha₁, hb₁, hab₁, hlt₁, hmin₁⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨ha₂, hb₂, hab₂, hlt₂, hmin₂⟩
    dsimp only at ha₁ hb₁ hab₁ hlt₁ hmin₁ ha₂ hb₂ hab₂ hlt₂ hmin₂
    have ha_eq : a₁ = a₂ := by
      by_contra h
      have h1' : rank9 π a₁ < rank9 π a₂ := by
        by_cases h' : a₂ = b₁
        · exact h' ▸ hlt₁
        · exact lt_trans hlt₁ (hmin₁ a₂ ha₂ (Ne.symm h) h')
      have h2' : rank9 π a₂ < rank9 π a₁ := by
        by_cases h' : a₁ = b₂
        · exact h' ▸ hlt₂
        · exact lt_trans hlt₂ (hmin₂ a₁ ha₁ h h')
      omega
    subst ha_eq
    have hb_eq : b₁ = b₂ := by
      by_contra h
      have h1' := hmin₁ b₂ hb₂ hab₂.symm (Ne.symm h)
      have h2' := hmin₂ b₁ hb₁ hab₁.symm h
      omega
    exact hne (Prod.ext rfl hb_eq)
  have hoff_card : Rest.offDiag.card = (s - 2) * (s - 3) := by
    rw [Finset.offDiag_card, hRest_card]
    cases h : s - 2 with
    | zero => simp
    | succ m =>
      have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
        have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
        omega
      rw [this]; congr 1; omega
  have hNot_mul : s * (s - 1) * NotCand.card = (s - 2) * (s - 3) * 362880 := by
    rw [hNotCand_eq, Finset.card_biUnion hdisj, Finset.mul_sum]
    have hterm : ∀ p ∈ Rest.offDiag, s * (s - 1) * (Ev p).card = 362880 := fun ⟨a, b⟩ hp => by
      rcases Finset.mem_offDiag.mp hp with ⟨haR, hbR, hab⟩
      exact card_isFirstTwoIn9 Sv (Finset.mem_sdiff.mp haR).1 (Finset.mem_sdiff.mp hbR).1 hab
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hoff_card, smul_eq_mul]
  have htot : (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
      twoFoldMinRank π f v ≤ twoFoldThreshold D T f π v)).card + NotCand.card = 362880 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Equiv.Perm (Fin 9))))
      (p := fun π => twoFoldMinRank π f v ≤ twoFoldThreshold D T f π v)
    rw [Finset.card_univ, card_perm_fin9] at h; exact h
  have hle_prod : (s - 2) * (s - 3) ≤ s * (s - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsub_mul : (s * (s - 1) - (s - 2) * (s - 3)) * 362880 =
      s * (s - 1) * 362880 - (s - 2) * (s - 3) * 362880 := Nat.sub_mul _ _ _
  rw [hsub_mul, ← hNot_mul, ← htot, Nat.mul_add, Nat.add_sub_cancel]

/-- Exact closed-form single-owner loss count (out of `362880`) in `twoFoldThresholdSet`
for a fixed pair `(a, b) ∈ f u × f v` when `s = |S_v|` and `h = |O_u|`. -/
def loss9Single (s h : ℕ) : ℕ :=
  if s < 2 then 0
  else 362880 / (s * (s - 1)) - 362880 / ((s + h) * (s + h - 1)) -
    h * (h - 1) * 362880 / ((s + h) * (s + h - 1) * s * (s - 1))

private lemma card_singleOwner_kill_eq (D : HoleRotation.Digraph V) (T : Finset V)
    {f : V → Finset (Fin 9)} (hf2 : ∀ w ∈ T, (f w).card = 2)
    (hfadj : ∀ x ∈ T, ∀ y ∈ T, D.adj x y → Disjoint (f x) (f y))
    {u v : V} (hu : u ∈ T) (hv : v ∈ T) (huv : D.adj u v)
    {a b : Fin 9} (ha : a ∈ f u) (hb : b ∈ f v) :
    let Sv := twoFoldPaletteOf D T f v
    let Ou := twoFoldPaletteOf D T f u \ Sv
    let s := Sv.card
    let h := Ou.card
    (s + h) * (s + h - 1) * s * (s - 1) *
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
        IsFirstTwoIn9 π Sv a b ∧
        ¬ IsFirstTwoIn9 π (Sv ∪ Ou) a b ∧
        ¬ (∃ x ∈ Ou, ∃ y ∈ Ou, x ≠ y ∧ IsFirstTwoIn9 π (Sv ∪ Ou) x y))).card =
    ((s + h) * (s + h - 1) - s * (s - 1) - h * (h - 1)) * 362880 := by
  intro Sv Ou s h
  have haSv : a ∈ Sv := pred_f_subset_twoFoldPaletteOf D T f hu huv ha
  have hbSv : b ∈ Sv := f_subset_twoFoldPaletteOf D T f v hb
  have hab : a ≠ b := fun heq => Finset.disjoint_left.mp (hfadj u hu v hv huv) ha (heq ▸ hb)
  have hdisj : Disjoint Sv Ou := Finset.disjoint_sdiff
  have hcardU : (Sv ∪ Ou).card = s + h := Finset.card_union_of_disjoint hdisj
  have hs2 : 2 ≤ s := (hf2 v hv) ▸ Finset.card_le_card (f_subset_twoFoldPaletteOf D T f v)
  let All := Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => IsFirstTwoIn9 π Sv a b)
  let E1 := Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => IsFirstTwoIn9 π (Sv ∪ Ou) a b)
  let E2 := Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
    (∃ x ∈ Ou, ∃ y ∈ Ou, x ≠ y ∧ IsFirstTwoIn9 π (Sv ∪ Ou) x y) ∧ IsFirstTwoIn9 π Sv a b)
  have hE1_sub : E1 ⊆ All := fun π hπ => by
    rcases (Finset.mem_filter.mp hπ).2 with ⟨_, _, _, hlt, hmin⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haSv, hbSv, hab, hlt,
      fun x hx => hmin x (Finset.mem_union_left _ hx)⟩
  have hE2_sub : E2 ⊆ All := fun π hπ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2.2⟩
  have hE12_disj : Disjoint E1 E2 := Finset.disjoint_left.mpr fun π h1 h2 => by
    rcases (Finset.mem_filter.mp h1).2 with ⟨_, _, _, hlt1, hmin1⟩
    rcases (Finset.mem_filter.mp h2).2.1 with ⟨x, hxO, y, hyO, hxy, _, _, _, hlt2, hmin2⟩
    have hxa : x ≠ a := fun heq => Finset.disjoint_left.mp hdisj haSv (heq ▸ hxO)
    have hxb : x ≠ b := fun heq => Finset.disjoint_left.mp hdisj hbSv (heq ▸ hxO)
    have hya : y ≠ a := fun heq => Finset.disjoint_left.mp hdisj haSv (heq ▸ hyO)
    have h1' := hmin1 x (Finset.mem_union_right _ hxO) hxa hxb
    have h2' := hmin2 a (Finset.mem_union_left _ haSv) hxa.symm hya.symm
    omega
  have hEq : Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
      IsFirstTwoIn9 π Sv a b ∧ ¬ IsFirstTwoIn9 π (Sv ∪ Ou) a b ∧
      ¬ (∃ x ∈ Ou, ∃ y ∈ Ou, x ≠ y ∧ IsFirstTwoIn9 π (Sv ∪ Ou) x y)) = All \ (E1 ∪ E2) := by
    ext π; simp only [All, E1, E2, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hP : IsFirstTwoIn9 π Sv a b <;>
      by_cases hQ : IsFirstTwoIn9 π (Sv ∪ Ou) a b <;>
      by_cases hR : ∃ x ∈ Ou, ∃ y ∈ Ou, x ≠ y ∧ IsFirstTwoIn9 π (Sv ∪ Ou) x y <;>
      simp [hP, hQ, hR]
  rw [hEq, Finset.card_sdiff_of_subset (Finset.union_subset hE1_sub hE2_sub),
    Finset.card_union_of_disjoint hE12_disj]
  have hAll_c := card_isFirstTwoIn9 Sv haSv hbSv hab
  have hE1_c := card_isFirstTwoIn9 (Sv ∪ Ou) (Finset.mem_union_left _ haSv) (Finset.mem_union_left _ hbSv) hab
  rw [hcardU] at hE1_c
  have hE2_c := card_isFirstTwoIn9_joint hdisj haSv hbSv hab
  rw [hcardU] at hE2_c
  have hA_ge : E1.card + E2.card ≤ All.card := by
    rw [← Finset.card_union_of_disjoint hE12_disj]
    exact Finset.card_le_card (Finset.union_subset hE1_sub hE2_sub)
  have hprod_le : s * (s - 1) + h * (h - 1) ≤ (s + h) * (s + h - 1) := by
    have : (s + h) * (s + h - 1) = s * (s - 1) + h * (h - 1) + 2 * s * h := by
      cases h with
      | zero => simp
      | succ k =>
        have : s + (k + 1) - 1 = s + k := by omega
        have : s - 1 + 1 = s := by omega
        zify [show 1 ≤ s by omega, show 1 ≤ k + 1 by omega, show 1 ≤ s + (k + 1) by omega]; ring
    omega
  zify [hA_ge, show s * (s - 1) ≤ (s + h) * (s + h - 1) by omega,
    show h * (h - 1) ≤ (s + h) * (s + h - 1) - s * (s - 1) by omega]
  have hAll_z : (s : ℤ) * ((s - 1 : ℕ) : ℤ) * (All.card : ℤ) = 362880 := by exact_mod_cast hAll_c
  have hE1_z : ((s + h : ℕ) : ℤ) * ((s + h - 1 : ℕ) : ℤ) * (E1.card : ℤ) = 362880 := by exact_mod_cast hE1_c
  have hE2_z : ((s + h : ℕ) : ℤ) * ((s + h - 1 : ℕ) : ℤ) * (s : ℤ) * ((s - 1 : ℕ) : ℤ) * (E2.card : ℤ) =
      (h : ℤ) * ((h - 1 : ℕ) : ℤ) * 362880 := by exact_mod_cast hE2_c
  have h1 : ((s + h : ℕ) : ℤ) * ((s + h - 1 : ℕ) : ℤ) * (s : ℤ) * ((s - 1 : ℕ) : ℤ) * (All.card : ℤ) =
      ((s + h : ℕ) : ℤ) * ((s + h - 1 : ℕ) : ℤ) * 362880 := by
    calc _ = ((s + h : ℕ) : ℤ) * ((s + h - 1 : ℕ) : ℤ) * ((s : ℤ) * ((s - 1 : ℕ) : ℤ) * (All.card : ℤ)) := by ring
      _ = _ := by rw [hAll_z]
  have h2 : ((s + h : ℕ) : ℤ) * ((s + h - 1 : ℕ) : ℤ) * (s : ℤ) * ((s - 1 : ℕ) : ℤ) * (E1.card : ℤ) =
      (s : ℤ) * ((s - 1 : ℕ) : ℤ) * 362880 := by
    calc _ = (s : ℤ) * ((s - 1 : ℕ) : ℤ) * (((s + h : ℕ) : ℤ) * ((s + h - 1 : ℕ) : ℤ) * (E1.card : ℤ)) := by ring
      _ = _ := by rw [hE1_z]
  push_cast at h1 h2 hE2_z ⊢
  linarith

/-- Closed-form worst-case palette floor `Φ₉(s)` of `twoFoldThresholdSet` (`L₉`) for `s = |S_v|`:
`(1, 25/36, 5/9, 29/60, 4/9, 107/252, 5/12, 5/12)` for `s = 2..9`. -/
noncomputable def phi9Floor : ℕ → ℝ
  | 0 | 1 | 2 => 1
  | 3 => 25 / 36
  | 4 => 5 / 9
  | 5 => 29 / 60
  | 6 => 4 / 9
  | 7 => 107 / 252
  | _ => 5 / 12

lemma phi9Floor_ge_five_twelfths (s : ℕ) : (5 / 12 : ℝ) ≤ phi9Floor s := by
  match s with
  | 0 | 1 | 2 => unfold phi9Floor; norm_num
  | 3 => unfold phi9Floor; norm_num
  | 4 => unfold phi9Floor; norm_num
  | 5 => unfold phi9Floor; norm_num
  | 6 => unfold phi9Floor; norm_num
  | 7 => unfold phi9Floor; norm_num
  | _ + 8 => unfold phi9Floor; norm_num

/-- **Theorem 2.1 (Part 1 — Exact Closed-Form Palette Floors `Φ₉(s)` of `twoFoldThresholdSet`):**
For ANY finite digraph `D` (arbitrary digons!), subset `T`, 2-fold 9-coloring `f`, and vertex
`v ∈ T` with palette size `s = (twoFoldPaletteOf D T f v).card`:
`phi9Floor s ≤ #{π ∈ Perm (Fin 9) | v ∈ twoFoldThresholdSet D T f π} / 362880`
(and in particular `5/12 ≤` survival probability for EVERY vertex at ANY indegree!). -/
theorem twoFoldThresholdSet_palette_floor (D : HoleRotation.Digraph V) (T : Finset V)
    {f : V → Finset (Fin 9)}
    (hf2 : ∀ w ∈ T, (f w).card = 2)
    (hfadj : ∀ x ∈ T, ∀ y ∈ T, D.adj x y → Disjoint (f x) (f y))
    {v : V} (hv : v ∈ T) :
    let s := (twoFoldPaletteOf D T f v).card
    phi9Floor s ≤
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
        v ∈ twoFoldThresholdSet D T f π)).card : ℝ) / 362880 := by
  intro s
  set Sv := twoFoldPaletteOf D T f v
  have hfv2 : (f v).card = 2 := hf2 v hv
  have hfv_sub : f v ⊆ Sv := f_subset_twoFoldPaletteOf D T f v
  have hs2 : 2 ≤ s := hfv2 ▸ Finset.card_le_card hfv_sub
  have hs9 : s ≤ 9 := (Finset.card_le_univ Sv).trans (by rw [Fintype.card_fin])
  let Cand := Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
    twoFoldMinRank π f v ≤ twoFoldThreshold D T f π v)
  let Good := Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ twoFoldThresholdSet D T f π)
  let BadPair (p : Fin 9 × Fin 9) := Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
    IsFirstTwoIn9 π Sv p.1 p.2 ∧ ¬ (rank9 π p.1 = 0 ∧ rank9 π p.2 = 1))
  let Pairs : Finset (Fin 9 × Fin 9) := (Sv \ f v) ×ˢ f v
  have hCand_sub : Cand ⊆ Good ∪ Pairs.biUnion BadPair := by
    intro π hπ
    have hcv : twoFoldMinRank π f v ≤ twoFoldThreshold D T f π v := (Finset.mem_filter.mp hπ).2
    by_cases hwin : v ∈ twoFoldThresholdSet D T f π
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwin⟩)
    · refine Finset.mem_union_right _ ?_
      rw [mem_twoFoldThresholdSet] at hwin
      push Not at hwin
      obtain ⟨u, huT, huv, hcu, hlt⟩ := hwin hv hcv
      obtain ⟨a, hafu, b, hbfv, hFT, hnotU, _⟩ :=
        (twoFoldThreshold_kill_iff D T hf2 hfadj huT hv huv π).mp ⟨hcv, hcu, hlt⟩
      have haRest : a ∈ Sv \ f v := Finset.mem_sdiff.mpr
        ⟨pred_f_subset_twoFoldPaletteOf D T f huT huv hafu,
         fun h => Finset.disjoint_left.mp (hfadj u huT v hv huv) hafu h⟩
      refine Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_product.mpr ⟨haRest, hbfv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFT, fun ⟨ha0, hb1⟩ => hnotU ?_⟩⟩
      dsimp only at ha0 hb1
      refine ⟨Finset.mem_union_left _ hFT.1, Finset.mem_union_left _ hFT.2.1, hFT.2.2.1, hFT.2.2.2.1,
        fun x _ hxa hxb => ?_⟩
      have hne0 : rank9 π x ≠ 0 := fun h => hxa (rank9_inj π (h.trans ha0.symm))
      have hne1 : rank9 π x ≠ 1 := fun h => hxb (rank9_inj π (h.trans hb1.symm))
      omega
  have hPairs_card : Pairs.card = 2 * (s - 2) := by
    rw [Finset.card_product, Finset.card_sdiff_of_subset hfv_sub, hfv2]; ring
  have hBad_card : ∀ p ∈ Pairs, s * (s - 1) * (BadPair p).card = 362880 - s * (s - 1) * 5040 := by
    intro ⟨a, b⟩ hp
    rcases Finset.mem_product.mp hp with ⟨haR, hbfv⟩
    have haSv : a ∈ Sv := (Finset.mem_sdiff.mp haR).1
    have hbSv : b ∈ Sv := hfv_sub hbfv
    have hab : a ≠ b := fun h => (Finset.mem_sdiff.mp haR).2 (h ▸ hbfv)
    let Eall := Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => IsFirstTwoIn9 π Sv a b)
    let E01 := Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => rank9 π a = 0 ∧ rank9 π b = 1)
    have hE01_sub : E01 ⊆ Eall := fun π hπ => by
      rcases (Finset.mem_filter.mp hπ).2 with ⟨ha0, hb1⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, haSv, hbSv, hab, by omega, fun x _ hxa hxb => ?_⟩
      have hne0 : rank9 π x ≠ 0 := fun h => hxa (rank9_inj π (h.trans ha0.symm))
      have hne1 : rank9 π x ≠ 1 := fun h => hxb (rank9_inj π (h.trans hb1.symm))
      omega
    have hEq : BadPair (a, b) = Eall \ E01 := by
      ext π; simp only [BadPair, Eall, E01, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hEq, Finset.card_sdiff_of_subset hE01_sub, Nat.mul_sub_left_distrib,
      card_isFirstTwoIn9 Sv haSv hbSv hab, card_perm9_first_two_eq hab]
  have hCand_le : Cand.card ≤ Good.card + ∑ p ∈ Pairs, (BadPair p).card :=
    (Finset.card_le_card hCand_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hmul : s * (s - 1) * Cand.card ≤ s * (s - 1) * Good.card +
      2 * (s - 2) * (362880 - s * (s - 1) * 5040) := by
    have h1 := Nat.mul_le_mul_left (s * (s - 1)) hCand_le
    rw [Nat.mul_add, Finset.mul_sum, Finset.sum_congr rfl hBad_card, Finset.sum_const,
      hPairs_card, smul_eq_mul] at h1
    exact h1
  have hCand_eq := twoFoldThreshold_cand_count D T hf2 hv
  change s * (s - 1) * Cand.card = (s * (s - 1) - (s - 2) * (s - 3)) * 362880 at hCand_eq
  rw [hCand_eq] at hmul
  change phi9Floor s ≤ (Good.card : ℝ) / 362880
  interval_cases s
  · have hG : 362880 ≤ Good.card := by omega
    simp only [phi9Floor]; have : (362880 : ℝ) ≤ (Good.card : ℝ) := by exact_mod_cast hG
    linarith
  · have hG : 252000 ≤ Good.card := by omega
    simp only [phi9Floor]; have : (252000 : ℝ) ≤ (Good.card : ℝ) := by exact_mod_cast hG
    linarith
  · have hG : 201600 ≤ Good.card := by omega
    simp only [phi9Floor]; have : (201600 : ℝ) ≤ (Good.card : ℝ) := by exact_mod_cast hG
    linarith
  · have hG : 175392 ≤ Good.card := by omega
    simp only [phi9Floor]; have : (175392 : ℝ) ≤ (Good.card : ℝ) := by exact_mod_cast hG
    linarith
  · have hG : 161280 ≤ Good.card := by omega
    simp only [phi9Floor]; have : (161280 : ℝ) ≤ (Good.card : ℝ) := by exact_mod_cast hG
    linarith
  · have hG : 154080 ≤ Good.card := by omega
    simp only [phi9Floor]; have : (154080 : ℝ) ≤ (Good.card : ℝ) := by exact_mod_cast hG
    linarith
  · have hG : 151200 ≤ Good.card := by omega
    simp only [phi9Floor]; have : (151200 : ℝ) ≤ (Good.card : ℝ) := by exact_mod_cast hG
    linarith
  · have hG : 151200 ≤ Good.card := by omega
    simp only [phi9Floor]; have : (151200 : ℝ) ≤ (Good.card : ℝ) := by exact_mod_cast hG
    linarith

/-- Exact single-owner survival lower bound for `twoFoldThresholdSet` when predecessors have
pairwise disjoint color pairs (so every predecessor color has a unique owner!). -/
private lemma twoFoldThresholdSet_disjointPred_count (D : HoleRotation.Digraph V) (T : Finset V)
    {f : V → Finset (Fin 9)}
    (hf2 : ∀ w ∈ T, (f w).card = 2)
    (hfadj : ∀ x ∈ T, ∀ y ∈ T, D.adj x y → Disjoint (f x) (f y))
    {v : V} (hv : v ∈ T)
    (hpred_disj : ∀ u₁ ∈ D.inNbrsOn T v, ∀ u₂ ∈ D.inNbrsOn T v, u₁ ≠ u₂ → Disjoint (f u₁) (f u₂)) :
    let Sv := twoFoldPaletteOf D T f v
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
      v ∈ twoFoldThresholdSet D T f π)).card =
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
      twoFoldMinRank π f v ≤ twoFoldThreshold D T f π v)).card -
    ∑ u ∈ D.inNbrsOn T v, ∑ a ∈ f u, ∑ b ∈ f v,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
        IsFirstTwoIn9 π Sv a b ∧
        ¬ IsFirstTwoIn9 π (Sv ∪ (twoFoldPaletteOf D T f u \ Sv)) a b ∧
        ¬ (∃ x ∈ twoFoldPaletteOf D T f u \ Sv, ∃ y ∈ twoFoldPaletteOf D T f u \ Sv,
            x ≠ y ∧ IsFirstTwoIn9 π (Sv ∪ (twoFoldPaletteOf D T f u \ Sv)) x y))).card := by
  intro Sv
  let Cand := Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
    twoFoldMinRank π f v ≤ twoFoldThreshold D T f π v)
  let Good := Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ twoFoldThresholdSet D T f π)
  let Kill (u : V) (a b : Fin 9) := Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
    IsFirstTwoIn9 π Sv a b ∧
    ¬ IsFirstTwoIn9 π (Sv ∪ (twoFoldPaletteOf D T f u \ Sv)) a b ∧
    ¬ (∃ x ∈ twoFoldPaletteOf D T f u \ Sv, ∃ y ∈ twoFoldPaletteOf D T f u \ Sv,
        x ≠ y ∧ IsFirstTwoIn9 π (Sv ∪ (twoFoldPaletteOf D T f u \ Sv)) x y))
  let KillU (u : V) := (f u).biUnion (fun a => (f v).biUnion (fun b => Kill u a b))
  let AllKill := (D.inNbrsOn T v).biUnion KillU
  have hKill_sub_Cand : AllKill ⊆ Cand := by
    intro π hπ
    rcases Finset.mem_biUnion.mp hπ with ⟨u, hu, hπu⟩
    rcases Finset.mem_biUnion.mp hπu with ⟨a, ha, hπa⟩
    rcases Finset.mem_biUnion.mp hπa with ⟨b, hb, hπb⟩
    have hkill := (twoFoldThreshold_kill_iff D T hf2 hfadj (D.mem_inNbrsOn.mp hu).1 hv
      (D.mem_inNbrsOn.mp hu).2 π).mpr ⟨a, ha, b, hb, (Finset.mem_filter.mp hπb).2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkill.1⟩
  have hGood_eq : Good = Cand \ AllKill := by
    ext π
    simp only [Good, Cand, AllKill, KillU, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_biUnion, Finset.mem_univ, true_and, mem_twoFoldThresholdSet]
    constructor
    · rintro ⟨_, hcv, hno⟩
      refine ⟨hcv, ?_⟩
      rintro ⟨u, hu, a, ha, b, hb, hπk⟩
      have hcond := (Finset.mem_filter.mp hπk).2
      have hkill := (twoFoldThreshold_kill_iff D T hf2 hfadj (D.mem_inNbrsOn.mp hu).1 hv
        (D.mem_inNbrsOn.mp hu).2 π).mpr ⟨a, ha, b, hb, hcond⟩
      exact hno u (D.mem_inNbrsOn.mp hu).1 (D.mem_inNbrsOn.mp hu).2 hkill.2.1 hkill.2.2
    · rintro ⟨hcv, hnotKill⟩
      refine ⟨hv, hcv, fun u huT huv hcu hlt => ?_⟩
      obtain ⟨a, ha, b, hb, hcond⟩ :=
        (twoFoldThreshold_kill_iff D T hf2 hfadj huT hv huv π).mp ⟨hcv, hcu, hlt⟩
      exact hnotKill ⟨u, D.mem_inNbrsOn.mpr ⟨huT, huv⟩, a, ha, b, hb,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩⟩
  have hFT_uniq : ∀ {π : Equiv.Perm (Fin 9)} {a₁ b₁ a₂ b₂ : Fin 9},
      IsFirstTwoIn9 π Sv a₁ b₁ → IsFirstTwoIn9 π Sv a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro π a₁ b₁ a₂ b₂ h1 h2
    have ha : a₁ = a₂ := by
      by_contra h
      have hlt1 : rank9 π a₁ < rank9 π a₂ := by
        by_cases h' : a₂ = b₁
        · exact h' ▸ h1.2.2.2.1
        · exact lt_trans h1.2.2.2.1 (h1.2.2.2.2 a₂ h2.1 (Ne.symm h) h')
      have hlt2 : rank9 π a₂ < rank9 π a₁ := by
        by_cases h' : a₁ = b₂
        · exact h' ▸ h2.2.2.2.1
        · exact lt_trans h2.2.2.2.1 (h2.2.2.2.2 a₁ h1.1 h h')
      omega
    subst ha
    have hb : b₁ = b₂ := by
      by_contra h
      have hlt1 := h1.2.2.2.2 b₂ h2.2.1 h2.2.2.1.symm (Ne.symm h)
      have hlt2 := h2.2.2.2.2 b₁ h1.2.1 h1.2.2.1.symm h
      omega
    exact ⟨rfl, hb⟩
  have hd_U : Set.PairwiseDisjoint (↑(D.inNbrsOn T v) : Set V) KillU := by
    intro u₁ hu₁ u₂ hu₂ hne
    refine Finset.disjoint_left.mpr fun π h1 h2 => ?_
    rcases Finset.mem_biUnion.mp h1 with ⟨a₁, ha₁, hb₁'⟩
    rcases Finset.mem_biUnion.mp hb₁' with ⟨b₁, _, hk₁⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨a₂, ha₂, hb₂'⟩
    rcases Finset.mem_biUnion.mp hb₂' with ⟨b₂, _, hk₂⟩
    have ha_eq := (hFT_uniq (Finset.mem_filter.mp hk₁).2.1 (Finset.mem_filter.mp hk₂).2.1).1
    exact Finset.disjoint_left.mp (hpred_disj u₁ hu₁ u₂ hu₂ hne) ha₁ (ha_eq ▸ ha₂)
  have hKillU_card : ∀ u ∈ D.inNbrsOn T v,
      (KillU u).card = ∑ a ∈ f u, ∑ b ∈ f v, (Kill u a b).card := by
    intro u _
    rw [Finset.card_biUnion (fun a₁ _ a₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 => by
      rcases Finset.mem_biUnion.mp h1 with ⟨b₁, _, hk₁⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨b₂, _, hk₂⟩
      exact hne (hFT_uniq (Finset.mem_filter.mp hk₁).2.1 (Finset.mem_filter.mp hk₂).2.1).1)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_biUnion (fun b₁ _ b₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
      hne (hFT_uniq (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1).2)]
  change Good.card = Cand.card - ∑ u ∈ D.inNbrsOn T v, ∑ a ∈ f u, ∑ b ∈ f v, (Kill u a b).card
  rw [hGood_eq, Finset.card_sdiff_of_subset hKill_sub_Cand, Finset.card_biUnion hd_U,
    Finset.sum_congr rfl hKillU_card]

end TwoFoldThresholdLaw

/-! ## Section 3: Singleton-First 5-Layer `twoFoldSingletonBlockKPSet` (`P_{1,2,2,2,2}`) & Block-0 Depth-2 Rescue -/

section SingletonAndBlock0Rescue

variable {V : Type*}

/-- Block index `blk12222 π c = ((π.symm c).val + 1) / 2 ∈ {0, 1, 2, 3, 4}` for `P_{1,2,2,2,2}`:
`C₀ = {π 0}`, `C₁ = {π 1, π 2}`, `C₂ = {π 3, π 4}`, `C₃ = {π 5, π 6}`, `C₄ = {π 7, π 8}`. -/
def blk12222 (π : Equiv.Perm (Fin 9)) (c : Fin 9) : ℕ :=
  ((π.symm c).val + 1) / 2

/-- First-hit block layer of `v` under `P_{1,2,2,2,2}` (or `5` if empty). -/
noncomputable def layer12222 (π : Equiv.Perm (Fin 9)) (f : V → Finset (Fin 9)) (v : V) : ℕ :=
  if h : (f v).Nonempty then ((f v).image (blk12222 π)).min' (h.image _) else 5

/-- Greedy 5-layer singleton-first block union for `P_{1,2,2,2,2}`. -/
noncomputable def twoFoldSingletonBlockUnion (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) : ℕ → Finset V
  | 0 => ∅
  | t + 1 =>
    let prev := twoFoldSingletonBlockUnion D T f π t
    prev ∪ (T.filter (fun v => layer12222 π f v = t)).filter (fun v => ∀ u ∈ prev, ¬ D.adj u v)

/-- **Singleton-First 5-Layer KP Set `twoFoldSingletonBlockKPSet` (`P_{1,2,2,2,2}`):**
layer 0 is the singleton `{π 0}` (independent), layers 1..4 are disjoint pairs (bipartite). -/
noncomputable def twoFoldSingletonBlockKPSet (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) : Finset V :=
  twoFoldSingletonBlockUnion D T f π 5

private lemma twoFoldSingletonBlockUnion_subset (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) :
    ∀ t, twoFoldSingletonBlockUnion D T f π t ⊆ T
  | 0 => Finset.empty_subset _
  | t + 1 => Finset.union_subset (twoFoldSingletonBlockUnion_subset D T f π t)
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ T))

private lemma twoFoldSingletonBlockUnion_mono (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    twoFoldSingletonBlockUnion D T f π t₁ ⊆ twoFoldSingletonBlockUnion D T f π t₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

private lemma twoFoldSingletonBlockUnion_layer_lt (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) :
    ∀ (t : ℕ) {v : V}, v ∈ twoFoldSingletonBlockUnion D T f π t → layer12222 π f v < t
  | 0, _, hv => False.elim (Finset.notMem_empty _ hv)
  | t + 1, _, hv => by
    rcases Finset.mem_union.mp hv with hprev | hcur
    · exact Nat.lt_succ_of_lt (twoFoldSingletonBlockUnion_layer_lt D T f π t hprev)
    · have := (Finset.mem_filter.mp (Finset.mem_filter.mp hcur).1).2; omega

private lemma mem_twoFoldSingletonBlockUnion_succ (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) (t : ℕ) (v : V) :
    v ∈ twoFoldSingletonBlockUnion D T f π (t + 1) ↔
      v ∈ twoFoldSingletonBlockUnion D T f π t ∨
      (v ∈ T ∧ layer12222 π f v = t ∧ ∀ u ∈ twoFoldSingletonBlockUnion D T f π t, ¬ D.adj u v) := by
  simp only [twoFoldSingletonBlockUnion, Finset.mem_union, Finset.mem_filter, and_assoc]

private lemma twoFoldSingletonBlockUnion_step_props (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) (t : ℕ) :
    ∃ B : Finset V, twoFoldSingletonBlockUnion D T f π (t + 1) = twoFoldSingletonBlockUnion D T f π t ∪ B ∧
      B ⊆ T.filter (fun v => layer12222 π f v = t) ∧
      ∀ u ∈ twoFoldSingletonBlockUnion D T f π t, ∀ v ∈ B, ¬ D.adj u v :=
  ⟨_, rfl, Finset.filter_subset _ _, fun u hu _ hv => (Finset.mem_filter.mp hv).2 u hu⟩

private lemma pairBlock9Union_step_props_local (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) (t : ℕ) :
    ∃ B : Finset V, pairBlock9Union D T f π (t + 1) = pairBlock9Union D T f π t ∪ B ∧
      B ⊆ T.filter (fun v => layer9 π f v = t) ∧
      ∀ u ∈ pairBlock9Union D T f π t, ∀ v ∈ B, ¬ D.adj u v :=
  ⟨_, rfl, Finset.filter_subset _ _, fun u hu _ hv => (Finset.mem_filter.mp hv).2 u hu⟩

private lemma pairBlock9Union_mono_local (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    pairBlock9Union D T f π t₁ ⊆ pairBlock9Union D T f π t₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

private lemma mem_pairBlock9Union_succ_local (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) (t : ℕ) (v : V) :
    v ∈ pairBlock9Union D T f π (t + 1) ↔
      v ∈ pairBlock9Union D T f π t ∨
      (v ∈ T ∧ layer9 π f v = t ∧ ∀ u ∈ pairBlock9Union D T f π t, ¬ D.adj u v) := by
  simp only [pairBlock9Union, Finset.mem_union, Finset.mem_filter, and_assoc]

/-- **Unconditional Hereditary Kernel-Perfection of `twoFoldSingletonBlockKPSet` (`P_{1,2,2,2,2}`):** -/
theorem isKernelPerfect_twoFoldSingletonBlockKPSet [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    {f : V → Finset (Fin 9)}
    (hfadj : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → Disjoint (f u) (f v))
    (π : Equiv.Perm (Fin 9)) :
    D.IsKernelPerfect (twoFoldSingletonBlockKPSet D T f π) := by
  have hcol_ind : ∀ c : Fin 9, D.IsIndep (T.filter (fun v => c ∈ f v)) := fun c u hu v hv huv =>
    Finset.disjoint_left.mp (hfadj u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv)
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hlayer_kp : ∀ t < 5, D.IsKernelPerfect (T.filter (fun v => layer12222 π f v = t)) := by
    intro t ht5
    by_cases ht0 : t = 0
    · subst ht0
      have hsub : T.filter (fun v => layer12222 π f v = 0) ⊆ T.filter (fun v => π 0 ∈ f v) := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvT, hlt⟩
        have hne : (f v).Nonempty := by
          by_contra hemp; simp only [layer12222, hemp, ↓reduceDIte] at hlt; omega
        have hmem := Finset.min'_mem ((f v).image (blk12222 π)) (hne.image _)
        rw [show ((f v).image (blk12222 π)).min' (hne.image _) = 0 by simpa [layer12222, hne] using hlt] at hmem
        rcases Finset.mem_image.mp hmem with ⟨c, hcf, hdiv⟩
        unfold blk12222 at hdiv
        have hc0 : π.symm c = 0 := Fin.ext (by omega)
        have : c = π 0 := by rw [← hc0, Equiv.apply_symm_apply]
        exact Finset.mem_filter.mpr ⟨hvT, this ▸ hcf⟩
      exact fun U hU => TotalBipartite.isKernelPerfect_of_bipartite D (hcol_ind (π 0))
        (fun _ h => False.elim (Finset.notMem_empty _ h)) U (hU.trans (hsub.trans Finset.subset_union_left))
    · let c₁ : Fin 9 := π ⟨2 * t - 1, by omega⟩
      let c₂ : Fin 9 := π ⟨2 * t, by omega⟩
      have hsub : T.filter (fun v => layer12222 π f v = t) ⊆
          T.filter (fun v => c₁ ∈ f v) ∪ T.filter (fun v => c₂ ∈ f v) := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvT, hlt⟩
        have hne : (f v).Nonempty := by
          by_contra hemp; simp only [layer12222, hemp, ↓reduceDIte] at hlt; omega
        have hmem := Finset.min'_mem ((f v).image (blk12222 π)) (hne.image _)
        rw [show ((f v).image (blk12222 π)).min' (hne.image _) = t by simpa [layer12222, hne] using hlt] at hmem
        rcases Finset.mem_image.mp hmem with ⟨c, hcf, hdiv⟩
        unfold blk12222 at hdiv
        rcases (show (π.symm c).val = 2 * t - 1 ∨ (π.symm c).val = 2 * t by omega) with h1 | h2
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvT, ?_⟩)
          have hs : π.symm c = ⟨2 * t - 1, by omega⟩ := Fin.ext h1
          have : c = c₁ := by dsimp only [c₁]; rw [← hs, Equiv.apply_symm_apply]
          exact this ▸ hcf
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, ?_⟩)
          have hs : π.symm c = ⟨2 * t, by omega⟩ := Fin.ext h2
          have : c = c₂ := by dsimp only [c₂]; rw [← hs, Equiv.apply_symm_apply]
          exact this ▸ hcf
      exact fun U hU => TotalBipartite.isKernelPerfect_of_bipartite D (hcol_ind c₁) (hcol_ind c₂) U (hU.trans hsub)
  suffices ∀ t ≤ 5, D.IsKernelPerfect (twoFoldSingletonBlockUnion D T f π t) from this 5 le_rfl
  intro t ht
  induction t with
  | zero =>
    intro U hU; simp only [twoFoldSingletonBlockUnion] at hU; rw [Finset.subset_empty.mp hU]
    exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
  | succ t ih =>
    obtain ⟨B, hEq, hBsub, hBno⟩ := twoFoldSingletonBlockUnion_step_props D T f π t
    rw [hEq]
    exact TotalBipartite.isKernelPerfect_union_of_no_arcs_into D (ih (by omega))
      (fun U hU => hlayer_kp t (by omega) U (hU.trans hBsub)) hBno

/-- Exact rescued survival weight per outside pair `P ⊆ Out` (`|P| = 2`) for `pairBlock9Set` (`P_{2,2,2,2}`),
as a function of the number `b_al` of alive predecessor labels. -/
def w2222 (b_al : ℕ) : ℕ :=
  2 * ((42 - 20) * (5).descFactorial b_al + (20 - 6) * (3).descFactorial b_al +
       (6 - 0) * (1).descFactorial b_al) * (5 - b_al).factorial

/-- Exact rescued survival weight per outside singleton `c₀ ∈ Out` for `twoFoldSingletonBlockKPSet`
(`P_{1,2,2,2,2}`), as a function of the number `b_al` of alive predecessor labels. -/
def w12222 (b_al : ℕ) : ℕ :=
  ((56 - 30) * (6).descFactorial b_al + (30 - 12) * (4).descFactorial b_al +
   (12 - 2) * (2).descFactorial b_al + (2 - 0) * (0).descFactorial b_al) * (6 - b_al).factorial

/-- **Block-0 Depth-2 Rescue Lower Bound for `pairBlock9Set` (`P_{2,2,2,2}`):**
For any `v ∈ T` with `Sv = twoFoldPaletteOf D T f v` and `Out = Finset.univ \ Sv`, summing the
layer-0 event (`151200`) plus every outside-pair Block-0 rescue event `P ∈ Out.powersetCard 2`
yields an exact lower bound on `#{π ∈ Perm (Fin 9) | v ∈ pairBlock9Set D T f π}`. -/
private lemma pairBlock9Set_block0_rescue_count (D : HoleRotation.Digraph V) (T : Finset V)
    {f : V → Finset (Fin 9)}
    (hf2 : ∀ w ∈ T, (f w).card = 2)
    (hfadj : ∀ x ∈ T, ∀ y ∈ T, D.adj x y → Disjoint (f x) (f y))
    {v : V} (hv : v ∈ T) :
    let Sv := twoFoldPaletteOf D T f v
    let Out := Finset.univ \ Sv
    151200 + ∑ P ∈ Out.powersetCard 2,
      w2222 (((D.inNbrsOn T v).filter (fun u => Disjoint P (twoFoldPaletteOf D T f u \ Sv))).biUnion f).card ≤
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ pairBlock9Set D T f π)).card := by
  intro Sv Out
  have hfv2 : (f v).card = 2 := hf2 v hv
  have hfv_ne : (f v).Nonempty := Finset.card_pos.mp (by omega)
  let Q0 : Finset (Fin 9) := Finset.univ.filter (fun i : Fin 9 => i.val < 2)
  have hQ0_card : Q0.card = 2 := by decide
  let R (t : ℕ) : Finset (Fin 9) := Finset.univ.filter (fun i : Fin 9 => 2 * t ≤ i.val)
  have hR_card : ∀ t ≤ 4, (R t).card = 9 - 2 * t := fun t ht => by interval_cases t <;> decide
  have hR_sub : ∀ t, R (t + 1) ⊆ R t := fun t i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩
  have hQ0_disj_R : ∀ t, 1 ≤ t → Disjoint Q0 (R t) := fun t ht =>
    Finset.disjoint_left.mpr fun i h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  -- Event 0: `v` wins in layer 0 (`¬ ∀ c ∈ f v, π.symm c ∈ R 1`).
  let Ev0 : Finset (Equiv.Perm (Fin 9)) :=
    Finset.univ.filter (fun π => ¬ (∀ c ∈ f v, π.symm c ∈ R 1))
  have hEv0_card : Ev0.card = 151200 := by
    have h := card_perm_symm_fixed_prefix_win (P := (∅ : Finset (Fin 9))) (A := f v) (B := ∅)
      (Q := ∅) (R₁ := R 1) (R₂ := Finset.univ)
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_left _) (Finset.subset_univ _)
      (fun π => ¬ (∀ c ∈ f v, π.symm c ∈ R 1))
      (fun π => by simp)
    rw [Finset.card_empty, Finset.card_univ, Fintype.card_fin, hfv2, hR_card 1 (by omega)] at h
    change (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => ¬ (∀ c ∈ f v, π.symm c ∈ R 1))).card = 151200
    rw [h]; decide
  have hEv0_sub : Ev0 ⊆ Finset.univ.filter (fun π => v ∈ pairBlock9Set D T f π) := by
    intro π hπ
    have hnot := (Finset.mem_filter.mp hπ).2
    push Not at hnot
    rcases hnot with ⟨c, hcfv, hcNot⟩
    have hlt : (π.symm c).val < 2 := by
      by_contra hge; exact hcNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hlay0 : layer9 π f v = 0 := by
      simp only [layer9, hfv_ne, ↓reduceDIte]
      apply Nat.eq_zero_of_le_zero
      exact (Finset.min'_le _ _ (Finset.mem_image_of_mem (blk9 π) hcfv)).trans (by unfold blk9; omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 : v ∈ pairBlock9Union D T f π 1 := by
      simp only [pairBlock9Union, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty,
        IsEmpty.forall_iff, implies_true, and_true]
      exact Or.inr ⟨hv, hlay0⟩
    have hmono : ∀ t₁ t₂, t₁ ≤ t₂ → pairBlock9Union D T f π t₁ ⊆ pairBlock9Union D T f π t₂ := by
      intro t₁ t₂ hle; induction hle with
      | refl => exact Finset.Subset.rfl
      | step _ ih => exact ih.trans Finset.subset_union_left
    exact hmono 1 4 (by omega) h1
  -- For each `P ∈ Out.powersetCard 2`, define `B_al(P)` and rescued winning event `EvP P`.
  let Bal (P : Finset (Fin 9)) : Finset (Fin 9) :=
    ((D.inNbrsOn T v).filter (fun u => Disjoint P (twoFoldPaletteOf D T f u \ Sv))).biUnion f
  let WinP (P : Finset (Fin 9)) (t : ℕ) : Finset (Equiv.Perm (Fin 9)) :=
    Finset.univ.filter (fun π =>
      (∀ p ∈ P, π.symm p ∈ Q0) ∧ (∀ a ∈ f v, π.symm a ∈ R t) ∧
      (∀ b ∈ Bal P, π.symm b ∈ R t) ∧ ¬ (∀ a ∈ f v, π.symm a ∈ R (t + 1)))
  let EvP (P : Finset (Fin 9)) : Finset (Equiv.Perm (Fin 9)) :=
    WinP P 1 ∪ WinP P 2 ∪ WinP P 3
  have hWinP_layer : ∀ {P t π}, π ∈ WinP P t → layer9 π f v = t := by
    intro P t π hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨_, hAt, _, hnotA1⟩
    simp only [layer9, hfv_ne, ↓reduceDIte]
    apply le_antisymm
    · push Not at hnotA1
      rcases hnotA1 with ⟨c, hcfv, hcNot⟩
      have hlt : (π.symm c).val < 2 * (t + 1) := by
        by_contra hge; exact hcNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      exact (Finset.min'_le _ _ (Finset.mem_image_of_mem (blk9 π) hcfv)).trans (by unfold blk9; omega)
    · refine Finset.le_min' _ _ _ fun b hb => ?_
      rcases Finset.mem_image.mp hb with ⟨c, hcfv, rfl⟩
      have := (Finset.mem_filter.mp (hAt c hcfv)).2; unfold blk9; omega
  have hWinP_sub : ∀ P ∈ Out.powersetCard 2, ∀ t ∈ ({1, 2, 3} : Finset ℕ),
      WinP P t ⊆ Finset.univ.filter (fun π => v ∈ pairBlock9Set D T f π) := by
    intro P hP t ht π hπ
    have hP_sub_Out : P ⊆ Out := (Finset.mem_powersetCard.mp hP).1
    have hlay : layer9 π f v = t := hWinP_layer hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨hPQ0, _, hBt, _⟩
    have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by simpa using ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hmono : ∀ t₁ t₂, t₁ ≤ t₂ → pairBlock9Union D T f π t₁ ⊆ pairBlock9Union D T f π t₂ := by
      intro t₁ t₂ hle; induction hle with
      | refl => exact Finset.Subset.rfl
      | step _ ih => exact ih.trans Finset.subset_union_left
    apply hmono (t + 1) 4 (by omega)
    simp only [pairBlock9Union, Finset.mem_union, Finset.mem_filter]
    refine Or.inr ⟨⟨hv, hlay⟩, fun u huPrev huv => ?_⟩
    have hsub_T : ∀ s, pairBlock9Union D T f π s ⊆ T := by
      intro s; induction s with
      | zero => exact Finset.empty_subset _
      | succ s ih => exact Finset.union_subset ih ((Finset.filter_subset _ _).trans (Finset.filter_subset _ T))
    have hlt_lay : ∀ s {w}, w ∈ pairBlock9Union D T f π s → layer9 π f w < s := by
      intro s; induction s with
      | zero => intro _ h; exact False.elim (Finset.notMem_empty _ h)
      | succ s ih =>
        intro w hw; rcases Finset.mem_union.mp hw with h1 | h2
        · exact Nat.lt_succ_of_lt (ih h1)
        · have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega
    have huT : u ∈ T := hsub_T t huPrev
    have hlay_u : layer9 π f u < t := hlt_lay t huPrev
    -- First show `Disjoint P (twoFoldPaletteOf D T f u \ Sv)` (else `u` was killed at layer 0!).
    have hdisj_u : Disjoint P (twoFoldPaletteOf D T f u \ Sv) := by
      rw [Finset.disjoint_left]
      intro c hcP hcOu
      have hcSu : c ∈ twoFoldPaletteOf D T f u := (Finset.mem_sdiff.mp hcOu).1
      have hcNotSv : c ∉ Sv := (Finset.mem_sdiff.mp hcOu).2
      have hcNotfu : c ∉ f u := fun h => hcNotSv (pred_f_subset_twoFoldPaletteOf D T f huT huv h)
      have hc_bi : c ∈ (D.inNbrsOn T u).biUnion f := (Finset.mem_union.mp hcSu).resolve_left hcNotfu
      rcases Finset.mem_biUnion.mp hc_bi with ⟨w, hw, hcw⟩
      have hwT : w ∈ T := (D.mem_inNbrsOn.mp hw).1
      have hwu : D.adj w u := (D.mem_inNbrsOn.mp hw).2
      have hfw_ne : (f w).Nonempty := Finset.card_pos.mp (by rw [hf2 w hwT]; omega)
      have hcw_lt2 : (π.symm c).val < 2 := (Finset.mem_filter.mp (hPQ0 c hcP)).2
      have hlay_w : layer9 π f w = 0 := by
        simp only [layer9, hfw_ne, ↓reduceDIte]
        apply Nat.eq_zero_of_le_zero
        exact (Finset.min'_le _ _ (Finset.mem_image_of_mem (blk9 π) hcw)).trans (by unfold blk9; omega)
      have hwK1 : w ∈ pairBlock9Union D T f π 1 := by
        simp only [pairBlock9Union, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty,
          IsEmpty.forall_iff, implies_true, and_true]
        exact Or.inr ⟨hwT, hlay_w⟩
      -- Meanwhile `layer9 π f u ≥ 1` because `P` fills positions `{0, 1}` and `f u ⊆ Sv` is disjoint from `P`!
      have hlay_u_ge1 : 1 ≤ layer9 π f u := by
        have hfu_ne : (f u).Nonempty := Finset.card_pos.mp (by rw [hf2 u huT]; omega)
        simp only [layer9, hfu_ne, ↓reduceDIte]
        refine Finset.le_min' _ _ _ fun b hb => ?_
        rcases Finset.mem_image.mp hb with ⟨c', hc'fu, rfl⟩
        have hc'NotP : c' ∉ P := fun h =>
          (Finset.mem_sdiff.mp (hP_sub_Out h)).2 (pred_f_subset_twoFoldPaletteOf D T f huT huv hc'fu)
        -- `P.image π.symm = Q0`, so `π.symm c' ∉ Q0`, hence `2 ≤ (π.symm c').val`!
        have himg_eq : P.image π.symm = Q0 :=
          Finset.eq_of_subset_of_card_le
            (fun i hi => by rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩; exact hPQ0 p hp)
            (by rw [Finset.card_image_of_injective _ π.symm.injective,
              (Finset.mem_powersetCard.mp hP).2, hQ0_card])
        have hnotQ0 : π.symm c' ∉ Q0 := by
          rw [← himg_eq]; intro hm; rcases Finset.mem_image.mp hm with ⟨p, hp, hpq⟩
          exact hc'NotP (π.symm.injective hpq ▸ hp)
        have hge2 : 2 ≤ (π.symm c').val := by
          by_contra hlt2; exact hnotQ0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        unfold blk9; omega
      -- Since `layer9 π f u ≥ 1`, `u` cannot enter `pairBlock9Union ... s` for any `s` because `w ∈ K₁` blocks it!
      have huNotIn : ∀ s, u ∉ pairBlock9Union D T f π s := by
        intro s; induction s with
        | zero => exact Finset.notMem_empty _
        | succ s ih =>
          intro hm; rcases Finset.mem_union.mp hm with h1 | h2
          · exact ih h1
          · rcases Finset.mem_filter.mp h2 with ⟨h2', hno_prev⟩
            have hlay_eq : layer9 π f u = s := (Finset.mem_filter.mp h2').2
            have hs1 : 1 ≤ s := by omega
            exact hno_prev w (hmono 1 s hs1 hwK1) hwu
      exact huNotIn t huPrev
    -- Since `u` is alive (`hdisj_u`), `f u ⊆ Bal P`, so every `c ∈ f u` has `blk9 π c ≥ t`, contradicting `hlay_u < t`!
    have hfu_ne : (f u).Nonempty := Finset.card_pos.mp (by rw [hf2 u huT]; omega)
    rcases Finset.mem_image.mp (Finset.min'_mem ((f u).image (blk9 π)) (hfu_ne.image _)) with ⟨c, hcfu, hcb⟩
    have hcBal : c ∈ Bal P := Finset.mem_biUnion.mpr
      ⟨u, Finset.mem_filter.mpr ⟨D.mem_inNbrsOn.mpr ⟨huT, huv⟩, hdisj_u⟩, hcfu⟩
    have hge : 2 * t ≤ (π.symm c).val := (Finset.mem_filter.mp (hBt c hcBal)).2
    have hlay_eq : layer9 π f u = blk9 π c := by simp [layer9, hfu_ne, hcb]
    unfold blk9 at hlay_eq; omega
  have hEvP_card : ∀ P ∈ Out.powersetCard 2, (EvP P).card = w2222 (Bal P).card := by
    intro P hP
    have hP_sub : P ⊆ Out := (Finset.mem_powersetCard.mp hP).1
    have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
    have hPA : Disjoint P (f v) := Finset.disjoint_left.mpr fun c hcP hcfv =>
      (Finset.mem_sdiff.mp (hP_sub hcP)).2 (f_subset_twoFoldPaletteOf D T f v hcfv)
    have hBal_sub : Bal P ⊆ Sv := fun c hc => by
      rcases Finset.mem_biUnion.mp hc with ⟨u, hu, hcu⟩
      have hu' := D.mem_inNbrsOn.mp (Finset.mem_filter.mp hu).1
      exact pred_f_subset_twoFoldPaletteOf D T f hu'.1 hu'.2 hcu
    have hPB : Disjoint P (Bal P) := Finset.disjoint_left.mpr fun c hcP hcB =>
      (Finset.mem_sdiff.mp (hP_sub hcP)).2 (hBal_sub hcB)
    have hAB : Disjoint (f v) (Bal P) := Finset.disjoint_right.mpr fun c hcB hcfv => by
      rcases Finset.mem_biUnion.mp hcB with ⟨u, hu, hcu⟩
      have hu' := D.mem_inNbrsOn.mp (Finset.mem_filter.mp hu).1
      exact Finset.disjoint_left.mp (hfadj u hu'.1 v hv hu'.2) hcu hcfv
    have hWin_c : ∀ t, 1 ≤ t → t ≤ 3 →
        (WinP P t).card = 2 * ((9 - 2 * t).descFactorial 2 - (9 - 2 * (t + 1)).descFactorial 2) *
          (9 - 2 * t - 2).descFactorial (Bal P).card * (9 - 2 - 2 - (Bal P).card).factorial := by
      intro t ht1 ht3
      have h := card_perm_symm_fixed_prefix_win hPA hPB hAB (hQ0_disj_R t ht1) (hR_sub t)
        (fun π => (∀ p ∈ P, π.symm p ∈ Q0) ∧ (∀ a ∈ f v, π.symm a ∈ R t) ∧
          (∀ b ∈ Bal P, π.symm b ∈ R t) ∧ ¬ (∀ a ∈ f v, π.symm a ∈ R (t + 1)))
        (fun _ => Iff.rfl)
      rw [hQ0_card, hP2, hfv2, hR_card t (by omega), hR_card (t + 1) (by omega), Fintype.card_fin] at h
      exact h
    have hd12 : Disjoint (WinP P 1) (WinP P 2) := Finset.disjoint_left.mpr fun π h1 h2 => by
      have := hWinP_layer h1; have := hWinP_layer h2; omega
    have hd12_3 : Disjoint (WinP P 1 ∪ WinP P 2) (WinP P 3) := Finset.disjoint_left.mpr fun π h1 h2 => by
      rcases Finset.mem_union.mp h1 with h1' | h1' <;>
        (have := hWinP_layer h1'; have := hWinP_layer h2; omega)
    dsimp only [EvP]
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
      hWin_c 1 le_rfl (by omega), hWin_c 2 (by omega) (by omega), hWin_c 3 (by omega) le_rfl]
    unfold w2222; simp only [Nat.descFactorial]; ring
  have hEvP_disj : Set.PairwiseDisjoint (↑(Out.powersetCard 2) : Set (Finset (Fin 9))) EvP := by
    intro P₁ hP₁ P₂ hP₂ hne
    refine Finset.disjoint_left.mpr fun π h1 h2 => hne ?_
    have h1Q : ∀ p ∈ P₁, π.symm p ∈ Q0 := by
      rcases Finset.mem_union.mp h1 with h1' | h1'
      · rcases Finset.mem_union.mp h1' with h1'' | h1''
        · exact (Finset.mem_filter.mp h1'').2.1
        · exact (Finset.mem_filter.mp h1'').2.1
      · exact (Finset.mem_filter.mp h1').2.1
    have h2Q : ∀ p ∈ P₂, π.symm p ∈ Q0 := by
      rcases Finset.mem_union.mp h2 with h2' | h2'
      · rcases Finset.mem_union.mp h2' with h2'' | h2''
        · exact (Finset.mem_filter.mp h2'').2.1
        · exact (Finset.mem_filter.mp h2'').2.1
      · exact (Finset.mem_filter.mp h2').2.1
    have h1eq : P₁.image π.symm = Q0 := Finset.eq_of_subset_of_card_le
      (fun i hi => by rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩; exact h1Q p hp)
      (by rw [Finset.card_image_of_injective _ π.symm.injective, (Finset.mem_powersetCard.mp hP₁).2, hQ0_card])
    have h2eq : P₂.image π.symm = Q0 := Finset.eq_of_subset_of_card_le
      (fun i hi => by rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩; exact h2Q p hp)
      (by rw [Finset.card_image_of_injective _ π.symm.injective, (Finset.mem_powersetCard.mp hP₂).2, hQ0_card])
    ext c
    have : c ∈ P₁ ↔ π.symm c ∈ Q0 := by
      rw [← h1eq, Finset.mem_image]
      exact ⟨fun h => ⟨c, h, rfl⟩, fun ⟨p, hp, heq⟩ => π.symm.injective heq ▸ hp⟩
    have h2iff : c ∈ P₂ ↔ π.symm c ∈ Q0 := by
      rw [← h2eq, Finset.mem_image]
      exact ⟨fun h => ⟨c, h, rfl⟩, fun ⟨p, hp, heq⟩ => π.symm.injective heq ▸ hp⟩
    exact this.trans h2iff.symm
  have hEv0_disj : Disjoint Ev0 ((Out.powersetCard 2).biUnion EvP) := by
    refine Finset.disjoint_left.mpr fun π h0 hU => ?_
    rcases Finset.mem_biUnion.mp hU with ⟨P, _, hP⟩
    have hA1 : ∀ a ∈ f v, π.symm a ∈ R 1 := by
      rcases Finset.mem_union.mp hP with h1 | h3
      · rcases Finset.mem_union.mp h1 with h1' | h2'
        · exact (Finset.mem_filter.mp h1').2.2.1
        · exact fun a ha => hR_sub 1 ((Finset.mem_filter.mp h2').2.2.1 a ha)
      · exact fun a ha => hR_sub 1 (hR_sub 2 ((Finset.mem_filter.mp h3).2.2.1 a ha))
    exact (Finset.mem_filter.mp h0).2 hA1
  have htot_sub : Ev0 ∪ (Out.powersetCard 2).biUnion EvP ⊆
      Finset.univ.filter (fun π => v ∈ pairBlock9Set D T f π) :=
    Finset.union_subset hEv0_sub (Finset.biUnion_subset.mpr fun P hP =>
      Finset.union_subset
        (Finset.union_subset (hWinP_sub P hP 1 (by simp)) (hWinP_sub P hP 2 (by simp)))
        (hWinP_sub P hP 3 (by simp)))
  have hle := Finset.card_le_card htot_sub
  rw [Finset.card_union_of_disjoint hEv0_disj, hEv0_card, Finset.card_biUnion hEvP_disj,
    Finset.sum_congr rfl hEvP_card] at hle
  exact hle

/-- **Block-0 Depth-2 Rescue Lower Bound for `twoFoldSingletonBlockKPSet` (`P_{1,2,2,2,2}`):**
For any `v ∈ T` with `Sv = twoFoldPaletteOf D T f v` and `Out = Finset.univ \ Sv`, summing the
layer-0 event (`80640`) plus every outside-singleton Block-0 rescue event `c₀ ∈ Out` yields an
exact lower bound on `#{π ∈ Perm (Fin 9) | v ∈ twoFoldSingletonBlockKPSet D T f π}`. -/
private lemma twoFoldSingletonBlockKPSet_block0_rescue_count (D : HoleRotation.Digraph V) (T : Finset V)
    {f : V → Finset (Fin 9)}
    (hf2 : ∀ w ∈ T, (f w).card = 2)
    (hfadj : ∀ x ∈ T, ∀ y ∈ T, D.adj x y → Disjoint (f x) (f y))
    {v : V} (hv : v ∈ T) :
    let Sv := twoFoldPaletteOf D T f v
    let Out := Finset.univ \ Sv
    80640 + ∑ c₀ ∈ Out,
      w12222 (((D.inNbrsOn T v).filter (fun u => c₀ ∉ twoFoldPaletteOf D T f u \ Sv)).biUnion f).card ≤
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
        v ∈ twoFoldSingletonBlockKPSet D T f π)).card := by
  intro Sv Out
  have hfv2 : (f v).card = 2 := hf2 v hv
  have hfv_ne : (f v).Nonempty := Finset.card_pos.mp (by omega)
  let Q0 : Finset (Fin 9) := {0}
  have hQ0_card : Q0.card = 1 := Finset.card_singleton 0
  let R (t : ℕ) : Finset (Fin 9) := Finset.univ.filter (fun i : Fin 9 => 2 * t - 1 ≤ i.val)
  have hR_card : ∀ t, 1 ≤ t → t ≤ 5 → (R t).card = 10 - 2 * t := fun t ht1 ht5 => by
    interval_cases t <;> decide
  have hR_sub : ∀ t, 1 ≤ t → R (t + 1) ⊆ R t := fun t ht i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩
  have hQ0_disj_R : ∀ t, 1 ≤ t → Disjoint Q0 (R t) := fun t ht =>
    Finset.disjoint_left.mpr fun i h1 h2 => by
      have hi0 : i = 0 := Finset.mem_singleton.mp h1
      have := (Finset.mem_filter.mp h2).2; rw [hi0] at this; simp at this; omega
  let Ev0 : Finset (Equiv.Perm (Fin 9)) :=
    Finset.univ.filter (fun π => ¬ (∀ c ∈ f v, π.symm c ∈ R 1))
  have hEv0_card : Ev0.card = 80640 := by
    have h := card_perm_symm_fixed_prefix_win (P := (∅ : Finset (Fin 9))) (A := f v) (B := ∅)
      (Q := ∅) (R₁ := R 1) (R₂ := Finset.univ)
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_left _) (Finset.subset_univ _)
      (fun π => ¬ (∀ c ∈ f v, π.symm c ∈ R 1))
      (fun π => by simp)
    rw [Finset.card_empty, Finset.card_univ, Fintype.card_fin, hfv2, hR_card 1 le_rfl (by omega)] at h
    change (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => ¬ (∀ c ∈ f v, π.symm c ∈ R 1))).card = 80640
    rw [h]; decide
  have hEv0_sub : Ev0 ⊆ Finset.univ.filter (fun π => v ∈ twoFoldSingletonBlockKPSet D T f π) := by
    intro π hπ
    have hnot := (Finset.mem_filter.mp hπ).2
    push Not at hnot
    rcases hnot with ⟨c, hcfv, hcNot⟩
    have hc0 : (π.symm c).val = 0 := by
      by_contra hne; exact hcNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hlay0 : layer12222 π f v = 0 := by
      simp only [layer12222, hfv_ne, ↓reduceDIte]
      apply Nat.eq_zero_of_le_zero
      exact (Finset.min'_le _ _ (Finset.mem_image_of_mem (blk12222 π) hcfv)).trans (by unfold blk12222; omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    apply twoFoldSingletonBlockUnion_mono D T f π (show 1 ≤ 5 by omega)
    rw [mem_twoFoldSingletonBlockUnion_succ]
    exact Or.inr ⟨hv, hlay0, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  let Bal (c₀ : Fin 9) : Finset (Fin 9) :=
    ((D.inNbrsOn T v).filter (fun u => c₀ ∉ twoFoldPaletteOf D T f u \ Sv)).biUnion f
  let WinC (c₀ : Fin 9) (t : ℕ) : Finset (Equiv.Perm (Fin 9)) :=
    Finset.univ.filter (fun π =>
      (∀ p ∈ ({c₀} : Finset (Fin 9)), π.symm p ∈ Q0) ∧ (∀ a ∈ f v, π.symm a ∈ R t) ∧
      (∀ b ∈ Bal c₀, π.symm b ∈ R t) ∧ ¬ (∀ a ∈ f v, π.symm a ∈ R (t + 1)))
  let EvC (c₀ : Fin 9) : Finset (Equiv.Perm (Fin 9)) :=
    WinC c₀ 1 ∪ WinC c₀ 2 ∪ WinC c₀ 3 ∪ WinC c₀ 4
  have hWinC_layer : ∀ {c₀ t π}, 1 ≤ t → t ≤ 4 → π ∈ WinC c₀ t → layer12222 π f v = t := by
    intro c₀ t π ht1 ht4 hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨_, hAt, _, hnotA1⟩
    simp only [layer12222, hfv_ne, ↓reduceDIte]
    apply le_antisymm
    · push Not at hnotA1
      rcases hnotA1 with ⟨c, hcfv, hcNot⟩
      have hlt : (π.symm c).val < 2 * (t + 1) - 1 := by
        by_contra hge; exact hcNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      exact (Finset.min'_le _ _ (Finset.mem_image_of_mem (blk12222 π) hcfv)).trans (by unfold blk12222; omega)
    · refine Finset.le_min' _ _ _ fun b hb => ?_
      rcases Finset.mem_image.mp hb with ⟨c, hcfv, rfl⟩
      have := (Finset.mem_filter.mp (hAt c hcfv)).2; unfold blk12222; omega
  have hWinC_sub : ∀ c₀ ∈ Out, ∀ t ∈ ({1, 2, 3, 4} : Finset ℕ),
      WinC c₀ t ⊆ Finset.univ.filter (fun π => v ∈ twoFoldSingletonBlockKPSet D T f π) := by
    intro c₀ hc₀ t ht π hπ
    have ht_b : 1 ≤ t ∧ t ≤ 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht; omega
    have hlay : layer12222 π f v = t := hWinC_layer ht_b.1 ht_b.2 hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨hQ0, _, hBt, _⟩
    have hc₀_zero : π.symm c₀ = 0 := Finset.mem_singleton.mp (hQ0 c₀ (Finset.mem_singleton_self c₀))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    apply twoFoldSingletonBlockUnion_mono D T f π (show t + 1 ≤ 5 by omega)
    rw [mem_twoFoldSingletonBlockUnion_succ]
    refine Or.inr ⟨hv, hlay, fun u huPrev huv => ?_⟩
    have huT : u ∈ T := twoFoldSingletonBlockUnion_subset D T f π t huPrev
    have hlay_u : layer12222 π f u < t := twoFoldSingletonBlockUnion_layer_lt D T f π t huPrev
    have hc₀_not_Ou : c₀ ∉ twoFoldPaletteOf D T f u \ Sv := by
      intro hcOu
      have hcSu : c₀ ∈ twoFoldPaletteOf D T f u := (Finset.mem_sdiff.mp hcOu).1
      have hcNotSv : c₀ ∉ Sv := (Finset.mem_sdiff.mp hcOu).2
      have hcNotfu : c₀ ∉ f u := fun h => hcNotSv (pred_f_subset_twoFoldPaletteOf D T f huT huv h)
      have hc_bi : c₀ ∈ (D.inNbrsOn T u).biUnion f := (Finset.mem_union.mp hcSu).resolve_left hcNotfu
      rcases Finset.mem_biUnion.mp hc_bi with ⟨w, hw, hcw⟩
      have hwT : w ∈ T := (D.mem_inNbrsOn.mp hw).1
      have hwu : D.adj w u := (D.mem_inNbrsOn.mp hw).2
      have hfw_ne : (f w).Nonempty := Finset.card_pos.mp (by rw [hf2 w hwT]; omega)
      have hlay_w : layer12222 π f w = 0 := by
        simp only [layer12222, hfw_ne, ↓reduceDIte]
        apply Nat.eq_zero_of_le_zero
        exact (Finset.min'_le _ _ (Finset.mem_image_of_mem (blk12222 π) hcw)).trans
          (by unfold blk12222; rw [hc₀_zero]; simp)
      have hwK1 : w ∈ twoFoldSingletonBlockUnion D T f π 1 := by
        rw [mem_twoFoldSingletonBlockUnion_succ]
        exact Or.inr ⟨hwT, hlay_w, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
      have hlay_u_ge1 : 1 ≤ layer12222 π f u := by
        have hfu_ne : (f u).Nonempty := Finset.card_pos.mp (by rw [hf2 u huT]; omega)
        simp only [layer12222, hfu_ne, ↓reduceDIte]
        refine Finset.le_min' _ _ _ fun b hb => ?_
        rcases Finset.mem_image.mp hb with ⟨c', hc'fu, rfl⟩
        have hc'_ne : c' ≠ c₀ := fun h => hcNotfu (h ▸ hc'fu)
        have hne0 : (π.symm c').val ≠ 0 := fun h => hc'_ne (π.symm.injective (Fin.ext h |>.trans hc₀_zero.symm))
        unfold blk12222; omega
      have huNotIn : ∀ s, u ∉ twoFoldSingletonBlockUnion D T f π s := by
        intro s; induction s with
        | zero => exact Finset.notMem_empty _
        | succ s ih =>
          intro hm; rw [mem_twoFoldSingletonBlockUnion_succ] at hm
          rcases hm with h1 | ⟨_, hlay_eq, hno_prev⟩
          · exact ih h1
          · exact hno_prev w (twoFoldSingletonBlockUnion_mono D T f π (by omega) hwK1) hwu
      exact huNotIn t huPrev
    have hfu_ne : (f u).Nonempty := Finset.card_pos.mp (by rw [hf2 u huT]; omega)
    rcases Finset.mem_image.mp (Finset.min'_mem ((f u).image (blk12222 π)) (hfu_ne.image _)) with ⟨c, hcfu, hcb⟩
    have hcBal : c ∈ Bal c₀ := Finset.mem_biUnion.mpr
      ⟨u, Finset.mem_filter.mpr ⟨D.mem_inNbrsOn.mpr ⟨huT, huv⟩, hc₀_not_Ou⟩, hcfu⟩
    have hge : 2 * t - 1 ≤ (π.symm c).val := (Finset.mem_filter.mp (hBt c hcBal)).2
    have hlay_eq : layer12222 π f u = blk12222 π c := by simp [layer12222, hfu_ne, hcb]
    unfold blk12222 at hlay_eq; omega
  have hEvC_card : ∀ c₀ ∈ Out, (EvC c₀).card = w12222 (Bal c₀).card := by
    intro c₀ hc₀
    have hc₀NotSv : c₀ ∉ Sv := (Finset.mem_sdiff.mp hc₀).2
    have hPA : Disjoint ({c₀} : Finset (Fin 9)) (f v) := Finset.disjoint_singleton_left.mpr fun h =>
      hc₀NotSv (f_subset_twoFoldPaletteOf D T f v h)
    have hBal_sub : Bal c₀ ⊆ Sv := fun c hc => by
      rcases Finset.mem_biUnion.mp hc with ⟨u, hu, hcu⟩
      have hu' := D.mem_inNbrsOn.mp (Finset.mem_filter.mp hu).1
      exact pred_f_subset_twoFoldPaletteOf D T f hu'.1 hu'.2 hcu
    have hPB : Disjoint ({c₀} : Finset (Fin 9)) (Bal c₀) :=
      Finset.disjoint_singleton_left.mpr fun h => hc₀NotSv (hBal_sub h)
    have hAB : Disjoint (f v) (Bal c₀) := Finset.disjoint_right.mpr fun c hcB hcfv => by
      rcases Finset.mem_biUnion.mp hcB with ⟨u, hu, hcu⟩
      have hu' := D.mem_inNbrsOn.mp (Finset.mem_filter.mp hu).1
      exact Finset.disjoint_left.mp (hfadj u hu'.1 v hv hu'.2) hcu hcfv
    have hWin_c : ∀ t, 1 ≤ t → t ≤ 4 →
        (WinC c₀ t).card = ((10 - 2 * t).descFactorial 2 - (10 - 2 * (t + 1)).descFactorial 2) *
          (10 - 2 * t - 2).descFactorial (Bal c₀).card * (9 - 1 - 2 - (Bal c₀).card).factorial := by
      intro t ht1 ht4
      have h := card_perm_symm_fixed_prefix_win hPA hPB hAB (hQ0_disj_R t ht1) (hR_sub t ht1)
        (fun π => (∀ p ∈ ({c₀} : Finset (Fin 9)), π.symm p ∈ Q0) ∧ (∀ a ∈ f v, π.symm a ∈ R t) ∧
          (∀ b ∈ Bal c₀, π.symm b ∈ R t) ∧ ¬ (∀ a ∈ f v, π.symm a ∈ R (t + 1)))
        (fun _ => Iff.rfl)
      rw [hQ0_card, Finset.card_singleton, hfv2, hR_card t ht1 (by omega),
        hR_card (t + 1) (by omega) (by omega), Fintype.card_fin, Nat.descFactorial_self,
        Nat.factorial_one, one_mul] at h
      exact h
    have hd12 : Disjoint (WinC c₀ 1) (WinC c₀ 2) := Finset.disjoint_left.mpr fun π h1 h2 => by
      have := hWinC_layer (by omega) (by omega) h1; have := hWinC_layer (by omega) (by omega) h2; omega
    have hd12_3 : Disjoint (WinC c₀ 1 ∪ WinC c₀ 2) (WinC c₀ 3) := Finset.disjoint_left.mpr fun π h1 h2 => by
      rcases Finset.mem_union.mp h1 with h1' | h1' <;>
        (have := hWinC_layer (by omega) (by omega) h1'; have := hWinC_layer (by omega) (by omega) h2; omega)
    have hd123_4 : Disjoint (WinC c₀ 1 ∪ WinC c₀ 2 ∪ WinC c₀ 3) (WinC c₀ 4) := Finset.disjoint_left.mpr fun π h1 h2 => by
      rcases Finset.mem_union.mp h1 with h1' | h1'
      · rcases Finset.mem_union.mp h1' with h1'' | h1'' <;>
          (have := hWinC_layer (by omega) (by omega) h1''; have := hWinC_layer (by omega) (by omega) h2; omega)
      · have := hWinC_layer (by omega) (by omega) h1'; have := hWinC_layer (by omega) (by omega) h2; omega
    dsimp only [EvC]
    rw [Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
      Finset.card_union_of_disjoint hd12,
      hWin_c 1 le_rfl (by omega), hWin_c 2 (by omega) (by omega),
      hWin_c 3 (by omega) (by omega), hWin_c 4 (by omega) le_rfl]
    unfold w12222; simp only [Nat.descFactorial]; ring
  have hEvC_disj : Set.PairwiseDisjoint (↑Out : Set (Fin 9)) EvC := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun π h1 h2 => hne ?_
    have h10 : π.symm c₁ = 0 := by
      rcases Finset.mem_union.mp h1 with h1' | h4
      · rcases Finset.mem_union.mp h1' with h1'' | h3
        · rcases Finset.mem_union.mp h1'' with h1''' | h2'
          · exact Finset.mem_singleton.mp ((Finset.mem_filter.mp h1''').2.1 c₁ (Finset.mem_singleton_self _))
          · exact Finset.mem_singleton.mp ((Finset.mem_filter.mp h2').2.1 c₁ (Finset.mem_singleton_self _))
        · exact Finset.mem_singleton.mp ((Finset.mem_filter.mp h3).2.1 c₁ (Finset.mem_singleton_self _))
      · exact Finset.mem_singleton.mp ((Finset.mem_filter.mp h4).2.1 c₁ (Finset.mem_singleton_self _))
    have h20 : π.symm c₂ = 0 := by
      rcases Finset.mem_union.mp h2 with h1' | h4
      · rcases Finset.mem_union.mp h1' with h1'' | h3
        · rcases Finset.mem_union.mp h1'' with h1''' | h2'
          · exact Finset.mem_singleton.mp ((Finset.mem_filter.mp h1''').2.1 c₂ (Finset.mem_singleton_self _))
          · exact Finset.mem_singleton.mp ((Finset.mem_filter.mp h2').2.1 c₂ (Finset.mem_singleton_self _))
        · exact Finset.mem_singleton.mp ((Finset.mem_filter.mp h3).2.1 c₂ (Finset.mem_singleton_self _))
      · exact Finset.mem_singleton.mp ((Finset.mem_filter.mp h4).2.1 c₂ (Finset.mem_singleton_self _))
    exact π.symm.injective (h10.trans h20.symm)
  have hEv0_disj : Disjoint Ev0 (Out.biUnion EvC) := by
    refine Finset.disjoint_left.mpr fun π h0 hU => ?_
    rcases Finset.mem_biUnion.mp hU with ⟨c₀, _, hc₀⟩
    have hA1 : ∀ a ∈ f v, π.symm a ∈ R 1 := by
      rcases Finset.mem_union.mp hc₀ with h123 | h4
      · rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact (Finset.mem_filter.mp h1).2.2.1
          · exact fun a ha => hR_sub 1 le_rfl ((Finset.mem_filter.mp h2).2.2.1 a ha)
        · exact fun a ha => hR_sub 1 le_rfl (hR_sub 2 (by omega) ((Finset.mem_filter.mp h3).2.2.1 a ha))
      · exact fun a ha => hR_sub 1 le_rfl (hR_sub 2 (by omega) (hR_sub 3 (by omega) ((Finset.mem_filter.mp h4).2.2.1 a ha)))
    exact (Finset.mem_filter.mp h0).2 hA1
  have htot_sub : Ev0 ∪ Out.biUnion EvC ⊆
      Finset.univ.filter (fun π => v ∈ twoFoldSingletonBlockKPSet D T f π) :=
    Finset.union_subset hEv0_sub (Finset.biUnion_subset.mpr fun c₀ hc₀ =>
      Finset.union_subset
        (Finset.union_subset
          (Finset.union_subset (hWinC_sub c₀ hc₀ 1 (by simp)) (hWinC_sub c₀ hc₀ 2 (by simp)))
          (hWinC_sub c₀ hc₀ 3 (by simp)))
        (hWinC_sub c₀ hc₀ 4 (by simp)))
  have hle := Finset.card_le_card htot_sub
  rw [Finset.card_union_of_disjoint hEv0_disj, hEv0_card, Finset.card_biUnion hEvC_disj,
    Finset.sum_congr rfl hEvC_card] at hle
  exact hle

end SingletonAndBlock0Rescue

/-! ## Section 4: Certified Rescued 2-Fold Mixtures (`6356/12475`, `1892/3705`, `1169/3438`, `μ₂₄₇`) -/

section RescuedTwoFoldMixtures

variable {V : Type*}

/-- Fast finite `decide +kernel` certificate for the `d = 1` (`s = 4`, `h ∈ {0..5}`) rescued
2-fold 9-color inequalities (both `112:79` for `2269/3438` and `168:79` for `4843/7410`). -/
private def twoFoldD1Cert : Bool :=
  (List.range 6).all fun h =>
    let cDisj := (5 - h) * (4 - h) / 2
    let nP2 := 151200 + cDisj * w2222 2 + (10 - cDisj) * w2222 0
    let nL9 := 302400 - 4 * loss9Single 4 h
    -- `112/191 * nP2 + 79/191 * nL9 >= 2269/3438 * 362880` (`3438 = 18 * 191`, `362880 / 18 = 20160`)
    (112 * nP2 + 79 * nL9 ≥ 2269 * 20160) &&
    -- `168/247 * nP2 + 79/247 * nL9 >= 4843/7410 * 362880` (`7410 = 30 * 247`, `362880 / 30 = 12096`)
    (168 * nP2 + 79 * nL9 ≥ 4843 * 12096)

private lemma twoFoldD1Cert_ok : twoFoldD1Cert = true := by decide +kernel

/-- Popcount of a 3-bit mask `m < 8`. -/
private def pop3 (m : ℕ) : ℕ :=
  (m % 2) + ((m / 2) % 2) + ((m / 4) % 2)

/-- Fast finite `decide +kernel` certificate for the `d = 2, s = 6` (`|Out| = 3`, `64` pairs of
subsets `(m₀, m₁) ∈ {0..7}²`) rescued 2-fold 9-color inequalities:
1. 3-law (`9960 : 948 : 6557`, total `17465`): `≥ 6119 / 12475` (`17465 = 7 * 2495`, `12475 = 5 * 2495`);
2. 2-law `μ₂₄₇` (`168 : 79`, total `247`): `≥ 1813 / 3705` (`3705 = 15 * 247`). -/
private def twoFoldD2S6Cert : Bool :=
  (List.range 8).all fun m0 =>
    (List.range 8).all fun m1 =>
      let pairAlive (mask : ℕ) : ℕ :=
        (if (m0 &&& mask) == 0 then 2 else 0) + (if (m1 &&& mask) == 0 then 2 else 0)
      let singAlive (bit : ℕ) : ℕ :=
        (if (m0 &&& bit) == 0 then 2 else 0) + (if (m1 &&& bit) == 0 then 2 else 0)
      let nP2 := 151200 + w2222 (pairAlive 3) + w2222 (pairAlive 5) + w2222 (pairAlive 6)
      let nP1 := 80640 + w12222 (singAlive 1) + w12222 (singAlive 2) + w12222 (singAlive 4)
      let nL9 := 217728 - 4 * loss9Single 6 (pop3 m0) - 4 * loss9Single 6 (pop3 m1)
      -- 3-law: `5 * (9960 * nP2 + 948 * nP1 + 6557 * nL9) >= 7 * 6119 * 362880`
      (5 * (9960 * nP2 + 948 * nP1 + 6557 * nL9) ≥ 7 * 6119 * 362880) &&
      -- 2-law: `15 * (168 * nP2 + 79 * nL9) >= 1813 * 362880`
      (15 * (168 * nP2 + 79 * nL9) ≥ 1813 * 362880)

private lemma twoFoldD2S6Cert_ok : twoFoldD2S6Cert = true := by decide +kernel

/-- Unified all-degree survival floor `pMu247(d)` of `μ₂₄₇ = (168/247) P_{2,2,2,2} + (79/247) L₉`:
`(1, 4843/7410, 1813/3705, 5/12)` for `d = 0, 1, 2, ≥ 3`. -/
noncomputable def pMu247 : ℕ → ℝ
  | 0 => 1
  | 1 => 4843 / 7410
  | 2 => 1813 / 3705
  | _ => 5 / 12

lemma pMu247_anti {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : pMu247 d₂ ≤ pMu247 d₁ := by
  match d₁, d₂ with
  | 0, 0 => exact le_rfl
  | 0, 1 => unfold pMu247; norm_num
  | 0, 2 => unfold pMu247; norm_num
  | 0, _ + 3 => unfold pMu247; norm_num
  | 1, 1 => exact le_rfl
  | 1, 2 => unfold pMu247; norm_num
  | 1, _ + 3 => unfold pMu247; norm_num
  | 2, 2 => exact le_rfl
  | 2, _ + 3 => unfold pMu247; norm_num
  | _ + 3, _ + 3 => exact le_rfl
  | _ + 1, 0 | _ + 2, 1 | _ + 3, 2 => omega

/-- Global convex lower tangent `4703/7410 - (359/4940) * d ≤ pMu247 d` for ALL `d : ℕ`
(exact equality at `d = 2, 3`). -/
lemma pMu247_ge_affine (d : ℕ) : (4703 / 7410 : ℝ) - (359 / 4940 : ℝ) * (d : ℝ) ≤ pMu247 d := by
  match d with
  | 0 => unfold pMu247; norm_num
  | 1 => unfold pMu247; norm_num
  | 2 => unfold pMu247; norm_num
  | n + 3 =>
    unfold pMu247
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast; linarith

/-- Helper: general linear combination of `pairBlock9Set`, `twoFoldSingletonBlockKPSet`, and
`twoFoldThresholdSet` over `Equiv.Perm (Fin 9)` yields a valid KP probability law. -/
private lemma hasKPCoverProbFn_of_three_twoFold_laws [Fintype V]
    (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9))
    (hf2 : ∀ v ∈ T, (f v).card = 2)
    (hfadj : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → Disjoint (f u) (f v))
    (w2 w1 wL : ℕ) (hWpos : 0 < w2 + w1 + wL) (p : V → ℝ)
    (hbound : ∀ v ∈ T,
      p v * (((w2 + w1 + wL) * 362880 : ℕ) : ℝ) ≤
        ((w2 * (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ pairBlock9Set D T f π)).card +
          w1 * (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ twoFoldSingletonBlockKPSet D T f π)).card +
          wL * (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ twoFoldThresholdSet D T f π)).card : ℕ) : ℝ)) :
    HasKPCoverProbFn D T p := by
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  let G2 (π : Equiv.Perm (Fin 9)) := pairBlock9Set D T f π
  let G1 (π : Equiv.Perm (Fin 9)) := twoFoldSingletonBlockKPSet D T f π
  let GT (π : Equiv.Perm (Fin 9)) := twoFoldThresholdSet D T f π
  have hG2_sub : ∀ π, G2 π ⊆ T := by
    intro π
    suffices ∀ t, pairBlock9Union D T f π t ⊆ T from this 4
    intro t; induction t with
    | zero => exact Finset.empty_subset _
    | succ t ih =>
      obtain ⟨B, hEq, hBsub, _⟩ := pairBlock9Union_step_props_local D T f π t
      rw [hEq]; exact Finset.union_subset ih (hBsub.trans (Finset.filter_subset _ T))
  have hG2_kp : ∀ π, D.IsKernelPerfect (G2 π) := by
    intro π
    have hcol_ind : ∀ c : Fin 9, D.IsIndep (T.filter (fun v => c ∈ f v)) := fun c u hu v hv huv =>
      Finset.disjoint_left.mp (hfadj u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv)
        (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    have hlayer_kp : ∀ t < 4, D.IsKernelPerfect (T.filter (fun v => layer9 π f v = t)) := by
      intro t ht4
      let c₁ : Fin 9 := π ⟨2 * t, by omega⟩
      let c₂ : Fin 9 := π ⟨2 * t + 1, by omega⟩
      have hsub : T.filter (fun v => layer9 π f v = t) ⊆
          T.filter (fun v => c₁ ∈ f v) ∪ T.filter (fun v => c₂ ∈ f v) := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvT, hlt⟩
        have hne : (f v).Nonempty := Finset.card_pos.mp (by rw [hf2 v hvT]; omega)
        have hmem := Finset.min'_mem ((f v).image (blk9 π)) (hne.image _)
        rw [show ((f v).image (blk9 π)).min' (hne.image _) = t by simpa [layer9, hne] using hlt] at hmem
        rcases Finset.mem_image.mp hmem with ⟨c, hcf, hdiv⟩
        unfold blk9 at hdiv
        rcases (show (π.symm c).val = 2 * t ∨ (π.symm c).val = 2 * t + 1 by omega) with h0 | h1
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvT, ?_⟩)
          have : c = c₁ := by have hs : π.symm c = ⟨2 * t, by omega⟩ := Fin.ext h0; dsimp only [c₁]; rw [← hs, Equiv.apply_symm_apply]
          exact this ▸ hcf
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, ?_⟩)
          have : c = c₂ := by have hs : π.symm c = ⟨2 * t + 1, by omega⟩ := Fin.ext h1; dsimp only [c₂]; rw [← hs, Equiv.apply_symm_apply]
          exact this ▸ hcf
      exact fun U hU => TotalBipartite.isKernelPerfect_of_bipartite D (hcol_ind c₁) (hcol_ind c₂) U (hU.trans hsub)
    suffices ∀ t ≤ 4, D.IsKernelPerfect (pairBlock9Union D T f π t) from this 4 le_rfl
    intro t ht; induction t with
    | zero =>
      intro U hU; simp only [pairBlock9Union] at hU; rw [Finset.subset_empty.mp hU]
      exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
    | succ t ih =>
      obtain ⟨B, hEq, hBsub, hBno⟩ := pairBlock9Union_step_props_local D T f π t
      rw [hEq]
      exact TotalBipartite.isKernelPerfect_union_of_no_arcs_into D (ih (by omega))
        (fun U hU => hlayer_kp t (by omega) U (hU.trans hBsub)) hBno
  have hG2_mem : ∀ π, G2 π ∈ KP := fun π =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hG2_sub π), hG2_kp π⟩
  have hG1_mem : ∀ π, G1 π ∈ KP := fun π =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (twoFoldSingletonBlockUnion_subset D T f π 5),
      isKernelPerfect_twoFoldSingletonBlockKPSet D T hfadj π⟩
  have hGT_mem : ∀ π, GT π ∈ KP := fun π =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (twoFoldThresholdSet_subset D T f π),
      isKernelPerfect_twoFoldThresholdSet D T (fun v hv => Finset.card_pos.mp (by rw [hf2 v hv]; omega)) hfadj π⟩
  have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin 9))).card = 362880 := by
    rw [Finset.card_univ, card_perm_fin9]
  let den : ℝ := (((w2 + w1 + wL) * 362880 : ℕ) : ℝ)
  have hden_pos : 0 < den := by
    dsimp only [den]; exact_mod_cast Nat.mul_pos hWpos (by omega)
  let μ : Finset V → ℝ := fun K =>
    ((w2 * (Finset.univ.filter (fun π => G2 π = K)).card +
      w1 * (Finset.univ.filter (fun π => G1 π = K)).card +
      wL * (Finset.univ.filter (fun π => GT π = K)).card : ℕ) : ℝ) / den
  have hsum_gen : ∀ (G : Equiv.Perm (Fin 9) → Finset V), (∀ π, G π ∈ KP) →
      ∑ K ∈ KP, (Finset.univ.filter (fun π => G π = K)).card = 362880 := fun G hG => by
    rw [← Finset.card_biUnion (fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    have hbi : KP.biUnion (fun K => Finset.univ.filter (fun π => G π = K)) = Finset.univ := by
      ext π; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨G π, hG π, rfl⟩
    rw [hbi, hcard_perm]
  have hμ_prob : HoleRotation.Digraph.IsProbDist KP μ := by
    refine ⟨fun K _ => div_nonneg (Nat.cast_nonneg _) hden_pos.le, fun K hK => ?_, ?_⟩
    · have h1 : Finset.univ.filter (fun π => G2 π = K) = ∅ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro rfl; exact hK (hG2_mem π)
      have h2 : Finset.univ.filter (fun π => G1 π = K) = ∅ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro rfl; exact hK (hG1_mem π)
      have h3 : Finset.univ.filter (fun π => GT π = K) = ∅ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro rfl; exact hK (hGT_mem π)
      simp [μ, h1, h2, h3]
    · have hnat : ∑ K ∈ KP, (w2 * (Finset.univ.filter (fun π => G2 π = K)).card +
          w1 * (Finset.univ.filter (fun π => G1 π = K)).card +
          wL * (Finset.univ.filter (fun π => GT π = K)).card) = (w2 + w1 + wL) * 362880 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
          hsum_gen G2 hG2_mem, hsum_gen G1 hG1_mem, hsum_gen GT hGT_mem]
        ring
      dsimp only [μ]; rw [← Finset.sum_div, ← Nat.cast_sum, hnat, div_self hden_pos.ne']
  refine ⟨μ, hμ_prob, fun v hvT => ?_⟩
  have hev_gen : ∀ (G : Equiv.Perm (Fin 9) → Finset V), (∀ π, G π ∈ KP) →
      ∑ K ∈ KP.filter (fun K => v ∈ K), (Finset.univ.filter (fun π => G π = K)).card =
        (Finset.univ.filter (fun π => v ∈ G π)).card := fun G hG => by
    rw [← Finset.card_biUnion (fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    congr 1; ext π
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨K, ⟨_, hvK⟩, hGK⟩ => hGK ▸ hvK, fun hvG => ⟨G π, ⟨hG π, hvG⟩, rfl⟩⟩
  have hcov_eq : ∑ K ∈ KP, (if v ∈ K then μ K else 0) =
      ((w2 * (Finset.univ.filter (fun π => v ∈ G2 π)).card +
        w1 * (Finset.univ.filter (fun π => v ∈ G1 π)).card +
        wL * (Finset.univ.filter (fun π => v ∈ GT π)).card : ℕ) : ℝ) / den := by
    rw [← Finset.sum_filter]; dsimp only [μ]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
      hev_gen G2 hG2_mem, hev_gen G1 hG1_mem, hev_gen GT hGT_mem]
  rw [hcov_eq, le_div_iff₀ hden_pos]
  exact hbound v hvT

/-- Helper: exact single-predecessor (`d = 1`) counts for `pairBlock9Set` and `twoFoldThresholdSet`. -/
private lemma twoFold_d1_exact_counts (D : HoleRotation.Digraph V) (T : Finset V)
    {f : V → Finset (Fin 9)}
    (hf2 : ∀ w ∈ T, (f w).card = 2)
    (hfadj : ∀ x ∈ T, ∀ y ∈ T, D.adj x y → Disjoint (f x) (f y))
    {v : V} (hv : v ∈ T) (hd1 : D.inDegOn T v = 1) :
    ∃ h ≤ 5,
      151200 + ((5 - h) * (4 - h) / 2) * w2222 2 + (10 - (5 - h) * (4 - h) / 2) * w2222 0 ≤
        (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ pairBlock9Set D T f π)).card ∧
      302400 - 4 * loss9Single 4 h ≤
        (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ twoFoldThresholdSet D T f π)).card := by
  obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hd1
  have hu₀_mem : u₀ ∈ D.inNbrsOn T v := hu₀_eq ▸ Finset.mem_singleton_self u₀
  have hu₀T : u₀ ∈ T := (D.mem_inNbrsOn.mp hu₀_mem).1
  have hu₀v : D.adj u₀ v := (D.mem_inNbrsOn.mp hu₀_mem).2
  set Sv := twoFoldPaletteOf D T f v
  have hSv_eq : Sv = f v ∪ f u₀ := by
    dsimp only [Sv, twoFoldPaletteOf]; rw [hu₀_eq, Finset.singleton_biUnion]
  have hSv_card : Sv.card = 4 := by
    rw [hSv_eq, Finset.card_union_of_disjoint (hfadj u₀ hu₀T v hv hu₀v).symm, hf2 v hv, hf2 u₀ hu₀T]
  set Out := Finset.univ \ Sv
  have hOut_card : Out.card = 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hSv_card]
  set Ou := twoFoldPaletteOf D T f u₀ \ Sv
  have hOu_sub_Out : Ou ⊆ Out := Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
  set h := Ou.card
  have hh_le5 : h ≤ 5 := (Finset.card_le_card hOu_sub_Out).trans_eq hOut_card
  refine ⟨h, hh_le5, ?_, ?_⟩
  · -- `pairBlock9Set` Block-0 rescue count at `d = 1`:
    have hresc := pairBlock9Set_block0_rescue_count D T hf2 hfadj hv
    have hpart_Out : (Out.powersetCard 2).card = 10 := by
      rw [Finset.card_powersetCard, hOut_card]; decide
    let DisjP := (Out \ Ou).powersetCard 2
    have hDisjP_sub : DisjP ⊆ Out.powersetCard 2 :=
      Finset.powersetCard_mono Finset.sdiff_subset
    have hDisjP_card : DisjP.card = (5 - h) * (4 - h) / 2 := by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hOu_sub_Out, hOut_card]
      have : (5 - h).choose 2 = (5 - h) * (4 - h) / 2 := by
        interval_cases h <;> decide
      exact this
    have hsum_eq : ∑ P ∈ Out.powersetCard 2,
        w2222 (((D.inNbrsOn T v).filter (fun u => Disjoint P (twoFoldPaletteOf D T f u \ Sv))).biUnion f).card =
        ((5 - h) * (4 - h) / 2) * w2222 2 + (10 - (5 - h) * (4 - h) / 2) * w2222 0 := by
      have hval : ∀ P ∈ Out.powersetCard 2,
          w2222 (((D.inNbrsOn T v).filter (fun u => Disjoint P (twoFoldPaletteOf D T f u \ Sv))).biUnion f).card =
          if P ∈ DisjP then w2222 2 else w2222 0 := by
        intro P hP
        have hP_sub : P ⊆ Out := (Finset.mem_powersetCard.mp hP).1
        have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
        have hiff : P ∈ DisjP ↔ Disjoint P Ou := by
          simp only [DisjP, Finset.mem_powersetCard, hP2, and_true, Finset.subset_sdiff, hP_sub, true_and]
        by_cases hd : Disjoint P Ou
        · simp only [hiff.mpr hd, ↓reduceIte]; rw [hu₀_eq]
          have hf_eq : ({u₀} : Finset V).filter (fun u => Disjoint P (twoFoldPaletteOf D T f u \ Sv)) = {u₀} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
            rintro rfl; exact hd
          rw [hf_eq, Finset.singleton_biUnion, hf2 u₀ hu₀T]
        · have hnotP : P ∉ DisjP := fun hm => hd (hiff.mp hm)
          simp only [hnotP, ↓reduceIte]; rw [hu₀_eq]
          have hf_eq : ({u₀} : Finset V).filter (fun u => Disjoint P (twoFoldPaletteOf D T f u \ Sv)) = ∅ := by
            ext u; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
            rintro rfl; exact hd
          rw [hf_eq, Finset.biUnion_empty, Finset.card_empty]
      rw [Finset.sum_congr rfl hval, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul]
      have hf1 : (Out.powersetCard 2).filter (fun P => P ∈ DisjP) = DisjP := by
        ext P; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hm => hDisjP_sub hm
      have hf2' : ((Out.powersetCard 2).filter (fun P => P ∉ DisjP)).card = 10 - (5 - h) * (4 - h) / 2 := by
        have h1 := Finset.card_filter_add_card_filter_not (s := Out.powersetCard 2) (p := fun P => P ∈ DisjP)
        rw [hf1, hDisjP_card, hpart_Out] at h1; omega
      rw [hf1, hDisjP_card, hf2']
    dsimp only at hresc; rw [hsum_eq] at hresc
    omega
  · -- `twoFoldThresholdSet` exact single-owner count at `d = 1`:
    have hdisj_pred : ∀ u₁ ∈ D.inNbrsOn T v, ∀ u₂ ∈ D.inNbrsOn T v, u₁ ≠ u₂ → Disjoint (f u₁) (f u₂) := by
      intro u₁ h1 u₂ h2 hne
      rw [hu₀_eq, Finset.mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hne
    have hcnt := twoFoldThresholdSet_disjointPred_count D T hf2 hfadj hv hdisj_pred
    have hcand := twoFoldThreshold_cand_count D T hf2 hv
    change Sv.card * (Sv.card - 1) * _ = _ at hcand
    rw [hSv_card] at hcand
    have hcand_eq : (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
        twoFoldMinRank π f v ≤ twoFoldThreshold D T f π v)).card = 302400 := by omega
    have hkill_each : ∀ a ∈ f u₀, ∀ b ∈ f v,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
          IsFirstTwoIn9 π Sv a b ∧ ¬ IsFirstTwoIn9 π (Sv ∪ Ou) a b ∧
          ¬ (∃ x ∈ Ou, ∃ y ∈ Ou, x ≠ y ∧ IsFirstTwoIn9 π (Sv ∪ Ou) x y))).card = loss9Single 4 h := by
      intro a ha b hb
      have hls4 : ∀ k ≤ 5, (4 + k) * (4 + k - 1) * 4 * (4 - 1) * loss9Single 4 k =
          ((4 + k) * (4 + k - 1) - 4 * (4 - 1) - k * (k - 1)) * 362880 := by
        intro k hk5; interval_cases k <;> decide
      have hk := card_singleOwner_kill_eq D T hf2 hfadj hu₀T hv hu₀v ha hb
      change (Sv.card + Ou.card) * (Sv.card + Ou.card - 1) * Sv.card * (Sv.card - 1) * _ = _ at hk
      rw [hSv_card] at hk
      have hmul := hk.trans (hls4 h hh_le5).symm
      exact Nat.eq_of_mul_eq_mul_left
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) hmul
    dsimp only at hcnt; rw [hu₀_eq, Finset.sum_singleton] at hcnt
    have hsum_k : ∑ a ∈ f u₀, ∑ b ∈ f v,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
          IsFirstTwoIn9 π Sv a b ∧ ¬ IsFirstTwoIn9 π (Sv ∪ Ou) a b ∧
          ¬ (∃ x ∈ Ou, ∃ y ∈ Ou, x ≠ y ∧ IsFirstTwoIn9 π (Sv ∪ Ou) x y))).card = 4 * loss9Single 4 h := by
      calc ∑ a ∈ f u₀, ∑ b ∈ f v, _
          = ∑ a ∈ f u₀, ∑ _b ∈ f v, loss9Single 4 h :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hkill_each a ha b hb
        _ = 4 * loss9Single 4 h := by
            simp [Finset.sum_const, smul_eq_mul, hf2 u₀ hu₀T, hf2 v hv]; ring
    rw [hcnt, hcand_eq, hsum_k]

/-- Helper: exact `d = 2, s = 6` (disjoint predecessor pairs) counts mapped onto `Fin 8 × Fin 8` bitmasks. -/
private lemma twoFold_d2_s6_exact_counts (D : HoleRotation.Digraph V) (T : Finset V)
    {f : V → Finset (Fin 9)}
    (hf2 : ∀ w ∈ T, (f w).card = 2)
    (hfadj : ∀ x ∈ T, ∀ y ∈ T, D.adj x y → Disjoint (f x) (f y))
    {v : V} (hv : v ∈ T) (hd2 : D.inDegOn T v = 2)
    (hs6 : (twoFoldPaletteOf D T f v).card = 6) :
    ∃ m0 < 8, ∃ m1 < 8,
      let pairAlive (mask : ℕ) : ℕ :=
        (if (m0 &&& mask) == 0 then 2 else 0) + (if (m1 &&& mask) == 0 then 2 else 0)
      let singAlive (bit : ℕ) : ℕ :=
        (if (m0 &&& bit) == 0 then 2 else 0) + (if (m1 &&& bit) == 0 then 2 else 0)
      151200 + w2222 (pairAlive 3) + w2222 (pairAlive 5) + w2222 (pairAlive 6) ≤
        (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ pairBlock9Set D T f π)).card ∧
      80640 + w12222 (singAlive 1) + w12222 (singAlive 2) + w12222 (singAlive 4) ≤
        (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ twoFoldSingletonBlockKPSet D T f π)).card ∧
      217728 - 4 * loss9Single 6 (pop3 m0) - 4 * loss9Single 6 (pop3 m1) ≤
        (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ twoFoldThresholdSet D T f π)).card := by
  obtain ⟨u₀, u₁, hu01, hpair_eq⟩ := Finset.card_eq_two.mp hd2
  have hu₀_mem : u₀ ∈ D.inNbrsOn T v := hpair_eq ▸ Finset.mem_insert_self u₀ {u₁}
  have hu₁_mem : u₁ ∈ D.inNbrsOn T v := hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
  have hu₀T : u₀ ∈ T := (D.mem_inNbrsOn.mp hu₀_mem).1
  have hu₁T : u₁ ∈ T := (D.mem_inNbrsOn.mp hu₁_mem).1
  have hu₀v : D.adj u₀ v := (D.mem_inNbrsOn.mp hu₀_mem).2
  have hu₁v : D.adj u₁ v := (D.mem_inNbrsOn.mp hu₁_mem).2
  set Sv := twoFoldPaletteOf D T f v
  have hSv_eq : Sv = f v ∪ (f u₀ ∪ f u₁) := by
    dsimp only [Sv, twoFoldPaletteOf]; rw [hpair_eq, Finset.biUnion_insert, Finset.singleton_biUnion]
  have hd_vu01 : Disjoint (f v) (f u₀ ∪ f u₁) :=
    Finset.disjoint_union_right.mpr ⟨(hfadj u₀ hu₀T v hv hu₀v).symm, (hfadj u₁ hu₁T v hv hu₁v).symm⟩
  have hdisj_u01 : Disjoint (f u₀) (f u₁) := by
    have hcard_u : (f u₀ ∪ f u₁).card = 4 := by
      have := hSv_eq ▸ hs6
      rw [Finset.card_union_of_disjoint hd_vu01, hf2 v hv] at this; omega
    have hi := Finset.card_union_add_card_inter (f u₀) (f u₁)
    rw [hcard_u, hf2 u₀ hu₀T, hf2 u₁ hu₁T] at hi
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
  set Out := Finset.univ \ Sv
  have hOut_card : Out.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hs6]
  obtain ⟨c0, c1, c2, hc01, hc02, hc12, hOut_eq⟩ := Finset.card_eq_three.mp hOut_card
  set O0 := twoFoldPaletteOf D T f u₀ \ Sv
  set O1 := twoFoldPaletteOf D T f u₁ \ Sv
  have hO0_sub : O0 ⊆ Out := Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
  have hO1_sub : O1 ⊆ Out := Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
  let bit (O : Finset (Fin 9)) (c : Fin 9) (w : ℕ) : ℕ := if c ∈ O then w else 0
  let m0 : ℕ := bit O0 c0 1 + bit O0 c1 2 + bit O0 c2 4
  let m1 : ℕ := bit O1 c0 1 + bit O1 c1 2 + bit O1 c2 4
  have hm0_lt : m0 < 8 := by dsimp only [m0, bit]; split_ifs <;> omega
  have hm1_lt : m1 < 8 := by dsimp only [m1, bit]; split_ifs <;> omega
  have hpop : ∀ (O : Finset (Fin 9)), O ⊆ Out →
      pop3 (bit O c0 1 + bit O c1 2 + bit O c2 4) = O.card := by
    intro O hO
    have hO_eq : O = (if c0 ∈ O then {c0} else ∅) ∪ (if c1 ∈ O then {c1} else ∅) ∪ (if c2 ∈ O then {c2} else ∅) := by
      ext x; constructor
      · intro hx
        have hxOut : x ∈ ({c0, c1, c2} : Finset (Fin 9)) := hOut_eq ▸ hO hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxOut
        rcases hxOut with rfl | rfl | rfl
        · simp [hx]
        · simp [hx]
        · simp [hx]
      · intro hx; simp only [Finset.mem_union] at hx
        rcases hx with (h1 | h2) | h3
        · split_ifs at h1 with h; · rw [Finset.mem_singleton.mp h1]; exact h
          · exact False.elim (Finset.notMem_empty _ h1)
        · split_ifs at h2 with h; · rw [Finset.mem_singleton.mp h2]; exact h
          · exact False.elim (Finset.notMem_empty _ h2)
        · split_ifs at h3 with h; · rw [Finset.mem_singleton.mp h3]; exact h
          · exact False.elim (Finset.notMem_empty _ h3)
    have hcard_O : O.card = (if c0 ∈ O then 1 else 0) + (if c1 ∈ O then 1 else 0) + (if c2 ∈ O then 1 else 0) := by
      conv_lhs => rw [hO_eq]
      have hd1 : Disjoint (if c0 ∈ O then ({c0} : Finset (Fin 9)) else ∅)
          (if c1 ∈ O then {c1} else ∅) := by split_ifs <;> simp [hc01]
      have hd2 : Disjoint ((if c0 ∈ O then ({c0} : Finset (Fin 9)) else ∅) ∪
          (if c1 ∈ O then {c1} else ∅)) (if c2 ∈ O then {c2} else ∅) := by
        split_ifs <;> simp [hc02, hc12, hc02.symm, hc12.symm]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      split_ifs <;> simp
    rw [hcard_O]; unfold pop3; dsimp only [bit]; split_ifs <;> decide
  have hbit_disj_sing : ∀ (O : Finset (Fin 9)),
      ((bit O c0 1 + bit O c1 2 + bit O c2 4) &&& 1 == 0) = decide (c0 ∉ O) ∧
      ((bit O c0 1 + bit O c1 2 + bit O c2 4) &&& 2 == 0) = decide (c1 ∉ O) ∧
      ((bit O c0 1 + bit O c1 2 + bit O c2 4) &&& 4 == 0) = decide (c2 ∉ O) := by
    intro O; by_cases h0 : c0 ∈ O <;> by_cases h1 : c1 ∈ O <;> by_cases h2 : c2 ∈ O <;>
      simp [bit, h0, h1, h2]
  have hbit_disj_pair : ∀ (O : Finset (Fin 9)),
      ((bit O c0 1 + bit O c1 2 + bit O c2 4) &&& 3 == 0) = decide (Disjoint ({c0, c1} : Finset (Fin 9)) O) ∧
      ((bit O c0 1 + bit O c1 2 + bit O c2 4) &&& 5 == 0) = decide (Disjoint ({c0, c2} : Finset (Fin 9)) O) ∧
      ((bit O c0 1 + bit O c1 2 + bit O c2 4) &&& 6 == 0) = decide (Disjoint ({c1, c2} : Finset (Fin 9)) O) := by
    intro O
    by_cases h0 : c0 ∈ O <;> by_cases h1 : c1 ∈ O <;> by_cases h2 : c2 ∈ O <;>
      simp [bit, h0, h1, h2]
  have hbal_card : ∀ (p0 p1 : Prop) [Decidable p0] [Decidable p1],
      (((D.inNbrsOn T v).filter (fun u => if u = u₀ then p0 else p1)).biUnion f).card =
      (if p0 then 2 else 0) + (if p1 then 2 else 0) := by
    intro p0 p1 _ _
    rw [hpair_eq]
    by_cases h0 : p0 <;> by_cases h1 : p1
    · have hf_eq : ({u₀, u₁} : Finset V).filter (fun u => if u = u₀ then p0 else p1) = {u₀, u₁} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro (rfl | rfl) <;> simp [h0, h1, hu01.symm]
      rw [hf_eq, Finset.biUnion_insert, Finset.singleton_biUnion,
        Finset.card_union_of_disjoint hdisj_u01, hf2 u₀ hu₀T, hf2 u₁ hu₁T]
      simp [h0, h1]
    · have hf_eq : ({u₀, u₁} : Finset V).filter (fun u => if u = u₀ then p0 else p1) = {u₀} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hp⟩; · rfl
          · simp [hu01.symm, h1] at hp
        · rintro rfl; exact ⟨Or.inl rfl, by simp [h0]⟩
      rw [hf_eq, Finset.singleton_biUnion, hf2 u₀ hu₀T]; simp [h0, h1]
    · have hf_eq : ({u₀, u₁} : Finset V).filter (fun u => if u = u₀ then p0 else p1) = {u₁} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hp⟩; · simp [h0] at hp
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, by simp [hu01.symm, h1]⟩
      rw [hf_eq, Finset.singleton_biUnion, hf2 u₁ hu₁T]; simp [h0, h1]
    · have hf_eq : ({u₀, u₁} : Finset V).filter (fun u => if u = u₀ then p0 else p1) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hp⟩ <;> simp [h0, h1, hu01.symm] at hp
      rw [hf_eq, Finset.biUnion_empty, Finset.card_empty]; simp [h0, h1]
  refine ⟨m0, hm0_lt, m1, hm1_lt, ?_, ?_, ?_⟩
  · -- `pairBlock9Set`:
    have hresc := pairBlock9Set_block0_rescue_count D T hf2 hfadj hv
    have hpow2 : Out.powersetCard 2 = {{c0, c1}, {c0, c2}, {c1, c2}} := by
      ext P; simp only [Finset.mem_powersetCard, hOut_eq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hPsub, hP2⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
        have hx := hPsub (Finset.mem_insert_self x {y})
        have hy := hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Finset.pair_comm x y)
        · exact absurd rfl hxy
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl (Finset.pair_comm x y))
        · exact Or.inr (Or.inr (Finset.pair_comm x y))
        · exact absurd rfl hxy
      · rintro (rfl | rfl | rfl)
        · exact ⟨fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto, Finset.card_pair hc01⟩
        · exact ⟨fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto, Finset.card_pair hc02⟩
        · exact ⟨fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto, Finset.card_pair hc12⟩
    have hp01_ne_02 : ({c0, c1} : Finset (Fin 9)) ≠ {c0, c2} := fun h => by
      have hm : c1 ∈ ({c0, c2} : Finset (Fin 9)) := h ▸ by simp
      simp [hc01.symm, hc12] at hm
    have hp01_ne_12 : ({c0, c1} : Finset (Fin 9)) ≠ {c1, c2} := fun h => by
      have hm : c0 ∈ ({c1, c2} : Finset (Fin 9)) := h ▸ by simp
      simp [hc01, hc02] at hm
    have hp02_ne_12 : ({c0, c2} : Finset (Fin 9)) ≠ {c1, c2} := fun h => by
      have hm : c0 ∈ ({c1, c2} : Finset (Fin 9)) := h ▸ by simp
      simp [hc01, hc02] at hm
    dsimp only at hresc
    rw [hpow2, Finset.sum_insert (by simp [hp01_ne_02, hp01_ne_12]),
      Finset.sum_insert (by simp [hp02_ne_12]), Finset.sum_singleton] at hresc
    have hfilt_eq : ∀ P : Finset (Fin 9),
        ((D.inNbrsOn T v).filter (fun u => Disjoint P (twoFoldPaletteOf D T f u \ Sv))).biUnion f =
        ((D.inNbrsOn T v).filter (fun u => if u = u₀ then Disjoint P O0 else Disjoint P O1)).biUnion f := by
      intro P; congr 1; ext u; simp only [Finset.mem_filter, hpair_eq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1 | h1, hp⟩
        · subst h1; exact ⟨Or.inl rfl, by simp [hp, O0]⟩
        · subst h1; exact ⟨Or.inr rfl, by simp [hu01.symm, hp, O1]⟩
      · rintro ⟨h1 | h1, hp⟩
        · subst h1; exact ⟨Or.inl rfl, by simpa [O0] using hp⟩
        · subst h1; exact ⟨Or.inr rfl, by simpa [hu01.symm, O1] using hp⟩
    rw [hfilt_eq {c0, c1}, hfilt_eq {c0, c2}, hfilt_eq {c1, c2},
      hbal_card (Disjoint {c0, c1} O0) (Disjoint {c0, c1} O1),
      hbal_card (Disjoint {c0, c2} O0) (Disjoint {c0, c2} O1),
      hbal_card (Disjoint {c1, c2} O0) (Disjoint {c1, c2} O1)] at hresc
    have h0 := hbit_disj_pair O0; have h1 := hbit_disj_pair O1
    dsimp only [m0, m1] at *
    rw [h0.1, h1.1, h0.2.1, h1.2.1, h0.2.2, h1.2.2]
    simp only [decide_eq_true_eq]
    linarith
  · -- `twoFoldSingletonBlockKPSet`:
    have hresc := twoFoldSingletonBlockKPSet_block0_rescue_count D T hf2 hfadj hv
    dsimp only at hresc
    change 80640 + ∑ c₀ ∈ Out,
      w12222 (((D.inNbrsOn T v).filter (fun u => c₀ ∉ twoFoldPaletteOf D T f u \ Sv)).biUnion f).card ≤ _ at hresc
    rw [hOut_eq, Finset.sum_insert (by simp [hc01, hc02]),
      Finset.sum_insert (by simp [hc12]), Finset.sum_singleton] at hresc
    have hfilt_eq : ∀ c : Fin 9,
        ((D.inNbrsOn T v).filter (fun u => c ∉ twoFoldPaletteOf D T f u \ Sv)).biUnion f =
        ((D.inNbrsOn T v).filter (fun u => if u = u₀ then c ∉ O0 else c ∉ O1)).biUnion f := by
      intro c; congr 1; ext u; simp only [Finset.mem_filter, hpair_eq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1 | h1, hp⟩
        · subst h1; exact ⟨Or.inl rfl, by simp [hp, O0]⟩
        · subst h1; exact ⟨Or.inr rfl, by simp [hu01.symm, hp, O1]⟩
      · rintro ⟨h1 | h1, hp⟩
        · subst h1; exact ⟨Or.inl rfl, by simpa [O0] using hp⟩
        · subst h1; exact ⟨Or.inr rfl, by simpa [hu01.symm, O1] using hp⟩
    rw [hfilt_eq c0, hfilt_eq c1, hfilt_eq c2,
      hbal_card (c0 ∉ O0) (c0 ∉ O1), hbal_card (c1 ∉ O0) (c1 ∉ O1), hbal_card (c2 ∉ O0) (c2 ∉ O1)] at hresc
    have h0 := hbit_disj_sing O0; have h1 := hbit_disj_sing O1
    dsimp only [m0, m1] at *
    rw [h0.1, h1.1, h0.2.1, h1.2.1, h0.2.2, h1.2.2]
    simp only [decide_eq_true_eq]
    linarith
  · -- `twoFoldThresholdSet`:
    have hdisj_pred : ∀ x ∈ D.inNbrsOn T v, ∀ y ∈ D.inNbrsOn T v, x ≠ y → Disjoint (f x) (f y) := by
      intro x hx y hy hne
      rw [hpair_eq] at hx hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hne
      · exact hdisj_u01
      · exact hdisj_u01.symm
      · exact absurd rfl hne
    have hcnt := twoFoldThresholdSet_disjointPred_count D T hf2 hfadj hv hdisj_pred
    have hcand := twoFoldThreshold_cand_count D T hf2 hv
    change Sv.card * (Sv.card - 1) * _ = _ at hcand
    rw [hs6] at hcand
    have hcand_eq : (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
        twoFoldMinRank π f v ≤ twoFoldThreshold D T f π v)).card = 217728 := by omega
    have hkill_u : ∀ u ∈ D.inNbrsOn T v,
        ∑ a ∈ f u, ∑ b ∈ f v,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
            IsFirstTwoIn9 π Sv a b ∧
            ¬ IsFirstTwoIn9 π (Sv ∪ (twoFoldPaletteOf D T f u \ Sv)) a b ∧
            ¬ (∃ x ∈ twoFoldPaletteOf D T f u \ Sv, ∃ y ∈ twoFoldPaletteOf D T f u \ Sv,
                x ≠ y ∧ IsFirstTwoIn9 π (Sv ∪ (twoFoldPaletteOf D T f u \ Sv)) x y))).card =
          4 * loss9Single 6 (twoFoldPaletteOf D T f u \ Sv).card := by
      intro u hu
      have huT := (D.mem_inNbrsOn.mp hu).1
      have huv := (D.mem_inNbrsOn.mp hu).2
      have hOu_le3 : (twoFoldPaletteOf D T f u \ Sv).card ≤ 3 :=
        (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl)).trans_eq hOut_card
      have heach : ∀ a ∈ f u, ∀ b ∈ f v,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
            IsFirstTwoIn9 π Sv a b ∧
            ¬ IsFirstTwoIn9 π (Sv ∪ (twoFoldPaletteOf D T f u \ Sv)) a b ∧
            ¬ (∃ x ∈ twoFoldPaletteOf D T f u \ Sv, ∃ y ∈ twoFoldPaletteOf D T f u \ Sv,
                x ≠ y ∧ IsFirstTwoIn9 π (Sv ∪ (twoFoldPaletteOf D T f u \ Sv)) x y))).card =
          loss9Single 6 (twoFoldPaletteOf D T f u \ Sv).card := by
        intro a ha b hb
        have hls6 : ∀ k ≤ 3, (6 + k) * (6 + k - 1) * 6 * (6 - 1) * loss9Single 6 k =
            ((6 + k) * (6 + k - 1) - 6 * (6 - 1) - k * (k - 1)) * 362880 := by
          intro k hk3; interval_cases k <;> decide
        have hk := card_singleOwner_kill_eq D T hf2 hfadj huT hv huv ha hb
        change (Sv.card + (twoFoldPaletteOf D T f u \ Sv).card) *
          (Sv.card + (twoFoldPaletteOf D T f u \ Sv).card - 1) * Sv.card * (Sv.card - 1) * _ = _ at hk
        rw [hs6] at hk
        set h' := (twoFoldPaletteOf D T f u \ Sv).card
        have hmul := hk.trans (hls6 h' hOu_le3).symm
        exact Nat.eq_of_mul_eq_mul_left
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) hmul
      calc ∑ a ∈ f u, ∑ b ∈ f v, _
          = ∑ a ∈ f u, ∑ _b ∈ f v, loss9Single 6 (twoFoldPaletteOf D T f u \ Sv).card :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => heach a ha b hb
        _ = 4 * loss9Single 6 (twoFoldPaletteOf D T f u \ Sv).card := by
            simp [Finset.sum_const, smul_eq_mul, hf2 u huT, hf2 v hv]; ring
    dsimp only at hcnt
    rw [Finset.sum_congr rfl hkill_u, hpair_eq, Finset.sum_insert (by simp [hu01]), Finset.sum_singleton, hcand_eq] at hcnt
    have hm0_eq : pop3 m0 = O0.card := hpop O0 hO0_sub
    have hm1_eq : pop3 m1 = O1.card := hpop O1 hO1_sub
    rw [hm0_eq, hm1_eq]
    dsimp only [O0, O1]
    omega

/-- Trivial unrescued lower bounds for `pairBlock9Set` and `twoFoldSingletonBlockKPSet` by palette size `s`. -/
private lemma twoFold_unrescued_counts_of_palette (D : HoleRotation.Digraph V) (T : Finset V)
    {f : V → Finset (Fin 9)}
    (hf2 : ∀ w ∈ T, (f w).card = 2)
    (hfadj : ∀ x ∈ T, ∀ y ∈ T, D.adj x y → Disjoint (f x) (f y))
    {v : V} (hv : v ∈ T) :
    let s := (twoFoldPaletteOf D T f v).card
    (s = 2 →
      362880 ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ pairBlock9Set D T f π)).card ∧
      362880 ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ twoFoldSingletonBlockKPSet D T f π)).card) ∧
    (s = 4 →
      214080 ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ pairBlock9Set D T f π)).card ∧
      202560 ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ twoFoldSingletonBlockKPSet D T f π)).card) ∧
    (s = 5 →
      184896 ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ pairBlock9Set D T f π)).card ∧
      165888 ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ twoFoldSingletonBlockKPSet D T f π)).card) ∧
    151200 ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ pairBlock9Set D T f π)).card := by
  intro s
  set Sv := twoFoldPaletteOf D T f v
  set Out := Finset.univ \ Sv
  have hOut_card : Out.card = 9 - s := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hP2 := pairBlock9Set_block0_rescue_count D T hf2 hfadj hv
  have hP1 := twoFoldSingletonBlockKPSet_block0_rescue_count D T hf2 hfadj hv
  dsimp only at hP2 hP1
  change 151200 + ∑ P ∈ Out.powersetCard 2,
      w2222 (((D.inNbrsOn T v).filter (fun u => Disjoint P (twoFoldPaletteOf D T f u \ Sv))).biUnion f).card ≤ _ at hP2
  change 80640 + ∑ c₀ ∈ Out,
      w12222 (((D.inNbrsOn T v).filter (fun u => c₀ ∉ twoFoldPaletteOf D T f u \ Sv)).biUnion f).card ≤ _ at hP1
  have hBal_le : ∀ (S : Finset V), S ⊆ D.inNbrsOn T v → (S.biUnion f).card ≤ s - 2 := by
    intro S hS
    have hsub : S.biUnion f ⊆ Sv \ f v := fun c hc => by
      rcases Finset.mem_biUnion.mp hc with ⟨u, hu, hcu⟩
      have hu' := D.mem_inNbrsOn.mp (hS hu)
      exact Finset.mem_sdiff.mpr ⟨pred_f_subset_twoFoldPaletteOf D T f hu'.1 hu'.2 hcu,
        fun hcv => Finset.disjoint_left.mp (hfadj u hu'.1 v hv hu'.2) hcu hcv⟩
    exact (Finset.card_le_card hsub).trans (by
      rw [Finset.card_sdiff_of_subset (f_subset_twoFoldPaletteOf D T f v), hf2 v hv])
  have hw2_anti : ∀ a b, a ≤ b → b ≤ 4 → w2222 b ≤ w2222 a := by
    intro a b hab hb4; have ha4 : a ≤ 4 := hab.trans hb4
    interval_cases a <;> interval_cases b <;> first | omega | decide
  have hw1_anti : ∀ a b, a ≤ b → b ≤ 4 → w12222 b ≤ w12222 a := by
    intro a b hab hb4; have ha4 : a ≤ 4 := hab.trans hb4
    interval_cases a <;> interval_cases b <;> first | omega | decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs2
    have hOut7 : Out.card = 7 := by omega
    have hpow21 : (Out.powersetCard 2).card = 21 := by rw [Finset.card_powersetCard, hOut7]; decide
    have hsum2 : 21 * w2222 0 ≤ ∑ P ∈ Out.powersetCard 2,
        w2222 (((D.inNbrsOn T v).filter (fun u => Disjoint P (twoFoldPaletteOf D T f u \ Sv))).biUnion f).card := by
      calc 21 * w2222 0 = ∑ _P ∈ Out.powersetCard 2, w2222 0 := by rw [Finset.sum_const, hpow21, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun P _ => by
          have hle := hBal_le ((D.inNbrsOn T v).filter (fun u => Disjoint P (twoFoldPaletteOf D T f u \ Sv)))
            (Finset.filter_subset _ _)
          have h0 : (((D.inNbrsOn T v).filter (fun u => Disjoint P (twoFoldPaletteOf D T f u \ Sv))).biUnion f).card = 0 := by omega
          rw [h0]
    have hsum1 : 7 * w12222 0 ≤ ∑ c₀ ∈ Out,
        w12222 (((D.inNbrsOn T v).filter (fun u => c₀ ∉ twoFoldPaletteOf D T f u \ Sv)).biUnion f).card := by
      calc 7 * w12222 0 = ∑ _c ∈ Out, w12222 0 := by rw [Finset.sum_const, hOut7, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun c _ => by
          have hle := hBal_le ((D.inNbrsOn T v).filter (fun u => c ∉ twoFoldPaletteOf D T f u \ Sv))
            (Finset.filter_subset _ _)
          have h0 : (((D.inNbrsOn T v).filter (fun u => c ∉ twoFoldPaletteOf D T f u \ Sv)).biUnion f).card = 0 := by omega
          rw [h0]
    have hv2 : w2222 0 = 10080 := by decide
    have hv1 : w12222 0 = 40320 := by decide
    omega
  · intro hs4
    have hOut5 : Out.card = 5 := by omega
    have hpow10 : (Out.powersetCard 2).card = 10 := by rw [Finset.card_powersetCard, hOut5]; decide
    have hsum2 : 10 * w2222 2 ≤ ∑ P ∈ Out.powersetCard 2,
        w2222 (((D.inNbrsOn T v).filter (fun u => Disjoint P (twoFoldPaletteOf D T f u \ Sv))).biUnion f).card := by
      calc 10 * w2222 2 = ∑ _P ∈ Out.powersetCard 2, w2222 2 := by rw [Finset.sum_const, hpow10, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun P _ => hw2_anti _ 2 (by
          have hle := hBal_le ((D.inNbrsOn T v).filter (fun u => Disjoint P (twoFoldPaletteOf D T f u \ Sv)))
            (Finset.filter_subset _ _); omega) (by omega)
    have hsum1 : 5 * w12222 2 ≤ ∑ c₀ ∈ Out,
        w12222 (((D.inNbrsOn T v).filter (fun u => c₀ ∉ twoFoldPaletteOf D T f u \ Sv)).biUnion f).card := by
      calc 5 * w12222 2 = ∑ _c ∈ Out, w12222 2 := by rw [Finset.sum_const, hOut5, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun c _ => hw1_anti _ 2 (by
          have hle := hBal_le ((D.inNbrsOn T v).filter (fun u => c ∉ twoFoldPaletteOf D T f u \ Sv))
            (Finset.filter_subset _ _); omega) (by omega)
    have hv2 : w2222 2 = 6288 := by decide
    have hv1 : w12222 2 = 24384 := by decide
    omega
  · intro hs5
    have hOut4 : Out.card = 4 := by omega
    have hpow6 : (Out.powersetCard 2).card = 6 := by rw [Finset.card_powersetCard, hOut4]; decide
    have hsum2 : 6 * w2222 3 ≤ ∑ P ∈ Out.powersetCard 2,
        w2222 (((D.inNbrsOn T v).filter (fun u => Disjoint P (twoFoldPaletteOf D T f u \ Sv))).biUnion f).card := by
      calc 6 * w2222 3 = ∑ _P ∈ Out.powersetCard 2, w2222 3 := by rw [Finset.sum_const, hpow6, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun P _ => hw2_anti _ 3 (by
          have hle := hBal_le ((D.inNbrsOn T v).filter (fun u => Disjoint P (twoFoldPaletteOf D T f u \ Sv)))
            (Finset.filter_subset _ _); omega) (by omega)
    have hsum1 : 4 * w12222 3 ≤ ∑ c₀ ∈ Out,
        w12222 (((D.inNbrsOn T v).filter (fun u => c₀ ∉ twoFoldPaletteOf D T f u \ Sv)).biUnion f).card := by
      calc 4 * w12222 3 = ∑ _c ∈ Out, w12222 3 := by rw [Finset.sum_const, hOut4, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun c _ => hw1_anti _ 3 (by
          have hle := hBal_le ((D.inNbrsOn T v).filter (fun u => c ∉ twoFoldPaletteOf D T f u \ Sv))
            (Finset.filter_subset _ _); omega) (by omega)
    have hv2 : w2222 3 = 5616 := by decide
    have hv1 : w12222 3 = 21312 := by decide
    omega
  · omega

/-- **Rescued 3-Law 2-Fold 9-Color KP Cover at `Δ⁻(D[T]) ≤ 2` (`γ_KP ≥ 6119 / 12475`):**
Mixing `(9960 / 17465) P_{2,2,2,2} + (948 / 17465) P_{1,2,2,2,2} + (6557 / 17465) L₉` achieves
uniform KP cover marginal `6119 / 12475` on any 2-fold 9-colored subdigraph `D[T]` with `Δ⁻(D[T]) ≤ 2`. -/
theorem twoFoldNine_rescued_3law_kp [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9))
    (hf2 : ∀ v ∈ T, (f v).card = 2)
    (hfadj : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → Disjoint (f u) (f v))
    (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ 2) :
    HasKPCoverProb D T (6119 / 12475 : ℝ) := by
  refine hasKPCoverProbFn_of_three_twoFold_laws D T f hf2 hfadj 9960 948 6557 (by omega) _ fun v hv => ?_
  set N2 := (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ pairBlock9Set D T f π)).card
  set N1 := (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ twoFoldSingletonBlockKPSet D T f π)).card
  set NL := (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ twoFoldThresholdSet D T f π)).card
  set Sv := twoFoldPaletteOf D T f v
  have hdv : D.inDegOn T v ≤ 2 := hΔ v hv
  have hSv_le : Sv.card ≤ 2 + 2 * D.inDegOn T v := by
    calc Sv.card ≤ (f v).card + ((D.inNbrsOn T v).biUnion f).card := Finset.card_union_le _ _
      _ ≤ 2 + ∑ u ∈ D.inNbrsOn T v, (f u).card := Nat.add_le_add (le_of_eq (hf2 v hv)) Finset.card_biUnion_le
      _ = 2 + ∑ _u ∈ D.inNbrsOn T v, 2 := by rw [Finset.sum_congr rfl fun u hu => hf2 u (D.mem_inNbrsOn.mp hu).1]
      _ = 2 + 2 * D.inDegOn T v := by rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
  have hSv_ge2 : 2 ≤ Sv.card := (hf2 v hv) ▸ Finset.card_le_card (f_subset_twoFoldPaletteOf D T f v)
  have hSv_ge4 : 1 ≤ D.inDegOn T v → 4 ≤ Sv.card := fun hpos => by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have huT := (D.mem_inNbrsOn.mp hu).1; have huv := (D.mem_inNbrsOn.mp hu).2
    have hsub : f v ∪ f u ⊆ Sv := Finset.union_subset (f_subset_twoFoldPaletteOf D T f v)
      (pred_f_subset_twoFoldPaletteOf D T f huT huv)
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (hfadj u huT v hv huv).symm, hf2 v hv, hf2 u huT] at h4; exact h4
  have hunr := twoFold_unrescued_counts_of_palette D T hf2 hfadj hv
  have hL_fl := twoFoldThresholdSet_palette_floor D T hf2 hfadj hv
  -- Goal reduces to: `7 * 6119 * 362880 ≤ 5 * (9960 * N2 + 948 * N1 + 6557 * NL)`.
  suffices hnat : 7 * 6119 * 362880 ≤ 5 * (9960 * N2 + 948 * N1 + 6557 * NL) by
    have hr : ((7 * 6119 * 362880 : ℕ) : ℝ) ≤ ((5 * (9960 * N2 + 948 * N1 + 6557 * NL) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hr ⊢; linarith
  rcases (show D.inDegOn T v = 0 ∨ D.inDegOn T v = 1 ∨ D.inDegOn T v = 2 by omega) with hd0 | hd1 | hd2
  · have hs2 : Sv.card = 2 := by omega
    obtain ⟨h2, h1⟩ := hunr.1 hs2
    dsimp only at hL_fl; rw [hs2] at hL_fl; simp only [phi9Floor] at hL_fl
    have hL : 362880 ≤ NL := by
      have : (362880 : ℝ) ≤ (NL : ℝ) := by linarith
      exact_mod_cast this
    omega
  · have hs4 : Sv.card = 4 := by have := hSv_ge4 (by omega); omega
    obtain ⟨h2, h1⟩ := hunr.2.1 hs4
    dsimp only at hL_fl; rw [hs4] at hL_fl; simp only [phi9Floor] at hL_fl
    have hL : 201600 ≤ NL := by
      have : (201600 : ℝ) ≤ (NL : ℝ) := by linarith
      exact_mod_cast this
    omega
  · have hs456 : Sv.card = 4 ∨ Sv.card = 5 ∨ Sv.card = 6 := by have := hSv_ge4 (by omega); omega
    rcases hs456 with hs4 | hs5 | hs6
    · obtain ⟨h2, h1⟩ := hunr.2.1 hs4
      dsimp only at hL_fl; rw [hs4] at hL_fl; simp only [phi9Floor] at hL_fl
      have hL : 201600 ≤ NL := by
        have : (201600 : ℝ) ≤ (NL : ℝ) := by linarith
        exact_mod_cast this
      omega
    · obtain ⟨h2, h1⟩ := hunr.2.2.1 hs5
      dsimp only at hL_fl; rw [hs5] at hL_fl; simp only [phi9Floor] at hL_fl
      have hL : 175392 ≤ NL := by
        have : (175392 : ℝ) ≤ (NL : ℝ) := by linarith
        exact_mod_cast this
      omega
    · obtain ⟨m0, hm0, m1, hm1, h2, h1, hL⟩ := twoFold_d2_s6_exact_counts D T hf2 hfadj hv hd2 hs6
      have hcert := List.all_eq_true.mp (List.all_eq_true.mp twoFoldD2S6Cert_ok m0 (List.mem_range.mpr hm0))
        m1 (List.mem_range.mpr hm1)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
      have h3 := hcert.1
      dsimp only at h2 h1 hL h3
      omega

/-- **Rescued 2-Law 2-Fold 9-Color KP Cover at `Δ⁻(D[T]) ≤ 1` (`γ_KP ≥ 2269 / 3438`):**
Mixing `(112 / 191) P_{2,2,2,2} + (79 / 191) L₉` achieves `2269 / 3438` whenever `Δ⁻(D[T]) ≤ 1`. -/
theorem twoFoldNine_rescued_d1_kp [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9))
    (hf2 : ∀ v ∈ T, (f v).card = 2)
    (hfadj : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → Disjoint (f u) (f v))
    (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ 1) :
    HasKPCoverProb D T (2269 / 3438 : ℝ) := by
  refine hasKPCoverProbFn_of_three_twoFold_laws D T f hf2 hfadj 112 0 79 (by omega) _ fun v hv => ?_
  set N2 := (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ pairBlock9Set D T f π)).card
  set NL := (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ twoFoldThresholdSet D T f π)).card
  set Sv := twoFoldPaletteOf D T f v
  have hdv : D.inDegOn T v ≤ 1 := hΔ v hv
  suffices hnat : 2269 * 20160 ≤ 112 * N2 + 79 * NL by
    have hr : ((2269 * 20160 : ℕ) : ℝ) ≤ ((112 * N2 + 79 * NL : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hr ⊢; linarith
  rcases (show D.inDegOn T v = 0 ∨ D.inDegOn T v = 1 by omega) with hd0 | hd1
  · have hSv_le : Sv.card ≤ 2 := by
      have h0 : D.inNbrsOn T v = ∅ := Finset.card_eq_zero.mp hd0
      dsimp only [Sv, twoFoldPaletteOf]; rw [h0, Finset.biUnion_empty, Finset.union_empty, hf2 v hv]
    have hs2 : Sv.card = 2 := le_antisymm hSv_le ((hf2 v hv) ▸ Finset.card_le_card (f_subset_twoFoldPaletteOf D T f v))
    have h2 := (twoFold_unrescued_counts_of_palette D T hf2 hfadj hv).1 hs2 |>.1
    have hL_fl := twoFoldThresholdSet_palette_floor D T hf2 hfadj hv
    dsimp only at hL_fl; rw [hs2] at hL_fl; simp only [phi9Floor] at hL_fl
    have hL : 362880 ≤ NL := by
      have : (362880 : ℝ) ≤ (NL : ℝ) := by linarith
      exact_mod_cast this
    omega
  · obtain ⟨h, hh5, h2, hL⟩ := twoFold_d1_exact_counts D T hf2 hfadj hv hd1
    have hcert := List.all_eq_true.mp twoFoldD1Cert_ok h (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    have hc := hcert.1
    omega

/-- **Unified All-Degree Zero-4CT 2-Fold 9-Color KP Law `μ₂₄₇` (`(168/247) P_{2,2,2,2} + (79/247) L₉`):**
Simultaneously achieves `pMu247 = (1, 4843/7410, 1813/3705, 5/12)` across ALL internal indegrees
`d ∈ ℕ` (unbounded `Δ⁻`!) with global convex lower tangent `4703/7410 - (359/4940) * d`. -/
theorem twoFoldNine_mu247_kp [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9))
    (hf2 : ∀ v ∈ T, (f v).card = 2)
    (hfadj : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → Disjoint (f u) (f v)) :
    HasKPCoverProbFn D T (fun v => pMu247 (D.inDegOn T v)) ∧
    (∀ d : ℕ, (4703 / 7410 : ℝ) - (359 / 4940 : ℝ) * (d : ℝ) ≤ pMu247 d) := by
  refine ⟨?_, pMu247_ge_affine⟩
  refine hasKPCoverProbFn_of_three_twoFold_laws D T f hf2 hfadj 168 0 79 (by omega) _ fun v hv => ?_
  set N2 := (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ pairBlock9Set D T f π)).card
  set NL := (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ twoFoldThresholdSet D T f π)).card
  set Sv := twoFoldPaletteOf D T f v
  have hunr := twoFold_unrescued_counts_of_palette D T hf2 hfadj hv
  have hL_fl := twoFoldThresholdSet_palette_floor D T hf2 hfadj hv
  have hSv_ge4 : 1 ≤ D.inDegOn T v → 4 ≤ Sv.card := fun hpos => by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have huT := (D.mem_inNbrsOn.mp hu).1; have huv := (D.mem_inNbrsOn.mp hu).2
    have hsub : f v ∪ f u ⊆ Sv := Finset.union_subset (f_subset_twoFoldPaletteOf D T f v)
      (pred_f_subset_twoFoldPaletteOf D T f huT huv)
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (hfadj u huT v hv huv).symm, hf2 v hv, hf2 u huT] at h4; exact h4
  match hd : D.inDegOn T v with
  | 0 =>
    have hSv_le : Sv.card ≤ 2 := by
      have h0 : D.inNbrsOn T v = ∅ := Finset.card_eq_zero.mp hd
      dsimp only [Sv, twoFoldPaletteOf]; rw [h0, Finset.biUnion_empty, Finset.union_empty, hf2 v hv]
    have hs2 : Sv.card = 2 := le_antisymm hSv_le ((hf2 v hv) ▸ Finset.card_le_card (f_subset_twoFoldPaletteOf D T f v))
    have h2 := (hunr.1 hs2).1
    dsimp only at hL_fl; rw [hs2] at hL_fl; simp only [phi9Floor] at hL_fl
    have hL : 362880 ≤ NL := by
      have : (362880 : ℝ) ≤ (NL : ℝ) := by linarith
      exact_mod_cast this
    unfold pMu247
    have hr : ((247 * 362880 : ℕ) : ℝ) ≤ ((168 * N2 + 79 * NL : ℕ) : ℝ) := by exact_mod_cast (by omega : 247 * 362880 ≤ 168 * N2 + 79 * NL)
    push_cast at hr ⊢; linarith
  | 1 =>
    obtain ⟨h, hh5, h2, hL⟩ := twoFold_d1_exact_counts D T hf2 hfadj hv hd
    have hcert := List.all_eq_true.mp twoFoldD1Cert_ok h (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    have hc := hcert.2
    unfold pMu247
    have hr : ((4843 * 12096 : ℕ) : ℝ) ≤ ((168 * N2 + 79 * NL : ℕ) : ℝ) := by exact_mod_cast (by omega : 4843 * 12096 ≤ 168 * N2 + 79 * NL)
    push_cast at hr ⊢; linarith
  | 2 =>
    have hSv_le : Sv.card ≤ 6 := by
      calc Sv.card ≤ (f v).card + ((D.inNbrsOn T v).biUnion f).card := Finset.card_union_le _ _
        _ ≤ 2 + ∑ u ∈ D.inNbrsOn T v, (f u).card := Nat.add_le_add (le_of_eq (hf2 v hv)) Finset.card_biUnion_le
        _ = 2 + ∑ _u ∈ D.inNbrsOn T v, 2 := by rw [Finset.sum_congr rfl fun u hu => hf2 u (D.mem_inNbrsOn.mp hu).1]
        _ = 2 + 2 * D.inDegOn T v := by rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
        _ = 6 := by rw [hd]
    have hs456 : Sv.card = 4 ∨ Sv.card = 5 ∨ Sv.card = 6 := by have := hSv_ge4 (by omega); omega
    suffices hnat : 1813 * 362880 ≤ 15 * (168 * N2 + 79 * NL) by
      unfold pMu247
      have hr : ((1813 * 362880 : ℕ) : ℝ) ≤ ((15 * (168 * N2 + 79 * NL) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hr ⊢; linarith
    rcases hs456 with hs4 | hs5 | hs6
    · have h2 := (hunr.2.1 hs4).1
      dsimp only at hL_fl; rw [hs4] at hL_fl; simp only [phi9Floor] at hL_fl
      have hL : 201600 ≤ NL := by
        have : (201600 : ℝ) ≤ (NL : ℝ) := by linarith
        exact_mod_cast this
      omega
    · have h2 := (hunr.2.2.1 hs5).1
      dsimp only at hL_fl; rw [hs5] at hL_fl; simp only [phi9Floor] at hL_fl
      have hL : 175392 ≤ NL := by
        have : (175392 : ℝ) ≤ (NL : ℝ) := by linarith
        exact_mod_cast this
      omega
    · obtain ⟨m0, hm0, m1, hm1, h2, _, hL⟩ := twoFold_d2_s6_exact_counts D T hf2 hfadj hv hd hs6
      have hcert := List.all_eq_true.mp (List.all_eq_true.mp twoFoldD2S6Cert_ok m0 (List.mem_range.mpr hm0))
        m1 (List.mem_range.mpr hm1)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
      have h2law := hcert.2
      dsimp only at h2 hL h2law
      omega
  | n + 3 =>
    have h2 : 151200 ≤ N2 := hunr.2.2.2
    have hL5 : (5 / 12 : ℝ) ≤ (NL : ℝ) / 362880 := (phi9Floor_ge_five_twelfths Sv.card).trans hL_fl
    have hL : 151200 ≤ NL := by
      have : (151200 : ℝ) ≤ (NL : ℝ) := by linarith
      exact_mod_cast this
    unfold pMu247
    have hr : ((247 * 151200 : ℕ) : ℝ) ≤ ((168 * N2 + 79 * NL : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 247 * 151200 ≤ 168 * N2 + 79 * NL)
    push_cast at hr ⊢; linarith

end RescuedTwoFoldMixtures

/-! ## Section 5: Theorem 2.1 Zero-4CT Planar Exports (`6356/12475`, `1892/3705`, `1169/3438`, Diamond-Free, `C₄`-Free) -/

section PlanarTheorem21Exports

private lemma indep_exit_inDeg_drop {V : Type*} [Fintype V] (D : HoleRotation.Digraph V)
    {d : ℕ} (hΔ : ∀ v : V, D.inDeg v ≤ d)
    (S : Finset V) (hS : D.IsIndep S)
    (ex : V → V) (hex : ∀ v : V, D.adj v (ex v)) :
    Disjoint S (S.image ex) ∧ ∀ y ∈ S.image ex, D.inDegOn (S.image ex) y ≤ d - 1 := by
  let T := S.image ex
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun s hs hT => by
    rcases Finset.mem_image.mp hT with ⟨s', hs', heq⟩
    exact hS s' hs' s hs (heq ▸ hex s')
  refine ⟨hdisj, fun y hyT => ?_⟩
  rcases Finset.mem_image.mp hyT with ⟨s, hsS, rfl⟩
  have hsub : insert s (D.inNbrsOn T (ex s)) ⊆ D.inNbrs (ex s) := fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | huT
    · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hex u⟩
    · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (D.mem_inNbrsOn.mp huT).2⟩
  have hs_not : s ∉ D.inNbrsOn T (ex s) := fun h =>
    Finset.disjoint_left.mp hdisj hsS (D.mem_inNbrsOn.mp h).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hs_not] at hcard
  have hΔy := hΔ (ex s)
  unfold HoleRotation.Digraph.inDeg HoleRotation.Digraph.inDegOn at hΔy
  unfold HoleRotation.Digraph.inNbrs at hcard
  unfold HoleRotation.Digraph.inDegOn; dsimp only [T] at hcard; omega

private lemma weighted_qk_of_hasQKLoadLe_local {V : Type*} [Fintype V] (D : HoleRotation.Digraph V)
    {θ : ℝ} (hload : HasQKLoadLe D θ) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ ∑ v ∈ Q, w v ≤ θ * ∑ v : V, w v := by
  rcases hload with ⟨μ, hprob, hmarg⟩
  exact BoundedTreewidth.weighted_qk_of_membership_dist D hprob hmarg w hw

/-- **Theorem 2.1(a) (Zero-4CT Planar `Δ⁻ ≤ 3 ⇒ v_QK ≤ 6356 / 12475`, Arbitrary Digons):**
For EVERY finite sink-free planar `CombMap` digraph `G` (zero 4CT, arbitrary digons!) with
`Δ⁻(G) ≤ 3`:
1. `HasQKLoadLe (covToHR G) (6356 / 12475 : ℝ)`,
2. `12475 * G.q2 ≤ 6356 * Fintype.card M.Vertex`,
3. Weighted 2-QK: `∀ w ≥ 0, ∃ Q, (covToHR G).IsQuasiKernel 2 Q ∧ 12475 * ∑ v ∈ Q, w v ≤ 6356 * ∑ v, w v`,
4. `DPCG.vQK (covToDPCG G) 2 ≤ 6356 / 12475`. -/
theorem planar_deltaIn_le_three_vQK_le_6356_12475 {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hP : M.IsPlanarMap)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v)
    (hsf : G.SinkFree) (hΔ : ∀ v : M.Vertex, (G.inN {v}).card ≤ 3) :
    HasQKLoadLe (covToHR G) (6356 / 12475 : ℝ) ∧
    12475 * G.q2 ≤ 6356 * Fintype.card M.Vertex ∧
    (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
      ∃ Q : Finset M.Vertex, (covToHR G).IsQuasiKernel 2 Q ∧
        12475 * ∑ v ∈ Q, w v ≤ 6356 * ∑ v : M.Vertex, w v) ∧
    (∀ [Nonempty M.Vertex] [DecidableRel (covToDPCG G).adj]
      [Fintype (DPCG.QKSet (covToDPCG G) 2)] [Nonempty (DPCG.QKSet (covToDPCG G) 2)],
      DPCG.vQK (covToDPCG G) 2 ≤ 6356 / 12475) := by
  obtain ⟨f, hf2, hfadj⟩ := planar_combMap_hasTwoFoldNineColoring M hP
  have hΔ_hr : ∀ v : M.Vertex, (covToHR G).inDeg v ≤ 3 := fun v => by
    rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  have hload : HasQKLoadLe (covToHR G) (6356 / 12475 : ℝ) := by
    rw [show (6356 / 12475 : ℝ) = 1 - (6119 / 12475 : ℝ) by norm_num]
    refine kp_cover_exit_vQK_dist (covToHR G) hsf (by norm_num) fun S hS ex hex => ?_
    have hT2 := (indep_exit_inDeg_drop (covToHR G) hΔ_hr S hS ex hex).2
    convert twoFoldNine_rescued_3law_kp (covToHR G) (S.image ex) f (fun v _ => hf2 v)
      (fun u _ v _ huv => hfadj u v (hsub u v huv)) (by convert hT2)
  refine ⟨hload, ?_, ?_, ?_⟩
  · have hq := q2_le_of_hr_probDist G hload
    have hqr : (12475 * G.q2 : ℝ) ≤ (6356 * Fintype.card M.Vertex : ℝ) := by linarith
    exact_mod_cast hqr
  · intro w hw
    obtain ⟨Q, hQ, hQw⟩ := weighted_qk_of_hasQKLoadLe_local (covToHR G) hload w hw
    exact ⟨Q, hQ, by linarith⟩
  · intro _ _ _ _
    exact dpcg_vQK_le_of_hr_probDist (covToDPCG G) hload

/-- **Theorem 2.1(a') (2-Law `μ₂₄₇` Zero-4CT Planar `Δ⁻ ≤ 3 ⇒ v_QK ≤ 1892 / 3705`):** -/
theorem planar_deltaIn_le_three_vQK_le_1892_3705 {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hP : M.IsPlanarMap)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v)
    (hsf : G.SinkFree) (hΔ : ∀ v : M.Vertex, (G.inN {v}).card ≤ 3) :
    HasQKLoadLe (covToHR G) (1892 / 3705 : ℝ) ∧
    3705 * G.q2 ≤ 1892 * Fintype.card M.Vertex ∧
    (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
      ∃ Q : Finset M.Vertex, (covToHR G).IsQuasiKernel 2 Q ∧
        3705 * ∑ v ∈ Q, w v ≤ 1892 * ∑ v : M.Vertex, w v) ∧
    (∀ [Nonempty M.Vertex] [DecidableRel (covToDPCG G).adj]
      [Fintype (DPCG.QKSet (covToDPCG G) 2)] [Nonempty (DPCG.QKSet (covToDPCG G) 2)],
      DPCG.vQK (covToDPCG G) 2 ≤ 1892 / 3705) := by
  obtain ⟨f, hf2, hfadj⟩ := planar_combMap_hasTwoFoldNineColoring M hP
  have hΔ_hr : ∀ v : M.Vertex, (covToHR G).inDeg v ≤ 3 := fun v => by
    rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  have hload : HasQKLoadLe (covToHR G) (1892 / 3705 : ℝ) := by
    rw [show (1892 / 3705 : ℝ) = 1 - (1813 / 3705 : ℝ) by norm_num]
    refine kp_cover_exit_vQK_dist (covToHR G) hsf (by norm_num) fun S hS ex hex => ?_
    have hT2 := (indep_exit_inDeg_drop (covToHR G) hΔ_hr S hS ex hex).2
    have hT2' : ∀ y ∈ S.image ex, (covToHR G).inDegOn (S.image ex) y ≤ 2 := fun y hy => by
      have h := hT2 y (by convert hy)
      have h' : (covToHR G).inDegOn (S.image ex) y ≤ 3 - 1 := by convert h
      omega
    have hkp := (twoFoldNine_mu247_kp (covToHR G) (S.image ex) f (fun v _ => hf2 v)
      (fun u _ v _ huv => hfadj u v (hsub u v huv))).1
    have hmono : HasKPCoverProb (covToHR G) (S.image ex) (1813 / 3705 : ℝ) :=
      hasKPCoverProbFn_mono hkp fun y hy =>
        (show (1813 / 3705 : ℝ) = pMu247 2 by rfl).trans_le (pMu247_anti (hT2' y hy))
    convert hmono
  refine ⟨hload, ?_, ?_, ?_⟩
  · have hq := q2_le_of_hr_probDist G hload
    have hqr : (3705 * G.q2 : ℝ) ≤ (1892 * Fintype.card M.Vertex : ℝ) := by linarith
    exact_mod_cast hqr
  · intro w hw
    obtain ⟨Q, hQ, hQw⟩ := weighted_qk_of_hasQKLoadLe_local (covToHR G) hload w hw
    exact ⟨Q, hQ, by linarith⟩
  · intro _ _ _ _
    exact dpcg_vQK_le_of_hr_probDist (covToDPCG G) hload

/-- **Theorem 2.1(b) (Zero-4CT Planar `Δ⁻ ≤ 2` Independent-Set Exit Trace `≤ 1169 / 3438`):**
Slashes `155 / 378 ≈ 0.41005` down to `1169 / 3438 ≈ 0.34002` (arbitrary digons, zero 4CT). -/
theorem planar_deltaIn_le_two_indep_trace_le_1169_3438 {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hP : M.IsPlanarMap)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v)
    (hΔ : ∀ v : M.Vertex, (G.inN {v}).card ≤ 2)
    (S : Finset M.Vertex) (hS : (covToHR G).IsIndep S)
    (ex : M.Vertex → M.Vertex) (hex : ∀ v : M.Vertex, (covToHR G).adj v (ex v)) :
    HasKPCoverProb (covToHR G) (S.image ex) (2269 / 3438 : ℝ) ∧
    ∃ ν : Finset M.Vertex → ℝ,
      HoleRotation.Digraph.IsProbDist ((covToHR G).qkFinset 2) ν ∧
      ∀ s ∈ S, ∑ Q ∈ (covToHR G).qkFinset 2, (if s ∈ Q then ν Q else 0) ≤ 1169 / 3438 := by
  obtain ⟨f, hf2, hfadj⟩ := planar_combMap_hasTwoFoldNineColoring M hP
  have hΔ_hr : ∀ v : M.Vertex, (covToHR G).inDeg v ≤ 2 := fun v => by
    rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  let D := covToHR G
  let T : Finset M.Vertex := S.image ex
  obtain ⟨hdisj_ST, hT_in1⟩ := indep_exit_inDeg_drop D hΔ_hr S hS ex hex
  have hkpT : HasKPCoverProb D T (2269 / 3438 : ℝ) :=
    twoFoldNine_rescued_d1_kp D T f (fun v _ => hf2 v)
      (fun u _ v _ huv => hfadj u v (hsub u v huv)) (by convert hT_in1)
  refine ⟨hkpT, ?_⟩
  rcases hkpT with ⟨ρ, hρ_prob, hρ_cov⟩
  let KP : Finset (Finset M.Vertex) := T.powerset.filter D.IsKernelPerfect
  have hex_Q : ∀ K : Finset M.Vertex, ∃ Q : Finset M.Vertex, D.IsQuasiKernel 2 Q ∧
      (K ∈ KP → Disjoint Q (D.inNbrsSet K \ K)) := fun K => by
    by_cases hK : K ∈ KP
    · obtain ⟨Q, hQ, _, hdisj⟩ := D.target_lemma K (Finset.mem_filter.mp hK).2
      exact ⟨Q, hQ, fun _ => by convert hdisj⟩
    · obtain ⟨Q, hQ, _⟩ := IndegreeFive.exists_min_qk D
      exact ⟨Q, hQ, fun h => False.elim (hK h)⟩
  choose Qof hQof_qk hQof_disj using hex_Q
  let ν : Finset M.Vertex → ℝ := fun Q => ∑ K ∈ KP.filter (fun K => Qof K = Q), ρ K
  have hν_prob : HoleRotation.Digraph.IsProbDist (D.qkFinset 2) ν := by
    refine ⟨fun Q _ => Finset.sum_nonneg fun K hK => hρ_prob.1 K (Finset.filter_subset _ KP hK),
      fun Q hQ => ?_, ?_⟩
    · have hemp : KP.filter (fun K => Qof K = Q) = ∅ := by
        ext K; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hEq; exact hQ (D.mem_qkFinset.mpr (hEq ▸ hQof_qk K))
      simp [ν, hemp]
    · have hdisj : Set.PairwiseDisjoint (↑(D.qkFinset 2) : Set (Finset M.Vertex))
          (fun Q => KP.filter (fun K => Qof K = Q)) := fun Q₁ _ Q₂ _ hne =>
        Finset.disjoint_left.mpr fun K h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hpart : (D.qkFinset 2).biUnion (fun Q => KP.filter (fun K => Qof K = Q)) = KP := by
        ext K; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hK, _⟩ => hK, fun hK => ⟨Qof K, D.mem_qkFinset.mpr (hQof_qk K), hK, rfl⟩⟩
      rw [← Finset.sum_biUnion hdisj, hpart, hρ_prob.2.2]
  refine ⟨ν, hν_prob, fun s hsS => ?_⟩
  have hload_eq : ∑ Q ∈ D.qkFinset 2, (if s ∈ Q then ν Q else 0) =
      ∑ K ∈ KP.filter (fun K => s ∈ Qof K), ρ K := by
    rw [← Finset.sum_filter]
    have hdisj : Set.PairwiseDisjoint (↑((D.qkFinset 2).filter (fun Q => s ∈ Q)) : Set (Finset M.Vertex))
        (fun Q => KP.filter (fun K => Qof K = Q)) := fun Q₁ _ Q₂ _ hne =>
      Finset.disjoint_left.mpr fun K h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hpart : ((D.qkFinset 2).filter (fun Q => s ∈ Q)).biUnion
        (fun Q => KP.filter (fun K => Qof K = Q)) = KP.filter (fun K => s ∈ Qof K) := by
      ext K; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, hsQ⟩, hK, hEq⟩ => ⟨hK, hEq.symm ▸ hsQ⟩,
        fun ⟨hK, hsQ⟩ => ⟨Qof K, ⟨D.mem_qkFinset.mpr (hQof_qk K), hsQ⟩, hK, rfl⟩⟩
    rw [← Finset.sum_biUnion hdisj, hpart]
  have hdisj_K : Disjoint (KP.filter (fun K => s ∈ Qof K)) (KP.filter (fun K => ex s ∈ K)) := by
    rw [Finset.disjoint_left]
    intro K h1 h2
    rcases Finset.mem_filter.mp h1 with ⟨hK, hsQ⟩
    have hexK : ex s ∈ K := (Finset.mem_filter.mp h2).2
    have hKT : K ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
    have hs_notK : s ∉ K := fun h => Finset.disjoint_left.mp hdisj_ST hsS (by convert hKT h)
    have hs_diff : s ∈ D.inNbrsSet K \ K :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨ex s, hexK, hex s⟩⟩, hs_notK⟩
    exact Finset.disjoint_left.mp (hQof_disj K hK) hsQ hs_diff
  have hsum_le1 : (∑ K ∈ KP.filter (fun K => s ∈ Qof K), ρ K) +
      (∑ K ∈ KP.filter (fun K => ex s ∈ K), ρ K) ≤ 1 := by
    rw [← Finset.sum_union hdisj_K, ← hρ_prob.2.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (Finset.filter_subset _ KP) (Finset.filter_subset _ KP))
      (fun K hK _ => hρ_prob.1 K hK)
  have hcov_s : (2269 / 3438 : ℝ) ≤ ∑ K ∈ KP.filter (fun K => ex s ∈ K), ρ K := by
    rw [Finset.sum_filter]; convert hρ_cov (ex s) (Finset.mem_image_of_mem ex hsS)
  rw [hload_eq]; linarith

/-- Helper: any finite oriented digraph `G` supported on a simple combinatorial map `M` satisfies
`∑ v, (covToHR G).inDeg v ≤ M.numEdges`. -/
private lemma oriented_sum_inDeg_le_numEdges {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hS : M.IsSimpleMap)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v)
    (hori : ∀ u v : M.Vertex, G.adj u v → ¬ G.adj v u) :
    ∑ v : M.Vertex, (covToHR G).inDeg v ≤ M.numEdges := by
  let Arcs : Finset (M.Vertex × M.Vertex) := Finset.univ.filter (fun p => G.adj p.1 p.2)
  have hsum_eq : ∑ v : M.Vertex, (covToHR G).inDeg v = Arcs.card := by
    have hbi : (Finset.univ : Finset M.Vertex).biUnion
        (fun v => ((covToHR G).inNbrs v).image (fun u => (u, v))) = Arcs := by
      ext ⟨u, v⟩; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
        Arcs, Finset.mem_filter, HoleRotation.Digraph.inNbrs, HoleRotation.Digraph.mem_inNbrsOn]
      exact ⟨fun ⟨w, x, hxw, hEq⟩ => by
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact hxw,
        fun huv => ⟨v, u, huv, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset M.Vertex) : Set M.Vertex)
        (fun v => ((covToHR G).inNbrs v).image (fun u => (u, v))) := fun v₁ _ v₂ _ hne =>
      Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
        exact hne (congrArg Prod.snd hEq).symm
    rw [← hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    rfl
  have hex_dart : ∀ p ∈ Arcs, ∃ d : Dart, M.vertOf d = p.1 ∧ M.vertOf (M.α d) = p.2 := fun p hp =>
    (M.toSimpleGraph_adj_iff_of_simple hS).mp (hsub p.1 p.2 (Finset.mem_filter.mp hp).2)
  by_cases hA : Arcs.Nonempty
  · have hDne : Nonempty Dart := by rcases hA with ⟨p₀, hp₀⟩; exact ⟨(hex_dart p₀ hp₀).choose⟩
    let dOf (p : M.Vertex × M.Vertex) : Dart :=
      if hp : p ∈ Arcs then (hex_dart p hp).choose else Classical.arbitrary Dart
    have hdOf_spec : ∀ p ∈ Arcs, M.vertOf (dOf p) = p.1 ∧ M.vertOf (M.α (dOf p)) = p.2 := fun p hp => by
      simp only [dOf, hp, ↓reduceDIte]; exact (hex_dart p hp).choose_spec
    let S₁ : Finset Dart := Arcs.image dOf
    let S₂ : Finset Dart := Arcs.image (fun p => M.α (dOf p))
    have hinj1 : Set.InjOn dOf ↑Arcs := fun p₁ hp₁ p₂ hp₂ heq => by
      have h1 := hdOf_spec p₁ (Finset.mem_coe.mp hp₁)
      have h2 := hdOf_spec p₂ (Finset.mem_coe.mp hp₂)
      exact Prod.ext (h1.1.symm.trans ((congrArg M.vertOf heq).trans h2.1))
        (h1.2.symm.trans ((congrArg (fun d => M.vertOf (M.α d)) heq).trans h2.2))
    have hinj2 : Set.InjOn (fun p => M.α (dOf p)) ↑Arcs := fun p₁ hp₁ p₂ hp₂ heq =>
      hinj1 hp₁ hp₂ (M.α.injective heq)
    have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun d h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨p₂, hp₂, heq⟩
      have hs1 := hdOf_spec p₁ hp₁
      have hs2 := hdOf_spec p₂ hp₂
      have hv1 : p₁.1 = p₂.2 := hs1.1.symm.trans ((congrArg M.vertOf heq.symm).trans hs2.2)
      have hv2 : p₁.2 = p₂.1 := hs1.2.symm.trans (by rw [← heq, M.α_invol]; exact hs2.1)
      exact hori p₁.1 p₁.2 (Finset.mem_filter.mp hp₁).2 (hv1 ▸ hv2 ▸ (Finset.mem_filter.mp hp₂).2)
    have h2card : 2 * Arcs.card ≤ Fintype.card Dart := by
      have hle := Finset.card_le_univ (S₁ ∪ S₂)
      rw [Finset.card_union_of_disjoint hdisj12, Finset.card_image_of_injOn hinj1,
        Finset.card_image_of_injOn hinj2] at hle
      omega
    have h2E := M.two_mul_numEdges_eq_card
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    rw [hsum_eq, hA, Finset.card_empty]; exact Nat.zero_le _

/-- **Unified `μ₂₄₇` Planar KP Size Bound:**
For ANY finite planar `CombMap` `M` and ANY digraph `G` supported on `M.toSimpleGraph` (digons
allowed!), there exists a hereditarily kernel-perfect subset `K ⊆ M.Vertex` with
`(4703 / 7410) * |V| - (359 / 4940) * ∑ v, inDeg v ≤ |K|`. -/
theorem planar_mu247_kp_size_bound {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hP : M.IsPlanarMap)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) :
    ∃ K : Finset M.Vertex, (covToHR G).IsKernelPerfect K ∧
      (4703 / 7410 : ℝ) * (Fintype.card M.Vertex : ℝ) -
        (359 / 4940 : ℝ) * ((∑ v : M.Vertex, (covToHR G).inDeg v : ℕ) : ℝ) ≤ (K.card : ℝ) := by
  obtain ⟨f, hf2, hfadj⟩ := planar_combMap_hasTwoFoldNineColoring M hP
  let D := covToHR G
  obtain ⟨⟨μ, hμ_prob, hμ_cov⟩, htan⟩ := twoFoldNine_mu247_kp D Finset.univ f
    (fun v _ => hf2 v) (fun u _ v _ huv => hfadj u v (hsub u v huv))
  let KP : Finset (Finset M.Vertex) := (Finset.univ : Finset M.Vertex).powerset.filter D.IsKernelPerfect
  have hKP_ne : KP.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    fun U hU => by rw [Finset.subset_empty.mp hU]; exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩⟩⟩
  obtain ⟨Kmax, hKmax_mem, hKmax⟩ := KP.exists_max_image Finset.card hKP_ne
  refine ⟨Kmax, (Finset.mem_filter.mp hKmax_mem).2, ?_⟩
  have havg_le : ∑ K ∈ KP, μ K * (K.card : ℝ) ≤ (Kmax.card : ℝ) := by
    calc ∑ K ∈ KP, μ K * (K.card : ℝ)
        ≤ ∑ K ∈ KP, μ K * (Kmax.card : ℝ) := Finset.sum_le_sum fun K hK =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast hKmax K hK) (hμ_prob.1 K hK)
      _ = (∑ K ∈ KP, μ K) * (Kmax.card : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (Kmax.card : ℝ) := by rw [hμ_prob.2.2, one_mul]
  have hswap : ∑ v : M.Vertex, (∑ K ∈ KP, if v ∈ K then μ K else 0) =
      ∑ K ∈ KP, μ K * (K.card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hf : (Finset.univ : Finset M.Vertex).filter (fun v => v ∈ K) = K := by ext v; simp
    rw [hf]
  have hlow : (4703 / 7410 : ℝ) * (Fintype.card M.Vertex : ℝ) -
      (359 / 4940 : ℝ) * ((∑ v : M.Vertex, D.inDeg v : ℕ) : ℝ) ≤
      ∑ v : M.Vertex, (∑ K ∈ KP, if v ∈ K then μ K else 0) := by
    have h1 : (4703 / 7410 : ℝ) * (Fintype.card M.Vertex : ℝ) -
        (359 / 4940 : ℝ) * ((∑ v : M.Vertex, D.inDeg v : ℕ) : ℝ) =
        ∑ v : M.Vertex, ((4703 / 7410 : ℝ) - (359 / 4940 : ℝ) * (D.inDeg v : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, Nat.cast_sum, mul_comm (Fintype.card M.Vertex : ℝ)]
    rw [h1]
    exact Finset.sum_le_sum fun v _ => by
      have hcov := hμ_cov v (Finset.mem_univ v)
      change pMu247 (D.inDeg v) ≤ _ at hcov
      exact (htan (D.inDeg v)).trans (by convert hcov)
  linarith

/-- **Theorem 2.1(c)(i) (Zero-4CT Oriented Diamond-Free Planar KP Size `≥ 17053 / 37050 |V|`):**
Beats `31 / 70 ≈ 0.44286` up to `17053 / 37050 ≈ 0.46027` with zero 4CT assumptions. -/
theorem planar_oriented_diamondFree_kp_17053_37050 {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hDia : IsDiamondFreeMap M)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v)
    (hori : ∀ u v : M.Vertex, G.adj u v → ¬ G.adj v u) :
    ∃ K : Finset M.Vertex, (covToHR G).IsKernelPerfect K ∧
      17053 * Fintype.card M.Vertex ≤ 37050 * K.card := by
  obtain ⟨K, hKP, hbound⟩ := planar_mu247_kp_size_bound M hP G hsub
  have hedge := oriented_sum_inDeg_le_numEdges M hS G hsub hori
  have hdia := diamondFree_planar_numEdges_le M hP hS hDia
  have hE_le : (5 : ℝ) * ((∑ v : M.Vertex, (covToHR G).inDeg v : ℕ) : ℝ) ≤
      12 * (Fintype.card M.Vertex : ℝ) := by
    have h1 : 5 * (M.numEdges : ℤ) ≤ 12 * (M.numVertices : ℤ) := by omega
    have h2 : (∑ v : M.Vertex, (covToHR G).inDeg v : ℤ) ≤ (M.numEdges : ℤ) := by exact_mod_cast hedge
    have h3 : 5 * (∑ v : M.Vertex, (covToHR G).inDeg v : ℤ) ≤ 12 * (Fintype.card M.Vertex : ℤ) := by
      change 5 * (∑ v : M.Vertex, (covToHR G).inDeg v : ℤ) ≤ 12 * (M.numVertices : ℤ); omega
    exact_mod_cast h3
  have hr : ((17053 * Fintype.card M.Vertex : ℕ) : ℝ) ≤ ((37050 * K.card : ℕ) : ℝ) := by
    push_cast; linarith
  exact ⟨K, hKP, by exact_mod_cast hr⟩

/-- **Theorem 2.1(c)(ii) (Zero-4CT Oriented `C₄`-Free Planar KP Size `≥ 49687 / 103740 |V|`):**
Beats `89 / 196 ≈ 0.45408` up to `49687 / 103740 ≈ 0.47896` with zero 4CT assumptions. -/
theorem planar_oriented_c4Free_kp_49687_103740 {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hC4 : IsC4FreeMap M)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v)
    (hori : ∀ u v : M.Vertex, G.adj u v → ¬ G.adj v u) :
    ∃ K : Finset M.Vertex, (covToHR G).IsKernelPerfect K ∧
      49687 * Fintype.card M.Vertex ≤ 103740 * K.card := by
  obtain ⟨K, hKP, hbound⟩ := planar_mu247_kp_size_bound M hP G hsub
  have hedge := oriented_sum_inDeg_le_numEdges M hS G hsub hori
  have hc4 := c4Free_planar_numEdges_le M hP hS hC4
  have hE_le : (7 : ℝ) * ((∑ v : M.Vertex, (covToHR G).inDeg v : ℕ) : ℝ) ≤
      15 * (Fintype.card M.Vertex : ℝ) := by
    have h1 : 7 * (M.numEdges : ℤ) ≤ 15 * (M.numVertices : ℤ) := by omega
    have h2 : (∑ v : M.Vertex, (covToHR G).inDeg v : ℤ) ≤ (M.numEdges : ℤ) := by exact_mod_cast hedge
    have h3 : 7 * (∑ v : M.Vertex, (covToHR G).inDeg v : ℤ) ≤ 15 * (Fintype.card M.Vertex : ℤ) := by
      change 7 * (∑ v : M.Vertex, (covToHR G).inDeg v : ℤ) ≤ 15 * (M.numVertices : ℤ); omega
    exact_mod_cast h3
  have hr : ((49687 * Fintype.card M.Vertex : ℕ) : ℝ) ≤ ((103740 * K.card : ℕ) : ℝ) := by
    push_cast; linarith
  exact ⟨K, hKP, by exact_mod_cast hr⟩

end PlanarTheorem21Exports

/-! ## Section 6: Theorem 2.2 — Global Zero-4CT Planar `v_QK < 7/12` at Unbounded `Δ⁻` via High-Indegree Core Convex Mixture -/

section HighInDegCoreConvexMixture

/-- **Theorem 2.2 (Global Zero-4CT Planar High-Indegree Core Convex Mixture `< 7/12`):**
For ANY finite sink-free planar `CombMap` digraph `G` (zero 4CT, arbitrary digons, UNBOUNDED `Δ⁻`!),
let `V_ge4 = {v : d⁻_G(v) ≥ 4}`. Whenever every subset `U ⊆ V_ge4` admits a KP cover of marginal
`5/12 + ε₄` (`ε₄ > 0`), `G` globally satisfies
`HasQKLoadLe (covToHR G) (7/12 - 1077 * ε₄ / (7252 + 14820 * ε₄))` (strictly `< 7/12`!),
along with the corresponding `q₂`, weighted 2-QK, and `DPCG.vQK` bounds! -/
theorem planar_highInDegCore_convex_mixture_vQK_lt_seven_twelfths
    {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hP : M.IsPlanarMap)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v)
    (hsf : G.SinkFree)
    {ε₄ : ℝ} (hε : 0 < ε₄)
    (hcore : ∀ U : Finset M.Vertex,
      U ⊆ Finset.univ.filter (fun v : M.Vertex => 4 ≤ (covToHR G).inDeg v) →
      HasKPCoverProb (covToHR G) U (5 / 12 + ε₄)) :
    let θ_vqk : ℝ := 7 / 12 - 1077 * ε₄ / (7252 + 14820 * ε₄)
    HasQKLoadLe (covToHR G) θ_vqk ∧
    θ_vqk < 7 / 12 ∧
    ((G.q2 : ℝ) ≤ θ_vqk * (Fintype.card M.Vertex : ℝ)) ∧
    (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
      ∃ Q : Finset M.Vertex, (covToHR G).IsQuasiKernel 2 Q ∧
        ∑ v ∈ Q, w v ≤ θ_vqk * ∑ v : M.Vertex, w v) ∧
    (∀ [Nonempty M.Vertex] [DecidableRel (covToDPCG G).adj]
      [Fintype (DPCG.QKSet (covToDPCG G) 2)] [Nonempty (DPCG.QKSet (covToDPCG G) 2)],
      DPCG.vQK (covToDPCG G) 2 ≤ θ_vqk) := by
  intro θ_vqk
  obtain ⟨f, hf2, hfadj⟩ := planar_combMap_hasTwoFoldNineColoring M hP
  let D := covToHR G
  let Vge4 : Finset M.Vertex := Finset.univ.filter (fun v => 4 ≤ D.inDeg v)
  have hden_pos : (0 : ℝ) < 7252 + 14820 * ε₄ := by linarith
  let p_mix : ℝ := 5 / 12 + 1077 * ε₄ / (7252 + 14820 * ε₄)
  have hp_le_half : p_mix ≤ 1 / 2 := by
    dsimp only [p_mix]
    have h1 : 1077 * ε₄ / (7252 + 14820 * ε₄) ≤ 1 / 12 := by
      rw [div_le_iff₀ hden_pos]; linarith
    linarith
  have hθ_eq : θ_vqk = 1 - p_mix := by dsimp only [θ_vqk, p_mix]; ring
  have hload : HasQKLoadLe D θ_vqk := by
    rw [hθ_eq]
    refine kp_cover_exit_vQK_dist D hsf hp_le_half fun S hS ex hex => ?_
    let T : Finset M.Vertex := S.image ex
    have hdisj_ST : Disjoint S T := Finset.disjoint_left.mpr fun s hs hT => by
      rcases Finset.mem_image.mp hT with ⟨s', hs', heq⟩
      exact hS s' hs' s hs (heq ▸ hex s')
    let KP_T : Finset (Finset M.Vertex) := T.powerset.filter D.IsKernelPerfect
    let U : Finset M.Vertex := T ∩ Vge4
    let KP_U : Finset (Finset M.Vertex) := U.powerset.filter D.IsKernelPerfect
    have hKPU_sub : KP_U ⊆ KP_T := fun K hK =>
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        ((Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1).trans Finset.inter_subset_left),
        (Finset.mem_filter.mp hK).2⟩
    obtain ⟨μ₁, hμ₁_prob, hμ₁_cov⟩ :=
      (twoFoldNine_mu247_kp D T f (fun v _ => hf2 v) (fun u _ v _ huv => hfadj u v (hsub u v huv))).1
    obtain ⟨μ₂, hμ₂_prob, hμ₂_cov⟩ := hcore U Finset.inter_subset_right
    let t : ℝ := 1077 / (7252 + 14820 * ε₄)
    have ht0 : 0 ≤ t := div_nonneg (by norm_num) hden_pos.le
    have ht1 : t ≤ 1 := by dsimp only [t]; rw [div_le_one hden_pos]; linarith
    let μ : Finset M.Vertex → ℝ := fun K => (1 - t) * μ₁ K + t * μ₂ K
    have hμ₂_on_T : HoleRotation.Digraph.IsProbDist KP_T μ₂ := by
      refine ⟨fun K _ => ?_, fun K hK => hμ₂_prob.2.1 K (fun hm => hK (hKPU_sub hm)), ?_⟩
      · by_cases hK : K ∈ KP_U
        · exact hμ₂_prob.1 K hK
        · rw [hμ₂_prob.2.1 K hK]
      · rw [← Finset.sum_subset hKPU_sub (fun K _ hnot => hμ₂_prob.2.1 K hnot), hμ₂_prob.2.2]
    have hμ_prob : HoleRotation.Digraph.IsProbDist KP_T μ := by
      refine ⟨fun K hK => add_nonneg (mul_nonneg (by linarith) (hμ₁_prob.1 K hK))
          (mul_nonneg ht0 (hμ₂_on_T.1 K hK)),
        fun K hK => by simp [μ, hμ₁_prob.2.1 K hK, hμ₂_on_T.2.1 K hK], ?_⟩
      dsimp only [μ]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ₁_prob.2.2, hμ₂_on_T.2.2]
      ring
    refine ⟨μ, by convert hμ_prob, fun y hyT => ?_⟩
    have hyT' : y ∈ T := by convert hyT
    have hsplit : ∑ K ∈ KP_T, (if y ∈ K then μ K else 0) =
        (1 - t) * (∑ K ∈ KP_T, if y ∈ K then μ₁ K else 0) +
        t * (∑ K ∈ KP_T, if y ∈ K then μ₂ K else 0) := by
      dsimp only [μ]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun K _ => by split_ifs <;> ring
    suffices hgoal : p_mix ≤ ∑ K ∈ KP_T, (if y ∈ K then μ K else 0) by convert hgoal
    rw [hsplit]
    by_cases hyU : y ∈ U
    · have h1 : (5 / 12 : ℝ) ≤ ∑ K ∈ KP_T, if y ∈ K then μ₁ K else 0 := by
        have hpm : (5 / 12 : ℝ) ≤ pMu247 (D.inDegOn T y) := by
          match D.inDegOn T y with
          | 0 => unfold pMu247; norm_num
          | 1 => unfold pMu247; norm_num
          | 2 => unfold pMu247; norm_num
          | _ + 3 => unfold pMu247; norm_num
        exact hpm.trans (by convert hμ₁_cov y hyT')
      have h2_eq : ∑ K ∈ KP_T, (if y ∈ K then μ₂ K else 0) =
          ∑ K ∈ KP_U, (if y ∈ K then μ₂ K else 0) :=
        (Finset.sum_subset hKPU_sub fun K _ hnot => by simp [hμ₂_prob.2.1 K hnot]).symm
      have h2 : 5 / 12 + ε₄ ≤ ∑ K ∈ KP_T, if y ∈ K then μ₂ K else 0 := by
        rw [h2_eq]; convert hμ₂_cov y hyU
      have hid : (1 - t) * (5 / 12 : ℝ) + t * (5 / 12 + ε₄) = p_mix := by
        dsimp only [t, p_mix]; field_simp; ring
      nlinarith
    · -- `y ∈ T \ Vge4`, so `D.inDeg y ≤ 3` and `y` receives an arc from `S` (`s ∉ T`), giving `D.inDegOn T y ≤ 2`!
      have hy_deg3 : D.inDeg y ≤ 3 := by
        by_contra h4
        exact hyU (Finset.mem_inter.mpr ⟨hyT', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩)
      rcases Finset.mem_image.mp hyT' with ⟨s, hsS, rfl⟩
      have hsub_in : insert s (D.inNbrsOn T (ex s)) ⊆ D.inNbrs (ex s) := fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | huT
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hex u⟩
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (D.mem_inNbrsOn.mp huT).2⟩
      have hs_not : s ∉ D.inNbrsOn T (ex s) := fun h =>
        Finset.disjoint_left.mp hdisj_ST hsS (D.mem_inNbrsOn.mp h).1
      have hcard := Finset.card_le_card hsub_in
      rw [Finset.card_insert_of_notMem hs_not] at hcard
      have hdeg2 : D.inDegOn T (ex s) ≤ 2 := by
        unfold HoleRotation.Digraph.inDeg HoleRotation.Digraph.inDegOn at hy_deg3
        unfold HoleRotation.Digraph.inNbrs at hcard
        unfold HoleRotation.Digraph.inDegOn; omega
      have h1 : (1813 / 3705 : ℝ) ≤ ∑ K ∈ KP_T, if ex s ∈ K then μ₁ K else 0 :=
        (pMu247_anti hdeg2).trans (by convert hμ₁_cov (ex s) hyT')
      have h2_nn : 0 ≤ ∑ K ∈ KP_T, if ex s ∈ K then μ₂ K else 0 :=
        Finset.sum_nonneg fun K hK => by split_ifs; exact hμ₂_on_T.1 K hK; exact le_rfl
      have hid : (1 - t) * (1813 / 3705 : ℝ) = p_mix := by
        dsimp only [t, p_mix]; field_simp; ring
      nlinarith
  refine ⟨hload, ?_, ?_, ?_, ?_⟩
  · dsimp only [θ_vqk]; have : (0 : ℝ) < 1077 * ε₄ / (7252 + 14820 * ε₄) := div_pos (by linarith) hden_pos
    linarith
  · exact q2_le_of_hr_probDist G hload
  · intro w hw; exact weighted_qk_of_hasQKLoadLe_local D hload w hw
  · intro _ _ _ _; exact dpcg_vQK_le_of_hr_probDist (covToDPCG G) hload

/-- **Theorem 2.2 Corollary 1 (Independent High-Indegree Core `⇒ v_QK ≤ 8645 / 15897 < 7/12`):** -/
theorem planar_indep_highInDegCore_vQK_le_8645_15897
    {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hP : M.IsPlanarMap)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v)
    (hsf : G.SinkFree)
    (hind : (covToHR G).IsIndep (Finset.univ.filter (fun v : M.Vertex => 4 ≤ (covToHR G).inDeg v))) :
    HasQKLoadLe (covToHR G) (8645 / 15897 : ℝ) ∧
    15897 * G.q2 ≤ 8645 * Fintype.card M.Vertex ∧
    (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
      ∃ Q : Finset M.Vertex, (covToHR G).IsQuasiKernel 2 Q ∧
        15897 * ∑ v ∈ Q, w v ≤ 8645 * ∑ v : M.Vertex, w v) ∧
    (∀ [Nonempty M.Vertex] [DecidableRel (covToDPCG G).adj]
      [Fintype (DPCG.QKSet (covToDPCG G) 2)] [Nonempty (DPCG.QKSet (covToDPCG G) 2)],
      DPCG.vQK (covToDPCG G) 2 ≤ 8645 / 15897) := by
  have hcore : ∀ U : Finset M.Vertex,
      U ⊆ Finset.univ.filter (fun v : M.Vertex => 4 ≤ (covToHR G).inDeg v) →
      HasKPCoverProb (covToHR G) U (5 / 12 + 7 / 12) := by
    intro U hU
    have hU_ind : (covToHR G).IsIndep U := fun u hu v hv => hind u (hU hu) v (hU hv)
    have hU_kp : (covToHR G).IsKernelPerfect U := by
      simpa using TotalBipartite.isKernelPerfect_of_bipartite (covToHR G) hU_ind
        (fun _ h => False.elim (Finset.notMem_empty _ h))
    let KP := U.powerset.filter (covToHR G).IsKernelPerfect
    have hU_mem : U ∈ KP := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hU_kp⟩
    refine ⟨fun K => if K = U then 1 else 0,
      ⟨fun K _ => by dsimp only; split_ifs <;> norm_num,
       fun K hK => by have hne : K ≠ U := fun h => hK (by rw [h]; exact hU_mem); simp [hne],
       by rw [Finset.sum_ite_eq']; exact ite_eq_left_iff.mpr fun h => False.elim (h hU_mem)⟩,
      fun v hv => by
        rw [Finset.sum_eq_single U]
        · simp [hv]; norm_num
        · intro K _ hKU; simp [hKU]
        · intro h; exact False.elim (h hU_mem)⟩
  obtain ⟨hload, _, hq2, hw, hdpcg⟩ :=
    planar_highInDegCore_convex_mixture_vQK_lt_seven_twelfths M hP G hsub hsf
      (ε₄ := 7 / 12) (by norm_num) hcore
  have hval : (7 / 12 : ℝ) - 1077 * (7 / 12 : ℝ) / (7252 + 14820 * (7 / 12 : ℝ)) = 8645 / 15897 := by
    norm_num
  rw [hval] at hload hq2 hw hdpcg
  refine ⟨hload, ?_, ?_, hdpcg⟩
  · have hr : (15897 * G.q2 : ℝ) ≤ (8645 * Fintype.card M.Vertex : ℝ) := by linarith
    exact_mod_cast hr
  · intro w hwn; obtain ⟨Q, hQ, hQw⟩ := hw w hwn; exact ⟨Q, hQ, by linarith⟩

/-- **Theorem 2.2 Corollary 2 (Triangle-Free `D[V_{≥4}]` `⇒ v_QK ≤ 4861 / 8487 < 7/12`, Zero 4CT!):** -/
theorem planar_triangleFree_highInDegCore_vQK_le_4861_8487
    {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hP : M.IsPlanarMap)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v)
    (hsf : G.SinkFree)
    (htf : ∀ u ∈ Finset.univ.filter (fun v : M.Vertex => 4 ≤ (covToHR G).inDeg v),
      ∀ v ∈ Finset.univ.filter (fun v : M.Vertex => 4 ≤ (covToHR G).inDeg v),
      ∀ w ∈ Finset.univ.filter (fun v : M.Vertex => 4 ≤ (covToHR G).inDeg v),
      M.toSimpleGraph.Adj u v → M.toSimpleGraph.Adj v w → ¬ M.toSimpleGraph.Adj u w) :
    HasQKLoadLe (covToHR G) (4861 / 8487 : ℝ) ∧
    8487 * G.q2 ≤ 4861 * Fintype.card M.Vertex ∧
    (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
      ∃ Q : Finset M.Vertex, (covToHR G).IsQuasiKernel 2 Q ∧
        8487 * ∑ v ∈ Q, w v ≤ 4861 * ∑ v : M.Vertex, w v) ∧
    (∀ [Nonempty M.Vertex] [DecidableRel (covToDPCG G).adj]
      [Fintype (DPCG.QKSet (covToDPCG G) 2)] [Nonempty (DPCG.QKSet (covToDPCG G) 2)],
      DPCG.vQK (covToDPCG G) 2 ≤ 4861 / 8487) := by
  let Vge4 : Finset M.Vertex := Finset.univ.filter (fun v => 4 ≤ (covToHR G).inDeg v)
  -- Delete all darts not having both endpoints in `Vge4`, getting a globally triangle-free planar submap `M'`!
  let delSet : Finset Dart := Finset.univ.filter (fun d => ¬ (M.vertOf d ∈ Vge4 ∧ M.vertOf (M.α d) ∈ Vge4))
  have hdel_α : ∀ d ∈ delSet, M.α d ∈ delSet := fun d hd => by
    simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [M.α_invol]; tauto
  obtain ⟨M', hP', hV', hα'⟩ := M.deleteEdgeSet_planar_submap delSet.card delSet rfl hdel_α hP
  let proj : M'.Vertex → M.Vertex := Quotient.lift (fun x => M.vertOf x.1)
    (fun x y hsc => (hV' x y).mp (PlanarDuality.orbitOf_eq_iff.mpr hsc))
  have hproj_inj : Function.Injective proj := fun a b h => by
    obtain ⟨x, rfl⟩ := PlanarDuality.orbitOf_surjective M'.σ a
    obtain ⟨y, rfl⟩ := PlanarDuality.orbitOf_surjective M'.σ b
    exact (hV' x y).mpr h
  have hproj_mem : ∀ v' : M'.Vertex, proj v' ∈ Vge4 := fun v' => by
    obtain ⟨x, rfl⟩ := PlanarDuality.orbitOf_surjective M'.σ v'
    have hx := x.2; simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    exact hx.1
  have hproj_adj : ∀ a b : M'.Vertex, M'.toSimpleGraph.Adj a b → M.toSimpleGraph.Adj (proj a) (proj b) := by
    rintro a b ⟨hab, d', hd'1, hd'2⟩
    refine ⟨fun h => hab (hproj_inj h), d'.1, ?_, ?_⟩
    · rw [← hd'1]; rfl
    · rw [← hd'2, ← hα' d']; rfl
  have hM'_tf : ∀ a b c : M'.Vertex,
      M'.toSimpleGraph.Adj a b → M'.toSimpleGraph.Adj b c → ¬ M'.toSimpleGraph.Adj a c :=
    fun a b c hab hbc hac =>
      htf (proj a) (hproj_mem a) (proj b) (hproj_mem b) (proj c) (hproj_mem c)
        (hproj_adj a b hab) (hproj_adj b c hbc) (hproj_adj a c hac)
  -- `D[Vge4]` is 3-degenerate, hence properly 4-colorable!
  have hdegen : ∀ S : Finset M.Vertex, S ⊆ Vge4 → S.Nonempty →
      ∃ v ∈ S, (covToHR G).totDegOn S v < 4 := by
    intro S hSV hSne
    let S' : Finset M'.Vertex := Finset.univ.filter (fun v' => proj v' ∈ S)
    by_cases hex_iso : ∃ v ∈ S, ∀ v' : M'.Vertex, proj v' ≠ v
    · rcases hex_iso with ⟨v, hvS, hvNo⟩
      refine ⟨v, hvS, ?_⟩
      have hemp : (covToHR G).undirNbrsOn S v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu => by
        rcases (covToHR G).mem_undirNbrsOn.mp hu with ⟨huS, hvu | huv⟩
        · obtain ⟨_, d, hd1, hd2⟩ := hsub v u hvu
          have hd_not : d ∉ delSet := by
            simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not, hd1, hd2]
            exact ⟨hSV hvS, hSV huS⟩
          exact hvNo (M'.vertOf ⟨d, hd_not⟩) hd1
        · obtain ⟨_, d, hd1, hd2⟩ := hsub u v huv
          have hd_not : M.α d ∉ delSet := by
            simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not, M.α_invol, hd1, hd2]
            exact ⟨hSV hvS, hSV huS⟩
          exact hvNo (M'.vertOf ⟨M.α d, hd_not⟩) hd2
      unfold HoleRotation.Digraph.totDegOn; rw [hemp, Finset.card_empty]; omega
    · push Not at hex_iso
      have hS'_ne : S'.Nonempty := by
        obtain ⟨v, hvS⟩ := hSne; obtain ⟨v', hv'⟩ := hex_iso v hvS
        exact ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.symm ▸ hvS⟩⟩
      obtain ⟨v', hv'S', hdeg3⟩ := M'.triangleFree_planar_three_degenerate hP' hM'_tf S' hS'_ne
      refine ⟨proj v', (Finset.mem_filter.mp hv'S').2, ?_⟩
      have hsub_nbr : ((covToHR G).undirNbrsOn S (proj v')).card ≤ (S'.filter (M'.toSimpleGraph.Adj v')).card := by
        have himg_sub : ((covToHR G).undirNbrsOn S (proj v')) ⊆ (S'.filter (M'.toSimpleGraph.Adj v')).image proj := by
          intro u hu
          rcases (covToHR G).mem_undirNbrsOn.mp hu with ⟨huS, hadj⟩
          have hMadj : M.toSimpleGraph.Adj (proj v') u := hadj.elim (hsub _ _) (fun h => (hsub _ _ h).symm)
          obtain ⟨hne, d, hd1, hd2⟩ := hMadj
          have hd_not : d ∉ delSet := by
            simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not, hd1, hd2]
            exact ⟨hproj_mem v', hSV huS⟩
          let d' : {x : Dart // x ∉ delSet} := ⟨d, hd_not⟩
          have hv'_eq : M'.vertOf d' = v' := hproj_inj hd1
          let u' : M'.Vertex := M'.vertOf (M'.α d')
          have hu'_proj : proj u' = u := by
            change M.vertOf (M'.α d').1 = u; rw [hα' d']; exact hd2
          refine Finset.mem_image.mpr ⟨u', Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'_proj.symm ▸ huS⟩,
             ⟨fun h => hne (by rw [← hu'_proj, ← h]), d', hv'_eq, rfl⟩⟩, hu'_proj⟩
        exact (Finset.card_le_card himg_sub).trans Finset.card_image_le
      unfold HoleRotation.Digraph.totDegOn; omega
  obtain ⟨col, hcol⟩ := exists_proper_coloring_of_degen (covToHR G) (k := 4) (by omega) Vge4 hdegen
  have hcore : ∀ U : Finset M.Vertex, U ⊆ Vge4 → HasKPCoverProb (covToHR G) U (5 / 12 + 1 / 12) := by
    intro U hU
    have h4 := proper_coloring_kp_cover (covToHR G) (k := 4) (by omega) U col
      (fun u hu v hv => hcol u (hU hu) v (hU hv))
    have heq : (2 / ((4 : ℕ) : ℝ)) = 5 / 12 + 1 / 12 := by norm_num
    rwa [heq] at h4
  obtain ⟨hload, _, hq2, hw, hdpcg⟩ :=
    planar_highInDegCore_convex_mixture_vQK_lt_seven_twelfths M hP G hsub hsf
      (ε₄ := 1 / 12) (by norm_num) hcore
  have hval : (7 / 12 : ℝ) - 1077 * (1 / 12 : ℝ) / (7252 + 14820 * (1 / 12 : ℝ)) = 4861 / 8487 := by
    norm_num
  rw [hval] at hload hq2 hw hdpcg
  refine ⟨hload, ?_, ?_, hdpcg⟩
  · have hr : (8487 * G.q2 : ℝ) ≤ (4861 * Fintype.card M.Vertex : ℝ) := by linarith
    exact_mod_cast hr
  · intro w hwn; obtain ⟨Q, hQ, hQw⟩ := hw w hwn; exact ⟨Q, hQ, by linarith⟩

/-- **Theorem 2.2 Corollary 3 (`Δ⁻(D[V_{≥4}]) ≤ 2 ⇒ v_QK ≤ 17711069 / 30858945 < 7/12`, Zero 4CT!):** -/
theorem planar_deltaIn2_highInDegCore_vQK_le_17711069_30858945
    {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hP : M.IsPlanarMap)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v)
    (hsf : G.SinkFree)
    (hΔcore : ∀ v ∈ Finset.univ.filter (fun v : M.Vertex => 4 ≤ (covToHR G).inDeg v),
      (covToHR G).inDegOn (Finset.univ.filter (fun v : M.Vertex => 4 ≤ (covToHR G).inDeg v)) v ≤ 2) :
    HasQKLoadLe (covToHR G) (17711069 / 30858945 : ℝ) ∧
    30858945 * G.q2 ≤ 17711069 * Fintype.card M.Vertex ∧
    (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
      ∃ Q : Finset M.Vertex, (covToHR G).IsQuasiKernel 2 Q ∧
        30858945 * ∑ v ∈ Q, w v ≤ 17711069 * ∑ v : M.Vertex, w v) ∧
    (∀ [Nonempty M.Vertex] [DecidableRel (covToDPCG G).adj]
      [Fintype (DPCG.QKSet (covToDPCG G) 2)] [Nonempty (DPCG.QKSet (covToDPCG G) 2)],
      DPCG.vQK (covToDPCG G) 2 ≤ 17711069 / 30858945) := by
  obtain ⟨f, hf2, hfadj⟩ := planar_combMap_hasTwoFoldNineColoring M hP
  have hcore : ∀ U : Finset M.Vertex,
      U ⊆ Finset.univ.filter (fun v : M.Vertex => 4 ≤ (covToHR G).inDeg v) →
      HasKPCoverProb (covToHR G) U (5 / 12 + 359 / 4940) := by
    intro U hU
    have hkp := (twoFoldNine_mu247_kp (covToHR G) U f (fun v _ => hf2 v)
      (fun u _ v _ huv => hfadj u v (hsub u v huv))).1
    refine hasKPCoverProbFn_mono hkp fun v hv => ?_
    have hdeg2 : (covToHR G).inDegOn U v ≤ 2 :=
      ((covToHR G).inDegOn_mono hU v).trans (hΔcore v (hU hv))
    have h1813 : (1813 / 3705 : ℝ) ≤ pMu247 ((covToHR G).inDegOn U v) := pMu247_anti hdeg2
    linarith
  obtain ⟨hload, _, hq2, hw, hdpcg⟩ :=
    planar_highInDegCore_convex_mixture_vQK_lt_seven_twelfths M hP G hsub hsf
      (ε₄ := 359 / 4940) (by norm_num) hcore
  have hval : (7 / 12 : ℝ) - 1077 * (359 / 4940 : ℝ) / (7252 + 14820 * (359 / 4940 : ℝ)) =
      17711069 / 30858945 := by norm_num
  rw [hval] at hload hq2 hw hdpcg
  refine ⟨hload, ?_, ?_, hdpcg⟩
  · have hr : (30858945 * G.q2 : ℝ) ≤ (17711069 * Fintype.card M.Vertex : ℝ) := by linarith
    exact_mod_cast hr
  · intro w hwn; obtain ⟨Q, hQ, hQw⟩ := hw w hwn; exact ⟨Q, hQ, by linarith⟩

end HighInDegCoreConvexMixture

/-! ## Section 7: Certified Obstructions 2.A & 2.B -/

section Obstructions2AB

/-- The 9-vertex oriented 3-in-regular, 3-out-regular anti-hole circulant `C₉^{2,4,6}`:
`u → v` iff `u ∈ {v + 2, v + 4, v + 6} (mod 9)` (equivalently `v ∈ {u + 3, u + 5, u + 7} (mod 9)`). -/
def c9AntiholeAdj (u v : Fin 9) : Bool :=
  u.val == (v.val + 2) % 9 || u.val == (v.val + 4) % 9 || u.val == (v.val + 6) % 9

/-- `HoleRotation.Digraph (Fin 9)` instance for `C₉^{2,4,6}`. -/
def C9Antihole : HoleRotation.Digraph (Fin 9) where
  adj u v := c9AntiholeAdj u v = true
  loopless u := by fin_cases u <;> decide

/-- Canonical 2-fold 9-coloring `f(v_i) = {i, (i + 1) mod 9}` of `C₉^{2,4,6}`. -/
def c9AntiholeColor (v : Fin 9) : Finset (Fin 9) :=
  {v, ⟨(v.val + 1) % 9, Nat.mod_lt _ (by decide)⟩}

/-- **Obstruction 2.B (`oriented_C9_antihole_twoFold_five_twelfths_sharp`):**
The 9-vertex oriented 3-regular anti-hole `C₉^{2,4,6}` with canonical 2-fold 9-coloring
`f(v_i) = {i, i + 1}` is digon-free, 3-in-regular, 3-out-regular, properly 2-fold 9-colored,
and hits **EXACT `5 / 12`** (`151200 / 362880`) at EVERY vertex on BOTH full multi-step rescue
`pairBlock9Set` (`P_{2,2,2,2}`) AND `twoFoldThresholdSet` (`L₉`)! -/
theorem oriented_C9_antihole_twoFold_five_twelfths_sharp :
    (∀ u v : Fin 9, C9Antihole.adj u v → ¬ C9Antihole.adj v u) ∧
    (∀ v : Fin 9, C9Antihole.inDeg v = 3 ∧ C9Antihole.outDeg v = 3) ∧
    (∀ v : Fin 9, (c9AntiholeColor v).card = 2) ∧
    (∀ u v : Fin 9, C9Antihole.adj u v → Disjoint (c9AntiholeColor u) (c9AntiholeColor v)) ∧
    (∀ v : Fin 9,
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
        v ∈ pairBlock9Set C9Antihole Finset.univ c9AntiholeColor π)).card : ℝ) / 362880 = 5 / 12 ∧
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
        v ∈ twoFoldThresholdSet C9Antihole Finset.univ c9AntiholeColor π)).card : ℝ) / 362880 = 5 / 12) := by
  have hori_b : ∀ u v : Fin 9, c9AntiholeAdj u v = true → c9AntiholeAdj v u = false := by
    decide +kernel
  have hori : ∀ u v : Fin 9, C9Antihole.adj u v → ¬ C9Antihole.adj v u := fun u v huv hvu => by
    have := hori_b u v huv; exact absurd hvu (by simp [C9Antihole, this])
  have hdeg_in_b : ∀ v : Fin 9, (Finset.univ.filter (fun u : Fin 9 => c9AntiholeAdj u v = true)).card = 3 := by
    decide +kernel
  have hdeg_out_b : ∀ v : Fin 9, (Finset.univ.filter (fun u : Fin 9 => c9AntiholeAdj v u = true)).card = 3 := by
    decide +kernel
  have hdeg : ∀ v : Fin 9, C9Antihole.inDeg v = 3 ∧ C9Antihole.outDeg v = 3 := fun v => by
    have h1 : C9Antihole.inDeg v = (Finset.univ.filter (fun u : Fin 9 => c9AntiholeAdj u v = true)).card := by
      unfold HoleRotation.Digraph.inDeg HoleRotation.Digraph.inDegOn; congr 1; ext u; simp [HoleRotation.Digraph.mem_inNbrsOn, C9Antihole]
    have h2 : C9Antihole.outDeg v = (Finset.univ.filter (fun u : Fin 9 => c9AntiholeAdj v u = true)).card := by
      unfold HoleRotation.Digraph.outDeg HoleRotation.Digraph.outDegOn; congr 1; ext u; simp [HoleRotation.Digraph.mem_outNbrsOn, C9Antihole]
    exact ⟨h1.trans (hdeg_in_b v), h2.trans (hdeg_out_b v)⟩
  have hf2 : ∀ v : Fin 9, (c9AntiholeColor v).card = 2 := by decide +kernel
  have hfadj_b : ∀ u v : Fin 9, c9AntiholeAdj u v = true → Disjoint (c9AntiholeColor u) (c9AntiholeColor v) := by
    decide +kernel
  have hfadj : ∀ u v : Fin 9, C9Antihole.adj u v → Disjoint (c9AntiholeColor u) (c9AntiholeColor v) :=
    fun u v huv => hfadj_b u v huv
  refine ⟨hori, hdeg, hf2, hfadj, fun v => ?_⟩
  have hSv_b : ∀ w : Fin 9, (c9AntiholeColor w ∪ (Finset.univ.filter (fun u : Fin 9 => c9AntiholeAdj u w = true)).biUnion c9AntiholeColor).card = 8 := by
    decide +kernel
  have hSv_card : (twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v).card = 8 := by
    have heq : twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v =
        c9AntiholeColor v ∪ (Finset.univ.filter (fun u : Fin 9 => c9AntiholeAdj u v = true)).biUnion c9AntiholeColor := by
      unfold twoFoldPaletteOf; congr 2; ext u; simp [HoleRotation.Digraph.mem_inNbrsOn, C9Antihole]
    rw [heq]; exact hSv_b v
  have hpred_disj_b : ∀ w u₁ u₂ : Fin 9, c9AntiholeAdj u₁ w = true → c9AntiholeAdj u₂ w = true → u₁ ≠ u₂ →
      Disjoint (c9AntiholeColor u₁) (c9AntiholeColor u₂) := by decide +kernel
  have hpred_disj : ∀ u₁ ∈ C9Antihole.inNbrsOn Finset.univ v,
      ∀ u₂ ∈ C9Antihole.inNbrsOn Finset.univ v, u₁ ≠ u₂ →
      Disjoint (c9AntiholeColor u₁) (c9AntiholeColor u₂) := fun u₁ h1 u₂ h2 hne =>
    hpred_disj_b v u₁ u₂ (C9Antihole.mem_inNbrsOn.mp h1).2 (C9Antihole.mem_inNbrsOn.mp h2).2 hne
  have hOu_b : ∀ w u : Fin 9, c9AntiholeAdj u w = true →
      ((c9AntiholeColor u ∪ (Finset.univ.filter (fun x : Fin 9 => c9AntiholeAdj x u = true)).biUnion c9AntiholeColor) \
       (c9AntiholeColor w ∪ (Finset.univ.filter (fun x : Fin 9 => c9AntiholeAdj x w = true)).biUnion c9AntiholeColor)).card = 1 := by
    decide +kernel
  have hOu_card : ∀ u ∈ C9Antihole.inNbrsOn Finset.univ v,
      (twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor u \
        twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v).card = 1 := by
    intro u hu
    have huv : c9AntiholeAdj u v = true := (C9Antihole.mem_inNbrsOn.mp hu).2
    have hEqS : ∀ w : Fin 9, twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor w =
        c9AntiholeColor w ∪ (Finset.univ.filter (fun x : Fin 9 => c9AntiholeAdj x w = true)).biUnion c9AntiholeColor := by
      intro w; unfold twoFoldPaletteOf; congr 2; ext x; simp [HoleRotation.Digraph.mem_inNbrsOn, C9Antihole]
    rw [hEqS u, hEqS v]
    exact hOu_b v u huv
  constructor
  · -- Exact `5 / 12` for full multi-step rescue `pairBlock9Set`:
    -- Because `|Out(v)| = 1`, `v ∈ pairBlock9Set` ↔ `layer9 π f v = 0`!
    have hiff : ∀ π : Equiv.Perm (Fin 9),
        v ∈ pairBlock9Set C9Antihole Finset.univ c9AntiholeColor π ↔
        ¬ (∀ c ∈ c9AntiholeColor v, 2 ≤ (π.symm c).val) := by
      intro π
      have hfv_ne : (c9AntiholeColor v).Nonempty := Finset.card_pos.mp (by rw [hf2 v]; omega)
      have hmono : ∀ t₁ t₂, t₁ ≤ t₂ →
          pairBlock9Union C9Antihole Finset.univ c9AntiholeColor π t₁ ⊆
          pairBlock9Union C9Antihole Finset.univ c9AntiholeColor π t₂ :=
        fun _ _ h => pairBlock9Union_mono_local C9Antihole Finset.univ c9AntiholeColor π h
      constructor
      · intro hvP hall2
        -- Since `|Out(v)| = 1` and `{π 0, π 1}` has size `2` and misses `f v`, `{π 0, π 1}` must hit `f u` for some `u → v`!
        let B0 : Finset (Fin 9) := {π 0, π 1}
        have hB0_card : B0.card = 2 := Finset.card_pair (fun h => by have := π.injective h; simp at this)
        have hB0_disj_fv : Disjoint B0 (c9AntiholeColor v) := Finset.disjoint_left.mpr fun c hcB hcFv => by
          have hge := hall2 c hcFv
          simp only [B0, Finset.mem_insert, Finset.mem_singleton] at hcB
          rcases hcB with rfl | rfl <;> (rw [Equiv.symm_apply_apply] at hge; simp at hge)
        have hOut_card : (Finset.univ \ twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hSv_card]
        have hex_hit : ∃ c ∈ B0, c ∈ twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v := by
          by_contra hno; push Not at hno
          have hsub : B0 ⊆ Finset.univ \ twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v :=
            fun c hc => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hno c hc⟩
          have := Finset.card_le_card hsub; omega
        rcases hex_hit with ⟨c, hcB0, hcSv⟩
        have hc_not_fv : c ∉ c9AntiholeColor v := Finset.disjoint_left.mp hB0_disj_fv hcB0
        have hc_bi : c ∈ (C9Antihole.inNbrsOn Finset.univ v).biUnion c9AntiholeColor :=
          (Finset.mem_union.mp hcSv).resolve_left hc_not_fv
        rcases Finset.mem_biUnion.mp hc_bi with ⟨u, hu, hcfu⟩
        have huv : C9Antihole.adj u v := (C9Antihole.mem_inNbrsOn.mp hu).2
        have hfu_ne : (c9AntiholeColor u).Nonempty := Finset.card_pos.mp (by rw [hf2 u]; omega)
        have hc_lt2 : (π.symm c).val < 2 := by
          simp only [B0, Finset.mem_insert, Finset.mem_singleton] at hcB0
          rcases hcB0 with rfl | rfl <;> (rw [Equiv.symm_apply_apply]; decide)
        have hlay_u : layer9 π c9AntiholeColor u = 0 := by
          simp only [layer9, hfu_ne, ↓reduceDIte]
          apply Nat.eq_zero_of_le_zero
          exact (Finset.min'_le _ _ (Finset.mem_image_of_mem (blk9 π) hcfu)).trans (by unfold blk9; omega)
        have huK1 : u ∈ pairBlock9Union C9Antihole Finset.univ c9AntiholeColor π 1 :=
          (mem_pairBlock9Union_succ_local C9Antihole Finset.univ c9AntiholeColor π 0 u).mpr
            (Or.inr ⟨Finset.mem_univ _, hlay_u, fun _ h => False.elim (Finset.notMem_empty _ h)⟩)
        have hlay_v_ge1 : 1 ≤ layer9 π c9AntiholeColor v := by
          simp only [layer9, hfv_ne, ↓reduceDIte]
          refine Finset.le_min' _ _ _ fun b hb => ?_
          rcases Finset.mem_image.mp hb with ⟨c', hc', rfl⟩
          have := hall2 c' hc'; unfold blk9; omega
        have hv_not : ∀ s, v ∉ pairBlock9Union C9Antihole Finset.univ c9AntiholeColor π s := by
          intro s; induction s with
          | zero => exact Finset.notMem_empty _
          | succ s ih =>
            intro hm; rw [mem_pairBlock9Union_succ_local] at hm
            rcases hm with h1 | ⟨_, hlay_eq, hno⟩
            · exact ih h1
            · exact hno u (hmono 1 s (by omega) huK1) huv
        exact hv_not 4 hvP
      · intro hnot
        push Not at hnot
        rcases hnot with ⟨c, hcfv, hlt2⟩
        have hlay0 : layer9 π c9AntiholeColor v = 0 := by
          simp only [layer9, hfv_ne, ↓reduceDIte]
          apply Nat.eq_zero_of_le_zero
          exact (Finset.min'_le _ _ (Finset.mem_image_of_mem (blk9 π) hcfv)).trans (by unfold blk9; omega)
        exact hmono 1 4 (by omega) ((mem_pairBlock9Union_succ_local C9Antihole Finset.univ c9AntiholeColor π 0 v).mpr
          (Or.inr ⟨Finset.mem_univ _, hlay0, fun _ h => False.elim (Finset.notMem_empty _ h)⟩))
    let R1 : Finset (Fin 9) := Finset.univ.filter (fun i : Fin 9 => 2 ≤ i.val)
    have hR1_card : R1.card = 7 := by decide
    have hcnt := card_perm_symm_fixed_prefix_win (P := (∅ : Finset (Fin 9))) (A := c9AntiholeColor v) (B := ∅)
      (Q := ∅) (R₁ := R1) (R₂ := Finset.univ)
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_left _) (Finset.subset_univ _)
      (fun π => v ∈ pairBlock9Set C9Antihole Finset.univ c9AntiholeColor π)
      (fun π => by
        rw [hiff π]; simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.mem_univ,
          true_and, R1, Finset.mem_filter])
    rw [Finset.card_empty, Finset.card_univ, Fintype.card_fin, hf2 v, hR1_card] at hcnt
    have h151200 : (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
        v ∈ pairBlock9Set C9Antihole Finset.univ c9AntiholeColor π)).card = 151200 := by
      rw [hcnt]; decide
    rw [h151200]; norm_num
  · -- Exact `5 / 12` for `twoFoldThresholdSet` (`L₉`):
    have hcnt := twoFoldThresholdSet_disjointPred_count C9Antihole Finset.univ
      (fun w _ => hf2 w) (fun x _ y _ h => hfadj x y h) (Finset.mem_univ v) hpred_disj
    have hcand := twoFoldThreshold_cand_count C9Antihole Finset.univ (fun w _ => hf2 w) (Finset.mem_univ v)
    change (twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v).card *
      ((twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v).card - 1) * _ = _ at hcand
    rw [hSv_card] at hcand
    have hcand_eq : (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
        twoFoldMinRank π c9AntiholeColor v ≤ twoFoldThreshold C9Antihole Finset.univ c9AntiholeColor π v)).card = 168480 := by
      omega
    have hkill_u : ∀ u ∈ C9Antihole.inNbrsOn Finset.univ v,
        ∑ a ∈ c9AntiholeColor u, ∑ b ∈ c9AntiholeColor v,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
            IsFirstTwoIn9 π (twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v) a b ∧
            ¬ IsFirstTwoIn9 π (twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v ∪
              (twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor u \
               twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v)) a b ∧
            ¬ (∃ x ∈ twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor u \
                twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v,
               ∃ y ∈ twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor u \
                twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v,
                x ≠ y ∧ IsFirstTwoIn9 π (twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v ∪
                  (twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor u \
                   twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v)) x y))).card = 5760 := by
      intro u hu
      have huv := (C9Antihole.mem_inNbrsOn.mp hu).2
      have hO1 := hOu_card u hu
      have heach : ∀ a ∈ c9AntiholeColor u, ∀ b ∈ c9AntiholeColor v,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
            IsFirstTwoIn9 π (twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v) a b ∧
            ¬ IsFirstTwoIn9 π (twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v ∪
              (twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor u \
               twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v)) a b ∧
            ¬ (∃ x ∈ twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor u \
                twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v,
               ∃ y ∈ twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor u \
                twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v,
                x ≠ y ∧ IsFirstTwoIn9 π (twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v ∪
                  (twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor u \
                   twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v)) x y))).card = 1440 := by
        intro a ha b hb
        have hk := card_singleOwner_kill_eq C9Antihole Finset.univ (fun w _ => hf2 w)
          (fun x _ y _ h => hfadj x y h) (Finset.mem_univ u) (Finset.mem_univ v) huv ha hb
        change ((twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v).card +
            (twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor u \
              twoFoldPaletteOf C9Antihole Finset.univ c9AntiholeColor v).card) * _ * _ * _ * _ = _ at hk
        rw [hSv_card, hO1] at hk; omega
      calc ∑ a ∈ c9AntiholeColor u, ∑ b ∈ c9AntiholeColor v, _
          = ∑ a ∈ c9AntiholeColor u, ∑ _b ∈ c9AntiholeColor v, 1440 :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => heach a ha b hb
        _ = 5760 := by simp [Finset.sum_const, smul_eq_mul, hf2 u, hf2 v]
    dsimp only at hcnt
    rw [Finset.sum_congr rfl hkill_u, Finset.sum_const, smul_eq_mul] at hcnt
    have hin3 : (C9Antihole.inNbrsOn Finset.univ v).card = 3 := (hdeg v).1
    rw [hin3, hcand_eq] at hcnt
    have hcnt' : (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
        v ∈ twoFoldThresholdSet C9Antihole Finset.univ c9AntiholeColor π)).card = 168480 - 3 * 5760 := by
      convert hcnt
    rw [hcnt']; norm_num

/-- **Obstruction 2.A (`vacatedDisk_star_listExtension_nine_halves_wall`):**
1. Exact algebraic barrier for `DATG.Core.Discharging` vacated-disk 2-leaf star list extension:
   `2 * (a - 4 * b) < b ↔ 2 * a < 9 * b` (for `4 * b ≤ a`, equivalently over `ℤ`), AND whenever
   `Lv = Lu₁ ∪ Lu₂` with `|Lu₁| = |Lu₂| = a - 3 * b` and `2 * a < 9 * b`, NO `b`-subset `Cv ⊆ Lv`
   leaves `≥ b` available labels in both `Lu₁` and `Lu₂`.
2. Explicit 3-fold 13-coloring refutation (`a = 13, b = 3`, `Lv = Fin 7`, `Lu₁ = {0,1,2,3}`,
   `Lu₂ = {3,4,5,6}`): NO 3-subset `Cv ⊆ Lv` leaves `≥ 3` colors in both `Lu₁` and `Lu₂`! -/
theorem vacatedDisk_star_listExtension_nine_halves_wall :
    (∀ a b : ℤ, 2 * (a - 4 * b) < b ↔ 2 * a < 9 * b) ∧
    (∀ {α : Type*} [DecidableEq α] (a b : ℕ) (Lv Lu₁ Lu₂ : Finset α),
      4 * b ≤ a → 2 * a < 9 * b →
      Lv = Lu₁ ∪ Lu₂ → Lu₁.card = a - 3 * b → Lu₂.card = a - 3 * b →
      ∀ Cv : Finset α, Cv ⊆ Lv → Cv.card = b →
        ¬ (b ≤ (Lu₁ \ Cv).card ∧ b ≤ (Lu₂ \ Cv).card)) ∧
    (let Lv : Finset (Fin 7) := Finset.univ
     let Lu₁ : Finset (Fin 7) := {0, 1, 2, 3}
     let Lu₂ : Finset (Fin 7) := {3, 4, 5, 6}
     Lv.card = 7 ∧ Lu₁.card = 4 ∧ Lu₂.card = 4 ∧ Lv = Lu₁ ∪ Lu₂ ∧
     ∀ Cv : Finset (Fin 7), Cv.card = 3 → ¬ (3 ≤ (Lu₁ \ Cv).card ∧ 3 ≤ (Lu₂ \ Cv).card)) := by
  refine ⟨fun a b => by omega, ?_, ?_⟩
  · intro α _ a b Lv Lu₁ Lu₂ h4b h9b hLv h1 h2 Cv hCvLv hCv ⟨hb1, hb2⟩
    have hs1 := Finset.card_sdiff_add_card_inter Lu₁ Cv
    have hs2 := Finset.card_sdiff_add_card_inter Lu₂ Cv
    have hcov : Cv ⊆ (Lu₁ ∩ Cv) ∪ (Lu₂ ∩ Cv) := fun x hx => by
      rcases Finset.mem_union.mp (hLv ▸ hCvLv hx) with hx1 | hx2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx1, hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx2, hx⟩)
    have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    omega
  · let Lv : Finset (Fin 7) := Finset.univ
    let Lu₁ : Finset (Fin 7) := {0, 1, 2, 3}
    let Lu₂ : Finset (Fin 7) := {3, 4, 5, 6}
    have hLv7 : Lv.card = 7 := by decide
    have hL1 : Lu₁.card = 4 := by decide
    have hL2 : Lu₂.card = 4 := by decide
    have hUn : Lv = Lu₁ ∪ Lu₂ := by decide
    refine ⟨hLv7, hL1, hL2, hUn, fun Cv hCv ⟨hb1, hb2⟩ => ?_⟩
    have hs1 := Finset.card_sdiff_add_card_inter Lu₁ Cv
    have hs2 := Finset.card_sdiff_add_card_inter Lu₂ Cv
    have hcov : Cv ⊆ (Lu₁ ∩ Cv) ∪ (Lu₂ ∩ Cv) := fun x hx => by
      have hxLv : x ∈ Lv := Finset.mem_univ x
      rw [hUn] at hxLv
      rcases Finset.mem_union.mp hxLv with hx1 | hx2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx1, hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx2, hx⟩)
    have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    change 3 ≤ (Lu₁ \ Cv).card at hb1
    change 3 ≤ (Lu₂ \ Cv).card at hb2
    omega

end Obstructions2AB

end DATG.Targets.ES.TwoFoldThresholdPlanar
